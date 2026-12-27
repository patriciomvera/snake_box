import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 16644735060) (lf 127004935774371) (lf 127004935774371)) (lf 12101532535098593296392) (lf 7315742763)) (node (node (lf 9731940489) (lf 3342687) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 102762974726248130400632900) (lf 140203773485287)) (node (node (lf 13745439023113) (lf 10201653272) (lf 13745439023113) (lf 13745439023113)) (lf 12953510057) (lf 68725718605909) (lf 17114800375)) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (lf 11732696719070832476190) (lf 15504023779) (lf 1148553160883421374))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 58826892337187) (lf 16644866148) (lf 58826892337187) (lf 58826892337187)) (lf 7315496973) (lf 68726792478821)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 103367511405016791359471638) (lf 132507192107217)) (node (node (lf 102815008792731) (lf 15301927012) (lf 102815008792731) (lf 102815008792731)) (lf 94905178115550791936065562) (lf 1826911) (lf 8389615707)) (node (node (lf 123708011454609) (lf 13087719478) (lf 123708011454609) (lf 123708011454609)) (lf 9371810785588483047582) (lf 107598382910851810972958756) (lf 3326211))) (node (node (node (lf 1140924421) (lf 3457353) (lf 1140924421) (lf 1140924421)) (lf 26941055131685) (lf 1958095) (lf 132507057873069)) (node (node (lf 29138736029701) (lf 3408241) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 5973401625) (lf 974899)) (node (node (lf 85837127663781805736280084) (lf 138548666662936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570860077) (lf 123710025162911) (lf 9372081034554964132026)) (node (node (lf 15235113123) (lf 1597632) (lf 15235113123) (lf 15235113123)) (lf 1630403) (lf 108203214782563847118798918) (lf 3293455))) (node (node (node (lf 112710479093893) (lf 3473749) (lf 112710479093893) (lf 112710479093893)) (lf 8707655931444491223180) (lf 1728595) (lf 9298240007368015970476)) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11363716799950764785700) (lf 1117015867454570648) (lf 1859763)) (node (node (lf 2080595991) (lf 1376323) (lf 2080595991) (lf 2080595991)) (lf 139101174472861) (lf 106390194929471083827036192) (lf 2089087)) (node (node (lf 125905692598437) (lf 15302418532) (lf 125905692598437) (lf 125905692598437)) (lf 954875284410613892) (lf 7584161895) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 126458199326806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1679555) (lf 16040960235)) (node (node (lf 11879456905) (lf 3473761) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 102762974726246480931749908) (lf 9372026984762366017742)) (node (node (lf 10330573015638421454856) (lf 12080701492) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12953493673) (lf 68725987057749) (lf 17114783975)) (node (node (lf 53328528777241) (lf 13087703092) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 15504007331) (lf 70927023743073))) (node (node (node (lf 13221666949) (lf 3277117) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783114616866) (lf 16644882534) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14027432077) (lf 62129722662989)) (node (node (lf 10403111059) (lf 3506535) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 9076798002144061571270) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 2031623) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 53332690001951) (lf 8523833403)) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (lf 12953575585) (lf 130307497681061) (lf 3457285))) (node (node (node (lf 684626317392527492) (lf 3244363) (lf 684626317392527492) (lf 684626317392527492)) (lf 33538393350181) (lf 53331750395921) (lf 139104396091621)) (node (node (lf 46732801122309) (lf 3506545) (lf 46732801122309) (lf 46732801122309)) (lf 3959840787) (lf 6510288921) (lf 811091)) (node (node (lf 88521223397517) (lf 13087506460) (lf 88521223397517) (lf 88521223397517)) (lf 68723570745373) (lf 140202699579551) (lf 114852675792889672658419804)) (node (node (lf 55528894275619) (lf 14362869846) (lf 55528894275619) (lf 55528894275619)) (lf 5704884293) (lf 128108608643271) (lf 3490065))) (node (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 6107619411) (lf 69826572574827)) (node (node (lf 47830433718291) (lf 3506557) (lf 47830433718291) (lf 47830433718291)) (lf 11363716799950764670996) (lf 6241869907) (lf 8389566549)) (node (node (lf 6375858207) (lf 14228455508) (lf 6375858207) (lf 6375858207)) (lf 7084401006900703232156) (lf 123709958062288) (lf 115457138711704186634747966)) (node (node (lf 125905692565637) (lf 2031683) (lf 125905692565637) (lf 125905692565637)) (lf 6912925767) (lf 128108608659625) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 125359358771296) (lf 15637815465) (lf 15637815465)) (lf 1925315) (lf 16040943787)) (node (node (lf 14027202705) (lf 3309923) (lf 14027202705) (lf 14027202705)) (lf 62125695688749) (lf 118761551708356) (lf 1974385)) (node (node (lf 14563877013) (lf 1572871) (lf 14563877013) (lf 14563877013)) (lf 16711688361) (lf 68725987057693) (lf 16577781943)) (node (node (lf 106113677910173) (lf 125356405981236) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 57731139264581) (lf 3162371))) (node (node (node (lf 188423) (lf 3326271) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 138554572243056) (lf 129204227498147) (lf 129204227498147)) (lf 1062963875027648652) (lf 62129722466349)) (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 9076798002144061472918) (lf 974965)) (node (node (lf 837756402579759250) (lf 11275534360) (lf 837756402579759250) (lf 837756402579759250)) (lf 9224227824150619963546) (lf 69825364418591) (lf 16980599019)) (node (node (lf 87650737709102135901454371) (lf 138550679928886) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953460897) (lf 1062977070778040516) (lf 3522821))) (node (node (node (lf 24740957921293) (lf 3440973) (lf 24740957921293) (lf 24740957921293)) (lf 97318390292621) (lf 62128917192721) (lf 139104396091565)) (node (node (lf 86321931657349) (lf 3424627) (lf 86321931657349) (lf 86321931657349)) (lf 12282388627) (lf 136904298930391) (lf 2056439)) (node (node (lf 846764701413228692) (lf 131951865233436) (lf 846764701413228692) (lf 846764701413228692)) (lf 139101174472891) (lf 1843297) (lf 114852565098911132447113276)) (node (node (lf 55528894275589) (lf 16107700336) (lf 55528894275589) (lf 55528894275589)) (lf 5704818693) (lf 9076870068535266394278) (lf 3408153))) (node (node (node (lf 1187857) (lf 3539287) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 14698586323) (lf 69826438324327)) (node (node (lf 47832446984211) (lf 3408255) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 104576584825608357357961242) (lf 7852433461)) (node (node (lf 12819112095) (lf 15436415078) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 123709555343520) (lf 115457101795695841518534718)) (node (node (lf 8412526037914533249156) (lf 14228774996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8486466157489704943750) (lf 136905372803301) (lf 3195173)))) (node (node (node (node (lf 2483101701) (lf 3473719) (lf 2483101701) (lf 2483101701)) (node (lf 25841543503907) (lf 138553498501216) (lf 25841543503907) (lf 25841543503907)) (lf 6241787981) (lf 1941613)) (node (node (lf 1812111379) (lf 3424613) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 118761551593620) (lf 111225344864161882050265136)) (node (node (lf 32437539397651) (lf 1695879) (lf 32437539397651) (lf 32437539397651)) (lf 1116992775226982552) (lf 68725718491165) (lf 136905708339416)) (node (node (lf 106113677893777) (lf 139650057355316) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866551) (lf 64328745918501) (lf 3252619))) (node (node (node (lf 1237127) (lf 3342663) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 909391) (lf 68726792233005)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 5973401685) (lf 958515)) (node (node (lf 51129237069845) (lf 116558433779736) (lf 51129237069845) (lf 51129237069845)) (lf 33539064504365) (lf 123710025195735) (lf 17114816731)) (node (node (lf 15235063971) (lf 13087752250) (lf 15235063971) (lf 15235063971)) (lf 581699) (lf 1062975421309026468) (lf 3162383))) (node (node (node (lf 95117487743109) (lf 3342675) (lf 95117487743109) (lf 95117487743109)) (lf 130304812884133) (lf 132506252353681) (lf 130307497500845)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 136903762026649) (lf 2056419)) (node (node (lf 1302559) (lf 12080971828) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 106390194929471084095537232) (lf 139105000063164)) (node (node (lf 99517413499043) (lf 14227767363) (lf 99517413499043) (lf 99517413499043)) (lf 125908377247941) (lf 9076870067985174806694) (lf 3522841))) (node (node (node (lf 3288604689) (lf 3211615) (lf 3288604689) (lf 3288604689)) (lf 7449468967) (lf 14698569875) (lf 140203907735787)) (node (node (lf 7896026205551489900678) (lf 3539327) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437512784544503578662) (lf 1126021967331868826) (lf 8523800631)) (node (node (lf 14966579355) (lf 17047027838) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 6778806307) (lf 1148555360443678942)) (node (node (lf 56628540203047) (lf 2031823) (lf 56628540203047) (lf 56628540203047)) (lf 7047159877) (lf 1080992019110461608) (lf 3309863))))) (node (node (node (node (node (lf 1106053) (lf 3178801) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 138552693194836) (lf 127005338443943) (lf 127005338443943)) (lf 12101532535098593280008) (lf 7449960491)) (node (node (lf 10805715085) (lf 3375457) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 102762089264516544363790356) (lf 131407411994799)) (node (node (lf 18143619751945) (lf 10470088732) (lf 18143619751945) (lf 18143619751945)) (lf 16711688375) (lf 51133398294557) (lf 16712130791)) (node (node (lf 18144022470681) (lf 16644407340) (lf 18144022470681) (lf 18144022470681)) (lf 106115691405495) (lf 15772459235) (lf 9408965512754617893054))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 138553766936676) (lf 58827831877675) (lf 58827831877675)) (lf 100344827939109294114897932) (lf 59930565189677)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 103367511432038939215052822) (lf 132507191877809)) (node (node (lf 120407194837147) (lf 15436144742) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124557991190806554) (lf 53332690034775) (lf 8389615675)) (node (node (lf 8265006124671624741008) (lf 13893025846) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371806279240076607646) (lf 107598678058756990325784612) (lf 3350935))) (node (node (node (lf 1677795333) (lf 3490121) (lf 1677795333) (lf 1677795333)) (lf 59926672416811) (lf 1712209) (lf 139104127639781)) (node (node (lf 46730922074117) (lf 3441009) (lf 46730922074117) (lf 46730922074117)) (lf 3691405347) (lf 6510288981) (lf 1007715)) (node (node (lf 85837127663780156267462668) (lf 11275567132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 33538661785629) (lf 140202833862815) (lf 2072701)) (node (node (lf 8338730055520019054755) (lf 1572943) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1728707) (lf 108203214782563847118798886) (lf 3326223))) (node (node (node (lf 112711552966797) (lf 3490133) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363716799950764785684) (lf 1117015867454554264) (lf 1728691)) (node (node (lf 6375596059) (lf 1597608) (lf 6375596059) (lf 6375596059)) (lf 103915996946589) (lf 106390194929469984315408416) (lf 70927023595583)) (node (node (lf 125906229469349) (lf 15436636262) (lf 125906229469349) (lf 125906229469349)) (lf 1026932878448541828) (lf 7584161893) (lf 3326235)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 16644751446) (lf 11342766245) (lf 11342766245)) (lf 1794253) (lf 15906726115)) (node (node (lf 14026940553) (lf 3490145) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 102762974726248130400518164) (lf 8855513644349823500462)) (node (node (lf 10330573015638421438472) (lf 12214255623) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16711688373) (lf 53332555767837) (lf 17114783959)) (node (node (lf 53328528777233) (lf 13893009460) (lf 53328528777233) (lf 53328528777233)) (lf 106115691372719) (lf 15772442787) (lf 70926889525345))) (node (node (node (lf 13221798021) (lf 3309885) (lf 13221798021) (lf 13221798021)) (node (lf 96218878664867) (lf 138553901154406) (lf 96218878664867) (lf 96218878664867)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 12013723795) (lf 3539303) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 8191327264458147414166) (lf 1085498367919390896)) (node (node (lf 102815008776339) (lf 2031751) (lf 102815008776339) (lf 102815008776339)) (lf 7010609527555859234970) (lf 69825498701855) (lf 8255266875)) (node (node (lf 2886000675) (lf 125356540198966) (lf 2886000675) (lf 2886000675)) (lf 12953559217) (lf 130307766132933) (lf 3482023))) (node (node (node (lf 756688309476966532) (lf 3260747) (lf 756688309476966532) (lf 756688309476966532)) (lf 59926672416805) (lf 7584096337) (lf 132507057823949)) (node (node (lf 117108257235091) (lf 3539313) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 123709622509781) (lf 811059)) (node (node (lf 103914654638229) (lf 13892812828) (lf 103914654638229) (lf 103914654638229)) (lf 11658900734477227884572) (lf 8265145767599913156766) (lf 114852675792889672658419772)) (node (node (lf 29140078338053) (lf 15033958496) (lf 29140078338053) (lf 29140078338053)) (lf 6778626117) (lf 131407277777095) (lf 3358995))) (node (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 5839151123) (lf 69826572574823)) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (lf 99517816152213) (lf 6241869851) (lf 8389566517)) (node (node (lf 86441664369572614550798358) (lf 14362673238) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298010295745849426076) (lf 1013431976446263456) (lf 115457138711704186634616894)) (node (node (lf 125906229436549) (lf 2031811) (lf 125906229436549) (lf 125906229436549)) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 15637749897) (lf 126458870415456) (lf 15637749897) (lf 15637749897)) (lf 1925339) (lf 15772442795)) (node (node (lf 7674638256168252833928) (lf 3342691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695672337) (lf 118761551708308) (lf 62129856946257)) (node (node (lf 7969714099905612644488) (lf 1572999) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711688345) (lf 68725718556749) (lf 16577650871)) (node (node (lf 123705863954589) (lf 126455917625396) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117023) (lf 59930162520101) (lf 3187075))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 139654083887216) (lf 129205167038635) (lf 129205167038635)) (lf 663631) (lf 68726792429645)) (node (node (lf 15944596496403) (lf 3457387) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 9076798001593970114710) (lf 1007733)) (node (node (lf 981871590655615122) (lf 100065759117336) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224218816401005428890) (lf 105784551419033653416149022) (lf 16980599003)) (node (node (lf 11208532131) (lf 139650191573046) (lf 11208532131) (lf 11208532131)) (lf 869299194305052832) (lf 1062977070778040484) (lf 3547567))) (node (node (node (lf 24740957888517) (lf 3457357) (lf 24740957888517) (lf 24740957888517)) (lf 130303739125925) (lf 132506252353741) (lf 132507057627309)) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 123709622509721) (lf 2023651)) (node (node (lf 846764701413228684) (lf 16644276252) (lf 846764701413228684) (lf 846764701413228684)) (lf 103916399599773) (lf 70925010329693) (lf 114852675792886373586534460)) (node (node (lf 10773348923200854310916) (lf 2031808) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6778560517) (lf 8781695141208057757862) (lf 3424537))) (node (node (node (lf 2214731785) (lf 3359067) (lf 2214731785) (lf 2214731785)) (lf 4228243499) (lf 14295916691) (lf 110620845065368920025317422)) (node (node (lf 118209782161559) (lf 3441023) (lf 118209782161559) (lf 118209782161559)) (lf 34638307581975) (lf 14967070875) (lf 2023543)) (node (node (lf 14966595743) (lf 16107503728) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 1859683) (lf 140204578824415)) (node (node (lf 8412526040113556504708) (lf 15302516836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294601) (lf 132506789388457) (lf 3309861)))) (node (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 139653010145376) (lf 32438747504683) (lf 32438747504683)) (lf 6241755205) (lf 62129722712165)) (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 1761367) (lf 111225898279995991998988336)) (node (node (lf 50031738724379) (lf 14228185172) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 105180088500219139439820828) (lf 2056315)) (node (node (lf 123705863938193) (lf 102266795671606) (lf 123705863938193) (lf 123705863938193)) (lf 140200551866543) (lf 59930162274341) (lf 3260675))) (node (node (node (lf 1368199) (lf 3375433) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 1712335) (lf 110016382146554406048989228)) (node (node (lf 15944596496389) (lf 3309935) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 48934106603545) (lf 1007735)) (node (node (lf 51129505521685) (lf 117657945423896) (lf 51129505521685) (lf 51129505521685)) (lf 33539064504349) (lf 140202833862875) (lf 17114816699)) (node (node (lf 11476983971) (lf 13893058618) (lf 11476983971) (lf 11476983971)) (lf 680003) (lf 1062977070777794724) (lf 3211535))) (node (node (node (lf 95118293082253) (lf 3375445) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 1080987069898670284) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (lf 33538661834789) (lf 136904298930329) (lf 2056403)) (node (node (lf 2214846487) (lf 12215189558) (lf 2214846487) (lf 2214846487)) (lf 139101174472885) (lf 106389051217826615441096736) (lf 16980590780)) (node (node (lf 125905692565667) (lf 14228676692) (lf 125905692565667) (lf 125905692565667)) (lf 117111747289221) (lf 1908841) (lf 3162395))) (node (node (node (lf 5436088337) (lf 3244383) (lf 5436088337) (lf 5436088337)) (lf 7449600047) (lf 1744981) (lf 140203907735783)) (node (node (lf 7896026205551422750854) (lf 3211649) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437512784544503578646) (lf 53332555817045) (lf 7986798679)) (node (node (lf 12819095703) (lf 102266124582956) (lf 12819095703) (lf 12819095703)) (lf 69823216672815) (lf 7181492323) (lf 1148555360443678910)) (node (node (lf 10846928735012479320070) (lf 16913129596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7046995977) (lf 1117024664621465768) (lf 3195179))))) (node (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 123159664394326) (lf 127005875298467) (lf 127005875298467)) (lf 745549) (lf 7181459499)) (node (node (lf 14026940557) (lf 3408225) (lf 14026940557) (lf 14026940557)) (lf 16040452267) (lf 102762974726248130400632852) (lf 140203773485231)) (node (node (lf 10330573015638421454868) (lf 1376263) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12282306713) (lf 68725718605853) (lf 16712130775)) (node (node (lf 53328528793625) (lf 100067638165556) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405487) (lf 15369789603) (lf 70927023841393))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 139653278580836) (lf 58827831894059) (lf 58827831894059)) (lf 14027432133) (lf 68726792478765)) (node (node (lf 12013707411) (lf 3424615) (lf 12013707411) (lf 12013707411)) (lf 97318390276241) (lf 119311441748167) (lf 1085498367919587536)) (node (node (lf 102814874558611) (lf 16107044871) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 69825498701915) (lf 8523833451)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (lf 12953575613) (lf 107598678076771388835266596) (lf 3375365))) (node (node (node (lf 1677860873) (lf 3162443) (lf 1677860873) (lf 1677860873)) (lf 33538124898341) (lf 7583965261) (lf 130307900350637)) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 53332287332377) (lf 1007699)) (node (node (lf 85837127663781805736230924) (lf 100066027552796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810925) (lf 140202699612375) (lf 68727731888189)) (node (node (lf 1351717) (lf 1695936) (lf 1351717) (lf 1351717)) (lf 1859779) (lf 108203214755541699262988326) (lf 3440913))) (node (node (node (lf 918820095555379332) (lf 3539285) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709974640019669132) (lf 6107603027) (lf 1957999)) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (lf 11363716796102272647188) (lf 1794139) (lf 1126035161941164210)) (node (node (lf 4228112407) (lf 1376335) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 123710025179345) (lf 69826438225983)) (node (node (lf 125905424130181) (lf 16107044931) (lf 125905424130181) (lf 125905424130181)) (lf 1026937276495052932) (lf 132506789404901) (lf 3490077)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 138552827412566) (lf 11879653543) (lf 11879653543)) (lf 1925325) (lf 15906726059)) (node (node (lf 11879587985) (lf 3514795) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 119311307530437) (lf 9372026984762365821102)) (node (node (lf 88520954929301) (lf 12214919222) (lf 88520954929301) (lf 88520954929301)) (lf 16711590057) (lf 68725987057741) (lf 17114783927)) (node (node (lf 53328528744465) (lf 116560312827956) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372703) (lf 8634112179769926238370) (lf 1729453183866896480))) (node (node (node (lf 7231862348606289805445) (lf 3326269) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 13758931085) (lf 68727060930637)) (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 9076798002144061571222) (lf 1085498367650955440)) (node (node (lf 120407194820755) (lf 16912539772) (lf 120407194820755) (lf 120407194820755)) (lf 9224227824150620029098) (lf 69825364451415) (lf 8255135803)) (node (node (lf 6644097059) (lf 126456051843126) (lf 6644097059) (lf 6644097059)) (lf 12953559201) (lf 130307766132901) (lf 3490053))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (lf 90673421238057828838834188) (lf 6510223377) (lf 132507057823917)) (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 136903762043093) (lf 679987)) (node (node (lf 6936696433977169445004) (lf 117658213859356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187757) (lf 9371954918371161129118) (lf 114852675792889672658288700)) (node (node (lf 55528894341157) (lf 15302393956) (lf 55528894341157) (lf 55528894341157)) (lf 5167947781) (lf 131407143297191) (lf 3522835))) (node (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 102157552558725185994768402) (lf 62129856897071)) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 6376087635) (lf 7852564565)) (node (node (lf 10805829787) (lf 15033761888) (lf 10805829787) (lf 10805829787)) (lf 9298023808193998979228) (lf 123709958062240) (lf 115457138711704186097745982)) (node (node (lf 6641602578041397330052) (lf 16912449603) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 963883583311200390) (lf 132506789404841) (lf 3359011)))) (node (node (node (node (lf 873787397950718084) (lf 3408183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 131956428636256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1053962173398220994) (lf 16846250155)) (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (lf 1369121227842879504) (lf 972894631594852500) (lf 111225898279995991999184976)) (node (node (lf 1269787) (lf 1105987) (lf 1269787) (lf 1269787)) (lf 16711491737) (lf 51132995575837) (lf 16712130777)) (node (node (lf 123708011454623) (lf 131953475846196) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309487) (lf 55531981545509) (lf 3195139))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 16913465468) (lf 102816082649251) (lf 102816082649251)) (lf 647239) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607889) (lf 1777753) (lf 958563)) (node (node (lf 981886983952621714) (lf 12886147096) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 105785658228184424664121374) (lf 16980598971)) (node (node (lf 11476967587) (lf 12886425658) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 8707908163813707907236) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 3227987) (lf 42334217805837) (lf 42334217805837)) (lf 130303739125901) (lf 123709085556881) (lf 139104127590605)) (node (node (lf 117108257235077) (lf 3539315) (lf 117108257235077) (lf 117108257235077)) (lf 12550824083) (lf 136904298930389) (lf 2023635)) (node (node (lf 846763051944411276) (lf 139648446742556) (lf 846763051944411276) (lf 846763051944411276)) (lf 139100906021037) (lf 53332690051105) (lf 139105067180221)) (node (node (lf 95119098552483) (lf 16913006716) (lf 95119098552483) (lf 95119098552483)) (lf 55531042086981) (lf 9076843046387410583718) (lf 3473689))) (node (node (node (lf 3288473609) (lf 3178845) (lf 3288473609) (lf 3288473609)) (lf 7449468971) (lf 14698602707) (lf 110621361578709332567638062)) (node (node (lf 100615985488019) (lf 3473791) (lf 100615985488019) (lf 100615985488019)) (lf 65425170161703) (lf 14698569883) (lf 8523800679)) (node (node (lf 10671579287) (lf 2031784) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 6913040483) (lf 140204578824383)) (node (node (lf 1368103) (lf 16107823216) (lf 1368103) (lf 1368103)) (lf 7047012361) (lf 136904835899561) (lf 3211559)))) (node (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 126459138850916) (lf 58827026571307) (lf 58827026571307)) (lf 7315497029) (lf 68727060930667)) (node (node (lf 5570224147) (lf 3506533) (lf 5570224147) (lf 5570224147)) (lf 106114751783081) (lf 103367511432038939215151174) (lf 111225898279995991730552880)) (node (node (lf 10404368998033204142098) (lf 14362001415) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550665770) (lf 105181121531399715726917660) (lf 8523849851)) (node (node (lf 123708011454621) (lf 12886392886) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866527) (lf 107598678076773038304280644) (lf 3285391))) (node (node (node (lf 1630343) (lf 3408201) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 1695943) (lf 132507057873125)) (node (node (lf 29139004497941) (lf 3342703) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 6510288983) (lf 974947)) (node (node (lf 51129505521677) (lf 131951596797976) (lf 51129505521677) (lf 51129505521677)) (lf 68723570860085) (lf 123710025195679) (lf 16846250171)) (node (node (lf 12013854883) (lf 16644522042) (lf 12013854883) (lf 12013854883)) (lf 811075) (lf 1892455) (lf 3244303))) (node (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (lf 6936768500368374268044) (lf 1008921229322190992) (lf 9298240007368016167116)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 1008925627905638552) (lf 2056371)) (node (node (lf 4228128799) (lf 12483625018) (lf 4228128799) (lf 4228128799)) (lf 106115557073053) (lf 106390194929471084095537184) (lf 139105000063164)) (node (node (lf 125906229436579) (lf 14362894422) (lf 125906229436579) (lf 125906229436579)) (lf 125907840311429) (lf 62129454243941) (lf 3195163))) (node (node (node (lf 5436219409) (lf 3277151) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 51132995625029) (lf 132507192058031)) (node (node (lf 1253401) (lf 3244417) (lf 1253401) (lf 1253401)) (lf 11437512780695877238806) (lf 68725987057755) (lf 7986798647)) (node (node (lf 14966579351) (lf 12886310956) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 6913024035) (lf 1148555360443547838)) (node (node (lf 10847144907794593103878) (lf 125358553464916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12101532535098593296452) (lf 1925227) (lf 3244331))))) (node (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 125358687682646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12175328519692063703106) (lf 109412288176133265261609002)) (node (node (lf 10805715081) (lf 3440993) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 102762974708232082422267924) (lf 140203773452463)) (node (node (lf 10330573011789929414664) (lf 1376391) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16711606441) (lf 53332555767885) (lf 16712130743)) (node (node (lf 18143888220177) (lf 12886376500) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405471) (lf 15772475619) (lf 70927023841377))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833058) (lf 131956831289446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15906513101) (lf 68727060930661)) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (lf 132503030833321) (lf 122610110881991) (lf 1085498367919587504)) (node (node (lf 120407060603027) (lf 16107233392) (lf 120407060603027) (lf 120407060603027)) (lf 138001528610971) (lf 69825498701911) (lf 8523833435)) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (lf 12953575601) (lf 107598678076773038304034852) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 92918464454789) (lf 92918464454789)) (lf 59926403964965) (lf 62128917192781) (lf 139104127639725)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 5973385241) (lf 1007667)) (node (node (lf 88521223397525) (lf 12886179868) (lf 88521223397525) (lf 88521223397525)) (lf 68723570810909) (lf 140202699612319) (lf 68726792364093)) (node (node (lf 29140078338083) (lf 14228652116) (lf 29140078338083) (lf 29140078338083)) (lf 1613893) (lf 108203214782563297027211302) (lf 3457297))) (node (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 5704933395) (lf 62129856929895)) (node (node (lf 30238247673875) (lf 3473789) (lf 30238247673875) (lf 30238247673875)) (lf 93091568025196665124454420) (lf 6376104027) (lf 8389566565)) (node (node (lf 6375596055) (lf 1695912) (lf 6375596055) (lf 6375596055)) (lf 139100905906333) (lf 123710025113761) (lf 115457138711704186634747998)) (node (node (lf 99517413499013) (lf 16107724912) (lf 99517413499013) (lf 99517413499013)) (lf 1630279) (lf 136904835916005) (lf 3522847)))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 139652339056726) (lf 15637749925) (lf 15637749925)) (lf 1794243) (lf 16040943843)) (node (node (lf 14027071633) (lf 3539297) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 119311307415701) (lf 9372022478413690945710)) (node (node (lf 10268876937) (lf 12483354682) (lf 10268876937) (lf 10268876937)) (lf 12953395353) (lf 53332555702301) (lf 16577781975)) (node (node (lf 10625756950164884652048) (lf 117659824472116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 140200686117047) (lf 1876069) (lf 1729453183732678752))) (node (node (node (lf 73735) (lf 3277119) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 16644964464) (lf 102815948431523) (lf 102815948431523)) (lf 15906480269) (lf 68727060930605)) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 9076770979996205891734) (lf 1085497268139327664)) (node (node (lf 120409073868947) (lf 17046757502) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 52232909938719) (lf 17114833147)) (node (node (lf 6644129827) (lf 16644489270) (lf 6644129827) (lf 6644129827)) (lf 106115557105825) (lf 130307497435301) (lf 3514795))) (node (node (node (lf 24740152582149) (lf 3342667) (lf 24740152582149) (lf 24740152582149)) (lf 90673421238059478307602444) (lf 7583965201) (lf 139104396091597)) (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 119311441764505) (lf 111830139851395718072385586)) (node (node (lf 720662262378037388) (lf 126454307012636) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115557187741) (lf 9371950412022486253726) (lf 114852675792889672121417788)) (node (node (lf 55528357404677) (lf 15436611686) (lf 55528357404677) (lf 55528357404677)) (lf 6778691653) (lf 9076870068535266394310) (lf 3375385))) (node (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 14430150867) (lf 69826572574767)) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 6376087579) (lf 7852564533)) (node (node (lf 10805829783) (lf 15302197348) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 123709957996704) (lf 115457138711701987074490430)) (node (node (lf 8412490009117514285188) (lf 16913031292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1035941177349128326) (lf 136904835915945) (lf 3178789)))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 16644833376) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 9224444023324234498218)) (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 117112082825364) (lf 111225898279995991999184944)) (node (node (lf 32437673631771) (lf 1597575) (lf 32437673631771) (lf 32437673631771)) (lf 864791196094234776) (lf 68725718556701) (lf 16712016089)) (node (node (lf 106113677893785) (lf 16644472884) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309471) (lf 57731139018789) (lf 3227907))) (node (node (node (lf 1122439) (lf 3227975) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 17047683198) (lf 129205167055019) (lf 129205167055019)) (lf 778319) (lf 59930162339885)) (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 53332287348821) (lf 958547)) (node (node (lf 1286173) (lf 13087473688) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 105785658223678075989245982) (lf 17114816747)) (node (node (lf 12013838499) (lf 12482797626) (lf 12013838499) (lf 12013838499)) (lf 565315) (lf 1044961022799544484) (lf 3195149))) (node (node (node (lf 9887797121270329483268) (lf 3277139) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103915728511141) (lf 132505178579089) (lf 139104127590573)) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (lf 6863008549520194945170) (lf 123709622493337) (lf 2023603)) (node (node (lf 846764701413179532) (lf 11544100908) (lf 846764701413179532) (lf 846764701413179532)) (lf 139100906021021) (lf 70925010313249) (lf 16980590828)) (node (node (lf 125905424130211) (lf 17047224446) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021381) (lf 9076870068535266164902) (lf 3490073))) (node (node (node (lf 5435957257) (lf 3277149) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 14430134419) (lf 132507192090855)) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579116744491030) (lf 16846119067) (lf 8523800663)) (node (node (lf 12819095707) (lf 16912810108) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 7181475939) (lf 140203773386943)) (node (node (lf 56628540137507) (lf 2031695) (lf 56628540137507) (lf 56628540137507)) (lf 5436383241) (lf 136905372803241) (lf 3227943)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3359035) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 32438613270563) (lf 131956697071716) (lf 32438613270563) (lf 32438613270563)) (lf 7315628109) (lf 62129722712109)) (node (node (lf 82814444134824463330082835) (lf 3539301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849705) (lf 103367511432038939215151126) (lf 111225898279994892218925104)) (node (node (lf 10404369013426501156891) (lf 14362402902) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 94905178124558541550665754) (lf 105181121517887267174711324) (lf 8389615723)) (node (node (lf 123708011454617) (lf 12214362166) (lf 123708011454617) (lf 123708011454617)) (lf 7084410014100092207262) (lf 107598678076773038304280612) (lf 3293443))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 1827023) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 3375473) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 53332287348761) (lf 974931)) (node (node (lf 85835946946058649289785356) (lf 16644243480) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33539064438813) (lf 140202833862871) (lf 16846119099)) (node (node (lf 12013887651) (lf 1572931) (lf 12013887651) (lf 12013887651)) (lf 1614019) (lf 61029942616103) (lf 3260687))) (node (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486564) (lf 1080978823360118928) (lf 8855504637150434525356)) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11363464594523139899412) (lf 1117012018962530456) (lf 1859795)) (node (node (lf 6375612447) (lf 1573032) (lf 6375612447) (lf 6375612447)) (lf 139101174472877) (lf 106390194929471084095471648) (lf 16980476092)) (node (node (lf 95119098552453) (lf 15301640259) (lf 95119098552453) (lf 95119098552453)) (lf 125908377182341) (lf 7047274597) (lf 3244315))) (node (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 51132995510293) (lf 140203907735727)) (node (node (lf 18143619768341) (lf 10200743943) (lf 18143619768341) (lf 18143619768341)) (lf 12819292311) (lf 53332555816989) (lf 7986667575)) (node (node (lf 14966841503) (lf 116559775957036) (lf 14966841503) (lf 14966841503)) (lf 11732412989545260630046) (lf 106993846205060452603936802) (lf 1148555359906676926)) (node (node (lf 96218610196643) (lf 126458065109076) (lf 96218610196643) (lf 96218610196643)) (lf 12101460473105837752328) (lf 7449976939) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236c3c8800097af09ac34b4bd581de041a5e9c7090cf6173a5e8c5e107d20ff424e886710752b562ae886b95aa21aa5e7c6d1179b193c3ab4a838de22a0a5e5ca6311bd2f261718bc794fa12125e2c5110e99213e427840696471ae45914a83898a03145e148098dd61314062850902162a0c4044bc382162a141714b5d8de22d725e0c2b905f92efe36a8490977b11342004aef867a2bba5ddc6e70d8e1b2c3a8889b9136167a5dccae10b392ede2f083d1176e17142e081f70cce29325dbc57b0afa29325dac6e90a1212125d9c6c509092ec615c8b4c975f03ac0738a5e96f30ae41724a69867a29a242ec3cf16f12026404885d175b0b945d5c6cd09092ea629084b2974f1ba43a88b2709092e963a58a9f0d3d2e8e07786ff05f52e862fa85b6973f0aa414c806e90070a544018068973b226c2ce4ae98312158a44dcae911351f4e3e988d9110e2e6e2648b7c97331b9c313874a8fb323643e947b38f661f623ddc7bb00d12e5e542810a972b10943574b9387d22e462ba85c0971f296c1734b8d92f228dc5c5c31113ad2e2636d8b8882231b6c2488111092d2e262b8842509212e1e0bc8134970b018c1324b838d92167a5c0c4270ebd2dfe2f285b296fb112c2b148499092101a5bdca8310b92de62ba859c96ef15540824b75879e178c2d34b6b8e5e2dac4eb4b73818e2dc62858b6696df18ac2cf4b6d8b461b242434b6789862d9a5b5c72f146e0c444bc4b69879e2b4a5b3c3cf09052d961b0875e96c70f1c2414b6186be1d7a5afc5e90b652d76062848696b70ac43574b598caa16ca5abc3d90b71212e43b879d880e1e744254b5580c6099a3ebc88d0fad1eae36c87568f4f202c40687a70f56239444d87510d86167a59fc5810bd22cfa5a9c03100660bf25a8c59f0d861d2a578c6e715e12d3e37880c505d1219e4778866969b1bac1a282e0905f1efc45c882e96970f642484b4988e2125a5a3c35b0eb52d160f283df0b6d2d0e2e6821484731cbc2c086810c8617443bd86170b660804101838903c208e25a0c6770b0e173a53fca7f103d2cfe0eb85b291db23b44778806853f0a7c0374b3d8db21dea59dc72f15e5211615a82a100dd1e4e3c98845080d2ce6228869e966f1c743a54b3585760cf41738b3394d61d2a598c8d911c92cbe304868d05160a141964b0b8ebe1d6c31f864f16152cb60bc84f30a991dbe06284c705c61b34243476d8ede1aec3b64b2b8e520c72594c6c10d8e1daa593c8e510bf236442f4b258df20dd417d4b238d8e1d323f2c7e500de04841cb832e8fcb08b43f24b218cd61a5258fc847080d1f961ca832c8f5f1ebc3f24b1d87360e740374b1b939a19244e84b198a7e1c2c3be4b1786ea275a3dac7b5103e0c7a58ac22f06652b8e1c28ae29627149c3b54b11852e01ba587c3570eb52c36397875a96171ccc20a4b0986c21d6a2afc4ef09d6157a583ca9911bd2c161c8839300dd2ad63c585090ac5228655a88a096071c0438c4a038de21bac5014b0194fa0b9a4fec9970de228024c8c9fd131a1bb44c84aff8b0216c257ec1d905dd2bee32b85b295f319242d94af788561d5a57ac72f0ead2bce33d877a93fb1bbc37889fc95e31c7431a874a95df1c8c3a643f18e061c141f84aed8da616ca575c6d1065d2ba646388e683ff075414b81ff04291c361c7870d0ef52b9e52d85a295cb097412f842f00c92b8e1c3806e95c3226c463886095bf09f40b8806e9003231c4004add853a01ba56dc8c1112f238c44b4ad98ca21d6256bc47109252b563d3888695a7118c2434ad18e1612b2565cac1159624d2567c3470a2e1d42566c1e104291f7646e87dc9547158c551885c95970c4449f498193020a8c15389d0930325f4158898095930c4c4ba4ac78cae1d623fdc8dd0ff5276e4ed8014958b2b04561c9750626257a560c31513730c3c4e9489991b22262487c9b9121e005255fc2b10d4d2af638185e70e312aee3b38a9911052ae62c285b6956f05e40994ab591de22fa559c3750ed52ac60828813902623bc3e74aaf80d2101c3dd88dd108d2ab636f848d0b6d2aae2f88718955310ac3af4aa789aa124a445c88d11152a962ae88e191c22a8e4718884954311bc2574a9f94ce230254eca99117d229646c88a4903b1ecc40e4a9b822a0c7a54cc8ef11d92a5e2c085e90ba12a560ba80a901ed2a4e479881791b2205a548c8f3151f23644354a8d88e21b92545c2e310231ecc4084a8988de12a2543c107150b2024541c8e30fa12a0630c874a94ff23bc46f4a7d90c6203a466c8cd0d9d29ee06c82ee94f3016c13347c390721e8e03487a30f8529de02d806e94eb0d14539c1cd05c106ee0dd820894e306540d0806e94df17c432685b294db0aec3a882e314d7292447248638f5e218a534c2bb05c5299e47188e094cb11e43724a6391de2282530c8ef102507be002800f03dd297e00080690f2a23743dd479980021e5e3cc879694bb167c52dc80d14b3231c44d4a5788ea12ca52ac03f051e0852529c2b905c52946471885c949f01ac036839e949b0004203879711ae2122525c35b0eb129263d3880a948f1c8c3a54a4588b20acc3564a4391c62022401c7b911b6200a520c353064a098a51fc19b032601ba245c35d033a0eca208c4110029120e24186b7091528f60fc866d0b8528ee223850f0ac5) (ReplayFast.packedGroup 6 0x179c2c089dd8b6e16cc215804893b71c0c2f587188f63014422687b082eb1be417c40fb92ca258452f40a982ea02a407d49c186a6016c12e49a18db6124a4c4c35314f122de11788b70025258e16a8c170021252615c88d705c624de5218814925b1cfc27c4927895612b438783ee9247160c372492185aa0b4c207491f857a0afc3cc491b922e098c48cc42d092d245e215849691a71cfc469832e872f04841cb832a922b0b341cc89098e760cb2483c0470125240e1a6829905522372480c577119923be36b8aea91c725bc313897291bb2b8c03781210655236e169833291b31b8c24b48d785720bea46ac2b905f1174e2e986d30bad234e097840e90e7004443948d18dc60b4c467c3bf092d1fbe5ec87990fde212431981d2918f098c12e86410c9a004c00481f0918b27141198009138a08bc11988b980222232459c6fd176d08e62f482388fcb0d4c3f248b18e462cd2417c6ff105d00564938014915f24b445848ad920222ba453c92b1159224648688a6911b244c448487f92122232439c91b13b521be48f887e90b3248c4394833920621ba345c92110b110f64838832882b1ccc34543e1923210521e0c03d07810ed648a83b4837710f41f0403b807606ea1f6c43d07d90fbe21e83ee87d710d41dc83ea882b245c20a401380261052004c009082900460088414802b279c00a48b193de0052457c937002922b64f58014914f268400a489193820052446c989002921fe4ee801490e7278c00a486f9292005242cc9e1002920ce4b18014881f103c00a43c1878200521dac3b500290f0e1e180148813102400a43bf877e00521e2c3c500291e8641987a0906320cc418482d906620b23f1c8330fc5101e43f840680d321fc034400190fe00023cdc8b90f3511b646b846c8fef235c3fb483791ae20da41ac8dd163d1e5646e87948f6f23743db47db91b61f6a0b5c83502d5027e41a809e803f20d400f484d91b2213241fc8d9107d1fb647187ec8f97238c3e5482191c620823d8c88d0f611e9644687a490af22344374843911a210a3e6c8c70f991f1646387c48f7b231c3de47a9918e1ea242ac8c71189214e46388a69083231c42047e791de1f9a278c8ef09e106c647781b08f8323bc3e046cf91a61b3a428c8d50d9d213646886ce8fdb233c36746079162181a3f3c8ad0c0d1f3645986068f9722bc3034537912214da278c87309e111b642a846c8f93216423647c790ae11b2211c85108451f164298422880f213420341b18fda06c20b5c7e702d5027e3e6809e8f831f2c04f407f8f8a01fa3dec7c700fd1ec63e4807e80d31f0403447ad8f7a01a200fc7b1003d1ea63d4801e8f4b1eb400f479f8f4a007a000c79f00011e6e3cd80008f431e840004bb787922eda577caef17f92f4637d8bd0975f00c45d74b6d8dda2db211cc70904711dbe378876e8fcb0b343f248478872211a597c6b117d92c2e1df8b0a888311045974b358dd62cd2417c4bb105d2dd63768b74947b1bf451e4a758dce29d2592c6eb17b92bbe1558bfe94d31c245f845b58bd216d2345c47109f119d63758aee8ce71bac534457f85822c920fdc03303f507f601981fc88db0eec2364537877a15fa29ac4390ce914ce21c867288bf10dc29b445d886e14ca1f8c4370a690fae01a83ea87c30f041f84049877e0f8201bc037009110ee21d845e88b710ec22e42818876116a07dc03901f503de01c80f681f300e407c41bb850206ea2a6c4410d15081e01d8206841300ec104443f887e15321f1c3bf07c50f961df83e48d131104344468d88821a322c6c3c50b19153e21f854e8a9710fc2a543ed87820fb2347c4410d1d0fbe1e083ee809700dc0254be5850a2f92596c43f16592a5601c8a94985b19ac2ba85c2985714fc2b6482f88c603bc24f47bf8f7e01a2258c51709610dfe417837e9853080c14647958f2a0002118c23104bd309e08780928f0714843c14827906a209a612c31f15bf201c40fc8ef103d02360468ade984723943a84c218d96167a3c8c00103a61e4446d87ee983f0a9403748cd91de233260ec2ad053601ba449c0010afe1e844198892983708bc19648b78e7a0cb23cbc11d00021e5c3ef4847880e19cc42388dd116d306629084a897572eac1714c178e7a08cc1964c158cf21dea608c64d0b75303639e86090c1a30443bd4bfd869e30345fe4c13837a1b92608c6d70659303e298852d155d303639d8389069e0a84422812106560cbc36b82d317ca1dea605c67b0d4d1ee603487b911b61fa2604c70f152d301e32681e10b752fae036806b074512c63758347018e2faa255c4ab0daa12c2602c71d0e991fc646e87f0967b0e04417c82f00d11efe45c87be866319ec59e8bd286570cc436e832a9807194c3554c018e3a1daa5ffc34d17fb0e241d94bfb83020eca5fcc6790c821aaa5fbcb0500de0a641d94bbb8c3216ea2dac1e10b0216d2405c46309090e3638e880a87170e341c5806e8f4f2eec3d382e095bb07344b742af855e2b723c0c0b105c51dfe3c086d10efd2fd623184a097e7112c34f4bf184061a1c2e84bef8b02173a5f6c6c10d7e2f225f5c80b05c52fa633d8778966316045e9480b90162cc43a64be781ca14842564be58c2208ea5f1c1e50b652f860ea822f04b92f7e11781c297bb0aec19e82e697b711a4291849c97b3)) (q (ReplayFast.packedGroup 6 0x112c2f080e28baf17bc2eb4cd399a6100a5d2c6270bc62e925e5c62717262f2c59b4d418bc20fa42004d3f8e9223842ac4b918bba1bd43358b90985b17746164b938dee19ac5c94ab98be22ae2685cd0b094534f63ae86d90b6534ee2c285b70b6619540244d3988961582558cab111ad34de25784a902fa028407b4b139036205c42b88f3162534d62c0840d0c8634ce62b8d239a4616c2696c7251a5934c61fe85c114c620ea63fc61b18fd34be23784909a5b1c9c55744358a4e30e421a83cb07f934ae36485c09a531c9c3b34bdd88a22f72693c0ef097e2e8c366849e84ff17c42d884250d5e1a9413f868e9627127c3628b129a4b0f9c2514d2380560122690c2b9018a2ddc60b497b87d21702487c90f12f5228645085c09643170445488a510ae23cc24e86c519bd038e3c48b2081bf037c00280e29a3f133438c482b90560d2a68ec857101d346e06289489a332b842404d1782e6153a68ac8cd100d344e24f8c5d0209344618889b49a1f1c0439786e49a1b06240824b0b8c921d6458586d90b61342e42b88a89a1316042ea4d0781ca14844934d058dc6124a681cb6b19452be62f98af89a03131415c86e9018a2ed467fca7d05c533f638284cd151133ee14382890ef533e637781d105c9306e1698c1a99ef0b54092832e99ab2e8c66a882e853f0acc14f4cf58e3217ac1f74cf392ee0c444ea476f948629443b74cf182de03da677c853103133b62488ceb892633a601483e299cf114c2b8452f88d211ac52642d18942128c23587990a5d0b3e16782d1077d14be424852f0f590b0e16182c50f29300e156845718052b562628ad5105d33963b38a9d953a1a52671cb37153e1a5a670c2ab06ba0eca66fc6f70a4e1d9a66ec74b153e1a524ccc4c3090631ac1e48aae93271bdc37d89991662264a66dc7030baa173c66cc289040d335e38284d10e312dee2438b7b020d180618f809b063a0c7c300811d0fc6213a3e1c6fd098e118c1f480ef0f860bf266ac85710352aee55d855895a712ec5694a798dd213142848a790e91334e4208860901712ec4054ab5898a11440c68ab499a30dd41608c5915262e8a667c4c5176933361b983710f5929e6472885f09050aa61548a789997119c2434cc98592119c3f64cc784de211a662c5770b39329e16080eb194d330e36485c4998319e439b8778997f21242bc8798990f20d464d8c87155d0c8e1608322997b0cf44c348b586ea1da2191c375064518ee31d840711691f763ee811c997706140758108909719a43b4451b9096146a65cc161063d32de3168748996b2d4c4854cb3886610e434a4b638c321d1c5b185b89923318c6488aae996311d43724caf808a042a656c11d063d32ae29f856e8863018c2184ca984ee0bf2653c37305f532166368c850c5220d24fdc6290c36166c42787a108ce02dc24348af93f6004c0048011115d3296290876a994719243ab4ca18e621ccc61749f58e621ccc345c9f50d15327e617864f13a127d6324865513e727d4009800900220052345ca1f13e6193c00980090d1522e645c897c993b0aec60b4c9b86fa0dec3dd4c9999160b044cf4c9787860f14372482b800220aa64ac41d0905323e41a8877890a106c243451d8f3a21dc28e45038f2a1fd2278c4650236140c64784f0992711944664c9187760edc2434c8f88ca139c242415f82ba057c3b547b98f72063a646c439086e1d9a645c3bb077a23321bcc7290a560de2644c72906ee321e3378768990b31b42d383d5106931ee4b38c7a990719942e84c81896a121c241846312d61344285896c98ff18a44244c7d8606257a63dc0090026004421e4c7986c2250a63bc00701c131d642a880c98e71484638c66b0dea1d9a637c0a301c131b630d85770b3d31ae23284fb090931a6334861b0d2d0de61bc876a98cf045429084f898cb1cc4321875c985f27146174833801220ca631c031005e041a41ec8971079318644f85a298631954321898b931630c262fc0e5020d268e4d18013001200444484c5d90ce1f3a62dc4c5017e142c2424c598e522c4a62bc5810bce16ca62ac7291899314e2e785d505121a32628c76715221272627c4fb0a0e213a589c6f71625313637a866b0ed1312e22d808504c12dde0778463098a201c40788670fae218c5bb4c498aea17125bbc82f16ee1212623c9f90ebe18fc32789eb188b1ccc3ad4c4386be3106328875e93d700244f54c3f926e0b92575c9f915d530f630c875e95d72cd45754c3b80d21efc3ff87e1045204741914c398a4a14ac5574c37843e15f40d847c188ce039c3e049f187a21ea2439c9f106be2cd4439468b80221a2a61ac467090930ce4c5875f0eb618fc32787331863004c008800910fd30be00980110012223245cc75b0e661d7c32d8647138a2cd400988b893772a4c3b4490f9376243a60bc6f1018a0b8a5fec62b16e92fc636c877897db21043ea490f966a243a5eec447155d2f663018bb780021ffc1144b358eb61d7c39887330cb6002258fc22314992bae3ad875f0e621ccc32d89ea921f1d6c3af87310e66196c0098011121d20ce0098011106521ce3ad875f0e621ccc32d801310e5297e43e845c93df2e8c417836f0a421df24f5c0130022229a4f3c21b14bd204e08388130afd278e1e884828f87206c42b84a0886b10d43e183ea93c3) (ReplayFast.packedGroup 6 0x1c0c699427f8c9609fa67ac0451ba5334e2618cd2991b06ec67a47c1816e1f02469c00b11a527ee2378db08b3316644fd4c87991a321a4ccc4c31ad11226244899891670edc4594ddd8df637e2661c6ff1985373e3848dce990b1bb46424dd38992381a6d2c3b71bb92eb63788bac9b3b1afc6d24d0b8982342a669c5e319a536663768d989a8b1ba46ce4bdd88723512219c43317b92e963738ba48a4710dc2914d278dfe349a5e3c6e9178d346e3788d1a981f10dc6074ce38f0a338a278c72d09e130e621b8c389a571bec6954dc98f0a37226c1c4c11ba52a8e2638aa29a7717946c14d21800e34ea296c7270a591ec63788d208a5f0eec297418b83161ec246ec34f11b903ee48280fa916f0b4c45b4dd18dd637426d5c5e91b552e4e2ee8b929abb12e46ae4b558ca62d52198c70906612ed62628bb499eb00f467a4c37858e30da3e0c2c50f81234616a88d08463191411848d38e7e234a42ec5df10b92dfe2c08b7e8baf1c0c2eb4e0f8bd62c0a154c35d055136263248d8893d727e44f541bb807a06ea1f7c03d07dd08c60ed82309c1b1b4436982830516185a61fc2b90de2031461f82fc9c172e8c40e88509c131e646664d69900e203c5318843116635a2703c44d031a10045f681089c0b08cc19945358c4614d2701c6470eb138063c5874e9bff03bc25f8d0c9ad3112c2f083fc99870bf46b488190942214c6614dfd94d61d3a6fdc6ef07a607442d14df79bee1c044bc4df987d2130408287cf0fa2219c52184a10d6e0b8a6fbc7011715263e590898e9b8b28042378a0a8d7315d42ef859e85d3149c66a42df85be1ae417448d3825e0b5400780050826234c6e283329beb17841f48d2b90ce298c69584a09be7035c4534d3f879e121a43fc0d7019a21fa684c5e91a1110d62f1844b09921e2438e86270e9234fc47288e711d214ac41f885511161a542b186690cde063421a4df18f121c74313850d09fa3514672497f914a23cc62a487390e625fa2cdc1c90b3537be59089ce9bdb18ac6dd8adb01c534ce2c085cf18a610343048d3287db00f41f64deb878e186453c4de9911634e26ddc6ef039a18ac6dd4b218bc219ac3c48b20954706242858aa31bcf02fc5b84de5960e3152570cae116e9378e2c482010ba131262ef8c489bc30d4c092815490d721ac2514d9b8dce366c6a84ddf889a100a6eec3cb07a629326e9c5750bbe0f3c3768d5d1ba6168a6edc3cf0dda168a6ecc03700da291422c868f0c121aba6ebc78b1395375625086cf90ae1b3a303c6670446181a669c3cf0896334c5b34dd390ae22725c7c62b039a2e3c6dd4d0b8dfa0fa40778d0b0b812386264844b0f1623826e8c345039a0b9a6e7cbd30cf60fb425387789143228434a485d8dda2172470c1890a22158c470874e9b9b07844be47538dbe125a3a7c7530d661d3a6e5c37518b13726373862719c5371e1ba8c549b8b0a0c11d4dc3872219fc3bd4dc18dce189c6dd4dbf8df2326c3dd8dbd8a561daa6ddc5750bba167a6dcc6570b7530b637a8c2c9b6f1bd433588df14c615d42ee85c289130eec1db84889b6b1efc3f08aaf023a1cac18f4db38182010c0854db18996124a6d7c53b0e721df2610cc2105cd286e28b880a942b286c50c8785142907c6002800f03e124e606380bd1271307e13e8c1e9b5b0d1c4ea4bc58e3a2f126d5c58103ca075c1e085d4929702f41714833929620ca628c6c50ecd2c861f486f7097a149c59086c30d923142612c2bb0e4630945a64da993f2190c32a89ea9b4f27e4327863f13d5369623086c5194a13e2143c283050e070a658c7390e1632c26d1c33f063d367e0098d9e9b4311e405184f897931bc45e44d9f802200241f082d7192d36765d9874886c70d8c53d4d9b8e3e18843a54d99890e1b242ce459b8b3627ec23284868abb13fc292855c9b2f21243e38725119936562258558997f15dc65f4d918e1236426a9c5051aa5364e27f85250ab1364634383910ef5363e249849101620f1c57382e89b1b09bc13585c296771c2459d4d8b83921e626c4c5e515fd36160cc8d849b0f19dc2c385d096ab0a9c5aa4d85832201ba6c1c5810c9a07842d9407580ea01dc34f4b318bca2cc2688c67b0e121de40bf877a937b26f44aecd1112b9360615386a69aff069c1704d7d88de13342494d7b8e3e18943a54a87897603bc15c80c5150e305a6bcc06d006d35de1f484a29aeb21e41f84d7382fa03da6b8c2ab0c9a16c42d986af03d210940244d6f94c2298c17e85c501ca0f9c2574d6d87a2121a6b5c6fd01de13041f48d6909421b3436482fd19de17126b4c6fd10e221b440e885305fa1b2c2e2417b8a7e12a425586db08ee03dc0bd877c9acf1314284855c9acb0bf46b1c6cd0941358623784cd0e0a357e69b84929abb1bf407783e917e9356e05b80c30f2926ee37c85d50b9e07d433289bb11a9356606984989aaf2a64626483d8b3a20f41fe4d4f8e422f6c6a7874c9aab13f46a9c7210e9935463a6874b083e13f44244a9f8e922a7c0714d4f94ce21a2291c5290a462aba6a6c7bb0f5a1e5448f80b505c5352e61082e0978f03145e388eb11ca204442f8baa978f0314591874d182e1b145e34d498f0a2cda296c4690a5a1bdc33583e918a1351e30e871f0e9535163378669155d2ed623180c517692a96552874c9a87))) (q (q (ReplayFast.packedGroup 6 0x109c0ec868901262b8c0cc8157072e0382049c22f06a6096c006890304ba07640d9826504c6109c0258007001e0a3446e8d850126055c08780e0811b0d4c006825b060a22dc046895f03fe04840a948b797c2257a182c353045e096c1958121060909961178353001a001c58a801311b6048412d826504c6240c182c1ff12bd09961a9825b045e00340038b150026236c09081ff116e0dbc182826505a624544b7895f120624240cb825d12f225c40e2871d0f0a37046ab8894922b00340038b15002619041a9825b045e236c09081ff12e51f964068a4914b223945a84197845e096c1a9800d000e012c140890304ba07640cb800f12ea0c4c07081568c2f38ec49943978766309c571419786a600340038b15045e240c140825b04ba0764463826500960b4c48483050e8606740cb8d85070a306c38d839712da264412e81c504c618644b48959126217e60628509098a1d2447588e51022217c5d643979caa0e5c5194441950a04121cbc7430f162852182c353001a001c58a825b060a396c1cb8be112ed0e5e003800d162a08bc1828e5b12062752182c353001a08bc12d826312060c144ea439594c62a645c88c7107ce30621b1c73d0e761a32193cbe70ed50c161a982ff8e6a1d62143c0c5127d096e0068007162a0d4c031825b116d0a061008e1483ff00345f082a5162102a6131825d0c3207142cf404b845e0d4c0548c1b001a001c58a88b70db6012c14081ff12350a060258353045e0cac0a389d3045e0d4c1958121001a2e7c1d941ff9206274a054c25b06a6003405481ff02ee0a0460f8be08503012c4ba4113944228bc3138a3481530034025808d050225d2044c7350eb5012e117835305a6003402584d514ee1b7c36d832d0666096c0bb808903aa2f84152828700dd02261a9800d000e2c5411782d30096135453b86db065a096c1328363072e1b7c1938e59022602a4044426583b606e4132411387360e6451f815701a60e2418b40a985a608bc196833302ee00342a780a9011a09f42b5809100dd02a611782d304c609740d9839481131354054404b864e39641698363045e00340038b1506a6012c06984d914ee1b7c36d832d0666096c0bb8397060a0224131825d037206cc089838912bd044e26c8395015317e438c408982ee023413e806f0112044c17f80a8860b096c1178353001a2f8418282a5163a2e121cbc2d3045e0d4c196833302ee096c0068007162a307414088c680970b4c1b1822f001a001c58a8353009622dc195806302420e5c60e8be1118d0e5e1a9800d000e2c5402588b718361b6472c8327045e0cac36d8121072e1cec39e84408b17076c32c8b5688830fb44e48def18a617bc4af4397973e246c0a383b2809708bc006825b0096023413e890303fe05dc03782a512bd0c9e23784cd14ed07fe1a981528373191472b417185722e8a025c25b1cb20b4c1b1822f001a001c58a835303fe0a04025826304ba231c2d681b3037217e41cb801302e2109c03680931b0a257a0b8cae3163a0e54193815302e2068a1cac6e508820e521cbc73d0c121b941cac5d908de0fb212dc22f001a001c58a835305a6018c02d801315c62c742c588db0e7a05dc3f283a1050e0a2c12d8616850308bc0068007162a0d4c16981d517c2270403180130b16236c143839483ff08bc0068007162a0d4c14081d517c227040318037002607fc46d839582ee01ba140ce5905a60d8c117800d000e2c541a98281122a0e5c1c1839500de016c4e088c7036606e438c84cd07da17544e48def939627446f789d68503001c02582d306c608bc0068b1506a60c5c1d48ae300b6098c46382810125396e32d864700250a0621382809cb31b5438a8a76918f098c32988c686c707641b14e578cb2004a5c2c27d170939563c38a14970b240c1d04a77845e00340038b1506a60b4c72a8b8503b61614143849107b2004c32288db04ca05dc53b4b859caa1244117835305a6003400383e3085610b45c282630372023413e890302a60c9c0bb86e50e0e1c041d04e55845e00340038b1506a622dc1958063024212442158b8504c607545cf895e9ca7296c16f4e518d621aec3a54e4f82a20554041806682eb0dd40ba4c7992da25dc2858c7896471bac5218a6716460b8a726ca8505bd2c561a981290e7e248458a4bf786ba054c02d8bf68b37031467c859b05c930d60628484816f02dc61a46938e4e14943b386930ab124261c489089c9736140a38e49870a0caa723c5f10b761abc212845a9c8b00940334e438e76370a720c6ad084e1a9a71fc3ef096530961a081cd184938f65b5875a9c770c4c4d74e398a122c9271bc509090538d602f82669c671dac13d87669c631cf41c2823706591ed608a87b49c5f1b643be4c158e6e3052716ca5114ce3512715ca5117592c961a28635039a2c9246dc73d11b538a631e85b2964b1c8c3758b2514d61d42713c3cf14f138964d78e238622256a710c22d04b9387e39f8e1d82520cba70dc6330a1a1d3a386c7090ba6173c36c85890e1a36441034e198c9618f44574e178dba1b8c3bc85cb09513856169858903aa2f7a6afc46f1abd384e33f86a6990707d46414e1182520552703c2330c8219dc30b44b78a16031c23184b7179137e6094892c9ba71b7c2d84db19bee1c626b4cb6b0ead321e37c8c869a67) (ReplayFast.packedGroup 6 0x2bd437e8a1d142628442c08d350b6e082c6d58d0908ee129c5ab49a78d7e1bcc1f689a7143a26b458585811a12082c2db48c78d82011c59a8c17101e218c54583070d7e231c4d5c5f50bde28744d548c795160c1c1888b43118d295e2a28a56968703f46ab817b15160c1c2a8804712ce0c443608b35182e1afc358880f10c6316c2628b4316ba0f1c37989d5128e1cbc57a8a1d139a160469a86550b6e30bc1058dab0a8a11d409384f896af1cbc32a8d0f002202b427c4b4389ba269c6d885ef13592cd6545831116852a2e0bd8967008e03f416c86bf0d822a2c25a871718fa0c5c59a896919ae03145e4896d0a1225dc63c8b0c840f06cc1034b4382f6271a582c67b0ba12a2e0bd80471aae1afc3608db118fa25a44ad8c170dfa203c4b88863183e28762638b5682f7355c07e86f302f60c1c188899d0dfa1bfc4e484cd160905ee0bd84cd166905ee0bd895f12e20c0c37e895a9357287437e89aa8b93272437d89ce82f7355c6d885eb12e6355c6d8896701fa1bcc5458b430f16257c59a896d060605ec29f85c90b96385c3bf877919620ea439b8b8918f52e2e2378ce89517355c6d885eb0bce011c59a846f15162d0e59a846f1aae36c42f3896712ee1cbc6744b3592be25ac18186ff12b52c7639c8c7a95171b0435888e31ca2124c47580b115152c2e4d586ff140d28262ef8970934f1bf44d349ad935a1bfc50449a78df6269a582cdb10bde0fbc6af8a0895df12642d5c5ab0ead2b8e30c862f1b9a315a538cd73095129762b184e708bd259e6ab8b8b1cb902364b3808c855f259c1574a3f92ce396a0dcc9670371012e4b3804a9473259c6cf4a3392ce3612516c96716150a7e4b3829e8013259c004401192ce0042515c9671669258e4b38962944f259c5cf490392ce240a009c96700250e2e4b3838a941b259c58e49ff92ce2c124aac96715dd21164b38844929f259c538494d92ce2b8a037c96700dd25164b38a3e89172394540419794ba0b82023c1970622122c45780471cca22bc497c3370eb522be16c872f0e762432023c19706220c1c16c88af008e24364de8cbd13a9011e0cb8311060e122c457899d0dfa273c2f788591cc20cdc07e86bf0d761bcc3588cd70e3212d426689d51396271c0628ccf0a12217c61a88e5038a011c5aa89d11bae24243a489cd0c3216042d9404792ce17bc1888307125e0014001805f121a011c617492f92ce023444689e100160b5467b812506662c7411988c5054a26242a28be90cb9011e2a284750efa1de41ce8b1d01ee0a940238b43096524363408587046628cc2e848af866e1d64563865110b222bc463c99d0dfa273a457c3370eb2186435f86bd0de61ac42f78719096a13344e689d11772271a42cc99d0dfe2722245c1970622355c4eb41979cbe065c4bb834512ad065e72f8197137a0cf44bb4197832e1cec72e419792ce03f416c8c7d062e397c19b8d5710b2122c1c483a9074e28e449789b3068e2b8c37e895500b628b40cb88c7115e0c940a948c7881204940a9448b90b231f472f83371cba25dc1a3894301fa0b6418b8c1b19ee122c448c0030879122e4b38cf70de61df43bd8c1b1122122c1168d8517fe2e7c2a4895b0dfe25aa245c96700c6102c16c86bb0d620cac481825d04c6231c4578e4b0242122c0e286191b0a152c343849b12b61bf45138a1313fe1e2c2fc48af80c60974013815690b303f416c8c7d062e397c6ab8859071225e242cc3370de6306c72e877d10b213cc2a2854706560cbc11682d5115e0d1c4a2894d0006243437f886e929b259c6c28bf6928b251437f894c915f26c437f8a0c90b3259c379877b066e306c4b188af068e253c5158003121a0f8437e868110b1253e4a288330dfa1a044a74a2b92ce258c379877d18362244004805f0466303448182629123259c44886fd0dfe21644378d910a9236145cf8bfe915f26c445786fd0d0228aa732c9d5068a25f2731c65907b90f6e06b83db09310f760f483dd0b7539866d689469cbf0cdc6ab8e3c9cbb355c4bc4e59928e0cec4de4e57878e12626f4cde9101d355e6ab86f91cab26bc71dce1512e938d624880290925385618089d299d312442498af719d1381e52c859c9773178c5dc4def8b02319462948dd91ba333a61ac6c10d6203145c886bf0d62131c61a4bb996ae0f3c5dc4d578df230744ad83111339309e183895e983f17bc2f3896e983b0c1c63e438d871a0b8260cc5870e7a381a5f3c7310e6627aa4d2c30313492eb666b89ca972329f41724b858be2335a50cca351432134450649ff941235f44ff4b57879e2d72589c52716252b6e42e8adb0d292c9e1aa875c962b17841f484c101de34aa588c34314a527e607b84b2938b02d406087a092cf27e44e2831112cd2a7e22585e10a121ba438e878b153d2c3e2848bc694ef03bc68d4a33841a097250ac3e90939270631685190e9d246e317874a922b1b1463849098dd20f3c313848111bb2c9c3a448db83be38d20bac2c102e905ee385817a916f1c4c54442c5858a039c17e4689904220521cbc17f1bf10c160eb81d50cbd099626a8db084b70c444ea81ff8e6a2c3a0ecc4d107d9043e5ba85e31132230c2258694811b0234140819712bd024e0b28104811b0994206804b06a60034003822f04b60b4c007808d12062424131825d0ca6)) (q (ReplayFast.packedGroup 6 0x1bbc36386c3032d2bee43188f6932b1444591498f931e265200acb21002907ee3ca87f503f5233e1e188ce954b11ec4fe4a9b88c21b1465284b294d315d41e78d190b4529563768a20948b1cd45934a198de2290c5288baa942714a42514a118b02273248ec031006a2fd448e49fb9c662aba4d5c7891b29253e71988470ecd24362f38d3291bb1c7428886eb15491f9637587e48c0332e430042058b120812463c35f158d161e00480130b0d173622183fc8073173401c893f158225d2456c34712a5226e44d874a907f0f7c0f485b88b9b173401c88398626201618889308f6b17b46c047759306194c32089ea8de7192c31e89ea8d831ce42a287788d7f07940eb88a68d77078457d46b18cb219144f545cd92be00e456089348b0f004445644ad8be236c2048c0910d4d081610285d48473248c545417b86de1994290877e82070c1c4e941018bde0fba023c5450ef900e646e8b9f008e040c46e81011aae011c51b8b9f0d7e1b0401c8a01018a131c11c8a21143a21944088c17095a28d40bd8b0b033a254a256c3371c7908e60238039140204046ab8a3711ba2e7c63c86f30a7e131c49586bf0d761b042f4858114d2253c11c8a3502f6305c403880f103e218c5ae83c7195612b4340858706de0e244ff8775137a2a6c5a145879b5e27ac21385b0895b24ac3bc877f0e6e1ce44ff845513d508e6023892b020223745cf8d57146e17a42c08a69129e31e401c8a010d761b04397892f04722c6460b836f071227fc40389bd0f6a2d0a01cc8dd0202355c0238a3712562e7c07e82d90d821bcc3588c7d135614fc2378a35166a00e4180858712a602f417184ad0bda19ec52289ff0efd12b65108a2f0226178c25645878996067461544ad8de614fc265846f095a1af4358880d14b216741e38499185602840ca80f6807300e439b873917110bde0668df2852b0b644864101973e011c0808a290dfa38544d74101808e231c0808a01018a285c2628a1311ba0a5459785090a1627ec51a429591ba011c46381011402031450b84c5142624ac5cf86bf0d821ac419b8295146a2c2c667833d068a254c43289bd130620441c4828119ee0a8c17288a7038a017c12e822d14662ffa14ac0470de62e7c46381011402031450b84c51426237419b8295144224ac35f86bd0d821ac450e83cf10ca218442f881114b2221c17281c5039a260c15182f7071227fc4de833b12a60aa430c86510b3a178c51742f79b2224ac59d877d076628bc29081811466112c4a9850b0ab50a5602380c5098a284c4958b9f0d7e1b042f4858114d2274c5088a35161614244a98bc9146605ee19e8345137a260c1518bfe8203011c08088dd173e040e51486fd18b5040664f88dd118e011c50b8101008e2e7c50c8a35166a2c344d782d90de6040c15885ed0cf639045f485ed0cf60ac4720892b08de1dec3bc83890a8a27ac2c38d870dca373c10082d7014a124a081c047144228d449489e9093616f435d86c10d6228bc089878b1ca223ac4728811107e294c53a82e1018202d40e487a10f2a20e440283eb0992112c2f18ba508023374022826f052904060238a19146a11bc5cf85e90b02040439d87370e7226f454589eb15fe16dc3258619122e071451780b10f1622c2080c0470de62c345cf85e9143228d459a89af020228bc158867b181639043bc863d0a8a27aa080c4c90b022e7c2f480470d821bcc358878b08962dbc72888df11d6239447388e914c2204441f88551116294c17081c50b6e0f1c0808d090ba20f9c33283ff14aa1a6a080c3c708de1bcc2c086e50bd22d140fa8201114e02ac08086810b9a2a2c2a284b28203112c26486c10de6173c1f383ff0206040469c817b05ed2dbe30c862f0b6607844c144959a6e125259ac92b066e0d1c19e834512a626f44c1873b07120a0467b82a3114e035c0ef805f04ba08b45198156961b0c045cf4a19973e011c36086f30d621cbc5848953017a28645108b0d05c6203452c8b35145e0ac42f6867b18161de42a28da6966b1cbc35e86b10bc61d6c1af8983039a2dba586c72f125d28663978b0908de08e42c08a19161a1b944f583510a8a10543be81771669327e46e8c7d973e011c63cca0b0dfe316e18089ae986b06244a34c0d94b616925fbc41b07f92fa639b873913d52ee639c8bad951616da0d1c5291a71020e0a8815502de020c0d14b9f808e25d25c4c4cb151634ba5abcc5f09652d0e29f8cab08aa27ac23a84f88073132c01c8b190722253c6154b0b8d7e1b045854b35815a04c2585c517068e2f22568c00903d92a2e1ef83d907c2004400983be9433195457a4a138d7e1b04397873b146a26f4284833d179128464978b2f0a1627ee3ad836112a526b61ec86590b751f963f282e093571cbc29f846f099627ec5688e350eb615b4050814b01b926a605080dc934f2b1c4be496793a218fc64f48dd808e274a463c0471aae28da01ec5090f16237201cc039007a12ba3c1c58103c216da0bdc36f0f05011e35f86c1008e2a2c1838b35182e203c43189ab15160c1c59a86bf018a1b040238c17101e218c0bd8ccf06221bcc38c84b516ba0f1c5d689a682f71b040238b35182e203c4318a8b060e1afc4d58a8b060e231c3608047166a305c407886302f6259c35f86f30e3212d45ae83c7134e126c66b8a191352) (ReplayFast.packedGroup 6 0x22145be459986f63852223c74304b6257a1fbc65b185d09260008ccb139624d44e380c50492257c4e98829060e2d3c4ce880f06ea218c4da873507ee142c219c1ff128d0fde4e889cb16ce0ba665189cc849300044e589c70492142c4a389d3048b09144af424993961e240008ccb138e24d426280c51b22274c442895f04920916174824513690ba61ba8e148003332c4e58935138e131448889bf13860ba400089d310520bfc285850709f6251c0ff89b50e520aec64e8807101e298440f87d716560c7c0d4895f060e267468d82f901ce329c138811d1b6a1f7c0c68db30f310bfe41489d1038a1bc426280c512be17dc183899d14a6203c4318483079e0f1c4e68b1b0b75089626284830ac60fdc08540019996272c49a89c7098a03143c489d30002089428384fb05fe26d464e8807101e2a643eb8d9c85ff257c17f82258f121bc426280c514322214478848910ca2044529801d984e2672000c9d31396332c17481c5138e24d419b82db003a257c21989b50e520ce44be8447139a07240e8882b11e229444af87290392074441588f1112e23e440e88f509f6141c37884c5122226fc4e18599125e1e840008cbf189e1fe43f686690f9a11f4112859d0bba07f454dc8d51c2924be3788cc90b2a327a415c789098a031448889bf13861da4183876b0cd226742aa8c4f1562039c3d044478bea195c69e44339396007417fc50b048a251a00ec2db13961e246658935098a24444df89c312be00744da872906720cec17f885b10be298440f8a99110e0de46448769060e1dac334899d0a4a10cc2bf82f901ce158c0d3818d18750bfe4be895f038a13140628483078e0bfc5b389cc85ff17d46dc401d999624d44e5895f0f12131400e885f110e0924122c74304b5007666589351396257c16d87890de213140628c6b090a120c05b86c50d920f1c00e892f11ee23d444582450493251c0c48b7c848b1cd418d83370e86272c48889bf026e0bfc30c8245139a07240e6882a848b215419b8789038a24444df89c30bea16dc563858112fa273c1248245038e19ac34d87cd0f42111c427492f9016272438284c5090a1b142418789189a1da41838489139e19944ce888314c20f3c17c89cd03ea2a5a174c9c70de2332c49a89cb098a03144df89c313a60ba43c48829169e201c407881f15321f5c4318c6b125e155c2858553020a251c0ff89b50e520aec595831f0ee2180c0b0809b1a3124be665893510522d3c407886313a2272c26280c509060f1c1e7895f139a2c6c2fb85b10db2328a414c337125e1ccc4b3875e85d3332c49a89cb138e274c37884c5018a26fc4e182e9169e201c407881f1532218c635882913a2257c2fb8307133a0ae468d87b101ca03ac07389c91536142c4a381ff136a1ca418f8b2b0ed204743018d0695371c14242848316ce2a6c1e389cd16362bfc1f74be985723852414c95f1396332c49a80c50de2274c5a7880f1116201c54c88630912142c4a38507098a31ac4068a590fae36744da835705fe20a44be8307133a346c3d880eb17d22722414c9cb199624d406286f1169e203c44588071532218c244850b128e0d9c4068a590e6a0bfc563861916ea2732174cccb126a271c4e986f1018a0cdc4af82e913a22da418389cd133a2de4407880d10c629641e78a1d0d9237ca174c95f13a6385c403880f101a20445308a990fae218c4458a59060e267415c8ccb126a235c07589cb018a1bc4244850b128e141c2628c6b066e0ba44e48d9d136a0bfc4148be997fa1cd448889bf139a319432a8c2f025211d427c852117d2063469c4d9d922226fc394876b1b9a1554657482992fa251c19b8743137e270c18d873505fe0d2c6ca8ac70c8e20a44e68c2f0f3a04a439285771b3a2142244c4c518d624444df89c3090a1b143b587690a5619bc33484330ac606342444e1792be332c49a89d30de203145bc8e15860e26726e6c7691b9a1daa703c1f5007e08526fec46508ce04726f9cc3d0b49373e432881116f137362958bdc9b5f28644424d9f8b0616ca6cac65b0eb936465218e2a96df0afc5b747278e4e14943b54d858836107c2d04bbb878e07145dd4d8194ea18d46fe4b358db61cfc39e8b3481731bc405c8cff193d31f62f7858918f935ce0ea820104292f8e5f1804895e329d45358af09aaf17a42db4d338f421f22675cceb1a5d346608e8d078fc6313a66cc08d1119332e4e98cb9862a257a658c1a703f9329606483d7194a32ae53e848296df02e45b74ca5819233e264fc6f10172332a63ec2010ba931e60f08aec98570a5c710438d8dd60e322d3c2d50dc916862d086b50b4d26ae29384bd13550c9e5308a99064e235a5d2c92305aa22321edcd070ed5012e02583530dc61b6c238847307860cb41ed8233001122f64f6871d1915211e1968ba5066514ce215865e889310cc2998847117a11243d14bff8dd628d25f4c76d0ed61c9c5ee4bab86ce31025d2c1770265299616a8a64973f0fb45914b8985aa0494702801096df119c5e441eb83ba07ac453407780ee158a5b4c5f114592d0e0638a52966b2a2c24b4b2f804a0f8a591c7030bce2c8a0d9c5d50b9e06cc66c4b2790c21b0c7034b238b02336c2ea80070366278252aca5514012c660e682de961b1bb45b44915922a127a585c0d5114d2bbe4d08aee832f)))) (q (q (q (ReplayFast.packedGroup 6 0x1aba358c6b113052ade2798ab68d7b1af40d682fc9a472a442d142c7858e087c595460d8e7a18325f1c73d1c09009621680248f57348c2d944798c921eac23c85f317c5345615d8d150ce5363e0e582de9b131e6448f81c71699360617c82fb03f207dc5d74d678d9616921bfc0ef097e149c1bf4b998dd6269c05e847c96271c745cc437f96262e8c1bf8d269ac71c0c2f787188c1b183419945ab899a335c6978b510b55355e2f887031b122d04545873319452d4636d87310e662d42597c4d5165d353e05e8b97972e0b7a69ec4fd1a3534d659b8c051af6107c28d4d1b8c7218944274d198e7a248a683c64b0b6133de38185e70b02173c0d98cdb0b6616dc55682d30c121b94671c73f151532fe2bd85c0993f07845374c6181de31821cbc6f9072d3186530886718c1326601c8000991b02f415f4c419882124a641c0d702ad31f632986ae805f00d4017840087b72a64530872907b615fa632c82b093131866b18ba29883124471a80cd077d30fe26a89da940b13242608a049877139c234849c8863114c329843097fb160c7144bcb90560f8c21582609617032c5854bc591f2207446a4bb38cd617842e042058b0217945bf85b1040a2e2601583be96fb1b6c39e873f16a32a2c2484b2f95561b446514b2d8162395a49dcb21127520263838808965300d401985c4936f18cc2ce41c1936e1ca464c415f8c2607042c6415b82b6057c36382fa8b330b04394859902e91aee54c8a6102c6058459482fa848b17a435d40bb854e091200fc0bb003d2ad63738ab491bb1e1c46e4a698bbe29a2303c61f0c0d2c363978b08816f1b9c05b459b8dde166a193c039064d10d6373843495f71bbc6c7424583c20912224c6ff1c15007e1e9801e887310e422445f98de217e2349c7890d252b6e27e8d4e956b17845e548dd868e2372534c6ed14d12ac62f08ada95471b9c5a84a9b868a3602548c3bd197d29de37d8df48c0f1cac30349df8bba37b24a4c03915610afe01c894881730afc05c49a78f0e2f124d1c6ff14ed264e01c8c3e9313179c69a49458072264a497c0391a35243e2c08d56839f0d4c0e747838bd21e0a2c5c5850b15235e01c88d691ab00e446a47118e0631f2360c70b0d81081638882049067192470c41d983b23232415c42d165d1aee2c086ba90131c4451447fd857e0b8a3f7c5b313ba196432280088fd3194452247e789721bb45298a7d16191f6e305858c8f9b04743ed87e88f970ae460b476b89722c32354c7310e6620ca2ffc65b134509fe206827e8b330c742cac1ab03f912264a2815288fb29ac16f41cf97121cf4008401f80a6073c021801f18c111e62f986490f5616c219ac0a30669111e33585dd1b910f763358ce2872f298454c817519061da2041c1250106378405780630db611e45c44049858226f2012c02500910dfe5488b2885ff193435742db88962a8a139c47d0b4909264ab8c4112e5089e3ad8735121d08963598bb280ef0ef41db85a513bd00066658935138626fc48889cb1226271c06284c50de200044ea87870a122f1c19b8e611cca0a541a28077038a0b6c113836f049227444e982ff139a07240e8895f13022d5405b861904be099c462805f0e7e04a4490832e816f142438e8787098a29e43a48e2d0b2a0f5446f88e50fa22214466885f044a02dc2328467031a1e543d087bb109e09ec13987e685ff02342f8864d0b661b643708583065e33dc094888d07ba30ba124cccb126a272c4e3800100ee089c1b784c513aa1e1c2848bc7038a0a5473283370e3a03144e9895f049227343138e268493271c4e589350bea0c1c124861915c616cc57686d90dbe1b8438c832f07de2cb454a84b309b909262fa85090e3a1e1c2628a791c5a0f1c46087831a86273a113c4c513aa1e1c2848bc7038a398414a8e65011a0d1419b80c5122226fc4e1822713a2274c4af898116aa09144e681c903a2092430c862104be099c462805f09ca223404a87ee84931c743c38e26848b2d542fb89130c9a16cc12f898904921b7c11688c5072e01ba113c1c50a121c743c386f1098a03144e982270c32189c4af89cd0bea2b8c2dd89cf078e313457d8482844f142438e8787098a1d2471688e5110a23c442f848880ef332c4e58935098a27543c38509178e398414a8e65068a0cf419b871d0de2031448889bf138617e46c889d30c32205444288f112be089c4e88981048a0dbc05b8249139a188431980770b320bfa03bc0c5098a14246c88885031a01dc40442ff8de22abc1bf8dcf18d509262fb81e10b662d5436c86e10b06387461742458bee186438e8787122226fc3b4876b0cca17fc29086a90886158c0c68245139a18cc61c8279153509162fb81e10b662d5436f85831bf230ba113c95f199624d406289cb098a27542848d9111e222144e986f10e3a1e1c2fc8911137e270c30e862d156a1a4c6e68835060e326c4ce40b78f0e14ac0ae8d668003332c4e589c7126a000412480b713a60bfc2858245128d02de12480011996274c05b89b506ea007205bc9cb126a271c26280c5122226fc4e1831b088e251c0c4850b105627340e481d1039a1f345218a1905b61bc426280c514a231ac2428483016e166c36286c907aa1e643fe88490cd21f2c13982269057142c0c48735098a03143e68a19066e0d0c4d347cd8f12) (ReplayFast.packedGroup 6 0x292452c88e513a607cc4ea836d03c2095c12c89cd0a6a27443138dc1139e17bc6eb85e3154514d617689870dd602c41298337038a0b7c52488e5100e298c0668947019600e434885f70a6a269c4e586a7187e335c33289cf12f627220f9c9d304a6009c44681f304b2094c19b82ed130e071410780b105be203c3eb80cd128e032c49a87570da21c6426684d5060e38820f9c9d304a60bb4013888d019a07cc1b487351946274439a80b104a60cdc1768987038a0b7c40880cb126a029405387570b5e16a424886e5099a13546fb89c91356272a129c25312bd0dde1bb831d04ea1da2129c25313a522c62f687091609094e18a88b113a217dc17689871a32273437780390162071449a853504a6272c66b8c3f060e27244e7899d01de2de44038a6110ce13041f485df02e2128c3b28d2a84a722c468c89cd0a6a24d41768987004e071445d800f019a07cc4a3825317322fbc4ea48bb8a6a24d417689870dde274401381c5111a06942fb80b1060e26745bc8807101e298443387d7117627243828d1e91770ae401c80b11222270c4df84bf0a4e03bc0b8849f05fa0414083827706fa11ac0c687ad00861e6229ac93513a217dc17689870dde00e401380b1038a24444e189d704ca362c1838c49139612d44ce89c907da0ae45bc80ef100e203c4068a6114c61f5c52c817105fa37fc082836f04ee024c4a3818d066201a406689cf117622342ba853503aa25f268cc8b113a20bb44c380270162071468c895f03c2075c4be888d0146032c0668935128e0d0c16f8807101e292453087d711ca274c6968265060e3124710c9cb133a37fc4e44d2d96d2275437589a713960c1c26a8cd7155626744e480ef02e215fc1b788ef136927ee52488e5100e2a6438e8787166e30146bd841f09fa15544fd4d19916227442f889d2916322c44e94c4b819a251a458cd2d1c422754713895f01620bb44c381c505be292447286eb004e083c0f081d71bae25f4446862f014e029406688b1166e1d2c3a78947136a275c6fb871b0a2234643728c4b139538866968e210eb534b6696895e947f1d7c3ad8733147d34b64e682ed130e1bbc01380b1038a0c541078307133a2de44068a591c8e251c06e8d2d001e094c0f94e4785da261c01380cd111a07544be8dbb139e1c441f684cd1ac534b64c386ef016226745bc880f11161f5c15c89350bc604dc06e80a1014e391c72589cb1c6634b2725c913031213246ff8d391392148426689269c8f267449a8dd713aa38cc4e58dff17a62722719c75b09aa1b4438c4dd79bae1e141324e2b96422722714c4cd07d9094e1768987004e075444680a3014a03347308e590e6a0ccc129875c9c4f0bb44c380271cc2399406681db111938863988733185e19543af4d2d93aa189c3f24c1f899a34ba5f7c75f0eb61ccc4b34a1189aa1d5c36d84908edb0ae425847678ece1db41368d2c935712fc29387890dee126c447887107da26ac5908d39139e06140c68a111c3a127a508c70311f2227c48889bf0d6e1b1436484e90ece19945ee841b083e28442ce89cd183e2fba508c5db0bc628442e74e1d81de007270cc0d71c2f03344464d519af63542041c0cd01050bfe2f982fe82db118c25d82b9018a37244d18a87179205740398517031d04d60ab816d0269384623984710269059e0b388d69c17010c1e6840287770ee41dd84a0993f192c3574a4f8ca22bd2246c48d1ba5286e3b084ac81170cc452781ae80db0a9c2fb81e1193e193469d85850d5e391c045806d0412286a5efc6e30dbe2f7a702c0ef1bb937d60ef805f11b62d5470886410011020e1a982d5010537ce37586ef1445367e3228d9e98971d8413284d51ac617d42c6433585aa0cd25e9c4cd1ac62f4a220c44114a52fe605e8a528fb716343ed840d17f2184c6254ded8a42128a683ca8b1a0d2ea65d48d3899f719d45358672989313344ed8bd387de358229ac5df07d21ae429a85c092f715d42ef897a941b0bcc62441af8cf61c241988bd30ba6283436c8cfb035d37863bd8d110ef92ee636c8bb88b8f1bf4438886d103a214c17e86cb0b8d36e642487211aa1247e48f8db89b9f1cbc6514db985c602d46c44d8b8ec237dc2fb87189ab718d46a6c1cd0d7134563758bb1038e2ec40e58d4c9a2314843328d0a99ab36e45294c8f83a2362a23fc50709f611fc69141ad835a069c2cf4bf18a7637e24a4c0ef12912f360e28b7896eb0fcc5fa4acd85aa266a50dc5f51599266e046812508ee2f8c6e74479979a11ec23c491d817e1ba450d4421828a10843a8439f839a2dd2091c70b03fe2bd4308863f14721b0423a854509f219fc3be8123073d181615c82bb1335151e37f8c6089df1c8c68a44378a8e1df217dc9db0bd619ec2e985d1094e2fc20d7cd11073d058e37f86e90e4612ec231849b01de0b0417d8cd50892205440d8437077a20845288857063a0c7c48e84ef02c618140d783f110f2356c6474af795ee195457f49ef8f96201c4338a61057237dc4f74dcf8b1a1b92308c64f15e90a1630882850a9931f6232848498bb05e4279854a920f109c48342ad88ae0ab463e46bd8976126c48e8c5d18c505960b481648127057404942c39ab60b0c35e87ec82cb05740b28d129b9b27a449489f713d6105c5574dc9818a1f2c25d8db981de11026cec29f0bee)) (q (ReplayFast.packedGroup 6 0x36742d886a70b0619fc617845700dd035661380d5133a163c05d89cb003a02c44e8891305b21bbc15c895f01b6273c1f785750bbe06bc38081cf13920c546b089c701c2037c1e7800f014e029405084b30a920a7c1068a53118a203c0e281cd10c625f45b387db0a12343c4ea420d8e020cdc414829502ca22bc4cd41cf8bbe00e405d89cb097a0fa40e7817b03b30c5449a41cf8dde02c4403885b14a61dac0ec89c682f703bc43385471a5605ec25141af8072267405d89cb0162275c6658afd1ac224d40ec89c9140a294c1f480ef100e219c58240db816202ec4af86ef133a272c00e89d1062a24d406d8afd03b2276c52984cd101e27241f687d71bfe1c4470b894681b727444af86ef0cf6036c1f686c1035e129c4ed41af93a219ec38185f719821de461786d91c82083445840db93a219ec05d83150e0617dc4ce80b112262d047078331035e175c1b782b303ea390446a8c2f102a1b0452184dd03b2294a05dccb9197e007405d80db07ca27444c380e101be029c05280a312be099419b8829052a059421881cf0e7e2fc470f8df9066605fc11683070741099606d89c7017627344c3895f016209944e487e71c2909964e885f719ad036e61380da83b3007441482951cc205940668cd882cb20a473240db817627344e88c3f139e177c26a81d9029624d400e80b1133a358442c89c912be35ac2fb830d1b1607d41328719130e1b543688ce913aa059415389810c6a036a0b2cdd9042902ee05889d10be22e144e480bb138e13540a58b2f187e099455589cf0b921b4c3838aed14de267430c80d501b70fa44ea86eb1cca294c4038a4911ca2cdc06d8cb91269036e43384c101de31843b184a2817727445c289c903b217c42a880b11222270c23d84630972257c1868315060e261c4a2893501be267437880ef026e0ae40108a8714a633544d18045100e05945308ca90f7100864e883371052399405d8294803b274401380290042272c06d801d139a17c42db82cb0da6160455589cf09b6135449a89c712be27445c289c9061a0c1c4c3899d1cca040e3e58d1d1ab9007600e80d5997e261a00ec9d10042272c06d8023004e244c00e83371cca0a54730895f15262d546158641001204a4244401d81b6275437389d10042272c00b80b1003a271c06b80d5187e251c49a89cf0aea177c64c89d1187e273c26a80391222270c4df82650e32335c38e87071392267407784c119aa0fa46b582b9057e061c0fb8dd5193611ac3ca401d803a00844e580b113a2257c2fb87e719ae272206dc021139600a401380b113a2082465f89871052309c4ce82b901b6271c08189db139e15d44b383cf0bbe23124b3c987039a25f44af8bab062a037a462c6ef15ce0b9a081c4d10fce272206dc4d51422259c2388e34804332fc665802113aa261c01380290412154449a80db01ae271c0008afd02061d844ea8987105227444ce812313de272206dc9870dde20a40588c27133a036c5428a5281b7267449a80b1128e037c6ff80db139108264e889cd163617c42dd40db899a358418b8d6307dd008605889d10e8600844e380db01ae03544c389471cc224d43758c27133a294c40787d71bfe31244e440d193a217c42db86d30e3212d426689c919aa0072010ccbf13a202c40108c9912fa1d0c0148027130e39944af80b7139a18d40e682df0a121ba44078a4910c623943a886c5062a333c49a40b78a121ba42dd83070c320c544ce893514a6340452486c518450086374847b0e8600a40118021004e02c44e88cbf130e0b2c613899d01a2037c64c855108f62bf43808935139a08fc284895f130208545b381f5047e26044ce82b900721ba43a18017000e274448889c3137e216c4328a61102223543e582e506de0cdc14a81c911b62d54615825d0c32082446280b70e7e2bcc4eb40d193a2009c01482cb139a03444a38e6116e621944088b42993317dc4af4afd9932275a165c5f1182109fe1658afc810702341a9808304fe37d44464ad58b0a29ba549c23f1302236a161c5090dd21be438e852708c60dfc0778ad5105e0df41bd818d10e221a43dd881d14a2333c06182c28b7f17c4077849b057200e438e8911138626fc1f685bf139e1c0c2c085cf0baa19940fa8cdf15260bf22dfc03906fe0dec1be80ef097e149c15c871d07d2128c4388a8f102220744798d1505fa337c2df8cf491bb062446e4cbf861a257a5f7ccd113392f4e39e8ce2973b052c06d80cf091e2ae44464aa7954e1b545778718961f2e743a4474f8c5e0d243a74b058a4e128a551c1190f3126ae1838bd292f7199c65f48bb8576073419c82e08ea70d4c519822d1c9116a63a985b88207040c4af45358e761dec3bc86c106de0e6429089c91a4e26721b6c4c5161d09fe046808301ae2232000c03916d61cbc000425999421d5a12bc5f512bd094e36c86db1942195424b85b90297052c4af41f399461b6439787310e6609fc617414b841e274c0f981d503ae003c129833705da261c01380b1038a0b7c4068a59062a03740a582591396135412b425983e60c5400781d7139a22ec0f9800f05da009c4c38253062a03740588337038a0b7c4068a5903ae391c4e6425792fa27344e5825713a236ec6b189ce84af339c38c83e3177d07ce013888d019a094c19b82ed130e02c40e282df101a) (ReplayFast.packedGroup 6 0x35637b886715322452068c6e70fca065c365889a816f095c4af8b0313ae0004183899d157a273c33580b70bc20c3455385ab062a38cc4c380b113921c6449a833705720fa407784c114ee37745df883b03020f1c2e68570816f332c4eb89cb0002273c1f78b211ac22722045c37507b5020e39488b480db19643228c2e807f0fa466140018002257a010c7231199007625283ec80032b044e885f7003a1c5425a830d130e00e4183899d126a24444e189bf000227241f680ef016e275404189cd0042022c4e584dd00da25f409189d71662273c1f4803f136a03441b7837106e603544038867094614843be8cc10db21ce46838c2e81ab03bc01c8bb11a2a07140d88bfd0f9e2ee44338ded0ef9034639186eb01de0ae401c88d7057e151c40a881b017a02d406088071042215c6c4831f09462f6c3ef8529023900fe59889cf07d21bac07780391222270c4df831b01aa02d4060803f11ae151c40d880711be215c5d88d89094612845ed81c70d8a1e846a88d1b0aa61d4201fc73b137e270c48880ef0636035406080b51662273c1f4803906de03443bd877d0cca148425188710b8e20443d981f7176236240d88795038a00fa091c7870b7d00fe1b780ef122624444e18c9b13ae1cec598877b0efa273c332852107d2128c43885c70f6607d40fc81090f5a00fc0ac829f042903461b786eb01de0ae401c8911138626fc0c2818d01a22ec468a81c506f609dc5fe89d705fa2ee4598881b0efa273c42b85211aed035637582b90072110452982bf030a0634068c80713f629846548b3c81171bac07782b9096a00e448889c30aa213544e380c50882294c15f8a8702da01cc0ae88070fd6298465487be804300847304083861a261c05b89d50dd600041f689c9158227442fb801d096a0c1c4ce893501aa022c041855109aa271c06887e68107275449a89c901de0fb425a89d1139613740b281230105022e4ea86eb133a03bc4da829501162c5c15f412385720d1409189d702f71e1c578416593aa1bac4a38e6103121102045c039133a244c4da808b0ce6273c40383e90bbe05ea06ac30d130e02dc4ea86eb158224d4183899d0002272407783ed057227442fb801d096a00e44898911138626fc06280bd016a03044e3894709aa272c06a89d70246020c4da82950e46059440a881b148620843eb885705c207243cc81b1199a0c7c04589cf07d2128c5ed81f38a521e5a0d8c045031a04220b2c0ef057200e448889c3137e05c417e836f0662273c1f485df03ee33d470441238dd60ae40e68a750c6a201c4068a6114b205c435c836f0662273a06ac9d10bee007449a80c5138e13544e580bd128e267415c878717de26d404180bb868a2bc2041c08313a102de5608935060e267400089c901de27442fb801d096a0c344c3882903e6275c05b89c709aa272c06a89cd0dde02ec05e894703fe2eac4da897d117624dc2bf40bb88820afc0c483750175035600089c9158224d41868987105207cc4eb89d10bee0074183899d016e271c26a89cb0a4e03bc1f684b50072355c4e783e9094621c440e857f136a1cd465140b7939224d406289a30fce0dd44e689b50e6a11e2000cac113a217dc00e8307133a24d41868987099a13444e389cb15fa02dc00088290f96203c43180d51bce048c4a340d585d2274205bcac113a217dc00e84cd061a261c2688afd0ec224d44e380c50de2272c183899d057212d448889c3137e275428480d5139a01b44be8e651a021f2c50c8b6f0d8a1b242328807101e292440a886311ca120c06f8751078e107430c86251a3602dc57f8a4d106207144e781f7036208644c98c3711aa03ac1c040d5958227442fb801d09a2272c26689c713aa14241868987126a03143788afd060e267415c87150b1e2d9c42d886510c22984433881114b219cc3e58b7914ea26d419b81651cc222bc0e2898116aa035404689cf159a2174446861911b503466d680d0841b02f46ff41f39392309c4e887010072267415c81f3100e373c4e68209149e25f2104c6ef14e507ce07784c10e5e29844338ba306de1df459d85211aee273a0e7c64707ed06be25383ec81c31e1c16140df8186278a06dc2e105be0aec05e80bb886626d200ec01d01761c6436a870112be0c344c3849315f9035633d8c190a6a30ba068c2b900720f3c26380c51222270c231876b01de2dec42d8865008a29843d9817105fa041404982770f7102ee2a88935003a274448889c319ae276c38c89c9139e1b5438384c1133a03bc4af830d130e0ae424989c7018a1bc46ae87c310e207e440887b3103a294c083810502e220a46d6804502ba1ee2041c97d1302020a053c375057d007605d89cb13a203544e685f1014e03444eb8ccb126a132400e8abd0e32273c0f983ef0e0e27544af830d130e1bac0d7401d8296273400e89d1099a123c5ce89c9157208244c38527111a275446e8c4a81a3052c4e8801d0162286c26c8dcf091e2e7449a89d515720b2c4c3888d02ca1bac0668c3501a1029e6658c27133a02ec4e589c7098603544e6801d0162274449a895f061a01b44c380e102ca1bc457e80a70142294c3d88701101e29244e4886311ca036c25983ef13c2082c17d40db938e1bc44e885490a8a036c4ea88330c22096206dc9d112260a7c2f88509090608941e387510c32))) (q (q (ReplayFast.packedGroup 6 0x25b22a0c54112d9150e2a1896c8a7b14f44b6453b8a7625b229fc53f12d9114e229896c8337066c4b644d789ae25b2268c4d112d9135626a896c833b06744b644a592aa067451987fd0e76370c36b834f03322c6c33f84a518b927de15883b292cb25944fb49c383c20e024b2c9c312c92e1625f8b84970f203442a8698970b03bc25149c38622270a599c3451665074e52982e10036074a5bfc34304112dee7148718856f0adc15d86e50e7e26f2025c08d00962bca1cbc375072d094e39987311516094a5aac0010f121c1c3828bef13911fae0498dbc8c771fac31d4903801e001c06e42a5869a240c12e4297854a0a5c03744378e7210da04bc2bb067a1c8c01c867519f60e3446f8a61103e2a6404b413f809a04fa458ce4316aa22c2010c2c100412d7e3758d5a96ab28cc4aa4b49846e01ba5a0c0c70a2e2f2259fc58507892cee2c086e4948f1bac5234acf8dd62b3a1cac7850729291e19e8a4696631c0c2c48a8d108d285e2f685d292db25b450b443793fe10dc0374b2f8bda0ac431f86770d4d19be1bd866f17ae2352281c1750afe07f40738502964f02c45a44b2385760cec1704b1b929a0cba58cc343163105b61b7816c93970cec173496d93960c444b64b17804e03724e8c31113a12c3e3778d4c960701145de4aff8dd60d1c4d34847801e08bc046884691bb149c46e4afd88de1c3c37247e794b61682001c0030fcd1d36001874c8863000c218475380061d4a045c00301152bde0018b8895e7000c620420580060812025c0030095233e00188ce855f000c1574a33800628ca167c003059d2bc60018c969243000c4904a278006289a468c00311a10efe00183be878b000c1e2440f8006103a208c00308210f0e00183c29207000c481440980061022493c003124d0e2e001838a93ff000c4ff495580062552422c00310892536001894c80df000c0374ae793a228bc571c31112e50a7e19f829e95c316042f385b695b308042e949f586c22c244fa875e959b38944ce4abd817a3432538c4cd112124ae05e8909868e294a448ca71095d1b2e38e86ca8ffb19fc1c8877e8b7b08943a8400d8d8e1b345d3400b8a121e2c37485e3079e189c48486c50d922c3a001c00b0006003449585bd062222322dec00d00162242145c5bd0515057e2de815e850b16f4142438187021ff2132c2650ff92ae62de8e3e956f2bdc3fe4ab398121ff2553cd630ff92a5e67b87fc872f0e5c3fe4205840a1ff2549cde30ff9091612287fc921f243c3fe4a859ae61ff2388c7110ff906ce0d987fc94ff2e7c3fe490d921a1ff253acb230ff917262de85c894e72a5c3fe4a4f95c61ff2504c5bd14111ed63da87fc8f071e0c3fe4a299bde1ff250dcc190ff90a0614087fc942334243fe4a059b561ff24f0c9e10ff927ee69d87fc937726ec3fe49ef98a61ff24f3caff0ff9278e6c387fc931326243fe49db96fe1ff22ebc5d70ff9273e66d87fc936f302c3fe499b98ae1ff24c9c9db0ff9260661487fc8b6b16d43fe4971967e1ff24b3cabd0ff9080e10187fc840308043fe467d8cfa1ff2343c6870ff91a0634087fc8cef19dc3fe46838d061ff22c4c5890ff9172e2e587fc8bcf179c3fe47098e121ff2387c70f0ff91c0e38187fc8bdb17b43fe45e98bd21ff22f7c5ef0ff900ee2de803a8a9b16f42a645d98bb21ff22e9c5d30ff917462e887fc8bab17543fe45cf8b9e1ff233dc67b0ff916362de858c8b0316043fe468f8b7a1a3a1f7c5bd07dd17962f287fc8bd717ac3fe45fb8b7a17ea484c3cf0dda130c3c5850912122c9c24044a587121cec25249458412296c6dd491f856217cc357491b87660a8c18c45018a0231f248ac33b168504ee09d8108885310a421d49138cca1dfa46dc0c119f11b2e1a286ca916b1bac4cb40a381460ba2458c73b0ef61df44588be5065a0cac16a8ab69163003c1698ab7065d0a6e14d8e128ffb1ff451445cd8e461732145c28b0d1d22be1a385171431226e1a2862f1a911ff63fe897090672e0c24f48318e52025a086c2e10e520432414c35f1c051ff618889ce8ff31eb45578c8f18d91fae64788488ecf2f743b386968fcf051c3a947e58626332a3edc7350f870d443ad47b185760cf4170417b868a05ea3a7c34717311d365198753045a0524131470d85760c82365cd51123e03046c746118c922d92301c72109fa1d222fbc729156517361a0891a8b8f04643e045bf81d6060c08245ab80821ea229ac6d31c5d14be3c4837e89b72b846f344a58e161dea244c50b15d111e618f8a7f0e9510ce02f8c8288630d4c3a98152883b1d3469e874a87ef1b9c31385e30b390f960c48d4e87c30dbc46b43db816a1ff21d0c73f185d0e062c08b5e8663178c17dc00113a50ba62798b86859703bc06282b90072216c4328a6110ce20443d9817105fa2fd41728107020a024c13b807300d20fa43fc8cb0858700e415d872911990ace288878b0e9d0a7e394831f1656045c08c89e684cb17ac33d870c84b311ac234852f1b4a26da0d3c35f15b104361bb801b16560c7c3b48603035202645db409786ee006c1ba857f02ea2cac3b48097034e2f62050c10d014233c212bc60505c108661878974839f03bc646416d83ea23520b2c1cf12f905661f08013001200441df83c30921048e36d87330e62125c48b800907c5) (ReplayFast.packedGroup 6 0x1cd44ae81110196071436886db16ca179c1f786f10576255c4a183390626031c173880714c224c4181871712b622441ba817112d513de37881eb16d61cd44ae82bb00721cc439980cb09ee105c08881c50e3606944af8957120a25845b283391286031c1738807101e298440f87d710c60c4c181893112b6131c1ba8ca70b8e13c418e821b044629343dd81871b652c7e4b384d114fd07ae0f589d292cb25946dc463b92ca18ea20ec96508391b2e4b286ca8ff325943fc40e192ca038212cc96504b10b2e4b282ca95f3259463f429f92ca0a7a28ec9650a3911fe4b2847e95a3259468d4a4d92ca293255cc9651a692abe4b28d22952325945c44a2992ca2a422cdc9650b35200e4b28802933325944cc49f392ca366a4c5c9651b2d25ce4b28da492a32594627443592ca10d249ec9651b6924ee4b28df0920725946df460192ca1802168c96505a122ce4b28b3c909f259466647b992ca1ee2424c965193520d64b28aae8a37259428d47bf92ca32123ddc9651921101e4b284068f2725943c9479d92ca1e723d6c96510691e8e4b2884e8eab25943d146a992ca1efa345c9650f7501a64b280688c932594424461192ca1eb22d6c9651165133e4b28bae850f0a1c500448988a615c20f5c1eb12e9094e002800f03d907ae0f58be704a60d7c1b08337082e00544fe80cb038a2dac39987310e6a1c6c0f281d7081202544de8a011306265c4a982bb018e0b9c403880d103e12241ba8c5a8913259449489e9063e0c7416381170236086c1118dcd149a01441e885aa85db2e542d8425382221d7a0f5c0cb03c625d2088c7310e66032c32a80110012004c446811118620c2c0f5411181961ccc398865500220024009888d0cae0b640f683111b51032e39987310222032c32a8c7a81971d7c088801512d2032c12986d90eaa16cc2f885b9078e0cdc0888735137a0aec5b587330e6231ec4af8973084a0d844a183131262052c1768305875a15c2176c0c70de233fc640425392ea0446065803905b21cd44de801516d61ccc38d86d10db61b6457c8111062228046d48be713d224a44fe8a2f0b720e0420b84250cd62d943af8953066e0d7c0638983060226bc1ba82ed11f21da43b887890a42094a176c9650576204441382e71b460c7416381cb0236046458f4253940215bc2b4819f09be24fc55c81dd81ca24ba0a5c4c7018e1e24225850b1b5e1222088c7330e621b6408840cb8e661cc436c80cb019e0c24088c9d3185e17d45ac40cf930e0c444cb40cb92b21ccc4af835b061636a43af40158e661cc436c8a8b002a032c2dc8655185e1844618830b1b51032e398873315161b6c065814b092e044412981dd019e1022129c0150c22265a088c1110b5a0054398873315162dac2f885e71276307c129875f0c220d6c4c7414b8e621ccc54580cb022216b400a801100262234308898b06b61d7a088c0150e621ccc54586db0db216dc56882ed092d032e36d8027092d0056398873315161cbc36886db0db204442d885b7168a19543aa8649060a078c0088497078230c4514814b002a032a06ec13701b90446398873315161b6c36c85e90be6083c2dc86550022004c0048497002a22341848c310197037409b8110802b1cc43998a8b16d61b6c5a8849709ae133c065801510dd1846398873315160b645688bd712e90446398873315161b6416c811115a22f5c345861106c21cc43998a8b05b2044456885ad0ebd1846398873315160b64088861115a10446398873315161b6408886a90caa16c4308cbd712a50446398873315161b6408886910db6125c30885b10b6e1954182831105ed1846398873315161b6c24b86d917ae1844345cda90b7118460eb82f682231cc43998a8b0db6125c36c858f0d1616e42d88027022217cc0eb895113e6033420441118e621ccc2c7868b15161b642d88bd7022203f4517861112050446398873315161b642c7868b0b621b6c24b82d90222179449e80d312a1240e398873315161b6c36c82d90c9216e424b8c43004e240c0f64bd78e621ccc5458b6b0be217d42f3893b12e62c8460f896a927713545a8411196d61ccc3988a8b15a204442f88313127a2d4460f893b09a9044649f87310e662a2c0884ad18e661cc436c85b10b6e195432b84f780262b4201ec6e9007913d627a84f70dc92ef634882fa97730c344e9466d8cda0a4434e4bb388de33aa5d5c4530ad12e9e22c89fe811f15b40478568973f1c2c29f8cc0973b15a42b8817303422e6603788450cfa1ab2418c6f910611d9e659876684b31b9c12c4b898dfa36022ccc3750b3111e6391847886ef1ca41bb415b82ba056a5a0c347168107ee01981fa8a5f1be42974b138816341a277c03909dd0dfe37f837e8d771be435d4a4f949e000255ac785156922c61c488b0960713245814a158df62852582c6f7160906c626481b0873f18ac1cf496d8dea2eca041c6f901051ec637587b08bef1be42fb48bb8dde22ea4aac785162515462f98c0689c7154427144e18aa2138226ec55109b9116e2a8845a887f154421f454b8aa2152a2b5c56b12d915be2b7896c8adb15b44b645698ad225b22b8c57112d906860d0896c8327064c4b64195832a25b229cc53912d9067e0cf896c8997132c4b644d389a625b22b2c56512d9115622a896c88b311644b645678ace)) (q (ReplayFast.packedGroup 6 0x27ba0ffc0cd01ae10241888c7a83df033406b88a7026a245c4ab81ef167628820f7c1a501a62c340ff89bd03de178c12dcc47145d07be45d880d14b2201c54c881f14c20734377858f187a01dc36e86b907a60aec19c80391252311c51b893f17e60ddc71d8503135d04d648b8957026a261c0f789d31c322cec4e683310e86000471e8789089618ac4ef895f0e0617bc12d8a93136a199445d8c750d2907be0f7842d0eb51b760e685a0885b2aa4650413581b204d40f7c4970db61d6a09ac0d9177204d453d86dd0eb504d601581350eba10ac2d783e2826b00ac36d8735194200543998369085a07bc09a43978e520e5a48bc9170eb6328400a875f0c9e14cc26a89d2922f06743ad80890db61cc43998917002600440ac800909aa229a48bc75f1702245c217856f019a0ba40a94c6788de13821c2c385065d31860c2837d02d5317616083750e520c7c63385f695d31444574454b89e605e42a5459d8b3a296c52942598d92096262dc46f0e1e0c9a35dc46f0996124a0b5c0eb0d7614ac0b544cf808a133a3fbc7f70c21315e2c282d30dc920c654a89268a671d6c3af86db0e6214cc248472190621ec238fc71f0e4219224c1c69713061a525ddc51319292d8e0e28b62967700543ad49a1802a2cea4c1c07d10051ff63fe87930add1dce3b98543108a1aaa15ec4cb1a5d07ee1ed81fb057a35fa0dac4931342126423981b5065925f628486eb100e216c46f8b791c6e2eec6a249579306255c4be4bb5898a1ba41658bb498a72dec0d944958e0a133423783030929313e06680d70811312e1658a1c92af0c444ab4c418e6611c4674409d813a03bc2364c298f0a30a2028c05300a20a7e160829e987f0c244ba4c3589962a82618cdb712a91e9602983d100861e924b6c339039a231247bc6210c6618ea47ac3e90cd61dc447b88f510ae214c24e86c912d926a671a89a90925237625f88dc985337942e64c27901e20344318a591b31308e27a84f8971f1bbc5c74c198c3e20d2605c6550c860042604c7ad1ae9301e08d811710692e3e15d8b8e8e5b1cb42348dd493970aec4e54bf58aea177c6ed4a1f944a2c8450f429f858e0a7a585cb0b14012e3e19c8b8e97e728bc3c48a368b5307941ef85a8878711cc1e14bf18cae15ba5f7c46b01e2127a011c1510046054a5ebc1f505e634942e94bc18b0216ca242c105090a041a52fc79d14bd2e4631a8bc095671e2c5f946c785e609dc05e8a53101e1f5c2df8107088201cc45941958bd206840ca806f0cfa080c2e98ab307d917e64908b1a844b131428480c50dd617e43638b9104492f461a2836c978307340684baf80722f025d6c0e714512e6626884a8972b066c0374b898b6210943524b75929a0cb25afc07115212a763358a9d18a92d6608c811b14992d4620584130cb921d65008a6d138d1e4e0ca81a100dd07ae0f58ca28a3f147c3c98874964f134438c4a8d869e06741d9490d8f0e2432543ca5b16bd29b61888968940b1c8c53649d7833a15ba48cc6eb068e3352486c3470a220e3238ac015194506d60da8af68caf06840ca8b988bff2ff45d6451d823202cc0a0445f9bee1b921b4ce4f1232055206dc6470bfd032e26a8718808f005448889bf130e000401c80cb0c3219543218657185e011c4e380b7096a1c5426a84d9099a1c5c3ad893513920cdc225895f060e267415c80ef01b617846b58b2107d207dc0fc89d719ea078c40d880f17460dbc3be8de10a421ad43648bd114a60f1c59341e387d2112c42188571a821284251804308d614a4088c7990c21036e05b84cd1392136449a80ef130e0ae400084b507da1354225895f002a1d6c19b847109ca25f401c89bf12221c442c08a110b9e2d1454681f50cca2234056892105fa025427c895d06d2205440c881b0a4204dc521882110aa1f5c42b84a30362127c35b86c501b6072c0e38799109e0c7c18e8797048232ec1fa8698808f04444c3804708be2724065865712fa078c25d83430de200e4488895f060e26743e582cb150e03bc4038ad310ce2dd222fc0cb0cae25f41a186550c8630bc0008ccb126a117c2a285390296275a22fc7050936032c32b897d0686078c37886550c8630bc27286190002244400a84c712be17d41838719133a134415c87cb0312052c225850b101e2034541844113ae218c4458855008a03ac3bc84830ab619941fd845f0d3221f414886a8808f261c0f1847b0de2032c32a8643185e18644888015128e07fc3ad895d066e0aec1718807101a298442a895f0bea0c1c18a899d126a13dc4e4870508ea1c6402382bf11aa03940fa851d096613e41f781270b0228143728d2105ad147626880010d22151425389d71a862432023c36f06ea011c4eb44f780721bc415d82e3100e29846538b77174637245438371090b01cc3dc41e3818a04466658934819f118c25c848481971d5c00ac7430db21b4438d87350e621ccc5b580150196071408881eb12ba13dc0f081e3062217d40678c2f138e26fc4be85b105761bc420b8339078e0c1c18a87190ebe0b844ce8935096a0da4403880f06ea24bc0628137103e218c075831d063e2d74241822308ca37f428e87e312a113de0f584f7167b0c2c4af44f7802a25a44af84f702222d822e3c313126113de4ac80cb04a6044436c84f715ee16c44af81eb16d6) (ReplayFast.packedGroup 6 0x236424b827f03ce0bba24ec6fb0fda12744518521122617020f3c1e7078509f6141827d04b920a6398882892af0c2c65f41b9837216ca425c42b092117e64258956854b0a944ab40038006255a155c2ab12ad14ce2fc8956875b0eb44ab423f847e14ca091c23f02451b8e371895686d308fc1b440db81b6255a641cd9512ad20fe41f89568fd31fa44ab48b1847e22c2598cb3112ad211e4238956852f0a5c4ab4253847e094a4e1c9c312ad1e0e3c189568b6b16d44ab4a85950a255a140c28112ad20a6414895685370a6c4ab474d8e9a255a50dca1b12ad1ed63da89569237246c4ab44338866255a218c43112ad2b5656a895680db01b44ab42ff85fe255a13fc27f12ad28fe51f8956834f069c4ab4c2b9856255a5efcbdf12ad32066cf89568aa315444ab4be397c6255a5e5cbcb12ad1fbe3f78956848b09144ab4a6f94de255a63fc23f1cc926b64d6895693f727ec4ab408d811a255a0dcc1b912ad08c61188956815302a44ab4c1b9836255a2c5c58b12ad234e11f88d2988735c44ab4c2d99c2255a154c2a912ad28ae515895692c7258c4ab4a27944e255a5f2cc4312ad2bae575895697c32f844ab4b61847e2f92572cb6112ad2976572895680b7016c4ab405980b2255a12ac25512ad08ae115895684a309444ab42998532255a119c23312ad198611f86608c8f191c4ab46458c8a255a331c23f0cc5197e11f865e80bf017c4ab422f845e255a1b3c36712ad0a8e151895683db08fc0f64067847e019a11dc23f047508f611f823c84c309844ab426384c6255a031c06312ad017602e89568cb319644ab465b8cb6255a12fc25f12ad099e1338956948329044ab436b847e0daa320c64112ad194e32989568ca319444ab435586aa255a0efc1df12ad07560ea895683cf079c4ab41e983d2255a153c2a712ad0d761ae895686a70d4c4ab49d1945e272e185800092ff0dbc5af894c918f134c2b642c993a228ba030c0d700c2055a059c6f10e46145c241886510be204447288c71395027e1648119016611ac04f88710941245e05e86eb057d231e4638593159d231e42f88e510b607240e886f100721c8c15d8acf119a1884319891690970054463427b92fe30b2116c22d12ad09e613c827b11a9059e0b4816684bb09744ab47258e4a212a025c04b12ad091e19f82470c622d6419046cf8c9e1d7a2b0c8f30ee10fae52e8560821304241f5449d8d9e127263ec5390ad931e619c8944980724d45c4c805127d25b615d896c96eb192c5c44ac79806255a3a9cac712ad193632689568d6f00e429380ef19aa1adc689434d8da21b5c369870315fa282a137c69f04de1a52152c5f318f1000e046819914661d4c001822d024a05241528af711b2125c36d8b7485570aac1a683b298eb0c2c4ac4c6798661a2262cc31300011a263d8809709fa30821a0c71d05820dd41a0857f0d120c7a61ec6e70e3a18d43a84c33857224322fcc34d0e7e067409481530046016c2fc46578cae1abc2b7853d1089308652488e5100e207c53082b90f0e1c741ba833d0cea291c2bf850d0c012cce3178b331699304637989e715162fce4f186770e1e0fb42e941db83b6255a1d6c3ad0762098a5bbc013001200441e04a8f8e0a2722417c20d017a393237ec6fd1add1d9e26a819d0ada15c424c8ad7084a153c035817902a2053c1ae8e448def204464e44b785760cec25b4607818a149c23186f7098a1e24376852f01de20bc15c82cb16ee0df4689886d151e0b9424388770b3631ac0c6885511e6165c3b341e183c2255a2bdc57b0c0d2ee6294815d0ac12e560498484932f25644cb4b398a1a32da595c2c106ea2caa593c705164d2c3e6088956961b1424374874896070c0c6b04ab38e760e243bd4aa990d634e20f1c3e910862c0c37d8d6b01de07dc0fc81e2942b1bec1f4897b1b1a148c50a4a898c4e2aca51bc2ab12ad10ee5c0843a92b328dc4ac4a7b8982127a522c34d12ad28de1888986943f18643158837948a255a156c2ad12ad1b8e37186db08ea11dc1968c1b15e208cc731800886bf0cdc1af894512ad10061af8956811711bc0454109906e2be203dc045080201ec0844a1587d22854251846901da20d2503c4cb151113b631186370f5913a627684e90ab127d62928d28890313ec240498f8902245e2338465149921fe181895a8117132c04547e7867e1ca46d182c716b1064e0c98b948123024422d46dd98b22722216c811112e30821b2c2931671048e0918874826b0cc431586dc8247255c09a812283ff2a9c4af413586c20d944c38357136a0cdc09a89d3130e07fc02389cc83ff000449a82bb06621bbc0e6862b128a22ec3818807101a257c5308a590bde16842cf83c70ae60c1c60f899d13920fb407785d503df07d45d7413593a6000426c8d59016e0f1c4e68331039a18ac3f388ba8247245c09a81ef13ea07fc59d875f161238f4091873101b221fc32f842b183e0fb44c7842c93eb04d40f7871693df132449f4717987e265a35cc49718ce12620ffcc3301b2048a0f7c13503de048e59d875f02462c220f7c135161a245c4ab81ef1c7a1f6c4ae8b3b0ebe2c2430c87310e6607fc009842b0c9e307c1f6842d0d72203445d8a1f140d1ae652c8855161e350c4fa442d96121b6c3af87310e66004c21584910c9e1b4436c8b0d0e2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d020afc4ad05360c0c4ad869114da029c4ab8959094a06741ae8c2d029a09241b7805b12ee24bc4a683ab1379019651b815f0b1a182c3078261081a097c355808506ba01920d3c29b14da029c4ab899112b200e425684a508c21b6c50e81a710b625dc38e88cc897b12944ab89590536123453680c5060600e4256896b0d7a25bc320895a891b099414d8303095a18ec0538be5189225dc4ab89591be6135401c84a5003625e44b7895b12d61c742ba82b909820fa40778dd508c20c5e2468490814f1a4400080a70bd612b425e830b12b22b7418184a504ca25bc4ad896b0dde312453680c5131d029e2f584ad097a0c2c4ac8add06060c5c252801b12ee25e44b7895b0dde360c077812312861f6c1a180bd014e26f22f5c30b12b200e418184bd095a129400d863b14da03144c984d112d617ac35e863c8bd70c5c18589590c7629b425280c500720c0c25e84ad07da25ac35e85eb0c960cdc19c808912b917ae31d8a6d0616256425284ad097a2b745a7880714c203144c887030bd600e4181831708c61af432587db137a0b0c2b985d503ea05d443f464b936219045114535929a2a3218bc3170a6a256425284ad097a1a4431d800114da115c4b7463d936628943208a0e8c7713544c945358d22272a18bc4ad0d220c5c4e58958895b1a441888000862f1a4418b830300010c5e25e8add05b21294132801b062e14d45368c49068a25e44b5895b12c2241426083e9095a2ec229acadd068a2d3c4068a5917ea25ba25ec6910be20004181831109ee1c54185897712b20d1425e44f78e06032c58f44bd8dd61a440008311060617c459384a50036256c4b0890512f225ac26083e9020629b42568a53016202f43b38942895b03bc3758039100e2924433854711ca1284251837b08d21d8c55c8d7b180a146405e8919030e303a252c2650d221276402800084e709cc428448d9c6a0f8c20584531756345c2b844578c6a0f3c37480c5039a115c50e86cd0d9230346e84457839a18d44328861102229646b38dd08893031427b443793e6386c38f43ab867a0da64ab895885db0f3c26180b285371a4400042658d22316200dc6910036000212bc1db15a907ce2f8864d14de2bdc2d841dd83ee256a030c0bd132900fe482896b12622ed44bb401b98ea00fc03084bd0be20c4400d82650cf626dc12b83ed0c7a1b0463d401b86220c4c498830312b600fc03084bd0be21c041f7801b06de27fc1d28b6912ee324414d8cc105da1abc22c845703e6077463d42ed8e020a6c6608c9106de24c43258c7b0e721de435081dd16da07cc4eb41dd8e022c0c52b81dd14d90a6e2f88761095a1ddc35686a70aca18f41b481f280370c4418989310606256c01f8061097a17c43b084ad0e0230541768369003625ac2fc864d12ee0a6c35786eb192215945198c8c85db30543be85350e7231ec32582ec80370c44181895b05720c4c49889050ec200fc03084bd095a12d42f880390a420da44b583e901de128c43888110f6620740b882fd03f2006c53684dd0f9603141a18b94803700fc25e83110ec2340c00d897686d315242a286fb18f5006e1a286eb06220c4c498830312b625844828761007e12f425684b50072133426a896b07d203bc64684a3094a21c44de88110f6620741ed8a53176206c40b8801b038e1e64427406186220c4c181803f0e021d841d883a7056a211451b83ab0542305421b88b1137a0ce44b78b69095a17c44ad893112ee31ec375864b089215242a1817912d613746468061091a2c4c1b48585189d11263258761095a12d42f88701182a1dfc29a86a30b662c4c2d881c514da0f1c3d880c50ffa203c4318e36807f00fc188830312b60c0c1898c4914da0f3c188858f0e0218ec1d38845146e0eac2a488b10efe26f433d8575141224c4062896c807f0c4443f83ed04ca25ac2e38a090aea0fa401c870101de130401f836f071227fc0b88547137a206440d880710a6215c45d85c1094619942908ac719822c743bc403f920a190453684c1057228242ba83e90dde1c0460a8de10db61c6c397873b0e7212744bb89bd18f611ac648803f09aa2eac229884b0ee500fe2608a09057203bc01f81f903ee15d41f48961120a1bbc67a844906e6213c07d8c8f01820f4c462464189821bbc2318c4a8c770c4c31d40b3818e02ca31dc9310616256425e82f1189229b437680c50c8215d42ef863b12ee1cbc0d381cd131d1906380867b0bd626dc12b8ab30d8231ec4de8b9f0c8218fc71c89768c77031415c86ed0d22131c1e7890512c2324405c8a53118a203c6138add10c6188431985010c75263e5fa8a5b16f112f6188896e84af19ec2f58e4083e725844b58905071226f419e8723192a0dbc348898f05720bc43758039097a0fa4189893116da03bc0b88547026e0afc40a881b100e030405a882110ae095c18e831f09462f6c0d481f288930fa425e82b9007203bc0b884491ad60afc40d846b03ee07e40608857142603ea64ac3ed04c932461a3833d128612944ae4a33946630b2646cc8d0312250a646c4bf19aa02f44a14c85817a24625b6c931128625ac077891695c7388c17d498f85f6244e1818e228df7192c72086af0cfe115c037447f8f162b8c17d42ef8be62ff213fc6ed18da16845b685a30c5211fc2bc898e81870f5c0618b6c83cf) (ReplayFast.packedGroup 6 0x1bee0618bbd06a2311210fc0c30e662ef45a380231806265c001816f050e2f940f58a21039a28044fe821f04f20f3c2638b19090f309c407880d10c6296424385a48d5f19f435340bf817e02f44c6421f81861ccc5848bbc8047030c3998bbd1612008c26980c3177a1ccc5a3800302de2f940f5821e8047030c5de819f0e662d1c001816f17ca07ac2058c7d0ae215b422c84f30046087e13c8a21132e282c10f8a0080470d840a9802300cd087e063860f14fa1daa0b7c003018607ac0b784d7188105be0b78bbd01861ccc3ad8351066e2c2413c8b47000607ac36e8b8d180628844cb89bd14161bbc0018e5506ea073a0b7c003018607ac20580a681f3087c1118a4c8187000c06189d2814305bc05086bb01f118fe5498ad90b971c3c1f640c38006030c2ed8da7075e0ac4357845317ce1d5a1d7c00312e90c5e403881f1655030e061863f0e621d5a061c0031b4e27ac3af8b6503d62f9419b835106b609e451089bd132e073415d80c3033e122425a84d71402031c31e40c3800607ac510875f06b6265c3778351137a0aec5f281cd16ca09e419b8417125227a436e8b8d180602f41738807101e203440f886314b2188c18b8a01098e030c38087e6862f1d7c1a889bd16ca09e41ad833717ca000c0f58bcf08a6105c36e87570db61bec25a8489062e26a41d78aa10d5e1aac1f785ca8df7265c60180bd000607ac51086ef05761bec0c3804517851bee00181eb1442265c0e686ef057602f4173880d14b2188c403881f0dba2e34394892913d21bec380c3751ca9188e2bb86230b3d13c605f84f08df70c746d1821b180d12b619b8361095a294a36ec00315ea1b7429d8da68dbb2ef43fe8ba70efe1a8457a46d3818a12ec231800d17911b3e1878ac28d8300e437c89848d6f0a5c0ef825c8d47077c61546978f0a1a264ba866f80062b9a06cc0d904f1192e59e89748b23142470044878d921644243463d879e1bbc17388c5101e1b244318d3e8c77101c3ff4615857631e2307c0c71631182e6fd8a4c82b71e2401c816702b634e22f8cb2112d510ce1ba87291532316c36e416982d2260a13ec6190c5e0784576402b852a00ac730419396422a3a069c0d304f1023613c83c315e5012e316850d1c0100ae046835300962bcc1e180d700be10cc24c8193005609f229ac35d04f113de0c680750215137e00a875285130a2410a44bd8686048e09182788147028c2b744ad817a09e2252c6eb05761c8c599428b833a09e61458952825f09e434b826b04da2352095c66f10061a7a02ec2d5065a0cbc116812f025601bc4b1829700ba099a20ccc3b0a3610645fb4437991e10da246c64d13b5117e33e822d130110c63958900856b17cc51642a985aa117a14dca59073d0a2e4a18311128d09ce15c80ba84cb13243e9810a84c324841974257800622b2124c003188d07ce1c182aa83e315c42b7853909bd069e33b8abe82bf114c64f40a789962eca001c6910006000200dc2b9159900163c3834706d9000e18880a700061c544bb4003814e0c2c4ac83110606256c15c82651262006c4bc80050e3a1e1c00188dd096225ac0af8a6c80070014188801b12f21e1c05385f104ca24c418589591286000c536836d066e0eac1a2895d146e193462186a70e9a16042c1828b0555000e0028311003625e43c380a704ca24c4264890512c20c0c4ad830b12b2000c0af83ed12d603bc668895d034e2c141f48a9712cd069e3c386eb10e221a44088a670d95057e38284cd1555000e1888943000a006c4bc8787014e17c448289610606256c1858959146e19341ae86af000626f40f8868908b607144d6400386ba28dc00182ab129a016c5208430814f0c2c4ac83110606256c15c82651262006c4bc800512de057c5368c4912d6069c4bb878711ba05ec1bf8cd1128628dc05341a78622057c5368265060631244b58931000a13244ad801b12f20c2c4ac81a7031202f435b834306761fa44ae41a79286048c5f2415f86162564188896f0dde0994498800509920c0c4ad82b9007203140af8977034e203c406881110c629645b38b731a7e250c36286c917ca0d8456e875f0c3209ca0f8c2b503322fac1d941a7862225bc0af897704ca24c41858959018a1bbc181895b05721a4417282e315ba0cdc124415f86220f3c13289310616256406286ef000a1324181895b0572006c4bc84570e3a1e1c1b680651c6e28dc53c83370756250c432861912ba20443a682e505560714154894c814f0dbc4ae835d00060eca002c0050be2029c14d8a370c9a1abc22c844312ae256418184ad09ee2c9c38a89770dd6095c252801b12f2256c4b582b901de13041f4815f01961b4c57685b103e607141e38095034e0b84403880f14c2151c4218baf06f60df41ff81dd0086011407d41a787560d1c4ae85351285057e256829b000a17c418184f7164e25ac1f484a50982256c07780a712ae256415c871512ee006c4bc871d0dd600e45368c4308c615cc6ea4065818a145c1a3848314fa1f2a002c0a712ae2564256829b0606256c15c896f003625e425e84d10e0a123453684a504ca264c1f78575034e12bc2548d37112203940558a950a8214e4002800f03e20194372815f04c20cdc522892f0bd70dd44de426184c206842c6c4590ae1098651b806f14ba08b430a8c7b0d9e)) (q (ReplayFast.packedGroup 6 0xc540ec820b0bea0c1c65f8987066e2cec63f89d5126a24444ce842b0ae60bdc15c84c7018a1bc401c8463059603bc1f480cf0e8a375217bcb2713910a5e0708315126a082c2fa8cbf130e0c1c593899d02062722070ccbf130e0c5449a82cf13aa11fc1b682cf13aa07642fa8cbf130e0cdc1a28dad052a3204070812102520a5c0368c2f0507018c13340e1862a0b3c4ea8337197e261c14a82f713920d14000844b04160fbc49a80e10a1211fc26280c503b217d401c82830cd61c7455d8307085614844ce86d90dbe1b84259897d065e039453083e085070b3c65f8987052a0cdc39d8283059a0e641974283859e32fc4c382950e760c544ea833705ee27246d6834504160fbc49a80e108fe131406281d90bea26744be8a6108561b7c3708333065e0a0c1b7839d00de235c14b805b01ca099c259854500d910ae23d85b70b6627743f783c7004a1864014883085ef24d465f898712222ed470a40e1937e24446fb8a8f0e0e03844ce42cf997e011a0ecc1d9059e00046fb81e1038a32fc4c386f1018a0bdc02389d4859f07840e28cbf130e000416789d518fe18bc18a89350bea32fc4c382cf13aa082c00083070e3226745a7810314922724472859109a1082e0ec85f5197e261c38182cf0856078410587f9142110ae65f89870bea1c0c16789d5149e0c1c2c0847b17822b844f083c708560094014883100da30bc30485cf0ff31fe41f64831933a131c4ea8cbf130e019406280fd0de200044188a53101e292443188e51c6e2d745698d4908c2272439c84d1062d20c619b829502520552404c37518511ffe6fb851b17311ff61bd84848ff32c9c4ea847f061a261c63f836c8ec306ec2e7436b833615ba13cc67f0ef504de09b836a826704dc0994131826e04c20a6c14d04f1054e0a98278829f053c13c415582aa09e20a8c15104f10d9e1b382788337066c13c4191832209e202dc05b04f1017e02f827881af035c13c4147828e09e20ccc19904f10d5e1ab8278869f0d3c13c436186c209e21acc35904f10336066827880c7018c13c4129825209e2090c12104f105260a48278824f049c13c4125824a09e21d1c761074510fe3b0843e8d1f1d84347468d8ec21a322a7c7610a9d1de63bc8b8c8efb1df45c6477b8ef62e323bfc77f1719150e2a18b8c8d031a045c646858d0a2e321cdc39b17190e761ce8b8c87270e4c5c6439187222e322a2c545171915262a48b8c8d0f1a1c5c6438987122e321c7c38f171919fe33f8b8c8cf319e45c6467b8cf62e321ccc39917191c263848b8c8e731ce45c647378e6e2e32385c70b17191cee39d8b8c848f187c12343bb8dde1fe2168c3bb05a10a7e19f829e890b318c24241d38572074a289c6eb0a2505ae0c2816a80a30cfc028408b8df2022a17ac2f517ad1fa63758b32836b34140da423f967608fa3f3c6f511e91f4e3778d4a8b7b1ba42de435d8de20d72030c34700c103a61de8892805731fc015409f81d2027a3d4c2d316611c1619e8a0489771c1453842cb89760b2a3c7c6f112291dde37589088327064c6fb47758bc62a220dcc1db03711dce3c58b388ed70d1c48b448188ca12023b3c34517211d4e5aa8df68e9b031c45747418de22d0a277c6eb09dd1cbe43989c68e571cfc532472185a6211a2c1c6ff17dd06ee0dd8b7a8a031ba428040df898e037a17fc2a705fd03d62c180f48e3f000c3ba46f380061bca152c64d0549165613885948e03000c6d3447f800611fa214c0850851159636a856519d90c1626a83048df707845d0427584ea2f62210c519084119d649480031249107e20f86748a7714ec5c6449d893a24fa36ec9e900062792267c441099e2f0a352c33d14020a1c2848a04881b1ccc5a34205839a0d145d88a6b1879043654c881f05760cf401c810d0ce501ae0db847b16160812019c40d162500c60188033175e242a02cc06b052e01640ef826686a70d4c13c46578fee07f229fc6eb00721c8c15d8c8a8a3714fc5c6441f948e107c28d4123817a0314091463b932e294c4d7409181221a9227ace1f04f1055e0ab8278891f0b6418c447d8f0e0db21aec175126e245217bc62f068a11f46a442eb84f20d740a842cf85b2011a102c1b705ee02941758b1681eb191441f40af93ce0f7c2c0867d0cee1e4c54584710cae1164037853d0ada135c265848f07da14cc40482cf040a03d427a80ae8a67000c18c4513891a276c1a28a8089a70ae419e87210ce50c5e29c883109f1095e11687931235087e18e831f0452046c31d41eb867a0c5c3d8419d81823622079c1cd150e2ec2026c00308f601340798ac5050d05be29c88c681e7216c4038003079e008c51a86730ed626f450580f3127e115c26389d3090614cc28b827881e711d429c8003004628d433989bd0dce134c49380f3135e0ae45298dd104ae14cc4e9404d8006274c001804d043224fa061c6e70a2618cc3a8404d903e29841e784e50072000c0118a35125227a422b80c5098e274c71d89af0572019413c819d0a6630b41ae89bd06de0cf43918673194e0c7c46a831d0172203408a811d0356054c3ef8799009a323c02187a88047000c34887430dba2e3406184e50e6607ac5de8be5168e05bc0118c0313d228844cb8a010df626f419c8c9d100e203c40f8a9910c6087c50e84ed08c2395447d878f18b9) (ReplayFast.packedGroup 6 0x1b402389d50016271c00089bf122200ac1d5847f164233d406a81e31166206c46b402d860e26744ab80010016271c18a85dd126a163c1f78d61139235ac0fc81f501de261c15c8575008e2754375803900da26fc488802d01da25140ea8ab51b6208440c2819307c610945e585690ae208ac2a1819b00dd064e4ab898700da011c4ea800b138e126424880b108c22f7c27789b4830b13041f486270aea177423f844b19ea035456d88a1107a1d5433383cb0f4500b618a800b138e035c00b8957130e0c1c4ce82b907de000402389d50c4e15d42ee86eb007201b448889351ac225144e481df00be0fa455a80ef098235ac6d881f703f2084c01683c707ee20f444a8445089e219c531897b05a104d61a9822f0e4204a419940ed80da002c4e3888d0786033424940b789822f52036c00b138e133426c89351392387405b80010016271c26a844b008e275423f84d9126a13344e483ed096a244409a806d01da273431386e712be17bc183899d12ae261c3b3819303de206440d88550fae222c34f81b1100606140d141ef8bde112c5d7817103ea175c3328695117e232c46482f50f66222c0d88bb91165064e39183ab148e337446f866514c207bc2e940ed92be002c4e384cd07da02dc2f387030b0217540fa85cf0cca01b400084d50896011c4ea847f01da0c1c34a899d117e29840c9406d816e1c0c00589c7099a0fb419889cd12be0c1c508899d03ea01b440b8193975e0da2036c0b70016271c26683ed12be1c4419889cd0b02176c5a2888d078603b426a804713aa11fc472806d12ae261c3758a4718fe26d459b873b055104d64af8307133a04d41868987175e09dc46b4135816e03b42f787030002002c4e384d50896011c4ea847f099a0fb440a881914ce21541378331139a160403685cf0cca0a4434d406d816e002c4e384cd07da1c442f78581168a22340768703008e275426a847f12ae270c4c3806d148e1cac4da410194c2219c6b240ed808e27540008627149e273206ac0ed030a14a455440b792be0c1c00589c709aa13344e4800116420fa42f085c90896011c4ea847f09b224d425a89bf122226740778d6b03c6257c67a81f703f2206c45488e91192203c44e897b016e0c344c386eb11ae0354459868b197a17343f881d281ab235c0b3886b177102de2f085750c4e1b9c3ba83f70c060f2c50a8523106a219c0c288831a71011e00589c70002011c09a8101016e133471540b7832604d400589c712be0c1c56080b713920fbc6af40b7826a002c4e380b7008e04044ab8987139a257c183899d158224d41cc81cd000217743c4866b12223344293852f097e03bc4da837d06f6035445f88370c32260a0c9c1350202064c0004101826a255c4c3800b138e000426a80b7139a1bbc2ee857502021b543688707177e124c3ab875b133a0f1c0588619066e1672080c00b138e255c4c3813509aa02dc4e6895f158224d42ba80010bba011c33580030e320c1c080899d1abe0ae44e48b931a1622ac29088110ad2023c1ca843a826b002c4e38703047e032c38182cf139a011c00589c700021e244af8ac1060e24d44ce8135136a33441aa89c9107613346af8331089613241f383fd078e307a17aca9910ce1e2401c80ef0a4e12fc17a849f0cca314209ac135011110ae237884b17650bd64338a6101de149c29782f5175d04d64ab898712be0c1c4ce82b9158224d416789cd008e00041ca880706aa04d44da43559532255c4c3895f060e267402380010f12002c4e384331b9613344e441358992112c19882b9072a203452c880f11161f5c3c486ef12220d541ab81cd0c5604d46c98abd0b3e0f2c1e98bac847f17bc4af416589aa08fa023c95f16d6002c4e38ac1126a26ac4e4830d008e0c1c4c389cd133a0ae40b2836f02e2205452183950eb5059600589c7158224d44d589c91bee0c1c4ce80ef061a011c4e68331130e0ae4377885902ca13542608b6b0efa14843ab875b0c320e54403880f101a219c3eb8a59093e08341b381cd17050e5619b86ef12960e520b2c00b138e2b0449a89ab139237dc2608b6b000202dc6208719154e2734183830d0bb60fa42ba899d130e10ac1b78547112a36ec0b2875688571df4688877a87c336ec25e81231ca50e66005895f00020e6425e8be912890e664af8307133a002c4e3895f158224d43778575000217744df89110732059441b89b50ea61c640808d5f0992272459081e316d6203c3ac8b2307290e6600589c708e222e419b8afa872b0d9c1ab88bb13690bde06a87ce82fb12bc0be843e852f11fc1b6420b8a4219943bf41d994a238b45b18d90819f04945f1400b92be000465f8987019e27341e783311c2a2b0449a80c5098e0384488864113920ae437889bf001613440ec862713aa287c45c8aa7136a0cdc1b385750f9602e44628807101e323c43184f115f1076665f89871222385406789cd158224d432089c900020f3c19880c5098e038400584d1151e309c3e5833703b2225444e8863143a11843628b2711722a9c08089d5072a1ffa0ecccbf130e033c4e68e15158224d40628331079e131c488864113920004070800b09a2217455340e18de20762005ccbf130e033c4e680010016275470a8ac1126a038445c41d98c5607346138b7881c30cdc1b387cb14fa2dca067c29701c2))) (q (q (ReplayFast.packedGroup 6 0x6041428141022a0caa1d0c97500160c2c0698977132e0d1c4c88df70006002c4b488e30a2e031c18989310da61c144b589bd0a360d5639d835481a7002c278899712ea002c181895b00160a2c1d084d50ada146c2908df70196176c06980030626108c0e686ef007224c44bb88e312d62ec40778807101a219c52c84c110650e8600583a109e30c2c4ba43a192ea25dc4cb83a101a6108c22b8968874320e400540d98b8e002a069c00b074214cc005828b0a6a0364278831900160a2c06944f180160a2c29a80d906261354297856d0ae2150c513854b09e10e8600583a112b614ce18189748743192c17883a101fa14cc4bb8ae700160a2c29a80fd05e214bc4de89970846189c2eb851b0846162c4b4833d018a3274407880d10c629642b684b5079e36622ebc99700160a2c29a80fd05e214bc4de833d12d625a42e9c039018a1af422445cb8c4e0cf452389690dee23aa297c73b071214bc48d43a1958624c21cec1f714990d4e1a9839d074201ba216c871085a21a22e4c67b0f6916ae3238c7a81db03b4037459d89ce30222c8c73b0269162e21185738bc62b9a211c9cd084625ba13cc73b073609e228acdf70e76291416585150a5d15a61a38517098e2f1a2afc0ef03c635ac1f488a911d207e456d80d512f633d4025883489270ac42f684928a9f0a2c1c4834f13ed135e1c4834f06590c86190855f0f2d03b639d8c1b045a0e8419582d50292051c46c8af704b901b6090806c81a7135c06980ec8a97024422a8e1119d914be6fb83890efa0ecc2a18a26826b0b4c09a45298cb60a0a12ac1290122054c4a682550655148e0cc8b1a8a2b1a1c3c944238622288202ac51500aa0f2443b844510be108a165c3890ef5067e06286f1059505be0cf816e89e308fc1d9435587121df2165c2cb1015079e39d877f065a1df4142870881b303641aa81e689db1cec3bf877b0e16152a26cc06302ad12de58d812100dd124e33d86ad1c8211642494499833201ba0b2c00302c90e7639d839d09310e8639d839b074112661a98121065d124e384867b047e084c1d744918a860aba243c51b0ef910fe2658a0a887728bc2f18a208873151427044338b021c245e086610d021cdc1f1c5cf060e0fb21e5c4d515ad0f161898a34875f19ec3bd43a1845a0cb21b1c36305aa0494197439989960a2c632815681db0d54076439586ae1d6a1c8c1790a9d0d564158156867304940a843318bda285c2e589e2861b292444c87d2860f146c385877885a307343d342cf8a361c2c50342a994a63952006c0031402031c348849d0542003460b8b4114921b144728ace85431a44263849c852b00245bb801300220f142ec42918e121dea13ec5ed075d090e5de8309075d02ce1e780b2847f0e4c1c8806e84271c2436c87390e6e2ddc2e741d58e721cdc4f5404183aa010471e41ff937a0ce44cb41d5808219ec3848b6b074a1dea0cdc2a10d5d062e2c48c128233280450589bd096e265a020c041132e0d6c12440418e2a075401180030d2200e44f489291442092419b835108020d844de81cd057601042ed89751caa062c0cd87330eae18645bf84e506ea1ca4403880d103e2a644008b2b1b46014416382230436045408c8117049e25cc20a85210ee2331c21c850f0f89066e0018b2f04920d444de837505620aec3948401039a0d8419b86ef125227a401c80230e0227ac0f786a7082e1094332849701620b9c403880d103e2a645958da300a20b1c3b882230436046408d8b59187225cc2d5404180061c5451080411ca9062e36d84710e021d5a020c24906a226f415d8401039a0d8419b86ef000624a44f4802316fe0dd43948807101e203440f8a591656368c16386230436046408b811b12e6168431b8243155e066c020818a83ab075410981fe8457104c09488d316360ccc0cc823b18ee0542109c40b00061c5452a8023144228044ba8e5505620ae410981ef0346116c0638b7104220214432840104ce20445e642138046000c50084c3079e084c1878286842719440e68619090e2de2108c1cd018e2dc41a18b0083ff000c38b41d583aa2cbc1d741d5800607544f5835b0006193c5c0897503df17b45ad41d5932e000c50080030e2a288400189eb17ca008c32781a316e62194408860e83470d843af419b8d1620d42768cc4832711bc265851b124d011e3ed8046830b1f6c4e9409180b6054a036c15304a20caa015c5e50121002e4e98001800201b40ff400192be00ac4e6800100da002c4e385f5030a1c6207ac6190c5e07842d9400192be02c407a802b139a011c4ea8957130e1bac00085f5060e26745298a4911ca064c6fb827d1a91064e036802b032627320b4c1f90f7103d601589cd12ae261c023800b138e36b414a8c7f01ea033406b888d0b1605a207ac04712ae261c63f8295066e00ac4e6806d0016271c0c28ad701ea2a2c24c40f581ea1cf439083c31749064e2fa8718830b1b54249416985a604d439e83a081db034c24c402d8cd6237c4738a631532215451e8c7102d23132015c95f07de000402389d50c4e15d42ee8957130e1bac01c800b138e26fc4888307133a0ae418a89351ac227241f480ef098235ac0fc802b156a00b43b5892b017a3214363880d0e0a060c0c3809f0e5a296428c83ba805735ac0fc84c101de0fa44ab89870072) (ReplayFast.packedGroup 6 0xe241a7827907661df40b98498872b0a1c50084c50a1216f200fcac50016015c21183950622007a1f0c0bd171e26f200fc01f15ce18ac4cb81cd127e136c1f0401f932e0d0c0e686ef007215d434880030dba127472a89ef0bbe007c091818905722dfc1f288c50882201c02283f314c2298c5068a90872b108c005836104922b9c4cb8b6b0c2a0e544de439b932e39541438b7885230734377850b04221b34148433380160c3c344423b8e760494372832f06660e6c309823a890f1c242c486e488db1c2c505427f89c233b2064c3cf09861bbc432889f09022be4647863d019209fa202c05f114d0fd632d85aa86b7320c3ac8c450b550d661b3875a8523130c5344209825227aa0a1cae3135d028e343829080ef055c051815280af015c0118b6b0016108c03b82c906120c3c18883011806050c104833706c20d441d289bd06b2044c4f489291416265c4d781930dde02f445d8615057e201c407880d0e12219c3eb8a590efa14841fa43598016015c5b58209074a044c2118077061e300c1808311061224a45058997135e190450042af855e150c3be41a18342124428a42099c7a015a0f3c9bd1416265c4d78a0103fe174a0cfc09118de055a099c9291416265c4d7819f140101de005853300ae2dac0058133158601dc3be8df7168e0c6203bc14300ae002c5b581331586300c3ad835b0632256c005805706b6256401c83510c0a108c1b089bd1176201c5308cb5101a296440787d710ce073405e86ef16d6148408987570c3225ac03b83f51745050e02b813980162dac200875a8267002c02b8b6b01a70e943ad40578016034c02b808e82271c2c24340b385460e82047c3111469015e236800b0266023c06984230622395449489e90dce0c244cb8139068e079c4de80b31416073c1b886e71256201c5308039194e203452c880f0f5e1f5c43380bd068e02dc1fa804500861a2c35487b710fa0fc4202850502362c9402b81428167108c00580d302660c44047846d0612265c09c81e7137a24a44f481130f2615b425a84cb01662802089c4230016034c0998311011e11b418489970272079c4de87230dce39544958a4911ca1dfc343867f07de044c1678acf1401079e3738e551256201c5308347057200e4494831b0e761df43858a0b01de073c29782fc8273034c211800b02660c4472a8309132e0ae401c846d01fa023c3bf86651c7627a4373828b0272282c0d089bd0e460cf42b7844303ce14d431a81cd041203cc403880d1492124c530886714b22394164843b194e160c63687511b0a16720f3c42312360ecc4fb863504120a3c164843b170d068639d834f0a9e1df436b81e68273002c145846d01fa023c069842302660c4472a870b0efa1cec39c8737137a27ac19e856d096a132c2b78a01050e114c3e583cf022610ec613408f81a6108c005813306221b9c1b78389047e11b404780491415045e18e831f0436165408b87f6809339540778389137a0b04391823f03420dbc18483a50092265c40a833d039e0afc41080b101870c7c08a8150811f26f41888e5505821c8c4f486e70612265c01c833d011e02f43b5892b0326201c5248a0114c2207c472851705f20c7456780c3164a06ac1388621043d023e03881390996023a09cc33d007203f41608723125227a45008287098e0f3c64e892f0ede02e4403880f149203ac40a881f10c6239417c831d0a02030c138893c8267034c00583010846002c069846d02720c4428d8543055e04cc2a58a0b06b20c6c72a84c10612265c09b8bfb19090d66211800b01a6148428d8543055e11b42a58a0b05160ecc1ac89971176201c406886714b2160e21181cd0c6a395437f80ef0dce002c26080f3093e124c364843b0b3d152e5058e550dfe03bc49486e7137a0c244cb8345057208244038a6117460bf428a852f89821b1a28ac28b069e0eca099c51b0846002c069846d02720c445058e55125227a407e8543055e14ec29086e706120e844cb8347017a073c4958807101e203443387d714b204cc1fa89bc88631b642e843f58dfe03bc26080b70b06127c251804507ea0fcc364884f191e168a099c73b148a095c196832b05aa04ca09cc00b071226f409c842308da034c21883111caa012440a8a43117613c618489968863146c2184139801608fc0d08389137a0dbc236851b0a42034c21184f108620c444f489291caa012407786ff0582205440d88570b06127c234871714861b9c09c87b10c4e23da278c00b08da146c06984c1086111b656580d288630c4450542eb861e24fa09cc33d0e46290c4108a670ce60c7c3a880b1022a04e417543bb88da213a1d0c28b0a6a0eca168c7090e6e1a043bd404986de0e240248ba281a7034c4ba419381ca03bc0c98a0a8277132c21840d981de02dc260813a81a725dc211800b07420c2c4cb86ef1bee032c2ed83030626000c069834701b202f44ad88e31256203c52487af11ca0eec16884f08777108c00583a10616265c37780d301b237dc181895b1256203452c880f0fae201c0018ae7120a25841a380cb0bb6135418985050a3210c44b58a6101de2ebc0b880bd0dde13041dd86c68863146c0c980a10ad90eee01c8a61194e0ae43778171016e0dc40228835077611ac21844f1932e0d1c6fb80030e0a1d444de871b0712291429785150596)) (q (ReplayFast.packedGroup 6 0x20341db8a6115321f5c4318a5910aa00c4635859f09ee04bc3df86c31205026e08389d10135041e121809a81f30cfc07c8b2a81e71e7452687e1023e1f0205dc2c501ce07f40d887f6813719bc517801f01e61c7421186350e86026c4cb81cd0dde19d436e82fb0d12395415c813914020504199849d09b6201c407880d121a081405d88670fae200452c85050a32051436481070b3d05162f6834308461bbc01c801f029a2e740a284530f26080c0cd8bf30cc5053601c84b50996282c0e780ef0ec6127a0a2c4890ada14845d98a0b01de29ea083c0bd05720d0c0e686ef007223342d283fb07f216fc5cb8107030e04f404e8611049a08743244141884603cc3a1852e827318d40638acf14d63742079c66f132e0b2c00f82fb01e6096c1a889bd05761ca42118a2f008215d4011809b06861bbc33a86dd1caa0dd4199849d017a12b40c482bf100e203c40f82c30f5e2cac028831f0446051408d850f013a1922079c2cb0cde108c5178023132e026c17d82910081026e2118997039a0bec3378ae70d12395415882b902720b2c0a0828b029a28045a6809b100e26f45308515061e0dbc4a6849d08b205c421f85708137007c1ba83450572108c0e68b4d040a03cc0f58c25100e13ac10d8a61103e16642bf87f5013605843ee414d932e04e4165868905f6108c1878457093905064cb81390596007c3378e55057205ec211413985f62b9c1b0824880b313cc0a840578e161ce42a2877c803f002c1f0801f132d00fe0858105008a03bc07386a90f8d007e2ce803f0272015c211800b003e02f41a385110dce153c02c86271c0223ac408892b1c4618ea02cc0bd068e062428886e70cde1b7433a8a2f0d12050c31d8807101e29243eb87af11ca08340a08a0b022a1c2c0a689bd0e760e245228c1b055609e4197877d02e60b542a2806f114e1c7c02c414d817a06241a38511028200e437387230a3a1c1408d84210c3218842e4879d0aea008417687c681db052419540a381ae229a01fc01f001614d42ce80fd084604e4373874300ae0a0c34886270f160e3c2a780a3137a164401f819103320ec4037835301da08b436b82d5065603440a48685075a097432e81c5081208940ef8968807f007c2c8873b0016153c29a81390e86015c119897512b637dc1d9877d01a2289c14c854902f20d8c01f832b087a25a412880d7029908ce00f85910e76002c29a82a3062209d41978353065a0494094805b0466229c4f5890700b109d6005801f0546164429a82d5114e017c0ef825d0652054a051c42302721b9c15d833d00ae1e2c3138a4711d6204417081c907b6236c474888b11ce215446f853f103e2984391800b003e0e3c01c80310f2a116c0c08191033201bc13480a312b6329c345845104ea0c86348858a814709a43ca83111caa329c3458451014609d64c182750641028e2ed85dd0e121a1c10184310145116e09c80570f16108c3138a470dce239c42a800b003e0e3c29a83b3051e1dd21c7c53506de0e241c7823f075226f4302805b067a291c23c88eb022a20443c0814c8507007c00585350b3a03f421181390cde2b9c3448e551c7628dc24889bd0b56246c0c8819900de19fc005877f003e28dc29a842302721b9c02b82830c321c7c32986a508e2151413f42838d561a9c22d820f050516ae07e8a37092226f419e8723057214d4373836f047e0ea402d809102ae0454058831f15be18ea2d1c67f0d4d03b61c48535032206640764491871214d4248891b0dae06641a9459d801616563678b888b13381c5d740ff81ca03fc5d44573862225da1adc31106b504e609c83e5001504e600f81388a9f0c0c71d449997ca2b9a20bc36f16be08fa1f2c08f12ed0cc61b78bfa81870dbc1d480c2859728d40018a30803f007c108c3e1001505b60c8849881a31cec165401f8846265c0e6821102da0d0c00f89750d1225dc31580d0803f05b41088423132e073400580570622136c51a8e55100e144415c8a61003e2a6a0b6c2110846265c0e6816d12ea1a244bb862b068a034602b847f0006108c2c580d082db08442118997039a002c02b831109b628d472a8807149218d453088e5003e1d9c52389bd046a15ca00fca35003e1c2400580570f1628bc2f6867b0562390435382130cc60cc40b683ae8423265c562854f07ca002c188893100ae0d0c2118b6b039a0c0c4ad882f042225ac4b484cd17150f960058b6b07ca1f0c4de43e5932e395415c854f0686108c0e686ef158a24fc05e82e7101a2964407888b00ae38ec4948211140220bc6e28a0b0312007c005804115ce18ac5b5870906361624168877d0a4215143ab8a39082e212c25a83e5088210ec02180e70896167c2ad84ff145116262118ae70c56007c005836f047e01c421d854a84230ae437782108b070d843ad454f80160d8471e454b85760d0c0e686ef05c2065c18688071046298408b88d489db15ec452897a896f0dc441a42c18582213c548401f8016007c1f0c3090c9508d615883890e760d3c24883b30dae23bc0cc832d09da12dc11a8b60803f108c4cb81cd00ae007c4ba86890c5617741f0897708fe0d1406843e1932e108c00f868900162b144988b6b0eb60d841a883e0803f108c005801f062214ba299c47f148d14be4cb8e5501e628d226dc9971caa2ec451a44918e76) (ReplayFast.packedGroup 6 0x2b9405dcc4501b5029e39e8720811f023c4af808f1592023c4988077021e25dc0538691003e25d42a783e109aa25644ad80a90a6a0a2c2b8856d085202ec0a984f30721043e2008c4507ea1d7a054c4230dde007c1a3892b14d62552047c08f062a274c187808f80ee02a4005808f08020c4457540a980160f8403b82a3132e02a419b8347067a0a2c4de83110213030c051815102ae049420240a3819a028a061c13517c21cfc39e806313d502a64cb854f00ee0a8c053801f0f0a108c373895511be23ac531881101520c445228e55127e294c49580b10516055c26c839902a2016c5058129024225340378b93023e27aa054c99714c200c454c881f003e1b0421186e700ee18144de81c105c6134c086893306de02f41d040a78d1219bc4e9830f15ce04bc3378e551c7630fc4cb82b9127e19d436e8077054e007c38e84230dce02a42f68109014e282c260814501660a2c1b78171102a290c41080c3137a286c4a68091055a0822061c33d0ce602c406140a78bda029a084c5ed0282282c053c4cb021e029a079cbf313d502a64cb82b9127e007c37c8077054e1c7421186e708f615d42ef83ef029a282c08480f312560d1c05e8807101e2034530881f119a1ebc52c8dfb02b626f44bf89f704ae060419580a9022a04fa0adc3750afe05d40ad831e8213108c2ef85750572007c38e86e700ee0cdc29a8a45021202f44de8807101a13bc1ba8a61103e29643b588d5063e37ec0adc0e703ee046c699414d8846177c2ba82b9003e1be438e86e700ee130407783e91ad637540fb8141028a02cc1b781710a8e2064403889510a6236c2e0867104b105161a38c850662073a0a0c077003e0cdc29a8a450bd6073a079c46f099603ca097cae70cde008c51a410f88a62e72084c33717f214d2079c28b073212242b685710aca34da01ec17d095100d600f8423158a00d438e878701e61a243258961120a25a44988627132e2c3426280c50072237c47588e7044a29e401e8a990f6621540e881c90b2e0f5423284670fd613dc52680fb0e4a09b463440f380160c44079403f8992112c21185e3057200e4313801f0f0e1c7437380770aea19ac6a1802d19ca337445f88cb11821d24301852b14c623343d988970aaa28f46e082dd007d03ce00584f11402108c1e78035140214242118ac5127e131472a82b9194a007c3c38077125227a404b871d09620a1c16c86f90dce29e471b86210c66216c432881118c20e6c0e48593192603ca01acac5003e002c03b8423006a1a244bb896912621e2416d810786b21ccc1fa81a2806b002c1888034819301140c68108806b007c005807705462b1421189e91252280472a8a35127e131401a804115ce1e241e785e305b60f844cb80c50572032427d8507020e050409781c50c7a043c1a586690289043e21185e3003e1e2403b863d021e0d2c30d8145905a25420a0c44b0f121be41bc80830bee2f742aa80450213042c5f68402820f031447c88f11022294444b859b1b31032600f84230c0e031422585e3079e1e2426286f900ee2d9c669885b10ca218442f804514c22a64630884110aa221c09583fd0d26042205cc12904c100d65008ac5127e131451a8e3b1caa295449489e9003e002c03b8423020e2b9c3c485dd0cd60f3c22582db15620f8430d8997018a0ae40a08951105a00d41a5863b017220440644035803e0dd401a41418846007c335878908962ac430d8629079e17742ba84c50df2120c669885b10ca01145318a9918c228f44fa8834827301bc116832a825f10042948be70eb5041e03b8be5001500d62118575079e00e42ef801f0cd6112c69883b9006a1e24558861b0c521ca413d808303ee23c452888971992120430540e182ea322432b40bb9a5e10945d9409b843a0884088407780ee002c185810680ef108c00f8077132e026c3c285e30ecd01fe188800a80ef265c083800b01360c8407083130176300c181812f0622256c15c801f0016041c23d8423039a1bbc01c809b0c56059403b84bd06a20d7c256830d032e26f418888071046322c1ba8305120a152c0288443030e0a4c022807e8177041c0058913020e002c2b9810700160384189847b0136265c19084bd0622258448280bb12610386083800b1226265c083800b01c215cc211809b0016041c0e682b90dde01dc1a182e10622203414d896880ef002c04d869105160d840d187db0eb61cc403b865e81c3026c19080e0825f002c2b9810681c3002c0838423132e1bbc188896906260384498411f853a080c11b86830519041e083811f146a11ec04d86910876007c00584230c5625d472a86f9187e265c09786ef039a12f415c8089158224fc05e82e1085a203c40687d714b216842cf83c70d920af450584c101de02dc1f984a081130d8414581a30eb602245f38077970201da097c09b1caa047c51a847b0d2210ec49489e90016265c25e85950177108c04d844b003e277c15c81cd0dde1e2437c862b09920b841868197100e203c4068887118623cc53087d714b20d94137815b0b42167c48183d30af202ec3ca411f80160f84005897514aa280404d8423132e07341cf889f10220c3c1cd41078016395461f809b003e1e142118273132d01de21780768127024c3fe40e1818a131421181cd003e026c3c4862b05e22de40708807101e)))) (q (q (q (ReplayFast.packedGroup 6 0x25ac2668c5a809b002c2ca801f008e01dc0058211132e1b040648a350802013412d8789084600bc05389bd06ea0cec39482b90dde062405e8cd114a63714505834d100e203c1938a61103e2a643eb84b502ea0ddc5958db30356133a053c211132e03240538cf3001601dc522873506b5029e0058595003e002c03b8a450422265c36080c9146a1cd46418047005e03f40c480bd014e282c25f852701de344c230827e814f00bc1088997017a011c0c4801f001601dc52286c1019228d412d8789008224a421186ef093610ec264844b00fa1f3c4038883117e041408585bf1b662de451d855d01ce01140e48bdd149a186c34a407d808e007c0058077148a096c225802f017a06243c4892914c201f45cd8265111e22240228c6110aa04ac30c883680fb2a6453080470896132401780bd0312007c3c482b908461bbc03b850f09fe20dc30c80a70fa21f543ec8a4310aa221c46d8b790d2a34e403e876501ce235a053ca61008e112c264802f017a062400f87890572108c377804d00ee041408585bf1b66039c0228a290256232c40880a716f1032621186ef003e002c017804701772bfc475881112561652017c00b00ee00bc4f486dd01760c0c01840bb8a6a2b946228a3f145620a432d807580220ed2018c95712b2267c15c84230dde00e400f83bd076e27b445e889507ed00be03b8031005e0c0c29a8aea805f00c403b8535025e02ec2ca803100ee04840868321025e18641f0899700ea00bc4828311125101d600f83750576011c3c4842318aa2a7447c84511022207446d8a90805f01dc018814d0242007c1ba8595021a011c1f0878919a20c8409786470cb618644cb82bb08461bbc3608743069a112c06488071076220c44a88bf11b609bc01788f9103a047a017c01f008e1e2422586950cd21a7c13784c9009a01dc1bc8727005e200c28f80750836377a064c0470896132400f83750f121ca403b842314c2207c54c8ca702ea15fc64485f701061c9c39281f501ce14843328295082a045419181ab176e03844b980c1019104be01880770a6a1d7a090c535044d047e0ba81ad0a05043603b84988063153c018402f808e01dc2b1826f0d3e063401788028187016c13340a78392323c3cd898a80630f940188e24807f30c422388eb03a209ac40881fa8063011c00f8787084601dc2ca803507c2265c37786c1014e00c43378ae70cea1a240868a370a6a030c051815b03220664076806f129a1c7c1168129065500c621185750bba00fc0188cef165100fe023804d007d029e2ca8077006a0f844cb8047003e1e1c21186ef023e19bc57386750d12029c086c9bd06ea0cf4633809709fa308408683db11be10da053ca370a6a0a04051813f014d047e03b803507c2265c023801f0f0e1b042118627023e04844ae8a4711be23ac530881f1532204401884d282431654023801f0f0e01dc29a8121030206440cc8a27129a01bc116832b028e0524092825d1afa06d425a8141120a25ac293837f01de0df4097414185020592097c691008e007c3c384230b1610d42258d391276223c3d981b08243011c00f87870b2a01dc09780d7019a0504090896b050221ba090c0770a6a133460f882b08560efc0a9822f0242289c131414180ee14d4023801f06fe0dbc0a0412f80ee14d4097411f8846189c03b83e1132e011c00f87870dde24a44ba811f137a0dd404b8a4709fa237c610810c823f01dc34885350502028c0b08191033203b41d4806f16a2047c11689eb0656018c09281658d46233a0b0c07702b714d405340ed8a6a06440cc8a27129a01bc11680ed04c504be03b815102ae049402f882b119e04bc24b414d809a01dc397413f83220664037894d08bd0246494831311fd023e1e28940809b11ec01ac035008f011c0478874808f2b14047804d001601dc0238957027e01b6145853500da0e9c4a6805b0122067c0ab8325004e0972036c28b00da0e8209fc08f00160134188813f137a255c4ac801f084619bc49886970b9505061d9806d8a6a01b4513404d809a3952053c15702a2018c02f8125025227ac05388a681e71d1c300404d811e002c023828b00ee14d44ba80b3061201344de894d070e016c048819f064a1ada026c93f12ea007c005804700ee0c244cb80c5027e108c19e8673100e20345248a61103e29644728175165625540fa821715ce03cc026871e81e7002c03b853505460c244cb842304be098c02681c5041e018c5fa80f2827f01dc0058047027e0c44083c10712ed04fe03b800b008e14d45758a34808f002c02389131caa011e00f80470e3a04fc4ab866f12b21e143b6413f801625d4278893f084602a457382a1079e0192023c13f00160504188804712ed05060c28a34827f26f421186ed0282145c1088997018e19cc38288070c4e1884319881f0a7e19bc09f8e548283002c6018141029a0f9209fc2bb0676007c394807706ea0d745958271027d053603b801f0016100419d8c9d101a296401c82bb0e52108c37688071916207c530875f02b618641ae8b2b16a6053413881ab0b32140c3fa81d107ae1fec2d285770451056e4898e54829b2174211414187c2265a03ec4230392007c6478795149a2be4334872518d21a5403e8848827f06ac10f412f8db611c4390408b94c2022c5d18a0a821f28d42008aea81b7) (ReplayFast.packedGroup 6 0x1c00540598422082410681050c1202bc330403f820a067c0b240078432001c51a403188e20d3c09480591259001e003803517fe0b6438e83450062071449489af127e0ae45d8880f101a29243eb880111ca019c517803f1866021430c80a904d61d4415e84e508e214645058497039e130406c8c85004e03741bd837d00e6010c09e8095106a026c126408592ea09f40cd8793041202440538bff05b207f455f81ef056208bc1e1867708b20594037853d025a15b449684b5099604dc0a28a0a80cf1c743c287e8807f07144d78bb1101e1f5c4038a61057200fc3c38067015209ac15e84711416125c07784c1174602c4049406792ea09f41048091014e0a2c01981fd157e07bc11780a30cee11640b28067024e053a01fc345038a26bc5d88a4911ca09f4348880715320ae401c820908f60e3459b8d7b0c3218e4048803f05162ae404584e509ce066c4de824318020d3c103836f13ed00fe0538a4911ca201c54c871d007208246aa8c21129e26f429381ad14162bf403588d08063001c01a83450e3a2ffc4d7893f007e24ac52488e5134e02145178785006102164958a4911ca203c3eb880714c20d140e486190ea225d4104827d04460ac40ca80851416132c63e408581de162406c403f806a2ffc00389af057224fc49483450e3a00e4104847b007e28bc3c2862f0fd22cdc4ba81c70396237c47588e9042204841068811111604141ed80af0cc217f430480130c7e23341df8085011626f409282d5069e1832042c9ef08960bd42748d32807f26bc16c8319041209f408280a7044611c401f81c9127e0d1415880850c7e080433e86a1042a00dc043808104f226f411e815b03861e1c36b8b9d17e206bc0f54279869e04a40a94085841209f408280a7044611c401982b9068a1c7401c83bf0146049c01789bd06ea056c3c3828b0d76053c5058067010a2e8c1b586ad102e1484332856082b709f438e820904f2237c40f8a99072e1b4462e402f869e234a003ca35006a0b6400381e10631001e01a89af005e28bc3c2893f17fe001c1a3892b1492239459b861904b225d2003c02f006a0b6414080070631022e1ba808a800f001c10882a3033e056a140c03505b2073618c8209042204840a888a682b7084431f8a851af21a320a8c0cd047208440cf8165054608240908535024e05440c88199006e01bc1018214805f00d451a826d03b609f4104807501222bdc16c81cd005e07143c38929135e319c61989bd019a03b40ad403586d200d207ac73702c9002607a800884ff2cfc004427b8e2a00220ecc1d9001100ae015800884f3144c00440338066002213acb4b001109ce37d800884e3247c004426f85de0022136c48d001103a615a80088027004c074415f82be00220f4c1e9001107860f0800884d71bcc0044245848a0022131c6b1001109862da800884b70a9400442599386002212bc9ad001106e60dc800883b7076c00442518bf20022124c4df0011090e608800884731e0c0044237963e0022119cc0b001108c659d8008845f1afc004422d98ae0022114c6e30011089e4d08008802b0054004422596ea00220cac1950011088e2ff80088443004c3c8421f8b5200220e9c01303a5087653a8008842317a4004420f94e60022106c381001108262c08008840b279c00441fd92e200220fdcab7001107ae508800883cb266c00441df94fe00220ebc5e7001107464878008839b27ec00441c993b600220e0cae1001106d659a8008835b2f4c00441ab85fe00220d0c2390011067e6408008832f154400441858f5600220becbfd001105ee5be800882f327740044175955a00220b9caef00110596545800882c308c4004414d9ba600220a3cda90011050e4c480088283310c004413f802614da097cb0f001104ae491800882432d14004411f8c8a0022086c643001104162db800881fb075c00440db83ca0022064c659001102ee32a8008815f0f6400440a98b5e0022053c3df001102462d88008811f16cc00440838b72002203ec5bb001101de2c2800880eb1934004404d8be60022023c7390a7611c4611402d80121604016403f801217945fe40358e2e274a018c62f06922cda017c0090bca193451b80af0d4d00b62db83d90865007e1c481a08027163c004c0770016007c0168401010631144148013001201d2016c01f13d21b740168030803f007c016c54f0015007e01a800b0422265c026802d0c2e050c017801f136100be00580770802036a00fc4230dde00bc023801f068e2bfc01f874e805b0134108899700fa002c18980770cde00b42008c451052020c009858700122ddc00880bb078612ec4374083801601dc32d8ae4805b108c33785dd003e011c3c48575001600bc03b8083011e024438e8aff0c4e00b2041c66f001600bc054857280fb002c2ca8423009a01dc00f800b014e100412d85dd0cd6011c3c489290422265c37786c1005e03f40c480bd0176020c4de89ef00fa1f3c4038883117e2af46d98b790aba28ec6a180e70392186c5264083805e265c05e84230dde007c19d808311da18ea05dc01f008e1e2401784bf0a4e083407782f6814f08444cb84230dde007c005802f008e02ec51a404d959a08444cb800b014e26f40268595003e011c337878906ea00bc19d87290572108c377800b017a33441718311100e)) (q (ReplayFast.packedGroup 6 0x1c10481408113001c10480888117022c104867b044a084a045c709041219ec1f140598e1e0e5a020c34f010d004e4ba801300530c244e9401392ea274c0458059132e001c50089fd135e0ae4020850b098609141a180c70052051c00989bd132e0d0c0038a01018e142c15c89290f1e04645e48a19100e015c3628815103e0dbc11f88d500e2045a045c059000e28044cb89fd135e0ae4020850b098609141a180c70052051c009870904121cac11781d1078e120c43288110e81010602c803513a5004e4e98c3f002625d2014c211041a08140e283c719560b9a009c9d3061e004c01481ff137a265c02c89d3008228bc3c489af000e2804104893f19a21f2c50588070e1e0e5c035c21112e900a64e982190026001c4cb805913a601045178a01127e00bc0148974805f0d0c0a5402986a20054003875d028e00bc0358129045e24840e88029004a0552009c01300b3274c02c89748113076c0bc4059861228d4045899701120164517878b000e2804049c34506da165202cc7090422082433d82b10d4e09ac2e7873900b20fb2044c007140214240448a2f0f160c3c4cb8007127e0a1c0998cfb137a0e2412c805704c5022e51a8997000e2804045834508fa0baa045c997146a1c743c3800714021ba428482590c321d24472830f10be24fc14384c51c6e0f1c11c40898cf609f403a8a370d4d00ce38486870065013600381e105460134130408782520954042c1990322253409c4081869e01ae11581290709019e097804d804a099a010c4af01562242003c0070fca0082023c367049100ce101820e8043274c0108974805b14ec2b64021861e001e003800100420054003870303ae082418883030e3206ec0d989cf0baa05d40c54021800e0004181800700021c0c0eb820900421c640dd83110366173c4e785d5011e04140ba8609037a059439c84868043001c0eb87030412008401680330c121d82019c1d70e0600041888003041219840578c1f03820fb40d9402d800e1c0c0eb820903ca01fc6294021800e075c3818001019600fc10480210192047c188802d006606b439f81c116ee06ca01fc47f0f120b2a016c95700020c44010897712b226f400083110c32075c38180cb005a256a019c03306221c0c0eb8209148a1ea44e783c10e562dda019c0a703d20702016c70303ae0824299839711bd00860eb87030412079412c8c52800f38ec0034009814e035c35c400793d2002410480070e1228d400a89d3006a25d41088121006635a40168227028e14ec4908020806b00542c1402d800e1c240048a35005a274c16c82090422048401982271ad2051c6228361006a037456b84e1074a015a01ac0ad014a105421c8ad680670824108812108e20f0c0a381fc805b00244cb89d3005a28d2010c77d082a05dc010401985aa08ea003c007002a004c4d7892913a624fc00c87570eb60224016814706a2265c0918027137a282c1ba80ef098205c44a48813102a061c0218821053d00664e98c3f000e274c0208a2f0f1224fc4d78013002a11ec1048997097a048c4ba82110032071411782df100e0bd4505834d15fa0e5c16a89bc8033048c26489d3008228bc225847b097a1e244948015041208440e8820d02420f1c0a3801914160bd4077837f19a21f3c55e836f137a0d5c05c401988e208243878afd124226f41ba8729072e26ec403883b07ce0b7c1ff8019038e01140198b2b18ba086c47c881d0a0500ce37c88231042205c4788ca701c100b600a8b46804f11c42658316802709444e9400993d21d0c0098009004e00d400381c5007226bc49f8bb10572064c403813b14c20bf40fa89750e120fb40f5402b809a0b22013c013006a07842474013801200d400389d3002600ac4ba401393a60b64009802712e900ae10884930059009e38482090422048401f873908e2011c29d89210efa13e41c98021815a04c2009c709041204ec18c83ed0422048411c81510baa08041df4009935e274c01a82b9000e1c245ff82d9041200240e280210162009c03582e514922394009802b014607b41e182b304221b94517803303a900ae07e89748043071449f87090412004c1a28bb114922394015882f0566282c517827d006619ec01081d500b315143bc402b8026071415c8709041225d41088121045e03f42398073004228bc3c584a50fd226f438d85a680430824019867b04d600aa009c1e112e9002649f80350572001c5ff820900120d144ba8211041a041430c80af03aa008400980670145008638480bd0a2223843828a2f137a0e241d7401393de24a4384803517fe00e4104847b042204841068105015e07540108a2f00b219843c5844b0c7e173c2fe841107860fb404a812b09360b544de84a50e4617340e381cb11ca23a400987a1109a222c27487c88043082410881210cf609ac31f8072801327bc49f826d145e00240108347067a028c2c889bc804302c4225878b125200e423d8a53100e203c5248a610fae222c4728ae91aaa012c6a380a30f5a101c4b281a50b2204fc4de8021194e02740d88baf11ae09dc345400985b200241a3833d137a16440e6400992ea09b4517893f0e12082410881210546002412b803f11c20754238853500e61b9454281bf006e020412e407387861ce456b840f09c2049c2a284f880cf18fc33d8058800f) (ReplayFast.packedGroup 6 0x11e0038a35132e011c2848787068a130c10c8bc7127d011e10c8a2f00ea001c2618a350a121e1c4cb847b127e0a1c5e3800519f60cdc4de801b01da07cc18c401b85920ac400d40079c7608644ba8001000e011c4cb892913d224fc4d784c9017a062402d866b0f12112c2f08251097a019c35986b5010a038c34e866d0c62187c149824b187237a416f408580021bd445f88cb14c62a643d985c30ed20bcc55e40678002178422587890cd60ae40c480bd09921bd458884411786201c407880d01d6011454c888b10aa27d451d80e30cda306202dc27b0591011e0008007002a0d84044878913d224fc4cb8a01135e1784225804703460ae400484bd024618640a380e3117e232c5308a99102200fc16f89bd039624840948084800f25d40038a0080370784164802b00cd001e18789970036016c00087890cd62ffc51a89af0e3a112c2f0806f0a6a001a037c62f068a3372003c00105721784225871d13d224a43c4866b000e26f419e809706ea00fc66e80930a1a23e440e882701e6235a003c2a3021207840b68007029230aa00dc9970036016e51a893f017a01ba00dc02b0592265c5ff801b007628d44d7871d0f0e0d140458091137a0d3c02d4091868a24fc4f4892906ea024c610809100fd024e00087870dea1c9c5838d54812302d40608375068a1e1c38e8c210d96362446f88eb0fbe207c0b58cac811702c4051807f00ee03f4524848b011d016e00486b911a202bc02d89eb04de38c4117816d0671016e0da81290a4600c201dc001056214d403a819703c2099c053825f00b600ec01b8214811303a4164408592fe0cba03fce3b0c7501be57f88eb10221ddc4d74063861625644ad896b0b2a24144b4806d12ba0cf4224405592622f444b4403f9b8e000200ec8ed0ce5004e42285a300dd001e1a780848003004c0008007002600fc3f280150e06075c104831106060c2c38c823704a207ec4ac84b50286087400e8b7700aa089c15b86f100c60d0c49c850b05c6203c4318483078e070412981b70fb60b5a031c035007f004c00080130616004c1818013007e0c4402a89770026075c003831103be2c9c0318959068e24c4035c29712b100fe01f8c1d002500fe009803f00020c2c009403f8026001c0008063007e0c4411b40638626004a01fc01300020c4401f805512ee00044ac847f012501560038968807f004c000803f06222564035810700261c0c0eb8719000e1374188821d094e0d544ae847f00b203142ca403f802600fc02a806b00c601fc4bb4063802600044ac8bd1100901560098001062201ac498801300020c4401f8977002600044ac80c50e3a01644de805503d207046f581e480ab14d400981d700aa02240648063081203b4092815280ff01fc009406b802600040038a6c80b3142467d40558026075c104805505aa0b4c1df83c100b10156009870304120154067872b0021015600981d70412015439e873f03722ddc1df805984e6273a02ac0130e0604d457840338f9a063a009ce3b002500a608e870c804b0b341c1834f09e9004e014801300b2274a009c013005200944e9803312e900a64e98c3f146a08644d789970572001c50086e9002600940458a2f127e131c0148517068e24ac0328b4114920f1c36288e50ea21864317826112e900a64cb893f0052001c0128013140226bc145801f137a0cf42e98a0b0a3625d4108856f00d60754213805480d70094009830702261a0411f845513d501560038209030a1094048401f803e0c62014c9af057200940098709000e280439c853b0efa0dbc1c489bd0e460cf40b18c9d1416201c23a881f063e045427c4025800e0824012809d0052051c03581848053004c4e9802504a200d402c8997000e280406389af005227f40118a2f002a27a449484e502de1f6c3ab8a0b137a186423184b900aa0dd425c84630686031c3a082bf100e203c078881f10c635b407c4059802a10340a38a4a805324fc009802513a6008c517803504a226bc0038a0113d224a44cb82b906861f2c403880d103e1f6c4de83750e520d740288117030e011422782930f7900964ba8029004a25d2026c0e5090900960268a35004a1e1438e89d3146a0c3c4d78997000e2804374893f00b218bc1a2874b14d61f2a02cc26304b1013651a80250f0a08444cb871d13a601344de833d13720162040c5211b4101664d78375132e001c5008209127e1f2c4d1880700b2282a026c41308161a441088007146a08240268661030901364cb89af000e2804522804d0eda021a012c9d3004a08440098a2f0562057c4f5826b034d00964d789d3004a26f41ba8997146a28bc04a8345000e2804040870f1416268c2ca408193a600944de8997146a004c5178095068a065418789af06ea001c50089e91252004c49f82a103e21f2c4d1892f0886201c4078a0b01ca298440f88430a7211d42598b2b058e0f9c10d850307a2010c1ff4025932e28d45178095068a26bc0038a010e7e0c3c49f87cb101e218c01286d70e1e282c48e8080804b28d44cb8013145e065410889af000e2804104872b045e0c3c082893f05420f1c012806504f1027600a80bb0ead00ce3848015042200cc0fd8793013a034c38480150efa0b4429d8a38813b00541a88389055e0eca04dc3430e81022e13e808a80cf01d403340958422))) (q (q (ReplayFast.packedGroup 6 0x24ac01d8b15100d002600085e10f0a19ac49f8009141603bc2608a770a5a237c44d82a30a6a0172004c785099600a41518535001d001e00088b50e3a1d0c4cb89af057224fc4f4892915ce001c49580bd068e201c4078a4914c21f5c43188e50036282c0048a010542019456785010b7e00941e383d10792065c548862506f61eea004c00115ce0ac4002802b02be26bc1f78009099600444de81370afe27dc0728c35095605fc29c83a304d638344f5401b8002219c05e803907d203bc26081cf016e040425085bf004a0dec02181f708d60442008c005099600442c6894c80230014158815f08de132c35d857102f615b471a80dd08b20c5c2a0833516920042004cae7056200ac0f08075032e06ac55f8459006d001e57382b1116a1c744cb89af057224fc01c89e91252001400383450012280414382a10f96201c407880d14c2207c43188010a0200c44de83750afe006c653831f058e039c08e80330f2e1f8c027807903962b44127403180021f2c40787d7100e298415c851506de25344bf892f11aa01c46d980eb02d100260008ae7000e0d14015803913d224a40048a0b07d203bc2608031137a0dd41a0857f057e026440a881b0182208442b82c70942128c23485310f2d00c6158851506de253415f8459016209c4018826a80bb27a423d8109137a0cf46a3841e807f22d44cb889b068a23ac408863a803b007401f403b80021c744958347100e29245308a9911ca31c40b3803a80af00041b7823f082e0be403881691b65007e002801e80970b3c28d8113017e1b6c5ab403d868a22d43a180ef028a073c5d7813706361b1a009c075005606ac12d81e108b208fc00985430efa1b6404740378002029c137803705121a3a01dcd531a8e270452f4029800219ac38e862f068a01bc6a4844311be15ac54c8c72804b061c657400f80020fbc265846f04ea38d4046816102b214e450388b70da20c5a004c4cb08de38d42b6808d0a7201dc07e8222800f06ac22c802b061e02cc29a838b000d00163678001001e112c2f0899713d224a400283ef127e27bc004801504a200d409183430312395415c87db137a0064505870b00361acc4fe846f004a206c41288c9101e0b7c0e581c7082e091c3bd86650d320a4c12082c115461c32012c70b002a1f5c55e80e5096615140a38756803700044cb8e55057224fc4f4892900fe11045e1880701ce01140218a6105822a443cc82f3038e30da00cc00105723812004ce3b001e28d43c5899713de24fc225801900120c6200cc061110a2ba2004c001135e003c51a878b132e2ffc4f7893f0bc227a44948005003600640f18a0b0e1600244de85cd14d600ea00cca35132e0d143c58bff127e27a449488e9101e012c6a3807f07b606744b2400980020d3c39d8a350f1624fc5e88a0113de17844f4892903c6371411680190012229a00dc001135e27bc49f800f0bc227a4494800507de07841518535003626f401481e308da0092014ca350e46265c19e89af05721e2c5ff893f007227a4494881b104a23a44078ca70096351c6aa807f07b60b843d189c50fc606a40144025800228d43918997067a26bc15c878b17fe27bc49f844b0bc200e44f489291116078c01288071492298440f88e5194e291c0258d471aaa18643d6825f10f2085c1f5831d031a12da012c001132e28d43c5893f067a0db44f789af125227a42f081e31b8a282c44587d70e460ae45ff803900fe0f6c17080c101fe08840d881f70afa06a45d788151042299c3f6831d1aaa0eea00dc535000a0e2439d801b010e098a00dc53518360a8c0f0826700ba017c13f83bf0105003e01282191c7600045178997127e27bc0028a35116a27a41f789af0572003c1a38511017a06244958cd508822f0c403880f141603940218a6111161c2c4ba841700560ac402b826b0d4e09c433c844313d6156c2128521029a12ca007c975000228d44cb8005145e006c1a289af057224fc4f788b513d224a401582b1046a26f4391803d001e201c4078a4914c2219c3eb886311ca01cc0338a0109c60a1c0f3839500fa14245b78d0101be14045dd870b0c4a1184364839d0df901ce00082b9127e27bc01c89e90c3201cc3a884170aae36ca03ec001132e0d144d789ef127e0fbc50084e3050e079c6808e370e1611841fd8c5f095d01ce000861904d61d4402b855314160fa45c2406785621a9c33c8067045e03f406d80cd00e6059435c406780fa023c02380a700ee028c039400f800200ac51a8997000a28bc00d8345135e24fc45a83ef0f962ec431d8875038a02c4137804708e22b5c00484e100e61c2c02b8545001e0e4c4fc404784d6059403e403d8e4600ac4cb8345145e24fc4f788b517a221d4045803b149223943a586190d4e087c35c867902ca01cc03b80fd011d00ee0008723132e0d144d78039116a27a44948bb10c760f6c0e581c7138a3624440841d11be23ac4748a610f66222c65382c1089a06340d880ef07d5006e29a83190056001e01d801a800b1b3c01e8007132e001449f8251005e00d201ec005004b09ec51740058432000451a8007008e2a7c30c866b154a265c38e87870bc2112c0378b2114161a44284847b07de138c49f8287000a33ec29a89bd00b60c041c180250e2617ec114803c80b703b429a831912360a8c0f080c31299) (ReplayFast.packedGroup 6 0x44ac83450dd617840008959007224c44b5895b07d203bc260810312d213542b8856d08861484251887110da20444208a53165a0ff200dc01305160072009c01300360012009c0050606004c002847f12b2003c188800d06260d143758039003f00042f08931120a256c4b0896b0992157a009c00506060014189847f001e0c444ac800900a9003e002831104a225dc009800506260c0c007828b003a0c440314013801e001400184d500250076002800709a2146c2b6400f84a20f94000800508fe2564375800706060c4c188800d0bc200e4498890512b62584264800f12d200244b583e901de35ac0f180d519ea07e40ee881b101e01a446b87f311660eac0e9400f80021324006844b000a11fc0038df712b2000c062850900d601644ae873b01a20d54142852109ae156437081d9110900260008005000e37dc1f784cd19fa11bc24a8545004203d40d04007800a0c4c601800506060004003800512b2003c00e801f006a048c004896912b624144b084c701360ae4403880f101a298440f87d7004a1f6c4ae8375152201440e5804313e1001e000800d000a001c00e801f006a027400a84d50eae1f6c188810d12ba256c0ac872906ea0f2c23880271c6a25ac06e84c101021f9a00fc57300090076000800f001a1784002800712b21c743758785068a18bc44d83dd11be23ac1478a99102231341b7801d1256244a00ec0010a2a25744048912801f300c002831104a225dc0068785000a256400f801d000e0944501856913b2003c4d2401d98060014188825112ee00343c2800512b2001c1818311003e256c4b480c5003a01b44ae401f98060014001800709aa004c188830304a200344ac89770dd6256c4b0800e80270a2c29a856d0ae210a40ab8153019a035c174808d02f604d2004c3110009001e002880500120034003800512b2004c0178a6c8027000400289590f12112c2f08013003700d42b94013800219ac38e86eb00dd00260028805000a00340038303001200141288572801300144ac82511406002418880010e3a132422587890cd600e44ad890512c225a40628509153e2aec30e852b0a4a1eb40098c39190e21240fc8bc4802706340228264801b19bc0024007800a0c0c000800500060fbc6b0800715cd0026000871d0ee618b447388551a85001e18885f0800b086471d8001127e0014003899713d226bc15c800d017a004c5008009146a0054128809b0686201c407810314c2282c089841703961e92004c001127e004c50084c7001a265c4d782b90012001400389e912520fbc1a380650a2e1d345a083d102662dbc40a88a30fa2119420b870b0b5a0fcc02540138002265c49f800d017a26bc15c80090bc2001c01c89e9125200141f782cf0326282c1f484c11ad607e40fb8013068637740c181870eaa1a2c440801b146a00543ed8757137a051c04f84ed09ca1e543d183f10396010c02983cd0946219c3cf401b80020d0c05e8039116a24ac3b5862f100e2924363870510ce15ec28285191812128a009c00107de0b3c50584c107d2064c01c8251021e2ffc49580118ed6201c1b7886714ee082c251400d8002265c4d782b900121a4449f8005000e00e44f4892907de00d400f8a35137a0cf40068a01050e131c3e58103100e203c5058a610fae146c3858ca700ae044c3bf86db0e6e15342598269009900360008005006a28d44cb8007003e26f419e8bff135e0ae400485e1127e00e44f4892907de11ec167819314160fa42608d6b12ea07e4006862f09da004403f82bf1bba203c0ae801a802300046b581f709820fa4391833d0072030405a80110f321f3c41d88df0ea21064438881d00f60b02006c035146a012405940099c76265c0028a2f00462ffc51a893f000e27a44d78009068a004c05e892b101e218c0148a01054215a403285170a021e341e4800d11f618943d640298002265c002802317fe28d4495880714c2001c49483ef059e282c260803d056225d2009c997000a28bc0118a3500120d144d782b9127e001c01c89e912520a2c00f89bd0026280415081e70f96146c403880f14c21f5c653805702260754229856e80270004003801f137a265c0028a2f004628d40048345135e2ffc49f83ef059e064c50583e90982004c03f82bf101e0dcc1b8801b8fae1212009c975005624fc0c98a2f004628d44cb89e91252030405a8011100e237c26d8d89038a071c47e817d138a1e340238a4709ca2b42008c001007229844338101194e128425181f708d20fc44e2888080130014517800700260c62003c2191c76000449f8997007200141f789af000e28d400a802304a200d40918231145e0d4433585e1137a0dd400486b513fa1d5c0a3802714160fa40b88cef0b81002600083750e5217843358343057200e44f489290552073c15f8807101e292450580e501d6039c40f8a99108615ec6d182c70ee2046c290845d14be12ac43d8445096a382c3cc40078632000445a8997135e0ae449f803913d200141f7800703020a2c49580bd068e003c403880f00322b9c5308a630fae282c004801114020a840328b41021636cc22080250d920fec1f98a9105e61712008c4cb014212aa004c5390ace09ac1384007916a26bc49f899713d200140038785001e0024143801d007e26f402d804104c5003e00087850cd6)) (q (ReplayFast.packedGroup 3 0x2b9c006895900021bac01c896b12b624c41f484c1125603bc008400f800200140048313000e0fbc268851b0ffe12ac36d847702260e4c07b4009800a0c0c004800f001a0014188895912ee25ac4ad82510686171c0c480bd00310026000800d000a256418980091272003c188866f126225dc482896112b625a40c484c904a20ae4285809b0686203c5b78bc91506218c232848307e62662007c00506060014189800f000a2564006834708fe1bac18880390006007c573400f800a0c0c002831312b200341a38311001224c40358968801b0014188800d001e004c01a828b00360c4c010801d12ed00861818004803b) (ReplayFast.packedGroup 2 0x160f840028303000200144ac800d000e37dc188800f00120c4c008897704a20d0c00a8c03017a000c57385e1007225ac4ad87db07d213046b58019020625740fc81dd0302060c0c38969013e03ec26a80cb0eae005c016817304660372008c005000e0c441898003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  intro h20 h32 h36 h60 h92 h100 h110 h122 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3531,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z947,(R Z4137 u60 60),Z947,Z947⟩,(R u36 Z1843 36),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z361 71),Z3757,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),Z2138,Z2843⟩,⟨⟨Z548,Z3896,Z548,Z548⟩,(R u92 Z1425 92),Z2335,(R u121 Z3026 121)⟩,⟨⟨Z758,Z4013,Z758,Z758⟩,(R Z1577 u32 32),(R u121 Z2516 121),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R Z4155 u60 60),Z1030,Z1030⟩,(R u37 Z1915 37),Z2758⟩,⟨⟨(R u65 Z415 65),Z3784,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1217,Z2194,Z2888⟩,⟨⟨Z628,Z3928,Z628,Z628⟩,Z1472,Z2382,(R u57 Z3111 57)⟩,⟨⟨Z804,Z4037,Z804,Z804⟩,Z1604,Z2564,Z3327⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3656,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1077,(R u101 (R u71 Z2000 71) 101),Z2783⟩,⟨⟨Z454,Z3827,Z454,Z454⟩,(R u57 Z1248 57),(R u36 Z2232 36),(R u57 Z2922 57)⟩,⟨⟨Z675,Z3958,Z675,Z675⟩,Z1509,Z2415,Z3155⟩,⟨⟨(R u65 Z856 65),(R Z4066 u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2615,Z3388⟩⟩,⟨⟨⟨Z291,Z3712,Z291,Z291⟩,Z1125,Z2064,Z2803⟩,⟨⟨Z490,Z3874,Z490,Z490⟩,(R Z1310 u28 28),(R Z2274 u100 100),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z716 7),(R Z3985 u20 20),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1542,Z2460,Z3211⟩,⟨⟨Z903,Z4092,Z903,Z903⟩,(R Z1760 u100 100),(R u36 Z2653 36),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4142,Z969,Z969⟩,(R u101 Z1890 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z366 71),Z3761,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),Z2142,Z2853⟩,⟨⟨(R Z571 u28 28),Z3904,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1431 92),Z2341,(R u121 Z3036 121)⟩,⟨⟨Z771,Z4021,Z771,Z771⟩,Z1583,(R u121 Z2529 121),Z3272⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u5 5),(R Z4159 u60 60),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1935 101),Z2765⟩,⟨⟨(R u65 Z424 65),Z3791,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,Z2217,Z2908⟩,⟨⟨Z635,(R Z3933 u60 60),Z635,Z635⟩,Z1490,Z2389,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z817 1),Z4043,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u92 Z1638 92),Z2574,Z3334⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3665,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1087,Z2026,Z2790⟩,⟨⟨Z460,Z3831,Z460,Z460⟩,(R u57 Z1254 57),(R u36 Z2241 36),(R u57 Z2926 57)⟩,⟨⟨Z680,Z3967,Z680,Z680⟩,Z1520,Z2427,Z3179⟩,⟨⟨Z873,(R Z4071 u32 32),Z873,Z873⟩,(R u36 Z1723 36),Z2623,Z3397⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3718,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,(R u57 Z2076 57),Z2808⟩,⟨⟨Z497,Z3878,Z497,Z497⟩,(R Z1314 u28 28),(R u37 Z2281 37),(R u57 Z2952 57)⟩,⟨⟨(R u7 Z725 7),(R Z3990 u20 20),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1547,(R (R Z2482 u110 110) u128 128),Z3233⟩,⟨⟨Z909,(R Z4097 u60 60),Z909,Z909⟩,(R u36 Z1773 36),Z2677,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1014 92),Z4147,(R u92 Z1014 92),(R u92 Z1014 92)⟩,(R u101 Z1899 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z3773,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1186,(R (R Z2164 u110 110) u122 122),Z2859⟩,⟨⟨(R u92 Z588 92),(R Z3909 u32 32),(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1438 92),Z2345,(R u121 Z3040 121)⟩,⟨⟨Z787,Z4028,Z787,Z787⟩,Z1588,Z2544,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3612,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z4163,Z1056,Z1056⟩,(R Z1957 u110 110),Z2769⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,Z1226,Z2221,(R u57 Z2914 57)⟩,⟨⟨(R Z646 u69 69),(R Z3940 u20 20),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1497,Z2401,(R u121 Z3136 121)⟩,⟨⟨Z833,Z4048,Z833,Z833⟩,(R u92 Z1649 92),(R Z2588 u122 122),Z3338⟩⟩,⟨⟨⟨Z261,Z3674,Z261,Z261⟩,Z1105,Z2031,Z2794⟩,⟨⟨Z477,Z3837,Z477,Z477⟩,(R u121 Z1277 121),Z2255,(R u121 Z2935 121)⟩,⟨⟨(R Z701 u110 110),Z3976,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1530,Z2435,Z3183⟩,⟨⟨Z884,(R Z4075 u32 32),Z884,Z884⟩,(R u36 Z1727 36),Z2642,Z3433⟩⟩,⟨⟨⟨Z334,Z3724,Z334,Z334⟩,(R u7 Z1141 7),(R u121 Z2096 121),Z2817⟩,⟨⟨Z509,Z3882,Z509,Z509⟩,Z1341,Z2299,(R u57 Z2956 57)⟩,⟨⟨(R u71 Z739 71),(R Z3994 u20 20),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1564,(R (R Z2487 u110 110) u128 128),Z3237⟩,⟨⟨Z914,Z4115,Z914,Z914⟩,Z1817,Z2684,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3577,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,Z4151,Z1024,Z1024⟩,(R u37 Z1907 37),Z2753⟩,⟨⟨(R u1 Z392 1),Z3778,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1210,(R (R Z2169 u110 110) u122 122),Z2882⟩,⟨⟨Z605,Z3920,Z605,Z605⟩,(R u92 Z1444 92),Z2349,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z798,Z4033,Z798,Z798⟩,Z1592,Z2559,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u69 69),Z4167,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u37 (R u7 Z1974 7) 37),Z2773⟩,⟨⟨Z450,Z3823,Z450,Z450⟩,(R u57 Z1239 57),(R u36 Z2225 36),(R u57 Z2918 57)⟩,⟨⟨Z659,Z3951,Z659,Z659⟩,Z1505,Z2409,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z847 65),Z4052,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3382⟩⟩,⟨⟨⟨Z285,Z3706,Z285,Z285⟩,Z1120,Z2057,Z2798⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,Z1288,Z2265,(R u121 Z2939 121)⟩,⟨⟨Z705,(R Z3981 u20 20),Z705,Z705⟩,Z1538,Z2456,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z895,Z4085,Z895,Z895⟩,Z1755,Z2646,Z3439⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3752,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1148 7),(R u121 Z2109 121),Z2834⟩,⟨⟨Z544,Z3886,Z544,Z544⟩,(R Z1363 u28 28),(R Z2325 u110 110),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z746 71),(R Z3998 u20 20),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1569,(R u57 Z2497 57),(R Z3258 u128 128)⟩,⟨⟨Z935,(R Z4127 u60 60),Z935,Z935⟩,(R u36 Z1832 36),(R Z2696 u100 100),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,Z4138,Z950,Z950⟩,(R u36 Z1844 36),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z362 71),Z3758,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),Z2139,Z2845⟩,⟨⟨Z557,Z3898,Z557,Z557⟩,(R u92 Z1427 92),Z2336,(R u121 Z3027 121)⟩,⟨⟨Z759,(R Z4014 u60 60),Z759,Z759⟩,Z1580,(R u121 Z2519 121),Z3263⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z4156,Z1032,Z1032⟩,Z1931,Z2760⟩,⟨⟨(R u65 Z418 65),Z3786,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1219,Z2195,Z2895⟩,⟨⟨Z629,Z3930,Z629,Z629⟩,Z1473,Z2383,(R u57 Z3112 57)⟩,⟨⟨Z809,Z4040,Z809,Z809⟩,Z1605,Z2565,Z3328⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3658,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1080,Z2011,Z2784⟩,⟨⟨Z455,Z3828,Z455,Z455⟩,(R u57 Z1250 57),(R u36 Z2234 36),(R u57 Z2923 57)⟩,⟨⟨Z677,(R Z3960 u20 20),Z677,Z677⟩,Z1517,Z2418,Z3158⟩,⟨⟨Z859,(R Z4068 u32 32),Z859,Z859⟩,(R u101 (R u65 Z1703 65) 101),Z2616,Z3390⟩⟩,⟨⟨⟨Z293,Z3713,Z293,Z293⟩,Z1126,(R u57 Z2067 57),Z2804⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,(R Z1311 u28 28),(R Z2275 u100 100),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z720 7),(R Z3986 u20 20),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1543,Z2461,Z3221⟩,⟨⟨Z905,Z4094,Z905,Z905⟩,(R Z1761 u100 100),(R u36 Z2659 36),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z998 92),(R Z4144 u60 60),(R u92 Z998 92),(R u92 Z998 92)⟩,(R u101 Z1891 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z367 71),Z3762,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),Z2143,Z2855⟩,⟨⟨(R Z572 u28 28),Z3905,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1433 92),Z2342,(R u121 Z3037 121)⟩,⟨⟨Z773,Z4024,Z773,Z773⟩,Z1584,(R u121 Z2532 121),Z3278⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1050,Z4160,Z1050,Z1050⟩,(R u101 Z1937 101),Z2766⟩,⟨⟨(R u65 Z427 65),Z3792,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1223,Z2218,(R Z2909 u128 128)⟩,⟨⟨Z637,(R Z3934 u60 60),Z637,Z637⟩,Z1494,Z2392,(R u57 Z3123 57)⟩,⟨⟨(R u1 Z823 1),Z4044,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u92 Z1643 92),Z2579,Z3335⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3666,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1089,(R u36 Z2028 36),Z2791⟩,⟨⟨Z470,Z3832,Z470,Z470⟩,(R u121 Z1270 121),Z2250,(R u57 Z2927 57)⟩,⟨⟨Z690,Z3970,Z690,Z690⟩,(R Z1524 u32 32),Z2430,Z3180⟩,⟨⟨Z881,(R Z4072 u32 32),Z881,Z881⟩,(R u36 Z1724 36),Z2626,Z3401⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3719,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R u57 Z2080 57),Z2811⟩,⟨⟨Z499,Z3879,Z499,Z499⟩,Z1322,(R u37 Z2285 37),(R u57 Z2953 57)⟩,⟨⟨Z728,(R Z3991 u20 20),Z728,Z728⟩,Z1551,(R Z2483 u110 110),Z3234⟩,⟨⟨Z910,(R Z4098 u60 60),Z910,Z910⟩,Z1791,Z2678,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u92 Z1016 92),Z4148,(R u92 Z1016 92),(R u92 Z1016 92)⟩,(R u101 Z1901 101),(R u101 Z2745 101)⟩,⟨⟨Z386,Z3774,Z386,Z386⟩,Z1198,(R (R Z2166 u110 110) u122 122),Z2862⟩,⟨⟨Z594,(R Z3910 u32 32),Z594,Z594⟩,(R u92 Z1439 92),Z2346,(R u121 Z3041 121)⟩,⟨⟨Z788,Z4029,Z788,Z788⟩,Z1589,Z2548,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z4164,Z1058,Z1058⟩,(R u37 (R u7 Z1962 7) 37),Z2770⟩,⟨⟨Z441,Z3806,Z441,Z441⟩,Z1227,Z2222,(R u57 Z2915 57)⟩,⟨⟨(R Z647 u69 69),Z3943,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1498,Z2404,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z840 65),Z4049,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1656 u128 128),(R Z2589 u122 122),Z3339⟩⟩,⟨⟨⟨Z264,Z3675,Z264,Z264⟩,Z1109,Z2051,Z2795⟩,⟨⟨Z479,Z3840,Z479,Z479⟩,(R u121 Z1279 121),Z2256,(R u121 Z2936 121)⟩,⟨⟨(R Z702 u110 110),(R Z3977 u60 60),(R Z702 u110 110),(R Z702 u110 110)⟩,Z1534,Z2438,Z3184⟩,⟨⟨(R Z887 u20 20),(R (R Z4076 u32 32) u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u36 Z1728 36),Z2643,Z3434⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3733,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1143 7),(R u121 Z2100 121),Z2829⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,Z1358,(R u101 Z2317 101),Z2999⟩,⟨⟨(R u71 Z740 71),(R Z3995 u20 20),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1565,Z2488,Z3251⟩,⟨⟨Z915,Z4121,Z915,Z915⟩,(R u36 Z1822 36),Z2686,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,Z4152,Z1025,Z1025⟩,(R u37 Z1910 37),Z2754⟩,⟨⟨(R u1 Z398 1),Z3780,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1212,Z2170,Z2883⟩,⟨⟨Z609,Z3922,Z609,Z609⟩,Z1447,Z2351,Z3105⟩,⟨⟨Z799,Z4034,Z799,Z799⟩,Z1594,Z2560,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3652,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z2776⟩,⟨⟨Z451,Z3824,Z451,Z451⟩,(R u57 Z1242 57),Z2227,(R u57 Z2919 57)⟩,⟨⟨Z665,Z3952,Z665,Z665⟩,Z1506,Z2411,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z849 65),Z4055,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3384⟩⟩,⟨⟨⟨Z287,Z3707,Z287,Z287⟩,Z1121,(R Z2058 u100 100),Z2799⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,Z1293,Z2268,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z710 7),(R Z3982 u20 20),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1539,Z2457,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z897,Z4086,Z897,Z897⟩,Z1756,Z2647,Z3441⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3753,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1149 7),Z2117,Z2837⟩,⟨⟨Z545,Z3888,Z545,Z545⟩,(R Z1364 u28 28),Z2330,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z748 71),Z4001,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1571,(R u57 Z2499 57),(R Z3259 u128 128)⟩,⟨⟨(R Z938 u20 20),Z4129,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u36 Z1834 36),(R Z2698 u100 100),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z4140,Z958,Z958⟩,(R u37 Z1875 37),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z364 71),Z3759,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1171 71),Z2140,Z2847⟩,⟨⟨(R Z569 u28 28),(R Z3899 u20 20),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1428 92),Z2339,(R u121 Z3028 121)⟩,⟨⟨Z765,Z4017,Z765,Z765⟩,Z1581,(R u121 Z2523 121),Z3266⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z4157,Z1038,Z1038⟩,(R u101 Z1932 101),Z2762⟩,⟨⟨(R u65 Z421 65),Z3787,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1220,Z2198,(R Z2906 u128 128)⟩,⟨⟨Z631,Z3931,Z631,Z631⟩,Z1487,Z2385,(R u57 Z3116 57)⟩,⟨⟨Z811,Z4041,Z811,Z811⟩,(R u92 Z1633 92),Z2566,Z3329⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3661,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1081,(R u36 Z2023 36),Z2786⟩,⟨⟨Z456,Z3829,Z456,Z456⟩,(R u57 Z1251 57),Z2236,(R u57 Z2924 57)⟩,⟨⟨Z678,Z3963,Z678,Z678⟩,Z1518,Z2420,Z3168⟩,⟨⟨Z864,(R Z4069 u32 32),Z864,Z864⟩,(R u101 (R u65 Z1704 65) 101),Z2618,Z3394⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3715,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1127,(R u57 Z2070 57),Z2806⟩,⟨⟨Z493,Z3876,Z493,Z493⟩,(R Z1312 u28 28),Z2276,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z722 7),(R Z3988 u20 20),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1545,Z2466,Z3231⟩,⟨⟨Z906,Z4095,Z906,Z906⟩,(R Z1762 u100 100),Z2674,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1001 92),Z4145,(R u92 Z1001 92),(R u92 Z1001 92)⟩,(R u101 Z1892 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z368 71),Z3763,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,Z2145,Z2856⟩,⟨⟨Z573,Z3906,Z573,Z573⟩,(R u92 Z1435 92),Z2343,(R u121 Z3038 121)⟩,⟨⟨Z776,Z4025,Z776,Z776⟩,Z1585,Z2537,(R (R Z3289 u32 32) u60 60)⟩⟩,⟨⟨⟨Z87,Z3604,Z87,Z87⟩,⟨Z1051,Z4161,Z1051,Z1051⟩,(R u101 Z1938 101),Z2767⟩,⟨⟨(R u65 Z430 65),Z3801,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1224,Z2219,(R Z2910 u128 128)⟩,⟨⟨Z638,Z3936,Z638,Z638⟩,Z1495,Z2394,(R u57 Z3124 57)⟩,⟨⟨(R u1 Z827 1),Z4045,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u92 Z1644 92),Z2580,Z3336⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,Z1101,(R u36 Z2029 36),Z2792⟩,⟨⟨Z473,Z3833,Z473,Z473⟩,(R u121 Z1274 121),Z2252,(R u57 Z2928 57)⟩,⟨⟨Z699,Z3972,Z699,Z699⟩,Z1528,Z2432,Z3181⟩,⟨⟨Z882,(R Z4073 u32 32),Z882,Z882⟩,(R u36 Z1725 36),Z2639,Z3410⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3721,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),Z2086,Z2813⟩,⟨⟨Z500,Z3880,Z500,Z500⟩,(R u92 Z1328 92),(R u37 Z2287 37),(R u57 Z2954 57)⟩,⟨⟨(R u71 Z733 71),(R Z3992 u20 20),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1552,(R (R Z2484 u110 110) u128 128),Z3235⟩,⟨⟨Z911,Z4099,Z911,Z911⟩,(R Z1813 u100 100),Z2680,Z3477⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,Z4149,Z1019,Z1019⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2746 101)⟩,⟨⟨Z387,Z3775,Z387,Z387⟩,(R (R Z1203 u20 20) u32 32),(R Z2167 u122 122),Z2880⟩,⟨⟨Z599,Z3913,Z599,Z599⟩,(R u92 Z1440 92),Z2347,(R u92 Z3088 92)⟩,⟨⟨Z794,Z4030,Z794,Z794⟩,Z1590,Z2551,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R Z4165 u60 60),Z1060,Z1060⟩,(R u37 (R u7 Z1971 7) 37),Z2771⟩,⟨⟨Z443,Z3816,Z443,Z443⟩,Z1228,Z2223,(R u57 Z2916 57)⟩,⟨⟨(R Z651 u69 69),(R Z3945 u32 32),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2406,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z843 65),(R Z4050 u32 32),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1659,Z2590,Z3341⟩⟩,⟨⟨⟨Z267,Z3701,Z267,Z267⟩,Z1112,Z2052,Z2796⟩,⟨⟨Z481,Z3841,Z481,Z481⟩,(R u121 Z1280 121),Z2261,(R u121 Z2937 121)⟩,⟨⟨(R Z703 u110 110),Z3979,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1535,Z2439,Z3193⟩,⟨⟨Z891,(R Z4077 u32 32),Z891,Z891⟩,Z1729,Z2644,Z3436⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3742,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1145 7),(R u121 Z2102 121),Z2830⟩,⟨⟨Z531,Z3884,Z531,Z531⟩,Z1359,(R u101 Z2320 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z742 71),(R (R Z3996 u20 20) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1566,(R u57 Z2490 57),Z3252⟩,⟨⟨Z917,Z4125,Z917,Z917⟩,(R u36 Z1828 36),Z2688,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,Z4153,Z1027,Z1027⟩,(R u37 Z1911 37),Z2755⟩,⟨⟨(R u1 Z402 1),Z3782,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1213,Z2191,Z2884⟩,⟨⟨(R Z621 u5 5),Z3923,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1469,Z2353,(R u57 Z3106 57)⟩,⟨⟨Z800,(R Z4035 u32 32),Z800,Z800⟩,Z1595,Z2562,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3653,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),Z2780⟩,⟨⟨Z452,Z3825,Z452,Z452⟩,(R u57 Z1244 57),(R u36 Z2228 36),(R u57 Z2920 57)⟩,⟨⟨Z667,Z3956,Z667,Z667⟩,Z1507,Z2412,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z851 65),(R Z4062 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3385⟩⟩,⟨⟨⟨Z289,Z3708,Z289,Z289⟩,Z1123,(R Z2059 u100 100),Z2800⟩,⟨⟨Z487,Z3868,Z487,Z487⟩,Z1305,(R Z2271 u100 100),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z713 7),(R Z3983 u20 20),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1540,Z2458,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z899,Z4088,Z899,Z899⟩,Z1757,Z2648,Z3443⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3754,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),Z2122,Z2839⟩,⟨⟨Z546,Z3889,Z546,Z546⟩,(R Z1365 u28 28),Z2332,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z749 71),(R Z4002 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1572,(R u57 Z2503 57),(R Z3260 u128 128)⟩,⟨⟨(R Z940 u20 20),Z4134,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u36 Z1839 36),Z2700,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,Z4141,Z964,Z964⟩,(R u37 (R Z1888 u5 5) 37),Z2722⟩,⟨⟨(R u71 Z365 71),Z3760,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),Z2141,Z2850⟩,⟨⟨(R Z570 u28 28),(R Z3900 u20 20),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1429 92),Z2340,(R u121 Z3029 121)⟩,⟨⟨Z769,(R Z4019 u32 32),Z769,Z769⟩,Z1582,(R u121 Z2525 121),Z3267⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u5 5),Z4158,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 Z1934 101),Z2764⟩,⟨⟨(R u65 Z422 65),Z3789,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1221,Z2201,(R Z2907 u128 128)⟩,⟨⟨Z632,Z3932,Z632,Z632⟩,Z1489,Z2388,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z814 1),Z4042,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u92 Z1637 92),Z2567,Z3333⟩⟩,⟨⟨⟨Z179,Z3663,Z179,Z179⟩,Z1083,Z2025,Z2788⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,(R u57 Z1253 57),(R u36 Z2238 36),(R u57 Z2925 57)⟩,⟨⟨Z679,(R Z3965 u32 32),Z679,Z679⟩,Z1519,Z2424,Z3178⟩,⟨⟨Z869,(R Z4070 u32 32),Z869,Z869⟩,Z1712,Z2620,Z3395⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3716,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u57 Z2074 57),Z2807⟩,⟨⟨Z496,Z3877,Z496,Z496⟩,Z1313,(R u37 Z2278 37),(R u57 Z2951 57)⟩,⟨⟨(R u7 Z723 7),(R Z3989 u20 20),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1546,Z2470,Z3232⟩,⟨⟨Z907,Z4096,Z907,Z907⟩,Z1765,Z2675,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1011 92),Z4146,(R u92 Z1011 92),(R u92 Z1011 92)⟩,(R u101 Z1898 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z369 71),Z3764,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,Z2158,Z2858⟩,⟨⟨(R u92 Z586 92),Z3908,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u92 Z1437 92),Z2344,(R u121 Z3039 121)⟩,⟨⟨(R Z782 u32 32),Z4026,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1586,Z2541,(R (R Z3290 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3610,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z4162 u60 60),Z1054,Z1054⟩,(R u101 Z1941 101),Z2768⟩,⟨⟨Z436,Z3803,Z436,Z436⟩,Z1225,Z2220,(R Z2911 u128 128)⟩,⟨⟨Z644,Z3938,Z644,Z644⟩,Z1496,Z2395,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z830 1),(R Z4047 u60 60),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1646,Z2586,Z3337⟩⟩,⟨⟨⟨Z259,Z3670,Z259,Z259⟩,Z1102,(R u36 Z2030 36),Z2793⟩,⟨⟨Z476,Z3835,Z476,Z476⟩,(R u121 Z1276 121),Z2253,(R u57 Z2929 57)⟩,⟨⟨(R Z700 u110 110),Z3975,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1529,Z2434,Z3182⟩,⟨⟨Z883,(R Z4074 u32 32),Z883,Z883⟩,(R u36 Z1726 36),Z2641,Z3432⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3722,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R u121 Z2093 121),Z2815⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,(R Z1339 u122 122),(R u37 Z2291 37),(R u57 Z2955 57)⟩,⟨⟨(R u71 Z736 71),(R Z3993 u20 20),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1553,(R (R Z2485 u110 110) u128 128),Z3236⟩,⟨⟨Z913,Z4100,Z913,Z913⟩,(R Z1814 u100 100),Z2682,Z3488⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨Z1023,(R Z4150 u60 60),Z1023,Z1023⟩,Z1905,Z2748⟩,⟨⟨(R u1 Z389 1),Z3776,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1209,(R (R Z2168 u110 110) u122 122),Z2881⟩,⟨⟨Z602,Z3914,Z602,Z602⟩,(R u92 Z1441 92),Z2348,(R u92 Z3098 92)⟩,⟨⟨Z796,(R Z4031 u60 60),Z796,Z796⟩,Z1591,Z2557,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R Z4166 u60 60),Z1064,Z1064⟩,(R u37 (R u7 Z1973 7) 37),Z2772⟩,⟨⟨Z444,Z3820,Z444,Z444⟩,Z1235,Z2224,(R u57 Z2917 57)⟩,⟨⟨Z652,Z3947,Z652,Z652⟩,Z1500,Z2408,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z845 65),Z4051,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3373⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3703,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1113,Z2053,Z2797⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,Z1282,Z2262,(R u121 Z2938 121)⟩,⟨⟨(R Z704 u110 110),(R Z3980 u20 20),(R Z704 u110 110),(R Z704 u110 110)⟩,Z1536,Z2451,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z894,(R Z4078 u32 32),Z894,Z894⟩,Z1732,Z2645,Z3437⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3746,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),(R u121 Z2106 121),Z2833⟩,⟨⟨Z540,Z3885,Z540,Z540⟩,(R Z1362 u28 28),(R u101 Z2322 101),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z745 71),(R Z3997 u20 20),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1568,(R u57 Z2493 57),Z3257⟩,⟨⟨Z932,(R Z4126 u60 60),Z932,Z932⟩,(R u36 Z1831 36),Z2691,Z3501⟩⟩⟩,⟨⟨⟨⟨Z61,Z3589,Z61,Z61⟩,⟨Z1028,Z4154,Z1028,Z1028⟩,(R u37 Z1913 37),Z2757⟩,⟨⟨Z410,Z3783,Z410,Z410⟩,Z1215,Z2193,Z2885⟩,⟨⟨(R Z623 u5 5),Z3924,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1470,Z2354,(R u57 Z3110 57)⟩,⟨⟨Z803,Z4036,Z803,Z803⟩,Z1600,Z2563,Z3325⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z2781⟩,⟨⟨Z453,Z3826,Z453,Z453⟩,(R u57 Z1245 57),Z2230,(R u57 Z2921 57)⟩,⟨⟨Z673,(R Z3957 u60 60),Z673,Z673⟩,Z1508,Z2414,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z854 65),(R Z4065 u32 32),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2601,Z3386⟩⟩,⟨⟨⟨Z290,Z3710,Z290,Z290⟩,Z1124,(R Z2060 u100 100),Z2802⟩,⟨⟨Z489,Z3873,Z489,Z489⟩,(R Z1309 u28 28),(R Z2273 u100 100),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z3984 u20 20) u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1541,Z2459,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z902,Z4091,Z902,Z902⟩,Z1758,(R u36 Z2650 36),Z3445⟩⟩,⟨⟨⟨Z360,Z3756,Z360,Z360⟩,(R u71 Z1165 71),Z2135,Z2841⟩,⟨⟨Z547,Z3895,Z547,Z547⟩,(R u92 Z1373 92),Z2333,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z751 71),Z4008,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1574 u32 32),Z2511,(R Z3261 u128 128)⟩,⟨⟨Z944,Z4135,Z944,Z944⟩,(R u36 Z1840 36),(R u37 Z2703 37),Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
