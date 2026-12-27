import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 14362992726) (lf 1351717) (lf 1351717)) (lf 35738356228129) (lf 1603336999258325028)) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (lf 26941055131685) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 117110136283269) (lf 16107372568) (lf 117110136283269) (lf 117110136283269)) (lf 12550856883) (lf 990909030104334484) (lf 16577781943)) (node (node (lf 121506572181645) (lf 16107618358) (lf 121506572181645) (lf 121506572181645)) (lf 11585104751532957909018) (lf 123709890928797) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 126458065109076) (lf 12148056197) (lf 12148056197)) (lf 565315) (lf 9076870067985174806694)) (node (node (lf 5436088337) (lf 12080701492) (lf 5436088337) (lf 5436088337)) (lf 7449468971) (lf 14832771277) (lf 140203773485231)) (node (node (lf 118209782210711) (lf 125354795368476) (lf 118209782210711) (lf 118209782210711)) (lf 12416622741) (lf 6510272597) (lf 17114816747)) (node (node (lf 14966579355) (lf 139650460008506) (lf 14966579355) (lf 14966579355)) (lf 12953493661) (lf 123710025195735) (lf 3211535))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 16107995236) (lf 15503646887) (lf 15503646887)) (lf 97926090784102505085681668) (lf 7449960547)) (node (node (lf 10134659219) (lf 14227767303) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 123709085556937) (lf 17248952497)) (node (node (lf 6789122479188201341064) (lf 126455380754476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 6376104027) (lf 17249050845)) (node (node (lf 88521357631641) (lf 1695811) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244511) (lf 123710025212113) (lf 3178789))) (node (node (node (lf 24740957921293) (lf 3359091) (lf 24740957921293) (lf 24740957921293)) (lf 1400875) (lf 7896134315035445444742) (lf 68726792429613)) (node (node (lf 46732801122309) (lf 85772107743256) (lf 46732801122309) (lf 46732801122309)) (lf 16174686353) (lf 102157552558725185994768402) (lf 2056403)) (node (node (lf 120409073901723) (lf 126455917625396) (lf 120409073901723) (lf 120409073901723)) (lf 4362543129) (lf 68725718605853) (lf 9445881521099197104318)) (node (node (lf 8265006124671624773776) (lf 16913031292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372703) (lf 7181475939) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 15302516836) (lf 29140078338053) (lf 29140078338053)) (lf 1441187619047604256) (lf 15906676933)) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (lf 59926672416805) (lf 1925325) (lf 9298226494919463764140)) (node (node (lf 47832447000599) (lf 98966515908636) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 1098999269653250196) (lf 2056315)) (node (node (lf 1302559) (lf 12482797626) (lf 1302559) (lf 1302559)) (lf 9224227823600260169882) (lf 139103053717709) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 123159664394326) (lf 125906229436549) (lf 125906229436549)) (lf 1614019) (lf 16175128777)) (node (node (lf 14026940553) (lf 12483354682) (lf 14026940553) (lf 14026940553)) (lf 11879702699) (lf 15906611405) (lf 9372026984762365821102)) (node (node (lf 7896026205551422750854) (lf 139648446742556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 794711) (lf 16846119099)) (node (node (lf 1318945) (lf 12885549120) (lf 1318945) (lf 1318945)) (lf 16980123805) (lf 140202833862815) (lf 3326223))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 138553901154406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 117111478853765) (lf 16846266603)) (node (node (lf 12013723795) (lf 15033171975) (lf 12013723795) (lf 12013723795)) (lf 132503030849709) (lf 132505178546321) (lf 811059)) (node (node (lf 828750302635278472) (lf 100067638165556) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651925142) (lf 6376087579) (lf 69827243663455)) (node (node (lf 123708011454623) (lf 14228676692) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956087) (lf 123710025113761) (lf 3309863))) (node (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 58827831877675) (lf 4899528773) (lf 132507057873125)) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 14698602707) (lf 1728691)) (node (node (lf 981886983952621714) (lf 102266795671606) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974297) (lf 68725718556749) (lf 141304359002337)) (node (node (lf 6644080675) (lf 13893173320) (lf 6644080675) (lf 6644080675)) (lf 105015911309487) (lf 15504023779) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 1966287) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115691389105) (lf 1612349146651181126)) (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (lf 11611185293) (lf 1925315) (lf 13503516619794991923246)) (node (node (lf 87421443301523) (lf 10469531676) (lf 87421443301523) (lf 87421443301523)) (lf 31339638464533) (lf 52232641470487) (lf 8389615675)) (node (node (lf 6375612447) (lf 13893058618) (lf 6375612447) (lf 6375612447)) (lf 16980123835) (lf 9298167940976811344028) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 1974501)) (node (node (lf 7674638256168252833928) (lf 1597447) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 663631) (lf 17248952559)) (node (node (lf 2214797333) (lf 105564659515436) (lf 2214797333) (lf 2214797333)) (lf 11437260579666835849238) (lf 794709) (lf 1711436586065690716)) (node (node (lf 35736342732825) (lf 123158187999296) (lf 35736342732825) (lf 35736342732825)) (lf 16979959965) (lf 9371954918371161129118) (lf 3227927))) (node (node (node (lf 10268778629) (lf 3309933) (lf 10268778629) (lf 10268778629)) (node (lf 1450151) (lf 139654889193596) (lf 1450151) (lf 1450151)) (lf 7822338331541218279556) (lf 16040943787)) (node (node (lf 29139004465171) (lf 15435874311) (lf 29139004465171) (lf 29139004465171)) (lf 12953460909) (lf 8855378520966094717072) (lf 2007267)) (node (node (lf 32437539397651) (lf 13087703092) (lf 32437539397651) (lf 32437539397651)) (lf 1515577) (lf 16846135515) (lf 1720444884026638398)) (node (node (lf 123705863938193) (lf 15033983072) (lf 123705863938193) (lf 123705863938193)) (lf 69823216705583) (lf 1153045214564942032) (lf 3326251))) (node (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 13490512009) (lf 139104127639725)) (node (node (lf 99516339658901) (lf 109961363914776) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 5704933445) (lf 16980549813)) (node (node (lf 51129237069845) (lf 109963377180726) (lf 51129237069845) (lf 51129237069845)) (lf 12953526453) (lf 105181121517887267174711324) (lf 141304358772929)) (node (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 15504007331) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 17047347326) (lf 99517413499043) (lf 99517413499043)) (lf 12953526433) (lf 16040911015)) (node (node (lf 927837191354318982) (lf 10470088732) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 7315497029) (lf 132507192090799)) (node (node (lf 118208171548823) (lf 13892812828) (lf 118208171548823) (lf 118208171548823)) (lf 1387137825643986964) (lf 1108007568553951382) (lf 17114833147)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (lf 12550774941) (lf 1826911) (lf 3482023))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 16107962464) (lf 12282290339) (lf 12282290339)) (lf 55531042086981) (lf 1925227)) (node (node (lf 3422724115) (lf 13422878792) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 1712335) (lf 17248952557)) (node (node (lf 88520954929289) (lf 13892943916) (lf 88520954929289) (lf 88520954929289)) (lf 135802505339063) (lf 794697) (lf 208915598770268)) (node (node (lf 53330676293657) (lf 138551351017536) (lf 53330676293657) (lf 53330676293657)) (lf 1135009372759752860) (lf 6510338129) (lf 3326235))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 110511187435657) (lf 110511187435657)) (lf 1351817) (lf 1630279) (lf 1941613)) (node (node (lf 46732801155093) (lf 16912449543) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 6107603027) (lf 2023651)) (node (node (lf 10404369013426501148690) (lf 116560312827956) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3825655833) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 123708011454617) (lf 15436636262) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 1153045214564843680) (lf 3244337))) (node (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053937981860438178) (lf 647245) (lf 139104396091597)) (node (node (lf 117110136316053) (lf 117657945423896) (lf 117110136316053) (lf 117110136316053)) (lf 12282405043) (lf 121510330785989) (lf 17114783975)) (node (node (lf 10478164982626875768844) (lf 117659958689846) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 864792845495992472) (lf 139103053766869) (lf 141303419248833)) (node (node (lf 12013854883) (lf 139651399532616) (lf 12013854883) (lf 12013854883)) (lf 9371810785588751483038) (lf 59930162520101) (lf 3440955))))) (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 15033172047) (lf 29140078338083) (lf 29140078338083)) (lf 35738356162593) (lf 13134568224772871192612)) (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (lf 59926672416811) (lf 1695949) (lf 9298240007368016167116)) (node (node (lf 6641530511650192507012) (lf 138548666662936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388643) (lf 1098999269653364884) (lf 16577650871)) (node (node (lf 14832345237) (lf 138550679928886) (lf 14832345237) (lf 14832345237)) (lf 12819325099) (lf 139103322218701) (lf 3195139))) (node (node (node (lf 78582687194285503361908741) (lf 3162451) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15369412773) (lf 16107864148) (lf 15369412773) (lf 15369412773)) (lf 581699) (lf 16175128805)) (node (node (lf 5436219409) (lf 12214255623) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 14832738501) (lf 140203773452463)) (node (node (lf 6715326495144419672198) (lf 126454307012636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16443187381) (lf 5839167561) (lf 17114816731)) (node (node (lf 12819095703) (lf 12885450816) (lf 12819095703) (lf 12819095703)) (lf 16980123829) (lf 140202833862875) (lf 3244303))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 138553766936676) (lf 127005338427555) (lf 127005338427555)) (lf 97926681079912863791333380) (lf 7449960491)) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (lf 1369121227842879504) (lf 132506252353741) (lf 9445818464107209818288)) (node (node (lf 720660063086346376) (lf 16107536428) (lf 720660063086346376) (lf 720660063086346376)) (lf 135802505322647) (lf 6241869907) (lf 16980484317)) (node (node (lf 123705863954589) (lf 1597519) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956091) (lf 141302345490653) (lf 3162407))) (node (node (node (lf 42333143965709) (lf 3391859) (lf 42333143965709) (lf 42333143965709)) (lf 32438747504683) (lf 8486430125394151096454) (lf 59930162339885)) (node (node (lf 83418980732527781374738436) (lf 94568200896536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607889) (lf 14430150867) (lf 2056371)) (node (node (lf 837756402579759250) (lf 16107601972) (lf 837756402579759250) (lf 837756402579759250)) (lf 11511056563710617616408) (lf 68725987057749) (lf 9445881518900173848766)) (node (node (lf 1335331) (lf 17046683715) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 6778806307) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 15435874383) (lf 55528894341157) (lf 55528894341157)) (lf 1441187618644951072) (lf 9003074083391570215076)) (node (node (lf 1433745) (lf 3408255) (lf 1433745) (lf 1433745)) (lf 11068532859376786292772) (lf 1794255) (lf 9298240007367613317292)) (node (node (lf 47832446984211) (lf 100066027552796) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 1761367) (lf 8523849851)) (node (node (lf 2214846491) (lf 13087752250) (lf 2214846491) (lf 2214846491)) (lf 12953542837) (lf 121510330736797) (lf 3285391))) (node (node (node (lf 10000375941) (lf 3178845) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 125358687682646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630403) (lf 1974503)) (node (node (lf 11879587985) (lf 12885426183) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 14832738445) (lf 9372022478413690945710)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (lf 11437260579666835947558) (lf 712777) (lf 9372081034554964132026)) (node (node (lf 35736342749213) (lf 13893107776) (lf 35736342749213) (lf 35736342749213)) (lf 12148121757) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 84122371432581) (lf 3359079) (lf 84122371432581) (lf 84122371432581)) (node (lf 11208532105) (lf 139653412798566) (lf 11208532105) (lf 11208532105)) (lf 125908377247941) (lf 15906726059)) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460911) (lf 132506252353681) (lf 1666398938913718322)) (node (node (lf 828750302635262088) (lf 102266661453876) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076626847213796245654) (lf 6107586587) (lf 1720444884832075870)) (node (node (lf 88521223381137) (lf 14362001475) (lf 88521223381137) (lf 88521223381137)) (lf 69823350956079) (lf 141302345474257) (lf 3326247))) (node (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 114912455614661) (lf 139104396091627)) (node (node (lf 117108525670547) (lf 105563317338136) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 14430134419) (lf 9224480056518695862450)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (lf 12953526455) (lf 68725718556701) (lf 141304359002305)) (node (node (lf 2886000675) (lf 116561655005256) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 15772459235) (lf 3408183)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 16912449615) (lf 11611185315) (lf 11611185315)) (lf 106115691389089) (lf 1612349146651181094)) (node (node (lf 1433759) (lf 10200743943) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 1925339) (lf 13503584176538449985582)) (node (node (lf 100615582834835) (lf 13087506460) (lf 100615582834835) (lf 100615582834835)) (lf 1387139475112869924) (lf 122609976533143) (lf 8523833451)) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (lf 12550840493) (lf 9298167940976811278492) (lf 3416479))) (node (node (node (lf 13221666949) (lf 3244383) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 139652339056726) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 55530505183301) (lf 1876169)) (node (node (lf 1204243) (lf 1105987) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 647239) (lf 16175194321)) (node (node (lf 84626873552489231146975240) (lf 13087637548) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437260579116744491030) (lf 696393) (lf 208915598884972)) (node (node (lf 35736342732817) (lf 125357211287616) (lf 35736342732817) (lf 35736342732817)) (lf 864793395117523100) (lf 9371950412022486253726) (lf 3326231))) (node (node (node (lf 110511187370117) (lf 3211631) (lf 110511187370117) (lf 110511187370117)) (lf 1515687) (lf 8412634141899923931268) (lf 15772442795)) (node (node (lf 46732801122323) (lf 15436144742) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 8855446076609906966672) (lf 2007251)) (node (node (lf 50029725442067) (lf 109963242962996) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558581) (lf 14967070931) (lf 141304358985919)) (node (node (lf 123708011454621) (lf 15301640259) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705567) (lf 1013431976714698912) (lf 3457325))) (node (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (lf 102816082649251) (lf 14027399365) (lf 139104396091621)) (node (node (lf 117108525703317) (lf 10201194520) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 6241820693) (lf 16443547861)) (node (node (lf 51129505521685) (lf 12214460470) (lf 51129505521685) (lf 51129505521685)) (lf 106115288703129) (lf 123709890978005) (lf 141304224686305)) (node (node (lf 12013838499) (lf 126457259802696) (lf 12013838499) (lf 12013838499)) (lf 140200551833775) (lf 15772442787) (lf 3178809)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 117661971955796) (lf 125906229436579) (lf 125906229436579)) (lf 12953460897) (lf 15503777959)) (node (node (lf 1187857) (lf 11543085063) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 7315628109) (lf 140203907735783)) (node (node (lf 118209782161559) (lf 116558702215196) (lf 118209782161559) (lf 118209782161559)) (lf 1387139475112755220) (lf 1108003719927611542) (lf 16980599019)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (lf 16980074669) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 138553498501216) (lf 15503515811) (lf 15503515811)) (lf 46734412128261) (lf 7449976939)) (node (node (lf 5570207763) (lf 1695751) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 1695943) (lf 16175177937)) (node (node (lf 101715631349911) (lf 116559775957036) (lf 101715631349911) (lf 101715631349911)) (lf 105015642841255) (lf 794649) (lf 141304224768221)) (node (node (lf 53330676293649) (lf 139650862661696) (lf 53330676293649) (lf 53330676293649)) (lf 1564735) (lf 6510338081) (lf 3522845))) (node (node (node (lf 13490069641) (lf 3309935) (lf 13490069641) (lf 13490069641)) (lf 1450121) (lf 56630687899719) (lf 68726792478821)) (node (node (lf 29139004465157) (lf 16912539772) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833297) (lf 5704933395) (lf 2023635)) (node (node (lf 87421711769747) (lf 117659824472116) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542169) (lf 1810525) (lf 9445881521099734106334)) (node (node (lf 123708011454609) (lf 1966147) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405471) (lf 1153045214430625952) (lf 3260721))) (node (node (node (lf 139271) (lf 3375485) (lf 139271) (lf 139271)) (lf 1053944579064430763) (lf 745551) (lf 139104396091565)) (node (node (lf 99516339626117) (lf 123155503644696) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 121510330785941) (lf 17114783959)) (node (node (lf 14832345243) (lf 123157516910646) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 121510733455517) (lf 1157564759124345024)) (node (node (lf 15235080355) (lf 14227767375) (lf 15235080355) (lf 15235080355)) (lf 9371806279240076607646) (lf 59930162274341) (lf 3522875))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506497) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 15034081376) (lf 55528357404707) (lf 55528357404707)) (lf 1441187619047669808) (lf 1603340847750348836)) (node (node (lf 9961593105864873607174) (lf 3539325) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 24741897609229) (lf 1679555) (lf 9298240007368016167084)) (node (node (lf 7822230220957683957892) (lf 139648178307096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388627) (lf 1098995421161226388) (lf 1144050110474928310)) (node (node (lf 14832345229) (lf 139650191573046) (lf 14832345229) (lf 14832345229)) (lf 12819325083) (lf 123709890863261) (lf 3219847))) (node (node (node (lf 9463472261) (lf 3195219) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 138552693194836) (lf 15369281669) (lf 15369281669)) (lf 680003) (lf 15504023753)) (node (node (lf 10805715085) (lf 12214919222) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 15906480325) (lf 9372026984762366017742)) (node (node (lf 7895918115861830975622) (lf 16107405340) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148056213) (lf 712789) (lf 17114816699)) (node (node (lf 14966579351) (lf 13087801408) (lf 14966579351) (lf 14966579351)) (lf 12953428125) (lf 140202833862871) (lf 3260687))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 139653278580836) (lf 127005875298467) (lf 127005875298467)) (lf 117111747322053) (lf 16040960235)) (node (node (lf 12013707411) (lf 14362001415) (lf 12013707411) (lf 12013707411)) (lf 11879702701) (lf 132506252353737) (lf 1007715)) (node (node (lf 828750302635278484) (lf 138550008840236) (lf 828750302635278484) (lf 828750302635278484)) (lf 7010591510958326464662) (lf 8255152219) (lf 9445872513900345131228)) (node (node (lf 106113677910169) (lf 1695939) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211759) (lf 123710025212065) (lf 3211559))) (node (node (node (lf 24740957888517) (lf 3424627) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 8486466157489704943750) (lf 68726792233005)) (node (node (lf 86321931657363) (lf 98966247473176) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 14698586323) (lf 1859795)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 68725987057741) (lf 9408965512754617893054)) (node (node (lf 2617548835) (lf 17047249022) (lf 2617548835) (lf 2617548835)) (lf 140200686117039) (lf 7181492323) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 55528357404677) (lf 15436734566) (lf 55528357404677) (lf 55528357404677)) (lf 12953575601) (lf 1892455)) (node (node (lf 1695889) (lf 3441023) (lf 1695889) (lf 1695889)) (lf 11068532859376786243596) (lf 1925327) (lf 1957999)) (node (node (lf 47832447049751) (lf 102265050841116) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 6376054867) (lf 8389615723)) (node (node (lf 2214846487) (lf 109963645616186) (lf 2214846487) (lf 2214846487)) (lf 12953542829) (lf 139103053717661) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 126458199326806) (lf 1368103) (lf 1368103)) (lf 1728707) (lf 1892553)) (node (node (lf 14027071633) (lf 12886007872) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 8707854109071898083468) (lf 16175194349)) (node (node (lf 1677910037) (lf 100067101294636) (lf 1677910037) (lf 1677910037)) (lf 11437260579666835947542) (lf 712729) (lf 2072701)) (node (node (lf 35736342749209) (lf 116561118134336) (lf 35736342749209) (lf 35736342749209)) (lf 16980025517) (lf 140202699579551) (lf 3227925))) (node (node (node (lf 9731907717) (lf 3424615) (lf 9731907717) (lf 9731907717)) (node (lf 1368229) (lf 16913399932) (lf 1368229) (lf 1368229)) (lf 117111747289221) (lf 16040943843)) (node (node (lf 1220629) (lf 15301640199) (lf 1220629) (lf 1220629)) (lf 16174686383) (lf 8855446076609906966728) (lf 2023669)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 9076653869361651826838) (lf 14967087323) (lf 1720444884832075838)) (node (node (lf 106113677893785) (lf 14362894422) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 123709890896033) (lf 3195179))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664867) (lf 13490512069) (lf 132507057873069)) (node (node (lf 117110136283283) (lf 10201096216) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 14698569875) (lf 16980549861)) (node (node (lf 18143888236565) (lf 12214362166) (lf 18143888236565) (lf 18143888236565)) (lf 106115288719513) (lf 68725718491165) (lf 141304358904033)) (node (node (lf 3422904355) (lf 117661166649416) (lf 3422904355) (lf 3422904355)) (lf 140200551866551) (lf 15369789603) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 16913129596) (lf 12148056227) (lf 12148056227)) (lf 141300197744825) (lf 1612345298024710182)) (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 1053962173398220994) (lf 132507192090855)) (node (node (lf 118207768879251) (lf 109961632350236) (lf 118207768879251) (lf 118207768879251)) (lf 1387139475112869908) (lf 1108007568553951430) (lf 8523833435)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 12550840477) (lf 9298154428528259072156) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 125359358771296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042054213) (lf 1974473)) (node (node (lf 1543675923) (lf 1597575) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 778319) (lf 16175194289)) (node (node (lf 88520954929301) (lf 109962706092076) (lf 88520954929301) (lf 88520954929301)) (lf 101717107957911) (lf 5704851481) (lf 208915598884956)) (node (node (lf 53330676293661) (lf 126456722931776) (lf 53330676293661) (lf 53330676293661)) (lf 1135012671697354908) (lf 1843297) (lf 3424537))) (node (node (node (lf 13490004101) (lf 3244399) (lf 13490004101) (lf 13490004101)) (lf 1368201) (lf 8412670170696942895236) (lf 16846250155)) (node (node (lf 29139004497941) (lf 1966087) (lf 29139004497941) (lf 29139004497941)) (lf 16174686381) (lf 1728595) (lf 2007219)) (node (node (lf 50031738724379) (lf 12080242740) (lf 50031738724379) (lf 50031738724379)) (lf 3825655861) (lf 16846151899) (lf 141304358756543)) (node (node (lf 106113677861009) (lf 15302418532) (lf 106113677861009) (lf 106113677861009)) (lf 69823216672815) (lf 1153045214564941984) (lf 3522861))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 112711552966797) (lf 112711552966797)) (lf 129204361715875) (lf 114912455598217) (lf 132507057823949)) (node (node (lf 99516071190661) (lf 13892780056) (lf 99516071190661) (lf 99516071190661)) (lf 3691405331) (lf 5704818709) (lf 16443547829)) (node (node (lf 10478164982626875818004) (lf 13893025846) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12416622745) (lf 139103322218715) (lf 141304224686273)) (node (node (lf 15235063971) (lf 16107765832) (lf 15235063971) (lf 15235063971)) (lf 140200551833759) (lf 8634112179769926238370) (lf 3359035)))) (node (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 123159530176596) (lf 12148121765) (lf 12148121765)) (lf 9445602264933327044768) (lf 131407143526599)) (node (node (lf 3288473613) (lf 11543830572) (lf 3288473613) (lf 3288473613)) (lf 4228259887) (lf 100344827939109294114897932) (lf 140203907735727)) (node (node (lf 100615985488019) (lf 117658213859356) (lf 100615985488019) (lf 100615985488019)) (lf 12148170917) (lf 1108007568553853078) (lf 16980599003)) (node (node (lf 10671579287) (lf 16107651130) (lf 10671579287) (lf 10671579287)) (lf 16980074653) (lf 105784551419033653416149022) (lf 3383707))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 139653010145376) (lf 12282355879) (lf 12282355879)) (lf 55530505150469) (lf 7315742819)) (node (node (lf 1812127763) (lf 1105999) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 1827023) (lf 16175177905)) (node (node (lf 88520954912905) (lf 117659287601196) (lf 88520954912905) (lf 88520954912905)) (lf 105015642841239) (lf 598041) (lf 16980599021)) (node (node (lf 87046200935750735069642768) (lf 13422362691) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244535) (lf 6510321697) (lf 3178785))) (node (node (node (lf 13490135177) (lf 3342703) (lf 13490135177) (lf 13490135177)) (lf 1515657) (lf 98530627489893313900199942) (lf 68726792478765)) (node (node (lf 46731190509573) (lf 17046683655) (lf 46731190509573) (lf 46731190509573)) (lf 12953460881) (lf 6107619411) (lf 2023603)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 68725987057755) (lf 9445881521099734106302)) (node (node (lf 7084274890716363292816) (lf 1966275) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117051) (lf 1859683) (lf 3326257))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (lf 1053944579064422562) (lf 876623) (lf 132507057627309)) (node (node (lf 117108525670533) (lf 125354526933016) (lf 117108525670533) (lf 117108525670533)) (lf 12148170915) (lf 121510330671253) (lf 17114783927)) (node (node (lf 10805813397) (lf 125356540198966) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 123709890928845) (lf 1157563658807279808)) (node (node (lf 15235113123) (lf 14228774996) (lf 15235113123) (lf 15235113123)) (lf 1581121) (lf 1603340847750594628) (lf 3350935))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 15301640271) (lf 55528894275619) (lf 55528894275619)) (lf 1441187619047669792) (lf 130307497681093)) (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (lf 59926403964965) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 9003002017000365523092) (lf 3080248)) (node (node (lf 8117288054694580748428) (lf 105565599039546) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12550758555) (lf 139103322218653) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3342675) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 139652204838996) (lf 99517413499013) (lf 99517413499013)) (lf 811075) (lf 1892581)) (node (node (lf 10805715081) (lf 12482723847) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 13758931085) (lf 8855513644349823500462)) (node (node (lf 7896026205551489900678) (lf 138548935098396) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9002839869819446395028) (lf 6510272585) (lf 16846250171)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (lf 16980123821) (lf 123710025162911) (lf 3293455))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 16108011622) (lf 127005875364007) (lf 127005875364007)) (lf 125908377215173) (lf 15906726115)) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 123709085524113) (lf 1007667)) (node (node (lf 828746454143238280) (lf 139649520484396) (lf 828746454143238280) (lf 828746454143238280)) (lf 9076653869361651925158) (lf 6241869851) (lf 2089087)) (node (node (lf 123705863954585) (lf 14227767363) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 141302345490641) (lf 3227943))) (node (node (node (lf 42334217805837) (lf 3473779) (lf 42334217805837) (lf 42334217805837)) (lf 58826892337187) (lf 1646665) (lf 13429720636300764741676)) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 14295916691) (lf 1859763)) (node (node (lf 981886983952629915) (lf 139650057355316) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416639157) (lf 68725987057693) (lf 141304359002353)) (node (node (lf 2885984291) (lf 13422420040) (lf 2885984291) (lf 2885984291)) (lf 140200686117023) (lf 6913024035) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 1966159) (lf 55528894275589) (lf 55528894275589)) (lf 12953575585) (lf 61029808365607)) (node (node (lf 1302663) (lf 3473791) (lf 1302663) (lf 1302663)) (lf 11611234445) (lf 1794243) (lf 69826438291503)) (node (node (lf 84023517438318590189256710) (lf 105563585773596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 6376054807) (lf 8389615707)) (node (node (lf 4228128799) (lf 12482895930) (lf 4228128799) (lf 4228128799)) (lf 12953542813) (lf 139103053652125) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 16107880534) (lf 56628540137507) (lf 56628540137507)) (lf 1859779) (lf 16175112393)) (node (node (lf 14027202705) (lf 548871) (lf 14027202705) (lf 14027202705)) (lf 11745452199) (lf 1695823) (lf 132507192107217)) (node (node (lf 2214797335) (lf 102266124582956) (lf 2214797335) (lf 2214797335)) (lf 11437233557518980268054) (lf 6510256201) (lf 68727732019293)) (node (node (lf 53330676293663) (lf 117660629778496) (lf 53330676293663) (lf 53330676293663)) (lf 16980025501) (lf 8265145767599913156766) (lf 3211543))) (node (node (node (lf 110510650499205) (lf 3457383) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879637129) (lf 17047617662) (lf 11879637129) (lf 11879637129)) (lf 125908377182341) (lf 16846282987)) (node (node (lf 29138736029715) (lf 15301927012) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 8265082710607389065360) (lf 2056437)) (node (node (lf 32437673631771) (lf 12080144436) (lf 32437673631771) (lf 32437673631771)) (lf 9076653868811560468630) (lf 14832853203) (lf 1720444884831944766)) (node (node (lf 123705863938201) (lf 15033172035) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705591) (lf 141302345474209) (lf 3309867))) (node (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (lf 102815948431523) (lf 110514274869385) (lf 139104127639781)) (node (node (lf 86321931657349) (lf 13087473688) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 1744981) (lf 16980549845)) (node (node (lf 51129505521691) (lf 13087719478) (lf 51129505521691) (lf 51129505521691)) (lf 12416639129) (lf 105180088500219139439820828) (lf 141304358904001)) (node (node (lf 11208532131) (lf 123158724870216) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 15772475619) (lf 3473719)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 17046683727) (lf 15369281699) (lf 15369281699)) (lf 141300197744817) (lf 16040911047)) (node (node (lf 1695919) (lf 10469212167) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 6241755205) (lf 140203907735787)) (node (node (lf 100615985504407) (lf 10469629980) (lf 100615985504407) (lf 100615985504407)) (lf 11363446580124630417428) (lf 999917328870719638) (lf 8523833403)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (lf 16980074677) (lf 9298167940976408625308) (lf 3457285))) (node (node (node (lf 7231862348606289805445) (lf 3293535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 126458870415456) (lf 11745419427) (lf 11745419427)) (lf 55530236715013) (lf 131956832239816)) (node (node (lf 1812111379) (lf 13422362631) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 909391) (lf 132507191877809)) (node (node (lf 84122774184073) (lf 11543371820) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091751) (lf 696345) (lf 1711436586065690716)) (node (node (lf 35736342700049) (lf 16107700288) (lf 35736342700049) (lf 35736342700049)) (lf 1135012671697289372) (lf 6510338141) (lf 3195163))) (node (node (node (lf 10268844169) (lf 3260783) (lf 10268844169) (lf 10268844169)) (lf 1450149) (lf 8412670172895966150788) (lf 9224444023324234498218)) (node (node (lf 29138736029701) (lf 1966215) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 5839167571) (lf 2056439)) (node (node (lf 10404368998033204142098) (lf 13893009460) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362543159) (lf 14967070875) (lf 140204310388927)) (node (node (lf 123705863905425) (lf 15435874371) (lf 123705863905425) (lf 123705863905425)) (lf 106115691405495) (lf 9445746397716005126304) (lf 3178801))) (node (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (lf 837765199746654370) (lf 936859236700815496) (lf 132507057823917)) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (lf 3959840803) (lf 12544200348022960848916) (lf 16443416757)) (node (node (lf 10478164982626875817996) (lf 116560447045686) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12953526425) (lf 123709890977949) (lf 141304224555201)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 1876069) (lf 3391803)))) (node (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 125358553464916) (lf 11611185285) (lf 11611185285)) (lf 1597507) (lf 131407143297191)) (node (node (lf 3288604689) (lf 12080021511) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 14027432133) (lf 140203773485287)) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (lf 12416622757) (lf 9076798001593970114710) (lf 16980598971)) (node (node (lf 12819095707) (lf 138550948364346) (lf 12819095707) (lf 12819095707)) (lf 12953493677) (lf 105785658223678075989245982) (lf 3162383))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 126459138850916) (lf 15503581351) (lf 15503581351)) (lf 55531042021381) (lf 7315742763)) (node (node (lf 3422773267) (lf 1695879) (lf 3422773267) (lf 3422773267)) (lf 35737416622125) (lf 1958095) (lf 17248952529)) (node (node (lf 101715631349909) (lf 123156845821996) (lf 101715631349909) (lf 101715631349909)) (lf 100617327796375) (lf 1794139) (lf 17249050861)) (node (node (lf 87046201075363972919787536) (lf 13423370312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 35738356244527) (lf 12986944728738600452128) (lf 3277089))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 828759099600830600) (lf 127008023060679) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 17046757502) (lf 46732801187861) (lf 46732801187861)) (lf 16174817457) (lf 5839151123) (lf 2056419)) (node (node (lf 102815008776339) (lf 125356405981236) (lf 102815008776339) (lf 102815008776339)) (lf 3825639449) (lf 68725718605909) (lf 9445881521099733975230)) (node (node (lf 8264866511433774596240) (lf 16912449603) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691372719) (lf 6913040483) (lf 3375413))) (node (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (lf 1417261) (lf 876635) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 126454038577176) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 1098999269653364932) (lf 16577781975)) (node (node (lf 14832378013) (lf 126456051843126) (lf 14832378013) (lf 14832378013)) (lf 11585104751532957909034) (lf 139103322218709) (lf 3162371)) (node (node (lf 8338730055520019054755) (lf 14362001487) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356228145) (lf 1603340847750594596) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c41bcc5df158d042e346869b13e61c1c435879d10da1e4c43e884b0c6227c42ef86110c2608c408586c705e226343998661072624d2085c86f0f2a200c435879d0fd20eec4f389bd116e0cb41bc810b080e101422e818d013e20541c3c0850f221ea21bcc3bb13ce22dc086c86b0f3a1fa4196886f0f2a200c203818d14e501ce54989f714ce1a6c4f9822712e21a74346895306aa01cc086828f8fc206263c9886d0e0d04364b882e906aa0c4c1dd897105d20d5445c89e9031226341f8809901361c1c18a886b003a04320c4c3bb12e20ba41aa88b913d2062418a83e7003a026404d870710d604363ce87e91096279c4de88b7065a0cac05a8231045e00143c186310f0a27c43d088110bbe0214308810d08b901ce53386ad0d6a1acc113897112a60ba41aa8a9313ee1a6c4f986970d3a1a344f388b70ebe1bec383886b10da21bc3ce87930f2a1fa43fa884b0fc221f44018073131a1c441898a85134e0ef4399832d06fe101c0c6828714e505860e281d5013101ce3f0897112a60ba41aa807304020c4a039c8430fc227cc4b8895305d20d5431889f10bbe184c1188acf045a097c5688935071a269c1bc82e915a224d445c89e913ce26f445b831500e6026404d816114c624540e5806d016105863bf87830f021e143eb87a1058602141e3840480e703341748ad1126a1b7436c88b913d226fc4f389bd116e0e6448a80df14c627ac3c38789103201cc1c48ad3051e00dc218844d0bfa125432f865b0a7e1202039c38702c20a5456a807309292b461058312959f18c44f8825506260c5410589350dba1b6445c89e9137e03345688099159e01445698ad5871207fc0af801895a71b7436d838704de006408880ca95a3015c567c8f101aa0e6448a4acd83ee0922565c1c903b60262542c9ed117227a44df8a8514c2149404c89eb039217642ea84c30ae612520c4c3bb0e220dec4b882e906aa279c45b89a707ee0624383886b10da21bc539879d0f261e543fa887d10060dfc3998ac985061012113ca9313ee299c34d89f3117227a44df84630d3a1a3437e82270ebd2b1e33085fe958b29fc4404ac385d60c52560c407157f2004559c87f10f9089e1138a68953b088c19345638996175a113c3e3134e0fb44c6871113d222e41fa809907761bf44df85df153a254c559886b10da21bc3ce87930f2a212c43e88030c261ccc39a822d0cb2198449a856313d6089c4788361080e06c41d58914844f1bdc17c836901f20d2c1938113044e086400c4ab3917226fc383835106c223c4170805715660d040a4851d03ae2982559c2f906962acc12f4a9d8e220eec54e82eb0e0e21ac436886f0f3a1e4c3ca87f50fc221f4401838106fe0c4c18a87330e6a10141308201041605c432c82bd126a2454036829495272a4c3668a670d361bbc4f586d3117227a44df84630a4a14544f64abd956a21aa549ca6715261ab43a24abb9112212a55cc53113dd2ade3ff8ab591121fa2549c69715252ace0898a64956321c44014aaf823627b2556c005010a1e0c43c87a095570bac174898d07da25c2554c0050f121e1a553c5df154b17fc551c7e51543217c4234a9393d226fc5498a9913de2a7e29889ea953b0d741aa89a707c625c254dc2e90629201e3cd8806953315e42c48494952f041c1964a9587c60fb41d94a938aea160c24a4a678eb61bec5338a60951f022404583f694cf1d6c53389f70df627b436d86cd13d226fc54786730cd619e424a85750a4a27ac29684ff0a0623c407b845295230014240878710d22062547c75b0d9a299c4fb86fb13da1d142bf8a8d8a4a27aa545c375064d2a262bf8744950f124c2ca4a678eb61d8437d88b913d2299c4d383e707ca0264542ca6109962a0e0ed85d894ff1e543f14a67916e26f44f3875b0ec20eec37d89ed0dfa25c437c89f314ce24d40858a698c6227c2085c3570cc2177c383886b10da1e743c987e9108621f42ff85fd0e661ce410682050d8e1c343878497065a1204085881f0f1f00143c8878e94cf1d843ad8a690cf627dc37e897114ce196437c89f30df627b4383886d0f2621f453f89a707ba2634540c7110e6529fe32c827f0776279c45b886d0f2621f4435879d0fd21ccc3638a73021a0cb253ec71114f71ccc53ac70714d721f443f886c94d31d6c37e897114ce09fc37c89f30df627b43b083bb13ce22dc53483ef07ca26344d382f10e0e21ac539879d021a1fa41964a698eb61be44f986fd12e2299c13f876107761bec45c89e914d229ac04c818907ce29d44d34a7990da29de43f87e094eb279c45b870714e721ac437879d0f2a1fa4401832b080a101c118809f14e30214161879f10ee1f5a535c2db0d86132c5304a6985e20ba44c6839312a5299e1ab8355134e0e7c4a945638ac627bc2b589150ab6299c37e876d117227a44df8a6b14da29a42d480990996176a534c76d0bae29a43af4a6f8e421c8c24a4a6d83a2070c04c4a6b8eda0b2434e875d0d8629a6390872309861252533c8b913d20fcc1fa809905b61cd42ad856b0ac624544f7876d03a2132c2eb87590d85299610a822100311246248801894c70ba41898315041e081c068800494c329742948a5f8a7227b252eca290a5627ba52dc5290a7623e252cca1b0a52287252bc44709fd29564bc852912f5294e45283571159) (ReplayFast.packedGroup 6 0x1f862ef86108f2707645f9413f8e321c6c38f89a113ca28645ac8c0112ce2ff44fc8bf917a2289c54c835d05d6286446f89e51806033407b80e9062a006429c87e1147a1e4c5f98801027e042c203823717e1300e37086cf0a05300638c8bd1144e1b3c3708a190e36279454c8bff81f2140a5fec71917a220bc5134bfb81e6140a5fcc71913ca28645ac8bd1144e2fd438d844513f2279450c849f03522a642ed8bf78a7228f25fac71914321c6c4f28bd1144e2a6437086cf09fd2fce37086cf0bb6127c27f4bf18dc61b5c1dd83bd068e26125f7c2a904f52fb631a89f897d709041a34be98eea293a5f3cbc514892f9608f834a903320642404be38362101a5f0ca4b17bf18ac5274bdd8bbe17f25edc11b0a352ac60638ab097b3046c1a44bd782360dbc1a44bd58a6627e25e9c79917252f4638c853317312f3e38c8a1911be1b8c36b835106aa0d7c1ae8985120a26ec08d8b2506920f8404c81d5179b015c0a44bcb851e0c525e4c63114892f1e38c8bc58c62293a5e1c13904bd2e665b689f8905f1c644f28a1916b21c6c37086cf1731206e11c83468f1720bc240878b103509f615781f704f92ac60ce81688f6b2ac43da410b838e042a5e0c11b069605140a48bbf804e21825dec11b06952eee01d803d065d2ee63a78b530e692ede2ff8bb58d8a1cca5d9c707176329e41894bab8af22eaa5d7c4a90c9612525cbc1d505ba2e5a3d5c00501c61dfc43b87aa975b112c27f4bab89ca141a5d4c11701312e9e3bc81d90bb52e960d4840697470f2420247918f221fd25d0cab510f52e7e1668098973b03dc2824b9995322e625cdc6351229144e015802f0286144c23b4b99888a13fa171c2e3059e02625cbc37708392e5626585d897270bac1894b918bbe17fa230c4650c5a11825c7c70b0e652e3643888809717067c0b14b898c7619042fe4b878342155c2d84b858e2e0dfa5c1c6c70e9d2e060e681cf136120a6438882896ff0f3c1964b7d8d8e1cd25bdc81709012de617883bd07012dde1f783f101312dd631a8a3896e71da45b8c5a50df61d7a430c30310c12dbe31a898096db18d45274b6b81e62da62c686ef16cf138c2814b2787b22c9a5b2c3ed06912d8e11e83e906892d86079814296bf1b942814b5d96aa24525adc4c10bb52d6638d871d09292d5e2c381cf15f92d5631a892496a72a3443d4b5187ca0f9c04c4b4f87ae0d225a6c23906952d2e11e80989693073c0a44b47960e0c6a5a2c5d10bb6066c0ee4b438dfa0fd41a44b41894a128c3a24b3f8e321d1259ec6f90ebd2cee45c863511ad2ce63928388966f117c37f851a966b1c2c330873296671e542054b318e221cd230fc61f0ec91f4e14687d30e652cbe42f8882965b2c7c4d34b2b84720c0c1a5431785d20d5418b4b2987c61bf43ae4b2787b60262592c23d0f771eec1ef8b238dba0d32590c23906060d1258fc635136d2c761558b1b833202623ddc3df06891e6e3cd87ba8fa7220c42f87d2963318d44a14b1785960262421c87f10852c56272850295f71bcc37285ed15f61412589c5df0c0206260c4884296231bec28c4b0f8c662902586c9f30c5627d2585c8790f6d2c2658482d105aa26da584c93105be250a3ccc7e50f32211c3004b0794ee2002582c0e9028d2c0e43c87cc90df0dd41bb894c8f2b200c3ca886f0e0d27264e480189603177c3004aff918627f404c4afd898a176a57dc0e900312be627380ca94cb26fc45c8a64908b21c4422498b931622a400c4af786ee2ba257ac63514452bce4d981d914692bc64788aef8c6a2402576c95315d718d44b14ae983b20522573c7770bb52b9631a8a4095c7257c317896295c303e40a34adf8de21bdc5124add94e627c256dc5f30dd52b660d0816495af0f3c3a74ad5810a12043d08879102d2b4e2498592959f0d1c1a581a302492b262038ab706592b1e2c08502907f15fc2814805900a20f641f883c9527138c28d4815902a221a426c87110991fc63cd87f0951b22244434a8590e221ba539c63113e9299e55d886a94c70674063812290c30c1400c484b89c6146240ac8890ffd1f5e3cd87e68f53138c28a479d8d961cd44308791911221ea3c2c0e909ce140a3abc9eb044f14944f641618ad61cd2085c1d7013101ce54989f714ce1a6c4f988b913d226fc23186970d3a089c4b8807302160d641ab88f1134e0b7c0b0875707ba2634318871105e227c42ef839f126a19843998a8510f614543c0c79d09aa043643086ca821701cc54989f714ce1a6c11389710d3a1a34085875f0df604320b0c37302c21072086c9f312e21c1c4378795100621b43c9887d108621ac3ce87f513da1b7436688b913d2279c45b8785013214b447883750f12269c3c0898d0e220bc41de837f0e662b24086478186ea0e4c49a8781064e03e4546478985be071420e47858e0e1e143c3c8f10a5a27b23c2c2e100ae0dd44368793108621ac3ce884b13e61e1c11686130bbe29a2085c69b13e622e44f489bf08c61a744f389bd116e0eec3ab870710d621b43ce87930fd21fd4421810b134e0f9c1ee8099131a026c171871105e20cb41958107045a08c4117837106fe0e0413080bd032602143d087850f06001400d878700ae23c4084839f13da24d428f87810dca1ba427581ff00311e1e4f9825f043a24d43c0c2010446)) (q (ReplayFast.packedGroup 6 0x2ac40a14c5d8d06314629989a6957314c449f479f8f3e0212543c7fd10751ef62998ab88f3f1e7c43b87bc8d07061458f863518a21a0c43ec53712011a0e31a89430e5a13bc31a887d187e0c341a88c5905a201740a58ae901820e9454381050016087c015825f0c6618b412482af052a12a4341487d85a221f2614c0df1851316e25e84b90bb13166021804115d121f6277887d071a1cb461f8377083a1dc453a8c568a2f145c36d851c98af156c59889a118ab1c2c39a487d8c6a235c31a84ef18aa21f261cca75166121f631a855b133a2cc443e887f10da30e262ac30d0e5a10545088b269897120c2458594882b30fc26380590162312c036806b0a9a176420a8ae9029603040824c51830a18d44a18c51163d1e9642c87a498a712842694c518e5a13bc1d28590989f14c429b88fa989b14c42928a288b37265c4d0859b1329312e05884ab00da1652624c35506be239a22bc42908ad311e0b58594987b1a5c33686c297ab17140ed8acb16a21a743b04a9787762a5a143c1150a31061629b8287187a30bc31a8bd50ab61c2c39a887d10fe21b413f84ef0e5a0c3416f85330a6227a447888b913de30fc1bb8779083a06144b88c4586aa1c1a5eac63517a92d2e1a48347022e2d2a0c2c2df03b20f5c1ef83e1077202640c284cb1505015602d805501322184621c23d068d1f8e38587e298830f5c1dc4c3f839a07642c84c3d850e14dc2ad89b71202293c385873510fa21fc436853313ea30e62988525147228bc383835106aa260461bc11b00ba2ba23b1c6ff0ec530d62a7854d0a29305e1aa8a9a94df0f841ef80988fd30e3c48545cd8dc21d6a143c2870a6e09fc396830d0b9a1bf43f48c1711de23ac44a88f507c60dac61a875f0e4a29bc2c283b8986b17142d4841d162f0b7458b4c1786de305c0ec83e3172e107416f82cb0c9e170461c464f8dfa1d843af84bf0dc6193c1a382410d4d30ce1f983f50131305e45689ab06de1bf42998525134e26bc02e85a50236052428c81d70dd22c6a3f4c76d0fd12f0602e8b3d823605223b1c2411781173614387630b9a1fa63b889b68b9b1d8c143853709de30cc48089b70b82173413f872d061a30d413f872d061a26dc1bb8c3706ee1fa40448057182d1fa61bb84a109721fa42688b51059601740a58183167930d62e68377186a015c5cb814b07ba060c1dc4c3586ee12842e684b90fd21344165805d15d2010c08c809898671d8c29b89010ec60a1c13f89b703b230cc16e82cb186930ee4ee8494967b1d841dc8a870e4a2cf43534c398bb212f42d48099186f010c0208148986b14942ec84bd0b4a16a4463809898671cb418681d906ee10741ee83b9030a2a0c50887e88ec70a1c29b827f0e5a0c343b68c2f05be30cc3b181d906ee10741ee83b90b0a061454187e9097e12343618baf8c621a22541c05701611d8e13f8c330eda225447a8baf0ec60f9461a476391ea2254477876d15061d8a5d7c5a50a4a23e23b1c2df0eda1d8c2e2854d0b52107404c869d0d86094c5d782ba8ec71db461b87618ec61b5c3b04c378d3a1db461acacb0bb130ce16f876d0e5a0c3425c84cb098a17343f48c318a6623c23f4c377083a0f741f283e7077202640c187e8985f14cc616c635134d2a1e2448a868fdb13142d285d88fd3010c0208140850f14c414345978cc22902143c537136223ec39684ef0b2207346168a05119609fc2ad830d06ee30bc4bd835505d2165c1dd83dd07ca0f9c4cb80990e22015c0c18141020e0cb43f687e910e222243fc88810fbe0dfc39b8287179d165e1bb872d09de16440e6841d05be28e22c8c597090e1642617c37707c61bf45cb8c2f047a026408b81c506921074180824f0772060c0a04c2f8dfa0d1c1a686e30236045c3af854d0b5d30b63b78a38985718c451a4c298fc60c525c6c8a901311f8e3f18b8d0e69309e08385990a31309638186ea9847194413c4c2185d60c6260fc70b0e9d307643b877f00092036434880c98370a6c1954c1986aa25aa60bc149029603040944c1588c211da609c6d70d9a304633c8744964b0dac5924c0f8a36147427485b0981b029c013813d00bd302e3888c098ace1cd240fc81f0901301e54c8c05956e101a600c2e9065d2ff636d84fe97f316342814bf78af2156258dc34b06920ad458d4bf5868a0d2412586cd064d142637b83270dd21412280c5010da614225f9c6d7068d2fc642385fe97bf17942f38a90979f0ba41894b5986b60c6a5a2c43517b92cbe11c8ace9533042419642d788b61852163c2d7058e0262423cb2f108d1e4e5e88a270f2603e4482871917a22fc451347938e322f4451389e514322d644b38bf5088a27e43c98bcf105f14ac51947938e32259c38c871f13420bac30cc0cd179504fe38c8a190e3627945e88a2715321b8436785030e32237c5e88a27105e28644f286e1027e1b3c5ac871b15321e4c51e8bf302fa186427f844d0206030436b871d093e17440cd85b30a362f7c23146198e321e4c51e813f14321c6c4f28bd1144e2a645ac88df0e3e1b8c37086df0d9e293c33c84c307460ebc1d684ff0a062fcc5a2844d01da0c9404580ab003209ec36181ff0c321aaa5f8c53d105e27e2400c7a101091e4e38c813f0a76241209fc71913ca28645ac8bd1144e04fc4dd8bfd13f21c6c54c879317ed) (ReplayFast.packedGroup 6 0x10b62168018890b121400c442988520062217c42f00311f763fe87dc8f971ff43e547b98ffa1ee23d9c7fd0f65120641c8480810b20e4042400590720012412c839106d208e42c88568f8f21a43e347b190d21ec23d6c8690f59204e43488128f2f21e43cb480990f22dea3c1c8790f051e8e43b87a28f8721dc3e147d590121f5240ec87110391e9e43f87a68fef21fc3fb449d90be1272011c85f0045208642f884e8d97219c365481d90ca1b2a3d3c8630d95138641384e08f47208c2704797904a138224ec8210939120640e8480810b1e9c042478d8f460212011c797004500163c680048a270dbc5a54025804a144a2c8c4b70b212d8e2138bde95f710bc57d478986ee1e22574c1d918952b362728bf688c310ac2304aaf86ba2e4a543c30116c5298e1788b7e846700f41194235807a08d2270c42509c11a4e25b8692888710842214691896e1a422cfc4b50b3d167625a859c88831084220445d807e1172087c03b021d296625c8c5291130fb461f48878dde2eaa228c42908a1017e020805e89a312e426844cf8972133a269c4b909a5133625c84cc824b010c0924129808604a2091c0430245049e02181268feb0abc56646a7897e1a9a124c04504911f9e6268a588b6312f42d844538852114a22ac42908a91a9625f86a48d5312fc35445f5885e17d22d9c4bd0b6516be25e85ae88cb10ac23246ab897e1aaa231c42b08c50ace1598c228f271c643c947d18082303228ec4bd170d13ce0218a62876b0ed413f8055188231bc279835106be14c4292851d1892238462788e90ad6037c5ea82eb16622abc43d8885111220243fa88870fce30843e883bb18fa107228ec4f30a4a14c42998351061a315c61b856b0a4a14cc2778a8717aa2f04385873510f62224443851d177e01745748c15023628025dfc9bf177e27b260ac14b0292030408d8117020a27344f680310066097c60a823d1903131c04c451d8776307c2cc85d3097214742638a6e978328cc5e089f8950f31345e087bc8fa31c441bf8381183e1d3432181e70542053c0aa84b504d6167454387d098ff0f8c3b7841c986f245448f8c371239315e1aa8c56977f1c0c08d8149028a2efc1a44bd587c61dc420e44f38a621494279856b18722f544c88997132a31e44d0870b18520b9c17489690e060db408d83490292015c5374c798ee231de2d285d489e71c1c48688751872202427987e7158531be1c683b498af25c44bd8c4b13011e963d28084985315ac6144c4b8ef22bf2620c3a5076930fe37e87250ec909861308b848f071e0c0024b1d809a097a3fdc8090ff52ae644487f490c302ac58e43b5876a1f322a4c6c90bfd0ed62a4872d061a21842988b8107691dfe00282110efe21dc3e0489b851e2b0a30fc61f069d15264308549060222b44d58c790a6214944d889af03ae046c1b78b1a90c3152429989a706de017463b454992d60d542a4890f102f037c3edc2e9179515262a487cd8a6e23aa3dbc5a50d6f13142e845498a9225aa16dc6b70ec10436444810c85930b6c16480988a930e644c389b70a622e0429889b106aa01542998525134e26bc2a485990b4a26ec1e78c1f1122221c40488890fce21ec56184f316611e8644388890d0721ac383459189021a4440b887910a5152626285d2830b1f6c42c87be80ab0614341805512622c242a4872d09de16443db87a08957015c541814b095600ac03c47a18a9213bc396830d0f4230fc1b68c41083915262a48ab90f6f1de44a145498a921e8629b88e28a93156c0b5854909de1cb461f836d083a060c499889d12721cb42778c3f06da0b741658099022e0504028824f10c20d122a4c939113a24dc44d83bb07c60f5c5378947125e026c38582eb166221ec44487f5110e2e141c0874d183e190c15081950a9202143d088790f6e1f340ab800304d501563418c6f185e0b4402a47638a4a14dc47c464f8e0604841a444158dc61d7a02ac4150ec61cb42778c4b0b22156c3278747071a2f5462b835106be2214470889511d223bc40480df05d61f9c18c820118fe10740e48acb047a097c299852511e223e4381805498ff0d7c39684ef0b2231f63bc890097ab30e429b88e88c9f10543b1872d09de16442ad836b17aa0e3455787710dfa10742e2864f0ebe08f4371834697ab10543b1872d09de312c2c8855b0ef210741c685c5155e1bf45ea875f00861b8c1a4476387ae0f8c1dd872d09de312c2c8855b18ae21ec4448887155e307c2cc876310fa076c3bc8b948ec70f841ef83d714de2e343b18894955f24144d0876386be30e220ac72d09de312c2c88c3f06da105420e85cb0b860db418684ef155e14cc292851d00ba2ba40a5811b0226273460a8033020914764df89ed0e061d8c08d84630a39105618684ef0e5a30fc1b68aaf189610545374aaf801e010c0038041020a050220ac36d0e5a13bc61f8591061a015c20a85330a4a2abc0a44c7b8d3a1b0a63cc7030a4a26ba63bc5250292046c4d74c758ab631ce3858c7194ea1cd2637c3a5185d31b608d8516971b26445c64c6b8a6627d2617cc2f136d31a602e814a98cf1b94370865698bb1a5c3ae4a6b94d61cc2341c1850d063174632c5331269318e02b814098c314cc4c64c5f8c62249262ec68318ba14cc4b84c5d98ba1a0c2ad83550a660e3461c898c9563))) (q (q (ReplayFast.packedGroup 6 0x21ac43a8abb100e1f5c20381ab0366355c3c68aa9134a353a6abc29f0536184a6a3cd4713413556120870106de0d1a6a9c99b0c5626726a0c99d0bbe35026a8c207041e26943c18d4f81a20c526a6c3130d9218026a5c2071551352610582c29a8f0f244b44d239a461cca6a2c5a50eda1d6a6a1c75b034e1d726a0c62b133534fe31a899c9a7b18d44c64d3b8fa20c9a69cc1e506251976386865d0e6534de4978661133134d60d281229a6703fc5634d31908617f2697c0f30a0134b636d85049a571574694c70f0e69349e39a87330936157440c4d25880a102c67683c503762b52686c8431a19348e36285fc81af2d6418980d713493486400878d0f06269406783148a9315241894415832e066c20a4d1f8cb6206268ec0ad08ed346e21885069a33138c4df4d178b321ea268ac8470e71344e5c783c91581344607c85089a1f0d5c3834d0d886217f220ac4150691342e28d8515034a03040914c0f8946115a5ffc5170a36303c37481a70c9d1c562718bfe8e271c4c38a4d0989c613fa38ac71515a9341e2f786ea9a0b03dc2828029028d340e2bc85029a0311245ce4cff88b6184267ec2b90d4d33ee0cd85b299f304343ef4cf785fa0d9c5974cf5844208544c54cef864e142417f82fd19dd33ce0838599139133c6374850299df113c2144ced878e06bc20342af856a0adc3ae4279855e09e2675c35301be33a213cc1f704f12e7e1708b9e99d30f244f24ce785d20f241964b4f86022d3a672c59903521752671c19702452fee2c08bfa99c3140c66fc03308a533762be84c30bb532062ea85db0b52320266dc5730b46175266cc8ef0946300a66bc0d506292ea6363874c848f0db453783470692091c5d44cd585f20da41a54cd389ba137c5484cd18e06046c5494ccf86060c1421442f385e60bd43c14ccd8df6332e2d287a88f731b4437285048c7f2a84441873282af0dfc1c0863f02ae1ee440f4cc992120e944954cc78452213a662cab30e69062e1e0818b080d208e2ce8691104620d2661c71102c1062e0c5838099830a7c2c84cbf8d2e1c843ad4851912e244456a4667879e1d32240c6670902214265eca41146a1db45224cbb8a7a27aa3c5c78b0add32e61d0839f120d32de17f8870996b281c4e988cd15a932ce0db878c88a318bc2284cb1942a005c006801510f132be0dc8406916327f44584bf78e3a1c6c47a800d17ed32b637686730e89314e6548c52995719ec3408c3a995319cc33f8c3b942230ea629ca41141219e400b800d18a52fde47a871b0e3a2fda653c2eb070132960da84069947322c178896c99430e8c1d7890e993f32745278773147932763b487671471326e1d683af120d3266216842f0dd5325e3bb877514713256320874a9927280c3b98a0e97d31dac4dd8767136d1dae3b58be8992320c42ce4c8f831e06443a74c8d896e12d43a54c8b884a109c0864c8987861d3a40ac815080d22c600688b0990f0f0c5f14c4b9356312a642cac3078632125eac00d17a93216583840699070f2c1e6878c989b255c6264c7d92ea005c006801510e10ab615686a698df177c30a41f583ea1baa5efc00d17bd315e49c89430cf230560068c1498a7005442c4c4d802e005400688669897005c00a800d10d1310606c8314987f1ee441d4c3785fa21e2611c10714c51f3e3218005800a1f3c135459b8b362e0a60ac015002e213a606c6e50a292fde00b801510ed2f7e00b801513152f5600b801510bd22c600b88b097a7098c5564bc1833a031c0944bbf939e280c4648aac97571c2c435887510da2a344038ab3183e101c2028735032215042ce809f070e20ea5afc6d116bd2e1e180826f042608e40ff86d906960d1c08b83e90132015c169825e822303a4089811102822a1c02b809896ff1c0c0b28121034214624eec9dd14092dee4f4853914092d2e43b852d10c92ce64bd853b11cd2b3643f853b10ed295e52d8a290a5a23ea4f2c2e9117e0c5453b87ea93c328f42948a3293bb14a450049d992e214f447349d5920a14f44fc47878f0e14ac29e88f893a3273447d853d13dd273629d853911e1272628b85190dfe118a4e2c6f30bd61baa4e1c30107da2ce2264c059099202c24dfc6f314ad269617682ef155125be12a825d068d254625484a50a0d24ce02680b082230c24273811102be032a489c7390e6615842b6870d103123be36786e10a09230e36a86e90a0d22fe174832c916b0ba419548b1802a22623e0c4290a0d084660e8aa90f82206432f8210913b0d745e9401991ae006243fc8cb10fd21e646d887890ef225443b4871914a21c2434c8ad10d1219e45088669133230c4e44865918e2192431c8d310c5217e44c885e90b3233c42c485791be215a427c89d109d20e645c8838906f1c7456644618976118224ac8bf0929209e45e88268ffb00e43fe442b808e10aa20fc8b3083d1fd602287f488cb12ec23244638976118a22ec8bf106d108e259842308b9125645a8494802f005c24a400d801a125200ac015092900664ee801890ff274400c487993c2006243bc8ef003121c64b7801890d3269400c486792a20062432c9cd0031218e4ec801890bf244c00c485993aa006242bc9e50031213e4998018907326fc00c4837938a0062413c9c300311ff64588018891f123c00c442b8856006220fc41f0031) (ReplayFast.packedGroup 6 0x37f44c883a312ae082c1758b91108221245508abb0fae1854189845b06aa0d7c500897511ea046c38185cd0a3e286426a87170d95094e508873d04a614d63188a0884a7094c49c8659091a120c2fb86890a6a255c1ae820b031237e229ac6f107fa196425d84bd0c5618d41268a0d13d237f4704897505f208e4193853508ba03b466489fd0a46280229ac10101ea27f429a88f4975f0d4c17483c906551cf649c8a110e7a12342418bae9c030d84202473d942218ac506848b091a314c6fe873c9aef1c643b38d768e7b264470189ab0c56283432c873f0e7a381c4ab8e0912ea0d9c17c8e0b1432380431a89e89c171bf46bb4e01812e02543a383f9068e1c0c7004e09932226ac04b8095097a12fc19482f106ae0ef41fb876114321c5c687886b10ea21b455c880710860dfc20282811721381e2ef820b0bfe2124702c7d7155d380e4c8862b141a177c32c84bb09161234241863513d20ea41d1891912ae0bac10585ff10921f5c1898319107e0d5406f88f512ea27f46688e018a5628026ffc20b06ba06260c48b909bfb19646fe839712ad37f61058b91108621b4383835d072226aa6fdc70710da2acc5c740fb81f611726fcc62b141937de1788de3157b2af43834df590ea1c1a6f9c7f70fd537c61748353062537be6ca8da3013137b62028abf166937ae5838a9a9bd31f9453f8aa111022eda6f3c0551359309e613874e9763343c1748bb09bcb08042ff4de3879e0caa6f0ca7715662df418a4ad389122b4a6efc0db1349377624f85009bb71b8c6bc4d7b94fe35ea6ecc6690d2e1b0a6c8c2eb1b2132de17e8cb69baf1d3c153874a9bab08844384c5d8e4231726e9c53912e13746318897c88a3182c25184509b9f01544bb428789d60a1a6e6c3c912f9372e32f85650e7137266ca834703fe0ac41fc4dc799321244247872a8ceb19d43348cb08f3f1e7c0de4d0b89c61ea468581a51b1200240914dc58e421d726e1c67d0cda32c234ac2710cda1a5432b4dc18e4e192c1c44dbf827e367637785790e8933de105894698c70ddc6314ce986a633a2088c00f0221335e0088cf6970f00445c344158dfa105241fc35f19ad1a2e271883e8d0b1a14244868a9b2f10846cb4c8198b63202088c36f022135fe37b8d7e901710844054cf7802633da669c42519a533be3798cee90a3245c4284b8786de2e1a58dcd8716352cbe0088b2e882b0fd420a4cd785d6335a58ec2d3163920fe377883e9af31dbc6bc4d858dfa36126a2c6fb1a892f6e3818bda98af32ac62b4bd58e062f52664c7031b3932e665c8cc8995719c46554ca98cde32a260ac93918292f7e4c88bde9ae301146b84461808e1182232c04708c9118e02384629b7b1b5c36c82b10572195a6ddc0f51b7308841934db79a0a36d66a781289b67111c2824c05980a22d26d8cac50e7136be0448057025205226d6c5730afa005a6d5c437041e18025fdc6db0d9a2fea6d4c49f09a1369e1eb8301068d2c7610f8b1c959f361c5674da594de193c04c4da3860208f41f483469b431ba428a4d9f86be0d644a44b2f80262cba6cec4eb023e147a6cdc5df05ad36666b48d269b2f10cc21b8a909b2b0d2c0d183469b271c941f6875c9b23082c18c4d8f8eba1d6c0d385ae9b1b139c6c586e9064d362e10a82210859345628285030862156c68a85fc9b13141428184a308a5361e02180450695361611e83f3068d2cbe1818b2e90370c0c40d468f87961a3c3a64d83842a088442b4d818fba207a6bfc50309fe03b42144d7d908a35ee4408b349af30f9434e875c9aef12fc25e875a9aeb0bc41e78332837706ec201837f03ce0a645564d738b461c8c3af4245860609141a54027828a009c0a44d718c36118a5dcc59917712d4e5a98c1e9adf0c0c2154d6d81be035447b4c098e1630225f2c35b080d2f561828be496470fb41db491992322f521a2cb230689173625d84bd097e1bec2e6851e9ad7125400a8017085a10ac6ad886489db13b406185589ad31c3432d87329acf08b412f4d61819a35062188500869b0ddc16e82cb14de026408b834c9a7f044c58248a7933a229c4cb86350a722632454c207041e034410848a79a82261c453835106aa0d7c4b488e91a7e22a268fcbf1166922a60ec88a9131a14cc4c9852b132a046c27189c9164a05242d380571719307637c8d60914f1c1c4538989131e21d443687d7156630744cf8d65040e083c68f831501a22aa4489865f0cb62064694c5611a51347e3638b7d134a347a6b2c31b0626034406d86c705da2df45548d1f8e6615842b68d1e9ac7082c33083130d8e1cca60ecd41130e1ddc436884310ea1f5c1d3892f04160c4c18d86c9019a037c2ff89930cb21bbc2bf8c030e89091e38082469017307440584409ac31a8c1f2875c9a8334fc6a04d5f86de045c0a44d4f8296065c0a34d47893211026a0cd4106ba26346a385330a72264c4cb828f06260c6c066870710da210c55986010862353a6a9c50309fe033421887990635353e280855b0afe2df44cf4d47931a0d744548d530c1a118c29989931a9e14e44cb87070a5614f443a899511d2201c6688ccd1a8e10126aec0d11551353e2998993041e081c6a088a71312263c29585390a7a26544cb88e919a233344b489a10792353a544c6ef1511356e2d28d598df614526a7c35d0e0e)) (q (ReplayFast.packedGroup 6 0x5400b886499030054006801710fd316e227844b18671254606c015002e10a25ffc015002e00344314bdf8cfe2cfa5ecc5ed0dd503f62c580fc97af1a6c6a24b6586022d925c3c769170d2e7e6f48312970f1bbc2d284e30afe1a2c58887e30baa03040be810296f715fc68c4b778182040a5a8c4490a012c6e3928b1a964f005c41c4b1b86021baa58bc76719592b2e02180470a352ab64d5875f0eba16b4552c69d013122ee45d8c8094df010c022834494db28742c3891a94330eec5b84a158b12312a508c4e31a16146a304c6090e891e4e69a85148cab19540ff473b97a21e4c39d8c03144d02360468dee941b023458b4a09811a36b21a6c08d069928160468d6a940302346d249fd811a2ffa123c08d048d27a60468b9e801b02340064015811a0052088c08d02210b1e04682c693bb02345c34017811a005a4e0c08d14dd21860468860935702346194991811a2dda4bac08d16a1144e0468512859302341644957811a2c6a171c08d05c5042e046810a9273023456548f5811a2c9a04cc08d013122ee0468a6c91132a94189451d8a3a146207ec0fd089a1402420cd410c051fbe01484528fc713fc01985028f4713fc2818b4119bd1cf62aa86ea8dbf1f8c18946958bde1c9c34a4677888e1402311ca25124e162c2bd8cb08adf16342bc8589123114d61e18406897f0c041a544bd86ae0ef420244bb8e060c045eb44b986b22a62257c2d1076912361aa8bce8917079455644839bbe0c6a22ec4e70859094e5468c1e81b30be41b48326812f044c1a540958e062f62046c2531422025c04a848d097212fc39e83fd011a28543f787730d86120c1a8835706ba0d844ba895711ea0b5412b825101b21bc417c832701ce03d41cb845d07f209ec40d86d903fd120e25c8253097e28443b986c3057a1c1c43a8807081606a462d40fb877a329206cc6fd1aed023639e808d12ae036449c835d14221c1c43a886d0fae2acc6b1853481b31cf4046895706ba28444e088bb097612bc13f86df0fde16d4383886b10ea21b455d8a8d100e1f5c5598b7b01f628644ba8b8f09360364241856f09160c6c06b80e111ea27f466880db0f16188c500448b841e14d2241c55b0916123425c84bd090634a448c85d3039e19dc47a40d995662dec50c8b8f09362a345088abb0b6a270445d848b091a120c06c8ac3062a2f7c4d2856f1a520e6448c456f90661c2c4e084af0f4503662ad848b091a12e425e84830ade27f406f80d9123223d40e785d28adf2acc5bd8a19171e2a3407d89750b6a09fc245848d090615bc69485411232307c1e1882b87322f7a2b7c49b0e162a3455d8a11138222ec257856f0626269441987a3903218ec311874d0e960f342ce456f89de126c55d8a11138222ec25d84af061e15bc47a8cd11402188c3c5848101a218f61038a908adf126c55d89c1095e0354067856f0f1620ac31e86230f4604323f7c99114211b7e1ae86df097a12fc383886b10ea21b455a87d71566378439c873518aa2df4384870f0e1a1fbc50c831312ea21041dd87650df62772420c01d138222ec25788b5117e079405a82108dbf1c1c43a886d100e2acc5bd8c551431023639e89ab140a02344ba83571a1e21ac43a886d151a201c55980fa83ef303431040fb938222ec2578b7b14321c2c1e48ba30e9e1d345c78c55080e18ec14f849b0a82323c04f8ad4811b26ac39e87ef05f22844502872d07fa094c04684830c6218ac31a8367141228344f480fb1432222436f8939043a21041d5853313fa03e408080ed00be01dc22e825f03ee0a52420c3270dee210236fc5df0cc22cd453d888106c2211447a8b45172217f44fe82010dbd22263188a090c5628342ef863513d2095c16a89390cc22cd453d888106c2211447a8b450bfa27f436fc4311a2103ee1b382f904a6284404b848d097212f425f876d0dfa22243618e0b04ae0b5412886df0d9e09ec1a5832703fe030407d83b68c4718f431d865b141218bc31189e919fe28325bdc253142212e425e84bf0eda1b0c3b082bd077610124d5ca110b6a264631a8b7a8e7b094c50884b9097e26ac31a82df0d861de45bd46cb85e2378a33bc4bb097a14b429b8df884a7284412986771412122c6558dc30cb21b2c3158a0d0e7a25d42ef89c1117612bc245848d090626444ab83550e0e062453d887510da081c10787110e1e1c343eb884315662f7c54d85fd0e720e6424b89191abb357440c499187260e7c4c889ab0e220d5c53d473d8cee282432c86b90e791fbe245848d097a120c25f87110e162f7c4448a188e7b18ac50682d5097612f4701863513d229ec3998351110221145c88b7b040214ac29e825f18b6280447a81390a2d1b2e50882530cee28242458cab1b861964116873d0c5618d450689e90d96255c3f78e030e66177c43d8881157621146fe4e038e121c2c7058a188fdf12fc31a89e90c56283411684bd12ea0d543f788b507761d846fd8a188fdf177c3f587ef108620846fec5fd08d231ba365c6cb10da2acc1c98a8113211b2e31a89e9097612f4365852b0a6637e650089fd0e061ea2365c6cb12e9210629989fc8e7b1ae450846cb9a1e0e7c4d5432f816a0cba129ca110d72094a2e6c2c115a9094e39e822d1272196450884bb091a12f42418253135618c450486890c5618d450689e90bbe) (q (ReplayFast.packedGroup 6 0x201c3eb840b058235446e889809aa320043c68d5101c53b761ae8edb8f2a329240ac70b079216de2dd87350b6e16f440a8c1e9db3052c6a780ab03c116ee43d8885151a201c2dd8c1e9daf0ba41aa8c289d6b0d4c75a4ed580a2051a769c35707923b466528ecf90063b365428d0e9d9714c429c8af513d53b2625b84b50ea1189e3188627148d3b1e1ba80e709d604540a3805d1391375610a8dd49d8b1ec40874c27956a2a3461388be9d8717cc73d4cf399e61d3a645c9df0e16322a760c2fd08513afe2f88e7b860e39ea75ecab5151a0cb46798c1e9d6306d42b38eb083ef2cdc22f81f69d771bcc28284471ba53ae633588b09d6f19ac62b4ba985360a7c5d4832a9d6b037c6f5840683ef041c37f8331065a08b43638b830e9a166434681f69b431b746d04da58af23692759c0df15353ac65608c549d5b00ec01e83309d5700bc2294e9987920f0c4b44e87886a2c02728cd89006a1412046c08d147a2db466ac53913f1299e00e81e50f5511c6238846293fb14c451e452184160c6a122c2f906de11747498d6e811b299c17c836f0a420104028805708ba27f438082450482144c66a8d95011a044c04c8e471ca1117602e8051008203e437b8327042a088c22e8d8893fb3a641b7852100ba118c755452194ce0be41b78e931ade27f4316862b14720dbc17c82451d2614846b7c0f90dee051c1938dbb008608546c584290a0927f675689fd0e0635ba4fecead06de299c74989fd1adf18d451c85291cb127f61b7811b1ade27f45958e869d5b3a647564eaf8c6228aa756c46306de3aae4fe87e69cd32cac7344ea78472206c2f68dc91d470e0c0ff4e9381ce044c0a34de381d203dc00c4a6794ce378c533895d13623a4c753836f0e06046c6b78b2b01d203dc43f4e938fce3a8c749891e9d4f2dd45304ea386ba0dbc50e87e70f7a037c08d805d029206a4642899709763a861dd8e9f8f2a101a74ec6331469299e53388ad1d4e3a941b78703023627f42318ea31d413a4e3818e9294cf0dbc53387011d223a7c3168a609c270d7453a4a6794ce14a474e4a6786de1c0c08d8d6f13fa3a4c595845908c601740a48e13045a3aa4298895914ce3a563198e949d532c1407b842a9d4f3a7c752c529135d3a8e02e836f1656051c58280f710d12fe63778bf89d4314c44d64e9f84821c041b7811b13fa2f547188b2b1c1a10aa749c36f1ade03947494e9d9cb2298274dc041028d3a6638187e697f303cc5fc4a679d0a0d742ef870714ce1852709c4bf1c260d1274bc52912b53a562988a1e9d270dbc08d8d6f13fa2cac077842a9d23010c022808f012229bc25f83f89d1f044c07281469d1b14a45154e8b8b320eec3a748898d8e1b1444449fd823627f250ac579142909161b482f90e02046c74089fd048a3a260738e8781ea10aa742c531144106be43a87d7158606bc5c94e83872625126b7c703023627f4740814708c6014c6b74e818e06046c0a38145014e255a73fc2ed1cfb12644054e7b8e3e1bbc3754db38de636ca73cc86b10ea2a34403874f0b7716ec20347f9903a1fe273bc6e91ceb35bc5ed4b07960e14d2739c8530d2539c6109825f058a0b4c04c4e6f8226093466a4e138332384c1fc4e6d847a097a735c215044221fa734c0f510fd399e2038405013e0afc3cf4e658f061f141194e63842a08844344e61842a088444c4e5f842a08844324e5d81ea0c9a70fc05101de387a72dc95f0c62258a0d7c01d05d60f0c38b886b10ea2ae440383810a6a06bc20247c1885a1f020e5c0570396050270fc1410383070470f4e598c6a28ba6bbca6f1aee0d123a4c6c50e92184a72bc5df1cab0a0c2ff4e5386ba252a22dc45b122938460208e109ca310bc15c84609c9f229c4cc4e4d80a20062241c1ab03661e32071c4830625000600080e2848b1c041224dd79bae16443a54b07960e2e4a725c0e501de2192724c6f7064e08846c4451d860a13ac08f851d0195391e1b3824105f217c410a8dc896d303fc5b44e4581da040464c4e438eda291a5a6c36f02363344231805d160a051c07b8d6f169a218a71ace350ebd341608d8cd11a0a10aa0d7c0b7035d39062c48e249c7f25141d289269c4b003400b8e249c7b1c843918016809703bc02581cb028538ee3798e3a9c630dbc7184e3b889e2e7271cc241069938de2d6875e9c6b16b404c4bf197e21cca719c7230b561d92718c241068938be0ea81c5013138b62828e2b80523622714c7230b561d6a713c115028d389600a88769c4705140a5811900ae0262710c8b7137a279c4f88d4b0f19387e0e580989c3b003400a801710b1386e2bd8c5a9c3304641fb4a05801a281270bc58d1a5d193e04c89ab0c9d38566c389ab0a25384e04581e08a4f271462d45218a4e148429789ec8a4f286c29389ea8377012c0a541af835e06ea708c0590131383e2d787649c1b0144013814710c2382e018825e9c1309540a44cc18c763302703c63308c5380e31689709bf31c643b4875a8c4314dc65d446188c218826b5c5731ad537be06685009bd328dc6f1c62b1471377e3188a469bbb18c451f4dad8e4227126d2c5891901188e1f68301069d15be277856f0c4535de11e80989adf0c146b74d6b8afa2824006801508561ea269acddd0bb5342e62d8d0899ff15f45ad4bdf8dda160c5ef4cdf801a) (ReplayFast.packedGroup 6 0xc9417c83510bc9152e1a883bb05f2110c3968ed104fe16f41fe854b076e03c4414454b86a20eec17c84430b7a0e542a5882906a20eec53780f501ce217c11c8b21022e04dc12f89e91249152e1a883bb05f2110c76884010b7a152c414c3270d9a17965378ee28a971c2c2b5873510f62a3464688850f360be41e683cb0776033407a80e702f205d4032806700c214942f287030e0221944e588c5145a078c2a545e58692046c40d88648a97320c1c38aa909b6054c05f881f0bca1e72221c70b1da20f241e183bb06a223a447382fb072a23842b58735110221142218201044623f43308b9111fe13de3808bea88871c2c1e188e91da20e54470856b0e6a22044228829110a1e6c43d8abb05f60f2447383bb06a2110c06683270d9a1bd41a388fd0482198447f85df09ea17f2221c3c911ce23cc4498401079a0f2c1e183bb06a205e40ba806500ce01846418801101a204c585854b09ee14943b185330e06110c2118347045a090463788fe8a97152c26d8158925f3a0c4cf83ad125d3a0e1cb8e829da30f241e18ec11da23a641c9892c9da30f0c1dd83510b7a3b44497821d1dca039c7704ee594de0be419386cd1dc7144c02b81d702953b8653780f5131608e45908117026e39c2768c3bb072612ec292893c9d8323a41c988e29d7b087410a8221109d374e2998af09b6f0d9c4c14db19a4a0e5c1b088e89a4b0d8448145bd8e8e0ff42de4b6189d6047c28c4b37869e1c043818a2c959336544f4825e957b109c210860313a527f631a895293c3085411088768a3b1c0c28e45cd8cba1732454c80d0881186e3358e248b7b0234627459b934a0c4a09cc53b189e23da046c59b02722b2404689670c362782046cac90b3626ec046898506ae28f409c8a51142e278c46e82e91152159c2b2855d125216f459b8a451d820f141de89a10732251c5688a7f1006220467b48a985d20d5c51e8a1713c6237429c89f9166e29146898abd128e01744fe83bd13420e64494870706ae0ba4689887510da1f5c5598de11be21ce46b48d29115127f61ab879506ae27f420388bf125206a40838b60957b0d5c55e4d1395a219846d84cf786ae33b432e85cd1a492cde51e85390c6627e2245c01d117e02d42454ac98b3628f4307c531144d04e62cd860f12ce28f42988a270a5204e451948b58f3237c2307c08d0b3626144dd8a3d0c1e289c45a892913fa27841de89a109c614e44fc8ec70dde0d4c6f88a9b019a14142238a45073633da4feca3d06a63b4245ac59b0c1e289c5b589e08c1f166c4fe448b86a6101420388b5013e0a6c245459b811a166c4d88ac91476374c307895d0c360dd446580f9102a1bdc4bd835714c236dc282805d088e0c9c0a58a35043a06a449f86611a25183e6e9859b159228ec4d8808d166e25ea288c3530e160f2455a8a8d0c1e22fc2888c1e966f3b8451b8ee306a60ba41e488cb156a2a3445f8c1f020e2cdc2878a28966f138c59b8ebc9dc323245018ee11dc721ac6874ee186a61c2c1e48ab5151a183c45f8c1f0d1e1c1c2888baa8c1f0ba41e48ab5151a04345d7860f0e993b367668880977f101c04f829f191e1e7a564c08d0b3625ec5df895d072e265c17889b11ba60dd407c86ef07920d5c09c8db708ba052c0a381a9020e2b226dbc375119603e440a82ff05fa21fc0288db6977f166c5ba859b011a25ec4d88bbf1ba62dac5304bbf923e0d4c17483c91a1e2ec44358875156a201c3eb88bf175e10142038315016a079414d81ab013e036c5df4edf943a2dd43de4dd38b362dd46e94ec794ee3aee4368d0e9ba7166c6c6c7bd143935ee43f8d6f85fe039c1934d039af62b4252ac6ef09ca340a2cdc59b163e166c2ddc539134d16de3c784e08b373b2c046859b0b6e186c52a8d6f07920dd437b80f906ae29842dd805d15c23154021855b163b140c40ac6f71b19186e1ba86f701f2138c28285031ba6128c0bf85930a9a3b1c76e86dd05f60bf46d08519076e10ac08c8d0103c2118c30d8b1c8b6f166c04685b71d2e29541a98529102a28c26b7c529146116de046859b1ade25944a4870b07920d5c2db4dd18a72254a6b7cecb011a166c75d8dd106a60f246b78ed98c6a29326e8c3c90a7237444fb4ed38a7227da75dc98306ba3aec4858a7518113aee1ae870b09c603cc75d897d1ba23a641cc892d1cf3198453d4dd186ba35be3858e790e0d299e07c845d1ade139c724459b9d9602345338dd106ae299c76580f906ea0e5c09c808d1ba20f24769805d15c2052c08381a9080e1ffc55a8a8d065a298c2cd4ed394ce3b2c530813986ea03e437784e316d6141428185791ba63b4c7638edd0dba0bf46d08519159610a409c82211a023b646b8825e9dbb0dd422e8d6e9d8f003c7634ed3833616c2724c32704463922760c3571d3d374e1ba80f902960514020805108ba04547604dd194aa0dd437784e31ba601745708d01022a32dc6b74a67811a299c4a483570792374476d89089ba3299c7658b6b1d2d33866708d0894cf3b746e883531d9613bc095852914c23b4c5338e170762111c49e8a2b04162ec276ececb16d637441a983c909de04ac7688a6786a60ba444b89110e0e2ecc4358875156a1f5c5d78ce7153602d45334dd19d96023452a835d16d6242c0da8edd079a0f2c74c839b125a37d44b9896d1146))))) (q (q (q (ReplayFast.packedGroup 6 0xf2478e82e51e36260a78fc8e91e32265278eca251e371c2c73c4f1985f20da404a406787920f0c1dd806711ee264c4bb84bb1436288c78bc6351e2b14ac4f54f138dde3afc56341ad8d92180a06bc0d703593c1e37b8f0698671f8c27f844518651b9637285f11e113c36484839912552176370871b0e3a217254cc2f1153133065c78c55093615046604ded8d1e29c25f2c49b0f1506b61ad8b35041637b444282bf1e1a201c0d68be48797082c68f40d787960f341ad8b350416221478688070fae102c06b8cb28e531ca462d47978b3a1e5c4184f1186b606c406a8c849e1f03544f240eb81d6140a786cb35058222143c687d701ad29de103820f041629da785c4e71b1129de53b8ab3062a2e3c6b48d2905de08425a3c35b036203545a3840699e72a3455a871719e6298a784c7e31afd2b1e2c08ac701d713fc3f180eb08513ac61e48eb09e0306c47804f0781fe20546994f05820203b44314f03820203b400c4f0192c634cc4924eff83fe09bc6e44d1f8cc2347a77eceab08a6129414a4efb838e357a5a8c0f716a13be63b98cac889f113c07b85009def00d42144ef58f560c6a779c6e10e4e1ca442ecc5b09fd20ee0668a54837703dc0dd47fb8bbe34523fcc05d00a236223f8c10101da21da0abc49b02ad1f2631a89ec845303d4114832685cb0b943a383fd0802136e29984da8c8329d40b0403f807e00f430a42e585ca37521c3c7cb0ffe0ffc203840503560afc1c38085107621743e4864111221fc43fd81ea8c831d343a7869108fe190c320859d170a135c3fc47cb85e22ad455c8a8d0d962e143a682a50c8607ac34887cb10b93bc632f85fc994728c408d89029313262438b8ca29ddf0d9c27b46538ca607f42fa4eed801a005c64c4eeb831a323c363832c83d70bc438b81eb0d953ba61cb89489d4f03bc4314907873a0e6c4834191880e101404f81908b9b0afc2e64e15842e3a9a602c3531809299e37b8a668e771bf470a448b8e321cea188c31109153a9e1818ea69b930c0c6e44ac99b0e2b22724c6f71c91187e37e861e97630d4c5d847a38dde1e8a06bc35b01ad10061b4840094cf0dd45334e478e02391a706c0071c1934162718d04955b1bf45564e458dee391270fc0071c3d39c60088e7088bb0dd422e4e1586de385271cc7011c7134d62be8d349a171bcc6854b4d8e062d3208ec30502393a4e1b48e929b770dd46dd4b1b8dfa2c6a631c1d518c52d863818b60827316d409c4da58afe36925efc76917bd38ce37d8e329c531bec714473b8e7604fa311c6fd0c452d9637e8b649b8719ec6e146758ce619d2755c4a71d5532de17c8cb69dcf015c12f40d381a63b9617783149dc7010c09080989bab3b8c5264ce790d621d455a88070fae339c2038a9b1baa37c2771c537141e23540ad8ee31dc33b843834ee392023b041dd83c30792267425d89809dc31c2c4358a8d0e9a21d4403815b0b7a16d42928405053e2eaa768c3670e8e0ff42008ec18a4a28ba6aac8ed1aaa275a744cec111c93a0e25085949ca715a432f8730977b1c0c5de4e118736250a33fc67f18292c9e00a800d164d06460c8879e996706b465941eb86fe07ac11a4e038842109c2fe4dd5831a122a6bec5231461056e1b085e4823b04740ad80ca96df160c3a245e58bca2dba133c35704cd33d61ab897e96df14cc64a835716dd32561ab897097df0d5c4c14beb86ae239a585c057029517962f2835d0a66254c1ae8aea931727cc414c635148d1f4e08581450296045c70845e59ba614cc1a8874707fa100426d45e3872e26722a5c3971319100617c870302363a042008b2b1d11136e11385251cb10ffe0d983fe89b33b644fb44438c6228ba200c2f90e06046c7408bdb1d222cac07a80e708590ffe160840886f3118c63689ec85cb14cc145c63511e107b631888fc815f157c39a40678792019c1338067015e0eec1e18e53097614940f6426786ba2522061c0c30711092e1ae886683db0d744ad40bf90360062057c35d11c9019e1e48067015e3a641cb8982815f019c1e185bd015e02fc1a883bb14de0f0c19281ed19ea044c1a2824b047a20a20f6c32514de0e5c10a8221161621e2057c0671da209fc1e180bf06a20eec53782f9078616f43a383fd03da267c37883271b76039c4c5823910362c8436c8703022e04d409b81ff04be27a45f782a905ca02bc24985b30ba61d042ec41ed872e05d625d8525146102fe47483971205019e76883ff07921c2c22183791d32228c4b9896d017e08041118dd512fa02cc59a8661110a1f4c3ea828b00ce0e5448540678e160f341e5856b00ca019c0308c831552178c13381ed15aa13643ce40bf87923a6417d840106a202fc19386f512fa2cd43308881108a05d44bf85331c0505d61e48b4502a72dbc4b840bf879225b44b988a30e160f341e585bd0b6a033407880f501ce242c438856b03c61cd443d8885151a1e6c0bc81750a4a0194033806119060e1c554883b09b6054c05f8ad50b3a32543ce437988861c2c76883c307760d442de83fd0a9617943808beb044608041bc83951332266c423cb350cc2211c5c84379864a1cb413f83b7124235f41bc4beb864a1cb413f816b0ad60edc39a8881108a088c1bcc20114de085411083791617044c1a28a87049620a6085814086f321641bc88628bcb) (ReplayFast.packedGroup 6 0x18c4033407f95522694101831280cf000c042891b00fe019c1d8893a80cf000c042891b00fe0ebc4ac835d143e23044fd80670b7a16d4105870710d621d454688070fae0b9203fc003144a1c2c042891b00ce16f42da807f12760eac4ac835d0e0e21ac43a8a8d100e06f203fc003144a021450f88c113f623dc03385bd0b6a2cd4511887b110a2a344038c1f046a064403f8e66810b000c47b8067065602144fd88c114461c1c435887515762a344038405080e06cc0d58a7105360a7c3a687510e9218ac5104085943e0cac4e388c113f602144ac820b1bea201c3eb8405080e038c15f8482810b287c042832b072e264c0c2897705e21c5c383886b10ea21b455c87cb100e210c5a442818502395a0c2ca230e8e0ff40c24085943e271c46089fb144a0a24195808512b21c1c43a886d100e1f5c55984071aca31540b98a76810b0cac511874707fa18d4383808512ee10041c3cf1514350cae11a8a228513287c5118f1d046b1d1c1fe835706ba25dc4ac8185880205d678b8a1a82c318d44f540039e4a000c0ba80670bca16f42da81610e0e17944358875156a2a344038ead1d921014203809f030a3bac3638c1b0f3d0586001817500ce17942de85b50e0e21ac55a8a8d1d5a3b244358875156a2a3440384071dd6399a001c17500ce17940018707010b21ac43a8ab5151a201c0b04003851202140ba80670bca16f42da853307fe18d42f289e7116e0e1c2a5895305d2037c75a8ceb153606ac3ef8a7f0a4a2ad4401832b080a0a6c24187b10f8e043c0018234870f1c5c178838687ff1c1c4358875151a201c3eb8e21080a101c1ff82bf035618d4383886b151a3b2455a8ead10da210c3068953137a118c21c874f044e166428b8c230a950a26042817500ce17941448943075a258c06f8a9b0fbe29fc55a8a8d10060582144c067010a05d46e985e505120bce52385330c5a27d2144ca0f11aa276c383886b10ea21b46738ab5100e210c4b18405080e0dd414481a913ea01740a4810714c6178a042c17500ce17942de80850bca16d4179870710ea201c2f28407124e23644ef8a1310d6339c55a8a8d12ca3bac73383ab12890bce2f285b505e61c1a0c2c09f0e9a323c14f818485e71c2c4358875156a2a344038ead1d92307c3a68c9108090216383886b10ea2ad45468807010a05867648ead080a101c0d981ab175229c2042c70710da2acc0b089df10d62a347648ab51d5a210c43a880707fe101420382bf03561e940428801106a216c21c82f30e9910e636287130872198c2fe42f393be2a342da874f09ea1a4423f85e11712167421f84d705e6043227ac28909b105d60ba84f482c31c2c0b04b49970a177c20282811ca905d60ba8f248c8314cc4f841759ba605d42f280670b7a1c1c4358875151a201c3eb86411bae388429985e51d6e2d247684eb78bca101476485b504160afc1898b83032218d445b4e2181be3adc18a8405080e034c299820f04161b1c0d981ab16921d3414f8e209da324541d889349d6f037c18d4dd79bae37b629989fc9baf14cc31a874707fa10041134b49898a1dcc2028407057a06a457e85d90aea16643a8868d1d6e1b0a320c0670bca374c383886b151a21d43eb88071da219042de892506de31ac02e8b49177f046c760464192c6235476480df080a101c635831b062a06cc0d5862d04161b1c6f68a4685cb399c20383130d8e323a144cb4505123a1a0bac5e500ce05d44668a071dc2290a0bac6410bca019c2de85b502ea0b94383886b10ea2a344038ec9080a375c46c899f0e2e2efc3a64c91853e0642172c5e505c905d63208c910bca019c2de85b51e561c1c4358875151a201c6eb89270bca101415e81cf11b637542f2817507d20fac04c84cb150601b44a286351e51375e2f2870b1bae06f63a68405080e0a7c04f8c8f030b0b0c0c281bc9e57179403382e585ca25944aa889f1dc119066ea85e50a66190478fc63513ed324648188f3112617940338ee098c3003c003887680cf019c1dd83c912ee0f0c4c98a230c6a324447b40678792019c27ac9810a6618d44b8406780ce0f0c1dd85bd1ba63c7c27a8999133a252c453890d16ae318227ac4f51e4b290429989078c6a27c227ac3bb0786019c6e98f1f09ea241c31a8aea96af1dcc5ab4aeb873a2492483c5e5120e037c31a870710ea1f5c18d820b1c21241e1dd83c31e3e2baa27acf251e561794383886d108621d43eb84f50416241a27ac31b09ea3532795c39d12113c962f2870710ea1f5c79280df0a660c6c105839b12693c964a983bb0976148c4ad4f1f872e149478f4f2195663152033c0670b793c364718e53873223822dec74707fa02342de88f680cf019c57a86351ba9375e3308b350416221444087d7108a2b4418d86c909ea180a320c70b0c81019e03389f11aab14cc50f406787923c941e183bb00ce23dc4c98c9193d612ec2afc52b1435019e0338f211e560f0c6188c611e4e0eec383886d1566210c43a87d710d62a3455d83cd0e1635a45c78c5502c2394c2af8f0d01a614943858c8d060216d47968d55191a20246488dd69e5b177c01f8f2d097627b2796c5df1d0e36ac10382110976272a795cf1d1e531c1c4368ab3166a3c9e29989f69e43019c1e48f211e4b25c429989769e433c841e182e51e47264c1c9893a9e43)) (q (ReplayFast.packedGroup 6 0xc044368ab310ea1f5c47287010c4a1bcc47e8b350732238a312c39911c6358c47e85e98bd23bcc31286eb09c61e1a5d5c1f705f22eac1dd8eee97571834476850f8e0e0cc6385886b10ea21b454688071566307c3a68cc1080907de0718aa50b6a2254479889311ce0f24383886b156a2a340fb88f10f0e14ac271850f12061c2c60f874d0b3227240838331054a2eaa287c89511ce0f240fb878701c62a94383886b09c633cc47486ff11e623b4449868b1d7e1fc428741f78e0e239c1e488f311da224c0fb850f99ce23920fbc8e701c61c1c43583c903ee23e44368ab3061a189447e8e3d1206143c59a82f11d1138f63838875154a201c47383c901c615fc20381a912021dcc57e4e078dfe138c37582fd1e11143e1e48ab5151a0cb42878c1e954b18b44e843d38dfa2a920cac3d3070206543a74cfd9ba633f46b94df98af239026f5c2eb15a1374e2d18df8953b0be41b38a9c859b139c37b82cd0afe3c220d6c661166a221444087d7108a06b41894db987060ac413b4db58a7623aa53cc20114f10f4629589ae85430f441bf82a10e9936b629689ae94f31c1c53c831a9a6f121c24986889a671b6c3668bb98afe13fa59cc2e91851158e2d185750ac52c7611c8e708a3b132c2ed85d90ab62ee2166c51d14ad0abe16682af04bd27163308bb691df36d40a3477d80863a6a2c5c04100a21f0219bc97b06ae26c20bdc0ff05f21bdc1b386fd1b0e05ec58e427b87e60cdc0ff864b04f505ee1b386fd05f205ec07f8d87102905ee37e82f901fe1bdc0bd8dad1ba50f1617c83671b7105ee37b80ff05f21bf42bd858b02f62b3c00a8585001a125400b842911dd05ee2c686f701fe0be41d086fd0ab615ec2c58395075627140bf8505078a05ec193835114ea07d22f2c53b11fd07d639a87390e2234da0bdc6f701fe14140bd858b0af616042c686fd07420be418f81f51ca200d46c38b390852005457c8721023e1bac2f286350ef90f1621886fd05f2236c6588a4314921c841e286eb160217cc421886d1a661c1c1938d251dee044c0a24d33865236da1e2c2f9065208041e249c5937224c46258721138a1bac4d985dd0cc234523bec77d0c9a1d6a0face3d03e9341e0cb8124979f198453e4b39811e04742144acf8e42341a55bc7230ab117962d78555092617920f7c1ef159d0a0e388886b10ea21b455c880715660dfc0c584050e660a641418a7092730b7c63f81db1272147c3718d848f3f075c717808c8c3b0be41b2834683ef2a3455a84e303ed0f166db832685671bec7038cca83fb138c0fe41b78c3a04c43cf812b167104c60db861d02621db46b541b78c3a06dc159853b127d0ace3b6894283fb1bdc69941b79c4218741fe812b036e395c3be41b789c604ac3b685a5162213cc0fe81b7025e258a0dbc12b09c6169458884f303fa0f141e38ab7166606dc1594ab7878e0f1416082b3851e2ada0fec4e3061a1bdc78086f709c6169437d8795080e0eec1de899d0e4a0bec3b286eb071207f41594ab791aa276c5078bcf12c504c60958a56825f2adc097813113c92ade55b8407025a37aa30ec61d1cce14ec51c4e678c3a04ac72bc63513a1360600981fd0b7a0e2230ece210c3a34866908d6b8a5a28ba25cc2f1077a12e2690c12b143131de1e282bf0809286631a87868f6f14b448e461d8f6e04ac1fe861d0b4a138c588810718ee28644c08d8112c531de0d481b118ee16044924a1987fa18742d284e31622041c4c0899d12c6286455b461d8b4a138c58886fb1596332c37b8d330c3a1a9c6b5872116e21d6c54781a305720262353c5a509c62c4463b85d1032e348230ec5a50df61c9417d8b710eb61bac1f7864d0c3a1a9a3dbc5a50df6332c65f8d6b0f6e306a72ac631143d28663928a189c4314dc70dca231baf18d43104dd38a0a386c28140c38612030a6c0c3bd156d352e1de8c0b157e3292693c20b1aa52b165988ac51585348605681dc99f320643878d2699d7082c6f84b178e322c5a655c20b17212f3e5e78203179e08246904ab7880e2adc45f4c91841e352a647c9230c562492502c5a51409323611d81fe98af32ac62b866b12850136026821f006d314e52486f112c1308e51f86f512c12f5e4ad86f114612dce31a89f2940b1b4c36685188bc327a4361451f8dfa26ac2f0438596e6169437d8df9057232fc5eb8b6f070a2b041fb87ed0346118c28f86e909d216121c2cb6f0df6169465f8b730a1628142ba84e9070a15625b7c67916dd306e315846297130ba41758968969332043358a3895b332a4629866b14812b060cc83f685131c4414447b78eda1eda3f6c76d0fd92a961f68346915f2b04399479f8eda26023a8c5830d022cfa3a4c58707651c4e33c89188ca3265c1de897a8bcb17d4375458f8cf2163c59f4585892a00547764557924e161451d41a18342155c2d745e3815e2a4226bc9ff09ad17863b6875f0eba16a455245698ebe15a43b245bd8aae2b622b4c6b10ef913d6292886489af272c4628ad4887315a421c447f8ca209e221cc6650e7102be38780ae880318c465a43ff94e20b0c4578d8085ef32343858a1284cb0bdc1328b84865708dc0ff42e584be18d402f429b80ce14cc539863300cd0a261758cf9158508d60428dd4837b14940c2c53313d9038603f80e104120c6a071c901010b) (ReplayFast.packedGroup 6 0x23fc1b4898b05f21cec6dd821d0112015c6b78b1d10c5031e4c586fd05f2234c37b817b05660d9c6c280c7064e040407c80ed10c6335c11c864f07a636546c3805b163a0eda159c2b3131605ec37b8409146e0be42bf87690e321d141cb8b23157e19ac5234abf957e2ffa591c679148d2afe38c87690dfa168c6b984e5157d0ace37b898b0dfa102451b82b30afe1da438c8bdf162e1d143378cfd17fd0ace4c5817b0dee1bf42048a3706ce2a7411182b316462cbc7824e418a0614142b98c5a9c7b09140334dc1853628824c5ca4b136a262c6c4cbd31441361e63c88fe9317262c67fc24511fd339e2968a2c931714f44c544098b6a10243a38c0c8813292c37e84090de217941b48ce71cde35ba673c2f90e76015c3788dbb06d21bf4673886304722b245234abf8dd60fd441b85f50026058a204c5e50812248c0bd8e8488131bf467f836908122afc6b74409936a29241b481b50ace0be439d808900ae05ac591840910c6397455fc6f71d09102637e881b0fda2c741dd83ed057a102455f81f496470be439d805701120da437e86f51b7635bc431881b163a2c8a063c36702f61bdc111821d042a088443184e7076e2d9458d80c70ca6270a6aec53313e534ce0788547042a08844314cff842a0884737886299cf36ec10a886299c706d420547ed86de0c0c11c8ee70e75151e1b78113060a072c39d418b89de14dc2928533053628b44f987ed149505be1ab8a0b13ae1c1c0abc711077a0bc41ab886b10ea21b455a8ab9100e2acc19683810316101c53d8735017a151c0b7815699b70bc44358875156a2ae440387d7031637c418883148f230e043c88732991b0d543ed4c798a7a27ca35bca490dee234c296853d145a27cc6848a470ee61adc2d0827b0e3619ac5444c418ee6291a606ca37011a17925fec7230e422ffa5f8c4ef17a714dc14d4b9f8a6e23fa5c3c5430f4d2d6e1e48ce6959f1be456740cf819e3b922f1c0d30bc52d0643a87d706be0bac6208b2990da2acc435871105d62cc46b4873309361e2c2fc854302192b6e39c86610e6a1c34694820f040e1c1c108886d01a2378253cc4e31a0203e4282846d117610a417e8ada887301741b78703023633445958ea9028d02be32e8439015e206253bc2eb0e2e043245dc4eb022a146a3e9c3e31e311f3e207834302891f0638b8381170a053c0a88bd28d4f128426744df90861e9c6d584de8ce33624282800914ed137e26f84dd19a6365c77841f783ee23fa002c2a1003a2e141c0874d0c86079c05b8004816b0a8400e83cf14c61b2c5c2874d016a07943e744518016086c228461785fe03b472445bd8d9a2ff223ac1350182338a18fcb89062509ee22484451819099e6cf81091e1d07be245863509da2db42bf86ef0a061b6c3b48501088a1ba45cf8a890c8a1d743ad85a90c962954338844909ce2d7c345826707460e5c0f783f701220ad43e0821503fd07be28084490a06139c3748b5f07e607bc18f827b003107be28084490a06139c36d86e9064e361c3e981ef0f81099e2bf86ef0a061b6c28084450dd22e7c3b48a890c8a1d743258a550ce216f41a8861704ce367c1a886a7129a11d447246a786a20d544b584751891185e54a8d8707e622ea2dec57f0a02295433886590ed2112421886ef0a06139c36d86e916be2b644b18c570b7a082c42487d7062637ac174899d1b2626022dec6050bfa080410585df109e32344a044ed8c6a122c27686a70b7a293a305c44714f2182a2dec57f0dde1da45448671170e03cc3c28b29076616f424a8b4116b613046998d0903ae04f423b804708ca185c4c8875c8b7b1da42de81c703ae05945f845bd8bb6175426385bd17e32fc446b899097e319143ae86dd1b812ca62bf86ef0ed22a240ec8cff092a19141bb847583b215fc63c87690baa16a43778785165204a42ed84c718b205244ba84751a661d723a8c52d145519c63b4857f0dde1d443388494970f24045c38d6a8d4f18d407c80ff16da0e8c2bf87690d4e35ac48044ed8b6a327c2bf84e5137e1bbc3f18493090e18d42458a890d0e0eb41cd83b1149e168c66d883709da040c0e38162892b125400b800d002a10a421684fe973f1bbc52a85030b0b1b6c2c24889973e22243648bf099e70c0c77f4cc1879e33ca333c7170ccd2eae3ae8b378562195a552c71102191e663cc83188e531c9c3944a77805223ba2f4c70d0cb61cc20fbcaa501c60ff43a3889503ee0d441ae835711ca239c37b82f91e0e1c042f48a9d078a0c9c40a8d89043a278410a85030a0a111416685731c4a0edc2f788418e4e1baa2f4c24105f23bbc3f883250be23a8c72341f781c62a9438388750fae17a40fb8701112a18b43c384e30d16033442081fd1e26239456188e89083225407185e90dde2a942bf862d0f0e138c3f181f71a12333c34588f10a56090438388750fae21ac54687010c1a0ff43a38841002617c473d8e470205210606680e309c622546bf887711ca03045b08b370b320c541dd8b828bd3240c38585e90ab631c2312c31b0626033436488408bd3240c5d588e50e1607dc38080e30c1a23cc47688930e0e29ec43a886d06621f5c55983c318aa23a424d83010c4a23846948a7711fa1bcc2f44a77956635946b4820f040e357453b462583ee23b430680e312062eac19883c311d2))) (q (q (ReplayFast.packedGroup 6 0x358c063410b8262292447f81fd146e234c3b483bb13ae25fc1f683e907d6292c08580990e16143c28e8a4693af248c4eb8a468ed3248c523876912fe275e6ee800312c20d4c53a81311492000c4b083531416275c468828f131735a46948353153637c406d80d115b6081c2b68a908ed3291c47f84bb0c6a28b429589f28e93377c0988a49000625841ae8863147d143e1dd81fd146e390c0988a49000625841ae89d70a1e292a0c5c1d7172904c60fe8a371882062c523813103fa28dc38f8a890afe1bbc5b78ef90cd62ffc27286350f45062e5238a2111fe04ac14d8a4b02621c7c0c5413187fa23fc0fe8a370006266c3b4827f02621d244c58a21148e0ecc47f81fd146e2d5c6ae498b97f60eca098c1fd02611d26502800312c2266c4c58769141223fc09581fd146e1bb43a4813f08de37042c1885c8e93266c3b4827f00060ff447f812b03fa28dc3a48a891b82292a502ca05148d29e600189611413155451f4a05800625844cd898b0ed223fc0fe8a3711a619ac339867917fe28fc2ba8deb04161f7c5468a0514961c5c1e18b0719ca1d3a502c5750b46374c34e86af0216175a3a4c749167d262e001835d12c11da6523898b149625040fe8a370ed21c6433d8a891442062e47f81fd146e234c0c58525021628b434e8d4493172504001896111fe04ac0fe8a371b820d74377857f148e1dcc33d874508de300c66e80cd0352321247fca4711fe18d463c486384161984444482381aa3232398c2b90d55097612e80b08d6f035432d865f019e0c545ac82ed041e2a4438385610c9f3784436461d87860012302c05d02362cf45928e2e800b1c5c00245ed89fa052a2f2c0570bca0c1439d45e58dfa0dbc469805100ae218c4d5881a8bc3324440c41fd83fa291a2dcc6fb12ea38d22aac28f1bd50a46148802d04550aa61b582df0ede31fc37e8b971c5e376c39d428586ba1c1a0fec53916e5031e1cc89408007000c0638397149104c66208a36818f04c40638a4700060bec2c840c7818e248c1548a3711fe14dc51081fd19cd031e0638131855228dc523872d050a26d45108537046a292c3b680030e4a23fc4698525031628b40eb899116e1031e14289b5148e1cb40638cf500060bec4bf855510ea201c2c888ff0362101c1e48a4b072604c22c8c63514cd155614289b5018e33d4383445187760cb2154c5e506ea0a144da80c719ea000c17d82a9128214ec47f853114421bdc07c8395064e248c1118567147e19841c2ca750e710aa61c9800284ef1d9c59f4003861a0a144da80c712fe266c0b78c531492155451b8591144214dc13b800314962f443b48a47070a193a13bc99b0aaa28dc2c8830d050a26d4063897f02de314c52485b914962f1c5ef87690bc215d45ff83ad0e86291c2f5869708a2195c6dc82770ec20aa42e08dd88bc3155451b8285136a031c4bf899b02de29242c885b914962c5c52345b9850a36244da456381f2158a2c8c285136a031c4bf816f0b2203e447f8a490afe1ada2c8c30d050a26d4063897f02de314c524868b145a164429688fe8b2315fc2b1c7850a061ba476e4555861a0a144da80c712fe266c0b78c531492234c2da853b181a14a429c853111fe1c6451689f3144203e437d84e314aa141453c827a850b0dc4142446d8e1e157439842db8e2e2b5a142ca470716266c1d18a490e22031c4bf82f1073e25041d08923061a234c2aa88ff050a28dc0ec846d145a0b6c52583cf0ac621ec6618b350e6a2884611855b0e29158e3888ab9151a2e140ca82a10702307c3a6826902aa208a16dc5a505b511b62958b72850b0e8c52483a11246159c2da855511fe0e7c4a0838b1336031c4bf89d711a6302c43d888111062ae454688450a6214e42948a2113e628b437b80f909c6140c2828ad30862111c13d8a3f0a7e15341428a4b0df611b43d442858cc21c4417883cf170a307c150874d04d216e43028591050a12722aac5551bb90b6e3bc85d9099625d416d841c8aab031c4bf83590716266c1d18a490e220e7c73c894088df1c7438d8bfe88131c44385899b07ba292a159c6fb0eb909861ac8a7a818f031c51685250a5a33fc51041fb9bbe28fa063c0c714420acc5cf40c788120404076886309c61bdc15988ff0e060be419280c71a1214ec51b8a090be611bc37540c7856623fc063844518f1031e204810101da218c27186f70e06031c17c826114960f8c5fe861d03f61baa130c431018e0e7c4a083a314920e2c4cd8409064a040407688630dee1c0c1b282f90aaa098451f45558e8e138c38185ed088e1bac23187a90aaa1cac237c2390ca909863308b3510f6220455c88450bfa08e440d85dd0d9207fc1dd82608813138c06383a10dee0d9417c88d3064e1414281839f006a128c03c8409023e085477b44098e060d2454989c1081a103c231846b08de02c2159c0c706ca0be41598a2101f23a02159c0c711a60be41b280951382075408d814900b23572063c409146e262c0638a210a6e23fc1598563023628122b1c0c70c9e288228fc6611a450ace0638a210a6e23fc4c58409146e234c15987690e32291c5b7851f099602240eb856317fe19ac34b85e08567031c510853711fe0da44c582f9056603c469983268567031c510853711fe262c15983ed1e32193e2928a2c85670edc0638a210a6e) (ReplayFast.packedGroup 6 0x1a6c001410b8c1a17d2063c5ef000502463068464811f183435540878c1a18da023c60d08c50116315800280871834382404185d20d54568820b154d00e60c6840680230ddc0a5400f831200842fe4007808a023c0238011000e010c0078091026200e443f8acd0a52231c54985170d9a1bec2d8854d16ce033407c87db114100e6008803918c214f459d40398262031c0988091010e236c0228047008222cc45e80390022001c021800f11420ba408588690e0e2f2c43a886d16b603343eb8ab310ae050c66681cf118e217c295898b117218cc46741318122021c46d8045008e00440038043001e226429285310a6e231c46588950e0e145c43585990b4a2a3446f8c1f079222b4085c37718b102460228329008200440038043001e0d441aa835914a6228444a8149018e076444c853110fd021e02380410022001c021800f010e226429285310a6e231c46588950a2e169446f81fb15ee22b2043c70710ea1f5c022810b010e22e4295853d118e225434580f9019a04c2043c707021621d43eb8091010e233a048c57f008a0044003800f0cee2dec0668b4b01f204c2043c7070216021c469862911ad021e4358a8d10ea1f5c0b788c703de0114048808f010e177c11a81fd171908d64358a8d10da0bc438b82db0a1a1e9a0fec045116622f401c8011000e003c1cb839111422d6c434416f83de0114048808f010e011c02185170d16166406682db171a0e5c098ca9b1141042e4358a8d008a02440478087008e00440038043001e21fc5668529118e2a4c28b86fb0b32237c04682db07222e32063c0f906ea1df2022c8a5012205bc1bd80450dfa023c06383f90261031e06388a5008a1c0c14d404582162294022836b008e07f444a8cd10496231a0fec0470022001c021800f02562a4c5a54045821622940228011000e010c007889903fa0d2c3748acb0a4a231a0fec01106da14dc630410b914a0044003800f10d2042c0c58011001e001c3a38e91008e010c549836f1695042e0fe88a50122023c04380450086042c1a5823515fe011c00880070086003c54988c7169614a4295877d119613b445c4235914a001c29b88950a4a39dc463410b8022001c00788a5021608d446581fd0022001c0078857008e332c46381ef0a5622e2085c8990a6e042a11ac5b50022003c00388a506de2b320fec1fd115a08d4063829b918e0a6c125c041008614a40a481d9119507f611a829b010e02440478235118e011445280430a4a2bfc1b78345077607f211ac8a5008e0044003800f0672226412588690a6e225411a88570a62232c2d28c6c8497001c45280450086092c44a836d1cee0d2a125c011001e001c19c8537113105be4528091011e021c0228043171a0c0431188df02de0d3c1eb824b0022003c003886903160ce602380431525092e008800f000e2d2c021804506de12fa0b7c8a500860114047808701222e34311870302de0eec1eb833904950a6e0088007001e2d2a125c8df0022003c00388690022001c00781fb169607f60208011000e010c00781490efa06a407c824b1d3d07ee0088007001e062e5e9889882df2294098c703118e14b4537810b86de2252063c36b1149000e0b7810b03fa28dc06389b503161ddc47f81d90006258446981fb05360d544bf83a907d22834206811702623bea1f4c41d1382015c0a480c10682382c08241fb818e26d41bb88fe82df031c4da88ff06ee062c0fe8a3702de15d406389b50eee23fc0ec800312c205140a5829b06aa07ec4bf85d90236045c2f285b28537000c4b080c7136a062c0fe8a370722266c175810b144205bc2c3892301be2f2a0fdc1fd146e031c4da818b0eee23fc0ec800312c2234c1a88355028a052c4bf811701522704506841c82df291c0fe8a37018e26d447f81d90316042c510877702dd042e0fe8a37018e26d40c5877711fe0764001896111a61bbc2bf83a715ce1e144a0810b14aa300c69a850317fe1d1436d866f0722266c53c835106aa052c4bf858b0152270440d410b83fa28dc06389b5031623fc2bf810b15d2291a085c9f311fe03dc0fe8a37018e26d40c581d90afe2b9c37781fb031607f451b857f0dde342408541fb83fa28dc06389b50eee127c237860908a5062e52388ff03fa28dc06389b503b21de40c58ba70996000c4b08a4911a60ddc16f841d077610244e088f512ea25fc4cd8a4b06aa1f2c341418b818e26d40fe8a37148e1de40fd8a210006258452488ff03b2156c2b9829b06ee0b7c0c5841d028a25fc1dd8409020e0d5439a8ba1117d0a6e06681fd146e07ec51085730ab6031c4da8a470ef2000c4b08a4911fe07641bb82df083a102439a88850fae062c60b897e8317031c4da81fd146e23fc0ec877905be0ddc20e88d312720f845a689c10b66062a0fdca49018e000c4b0805503fa28dc47f89b503b2291c3bc816f95fa3572098c24f0689031e0fd800312c20d7441489f3053604c452480c713361c44001896105d623fc50588d102de25fc3838a7b169a21d4436865b145a1f5c5c982070bf2137a14dc749128204c452480c713361c44001896105d623fc0958a21053630a4525892302de25fc0fe8a3711fe073c1b785e51d1e3bec0a58b1d1d4d06b610581ac821714ac51640c7948e37740988a49000625841ae810b0e0e21d443687d71566)) (q (ReplayFast.packedGroup 6 0x2984668853314391f3e5c880448f130a9c34946a79af202622f5c661008111763b0872105590c7617e82ff10fd08a61b482f904510ace098875a855f106c159895d055e0c74735832506ea28e41a18147022a18d4530434388ba01746c642af88360acc4ae8a3b0de20dd4157832701f23b7a157c2b312ba106c1ba8a3b0de235bc1a186dd0dc60be417e887f00a2023451c8c9d055e01140c6825f0d2a1ad46a1458f87923a7a27cc3611d9e321a1a1ca3b05660e8c4ae42b394763b7c15989b10b1e0d0c38e857909f228d449f820b0af21c743778a39192e1d144308659008a2e4442487d710760c6227cc9b11472325c65644a797161d7a1a1c3430837395c51c43df8dde369461943438b1e0acc51d8edf127e26c41a1843107be320462d827b089a129c24f8a350416106c4bd835514720e44022899716022a8c5c9441b8d36106c21c8a608837119412381d515050f7e1a183df09f625ea1efc9b10d4e325c27e84f90e861c6c1bb86ef07be1fe43c485ed028e1bfc20d8113047a09d4398825e87bf13e427e83770bd618cc71d869b0dd61f3c1ef478989f213f41bb87f90bda1bfc207841b047a0aec34c8a388d4f1c6c24489b10dde22f21efcb970d4e28e45cb82df0f120f7c36144fb86aa0ba449f870710ea1f5c5688894868726c445c88ad068625ec17483550dde2dd453084e30c3214121efc69901310d0e27d8da506ee1bbc28280e901ee21fc2f983030dd6231c1ef86370686213a463c3771642045c09a86090e82107227dc3770dd21b6c27d88c70296015c31b8512918f1b6c37486ff03aa0f7c28948b9936222b437788b9117b325c5a48744917326c445686ef116628e245ac6ff029122ce3ba8c10915b1bbc370871b1b4a13fa2c7ca3b0566163a452c29b03fa0c0c375458f874e26c221cc439008e33421fbc6fd1b250ace1ae83fd1dbe28ec51c8de907ee24fc159891f0b1a163c04688a5146a295c68c89d0914b16341ae820b11423584589458f8b1a1bbc64e8277162e163c5a48a3509ca219e2ef8d2685670fdc1fe830d02d60ecc0b583f7127e0d741fe86ef10ce02343188a350bbe082c1598da504ee19e45a484e51aa50ace1fe808d0c6228d41fb893f0416177c64e871f0dde0c3433586970c6a011c1598a95070625ec32b8c67116a1b642f9843114c222ec5ce887e85670acc530486791f614f443348a186ba0a3c29043f787360ec448f82d50cf60ff4377899711421d1c64e871904ee36fc6d28589187a1a5c31a89ef008e133c045808907ee229429e88fa87ef363c2d786fd07ee1d82452c2b319a22a3a450c3fd147a023478888fa8c4b1f5c421862487830f040d58406912b28d4438c6311471219e31a89ee90c30bac1c88996909f1bfc5e6482b8c6e10723dec3770fce001c3de42a987c60aa2414c6230ebd105e1bb84170c12205608b83448ffb0dbc23847f59c3e0c4608b8098807300e4188432b860e09cc19547cb85ba2a0a342c27f0d091e7e31989f486130c1c18480188f2714f44fa477d8a72325a3bbc5890af230ea302c53913e9001e00386048b73001c2dc42a9800e0aa23b4c0070f3d000e003800284f7001c13d41c1800e07023a4c00719810b3600382cc8e63001c77b44af800e12ba075c00701d5137e00384de8e0b001c7844701800e2052232c00708c91bfe0038e2e8df3001c71146e5800e2ab2355c0071c891a960038dc6869b001c1a646a3800e362a34fc00714011a6e0038cce848f001c1234695800e27a2345c00719dd0b1e00382c68853001c214442f800e10ba247c007091d12460038490885b001c2164485800e1212329c00713910ed600383b48c6f001c4e0462d800e2182315c007135518a600389908c47001c4ba4513800e144a164c00705910b8e00382e28c3f001c47a460d800e2bea04cc007013118260038a0c8beb15ac39c407f86aa21d443687d71566123454d89130412034403f45f18a7624022f7c35f0aa9107e0038871196e1bf464c418b800e0d6c43b83fd090a123c2488747011a062c37785f086b704ac1ad851d10f10d6e00383610a6e22641ad8867025610b42fa8d7f18ea215a1adc41f06b604ac2fa8c7310ad107e00385ef061a14dc44c812b104e1ff420f8429091e12442ad8b4b0bea14046858857019a040c42c80d7109e183453f88811ad218222f7c70f06b631c4003835b061a14dc44c812b104e1ff420f84290ab6158456685f510be14042f78857019a216406b884f051e1836003835b090a123c2488ac310551826003855b113204ac413841f085214ec2fa850110ae040c5c7816b17c917d6003842d08562b346ad8b4a8be316d46d284948bdf001c248842d0de6390456381028bcb1e4c28d451d800e21dc214842d0a6e2b3444c86ef1771143e34e83e50ec114363068730855b183415644f78c1a194a001ce07000513b6567800289bf1b9400144bf9dde000a238c4f700050de6306837888df183423844659c72000a231ce310005118630f800288bf118400144098d2a000a1f4cc1d0005091e12380028487090c001423f847e000a11dc23b00050f5e22f8002869f1a8c00143398d3e000a14dc5f100050906120800284971be400142498dfe000a11ac62d000507f6380800283f718a400141ef8c1a1fd20c6c60d049105be30686a48263) (q (ReplayFast.packedGroup 6 0x1abc3d186db0eb5236e1ab836111b523d629589e691bf27fc3f3860d12aa1bc4292852d13f623cc2bf8562904318cc65a44019042283c3f3847d08f611e4041808100fa1d2c20048db92e6235e12288f291a71ef44aa48d18b4a31b22d8c6f101f22d9c52a85b10afd233e2ba88bc919716943ad48c983b2176a0f5c3cf03d5099e18682668f231c443c842a18e2e0a820cac717032912be1fe84ae831f063c77547cb807a3992114c37704510d4e1a98eb28ad30ddc2b4476983aa1f2a287c76f0a1d176604587688b6b15fc536408d8eea02320efc5b503bd07862da81e08b2716d42c944cf8b6a133a269c5b509a513362da84cc8b6316d42d845af8b6a16ba0d0c5d90341174e2e981a08baf175c0d045d58baa06822e8c5d10341176e2ed81a083af075c0d041db83b606820e1c1c30341071e0e381a0839307240d045a18b4206822bbc577034115d62ba81a08b9f173c0d045738ae606820ecc1d90341172e2e581a08997132c0d045c98b920682263c4c70341131626281a08b8b17140d045c18b8206822d3c5a70341171e2e381a08b5316a40d045a38b4606822d2c5a50341170e2e181a08987130c0d0457d8afa06822c1c5830341130626081a08edb1db40d045818b0206820e7c1cf034107460e881a08b0f161c0d047798ef206822bfc57f03411dce3b981a08ee31dc40d041d383a60682046c7670ee60232463cbd313f522f600b8015001a209a45cc1fb141d21fe370871b0e3a0f7a3f3c045141d1ef6507860d00891d2e2ef85e082e705cc18a460d8c1a177c36f8a068c1b12d425b85e115762134435888d141e1c1c1af835506ba23cc4b989a90552285c17b874b0722183236fc631141d183638b898e8bc312cc25b8610888f1784240441b86be0d74475408d8342023429d8aef13a10cde223860c863b004c0058102855f1b3469642298dfe08f45e18b24834308a40d082af12ba0c7447d8361073e26c218ec22903420c741cf8336863b0c7411483511d260be412287e70e06046c7348e80855f08a41578a1d06be0d741aa88fb136225ec20d843914c2024402e86df038a357a36fc22906a2017469f81a1163a18d443f80f708922d442b48a5908ed106e20d823514c1106e12081fd04520d4408d8bd516560d14706887e855f13bc114835d06aa313c4d887bd12f508a651c8c2b04520abc4ae422984521b7c4d842af9172265c20d891f055e280c4e788c90c7b0bac3888a7b17961c1c32f865b01b6034443a886d0fae2acc5c98d290c7922e60d08229071a26c236fc39f0341106e0d08229074a26c205ac2eb0e222cc456286df10f62ad455c8a8d016908a651c82290342106c1c9895c883718c420d48ad86de194201cc2e90e0e2ec45e5886b10ea2ad440380390659106e20d88fb146a22e41b788ad12f522e61fe841b11f60234114863513de22b44bd830107da02542958a28915b1c1c4368ab310ea1f5c15782290342280c4e788c913160e6448f465182262d92114c2af132e1c4420d88fb1406273c464870710da2acc114837506de25744bd865119b508a651c82af132e068450189cf045205ac1d5895d0c6a27bc61588618a661c1c43a8b291c0908a61578997083623ec430891f198628743188a3504520b9c175895d112b1bdc07c832690e309f414a4229932e0abc48f8cc3143a106c47d8d290e221cd4399849b1406273c6b4881910e2257437b82290c6a2972438c91f139e23241478315062603446484097860a025a430c99703420874100895d051e2e4a427c8751682381235bc0d50e0e2f2c43a86c70fae1adc53d441b8256106a41dc2f906ce0c9a3e7c1fd1b4d13ee42287ce88ff0bf410a8371064d0da628a8761008e04c20d0c41b147218d427d895d034203e46c641a1927e0abc4388a350cc213ec4ae8375055e11fc1fe81a106d2156c18e814b1702247c2b58a1d06871bdc3808502834313ec4ae847f034225ec440884510f60dd4157831d028e052c6a786ff0c120d0c2ef8b910bfa08042188509071628744cb84f105e22a921a1c23f063a0dd412f82351cd60454530431d8686014418e456983aa2c2a23fc4fb12ba06844bd89b11d9a0abc1b487331d760abc388899706ea210c1ca891f0ad628741578711132e0bec36286f71bca0c9a1b4c739055d09e617d8a6684530abc2ad856b0e2a28720d0c83b011a13ec4ae86fd06d20be40d0834b068e18ac08980571cd62b2451c41a1834213ec4ae82af127e0be411682410e7608e41148a350cc21ccc43d8881157621142ef805706d218542fe8459086211a44f7824508ee1f9c0568b3c84530da437a8229044635ea0d0c83b09f6257417c8369055e1cb43848711011a265c37e83ed16ca0f4c78c811704f2270c0d0856884f309e423f84931c1d20ee27d895d109e044c17c836910c220ec735832690c313ec4ae884f02361bdc3f3484f89f6257441d884985f20da45928c630dfe18dc5fa8140907713ec4ae80f90f7a287227dc93f055e13ec4bd841b107628f4046836d109221c451a8b35079622140fe84630fae2d3c31b899718c603346c84849855e046c42483cb146a18cc53043cb8bbe0f2a424c11b046a297241dc83b1bd1001e1b68006907720ec49f82af109226c41ae88631d39212627d897b08360aa451c483b89f625ec20d89ef008e) (ReplayFast.packedGroup 6 0x2b7c48f8a27027e0ebc1cb84a70e8a25bc4ba8cbf116214e42c149758a7216924b7c7031869129e38189370e8616ac27485591992129a48fc7d3135a14f403347d38a56286c3e98a27122e14ac50d8467008e287c042893b0e16247c445853d11ee3c647458c6c923f198455987328fa71f4c300c53d11ed165610684370c010cce1dd840f081a05240a58107064a359c199441582a205544134085810a0eb45124085873e26b4511804515ea25ec51183ab123625d417c872d123e19641c9899313d61c1c43588751576201c042821d06ce0b5431885950d86287c6438be30d1a177c51383bb0c261bf44b7822d159102161c989930e2225ec383886d15661cd42ad83ab123621d440388d7144625d426582f90726264c1b38085190e2f8c51383bb0dfa36141a48099082a06942ea497b94460eac4ba82f90e5a0d8431a859513d5021647b82f909961cec04245958b2a23da4bac393132625dc1cf89ad06ae271c0ab4973808a288a4b0c35702ad247e51183ad073e26b44b0891f06c20d5c47b89770c6a0be44f585958b2a02160428a268b2b0b5439d853903ae16524b0c39313260eb453e8a2492bb32ec47b42c985921b0a4aac1c903b602624a0ce1b00cd24fe2d085d09273117465649378cf23ae2491c35d079204ba48fc35d0756256248bc3a31449244e105848c91ff19840c448f58df627ac29c862111ee07642d285150baa06841d084e91d0523ce26581a091bf132c36148db8cfa19b44584595899606842ed85a50b46286c2ca852d0a5601bc47b84c913d5055e0ab870691af29d460548d38df616943af46039be21f9453f8aa111022ed4301463b992217e4177810d01760c5224dc35d1bf5120624d863b0901233e2ba85830315231e07c83730289142607c86f706e639440a58e2b0a1122e62728573137d223e17c81fd0dd50ace12582b287af166412484e307ad22362b284df888220342dc400389be000a430c57d0ae631f242ecb670f0a23ba428c08b011e1b0a03ec07d19f1111e03e84468c7b01f431e403980fa00e2427c07d10c1213603e884e8d6f01f435b415780fa055a03fc07d00fd178e03e85e2815f01f405747c180fa1f02141c07d0505035e03e80d6904f01f454843ff80fa0ffa410c07d1965064603e8190903f01f46a845cd80fa173240cc07d14e1202603e8cf6835f01f40d7448380fa120a402c07d1b31200603e8d968fcf01f46b247a580fa334a3d0c07d19051e3603e8ad4890301f4240478b80fa1e2a3a5c07d10111cf603e881e8c1b01f43d245e180fa20022dcc07d1031154e03e878c842301f410844d780fa244a259c07d16c512c626185da88bb18cc318845d13ea11f62998a2288f70d744ac44798e3a1c6c3708031001a1624283418b9896005400b800d03151176318871b0eee1bb442e44018aa61cf217bc6fb05bb169428a408385ba182416585ad08ba16e203ec4b313f614c425989fb00fa14944ff40818392026203ec4b100fa169450b82f70802223a03ec07d13ce12cc428407d88fa11ec23c8083010201f426b89730bc226a41ab88210fce1d2c55d86828bc31f9c30689550bc212cc4fd84b114261dec3d086230c3e285c4c782f711162acc66183a1122d1e862f087e70c1a255425989fb06e21e843dec05d03b2052420e81190c11135e25989fb16c2135c3d0c53711e51dee26381db03411b7e1b382f9042a08e440d8d950c6e182402d825e89af1f9c306895506ce1c0c17c811b1d022cac26b413b827611d4193462f844635ba2f0c4b313f614c42f086df135212cc4fd853313ce14dc2588a170ef618bc03346df896627ec29886de89af03d441344b3941e12cc29c863513cd12ce25984d70dbf1de450744d78966135c50b85e18eda283a26bc9a909620bdc4468a850e0e343c1ae836112e6235c4aa44b391a6135c36f8a070962284c25985a5142e0bdc2f0888b11b62acc4d4839f166a24da259c9ff096623d225bc1d9028912ce50786df140e12cc4d488db0e0e21ac55d874b03f512ce50784d709621b7c50384b7096622e42ef8611109a223417b8a170b520b8c29688f301f20dcc0ec814b083a016431145e18962178226bc6df09ad17863d082f689af281c3de85df096211f423d84790106020403e85e1109a223417b8a17100a279c295804709ae138c6ac48058c6a283a3deca0f03f6279c50787bd12aa1bdc2d8847d08f611e4041808100fa14ac26b8249100a22f62718ce0900b283c2d884b11426156c2b988bd197e285c17b8f21111516c6261857d0ba112d6265862287af0f5c28a40ad8baa02b42e844b1896a26a425888df141e324c2d8857f100a231c50b86f18df6169465f45b1896212d44d488df119e169450b88c70962237c46785a50b42169c6498a0f0fce18344aa86f109c616c4479887f0a7a279a43fc3df10fe19ac3a248cf8962324c50784b511be1f9c30689550de217542e880ad098a011c28b8197119e138c5b4850301f20772467c4b1141e324c2e884c513ce214629989fa900b12c42c188ce896b1f9c30683a312a912c63f3860d12aa12c41d189a88963237c3f3860d12aa1bc423e847b08f2020c040807d096a12c4298853b13f623cc5b580f90872236c4288b6712e60e5c0da855b131e16fc40280fa91bf27fc29488de91f715fc2e884c50ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118437980af06ba080c22787850f72006406685f50fb71f6c4c045f593ea0dbc1818239177a17d2101c461015e27d40258a230afa16042b98c3b0406260431384390be9080e31c892513b6235400e82e906ba1c1c5d88bcb10da01fc104820301a22acc3328d29104d1ee60258a2308c21bcc05789f516ce17d62958a2e838f075c0e3809888c302bc4fa835d13b6235452088630e0e250c4368ab301ca249442780ef87322672057c04b144602bc2c081cf01e634bc33b8431148231a41b78981003a165c1058602815f02bc709892513b6235458780e586ba1c1c43a87d70fce083c10385f481a7378c3dc40af86ba218c587404b86ba276c46a8a05149a012c029c70710ea21b43eb8ab301a602ba025c04b003a260429b8bbf1201012e025899d003a26045028dd5149e14dc480836f16c9012e5028dd5149e00744c086fd0a6e24042988525145e169408d85190dc214dc480801d13021494517811b140a375452786fd06ba293429885a50a321ba463680e505d61c446148925039e285c00c80ef0286012c029862b008e1182072c2eb06ba28145268711185224946ea8a4f0a6e24040728546942f28146ea8a4f003a260437e853712021494517811b06de2caa502ca13140a2fc42988c9e942714dc2778bd108ba019a502cbf10a62293c50285a51d8128165028a4f07fa3b04503c6fb11a61d6c0568a070ba92816527853712020ff418685870a4a14cc51789f50b4a234c50289bf130218a400e827f0765283e0eb8098941b131c04c4a03958614845014a0b8d9a28263ad875f140f18ac31482b9158128162d289bf0c56234a4dfc1d7098e06824bac9bf09a217420f4c62911a505ce16082bf0aa500764ed88d503d23b1c00e8a2306a605cc492401d9d8e0ba41ab8bb1062a276c46a801d03d30efc4ce401d803a05ce1cc8942803b007450285f71d8e250c174835713b6235449280d10efe07a40f28a4f07360f245d78a4d180a1fac3858173198907a646a89db140a17dc3bf83570c6627d431380470e0e21ac55d81e903ca0b5c51786fb12ea1ea2502cec712860ba41ab89db11aa29041df899d140a29341898207041e0e6449285f5933617d2502c8d513b60efc501ce1113390efe1ab83be89072aa424146ed8dde1bb40334a01898a176a4ffc4cb0bb527ee2bf878493e714ac48a485f83b21bdc07c8701029611fc634861700a2217a198c3c9066127be78688e893d30b2c37f49e7820e051a4ebc37106ea23aa4eaca4d075e258a4e8c77903b210724e7c35d00730f2401c49c9848a23824e1c8431a991f3e1b582410f9d270637f814a8bcb1ba417f85e48c1f023430749b590ae259a307cbed0c1e1bbc4b9460f936a04fc3a2858d0c1e161a4dac3af12ce19cc33d8a45128e0ea41ce89bb13420bac4d8c35d132f082c5d9480191ba265c4448207041e17d63838a7b10da1b1c362870d0e1e210c5598bcb0bfa1ce42fa80d1092e2004405499790c6278c46e865b0cbe265c4f188dd13571c1c4d4c87510da1f5c55987e69337197c32d835d132f1c1c4368ab31a52111c17780d117951a7e381863718861a7a4c8c6610e71263e1de82f1180d262e31a89d490af215c4bfcb6d13a91e36078878c92f72cf408d85d912ad215e5cc885712e714cc5134857848a215a4b7c74b1ce5215e4c2896f13760d5c5e28a4510ae080437b80f906ea1c042828431149e2c4c022496f90ae1bdc07c83750e022f1448f89f900ba03e41ba88571b062b8408a814b146614a40ec491f88ce394242bcbe1178a0dd407c86f7064e1c046b782fd10ae34044fc80511076011c29c88498a0619c40a585c51b41072e07381131091047608980e50396047404c462f8042007c18d40e18dea0dd431740d381a60382410c20b1a991e56299852b144e28cc2bf84e30f451b96513837f8dde15fc3a24299817625ca0f3c35d05d621ac43a8ab9100e1f5c1bf8405080e2abc56180cf0532079c410801d15510df634a86c281770df4511808512b20d744c982eb0c62287c2ef8707179621d443687d7155e37ac00e8207127618d4310891b010a25644c982eb1182271c3d580bb0f4e1c441d88a24877f0ef401c437d810a25641ae8795144602144ac835d13260a3c042895906ba0f0456183bf080a101c04f816d010a25641ae82eb0e0e21ac55c891f05320df21dfc08512b20d745618d6d07820f0c1de83bf144e25dc48f809b0e7618d437189eb0dca157a48fc8c1138e207c72a48f583a20262042c08514451f4e2b2855d1011021631880848f1b073c0a546018b460aca21ec43d0f1902165118085008916de2ba8583116113a60e485a70341129e26285a50ef6143c04081a0810b288c0b08a1f0bbe288c042893b1182271c23380470a56286c253897709d226b416f83710c02245c1c5872d0cc2264c17887110a72076420e83bb0742246c47a8a271a3e1ccc3c8820d040a21ec0a881550b6e0432274c4a70a56286c2338047144614f429c88f700ce289c37d85a5117632fc6d085150a2e398436984e9027622c42ea84a10341129e1b382f90a56286c50f808512761f4c4d684a70cc2247c59a87330e72289c384871113260fb44698567072a246a48fc5df10f6220455d8845150a17f4383846906c231bc47b822d1779129e2958a1b0e06119c0238a23144a) (ReplayFast.packedGroup 6 0x95c0e5836f0426085c04389d10ef218dc265845f8956176a227c09b026e0dbc0188539044910f6295895a844b07640a5409b826e27ac18c843d10720884112809a887b04dc10b82150137026c4a94319822603a420b409b8396011c66889ed026e27c404382a913f2026c36686db0dae394410080cd006203a441c8213126a0f2c4fb83910eea263461087e515422e4432c82638a520dfa04dc1cb010e0aa44fc89f10bbe011c66889ed137a22dc09b824d04020dbc6d3898d05d61c5c04b844f1072078c109881b126a0eec31b83cb013627dc1d489150ad203343cc83190fbe2ae453b8b8507021f0426e826904c6053c21e444f826e09341b781cb010e0aa44fc89f10062087c49a83cb13ee1bbc22783470c6e103c0dd444f826e1ba47284443964a22d220bc36f164a1bfc0a0440d84b204da19bc0e901ee2192127c2650f8108a602e8148826f1034114836f026e2f3431b4137881a0cdc114813706de2e5c20e8d77049e357a206c337047a04dc20b4337826e0dbc19b8609081a205220bc11706822e5c04c422993d208a219fc36f083a357c30441d58a4a289a09bc4170a56075411e8443067e044c11c844f01ee04da227c491091e121441c8635187504de0ea823d067e110c09b81170132044c0e584170a16024411c852513d6226401984770a52131a221c1d5047a1bfc1b78e08882f075411e86ff06de38240ea823d067e1bfc11c8113022e046c304809910ca00ac49986bf145d0cfe37f836f0ad20c440a241d583aa072c1b7812b082e2ef412f805d00a2015c39d86370a260d1436c86cd0226045c09b832701320cfc227845f12b621940ff826d127a0f2c2218a2a88bf072c0ea836f177a105c12f805d00a2015c39d86370a261b641a28113026e1b341938117013204ac19f844f0a5620e44a981ff04da24d41e58adc889f28cc217c52b13f10cfe19f8ca30efa27b219fc52b13ee1dd44fa42918a9a16ba0eac36f03aa0a4412f8229067e05221a6ca2501ee21e2148c6dd04a20d32123c8a71219075636e81d5049e0d320eac3050606014402b863700ba20e41b781d50a7227420eac305060639320e5c36f046a090423281cb04be014402b82470c6e0c141818463092220e42478485023614ac66f41cb84b2011412081fd06de12ec04581d505f212fc0e5821504422ef41f1829083ab09041b781d5177a113a148c491085e1aa422f41d5897607541b786e90522046c0a080311ce90a4618183050dce12ec0ea808b008a09040fe836f08be0a441f1833d0d5205040188490852307f4373824108be0c1418184bb03aa022c3138465008a08d41b78b9705222a0c0a580310922121435484cd0ee112ee31b84630236113e02282350f3d0cde1b7825f0452015c41540af8a7214a44fa8007145d012e1aa89e48073140424f8da908a6022405486f30296050c3c28b6706da04a200ec4bb145e1adc0578a4d003a012c511844f120200e4077835d066e155452043378afe2d4437785f70cee22e419b8ad9019a182a25dc01d0096288c01c82eb015e29342bf86ef06ba18645b3444f807203bc0258a23015e293400e857f0a7a14b44fa8a2f1a320c262f78a408073012c51180af149a00741ae89db11aa267438f830906fe327c01c801d015e29344ce871f0096288c2fa80ef0afe1bbc18689810602113c51784e31a121c0c28187e3019a12ec0818b610b42149c4508a4089771bbc2bf84e30a061c0c684871f19a2046c6f18519114a3b0c2d0827b008d113e4ce8981015e293400e871f0096288c184837f193a15fc37785f5124a0ff425d80cd01aa140c28089010db6139c218828510ea21b43eb884306de181c2278e150031181e077835d1042290225dc0af149a0d7429589f51bea1f5c5018b0e861302bc526871f0096288c00e857f0dde0d7425d8a4115b222e42728a5513ea13fc3f180cd0c0e0c2437587db01de012c51180af149a1bbc1ae89db065207f458d8703149e28bc3838bcb10d621d436386c905da0bbc55d8a8d0fae1a3c16b831b04121f2a25dc659015e2934077804b144600742bf835d097517d6057839d149912ee105870710ea189443640ef928602bc526835d0e0e17d443a87d710d62a3455c804b144602bc526801d0afe0d744ed88d505d62abc56180cd14aa300c62b837f0c3a327a00ec0ef06ba1c1c52080af149a0d7443a87d7003a37ac4ce8aeb148221d43eb801d19d626041ae8ad105de0bb43648deb133a1484105886d1086201c02589db11aa329406d80d507761e3c480880f097620842ff8a2f0a56351a00ec0af149a250c00e85f58736267200ec35d10ea201c2fa8ca519c60a7415e801d13021f5c0258a23015e293437789db11aa20fc0d783c1155e2404527881904020dbc3f6809b0e761ba418280191a0a34043cfca2f0d6f14ac4fa45f5928602bc52683b1124902be1ae89db11aa02bc2fa8a41050a21d443687d715661adc6b186c70e22250c189899d073224942b3899b0e711ade46a89db06ba02bc2fa8a410a72012c40287350e6620342b286b70e0e21ac436863b13851ade31784408beb02bc077c6330c0902be07780af08c3080c48042f789c60bda077c461124a02bc480835d13b629044318707128621340774461815e24041ae89db11aa1adc52082038a7a1e7a057c04b1446)) (q (ReplayFast.packedGroup 6 0x1c4d78a330256029c4ad8e3d02bf001c4d786f5153a03e40af40cb945602be318801c814f001c4d780a7008a0072053c007135e28cc1ae870702da26540af836f015e044c0748111028e029c06540af94660d74383816d132a21d43eb880702be0dbc057811703c6219419b8051029606a42ec8b3301320af411e8da304be1cc415741e386ba1c1c0b6899510ea1f5c403886b151a057c4e588c513ba24f40f18b33080e0b0415f83cd003a207c75741e383c60d740d481e5019a0c5418d86c705de0824347848283cb0dbc0a581e500ae02620b6c8750fae201c4358ab906ba14d412c816d1585079611c830306de368c13986d90d9a1b6c0ff82170ff102be1b781e516420eec20381a90292051402b80cd158602bc4ca41e590ca0cdc76a415f97a6286a08ec035008e047429c88d0823b1d1c04d803503ca1d1c04d835d006a0474066828510ea1f5c18982010a7205bc1b78d4f02bd07960b786fd06de0b9c36482eb0e7626541f683d3103608b443281e50c262aec435828483cb1c941f686fd06de1a343b283f703ca06d43b6801c83cb0d7459982bd0a72075c2e3814b005624ca0afc15f003905be028805702de21920afc36f0d2a089c432805104be052c11e8a0e823b0d745e540af950e0fac04c409b86ba00d41b783050226026c39d870710d621d455d87d7015e057c06589a115862e4c0f28929105e0c141b78bbd09d608f408e41e593c6237408983050166001c1b7832901be036c513843915f228cc12b822d03ca0d143e5819f052e0fe212bc2d71b36179c3bf40cb860a032a057c30501361cec01a80af02bf03a44b940af860a026c39d811306de02bc4d080cb950e057c04c80cb07d61b6c1a440af86ba0c1404d873b0e0e21d43eb8deb17cd026e01a805702260dbc04d85d90291026e02b835d06de19443838875100e1f5c04d80cd01d22b0c29989928137044c182836f0dfa0aa41a44035813600d449a8007134e02bc4a9835d02260c141b7870710d621d455c88070fae095c074826313f21bf439d834900ae0aa61dd8ba50281098e18280e902262be40a68007134e0dbc3a38259131a04442ec815e84b31c5c1e18ca682bf057c543809884af001c4d3835d025627ac12b89f914e6019a12bc36f0ca2095c561898c815f044c182836f01ce08746b786cd0da6025c1a480cb047a067c04c8057015d00d604d8305000e269c095825900ae1cec4fc803512a6038471e4035800e269c04d811306de00d456e42598136001c4d38a7313e2044c1b780351d26254a12bc0cd01be151c48a41f181ea1bd41e241cb858a39b20b7c3030e75026e04d89f4826f1bdc1e2409b916e001c4d3812b15ba18c404d895306ba04dc0b78839044e27e4383886b10ea072c00f8ab9151a1f5c0f889f6844f0c0c3f682e10e75007e105835d00ce228458984ef003e089a0e5c007134e0d744de88b710c61c1c49a886b10ea0b544ee8ab9151a1f5c3f6898d039627e20b7c137000e269c04d895306ba2b7431889bd116e0dbc095801b00a205bc4fc80670e0e13bc07b886b10ea21b455c8a8d0fae2acc113893505aa097c11e81f113ee039448a81c10295089e1ae870710da210c43a87d7041622845688821172202e473f41f1937a22dc49a839b131a072e17583c317260014561416f86de01440b7893505aa097c11e805106de072c4f6837908722a7c2d241cb8a4a14a44f580f71a9e283c0a5416f800e269c1b789b105ce2aac39d809513da14944f5852903ae06ea09bc09b12a618c456e8047049a096409b88390e6200c40e589f902de1b543748bdb1ca21d5a0e5c007134e087c49a820106ba04ac0338f1b031210e44fb865913da0234376847904c504de1008007134e0d7445b812b03c60c0c1098935026e05bc4fc806711420624589870709de007c24c887510161f5c177831282df0dbc5de89ed0e7614a40eb814a826f24d400389a7019a228204dca650c62026c17c8007134e0dbc095813701f203d4033883910ae08e437e8ac8826f0be41b783270dee27ac057811b044d02be1b7814681370be400389a706de04ac02b82590e7627e444a8066806b0d74383886d108621d43eb88b7041622846f5882106262e444c6862f05da02e424c8b6510162fc44fc4007881a001c08d81f0800f001c298809b06de00d43048137039607640b78217015e021c15484ab13a21de42d9854d13fe18da057c635015e28ba0b7c13706de07640a5803103e2044c27a8006815f1494003402d805a24ca04dc24d026d00d61f08814800f072c09b836f049a026c0038635006a0c640b780af0396001c048847706de34fc0ec84c7098218dc19f85cb0b7a206c1a38491091e1b5424a41f186de110a0b7c36f1a7e18d40038137049a095c3988473088a07c410980af03960dbc0ec82251abe17b407985db0ba601e43b885b30ed2124c31b809902de0aea18ccaf5013500d604880350062288c5a882250ad211dc25084d2813704dc04d8319089e119401884170236157a232c137049a0dbc44c81f3177a157a227c36f0226110a18cc09b089e11940e5804719a20c6429581370396219451982170552021a232c44f0632072c0238cd1013604dc29588651cbe256c1098217127a28ac1e58a31075214e423244ab83b22744242c77911e618da232c1d9026e) (ReplayFast.packedGroup 6 0x305217ac70d0e1e16e2172c2f5065d0b8626281a085af1de44a142d386062f62162c76f0a1e25542eb42bf8b022d9a153c5df0c26355c1518e00853f1a4c153829f1c010aee2ef853d0a5a0d743838b1310d621d4107820715761f5c067878310221f1421182a58c2218541528232855f033c3e582ed1a710aa61898d4d0a920bb4177862f1cf90a5e292802e850b1b8413ec4e309ce1b6c37b82f906ce1a8c19380f9165e1aaa131cb19126a098c47182738a5600ba131cb190a7a24d210dc21b198d095e1e18e9e84a31db4469424f96323192063c0c71081093637b8e5109ce1a8a120c4e71d79089e337867e842f15e438e84e50f4501962bf87a280c3019403082f1049d077e3b881de83e31de40efc9550839020664b81f1010210720b1c3a90e7e10740cb8d0703be058c2d0855883e3076c64b841c83cb1f8c5bb850283c70dac1a2841d1a0e076c004801304560b920e0c5f30caa1baa0cec19d0ab106ee29480948333112468e81ba83030ef474f416f8b4615d42eb415f9936249a0a0c57f027b140409bc431162504762ec81e081971bdc37a8066817725644b186350a46254a057c1d700ae02c40a5845f0302176a053c02f013714ac57640978a56254a035c529005d00de4ac8bd312cd00be1b7802f0e06046c595806b006e2f6c45d842c806f01ac017836f01362ef41208439012e1c0c08d8e81027a01340378037165610ac053828680d700bc1b7809b177a090421c80971d0208b402681a900de0eec01b80f5015e31b422c80470c6601ac43588751576201c30a84070bbe0d744af40af809a025c1b7802f01363a0409e8bbd048210e40378037014f1c0c08d897b16ca1d5429880ba81370134017811b06de0cec7068e76812f0134017811b06de0524013805d00ae39dc5de823d0482025c04c406f809a00bc381811b06de01bc73b8bbd047a090404a8957013208a404bc1a7008e31b204ac05703ae0522037c02f009a1c0c08d836f004e38340eb833b12ad0136017870302360dbc04a86e9009a39dc28c80270b4e075c6bb404d805e046c231843906de0d1411680950dd23c6401b804d0bbe01ac4358abb0c2a11645ed406b8e0e14c423d404d805e046c231804d0a7200d2026c02f0236118c21c8e94806f001c017836f0e06046c595806b10d201bc4d3803701ee26b40288149009a38340cc823d013214bc0eb404d82360dbc04a84630dd20132037c007163d01ae0178037000e1c0c08d836f060a03a44d6806b00ba2cf44ab853103ad01ae017836f17aa0904275804d808e2f6a01bc36f0e06046c5958007006e21a41828e80806f046c1b78ed4805f029c37e8007135e0dbc0578a2b006e10c40178013060608e40b783d3132a01342ef8a2f1592080472f889d12b501360228a2e805f00dc05386fd06de00bc04b816f0e6228bc12f86fd05c22b2435a86c10c561b8c3ae402f809a00dc21880af1456001c4d782410bbe00bc17c830112b62654105889c805f00dc0358429005e00cc053816f04821cec72c89ed04a228bc037895b026e14cc50d406f814e001c4d7811d14be24740e784cb016101ae01b80af014e0dbc0048305022619440af873b1686015c035848702ce01bc72c845480df03a457c404d806e02bc05386fd06de24f402683050ca2025c39d805705a601ac126806880d7002469f845680d31224252806f10e1013601b8731085224f4053816f145e00dc0178033086202bc51580a7000e26bc1b782d5008a18d412f85df13da08b40f8886b10da2aec4218ab30c2617f43468659009a247408e895b075a08241c98a311436330c4ca404d85aa0a541b7825f03961bf40e080cb1c3e0e64058834104fa1afc6e24037814e1bf41b78a2f008a18d401b893d00d20134126821f012e2192026c0a700d227b41b781f110da2acc026895b05f20eac1d6873b123a28c402b806b10ca044c32880e70282265460581d680d703d4035404d814e1d1c00389af06de026c08e816f10ca24740e58e4b00e2013406540698426089a01bca2f0c6a27b402280af145607c443a886d0fae210c01b81e300d2286c743820103c901a61b780a70dfa02bc5158a2f008a18d401b809713da07c443a87d703c6219419b806883c70dbc05386fd012e001c4d78303044e0f4c1008e5f03c62652034c0af145628bc022863513da07c44368ab310ea1f5c0538007135e04dc4ad835d023a358c48e8e17146100de4f681f110da210c0538747000e26bc11e823904aa09340f28a1b066e08244ad809b023a219448e803700d2032a104c6f7107507960538007135e0dbc1948b451d0e19841058a3117ae256c38c8d6f1076079420f41f1800e26bc383853306ba286c122895a80d701ac026415f82be029a0f2c0cd01ea22844ad40af8c6602ba0f1caaf12b502be05386fd06de02bc00983030472085c0b78ac9145d02be31380a70e8e001c4d780af10ca038404d895a82bf392c2a340af83e2256c00380af135d032e1b787f4814f001c4d7815f12b6032c053891d000e26bc519812b02be256c1ae89cb118a1c1c0c88995073224f4431839d1461064617583c30e2e0d74435887515722a3440381af0e9e0a840c8415f814e247400389af14660dbc09582f90756057c07883af127a019c5158a310dee198459a83271102080427d8a2e814f))) (q (q (ReplayFast.packedGroup 6 0x11c54987a90b4210dc3308011112623b42a488e506ba0cec58982eb133627ba21bc8f10cc2004407184ef112623b421885fb086e1524472835d0e0e0cec43a89a905de0bb43eb8ef48a931c0c07184e30196087417c837b0a0a34241a087f10afa0704712454783ee177c385890101c6126c472873314f621ec440835106ae2a3442288e70bfe0be410082090fe208e450c8703068e0eec31a874f008e345a293c65901c60dfc3b9890089f716943bd44f59bda256205dc4c50175134e1b084d311c913762d28a0689a70d5c266c0a7129112ee45e8b67098604d42e941bf8c1a1efc0df4481879e1c2c17483810f221fdc44584810e9912ae0ec84e30a110f1e2bb83c68943131446444998e160bc41e78a631be60e02146c3cf0e7221ec4428ab90faa0184146448f802e003400a842a88bb1dc439185a308b9118e29b88fc88bf23e429b8a1a878f0f1c2c18556878f32c42c38918866f0ddc0f441df8ee2077c231875e83d307643b8841c806f026c01b4097880e102c1e385cc806f25341ab894f113e256c0f4887510da201c5598c77012e0cdc3e9886d15660cdc2ad8037171e259c2d28963086b131421a40378cc2257c4b18d19098a00dc2d284358eda174219bc7390cc22b8a04bc9531cb607a44368ab31086256c04b86610e661ce4362855b0bfa10c421a8d0912b105ce762817283d3343c4a640bb838e068204bc94d06ae1c1c4b1894d091e1b3c366887510da201c55981e901761bcc4af8661166a2a0439c89671296156c3b68337012e1d7a19bc357077618a420384cb03520cda05dc0bb12b507a64a6848f0da61b3c366832903d2257c3798959006e14dc2d2876d11ca234c3ad869d0a32117c70c41e990da2acc24786cf04fe198424c8b3515021ce44b3894b0ab61db405681e8891f0d5c4a7889f0a622564379895f0cc2343c43a886d100e2acc63b846d091e1ce224cc3570e5a21d443688071566126204bc9630b4a256c31a80968933253c44f896500222cd43308c770e72259c39985a50e1e123e2b2880889070bc41e78b8488f7131449f887e88d71bbc2bf8d090df6169464e87a908d6174223cc7250c521d9223bc53d15d90b6616c801088e71624459438d871a0042232c55b0bb5118e2d4860888bf1b3c366875f07de18a40e388f285570aac3ae445d8ef620a222bc3a7002111561af835511c2001c485444f99420e9c4848deb0021110e41f8e4e86d3035429042c1871a0e9c4cf427986fe1c6c38e818b027d048629585330a72177c233812110d621d44368abb0fae210c01f8595010e2ccc74f82c10a7a011c22783690776110c2228a1b12f233ac1de895b04f22652222c6fb0b4a1ea428a8a230dc20942221c455089626143d08f1b07861114221445599d60f244da43698776239c47b88f912020f2427189050df616943b68368889f0eec194844b00de23dc47c870309c61ea42d2837b120a23943d084458416166a1bdc36705f2206c3f88e48810f011c2fb835106ae021a090c0470bee343c3838351010f0d741b0808713b225e44bb894909c61bdc07c8a670ff22122043c351008e17dc037837b11ee23e4472870309c61bdc17c82090f5204043f885990b4a168411c881b10ae07041dd8e25010e130c2be8ac90fa2017c2ed808b0ee604845a9890286f701bc47b88f911ca2784271861682430d441fe806f11ee23e4472870309c6146c10487a902421fc42d2881b10ae0fe459a837b0889112e4b6806f11d91116221806f1b622392221c9831dd225a220fc35719d90a8e48188e5075e2382119c2a30465089e34b8227197d105638b838104ca105220bc1c311e91036003897087ef31246cf88e487d709cc4b543e1811a0dfa1e9c22b047f08fc12f43cd8e060b4a1e2c5a511a61dec31143b389ce138c094405986e603e402c89c086f31bdc22481010a090d264aa85d50bb616a4506433f8926315a19dc6830e161c1c6fd887510da196c32f87d715660c4c62a863b0bf22e1c2dc424989c6092461343378bb61d542e9424f8eda1bc2008c24f1276250c31a8010865f03e41ba8c6882d300240b443198a6e019a008c01112690b5e19c876484c71b5467840398072176a113c75d034e16ba108c0d10421086e04689388023119c295853d0a7224f447184e305ae086c00889450dde2fe45b38d0901f2089c45e87a3093e1c7c2ed81d90765089e3778d0909c624e422e844b06fe089c2d080ad12e9004610d82d70a5624f4271853d11c614e42338263125a0c644a3870b0676140c28086cd0dee1bcc49583550e0e21ac61383c9126207642ed849f08a600a4008421b8a7a238c295893d0a72119c2ad857f128a0c644a384e304c624b419d8c7306a20d541ab892b1262185c0ec821a85af0b5c18c832f128d0b5e295893d0a7a238c131892d05ae2514377833716cd0b5e295893d09c614f4471853904c624b418c89470e160cec28186cd0dee24ac1aa870710d6309c1e482d68677098c4968337819a03e4646892a865f14ac49e84e30a7a238c29c84670ab615fc2e785c3128a194c0838115065e31cc10dc263125a0d441aa8357125624c4284821b0d150cbe29e88e30a72098c49680cd01f224ac67482d785ae24c218cc533127614ac49e853908ce169437d87a9008e250c37d85a50eda32fc09885b11c52) (ReplayFast.packedGroup 6 0x5ec4db801d0a6e258c51180ff0a76108a0bdc17b0742258a0bdc17b075229320bdc2bf120214ec1c7899d08fa288c0bd8581149e0afc48083a505d6288c1af8d030a7a14b41a08a40874b0e94008447d857e21f20bdc2bf120212bc23e89b7003a258c0bd89d488fb11f415f89010a7616043b8855688fb0afc480847d12c600742c3447d88fa293415f890102f6161e4db853b03a505ee15f890111aa14dc511839502f6267410d898088fb11f41d489b686130afc4808309095f14dc511430986120e3c257430986120334257837112c60dac4c082e906a22f2a184c2bf120214ec18445578abe35aa184c4af0b0226742ab801106e2258c15f83091201157e2d285d4861314f44fa86770611155e1d284af857e24044db853b003a258c15f89010a6e288c37b80ff0b022d9c51782bf0a5a240223ec01d12c60afc480853714461bdc07f853b0b020d265b38d6a857f0afc1ba83770597258c00e89b6857f0afc0798a230a6211f415f80f112c600744db800713020ba41aa81cd01e6288c0668183071e0c544ce87df156a14cc4fa8229020e298c527877106920b2c0f4447d857e03c44b1801d136e001c4c08355039a03cc51180cd07760b964f28107045231aa15fc2e514820afc4b180e104461bd4345832714460bf400c853100a21e3215fc2e5148200744db81cd029601744fa82bf0de611f2236c4af00210afe02e82bf13e9096e12d81e8857f14e4299852b14460afc51742e585ca00744db800713020d5400e89b707520e94526886300210b9617281cf0296015c02885f712c627542118a2313b60e544ce83a1136e0c644b08a4f130232dc39d44238b020d0a172c5f70a62288c17289630dee1c0428285030ff205fc2f642e5803a26dc0e68c690c0909d611182fb064d08de2f9823704ea07fa118c3770126071437c407d8a6214e42a48557041e1c1c4368ab31086177c6b4807d0e7217f42368e03111901f62a4870710da2acc29885390a76155c6b4820f040e0ba44358ab5177621d43eb8abb0a52197c2af87ab067601f417288130c7608c4211870f12de1f822afc9bd0c6a276a2abc2e90e0e21ac55a8bbb0aab21b442188750fae0aa2108c70710da2acc4318567135617a46f087391a52081c107821082a714e40a945498a7214a40f18355005e054a0f1c53b03c5151e330820b0c7e2e42214c4290a0914d6017896a8a4f11dc472451d89c61bec2d2851882132384084891c81830524060814a89ef0e7c008447b838e12c221bc08512b10f4e2be8cb0868328bc68c89f4859b15fc37784e308f50ace2b98c4a8547007c4754283875a00420f6c08103c70d044804191920a05b60b6890082c716842ea408192021dcc0ab8905003e23ac0c883a311ca0e9c008893911fa082c1d482df010218d447885330f0e23dc27186ef0a061f8c6a981ed063a1f442ef895508320f4a040c157120a007c47581910ee624e41d188e506a231240408157120a007c47582df07221dcc0c883a3074e07240ed840f03c635dc36a86e30dd20c143a288b302c6186a040c157120a007c4758191074e1dcc1d1893906a2239462480810bb5078e16f81db081e255434f823d03c5020616f87730996131431b841d010201142e4823d008e078c6d0869e832318d42bf819111e1055e38c877302ae0a0c3358697167e1b443668657197e1d7415885a901321a5446f428382ae1dcc14186cd0dfa304c13b88e71c4a1aec15185a3058a23aa141c7730e32055c159875b0d5a0dfc14188f68567169447c86350a5623c20abc57f11ee055c12788f90c6a148c47842a386ae37d400f890506ae240416682b30ce623f433d80110e5a201c3eb8ceb11ca0a8c1cb8436859b14c4166443781f623a2166c66b0cf238943a1801f120a168c14142b38cd619e471288f70ece1c642d188fa850714cc21a88f084370bc41de83571d9e101c25e809f0506343a0fbc70710da210c43a87d70a7206be10582a882af15d40ab416d85161bf40228467008e119c0b685330f0e1ea447b41918a6623da0b6c52b0a72169447c41578b063892071c76d0b4a0aca043c16d0321007e07181f71202055c376808711ca0d74046801f0afe086c47e81ed03521c1c43a88070a6a23a438f839b0022149c6ff401f8a7223c404388e502ae0d740fb889311da18cc47e8707003e06bc008839b11d1021e0ab86ed1202038c0438431143234241a0857e810f055c37680e30e8e021c2c4857f1bf22fdc52d853909c623c41bc843706ae239c65b87030dd617cc3f882cd0a3910de0fb80e302ae021c6fc857f0a7223c431988fd14b6163447081b50b122fdc3768b130e0e080443a8807086e1fc4104858f11cd10de07184e305fa17cc375870311ce0f24652437b87260042043c901010e0d0629c828a810f055c376890101c61dcc1d683971272004447488fd078607b40d48e9f0c6a07dc07184ef11e214ac04341ed8bb6280426188bd0f0d055e481890103da224c47685470cc20d04473835702ae273c74443419202286448086350e06038c27189010a8e198400882d50cb207dc2fb874707fa23c402385390f522a4c2d084370a923aac2aa88e5043a0d9c1bd8209052a0e4c1a087f109ee37222aac6610022224c476835d06762c4c175899b1ca623a22a4c1f70a8e23c429c870301c6)) (q (ReplayFast.packedGroup 6 0x293c52080cd0c6627d429c803907ba034c480837704b60892096c0d3120200744db800713020ba40bd892513b62354385833b0e0e323476b8a4110d621b406680d101b6288c55986f31a5231542ad856d0a0612cc3c040d382f624944ed88d500ca29341018a41025a07144b180d503f2034c19d8dfb0e0e26ac177865f0cb621b422385611bc1034e01c81c512c600744db853b149e1c943b883dd01a507e610585210b2e2a9a0e2c12d040629042ef8065149a00e40bd892513b606fc4db853703621c1c436884315660e4c00888ff0242165c10685fd09ae1ce424b88a8837f0e2c01c412d80720d7c1b08963071626da069c8d31ad5020e4db83910071019601c8065072226da032c039003a018e1cb89628073019401c806301062602031c06500c60ddc0e2890080c700e429d81bf12c60d5401c899d02f6249403188d71499018e03181f9120206fc4b18355133a0bac01c86ef01a6293c2948707179628bc43580cd09c62ad43a48db30ff2279c53140d3920201941d380110e32018c37781bf12c60d540968039133a14e44fa85290c6628bc52084e30df6082c6f585df0dd61f946a98aa10eee2c042f9843101a507e601c81f3846a18120dfc12d0072018c032899d02f624941b886f707460e7c52680111816220442281c5120203e41938201044629042cb8539172208d44fa412d807218140318065037e04b406481c512020ddc02e8b04838b14ec01c41bf807201940df83770be106fe0f981f90072019429d890100ba097c30481c50a52052408c8a2e825b04b4374806300320de4185412d80720194041c0070be100e601c8981010608d4130408380ca00e44c08007120205ec492808312c60354096408380c606fc4fa8065007226041b5808307461bdc1cf86330e0229340088a410b2e1fea0dfc065007206fc4c0408380ca00e44c080071202020c3c9426180ca27d40dfc007037d05c63138a408107033401c898100c6020c7818963025b019401c8981000e24044ce835f1135020e0328007120205ec18e86df0e0635aa01cc99d0072258c0328063074629341cf8011025a290404180f912020d645e7408380ca00e44b1837100c61bdc096870102e20c9c041891f13e906fe29e89008107018c01c89630dee01941b88171064e080423f8701074629341cf8011025a165c520899d0e220bc41fe817b124a276c46a87050a0a156c2b9827b0e6e21ec442888115722a343cd8845172213b452783cf01062f3c030828d032a0a841ac8179013e06fa0b8c03912c6018c37b806508fe0dc438082ff00320de403280630072258c1d18a4d073e0044096899d0e2227d452685970a56098451784ab120104b6032803912c60dc403180a10072258c03180f908c1037638085088107018c01c89630dee01941b880cd0e02020c1ac890101421fe411240a184461a2a041c0cd00ca00e44b18371074629344ce817b124a020c08384b7025a2402041ca6309321fac0b88f2080732674178806300ca05ec49283550106033406a890106ee076411284b718d201440838039149a1c440508771149e0f3c53187eb0fee2acc1c0817118a902860328063010603340bd892501aa24040ec837718d208940288039149a15a41aa830d133a276c46a83b904fe0b4420e8623149e18f405a856102e2120201cc1d90afe325c01c4083933a0bc41aa8bca80c7018c1798a2280c7288c29882e50646267415f8083149e0f3c38b82f1144601940bd892513b6235464b8a4d0ad6330c43d888511062ad455c8a8d0f36120c1c081950542199c3a785370c8605440aa859d106620c441a87b116061d2c306810f00c635d41178aa904d6037421d866502f2028424e42e5944621f44ce82bf0106293c1e78a2300ca05ec49281d906ee0ccc4b180df06aa0b92199c323145e01941bb899d057e0bc4511817b124a0e8c5268cc30a6621ec4fa8ab500ba0ccc3de43238a4a288a041ca230a62288c3a3808317a201943b8853313ea0f147604083949a01943b88a2307fa020c4b1853700aa14944808a2f03b2157a041ca2300ca0dc41918ec1144601943b8808303d221f2191c7711446188c2928a2f09f631aa169c63318d50afe511898100ca001c43e4065936e05ec4928065036a267415f82d313020d5c0c042d38be200741228962857f01942988a2280cb26dc00e896300ca0dd41b38321064624044c0853714460afc2bf8348857f26dc4ce88d5057d01960328a23136e14dc4808bd3149e0b4c5098c9f0a4a28bc01786fb0b4a234c26e875b151e160c15c8a09013206840d1822909a10b4e4db85371202267446a8a4d04360a5c4c04065936e00744b1817b124a267446a86f705a6240403283ad043a293410d898110763c0c18483bb0786206c37e8a4e861306c41b08e9e85a726dc00e89630dee267446a80f9048a1c044c085030afe0afe10d8a4c80cb26dc0bd8925036226741db82bf13020b4c5278c9f0e320c242968a2f09c611ac0324309803a258c37b857f167e26744c08361025632a42d1883709ca13cc588898f145d0b4e0bd84f912490afe0bd83b7025626dc00e8963057e0be42bf86f7149e327c38c86fd167e09f4375864705a61a1c4a884a51e06342459742d384fa1bdc54e82d31e050afe4db817b124a06c41b08257133905ee15f89010612) (q (ReplayFast.packedGroup 6 0x249c377827680fb0c8c48d86ef167e19ac389404d98be2484647890f0646246c488804d027a1c1c435887510da2aec5468807156601f40af892706f635a44868a8112c21c4432c865f12161cd4492855b0f16150429f8c8912521db437e81890352101c59983bb057a317448c84c30d861a3434e87e1038e116447082f70f6d06263b6855f14020b220afcc9b009901f603e815f009901f6487804d027a0c8c48d86f718be2484647807d0ab614ec47080f9031208041208d1b162506260268323123603e437b890f12220dec06c830b121904f6191891b06c20d5c470890b017303e405c407d809a0c8c48d807d01f20bca03ec04d121e0c8c48d807d06ae242c05cc065041101f6026870710da2acc39a871106f62432026cc5f1242323c2ef890f122224241ae870710d621d44368abb0fae2acc1cd8227009a35a405c82af1a56372c3e3873d0e961f74429813d18aa2df41898207046601f40c4413d921e0d7444b89110e0e21b462f892115660abc42188750fae21ac191855b027a1cbc29c830f8c760aa209ecc5f1242243c1ae870710da210c64785df0646246c6a085fc8173317c490890f12120d74383886d1566089c6b4839b1086323c2ef8323122204f405c85fd0e72125c3c540b992120e6c113813d18be2484487835d0e0e21b45598d6910d62aec64783231222197c492878b0e7a315439a87dd125202e438482330eda0eec4698635059104f6026890f06ba1c1c4368ab318be248464785df0646246c38787350ab6150c3d3830f0279089e48489250682242c191891b124e1bbc487835d0e0e21d44038c8f1222225c09680d3011a24340f389291b7e04fc13b83930dfa15bc62e8227077610e41ad84068683249c4878911112e034c1a0439b921e0d7438388750fae0334561890d009a034c493404d921e0d7438388750fae21ac55d8c5f1242323c4888897191a2f2c18d890b05de324449287d904660eec1cd88e1009a18d44f9439b991e317c490890f191a0d74488870710ea1f5c18d8bcb0d8e225c15dca7b0bf60aea1ccc35712160c8c48d836113910e4e64e837e83cf021c38b83c303cd0d6e0dc88e081db03e4076810106b61fc207ac0f500a2052a1a4c4c305190c8e5aa832286830efc48643338982176a191c53312290c2e4b0890a85eb1de425042f38a762382176c12100890b962b985a1117a1b3460d87a885ab04ac4c542d385d21fa45c442d189fe1f8c2298487098616c467d85da855f20146e582f4854f00bc4bc429f91e214dc4f542338e0e21d440385df080a3a7c6ab809f1a9106263c482330c2502e6383886d156635a42ef886b157600fc43a87d7100e218c5d8818916260c6c189865f084218bc17680b9134a178c07288550f560a7c15382af0c250a4e00b829285932454163c52b123900ce27e8033181d0b06224857f09fd0afe2318a1e852b040407686a485270054006827f86b621da057c27f015d004616080108397072c008406980d20042146c2c9002109d646d801084e31024008426f84fe34da0fac27f03e909b6679801084c33bf4008425b9ce20042115cdc3002108961638010843f2774008421d876a0042036c06d00210866136801080f309fc03c421384e20042108c27f0d1101c60388010840709bc00841f9876200420f9c2d1002107a614a801080eb01d400841df8d0200420e2c27f045506fe13f83b6836f09fc1dc417b8cda00420b8c67d002104b633d801081c30a4c00840d38736004205fc21f002102ce109801081070864008407f85aa0042032c21d0021018e1cc801080730eac008401d8df6232a00cc063120200e400c801d136e1f3c4c0817b124a0194411896280cb01fc00ec065149a018c4808019007205ec492801d06c206c44b182fb016626041b3847101060e4c1dd8a4f0022189c3858597115d02ce03189010a6e288c00e896300ca29340bd892506c2006401c83290166293c1e48be30ffe14f42968a8d13ea28bc1eb8c1e81670e4c0db408387da11c2031c063010627d2031c06312c600e417d84670a66299c5114083803208d2031c019007200744db837701062934031872507ba02cc00c81f28167092c3b883e903bd020e00e808280c7293c00e89b7000e26041aa82e90032276c46a833b02e1006606989010032018c4b1801d06aa26dc003898080c70064031898106ae01fe0df89b680c7034c48080630dee0a5c511406381a62404031803905f600646dd838b136e0d5c4c0807f149e37541228a2280ff00641a880d3120200e445683ed0dfa02fa031c3970071006601c8019149a018c00e80190106293200cc0d3120200644b1801d136e001c4c0812d02f6249405989db11aa01fc38340b38032258c00e89b7071a00e200cc03906f602cc07081e9003103860bd892500720bec0698901025a07146dd40b381a6240405980e1148205ec492812d13b6235438388ff10da08341028ab31552135a0f4c03905f6034c4808375025a05ec492821503d20c9c0e2c6f7038907a609680d3120205ec49280f9038b288c2b58384825b034c4808039025a258c1ba81c50022165c37a827501f20b4c51141c5872600e2096c0d3120200744db8377007205ec49289db11aa04b452783dd038a19841088b0903d1071600e89b701a62404003898105d22f2c00e89b7025a) (ReplayFast.packedGroup 6 0x16438c877311f601cc29585330b6e137450d41858e321d7c3b086cd0d5e2cfa02cc6970ee60b243b0818500b2188a0c2c7190ee60b2434b866b07261d843ad86d90cae0e0c14c81851b7a1bf456081a1098a148c0394299853226b2164c66b0d2e1dcc2d4837d0b5219ac38c87730b82132c13b80990da21b345d541858ee61c6400e863503090b1e2e0837c851f15d42c18cde851310b4215852505ba2192136c94d1bce26e2132c16b078d064e68085ba806f252401b8964829303fc007410f956634a432e88430cc226444e287330ada083436284df0bf902f642d88250a4a1672030c2e313a1012e300806e8047082c09585310a4a14cc0ec8635137a22dc003837705be25c44e882e906aa0c5c1dd87df0fca012c55c8107012a052430f8049131a1c5c5e7838104ca27dc05e81930752043c00787af00c21e0c21f8022844f0f2c02241cf839e003a060c057018236ba0fec43102c7156c2b3850101e703cc007414f874a003a037c06f12fd04fe2ba816280df2f9c0a7885712ce04fc52881fd00de0d54383887500321f5c3bc8227137508a631a8018829f006442b8967027e29440fe806f06aa053c0e7800f10022f220a7c635027e29440a789bb058e21d43eb8bc9044f215c4b3806f06aa278c46e880112260efc113800e829f2f241bb82df083a0eec4fc885712ce04fc528806f06aa0ba44f188dd029e244c1898a9b074a0e341078207019a003c4d081451d66034438881070f1e22fc3f580450fee177c29583810f4e0554270414f93f20eec1bb885712ce04fc52881fd025601bc1aa82e90fbe2ad455c88bf020e14cc2958095028a289c30f80cd01e626840078711070201140aa814f017a177c08782890f66138209fc1fd00de215c4b3835505d205045228019193e04fc13689bb03b20ddc16f841d08ae0eec56887df156a22fc08382290f2a27e2136c1fd193e00640a08a4500de215c4b38355051e183c007813f00de215c4b38ceb06a604b437241fd97ce0b1c43a87d7100e07f4528806f10ae259c1aa82e915a209b44dd81f9001e034c07d89a0858f01bc42b8c4512cd09b60fe845714a107f6037885712ce0d545f38801001e14c451380f303fa26ec1bb81cd18d233520fec1fd17ce01bc42b896706aa200400789e312c2089e03189a083fb2f9c42b896700de07561aa886280df25fc4c2802f0a5201ba0afc045003101be03781418c620062037c98510ae259c037897f000e0d744dd406f851e215c4b38a4500de26140a0815f120a001c4dd81fd13422b0c55780cd040207541b780070afe1bbc4fd81890a062d7c11e81cb0db609b42c541fd8282034c037414190ae259c6f5815f134224140a0852083ab289c06f800f0c1e00620a0c0cd10ae259c037820b0282289c06f81ae82832614037836f028206240fe8da2835f0e74007406f92fe215c4b38a51130a001c1b7806f13760d740d78227148a200400781cf18d203cc0ea42418b02003a113c633035f2614217806e8313071c0a5814500ae0c420afc2d5003104f60e9800e8213240c5188a99133d003e007892480b3076c479400f827a2434084892918be248402c870710da2acc0078391071a2cd4493413d98be248402c870710ea1f5c00783fd027a113c493413d912e244402c870710da2acc62f8921021224a409b800f166a32e209bc2eb067504765c987110e6618ec1574109973614e402c870710d62ad40078323123604dc485811d07760f741f28623121a2554178832d020e04f428e8108827b0ddc5e6411d801e0b7c19b88e1023a16943db411d801e1dbc62f892100b21c1c4358abb0646246c287876112aa1a3409887e1023a2474170845a826f003c09b86fd07c60dac0f88ddb1b0904de16f800e823b0bdc253804680fb325c1bf4059826e0c8c48d800f08aa24241a8885f11c2249429e8b9a809b022c02c400f921e01f462f8921001e24a4026822710da2acc59a892702be21d43eb886b151a04743a78b830e2e24341cb8ad1121104760078929023a04f40d48c5f12420134113886d15662cd449389250ee60c8c2da85990ba9057e08e890f18be24840078929009a089c4368ab3166a249c647832312360f0c486871f02be24246ff89250cb20f820afc90f18be24840078929009a089c4368ab3166a249c1e18397121904f6191890f18be24840078929009a089c4368ab3166a249c42188750fae323c44b8e9f078624340908397035e242208ec2f318be2484487804d112e0c8c29c891500fa07dc484891b001e03e41ba832f00ba353c08e400f801e04de29c8b5c80fb0d740af400f801e013462f8921191e177c48783231236089c435886d156a210c5598991124e16d40c4813d123a37fc2ff85fd121208042188399072e140409b890d01f2242c25c88e0801f156c03e813d0ab6013462f8921191e177c4878323123624441138dff10da24244218ab30dee0e642fe800f086208cc68482c68467125c22084df101a20b432e8570826f1bdc17c86fd026e0d9c1938cd701d904f609e8924826f1bdc07c80d90a02080409b4227921e0c8c48d87071a1e0d741b0890b1392242203ec07d1249062617b846b008d01f62a2853f0ab601346478c5f1242243c09e807d124e151c53d815f8732242203ec76700f904f60268c5f12420c8c48d86590cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x84c0618b7f0711019e09587870e061884271870501d607940b78a92808714ec310804313e9008e29d8487030a008c4d3819b06c21884095878709c614ec0c589f10afa26f445b806701fa01a429389f5098616c42e9876d05aa06a420b80d7124601d40b88971095a1c0c34d8b610f5210ac023829b00c6090c10c898d03fe080458340698dee03fc5b3406782561e1c31084e30046269c0cd86530a7615f403482f7008e020c37b8705000613fc24f85d10ba61d4c03382fd097d020e09587870c4214ec03482f7008e008c4d384e30336194c2be81e50d9e038c4fa40698046269c007812b0f0e1884271819b0ca614ec2be806f13ea130c2e9819703ba02ac05281d302e212b422680690a4e07944918f110d9a25c44c687a916c2059421540698156022c0cb857d09c61bdc382837b16ce019c17e808307f21c0c0348321068d074e310812b0f0e138c29d818b13e2008c4d383611e35008e310812b0f0e138c29d818b13e215f42448487003a01bc01189f703a6149c37b84ff0862085c3308b35110221141c5872b17ba000a10bc621025614ec3c3801d00de008c4fb81d309ee149a0e9c4e3031615f41af89f1137a22dc4fa84c30ef2176c0e981db001e0354646833b12e20b9c0e0c36b0d3d008e29d84870045066e29d8487030a14ec09587870c42066c0e08526833714ec09587870b4a01bc385862109c6062c4f88537137a22dc49189f503360d8415d804483370d842aa870682cb22dc310853b031627c44de812b0a4e035c1b0857d090e004c00583030406018c007810302ca066c280838904c20eec1008b4683831694037836109c6062c4f88f1b0afa1bdc5b380ff001e1694037837b131a0f0c184418b8de6062a0cdc8f10a761b8c6018cd90ab615cc2c08b27001e1c9c4c68b31110a201c3eb8c87107e269c29383651c91062e2be8bac830b27dc011c02313e9000e37b800282df011c0b7417d86be049c18a416f8a7a2c3209fc23b038103260d1833d0192048a00ec53d0a761dc469085a5027e188417b8047003a05bc2b9857d164d05be3b880ad0baa188c4aa834f0ec100763908339003904fe29d8d210b4a1bec3b88537027e129c22e86cf0dc21c8428a816f091e15f4511416f8ba2130424a88b0827f1dc41e24127819a03541208b66821714f44cc86331319016631a804302de1dcc0118575024e010c0ec84a1027e0162062c52b145501660de83868087049c3b980230aea24e402184a1042d010e3b980230aea24e409383a300b20ea427286ef092605f426282cd14020b042e88b1503ca07240ed8419081e07ec18e8103021603142008d77008505f63b980230aea24e410b417583523a7a093c0230ee6049c2ba89390c6a085a09ac9530242257a093c05900de1dcc0118575127218d406f4067832e11d45b3812680470114318863500b201bc0118773008e05d40c588cf0cf2304c0cd80670dde0dfc370818505a22d9c54984b102fa04d40f24185804601640378175031619e43b9819b00ce0dfc37086ef119e0ebc13b8715030909de37780590ee60b420cdc02300b201bc03ec4ef00f90616261867900b201bc4678773096217440cd869510a207720bac05900de1dcc244866b04f2037e033807d86323142033c9ad0c42019a039c1c70df100964d98319143d008e039866b0e3601f40118dd70101008e02281d900e60ea422b83910cd61c6c03e848900b201bc3b981750046131427481a105c61b0c34c80990992009403c4023801e0e8c023818504ee0e8c299895301be008c5344277874618e44ac88c1138e264c4f582eb12ee0d541e78631143e177c0208deb0cc61f7c3f28ab9154236ac20a41858e060db408d88bb028a009c082417580e605d429985250f9105d6335871b00fa05d20b7c6210101055e34c8b36811f0db474040738746055c02c877300e6130c04782df0d86011428682510a4d023e039858302ae130c22b87731272016416f86350d860114286808f012605bc0c2825186ee27420c2c0810a7a18843c389f10dde138c433416f86a20d7c030808080e718d459380730a6622c20abc67900e60b3c49b40738afe1bbc24a40598ee6016403981570cf205bc0c285a50b46337c296808109420b220c2c16f00e61dcc16284b5030905be3a1815780e6016438c839302ae132c13b86230b6e0944147415780e6055c0ec8719072601643b9816f053e160c144428f8a4a0a3a14fc77300e60a7c0ab82c50b520b8c04c86c30eb22e5a0abc0730ee6055c155829f12aa176c0ab82ab0ee601cc14f895502de1c641c980590b0616dc167c6350a662c9a155c7190726016413b85370b6d09de03984cb0c461c643b98277030a1b342d486a6853f0b3c63d40738e321dcc039839305e6160c2618c1309620b7415585a5038e18d414f852b08bd0bce02c82f306161c640398393116216942928cde85571a7415586c286170164179871900e60e4c16e830b0df60a3c29288b086171c643b9805905e6312c149875b0d3a071c35981a085bb01cc38c877305b90bce03987190ee6168c2ba82dd8baa02b4505827680e719e402c87190ee601cc16e88fb086a15d4144c5b7002e003400a852505121bec43242dd8b4a168c00b800d002a337c216852507be22c2039c67900b201cc2d285a319be0b262958b2680e7) (ReplayFast.packedGroup 6 0x9961f3806e84c30f94037425987e601ba129c3f500dd093e2d5806e84970f74037424787c601ba121c69d00dd08ee34b806e826304c403742338eb201ba112c3ed00dd08663b7806e842f1d4c03742138ece01ba101c24b00dd07de391806e83cb1c8403741e18df601ba0efc6fd00dd074e392806e83770f545d441ad8652099a0cdc7011c9106261b781888333108426f404f809e066207dc35701f5062e36e85e4830b1c2c3a6417d89ce185a093c063024d05be377847281eb0dd407a416d922e04da021c5f70085059637b871482bb0be425f414388ae38fa097c361025d000e29e800282830c64010413f97a6008209bc021135904be1ac896a824f25341aa8534821f09141b3827d19ae1aac724410b8ab61ce207fc6cd0dba2a2a07ec5a300dd03be29e8ae500050236077857901fa0232077c0ef0526077c2c4808d8dde02343a240ef81a607e400780ef00de007c7888247021503be19f80d3072614ec44988ed11d205b41df88e6811b023407740fd825a03ba072c0db01a2209a01dc03b007a300445140a58a620082031c35d09a500860a0802080af018c007402b872a003a010c019143e00ac07e806f138e230402b897706ae029429c870703ee21b421b80210ece289202bc057003102fe1ae81f680432acc42186610a3e2edc4c88d2b021e008411940a5803200ac50f80fd00de01643b68a25086e01c61ae886280af04dc71088f68057287c07f88f7138e23040af8019026e25dc015837512b20efc4c98063138e23041df89931a1e21b455980e480570ff400c80fd00de049c09b89771a1e21d4403886b15760d5c2ef802b016618d44f580bf001e04bc39283070a56286c37d805701160cac1f7869d1b0211e202bc0fd00de1c94059807f0df601c43468613045a097c02b86b1013218a471b4071840603f403780a500ae01c2097c0fd00de0ff44c9829901f61db205fc9c7118200e40318959077e264a052c0b3001625dc07e806f001e02940828085025e1db2052c0fd00de1bec4bb807f00e603ec4c9872500e202943b283bb194902960a585ab014a09d40f440718df602642d684788057006403f889900a202fc12f86351ae207bc0c689eb0116024c15b82b50a56286c2228e3304ea07a4038802b03c2052a09bcf17005d049e00c80fd00de049c4bb836f005e0c1408981bb0e75049e07e806f06ae1c1c43a8807024e256421b80390eda003c097c0fb1e45049e1ab89c711821c1c1df886d13262acc03180e5801e03940698a248207041c06689e481ff006406b843701fa01bc29d876c81fb05044a040eb8a76007a073c0590031038e3b6806e81af0ff418680c90595033e385810d0d05032629e86350005031e2d2806e81870174110885901ce389a055c6e317e501d650f80751486020e298805880eb287c18c802500aa14c43bc853711fa14cc25089f080d3149450f40679782050a021cad90cea2932011c265001d00762ad8c54803715ec007401386aa1032001ca73008627dc00989a7003a01bc001855b02561e1c00d870313b20d64639401b8026269c00e806f0c42000c02189f70256006c37b852706be31d200dc01b0026269c00e806f0a7618840018581001e008c2b98b270ab6010c4fb812b0f0e138c0338c55018e22143eb84430a4e0dc47248295042a04fa033c9f1008627dc00989a7003a01bc29d862100061604007855b02561e1c02387a9142216642d385c50b86019c293836513ea13dc1718b35083a21ec1dd825280cf0d7c06a864f0e0d006e00989a70a7618840018581008604ac3c384e30daa006c02387a90a3628442d385c50b86032417c8301066a10740db822480371b8c36a82e70dce010c4fb8013134e0074037853b0c42000c2ad812b0f0e138c62a887b110a1f5c0be8527111e0bec4ec898d06b21d22009c53b0c42000c0118573164e004c067806e8027010c4fb80030ab60d8463940038c4204ac3c380230036010c4fb800300de04ac00989d906b21e1c310853b05d2019c37981271919019e4de88b7067627c2001c12b002627641ac80230f0e1884271853b003a1bec2d282f71622269c02384f3156e2c9c39082d700060eec0978526802704ac3c380230c42004c00dc5270dee29cc45e4013803604ac3c3862109c614ec1af801313e21bcc1e684ff024e1ca444d898c80270d7c186804313ee006c00580130256008c31085f708a6140406681030e0e21d443687d715662b0c6b180aa803704ac02189f7004618844de88b700ce1bdc379852713e20d7c034850108a6006c0418b27019e01bc38380c310da003c55980d51a5201d2067c12b0f0e14ec12789f48187188403380690a021bcc218812b0dee149c1af89f1008627dc4de88b7035a04dc055c0631319020e310806700d21404379802308a6006c09586f70a4e0d7c4f886cf0f0e1c0c02189f709c614ec29f85a10ab21ea40a680470106003c0ae898d05d627d4071806f0d06340c55c83a504b2269a041c35f008627dc4de88b701aa020a034c12b0c421e1c38180690f52011c58640838e0e01d643a886d13521f5c5598de1040e033c6b4856d104d01a6066812b0c421bdc293835f0de627c436786d50f0e010c4fb802309c614ec2cc85a50b4201bc593870b0e0e21ac43a886d151a1f5c559874f1586358c1dd898d00c6)) (q (ReplayFast.packedGroup 6 0xa6c057838c8163002c0d086c30a9a0a64119407980b2010e0ad89f6806707643bc82df06ee107402c863513ee17dc0d383db034606840a284c3030600cc0c380dd04da153c51286531af9002e31a8059095208440858cb10c96191c3248043148608ac0be800b0cb227dc06f824101621de403c82df0a7a240c116c377031727440c3861f099602ba058c05913ee26e4058822d008a1c1c436884310d62aec2ef8dfc816301644fb870710da210c02280470bbe2e442fe8201086214ac6558a3112ca1bdc2718505016203e4076818b03fd08460be800b0cb2156c02c8573027e08443bc802d13710846085821102fa15cc09f854d00b228944dc823703b20b8211bc211058a15cc2a7854d02fa002c11b870b0a6614944f68653023625c459c895300f204fc4d342378ae6016406f42118ae618d400b895c82fb18d40be41bd891e031c0f0851482fb05f40de84a9042227ac071852513da1ab40d2421183ee079459341bd82fa038c001852b0a6623dc50d813703b2031c0d086af0996063414440df81be27da0d2c0c703c201ba062c12f018905f602c810b13ee0114023812f02b714ac518412f818e07843d4410b80161964080ca750215037e2998a2481630be4612407980f213dc1b984a900b20a7c0588c4701ba19a400a40b180b218c41374079801619642ad802d00b2017e0018902805b1c2c5358706802f188461840158ae603e437b800d002e0054216842880171ab431a802d00be0164254800b05660ff403c8311062e0c2c4a98533086d01e602c87790565017e005802d00f21de4071863500bd01e602c84a90016069403c405f8952017c09b815b18a101e603c800b005a12a435d82930a9a068203cc079001600b41a884a900b217140e781d9038e1af431a86310422019402f80df188e0a242a882b500de097c36e86cd1a7501e6005802d095204bc02c81a4801700b42548059092604041fb812f053e311c0168101025e0b7c3bc83f70c6a002c325864702f60d44254824102fa01e424882fd042a07fc11b86bb04aa07c44aa80b10342069c04c41018cd212a4005863508a605ec249835100b21ae435e86bb020206f40e7826d188d06f62548351092619a431a817b0d721af435d810101ba002c22981a1037a09b607c86f70e02394468841bd826e037c06381bc82472fbc4dc40dd80b2076406e4101805a0d442ad80590202048c4e8418d84ca098404c4123877607641a881a1015e16640d3809904c20c6418840dd853e311c07c80dc8203016401b80f780c63062005c6350926011401684a900b2011c00580f704da04ba07bc12f00a200241a885c5039e311c07b88ef0a16368476e81268017011402386bd0d720024016800b039217140ec81230a2e1e1a005c00b005a0d4420e8321031a00c4005802d031a19a424983510952016408043218cd2124c01683510952016415a803102030fdc14f8221188e097c37b81010e0238b2018c05104be00c40a5412f825e2fac475426d80a20d4407a814b01ee09b218bc57310c20d54626431193060d544b2430b86aa373a02fc57300be2182159c26d00c60aca149cc7d00bf0d5c625402d8c62017c185802d09520c4408785510ae61ab409b829302821f32188c41b0c921914323852705f20a4c18b813714321bdc1428c248527038c188422391fa0d844d9405f861600b431a878700060a8c063402d805a0c2c1a8855b00b20b7c111805f077618d41498599063b000c481831996a63152149c351061600b402f840f0909017e16f8779008a10740f881db0392171411e87bb0c6a097c023805f001204946d081c084471de4149402d86a200b43bc82df04460a4e123841d03e217141218288844703842548059044618c41084223805a03843bc8201061601643348045038a0d7c1118537086d088e02c830b040203843348045038a0d7c32c855b0526315444088451722257c37b8222852713bc02c896515be088e14283250c6a39420e2c903108e23f2016c201061612a402c82230ae6043c334804502f600b40e28361003d07164dc88471365043e1498c4a805b077c071830b06a219a4324864502f60a3c037825904a617042e280c701321a5431a8b2f005a071417c810e84470c2c2548059026e09b4032822304221924322831701c6077c03780c70ec50c5e0ad87cc862b07dc0f28e1c8623077c037426d80c609b2185c045005e18d4184c52b00690c1e0ef824705290696318821109ed06760d2819c86070e4445382aa85ef016416542f3936e01644dc42eb965a0ca41f541178472017412d825f022e357c316834485bb0784063884a85af03cc120850285ab03cc5b3401b80362c52168c0f304821402167c27700dd0b362ea80ad03860262164c17b051906fe121828e82d705ac0df41dd82d6164a0dbc16b03b9061e0b581b6820b05ac082407982d601e203bc16b00ed059e0b58166801f061c00740398072003a0fcc1f9001d070e0e1800e83a3074400742c58aee003a036c06d001d05fe0bf800e8307060c00741cd839a003a160c58d001d0aee1c7800e856f0ebc00742ab8752003a14fc3a1001d03c6078800e85371d1c1fd42998e8e16ca037c75b00dd0a563af806e851f1d7403742898ec201ba13ec5a900dd09e63b8806e84ef1a84037427587de01ba133c3f100dd) (q (ReplayFast.packedGroup 6 0x15c0908998804304ac0108057133204cc4be803312be035c14b88fc826701a40908a428257053c4d9410b800623f2034ca41021601a2089c10b148103be38e8d9c818714ec06140758066257c03a8a408187001c47e406980b22902019ca41006626cc07788fd021607641b98007018628ac03486f701f20cbc3808670818700cc4d980ef11fa042c31a89f109563552058c0b10bb501864d980498ef22902019c049006623340618021057e0184521856b022626640fa887b110a2ad455c880702761c4429b8357077a0bc42928b79097a0f04196815102e5044e06183fd004a0afc01081d30a62149451581e1018e290465e81a5052a0ae413381c711e60262030c061072e2662030c033022625f41ab83bd1d9e0182089c0c30042044614b82be8187030c37b80ef0ac623f2061c55b018615fc521811118e604aa088c11306ae0442095c0c30afa0c5408985731c3a15fc02480cb148232f411d812b0dba1642095c06f04fa0b1a089c0c30ae615f470e857f1486156c37b803311fa044c095831500be14b451584e30dd6193465e81a482570ff411180c30afe31d4521411387fa088c47e811318aa14b44428a2b100e1c0c6e68be2822723f40f087508187030c07ac53b11f9030e07a80c3022309144be40c386ea03e437b803306ae14a46a58a2b13320bec193819b042a030a07ac0f906ea1c0437b8033148600241cb899901ea25f41ab82f1077a03ec3ff8ab50ff20cb40838ae081eb15e42c48e1d06ea03e41cb848b0e021bdc17c820903be1bac09987410c9a044c57c828f033e059a019c0f5057e1bdc47e81110a7614b4120803281eb03d4088837502561bdc380832705ae08542948a2b0186093209dc29712f904ce110821510b104ae0108375022214c40e78c690c81048e29589f0822f09641a340f5822e008402f88fd05fa0bfc42c8531039e03d208bc11100be23f417e82ff10b203d40bf8262809300e403281230dee045c39683fd06f6266404882f906ce20ec06680f901da23f41118239036204ac12f804902760d2c40d8107077604cc3da8be28277095c0ef412b857a2cca091cf2500410486466821a822f0a0c521411181e2052415f410b8a72241a06ec127083500a61ba805d048a0cbc3198ae10dee03e4014819714860ecc28283790862037458982010275041607180c7025e0a2422c868d0fc204c206ec2ff186d032e0058684815f031c14a405f8dd204ac1fe8537026e017c17f82fd015e09fa05fc57307a502be1bc800281230244521409f8daa1f8a048c9d312c225f2043c131051d017e06b8476809f091c13c841c804f14ec481401189b2290c38388750fae21ac00489b913be2364013898305d232345688313002200165468ab9079e0012013c467001226e4003805e801305040048063004e23644ef8a4312ca035c4818087133e1c1c4e78983005e142c057809f012214ac1b788d909de27dc2aa805d0402082c69f81cb043e0d3443c8d4f009e0262057c96501ae240c46c89df139e260c277806306de00bc3838087133e3a7c0d481110a5627dc2aa8c690402082c08b834c813f0eec1e4898306021ff2043c96501ae277c46c8063010e1c1a03cc53913e1009e00483fd05ee03ac0a08009004e027c0578e970a1600bc0a080af12920f2403c81ae815f06bc0da80630a52163c01788a309de02fc069409f9d1a00244af850b13a6233401789cf12f9009e004814100d6009c37780630a52027c0798b67132a23144e5895b0143079c383409f9d3201e60318eda804f3a640318edb058100260a083fd0dee0024013835106ae0d8415180f90e0201e402e82451a02140c0a38cb70afe3b7408a852912f101e60a083fd06c20a8c03c857f048a14e464a407986a205041fe8361054603e41a1402780120adc0138229001201e407380610ffe05041fe80030a7214a4151898d13da0914271874912e101e61cb800880c33294073403396ce28aa013c22900120f0c1cb898d0a72039a004c14100521c1c43a88071db227dc0138ba30e0e21d44038db7166610141e1899f0a7229340048903036200aa013ced913ee290c01983c3004e100c090892e80673b64383886d108621ac5468ab9156a290c46c81411d3e027c019837501f209144c181bb031e154c2f087c7160601844cf82fb0335018636584830cce07ac1178643050209aa019c1411db23a7c4fb870710ea201c37b8903195e06c4120814916ce056a014c0611a49009e1dd83c902ba260a004c0590012009c521400980b204fc03080f90256032c2fb802909ce35bc0048505086200ca030c3fd048a048a019c201162607ea014c13f01f204ac06583fd1dba1ba417c82fb05fa14140918e9910f200a40ba814a801300247854027827e03e405040238c62008c02c81d90ef20ddc16f841d0776001c4c1863513ee1fac0138533144a12ac2718965062222fc08386530b82169c03040278c6a01e2011c63500f2016452181d90ef20ddc16f841d0c6a008c0d381a3006608c40138653028613dc27184eb0209008e02c8a43000e260c0ec877906ee0b7c20e800b0c6a01842e084cb0132063430f82b50562267c01882f10e2e01142ef80470f4e145c6d084d5022a145443c86d91b7a07fc0118215030e02ca030c06105c607643bc800b03421b0c06382b90132) (ReplayFast.packedGroup 6 0x4bc771825b00b61f44054846f0342085c4524025912623b41ae80b506ba23b44f7884f15e100560078903009213bc03a8329002a010c01b801901c600940498a18804b006437b824102922d9c50c401580ea003c4818893002a086c744401580ea0d5c0078903112623b401080b5001e224c4818075043627ba007c075004200540318033099a003c00c886313060204017400f80ea005401984cd0092018c0078983005e00640508050801f01240108019001e18d404b850b004a112c45180b4812f0a9c02285df0e0e21ac55d803f01fd005602486f706ea03e438087f90a06052c00a81c70b9e17140f28277051201bc31682b51b7a097c06580e0806701d41ab8329009213bc0108033006e33ac17480190fbe2ad455d804300c228c4040c52b1e3d018616e8a970209010e1ab8329004233ac3ef8ab5007629fc44088030fca2a84105866118ee35a439c8733157a180c38784970f16025c3a581b3022100ce02480330032038c31a8043025e02ac0238130806702ec03a804900c2227c00c821b0c6a252c4a98033008e04bc21e406180ea012401080d1003218d405680c7025e02042d8804700c2123a056c0ad06ae0ca4383886b156a00ec07fc0b50a5626f2056c3571396231405640d181a201260738117026e012429984d88093136c285802f018e01d4299801901c603fc02486350215045e09b8113803218d400b411183561782085c971116e086c4c640ff83ae23ca07ac03500890396121801881bb077c072407580ea23ac29e8b2c80eb0bac58f89a70a5600844b580c300ea26bc0f080c7050e03fc06e80c31cc603d206ec9af05ba041c4a680dd05d22b443ef8ab5157622fc1dd8105003103fe010807506a221bc17489968093031c0f081d3034a012414a407580ea0bca07ac6f701f235bc12280ff0e020c9c3fc85030dc623bc0a58015018e01cc2e782ce80eb03d403a80650186042c37b837501f209146888d6f064e1c0413187f9002a17b447789b70b9e020207ac03900eb030c03a80f5021723ac4db80e3012636b207ac94d01ea0bac07b40f5804222ac4d1894d016a01d2072c23d022d01d606180e511d626dc03a800281cb030c068c00f0031031627885fc818730bc09b40bb81c6006205ac707009621b44d48ab3040e083c6948d69104e03941778bca815b343c646804b176221b40688ab3192234a46b485b88143038c02c823b048614ac0e389f7017e2802028c0e300b202ac518852b13ee131402880a0809715b432f83848067074c101804b04e200cc626857d08f500562be80148157020406381e1034a1b840fb8519045606f408c834881430a340be822b01fa1742049c0c705ba138c2d88081021e07dc2b9819d0baa02b40db408183ca08ec0d240518126014203cc081120501d612080e3140213140e181d10ba2026407e824305920a340b88c4a80d3210c559851e801f0b440798241039e038c50084b10baa3aac229827d01fa015c0b4800e80c307dc025405388a20a3a024c2b904ce0262010c113004100ce0e98275037d0086572802100f227c403a802195ca042c034897d006600840308053009229043bc82df04590126572810b12fa0184029804912fa00cc4af80691486018446689d306aa014c010838d133202d42ad870b1dae287c1fe8af306ee07cc20e85db0baa290426584c30b32069c04c82db056a224401887d708a637bc54d4091848e09e41b5800703be07244aa823d164a0d1c0558305060e031c09240799366001c08540758066257c06b827311f9018657289f1148201140238533018a287a028c27d0175009608d82dc804300840128051018626ca028c025004200cc03a895e804b0084012813d000e23f429b8051143d009603080210066257c4d9802501ae23f40e780f302450186010806101860184010803312be26cc03ac0d700d623f2030c02103be00cc4af80751366018406b824111fa073c079826303120964090407583be09e409e824706d6107416f860904fa0a5414480678dc60794156847080c3287c088802180ce03d4030897d0042019c02981cd06ee03cc634807880cf00cc4af806711fa035c4d9813d00c201461208a410ef20142033c97d0066257c1aa81cf004225f40348a4300a60ddc15d899900c203cc12084b718d214040838eab09320534007406180ea0082029c03312be274c46689cf136500864be803312be0d5401088fd0a7600cc4af88fd01ae26cc13c813d057e090452080519402000a010c113004203cc0e7824105a2290465e8a01096217547558453018e003c02880668043287c019895f00d2290c01089d3119a014a010c12b0066018c019895f0256035c47e8021014a03cc02b89990122018405081331456098c74041338a520082050c057133200cc4af812b01ae23f41b7809180d20242030c0691486015c4cc855b18710086019895f13a62334030806300ae26640508020824700bc1b78c690245008665e802082430dbc585851280c30184010c03312be274c466812b01ae018c47e81cf0042090407982d10baa176c601849f00ae2664099812112fa028407e8e1d03be0a3c11d8a40826700cc4af812b01ae23f40e78021048203cc02b89990baa176c03189d3119a04844be80a1034e073c07e8259013201b40548ab1001d04860348a430256)))) (q (q (ReplayFast.packedGroup 6 0x14a01ac08509aa1bdc07c8d14804b03cc634400d801e003400dc2290b75005e38385310aa9003600c800d04522734007400d8452003c0108017001a00940da801b0057011429c803513ee325433080808037011429c80350a9601ac64a8180802f009400780210032005c01b802b1206035c4b240178042009400b852701ae01ec0c88048802f0064109848b001e018c010800d004a06d400b801b1d42013200dc019001e003401281b50c6a04d200bc07b00e90036007800d1b6a005c15b800f001a008400b80250032029416086ef0916084c3a286590cf219ac087852701ae37fc10181310a5201bc12788f8801b003c0068017003600a637782c105aa3a9200dc00d136e04dc006800f0a5e30b2006c019002e003c05286ef058203cc24582130e8a19e4335805b0036114c58a800c803703cc00d827a802f00940078021003201cc01480670cc200ac02e801708ce04e427786f7029201142ef805f00d30d443808d1480bf198447f870714f60e14106886d0e1e1c342b2819900d1005e00b81490a7223c44b8805f06ce066a00bc017026d017633083570a6204dc37b814914b604045b3402b8cc200ac6ff85268093239c06b8948805708d4031802b01ae06e417689528057218c4724029801e01cc00c8025004200dc01580491da600a4022404980e2003a015c021001e0094039803706ea03c429881370dee1c04024802b001e006429c806a80570084007802500e600dc07883750a6204dc37b832900560174197817f10b900ae1948021001e00940398037005614e4085406b81ea25c201bc0a500c600dc036806b006e01ee1058bb080db01d4330820b05d201b46894073801e36d4007807306ea03c429881370dee1c0429c8049134d01ce00789b9004200944a681d5009f14a429a4037814e00da024c32f02fe140a012c00f0042013c2458025050607e403180a50e0e034c43a80ab100e03ec29d852900e6012202dc6ef110e230c2c28506804b013c0078db5003204b45f4848b00b625ac29a81df0a16149409b86ef0049016e5f48019025a2c2424583290a6204dc37780d301de1d142c48a15047618d436184cf01122a3c147828903c216ba027c05b001e013c033406b80d6260a033c0190c6a3b4a027c04f001e019c01040758a5201ce017815280db07f43014067814a0064033853900e5019e00c85390516006429c806d0cbe196c033807500f6133403286f701f218d406c897080f706d46fa88070816329414e879b0ace343c6a5841f10da21cc559883d1a560ffc051809d0b7e05e40bb8529016e056461f859e80eb06d46fa88070816329414e80190e0e21b45598d2b00ea1cf405a87dd00f60b0a033c06d09de00e4033870710d621d443687d710862acc043872f00ea000655d82af0f5a00042fc863b116e00fc11a400186260aa418d82ef0001021e383886d15662cc402b8d3c80eb18d44de406d851613bc03a806d0103159c1c2407591121c1c1c28a7b041e21b42b2855d0d8a1c340cc8d3080e70a2c31a80f5192901c6298813680db00e4033c94f099a258402b894a809f003c010804f00b714ec007404f91d614c409b804f00ca0dd437b80f9064e35bc380805185fa064c434404f937225340278549134622ac05a404f929a015c2a4870710da2acc43a87d710d626e44d188ab023a261a026c203010d012604688e4804b1d1450a823b051e01bc1298290801f039c0078279004a091c1b58091009e0b7c304827d0512019c1834025801e013413c8049004a0144481852d1462031c144809300e9014613c8080804b003c0268279031a014403681e1018e016c14389bf004a037a036c18d03b628c4296807100f10146010800f009a01240288279031a09841dd89830622259402a80c700c2016e02d890280c301cc081809480ab260c51881ad014201e2028c279031a076c130824b0776260c14f81430622259402a8071018e02a2024c04d13060084007835106e20ddc4b2890305d2014402480d515361f7c55a8abb0a6e14b45128a3100c20062024c279027a14b40248a3103ca07840574051809a003c1bb890306e225941a8802104f20eec125818d0826015402881ad146214f4063877b13ed01564cf89031bd614f43ef89f7156a131c08480c703410146007841108260634036801909960972026c097001e09e400c82df00a207c44e8804c80a3006404b800f06ee09e40288955009b090c31a804d05110146007837706e2011413c83fd0a4e014402a8635008e1e1c001812f11ed02ae453894a812f025c007818d03b609e44798018815301cc0c182cc8143076c0384097801e031c0c681db04ca182413c8019099602c203ac27900e9024e07289548103076403ac41d05be0062038c3770181012629b80491449016e3bd800280a3176c2ea84c5009b031c3c34049809202fc2ea4049818e03f4518852b13ee32c42be8332806715f4258402583b2231c044804d095604a2007c0e7001d005629e89f6801f003c1148002801f012403a8021001e240c00a88e703be0094330803311ca1bdc1b382f9050a01440b581d3044a1bac40d85dd01da3452028c6f70482052428140438a5623e2019c02100ea01240078903002a239c038802583be009447286f700ca0d9c17c828504120374076823910362cac66b8d95018e) (ReplayFast.packedGroup 6 0x6c6f680188037003c23640178026003c00d8007002e0d5440b401b88ae259200bc4571305005629b82a28027003400181410185002e031894c8007006431a80170006003c00c807f0026005400d86f701f201941ba826d00521c042818eab04be002c0f481ef0089006e00d8045001a018c01085df0e0e21ac55d803f003a008c28889cb139d007604d895a80370034031870b0036007401183c904921a0a011c00d001e00844b688a3016a0cec02b8b88803b003403184cd129e0cc4383401b801a018c010800f0bbe011c383886b10da2aec5468ab3007e007400d8599183e0f2474c896d129202d402b401b89c61ea432986cd0975005600c8045002a269c02383d1002a005c4b580030026142c00d86f706ea299c0b2826d005236842e285ec803722ac4d1800d0042253409382e90675005e00c8635000600640228309005d000e00c8635002a003400182a2802b006400980150c6a01143bc8377001e0e3400380231712003403f81d9083a0eec010814f09ee02ac38584ef0bbe006c646835501b6012c6fd8df7019e1a0c32d803d045e1e9400b401b8042177c3bc8377001e0e340038023171201fc0ec841d029e13dc0558971003614ac153401b801a0eec3bc80330e1613bc007850b05ca005c63e887b02f6006a011c04500421de4007814f09ee0ddc1c680ab000e2524178800d00fe076420e83bb00661c2c27785df0136256c1728c4d02f6005c43d801b98aa156c2ea88bd034e1b4436781570535005e55c8a8d021a06541c0874f02a205543cb4015803218d4007801509ee000c472401580260064186800311e200541fb8043001e1de400a8351008a011c006807f00b2138c3818a930a2a047c2cc80170776103c31b831d0996119200bc70309c61de40f8841d1036022c2e28877013e070200ac89311da003c01080b5029d004e00c8059001e003400482f305b21de400a81d906ee008c0a780330baa10742ed82f5034e132c04c82b5056200c403b84530a0203a443c80b30d7607a2007c019019200941fe800f07160a7c00988e90c6a23c4022800d0042006c59a88811e3623b4449884510f62a3455d8ab90cc21cb4007830d0bbe07142ca85fd040a10cc2348017054a0d8c3e187f280270094009800f06e21de416f829f07160c340ec800704a20eec31a802b004e10da015c00d0042006c59a887b151a307c0c28881108a2ae43858661002614cc4c6897105e2120c1c08195054209a40aa80bd0d22177c062881c804f1bdc0154025801a0a8c022801b001e18d4013813701f20092013c07d0019006e00c86350006004c006800905e6003c03c81d906e6006c56f8027005703e40a5802981f21c043fc401b801a004c00482f300f2016401182f51e4d004e00c800f002614c400d853b005214e40b0804506e200840068c091102211429c86610bbe2e442fe8201086234441454029801a14ec15180210a721cb431a802b134d009e04287751449006e29d800f0a622b7c0068009002605b44eb801b0746240c01380f9046a1c0429480411461009e006800913ae240c07c87010a5228c40b285050ff2128c0a381dd022a153476e8635008e368200dc00d0012006a00bc2f1079e120c00b86668027003c14f85310026003c09b80450292009601085df0dee003433080691e35004e007829f001a002400782b71371003e0078013004a258c2938021001a01644b28b3511022a14383835100c625343bc805905be062a012c00f00420034105802500521cb41e58b35110a1f5c2468027009a0fdc3e78186809b082c5c9836901561f3c47340278836009a014c0250026005400c4025809a0092013c86300410096009800d00120bcc012801900b2001c18840258026003400482f3001e006400382df06ee01644c1818713a20eec30f83d900c20152009c01300bd005e3218414802701342a4800d0042082c0098029004e1c1c43a87d717260c0a009c0130042082c38388750fae2b4417382e90e0e21d43eb831b019a14a429c8153011e231400b4013801a0024010820b115614e400b400f8026258c012805b0a4e018c4a6800700c625343bc813d001e13d202dc05b004219846fd800c804b004c293801300b6019c0e683770049019e006870b004219844a6806314f5016e009800d0012253415589648027004c026c019001a089c010401380260064026801580b201e431a8014809b004c00680490556240c1af801080930034014c53b0545004e00c8013000e0b4c0148355132e0082014c2ab1305004e0068009137201640418029026d003e1208a0106a20fdc07980330a021fbc0a5400d8026003c27b800c801f01340248021001e0034009805b00bf006402ec53913f9016e1c680ab0a92235a029c893016901360068013029d01260248067001d012600984570019010672887f90462052c304823f0dfd0096298853912b200944a94037800e25da009c01302bd00d629d81ec8027003c0f18019001a008401b80130452177c0078219053e0e2c29c89f700d62634330856705e21c4429880350f3900de00983a30019004e114800f0042004c00c8dd10a7227dc2f5806a802700340108229001e006429c848b0ed6011c4a9806b000e0e44105801305d20c7c02085310a521f7c32c89eb13da2ad4077816f03c22a4c59381070476)) (q (ReplayFast.packedGroup 4 0x1d2005c00d003a00044d1800f003e035c01c894e8003003c0fc801d001a009400080230936002a009c0490005000600e80250046002c010800306ba004c06b800d0e161c1c435887510da1f5c4218ab30a720002005c00b0046007418682cb001a0ca4616801b07d60a8a011c01d00160ca40098137001e008c013800d01d6000a014c5290005008e05c84cc8017003c0fc80230042057c2ef801d004a000c0068013026e002c18680f700361c1c01680290545002e011802102be177c006801d004a000c0098137001e009c00d82a3007213340058d0f005a00a60b18d0d10d9008e00e8025001a00a418680f70e0e21ac43a886d156a1f5c4218ab30076008c62a40298032000c007803900b9009e00e800f00722532012c00d001226e2003c003000e14ec4764023800615942ae800d0e16004c010865b0a720c3c2dc401b8a76000a00acecb0005004e298800380060054009801d026d005600680250036000c0a08023129a004c0078b09043a073c00a4025801a000c0a082f30047004c00ec00f029d006e0098017801e00e2009c0170026000c00d801d12b20d7c1aa803711ed006e00b8003003628944e388c10042007405a8958803b005c0018013010a1de4511401b8006005c02c8a22802f000c0898013001e13dc00981d9002e) (q (ReplayFast.packedGroup 3 0x14ec1518029005e00040a9800280030034004800100060d5c7584005802a002c001800506520044027400580260c3400888ab12d603dc00b89b9003600144c3401b801e034a00bc8ab000202d401040118026005c009800f08ae0042002c00d0e0e21d43eb886b05d2003c5c9800519190046001800d00021c1c4368ab318120042009c00b0006004c29489af09c6253437b80f90006003c1ba80651ade01441934013801e13dc00c805d0005002e0058013002f15240014013800600d400080210036014c481400b8026000c007853b09ee2392000c003001a00740008425084e268c004800b002e253c03180cf05d2) (ReplayFast.packedGroup 1 0x3218c400080051346001c000800513460034007896d09ee253c17483550e0e21ac4c4839119150006001800d07fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h60 h64 h84 h94 h116
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z4117,Z864,Z864⟩,Z1612,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1077,(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨Z486,(R Z3956 u56 56),Z486,Z486⟩,(R u121 Z1274 121),(R Z2165 u108 108),(R u121 Z3040 121)⟩,⟨⟨Z696,(R Z4046 u56 56),Z696,Z696⟩,(R Z1470 u30 30),Z2368,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z4135,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u37 (R u1 Z1666 1) 37),Z2646⟩,⟨⟨(R u7 Z343 7),Z3904,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1145 7),(R u101 Z1933 101),Z2847⟩,⟨⟨Z538,Z3974,Z538,Z538⟩,(R u94 Z1326 94),(R u44 Z2224 44),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z746 71),Z4064,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1538 94),Z2409,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R Z4154 u56 56),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1734,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z415 65),Z3921,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1196,Z2048,(R u116 Z2903 116)⟩,⟨⟨Z593,Z4012,Z593,Z593⟩,Z1384,(R u37 Z2278 37),(R u94 Z3200 94)⟩,⟨⟨Z785,Z4082,Z785,Z785⟩,Z1556,Z2463,Z3488⟩⟩,⟨⟨⟨Z261,Z3833,Z261,Z261⟩,Z1023,Z1813,Z2771⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,(R u84 Z1227 84),Z2086,(R u121 Z2940 121)⟩,⟨⟨Z641,Z4029,Z641,Z641⟩,(R u60 Z1413 60),Z2339,Z3261⟩,⟨⟨Z808,Z4100,Z808,Z808⟩,Z1585,(R u57 Z2493 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,Z4121,Z881,Z881⟩,(R (R Z1630 u30 30) u64 64),(R u116 Z2579 116)⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1089,(R u101 Z1892 101),Z2804⟩,⟨⟨Z503,Z3962,Z503,Z503⟩,(R u121 Z1280 121),(R Z2169 u108 108),Z3105⟩,⟨⟨Z705,Z4051,Z705,Z705⟩,Z1499,Z2372,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,Z4140,Z910,Z910⟩,(R u101 (R u65 Z1692 65) 101),(R u116 Z2679 116)⟩,⟨⟨(R u71 Z367 71),Z3908,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1158 71),(R u101 Z1939 101),Z2856⟩,⟨⟨Z545,Z3979,Z545,Z545⟩,Z1341,(R u60 (R u44 Z2229 44) 60),(R u121 Z3150 121)⟩,⟨⟨Z758,Z4068,Z758,Z758⟩,(R u94 Z1542 94),Z2418,Z3390⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨Z969,Z4160,Z969,Z969⟩,Z1753,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z427 65),Z3925,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1212,Z2056,(R u57 Z2927 57)⟩,⟨⟨(R Z597 u108 108),Z4017,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1390,(R u37 Z2291 37),Z3225⟩,⟨⟨Z794,Z4086,Z794,Z794⟩,Z1560,Z2470,Z3505⟩⟩,⟨⟨⟨Z284,Z3854,Z284,Z284⟩,Z1032,(R u44 Z1820 44),Z2780⟩,⟨⟨Z470,Z3944,Z470,Z470⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨(R Z651 u69 69),Z4034,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1423,Z2346,Z3293⟩,⟨⟨(R u1 Z821 1),Z4104,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1590,(R u121 Z2516 121),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R Z4125 u56 56),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1637,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z328 71),Z3886,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1119 94),(R u101 Z1899 101),(R Z2829 u56 56)⟩,⟨⟨Z520,Z3966,Z520,Z520⟩,Z1302,Z2183,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z714 7),Z4055,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1530 94),Z2378,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,Z4145,Z935,Z935⟩,Z1712,(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z386,Z3912,Z386,Z386⟩,(R u71 Z1169 71),(R u37 (R u7 Z1962 7) 37),(R u116 Z2890 116)⟩,⟨⟨(R u44 Z559 44),Z4002,(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1366 u59 59),(R u60 (R u44 Z2235 44) 60),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z770,Z4072,Z770,Z770⟩,(R u94 Z1546 94),Z2432,Z3425⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3816,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4167,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1760,(R u101 Z2742 101)⟩,⟨⟨Z446,Z3929,Z446,Z446⟩,(R u84 Z1219 84),Z2060,(R u121 Z2932 121)⟩,⟨⟨Z605,Z4021,Z605,Z605⟩,Z1394,(R u101 Z2310 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z799,Z4090,Z799,Z799⟩,Z1568,(R Z2482 u108 108),Z3525⟩⟩,⟨⟨⟨Z290,Z3861,Z290,Z290⟩,Z1058,(R u116 Z1854 116),Z2788⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,(R u57 Z1248 57),(R u44 Z2119 44),(R u121 Z2979 121)⟩,⟨⟨Z659,Z4038,Z659,Z659⟩,(R u84 Z1431 84),Z2354,Z3300⟩,⟨⟨(R u65 Z843 65),Z4108,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1595,(R u121 Z2529 121),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z4131,Z895,Z895⟩,(R u94 Z1644 94),(R u116 Z2627 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3898,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1132 7),(R u37 Z1911 37),Z2836⟩,⟨⟨Z526,Z3970,Z526,Z526⟩,(R (R Z1313 u30 30) u58 58),(R Z2219 u108 108),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z739 71),Z4059,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1534 94),Z2382,Z3335⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u84 Z945 84),(R Z4149 u56 56),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1729,Z2700⟩,⟨⟨(R u1 Z395 1),Z3916,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1175 71),(R u101 (R u71 Z1988 71) 101),(R u116 Z2896 116)⟩,⟨⟨Z577,Z4007,Z577,Z577⟩,Z1374,(R u60 (R u44 Z2240 44) 60),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z777,Z4077,Z777,Z777⟩,(R u94 Z1551 94),(R u44 Z2440 44),Z3449⟩⟩,⟨⟨⟨Z185,Z3823,Z185,Z185⟩,(R u116 (R u84 Z1012 84) 116),Z1765,Z2753⟩,⟨⟨Z456,Z3935,Z456,Z456⟩,Z1223,(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨(R Z625 u5 5),Z4025,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u60 Z1404 60),Z2325,Z3257⟩,⟨⟨Z803,Z4094,Z803,Z803⟩,Z1581,(R Z2486 u108 108),Z3547⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3868,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1072 u69 69),(R u37 Z1873 37),Z2793⟩,⟨⟨Z482,Z3952,Z482,Z482⟩,(R u121 Z1265 121),Z2148,(R u121 Z3036 121)⟩,⟨⟨(R Z678 u30 30),Z4042,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1443 u124 124),Z2361,Z3310⟩,⟨⟨(R u65 Z851 65),Z4113,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1603,Z2548,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,Z4118,Z869,Z869⟩,Z1614,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1080,(R u101 Z1889 101),Z2800⟩,⟨⟨Z487,Z3958,Z487,Z487⟩,(R u121 Z1276 121),(R Z2166 u108 108),(R u121 Z3041 121)⟩,⟨⟨(R u94 Z697 94),Z4048,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u94 Z1475 94),Z2369,Z3319⟩⟩,⟨⟨⟨Z61,Z3697,Z61,Z61⟩,⟨(R u84 Z905 84),(R Z4136 u56 56),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u37 (R u1 Z1672 1) 37),(R u116 Z2674 116)⟩,⟨⟨(R u7 Z344 7),Z3905,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),(R u101 Z1936 101),Z2850⟩,⟨⟨Z540,Z3975,Z540,Z540⟩,(R u94 Z1327 94),(R u44 Z2225 44),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z748 71),Z4065,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1539 94),Z2411,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z956,Z4156,Z956,Z956⟩,Z1735,(R u37 Z2716 37)⟩,⟨⟨(R u65 Z418 65),Z3922,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1205 u20 20) u56 56),Z2051,Z2909⟩,⟨⟨(R Z594 u108 108),(R Z4013 u56 56),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1386,(R u37 Z2281 37),(R u94 Z3204 94)⟩,⟨⟨Z788,Z4083,Z788,Z788⟩,Z1557,Z2464,Z3498⟩⟩,⟨⟨⟨Z262,Z3835,Z262,Z262⟩,Z1025,Z1814,Z2772⟩,⟨⟨Z462,Z3941,Z462,Z462⟩,Z1228,(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨(R Z646 u69 69),(R Z4030 u56 56),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1415 u20 20),Z2341,Z3262⟩,⟨⟨Z811,Z4101,Z811,Z811⟩,Z1586,(R u57 Z2497 57),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z4122,Z882,Z882⟩,(R (R Z1632 u30 30) u64 64),Z2592⟩,⟨⟨(R u71 Z321 71),Z3882,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1098 u30 30),(R u101 Z1895 101),Z2805⟩,⟨⟨Z509,Z3963,Z509,Z509⟩,Z1282,Z2170,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z707 7),Z4052,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1527 94),Z2373,Z3324⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z4141,Z915,Z915⟩,(R u101 (R u65 Z1698 65) 101),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨(R u71 Z368 71),Z3909,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R u101 Z1940 101),Z2858⟩,⟨⟨Z546,Z3999,Z546,Z546⟩,(R Z1363 u59 59),(R u60 (R u44 Z2231 44) 60),Z3155⟩,⟨⟨Z761,Z4069,Z761,Z761⟩,(R u94 Z1543 94),Z2420,Z3412⟩⟩,⟨⟨⟨Z178,Z3784,Z178,Z178⟩,⟨(R u84 Z999 84),Z4161,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1755,(R u101 Z2736 101)⟩,⟨⟨Z436,Z3926,Z436,Z436⟩,(R u84 Z1213 84),Z2057,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z598 u108 108),Z4018,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1391,(R u37 Z2294 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z795,Z4087,Z795,Z795⟩,Z1562,Z2475,Z3506⟩⟩,⟨⟨⟨Z285,Z3858,Z285,Z285⟩,(R Z1046 u5 5),Z1845,Z2781⟩,⟨⟨Z473,Z3945,Z473,Z473⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R u121 Z2945 121)⟩,⟨⟨Z652,Z4035,Z652,Z652⟩,(R u84 Z1425 84),Z2348,Z3294⟩,⟨⟨(R u1 Z823 1),Z4105,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1591,(R u121 Z2519 121),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z4128,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1638,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z330 71),Z3895,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1120 94),(R u101 Z1901 101),(R Z2830 u56 56)⟩,⟨⟨Z522,Z3967,Z522,Z522⟩,(R (R Z1310 u30 30) u58 58),Z2214,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z716 7),Z4056,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u94 Z1531 94),Z2379,Z3331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z4146,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1724,(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨Z387,Z3913,Z387,Z387⟩,(R u71 Z1171 71),(R u37 (R u7 Z1971 7) 37),(R u116 Z2891 116)⟩,⟨⟨Z567,Z4004,Z567,Z567⟩,(R Z1367 u59 59),(R u60 (R u44 Z2237 44) 60),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,(R u94 Z1547 94),Z2434,Z3430⟩⟩,⟨⟨⟨Z182,Z3820,Z182,Z182⟩,(R u116 (R u84 Z1005 84) 116),Z1761,(R u101 Z2745 101)⟩,⟨⟨Z450,Z3930,Z450,Z450⟩,(R u84 Z1220 84),Z2061,(R u121 Z2933 121)⟩,⟨⟨Z606,Z4022,Z606,Z606⟩,Z1395,(R u101 Z2313 101),Z3241⟩,⟨⟨Z800,Z4091,Z800,Z800⟩,Z1569,(R Z2483 u108 108),Z3531⟩⟩,⟨⟨⟨Z292,Z3863,Z292,Z292⟩,Z1060,(R u116 Z1856 116),Z2790⟩,⟨⟨Z479,Z3949,Z479,Z479⟩,(R u57 Z1250 57),(R u44 Z2130 44),(R u121 Z2980 121)⟩,⟨⟨Z665,Z4039,Z665,Z665⟩,Z1432,Z2356,Z3304⟩,⟨⟨(R u65 Z845 65),Z4109,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1597,(R u121 Z2532 121),Z3581⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨Z899,Z4132,Z899,Z899⟩,(R u94 Z1646 94),(R u116 Z2630 116)⟩,⟨⟨Z334,Z3901,Z334,Z334⟩,(R u7 Z1135 7),(R u37 Z1913 37),Z2837⟩,⟨⟨Z529,Z3971,Z529,Z529⟩,(R (R Z1314 u30 30) u58 58),(R Z2220 u108 108),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z740 71),Z4060,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u94 Z1535 94),Z2388,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z4151,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1730,(R u37 Z2703 37)⟩,⟨⟨(R u1 Z396 1),Z3918,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1177,(R u101 (R u71 Z1997 71) 101),(R u116 Z2897 116)⟩,⟨⟨Z578,Z4008,Z578,Z578⟩,Z1378,(R u60 (R u44 Z2242 44) 60),Z3187⟩,⟨⟨Z778,Z4078,Z778,Z778⟩,Z1553,(R u44 Z2442 44),Z3458⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3824,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u116 (R u84 Z1015 84) 116),Z1773,Z2758⟩,⟨⟨Z457,Z3936,Z457,Z457⟩,Z1224,(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z626,Z4026,Z626,Z626⟩,Z1406,Z2329,Z3258⟩,⟨⟨Z804,(R Z4095 u56 56),Z804,Z804⟩,Z1582,(R Z2487 u108 108),Z3548⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3873,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1073 u69 69),(R u37 Z1879 37),Z2794⟩,⟨⟨Z483,Z3953,Z483,Z483⟩,(R u121 Z1268 121),Z2150,(R u121 Z3037 121)⟩,⟨⟨(R u94 Z688 94),Z4043,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1447,Z2362,(R Z3312 u124 124)⟩,⟨⟨(R u65 Z853 65),Z4114,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1605,Z2560,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3618,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z871,Z4119,Z871,Z871⟩,(R (R Z1628 u30 30) u64 64),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3879,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1082,(R u101 Z1890 101),Z2801⟩,⟨⟨Z491,Z3959,Z491,Z491⟩,(R u121 Z1277 121),(R Z2167 u108 108),(R Z3050 u124 124)⟩,⟨⟨(R u94 Z698 94),Z4049,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1476 94),Z2370,Z3320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z4138,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u37 (R u1 Z1677 1) 37),(R u116 Z2676 116)⟩,⟨⟨(R u71 Z362 71),Z3906,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),(R u101 Z1937 101),Z2853⟩,⟨⟨Z541,(R Z3976 u56 56),Z541,Z541⟩,(R u94 Z1331 94),(R u60 (R u44 Z2226 44) 60),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z749 71),Z4066,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1540 94),Z2414,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z4157,Z958,Z958⟩,Z1749,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z421 65),Z3923,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1209 84),Z2054,(R u57 Z2923 57)⟩,⟨⟨(R Z595 u108 108),Z4015,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1388,(R u37 Z2284 37),Z3205⟩,⟨⟨Z790,Z4084,Z790,Z790⟩,Z1558,Z2465,Z3500⟩⟩,⟨⟨⟨Z264,Z3837,Z264,Z264⟩,Z1028,Z1817,Z2773⟩,⟨⟨Z467,Z3942,Z467,Z467⟩,Z1232,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨(R Z647 u69 69),Z4032,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1421,Z2343,Z3263⟩,⟨⟨(R u1 Z814 1),Z4102,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1588,(R u57 Z2499 57),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4123,Z883,Z883⟩,(R u94 Z1634 94),Z2594⟩,⟨⟨(R u71 Z322 71),Z3883,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1102 u30 30),(R u101 Z1896 101),Z2806⟩,⟨⟨Z512,Z3964,Z512,Z512⟩,Z1288,(R u44 Z2171 44),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z710 7),Z4053,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1528 94),Z2374,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z4142,Z917,Z917⟩,(R u101 (R u65 Z1703 65) 101),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨(R u71 Z369 71),Z3910,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),Z1957,(R u116 Z2886 116)⟩,⟨⟨(R u44 Z550 44),Z4000,(R u44 Z550 44),(R u44 Z550 44)⟩,(R Z1364 u59 59),(R u60 (R u44 Z2233 44) 60),Z3158⟩,⟨⟨Z764,Z4070,Z764,Z764⟩,(R u94 Z1544 94),Z2427,Z3415⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3787,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4163 u56 56),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1756,(R u101 Z2738 101)⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,(R u84 Z1215 84),Z2058,(R u121 Z2930 121)⟩,⟨⟨Z599,Z4019,Z599,Z599⟩,Z1392,(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z796,Z4088,Z796,Z796⟩,Z1563,Z2476,Z3519⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,Z1050,(R u116 Z1847 116),Z2783⟩,⟨⟨Z476,Z3946,Z476,Z476⟩,(R u57 Z1244 57),(R u121 Z2109 121),(R u121 Z2977 121)⟩,⟨⟨Z653,Z4036,Z653,Z653⟩,Z1426,Z2349,Z3298⟩,⟨⟨(R u1 Z828 1),Z4106,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1592,(R u121 Z2523 121),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),Z4129,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1639,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z331 71),Z3896,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,(R u101 (R Z1904 u69 69) 101),Z2833⟩,⟨⟨Z523,Z3968,Z523,Z523⟩,(R (R Z1311 u30 30) u58 58),(R Z2217 u108 108),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z720 7),Z4057,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1532 94),Z2380,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z4147,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1726,(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨(R u1 Z389 1),Z3914,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),(R u37 (R u7 Z1973 7) 37),(R u116 Z2892 116)⟩,⟨⟨Z573,Z4005,Z573,Z573⟩,Z1370,(R u44 Z2238 44),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z774,Z4074,Z774,Z774⟩,(R u94 Z1549 94),Z2435,Z3434⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3821,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u116 (R u84 Z1006 84) 116),Z1762,(R u101 Z2746 101)⟩,⟨⟨Z452,(R Z3931 u56 56),Z452,Z452⟩,(R u84 Z1221 84),Z2064,(R u121 Z2934 121)⟩,⟨⟨Z609,Z4023,Z609,Z609⟩,(R u60 Z1398 60),(R u101 Z2316 101),Z3247⟩,⟨⟨Z801,Z4092,Z801,Z801⟩,Z1571,(R Z2484 u108 108),Z3534⟩⟩,⟨⟨⟨Z293,Z3864,Z293,Z293⟩,Z1062,Z1857,Z2791⟩,⟨⟨Z480,Z3950,Z480,Z480⟩,(R u57 Z1251 57),(R u44 Z2132 44),(R u121 Z2981 121)⟩,⟨⟨(R Z675 u30 30),Z4040,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u84 Z1434 84),Z2358,Z3305⟩,⟨⟨(R u65 Z847 65),(R Z4110 u56 56),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1598,Z2537,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z4133,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1657,Z2632⟩,⟨⟨(R u7 Z337 7),Z3902,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1137 7),Z1931,Z2841⟩,⟨⟨Z531,Z3972,Z531,Z531⟩,(R u94 Z1319 94),(R Z2221 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z742 71),(R Z4061 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1536 94),Z2404,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z4152,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1731,(R u37 Z2706 37)⟩,⟨⟨(R u1 Z398 1),Z3919,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,(R u101 (R u71 Z1999 71) 101),(R u116 Z2898 116)⟩,⟨⟨Z583,Z4009,Z583,Z583⟩,Z1379,(R u60 (R u44 Z2243 44) 60),(R u94 Z3193 94)⟩,⟨⟨Z780,Z4079,Z780,Z780⟩,Z1554,(R u44 Z2448 44),Z3469⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3825,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u116 (R u84 Z1016 84) 116),Z1787,Z2762⟩,⟨⟨Z458,Z3937,Z458,Z458⟩,(R u84 Z1225 84),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z635,Z4027,Z635,Z635⟩,(R u60 Z1407 60),Z2332,Z3259⟩,⟨⟨Z805,(R Z4096 u56 56),Z805,Z805⟩,Z1583,Z2488,Z3551⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3874,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1075 u69 69),(R u37 Z1880 37),Z2795⟩,⟨⟨Z484,Z3954,Z484,Z484⟩,(R u121 Z1270 121),Z2161,(R u121 Z3038 121)⟩,⟨⟨(R u94 Z690 94),Z4044,(R u94 Z690 94),(R u94 Z690 94)⟩,(R Z1468 u30 30),Z2366,(R Z3316 u124 124)⟩,⟨⟨(R u65 Z856 65),Z4115,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1606,(R (R Z2562 u52 52) u58 58),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,Z4120,Z873,Z873⟩,(R (R Z1629 u30 30) u64 64),Z2573⟩,⟨⟨(R u71 Z319 71),Z3880,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1083,(R u101 Z1891 101),Z2802⟩,⟨⟨Z493,Z3961,Z493,Z493⟩,(R u121 Z1279 121),Z2168,(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z700,Z4050,Z700,Z700⟩,(R u94 Z1481 94),Z2371,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z4139,Z907,Z907⟩,(R u37 (R u1 Z1678 1) 37),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨(R u71 Z365 71),Z3907,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R u101 Z1938 101),Z2855⟩,⟨⟨Z544,Z3978,Z544,Z544⟩,Z1338,(R u44 Z2228 44),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z751 71),Z4067,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1541 94),Z2415,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z4158 u56 56),Z961,Z961⟩,Z1752,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z424 65),Z3924,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1210,Z2055,(R u57 Z2925 57)⟩,⟨⟨(R Z596 u108 108),Z4016,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1389,(R u37 Z2285 37),Z3211⟩,⟨⟨Z791,Z4085,Z791,Z791⟩,Z1559,Z2469,Z3501⟩⟩,⟨⟨⟨Z267,Z3839,Z267,Z267⟩,Z1030,Z1818,(R Z2776 u56 56)⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,Z1235,(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨(R Z649 u69 69),Z4033,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u84 Z1422 84),Z2345,Z3292⟩,⟨⟨(R u1 Z817 1),Z4103,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1589,(R u57 Z2503 57),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,(R Z4124 u56 56),Z884,Z884⟩,(R u94 Z1635 94),Z2607⟩,⟨⟨(R u71 Z327 71),Z3884,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1110 94),(R u101 Z1898 101),Z2824⟩,⟨⟨Z515,Z3965,Z515,Z515⟩,Z1296,(R u44 Z2177 44),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z713 7),Z4054,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1529 94),Z2375,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,(R Z4143 u56 56),Z932,Z932⟩,(R u101 (R u65 Z1704 65) 101),(R u116 Z2685 116)⟩,⟨⟨(R u71 Z370 71),Z3911,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1167 71),Z1958,Z2888⟩,⟨⟨(R u44 Z553 44),Z4001,(R u44 Z553 44),(R u44 Z553 44)⟩,(R Z1365 u59 59),(R u44 Z2234 44),Z3166⟩,⟨⟨Z768,Z4071,Z768,Z768⟩,(R u94 Z1545 94),Z2430,Z3424⟩⟩,⟨⟨⟨Z180,Z3789,Z180,Z180⟩,⟨(R u84 Z1002 84),(R Z4164 u56 56),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1758,(R u101 Z2740 101)⟩,⟨⟨Z443,Z3928,Z443,Z443⟩,Z1217,Z2059,(R u121 Z2931 121)⟩,⟨⟨Z602,Z4020,Z602,Z602⟩,Z1393,(R u101 Z2307 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z797,Z4089,Z797,Z797⟩,Z1566,Z2477,Z3524⟩⟩,⟨⟨⟨Z289,Z3860,Z289,Z289⟩,Z1054,Z1848,Z2784⟩,⟨⟨Z477,Z3947,Z477,Z477⟩,(R u57 Z1245 57),Z2117,(R u121 Z2978 121)⟩,⟨⟨Z656,Z4037,Z656,Z656⟩,(R u84 Z1428 84),Z2351,Z3299⟩,⟨⟨(R u65 Z840 65),Z4107,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1594,(R u121 Z2525 121),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z4130,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1641,(R u116 Z2626 116)⟩,⟨⟨(R u71 Z332 71),Z3897,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1129,(R u37 Z1910 37),Z2834⟩,⟨⟨Z525,Z3969,Z525,Z525⟩,(R Z1312 u58 58),(R Z2218 u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z736 71),Z4058,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1533 94),Z2381,Z3334⟩⟩,⟨⟨⟨Z87,Z3755,Z87,Z87⟩,⟨(R u84 Z944 84),Z4148,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1728,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u1 Z392 1),Z3915,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1174 71),(R u37 (R u7 Z1974 7) 37),Z2895⟩,⟨⟨Z574,Z4006,Z574,Z574⟩,Z1372,(R u60 (R u44 Z2239 44) 60),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z775,(R Z4075 u56 56),Z775,Z775⟩,(R u94 Z1550 94),(R u44 Z2436 44),Z3443⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3822,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u116 (R u84 Z1009 84) 116),Z1763,Z2748⟩,⟨⟨Z454,(R Z3932 u56 56),Z454,Z454⟩,Z1222,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨(R Z621 u5 5),Z4024,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u60 Z1401 60),(R u101 Z2317 101),Z3255⟩,⟨⟨Z802,Z4093,Z802,Z802⟩,Z1580,Z2485,Z3545⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1070 u69 69),(R Z1866 u108 108),Z2792⟩,⟨⟨Z481,Z3951,Z481,Z481⟩,(R u57 Z1253 57),(R Z2142 u58 58),(R u121 Z2982 121)⟩,⟨⟨(R Z676 u30 30),Z4041,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u84 Z1437 84),Z2359,Z3306⟩,⟨⟨(R u65 Z849 65),Z4112,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1600,Z2541,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z4134,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1659,Z2639⟩,⟨⟨(R u7 Z342 7),Z3903,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),(R u101 Z1932 101),Z2843⟩,⟨⟨Z535,Z3973,Z535,Z535⟩,(R u94 Z1325 94),Z2222,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z745 71),Z4063,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1537 94),Z2408,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z4153,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1732,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z404 1),Z3920,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1184,(R u101 (R u71 Z2000 71) 101),(R u116 Z2902 116)⟩,⟨⟨Z584,Z4010,Z584,Z584⟩,Z1381,Z2276,(R u94 Z3199 94)⟩,⟨⟨Z783,Z4080,Z783,Z783⟩,Z1555,(R Z2459 u64 64),Z3472⟩⟩,⟨⟨⟨Z189,Z3830,Z189,Z189⟩,(R u84 Z1017 84),Z1799,Z2770⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,(R u84 Z1226 84),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z637,Z4028,Z637,Z637⟩,(R u60 Z1410 60),Z2335,Z3260⟩,⟨⟨Z806,Z4099,Z806,Z806⟩,Z1584,(R u57 Z2490 57),Z3563⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1076,(R u37 Z1885 37),Z2796⟩,⟨⟨Z485,Z3955,Z485,Z485⟩,(R u121 Z1271 121),(R Z2164 u108 108),(R u121 Z3039 121)⟩,⟨⟨(R u94 Z694 94),Z4045,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1469 u30 30),Z2367,Z3317⟩,⟨⟨Z859,Z4116,Z859,Z859⟩,Z1611,(R (R Z2563 u52 52) u58 58),Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
