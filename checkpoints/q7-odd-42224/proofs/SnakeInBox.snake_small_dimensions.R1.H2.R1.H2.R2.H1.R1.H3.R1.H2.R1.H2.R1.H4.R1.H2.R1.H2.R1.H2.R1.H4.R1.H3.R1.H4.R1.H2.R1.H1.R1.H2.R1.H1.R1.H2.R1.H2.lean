import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1724139 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473751) (lf 286725) (lf 286725)) (lf 6644097059) (lf 97926681079912863791333380) (lf 128108608659625)) (node (node (lf 42333143965709) (lf 12214919222) (lf 42333143965709) (lf 42333143965709)) (lf 1384489) (lf 5436448781) (lf 1007735)) (node (node (lf 46732801122309) (lf 11274838056) (lf 46732801122309) (lf 46732801122309)) (lf 7449468967) (lf 6376022087) (lf 3195139)) (node (node (lf 50029859659795) (lf 548928) (lf 50029859659795) (lf 50029859659795)) (lf 1107986675685179542) (lf 53332690051153) (lf 3309867))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 98531217785703672605851654) (lf 1925227)) (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 128104447402121) (lf 647239) (lf 2056403)) (node (node (lf 117108525670533) (lf 13087637548) (lf 117108525670533) (lf 117108525670533)) (lf 11879686313) (lf 53332287332425) (lf 3244301)) (node (node (lf 121506840682651) (lf 14228676692) (lf 121506840682651) (lf 121506840682651)) (lf 846779546229620890) (lf 15772475619) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 99135754527527676485877768) (lf 68726792478765)) (node (node (lf 9731940489) (lf 13087473688) (lf 9731940489) (lf 9731940489)) (lf 129204227498147) (lf 1728595) (lf 2023641)) (node (node (lf 84022336846697872777953286) (lf 13893009460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550856883) (lf 9224371956933029675162) (lf 3277079)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (lf 8523358267) (lf 128108474179749) (lf 3506497))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (lf 56628003282983) (lf 876611) (lf 69826438291503)) (node (node (lf 10403111059) (lf 10469531676) (lf 10403111059) (lf 10403111059)) (lf 103915460059301) (lf 12544200349672429731860) (lf 8523833435)) (node (node (lf 119307817394327) (lf 125356540198966) (lf 119307817394327) (lf 119307817394327)) (lf 101716973625493) (lf 105180088500219139439820828) (lf 3178785)) (node (node (lf 35736342732817) (lf 125358553464916) (lf 35736342732817) (lf 35736342732817)) (lf 565315) (lf 108203214782563297027211302) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 15235063971) (lf 125908377215173) (lf 15638257865)) (node (node (lf 9887797121271134789636) (lf 1105984) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786647049) (lf 7315628109) (lf 1007715)) (node (node (lf 99516071190675) (lf 13892911144) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 12618104422856315781190) (lf 3293443)) (node (node (lf 102815008792731) (lf 1695808) (lf 102815008792731) (lf 102815008792731)) (lf 12416639157) (lf 12986944728738600452128) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (lf 55528894275589) (lf 44535120453701) (lf 7315742763)) (node (node (lf 1695919) (lf 1015815) (lf 1695919) (lf 1695919)) (lf 8560118005452542083208) (lf 1695943) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 11543511084) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 14564368585) (lf 3244303)) (node (node (lf 121508719763613) (lf 15302418532) (lf 121508719763613) (lf 121508719763613)) (lf 9224218816401005428890) (lf 1876069) (lf 3522871))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 125905692565637) (lf 128107668906121) (lf 68726792233005)) (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (lf 1053944578930204834) (lf 745555) (lf 16577667257)) (node (node (lf 100615985488019) (lf 126455917625396) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 53332555816989) (lf 3473689)) (node (node (lf 10805829787) (lf 14228774996) (lf 10805829787) (lf 10805829787)) (lf 8523358255) (lf 1044961022799544484) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 3539327) (lf 84122371432581) (lf 84122371432581)) (lf 88859811084653856798556166) (lf 1679555) (lf 16040911023)) (node (node (lf 46730922074131) (lf 13892812828) (lf 46730922074131) (lf 46730922074131)) (lf 103915460010125) (lf 119311307530437) (lf 138004414546106)) (node (node (lf 119307280490633) (lf 12482773050) (lf 119307280490633) (lf 119307280490633)) (lf 828761849185206420) (lf 121510666272924) (lf 3522851)) (node (node (lf 53328528744465) (lf 15301640288) (lf 53328528744465) (lf 53328528744465)) (lf 1614019) (lf 8781695141208057757862) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 117111747289221) (lf 15638241449)) (node (node (lf 112711552966797) (lf 13422362631) (lf 112711552966797) (lf 112711552966797)) (lf 89464347790445215167578120) (lf 14832738501) (lf 811059)) (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 12618104422856315682838) (lf 3482023)) (node (node (lf 120409073885339) (lf 15435874368) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 6913040483) (lf 3326257))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (lf 125905424130211) (lf 44535120453641) (lf 16040960235)) (node (node (lf 5435957261) (lf 85772107743256) (lf 5435957261) (lf 5435957261)) (lf 32438747504683) (lf 53331750395977) (lf 1040503)) (node (node (lf 30238247673875) (lf 11543756844) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 119311240331416) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 1597564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399599773) (lf 59930162274341) (lf 3277119))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 8412490009117514285188) (lf 8560262138234951729288) (lf 130307900350637)) (node (node (lf 1543675923) (lf 10201563160) (lf 1543675923) (lf 1543675923)) (lf 26941055082509) (lf 14295916691) (lf 15638143161)) (node (node (lf 18143619768341) (lf 12214337590) (lf 18143619768341) (lf 18143619768341)) (lf 1387137825643986964) (lf 68725987057749) (lf 3244315)) (node (node (lf 1318945) (lf 15302516836) (lf 1318945) (lf 1318945)) (lf 8523309087) (lf 61029942616163) (lf 3408201))) (node (node (node (lf 92919001391241) (lf 10470088732) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 1794243) (lf 1958065)) (node (node (lf 15944596496389) (lf 126454307012636) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488486540) (lf 121510599237781) (lf 1711436586065690716)) (node (node (lf 6789122479188201341064) (lf 12482895930) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691307031) (lf 69825498701915) (lf 3309863)) (node (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (lf 1613893) (lf 57731273498697) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (lf 55528894275619) (lf 8412634141899923931268) (lf 1908937)) (node (node (lf 385031) (lf 14227767303) (lf 385031) (lf 385031)) (lf 101716168335525) (lf 14832738445) (lf 2023651)) (node (node (lf 99516071190661) (lf 100067101294636) (lf 99516071190661) (lf 99516071190661)) (lf 35737416572945) (lf 5973385241) (lf 3227913)) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (lf 833265998702641304) (lf 6913024035) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (lf 99517413531813) (lf 57729796874249) (lf 9224444023324234498218)) (node (node (lf 3288604689) (lf 100065759117336) (lf 3288604689) (lf 3288604689)) (lf 10994736881380318601250) (lf 14027432137) (lf 974903)) (node (node (lf 3691192343) (lf 12080144436) (lf 3691192343) (lf 3691192343)) (lf 12282405043) (lf 6107586587) (lf 3178773)) (node (node (lf 8117414157133615890572) (lf 13893173320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103915929829532) (lf 13134568224772871192612) (lf 3375425))) (node (node (node (lf 40133852209157) (lf 3473789) (lf 40133852209157) (lf 40133852209157)) (lf 1368103) (lf 630851) (lf 130307497500845)) (node (node (lf 5570256915) (lf 98966515908636) (lf 5570256915) (lf 5570256915)) (lf 11068532859376786292772) (lf 51132995624981) (lf 8389615723)) (node (node (lf 10330573011789929414664) (lf 12214460470) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103915996995749) (lf 68725987057693) (lf 3391773)) (node (node (lf 53328528793625) (lf 1695868) (lf 53328528793625) (lf 53328528793625)) (lf 11732696719620588290078) (lf 108203214782563847118798918) (lf 3539273))) (node (node (node (lf 7379454313395251101828) (lf 11543830572) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875364007) (lf 1679437) (lf 1908945)) (node (node (lf 46730922074117) (lf 98967321215016) (lf 46730922074117) (lf 46730922074117)) (lf 401455) (lf 972894631594852500) (lf 8523735135)) (node (node (lf 7969822190145161560200) (lf 125356808634426) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828762948696850582) (lf 6376087583) (lf 3424553)) (node (node (lf 88521290481808) (lf 15436071014) (lf 88521290481808) (lf 88521290481808)) (lf 55530236715013) (lf 1621353597059760200) (lf 3539285))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (lf 87650737709102135901454371) (lf 97926681115943859833552900) (lf 1908967)) (node (node (lf 24740957888517) (lf 12482723847) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663461) (lf 6241755205) (lf 974947)) (node (node (lf 83418980732527781374738436) (lf 13087604776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 909359) (lf 6376022039) (lf 3227907)) (node (node (lf 10404368998033204142098) (lf 1597504) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107986125593821334) (lf 53332690051105) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3424613) (lf 2483101701) (lf 2483101701)) (lf 55528088969221) (lf 927851487757353094) (lf 7449976939)) (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (lf 97318121808009) (lf 778319) (lf 2056371)) (node (node (lf 117110136348821) (lf 109962706092076) (lf 117110136348821) (lf 117110136348821)) (lf 11879686289) (lf 53332287332377) (lf 3326221)) (node (node (lf 103914386186389) (lf 786499) (lf 103914386186389) (lf 103914386186389)) (lf 1126003273486450858) (lf 15504007331) (lf 3424567))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 125905424130181) (lf 119310502125765) (lf 68726792429645)) (node (node (lf 10805715085) (lf 109961363914776) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 696403) (lf 2023609)) (node (node (lf 87421443301523) (lf 116560312827956) (lf 87421443301523) (lf 87421443301523)) (lf 12282388643) (lf 1810525) (lf 3375385)) (node (node (lf 253975) (lf 13422788680) (lf 253975) (lf 253975)) (lf 4362526767) (lf 130307497435301) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (lf 56628540153895) (lf 876635) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125925) (lf 12544182333624451366932) (lf 8255266875)) (node (node (lf 119307280507017) (lf 126456051843126) (lf 119307280507017) (lf 119307280507017)) (lf 103915996881045) (lf 121510733455517) (lf 3359011)) (node (node (lf 53328528777233) (lf 126458065109076) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 131407143526599) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 117111478853765) (lf 15638257833)) (node (node (lf 95117487743109) (lf 1597447) (lf 95117487743109) (lf 95117487743109)) (lf 57727649128457) (lf 7315496973) (lf 1007699)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 12617996333166321254422) (lf 3326211)) (node (node (lf 120407194837147) (lf 14227767360) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 12986944728738332016672) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 57729259987013) (lf 7449960547)) (node (node (lf 927837191354318982) (lf 1106044) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123400) (lf 1827023) (lf 1126035161941164210)) (node (node (lf 7822230218758660702340) (lf 125355869110316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691421747) (lf 119311307448473) (lf 3260687)) (node (node (lf 121508719730837) (lf 15435874371) (lf 121508719730837) (lf 121508719730837)) (lf 1126002723126591642) (lf 59930430971973) (lf 3359035))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (lf 125906229436549) (lf 8560262142083443769540) (lf 13429720636300764741676)) (node (node (lf 14027071633) (lf 10201333784) (lf 14027071633) (lf 14027071633)) (lf 1053944579064422562) (lf 679955) (lf 1908953)) (node (node (lf 711652314142883974) (lf 12080611380) (lf 711652314142883974) (lf 711652314142883974)) (lf 1482805) (lf 68725718605909) (lf 3490073)) (node (node (lf 10805829783) (lf 786511) (lf 10805829783) (lf 10805829783)) (lf 8523358239) (lf 1062975421309026468) (lf 3227975))) (node (node (node (lf 92919001325701) (lf 10200743943) (lf 92919001325701) (lf 92919001325701)) (lf 88859811120685952419553286) (lf 1925325) (lf 1076488969238724782)) (node (node (lf 29139004465171) (lf 116558702215196) (lf 29139004465171) (lf 29139004465171)) (lf 6936768500368374268044) (lf 121510330785989) (lf 1711436586065690716)) (node (node (lf 101715631349897) (lf 12482797626) (lf 101715631349897) (lf 101715631349897)) (lf 846776247694688404) (lf 121510263619740) (lf 3178789)) (node (node (lf 53330676293657) (lf 15435874400) (lf 53330676293657) (lf 53330676293657)) (lf 1630403) (lf 9076843046387410583718) (lf 3260753)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (lf 29139809902627) (lf 125907840311429) (lf 15638241481)) (node (node (lf 139271) (lf 13422878792) (lf 139271) (lf 139271)) (lf 10920940888539839889416) (lf 15906480325) (lf 679987)) (node (node (lf 86321931657349) (lf 11275305000) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 1777753) (lf 3514795)) (node (node (lf 120409073868947) (lf 1015872) (lf 120409073868947) (lf 120409073868947)) (lf 12416622761) (lf 7181475939) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3506535) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 57729796874309) (lf 15906726059)) (node (node (lf 2214731785) (lf 92369177608216) (lf 2214731785) (lf 2214731785)) (lf 58827831861283) (lf 53331750363153) (lf 8523800631)) (node (node (lf 1677910035) (lf 100067638165556) (lf 1677910035) (lf 1677910035)) (lf 3959873587) (lf 1794139) (lf 3490065)) (node (node (lf 8117414157133615939732) (lf 1032259) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103915996946589) (lf 13134568226422340206660) (lf 3309887))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 8412526037914533249156) (lf 8560262142083443769480) (lf 15906676941)) (node (node (lf 1812111379) (lf 10201579544) (lf 1812111379) (lf 1812111379)) (lf 59926672416805) (lf 14698569875) (lf 135255501242552)) (node (node (lf 10330320810210796666888) (lf 12214362166) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387137825643986964) (lf 53332555767837) (lf 3277083)) (node (node (lf 35736342749213) (lf 15435874383) (lf 35736342749213) (lf 35736342749213)) (lf 8523276335) (lf 57731273482311) (lf 3424585))) (node (node (node (lf 110512261243017) (lf 11274616839) (lf 110512261243017) (lf 110512261243017)) (lf 100617059377319) (lf 1925315) (lf 1941737)) (node (node (lf 29139004497941) (lf 10469998620) (lf 29139004497941) (lf 29139004497941)) (lf 8707709974640019669132) (lf 119311307415701) (lf 208915598770268)) (node (node (lf 7969714099905612644488) (lf 13893058618) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7986405399) (lf 8523620447) (lf 3326247)) (node (node (lf 88521223381137) (lf 15301836900) (lf 88521223381137) (lf 88521223381137)) (lf 46734412161093) (lf 57731273498665) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 8412670172895966150788) (lf 1908905)) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (lf 92919941079177) (lf 8707854109071898083468) (lf 2023635)) (node (node (lf 117108257235077) (lf 102266124582956) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 6510288969) (lf 3326217)) (node (node (lf 10478164982626875818004) (lf 1695811) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1531963) (lf 15504023779) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 99135754527527676485877828) (lf 1941613)) (node (node (lf 5436088337) (lf 102264782405656) (lf 5436088337) (lf 5436088337)) (lf 102816082665643) (lf 14027432081) (lf 2023655)) (node (node (lf 2080563219) (lf 13087703092) (lf 2080563219) (lf 2080563219)) (lf 12550840499) (lf 14832853203) (lf 3227925)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 4362559543) (lf 13134568226422339960868) (lf 3408193))) (node (node (node (lf 40134925950981) (lf 3506557) (lf 40134925950981) (lf 40134925950981)) (lf 30239321546787) (lf 876621) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 100066027552796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786243596) (lf 46734814781461) (lf 8389615707)) (node (node (lf 10330573015638421454856) (lf 13893025846) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 99517816152213) (lf 68725718556749) (lf 3440925)) (node (node (lf 53330676293663) (lf 1032271) (lf 53330676293663) (lf 53330676293663)) (lf 11732696716321784971294) (lf 108203214782563847118798886) (lf 3162443))) (node (node (node (lf 7379454317793297612932) (lf 12080021511) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 6715398561535624495238) (lf 5436448837) (lf 1908913)) (node (node (lf 46732801155093) (lf 100066832859176) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 990909030104334484) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 1107986675685277862) (lf 8523603999) (lf 3457321)) (node (node (lf 88521156264080) (lf 1032316) (lf 88521156264080) (lf 88521156264080)) (lf 55531042086981) (lf 15638257893) (lf 3359063))))) (node (node (node (node (node (lf 548899) (lf 3539287) (lf 548899) (lf 548899)) (lf 11208532131) (lf 117111747322053) (lf 15638257865)) (node (node (lf 9887797112474236461060) (lf 12483354682) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 22542605918217) (lf 7315497029) (lf 974931)) (node (node (lf 83418980840616371454885892) (lf 109962437656616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702695) (lf 5570617367) (lf 3252619)) (node (node (lf 10404369013426501148690) (lf 13422362688) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107974313) (lf 12986944728738600517712) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (lf 29140078338053) (lf 1035941177349128326) (lf 7315742819)) (node (node (lf 1302663) (lf 15435874311) (lf 1302663) (lf 1302663)) (lf 8560118009301034123428) (lf 909391) (lf 1859795)) (node (node (lf 117110136283269) (lf 13892943916) (lf 117110136283269) (lf 117110136283269)) (lf 11879653521) (lf 48933972287513) (lf 3162383)) (node (node (lf 121508719730843) (lf 1597536) (lf 121508719730843) (lf 121508719730843)) (lf 1126003273486450842) (lf 15772442787) (lf 3473719))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (lf 99517413499013) (lf 119310502125705) (lf 68726792429613)) (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 129205167022243) (lf 6107603027) (lf 16577798361)) (node (node (lf 100615582834835) (lf 12080382004) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 53332555817045) (lf 3408153)) (node (node (lf 6375596055) (lf 13422805064) (lf 6375596055) (lf 6375596055)) (lf 4362526751) (lf 1062977070778040516) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540137507) (lf 12175328519692063703106) (lf 13503584176538449985582)) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (lf 130304812884139) (lf 12544200348022960848916) (lf 16846250171)) (node (node (lf 88520954912905) (lf 12214829110) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163571364) (lf 121510330736797) (lf 3424547)) (node (node (lf 53330676293661) (lf 14228095060) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 9076870068535266394310) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3293535) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 125907571875973) (lf 1908965)) (node (node (lf 95118293082253) (lf 1105987) (lf 95118293082253) (lf 95118293082253)) (lf 10920688686960707141640) (lf 14027432133) (lf 1007667)) (node (node (lf 99516339626131) (lf 11275075624) (lf 99516339626131) (lf 99516339626131)) (lf 26941189365801) (lf 12618104422856315781142) (lf 3350935)) (node (node (lf 102814874558611) (lf 786496) (lf 102814874558611) (lf 102814874558611)) (lf 12416639145) (lf 12986944727638820388896) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 40136939708425) (lf 8255299691)) (node (node (lf 1187857) (lf 1032199) (lf 1187857) (lf 1187857)) (lf 8560118009301034107016) (lf 1958095) (lf 2023543)) (node (node (lf 1237015) (lf 126455380754476) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 14564368537) (lf 3293455)) (node (node (lf 121508719730829) (lf 15436636262) (lf 121508719730829) (lf 121508719730829)) (lf 103916399665325) (lf 59930430971941) (lf 3211583))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 6641602578041397330052) (lf 7969930299079227113608) (lf 15906726117)) (node (node (lf 7674638256168252833928) (lf 125354526933016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 6107586579) (lf 1908921)) (node (node (lf 819742003734659206) (lf 12080627764) (lf 819742003734659206) (lf 819742003734659206)) (lf 169328347856932) (lf 68725718605853) (lf 3522841)) (node (node (lf 10671579287) (lf 1695840) (lf 10671579287) (lf 10671579287)) (lf 8523309111) (lf 1062977070777794724) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 10201653272) (lf 110511187370117) (lf 110511187370117)) (lf 88859811120685952352403462) (lf 1794255) (lf 1958125)) (node (node (lf 46731190509587) (lf 10469769244) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488486564) (lf 117112149942421) (lf 208915598884972)) (node (node (lf 119307817394313) (lf 13087752250) (lf 119307817394313) (lf 119307817394313)) (lf 846777897163456660) (lf 1826911) (lf 3211559)) (node (node (lf 53330676293649) (lf 1015904) (lf 53330676293649) (lf 53330676293649)) (lf 1728707) (lf 9076870068535266164902) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (lf 55528088969251) (lf 125908377182341) (lf 15638241449)) (node (node (lf 253969) (lf 1695751) (lf 253969) (lf 253969)) (lf 10920940892388331929608) (lf 13758931085) (lf 13651140118577370775602)) (node (node (lf 99516339658901) (lf 11275321384) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 6510288981) (lf 3547567)) (node (node (lf 981871590655615122) (lf 1032256) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 6778806307) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3539303) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 44535120437257) (lf 15772442795)) (node (node (lf 3288473609) (lf 94568200896536) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 12396644407632502292552) (lf 974951)) (node (node (lf 30238650343447) (lf 102266661453876) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 6376104027) (lf 3358995)) (node (node (lf 8117414157133615939724) (lf 1597566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916332548268) (lf 13134568226422340206628) (lf 3326271))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 8412526040113556504708) (lf 8560262142083443753096) (lf 15906676909)) (node (node (lf 3422724115) (lf 92369446043676) (lf 3422724115) (lf 3422724115)) (lf 59926672416781) (lf 1744981) (lf 2056315)) (node (node (lf 84628054144109948558278664) (lf 13087719478) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 169328347742228) (lf 68725987057741) (lf 3326235)) (node (node (lf 53328528793629) (lf 15436734566) (lf 53328528793629) (lf 53328528793629)) (lf 8523276319) (lf 61029942616103) (lf 3457353))) (node (node (node (lf 6198790635083801870468) (lf 11275395112) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875314855) (lf 1925339) (lf 1941713)) (node (node (lf 46731190542357) (lf 10470015004) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488437388) (lf 990910679573217476) (lf 8523833455)) (node (node (lf 7969822190145161576596) (lf 116560715481146) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437512780695877238806) (lf 6510338079) (lf 3375401)) (node (node (lf 88521290514584) (lf 15301853284) (lf 88521290514584) (lf 88521290514584)) (lf 55530505183301) (lf 57731273269289) (lf 3473749)))) (node (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 1630279) (lf 15638012073)) (node (node (lf 9961593105864873607174) (lf 786439) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447402149) (lf 1695823) (lf 2023603)) (node (node (lf 117110136316053) (lf 11543248940) (lf 117110136316053) (lf 117110136316053)) (lf 11879702701) (lf 6510288921) (lf 3178765)) (node (node (lf 10478164982626875817996) (lf 1695939) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 11585104749883086422042) (lf 15772459235) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 99135164195684672269221896) (lf 68726792478821)) (node (node (lf 5436219409) (lf 10201071640) (lf 5436219409) (lf 5436219409)) (lf 129204361732267) (lf 14027399313) (lf 2023607)) (node (node (lf 3691175955) (lf 109963242962996) (lf 3691175955) (lf 3691175955)) (lf 12148170915) (lf 16846135515) (lf 3211543)) (node (node (lf 270367) (lf 13422559304) (lf 270367) (lf 270367)) (lf 4362559535) (lf 130307497681061) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613411) (lf 745551) (lf 1957999)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (lf 97318390292645) (lf 51132995510293) (lf 8389615675)) (node (node (lf 10330573015638421438472) (lf 116560447045686) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103916265447589) (lf 68725718556701) (lf 3490077)) (node (node (lf 35736342732825) (lf 1695870) (lf 35736342732825) (lf 35736342732825)) (lf 4362477601) (lf 108203214755541699262988326) (lf 3195211))) (node (node (node (lf 7379454317793767399558) (lf 12080701492) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8486285992611741450374) (lf 6241787981) (lf 1712305)) (node (node (lf 29139004465157) (lf 102265856147496) (lf 29139004465157) (lf 29139004465157)) (lf 385067) (lf 990910679573102740) (lf 3162371)) (node (node (lf 32437673631771) (lf 12483264570) (lf 32437673631771) (lf 32437673631771)) (lf 1107986675685277846) (lf 105785658228184424664121374) (lf 3522857)) (node (lf 1335331) (lf 55531042021381) (lf 15638257893) (lf 3408215))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476967587) (lf 125907840344261) (lf 15638257833)) (node (node (lf 9887797121270329483268) (lf 524295) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663433) (lf 5167947789) (lf 974899)) (node (node (lf 86321931657363) (lf 11274936360) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 7986733079) (lf 3285391)) (node (node (lf 87421711769747) (lf 647232) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974297) (lf 12986944728738600517664) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1409392645) (lf 1409392645)) (lf 55528894341157) (lf 1646665) (lf 8255283307)) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (lf 8560081976655523119240) (lf 1712335) (lf 1859763)) (node (node (lf 6641530511650192507012) (lf 116559775957036) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 797232803100295312) (lf 53332287234073) (lf 3211535)) (node (node (lf 121506840682637) (lf 15301640259) (lf 121506840682637) (lf 121506840682637)) (lf 1126003273486385306) (lf 8634112179769926238370) (lf 3506487))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (lf 125906229502117) (lf 119310502109321) (lf 59930162339885)) (node (node (lf 11879456905) (lf 13892780056) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 5704933395) (lf 16577798329)) (node (node (lf 100615985504407) (lf 125356405981236) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 68725987057755) (lf 3424537)) (node (node (lf 778271) (lf 14227767375) (lf 778271) (lf 778271)) (lf 8523358263) (lf 1062977070778040484) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540203047) (lf 1695949) (lf 16040943847)) (node (node (lf 29138736029715) (lf 10469629980) (lf 29138736029715) (lf 29138736029715)) (lf 103915728511141) (lf 12544200349672429617172) (lf 16846119099)) (node (node (lf 101715094446217) (lf 12214845494) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571348) (lf 121510666338508) (lf 3457315)) (node (node (lf 35736342700049) (lf 14228111444) (lf 35736342700049) (lf 35736342700049)) (lf 811075) (lf 9076870068535266394278) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 125908377247941) (lf 15638241481)) (node (node (lf 95118293049477) (lf 1597575) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331929636) (lf 14832771277) (lf 811091)) (node (node (lf 117108525670547) (lf 125355600674856) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622125) (lf 12618104419557378146326) (lf 3449251)) (node (node (lf 120407060603027) (lf 15301640256) (lf 120407060603027) (lf 120407060603027)) (lf 12416639129) (lf 1859683) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 57729796874311) (lf 7449960491)) (node (node (lf 3288473613) (lf 1106046) (lf 3288473613) (lf 3288473613)) (lf 1400875) (lf 1712209) (lf 8523800679)) (node (node (lf 17044108140563) (lf 11543740460) (lf 17044108140563) (lf 17044108140563)) (lf 3557187619) (lf 14564270233) (lf 3326223)) (node (node (lf 6936696433977169445004) (lf 1015875) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 57731139018789) (lf 3244351))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 8412526040113757855906) (lf 8560226109437932765320) (lf 15906726061)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 59926672416811) (lf 14698586323) (lf 1777849)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 169328347856916) (lf 53332555767885) (lf 3195163)) (node (node (lf 14966579351) (lf 15301640271) (lf 14966579351) (lf 14966579351)) (lf 8523309103) (lf 1892455) (lf 3375433))) (node (node (node (lf 110512261111941) (lf 10469212167) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 1925327) (lf 1958097)) (node (node (lf 46732801122323) (lf 125354795368476) (lf 46732801122323) (lf 46732801122323)) (lf 8707655931444491223180) (lf 121510599237829) (lf 208915598884956)) (node (node (lf 119309428072601) (lf 109963645616186) (lf 119309428072601) (lf 119309428072601)) (lf 1499191) (lf 6510338139) (lf 3227943)) (node (node (lf 87045020344130017658339344) (lf 1032288) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1859779) (lf 1908841) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (lf 29140078338083) (lf 7822338331541218279556) (lf 128108474212521)) (node (node (lf 253959) (lf 1695879) (lf 253959) (lf 253959)) (lf 10920940892388331913224) (lf 15906611405) (lf 2056439)) (node (node (lf 117108525703317) (lf 98967589650476) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 5973385289) (lf 3178761)) (node (node (lf 981886983952621714) (lf 13422362691) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416524441) (lf 7181492323) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 57729259970569) (lf 16846250155)) (node (node (lf 5435957257) (lf 98966247473176) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318609451) (lf 12396576851988690042896) (lf 7986798647)) (node (node (lf 2080579607) (lf 12080119860) (lf 2080579607) (lf 2080579607)) (lf 3691405331) (lf 6241869907) (lf 3490067)) (node (node (lf 8117414155484147122316) (lf 13422420040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916332482716) (lf 13134550210374361710628) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 3441021) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113757855876) (lf 647245) (lf 15906480301)) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (lf 11068262641749675245580) (lf 51132995625029) (lf 8523849851)) (node (node (lf 10330573015638421454868) (lf 109963377180726) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 101716973740197) (lf 53332555702301) (lf 3375389)) (node (node (lf 35736342749209) (lf 1015887) (lf 35736342749209) (lf 35736342749209)) (lf 11732417493144888000542) (lf 61029808365639) (lf 3490121))) (node (node (node (lf 7379382255801213173892) (lf 11543085063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875298467) (lf 1053962173398220994) (lf 1941681)) (node (node (lf 29138736029701) (lf 94569274638376) (lf 29138736029701) (lf 29138736029701)) (lf 1433647) (lf 990910679573217428) (lf 8523800671)) (node (node (lf 7969822186296669536392) (lf 12483035194) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107957927) (lf 8523604059) (lf 3408169)) (node (node (lf 88521290514576) (lf 15436054630) (lf 88521290514576) (lf 88521290514576)) (lf 55531042054213) (lf 57731139051561) (lf 3490133)))) (node (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (lf 29139809902597) (lf 6912811079) (lf 15638012073)) (node (node (lf 1302673) (lf 1106016) (lf 1302673) (lf 1302673)) (lf 101716168335497) (lf 663631) (lf 2056419)) (node (node (lf 99516339626117) (lf 11543273516) (lf 99516339626117) (lf 99516339626117)) (lf 11879702697) (lf 5973286937) (lf 3195149)) (node (node (lf 10478164982626875768844) (lf 14227767363) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 138001260044443) (lf 15369789603) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 99135754527523827993837576) (lf 59930565189677)) (node (node (lf 82209907429036952849055752) (lf 10201096216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102815948431523) (lf 941365585509941392) (lf 16577781943)) (node (node (lf 3691241495) (lf 12080242740) (lf 3691241495) (lf 3691241495)) (lf 12148170899) (lf 14832853147) (lf 3227927)) (node (node (lf 253979) (lf 125357748158536) (lf 253979) (lf 253979)) (lf 4362559519) (lf 125909316706469) (lf 3473729))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (lf 30239724216359) (lf 876623) (lf 69826438324327)) (node (node (lf 10403094675) (lf 10469507100) (lf 10403094675) (lf 10403094675)) (lf 103915728511147) (lf 12544200349672429731908) (lf 8523833451)) (node (node (lf 119307280507029) (lf 12214599734) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447573) (lf 68725718491165) (lf 3522845)) (node (node (lf 53328528777241) (lf 14227865684) (lf 53328528777241) (lf 53328528777241)) (lf 175926222913568) (lf 108203214782563847118569510) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 12214255623) (lf 24740957921293) (lf 24740957921293)) (lf 8486322024707295297670) (lf 7315529805) (lf 1071986469257216176)) (node (node (lf 46732801187861) (lf 11274813480) (lf 46732801187861) (lf 46732801187861)) (lf 385063) (lf 5973270551) (lf 3187075)) (node (node (lf 32437539397651) (lf 12483280954) (lf 32437539397651) (lf 32437539397651)) (lf 9076626847213796245654) (lf 14966964382) (lf 3195179)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 128108608659657) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p1724139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec322874c97530da435484f8974f20942da4ba58d3a0ebc1b24ba38a5e187c03984509713165c2cc8a109057107c26185f10b220fdc27187ef10c21fec415850f06e21772410c5ef0c1a186c4fa8915044216441fb8263171220825d0c55109c12e7e34584e0973b0cac1a64b9b826a04c450e4b9984420cac1a84b978aa227ba5cac25906fd2d861fb8b608fe31e543f88b9386a22e4634984e0971f095c3ba4b8d959613825c5c8530b222e262ee885510592e1e20f85dc957b1bac412cabd10492d362938b4c970b2abc3a5474790961d1a3a6c2f512611c5638a874c97071c9c04e4b81949e05725bfc11d06cd2df6091836696f70eec4b3477b81220bca388c7110ef51c3e3878779166d2de625b809d0fce21343924b7784ea0dea5bac6a30d2e03741be4b73880e184c2e24b7182fa0a5a5b7c84b0ef12db6123836a96d717ec2e3417d82fa1de25b4c17d0fa51f7e3ef846490431fc44108b5496cf1dec421874896cb21143f84b63954e1dda5b0c5910b652d7e031891496bb18344fa4b5b8a5e1b4a5acc52303d6055a5abc61913892d562db868f09c52d4e30d891496a314841fb84e6969b077c5a64a79841e29e25a7c525169b018c0ae4b4b81f6138a5a4c5cb13e9201e137837a8fc3201c383c4650e0e1f825a3c09105e90b2e183820b05952d1640d874a968705f43a34b418f2e1e64387871110ae209437886890b692cfe1968a3e96772c941218b3a967b0ce41bf4b3b8552171c2e48493006e105a59cc5b50d121bb259bc5f304c60a3a59ac3a307421b9c0e681949667098c2fa8292966307ac51286ec965f03ec1aa425790c21fea127c24f001a095a596c09d07b62cae395883d0f612ca630a8b2784860aa239cc00702061bf442687388bff166c20485ff0b912c9612184150b912c8e33385a10bc92c86107834c963f08244284b1d863e02aa3edc11b09f11bfe37f87db08c92c6e196834c9633213c3804b178dae1bb20fdc32d06a628b437641f59096215a04fc1f5013e07ea58ac4c30a192c4e21f80b708752c46344868d143316dc50c834c8e2715443894b0f8d2e1b4a389c71306a61a3434986ef09ca2b2e42b87f390961fca389c7970f361c3c38988570fee2b2a586c1cb03ed2c2e08e836a96131a343774b07960602ac582c18907492c0e15d83a2960310242e24aff831a2a2a57ec59f0b8d2bee15f83a095f31f742324af7875a0e923aec7130eb929661a18a5895eb0afc1d44af383920e92578c6bd06f9068e1d181a307552bbe507875a85730b5c16d862905712bb635284f695d70e4c1b38365021a2822574c2ab040a0ab2572c52d15c92b9e52584e295cb045c0bb4ae38d7a1b4a570c2bf05d92b7e190823d05592b761a4834700352b6e11882a895b32a441ef4ad78b3617123acc8550eb12b561ef8a9106a92b4e19082ac95a31b5c32286ec944328842ee4acf8dba1bba566ca210b6d2b2e2728ac98d161bba563c6bb08492b16369867d0d76115422983e908492b0e34c85c695831a5c1d24abf9026162a554c2db15521bb255ec84310b12aee20485c8957309bc1a1837e956f0fa41f58450956b28642db4ab3904a210c3fa4ab18d3a0e02557c81b10b52ab625384a908a52aae3fc819f0ebf1c543af4aa990b21e164218784954f21544104255855a0aac1028254954b08bc1b24aa3867a0d92246c45308a2123420d4aa18e1e205254fc559033d2a36352859f151a13e254ec4c309c51d3e427874e953721543c14a9982222a2a54bc33f02120d9a535ca6b0fe12a56190891c9527184c3694a9194161eea3bfc84f0efd26864d0801a951f226c4e480aa951b042c00d4a8b89a2038a411c84b104525b64b6888500352a2642f8810950f1a9c2e44a858b3e1722541c5a50d552a0604e84650e4e213c3ee4a7f88ea15a253ec3f109f129ee35284e90b9129e630685c6944b28941ef4a778f8229d640d88188b831b2c2e084f894e70e54538c52d0da529be2c38a6d90a629ae42a881294d31eec1ef4a67867e04441b3482f909620ba3d4c7150f51299630a85c694c7154c0f2858690bf218442f4a61905e212c4324a5f86720df252ec4d10d55296e2b9858694b30d1400d4a5790ca1e8e42587a294ab2194529c84b0ffd294626786aa8f3b1c543ce4a4f8f2a211642a87448b5f1a54377884510c221422d5c5ab10ae1c3c3cb87f3069a16bc26f45ab8dde1bcc34685ad0b5629361a684df149728ac3cd4a498216134427b4a478aba1bba522c8450d291c5e04e80670e4a213438b4a4382460daa397c08d05e91c3604e870d0e5d29062ac8586947f086c1a64a3d83e602340664a3b844e0d3251cc20b04fd28de3068a32946b195412385c6946719542e34a3184420d32517c34f145b283c42b4a2b8e261fda514c32d069d289e17a82f1040e0b2a512c7bb144721544294a21903e287e430882a841321843cf417f8412169a0bec84b0f79020e0cf819b010605fc0be8a1d800e0274380884f0e4d1c1600387038e0a1c0a50dc5b514331e6450bc84310492856195834e8f871c543e14a1390aa1fc2508c00708ca1c0c42487de941f1c3c3cb4a0d8dba1bb2505c8550f292826117823f0035281e1c986d2940b0fdc26f4a03840e0b1c239c4730035280635c81390a3a143a4ffc5490ade161a4fec40909e9) (ReplayFast.packedGroup 6 0x213437e80068e3321243e4463383a216322b5c12d0a1d14ee4248718854714bc30f807308a905b621d850902d7095c3e740a78b0e01f655087fe80db06cc0d7853b0932159a018c06d138a00c428d89ee806322bc03681cb014e03144ca8633006201e403e800d02da05ac35688af0546259c1c0816504f90a8e35686b713f2059630186d28063265431986ad115e01b40b281c9039600c40b681f102d623d44f782a30ad60a8430583810a0f27e435b896680632654457806d02ca18cc34381c9018a074402a88d300ee00d40188821105625345dc80f311ea06dc4f785430e9a206c3a5881902b6141c2c3482b87260db2410c9950c6622bc0368165018a01dc01a81cb104225341c986ad16c6259c1b4833b1785208602a81d1132a18cc34388af00da059446980c500ee00dc35681cb177203cc07d88f513ce06a427d86a917661fee35c896682cb0314019816500ed18ce4f7806d018a22bc410807700fa00cc01a8633129a0e4c5754633818a22bc036882100fa234c0e581d100aa2bc43c189e700aa072403689c51042234c04f80c5115e01dc0198037039601f457887fb006200d4006863312ce2ecc1c686a70d520d041c084fb12fe096415082750a8617244fc89fb13ea107c56785f1171518ce0e480a703a204e40ad874b10361e6c1dd897f0e9a06dc27d83b10d4a1aa43508931075628ec163863316911d363cd885b0f8207442a181a913f61bcc1ef834d0c760c2c169874c8ff7074434e869b0d2e1aec35e89f912ce107c09c815b0e8621843fd850f0776130c4bf89e7074a06a427d482180da27140e580a7018a0154457816d02ca07c40b588f5140601e40068035006e2bac4a688210da61a6434d86bb0d7a172427c89f912ce27d44f380ff10552bae1b4833914b30cec504cbc312cd20864e28603141227e434d86bd09f2259c4f3841f01fe2082504c5ef122a2714457860d0c0627d44fc827d044216441c08967083e098c59985dd143e1dd2501c1f111ea05ac0b2816d0392072c151861b0ad727ec4da88af0ad6253457885590da61a6c27b89e701fe130c3f2c34f0f3f292c270456b94121b4a151c61b02d605b4587854300d607c40b2806d0392072c05380c5115e26d44ee82a30f3e125c2b4856b0a7613e436984190d3a1af4504865512ce0ee41dd8af312fd0a8e0b6816b13f6059403689c50392072c1518677064224c436988af136a1a6435d86bd1412171c4fc8967129a27d42f8832b044e19145a08a3a8f3f1f94235848f0f3d1f962b484bf08ea1e7e33f866b0d761b4a3bcc6dd0e4f156437744498fca1192036c99513f6015422486990d3a1a6c34b86ad0d761af44fc89670e4e24541318779006a00dc018806d13de234c09c81d10a3a027c0ad87430e96218440d879f0f82216c1ba861907be0eec346832b0b920c2c4bf86ed129a27d41d78baa8ef307240e580a7018a22bc4da807502ca07c40b580e300360eec4bf8af307560afc501836907711c9e224805500e6187c36088d30d7a259c34e88af136a1c9c1958333129a25fc3bc809e8e4f1af44b381390d5a1a5c34d869d0392072c0e888af136a1c9c4a68393141203940a987430e96218440d879f0f820dd41ef83bb04b20c2c4bf82a506c62bca504c69b0d3a038c50483688e4f04e40e481d10e4e279c3f880e501e613dc47a81a9074a2f0a3f8c34f149e054a393c0fb0a322ee2224c1cb115e26d4224806f0e4e259c52c8bb28e4f2f0c2248073013e112403988d3039601bc4da88af15ba2ecc4b381c90376074402a88ad1366276c4f78779129a0cac3c189e7027214745dc815b01ca03dc073874b1516206c00d87c103fa0f7c00383c30e02213c393809d062e24c41d88afa8f07148c07d8bb88ef30ebc5754449818a22bc3bc878312ce1fc403a8033006a00dc018844907322eec5e1c3bb12fd2eee19d83ad06d511263f888d313f6074402a89ef013e2f0428985290892279c2a8813902b61e543a589f510361f0442d83df0de60c2c1dd8bab108b0ec44bf47f18a5e2f0a3c1c1cb115e26d43c1806d02d62eea3c1c91503962d8c4a689fb06de1de406281d100aa22bc4698075006600d401b80310f06144c29489e713de03ec2a884c302ba2d94270478391a627ec4f7809f0376074430c879513ea08843f88783108a279a3c1c52301f615443c148458392074427e84f903521aa435083a505ea25fc1858ad916351fc64da89dd0c76193c32b84770fe203ec4f3856309f91fc645689db06aa2b543cb83190622212c42b86ed0dba2cb23cac6550b991e0e0ae88450fe11de648a81cb03a20154498878316c6253410d831307be1eec3de885510961e543bc8a3f06520a3412c838296c70e2452f4783922a24c418981d100aa259c3c185130a5e234c09c885382b62d0c1ef478392622dec4bf891512ce0c4c4fd81c9014e03140e888af178601d40068035006e18641ef87bb10aa1e0c3ca885316c627d42e4869f0d4e167416383aa96c7191410e82d9173a1bb4157894d0daa0cec1d54b378b2217cc59b8b630b692f0e0b58bc18c321b4a5dfc6bd16f52ef6430879f06e92eee52c837c977305745dbca4f069d2bc6194832b12ce0e345784bb586560dd25d9c37d053e0e0a5d8c4b308812b2e5d08acb0ddd2ebe27c86a906d52eb609c89669757)) (q (ReplayFast.packedGroup 6 0x12dc37f87e697ff25045ff4c23843a16d2610c0dd0295307e0f581dd11d930764ad8019001e005c4234c1b82fa0a3a60cc50d182f095c3a14c15821a210a5b5c59b16d5304e1c486d298230e2419c8364981f0fc42db4c0d81de04045084a558df629542844c0b8a8a153c2244c098e121f2c2104c0784c630162c885dc96ab17dc1fb8b5497df003c5f7499993320d4216dc05d03d20572098c4c70262036a03fc31500fe0b6a601c6031321300626384e097ff006400b800f10792ff600c8017001e210a5fdc0fb069d2fe619e823306c92fde39b874897eb006c5f9c33f021a0d9a5f8c737087d2fbe00c801712d92fb600c8017103521e600c887897cf097c12d8b889737096c108829296c7098c1ba4b078bfa166c57cc5c9158b171c249841695832d0c0ae472980fe12cc3944a39843a0a5a4dac55903ca066a4d8c1cd01c205324d6c6a109ed059e1538167054926a64d189cb113a287214fc25906ea04b40b9829f02e91cbe1d8872e934b0afc5ed801893430d245e38565031a005c37283a4933b134427a499994161e824c1c6e70a8125562ce86aa92770d241a3847092430cbc19887049207125c24984fa91171b9c44583a491c7164c52248c18d3a2b02453c349151517b629f86e70bda226e1a383a891271a8427c488f8d5213ea2f6c6e708e2222c1a483a88bd317a434c85ec9117064c2384879802e20da3b5c3e909f508ae3a587050ed61f7c321822a90e30bc4175864f0caa0064007825290db2624161800f13120afc1618017108506be1d881ae90c31864562485587622c1a0fdc6dd03f5213e35c8b628037227c00d484b9156212a424c86d1091211e440884690872224421483d90fa20f241bc89b134120c64538836903721c4418480f9146206a406c8af101d200e43a880c8fd721e440147b791261faa23bc89708ed010e02187b687d7014c1f5484d895228e22d3c0510b4d10962548424884712a421147e3912e1f8a210c4a107c6108223bc88f08ed006600c8476801f003c23b4017802e11da00dc9a50035212e4d8801a9093230400d484792aa006a421c983003520f649d801a906f26b400d483191c6006a40dc9a90035203e4da801a901b240c00d48039242006a3f5c99900351f8e4ce801a8f6f222c00d447188e2006a1f5c3eb00350fb61f6801a88d311a400d43e987d2006a1f7c3ef00351c2e3db870a8f6b1edc3da47918f6e1e423b9c7b70ee51d563db87548e471edc391471b8f6e1c6a232c80f08c90276407809c800f203c00347d7901e20323eac83d0fd51f4e42488368edf21243b7473f90921cfa39dc8490e751f2e42487ca8f8b213c57c4701909e1c0238fc84f0e3d1c96426872484071f14101477d8f8a1df23c3c7c50f0d1cce42587328ed3212c3e9469590aa1a52396c81b0e591ca640d87288ecf206c401476590361f5a398c8430e6102fe42180be8ec7210c418473790861f5239ac8610e69036e43080da8d2b211c34a44658fc61192101c76904051cd63b182028e671d9410147318ece080a06dc73501b51cb639b80da817f1cc405f47298e6602fa04ec72d01391c96392809c8e131ca404e40078e12001a385c70b000d10a628d8428835f11c40d74ac5955a2b125c4c04717352cee0078b3a960f0d0458347dd894a1f7255bc3e717112a361f78a8c891b2adc2464717808a1c5a5b1c51917cd2c0e1a08b02961b032c5864adf8c222b7a136c04904d90506023814084d30124134426b809209aa332c4a50cc912de24f84b688030f842004663894a198a2bec4a30af9100e1f0840287ff0f841ff4067808a019a032c04500c910860258420896b127c25a4a03895a280a563c6bd16c528e61f58ac6882f0fa420b4079809a01e203ac04d00e901de0268076897f129c25f414b809e052a0a6c04f0299169e1838a3884fb014413e427b80a209ea13fc05104fd10661f4841882ff0fbc0bf457f87de169a255c4ab0afd10961f5842488470fac211466b895a19aa03dc04d00f52fae2c885da97d32e7c3774be7898604e428643a7874e027258cc00716321cf2550c55d15411cae198832f043e1c121ebc72b07ad2f9609c83748e031c040034be385820bb23d5c8610f551bf6003822b0dfa21343b54be1931e088447f4a4590c2291218ec323063a02aa5efc18307392f7615f83a297b71b941d147038306001c38187508fbb119433187dd109e20ea5c8cb91069d2f663778bd7945a0d525eacb8d0ddd1e5e3cb80ab0682013c02883788f2f25cc3cb4bd38d4a1a8431c4bcf86820ec45e74bd186822f3e37282c307452f364598221119915ee2bd857715012f2e5a484de8ec3096415544298b0a10a428441ef813a07bc392884d0ec12f2632a823d0b992a8607f8aa096571b5c37743d987b21cae595809c874f20f439543a1874e1a8c1d04add844224aa0d7c53f178e06bc0478adc978f14f429f83a4978b25dc2b9897e97171b5c1958aa088370fa420d4b498d1e136c2db4b418c761732593c4c309c107d636b81f495f704b41c04aaf844e086c48747f78fee2abc3794af38dde1a2c26f4af18986143a575c59b0bc901be0378b26954307d41a74797910a02aa0fac79703ea1bba501c59b0b3a19aa410c22d057e0baa40cc32d06a51ffe30285e68f9313242b785088e9b02340f981b88e97) (ReplayFast.packedGroup 6 0x25fc36b885f0d762f1465a8d310f9a147445d838f0da51f364be86d710be32d418186b104ae182421386bb0b9e220c4b589710a1a142420e812d038610842c786a706fa1f34522838d071e1c34197833111fa25a445d831903d2008c3854d31860625f436b86090d76220c4b589710d26132426189750da60e341c788fd12d222ec1e5851d1a620d3410782210bfe25e2698c1eb0f36283c53a87bd10ae161c2c58c790dda11f441c4d2f92fe095c60985130a522f144ba84c30d6230e42864b5b872a2d6a667c591167b329410785b507032094379402f84c6253c12e826104b217d4259841f0a36220c4b58971025a0e040f58063199600bc21f87d90e2a057407b89350d7a0e2459e4381825a098c4a7825911761af41c78380989b18b4522402f84ba098421a85f5096612c420f851b0d6a220c4b5897103d604dc665802d07f200bc0ae89790e861d2412b8a1f0e221cdc3e48c4d15020c4c2cb891b0c1a176432a865d199d34b62b98575165933fe1078221126a33fc6524a858c1a2a12695c20f06d534a667985109a4f331c4bc4a7794ee162a692c7250e3a02125cac3f10b8929ae53584de8dc30ca45ca46df8dbe1b82691c22112f1348626185089a3f287c3e746e18dc22a0268ec68f0bb1346e08d84f9006e05da68cc68f0b71309e0798b4c981b0884613454f8a8a153c6064d178bd6081418442858be216441424d158b16204440e82570f3a1424349834e9a27107c2ec4a31865628c2688ca1309c10a163fe8801154e1cdc3b185b7087e0a142ee4d0f8bb220cc417876710ca14243458cb49a1b154c685c4c309c2142450987fc9a1328ac3d34ab39566137a61ac0fb1869341e0ee84e116ca055a682ca450f25340e301897a9a03105401d85cc99ff0444092896c99fb143460b815699f714744bb4cf9867a0e144034cf783be055a67ac5c70b9a1a6427986d299e71d9c4194b678bee018c14b8b6702b5205e39b881682fb05f414a4ce9878e25fa5d4c36917520cfc19e8ce899e3287c2ee4cef8b3617aa676c0630bea2dc65b883de99d725dc2898bc50b0d33a620a83e8940f187c5034ce783a205e23c1c1eb0f052e3607a855d171a323266ec39319b92b0625c849a804703dc56a83df00462b02163c307058d3396114835095cf008c0128ae699c72c744258ce1868e2f7258ec349031a0e92163c20b058d0c961928b1c99bf016450e4cdd8472336e19d83ad06c930d61108c350d221a3c573cae706a133660cd819f037e021c38f8b82986b088461a4cd78ec61e9266ac05701e20572669c339070e0dfa668c4c9099628422bcc50f0a22132c3828578999f0a5c220830b095e19fa666c343068a0fa22bcc7df0af21c22665c1370266287209dca810fbe15d4382813b1629332619a83370e01331e20485c9198b1a9427c4cc38a46029c4274a25944a1bca660c32917f532fe3a38814997b0ce41c483b306ce30441198c8e997728fc10d87990e222cca65cccaf0c8a32de50b88590dd932d635885730df532ce516834c883b1ac412b885f0a12107437d4cb181ca0dfc6528259192f083c1464c43848e0ecc6084b498a421544377885710461fcc42883f70bee2d4464b84c509be190c31e86930d0a131c5a484491886088c3854caf8c8a308a184c6bb0bd61794184827a992f0fdc2fb85b30d1e137a5a7c0f503ba2d3a262c4c50a96325c3774ca3898614642a886eb10a2215c42d82570fe629d42708ca301f62532656c247049608dc655c8d717e61faa654c8db023e211a609c6bd18252a7628c8a9c994f0ecc086836a994b0e2419c8368982b0ecc60a4b278a322c9a651c55109861ac42b98ba10a1a05442c34c9f8aa21bac42b87f31046327a650c76910ad30561c4833918220d9c01d82331829327e1c4833918220d9c10780e50b6a1a3c5d04c9d8a462e8264dca250ddd326619f86aa992f215c3f984de98f7272c63d4c9586262cc2649c59b1469324663c8c86991f047c086883685f70c0417d828e991b1b74523426d84da0a4a645c68f0bb932263ef85950e09321e1e48c8587962a02641c60519031afc2d182770bcd31fe10987009073188c540464b8c96119441c4c7d915a26cc5404c7b913a268c5404c798632079c1ef47e191da0ecc494413583b204d40ad45618fc2158263bc8ed021a047c00d4c7587ca0f8426f4c7380be0572638c2570a1d31be0f3870898db30cc0ad4c6b8b3e0fba634c29703fe0a52633c26d05293196048849a986730cc14a4c638cba18e2630c9d90032003c00b884a90f3272443c4c5f825a0df262ec3d507a62e0a62dc9210fbd31663828c2898af01740f3815c98ab011c022815a98a729d42c54c5187da0fbc3554c4f893e128c2c54c4d80ae00bc14b4c4b87ca0f842714c4983ae07140ab44838e4a2e0c3e38701098e138427184830801311e25284a30df531161f283e71489310e10a859516922912620c3f1008130f64848c3c987f09141b64c3d801e006400b880298770d9c102803b021a212a61cc12d158d30de30486d290f3003c43c4c358b6e20a4413879d14560d443498b4a98670964096838297fb26245fe4c318c3225ba5f6c00f17d930be35e896695bb086c56e4c2d82661c1220ec41d0cba1792615c21b15a930a61e483cb0e110a0e14183de984f16442f985b4984b))) (q (q (ReplayFast.packedGroup 6 0x2a04324831a8ec31d841ba4d5f83d60f7a6aec42d0e2d356e0f583df0f7a1d1c09c851d02b535662a885230f3d2b265118a130aa22b2464e4d5796120dd26aac5551aa7197c5404d378be234da6a8c61b0da5353e50b8748983307642ba8c1902b5097e2a385550f89096e12f825b1439353612b8510805f00bc4b44d099a120dd266bc6b70272147c20f8ce90a1e1a4c347837519ae1772674c6b7100a20043d4876306ea1a442ee402f805e33a44a74c97992e0daa6a5c1eb1a87148c2a885869a7733245c14d318d6e04e420f8af09a4f03a407c87009a471ef442b8cfb17f5345636d87c912f21bba09dc257143e1cdc50b813a99ff18543694cfd8a8e33ee36d86ee99d71bbc37684891923151c3ef4c738c762daa621c5f704420fdc5888b48986318343694bfb87be0f141e181ed15012f1635d816497031aec2fe86d294c30c640f683de92f721443478cf092f3288c3fe407d80fa16124b8c5750ade2a024b7c7630fe925b6072896b841e329248dc65d1969237607981dd11072e041aa482f86aa0d343f6c0f712410c065c187090e022484073834e82770fdc2f885910d6a107c5b085b70f922c4c2ec85dd0c8618f41148219060204ea3cfc0fb0f3e217442b879d0fe62e423cfc0fb16121bbc5fd868b0f3d1f3631e87de8e672484522462b87ee30d22d6c2590bc10a5611085bb162232da017c02f12ed05ae20485ff09fa083c0728354805f25a4417816b04b200bc45d8cfb0d7a25f4441896b12e207ac69885430a8e15443e6897501ca25fc5e286d70d620a5447e838d04ea33044bd896f083e16b4643865f0b2e32d453085e08b5b12cc02f858b1022205412b87690a1210f426083f109f50a564bf8bc5105e25f469885470f9a03942a889750ab2237401788bb03d605ac12c8cfb110625ac4b8896d0b1618ac64887bb0f7a288c5b78b1707920f2c5408319096602dc4b7828d052a14a430c820f0b5a349a315c4af12fa1b5c12c888312e21ccc58b8b3110a2215c185831106320c4c42f8823123632d41e5865d0cbe18ac386897b0fda09dc30184b70cfe19544bc85f719fe16d2399c97d0dae220c4b589710c46190431e86250c5232d448d897910d2219462187c3126a31e407380f718521c1449082130e6525b636b8811103a204c42f87c3144625b465a482f92fa155469847cd82d6096401788bb19f61af44be888312d625c43e688fd071a09d44bd86b5186225d4660896f083e25a44bf8bc503d61b5c4178c7319d6201440e885d10d214442c58b170df604dc259862307922a02675c02f117607ac67d871502ba055c21c812d158e345449a482f8dae20d4416882f0f861c54511886507be057458b86fb07920f2c05a883898e7107c35a85dd0bbe1a3c2cb86610a1233f440281370e2a31cc5404cc18c3e2fba618cd3b12f91f364bf87cd12d12fbe29486d28e570d54395834e9597130c442c55115951f362b986b112fa1b5c01788bb19f6220c4b5897103d6350c698815d0aa2018c4ba896f0c3214a46098935110a1e4c507885f0f9a1ef437d897b0cbe32420b5c02f117633ec35e897d110625ac4b88cc111fa30c41c486cf0d9a25a449a81eb1a6225fc5e285430aaa151c2a886d70d6225d40b58d43110a1e4c507885f0f7a215c5f7488582ba018c4b7888506aa33ac6914d438dae1d0c3a2874710be288c3de8bef8df625b658b8623192105ae44280e501ce03dc27e8aed09ee0fc426084d1099e25b44b7842300c617ac4bd85f5083e14240b5843e92db25cc441896b12e2102c202896d17de07f43108a1099d710241aa815d041e01542ff842508a130c64be8c3119d625d469dc5511a6300bc45d8cfb12fa25a44bf8bc503d61b5c537ca6f0ddd30c64b48c3112fa180c4bd86b5005e22ec0f585ef198223f467d86bd110625ac4b88063083e2bec3ec880510ba11043e484b3096218344bf8979162e0f241e5863d15012bee38a8afb02b533ae66088fd005e22ec67d86bd110a1b4c294896f0846018c69d86a706520ce41a283430bd624d4698897b0bea107c4b481eb177203946a1888f0a8633aa6a1c3f1082a10fc4bc87d919fe34f63ce834c998300bc45d8cfb0d7a25f41c6861b0da625a40f58d3d126a33044ba8ceb0a86350c6988d49868a0dea698cd3106f5350e6a18d45111e0dea675c97d12fe1b5c6758d4794da1bba6a2c03300760aa26a1c037007e0aa2660c4c301f62e843fc837b0f3a330269ec38d1a79350630a823d054934fe0ef8a409a7b0ce469dc6bd06f5344668888129a0729d4413402f92fa00bc29689750a5e25bc67d8d029a7303440a04d37883e1102681c4c312ee15444bf8bc50dae1ac4377885110ae216c12b87f3106729d421484de805f1af41c786d3005e340a03ec07d0a1100be35a86bd071e1b4c2f78977029e33ec1b7897d110625ac4b886190c3618344b4897f178a25bc47e89790dae107c5a4859112ea20cc2ee802f0a86156469b88dd0982045c28484fd07e20a12017c41f0dae1ad4377885110b6095c53a8511005e161269bc5430ab213dc08b88dc906720b44198a230ece2c5c3e485110a1218f432187df0386132c69ac73f028133ee35e851319f625dc36986190a3625ba699c6bd02c934c61a1896c99f70e3c67d88ba9a5f150c37747cd8c1234bc49a897712fa) (ReplayFast.packedGroup 6 0x17c42ee4a798272147467b47a5941e215c34c86150b8e18ec4fd85590de5189e4fd82d5129a245447a89ef0c4e2652387c37519d21e9428787631915189e2ac8c2f0d7627e4131832b13b622b44d986ad0d3207941e283bb07861c3c1ba813d0c4e0c641ef8a250f7618ec5058a31069a29e44fa4627874e1c345c18753177a1e6c507875d10ae1bcc3778cfb0c4e0614224848b03392ef61a7834d01fa31fa387c7a10412282c3dc834f069a0f7c07e80eb04260c6450e42d58d8627ec38788f513de1aec4fc8c2f0d3a1a642ac8e0112620b541b48bbd0c7619144fa8241046e183448a880d1602098c70189c51bf2107c28d85f5132a33cc0f2831319352ef634e86ad185e23d44f7870f1c0224c416a8369041e156435d89f90d360e044fa8241046e245440682631c0613e46fc8409138a107c28d85f519d21bcc28788510d262ef2701c5290a5a32de4e28a019bea234a1c0c6bb13f230bc34d838107e213e4294852d138a234c20f8195103e32dc12b868b14010e062c883810b710b56072811d11a604e428e81df0ab2055c3a287470eb2288c3de819f132a357c16a86f29c0330bc1d68d0397862652387c8f513de1a744fd870f1262340c53383651a9f08cc4064d038ab222bc42686bb13f230bc356869b0d3a1b1c1c986c9072a265448a88d303ca098c09c851d1bea27146a789f50b2217cc6ab815702b6039402a84f906d6114c1f8820f095e16dc681858c9aaf1d0c3a282091446355a6a7c699048e2aea387c8f513de22bc42686bb13f230bc34c8d4f0d8e0e4c3648395132a245446981e5062604e428e8df510a61c3c4e2805513ea2aec58085c308a1353e4fd89ef11ea1aec4fc8c2f0d3a299c1b38365101a039408e820f046e08bc46989f5122a04e428e81df0b2219142f981571a9e16d2387c39307be24543de821d0e1d37d61318df49bff18ec3794df78d7627e420f8c2f06561ab43638397122a098c2fa8df70f26283c50f88570bba1a243774dfd945a1bca6fdc3f9045216da6fccc2f0d3604b409c88d3021605d427c8177018a102403c4df78d3228fc1a68931041e19442e34df58bea335a6f9c51f176e055a6f8ccd704b2031a6f7c9dd0032005c406488b8a4627ec171c5510f3d0b761c98bf3154a36bc40641958b2217c42da408b8116002c01f803505c20b7417183a5019a126c0d08194802b0d2400a800b1115347612b8a1f1a3a143a6f6c2750d7e33ba037c61700dd032e065849a99df1804677442380a6108a063c0c700ee0aa26f5c34104e60dea6edc00d0066351401e82ad0b920c142cd827e9bb3186c1208ddb063e376430d80770142031c13f8ac58b3e2b145424c058be23012667c5f1199d37a652e8c509bcf08fc65280330559379625981ed0b19378e5408de18966162a6efc3b1031a06da5c3c5f10b222e1a6eec57119d5376e30d86bb04822dac2cd866d0846179218fc2ad05520c7c33b8afd04fd37660198037150f2a1c1b44dd787ea0fe45084dd58dae1bea6e9c8ef023e203a6e8c3af1b6d1ade35b841f027234a42ec4dcf89a2373435483689b9b08bc11f83ec9b8f15640f28dc695e7284c5118af29b832c9420a8dc10b3a372e2b28563001d36de6db86ec883313e427b849108313726027805106fd371e2c68a6d0de537162f8859107ee1fcc4118b510b6e0394107836899e71ad4344868b0bba33cc2874dc3854a00d415548078686201a6e0cb2502421a9427d4dbf89a2037427d4dbd9916143a6ddc3f114262d2a0e6c41d1321038607081cc9b73090c1564d1183ca154c6884db78dba00ba6dac22f047e2032552c33d154936be08f8dae9b670ebc1b34db181ea15743fb84e0901f203c08688ee9b5f08fc4154dab8a2a36ac65240b7816e1c5a20dc67f089e124c20d4dad89ee13d408883e88dd7095c58a44db8dd6215c41185b909b616ba688cd110b0d36ae0728aca9b5323d45c6802e9b4f0ecc1b64da59b4a146428e89de9b4b232428a88ca9b37119c25384a91b36112a6d1c61f00e60ab26d0c1eb1b0d07360e6814a9b3f03dc02c815c9b3b15443774d9b806e106a6ccc79b141e28ac42b8be89b1b157459343eb86860faa315c5250bee18aa57bc00b002a094a063c2a5018e0aa22f3c0ff01e62322222c60b0da6179c13a85e30bd6014c2228d8c8bc7178c6c545e784ea182c57b85e69b2f15cc6cac1e51b271b5c6c8c55914dd363e36b87269b1b19c41554d8b84ea36263058bed8bd62bde353837a888b11142114ab186762bda474c8e917d90de655883789a1f107c358851b0ae6343c344868f14a9361e031852702b936163738c60954708dc5514d839232086c47d4be38c9e2f8a6c0c3b3148535fe110833101ce0d422b8c6d90c7a1bb22a4c5490ae2161a644c593191135f65d38ad099f7153467d47cd86aa0d3407580fd0d1a0cbc58487050dda15342af87cc9af7089c322834d0d1a1bb26bcc4850e971d2c3e383fe9aef05e40e58176956b13dc27a80e507e22ad41aa4d7585f216342c380bd038e1c226b9c3c30e1135c6075834e9adf0d3434885b69adb08643824c938bf6324a6b5c6670b42179a6b4c321168d359e05b80b30b15359664585089ac31e84511878987860f1438687250f1235842a3855508920c6c6b1c6d90c821bb26b0c7250f121bbc37986d90db6)) (q (ReplayFast.packedGroup 6 0x25342c885b7044e0c8449842d58d7627e4617807913ea17c466b825902ce245405b861b0551068e00586bd0d36046c03583971a3605366bb814c82cf01e44fa8143129a1aec4fc8591002a30bc356869b04c617cc1108e0302ce234c08d84f907e2102c2db89c5103e107c50f8c0482cf30bc35d89f902862534701826300f227d419580150d5a1a6c09c8df506ea27143d0840b141613e40728b98828702dc00a86bb13f230bc34d869d024a0da414f86c9072a245427c88d30816068a05bc69b002a00fc01d86c109f101e600a86bb13f230bc34d841500f2090c01d89151c0613e203cc015082a1aec4fc8c2f0d361a641a985c9138a1854362891509f2046c50040158d7627e461786ad0d361a6400a80b7122a098c0b3814313ea0b544a6832b1c060d4c4e2841f1bea17d4469811709f213dc4f784910ac6146c6f7870f025a19342e386c715ca05d4062807886a71a643098aba85ab050c4fa8167016e245400a86bb13f230bc34e869902460da43638395157632da0d1cdf51389050e0b380b7122a005435d89f9185e1a6c34e814311a614b408b84f907e2068c4a6839506d1068e2f985910656088450c41438d7627e405b89150be6164461782630d5a1a6c09c8e0302862534195822106ea1e845058aa7173216dc0728a7c8287059c05b8915002a1a746c08931043a050a0b3c6bb13f230bc05b891504c6005426a88af0d5a1a5c34d869d02ce068c4fa85910be60b5446981391bea380c1a98233076636b440685630aca37bc4ca83bb005e06341c0c2c307510d4e48a89f5041e22b44d9894d04a60cac0fe83750f42282c5538b991afe16dc2da80f71af10b5635d89f9016e24540d189f50be616440b3820f185e098c00a819909aa1ab434d814f0a5a045c27c83f10b6e207c41482090f3a1df41a982d505250d4e11983b3072a2fcc40642d593ea245445689b3129a094c1958b9903fa0dd4068820d80421ce20d1c1670d7627e461780b7122a098c00a86ad0d3608d4123880d129a043c1958e0313f613e427b89ef092210242a18563138a37bc20f8df50bea146c469870f1bee37e20b3c0b7122a22bc42686bb13f230bc0b381a311a637d470189c50c2610242258451019201d20d1c16712621aec4fc8c2f016e245413180150d5a1a6c296811709f213dc4f784910812150c2b189fb138a37bc20f85f50a36068c4a6832b0e1e32ec6fb812d00aa2b920d1c52d002a27bc34d811709f210244e2851b016e245435d89f90bea107c61782630d5a1a7411b8395101a37e41b383af12fe0ccc38741679262083c4fa8143816e245435d89f9185e27ec3228b370626265205bc69b028602dc213835302ce15e400a810f101a081c0d141678af200540a180b7084e0b5446986bb13f227d42f88c2f0d5a1a7434c83810246043c4a6880d0656335c0fe825904ce083415f8931044e059a2bccd03185d0e0600a8143016e109c16a88d30d7627e44fa85f1185e1a6c20c86c50d9237c21a9c6c108310b5634d852d022e10620b3c94d0be2107c2c889db115a26cc072811706a6234c3c9879b0f3204e428f8257168a285c0ac81951bf6017c31f86470af102de00a8c2f016e043c4068167040e340c0d1c6970d3a068a0b3cc2f002a02dc08b88d30272050c4fa8123129a0cac087880d01ca1ab434e869913de14744ca81eb02ae0eec3a18745005e0824505837506a20964113820d057e24c205bc9c50a52050c4fa80150d3613dc0b3829f129a27ec4f78543138a30bc3568995016e089c49883210d86187c6d182a5055a234c12c8055027214740f58d5702b50a7e34e839306d1059e0a189f5002a1a6c4e2852909ee27ec4f78543041e265405b894d047224c43228380816f271430f8529115e30bc356832b016e0d341cb80730f262b944308209025a1d8205bc32b0502276c46981390a3a07ac1a6879b168a29d41e2815702b616341e180f7016d050e30a80150d7627e44ed88ad136630bc3568699028603940918117021e2534469880d065604e40fe82311576271420f851f069e37cc3c9879b037a082412b8b4506ea143c0ac82670996017c66f414393de1b0430a80150d7627e44ed88ad136630bc356869b0d3213e427b84910812150c2b189c513f637bc20f86210c9a171c1078241047a2534498832b0a36265468a834d0f36283c53a8857078a379437986491a460c3c5404015915e21344ee89db115a26cc61786bb0d7a1ab434d869911ea27bc16a894d0656189c14081670c361e94296839709f213dc2488543132a27ec2b481e508ea2ef44e284190a3619ac038803102ea00540a1880d0462171c31d86771b8e289415284b31ac20a7a00ac39702ea27ec30d8c2f129a0cac45789dd0d7a1ab434c8325029a00542e382a50c760a7c58f86f2802b25344fd88af041e08f41a683b9002a283c4bf8857159d00c601881f68cd705e418f81771aee170c586832503ee19fc050866a977b01cc0bc8bb788a62c340bb47a5985e253419588d301e62edc53c41678c4e30bc16a894d11ea03940b3828113de276c45689b3132a07941aa879b141e1d7442b89fb153e2b54057878882cf083c0728627185e0b544a6832b11ea27bc35d89f90d5a0d3c3c9879b143e2d143d289f5044e24c453c88d3072e164430d83211b46059c4e28259083e) (ReplayFast.packedGroup 6 0x4ec4a6813f122a083c1c9829f01ca27ec09c84c3034623d45d28bc2827f27ec09f88f5091a30bc032801513ce146409c84c307b104fe2468c2f0d7627e4032814313ea1a64107813f0b920fc4131813b129a00544f385190272130c356869d06661b0c1b24333875e25fc1998d0909c51236107813f0d32050c4fa85c70c76019409d894d002a279c34e80e501ea0dac47a83b3075e26544fd893112fe0c4c36e8b3113dd0f660d189948287087449886c30285068e2ae8d06828704ec4a6820f002a279c032851909861a741b283b3075a36a44fd413f80ca1aec4fc8c2f0bde186c48a826319ae2d5a09dc065002a279c44589ee80cb1a640d1894d02762454032820f0442086c4fa8a371261019635d89f9185e04ec48a8263027e050c61781a3129a0cac032813f132a02cc182cad90699019609f813b122a1aec4fc848d0bea26546178263002a279c0d1894d0656276c45683c3078a1c2429d80650287050c1464065898601940108ae70a2a27ba09fc13b122a265461789db115a04fc1888319078a1c3209fcc2f0d7627e40d1894d065600544f3834d0f260be424684c30d5a210409f85d1189a199209fcc2f0d5a068c4a6832b0d7627e400a89e7069a1e4c261813f0b2e291436c89fa827f30bc35681a3129a0cac35d89f902762454131801513ce0d343c9820906ea04fc3cd8a2b143e12342f989f5060a130c4ed89b30d32174c52285e109fe0f642e283f109be302c4f743d985f2276c456865513f624c436e8313062a0f622e9cc2f0d7627e40d1894d065600544f3834d0f26283c42b879b1456095c24684c313b626cc35686890ba627bc28a87c91816112426f84850de227ea246c6bb13f230bc09d891504c600544f381a3129a0cac26189db115a26cc356848d069a1e4c3cc8209143e1c441ba829305f204fc09e80b50e121c3442086270b32165c38286650042177c27f8ae68c4f287c52285db0c5a1992182c8d3002a279c35d89f90d5a1b14363860d0c320c12246c6bb13f230bc09d891504c60a3c0a1c777141630bc0d18b9d129904ee61781a3129a0cac4698015115e213409d89c513de14bc0398ba307e20e5c4f384c3115e145443089fb1b4615441078a4c827727ec09d89f5002a234c30d84270286090c118880d041e279c28b86bb13f2107c0d1894d098630bc3568699173a1e4c3cd8a0f1456095c42b850f025a12341f885c50c7627bc00a89e709861a6c34e855117421bc407280ff0dba038c47a818d005d123600a88d30c36109c09d89f50286083c0d1894d185e2e743cd8a2b13ce145c2618b9709bd050e1cb86bb0d7a050c0b3413b802a279c0d1894d0d7627e44ed88ad136627ec4f783f70a2e130c2a884df0fde04ec3fa430593ea09944e241a383462d5c35d89f9060a083c0d186c111a60e5400a89e70d5a09945ae430583462d7435d89f9185e1a7400a89e711a60e540d1836901ca186c48a82630bde1ab45ab82a78b22130c20f851707ee17744b784e283471b044698395002a22bc42686bb13f230bc34e81a3054e0da41b280e5022a046447a8627091a265403983051229189e00a89e709861a642e485c707e218ec4fd855d0fee1392182c9f5060a087449883ad17850a9e0d188d30d820054457884d0d7627e4617820f054e27d44ca863f122a191c084803b13ea17cc1318591041e123402a82930eee2a9c40682330c4d191e46983950d7627e4617869d060a0d9a31fc23f00e61232182c3051785189e4fd8579995e24c2182c3ad13f624c43228313166d0a9e10781a311a60e54360801513ce22bc42686bb13f230bc356869d048208dc1258247122a20344988263132a04241898367054e07441ef8bbf0f7a00bc5b783af051a01545db42a7872a0a9c104817902ea0154096828d06ea1ddc1dd8a23005e0ebc47a89fb0aba2c22153c7750f720a341ef805519cd068e46983950d8200544f384c30d7627e461786ad138a107c28b81a3041e09944fa8241046e092c1238915101a24c413185f502122654189828f0eea2dbc12b87bd0a1e0f7c09681d102e9099628b841f098616442f883f70b6e207c41382570eca28ac287843f09c604b402a80e502ed068e00a89e7138a145c35d89f9083e0e542618c2f0d5a1a741b480e50232059c4fa85f107ee138c3f787f5143e1cdc602843f04b2098c02a82a91229059e34c8af8828700340358b29055a0c1413f4135891a02de08c823f06d101e629681a2802b059c48a8143129a02dc03c89f5002a007435d89f913b622b44d98c2f0d5a0a9c28986c50d9214a429689c511a627bc20f85f119ae04e412c826704ca0aa402a82d50af21d0c0ac813501ce28722bcc2570a22143c0e3862685ab12cc0f4844117ee056a153c167122a01e44fa8015003a22bc42686bb13f230bc35681a311a60a9c0728121007a00cc47a82d504ae15e44e2861f08a115e609c89db115a26cc20f85f10a3e335c13382650a22143c0e384c909961c044048b830afa12cc02f8a7917ee110216ac74314f227ba153cc2f002a059c48a81a311a604e405b807913ea007435d89f913b622b44d986ad0d3613e41f8840b006e271420f85f10a3e335c12c826704ca0b5436382a7132a15e440f882704ae1d942878b13078a189e2658a1c8af31aec4fc807913ea17c40b389150286)))) (q (q (q (ReplayFast.packedGroup 6 0xec447481e517490d4e1d6844684ff18ec236890904fe19544b789d1139a27744c48353162e214450f8259078e256c13a86bd071a27542e1c6af085227246608b871371111e1e0897286a70c8430d89dd1312339c35e838d19ae370c1168d490fc50c7e36b89dc84ff09fc48442a5862e2a0213fc2a513b22624665846f08ce196c4ee861b15d6225c05485c3128209045d9827f001a0cf45428369088e0c7c12080a3139a10a44e48353023a01da223c24119fe0c7c279844702d23762575c4a9095a1aec5754bb38482186c1378677055a379c4e68cd10fc5170e23784670cb6277430d863b162e19dc42e89cd0e2a170c1568cf3078e256c13787e300d600dc46385c903d61a9c35e805519fe144c0ad812d176533ce4ee8cd119cf0f1c4ad4cd18016277405186bd19fe10a44e48a190a5a01da2e1c63b162e21743ce885104ae12a4253820f040a0a6c12185c3173a1f8c227895b137209d435e834513aa33fc35785130ae6107c62f8510854b18ec237846713b2196c1528cd1041e08c412082430fc625044ee8b1710ba1e745ce895b071a3522668c46f08ce196c4c486110cee3342152c6770d361a6430884a90146129c00a86c30d82273403782ab054a10a411885c313921f8c22584f9021601da671c7c5061e0c5c5c14cdf8c0e11ea66bc38d054900ce0b4803300e9328e4ee86d7095202a4253890904f630444a082210dda215c41185b50b7217dc1f889b9089614a429789c91946231a668c2a519970e3465dc95b078e2772532c59f0462299265bcbef0845312e2a88a2495eb0e4c552489b8386055a2e8c89b0762004c15f85d10742062418e865705e1226e1d88013001a2bd415f85d10032226c0c48c4b0026003457a864f00312ce63cc8a0f142e215c59c47ff8d761ffa653ca4f02ad326e41185b4991f31d4077870096332c6469c45d18026003457a83b101221742645c5650935113622a844d0c1204fa63fc347057e0ec41d14821868e31f415f8013001a2bd41d885d1074202440c4831d104221c6178865710e131f61198d80989b25841e3898e98970c741784c4986aa2b5450781db03da07ac42b88bf10d6231446988cd079229f2617c40b024213e260ec24d006a1152600c0f303ba2b525fbc52f08452efe34086ec976f01845d84a7f9416288c584834e88d711ac53f4ba587be0d541a6831918522e8e07e892095eb0ec40c886e712762bd24fec52913f92e660748c009727191410e8aa896e719243ef4b61811e0bd2181c3030df52d5e0f4805d02b52cee031895685db083c32782ec966f284c5c9489b8dca226a594c64d0b8d2c7e2b2856318392c4e3738ae783220e92572c51b0ae618f4540805f0966162c408881510be1da465a8d370fb908ae110822a95b327d41e389608117267c4e388990442022c3f689e70f760f241e58c790e1229f442e89758f3a20ba045c2210b520a040f5814f133e271c44c868d0daa1b7436c86db069a25d43cd8a0f0eba1ef442b8d5f18f20c2c1888313124e022c5408acb8c86179e2aa86f281170d2c0dd83c5037e25741a085e711d60ec45e783a3074a064443c808b0cae2d1a045c2bf15ee022c41b45e78ab2179c0cd408b85762a3c16188790976022a53ec6d70ae22c5c3778a558c86151c54047ed9416288c1aa834d0fda3772526c55d0986145c5ea4a3998a211cc23886e8946b04546d94a198c322fba500c21f04261c124d2c6530c9a31824ccc4f71b9610624c1c5f7147125c61d883a492df195c3278c60911706440db48618586193c3338638909b154c07f84c30a2a1f92413c1911305202635285c48fef33142e247e7960210242958cc4834703d40d142d580be0b52098c0e90261111635f844488f712a425685e88853154436b86ef10a2217c65a851504ae130c358857310ae1fcc26f885b14ea10a41818b150386129402385870b0a02ec23d8b788f4f1f9c25b44839896120a387c6b90e1d0c7e308831e8f4b313c6ba42658d6a099216ac52705a91d2e1f08dd68d6f147c35b4729894634b2364c4a312e1096e024825a8d8f011c665457b894615ea362c6b114a919ae35a8d1c8c8f1454565463f87c21d2a316c3b119c5189e1f28cd08bc3276c63e45d383c61ca22e8c347134901be0378b3a8063031401844c58cae35a219bc6db098904c619b813089ff17c45b0448d9b362ab2222c38d088910961cb8da287b30cfc65343338ca62dca16ec123191d099e3728d848287014c426413f80a6109209dc3b1037206cc047818d101902ce4ee800f1bdd0196105827c802b26540a180b300ca30bc35d89f9027200544f3813b04c61ab407a88f501ca04fc4a6869d177e00bc1d786c306cd05660f589ee82871ab4617801513ce019409c813b0d7627e40598263027e253428c89db115a26cc34c814306ea0f0c1e281590e921c441338293051a17bc2f9831313ea28d4498426780ba099a0acc15918ae099e02b8d3a828730bc032801513ce04e43d38b4516b227ba09fc32b01f626641ba40b3985e019409d801513ce146409c84c30d7627e44ed86ad122a04fc4a6832b01f60d443c9879b0412095c5a28375109e34c40ab81591892099c0598ae70e2d04fe6178065002a279c28c8139098604fc47a80f5034627ea09fc2dd075e2f0a09dc995002a279c61780650a32) (ReplayFast.packedGroup 6 0x268200cc03300311e5e0198796863b00cc18e485580662152055c03301551086358814f06960e6448a8421005e1b3435889fb132a22bc35689ef1ab2279c3e589f50b3619542e28b6b082a08d44068ccd14b91f2e0f586b113b626cc456868104422c6c1828a0f06220c6442b83bf0dda1bbc2b88a54884300cc36686cf0d62053c1a5839906de2454457834110aa02b421089c500c60e6c35889fb132a276c4d988ad0d021a1c35689ef03d635642938bb913ce03943e589f504421fb4182874510c30c440ad81c316591f2e2cd86550fee2184528840f01651086019814f06960e6435888af10aa0e6c1b784211229142e6ac89e6884302b436684270b9e1ac44fd899513b626cc45686850d021a1c4f781eb0a3a35644f389d513ea08841a687ed060a283c3fe831110ae377459687290f96070c210850a93ab166c32a8b0093a3286c1a644138cb2104a4e6c6b912a12726090841109f9104e20985cc937303ec5ac499b89ea00f427b49898c36170a4b9c60b0b8507d60fa834c8b431684372886092b71c441494941841e31ca492c341005d242632a892e91d319545b548c78d021bde37b8a6e860b1a1c18247a78e4a225c3d3858a912f161c23e858a912b279447985650ac6318222dc6830d0e116422d8701056e080a351c60b0d760e5c53845c3871a2b8a256c3f309bd129e10c830080c308fc030449d8a52331a23dc41f0a1111be04781b688db0ecc18f44678ae62c521a9cba306a90c7e08a84fe84f7150c595417f823a0e542968a7317521704054c2370496028e26883ec80c304641b6403380c200cc463838f04f500ce05180331211028e03089dd143a2622019c06113ba26240548989139a07ac01984a7095a0184366867f061627744ec86d7014627444cd8895093a08843f68a6880c3262405189d10066129c25680610c3619fc190892513b227344ee8ad1078e0f04428895b005e287c35e86a3068227541bd82590b85018603089d882fb0fdc2618573083e0a1428440619976242435e831f02fa25044e689dd00c226e430c8bef08522722030c9dd139a028c4e882211336225424e85f7188627242b9851b02fe231c29686d30c06275420f8d0f0cbe198423d846716e229bc030835288cf15cc358899b112a1274236846f08ce07440f681e503b623a453e811710a205d412b848d825a144223dc57306320d4c1ee8a6e86a7266c44a849d0a8e1554642417f8a3615cc2fb82211336225424e806303d62dc453783c907960c642a3855518522b9459c882e82fb0c7c35e890901462744019899b112a127425384ad06a626e42fb817f0c0611ec33f8259061627345a489c914e6231c031817d1abd0d4e18f86bd014618645f7848d16b627344e48513118e27742a881eb064f15cc537417f8146274448489d50be6164418f8cb913ba249418f86bd1212028c4e8899b112a12744e68b4913920d4c0bf40a992820e2467340a392e6028c01984a7095a183433f80a9112e0c9c16689d913ba1b5c4c489cd06162bac4ea85a9133612741e3895b071e231c6af8b310f721eec42f8a230dde151c2aa8cb50cbe192a4b9c0a30066129c256860d0cfe02a444b8327059a24244ec89dd0dae26244e6830b15d627542d4899b093a0f1c4ad86bd0da6144c21489c917de14b44dc88c70ae617d40f58b311a1e29bc24486230a8e192a44bc4ad094e00cc306898913b219fc190892513ba273418584291392225c4b98a1d871a339a4b9c5730dae266c44a849d0da63304289852d1372231c0f58d5f166229bc1e483cb0f821904324854714ea378a44bc98913ba1af467346a384ea337a32dc21b06a913fe19c838706cd12a61898d5e888f07b4386441b84762d8213fc23b007300e417a40359bf61ce2019c27f0c7611b401989d10caa269401a827b92b627741e38988806b249418f8989062627344ee8035068209ec1c4846d08de119c58b8b3110ba231c3e18a3507be0794474427b8626266c44a849d1282086c58b8aa910ba1f0c3ce83c907be0d341aa83cb03da0cbc1988027143900d64ee8447131100ce23784670b52196c2d4827f050218ec44b84a908da02a405184a7095a25bc4b989dd0dae13fc4ea86030d76179423d858f0d4e168c13d8677139a328c01a838918261a8c12283670bee0fbc01989b90222106a01ac20f0b520a0425484a704a62c5c01a803f10ae113c41189b90bee16d2351c6a7112e30441c48c13048a0d9c28983ef139a044464f89c889ff18ec4ee85f30b221abc351869d0d7a256c13184ff155a26e46fa841f118e17744168aa7181a06544a0820f16152ab614084a9094e18642948abd08962ab41f880550b6620a43be8a2112820e545bf4a2184420a4a27fc5a90c76272427f8b75137113fe2c8841f144213fa5bac6190d821232351c5f313ba1b5c1408b751282262435189b90c322d6c46389cd03d62af44e48523193e15444ad857319852af625480a3094e14a42258aad081601d2351c9dd13122dd44a085cf0dae16a455e89c919ce05fe44b846f18220ce41c486a302fe09141198a6707da1aaa55ec9cd0aa22af427f4b7593ba1f8e606882310ae2c5a351c6a318220e24122823306ce2dd43f1497388da25bc31d89dd139a266c44a849d08da11bc2338b1710ba1f0c3ce898906a625041108b1b005e)) (q (ReplayFast.packedGroup 6 0x19c64f288f30ae6348a020c52d17ee14bc1c7851300821c4c33889451a622532389c99516422632338c6bf0ce222b44d989db13de24544e289e7098627ec2a88c4313ea166c2fe85e515b619b45b58ad7041e0fc401f84df049a1fe41d8879d1a0519c635f8671137a27b436b860315b634b451389288ce319c436b8713085234bc4938a2787620f72389c429121519c635f891307ba0cde1a083b101aa24ba020c52d17ee14bc1c786bf0082253445689b313b622bc4f78915138a279c4fd8c4313ea166c2fe8adb0bca19b45b58ad7041e0fc401f8713199a09340728161197501065fb852f0d7e01044a2890d137a26344f686d70c062b6c6968929066e1a9c1a283410bca006c33386710cda19a40478a26866f1afc5fb860315b61b5c29689df0a5e26f444e89a3071e173c2898dc902c234dc4f482210bee0fdc14a83370c7a190c69c8d3b07920df41bd857b028e09e405680aa9a770c0c3ee86fa9a7321a4431879d154e35ba69bc6030caa2dac56b82490036041c65d4d2d8c0624344a282cd1a2227a42cd8d2c808314b40208d31928610a44a540418a5a0104590c98b0852264a419c4c310c6219c50987671065010629680410dd7242c2148912808301041eec3c1005d05860b0837c80830e3c296852f0a26010437589c3125e00cc35f8a8f00da212c047801d13ca130c4eb88a90ae60d046e4851307920f2c1be837b025a051c0b0825904f22c540dc80ab100a1ff412b8543015a1df450988110b0e2e0c27084df191e16141ee821308660a3a547c1070226212a375c3410d7e03562b989af1152275c4f280d50f72095c62f8b1481ab0c4c2b983df03da0df406a812d0dd501062968bf70a5e1b5c2148d2f124e00cc020816f820e044c41b4041806614b42148899133e271c36b8341071e1afc0368837003a023c1be837b028e05840b18279151e06e40568543178e30a4377856712422174248879d16420102036c341028a0634071816f00d934be4dd86bf059a34444f0859b0bfa2b6c696c5e50cda2dac56b803f0499210610d831307920f7c1e581ed0e1a1c244208921069a1e4c507885f10ae37546b186629a47130c6654d1d899e209a06ac21b0f26035451f4d11843617dc6834d098682051457f4d07997219143488aac98b3016c4904c2b862630aa550c0ff0dae2a843498bd481ab0d5406a832f020231620b7c16f06f9340e58d802e99ef08cc122880c99e70da411f841899df180c60946f783d61a0429185510ded339e2b1856517fd2b6e2d18ada99bf1ac44f34cd1822204946284b61860a1ac44a645e38d4e09d42f18b60999703fc688403d807a1722642c00f003232123edc4150fb52e9e5d386ec9977105c04884910371172e20a82490b95328e4fd86b312c9327e243802919b1321600b884898e710544214bed8ac6103a5d9c6811b392e965008d7295b709dc2f5468784de2b6a300c955081d17a628a851b13750c1618286848a0f141c35786b312c50c1618286868bc718040374305860a0e3435689dd0c1609d45d2897317ee17ac2f185e891d31ac44ca468793ba2ecc34086870d5a180c5f68a710d62279c48a89ef13f61544377885d0f3a28fc1a68931041e088447489f497db0c145d24bbf8e9a21525d9c305071e2e9635888d29283250442e4ba3968a055a5bfc1c716592dd66ac88aa87d71a9c13a85eb1b860faa221c4f7088613ea5b0c27507d633ba585c27301552bae2b28563002d2b9650b85b895c706cc0db81cb018607e21f5c34507d52b7600b800f0032006a55ec3e90b91103e20a840f08ee2abe00b801907d1196620786590b9927262b289c8955b2ce41a64a6984ee0dea442c12109f518ae4e189f30c562792430c04f00a20de23fdc9c50c3e2452182c3050d091f2e0e1815a860b2aa4358830513ce10866ac89ee860b1ac418284210d5a186c65b86b513f21cc613a8bec860b0c14342c6b10ff50c1618285d18d6227ba285c25906f10c1655486850d62245428586b1060a180c2e843058d622714293806306de10843568cb7132a1ac435a89f913b626cc456868103d61cc44fa82210f961fb4182874506322182342c6b113de1a143408a6901f6148c4428aa98d6227ea534c61908421ac43568bef13cd28be0c7854092831e7451f473183d61a1c5dc80e70d5a16a42cd89410bd60c64189831104b21cc41078a01145e1c22398c687177203dc3418681069a1e6c3cc8a0f168a215c0ad86ed0dde1b1c2aa85470e6218a432549418d0207ac5988941060929765578add11ed29562b284fc94671d3c5ef4a2f96d618ec09b8bbf170a056a50ec409101227f2210c6b1143a1ac42108931122a086c4ca831302b20c12210c6b1084228761c687fa943708f42cd8a328843108436786cd0d6227ec4ca868713de287447a80f3145e286a50ec6b11ab2279c0f5891506961a043438a1d13ea08843e5834d060a00bc507830b00660ec437286e710ae02cc37680910aca27241298baa943b1a7c34086870caa171c107823504920d344068a0f021e215c69789ac94371a0439344218d6227ec3408687084223d4079834f141e215c39389ee884310844eec6b10ba31ad44fc4033806617424ccc033133121c60198870904300cc41049d980663702192c0330649003e019800e802f00cc00b49a18066) (ReplayFast.packedGroup 6 0x90c3b18c05131d2e562968041172a09f44f14b9582e2058c0a38145009e04b4296852f00da0e2c2898573172a26ec20f85110c360c944008ae905560ab43b1883704b2090c5c389e0972b15cc0b18147028a013c096852f0d7a0e2c2898b1510021d8c1e0802f0682201c1bd82590c3610a44e18b87064a0ab4425824313e52e4630d8325055505c6296852f0d7a01b41c580410a262ae40b88937132226144c58573083e2e3c46f80d500d62c2c4214b8f81fe3432585c34506f91cfe49e894311b215cc39f41f1885219c20b8c3dd00da0e2c35e8d2c81ab0e2c038817103e20352550c325055925e6084811900351dae089810700351d06117823f1085155e117823f106d152608c83688a17095c50f85090d1e142c2ee40818ae6107c04088670ece29d41e585110a1234dc69a408183ca15cc20f85490a221f24284868b09960f2c1e48cb50282197c39e87410e9e1f141d381850aae020444b819d0ebe20722a4c1e50ae6095c40883cb0a9234dc44b83c915021b7c32f8cb485530fb43b5407180e207cc0b84161841e0aa206ac86116160de2036c0410a2601b406a89ef122a27e435e852f0a5a27144f384c30bea107c4fd855102c225e4072815f17aa2e8466986890fde09646784979922a27e42fa86bd070e0ce46528367041e2acc4fa82370496091c40683b7028a34b20b0c3870672144c51a802f158e1b7409686ef12f22bc206ac0d500da2a84297852d137a277c4f686d702c232940728115149a23b20b0caa113da1b5c0368161008227ac29789bd083e14b44ef8513171e15743f08ac7025a051457887fd14462b444f4824b046e006a5c7c9eb083e1bbc428825718722bc2559c59107ee13fe55985b682c31af460884ff021204640af816100352a8603680410a2614b4550857313ca1b5c13d8d6111d52a8629785130ae609ec21489f7138623cc39fc41f03ca154c0538bca84f70e1c19c8a3507b905861028cd280db01b44ca80d5931a14b4590406d808201b44a289ef13d624341c786bd0a5e14b44de89df083e17d44f683dd0a26243413d88ed01aa0584494427b8aba2a820b0c3410a2600cc1d881611a5a04b40a2815f15e2006c3fe808f144609ec0dc45af9a0a2c6a036c06d129a14b469844ad87ee0a12036c0410a2601b445689b313b624544fd89f9071e1af4297852d138a279c261841f0bea310c2a889f51a2a2e3c47a873f005e1b741968acf0c8e16bc42b810101de1fcc2568ab68e7f245428980d50e7e24c25c7c0ff109a1a34323473f8a2600cc696812d028a057c0b18af1101a1ff4047824918822bca18fc31d05e901f668a850900fa1ff42588a230dde1bcc36c864a81ab0d04189821b06fa0dec0968259063e2bc2036c0d50a5e144c1b7814f071e1af4296890b13c627944e38899133e26ec2b9841f0bea365468788eb0cbe198419b89270b0a150c1ee834102c201b22c2c6d70ae62cac5378d1510b6076c0f68a75150212c42c243378ae61b5c189821b07960cdc28485110d26132c0a0834d0e7e283c42b8cea866f086c40287fd0f3a1df45118a3f052e3164675431f971e0a3a06ac4d50dd614bc13e83dd01aa10a44e1427d885227da06ac3410a26130c35e838f09aa107c2fa8bcb1a1e1ff440084a50cbe19845098737176e10a406a83cb135e22a4338892f0e1a0c7c19b8c0b13e609f426f89090c1a1a7c5ca4b039416284c5c8430786820e8c1bd8065860e019213ec34100662c0c13e837a81770c0c2c38585037a02ec0f74d35899634d46144d819baa197c3258a8104420c646b382969af30f8c1f285730a1101b61d8806c9a9b107c6a6420b841635ba6bac8f1083e23926b9c04700961442105c38304160e8a6b7c38307460c1c13e4d698ae635860f28d9088cf119c4f24d5786260f7a69bc1e31bc1323e18c8c2883a7074c0f08708981328041a945458b0e225c2a287c4979715cc6904b55894230221a9c35306992d461818a8080db00cc0b7806d0372023c41b454f991e2e0a18fc3f7154e284c11085b7063e2d542c985950a9d0c7e1fb8aa714262f2c5a84041944e0104296831f0e26180c2968bf70a5e1afc2898d3713de26f44ef88ed13da130c36b855d0dde215c3f984df07e20fdc4f4859b15ae19b42f24d378a5a2fdc29785131aae22b44d989db122a27144f388f513f6130c2a98d3713ea17dc1fb8b4909be1a2436e87f5005e285c2db8caf041e24c41d68c109aaf2fdc29685131a6e35244758d9713c93526297851314d715cc261842911e6270c4f981e50aa60fdc53585869a6f180c35f8adb070e0ce46e4859b0bca19b45b58ad7049634bc1f4431f8a5a2fdc2978199063e04541d78713194a00bc10786031a6e34e44f7890d137a277c3f089e913da17dc1fb864515a216ee41285ba9a730f0445689b313b624544e289e713ea27ec36e8b489a6f1afc56d8ca5070e0ce46e4824b147234be0a28ac680830104513c38b04ea1afc5fb8d8880831afc289838f0a5a01045138945126e25344a188d90ae607942a985871022095c58a83c1025a24d4696c34106f9289e020852d0e2614b42898a2713de279c47a84c301fe154c42684e10d1a1fcc42b86ef13f5289e296852f144e26f44ef8d0391da03fc65dc9ed0dae2932513c52d0a26289c2b984291b2a23aa513c5130a5a))) (q (q (ReplayFast.packedGroup 6 0x78c28d81e504ae204452043d78ae627dc4f989c3066f0ce435e8ac706f604b412c82ba84fb0eb412282330832134451c41e393e226fc20f851b0a121444260812d1a3610620eac5911971051e1c781471326262c4c8898f130a1b5c6d5820f04c9051e2f4838f067209ec2b981471b2a27944fb89f31386154c0ea8dc51029051e46a88eb11e223bc4728d75095a051a0eac51514c5051e4758d751795040e6568c10806b1af41c78041006a261c4c0888711fe24dc4c986d7028e29c42f786030c1a28644c8898f130a08842c885730a36343c20f865f0cc20c1c0ea89690206237c3bc885102db095c246850a82070cb426a86d7029e066408b816d10d2218c3ce8aa714461a5440c8dfb1bba132c39d810282db146c2b983d103c6150c2a3855509fa13dc54083f1098212cc0b641e38dae2b3c53680ba83ab1af41c78a710c0626442f789931432261468786610a3615cc4448887130e0dbc1cd806911be364c0f181d507ad01a635e838f143229c430681171a1209f40344307932605f665c891c80d31af41c7885518fe07cc0348178828f2c8401ac6bd071e01040a38a710bde180c3068a190cf619e401a8907120221cc47c89131222243c48286d70ae6164428d8d0f083e365432f86610b0a23542a185470aaa045c27b87df098214243fe8aa70d2a37ec49040358d7a0e3c53885ef006a25244a58947127a164436b85730a3632e448b8d6111b229ac43e86bd022e3424410827d107a2154034808f02f900d61ee86bd071e29c42f783410ae600d40b78307059a0cdc3b5837b06fa096409682bb138622444db899712f10cde110857311e623c443788e711c223946ba85910a36343c32f86610b0a150c2a38555156a130428488050ffa095c529877d154e204443283cb1b023032183c34107720dec1be8307028a1b941638b3482df27cc4e788a1134e25e447740358d7a0e3c1a08dc914e217bc26a8199022e34240b7827d006a208442a8069147900d611085730d7a0e3c0a7837b06fa0964096833706260a3c3bb8a0b154e288c51f83551af61a441978331135e22a401a89c2866f24b449182bb970e146c20f8d2884fb1a84372899880d30d0442a806918a105f60f980cc82df045c1b7814f13e627c44e788a1134e26fc28d8d0f083e197c33083370b0a24ac2a183b1135a2efa0a3c041071e34cc37580410d7a0e3c369861900820f742f4860d028e25244a1894702fa24f20a3c60d0bd217bc1c7827d1132267c4f189c713c226ec4f28d0f083e1b5c32f86611a2216144938543028e1f9c47541478d7a0e3c1a08dc900660ec4696816f028a051c3a68837063a02ac04782bb0ce60bc213ec27d085227cc4e1822104c925e66c7885d0e7f1f0c3ce873e841b086c1898d5703da2e0c3bf820d10ba358c568820a841b00043ce8787041a0d523b5c9f70ed625e2535c3c112691f9e4f287e712f321746c747e78f3a1f0c4e38899133e1cfa3b5c79d0f8622944d589d30e7f074c39ecc09066235c20e9c3c903a6323c1ef46878ab229fa307c89713fe2a022b7c5910be632ba150c4090c1e112a139c9ad10a9083601382b884170f2c1e486d716561bb42aa85470c962a040f68d568103146c04041718c1e1f9a0b1c1ed07be058605e858a8283225c3ef40d58626086c51f829706aa0cbc1988045041901c618c870880db0d041054041808201b41c5817113de27e435e80d5129a01c4084811902be0502038c0d5129a14b44f384c30a5e27142898ca5041e09044fa85f1156601c42a988f481ab0e2c4ca86bd0a5e271420f852d13ce144c1b7814f01aa23d4038815f0226041c0a0cab9101901c629789c5083e14b44f3838b0a2601c4096816315e21ff44008aa70ec6186c0a089f50b2217c41fb8b870b6e09640b04141828e0514457838b0d0e20341218aa081ab130c0f280ff0aa6332c270856f0aea1fbc3fc87f304ae1d7c42b8af10336035c0a0873d13f61d3c567818480e30e2c35e8ab90a5e271420f852d13ce22bc289807101aa0154035880d068a0dfc12c827305360a84055818701c61a9457c89f50be20fdc5c386719a3e10fa0f8c7c5107619920b8c06d0716010435e852f0a5a05c44f589bd13be19c455c81f119a6096439f897919491cfe107824113d216442f883f7159a2e1a0f8c06d07161af40b8804113d619c455c852d13be14bc4de894503e203943b58cbb11d907c6296817113be01b402089eb0ce214bc4de81f11a0519c629789bd083e14b44ef889f0716144c0968145028e058c57888010ec6186c1928ae905560ab400d825904862e1c4f441f18d7a01b41c58b0b00da0e2c35e8ab902e2006c03580d482e314b4036804102e22c84296852f0a2619c465281f10482278c13d8a6a8ce3057c56341f18ae614b4297838b0a263294120827b1a9226ec2ab88eb13c2107c2f8814503ca142c4088a4113c905c6296852f0d7a01b41c580410a2605c40af8ab903e224dc4c88985131615cc547841f171e237a0f8c52d0a2607c44a489e3098615cc66588f10226041c41841f18a5a14bc2898573151e1cfc0f888eb1b2a19c2547c57301ca05bc08981070f6e107c6858551151d05c6296852f00da0e2c020851302e204b40278145028e058c5ca8991130a262c2b9841f0c360c9458a8ae905560ab4400884304b2) (ReplayFast.packedGroup 6 0x254c43f8919041a355c50781ed10ae29f46b1820a841b25644a9887f1232360c51f820d04ca0d5230bc64f05e517a63098b0082eb05d459045df932624744a086ee82eb0f1c018895d006205d22dac119187d151619d8a348a2f18245ad450b884600321c0c349031a0e0400b44ff8322003a270c61916b512b65118b2a889b04541ca833b1b65111e26387e486f3098c5f542fb813a1e3c18d42f784662b82153c24506d502ee29680ba84bf098c5c340bb806202ec0f741f7878e257a05dcb210176144c01881f7078e365c4b241f7878e236a0f9c1db088d02ee29680ba83e3103c27d40bb806202ec0f7c95f078e263205dc031017623fc083c3c711f502ee5fb852f0332144c018814f03de261c4c0888712a2262c4c284c30ae6264c36b8551106602ec08388131322284c00684df07ee263a0f7c3c703dd003635d85fd001907be4ae8175885225920b0c24b0035041e1e983d50ae6098c20f85f51796200412b87370ec620445db85df03de317432f8544801b166c18485eb001a081458340b981720582020c3c70782253a018c1070a1600c201ac419007e13e2018c107006a27bc457804100620ce41c3811d06d20d9c10786bd14e205fc2f789f513f62f040b2827d13f224c42c886450b6a2cf4411855910ae374447a406984be2e0a018c041071e1af40b28035129a1af4083838f122a01a450c8035132a23d44f781e513f21af4083838f14e217bc02089db136622b44e2851b083e18344fa89fb0b2208842ac81f701ca07cc02a803116e205d418c8311025a07c43c98b3904ae190c31e86c90a2107de1108ad518560d5418c83110f361e6459c875d142e190c6fd8cd883e708840bb81791aee04b40fb80ad03e21e4c3cc8b3904ae19ac38886430c7a144417d86c883e31f341a688510d2631c2034c6bd071e01045e08035122a25344fc8041071e041c0f980550d7a29c42f789ef132a276c4d989c50a36107c4fd860d00d227d43c98799141e16441108257143e1c4442b829716721f242ec85710622190c0f841f3820e00d41c786bd03e628644e241f3820e010401a89ef083e27ec4a686bd071e29c430689f50442146c08b817903e622bc6bb80ab05ee05dc09685ef136622b403487930f362ce412b87650c8618f42888bb70d9101a64a686bd071e29c430689f5044222bc58d834d12fe1a340348d111261099619783310e7107160e18510820f00d40208107038a138c4a641c5806a01044f3810712e627e41c786bd19fe27d44d988ad06de099402a8073038a2712132c041006a041c1c786bd050209943fd86d284cb00d44f38041020e25cc4fc838f0d7a33fc4fa8265041e089c2d78930820f01040838cef0082041c1c78378820f01041c786bd178200d44f789e70082041c2268c130a2a1384018838f0d7a24544fc8617138a12b4096817519a6039415344e1982627e435e838f022a32945e0820f138a183413289f4889b041c01a89e7129a00d4020838f0d7a01545e0844c84f71b7413d444d871e1af44fc89b3115a0dbc4e281c50a2d041e020810719de01041c7810706f31af461b8035122a253402089e7071e2e044fa89ef13b626cc45689c5188627ea083c03513de279c28a803500820e3c35e810702272f044e24107806a279c48a8041071e1af40838113089a039460989f90c2e12b40968379054f09641538b5c889b00d44f788f50aa61af41c78041182627e430b8ca502ee05e4107812d161a130c25689c50c2611344fa83f10b2213fa089c0350d7a0e3c02089ef132a041c6098339146a2f044bf860d1a71041e01a89e7129a24544ca89ef13b622b4020836f020e23d428a855301fe079458187bb10260f7c53183190622071c596832d1099041e1c786bd122a27e44f78107027e044c2a889fa8227145426185e901ca044c270880d0ff21e74514897f0066196c49845e98a2a05dc09684ad0bd2271230bc5ef0da517a626185e91026284c26f83f10c3211422f4c17903a21634257861908a512b620f8af1095a145e61889f489c7186c609438b86720e2c05184e3016d028e039806b009a04741b4822f0482028c20c40b7823a05dc1b480b7009e08bc6e683e909f1138e084814502ed071620f85f1029e130c28b83f704ca10fc10c82290f9e1f4412b8a1315e2142427181c501a22c622d7c61b15a5142e35e838b091900d602089890069123630d8a7088db23646ca894a882f102430b8450820f0514083817683c708f43088adf098a1e540358416806b01041c786bd006a243444f89ed0dae078c19c8c1319de2f042f789eb137a18344f48591197224a423688ed091a277c08e836704fa0da2246c38f04ca25b452641e38d7a0e3c02081650d7a0e3c0208bc103c50f5e476855d0e7e2174595427b865a16ba0f1c03513d626f401a890d0bea27b44a2898d0dae22744d189cb0d7a0e3c02086d30c1a27a41108d070b22099449481e311da1cfc414883510ba06546fd8b8719f61f342b8864304ba1f7c3c986270e65078e4ef889f00d20f044bb41478d1a1a244e840358d7a0e3c02080350672304c6e485ef19de183430c8147023a0d9c1b4827d03c6247447f89931322263c36b81d483c7304c2f7838f023a15cc13d83d70dae078c2468d610a3624144e081d51245123646a88f103aa235a0f1c9bf11de)) (q (ReplayFast.packedGroup 6 0x3bc3dd8a0b14462bcc5ce85b10de503be195855104fa03bc4ed89b3115a0f140f7885d10b61e7453a8b9d04321c141e1870903da1e941ef41ef878a0cac2a8827d01de276c4d988ad0ae21bbc379868b0db6190c3f285ab08922fec072870b04322e74588879b07e20fdc53a89c50a5e078c48a8397054601cc257863302f1078e18c81ee835f00c40308967132a27ec4f389ef0aa227d41688931066a1eec0d781e310ba1e7450a80ff0776211447a4335865603bc4ed89b3115a282c5118af3173a1bbc37983f1090a083c36c86db0c761f7c2e68a0116a5078e03089ef132a00c44b389fb13ce27d4168893106561544077801513b626cc45681af10ba1e745ce8a1501fe23d419a8915072e33fc29781e2866b0f145308ba4835f27bc4fd89310656279c2a888af13b626cc56786ef0de625fc34586d90db61f9407280ff11ea00cc3258479090a11fc57988130b1a074409d81af0acd0b461958551002a276c4d988ad05a224541cb861519fe14bc4e284c30fca0cd43dd8a0b14462bcc5ce86f307e2083c5a043358aa20cd437786db06490cd61e2810110ba215c42d879d0fe629d45ce8de5042e0f0c2a74325878a15443798d630c920c1e6718bfa85a30cac2a88a3f0626283c3de88570dde1bcc6b186db05a10b9651d86451bf907c635086e70dca07c2168c64917f507be18885e0834f10240d385fe835310245d781a7815213e20bec1191019046e08d8a8c82eb182c2d181ee80e31f0c3ce83df0e7a01c2030c061131a00c40fb41098d4e0da205bc335135101e619f810906d1018603e8175016e222403c811d0722373c030852d09ee1a8c155813f0d3a06a4168407980fa05d405b8937006225441cb86a3027e14b41958889060e01e4039861f19822ef420b81791aee114c34d898f17220c9433a84f7084a169c0d481a705e101e60ba80b7126e00c44a8830700fa0e5c29689930656186c5388b0f0d321a7434d807909ee13e420c854309220f344b4817d0ad207d429f8bc7041e0eac1dc82e50b8d05f60be8992884b264c48e8353947628b456840b782ea01f405b811d072214b4351813f05561a7434d836705a206a427b42ab8c3629ca0d4c0730c3e2ef40d4817884ab0f1c49940b7878e02da0bec69b0a5a045c20c84f709f2150c2b181f5081e083c3268ac2816f05d403e86a30062258c1cb813f0a5a186c5388b0f0d321a6c03c80b700e6114c20b866f0cfa19d421282ab04aa05f42d3810b0c7213dc58f8bbc816f15cc4b286d712b2254c43f89570a36107c6b088db022e13dc2a18b1f0c420f242c240a3823a028c05b84d105a30da41208cf281fb16343d280bd06a60e9c39287530e3a06140cd819d01fa1204168808689db0f1c4ae44eb878e2592223c8230fe6346426f427d82020ff413e8a4b09cd0aa61078b9c81df03bc223427d82023392030caa5152e0184421408184860202138c5730a2a348a0f7c2710bd505f611d822d108d03560b48368817708bc11f8846810308c4423407d806207bc05d803102ea02044a888ff13261b5c03e86bb02ca0e5449b832b060e035427b85430bbe05f44c7822103e905f627c86bb0bfa166c204865516d6108c68b40d58062254435d8165072a24dc18389930656173c36b8981098215cc06a898f044205f442f8a450b2609f42aa85471a7509f60fa899282fb1e4c51840d589a2133c35d88890bfa19ac275840f082a0aa43268d6b040a2daa03ec08113261b5c0ba88ff0062254405d899100fa24dc08e80d509ee13e4248827d131e17cc2c889930dae0f344b4844d067615a45e383ad02f909f608e89930dae264406a84f909ee12441ca803112a222243ed8409175208dc4c288430a3617d420f827c86f312b43fe427d8ae6047413183cd12d211342b4853f114e04b4674851081ab0e5408e899311121aa434d836706d229cc5e0817f0bde263c13e859102f901f604088ff006225444c8826302ea02ec19580d5060e13e41f8837900f90c1e4c98117060e156446f407d931e15cc4c986d71302261c27b84f90a8610242ef8985059a146c2fa841f165625ec03e430781ca2e2a06ac9930062254419589910dae0f344b480d5131e19e4306811709da237c40485590a0903561e689690982264c19586d71112221c4c08987044217cc2c880d5060e1e4c42882650f9a237a33cc4d1099e1a84352899113261b5c444860d0cd613ac20a8409081e0aa44c2864d058a17d46318d0e8cd713f440485430a0b19542ef4379844217cc2c885b7103e082450f80d506ea1414603420d8a3617d420f8d6481ab17cc2c88a1f148a1bd41bc40818062041c0ba80bb0062035410683c7010105c61dd802e8103053c43f895312b2259449988db023a0e540f285590782010419d8367075a246418983df0f76288c3798ad10c7625845c0817112c602044ab420d81aa00c41e38933089a010206ac03101aa0f1c0b9c87f12a625644b2897911b503560ba84d5017600c40a78199022e0f1c1e083cb079201044a989650dae15cc0b98919041a1ee43dd87bd10be282c5118b6f1baa03546b186ef0dda2b442aa85470c7625843ee81710bea255a0b9c881022e0ec4410826509ee13e458f89a105860fa41d08037136206840b9426590420ec435486a1099e13441f683a313920b0c007420d92b2) (ReplayFast.packedGroup 6 0x279414087e70116086c47589e1124e18341d8865516d6171c34f81ed009f013c036412b9192277c1a589e5078e25741e0802f06821af41e483cb138e267c44c81a112160e346f5837d025a09c450787bd10ae357c6c78b1716560c2c475863b0a8615542a382a3124e09f41d8827f01ba04aa151cd63054909f64e38899124e0bec1d880ad15c606243cb42719192277c0f589c7133e2264417834d18521a4c6d285730a1a201412b87151022359c0ad41a193ca1b5c4e3899f11321f9c04581650f26283c42f87bd10ae2c5c10586231969059636b81eb105e0d543908c2901ee31e418c805d0f721eec3df8b3110be288c5958ceb0aaa358c31180890df6160405f40fb8442086c3254061834203ec03089cb134622744f683c707820f2c1e4895f005e1af41a0827d041e0a8c486838d06fa04b41838929044e085c11289e919fe144c3cf855b02ca1d140ab81e704e20c020b2ca231ac60592183c6bd06820e341be812d01f616bc02a82f711da307c2ae815314fe1d1217bc34107622f3c2628b1315b90a8e107889f113a268c4e58221043627a4494860d0caa171c34f81ed07ad09f61e3895f078200bc1a086bd01f62cbc3cd8a0f168a1ef413881e718f22b5448680b5071a317c0a94271941e215c595855d11da152c58b84890c761e6c5158793078200bc1e483cb0dae22744d189cb01f630a463d8d630ae2189449489e900660ec430684c3153a29141f889210b8a007434f8b1d0035097e30686550b8e1a7c0f6c85506461cba030c1a11ab2148c5ba83c1005e0f1c4b286bd06820184489838d06fa04b44dc874304ae119a030cd5900c209c447940619ab203ec0f58c2b125e0f241e583c1005e275c45489af0a460ec4030831918521c3438c81ed0f060d3c02b806305161e4c3cd8a2b14ea097c61a803107f6135c60586df11c5097e2918573153a225c2004061878200bc6ac83c712ca2f441a08061041e08844f989090c1a171c34f862d074a104c27f40619ab20f1c4b283c1005e148c07d825f015a0b6c02e88550e8a1d2434f82671416284c03087110cae02441a88543052e1a4c2f78b4b07e21714560862a84bf35641e389650d7a0f241e581eb078200bc01989d71152148c61487d304be07b645489af01f61a4c0f6892113e6242400e80570c1a18b40ae869f0e8a36ec2e2425f85020d040f583c10a4603ec1a887930f361e6412b8b4514561c444dc8da102ba04b402b838304b20a3c12f85f316aa2f2a12fc341025a0e0c12c885f17061dfc24185f90b32173c39a8d6f0ae60adc31786d50df507be02b815c83db03ec349892100ae0ff40ae8b651695068601688cb02fb10a44684165941629fc1a7854b18b5044e3b1874881df187c2e140eb8c1609d466b40d58b3a171a030ca0b166d00c629181eb14b500b60188061115e26544b389fb002a00b429681ed122a01c44a6839514e62f040b285ef02fe27144fc89f50b22097c4168aa702fa15e2038c03100c2259c4ca8015005a07b448a852d13de276c4d988ad0656035442e879d078a285407783c307760394498897f01d623d40f2807081df005417b40eb8a5a22bc1328821076213e427b84910ac62684059880d0586105401b83a113ea06845188179072e245206ac061005a27ec0188967132a27bc15180d50ab2044c47a40d5932a259c151893113b626cc4568acf0dde1bcc4bf86d50db21b6c31d81ef122a03bc23f848b01aa23d40f2827d0f761f043ac8a0b14fe29d40ce873d01d616240e08751030909f60f283c507be0f0c18c83a70e121d4c39e879b0eba067c0ce80eb030903be4ed89b3115a1f7c13e87b90f7608245058a7f173a28c410780ef13ea2dac4fc40d58c8603544fa427d878a276c4d988ad04f90a8e195852d002a276c4d988ad1ac60a8c2aa854705a21eec50582f7947628fc4fa8915072e33fa168c3c5060d0a8e6b1832b13b626cc45686ef0de61b6c32481ef122a28fc1898a0f0f7a2fea089c061126200c44b38995005a044c2a181170a5a13dc5e188af04c9044e4fd8967132a27bc4ed89b3115a2b3c37786f312fe1b5436c86db0226190c0f789151462283c3de83c504fb078c5fd41ef802a07b61cb848c822724c44ed89b313ea035432540ef865628040688b6281ab0ec4410863b022e14b423c860d0fee1054406834914922f1c1c0402d80c200544f789e701de25341ca802d0a261484089402d80c227bc4ca803112ce27ec4f380ef129a00b442b87f310ba1f0c1ca8551002a03544fa817d12620eec4bf844d11ea07941ef8313122a186c5ad84c3140a27120bec3bb12fe0cec1d68a9706ce0d9408c8d4e81db0ecc0768a9719ed035642e87c3072a00540be8931077625fc226833b11ea07941ef830b0626245430d824119fe0354156417d848e0eec66d897e81db04546d3402d872a154437786dd12fe113447a81e50aa21bbc36e897f06761b6c36c868b0de6276c4d988ad02fa1eec3de87c114262bcc5b78a75174200b4242858d01ca03b437f844906ce0da43e3870b075a24c432289f5080209042198435173624520bec5510dde1b744bf833b0de618ec36d89db136622b419283df12620c2c1d682f7152e05f41b340ef80c2279c4f7851501dd06be30985cd0b8e103463540ef80c227ec4f389ef0aa226540188967035e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230c30480270b362c04199866d0c9a321464085e5099e158c2838442804f232c2b985cf10d622fc462897911620a044668bcd01961b5c1898ad11726312442e80270f8617e21a8c86b117e2314465897911621af418280311192109c1a885fd0b3618e42b28563190a199c21185e48c7317f435e830500622324211859b0a0a1794283866709ee13f4267840e86a30c1401883511191183e43588bf118a232c4bc88b1060a00c4464860f0c72230c309866b0aca158c642859d0c9a2c02335c54f027e19d41504639860a233c46588c5117e21ac317c51b051d183e467886b117e2314465897911621b5c46681d50195013e1d886a1009e09922c2c38b116e0934182803111921af43698bc1118618341a8424d8d9e0932147c3c90bea107c687828f0cbe15542c24351919621ac45f88c512f222c436b88cd1a22032e1e088b511760d04065834107622f3c5898c84819700cc28383b10cae15940488351036e06e442481890822032c0fc4507821e0484424428f883e343c2ef865f190e2edc5b48a60849b234445b860f060a00c446488cb0ae60f1c45c86bd0c1a21ac45f88c512f222c429488c30846144c14083c111760d04283837b116a0964189821b051e233c2cd85a70bca19b45b585c5082a0932147c5f5083e0a3c0b687748c1f234418280311192232c46683c1117614a446188c5117e21ac4bc83c70dae22c445c8d110d7a22d4283c3b106822c4c1be8bcf01c232142b2809115c606d40e58c20866b0cd41c483950715138e1a883818aca158c1c0433589c60cd4307852d0a0e00b214fccff04820a7a283cbc50a0d183e31684e3066a2574359802c89c70cd41c5c3c711710cd631684e3066a183c296838b0c71183e485860f13c61abc01644e3866a18b446488d11166138c19c862e866b0cd41408638866b234414083350c731ac403e4335866a0ce431688c9119e33bc317c8cb0a2615cc36b8d610c5d0cd6357802d066918ce2f985910b6e209437741d58be6075219ac3390c5a232419a862f91622df41d783c111750cd635e86d71432230c2fa88cb03ca1564317812b0c66183446681d507820cd2319c6af1826144c20f85730b0e05b4408462f8dae049408888490c6623340ea83c10c5d18ce3068c1309e608dc542462f916a0cd41198c108233046412583688097012c02485dc8c5b1ac4018462b870a0fea01ec03d15f1183e513897281ff03fc50a45858a3616122fcc30510810a8e18782a284f70c1413d45bb8a3a16ea039c39100e5169e35f85a6854b0cec15240fd85f203f22c2c6b10b09178e627860e88b71dfc22d45df8a8e3452106c6b5041916ee09b8c1880e714bc03940a38722028a2d5c3e719110aee35a82ba827700cc09d42438486376a183c339060d169e1a18a6887d71a741f54187868a061a2c4c341160915e635a8b8687030ec41c0456b8d3a178a2b3c5fb1435153e3098a1c8a7317ec4ea41758d7605d2282c6bf15b5050e0a18cb683c30cf463e410986620d3a063c1e107bd01be30a83930482031c09a810900dd10ce20f82570ad610ca27fc6d703ea1bbc3488857104616da26bc4a1094a128c36244d3848a2eea263c671180d00a62928028886b077407a8435148d075e0eb8c6e895b31a4633402983ba15740148b4e891b23bc1d98c1102560914119880e89070f1c4ac446784ce2b9c630445383ce31e402e87bd0e8e2dbc619815287030e04372801687b3236c1ec8ca9177510d65c2815682070d0421a82a511ae0ebc081443591de24ac1d780331ba604aa0c3c149030e038a09acd45018d01ce30f8a0700e61a740a1813482cf090430a8cff02ce376c14f4167848218540b34433943e164460286e1148910965688645043a16ea20bc54b0ddd059e0b38cfe882723f41d788d4881b16442f98c2287f71afc5bb43d78a72131c0c2433591760eb445a422f866a08e4117823f0fd50cd647b82450466200a018c03109aa01844a2802d11960cd41e08977075e27b447686d70aba03d437788570fe62c9a1d0c23715f90d460c68ae31bbe038c04886a109a60e0219ac4d500c200c44a283c112ee0cec1e3895f060f0e2460886bd158e04ac1bd803b01ba081400d417d94ea313a018c4d500c20c1c0be8031071213aa192c3b306ca0d9c5f9803b046628e2018c4d500c20c1c0be802d11a20f041e3897d12ca0cec35e837d06f604b419288f301ea154c5ac8cbf00610c9619d83af18760d92152c3ad048e0d920bec17d054a1544256881283df03e40f7417d805a05f2183c02d116e0b8e4a585510dae351c4a582a58ae6352a13fcaf5072636bc5fa4043823e010a13ecaf5072620ac1b3823f04720cfc3f542718626260a0d0c0210e2d00a607a87450e8e1d6450987bd033e139c1ef83c918f200a4243831319b104ae19c838906cd01860168061117a26344c5852305c6264a045c5730b15018601680611192277c44c899f138e27940f586d7078e0f041e583c912ba00bc35e83410256083c045890b071a37ac430837d025a06844938227042e08944f08cff0a2609c461483010e0a1e6c0738ba284e31af4017834106fa02b418b87971662052431d81af0a61068635e8341071a0df409685af00aa068447580f31b1e2e140a941a186822f3c1d884c5162621e2045c20f078e257435e83c1005e) (ReplayFast.packedGroup 6 0x18c28e857303d61ac42f98453883e343c32f8425096212cc64380a78f92151c05344258b16205c220404b89ea266c08783e88093012c02485b3004e1094482893d137a026e28e809a884b009c28f810704aa026e04d839308270f1c02088db066b0cec12ec3af16f9026e6cb81f6809701242d9809b127a0ce4482838d0095026e35e80490b66009c04d851f04ba109420988f9071a09d419a441386720e241fd88d516fa0f04209442592222524478838d0672115a12ec25d088a365c486425d9b2e27aa04dc6d7004e1abc2f8851f0226026c12e887b1272251447c841f0ae6343c0f5838d0bbe29bc0b6865f0aaa1ee44088c870172357a12ec5f10b221abc1c4825d0ae60cda12ec62d11da183c091896a8137009c28f809b1b2e251204dc0270a3e365c1c480270a3e17c4486841f013619bc494409b8b221abc5688851143e0d440b64049809224f414185b307120ce4025c027137a14746cb845711c9012602580270b660124211809b050a0974107821d078e24cc46d891902462eec0204285878e254a12ec0630bee0974301851f08ba0f1c14086d712b221fc4af88db03d618e42b98b71123229bc188831903c20f2c2aa854714fa0c2454088570b1e18f464d425d878e258a04dc0630a3e026c111cd971345026e6cb889d12be04e44e58284809317dc02585b30092026c1f0893911c2109419c838904ba247a04dc0270a3e108c35e85f700c6026c49f887d11b2252422e820f043a088c10a89170c062c8c673894503d60f041e4802f06820ec45898bff0cae02443bd8b4703da0e7c18581b710a6039422986c688bb24fc43d851f0bee018c36b894503d615cc5b88a6f06220c641e585550a8e29f464388570c7a164c64d409b8d7a0ce41c4809b041e3294092811102460dec40d827711e1026e1c48339004e115c43788e70135115e5be83af07b9026e28f85f700c6307c4768b71158e0c4418c812d02b60f2c3a28a2314f9012636b80270092147c6b489a28093009c0ee81990bee018c36b851f03aa12945b8804906220c64251809b08ae117422f8d6118f512961c4820f043a1614652892d024a04442d387ea809307742fb8063158e04b4142815b00920a3e4ad874883ab25142b9846c8097012c0ea8283878e255a0eac0270be6164435781d5050637d443f855f12bd0a0e03185f307c60f844a9851f098d075625284a30d6e2562025c6d703aa009c2d9804b041e0a0c49e858512450a160ee86d710a6056c18c8745144615343764283804e16cc02586d703aa17cc357851f02260a0c316841f0ae618bc33c828e850717cc08980270d5e1b5c0ee82831b1e22744d1841f0a3e085411181dd05061bb42b88cfb0b62190c3ef8627050a1c14099850e8507214442e8a1f0f860a0c2bc404b8dae0754025893d124626f419c83890ae614746b0825d11c9012e03186d703aa17cc357851f0226012c20f862d03d615cc68785df16e229bc32f85550c5e0c64643867987c219c61428d788c5f011c02482ba8c5b251447687e106720e245be455f8d5e18ba12ec3b316f9012e2f981130a3e1b5c02583e1134615643194113894a343c4e5404b83ba17cc2c886af04ba012c0898c548a9b15c467d8643190d14d629a84c90a11097620f851f00c617cc2c881dd16e20c4418c862d0a9a157c33887430eea33540ad829304ba1b1a338c6af143e176432f8c868c5b077428f80630dae18cc59583f910a2217450f87c30e2a15e40e9815b04ba30b22d9c5b30bf30c1403043f58c860fd2219c6d7060a07d4595869308662142136c65718c9001e2fb822103ea13fc595832f06620fe442e80070efa1dc41e4826c8aef0c1441789211a0914de11085f7052a018c46e83f50fc618f4182841f0a6e158429a8509100a1f0c3ce8c79105e30a229bc5f7044213fc18281f516560cbc19888510e96095c2bb850887eb1a4c55681f50c7a14dc2b042958bee0fd432182948b67009c2d98943129624f44a280310a4a15440f588c68b6718b4013814f0b661ab429885f88b6718b40138031137627944f089df0a4e07ac2768027006216cc493866f847216122d9c39306721af4018864515a2214442e8857143e1c541bd882304b209d44f18ac70b2217c4602812d0b6610b40ad462d8d6218b2335c6f712bd18b60138031128627944f0890b13be1b5c31c89270c5a13b2330c36d06ca0cf416e46398c8a3252316c0271376149c4f286d7197a35a4475460f8c8a35f22fcc3931aa1161660883ad07b9141e2ce8b2882372aec08d8cc6818f0c6406344438b3617ec5b585c50a0a0e2e01f83e886a31be42ec433587820dec1a08934804f0cd40658026849b0c1403841638c5a250a065cb610059009e19a80cb004e0e2c4c488b28197234445b83050062232446585730a52230c2118513004e22cc46288bf10d61b5c6ca88b107161af41c680cb10c2201c46685070c2a37b44ec88cf1092107c2688345030e177c1e088bb1bd606340558a8b015a04b428887fd14a6288c43283cb16560c0c6aa86fa81970c1401888c90a52108c35e838d0196362c46740cb871a00c446488cb0ae614a44618513118a22fc435841f0be205b468787b91022214433083cb02c629f2013c8d1049a0a0445b83050062232446288bf10d616141cc86bd119625e4458860f06a2)) (q (ReplayFast.packedGroup 6 0x27ac0e980630bea107c3ec8805106a217421f8b171656121429a85610c46165c2ec4103860a05f41118d97113a26f448680630091034635e8423020617f42cd85050bca19741a0851309aa1b5c12e816103d60a94106887b127e24f447c80630ae632d443488670e2a29d46d0815b0b160394068812d096630a439d8105003a2bfc41e42a58a26236446a8389054a2b1c17b88d684bb066412e835085ef04b417b425d8dae15cc65a8a891a7d040e28989dd02fa040c0cc816103d6083443d8939127a23e44a480630bea15cc229420d86820e2412e41038682144c2d4821f02c2236446a81030626083210fcd9706a1083660f86bd043e0f7c09687b9158e0e0c12b8a1f127a252412c857304190d464a2890d07122b1c152812d12520bde189821f983e0f7c42987bb00c6288c4de8d8f11c9059e11e8a36805317e4003802700520bdc4a1814f0726185410f853102cd0bde01886b30cd6185410fc14f0a62170a014c007004e00a41ee4161928a23b41c483af17e63044551816080530f1c01489bb1286277c485895d00c60e2456381eb0a4e0a9409689270626214a014c3c7006200a433541038712040a014c0310dee22744e589bd128a24340148307075e23b20e9c7c30f3a31e461481b5905e2804073872a8093077407988dd1772057410f81d2800f001c024891307ba27cc27589c313da1af41a0838d0ae60fec1be837b13ee04b412c82ba8093012400389c3004e16cc1e081b5005d012e02584f6836b13ac4f6806313e6088429388dd03d617dc1a5834111e60a0445584d516e20c4c497803307622f3c589889508ce25bc04881b4850b2b4418b885d12ea1c2202cc3e107ce13fc2a18ab4800f0124003805915b226fc013851f121e273c4d388a10dae0c1435e838d13d207ac2b98a6f07820f2c1e485550a8e00bc1a083fb06fa27c4096841f0a2220143fe82570f86288c40882839abe0a8c0f6c0b905f50166024802700b20a0c182851f02fa1b5c1e383cb0792254c43f895f03d615cc53785550a8e07b4114821905ed07b61a8828502250686622879280b3001c02486d7004e0c142d986bd00b224144db8997112226f41c681eb0a3a15cc53783c107960f242aa802f06820fec1be89c1025a16440d08a230fda37742b88229043224843138694834307ac3dd87451026357c0ad81570172068202cc059041e089c1148219004e0c1428f817d0d7a0f040178341086607b20bec6d7188e272c43381eb02f907b61a083c907961b5c18281ed07ca07ac2b9849f14de15542a382f785ee15c431e885d10b62cc43ce8a7501720c020f6c6d7060a164420f85f103da07ac2b985df1a1e29bc32f8555093e0bde3ef8c8712421c1402f80e7177107b64868929071a16bc17b8055183e23b407981ec80b3009c36b851f07ea1af418283c1005e0d0402c84339202268c6bc838d10020dec1fd876304b215e44d543f5860a311c26b88690d2634f202cc3410a3e0c1402c83e503d615cc24f835102250f9648689eb071a0fea1a8c1e70dae1fb42b984b3157d016602c889d0ae618ba02cc5f10b22183c1a0851f0d7a13540a78285121a24a402c838d100e2374219837d11da150c07083b107ca2b8a142c5f1083e1b5c18281eb0fda15cc68785df1026225c2c5865f0966321a0f6c30502ba2ee43a1869304ae287c1a8850882270f241e586d7060a30a404e882f107e1e4c507885f10ae2c5c2b886430cc615ec37d40598be2164430783c907961b5c02c805f05f630a4600882f0aee0fd459c4007809216cc01381ed15b2135414180630442147c46e8285052a0c1424183c7022621fc4af85cf02ca001c2a3846083db012436b8027060a07b445089a7139e26fc28f89e903d625e42af857314de0f2c1e485550a8e11840b2821f04260c0453084b314ed11862b986d7060a1e4c507885f10ae117665a8d3b0c462c5a0e9c74712421ef40e941ed80921b5c01383050b6608840f689b7132e22444de87ed12f21eec63c83c9079612921f2c10f0242006a0f6c02700c6088428f88dd0bee0a5436b830509aa0f041e583c9005e044c2e781ed03d62dc418c857314de151c22e849f073e02741f183e508c220fc33186c4893f315460b8d7288bb127c2508424873f088418284c7190d07b61a085f70dae3444110836f05020d2c44e89a3113e24a44768007179e0ec4019854316262b740488657036b06d4129803f08ba126c35084bb10a906d632b8091076207b417a877b073e0c2c0da81d116e11176129803f1109044e03182210a3e23742fb86d7060a128c0f5857314de151c29b845d0226274a29bc3e307c219c44d5445d8bee088403181eb16e20c641e483cb052a0c1422e88a51502131e0b2863d167111762b9862f08b912960b28a2d14f9128e28f889d1346272c29b89ea851f300439f831910ba33ec6434049809213ac024894b051e244c55489c313e627b42b98393088a0cdc4fb428f809213ac02489f3129616cc4f689c315520a3a22bc31316e10a3e2b9802703d60e2419c86bd0bee018c28f8ac7066e0dec09684a504b20a3c0ad40498092251c56c80270b66128c48789e9072626fc19c84c708ae23ba263c51f1b2d128e4df802700c6147c4f481eb0ae60f1c4b08ac7025a056c4298747062620544958a410919117e4cd8dac88bb) (ReplayFast.packedGroup 6 0x90c1e0802f075e05966cb88ea8093001c1718529050a05944f689130c320f1c4b286bd13e6009c0f58221078200bc45489af13ae001c213851d0ae60f2c1e4834707ca24bc1d888f300920f9e39f805d103a1e9a1f2c5731856355c07287b90f761f045058a75069a161c34686930a862bb420e434793e608841e0802f115226bc4eb8007004e04fc4fb85910be60f9449783b111e6012439f805510520d1a1f2c2211aae00a43dd8055154e0d1e607845082cb059414242a59b1e03cc5eb4165804e0a940b2890710e6240448783c10a3a01440178d9711ee0ec446a4165804e0a940f58305068e22844d389cf02de25e41e0802f0762297449581651522355a1a3c02703d61b5c182863904420f04017851d0ae605f46cb849f14de15542a383e507ba173c1a343e591c20ec448f43dd8a3a1b5c0f5857314de151c2aa8305093e365c2308164868f088436b863907060ec448f834712590e0e11086d711e223841a3c5f30fda0e7c3dd8a60854b24344f482211396268c44e8027078201440e9802f125221741d88b170ae20a944764285800e0b8c2948619050a252c60984ea850b009c36b8347128e23e44a28639004e0f0428e802f1b2e0a121a3c0070c320b8c2948c13004e041c0fb8ad907ba0eb436b8639078e2462171c5f9004e0b8c0038619068e304c1c189e5194600c21c1c4ed00621acc33542e392860b8c4a24347804e144c1a882f7068e250a1a8c9e5155200c21a3c0270dae0bdc4f089df121618e41e08d9704ba00ba17bc0310dee174216fc0e514290ab658b8b2b0c76150c2a742a58c860a3a142c25d11b20ec448b425d875e0eb446b41618d7a33e40b0424380c2250a105c221163507b62e8803113bd075e07988828093237411088a1134e273c024401b8676006a082c547014f1924320844880df1b944aa405187920f2c568822710ba0a143e1879d07be20bc0eb4029843a115a00dc3af1485001e0138007003600a41ee84eb155200c44f289ed0846270c45489af13ae22ac35e838d1bda0d0440389f702c2252c20f85730a4e07ac1bd837d04b204b428888051002095c38a87631022056c0ab8d9f0b16017c0738439185217742cc87048053006c48980270036001c1ee8aa9006227944f68423005227dc15284ea805315cc55489c300c6149c0f588a9135e275c20f85f51bea10946878965095e12c4259865d0cbe183435e834103d6321c29987c9134a201433f87150efa0c2c636401b800e009c01480a707ba006c30a814f041a1a140be81f703d607b412a806f04820e4c08280511752039467a863b0cee0ab402a815d0e8a288c3798559082507b614084d50b520f1c1e583c90416255c4a9887f0d7607b44b1420b83d6108c30a828109aa1b5c2d483c707960f244ab895310fe15cc6cb8a6f11b6150c4ec81ed12c6166c0ba85e5108e199c2688349021e0634071825d1b7d07b636b81eb0ae629bc2a38555083e082c32f81ed1969041630a806f04820e4c19d805106d213cc12181110b922a141f7401b8c2a1af41c685c30286144c6f6801b029e201c6f5886106820df40968105164a37a44ee86e50dce103c2e2863b0ca62c5c00b88510ae620c46a687b682c318542e18241194a13cc092811107de172200dc14f0c2a1af41c688071bd60d0400d81058d3e1674501834106fa0dec07083a507560b1c16f823d0caa2b7c32c867f019212fa00dcb250036134435586e50dce103c56e80d18ca61712053c029000e009c06883dd020a108c05386bb0bfa166c2f28d170cda2daa053c20d0d0a05f41e383cb079223ec4ab895310fe257c4b1806303d6029a082c4d50846083415281610c1a304c08288f8854b0d0435e85fd0b361794336866715ae088e207821f8dce29420b0c20d09aa04140b0420d8a3e14744de416182c214741e483cb02c207ac4ee817d0ae6127c1068939127a252403180a6841b18346094161937a25140b0851f041a087a068c029000e009c1ee84230a260344342817d05060a9408382f7078e088c4ab42a581a20a92141c6bb0bfa166c2f28d170612171c2e48a7b068e0a0a17bc9bd12be37d44f542a58a261a140be8423078e0f2c1e488fb1266255c4a9887f12be0cec03181eb014e258c35d85fd0b36179468b8b6b14f61724141c63104bb1aac081c6e7081d029e2b9841f0bea029c2128d0f096212cc6a940d181a2144c081830502fa1af421184d50dae0f2c1e481050bfa166c2f2865d04ba21cc480890d03d615cc65a8a6f10d2218c43385550a8e1f0c5118a750505097635e84230bfa166c2f286670cba144c182817d0dae09740f58573093e32d4434886703a61d9c6bc425d8a260c140be86d7113a268c47681d310ba21a458b8b2b0df618ec2a1856d15ae13a4413840e820b0f241e5830502fa1b5c2d4810510e62404482890d122207ac2b9841f14de177c2aa820b0cbe1bec0f6c86910c6219c3e18a2314ea357c6b181ec84171f7c540871900be12cc2c5881d102a1c543b48d9f080610f2082c305020605f436b85a9020a07ac2b9849f14de15542a38223132e27040e9885d10d22c5c65a865f01f6082c548816484471b5c0f5857314de151c2aa8305093e018c11183e307c235e44d588010bea2fc2111c573060a1b5c0e9855f10ba21a422e4105860a05f444e89a3137a))) (q (q (ReplayFast.packedGroup 6 0x3e4074825d07360224428885d10ae1f0c38a87f310460f7c62a809d17061e0402884590ab6096c6648d2701261c5462a8373009a116a028c71500a231d438a8c551706349c07c8cc901d2096c04e87810d72024e072839b00c2165410a8203056e1b6431e84da80a3315407c80e901ca15442a584dd09b201842d58093016e29141b9815b05120a2c02840938db21782044c00701ca0974044855b01021bca044c07504ba014c072800700c215c42f040758a3201d2040c64300c101d600380e500da245463c87bd16de1eec51187b904ae1efc18c805d01f203a412e833b0736214c03a83db0f5e1eb43d887b30ede1c7c3ea87d7012615442ad808101121ad405f84ad096a17dc04d812b1231026e5b6848d12c1024e511805314261bbc3798af318ea1b64242870681031f5402980930aa2156c044857d1a4202fc1f1870518d210bc25a407586e2325a036c25d04f9018619d893116da27d2029c6db082d01462d585b6809b0a240ad40498e0a248410b834c80831a442dc40318a3a296a013c54300a5001e1e38049000e018402686bb0a52281c018802712ca1b5c0fb804103d614742b984090bfe29bc04085431339012600380610a5204fc0188027009a187c02481f703d60f1c4b280410a3a15cc20482ad0896216c2578c528083257c4b288811266256443f895312c207ac28e85730dae01446cb8a6f0082246403a88da8093001c2948031009a01241c98a67140e1a741b283c7017501860b28031809a1114003804d0d7a0e34660835113ba00c4003804d0d7a0e346608027029e201c02481ed00c236940b1812a80b314a43098284809f08841aa404d809e27b4489804d1296009c0a7800700c2026c4f98221078200bc2b9851d03d622a44d789d7115614a45b0803100920f1c4b283cb07921af4036860907ca24bc5e880dd11e6225402c40dd804e07ac003842707ce2372036c91304420f040178027078e25941a088a9135e275c003814f13ee17cc2c880dd11e601b46178ab51342225442586e5150503761e483cb0ae614740f588dd18021cfc02e8287103a20d42ed865f0bc5013e013814f000e0134030804f013714a43098409050a04fc0a185ff15ae0e6433686550cea320c60e404f8dae001c02680610a52009c024814f009e09541cc810703ee2f0462686390d3a1a6c34b83c700820e941d181731232063415f8c2f108d013e02686d700c2009c0248007009e026c48388731202243447c890f03d60f0428e857300a200bc6c98a6f11ee0d042d088d50a862c4c61e8405097209b204dc04d00c2001c02785cf0dae14a45b08027013603744d389cf13d2228c0f5816f078214742b983dd005e29bc03a8a5c81bb088436b8027078200bc06e81eb0c7214742b982a502fa29bc1ee8543111a238448f80598066016206ec221113a268c4e5889f05c6044c0288b2b015a0c640f389290a862b5460080e504e623b204dc061000e1b5c294802710fa25144a381eb0c720f0428e8573122e00bc0ea8a6f00eb00cc2a1805984ca012a027c6bd009a1b5c00380610a52009c024814f009e241c439890110ea243447c890f03d60f0428e8573005e364c537805111aa150c47b806d00a700cc025404f8d7a013436b800700c214a45b080270092053c029804f13d2228c0f5816f078214742b9802f14de01b42a184f7009603940198c2b1255013e11086d7004e053c1e0802f009e07ac28e8573054a05f424f8a6f0a8615542a3838300da13dc0728c4911060c641458059073d01b635084d100da16240a5404f844222744d189cb13d60b8c02887e30be616442b88b2b1252190c2a1828f156a013c47640538dae009c43e8945128e07ac31c83c10a3a15cc48b802f08da29bc0198543009e012a026c007004e053c06e8529013601343048bc500ea17fc142836100a5013600380dd0a52026c0138049029e04fc026807589d6041c56c83c70dae009c4af888103d614742b986390782365c5378919005e236c2a181e104ca117a029c053034d0136309840908a2112c02680c90352049403a40dd81ba0596342803109d903761a88049004e1af46088389067204ac01d837b040a0bdc41b80dd158d058e16e816481371864609406196c201840b14049800e012430f809b06a214a42e184ea8137001c024861f048614a42e186d7004e109c342809b055a07dc428885d10b607ac42f87c314ea311c1ef83cb078e0f2443f851d0ae6162c44b80b916f1026e00380490c3e090c29485c30d0a009c04d825503ee07ac56c851d0ae60f1c0be849f1b26254c02888db12320ec4020409b800e012430f82430a52170c013809b03ed0126024816b06a2001c20485290c26009c0a783c1078e00bc4b286bd06820a1409f859b15ae0ccc4d2826714a105ae12186d70092001c013814f05420c14156885110ba217c3ce8c4707820f1c017816b020e21fc4a981d282d70d2c20485290c260d04142813f0a72166c56b816b0772193433681ab034a1ffc44982c707550b8e18286d710a2217c623885d121a22744d181d28543001c12185290092184c013814f054209541428053028604fc1af81a685431024294861318260a1409f85390b362b5c1dc83330c9a339c5ff84cf13f90a1620482a108a212f433a80751a021fda121c027029e369417b8cdf13be) (ReplayFast.packedGroup 6 0x1c5400e8887130e260442b882303da263c20a81f7132217d4149829704c20c540d1830083ef18342cd8ad703df1934329821f17f907b62fb8cae83cf0c1430d89d9131e1914568822710a2217442b82570f3a208c51d8b9d0d221a4c4a8860f0b720e3435e85c31432144c4c28573085614220eac10f02c9074e1828995131a15646c7802d10b622f453a81cb83be00c20e4c111177506f62968cc1083105de4c78993123a25a43228a0c829b05340bb41ab849606aa0d9c21d0c8a18e425486890f762a9c2dc41ab846e0fb20cbc1c9032d069e29484f8834b048c26884fb12aa2baa0a5c1cb02950296052818707d1068e0de87ca833718d4355417d81360894417417389d220220b7c38d1b1505ae11d808f083613140b1864f001d05961d8834909c5058e2b1888a82b313e45f684f681ab194406a4131847a27641f78abc825300cc0c888a708e1047e6538a148227187411e84090f29043620a8076820f03cc50a40e98ab2333a068c40f01a103765678a2d1451036e3ef86db19d5026e490809a818710c425b40bf9416288c05b40bb844e2e7205bcd630dda1bcc34685550fbe026e04d834e813b01243ef409b81ce012204cc645044e065204bcb9d042e2e74112830081270ebc19d839317e619845be8556808f011c50a4089845235b2040c1b7018606ca03ac0f51b190096003802513f501b617a82eb0c9e0b2a033c55303350096003802508422532030c2b317bd01460de889a809b349c66480610d29011e09c8ca6804b009401783bb000e259c19c801507120dec457802f0dba13540a789ef03d6148c2a886ef10ba215c42d87c30fe629d42c684af0986191c5c684df01ca23d41f88ca5064a24c425489150c560a7414d813f1826113c2984025800e276c0124043823e0a9a012c0250073001c0ac4025804a00e407a855d098614645938db117aa01343fc87f30c921b6c023812d038604e43e1885700860a8c1ef4043958e254a01cc02500860f7c3dd8a231ac6014c3e08a7514262a6c19d800700721464028855118962b2463a86ef15e6192432280a701ca03e436a87df0e460e8c38c82af080237940428d2b05ad014600389ee80870144012831305f20c5c1cd8007172e27bc291807500a6358c5d986ef0de6010c344864905a6025c0e181c71a9601b4408881d102603a407c8a1f0e2a284c579815b18ea029c3e2871b0ee620ec0338665086e10b42ec82cf04d6022203ac52310ba216c38a8a7518aa2dfc6a14051804a0c4c17c8317000e0f14028804310a2217442b82570e2a1fcc261851902721ae4593850f09be056c07c8d5c8087014c02186490de50186341820106e901460128313000e154401c88f504fe2432021c3171ac6178201cc3af11e9009602180390f76009417c83de807303d40038060804b0e6c021855d01ea001c45680610f760f7c028802510ba1d7c0cd819f037e02bc5964025800e010c07a839b00ea01843dd83df00a20c2c3a288ad0a4a144c2ae833b148e2c2437986d50d121a2c36c802506322cb44d98931037e070c1d6819b02a60e8c3ab875b05120a1c02b82af01b61fcc044848509c900962ae86f30c76014c07a8199073613540a7809300720eb4558808102f6066c3ad87f309ca0f8438387df0f6214ec1ed80950386054c012806680c315743ac8a230336291c0bd86d5156224c2028c3c5000e0e6c02188ad0aba03d4030831913660e9c3a9805110ba215c3af87f30336067c1eb8c9f09c901462ae8053148e1bcc028868b0db2192c242848b15561392030c04300ea1494289855d01ea001c04983ad00c221743af819b02f6230448a8a0713890186003804300ea144c2928093061615740cc84d5029e291c37980610daa18ec01c409391ee248c00a8a0680730eb455880df025208bc01c40618086291c36c868b0d121b541e280070aba1bcc45680f5067626cc17d8931016a02bc1d68ab1033e02041d1806102f61d5c3ad82af02621d1c3f9815309ca0dc42d883fd011101d62ae80f500ea0f7c3dd8a1314462e7c5234075809a011c2ae80f500ea217442b87150ebe1fcc0ae819f09ce02d400f848719b101d602680470aba03d452386f3173e1fe438a875f02ba067c05a801f09163362026c4350d16068a021c25d000e010c04c82ff05f20bf41e183df0f721eec3de87c10e8e29d40498915009a0394564830712bd01365118a1304ba0cec03a85230aa216340f786ef17321bcc63a847f0d121b6469580888087013402183c5038e01b403a800704ba24c404d823318ed026e60883d90066236a036cac91026350a028c0530ae22a042ad86430de5010e00380430a4627ba021c00701262454026825d073601b404d8051165a21dc4378033021a010a04dc007115a013404e885d0e2a026a04ec04d000e024c48a806d013a0e9c40580530afa04e40ab874304ae213a04ecac90e8a026e09c81568127097466e839315ea32ac6d788d680db315c5a18c78809b097419d800701ca03a407c806d122a013404b83c50386071c03a8d43103a1f0c1ef85231a86204c51185510de6284c40e8715102229bc36a86890db22bcc1d1815b18ea0abc1448287090a02260298b090e6a284203ac25d0256257a026c00701ca09741cd807500a214640264051965a04ac43f404d80ea001c072806d122a)) (q (ReplayFast.packedGroup 6 0x167c2ce8843021e06340ac80e30d9e04b428888050ffa095c529879d0e2a288c40888650dde080c6b1808b0606155404d8a8101ee01420bbc02d0a3a22f203fc9950bf200b44c688bd006224744c9807f008314a407788ff0436186435e86d70ae605dc4c7864515a20104428885d10ae0fc43ce8823069a0d54206869301ca2644662841c82ef14a407786bd0682016420481f7027d01fe01688bd00620d044ca898d0bf224744c986d7130a108c2b9812b131e05344c8841f02c21a7c2cf817711be0544421818d00fe0ea20bbc1df1b25058630686bd068205840f785c482c31af41a0841502061aac52884c109a2103c36288430c9a0b1432e8bd2829b183435e834103ee166c591822282571af43228ad1044e217442b879d10460d340ca8691132207b40b788fe806305840a68969123a26544c986d7131a221c4c38981025623fc3898031126e0c1410d8b3f065a07d43c98799141e15542a3885f0e22215c1e883cf02ee358c5408315055a017414b89850bea06162b98d3a811707a450c89850a4e12cc045412b871a04ac4c585f900a624dc46f8c1117e61d02095c38d029e1af450c820d030a24dc018cc11006204aa0c2c38d0d7a28644c2861b100e23a40a181d311be079c4218345021e0df4398812d01c22644571841f0a860de410e416192d205544ca414d92d226540a68155879a25420a6c3b5024f24744ca898d13260e2435e8155131628640938985131e2b44474814c82ab01d44c941278d7a0e2430686d30a26264c4ca86d7131a0ce401688bd1112221c4c38981143205540a18185130a24744748161194a04ac093857311fe083c11b824b033e018c42183f10b7e1aac0818969076e061c0d28991164617942f5840f0cba19a412c8533196a02ac1be886910c6219c056812d0efa288c3b38a75043a1bbc6b1855503560a44217858b03b20f3c54041ab9446358c18683d11501069620f85f5087e05b43e741038dca040a0cfc2370496210c2b9833909f6067c2e28ad70d3e26440d2841f0bea237c0b688111a7d067e32689030b7a2ff429e86aa830b01f4092811109e62a1442141558712091c32a8cf5194905362b9802d117a149c35e83890672214442b885b04ae208c53a8d3f11be0df419b8c15025a264448e850d0c561a3c0f688fe824f03d426086a50d96144c652820f0d7a0e2419c88890a5213446e7898d130a06ac1bd88ff131e08142fb8843048a24744ca86d70ae6183c5688591039a214207ac0751315035e054898f1326263435484c109a2035c27e854301ea25441c4837b1826329410285ef1086091448e8645167a164460140f5805a22f428e898f110e261c4c081390d7203d44ca40d7805a22f44c684d10d5202a44c789931112035c4a889cd132a04e428e84c1110e261c4c080f58ae614341ea83d3100a1ff438a8a2316ae29f206bc38906f63294102838a8153035c36180a91329035e06b88ff005a22f44448ba9170208dc125884309a213e42e0840918262614058895081af0e4c14f40a9911218343698c130726254447f80d701ea13e466280a90b9103d601688bd082a10242078985099e13dc29e80b10b36294419f833d1085035e3068c1312a216742838237024e1b94061c3cd12d102c66fa8990806f00dc0a64075931a10a44ca402d91d200b2033c6bb0a2d014e0ef85230aba03d44c38981043e1ff43a288130b1a290403a87f90fe61d7c42b8067033e323402986ef038202c424086810d161b6422487c50eaa1fa40c280d702aa030c287421f9426288c5f4421d8ae6144210bc6f30aaa1f7a103c1e507bd01063228ad110ba215c3ce882300820d32100c03303aa048442141fb800e279c01288d2824f092c42184d11931045e49b8117024d01f601889370402263c182803b041e081c127825315ee265408b807d024d045e4c981fd059a23fc0728887130e26040cc8117006622f44b488190f26283c3d58857131a2cac2b881fb0912085636b832d079e0f442a3870708ca11243a98781056a1c341ce805d03d2060c06b87f0840f00c449b8305005a2634100898f132a22f40188937041e081c08788df054a264a103c995006224dc01d80e5041e210c116891d132619145eb8b16840300c449b803b040208c4421810f11be074c4c94201932600c449b830501ca083c1aa8a0f10ae08044c2802d11fe22f44c680e5006224dc10783550f362d14182803b110e261c4c085271b0e2d3416d81d911be043c4218235123a265450788570f26217c36b8b171656358c24485470b062d42100c9930c1a020c4fe854316562652041c4090d4a133c40483330c9a2ff203fc69f0b3a0e9416440318076083c1b1835b0222080442182370466081c48e898f0222210c0fe88ff0246237c08e88bd01ca221c4c38981131a077c01889691326156403f4031917a26344c988df0ab219140ef83a30daa1bc44ca885b14ea00c203fc6450dba1bc442e875f0f0e01fc04182b1061a0b62100c1110e81054609089930dae054442e8ad1162e1bbc4c7863b0a86183420a880909f505460f388ff04361b5c090801d060a221c4c389810f3a28fc04d83550d26080c428885b0402095c53a89850a52102c27e8543006215cc28e81510a19080e6b18cea8403018c293821b0f3a2e744a886bd147e0cbc34883290efa) (ReplayFast.packedGroup 6 0x4442688a670d9e36b427c846b09222f1c5fe404386760eb40f0804303aa210a013c01d132a009c026c15512d1009e02c8529132626344ca8031003a01344c7895106560d2c01688bd1112014c47f83990442286415281f50d36009c46f4059932626344ca8031003a01344c78951065600b445e89cd0dae26044c2815512d2014c47f82210bee018c51881f5155a1e4c3cc85550a8e18f442f871116660612029c031059a00b44c98a9503a6237c01983b103aa08040b58842809b0d2c01689511112183432a804d00a6074c53288df026207540614053930a00b445e895111fe0e640a183cd1bea25a44c8828317890136306811300b20e640a1401d9326007446f804d03a624da026c02d117a264c4c68995003a237c029898b03be156435e86d7071228644c28527064d00764c9898d132a00c435e82cd005a22f436b8887130e260460a8937060a17e40268969003a01b403e85130d9e1b2c29489850ae602340908065041e022c47f8a9513b203ac6e1898f132209642f8841f057605b4099809280cb15cc19683050dae0d3403287930d4a130412b885f148a142420e8cb50bae264203ec993131a2654018801d00da305449b85f9009a25a4196802d060a1af416686d7130e26044c488ff011607d41a685550a8e1e4c507885f10ae0f3c03e8b17098229143128cb50c9616443ee407d926e0cb447f808b03ea150c45e888900ca01f4090804b022e01fc4c7408b841e08844c7860d0f2a01fc639406d982a24dc2fc804d12d200b435e88bd111213441a2810f030e0c74032820f00da13dc2b181ad0aca2ff432782ef0c6e066a036c02d117a1af460a89370bf201344b484d1021e01941078187068a033c36b8887130e260428986cf0d9614a40a184ab130a01b44288093159e263c2a187950a0e025c51b406d860a1af436b825710be32d432e837d025a087420f899102de179447f859b0442263a032c32d0dae221c4c3898103ea0d342a185550a8e1e4c3cd8a0f09ee217c53a88570d9e022a00ec031182a24dc4ca85f9009a25a4196802d131a264c35e88bd0dae221c4c38981003a019428986cf0d9614a44c28573011a13440878187095601b410781f5069a15542a387930f36283c42f8a7510ae022e1e883cf196a022c41c8b1680db222408784d1030e0c741a280cf0a5226140a18c15126e1af4036898f0f2a141c51b84ef012f103c34f8a2e80db25a445e86d7110e261c4c08093143e0df41bd80e104b201b457185790122158c4c88b2317f9024e196879310a228a41a68ddd01ee35b2046c3050d7a22f442183430b4e201c1bd899111fe096410285f5083e018c03f816d131e1dd45104065982a24dc4b4832d03320b34443898713020194072807d021e03741a788430aaa1e4c50781fd0f56215c03f898f0ae208544c488fe80ff167c51b4065982a24dc4b4832d00ca0244046807f1086024c5fe84cf0ac613da049c6d70582193c04981f5069a150c3c984f710be246c5e940938b4a083c5f18a3706422f8203fc88909a213dc0c385430ac60c7405581f517fa0af4176406592d20cb4444806509a213dc0c385430ac6159418e81f517fa083c32782f480cb25a4196884300fe150c2b1856503ea2ff410782c10c2d00760188c15126e26542fc804d12d20cb44c9800b0242023c00e89c900ca0e3436688ff00fe150c2b181f517fa083c11080d5131d01fe27b81b9036e133c0cb40658d7a28645e286d30c361834339867b05ea0bc401a80650d520dea00ec01d0062305449b89950bf201344b4832d005a26344c986bd117a1b5c44389871302144c36786cb0a52050c4c2807f0c761954376898f10ba216c3ce8a7507a20f3c1a6808b094d01fe0478121117a222403f809311fe018c04b800f099e158c27d81b7007e062c18f40978ae60cb41828987130218845918991083e177c2fa816d0f261f3c428834d08822b3c58b847d01f5024e1668a95083501fe090800b0822159444781b902960df2026c6bd005a0d0401983b103aa0804421808f02c601342b289c9036e1b3c070837c809b22245fe886d0dca193c178832310a901062a886b30dae15cc26181391986213c1ea83d303d220143fe8b830f52284c64e80f9009900c6020803112a1010609380408063010401688bd006224744ca8993131a01fc4c7864515a2215c411809711be03d41d7898f0676247426a812300362df404986c30d9a1b3c47f80d7006a103461784f7132209442b18565040a35ac5fe409795a2216c53a802d117a15640e5407f86de00b445e803100820cec4c689930c1a1c4c04b88df00fe02a4367852902860da44c2824111fe0a0c058407f81ca01fc42e871514f1025e19d83af02462df436780a880ff048c092811111be210c2ac8dff0741010648e802d117a26544c9898d126e17e4020895106560d4c03f898e810728b451d407f8c1a01fc29482ad0812020c42e84f90f3a0b7a03fc13906560c1436b8887130e26044c2842300fe264435d859b0bca17ac32e8259196a295c1ba407f860a0f4c1ea81390a3a15cc19586d7083e14444028a530f3a1ea4432809706ea32d42ea82d48083265449b85f9005a26344c98305117a00c448e86d7110e261c4c083410d7a05dc03f83b902a215cc0208985084604ac4c7814d1322107c2ef81610d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1828071016e24c40e280fd006201444fa82f9007d0146133801d060a01c400388d303d607ec082823d039e245406a88f4807f00c40e2830b003a001c182807103f6234c1a580b71262099c29381eb136622b44ed85f10b22013431d80510502018c06a8061110623d401780e502ca00cc1d88011011e058c5d58871007e0b0c0078565093612ec09d4051860a01c400e800711a601341338527136622b44ed81fb122a014447a8189005e1b7413d83bf0fda0bec3e8881301721404132403181fa071400e8007060a01c40fd88d3016e24c44d988ad13b6099c107810513ea17c4110821904520be4018881d10261e7451181550aaa0232018c52703d626cc45689db028200c418d82fb0f1a1e2c49087050f8a019409780e703021334396879a806307ac2938141136622b44ed830500be37942a38a1100ca132c20f8a0b00610146293855901e629fc3a2881305f201446f282fa820b099c29381eb136622b44ed860d004e141c20781050a6623d42ac80f314fe1d1440982f900a205046f28a8081fb071400e8007060a01c40fd88d3016e24c4133852703d626cc45689db0c42118c36c81d5041e07e44fa807f004e1054082880d11ea033c2ac80f31ac21bbc06e8a7f038e2174409879d0ebe03f20fcc5270be215c4110885d10ae1e743b482f900ca01b43c6831b083e09920eac6d90c420074003830500e2234c05b893104ce07e447a81d513ea17c431e804c83f315640798bd883ab0074003830500e207ec0e78105804e2fb408241cf860a01c400e800711a6099c29389b3115a276c0fd823d049208d448a880d00c60754030802e838b0074003830500e207ec46980b71262099c29381eb1abe008c3dd87c11416288c53a8141011a18842b886d913ea1bbc2a1855911ea0414107823d19da2452082ca3700fe009c34f86a50d4e1054207804b101a13cc0c785411516073c255408d860a01c400e800711a6019449881fb136622b44ed826701b620bc0da892100da083c48a834f13ea186c5e480e501e6141c20a840f11ea14cc04681051b6d050625885550b1902de46982670a4e07ac4d988ad13b605046af80230f76282c511817d1ac6038c36d8b73016d05064d988ad11a6276c1338317061e149c0f58305083e177c0e2817d0e1204dc2ba85110ffa095c51188111ac605020e2c313062e0c3c1828793141e095c42b8d630f1201a439481c5165906de5168788831318ec322893100660ec40ea832108360042030c8dd00c22c6a09dc3b10066075409d801103f2023c0c481b6820b041432541d78442075a13ac12509a505e6296838f02f1098619c838506d108c62978a9280df1844326859d00de141c2e284d104620982139c491091e1152136c6890bb909ae1ca8a97023a14b41b3836d0d520cf413084f8832f08dc562400d832e2fdc006426793de001c4c64119870e0ce408c426580be2ec206bc257143e36f2004c00901ad0236004808c80b3002402c426180120e2a098c0090261012e004804a83eb00240fa425f8012117a12ec00904bd09560048264835f00240d741a9801206a2128c0091b9d093e0048b9084870024668417f801205fa11dc009147108be0048ccc845b00245d4422b80123142112c0091275088e00483e8843f00241f7421d801211c210ac00908e5083600483ec840b00242f64203801211a2100c009151902ae00480aa82b3104464541558ae201946bd8b090dde1bcc1a680130db6086411540b182b205540b5814c80cf019c0584037806e02c20b7c16f016107f614180b083ef2c8c05841f5888602c20f7c3fb016107b66f680b081d703ac058417582ea02c20f4cd170161079e28580b0801b003405841df8ad602c20ecc3eb0161074e2b380b0839b173c4ee41cb92e602c20e0c539016106e62d080b0835b2c1c05841ab888a02c20d2cc930161067e56b80b0833735ac0584197970202c20c6c3090161062e5b580b0830f09e4058418584ee02c20bbc669016105b62d180b082d709d405841618d7602c20acc60b0161055635f80b082a31814058414d8bd602c20a5c5e50161051e2e7857e827f166c058412b8b9e04fa094c5fb0161049e30180b0823700444214117804a0072009c0f719c90046003880c8013004c0048011115e001c42141139b322852084c551159d01a61df83bd00d22b3a082c0890fbd03e60358db881eb0cb41ce40e382fa080a06bc4090a56046a06ac52700c6075a030c32d03d62ee407380f70dba1e4c3cd8a0f0f562d143de885702b629841df83bd159e2e0c36385550a8e1d3c03087c481870bec0da87088163264400389f881530cfc54c403d86da0d94353803c813704941b64097870e0ce4049c14506f902362b1819107622b8c094408b8c26127203ec6ef020a1bb2036c089105d01960738108806f181c1f583fa8017106427c800b006d01662058405155d014e23b8019001e005c1f483ed09e9013655681470d222e9a021c41f0e1d010602f81e902b500c63fe87d10a12160422040278c1a1e5200ec981130e221c4c9898d132a00b445e801d12a2009c020898a804f00740188995004e24dc02683ad0676014c0218125054d014e19d83ad057e08cc1b286cf00a60e8c5ed86a117fa195c1798495093213d2029c3ad0dce3382021c02d00860cec1d688891086) (ReplayFast.packedGroup 6 0x1c093801503ee050c0cd83770c4206e401789b3115a276c211851d038227d4110809d00c2283c02e885700d1004e133801d00ae00c4182807103f6001c46981eb136622b44ed80130166012c4fa80290d4a147401f852902a2016466284f501ca09cc02a8032807f099c1828071003a001c469851d00521a9c018801503d627140408063122a00fc02380b712cd00fe00e8007060a01c446989c50102018c48a8423006200a40b686a70d4a163c0fd80570026012c4fa80b3002a0394079803f11ea159427d83f108221254027896707762e74017879903122b92040c42304ce0c14038801d000e234c28e8031005205b435386a503f6015c009804b13ea02cc00a81eb136622b44ed803301ca03cc47a856509f60fc42088495043e00fc0408967009e24540d9806112620594017408182722e74527815a809f02941c6816b06fe093c0708077018a06c201fc029006205b41828071003a07ec003801301661a9407288d301e623d42b284fb0822087c02589f5002a089c1108931122a059401783bb02de259a019cbb902ba220c34683310e8a02245118ddc805300740038031024e099c182807103f6234c1a580570026012c4fa80b303d626cc45689db0a3a00fc48a8221009e271406a80630bee23d44418061009a00a45b8856501ca00bc31d8931061604ec01983b101222d1c25d815904a5013e11080b30a52016425c845500aa075c44188f501ca295201fc267060a01c400e800711a61474018812703f6015c009804b13ea02cc0f58281009e050c211838d0a52016425c896708aa04e40478055007e214a027c267060a01c400e800711a61474018812703f6015c009804b13ea02cc23c801503d60534058825912ce0cac09c804706ea03dc3d08a0b144628ec2b8808c809702cc094813f01a1004e133801d00ae00c40038015060a01c446981eb03f6004c09f851d0096150c2b1853d11ea2944079804701ba24944b3404b84ce0c14038801d000e234c28e81fb002a133c0188013027e03f4094805703d626cc456834b13b627f44e28423029605340bb804b01be039407984fb11ea1054027891500c603ac0c280a5002212ac055818f1a3a020401783b500c2083c51b40eb800e259c0fe8170809f04fc003801503da05d44b380110776013c07540df808e2ee44b3806303da2452025c9fd138a04a400a86d309ee19b4072818b17720a645af4013803a001c4fa830500e207ec2678057006200544698267009603f406f885110ba08243e1879d1abe0c2c17c801281bf15c456580de813b082c04e40fd86520cb4075c6ab0dce00ba009c065136622b4182834d0026083c10c82210e0224543b680eb04d22f944b340df8a3a14cc003801503d626cc45689db060a1f7c07787930f36283c12b8a750f7a215c6af82f9017a150c2ac88f501be2834376802f0daa1a2c68e8a510ada0d045d6850c81bf150c0038533099e1914498812701be03f4017822507620644090846e81fb0c2c1dd83bf12ce078c48a838d03b1037e2998007002a1aac373802f07760efc4b381e3013b24541c681ee8097007400389f50a66015c01889b3115a0c1403888d313b607ec133869f0d4e05b404e80df0c8618f43ef80ef0f36283c53a87bd1abe001c28e84cf0a6600540f589b3115a0be405e85430ab223d402580bf0a5200bc21183bb077e259c0f180fc817b16342c380bd0d9103be032806c81bf001c28e853303d626cc45689db01be283c032806d01de217442d87c314ea04143d28d5e820b001c06f8a0f099e00542a1855911ea012c2948423017e00bc1dd820b12ce03f60b7891481df15c410b40df800e215c50686f3005e156447a80bf832225c204ec267060a01c400e800711a614744fa8057006226cc45689db1262089c322804d017e027401f8317138a037c4b381b7017502760f58d5f144a008c56a8b310f76155407386d91416027205fc1eb09520c4c3dd8023017d037e35389f5002a17dc48a80b7871a05ac1bd4057803a014600389fa809f001c1a48345141100c600e8007060a01c40fd8031138a14a430c89fb009e27d420480510cea04ac2254051881214a41a5854f0bd21fdc2e685430d3e1a9c2cf80e51a02004406e810f01be00bc1d283ab05c20ee2027c01d000e00c44e2830500e207ec00a89fb143213544d988ad11a6276c133859100a2190c31e808f12ce0e3448a82210be6015c032834d036a013c346832f0fbe03dc31f85470c65015e11081eb0f361e645078b45142e1ef442b85b714c2357c06d806906221c6459683ff038603dc02b8152811f18f43218645003a001c133830500e2234c0f588ad0696276c0fd836f06560e64140808f0f76357c1e282f907760bec01780af031223d40798a9f15de2852047c30500e2007400388d31416288c0474051803a001c01889c5060a01c40fd89fb0a52099c46981eb00a224540778967065600fc6af8a2516621eec2aa86d91416288c05d808f8026023201fc01d000e0c1403881fb0a5224540778967136622b44ed8267007e283c42b87890de6283418b85430ab200bc49888f500660954025403f803a001c05d803f1261014611085f3009900fe00e830500e2001c4698a1501ca03cc47a801d000e0c1403881fb0a520eec017816500660954617880c8063007400389fb003a)) (q (ReplayFast.packedGroup 6 0x9d40e484f1014e0afc1028569092e126417940a9800e009405488d300162dea054c543013f001c01289150dba005437783bb10ba259c38a8389194a28640728b4d138901ee0458111035d011e1228233008e0e241ae836106ae1b3c043809b09f2088c1c0807a810f03d426884f9092215a45e3807b805e00741dd800712cd011e1238233048a08e410782cd0a8603c41d683b305ce0ba41b18359005e03d426880470ad211e424884f9034e144c29686c100f6007400383bb13ea001c4e281eb000e015c36e86ef10ba216c38a875f0efa29d46f2891500c617dc1de8c55077e056c149808f025a096438f8a8b02f6021c1bf88da810f035c043819c80f700b400388d2808f03d4268854308ea14f429f80a900f600b400380150d56051c02384190a5a234a016c02d117901ee0a7809f003a053c2688007002a1aac0a38047083201ec28983bb000e005402b81eb0dba1bbc42e885b0e2a29d42c684af019a07ac096815b01f205241bd8187015503e659d88fa81eb080c10e856881e3299c08d40ed83be07ba075c7950079009e013803c816702cc49b40e9883e010428884c9026e02da06dc6d90db6020206bc1dd19a902ee3098529011606a41ae8bee808f14a40234067821e048410140618d72095c50f80d70f92177409e806080b717d420f82630d72130c26f87ef0fea095c50f80d70e6e1f242ee813d087610fc2cc85970962016c09d403d9262001c48e400b922a002c4f380db00ce27d44e289b3115a0e1c01e89fb126201cc1d6802f0dba02ec13340db8d7a1382005c3870d7a0ce4033811d194a036c0a28a19007a002c49886a1048a08cc11540db870e297a033c6bd070e08c403340b3800e2532053c215043a080c2b48052813713441064091862e0c3c038403983fe00e2025c645009501e61ca803c80eb15942b180b280d701ac1334073952e16d45fc880c80d707ac0f288d311ea0e54076404b844e013201cc305176900964fd8039070a012c4698995004a279c039806b041e08e4120893113ea191400a8cc1138a108c03a8dd110ae208c0ca816e80eb265401c83850096234c01289e700d600546608267138a09044fa823912621914039836311ea03a40d5406b8072265402588d3004a279c1308125022200441378385002a330430d81348073265402588d3007227ec03589e712ce26cc4568015072633044e286850a3e04e41dd897f066a0cec66e88f5126201d41e183c507be0c2c18b8091011e186c133855900f2215c40a86f313fe029a03cc7470f46055c0ad80f100aa33243b040758096234c4b3806b13ce04e41c980151982271428f803913f61eec3de8a230e8e055c072836904ce09042ac89f50c8a1bca01cc04b11a600e44ca407394ce2a946da809b101901ae02588d3004a2652025c391002a01cc03c804b126216bc30d806b0da620340b4833d06d101ce11c8931009701d40258073072200f203ac04b072204741288075047e00540de4075823a0e441b4869d0555012e1c882410096279c08e852d0459012e4fd8015072e18541268231129a012c1208075001a24c403f832101f22032025c3910095034e1e28a61078601c2051c0a70bcd025e1fc80ea805700ac10980fb0c5203d40df80d30e05024e24486230161019e00a817f0232019c0d68247001a24c2033c1190672271400a817f13ce099c2908067039a130c20f809300f20da440680e5022a057c4fd859f174223d41bf8af90fde096452685ef143e09b2049c119046e34bc4064067802a30c2006c015007a05fc4f389c504ce183429089fb0aa2130c00681150a8a25fc08488570fe6137c03383f1150d019e00a8237049620341dd809712cd0036133803d11ea0794006403d938a00544fa8267007a27ec4bf86450676113447a80670ab2279c3798a730a5a028c42b8127122a208c2b7403d802a099c4fd86450dba1bb442b8823007a279c539861b024e15bc48a403d8c8a0fdc01e85210aa2083c223403d80ce23d408a83f706da27ec3228dd110ae1fcc13385210aa200f2033c3f704ce14842a989fb0c8a1bcc42b87f3007b130c26f400d859a271400a817f0c1a003401e8197101900f61258549007a0cec1db400d802a05fc03c820f0482245400683130bea025c4b3826318360f7a006c33f002a26540fd8067072a024c00640318062036a03ec03100f9030e01880c280d300c4034414d80623092053c031014d04ee0188a10825f00c417d40fb806203ea095c0310b5504a601881f2820b00c46ee40fd806233aa075c03104b5038e0188d2481bf00c45fd40d580621e22068c0310d8d02ee0188b48816f00c454040b18062192a052c0310dfd02760188448812300c4386408f80622e0a046c03117cd020601887de80e300c4384406180622ada02cc0311711013e0188b2c8097090403c400b823a14b41ca800b006a3292023c16102a21b4a020c6b508f500fe2938040806718445e4403193b6001c4c34029989e1e942aa8c9080270c141338071003a001c0fd89db115a26cc00a803100ae004c310812703ee066c0a186cf005224540e5829912ce141c19589f5077600bc0dc893101760b9450785470aaa1ef4168402983f6001c469834b024e00540fb814303d626cc45689db05020e6401489310436355c3dd8a0b14460d3434680e28053) (ReplayFast.packedGroup 6 0x363c68007002a18340018011016627ec00081fb16c2234c369851304ce28644e289b3115a357c17c800900c6034c63c896701860efc0d185bb005e1d14349801b069a23d410781348013001c00088d3000600541338d5f05f207ec50c89150636042401980ad0219000e000800711a6005413381eb0c1a27ec369851303f628644e289b3115a000c0598b61001224540058d5f001a05f404881bb078a15d41df8967005e03b41a0802106fa01bc1bd88f501c2308408a807503e20eaa006c2f9062e24540f589b3115a1e4c3cd8a0f04ae29d442b81411ac60354364896701d203b2005c7bb0f7a1f045058a230e8e29d40328cfd1ac6367c0a08049010100260f584a9062630ac3dd87c10046039c5058a2314ea01246b181410061000e0f58007002a009448a806309520c4c42987bd1ab604b43a38b6f12ce361c19c8cb08003002c00e8007002a000411880cb001a0042000c01d000e002c30689fb04ce0e3c1cb83950d9e259c48a80b3065600040018b9d147e083c02081af0a0e049c00480270d3e1a9c4f3840701fe005c1dd88f5017e00ba001c9b3115a16a43cd8a0f14561ef442b80030026279c2048034802733f42a886f30dde1a2c36c80b1090a145426f4001803a001c4e28397071e002c30680150846004c4f38001027e052c0f4866d0b8d0006005860d003a001c133851b071e259c1ca80b3065627ec1cb89150d9e00542fa82630002010c002812d006a1054111809b021605c40818349114e064c3004035808203ac2e287f700760802009c01d000e2714005860d04ce146c1ca80b3071e259c19589fb072e24544d988ad09aa154408981e700b604042fa8263083e0fc41f9800100c203ac3c982a88017002c126803d0165002e0058013003a007c003891513f6186400e8007002a2d6c0598a31141e1ef442b8007136622b41338571078a2b2c67e81e301bd000e1898d57078604a40014013803a001c00980b300f20042005c00b003a001c48a80250195002e00580070039002e140824d0166002c4ca4005800a01fa000c21b06260d343cc8a0f0e221ef40008296805b1d1c5078c55018500ae07987bb0f7a282c3a38b1b18aa00aa00dc0f30d0d00662fa8d12801f00640074011808a053c008803500590046008814f005a002e003800b12cd0046008801b005900460088117029e029a022c01d002207ea01ec01d006b001c012401b800e00440fd839500e603d40b84011803a099c003802513f6004407a807d005e23d41dd89670016234c00d80e30ab2027a00dc00713f6004407a802f00fa23d41dd89670672099c2ac86dd004a245400a8035194a083c02280fb008e007c12f84fb00360fc43194035824a044411d401b800e27ec133801100fa23d42ac80f5005e009448a806b002a144c296852911a6271403183bb12ce05141c4801f0bee1de404f885d041e1df40544011800e009448a89b300d6005413588d3019a259c00d85130a52108c4e283bb0272018c6fa802f02b605440fe87450e92007c55387110bee0f1401a801101e2033c09e86d1041e07a45b382930b1e0c6404b85b6806b001c4fd801b04d6234c0128915019a259c29489c500d6099c1dd802f00c6144c09c815b0e8a288c19d811b029223d436a87268037001c0668967007a006c01a81710dce052201ac007002a03e4066803d0036097c2b1853d0d56090c662836b023a00d42058086807b001c52c401b800e03344b383bb005e054409d801b027a00f440681490dca014a09dc151019a03e4071801104be044409d8086819b0e24608814714ce033400840f9800e1aa407c80fb005e30445bd40fb819a038c04d40f98d4203d40a881490135003e00b800f0021029e0fd898a80a71a8427a825f00a61ba4249849501ea03ec07c403d814e00f2023c047007901ae035803c80e701cc01e41558b9600f20a8c275007905265ee803c817f02fc01e414797f200f20a2c1a5007901fe03f803c827b072401e413b870200f2098c131007900ce019803c826f059c01e413584ba00f2093ca37007904860e9803c823b2db401e411b83c200f208ccd410079045616682c6821f2f3c01e410995be00f207dc2bf007903e6179803c81eb0eb401e40e3846600f2066c24500790296124803c81470c8401e4085876200f203ec3b3007901562aa802a808b091c01e40218ab2079401040418caa00f2010cd610b0e1a2c40882570081007e4fa8007131d001611a803c8007358c051400194c2086c1898005019a00043c28b1b078228b4001400580aa011418983df03a2357c530820704360f0c17e83c9000a21643cc8d630cb60d34072802106620cbc58485470aaa154409d899f12a605e445f4005808a086c3c282d705b2007c2458641010a1c8438e87231366248465980a50db601f2000c04506260f7c0ed8a61040e086c066808f00e21e143bf8001000a24841a68a0f10ae001c00140cd94c20c4c1ef81db008a086c3cc8b9d1636001c027400387be076c022808f0efe000409482071ac6000c0278005014701f436d80a301bd0016047877f000a116407182b880070c1458d86dd065a06840344001808a000c0008021003e0d543cc8a0f0f0a215c15c8d6300d102ae18286dd188a01a2054c29304b22bea023c047003a001c4fd88f5015200bc053c3ad1776))) (q (q (ReplayFast.packedGroup 5 0xa2c02686430c7a02f42a386c9029a162a004ca0b1afe0022009c1eb1abe2b543dd80e70011003600e800711a614744fd81eb0272003405980250022245418986450c72356c51286db0db201742aa83c3078a1782006c36f13f6234c0f589b3115a0d2c08f839901ce0a0400487bb0e8a0f7c0ad80b5078a0f0c195812f01060352004ca0b144601b40094003803a000400381fb002a234c50c89c50006007c13385270012003403189fb000e26cc456801310ba1f0c38a8d5f18f2068c1888070801b00241338003003e001c00a800103f628644e288d3136624540128057016600343dd8a230027041456580da801b24543c6852703d626cc4568d5f06160be4006831b012a017c2598013027200fc3a28747144620542b8802880271ebc4d9896707b600dc36e85f1083e04146508440801b0c2c456804b012217c41e280188013001c00a800103f628644e288d304ce149c0f58003003e26cc456800d00262454012800900ae02cc3cd8799141e2d1453a8a1710ae357c0a08cfd0ae20c2c17c809d0f221ed400b831b01aa026400cc03712cd005e17c81eb0a4e05046cf8095007e02e409c81330a060f6c044812b04f5004e0068007002a00040fd8a19138a234c13385270006007c4d988ad00c617dc02884a9002202cc11081b5052a01343cd8a0f1abe31e431e8b4510ae0c440d18cfd016d0036001801f000e005400081fb1432271446989b3115a1eec3de8a0b16de002448a806304e200440da80b28013000c00f80070002234c4d988ad004a03bc0594003800e005400081fb1432234c4d988ad0c1a1b4c13389fb000600440208005016605cc004800d0f76282c00d81b5105e23d448a820f13b204c40848137006633d403b869f0d4e13bc30080c50182063c0d8400d8012001c00a860d00060044059800111a601044fd86d30a2607ec1338a19138a26cc4568d5f0616003448a8109026e00cc20a807701420324501867e801b357c17c81eb00c631e40da87930f36283c3d58b4514ea215c6138d9f1b0e056c0d1814119fa2484073813901a202dc047804f05661b8c5194009800e0054306800111a61b4c289826703f628644e288ad0f1a004c6af8009001a0be418c80630f3601c45a281a28027001c00a860d0006004405989fb000207ec5b088d304ce07ac3698513028616a450c89c513661ee43dd87c1143e288c00d8a7519fa23d40a0803101b61bbc37680930c4a004c48a80a30242046420f85ac80271ef43a387b9143e1eac003800111a600440598005008207ac30681fb13660a040318d870032056c072802b027e067c0c681f5025a00bc0aa822f15fd) (ReplayFast.packedGroup 4 0xf0c146821100b10016133801d0002001c469801503f6000c004801f000a00940088389024624541898967017627140318d5a800b002400f8267003a001c4fd800111a607ac0fd89b3115a000c059800d0f721eec1048a0b00ca001448a838d12ce2e7450a820f01ca03dc04589c50a4e002c09c80390df9001600687bb1446282c00e800713f602cc133800111a626cc45681b5000a28fc6b1868d01f900160018267003a001c45689b3033227ec059800d0f721eac3dd8a0b1446003c0178001050200141cc400f99fa1b7458d8a29159e0154506400d803a001c4fd80b3060a099c0cc800111a607ac4d988ad00060f7c17c800f050212a463c8399000a00bc19686dd077e030c0478793141e1d3c3d5885719fa02ac50686290c4a0e7452280d903050016004801f000a000400e81fb000e0d040878135010a2c4c0068075014a103c033809b09f5003e0018267003a001c00088d313f607ac1ef8009003e18344d988ad03f624541c689d912ce0f141dd802f001e04dc00280850d3e2c7410f400f862e024406a8a2d02f9002613380010012000a006c10f010a2c4c0074009803a001c4fd88d303d626cc456851d001a259c1c68389122a02cc110801306260c44004874510260c6400b81a3005a013c42b857100d1005e110851d00c6)) (q (ReplayFast.packedGroup 2 0x7ac45689fb003615643dd874501ba031c1ef82f9009e070c0df8153136a0a243ad8a0f06a9002600e8007000a23d4133800111a607ec00189fb000e0e244b38011136600542ac84a90f76288c379863b0c8a007c00489c501760d8403d400989521ef45b787470f820c4c0f5852700c6174c06b8853011a) (q (ReplayFast.packedGroup 1 0x24541c9838d0166259c07981070f36283c3ae87bd10ae27ec1ef8a9f015e0352004c0010502000c004839906de0074003800511ea234c05980f304ce) (ReplayFast.packedGroup 0 0x40018267003a001c45689b311a607ac00288f50012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724139 : (runProg 6 (evenMask 217) (s1724139,get4 s1724139 0) p1724139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h58 h120 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724139 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z827 1),Z1735,Z2677⟩,⟨⟨Z262,Z3906,Z262,Z262⟩,Z970,(R u37 Z1909 37),(R u57 Z2919 57)⟩,⟨⟨Z460,Z3985,Z460,Z460⟩,(R u7 Z1148 7),(R u43 Z2181 43),Z3319⟩,⟨⟨Z612,(R Z4065 u96 96),Z612,Z612⟩,(R Z1392 u95 95),Z2437,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,Z879,Z1788,Z2700⟩,⟨⟨(R u71 Z321 71),Z3927,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1006,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,(R u120 Z1221 120),Z2234,Z3375⟩,⟨⟨Z682,Z4086,Z682,Z682⟩,(R Z1494 u95 95),(R u121 Z2525 121),Z3574⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,Z905,Z1843,Z2762⟩,⟨⟨(R u71 Z361 71),Z3947,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1056,Z2064,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z514,Z4024,Z514,Z514⟩,(R u121 Z1274 121),Z2325,Z3427⟩,⟨⟨(R u7 Z720 7),Z4109,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u31 Z1557 31),Z2583,Z3618⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,Z924,(R u37 Z1883 37),Z2824⟩,⟨⟨(R u65 Z424 65),Z3966,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1107,(R Z2140 u58 58),(R u57 Z3117 57)⟩,⟨⟨Z579,Z4044,Z579,Z579⟩,Z1328,Z2351,Z3469⟩,⟨⟨Z772,Z4134,Z772,Z772⟩,(R u37 (R u1 Z1666 1) 37),Z2620,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z847 65),Z1752,(R u124 Z2681 124)⟩,⟨⟨(R Z272 u5 5),(R Z3910 u96 96),(R Z272 u5 5),(R Z272 u5 5)⟩,Z982,(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨Z469,Z3989,Z469,Z469⟩,(R u71 Z1174 71),(R u43 Z2191 43),Z3325⟩,⟨⟨Z628,(R Z4069 u96 96),Z628,Z628⟩,(R u124 Z1424 124),(R Z2459 u64 64),Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,Z884,Z1819,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z332 71),(R Z3935 u126 126),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1020,(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z488,(R Z4010 u112 112),Z488,Z488⟩,Z1235,(R u124 Z2263 124),Z3385⟩,⟨⟨Z694,Z4092,Z694,Z694⟩,Z1498,Z2541,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z909,Z1864,Z2773⟩,⟨⟨(R u71 Z367 71),Z3951,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1074 u69 69),(R u57 (R u43 Z2076 43) 57),(R u124 Z3088 124)⟩,⟨⟨Z531,Z4029,Z531,Z531⟩,(R u121 Z1280 121),Z2333,Z3436⟩,⟨⟨(R u71 Z733 71),Z4115,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u31 Z1562 31),(R Z2591 u122 122),Z3635⟩⟩,⟨⟨⟨Z178,Z3886,Z178,Z178⟩,Z940,(R u101 Z1890 101),(R u120 Z2839 120)⟩,⟨⟨Z444,Z3970,Z444,Z444⟩,Z1119,Z2145,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z587,(R Z4050 u96 96),Z587,Z587⟩,(R Z1338 u122 122),(R (R Z2379 u112 112) u126 126),Z3486⟩,⟨⟨Z776,(R Z4147 u112 112),Z776,Z776⟩,(R u101 (R u65 Z1692 65) 101),Z2643,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,Z1756,(R u120 Z2686 120)⟩,⟨⟨Z293,Z3915,Z293,Z293⟩,Z993,(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z476,Z3994,Z476,Z476⟩,Z1187,(R u43 Z2195 43),Z3335⟩,⟨⟨Z635,(R Z4074 u96 96),Z635,Z635⟩,Z1434,(R u57 Z2490 57),Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,Z1825,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z338 7),Z3939,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1025,Z2022,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z496,(R Z4016 u127 127),Z496,Z496⟩,(R u57 Z1245 57),(R (R Z2271 u107 107) u112 112),Z3395⟩,⟨⟨Z700,(R Z4100 u126 126),Z700,Z700⟩,Z1534,Z2560,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z913,Z1868,Z2786⟩,⟨⟨(R u1 Z389 1),(R Z3958 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1088,(R u121 Z2100 121),(R u124 Z3098 124)⟩,⟨⟨Z547,(R Z4035 u96 96),Z547,Z547⟩,(R (R Z1312 u28 28) u58 58),Z2341,Z3445⟩,⟨⟨Z758,Z4121,Z758,Z758⟩,(R u31 Z1569 31),Z2595,Z3653⟩⟩,⟨⟨⟨Z184,Z3898,Z184,Z184⟩,Z947,(R u101 Z1898 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z451,Z3975,Z451,Z451⟩,Z1126,Z2156,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z593,Z4054,Z593,Z593⟩,(R u31 Z1358 31),Z2385,Z3505⟩,⟨⟨Z785,Z4153,Z785,Z785⟩,Z1712,Z2650,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,Z873,Z1761,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R u7 Z312 7),Z3921,(R u7 Z312 7),(R u7 Z312 7)⟩,Z998,(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨Z480,Z4000,Z480,Z480⟩,Z1199,(R u43 Z2227 43),Z3353⟩,⟨⟨Z652,Z4080,Z652,Z652⟩,(R Z1441 u96 96),(R u57 Z2503 57),Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,Z901,Z1837,Z2748⟩,⟨⟨(R u7 Z342 7),Z3943,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1049 u5 5),(R u120 Z2049 120),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u43 Z503 43),Z4020,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u121 Z1265 121),(R u37 Z2294 37),Z3412⟩,⟨⟨Z704,Z4104,Z704,Z704⟩,(R (R Z1552 u96 96) u126 126),(R Z2566 u58 58),Z3614⟩⟩,⟨⟨⟨Z156,Z3877,Z156,Z156⟩,Z917,(R u37 Z1874 37),Z2798⟩,⟨⟨(R u1 Z405 1),Z3962,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1098 u30 30),Z2124,(R u57 Z3110 57)⟩,⟨⟨(R Z570 u28 28),Z4039,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1319,Z2345,Z3452⟩,⟨⟨Z765,(R Z4129 u126 126),Z765,Z765⟩,(R u31 Z1577 31),Z2615,Z3660⟩⟩,⟨⟨⟨Z190,Z3902,Z190,Z190⟩,Z961,Z1905,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,(R u31 (R u7 Z1137 7) 31),(R Z2167 u122 122),(R u31 Z3231 31)⟩,⟨⟨Z598,Z4059,Z598,Z598⟩,(R Z1388 u95 95),(R u43 Z2395 43),Z3510⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4161 u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1728,(R (R Z2668 u56 56) u60 60),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,Z833,Z1737,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z264,Z3907,Z264,Z264⟩,Z971,(R u37 Z1910 37),(R u57 Z2920 57)⟩,⟨⟨Z462,Z3986,Z462,Z462⟩,(R u31 (R u7 Z1149 7) 31),(R u43 Z2183 43),Z3321⟩,⟨⟨(R Z621 u5 5),(R Z4066 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1393 u95 95),Z2439,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R u1 Z38 1),(R u1 Z38 1)⟩,Z880,(R Z1813 u107 107),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z322 71),Z3928,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1008,(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z485,Z4005,Z485,Z485⟩,(R u120 Z1224 120),Z2236,Z3380⟩,⟨⟨Z684,(R Z4089 u112 112),Z684,Z684⟩,(R Z1495 u95 95),(R u121 Z2529 121),Z3575⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z906,Z1846,Z2770⟩,⟨⟨(R u71 Z362 71),Z3948,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,(R u57 (R u43 Z2067 43) 57),(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z520,Z4025,Z520,Z520⟩,(R u121 Z1276 121),Z2329,Z3432⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4112 u126 126),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u31 Z1558 31),Z2586,Z3619⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,Z926,(R u37 Z1885 37),(R Z2829 u56 56)⟩,⟨⟨Z436,Z3967,Z436,Z436⟩,Z1109,(R Z2141 u58 58),(R u57 Z3123 57)⟩,⟨⟨Z581,Z4045,Z581,Z581⟩,Z1331,Z2362,Z3477⟩,⟨⟨Z773,Z4135,Z773,Z773⟩,(R u37 (R u1 Z1672 1) 37),Z2632,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1753,(R u124 Z2682 124)⟩,⟨⟨Z285,Z3912,Z285,Z285⟩,Z989,(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨⟨Z470,Z3990,Z470,Z470⟩,Z1182,(R u43 Z2192 43),Z3327⟩,⟨⟨Z629,(R Z4070 u96 96),Z629,Z629⟩,Z1428,(R Z2460 u64 64),Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,Z887,Z1821,(R u37 Z2712 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3936 u126 126),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1021,(R u101 (R u71 Z1999 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,(R u57 Z1239 57),Z2264,Z3386⟩,⟨⟨Z697,Z4093,Z697,Z697⟩,(R Z1499 u95 95),Z2553,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z910,Z1865,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z369 71),(R Z3953 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1075 u69 69),(R u57 (R u43 Z2080 43) 57),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z541 u107 107),(R Z4032 u126 126),(R Z541 u107 107),(R Z541 u107 107)⟩,Z1288,Z2335,Z3437⟩,⟨⟨(R u71 Z736 71),(R Z4118 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u31 Z1563 31),(R Z2592 u122 122),Z3645⟩⟩,⟨⟨⟨Z181,Z3895,Z181,Z181⟩,Z942,(R u101 Z1892 101),(R Z2858 u127 127)⟩,⟨⟨Z446,Z3971,Z446,Z446⟩,Z1123,Z2148,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z589,Z4051,Z589,Z589⟩,(R Z1339 u122 122),(R (R Z2381 u112 112) u126 126),Z3488⟩,⟨⟨Z777,(R Z4148 u112 112),Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),Z2644,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,Z866,Z1757,(R u124 Z2687 124)⟩,⟨⟨(R u7 Z303 7),Z3916,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z994 u28 28),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z477,(R Z3997 u126 126),Z477,Z477⟩,Z1193,Z2223,Z3337⟩,⟨⟨Z644,(R (R Z4077 u96 96) u126 126),Z644,Z644⟩,(R u124 Z1435 124),(R u57 Z2493 57),Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3791,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,Z1830,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z339 7),Z3940,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1041,Z2029,(R u57 Z3012 57)⟩,⟨⟨(R u43 Z497 43),Z4017,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u57 Z1248 57),Z2276,Z3397⟩,⟨⟨Z701,(R Z4101 u127 127),Z701,Z701⟩,Z1543,(R Z2562 u58 58),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z914,Z1869,(R u120 Z2791 120)⟩,⟨⟨(R u1 Z392 1),(R Z3959 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1089,(R u121 Z2109 121),(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R Z567 u28 28),Z4036,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1313 u30 30) u58 58),Z2342,Z3446⟩,⟨⟨Z761,Z4122,Z761,Z761⟩,(R u31 Z1571 31),Z2597,Z3654⟩⟩,⟨⟨⟨Z187,Z3899,Z187,Z187⟩,Z948,(R u101 Z1899 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z452,(R Z3978 u126 126),Z452,Z452⟩,Z1127,Z2158,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z594,Z4055,Z594,Z594⟩,(R u31 Z1360 31),(R u43 Z2388 43),Z3506⟩,⟨⟨Z795,(R Z4156 u126 126),Z795,Z795⟩,Z1723,Z2651,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z875,Z1763,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R u7 Z315 7),Z3922,(R u7 Z315 7),(R u7 Z315 7)⟩,Z999,Z1957,(R u121 Z2937 121)⟩,⟨⟨Z481,Z4001,Z481,Z481⟩,(R Z1205 u56 56),(R u43 Z2228 43),Z3359⟩,⟨⟨(R Z675 u30 30),Z4082,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1447,(R u121 Z2516 121),Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,Z902,Z1839,Z2753⟩,⟨⟨(R u7 Z343 7),Z3944,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1051,(R u120 Z2053 120),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u43 Z506 43),Z4021,(R u43 Z506 43),(R u43 Z506 43)⟩,(R u121 Z1268 121),(R u101 Z2307 101),Z3415⟩,⟨⟨Z705,Z4105,Z705,Z705⟩,(R u31 Z1554 31),(R Z2567 u58 58),Z3615⟩⟩,⟨⟨⟨Z157,Z3878,Z157,Z157⟩,Z919,(R u37 Z1876 37),(R Z2804 u126 126)⟩,⟨⟨Z410,Z3963,Z410,Z410⟩,(R Z1102 u30 30),Z2126,(R u57 Z3111 57)⟩,⟨⟨(R Z571 u28 28),Z4040,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1322,Z2346,Z3454⟩,⟨⟨Z768,(R Z4130 u127 127),Z768,Z768⟩,(R u31 Z1579 31),Z2616,Z3661⟩⟩,⟨⟨⟨Z191,Z3903,Z191,Z191⟩,Z964,(R u37 Z1906 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z456,Z3982,Z456,Z456⟩,(R u7 Z1139 7),(R Z2168 u122 122),(R Z3232 u64 64)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,(R Z1389 u95 95),(R u43 Z2401 43),Z3512⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R (R Z4167 u126 126) u127 127),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,Z1729,(R u120 Z2674 120),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3724,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z840 65),Z1749,(R u120 Z2679 120)⟩,⟨⟨(R Z269 u5 5),Z3908,(R Z269 u5 5),(R Z269 u5 5)⟩,Z973,(R u37 Z1911 37),(R u57 Z2921 57)⟩,⟨⟨Z465,Z3987,Z465,Z465⟩,(R u71 Z1161 71),(R u43 Z2185 43),Z3322⟩,⟨⟨(R Z625 u5 5),(R Z4067 u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1422,(R Z2456 u64 64),Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,Z881,(R Z1817 u107 107),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z327 71),Z3929,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1018,(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121)⟩,⟨⟨Z486,Z4007,Z486,Z486⟩,(R u120 Z1227 120),Z2238,Z3382⟩,⟨⟨Z688,(R Z4090 u112 112),Z688,Z688⟩,(R Z1496 u95 95),(R u121 Z2532 121),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z907,Z1853,Z2771⟩,⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1067,(R u57 Z2070 57),(R u124 Z3086 124)⟩,⟨⟨Z522,(R Z4027 u112 112),Z522,Z522⟩,(R u121 Z1277 121),Z2330,Z3433⟩,⟨⟨(R u7 Z723 7),(R Z4113 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u31 Z1559 31),(R Z2588 u122 122),Z3620⟩⟩,⟨⟨⟨Z163,Z3883,Z163,Z163⟩,Z932,(R u37 (R Z1888 u5 5) 37),(R Z2830 u56 56)⟩,⟨⟨Z440,Z3968,Z440,Z440⟩,Z1111,(R Z2142 u58 58),(R u121 Z3149 121)⟩,⟨⟨Z583,(R Z4048 u126 126),Z583,Z583⟩,(R Z1336 u122 122),Z2373,Z3481⟩,⟨⟨Z774,(R Z4138 u126 126),Z774,Z774⟩,(R u37 (R u1 Z1677 1) 37),Z2641,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3755,(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,Z1754,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨Z287,Z3913,Z287,Z287⟩,(R Z991 u28 28),(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨Z472,(R Z3992 u112 112),Z472,Z472⟩,Z1183,(R u43 Z2193 43),Z3328⟩,⟨⟨Z631,(R (R Z4072 u96 96) u112 112),Z631,Z631⟩,(R u124 Z1429 124),(R Z2461 u64 64),Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,Z1822,(R u37 Z2714 37)⟩,⟨⟨Z334,(R Z3937 u127 127),Z334,Z334⟩,Z1022,(R u101 (R u71 Z2000 71) 101),Z2999⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,(R u57 Z1242 57),(R u124 Z2265 124),Z3388⟩,⟨⟨Z698,Z4094,Z698,Z698⟩,Z1531,Z2554,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z911,Z1866,(R u120 Z2780 120)⟩,⟨⟨Z386,Z3954,Z386,Z386⟩,Z1076,(R u57 Z2083 57),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z545 u107 107),(R Z4033 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2339,Z3439⟩,⟨⟨(R u71 Z742 71),(R Z4119 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u31 Z1566 31),(R Z2593 u122 122),Z3651⟩⟩,⟨⟨⟨Z182,Z3896,Z182,Z182⟩,Z943,(R u101 Z1895 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z447,(R Z3973 u112 112),Z447,Z447⟩,Z1124,Z2152,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z590,Z4052,Z590,Z590⟩,(R Z1340 u122 122),Z2382,Z3500⟩,⟨⟨Z778,(R (R Z4151 u112 112) u126 126),Z778,Z778⟩,(R u101 (R u65 Z1703 65) 101),Z2645,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,Z868,Z1758,(R u124 Z2688 124)⟩,⟨⟨(R u7 Z304 7),Z3918,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z995 u28 28),(R u101 Z1938 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z478,(R Z3998 u127 127),Z478,Z478⟩,Z1194,(R u43 Z2224 43),Z3339⟩,⟨⟨(R Z647 u69 69),(R (R Z4078 u96 96) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u124 Z1436 124),(R u57 Z2497 57),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1831,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z340 7),Z3941,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R Z2032 u56 56),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z499,Z4018,Z499,Z499⟩,(R u57 Z1250 57),(R u37 Z2278 37),Z3401⟩,⟨⟨Z702,(R Z4102 u127 127),Z702,Z702⟩,(R (R Z1548 u96 96) u126 126),(R Z2563 u58 58),Z3612⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z915,Z1870,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z395 1),Z3960,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1092,Z2117,Z3105⟩,⟨⟨Z568,Z4037,Z568,Z568⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2343,Z3449⟩,⟨⟨Z762,Z4123,Z762,Z762⟩,(R u31 Z1572 31),Z2601,Z3656⟩⟩,⟨⟨⟨Z188,Z3900,Z188,Z188⟩,Z952,(R u101 Z1901 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z453,(R Z3979 u127 127),Z453,Z453⟩,Z1128,(R Z2164 u122 122),(R u31 Z3226 31)⟩,⟨⟨Z595,Z4056,Z595,Z595⟩,(R Z1365 u28 28),(R u43 Z2389 43),Z3508⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z4157 u127 127),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,Z1724,Z2657,Z3712⟩⟩⟩,⟨⟨⟨⟨Z35,Z3764,Z35,Z35⟩,Z877,Z1765,(R u120 Z2692 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3925 u112 112),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1000,Z1958,(R u121 Z2938 121)⟩,⟨⟨Z482,(R Z4002 u96 96),Z482,Z482⟩,(R u120 Z1212 120),(R u43 Z2230 43),Z3372⟩,⟨⟨(R Z676 u30 30),Z4084,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1472 u30 30),(R u121 Z2519 121),Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,Z903,Z1840,Z2758⟩,⟨⟨(R u7 Z344 7),(R Z3945 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1053,(R u120 Z2056 120),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u43 Z509 43),Z4022,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u121 Z1270 121),(R u101 Z2310 101),Z3424⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4107 u112 112),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R u31 Z1555 31),Z2574,Z3616⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,Z921,(R u37 Z1879 37),Z2806⟩,⟨⟨(R u65 Z415 65),Z3964,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1103,Z2135,(R u57 Z3112 57)⟩,⟨⟨(R Z572 u28 28),Z4041,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1325,Z2348,Z3456⟩,⟨⟨Z770,(R Z4131 u127 127),Z770,Z770⟩,(R u31 Z1614 31),Z2618,Z3663⟩⟩,⟨⟨⟨Z192,Z3904,Z192,Z192⟩,Z966,(R u37 Z1907 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z457,Z3983,Z457,Z457⟩,(R u31 (R u7 Z1143 7) 31),(R Z2169 u122 122),Z3317⟩,⟨⟨Z602,(R Z4063 u126 126),Z602,Z602⟩,(R Z1390 u95 95),Z2406,Z3515⟩,⟨Z811,Z1732,(R u124 Z2675 124),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z843 65),Z1750,(R u120 Z2680 120)⟩,⟨⟨(R Z270 u5 5),(R Z3909 u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,Z976,(R u37 Z1912 37),(R u57 Z2922 57)⟩,⟨⟨Z467,Z3988,Z467,Z467⟩,(R u71 Z1167 71),(R u43 Z2189 43),Z3324⟩,⟨⟨Z626,(R Z4068 u96 96),Z626,Z626⟩,Z1423,(R Z2458 u64 64),Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R u1 Z40 1),(R u1 Z40 1)⟩,Z882,Z1818,(R u37 Z2708 37)⟩,⟨⟨(R u71 Z330 71),Z3930,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1019,(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z487,Z4008,Z487,Z487⟩,(R Z1229 u96 96),Z2241,Z3384⟩,⟨⟨Z693,Z4091,Z693,Z693⟩,(R Z1497 u95 95),Z2537,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z908,Z1859,Z2772⟩,⟨⟨(R u71 Z366 71),Z3950,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R u124 Z3087 124)⟩,⟨⟨Z525,Z4028,Z525,Z525⟩,(R u121 Z1279 121),Z2332,Z3434⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4114,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u31 Z1560 31),(R Z2589 u122 122),Z3632⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,Z935,(R u101 Z1889 101),(R u120 Z2833 120)⟩,⟨⟨Z443,Z3969,Z443,Z443⟩,Z1113,(R Z2143 u58 58),(R u121 Z3150 121)⟩,⟨⟨Z586,(R Z4049 u127 127),Z586,Z586⟩,(R Z1337 u122 122),(R (R Z2376 u112 112) u126 126),Z3483⟩,⟨⟨Z775,(R Z4139 u127 127),Z775,Z775⟩,(R u37 (R u1 Z1678 1) 37),Z2642,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,Z1755,(R u120 Z2685 120)⟩,⟨⟨Z290,Z3914,Z290,Z290⟩,(R Z992 u28 28),(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨⟨Z473,Z3993,Z473,Z473⟩,Z1184,(R u43 Z2194 43),Z3333⟩,⟨⟨Z632,(R Z4073 u96 96),Z632,Z632⟩,(R u124 Z1430 124),Z2488,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,Z1824,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z337 7),(R Z3938 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1023,Z2011,(R u57 Z3010 57)⟩,⟨⟨Z494,(R Z4015 u126 126),Z494,Z494⟩,(R u57 Z1244 57),(R u124 Z2269 124),Z3390⟩,⟨⟨Z699,(R Z4099 u126 126),Z699,Z699⟩,Z1532,Z2557,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z912,Z1867,(R u120 Z2783 120)⟩,⟨⟨Z387,Z3955,Z387,Z387⟩,Z1080,(R u121 Z2096 121),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z546,Z4034,Z546,Z546⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2340,Z3443⟩,⟨⟨(R u71 Z749 71),Z4120,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u31 Z1568 31),Z2594,Z3652⟩⟩,⟨⟨⟨Z183,Z3897,Z183,Z183⟩,Z945,(R u101 Z1896 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z450,Z3974,Z450,Z450⟩,Z1125,Z2154,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z591,Z4053,Z591,Z591⟩,Z1341,(R u43 Z2383 43),Z3501⟩,⟨⟨Z779,(R (R Z4152 u112 112) u127 127),Z779,Z779⟩,(R u101 (R u65 Z1704 65) 101),Z2647,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,Z869,Z1760,Z2689⟩,⟨⟨(R u7 Z311 7),Z3920,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z996 u28 28),(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨Z479,Z3999,Z479,Z479⟩,Z1196,(R u43 Z2225 43),Z3351⟩,⟨⟨(R Z651 u69 69),Z4079,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u124 Z1440 124),(R u57 Z2499 57),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1834,(R u101 Z2746 101)⟩,⟨⟨(R u7 Z341 7),Z3942,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1047 u5 5),(R Z2034 u56 56),(R u57 Z3014 57)⟩,⟨⟨(R u43 Z500 43),(R Z4019 u96 96),(R u43 Z500 43),(R u43 Z500 43)⟩,(R u57 Z1251 57),(R u37 Z2281 37),Z3408⟩,⟨⟨Z703,Z4103,Z703,Z703⟩,(R (R Z1550 u96 96) u126 126),(R Z2565 u58 58),Z3613⟩⟩,⟨⟨⟨Z155,Z3876,Z155,Z155⟩,Z916,(R u37 Z1873 37),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z398 1),Z3961,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1097 u30 30),Z2122,(R u57 Z3106 57)⟩,⟨⟨(R Z569 u28 28),Z4038,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1316,Z2344,Z3451⟩,⟨⟨Z764,(R Z4128 u126 126),Z764,Z764⟩,(R u31 Z1574 31),Z2606,Z3658⟩⟩,⟨⟨⟨Z189,Z3901,Z189,Z189⟩,Z958,(R u101 (R Z1904 u69 69) 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z454,Z3980,Z454,Z454⟩,Z1129,(R Z2166 u122 122),(R u31 Z3230 31)⟩,⟨⟨Z596,(R Z4058 u112 112),Z596,Z596⟩,Z1369,(R u43 Z2394 43),Z3509⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z4160 u126 126),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,Z1726,Z2663,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,Z878,(R u43 Z1773 43),(R u124 Z2693 124)⟩,⟨⟨(R u71 Z320 71),(R Z3926 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1004,(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121)⟩,⟨⟨Z483,Z4003,Z483,Z483⟩,(R u120 Z1215 120),(R u43 Z2232 43),Z3373⟩,⟨⟨(R Z678 u30 30),Z4085,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1493,(R u121 Z2523 121),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,Z1842,Z2760⟩,⟨⟨Z360,Z3946,Z360,Z360⟩,Z1054,(R Z2059 u112 112),(R u121 Z3040 121)⟩,⟨⟨(R u43 Z512 43),Z4023,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3425⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4108,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R u31 Z1556 31),Z2577,Z3617⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,Z922,(R u37 Z1880 37),Z2817⟩,⟨⟨(R u65 Z418 65),(R Z3965 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1104,(R Z2138 u58 58),(R u57 Z3116 57)⟩,⟨⟨Z576,(R Z4043 u112 112),Z576,Z576⟩,Z1326,Z2349,Z3458⟩,⟨⟨Z771,(R Z4133 u112 112),Z771,Z771⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2619,Z3665⟩⟩,⟨⟨⟨Z261,Z3905,Z261,Z261⟩,Z969,(R u37 Z1908 37),(R u120 Z2908 120)⟩,⟨⟨Z459,(R Z3984 u96 96),Z459,Z459⟩,(R u31 (R u7 Z1146 7) 31),(R u43 Z2179 43),Z3318⟩,⟨⟨Z605,(R Z4064 u127 127),Z605,Z605⟩,Z1391,(R (R (R Z2433 u107 107) u112 112) u127 127),Z3519⟩,⟨(R u1 Z814 1),Z1734,Z2676,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724139 ok1724139)
