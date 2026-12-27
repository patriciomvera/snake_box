import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2477716 : Store4 := (node (node (node (node (node (lf 155653) (lf 100617059377319) (lf 414379549934632980) (lf 3326217)) (node (lf 10805715085) (lf 62125695688745) (lf 6241869909) (lf 3219847)) (node (lf 13745439023113) (lf 34088216248346) (lf 130857454854310) (lf 13745439023113)) (node (lf 53330676293657) (lf 179226167279687) (lf 1648378493627318318) (lf 53330676293657))) (node (node (lf 13221568645) (lf 128105521160329) (lf 122060287959238) (lf 3195163)) (node (lf 3025491222364862709779) (lf 132503030849709) (lf 1576312102422495262) (lf 131952670539816)) (node (lf 7969822190145161560200) (lf 4362592287) (lf 62129454227529) (lf 7969822190145161560200)) (node (lf 123708011454621) (lf 119310502125765) (lf 132506789224625) (lf 123708011454621))) (node (node (lf 92919001325701) (lf 59926672416811) (lf 5973401625) (lf 3178821)) (node (lf 86321931657363) (lf 3691405347) (lf 9445746397716005191888) (lf 117660629778496)) (node (lf 8117414157133615890572) (lf 35738289143840) (lf 128108474212521) (lf 8117414157133615890572)) (node (lf 1351717) (lf 1941713) (lf 974903) (lf 1351717))) (node (node (lf 11611119757) (lf 7449468971) (lf 119311441666201) (lf 3227987)) (node (lf 47832447049751) (lf 104465954168982) (lf 486445941139210276) (lf 47832447049751)) (node (lf 12819095703) (lf 55531042054213) (lf 59930565189677) (lf 12819095703)) (node (lf 125905692565637) (lf 16175079633) (lf 17248952545) (lf 125905692565637)))) (node (node (node (lf 1204357) (lf 819750800968704162) (lf 990910679573102740) (lf 3211535)) (node (lf 11879587985) (lf 62125695672361) (lf 6510321693) (lf 109961363914776)) (node (lf 396334361072549896) (lf 532541) (lf 1908841) (lf 396334361072549896)) (node (lf 87046201075363972919820304) (lf 14362935495) (lf 16040911023) (lf 87046201075363972919820304))) (node (node (lf 13221798021) (lf 8560118005452542083208) (lf 999917878962077846) (lf 3211553)) (node (lf 84672462880915) (lf 106114751766697) (lf 14967038111) (lf 1638472)) (node (lf 10404368998033204142098) (lf 4228309023) (lf 7584161865) (lf 10404368998033204142098)) (node (lf 123708011454609) (lf 119310502109321) (lf 9445818464107209818288) (lf 123708011454609))) (node (node (lf 110511187435657) (lf 2213825486369090469900) (lf 5973385289) (lf 3342661)) (node (lf 117108525703317) (lf 1499191) (lf 9445746396616225063072) (lf 123158724870216)) (node (lf 4228128799) (lf 106115691421881) (lf 1080992019110232232) (lf 4228128799)) (node (lf 24741763391493) (lf 1613965) (lf 7315628093) (lf 24741763391493))) (node (node (lf 1302673) (lf 4058562945784431853606) (lf 123709622395033) (lf 3211615)) (node (lf 100615582834835) (lf 106115288719529) (lf 1062977070777794724) (lf 100615582834835)) (node (lf 18144022470681) (lf 1459212463588810756) (lf 7584194605) (lf 18144022470681)) (node (lf 30239321546787) (lf 132505178546321) (lf 141303352131776) (lf 30239321546787)))) (node (node (node (lf 1409359877) (lf 26940786647049) (lf 1761367) (lf 3326223)) (node (lf 1204243) (lf 62126769446953) (lf 123709890928797) (lf 1277980)) (node (lf 119307817394327) (lf 4362575917) (lf 57731273498665) (lf 119307817394327)) (node (lf 106113677910169) (lf 44535120453701) (lf 62129856946225) (lf 106113677910169))) (node (node (lf 22541666230281) (lf 3020251171) (lf 48934106603593) (lf 3326245)) (node (lf 46731190509587) (lf 132504104607917) (lf 53332555735073) (lf 1867876)) (node (lf 1286173) (lf 12953575599) (lf 132506789404901) (lf 1286173)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 974931) (lf 2617548835))) (node (node (lf 900812294115631236) (lf 6936768500368374268044) (lf 53332287234073) (lf 3162443)) (node (lf 1237015) (lf 531458844581576742) (lf 7181492323) (lf 125358553464916)) (node (lf 4228112407) (lf 141300197728433) (lf 7315742763) (lf 4228112407)) (node (lf 10773096719422698307588) (lf 1712209) (lf 7248511036) (lf 10773096719422698307588))) (node (node (lf 1187857) (lf 11745452199) (lf 1008925627771322520) (lf 3342687)) (node (lf 100615985488019) (lf 101717040758936) (lf 1892455) (lf 100615985488019)) (node (lf 53330676293663) (lf 15369576645) (lf 132507057823917) (lf 53330676293663)) (node (lf 56628540153895) (lf 5704933395) (lf 3227907) (lf 56628540153895)))) (node (node (node (lf 4630683653) (lf 468400752277356552) (lf 4353854988144777773126) (lf 3211543)) (node (lf 5570207763) (lf 91882494582086001678942224) (lf 53332690034775) (lf 117658213859356)) (node (lf 7969714099905612644488) (lf 12684984476) (lf 7047274569) (lf 7969714099905612644488)) (node (lf 106113677893785) (lf 3837319128084159971396) (lf 508967238281003056) (lf 106113677893785))) (node (node (lf 9740205143287027277828) (lf 96218878664867) (lf 6510288983) (lf 3326251)) (node (lf 46731190509573) (lf 132503030800529) (lf 436899747296051232) (lf 117659958689846)) (node (lf 6936696433977169445004) (lf 1581121) (lf 132506789404841) (lf 6936696433977169445004)) (node (lf 11208532131) (lf 876635) (lf 679987) (lf 11208532131))) (node (node (lf 86321394720901) (lf 3288719403) (lf 119311441764553) (lf 3293515)) (node (lf 30238650343447) (lf 4353710854812276670486) (lf 59930162274341) (lf 131955757547606)) (node (lf 12819112095) (lf 9445602264933595480224) (lf 1941613) (lf 12819112095)) (node (lf 125905692565667) (lf 1513262256791027728) (lf 1958111) (lf 125905692565667))) (node (node (lf 3288604689) (lf 1450033) (lf 1810525) (lf 3285391)) (node (lf 963857191877664914) (lf 34088887402538) (lf 4353927054535982596134) (lf 963857191877664914)) (node (lf 35736342732817) (lf 15369674949) (lf 62129856929895) (lf 35736342732817)) (node (lf 10846928735012546469922) (lf 1744981) (lf 3326211) (lf 10846928735012546469922))))) (node (node (node (node (lf 286725) (lf 127005875314855) (lf 396363501956268052) (lf 3178765)) (node (lf 11879456909) (lf 62126769446959) (lf 6241869853) (lf 85772107743256)) (node (lf 18143619768329) (lf 1548349) (lf 1071984270166769830) (lf 18143619768329)) (node (lf 53330676293649) (lf 179227241021511) (lf 16175194343) (lf 53330676293649))) (node (node (lf 10000375941) (lf 6789194545579406164104) (lf 999917878962077846) (lf 3277083)) (node (lf 10134659219) (lf 106114751783081) (lf 15101321431) (lf 1409068)) (node (lf 1269787) (lf 35738356211759) (lf 62129454227497) (lf 1269787)) (node (lf 106113677861009) (lf 110514274869385) (lf 9445818464107210014928) (lf 106113677861009))) (node (node (lf 110511187370117) (lf 59926403964965) (lf 53332287332425) (lf 3195205)) (node (lf 117108257235091) (lf 3691405331) (lf 9445746397716005191840) (lf 131954281152576)) (node (lf 1302559) (lf 292768064666468384) (lf 132506789159081) (lf 1302559)) (node (lf 24741763391523) (lf 1712269) (lf 7986798679) (lf 24741763391523))) (node (node (lf 385041) (lf 4228243495) (lf 123709622493385) (lf 3277139)) (node (lf 10256632915856673923090) (lf 101167352037526) (lf 130307766132933) (lf 10256632915856673923090)) (node (lf 14966841503) (lf 46734143692805) (lf 7315742765) (lf 14966841503)) (node (lf 774711505958748292) (lf 16174948497) (lf 17248952513) (lf 774711505958748292)))) (node (node (node (lf 1335443) (lf 1035927981531652258) (lf 120960776315028) (lf 3244303)) (node (lf 14027071633) (lf 35737416605713) (lf 6241820701) (lf 116558433779736)) (node (lf 396334361072533512) (lf 499757) (lf 62129454243941) (lf 396334361072533512)) (node (lf 88521357631641) (lf 15436677319) (lf 131957436235950) (lf 88521357631641))) (node (node (lf 7231862348606289805445) (lf 8560118009301034123400) (lf 122060220711062) (lf 3326241)) (node (lf 1220629) (lf 97318390276241) (lf 1843297) (lf 1736788)) (node (lf 87421711769747) (lf 106115691372719) (lf 7584161833) (lf 87421711769747)) (node (lf 7084274890716363292816) (lf 128107668971721) (lf 9445818464106941382832) (lf 7084274890716363292816))) (node (node (lf 110512261177481) (lf 97318390292621) (lf 48933972287513) (lf 3211591)) (node (lf 117108257235077) (lf 30239992635415) (lf 6913040483) (lf 125357748158536)) (node (lf 6375612447) (lf 141300197744829) (lf 1080992018976014504) (lf 6375612447)) (node (lf 55528357437477) (lf 1941725) (lf 884828) (lf 55528357437477))) (node (node (lf 1433745) (lf 11879702695) (lf 1008925627905638600) (lf 3244383)) (node (lf 100615985504407) (lf 106115288719513) (lf 127558718357668) (lf 100615985504407)) (node (lf 35736342749213) (lf 1459221259681832964) (lf 7315693613) (lf 35736342749213)) (node (lf 56627600613411) (lf 132506252353681) (lf 3162371) (lf 56627600613411)))) (node (node (node (lf 2483101701) (lf 468400752277372964) (lf 52232641470535) (lf 3227925)) (node (lf 1543675923) (lf 62125695639569) (lf 15101304989) (lf 100066027552796)) (node (lf 119307280507017) (lf 4362575901) (lf 7584161895) (lf 119307280507017)) (node (lf 123705863954585) (lf 40136939708425) (lf 62129856716849) (lf 123705863954585))) (node (node (lf 40133852274697) (lf 7181017131) (lf 5973401685) (lf 3211559)) (node (lf 15944596496389) (lf 132503030833297) (lf 436900847076180048) (lf 1884262)) (node (lf 51129505521691) (lf 12953575583) (lf 128108608659657) (lf 51129505521691)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 974899) (lf 2885984291))) (node (node (lf 1206980094371930116) (lf 8707709976289488486564) (lf 6510288921) (lf 3195211)) (node (lf 17044108140563) (lf 531458844581576726) (lf 6913024035) (lf 131955623329876)) (node (lf 6375596055) (lf 7121298999747529801888) (lf 7449960547) (lf 6375596055)) (node (lf 10773348923200854310916) (lf 62128917192777) (lf 7248511036) (lf 10773348923200854310916))) (node (node (lf 2214731785) (lf 12819226791) (lf 6376104027) (lf 3309933)) (node (lf 118209782145171) (lf 105565532782744) (lf 61029808365639) (lf 118209782145171)) (node (lf 18143888220177) (lf 125908377215173) (lf 16175177901) (lf 18143888220177)) (node (lf 56628003266595) (lf 6107619411) (lf 3252619) (lf 56628003266595)))) (node (node (node (lf 4630814725) (lf 97318121824421) (lf 4353854988144777773078) (lf 3227927)) (node (lf 1812127763) (lf 91882494649641645491191824) (lf 53332690034719) (lf 1376296)) (node (lf 7969822190145161576596) (lf 1564735) (lf 7047274537) (lf 7969822190145161576596)) (node (lf 123705863938201) (lf 3837319124235667931144) (lf 508967238012370992) (lf 123705863938201))) (node (node (lf 9740205152083120300036) (lf 11678351531) (lf 53332287348761) (lf 3178801)) (node (lf 10182728842672787832836) (lf 132504104607889) (lf 123710025179297) (lf 126456051843126)) (node (lf 8117288054694580748428) (lf 35738356260913) (lf 128108608430249) (lf 8117288054694580748428)) (node (lf 11476967587) (lf 22146793562) (lf 64877763379250) (lf 11476967587))) (node (node (lf 95117487743109) (lf 3288719399) (lf 119311441764505) (lf 3342667)) (node (lf 47830836387863) (lf 105015642742935) (lf 486445941139456068) (lf 126458870415456)) (node (lf 14966595743) (lf 9445602264933327044768) (lf 62129722712165) (lf 14966595743)) (node (lf 95119098552453) (lf 1513271052884049936) (lf 1958079) (lf 95119098552453))) (node (node (lf 5436088337) (lf 26941189365801) (lf 53332555817045) (lf 3309935)) (node (lf 963870386419859607) (lf 34088887402522) (lf 4353900032388126785574) (lf 963870386419859607)) (node (lf 53330676293661) (lf 125908377182341) (lf 62129856929839) (lf 53330676293661)) (node (lf 10847144912193109418018) (lf 51132995625029) (lf 3350935) (lf 10847144912193109418018))))) (node (node (node (node (lf 286739) (lf 127005875298467) (lf 414379549934518292) (lf 3326221)) (node (lf 11879456905) (lf 35737416605737) (lf 6510321749) (lf 92369177608216)) (node (lf 396334361072549908) (lf 4362575917) (lf 127558852591782) (lf 396334361072549908)) (node (lf 87045020344130017658339344) (lf 179227241136199) (lf 132507192058031) (lf 87045020344130017658339344))) (node (node (lf 11074183301) (lf 8560118009301034123428) (lf 122060287959190) (lf 3326235)) (node (lf 10403094675) (lf 132503030849705) (lf 123710025162911) (lf 1490998)) (node (lf 1946378259) (lf 35738356211743) (lf 7047258185) (lf 1946378259)) (node (lf 123705863905425) (lf 128107668906183) (lf 9445818464107210014896) (lf 123705863905425))) (node (node (lf 110512261111941) (lf 33538393350181) (lf 6510288981) (lf 3227973)) (node (lf 117108525670547) (lf 417827) (lf 9445746397716005126304) (lf 116561655005256)) (node (lf 2214846491) (lf 35738289045536) (lf 1080992019110461640) (lf 2214846491)) (node (lf 55528088969251) (lf 1810629) (lf 7986798647) (lf 55528088969251))) (node (node (lf 385055) (lf 7449468967) (lf 123709622493337) (lf 3277149)) (node (lf 10256777031044749778962) (lf 855785096552431766) (lf 129757943210180) (lf 10256777031044749778962)) (node (lf 8191210140627843104918) (lf 55530236715013) (lf 7584194661) (lf 8191210140627843104918)) (node (lf 1026913085091496068) (lf 132506252353737) (lf 17248821441) (lf 1026913085091496068)))) (node (node (node (lf 10872832132) (lf 1384489) (lf 118761551593620) (lf 3260687)) (node (lf 14027202705) (lf 62126769446957) (lf 12839366271999406669852) (lf 117657945423896)) (node (lf 88520954929301) (lf 499741) (lf 7047274597) (lf 88520954929301)) (node (lf 106113677910173) (lf 15436792007) (lf 1974385) (lf 106113677910173))) (node (node (lf 22541666164741) (lf 8560118009301034107016) (lf 1777753) (lf 3178789)) (node (lf 15944596496403) (lf 132503030833321) (lf 53332690051105) (lf 1753174)) (node (lf 10470252690) (lf 106115691372703) (lf 62129453998121) (lf 10470252690)) (node (lf 8264866511433774596240) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 8264866511433774596240))) (node (node (lf 110512261243017) (lf 97318390243469) (lf 5973385241) (lf 3227975)) (node (lf 117108525670533) (lf 34638307581975) (lf 7181475939) (lf 126457259802696)) (node (lf 2080595991) (lf 141300197744817) (lf 7449976939) (lf 2080595991)) (node (lf 55528088969221) (lf 1810573) (lf 884796) (lf 55528088969221))) (node (node (lf 1433759) (lf 12819243183) (lf 977398781112287384) (lf 3277151)) (node (lf 118208171548823) (lf 101717107875993) (lf 129757741613220) (lf 118208171548823)) (node (lf 35736342749209) (lf 1459221260487139332) (lf 13429734148749317144620) (lf 35736342749209)) (node (lf 30239724216359) (lf 5839167571) (lf 3187075) (lf 30239724216359)))) (node (node (node (lf 4630585349) (lf 468396903785332744) (lf 47834326425623) (lf 3277077)) (node (lf 1812111379) (lf 62126769446929) (lf 14832803997) (lf 109961632350236)) (node (lf 119309428007061) (lf 4094009373) (lf 62129454243913) (lf 119309428007061)) (node (lf 123708011454623) (lf 44535120453641) (lf 62129722499121) (lf 123708011454623))) (node (node (lf 40134926016521) (lf 3154468899) (lf 48934106603545) (lf 3227943)) (node (lf 46731190542357) (lf 106114751733905) (lf 436900847076180000) (lf 1966192)) (node (lf 51131384602653) (lf 12819292335) (lf 128108608659625) (lf 51131384602653)) (node (lf 3422855203) (lf 8560262142083443769480) (lf 811091) (lf 3422855203))) (node (node (lf 1206988890464952324) (lf 8707709976289488486540) (lf 5973286937) (lf 3244363)) (node (lf 30238247673875) (lf 531454995955236886) (lf 1876069) (lf 123159664394326)) (node (lf 6375858207) (lf 9445602264933595545776) (lf 7449960491) (lf 6375858207)) (node (lf 95119098552483) (lf 53331750363153) (lf 17248936159) (lf 95119098552483))) (node (node (lf 3288473609) (lf 16040452263) (lf 6241869907) (lf 3211631)) (node (lf 118209782210711) (lf 4228358187) (lf 61029808136231) (lf 118209782210711)) (node (lf 35736342732825) (lf 117111478853765) (lf 15906676909) (lf 35736342732825)) (node (lf 56628540137507) (lf 5839151123) (lf 3260675) (lf 56628540137507)))) (node (node (node (lf 10000343173) (lf 128105521160359) (lf 4353827965996922093590) (lf 3277079)) (node (lf 3422740499) (lf 97318524526761) (lf 53332690001951) (lf 109962437656616)) (node (lf 7969822186296669536392) (lf 4362592311) (lf 57731273269289) (lf 7969822186296669536392)) (node (lf 106113677893777) (lf 3837319128084159971336) (lf 508966138500743216) (lf 106113677893777))) (node (node (lf 84122371432581) (lf 11678343330) (lf 5973401673) (lf 3309873)) (node (lf 10182981046450943836164) (lf 7084346957107568115856) (lf 123710025113761) (lf 131953610063926)) (node (lf 8117414157133615939732) (lf 35738356162593) (lf 132506789388489) (lf 8117414157133615939732)) (node (lf 11476983971) (lf 1712325) (lf 974951) (lf 11476983971))) (node (node (lf 95118293082253) (lf 4228259887) (lf 123709622509769) (lf 3178833)) (node (lf 47832447000599) (lf 855785096552431766) (lf 486445941139456036) (lf 131956697071716)) (node (lf 10671579287) (lf 9445602263833815416992) (lf 7584194667) (lf 10671579287)) (node (lf 125905692598437) (lf 1513271053890756624) (lf 16040845503) (lf 125905692598437))) (node (node (lf 5436219409) (lf 35737416622125) (lf 6510321755) (lf 3252619)) (node (lf 1253401) (lf 34088887336986) (lf 4353927054535982366758) (lf 1253401)) (node (lf 35736342700049) (lf 1630279) (lf 62129856897071) (lf 35736342700049)) (node (lf 100616656707747) (lf 46734814781461) (lf 3178761) (lf 100616656707747))))) (node (node (node (node (lf 141839281831940) (lf 127005875364007) (lf 120960776315076) (lf 3162383)) (node (lf 14026940553) (lf 26941055115281) (lf 53332555767837) (lf 1245208)) (node (lf 396330512580509704) (lf 4362575901) (lf 130857387475110) (lf 396330512580509704)) (node (lf 87046200935750735069642768) (lf 127008023060679) (lf 16175194287) (lf 87046200935750735069642768))) (node (node (lf 13221666949) (lf 8560081976655523119240) (lf 118761685827734) (lf 3178785)) (node (lf 10403111059) (lf 132504104607919) (lf 15101321375) (lf 1572928)) (node (lf 6107144219) (lf 4228309039) (lf 7047258153) (lf 6107144219)) (node (lf 123708011454617) (lf 114912455598217) (lf 8892402629997261095088) (lf 123708011454617))) (node (node (lf 92919001391241) (lf 59926672416805) (lf 53332287332377) (lf 3260741)) (node (lf 86321931657349) (lf 417811) (lf 9445746397715736690848) (lf 117661166649416)) (node (lf 2214846487) (lf 35738154827808) (lf 1049465172316979368) (lf 2214846487)) (node (lf 55528357404707) (lf 1941701) (lf 7986667575) (lf 55528357404707))) (node (node (lf 148437157003280) (lf 7449600047) (lf 119311307448473) (lf 3162463)) (node (lf 10256777044239291965458) (lf 104465886920854) (lf 129757943210148) (lf 10256777044239291965458)) (node (lf 1318945) (lf 55531042021381) (lf 62129722662957) (lf 1318945)) (node (lf 1368103) (lf 123709085524113) (lf 141303419248833) (lf 1368103)))) (node (node (node (lf 1089541) (lf 22542605918217) (lf 120960574849172) (lf 3293455)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 15101305045) (lf 123155503644696)) (node (lf 119307280507029) (lf 35738221912093) (lf 57731273498697) (lf 119307280507029)) (node (lf 123705863954589) (lf 1646665) (lf 62129856946257) (lf 123705863954589))) (node (node (lf 40134925950981) (lf 1400875) (lf 53332287348821) (lf 3227941)) (node (lf 46730922074131) (lf 106114751766673) (lf 53332689952801) (lf 1835104)) (node (lf 10604470418) (lf 12953575607) (lf 7047028777) (lf 10604470418)) (node (lf 1335331) (lf 7969930299079227113608) (lf 974947) (lf 1335331))) (node (node (lf 900803498022609028) (lf 130304812884109) (lf 6510288969) (lf 3342663)) (node (lf 954846693886673028) (lf 279253416822489110) (lf 6778806307) (lf 117661971955796)) (node (lf 4228112411) (lf 106115557171361) (lf 7315742819) (lf 4228112411)) (node (lf 55528357404677) (lf 1062970472298741900) (lf 753724) (lf 55528357404677))) (node (node (lf 11678236816) (lf 16040468655) (lf 1008925627905540248) (lf 3318163)) (node (lf 118209782161559) (lf 106115288604825) (lf 1062977070777794724) (lf 118209782161559)) (node (lf 53328528793625) (lf 14295834821) (lf 16175177957) (lf 53328528793625)) (node (lf 56628003282983) (lf 6107603027) (lf 3195139) (lf 56628003282983)))) (node (node (node (lf 2483200005) (lf 468400752277372936) (lf 52232641372183) (lf 3326229)) (node (lf 3422724115) (lf 91880723694654925561987088) (lf 1826911) (lf 116558702215196)) (node (lf 6789122479188201341064) (lf 106115557073053) (lf 62129454243881) (lf 6789122479188201341064)) (node (lf 88521223381137) (lf 44535120437257) (lf 508967238281003088) (lf 88521223381137))) (node (node (lf 40134926082057) (lf 10994736874783114616866) (lf 53332287348809) (lf 3309863)) (node (lf 46730922074117) (lf 132504104607913) (lf 436900846807679008) (lf 109963377180726)) (node (lf 3394471143134332141580) (lf 12819292319) (lf 132506789404873) (lf 3394471143134332141580)) (node (lf 6644080675) (lf 8560262142083443753096) (lf 811059) (lf 6644080675))) (node (node (lf 1206988891270258692) (lf 8707709976289488437388) (lf 123709622509781) (lf 3260747)) (node (lf 47830433718291) (lf 531458844581478422) (lf 59930162520101) (lf 126458199326806)) (node (lf 10805829783) (lf 9445602264933595545760) (lf 495455339820105770) (lf 10805829783)) (node (lf 125905424130211) (lf 62128917192721) (lf 17248936127) (lf 125905424130211))) (node (node (lf 5435957257) (lf 16040583343) (lf 6241869851) (lf 3244399)) (node (lf 819742003801809042) (lf 279256165601591322) (lf 4353927054535982596166) (lf 819742003801809042)) (node (lf 53328528777241) (lf 125907571875973) (lf 1957999) (lf 53328528777241)) (node (lf 56628540203047) (lf 12470404365078758055954) (lf 3285391) (lf 56628540203047)))) (node (node (node (lf 11074084997) (lf 128105521160357) (lf 4353854988144777674774) (lf 3326231)) (node (lf 5570224147) (lf 106114751783085) (lf 1576312652513886238) (lf 126455112319016)) (node (lf 7969822190145161576584) (lf 4362592303) (lf 7584161893) (lf 7969822190145161576584)) (node (lf 123705863938193) (lf 3837319128084159954952) (lf 132507192107185) (lf 123705863938193))) (node (node (lf 92918464454789) (lf 1417261) (lf 48934106505241) (lf 3350935)) (node (lf 10182981046451145187332) (lf 450611) (lf 123709890961617) (lf 116561118134336)) (node (lf 8117414157133615939724) (lf 35738289143856) (lf 132506789388457) (lf 8117414157133615939724)) (node (lf 93469629776035) (lf 1810641) (lf 974935) (lf 93469629776035))) (node (node (lf 95118293049477) (lf 7449485359) (lf 123709622509721) (lf 3342673)) (node (lf 47832446984211) (lf 104465954168998) (lf 468429893160960036) (lf 47832446984211)) (node (lf 14966579355) (lf 1613893) (lf 7315742821) (lf 14966579355)) (node (lf 125905424130181) (lf 16174948553) (lf 140753462083774) (lf 125905424130181))) (node (node (lf 2951695242168969035784) (lf 35737416622121) (lf 53332555816989) (lf 3187075)) (node (lf 18143619768341) (lf 32988704620570) (lf 130857454854342) (lf 18143619768341)) (node (lf 53328528744465) (lf 56630687899719) (lf 1648379043718709294) (lf 53328528744465)) (node (lf 127004935774371) (lf 414379549934633028) (lf 3227913) (lf 127004935774371))))))
set_option maxRecDepth 524288 in
private def p2477716 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5fc03f482d8fce0622415c75d0d6501fe018829307ae01fa067c0a5019d156e2ad84cd09b920a61f7847b08010dc61b8853309c9209e1ae8357065a18ea412c1e701a20b9a411c0d1020d162e16f82e302c2028c07c426f84de162a410c37d0731207e2e281f10a22207626584fa903700c40bf810a895f12bc2ce4819806e14b410c4817805a085240ac3f10801204e01b84510ec120460f681e90f4d0d8e1b184048fd707a40e182148f7718441c24789851a167239dc2830aba1c2237fc5fb0ce11a36155873a8d030aa417783528cff0ac42f383588cfb19f437f86888cfb10f422a868c8cf3114c22786888cdf01241f4808e8ccf0f2c1e3840e8cc713342dd4661899e16ea32cc44f0f1118fe2e387ba8c7318fc31c46318c7e18c2315c63f0c55189631f86248c3f18fc30f46178c7e185a302c63f0c09180631f8600877719bc1dd40678cde019a003c679000d191e33c864687ef19f41fb46358cfa18d2317c67d0c5d186e33e861a8c2719f4309464d8cfa1932329c6810ca517be34085ee8c871a0432146078cfe181a307c67f0ccd0fde33083f68c17198c1fb43bb8cb20eea033c60f00cd181e30380668beb182c03340078bea001a3e6c4370fd51dee17687cc8e9f17943a7444388861dea403c4330f191bce28886f28f7710d440346e18b8a1b823a3c5430f7513a629a84e88087119c021471f8a1a1d1a138c2e90e3d06f613881bc8fc71ce42f284a70bbe1f8c262480f865e20362f1835a9017132c27c4809870e13fa403c3ed01ba106a306c60d00cd2016196832b00ba04fc0a08803814a04ba400c0dd05a91c1e1dd87070cd117be2f780068fff00fc11147fd8ab21fe23fdc1f104291fe624285ca84db022413647f785660a8403747f582520bfa1e6c3cd0f811fce24b842081eb03d417047f181de108a3f7c57109dd1f463e883fe8fdb178c2c185a48fcf1f9c03347eb89660e4420c47e980ce06143f3c6070cfe189a3f2c57109d11f8e1e885770b351f861af87d288530e1c21447df8bda1902306c6790c191f761eb82930b351a3e222844d0d1d1ae62df85c10d711f6e2b985a88fb314dc2c185aa8faf059c1ac47d58e7201bc14f83588fa70fb421983fe8fa316d41fe84de89d3077427447cf81de10923e6c2e105be03ac39947cb84020b7a366c3cb0b591a7e068841a86570cb4195806e8d3b1a7429785190d3d1a76366869c8e3b0ad438e47c98bbe0b7c101858a8f8f0cd419b806e8f8b03bc08f47c387da0dfc20e47c1808e023a3dfc3ed08391ef61e9859c8f770ae43dcc04b04551ede1f98499083117ae33f85eb000d191633e86448f6b059c25c47b381ba041a3d8c0d1083917fe33e85fe8f5f160c27f472185d21c823d6c4890b9d196e32d83ba84e70f541ce415985c60b8413981588f570d8420147a989a2134c37847a781b203542f9478386c21e0a3d2c3d3073d1e8e0f584fa8f4303742e382d28f3f0dfc27d463b855e0a7c0374297852e18ec033479d82ee12e23cdc4510f111e6614683468c1318240334797899613da3cac285068d1e4e2038115081d057e0af812e8f23080c16f478f82f60d1a3c6c3ed08011e2e29884e68ef702d43bd478987a612e23c3c0f305c5195632a83ba8f0b05d41a047838996136a3b3c0ef084d029e05387668f03110c3bfc36108091df607782e08ef705dc3bb477988961dde01b810a8eeb03bc3b9c2ed05c11dc629a84e68edf150c2d6476d83fa0b7a332c37909d9195e0e482188bef19941dd85f70cad1dae0f6832705a11da61b78459080d1d9e0ae812e8ecb00dc22a81068ec7077c27383c709d51d8629683d307391d7e07782e28ebb0e1c29985048dc71714371475b83e2147410a475983460ad4177835a8eaf06d40e947558aca17323a9c379080d1d461b9853309d51d3e2c185ab0ca20ccc25385de8e9b03ac037474b8ab2172a152c2a500dd1d26065840c8087010c1ba83b28ca30aec153806e8bdb17b432883ba8e8f132c26e4745871a14ec1c447438a9a154c26d474187da106a39fc39b00ee0e62329c65307751cf624284048e770a74037473986620ccc0374737845606e41164735890a12e2399c20100dd1cc60eb82288e5f0cdc170472d840608a2395c387084d1ca62b585cc8e4f0dcc275472583fa0b8a391c1fd04451c86100872084db09b40acc15900dd1c8619582dc8e3f0a8c100822a8e3b0a8c037471b8c32188634086208e3307742a082268e2f119c061811c8e2b121c22284048e27132c28684de8e230dcc272470f87da10cc201470d8d6214f435a470b856e16aa384c06707761824383c6810ca51c160bd84b48e0705d41a3470183e213e237fc4410d8d1bf624585ce8d9b146c36645fd80ce00ec303867f0bf91bee2e284f90b6e0b52308c64f0bf7019c2fd86108df3122425a41bd837a082a371c1f105a109561af8402847b171437141bb84ae09540dd823c8def06041a046f587d61312379c4cb039613722f9c00700ce17bc34086088be3001c2f985f08de3001c1dd85f10cfa1952377c5590b991bb613c833e8bf3001c2fd85f88dd70c242e640e181c20b4a14cc067053218ee303867f0c751ba60cf818f00dd1b9e18b81a106b11b9629c820304551b8e0f884f90b6e0b42370c1f70afa13e223fc47f093212d236fc373080d) (q (ReplayFast.packedGroup 6 0x19041b4472d85da1cb244dc0cb0019226617680eb023d225e09081570239225612f825b09f1224e0ce818d00dd1d763ae8209101122462b881dd09cd223e03a80770b391ebe29887ae911b01dc03984b691171f5420c4889855a1692443c5630b991cee14a873a910b05fc08445f383da07a42f9420f841e041a441c2d509f62206068837d084d21de2db84fa90eb0f8c304486385aa16e62dc841c90bf157c0e286f090b302bc05b85ee859b0b34084483388fa173a402c5cf08fa19520c1c28f03060d1a37ac49d09321c2228bc5170de91fd62ae85cc8fb71cec2e6478d818a0334006474f82ee1be237ac57d0b351b9e188833e8db7081417346d787a612da36ac497096d1b261f684188d8f034421146bb8b6a13da35cc3d70e111ade06e843b0f4216e420d469d86fe13da33fc3d30a5a166a316c5670b31189615a835c878b0f1427746238522206230fc5ef0c960e02152c2b9054903de0ab80f68aa70bac19582df05c2081c3a643e385820b0c2f742b385660f8c3ed455183e2085a2a7c2b1088f0c5c1ac4275850e1e9a104c275041110d617c82fb0aa204a4312865a880b12042e743458ad2173215ec69104d70c5c351424d85221c0a124c4350f19090e22383d702fe1cd2118c5530b75062619483270be9014e02986ab0d0e14ac35a851b0a5e149c284818904621aa435986af07ca1d3a118c6b310f21ac418586a3056215c43f641898806113428d852f0a4e142443a826b0d6206242e685cf0d521a9c357848110da20c441b87090bf618242a8864f0ce218843fa8383093e106412188630d5906262df8509048608c40c482490ae209342c185a307ca1bd4363426b90ea21e2124c5090b7e08c4124824d8d3a218c36b42498ade09220c4c5c10d721aec0c486b68493160c28085a30b4a0fac13582bc84871784118c6d50d921b6c0c4c3870f5d014e34386ab10ee090c19c84030492173c34884850d5e08c435a80530d460c5c12640538b9e120424285cd080615ac2b18189015e02dc029424d856219fc1ae832f05e108c62e784850d5e100c34885cd0ad21a8c18b823104990926201887704860c0c18586a30d22092435a82b106b20d7440282f084930c2c351830304920936178835706ba0abc39c4249889a100c348830b0d460c0c12482310d5d092e012800c84630cbc11886e684931a8c24285cb0aba159420280ab015e02dc0a0813d00be0174195835904f218ec125824d025600340d785eb037e18b40f381d30425090e3558875068a100c2e785cd0d4e1214240886d106220dc30487090c42153c2a8855f0c4602bc05b8129106617ba0a3c14702a612d2118c279055e09220a2c321028a0d02029c65500a600c4143885e80a708c40294189889a195430f818900f200c40d88219020e090c0e488590be11de6132825f0425100e18686fc83131134329861f0ef218a420181890b7205240a2c14505f51de622686530c52187c3bc802d0312051c08347798ca617b430f86290c8206243bc836a90ff133426d476b857e1daa43ec2bf01b2216a3bcc765028e1de23eac5b509f515ee2f587d4858b0a042bd42318caa21f405780b70be20b1411882ff029e0be243ec65b089a187c0a38149028a041c17e82fb005a08c416385f880a7196c31586050caa17ec0c4827b0c3e02bc05b80530be1187e226810b020a1de430f48398caa133c2f84833858a0bfa311c44d106617d430686230fea100c2dd82c5058e17c4094802d10720bf419e810a8feb16e41f887f490c7128c4314879890a173a166c2cd042d21de34386ab10ee21e42e786b5090a21ee2f086ae90f321dc43a85e30d6921de1a2887910ee173a43cc34506060c2c18686a30d2221ec43c85650b9217942268405015601840a0487990f20d1243dc3450aba21e62e58877890a17962f286ae868b0d14353487586121a9a439c2bf0dc519ce31e829a8adb15b41dd867290b30b1c42c487180f2042a437c3ef07fd21b6147884782fa0d1a419c44d108e16cc2d885bf0b8216f417c84030642181c41987bb0cba00dc1ee839c90d705bc06c81088bef1154362448d8bee1232432c32f05c1187e016844d0cb617b430f864106d6100c38785b90b620fc443280e702a2053417d4865806200b43f18329064e1c2241ec0370739101640d886502de101441487090bda0a0441e864110cd219641487df10c921a60a8814d0601219e41c836a90cb1de40858405005a0daa425c4cf10950d161848291068a0d1c0be88310b9a173c2ae84810e11218e22e84c290c315e427b41c3838617c432bc02d0cad070e0e181e904251f8e168881105a51f5631681d284931f8c3ea4053838608c402982488deb128c37a87c70bbd217e2f881b1843206c410b485d82ee04120fdc1fb042d15ee2bd859890b70ca4169485981360bfa42bc3e1098921562c186b290a716fc3a048518522213e0c08346909b1704352484b838a1372424c1510209211e018817d0215004e1098013042d21162f785f10c1215ec32a4843806e0852420c4d309f520fe24d84b4868b0c840b682910689198632d85ed0bf21904162866106d520f6140803710770f4c10b82650b3520e6016801b043120de0b6883586420d02419c6070c1a190430e836b000200b40738106906309fc18f833e905f0fbc239840080ff) (ReplayFast.packedGroup 6 0x1002136c84907c209b42d44979843a0d0242bc21d0ded2126249885684fb101413e48478a2613e2282c5050d651ba64aa86a88bb30fbc200421d861208744c0431f8292212210ec30912fe0c6c19c80fd063e0c844c1821d108e1ad210ec5e112f21ba43568497094e176442980d105ce0b84179821d054a0f024c1c4030d21260643c86ae92ff0c74352497d8a221ac24bdc9750d611a4e4bc86fd0d2525e62f084a30dd30f8424985df098a161c3744847880a1fd438487db108d25de2df86c88e0f1c1c24f4975880a22a4384486f8422042242fc86f1072137c42f84da92e7156427349718d660e1c356496f847e0c124b6c2ad0d4521be240886e92d70b4416981f703ea1e9a4b4c09b0209259e15f87a092cb0f2420743dd8c0e19741ee49638ade13924b0c54d12bf134427b45b981ba16e43d0441988e60fcc20c494d86ca0e6a488c0cb1221251e1478178924b00a40064007800e249201ec0cb007908be091822e88531ab435986a901de10a23f3c341067e01e43f3486187da218213ec27d128d1b1e2e286c68a23171428848618b6221824a3c311129923562e38946886f170c21b46158b862352029c20d00a51446288861492ab170c4aa479f8b861e7a485c53512151d8e29887628d1f12ac347495d808e088a4adc52b042d05e60bc83468e771734202873a904b2094084495382da254a3f3c14b0fcd07ee0d881fa825700dc10b40f181e204ac05448b58a860a9445a806e92b3011c090462d851a18b24abc311068925561f6843111f5254e0be8608929702dc4a54951806e14bc10c422f845e0c024a7c26309f1197e300865e929b221c145488d911a04224a5c02d0215226e1f783f102511a3e229868f0d151e26290856707a61e223cbc50d0f2d1e0622285250f01222e061889a886f10dc28e837f1115202e1f683f101c91b1e0f8851b09fa1bec1be86c68c2b07c44054367839a0d9a01cc013007102ee003861501751b9e14286e68413141427f81b90411252603d87e6927301e449c494785a20b4c06f85f286cf0d9c26f44f589ea166a41ac171106922b617682e28e2f1c5c44d472d8a6a22b439643b3809a0dcc2a083b2928b013417685410e620ed41d98377001a03a408f808b02b11bf618986fc92871a4406486aa92830324348493f889e1aa249ec3730a7a0eb249dc4390d5924e603e84b6926f0c142e649358cea15fa499c1d50d1a088a498c3070d2124be020818b053a076c496c2010445062e02080c7032e045c0c5806e9257116c3564197808e065c08b491d83162472494c17b0d210b7639982dc924f099c27e49258c3a038a279c4f30b75248e03987e692431a8c1878690923f1ffc00647d189120c4c2e7478f861e0a143c74305860a1a8a3c0c3610fa21e0248dc0c112351d261bd87488323068c0c8806e911314e4444428386460a0c19f491d832e01ba372c2a50dc9246e063800c92331f1c3bd473183fa1cc201ec03d02410126024806e922f0bb410182e28b07160c48b45f7889a17da48bc5390a01141e28387450a01140e29c85830a051c6e0a6871a9047208c21549158a5e149c365491381a20422488c3750811243e0a88108921b0c6c1a0490b83ba13aa484c4b908e61282483c291068d1d8e2b88710810b14d4456876301092416043808d0455240e22c86de8e37026c094871b01cd240618e833e852b0a5442348ff80ee166a47ec4790b9523ee1bf8418849b0c4c12648f981d20b8a47bc1ef042d23d62ff85f491e70c6c37b44158b76105427d48f186161732477c30306b90a2e145870885870b0c06a82d491db0f4c2cb48eb8a4e1a6a291c103042d0b5e29181cd06ce2382167c2d70b660b3a2d7c5b70b5e0b42474c4c50d5d239e2b285ca91cb1ad4148869a91c707642ba866491c315942704273806a09ca40ac0af10290f062d583c10b49237e01881088cf7019c33d48dd8c1a187407348db85d60b823f3c7e7030d236601888848fb70a543ed449987e6126235bc5c70d6d1aee2e186ba912314c4448401f85d2007a46bc30d0f59145e14085168ebb14cc3ae47ff85561ffa3c1c50f0f0501162a08044918b150446248538866214a430c3ef07e217e4327865b0702218243ac031005a21d242ec373081910ee06e843b10b919c6338849e91ab14541bf86bb8d761072151c2030545234e15a88b48fff076c3ff43a588560e9421242a38a6a141212ac5b504aa13aa00fc27104020a8c469801f0449234e035804f04e103d619580f500dd0216042804f0451142e2b3850a903b143c40e479f8a1e132c3cf480591522012468c3650de10586171816105bd08ce1198556919f0d741aa83311125233624585d0919705dc24484b89193080419a82de807f0aac01f81db04591f563ea841c808b01141bb83b0918f0c2c35148c5808a230e0ef822c91830c4439448bf8aca142e265850b09b922f62c984f8917715943fc48b9865601bc07882e0916f013411648b5809608b2459c0c908ce1022458c051023d007608d801d023d22be245824883cb002400581e4810b08940428228915b077c0eb800c91570a4419f420f841e0b52454c55f0b9920e62668838914f0ad4151832b00de0b9607582e4914b03a438b48a381de116c21348a18aca174a44fc4970df11f3624185ce893312643e6489d8bd6))) (q (q (ReplayFast.packedGroup 6 0x1bc02483e70769258e32886cc89830f8424784c092c314cc38849538986022c260491187ca16b22c2c06f0ca216142d548fb88d2069c2644241861209021cbc177072d22be2e2896a8fcb170c4a9475b8a3a1d6a3e2c307115d11462e188fa8067114401941a385de068a2edc2eb0f890f7e1ef85da8d5f14fc3f244ab88ce2442235c4ab08d511c62558470835b12ac0d6446f895611ba2f4c4ab0bd1131e26386ae8987130c35744c189821aba264c4c90d5d06960d286ae835306a4357418f831e1aba0c9c1930d5d06560ca86ae834f069c35744bb89761aba22bc4570d5d117e22f86ae88bb1174357446988d21aba25fc4bf0d5d0fae1f586ae897b12f435743e787ce1aba1f2c3e50d5d129625286ae894f129c35744a389461aba1f0c3e10d5d123e24786ae8927124c357449189221aba0cdc19b0d5d067e0cf86ae8bcf179c357446588ca1aba0d0c1a10d5d118e23186ae878b0f2c1e2495f856e0d624aec1dd0d6520f6297883c92b3037420f483d88aa20f24a9c43d11f524061be8504916f0c2448045838a8622da0e1c1c3042e00c42fa41ff83fe160a393c53d0e4d24ce15f85ba8347068c4ac46e585da09b4372804d0711248e133857e922f03ac00e490f851a0d0a395c4590e55242e023811e91bf0cac3bd48c38322047a0b9c10b020e05cc3d348b18dda0e2c45148af864205ac1a0479d865e1e72407c2eb101d2106177834d05ca1c723b8c2ed0f21174e06b8106848b0854122821689e312242e943e987022102057c54307d202ba137c4f104dd1ace3b886b28b07160c359416d89e205b2136c26d0d651e463c886b285470a8c359472d8e5a1aca104c2090d65222644486b28dcb1b94359489b92161aca449c9170d65141e28386b28ec71d8c3594085810a1aca448c8910d65202640486b28db71b6c359475d8eba1aca3c5c78b0d651ebe3d786b28aa7154c359437186e21aca3f6c7ed0d6513a627486b28ea31d44359472b8e561aca103c2070d6507fe0ff86b2840b08143594387870e1aca2c2c5850d6516262c486b28407080c35945398a721aca29ac5350d6514ee29d86b28a8f13c42a345338a661aca29bc5370d6506f627881bc841713c410545018a021aca27fc4ff0d650e36278838c8a8b13c42a2438b89e20e2a298c5310d6515262788548911b0adc29f85ac8bb30d641ab82a905e1120624085d88ff7084c03a82148eb700dc3fd425b806e25443ad825b042922160bf888c90e71c7c00d84da814b02940af4857861a17323f0c7e10759086610c83468f8b013407787c50e420642424c3d705261672391c1d70e4504460c881110e410ece23383b28fb70134177822c8f8b11843e2479d8bc61d6448c47158082230a12ac1fd04a9183e22d840a88ef178c158831708ed0436189810c8b4311f42e5447786b2224c2c385a50b52177c24b8476868b0c2c1a2447787a216843eb84b6886b05cc46f425b84b61eea1cbc487089a02d408581050e2a20a425a8435072e036400a836b0c82183c2504435890e1e72099c2ed03fa257448c409b86120c7415f85c105a60bec0a283410b9a173c04d8477026610d210cc33f042608640a48263124510de00c836a82f314bc2df81f106fe10dc26287b709fa127426885af04ce05e23ecc57509d91c5e21989768ddb013422d82ed01de1c9438b811c8bc30a04149860c85071224376417984e61c2200ec01d1161039616a82d102a20392086c28301ee0c942f040f78fea1f3438487db02f1028e08680a301ed1d1e18686908e7716fc356471b8526085a019c03311090d8e05b83628257147409546ff85260a0438446ed8ad20c542e946938292248a33dc5cd12c215b231fc57912bd17863e6833f068205ac3ed45b98a3e238216fc2df0e8e1f1a21dc0b508750be60fe893285330c7443942418b9a0be40a2833f04b2090414c450383720b7a262c5bf06fe146427d449f8292243a24dc67b0afd0ede1a286b4874b15bc2d642f7813a1aaa13ec37912c509b6101850284ab075c11242498936194a04ec3090139087612a84fa836b02d445741b3876e1d141d7417d87d21dba0b6c42b074a0e2a04ec09d02ea25e2073c5c70b7102be02583b0813b1314136849f013a178410e8691015e0f9437687d8815f08741a086a90bc20fe407e8167015e11b41c486ad0f5e1ac41b087d308f21c3c26180ff092e214a057c5e10946212204ec49f013a0f942f0858d043a1acc2de8341067e05b40be827904fa02bc2e685590b5a142429e889512f5027624f85e10b1a087435486b3089a16f428c8341067e05b413e80af112a1a4c01b8249013902be20284cb09a215b42e6409d843a0d040be816d080a146434986090bea00dc310861b013a1d940578859025207ac10a81b3036a0bda04ec2c901ce027431f426d898a09b424fc21d068205b424f44c590ae1aba24fc21d067e1cec35a426d8956087413686ad06820cfc202816d02fa127c352426d84da1a42124c16707da170c1bf8955083a0e7424b80ff07a2092423c84c48d2708741a0833f02da05f413e82988bb715bc29e85a284db178425186930bb61bbc136469391361a4a31fc21d05f6101438d449f81ba18fc167849f04b61bfa44dc2bf0b82113410e82d305a221f41a0833f01aa03fc12d89530c420bec094889b08ee) (ReplayFast.packedGroup 6 0x1aa2071c5bf085e147c2b3828d121e12bc3a040a9800e03ac054806e817303ac07480d101de104417680b1009a15043968731071a00340ef80450e6608a2058c5bf08220e2435487c3054502a617688c8800f001c3b9402b86f6077c0154007915a08040fe800701520c1c1768691032e062c3c6806f01e20032054c007115a07f410080ef08220bb41838691123a246c08d8117009a11aa003c8ad040607f407782ed0f8e065c00386ab015205ec243842f07da100423f80b901621ea2054c2ed115a07f43e38197000e1aac243817b0406079c07786ab085e0fb43e380470b8610441c6831b098a1aa41a183ff09720d7c1e880af07621ad428488bc800f0bb445681fd0f8e065c023820303ce0c6c07780fd059202a4006800f0196047423386a906a2038c092800709a61312071c4c50b6e0bea054c2ed115a07f43e3819702f6011c03880ef0406079c18d80fd0592024406180a9114a047409186a9085a0d4437c849d01c61874306834304b20bf20b1c8f9001903be35680ef02c611840d1838b1125068e10d86ad0346058c22d86ab056a1a4210dc6ad01de0bb4392800d0d5a03bc14e822d05da092c0c589290435092e19a824a843708b4356821b04950ad6356816308c21aa414e8487045a1ab407787050855086e10d890c82c71ab40b1824b02ce0c6c116821b0681058e12586ad01de0bb408f804d008e1d7c100820302c601ba14ec24b0d5a03bc176845f0ebe0804101827102b201bc063816382c60e2c3f84271808e069408f424b8eea1ab210dc21b045b0094353421b85da03bc3928931060a068c497800c832f1a4448d8196811b1ffc17c800c808b2314046804483470bb43af82010649058614e892c824f1464354411185da07f412a816105490096088802480b30dfc354402580b20bb410d802501de1e1c09387250495009602c8025045a03a4138824b004a068c46f402584360bb413888f9004909c6176832f0ed906e61f58544804b0034216821b03721dc42de805903820bb40ef802503b61ab435881270d46034407587c30e3a1aa411585430a161ad210dc1b907f201640e0877105da08040fe821b09e203a407580ef05b62494037838d056a09c400681df03b61ad4358850b0d450ad602c820109e207f4074824b069509c62a880af08d506e61df86ab037201643b882ed116209c415a8025024e0344075871d0456079c35683510d5106e602c82ed0372229c39b42e5865a0b9215ac2b5001909c63b888b1071a0ad4138819105da119c0218899001a1c7439b43bf8ee20164176853f0bb60efc35588a5095508b6176822c89570bb4197876d00190efe1c680290d56119c25583bf075d14fe35582b50b0600343b8805903ae14fa1e6c3cd0991160e3b8805903be14fe3ce854487571f5445b86ba856b03a40618126845b1c84461412785da1c840c8811682271ad429f86b081eb0dfc2e187d508a213f40a9857d05f617ec0938670818f0134234811e80b3016448c832f0eb101663b88059022608040c880f5071a0d2c0fe80c7045903d617680ef121603d2116c2ed1232219419785e50ece0ad40748353001a0c0c43c80cb0d9d031e02c811304020d2c0c881fd05da0eac27880e901d60b6c38e83530606031c00680cb0bca21e436240c780b2044c100834b032213c417680eb0e3a0b6c1a9830301d21dc4208838d03fa25142c185e511160034063822c89e30bb443243ab8ee2016408982010322079c176835101a2044408f4351887a0dfc28c834d8b7a1f521a5c19105da068c3a6811a82270bb442082230223011c46f405980b20ad41a6877a80b3016408882ed065e0d4a02cc11105da0c0c1a88113009a119c23487db0756160c2a0822303fa246443287c101d208b402c800c845b08b436986d10d2e1594278422d8d22121c35a88a10d61044e17683510ee20444377834b022608b4407854486970d2c3b946ef85da0d2c17086ef05da0d2c3be835101d2044c391881108d61792408c81100191bbe18186ee8ee30cbc3b8481183be0dec27646ed834a064c03743b3809a1bb41d9838d0e591fae23187bf87ca13223a5c3e111d1106e2f3895e87eb0fd406f841a853711e43a5407b80f612d20e4c211053607243f585ee8d4314d429886a08f070134233812080f701ec2594743842e091414d45518bce069c1ad43e9851e15420f4c0dd01b217d43d3864d07d105ce0f48173102202b408481690be51c6e018871a8e7f0f940cd8469099103d619587cb01e90e661bf84cb06c225543df879f09ee1e0c39f839902a609943a1858f093522de132849a90eb194c49a432581d203040cb80f100dd0b3e16782d5064a21d2396c89301d21cb22d1c5190d390ef627283bd0b451b362a182b70d991dbe03888ae8e0b125c251844f0e090ab6156876e8f0b0c343e645d786261e1213dc7f70b5106560ca81a900dd09d60f880370eb604ac3f581c904f609d22d3c1a106b1090645b834100f209022b6c5431221108e2d685d70b4d0e1e2a6856c840f11a4077882b070e108c103896a922f01a448b45858bce06a40ca85849207123c48149838fbe0da24c0c64306d125fe2b485ca92f715dc27f497987c213220f1c0090016078a0a6c2a304061e1c1c44007829a001a165c5b7059613ea2cfc59f094e177a4b5c461094a)) (q (ReplayFast.packedGroup 6 0xcac1aa400980121e4211dc3e50a6e161211cc2bf063a0c24120422d86fe0772114c531043b15bc1de421b85661a8a105c87b0946177a0ffc4630dbd07f62b886a283f3167412f859683bf032424a840a83bb16f43cb417787ca05da0edc0070d49075e2a081dd0fb507561f288fa837f076435141b98b8a220a0d9c1dd0d45069639b820a834715a42cc41978a521ef20c9c5cf0b9a11e42b586b103261aac24589770d220df439f86e90f5d064e2328978831715642b585690d621c34388412588d2118c092417b81361a9a0bbc6ed098d05ce35885250d51058e22a86a9089a1aac22086ad08a6123c3b441598eaa1ad20a6c7ef0d45050e24288c70b9d02160a68203010904ee0f885c50e021bec26987a6826715943de41258d56048604e8686823b0ac4351407d80fa1662088c479091222cc348410f8f1a1a42083c43901eb0fb41ff40db86fe114420f83f301b61c22078c457084103a6118865281c712e423984b6819711ec1ff40c787fe0fc41f786f08187099c4a740b984c607e2059c4cb103a13dc132857f0936092433a40b18d621bcc34d40a982ee1962053c4570815027e37081f7064616ba01cc03912b500561b48019002a042a046c59704be0a5a045c16f107d02260848107057e21f43b582d5105a02cc0b940838ab2138c4bd859680fb136c43f84cb0b0101ae24b87e480d3004400b821480831664020859680b7170428d8700808b14bc4214009840614ec00440438bce15b2020c07d052d008e0118954807f0bac343402b813e03741fb40298bce06541ad402786b60d540d083188047125c263400985d20cb4195871d0f71001e1768007001224640118027005209c2013c9190046001c0d280470012009c07786ab07da1ac4176842d08d21aa4014811701561eaa014c04705da01a417c868d034a03a4035800d040600fc02d8029011d008e0038919034a011c034802b0012009c07786ab07da1ac420882ed00821ad437282a507d60e342e1808f079202bc354843106fe010c01187b1022d008e07782ed021e008c3cf8725001a079c47c4043834a0f32020c6a301de104400380090d62009c35589190082147c2b3841109b618b426585770406141a015c009004e1aac358800710f61ad428f802b12321594077841105da011c155804111c2136c0e084cb0406088a020c04706be0d84354846907ce06ca015c009000e1ac443d86b50aca24da014c3e70371009e00486b100560bb401480cb0186003402080eb05f21a8c0648026808300ac003846505da09c40ac811e8057011c48c4029800e11941768029008e00ac03780eb0326046a015c0290082001c1768201008600ac0b1820103aa08e40df404388ca0bb40cd8491023610241e480a7027500ae3518009004e1ac2014c00708ca002435882ed023a225c09080e9033600ac00682f9005100ae176800708ca04840cd80090d6200ac0ed802880570bb40038465112e04840d2806f03360024358816100531a8c013c9210e510026003802900121aac23287488013002407784330171002600480ef0052010439685c3000e0bb401385090a821aa41bf843d008a1aac02181430326045c05589550c7e00aa022c46501960472021c009004e150435480ef087a00a4020872d06fe14242e1800705da1aac05889550c7e054c01580ab022e06943e382dc805720bc3834027801203bc01480410e5a170c208838d03be001c176822903ce0804013806f034a09c40228117085a119435480ab0d5614541bf821c804f01a448c40098052077c020800909aa001c17686b50226022c04480eb0326045c01384ef10f60cdc2cf4029800e03bc176802903ce07f4101800d01d21cbc48c82e100e2069413881970636031c2168465060e1aa409386ab07da010c35a83eb0055010e1bf85bf10ee03d2015c4d50d6a044c152856f084500a617688f9001a020c392400781de1044176800701a203a4014804307660e2435482a306a2079c015800d0107075c4648919037e01ac11d402b85da010406581df0056088c041891881170bb438a82550019022617682a502221c5400640439232022435880ef000e03ac208804304061b9403586b50d46147c31685770a01010e02386b101de00a400380e908220bb41c680430d521e7c0f3806b04561a8c15c87890d69010e02382ed08ce010c1da800d03fa2412044c6b101de00a400380eb01d210441768745011a013423385430a761ad448c80890f0600f4064800d0d221db417c817b06361a8c182890e8113119c026808901160ebc1af83750e2600340e08132811b03bc21c85bf0a121ac400380eb01a2104417686a9011a1ad437282a50f3e0dfc0f386bb083e127448c8071008e0eac111854d03821c7a046c6a90d62001c2c687890a8a1a8c101891900d703ac07482ed008e0232014c6ab000e03a417680a900520b6c07180f1123d00a6054806b000e1aac077842f0b7e0344074802505da1db400680290e82125c2f487c8805302a403580070d5603bc21780b90d6216fc075841105da1b941c6850d07321aa405780291169038e351800701de10bc05c86b10b7e03ac068841105da0c6c18280e30d6a0b7c37286a90a1e0e62078c0a9008e001c35580ef085e02e435885bf01a203ac176876d05f20c6c351830501c61ad416f81ff0f86) (ReplayFast.packedGroup 6 0x17602e86a282870a84351413b853e1a8a09ac24f0d45017e02f86a282530aa4351411983761a8a030c0610d45040e2ba86a28203094c35140ff84ae1a8a074c23f063103962b986a281c7078435140c9855e1a8a04fc037008a085c12282470b99021e2e7847903fd01e622f84c280b71f9c0aa870680730944351402182c61a1a009c2bf003607c428d85c105321dac371831b0652008400980fd0072016c03c809f010e032424287f9028612e42ac858f08ee1ad2064c74710f1021e01080130072027c2e0851b0d221aac06486a902f224ac04340c988ce077a04fc5c10a3610b422284390d22021e35686ab03e20afc16a80d1019204ec0dc84cb0d6101de222807680f30a643534077900e20a4200880b0c3a186c306866b094201ea039c0dd022212e4071866b0cd2121401580e88027004c343406785e2233a02dc7e900e601e410b40138072170428d81f100420afc371832906360b543b58299003615dc161845300ee177c24b805b03e20ca415f84b7010e004c03386070c12126c31e865d0c420ee42aa83db025200dc3a182fe80ef008422985c103e20afc16a80dd0a36034437183290ed60a6400d8077092e027c212842b02da1a9c1be838b0742178c27d881f071e11642da84d301ca03fc018802d03d103fe08582150202070438d84eb0db90396229816701fe040c25680530802085436881c10789027e229851b0d82178c36c85790e36182430686530cda16842c785910a46044203bc02108a617040f882c3057e1b8c19482d50ed60a6402d84b5090a146c15f86e30042114c04384b50b8207c416a80dd05861dac00d847d00ed021e0188939059901de19482bf03121c241fb823080b7006c0f8851b02fe040c0338609042e085431e81c90af216442d08708802707c438d84b70dae164c00981e88073235c010c2bf0b8207c416a876b0532006c28d803900b603f4010830d0f0a037c3aa85cd0fea0d142c886530cb6084c00986190c62074c00281b7082a0392010c2bf05aa034410686a70bca1aac0d3869108ca124406484c9081204641d380870042014202dc0390b82006c28d81f1057e0b5406886e306520c6c3b582990aee027c06f86870586037402d80770d460c2c44381c3050e126a06fc30d0f0a17342a68874813f15dc0f885790d0e0d1435180d101ba1c6c02d80770f0a1c2202dc6bf0d82016622b84a3084900e62e082bf0dc60c6c0f882d50ed60a6400d8577080600e402c83450d4601dc353405988060c6c15f805b0d4615dc2e0807700b21b0a03bc5e50bbe128c253863b00ee0c5c2d340778d06037434c405b8616221c202887480730afc371831b0532006c2bb803880b315dc43d820b0bbe1b0424b83ed086613cc36440398d4e100c0d385e50bbe125c25184a700b200e434840598d46231c1a286ad0d6a10cc0c940398c76111a00dc09f0122006c22f84a30d8d006e11e8077003604d40f8851b0b821bec0a884fd013e03f40488039051209e40d3805b09a20c6c37f8785057a17941ac403980b2166c1ca83d90cbe00e202cc29311fd006e04f851b03e203f411e81350b821bec0a8805b09a616dc2888215042e0a2414985e1050217d430e862f0036039400081d28037170428d81f1047a085c14081350df6054414985f505121a8c10a81c100b6134c28880df0be201a400d870f0d62016412586aa80ef146c0f8809f01fa08f409a85c109fa1bec0a880770d4d092e1b987d880ef0c8c148859b042e01dc1ca88f5007108f60bd86ad071a024404f81f10a3617044be84d50d6a179c02c870d08d20f940ea83ad127a11e41af87d30d5507661f2853d0b590166356805909f902462e08091085a07640f8851b0df6220427e41d99276024209ac51b0479024628d823d063a0242088c909096d02460488111047e231a048c11112fa016c26885b70a3608f40f886fb02a2170427e809f01fa1a8c12581c103b2078410982650bc2187409a80e50122003209ac151082e04d2125c24b022225f402d84d109a6146c11e81f10df605442e084fd0a22027c07e86b504e2037c20b81350426004c2bd413584ba0a4c09a85950b421ae209ac4b3096e04d43f442718a360834138825d052617ec3278381071e0f4c2a489730b2d09c633f859b07020f5c32786010071099610987fb04ab097412f424b82221a9c4be86a30ae2146c11e831b08ee1d1a088c97d013e21e43d685cf08f21aac34880c90c1e1ab40bc86a906e6044209dc45b084e21741c5409f83e2146c37d86870b820a3404f845309fa0b0c06c805b09a608f4125825d04aa0e0413a875b006e25f426a827104ca1e9400d813a851b07c428d80dd0df5027e343809f12fa13540f8851b0b820b0c37d805b09fa08f4269816304e3146c0f8824b04ba036413883810c96193c2f785fb005a01a4438427184ba03640f8851b0eb609d4132810104be0cf43bb426580f21ddc034857a84bf019c339409f83e2146c04f86fb00b608f438d825f01b2134c2688455006e04ac3ad810102160a04416813b00360e7c2ca87090906172a12fc51b03e21c6c2e082c300b613f437d84d304960e0406c82810c210966178835a84ab192c32785ef0bf601a440d409f852207c404f871b002604ea125c12b0026187a080c10101fe01a4166825d0f4d09260d683588483)))) (q (q (ReplayFast.packedGroup 6 0x1ac4293819b01fa1bac2af814509b2135c0e681c50d5211241b3885f018e1eac04b84790b761cec2518078828b149c35483610612137c10c88310b6e0a3c0a2897487331a9c1cc86b4874f0c0c3aa43a58d62159437586a6874316fc39d84a308510e6635885650dd50d9e2da83f106ce217a1c1c3830d910e5e19782e90f9606520a1c14302da0e562538176870f128c3f8437581ba1e841bf89230d750dc615b853905171794145436386ae0d461998178869704a4174835286330a64232894106310a8e22983d30f3612cc0bf86f503d103b615184c8803b117c25280ed02ee00721a1c5dd11d10cf62f185df094e0aa219dc359066f12f42d4432d8aee006c42a4061859e01840a040038006001405e425b8026114c2e084850492090c384829d0c12032c41483ef0c8a2164499832d036e204c24c825a865b090c38480cb086e1202194c5c110010a2e42a83c0848f125c17b4241848e06340ce8179048108fe0ce806e838706a431240c583021bdc4788833068e09741908563051502c60e1869a8017177c25386510782177c253865100161aa4138854307ca14dc2d4855901620392005c5df094e1944251873b0d5a125c1f085a9047e15bc072866708ca12ec013835901d20314066800d0652002c29c82f0865310f41c7837f0a8e0ba4114c6a512b21a1a0b9c6a902e6146442a8228842b0c6c39c832f07d61a9447484c9057e128c23286ad0f421a1a06cc87b094603c42ef837d0aee077442a40d5806e035406c80dd042a096c4a685f2861f0c3c381427f806e09fa15dc2bb10190c9619785e506b50c8e21d839686330c6417d431d81a21b6a18cc3c902810a8e14d84c70bba16a213bc2eb05460aa2078c4a301e107962fb84490d11069613b81a5008e1ce209cc54307ca179c385412f827203fc0f2812e862f122c3bf413f80ba04fa183c46512820a6420543058032004413f42ff86fe10fc1cd42fd8ab215a40d984e685f7250414c840885f310fc3d942f78aee177a161c1e70585012e02583e705db017404742e580c203fa16fc4c312a6063c03742dd87860502116c577045a21520d5c58700dd04c609881aa81d304c4074412d826204b209cc1390d2104fe09f8690827b04f4348418f831e1a420cfc19f0d210b6e2498690831b0634348405d80ba1a4202fc05f0d2103360668690833b0674348419983321a42060c0c10d210316062869080c3018434842cf892a1a420f4c1e9105902ce28780b281ef0c4c07b42b98b6a218212dc52f04b502be15c80ae859b132c439408581de0212165c5c30b4508ae2e1822a84ff14a413f41338a4204ca0bbc46902ed032e1f780ca840f14cc10342c18b660b2a15ac4550eed0026174800880870adc02142b38b8e0fd2158c44b06c505f615c817c803f009400f42a385d60b92077c0ef054610441c442af89a6211a12ac3d1049d08ce18488790d55055e418883504a905060a0869081f71584119403d85d600f42a940f9891e1d4a005c00b01f21b6a05ac0b50d55028e0ab80a3014e03ea156c2870aa10aae34386ab013a1a9a11dc17b0d49071e185887881af11042b585d108f21fac0b3823b01ae132c0e342a98ca21542152c4cb04d9066e0cd8690854311e4244894108110a7e44785fc853b19dc2fa85810fb90a662488690851b0a242b4828c83430684348428d8a5a1ef2143c2ef0d35020e1af88210105073e24788e882a7054c08441c789ba136c0e781c7113909fe1e9844f073d09ae20c848c806b018c01a81fa84bf07f43c542559066060c38441d78252075a124c55d0ff107a63dd88130fd107564b6856c83a709fc47b41b98bce07520d6c16f0e11019e2de850d099615ac26d85bb07f61742016c02d0592083407e85e3023a004c0d681b904d6019a0dcc11d03d221542f1833908a617042c681b90e72177c24b874f0d2a254443e876b1272097a0dcc855043506b642a85e3035a086c39c41ad88a6083408e81e9122a074c01b81ad10aa178c16480fd0bbe125c3a786b7037209ac17883548373178c2ef811d0d320af410d84a9049106b642a811d0bc603f418d85df092e1d3c0dc82bd04360d640ad81ac837321ac19c858d037224e412a41d3823a07a422986cb039a235c34a82870636074a143c2bf08a617043f180710e72074e07281d283730c6c1668167037107a642a80918bc614dc1e0402d83fa00b408e80130a621fb2016c1fd0d4e0bdc14381c1005a14c41bc84e4805b1704048851b03e21d6c3bc82150ff600b40f482ce850f1a9c0fe878b0122170422981f10586146c26a858d013a060435582870e4e1aa401b804502561ddc1f480170af60cec16088ae850f20cc1c385cc815b02b42e940d781ae02b4082427b86221e5213ac3e1074909c623183e5127a240c1c6856f06e109962ac88cc84af07f4272422b8a3a1a720c4c5f1031106960d2822a84a7070407f40af82fa0f1c05740b9924602e427c4251857e051c42d423f878e0f2c20341d783ae1a8a013c23f004d05860b086a2849f09ec351424b855a1a8a123c8270d45078e11f81e2848b2574351423d91361a8a118c4e90d45082e3b186a283c3222435141df8bb21a8a0e9c4770d45072635786a28387224435141bb91c61a8a0dcc54f0d45064e34086a282f318ec351416d8fee1a8a0a8c7190d45) (q (ReplayFast.packedGroup 6 0x179407086b5056e00fc014835b0b0e177c25e80270bca0adc07285a8807f1ac4024801b01c21ad415b803f06e203042f282ef011e019c0d081950b0e01c42ef84a301ad019e2b58371099616f42f2841b060603a435282bf1266174403384750d561234005857701f5023e02482b70bca023c0ca834f0b0e177c072833a811f01242f282b703961ac417783710232023c25180d90bbe15dc0ee837d0842117434380b50d520c5c355408f80920adc2f2808f0bbe04d42b683e5079623a2047c04906e216f417785e503be125c04780710d521ab41bf8228811f129c0248371071a0adc2f2806f07d6023c05781358d621aa411686ac811f093c2d581350442023a08cc2ef0041035e33e86870d4a16f418a85e5092e128c35680dd10a608a4355837f01ae1aa2070c0c100360124358819b01c103b62f2851f04f203b2070c51f0bca038413c812901db1c7425385df0aee068a070c19f0395030607080c100921ce40d485e501da0fac474848f010103b607086b103361ad2070c6b1033e030402487390352006c199871d0662179415e805d01c20fac474829b0231038602485e506661ce419880c1057a01740d486b10d6a159407080ed097e04fc401814081db0b6c47440e191fa0b7a060c0490e72006c2f280e1038603b407480490e72179400d80e103860c0c358875501821ad2076c0490e72179400d80e10d62070c0cf82bc81c3012425185dd0e7206a400d83330e3a1ac42f282ef01c20c343aa86b507d604e42d480ed08da0f2c10a40e18d6201241a487390352067c16d80a580ba04fc052814080b3115c247805880e3161c09c403f8a121434145401b803600760cf86b080371a6c00e8049007e01c40af80490bca006c19785df03961ad42c3885501ca0f840ca88e90b5a131c23c848f0a8e1aac05a845d100e1ab2038c0490bca007401f801b065e1ac42538179039603840ca84bd0d6a161c038824f061a0992070c5e5065e129c0bc81cb09461ad435681b50d5601c411686a908c605da038c5e50d560cbc005401b81fa01242f2807101c2177c00d819502be096200dc5770b0e162400d86bc81c303f42f284a702f209640ca84bd01c21af42c380e5049d03862f284a702f2072c25186ad035606d43554071809201c439c40c18bba086a038c0490bca0304352403f8d62149c02485e50aca00fc197807110ae072a038c5e501c100fe3588565007e066c35885270092179407081ca807f007407e80490bca1ac4199873902f206a417888ef0ea9007634381db0d6201240d380710bca00fc35282eb06b61ad413b82a905760cf415381e700da007442a86a90f3e1ab201fc1db0d6201240d380710bca1a9401f83a706ad076e03881c50091075607588da8397068415e8358838b0cbc35240718d6201c40cfc56b11e10596199865102c901c6038869a82ef123c4bc4165834e17940b2873880e31ac4038804902ee066c0cf81ab8bca1ad4196800a833f179406087388337159442b4177810201c20b2c3eb01d9030635a832d0435020620186aa80e3012416480810d621a6c15e81a10bca01c4060835902bf047435a40c1857a068416485e506661ce4198817906ba0bc416d805d028204fc060811502be0b7a038c527057a06842f2856500e20d64070c27902f2166425382f680e3159416482bd0342179418d83330e720cc40bc807106ba0bc435585cb01c211e4251845f05bd03862e082d70d5a0afc07088d482b317940d382eb065e03a41ab4145894e0592051c45700b3128c02c80a30985037e0ca8358810301240d082bd0bca020417881df06a20d72040c04903420c6203cc2eb048101260bd86a700f21ac40bb804902b202042b583130b9902060ba831301fa1a942eb834704ba051435a887b0242020435686b50d520e2415280df059609b20acc1590d4e230435841598d4e01e407e86b102ee0fe402480210dd615642b2855f0d6a21ec0ea815b0d5216f41c580f10d5a0dfc086c26b0612173a03cc6870d4e01240ed86a700f20124106810d047101e6353830902ee1ac403c8158831f001c11d417780921a9c355809d02db1a1c003809b81361a920adc85503c10126024869a8103118c260848f0101012635380490d621f1418988a90f9a251c4188708828b0c4c3aa41318b7a0e84426409782ee161c04b40818fd60f940ad813101020dbc07283ce8243128c22b84c080db01b41ca40d588d21efa024c69b0d62012446086a6818f1ad431186a880930124353839905e621ec2c686b102421aac14c868702c60354181886d1152026c3758831106e1a942e78559091a0f742398475028a1aa43f583e5031e067c06341458a4e00dc1cf839d09b20df402280f103ce1ab439d869f05c5035643d80d502ce063c0cf816d00de161c18483410dd60c6c2ac83370bbd0356358852702421a1c0b1887b0b1a1aac14c87eb0d5200dc06a830910da1bac418883709b20f741cf40d5853221ec3f586a90d621a1c4a8828f028a1a1c02281e702c6149c055876501a2035402c858b0d49051614c89650281031e0d5824e812f0cd42ef404981fa1ac4353804911d61a6c18881cb050a0862024c0490d560e6403cc4650532066c43d897880931a6c353819b073221ec03c846907ca1324263829b094e05b4127858700920bb4037407990f6) (ReplayFast.packedGroup 6 0xc406c406780be018623280f90005017e46b894103320af4030405980061d4423381bf11162172015c23b00b200aa00ac5690029016619c86a502c6213403380310d6a017c2f2806f0d5201c402c86ac80e300dc06e84350111016607e805880df000c0198315010d017e24480a900be1aa2033c0fd041a0bc401886b500ce17941a280a080cf1a940b180fd00be1aa401b827f10260f4c435835f00ca019c20882f908de02ac2064067870a1eec326817f0cd60442032c1ed0502256a02fc003109a1a940b180fd041a25843a8853301c2156410488d90b420df44b8822901ce218c20e849d04c6079c2da85fb0a02173432d857705ea155a018c0030a6209f2015c02b0062000c34d853505fa215a018c02b00620d14028c5e501fa0a6405181a10d4a0af42f280fd03be1ab418d89668063114c1a280030d3600c41b9823c808307fc00140338006040c4b0403180061a6c3548245047a14a41e980828057000c35a86a104f9007605880028037135400140178c661824018829303f5005618a85cc800b228c35640038036235c00d805101fa0084358801d000600142c6851f0aca005c10685a100660cbc00a838f07a604cc409854b0b2e00ac1e9851f0aca05bc0208066805715dc1be86ff0af213fa00ac00501fa00842b287f90d561aa42b2851f0b42212c3fc85cb08f200ac0b78015039a017c266887f06be227416380d3020a02ac04c84090b76116439d405f839a019442586530de2260c33a80d310de01f2020c16f0b3a12dc10881528057147c2b285cb1092168442587f90056073402f804105020b142cc86f104c2099c1638301012a25a202fc17f096207e4020c7090c12260443f4033800a147c07e80210aca1684425884d0d4a004c15f876b10fa00cc0cb827f07a6204c14986ff06ca165c3dd8663108a104c15940338d521a9442680fd004215943fc86ab0b42004c15f876b10fa038401588d905aa073410787090be6026433140178d62006c001801d00a21a6c15e8017065e0ba41a5818d033a1f2c0374017800a0ce4352884d01fa008428f8565057e21f42e5805f002e065c1e981f90b2e01cc0198296802f147c2b280fd00421a94426887d0b96017c45d86ab057e1684354802b00820384169810502120c9c00b829e8083147c26586e1059a136c02085791305017e0bf84b100e100ae2b2851f0b42005406b855b02fe07e43844005857a03f401086b50bc60474002802d038a0d640b3818d033a01bc2c385df092e12dc0728254800b1ad405f811d0bc60af407e80210d360ba442686a5057e21f401580050ab217242af815b01821aa40598713038203fc02e873900be0d642c3810a81670d9408c835902ce12e425a83d5072202ca060c11d0bc605f4125873907a21ed41ac400581fa047405f869b05d2213435282bf0bc60af43fc85a10b9611e400280c10382030c0c6819d00de161c072805e818704742f182bd03be0c6c39c805d027e08bc01c40c18a4a1c7c26e84e10a72215426684cf11a20b0c28040058d520244265850d0e3e0b3426d85bb06d21924323863103a200140fa83290c1500ae43c88330b9a201445485590c9a194c0ad8675099616ec01582d505a607dc491860903ba221401984130701028615e80c10192030c0bc405f8b4a087c1724051803a000c00d86b1023e028434388d7041a03b40cc82bd08f2121409a86ab00ba017c4a08739027a0d4c0bc815d0236045c233805081db051c05fc2bd0bc6047406040a18d0e006c46b86b1023e149c00d800305d6213400e82bd03321a9407686b50aca168409c81cd11ce11e424286ab128204f409182bf0ed602841af87928143212c26d887f0b6a20e432986550cb619d4309863900fa02fc11b86ff10d2028209cc5270aca16842e585b90ab622fc242835f0ca61aac33a82a108ce1dac354858111d903b60018199003a0af400d85e3023a0d6439c805d026a172c076855904a504d623c848512860502076c0030332007415e811d0bc60d6439c805d0cde1aa4358811f003608342e587810ab21aac4a080ec823f04d446b801a811b0d6c18d8739008e088c046811e826b007400181350d0e066415e86ab1282018209ac6b1003a000c00d8485027204d42f1814791ce1ad209cc2870d0d04d615e8135018204a43424135818206641b1412f83d60abc2c8821282330c6c3b7873882170634037409190aa04740484079857a01e207dc4b502f21f5a076c01d00060af4199873902f2017409740e181a2037439586ac81b30d1435a40d78b9612c400a40cf831a08fa061c739031a0d5a060c35506ba067439c40b9854e0d6a057c587013b0bac197819105760754037408d81a20232047c18f0d4d02360f382d880eb030c2be81f3046a22541344049828e12743a040038d4e023404e801b0302012410686b1074a1ad43e88453011e1a9405784cb0a1a16f4184884f068222a44198805106e225430986350ca61c2433a80750172000c08540af8a7221541018500811f083411c408d8d4e05b40244071811a1672033c037104a011200ac4530b42138426e84cd0fbe0052024c69b0d4e006c3588309030622a44198831106a1c2201fc2330d4d00a609f80cf0281009e09481ca8037006c02486b10182009c1748397064a04a415b80ed0d69009e060801b0092))) (q (q (ReplayFast.packedGroup 6 0x3640388042805f1a6c0d0802e8033006401881c70069012e19782eb013a178c05c4035803200d415e801903320bac197804986a607540bc403582460032018c6ab003b119c4a08112803300640e380310032007415e838f0d0e1a6c3fc8559006a1ad4043811d065e178c2d283590b0e033a01ac0070b7a1fe428d8445090a20541218035019620a404580b700fa190430385eb025e06dc03a4035800e146c12484450bda194c320864b006a01f4051894b02de1bfa01ac0070a36121422285bd0e7a1f4c1ff80b7070216d43d182b8803b0af400e812902660ba411288d304020cac067834a806300640e38019001a0af40948007090a11142de8133003a1a9434382bf102a1fe42ac8101006206f41af80890fa61cf41d483a30d5a02dc213842101a2125c16a82d300f607d40c440198d560064054818b11e100660158013821e0b3c207400d800e1a94009869a801304b40758144800f003400480070d561bf435340098032002400680070d561a9c11980490d6a012c00382330092239434d80fd0592013435483090a560cfc48387f5080a05242f683bb0c4e18dc01a8186809b012c0038233009223941c78125020a04c4356830908660d1c19f87f5080a052432a87070c9a0e0a025c0ef009a03e2006c04b003200240cc8053001a179400dc0d900f1003600c80090332014c00386ab00360064197800c80a70cbc17582bb0aa5006e242897f0d6900360cc82eb057a0d4c06485528013001c155804b0032002403786870d521a6c00d80070d56071c29780070d56121401b833900d21ad432c816f0ff2157415182811075002600c800902a2003400dc1a1000e1a6c00bc2db00a5003624280070d1e002400d80e1071e0b24343869b0d6a14ac1218157057a1fe42ac855d00c602dc00685b10e760ffc069835f00fa079c01886410c8607042f6821301160a0400b4063890a03841c7873d1052201c1af86550d5a00c432280d3038201f40f38816801b038403180090d36006c35a852b102a0e3c05b806503ce0814006807706be0ff403e80310cc219040e0808b0c0e0a04109407781c20cbc08386ad12e22024079842b092e12a42ea80fa80cb03841c780d30a0a1ab41be83ed0fa61edc33040638106038c018405981ca026200cc0190097001c040403f86be016200cc03f0d4a05ec00c804b068a1ad4024c0c70091012e00c81a10bca0af405082f105b6012c26188e9022a0b72025c2bd0342179425380a502f21ce40e5403f807e08ea024c85510f6042a01fc01906e21ad41a282bd00ce047a017c5e50252009c02587388033001c01f86a501da006200dc8550bc6030200cc0070d56071c00386ab088a1a6c242884d00d21ad400d852b04921ab440380f50092006401786a90932194c32a86ff0cea18bc33f858100c61de4133809511a900be00386ab090a111407a80070d561a6c22284850a56201c1c78019109a0124124876b053a191403e401b80d21ad400386ab088a1a6c242884d0672104400d86a90a5e19641e982490966052c03280fd11ae00bc1c2864f0c9a18ac14e8063030900be3b08273005e07a40c281ed050218a433f83e304ce0b42032c6a90d6a1a6c0038147029a054c343839300ca0a8a034c855018e178c072811d0b49006e00386ab090a1a6c426809101ae034c35a81e70a56006c46b81af088a0afc3b5825105aa01dc04980690175006e295876b10fa006a076c151038e03b20abc48512fd03b63fe80ec82a3001c355411f826604a40a8811e82a71a1c354869b10261ad204cc09902a30f2407f414d8d561a1c35484430d3503b609980ec819b017c066840e828f1a6c34386a904fe1ad20a0c52f006e0e6a019c0b100ce00ca00dc01b04b504fe00d8322800709c400140ef81de000a09ec88d000504e612b8002826b09d400140e381c6000a099c1b30005048e0eb8002823f08c4001411b83b2000a08bc1bf0005044e42e8002821708740014105840e000a081c01b022503e6396800281db1acc00140e18a66000a06bc75d0005034e4158002818f14c400140c3803619ea060c3df000502ce0e4800281630de400140a98376000a051c01b10cd02660a68002812b006c3ab408982a2000a043c01b0e19021629e800281070ddc001407d80360daa039c01b06d901c62b7800280cf040c001405f86f6000a02cc4e5000500f62738002806713b4001403189de000a015c373000500762a08002800f00f43538033005600f4353801d000e1a6c02c86a900621ad447280450612019c18340458d6a14bc35387bd061215740ab401d8d4e0074019c31100620eda00ec0030d4e1a1c00e80330206091434d80c70382199200ec045003900f6001802b00e2017c19780310d6a00f4232815906f20bea01ec0030ad201bc34d828905d6065c354875108ce0a0c0f18503033200f4006405f85d601bc02c805f08ca069c192891702f101c601886b5068a000c197868700de00c435a869b00e200cc3548379037601cc08184ed0156043c0e082b510ae1e1440c81690aba1bfa039c48f081d01c634388d700661aa413f835f059e103c055810f063a1d92022c0030a620084343820b03fa097c35484e5038200dc297835f008a0e6c0f3890080df000c00482e90109019e148834702d620c407b402b80561a1c352817b00ce) (ReplayFast.packedGroup 6 0x160018001000a25043e886a6800b00142168113127d00160008015001e00143c786a6800b000c00080070b7a146c00e86a707160c4413d86e7030620cc44381710d520014384837f03de249a002c0010006001411d400f802a003c00385bd00220dfc3db80090612001c1bf851b0b7a030a007c00f0d59005634d80138002023c00140118d6a0134354400f8006116c058840c801703f4001c00105561a1c001800900160c440078175061e1e543cc82790d361ad4081887b0269000e003800900160c4400783f90b7a00844ab86b50006221c1c586a901e21ab41bf826b0b9d003e343800b00120c44062400b8d0e001c004800b0626003c2de817500420d1c2eb87cd04ba004c12682950fea03dc32a85ed093e0c7c0aa814f0bfe180c00880ab00aa00ec09b80db08f2029c3564013800e002400583130f9a003c2de86b5000621ec0b986a902421ab41bf80c2801f00243e8800b8d0e001c00485bd001e00c400f838b01e20fe435486ad0a320dfc005863f0219002e003800f00621aa41c580f10d5a0dfc28c80090d6a002c34d8037107a074c184886d106e0f72007c6870012003c009869b06122142009c1330065003e34380010d6a00242298181001e1a6c17980130d5200dc08480d1001a0b8418488f280270394042802b00a6004a007c0b10165002e2c6810301ca04cc01e40098d4e0006000800b001e17940d3804b0012006a007c0010016003c0068345000e1a942de802d025204cc15f82ef034e1794046840308ca1aaa007c0070d4a005c35485e50d6a003c34d81f1065a005435684a308be05942ef4015800e14642de837f087a0d3416082d1098a0c6c2da806b0bbd003e0d3820d02060adc01782ac8017002c00c8015000e0064000800f0016163400b806700461a6c2a480070d0e005c354801f0716100c35580f10d5a0dfc01f814080470cbc2f28129072e0ba41ad4019801e002c000858d068a008a007c0070016005c000801f0b7a17941c586a90d0e1a9400784030d5603c4356837f01ba039c11480250c29003e00386a50d0e005c354800b000217940d080350d360d1415f8027057a014439c81190d56017400780190561008e003832f0bca072c0bc84a704de177a005c007000200e41978017003e00a428d838b0d521a1c35a8037008e008c02086ad036a02b417f86ab001609e432b81b10bf21924039400b802e1aa419785e50092125c02c85770015012619785e50bbe161c07480de8047001c34380170d52000400f85e503420124356837f107a0f4402786ab08da008a027c0490d5a068400b86a90bca0a6400588e90aee125c02c40498342179425182db0e95011e00380170d5200dc2f2838b00ce04740e580410d5a06d41bf86ab107a0f442d485770b0e01640ca8497039d010607884a3016a208a01cc017000200a42f280070d521a1c35a86a503e20cb4095827907c201c42d4401f800e0e2c33e80f1003d00be15b85e50e720fac09e85ab07960d0a014c6b50002179434d8103056e04d2012c31b048d007e0b181e50d150006014801f004a0004175832f002e1aa434d828d11ae066415e80488003007c00b867900021aa434383d311950006003801f002e19e4012858d00520b241c586a90d0e1a6c0a98147068a0f4c28b837f0d5a000401783f9090a11c43f984b2805f00dc03986490c8a181430b805700fe17d40b782b50212024c05e400180020c1415a8765103605bc46e4025803e005c01480250cf20ba419786a90d0e0f4c4658345026604a415e835302ce0674067879b0e6a058423c86ab019a013a014c01f005200341a288d7005b001c094813305de066415e81930e72011c02e8223037a00e2014c01f002e1aa41e9844f0d0e232c1a2800d00ce04a409982bd05c9007e00f8029065e005c35486b5089e178c02580af0bbe059c44f81988053007c46b81990d6a003400385e305de040c15b835b034a0f0200fc8d7000e00b41978029002e19e435486b50d0e14642f1801f0d3600dc478830b0ac620cc2e7809f08f2079c0f7804110f202ac355802f081d010615a881b035900be1af839f05ce12c4489401f802e0ba408182b706b6007c067402d8052005c33c86a5001a001c2de86b50bc6005c35485190d0e0c2c47882bf10fa20cc44385590ca604f4334867507a20dd4088817f0e120c9c0fb82d08053005c33c802911ae0cbc016402980520fe401780410d6900a646b8029065e005c33c802d857a1ad42f180e5023a0d640b380cf0b0e16a42ef83d10da900a600b867900521ad434386a51196178c01680e500bd010615e80bf00820bc2014c6a50d561ad4343802d0d36040c014405f87a204f434d40418d6a0adc0204059800e11442da822a80a7045c01e404182661ad408180588053001c15b8017057a0394059813301fe017c080805d037a013c1134009834e0bac1978159064a04ec06481791172002200bc0290102005a014c029091e0102026c02b010a04e2017c6ab0d0e04fc352402991ae005a00cc4790051005e00c8017005e03642f281b907ca02140368962805f006400b802f0bca01e2017c019002e00d4026802f01b10136091869a805f06e41f285e70d9a1a6a00bc019005e00c40d080168087001c1c687e10d5900d6106800c806300ac2318299080d00be00c869b005e)) (q (ReplayFast.packedGroup 3 0x4002800b000e0024007851304660c2420288ab0fea241c418805b06421a4c38b894909ea085a006c4030009000e0008003001208cc251845f0f9e0032007c009001e0044000800f001208cc35a8019002d00460008005000e25bc11986b5002a0a141a381670dce221c20281490e0e006c1c586a900222554356401b8006001443d83e508d2021404b80d5094611e40214019800621ec07281430235005e003838b0022049c35486ad06fe001400385bd0612101406140118006117c1c3400f81360022002c6ab0003000c03080030002235c4a040018002001400a80090522163400780450d51003e00184670225) (ReplayFast.packedGroup 0 0x260034004800f0b1a239434d80030d5a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477716 : (runProg 6 (evenMask 217) (s2477716,get4 s2477716 0) p2477716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  intro h26 h28 h58 h60 h63 h64 h90 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u127 := (R (R (R Z4033 u26 26) u63 63) u90 90)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u29 := (R (R (R Z4018 u26 26) u90 90) u93 93)
  have u62 := (R (R (R Z4032 u26 26) u90 90) u126 126)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2477716 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z948,(R (R Z2140 u58 58) u170 170),Z3359⟩,⟨(R u71 Z362 71),Z1189,(R u62 Z2335 62),Z3868⟩,⟨Z548,(R (R (R u29 Z1473 29) u61 61) u157 157),(R (R Z2642 u113 113) u123 123),Z548⟩,⟨Z777,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2832 u39 39) u63 63),Z777⟩⟩,⟨⟨(R u65 Z65 65),Z1016,(R (R Z2217 u105 105) u123 123),Z3443⟩,⟨(R Z410 u137 137),Z1212,(R (R Z2408 u39 39) u63 63),Z3995⟩,⟨Z598,(R u29 Z1556 29),Z2659,Z598⟩,⟨Z800,Z1846,Z2904,Z800⟩⟩,⟨⟨Z181,Z1080,(R u60 Z2233 60),Z3632⟩,⟨Z467,(R u57 Z1250 57),Z2482,Z4071⟩,⟨Z704,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2689,Z704⟩,⟨Z864,(R u102 (R u101 Z1934 101) 102),(R u60 (R u57 Z3003 57) 60),Z864⟩⟩,⟨⟨(R u102 Z293 102),(R u7 Z1145 7),Z2258,Z3701⟩,⟨Z512,(R (R Z1390 u89 89) u123 123),(R (R Z2567 u58 58) u178 178),Z512⟩,⟨(R u71 Z748 71),Z1726,Z2760,(R u71 Z748 71)⟩,⟨Z909,(R u102 Z2051 102),(R u127 Z3298 127),Z909⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z964 u67 67),(R Z2165 u105 105),Z3384⟩,⟨(R u71 Z368 71),Z1195,(R u62 Z2345 62),Z3948⟩,⟨(R (R Z571 u28 28) u140 140),(R u62 (R u29 Z1504 29) 62),Z2647,(R (R Z571 u28 28) u140 140)⟩,⟨Z782,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u127 Z2850 127),Z782⟩⟩,⟨⟨(R u65 Z71 65),Z1020,(R Z2221 u123 123),Z3470⟩,⟨(R (R Z436 u89 89) u105 105),Z1219,(R u127 Z2427 127),(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z621 u5 5),(R u29 Z1565 29),(R u60 Z2664 60),(R Z621 u5 5)⟩,⟨Z804,Z1859,Z2909,Z804⟩⟩,⟨⟨Z185,(R Z1097 u150 150),(R u60 Z2237 60),Z3641⟩,⟨Z479,Z1341,Z2487,Z4107⟩,⟨(R u7 Z713 7),Z1633,(R Z2698 u124 124),(R u7 Z713 7)⟩,⟨Z876,(R u102 (R u101 Z1938 101) 102),(R u62 Z3178 62),Z876⟩⟩,⟨⟨(R u71 Z320 71),(R Z1151 u151 151),Z2267,Z3752⟩,⟨Z522,Z1425,(R Z2590 u113 113),Z522⟩,⟨Z759,(R (R Z1734 u33 33) u38 38),(R u62 Z2768 62),Z759⟩,⟨Z919,Z2056,(R (R Z3316 u124 124) u126 126),Z919⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z982,Z2170,Z3390⟩,⟨Z387,Z1200,Z2368,(R (R Z3962 u26 26) u90 90)⟩,⟨Z579,(R u62 Z1515 62),Z2651,Z579⟩,⟨Z790,Z1819,Z2863,Z790⟩⟩,⟨⟨Z158,(R u29 Z1028 29),Z2225,Z3496⟩,⟨Z447,Z1223,Z2450,(R (R Z4028 u26 26) u90 90)⟩,⟨Z652,(R u127 Z1588 127),Z2674,Z652⟩,⟨(R u1 Z814 1),Z1867,(R u57 Z2921 57),(R u1 Z814 1)⟩⟩,⟨⟨(R Z190 u67 67),Z1123,Z2241,Z3661⟩,⟨Z493,(R (R Z1363 u28 28) u155 155),(R u57 Z2499 57),Z4134⟩,⟨(R u7 Z722 7),Z1647,(R u37 Z2710 37),(R u7 Z722 7)⟩,⟨(R Z885 u26 26),Z2011,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190),(R Z885 u26 26)⟩⟩,⟨⟨Z334,(R u71 Z1167 71),(R Z2275 u124 124),Z3757⟩,⟨Z531,(R (R Z1444 u90 90) u124 124),Z2594,Z531⟩,⟨Z768,(R u102 Z1750 102),Z2792,Z768⟩,⟨Z926,(R u57 Z2074 57),Z3321,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z996 u28 28) u148 148),(R Z2191 u171 171),Z3424⟩,⟨(R u1 Z396 1),Z1205,Z2383,Z3972⟩,⟨Z594,(R (R (R Z1551 u90 90) u93 93) u126 126),(R u60 Z2655 60),Z594⟩,⟨Z796,(R Z1839 u164 164),(R (R Z2881 u64 64) u184 184),Z796⟩⟩,⟨⟨(R Z163 u3 3),Z1050,(R u60 Z2229 60),Z3525⟩,⟨Z458,Z1227,(R (R Z2461 u64 64) u176 176),Z4042⟩,⟨Z699,Z1606,Z2680,Z699⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),(R u57 Z2928 57),(R u65 Z840 65)⟩⟩,⟨⟨Z284,(R u7 Z1132 7),Z2251,Z3668⟩,⟨Z499,(R Z1367 u155 155),Z2560,Z4143⟩,⟨(R u71 Z739 71),Z1656,Z2753,(R u71 Z739 71)⟩,⟨Z897,(R (R Z2033 u38 38) u39 39),(R u127 (R u125 Z3251 125) 127),Z897⟩⟩,⟨⟨(R u7 Z342 7),Z1182,Z2329,Z3823⟩,⟨(R Z541 u67 67),(R (R (R u29 Z1469 29) u61 61) u157 157),(R Z2616 u179 179),(R Z541 u67 67)⟩,⟨Z772,(R u102 Z1755 102),Z2807,Z772⟩,⟨(R Z938 u3 3),Z2117,Z3327,(R Z938 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z952,(R (R Z2141 u58 58) u170 170),Z3372⟩,⟨(R u71 Z363 71),Z1191,(R u62 Z2339 62),Z3939⟩,⟨Z551,Z1500,(R Z2643 u113 113),Z551⟩,⟨Z778,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u127 Z2837 127),Z778⟩⟩,⟨⟨(R u65 Z66 65),Z1017,(R Z2218 u105 105),Z3446⟩,⟨(R u65 Z415 65),Z1213,(R u127 Z2414 127),(R (R Z3999 u26 26) u90 90)⟩,⟨Z599,Z1558,Z2660,Z599⟩,⟨Z801,Z1848,Z2906,Z801⟩⟩,⟨⟨Z182,Z1083,Z2234,Z3633⟩,⟨Z470,(R u57 Z1251 57),Z2484,Z4075⟩,⟨Z705,(R (R Z1630 u64 64) u160 160),Z2692,Z705⟩,⟨Z865,(R u102 (R u101 Z1935 101) 102),(R u57 Z3013 57),Z865⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1146 7),Z2260,Z3703⟩,⟨(R Z514 u3 3),(R (R Z1391 u89 89) u123 123),Z2579,(R Z514 u3 3)⟩,⟨(R u71 Z751 71),Z1727,(R u62 Z2762 62),(R u71 Z751 71)⟩,⟨(R Z911 u90 90),(R u102 Z2053 102),(R u127 Z3299 127),(R Z911 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z969 u67 67),(R (R Z2166 u105 105) u122 122),Z3385⟩,⟨(R u71 Z369 71),Z1196,(R u62 Z2348 62),Z3951⟩,⟨(R (R Z572 u28 28) u140 140),(R u62 (R u29 Z1509 29) 62),Z2648,(R (R Z572 u28 28) u140 140)⟩,⟨Z785,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2855 u103 103) u117 117),Z785⟩⟩,⟨⟨Z87,Z1021,(R (R Z2222 u105 105) u123 123),Z3475⟩,⟨Z440,Z1220,Z2435,(R (R Z4025 u26 26) u90 90)⟩,⟨Z626,Z1584,(R u60 Z2665 60),Z626⟩,⟨Z805,Z1861,Z2910,Z805⟩⟩,⟨⟨Z186,Z1105,Z2238,Z3644⟩,⟨Z481,Z1355,(R u57 Z2490 57),Z4108⟩,⟨(R u7 Z714 7),Z1636,(R Z2699 u124 124),(R u7 Z714 7)⟩,⟨Z877,(R u102 (R u101 Z1939 101) 102),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z877⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1161 71),(R Z2270 u124 124),Z3753⟩,⟨Z525,Z1426,(R (R Z2591 u113 113) u122 122),Z525⟩,⟨Z761,(R (R Z1735 u33 33) u38 38),(R u62 Z2771 62),Z761⟩,⟨Z921,Z2057,Z3317,Z921⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z992 u28 28) u148 148),Z2181,Z3415⟩,⟨(R u1 Z389 1),Z1201,(R u102 Z2370 102),Z3963⟩,⟨Z581,(R u62 Z1516 62),(R u60 Z2652 60),Z581⟩,⟨Z791,Z1822,Z2869,Z791⟩⟩,⟨⟨Z159,(R u29 Z1032 29),(R u60 Z2226 60),Z3500⟩,⟨Z451,Z1224,(R (R Z2456 u64 64) u176 176),(R (R Z4029 u26 26) u90 90)⟩,⟨Z656,(R u127 Z1589 127),Z2676,Z656⟩,⟨(R u1 Z817 1),Z1868,(R u57 Z2922 57),(R u1 Z817 1)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),Z1124,(R u60 Z2242 60),Z3663⟩,⟨Z494,(R (R Z1364 u28 28) u155 155),(R u57 Z2503 57),Z4136⟩,⟨(R u7 Z723 7),Z1653,(R u37 Z2712 37),(R u7 Z723 7)⟩,⟨(R Z889 u26 26),Z2028,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z889 u26 26)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1172 71),(R u37 Z2278 37),Z3816⟩,⟨Z535,(R (R Z1446 u90 90) u124 124),Z2606,Z535⟩,⟨Z769,Z1752,(R u102 Z2795 102),Z769⟩,⟨Z930,(R u57 Z2076 57),Z3322,Z930⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z997,(R Z2193 u171 171),Z3425⟩,⟨(R u1 Z398 1),Z1206,Z2386,(R (R Z3981 u26 26) u90 90)⟩,⟨Z595,Z1553,(R u60 Z2656 60),Z595⟩,⟨Z797,(R Z1842 u164 164),(R (R Z2884 u64 64) u184 184),Z797⟩⟩,⟨⟨(R Z164 u3 3),(R (R (R Z1073 u69 69) u93 93) u117 117),Z2230,Z3545⟩,⟨(R Z461 u26 26),Z1228,Z2468,Z4045⟩,⟨Z700,Z1608,Z2683,Z700⟩,⟨(R u65 Z843 65),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),(R u65 Z843 65)⟩⟩,⟨⟨Z285,(R u7 Z1135 7),Z2253,Z3670⟩,⟨Z500,Z1384,(R (R Z2562 u58 58) u178 178),Z4148⟩,⟨(R u71 Z740 71),Z1657,Z2754,(R u71 Z740 71)⟩,⟨Z902,(R (R Z2034 u38 38) u39 39),(R u127 (R u125 Z3252 125) 127),Z902⟩⟩,⟨⟨(R u7 Z343 7),Z1183,Z2330,Z3824⟩,⟨(R Z544 u67 67),(R (R (R u29 Z1470 29) u61 61) u157 157),(R Z2618 u179 179),(R Z544 u67 67)⟩,⟨Z774,Z1758,Z2810,Z774⟩,⟨(R Z943 u3 3),Z2122,Z3328,(R Z943 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z958,(R (R Z2143 u58 58) u170 170),Z3380⟩,⟨(R u71 Z366 71),Z1193,(R u62 Z2341 62),Z3940⟩,⟨(R (R Z569 u28 28) u140 140),(R u29 Z1502 29),(R (R Z2644 u113 113) u123 123),(R (R Z569 u28 28) u140 140)⟩,⟨Z779,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2839,Z779⟩⟩,⟨⟨(R u65 Z69 65),Z1018,(R (R Z2219 u105 105) u123 123),Z3449⟩,⟨(R u65 Z418 65),Z1215,Z2415,(R (R Z4017 u26 26) u90 90)⟩,⟨(R u29 Z605 29),Z1559,(R u60 Z2661 60),(R u29 Z605 29)⟩,⟨Z802,Z1852,Z2907,Z802⟩⟩,⟨⟨Z183,Z1087,(R u60 Z2235 60),Z3635⟩,⟨Z473,(R u57 (R u29 Z1253 29) 57),Z2485,Z4105⟩,⟨(R u7 Z707 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2694 u124 124),(R u7 Z707 7)⟩,⟨Z868,(R u102 (R u101 Z1936 101) 102),(R u57 Z3014 57),Z868⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1148 7),Z2262,Z3746⟩,⟨(R Z515 u3 3),(R Z1392 u123 123),(R (R Z2588 u113 113) u122 122),(R Z515 u3 3)⟩,⟨Z754,Z1728,(R u62 Z2764 62),Z754⟩,⟨(R Z914 u90 90),Z2054,(R u127 Z3300 127),(R Z914 u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z970,(R (R Z2167 u105 105) u122 122),Z3386⟩,⟨(R u71 Z370 71),Z1197,(R Z2351 u38 38),Z3952⟩,⟨Z573,(R u62 (R u29 Z1510 29) 62),(R u60 Z2649 60),Z573⟩,⟨Z787,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2859,Z787⟩⟩,⟨⟨Z155,Z1022,Z2223,Z3488⟩,⟨Z441,Z1221,Z2439,(R (R Z4026 u26 26) u90 90)⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z1585,Z2666,(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z806,Z1865,Z2911,Z806⟩⟩,⟨⟨Z187,Z1114,(R u60 Z2239 60),Z3645⟩,⟨Z484,Z1358,(R u57 Z2493 57),Z4109⟩,⟨(R u7 Z716 7),Z1641,(R u37 Z2703 37),(R u7 Z716 7)⟩,⟨Z880,(R u102 (R u101 Z1940 101) 102),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),Z880⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1163 71),(R Z2273 u124 124),Z3754⟩,⟨Z526,Z1428,(R (R Z2592 u113 113) u122 122),Z526⟩,⟨Z764,(R (R Z1737 u33 33) u38 38),(R Z2776 u38 38),Z764⟩,⟨Z922,(R u57 Z2067 57),Z3318,Z922⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z994 u28 28) u148 148),Z2185,Z3417⟩,⟨(R u1 Z392 1),Z1202,(R u102 Z2373 102),Z3968⟩,⟨Z588,(R u62 Z1520 62),Z2653,Z588⟩,⟨Z794,Z1825,Z2875,Z794⟩⟩,⟨⟨Z160,(R u29 Z1034 29),Z2227,Z3501⟩,⟨Z453,Z1225,(R (R Z2458 u64 64) u176 176),(R (R Z4030 u26 26) u90 90)⟩,⟨Z668,(R u127 Z1597 127),Z2677,Z668⟩,⟨(R u1 Z819 1),Z1869,(R u57 Z2926 57),(R u1 Z819 1)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),Z1126,(R u60 Z2243 60),Z3665⟩,⟨Z496,(R (R Z1365 u28 28) u155 155),Z2541,Z4140⟩,⟨(R u7 Z725 7),Z1654,(R u37 Z2716 37),(R u7 Z725 7)⟩,⟨Z891,Z2029,(R u127 Z3245 127),Z891⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1174 71),(R u37 Z2281 37),Z3820⟩,⟨Z538,(R u29 Z1449 29),Z2613,Z538⟩,⟨Z770,Z1753,(R u102 Z2798 102),Z770⟩,⟨Z932,(R u57 Z2080 57),Z3323,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1005,(R Z2194 u171 171),Z3427⟩,⟨(R u1 Z401 1),Z1209,Z2389,Z3987⟩,⟨Z596,(R u29 Z1554 29),Z2657,Z596⟩,⟨Z798,(R Z1843 u164 164),(R (R Z2885 u64 64) u184 184),Z798⟩⟩,⟨⟨Z178,(R (R (R Z1075 u69 69) u93 93) u117 117),(R u60 Z2231 60),Z3550⟩,⟨(R Z465 u26 26),Z1229,Z2470,Z4046⟩,⟨Z701,Z1614,Z2685,Z701⟩,⟨(R u65 Z849 65),(R u102 (R u101 Z1932 101) 102),(R u60 (R u57 Z3001 57) 60),(R u65 Z849 65)⟩⟩,⟨⟨Z287,(R u7 Z1137 7),Z2254,Z3689⟩,⟨Z503,(R Z1388 u89 89),(R (R Z2563 u58 58) u178 178),Z4154⟩,⟨(R u71 Z742 71),Z1658,(R u62 Z2755 62),(R u71 Z742 71)⟩,⟨Z903,(R (R Z2035 u38 38) u39 39),(R u127 Z3257 127),Z903⟩⟩,⟨⟨(R u7 Z344 7),Z1184,(R u62 Z2332 62),Z3854⟩,⟨Z546,(R (R (R u29 Z1471 29) u61 61) u157 157),(R Z2619 u179 179),Z546⟩,⟨Z775,Z1765,Z2813,Z775⟩,⟨Z945,Z2126,Z3351,Z945⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z961,(R (R Z2164 u105 105) u122 122),Z3382⟩,⟨(R u71 Z367 71),Z1194,Z2342,(R (R Z3942 u26 26) u90 90)⟩,⟨(R (R Z570 u28 28) u140 140),(R u29 Z1503 29),(R (R Z2646 u113 113) u123 123),(R (R Z570 u28 28) u140 140)⟩,⟨Z780,Z1799,(R u127 Z2841 127),Z780⟩⟩,⟨⟨(R u65 Z70 65),Z1019,(R (R Z2220 u105 105) u123 123),Z3469⟩,⟨(R u65 Z424 65),Z1217,(R u127 Z2418 127),(R (R Z4019 u26 26) u90 90)⟩,⟨(R u29 Z609 29),(R u29 Z1564 29),(R u60 Z2662 60),(R u29 Z609 29)⟩,⟨Z803,Z1857,Z2908,Z803⟩⟩,⟨⟨Z184,Z1089,Z2236,Z3637⟩,⟨Z477,(R u57 (R u29 Z1254 29) 57),Z2486,Z4106⟩,⟨(R u7 Z710 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2697 u124 124),(R u7 Z710 7)⟩,⟨Z871,(R u102 (R u101 Z1937 101) 102),(R u57 Z3015 57),Z871⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1149 7),Z2264,Z3750⟩,⟨(R Z519 u3 3),(R (R Z1393 u89 89) u123 123),(R (R Z2589 u113 113) u122 122),(R Z519 u3 3)⟩,⟨Z758,Z1732,Z2766,Z758⟩,⟨Z917,Z2055,Z3310,Z917⟩⟩⟩,⟨⟨⟨Z35,Z973,(R (R Z2168 u105 105) u122 122),Z3388⟩,⟨Z386,Z1199,(R u102 Z2366 102),Z3953⟩,⟨Z576,Z1514,Z2650,Z576⟩,⟨Z788,Z1818,Z2862,Z788⟩⟩,⟨⟨Z157,Z1023,Z2224,Z3491⟩,⟨Z444,Z1222,Z2444,(R (R Z4027 u26 26) u90 90)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u127 Z1586 127),(R u60 Z2667 60),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z811,Z1866,(R u57 Z2920 57),Z811⟩⟩,⟨⟨(R Z189 u67 67),Z1122,(R u60 Z2240 60),Z3651⟩,⟨(R Z490 u90 90),(R (R Z1362 u28 28) u155 155),(R u57 Z2497 57),Z4132⟩,⟨(R u7 Z719 7),Z1644,(R u37 Z2706 37),(R u7 Z719 7)⟩,⟨Z883,(R u102 Z1957 102),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z883⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1165 71),(R Z2274 u124 124),Z3756⟩,⟨Z529,Z1437,(R Z2593 u122 122),Z529⟩,⟨Z765,(R u102 Z1749 102),(R u102 Z2791 102),Z765⟩,⟨Z924,(R u57 Z2070 57),Z3319,Z924⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z995 u28 28) u148 148),Z2188,Z3420⟩,⟨(R u1 Z395 1),Z1203,Z2382,Z3971⟩,⟨Z593,Z1540,Z2654,Z593⟩,⟨Z795,Z1831,(R (R Z2880 u64 64) u184 184),Z795⟩⟩,⟨⟨Z161,(R Z1046 u5 5),Z2228,Z3505⟩,⟨Z455,Z1226,(R (R Z2460 u64 64) u176 176),Z4038⟩,⟨(R Z676 u142 142),(R u127 Z1598 127),Z2679,(R Z676 u142 142)⟩,⟨(R u1 Z821 1),Z1870,(R u57 Z2927 57),(R u1 Z821 1)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z1128,Z2250,Z3666⟩,⟨Z497,(R (R Z1366 u28 28) u155 155),Z2548,Z4142⟩,⟨(R u71 Z736 71),Z1655,(R (R Z2722 u61 61) u181 181),(R u71 Z736 71)⟩,⟨Z894,Z2031,(R u127 Z3246 127),Z894⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1175 71),(R u37 Z2285 37),Z3821⟩,⟨(R Z540 u67 67),(R (R u29 Z1468 29) u157 157),(R Z2615 u179 179),(R Z540 u67 67)⟩,⟨Z771,Z1754,Z2806,Z771⟩,⟨Z935,(R Z2086 u33 33),Z3324,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1011,(R Z2195 u171 171),Z3430⟩,⟨(R u1 Z402 1),Z1210,(R (R Z2406 u39 39) u63 63),Z3994⟩,⟨Z597,(R u29 Z1555 29),(R u60 Z2658 60),Z597⟩,⟨Z799,(R Z1844 u164 164),Z2889,Z799⟩⟩,⟨⟨Z179,Z1076,Z2232,Z3613⟩,⟨(R Z466 u26 26),(R u57 (R u29 Z1248 29) 57),Z2472,Z4070⟩,⟨Z702,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2686,Z702⟩,⟨(R (R Z859 u89 89) u113 113),(R u102 (R u101 Z1933 101) 102),(R u60 (R u57 Z3002 57) 60),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z290,(R u7 Z1139 7),Z2256,Z3696⟩,⟨Z509,(R (R Z1389 u89 89) u123 123),(R (R Z2565 u58 58) u178 178),Z509⟩,⟨(R u71 Z746 71),Z1712,(R u62 Z2758 62),(R u71 Z746 71)⟩,⟨Z906,(R u102 Z2049 102),(R u127 (R Z3262 u123 123) 127),Z906⟩⟩,⟨⟨(R Z360 u136 136),Z1187,Z2333,Z3866⟩,⟨Z547,(R (R (R u29 Z1472 29) u61 61) u157 157),(R (R Z2641 u113 113) u123 123),Z547⟩,⟨Z776,Z1773,(R (R Z2830 u39 39) u63 63),Z776⟩,⟨Z947,(R (R Z2138 u58 58) u170 170),Z3353,Z947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477716 ok2477716)
