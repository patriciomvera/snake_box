import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125356808634426) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 15906480269) (lf 3187075)) (node (node (lf 1433745) (lf 16912466044) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 14564270233) (lf 3547567)) (node (lf 2080563219) (lf 12953526425) (lf 1013431976714764496) (lf 3416479)) (node (lf 14966579351) (lf 46734143692805) (lf 16980484325) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 13423370312) (lf 4630683653) (lf 4630683653)) (lf 6912548903) (lf 15101206733) (lf 3211535)) (node (lf 11879587985) (lf 35737416572945) (lf 68725987057693) (lf 3424597)) (node (lf 119307817394325) (lf 8389091381) (lf 13134568226422339960868) (lf 11274616839)) (node (lf 88521357631641) (lf 8412670172895966150788) (lf 16040960209) (lf 98967321215016))) (node (node (node (lf 1122439) (lf 116561655005256) (lf 1122439) (lf 1122439)) (lf 101716168335497) (lf 12544182333624451366932) (lf 3457315)) (node (lf 46730922074117) (lf 11879653521) (lf 121510330736797) (lf 3490145)) (node (lf 981871590655615122) (lf 4362592315) (lf 57731273498697) (lf 1105999)) (node (lf 1335331) (lf 128107132035209) (lf 1908921) (lf 11543273516))) (node (node (node (lf 110512261177481) (lf 1032271) (lf 110512261177481) (lf 110512261177481)) (lf 1053937981860438178) (lf 6510288981) (lf 3522869)) (node (lf 117108257235077) (lf 12148048020) (lf 105785658228184424664121374) (lf 3211631)) (node (lf 2214846487) (lf 869299194036617376) (lf 16040960235) (lf 94568200896536)) (node (lf 29139809902597) (lf 1794243) (lf 16980476124) (lf 12080242740)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 647239) (lf 3260675)) (node (lf 1433759) (lf 12819243183) (lf 6376087635) (lf 3457353)) (node (lf 86871553228934) (lf 8254906427) (lf 1013430876934635680) (lf 3539325)) (node (lf 53328528793625) (lf 97926090784102505085681668) (lf 16980484269) (lf 10469531676))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (lf 96218610196643) (lf 14027399313) (lf 3326223)) (node (lf 1204243) (lf 106114751783085) (lf 139103322218715) (lf 3359063)) (node (lf 119307817394313) (lf 4362510381) (lf 129757943210180) (lf 12080021511)) (node (lf 123708011454623) (lf 1646665) (lf 130857723297968) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 119311307415701) (lf 3375401)) (node (lf 83417800140907063963435012) (lf 3959857203) (lf 9298167940976811344028) (lf 3391845)) (node (lf 88521223397525) (lf 8523341883) (lf 1908965) (lf 15033171975)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 8523849851) (lf 13892943916))) (node (node (node (lf 7379454313395251101828) (lf 14227914836) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 95119232770189) (lf 6510288921) (lf 3473719)) (node (lf 117110136348821) (lf 170428463464470) (lf 1843297) (lf 3482023)) (node (lf 6375596059) (lf 869299194036617376) (lf 68726792478821) (lf 10201096216)) (node (lf 55528894275589) (lf 5436448837) (lf 69827243663423) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 13893107776) (lf 1597587) (lf 1597587)) (lf 8412526040113757855906) (lf 1695943) (lf 3350935)) (node (lf 2214731785) (lf 12819226791) (lf 1810525) (lf 3244363)) (node (lf 10330573015638421454868) (lf 104466155389082) (lf 7181492323) (lf 3441023)) (node (lf 53328528777233) (lf 125908377215173) (lf 139104127393965) (lf 13892812828))) (node (node (node (lf 13221666949) (lf 15302418532) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 6107603027) (lf 3408153)) (node (lf 1220629) (lf 12953460911) (lf 139103053766813) (lf 3490135)) (node (lf 7969822190145161576596) (lf 8389140525) (lf 61029942616135) (lf 12885426183)) (node (lf 106113677893777) (lf 44535120453641) (lf 1007715) (lf 123156577386536))) (node (node (node (lf 22541666230281) (lf 15033172047) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 118761551593620) (lf 3522857)) (node (lf 117108257235091) (lf 417811) (lf 1826911) (lf 3539301)) (node (lf 121506572230805) (lf 106115691405487) (lf 15638241449) (lf 835591)) (node (lf 24741763391523) (lf 876623) (lf 2072701) (lf 11543560236))) (node (node (node (lf 112711552966797) (lf 15033221216) (lf 112711552966797) (lf 112711552966797)) (lf 792728653582860428) (lf 48933972287513) (lf 3277119)) (node (lf 7822230220957885309074) (lf 106115288703145) (lf 106390194929471084095537232) (lf 3506547)) (node (lf 86441664369572614550798358) (lf 680003) (lf 59930162339885) (lf 13892780056)) (node (lf 95119098552483) (lf 7315628109) (lf 14093889002893577273406) (lf 105565599039546)))) (node (node (node (node (lf 1409359877) (lf 12885737536) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855876) (lf 53331750395977) (lf 3547567)) (node (lf 10805715085) (lf 26941189365801) (lf 53332555767885) (lf 3178833)) (node (lf 119307817394327) (lf 4362559517) (lf 13134568226422340206660) (lf 10200743943)) (node (lf 53330676293657) (lf 8412670172896167502018) (lf 69826438324271) (lf 10469818396))) (node (node (node (lf 73735) (lf 1032259) (lf 73735) (lf 73735)) (lf 89464347790445215167578120) (lf 1744981) (lf 3522841)) (node (lf 15944596496389) (lf 12953460909) (lf 139103322218701) (lf 3318163)) (node (lf 102815008792731) (lf 8389042205) (lf 13208364209916567371814) (lf 1597575)) (node (lf 123708011454617) (lf 99135754527527676485877768) (lf 811059) (lf 11275321384))) (node (node (node (lf 79791760605864921497911300) (lf 835663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102815948431523) (lf 1540282755513466902) (lf 3391797)) (node (lf 86321931657349) (lf 101716973625493) (lf 6510338079) (lf 3457383)) (node (lf 990879889489084556) (lf 1581121) (lf 15638012073) (lf 1032199)) (node (lf 55528894275619) (lf 1794253) (lf 16980476124) (lf 105565196386356))) (node (node (node (lf 647215) (lf 138553766936676) (lf 647215) (lf 647215)) (lf 1062946280693858444) (lf 14564368585) (lf 3440961)) (node (lf 1237015) (lf 12416622761) (lf 123710025212065) (lf 3187075)) (node (lf 14966595743) (lf 1613893) (lf 15906726061) (lf 10201382936)) (node (lf 125905692565667) (lf 14832738501) (lf 70927023841345) (lf 12482895930))))) (node (node (node (node (node (lf 1106053) (lf 12483084346) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 8707854109071898083468) (lf 3195139)) (node (lf 1695889) (lf 7449600047) (lf 1008925627771322520) (lf 3178821)) (node (lf 188435) (lf 12416524441) (lf 1013431976714764448) (lf 3441021)) (node (lf 14966841503) (lf 55530236715013) (lf 15906676941) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 1695811) (lf 4630814725) (lf 4630814725)) (lf 6912532515) (lf 14027432081) (lf 3244303)) (node (lf 14027071633) (lf 11215841098488869093392) (lf 68725718556701) (lf 3473749)) (node (lf 101715094446217) (lf 3959791645) (lf 130307766132933) (lf 11275395112)) (node (lf 106113677910173) (lf 1630279) (lf 15906709681) (lf 102265856147496))) (node (node (node (lf 1237127) (lf 123158724870216) (lf 1237127) (lf 1237127)) (lf 101716168319113) (lf 12544200349672429617172) (lf 3178789)) (node (lf 46732801155093) (lf 12953460881) (lf 139103053717661) (lf 3514795)) (node (lf 1286173) (lf 4362592303) (lf 57731273498665) (lf 1695879)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 1777849) (lf 13087637548))) (node (node (node (lf 110512261243017) (lf 1695870) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 5973385289) (lf 3359031)) (node (lf 117110136316053) (lf 101167217803412) (lf 123710025195679) (lf 3244399)) (node (lf 4228128799) (lf 106115624272048) (lf 15906726059) (lf 98966247473176)) (node (lf 55528894308389) (lf 1925315) (lf 70927023825007) (lf 13893009460)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 778319) (lf 3285391)) (node (lf 1695903) (lf 16040468655) (lf 14967087323) (lf 3490121)) (node (lf 1253401) (lf 105015911211163) (lf 6913040483) (lf 3359103)) (node (lf 53330676293663) (lf 97926681079912863791333380) (lf 15906480301) (lf 13087506460))) (node (node (node (lf 10000375941) (lf 15033172035) (lf 10000375941) (lf 10000375941)) (lf 95668720124038) (lf 15101206673) (lf 3178773)) (node (lf 1543675923) (lf 11879702701) (lf 123709890977949) (lf 3408215)) (node (lf 119309428072601) (lf 4362510365) (lf 129757943210148) (lf 12080701492)) (node (lf 88521223381137) (lf 44535120453701) (lf 130857723101360) (lf 11274936360))) (node (node (node (lf 22541666164741) (lf 13422805064) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 121510330671253) (lf 3408169)) (node (lf 83418980732527781374738436) (lf 3557187603) (lf 9298167940976811278492) (lf 3424613)) (node (lf 88521223397517) (lf 8523341871) (lf 15638241481) (lf 15033491552)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 8523833451) (lf 116559775957036))) (node (node (node (lf 95118293082253) (lf 138552693194836) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 5973286937) (lf 3506487)) (node (lf 117110136283269) (lf 170427658059798) (lf 53332690051153) (lf 3359091)) (node (lf 4228112407) (lf 106115221553312) (lf 59930565189677) (lf 13087473688)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 69826438225983) (lf 12080431156)))) (node (node (node (node (lf 1597603) (lf 116561118134336) (lf 1597603) (lf 1597603)) (lf 8412490009117514285188) (lf 1827023) (lf 3449251)) (node (lf 3288473609) (lf 16040452263) (lf 53332555817045) (lf 3260747)) (node (lf 10330573011789929414664) (lf 12550750362) (lf 6913024035) (lf 3473791)) (node (lf 53330676293661) (lf 117111478853765) (lf 9298226494919463764140) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 1597542) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 5704933395) (lf 3424537)) (node (lf 29138736029715) (lf 106114751766697) (lf 123709890928845) (lf 3539287)) (node (lf 7969822186296669536392) (lf 8389140509) (lf 61029942616103) (lf 12886007872)) (node (lf 123705863938193) (lf 44535120437257) (lf 1007699) (lf 125355600674856))) (node (node (node (lf 40133852274697) (lf 15034081376) (lf 40133852274697) (lf 40133852274697)) (lf 32438613270563) (lf 120960574849172) (lf 3195179)) (node (lf 99516339626131) (lf 1482805) (lf 6510338139) (lf 3359079)) (node (lf 121506840682645) (lf 106115691405471) (lf 128108474212521) (lf 1106022)) (node (lf 29139809902627) (lf 12175328519692063703106) (lf 8389615709) (lf 138550008840236))) (node (node (node (lf 918820095555379332) (lf 138553498501216) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062946280693907620) (lf 53332287234073) (lf 3350935)) (node (lf 7822230218758660702340) (lf 106115288703129) (lf 106390194929471084095537184) (lf 3539315)) (node (lf 10805829787) (lf 811075) (lf 13429720636300764741676) (lf 116558433779736)) (node (lf 99517145063587) (lf 14027432133) (lf 14093889002892771967038) (lf 12482797626)))) (node (node (node (node (lf 2483101701) (lf 138551351017536) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 53331750363153) (lf 3383707)) (node (lf 10805715081) (lf 35737416622121) (lf 68725987057749) (lf 3211601)) (node (lf 101715094462601) (lf 8389140539) (lf 13134568226422340206628) (lf 10201653272)) (node (lf 53330676293649) (lf 7822338331541218279556) (lf 69826438291503) (lf 138548935098396))) (node (node (node (lf 188423) (lf 1597566) (lf 188423) (lf 188423)) (lf 10920940888539839889416) (lf 46734814781461) (lf 3522847)) (node (lf 29139004497941) (lf 11879686289) (lf 123709890863261) (lf 3375457)) (node (lf 102814874558611) (lf 8388976669) (lf 13208337187768711561254) (lf 13422362631)) (node (lf 123708011454609) (lf 114912455598217) (lf 679987) (lf 98967589650476))) (node (node (node (lf 92919001325701) (lf 1695846) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 1540279456575832086) (lf 3424565)) (node (lf 99516339658901) (lf 12349513892) (lf 69825498701855) (lf 3506535)) (node (lf 990878240020267148) (lf 4362592305) (lf 15638012073) (lf 1106046)) (node (lf 29140078370853) (lf 1925325) (lf 2072812) (lf 12080144436))) (node (node (node (lf 9961593105864873607174) (lf 15301853284) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 14564368537) (lf 3473729)) (node (lf 1677910035) (lf 12416622745) (lf 123709890961569) (lf 3219847)) (node (lf 12819095707) (lf 46734412161093) (lf 139104127639781) (lf 138548666662936)) (node (lf 125906229436579) (lf 15906480325) (lf 70927023611969) (lf 13893058618))))) (node (node (node (node (node (lf 1204357) (lf 138550948364346) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 1695823) (lf 3227907)) (node (lf 1302663) (lf 11879702699) (lf 1794139) (lf 3375433)) (node (lf 253975) (lf 864792845361676440) (lf 1013431976714698912) (lf 3473789)) (node (lf 1318945) (lf 55531042086981) (lf 15906676909) (lf 102265050841116))) (node (node (node (lf 10000343173) (lf 1695939) (lf 10000343173) (lf 10000343173)) (lf 6912598055) (lf 15101206729) (lf 3260687)) (node (lf 14027202705) (lf 11215908654132681342992) (lf 105181121531399715726917660) (lf 3490133)) (node (lf 119307280490633) (lf 8389091373) (lf 128108474179749) (lf 11543085063)) (node (lf 123705863954589) (lf 6912811079) (lf 15638077617) (lf 105564391079976))) (node (node (node (lf 1368199) (lf 125357748158536) (lf 1368199) (lf 1368199)) (lf 101716705222793) (lf 121510599237829) (lf 3309861)) (node (lf 46732801187861) (lf 7084346957107568115856) (lf 139103053652125) (lf 3539297)) (node (lf 2214830101) (lf 4362592287) (lf 57731273269289) (lf 14227767303)) (node (lf 6644097059) (lf 7969930299079227113608) (lf 15638143161) (lf 109962706092076))) (node (node (node (lf 6198790635083801870468) (lf 123159530176596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390292645) (lf 5973385241) (lf 3408183)) (node (lf 99516339626117) (lf 4228276247) (lf 123160269275294) (lf 3285391)) (node (lf 6375612447) (lf 106115624272032) (lf 130857723322538) (lf 102264782405656)) (node (lf 55528088969221) (lf 1925339) (lf 70927023726655) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 109964048269376) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 909391) (lf 3293443)) (node (lf 1695919) (lf 12819226795) (lf 14832853147) (lf 3162443)) (node (lf 18143619768341) (lf 12752216234) (lf 7181475939) (lf 3383707)) (node (lf 35736342732825) (lf 117111747322053) (lf 139104127590605) (lf 109961632350236))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 8265082710607389065360) (lf 3277077)) (node (lf 10403094675) (lf 106114751783081) (lf 139103053766869) (lf 3424599)) (node (lf 6789122479188201341064) (lf 8389140533) (lf 127558718357668) (lf 12482723847)) (node (lf 106113677893785) (lf 40136939708425) (lf 130857454665904) (lf 13892911144))) (node (node (node (lf 40133852209157) (lf 14227767375) (lf 40133852209157) (lf 40133852209157)) (lf 8560118005452542083208) (lf 120960776315076) (lf 3424553)) (node (lf 86321931657363) (lf 483379) (lf 9298154428528259072156) (lf 3457381)) (node (lf 121506840682651) (lf 8523341855) (lf 15638241449) (lf 15301640199)) (node (lf 93469629776035) (lf 647245) (lf 8523833435) (lf 123156845821996))) (node (node (node (lf 95118293049477) (lf 14228111444) (lf 95118293049477) (lf 95118293049477)) (lf 130304007577765) (lf 53332287332425) (lf 3522871)) (node (lf 6641530511650192507012) (lf 170428463366166) (lf 53332690051105) (lf 3391859)) (node (lf 6375596055) (lf 1597507) (lf 68726792429645) (lf 109961363914776)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 14093889002893577404510) (lf 138550545711156)))) (node (node (node (node (lf 873787397950718084) (lf 123158187999296) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 1958095) (lf 3482023)) (node (lf 5435957257) (lf 16040583343) (lf 68725987057755) (lf 3293515)) (node (lf 10330573015638421454856) (lf 4362559541) (lf 1876069) (lf 3506559)) (node (lf 35736342700049) (lf 125907571875973) (lf 1957999) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 16912449603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920688686960707141640) (lf 745555) (lf 3473689)) (node (lf 46730922074131) (lf 11879686313) (lf 139103322218709) (lf 3277149)) (node (lf 7969822190145161576584) (lf 3557138461) (lf 61029808365639) (lf 1597447)) (node (lf 123708011454621) (lf 99135754527527676485877828) (lf 1007667) (lf 11275124776))) (node (node (node (lf 40134926016521) (lf 15301640271) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609451) (lf 5570617367) (lf 3309873)) (node (lf 117108525670547) (lf 3557187621) (lf 69825498701915) (lf 3408231)) (node (lf 720662262378037388) (lf 105565935485086) (lf 1908937) (lf 16912449543)) (node (lf 55528088969251) (lf 1695949) (lf 8389501021) (lf 11543756844))) (node (node (node (lf 647185) (lf 15033417824) (lf 647185) (lf 647185)) (lf 1062946280693907596) (lf 15101272277) (lf 3375425)) (node (lf 7822230220957683957892) (lf 12953526453) (lf 106390194929471083827036192) (lf 3252619)) (node (lf 10805829783) (lf 1614019) (lf 15906726117) (lf 123155503644696)) (node (lf 125905424130211) (lf 14832771277) (lf 14093884496544365527102) (lf 13087752250)))) (node (node (node (node (lf 4630585349) (lf 12885934144) (lf 4630585349) (lf 4630585349)) (lf 2751782947) (lf 12396576851988690042896) (lf 3178761)) (node (lf 11879456905) (lf 35737416605737) (lf 53332555767837) (lf 3375445)) (node (lf 88520954912905) (lf 3959857197) (lf 13134550210374361710628) (lf 10469212167)) (node (lf 87045020344130017658339344) (lf 8412634141899923931268) (lf 13503516619794991923246) (lf 10470015004))) (node (node (node (lf 319495) (lf 13422420040) (lf 319495) (lf 319495)) (lf 10920940892388331929608) (lf 12544200349672429731908) (lf 3178785)) (node (lf 46731190542357) (lf 106114751733905) (lf 139103322218653) (lf 3408225)) (node (lf 120409073885339) (lf 11658900732827557789724) (lf 13208364209916567142438) (lf 13422878792)) (node (lf 8264866511433774596240) (lf 128106595131529) (lf 1666398938913718322) (lf 102266124582956))) (node (node (node (lf 110512261111941) (lf 16912449615) (lf 110512261111941) (lf 110512261111941)) (lf 129205167055019) (lf 1540282755513368598) (lf 3473717)) (node (lf 117108525703317) (lf 12349513876) (lf 8523604059) (lf 3539303)) (node (lf 990879889489035404) (lf 4362592289) (lf 1925227) (lf 85772107743256)) (node (lf 24741763391493) (lf 1794255) (lf 2072796) (lf 13087703092))) (node (node (node (lf 1187975) (lf 16912449638) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 15101272265) (lf 3506497)) (node (lf 2080579607) (lf 106115288604825) (lf 123709890896033) (lf 3375485)) (node (lf 14966579355) (lf 55530505183301) (lf 130307900350637) (lf 10201579544)) (node (lf 99517413531813) (lf 15906611405) (lf 70926889394241) (lf 116560715481146))))) (node (node (node (node (node (lf 1335429) (lf 12483280954) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 663631) (lf 3252619)) (node (lf 1433735) (lf 11879702695) (lf 6376104027) (lf 3408201)) (node (lf 86871620378758) (lf 1531963) (lf 1013431976446263456) (lf 3506557)) (node (lf 35736342749209) (lf 55531042021381) (lf 16980484301) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 88859811084653856798556166) (lf 123709085524113) (lf 3293455)) (node (lf 7674638256168252833928) (lf 97318524526761) (lf 123709890978005) (lf 3539285)) (node (lf 101715631349897) (lf 8389091357) (lf 130307497435301) (lf 11543830572)) (node (lf 106113677910169) (lf 113263053914246) (lf 130857723298000) (lf 13087604776))) (node (node (node (lf 1630343) (lf 13422608456) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 121510599237781) (lf 3309863)) (node (lf 46732801122309) (lf 434227) (lf 9298167940976811344076) (lf 3375461)) (node (lf 6241361941) (lf 8523358271) (lf 57731139051561) (lf 14228185172)) (node (lf 87650737709102135901454371) (lf 8560262138234951729288) (lf 15571026104) (lf 11543371820))) (node (node (node (lf 7379382255801213173892) (lf 125358553464916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130304007577771) (lf 6510288969) (lf 3424567)) (node (lf 117108525670533) (lf 170428463464486) (lf 122610177917086) (lf 3309935)) (node (lf 2080595991) (lf 106115624206496) (lf 1941613) (lf 105563317338136)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 69827243663455) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 12885549120) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 1712335) (lf 3326211)) (node (lf 927837191354318982) (lf 16040452267) (lf 122060556427418) (lf 3195211)) (node (lf 13745439023113) (lf 12752216218) (lf 6778806307) (lf 3408255)) (node (lf 53328528777241) (lf 125907840344261) (lf 139104127590573) (lf 10469629980))) (node (node (node (lf 11074183301) (lf 15301640259) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 696403) (lf 3375385)) (node (lf 84672462880915) (lf 11879702697) (lf 121510733455517) (lf 3473751)) (node (lf 7969714099905612644488) (lf 4362444829) (lf 1062977070777794724) (lf 12483354682)) (node (lf 123705863938201) (lf 57729796874311) (lf 129757943038128) (lf 116559507521576))) (node (node (node (lf 40134925950981) (lf 14228774996) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 120960776315028) (lf 3457321)) (node (lf 99516071190675) (lf 417827) (lf 9298167940976408625308) (lf 3506533)) (node (lf 86322065875085) (lf 96114251527134608856825886) (lf 15638241481) (lf 15301927012)) (node (lf 1351717) (lf 745551) (lf 8523833403) (lf 125355869110316))) (node (node (node (lf 112710479093893) (lf 125359358771296) (lf 112710479093893) (lf 112710479093893)) (lf 130303739076749) (lf 53332287332377) (lf 3277117)) (node (lf 7822122132367603810436) (lf 1396149972701069334) (lf 53332689952801) (lf 3424627)) (node (lf 6375858207) (lf 565315) (lf 68726792429613) (lf 10201194520)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 14093889002893577404478) (lf 12080627764)))) (node (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 1712209) (lf 3514795)) (node (lf 5436088337) (lf 1450033) (lf 68725718605909) (lf 3342667)) (node (lf 10330573015638421438472) (lf 4362559533) (lf 59930162274341) (lf 3539327)) (node (lf 53328528744465) (lf 125908377182341) (lf 69826438324327) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 10920940892388331929636) (lf 679955) (lf 3490073)) (node (lf 46732801122323) (lf 106114751766673) (lf 123709890928797) (lf 3211615)) (node (lf 7969822190145161560200) (lf 8389042221) (lf 13208364209916567371846) (lf 1105987)) (node (lf 106113677861009) (lf 99135754527523827993837576) (lf 811091) (lf 138549740404776))) (node (node (node (lf 40134926082057) (lf 15302516836) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 1540282755513466950) (lf 3375413)) (node (lf 117110136283283) (lf 1387137825643986964) (lf 8523620447) (lf 3424615)) (node (lf 990879889489084564) (lf 105015844126878) (lf 1908905) (lf 16912539772)) (node (lf 55528357404707) (lf 1679555) (lf 14020102025499227553884) (lf 102266661453876))) (node (node (node (lf 647199) (lf 15301656676) (lf 647199) (lf 647199)) (lf 1062944631225090188) (lf 123709622493337) (lf 3408193)) (node (lf 7822230220957885309060) (lf 101716973658265) (lf 106390194929469984315408416) (lf 3449251)) (node (lf 12819112095) (lf 1630403) (lf 16980484331) (lf 125354526933016)) (node (lf 99517413499043) (lf 15906513101) (lf 70927023841377) (lf 109963645616186)))) (node (node (node (node (lf 2483200005) (lf 13422362691) (lf 2483200005) (lf 2483200005)) (lf 3154452519) (lf 14027432137) (lf 3162383)) (node (lf 14026940553) (lf 26941055115281) (lf 68725987057741) (lf 3391829)) (node (lf 101715631349909) (lf 3959857181) (lf 13134568224772871192612) (lf 10470088732)) (node (lf 87046201075363972919820304) (lf 8412670170696942895236) (lf 131407344681134) (lf 94569274638376))) (node (node (node (lf 581639) (lf 13893173320) (lf 581639) (lf 581639)) (lf 10920940892388331913224) (lf 12544200349672429731860) (lf 3391779)) (node (lf 29138736029701) (lf 12953460905) (lf 139103053717709) (lf 3440993)) (node (lf 120409073868947) (lf 1564735) (lf 1908841) (lf 1695751)) (node (lf 8265006124671624741008) (lf 119311039013001) (lf 1908953) (lf 105564659515436))) (node (node (node (lf 92919001391241) (lf 16913129596) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022243) (lf 1777753) (lf 3506485)) (node (lf 99516071190661) (lf 101167217803412) (lf 6376087583) (lf 3309933)) (node (lf 1302559) (lf 11806492703664705503264) (lf 7449976939) (lf 92369177608216)) (node (lf 55528357437477) (lf 1925327) (lf 16980476124) (lf 109963242962996))) (node (node (node (lf 1302673) (lf 1032294) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 15101272217) (lf 3522881)) (node (lf 204823) (lf 12953526441) (lf 123709622460577) (lf 3391869)) (node (lf 12819095703) (lf 55531042054213) (lf 139104127639725) (lf 92369446043676)) (node (lf 95119098552453) (lf 14832738445) (lf 3162371) (lf 123157785346106))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6a034c04100d10196020806480cf0104033442d881e10b2084c0430211041e021810684570114115439986ea0e621cec37507390e7e1ba839e89cb104c27343a7882613921bbc377074d167e20a859e92a301044d9411d808204720a8c15112a127b628585388e1b10bc07f84588c4b189403d46038c060002144c2210475028605082888c3b1c3430e42ab85760aac04749eb84b20c32347c3d30b3a1a3c37d86e093d30c2c13843ff87fa0ffc13a49e78ebe078c3bb49e586720c843c249e3887610f231ec63d00f50eae27883ab08ad067603d819d0c7b187c37c863c9123020403f83568ce31c34448412f809204ba1a7c34f0ce201ea312c6e50c4927862b385d693bf0b1c4aa49dd891a0c3a4edc7ff09ae201a4ecc1bb06d5274e2e485f0938f271c4e943a186ea0e82327c2d70c9e08da21dc5b7087614724ebc42f087d27562ca85ac87470e8c4e549d38b5a16bc1fe856107cd27460d681b90991273e19f85950bdd27361fc83f50785272e1bc83c29393079c0ed87b2938f0dd41bb83c291f30af447c49c5882a103c2d649c3885e116a267c3e5098d132626783d909912706103852a937f10d42698456937b17242fb85f08bff1be42ff800093770ed422b89b984321a12356c4f30c27184c35649b78b0e176208ec09b004a047403249b585f20b8a4d9c09b004a047403349b1804e0b8a4d7c6d30c9126b62ab85c693570dfc43d49a985e20b8a4d3c32d10391a5e34b83d2934b159c2d749a38b0a14ba4d0c50b0a86254c4b8851a933f155447d499d892217724cdc2f50b8d266617f85c6932f0b1c17549958986113a4c9c41b07712646217846306fe11044808518931f144428986f4931b126c21f498b8aaa262623e85c6930f16cc21f498581fa03ec303498383c6260616382d692df0dfc4b7497f85ae23fe2dd843e8c9f23fc327497d81fe0ba2382c3a50a751b3615b82a9011d18e62eb87050d9918ce37b86328c33186431c46218c4201ea4bdc0e905b9186e30d80ff1121185630a864e92f316444ac497785ea0b6a4bac38f0a9e14a2326c6f70c9925ce10282f105b51a4634883d29163193c37486348d3f22c434f49718d92192a4b7c50b0a3125b62a4887a92d70ed421e84eb08ad13b6276811092d311bc0cc811092cf12744af49658aaa212a4b1c51d0b6e11024afc46d12bd25861bf88f092bf0dfc221495d86f2110a4adc47100ae045a349c0c3088117862c885e08c170f4c305869292b301c413c46378d8618da44fc89f0c65255e12d827692ab088417349538a86088411b46a98442151411d42198e1a1aa2108c211000e08624a8c0ad129f12340a046718c4a1b94338462b8aa2081c12640cb8002032c2ff86f90c5525360dc8508855f0abc047494b8aea14a24a4c0e108a1251e16182b1011d1a36050828b011d1806300868d07a52516049809106bd250e2178458812b0edc04a83b4928316d42f8493f85260a2c12746a18dee1a8249ec34905d124ee07182e092730e4429449378d1e0f4a49ac87306621f32499c581102d24c612c8312925f0d1c403490386a2240a496c4d70be105ce0b9891f861e0c4c0bb891e92570c0c494c55b11f5072612781c904a1249623d8924924f1bac220492581ba04ca491c329065a1f4a490c2b50402094248fc28d011d24760fb82e09237163c29549198b0214aa48bc5670922176248ac2b504a1244e1fd83f90bb1244623f85c6921f229429d490d914a1472382c6e90e09242e1c8852c921306e423f8134920f0054482c37506ee0f1a200c27104e61004039490386a6023a480c6cd0dd21a8a144c28902ee023a47fc6150cb923f62078411079123ee24085c691f30ab404746c98e021b2247bc1f305b523d62c485da91e70f241e383f30741184e30986be91e310bc22048ef819e0b72476c2b303fa0bc412348eb856a0afc3df48e98b1e176a329c6fb0ca520a6414801491cf10941e448e58e8e213c04746cb8dee1b2a3fac7f50e5e0052471c2bf049d238615f85ac91bf15242e348dd85f215442e348db8b02176a46cc70b0d75235e17588d591461922469c0e305b9234622385dc919f1164354861b0c5e0442466c1110cc7198c386862e919701ec1e986210df61a3a464c37908a1231e23a88c5896e113a460c4751181230e26185dc8a4f114c29385d8918312d422746c18d861b0245fc0d705b91b5e37b86d68cdb186433648bd893a064c279470b8e1a1c2a45dc6d70dee1c4245cc4d709e522de38886678dee199a45ac71111671bdc35646618c32198232cc65911631c0431846eb8c2e197a30ec6eb0b79016603d80590c3e1be430e48af81d20b82314c06b04f1184603d86110c5122b60d481bb011d22ae2a486a491531614105852a8d4b161429546178c2e1a9237fc7010dfd225604d8894914f142c0ef82210a3614e4452c6c70da71c3436948a38e1a198a450c005001e084a44fc6f70cf1181e000807b0c061bec31046058002181c302489d8dd21b3233fc6190cfd226e380869e913302c417046f580020f4c30286f50d21225e25a85d8912b093c12881c90455196e309865a912710ac16085ac9123198c174488f8e021962446c30b04e9222e0d981a5011d22263fb88010ffa0dfc21e43e387c60052443c0ff08d2116a442c4590b760ba2441c3910899) (ReplayFast.packedGroup 6 0x2a6649382d6946b078c51a43cb884a0f2a54bc4b701ba113a54ac22112aa14f4549c6890cd11836018839c89bf116c22e84370c0a1a4426f860c8203232c34884d90c0a04044a14a91859e0b443014a8f83be2682546c545151a16e42db895514da115a546c2210a761b7436d866d0d2a25542dd8456951711bc356870c9513140c28484d1082e115c4dc83b8950f0d141a18620950b0cb419883330fae1ef43c282db03ee1fd63fa82dc950715141d283b715030de42944a7f85720d9a53ec2f514ed29ee26b85ec94f3120c2e34a7785720daa53ac56f144529ce2208a718d3e044a537c42508fa14224adc0bd031a256a410c471085e0e9407f882105d529b634a866a821b10bc232849b0bae1bf4381870704321a84360843f021a030c3f74a6b8f0227bc36146298f32039431448f188ca23c2532c46f093629942eb4a6988ca275a086c49b085e135c4c68459021a13ca4fec34913f9299e237898c94cb1c0c35084428c531e6406986ee82db0adc31440a780d6029a0b0c16102da13ca531c0e501a61bea530c27d0d1d297e2db853a94a71a44287860492c7082c16d46df8d92226c1c381e512c50a96310807b0c0619541528a528ae70c6c19087d887a715cc1e986de886310c421e4a5d8b3217ba52dc7591072232a52cc18901fa045252bc79501a6039400a437186e20dbc21e4a458a1e291252ac855105e1d34465482d85ce20b41744a53847e070c11e440380e2100a528c85f0026002400886f88e47213c3914a038b02280a527c58713f1280e42b8587002600245014a4d8b021fa2525c4250a0929262c087ce948f0d341a58620948b075428d47f581a603943fa4a4380a2065408b44a5839e08da219c433087e0fb42524a4181a6039437b4a3f892613ca35ac03b00720452305c3eb07d2110a1f6c43f07da1102252c60b0d6a129231ec37106de1102243c2a1032a0d7a0c3c18702da0442219c431090e10fa1c5c61f0c421a0c3018433087e11041f6838a82cb058c0b285f0833f18f40cf4a3d86e20dcc30e4a378f5a28da51dc7130d1214da51cc20905c5287607f84d7143928de004801300221b62391c0090e4528d628e86d10d9e198430b82d70b761a4a519ca3310e127e640889f8946710bc50c4833801220ca518c5810bb128be01d80390225163e2c785d8945b1a2432e4a2b8a16150c28d4601883a180434c4a2988fa1f7a513c3b70a3a1b243434a058b122812512c58d0af627fe3f189fe9447077c28d4a21833206343ca4a1f9136286250ec42f08de25a422c8a1b843218ba50cc46f017a127421f4a1786f2147250ac5ed116a115a509c49309321a5a276c0ff085e11bc32b865f043218dc30b84ec94230884507c50b0a7513b638684ed087d28362a485a8941702c416e4837801220da3a7c74f05ad28260288197022d281e025823a940b1f242c389c78012271a501c0110dd12806219843e93ff004c00880090de127f616685cf12fa27ee3338711125927e6009801100121bca373c07b0dce16724fbc1f705b527d6320863493e7173c49649f1802a27be06982dc938f004400986c2926f073c44c483b92aa235411b4837802600443fa483380260044376472380261c8a416c21f105920c626b881c905b08744c2482985ea1c02412c1130cc62482410c66b0d2a116a3e1c7c30f020c5c3c2480b8a5a14ac3eec3fb07351f0e18c832f0f791e9e17a82dc8f1701ac138476b905621443a48606884f04ec18740a7856e109c053474f911e199239ac735061d0aa615482b712061d2e047813906211d1e24683128e871dfc0f187968e7b0b1c1744739858e0b9a39ac13f07c11c8e00886fa83db17fc30286430d2215b40f6471f84ea09c42bc85850026002410a471b9022096c004881104b2096c00886f28e0315542e34173810a05ca00ac74b00291be63ab86f88def1c6c37b46f38e661bca378c72b0de11bee3a388288ddf1d4c37746ed8e3e1bb2374c74f0dd11b963ad86e48db31c8c36c46c38e4e1b0a35cc73d0d710f9e3a183e68ce700dc339436d8e6e0db21bbc41106ed1ac63a186b087cf1ce41f3401380260f9a004c00907cd004600883e6802b20b400a46f9906e005237bc76b00291bce40580148de31f7400a46ef90660052376c78b00291ba641880148dcb20ec00a46d98f4e0052361c7c300291ae641080148d63209400a46738e6a00521f0c3e100290db61b6801487af0f5c00a437586ea0052307c6730c1d0f4e35c83d280f71ae403d40018d720002304c6e50c111a0637d89368c071bec301461f8df2187a0b8c68102e1194634086508c771bdc31d46278e02189a311c7010c451a5636186b08d171b0c34541c78dd2071a344c6e90db1190637486888b7b1bc42de463f8de616f231dc6ef0b79189e37685bc87a71a541e941c78c82071a311c63f038d05c631d817080f7189c03d461f8c3e01ea306c62300f5000630680008c131824000460f8c1e00021d5c467075526ce4e289c6930b00ec4c2498f856e2762347c40d0d1d24161b9898e82e7022c0b948f3920a23ca453c543114d016601c80588e1b11943864957860223ea49ec57f12ad2486166893c92131534490468d86022422113c03d044d1076203841c87170dbc1c5459d881a1672270c40b09c10e261b7838889cf1054346439b86ea)) (q (ReplayFast.packedGroup 6 0x188454882ea8dcf03dc40286e70fe21d9419687d705f626e2373c6e70fee15543b283010dce23ec3fb46e78eca222437387a2820308643698641113a0402373c6e716030c0c4d64afd843626a60e782488dcf0c0c1d480f7100a117c23f847b0ffe1ff424d842f0dce2bf421e855106f22a143f889a90fae0cdc3de82010a591b9e23d87fd085e03dc402847f0ffe126c40385f71606117c2e4872d0ff21a7435082190e161c0c35f894308ae26f42f685d7160205841d2834b0abe106c37349a988f61ff421780f7100a11fc3ff849b08be2bf421f80b113512c1623f89ac960711fc4ed4b018ffe03dc402845f08f6276c3fe849b09e12bf607b880508fe11ec3ff8afd0ff922263b2888905f603dc402830115772a8c3f84a898daa226c21e43ad84421aa41d6853a911322243b24361867e06141b048899112200a4dcc7f101ee2a14402488981ee20144448a850fe1222644487fd1372037455d49b9875215141d28b0311121ff454489db0ffe119c58081ad119226e2580c0f7100a279416e87d6937304dc098804901f20edc4dc845c951308b40dc85c7151212dc2538abb026e1144014806900fe027c2728506957703dc40280e313ca1f5a544c509089e113407083f30a920e72444cb03074a151411080f7100a10bc2318b010ffe06e4444849109462a242818785009204dc34680cd03020422444c5c7074a0ea44448aba9603118c21783a50a8a08841d480f7100a13a45804b0388be11fc3ff847b0ffa10bc07b88050a8a0ea411083a51603126c4448801160610f41bc8b050d5e2c02582c7ff074a151411080f7100a1a2429d85b10a9214a440389db0ace17dc22b85d70dfe1aaa57acaf509e12c0e21783a50d3a0864580c9db08ad222628a850b111214ec57fc6890d452bf624d888882030dfc2a0850b074a25bc28e89bf012a14dc29d856d0ad207a40ec8281020128d61bf8a3495f702c409b4af9885e030c4c6464b8c961af257bc8bb0a790eae36083ab08792bd6309845695e7038c10582de957b152429644e7957a11720d2c5a70b5e069427348cd919a1cf22c3c66b0cce1a543888586955f2abc2944aed8b962bb2578c42f08ad2bbe1da85370da61a12576c5cd11952bae06d82dc95d30384228802902652b8e256844e959f03fc515c46912fa16ec22c48378b6e147a145c5490a520fcc2d785a70516167a3e1c1e31455161e22c85b3125903de07b87f10ff6176c2ee85770b0e162441b84b10f852b1e2a48ab18b0214a42958913155f00cc1cd48878a82142c567464b913610fa277c19906bd08fe07f8aaf047e0614324864b06ca228c364833f0a3616e44be40f795621ffc07b876508d213bc29f85570a9215543d188010fee200c02b83a5158e1ff4217837f076e1a1410c8886959f1aac35786c90c821a2428e83b7045e14ea07bc30109de200c07b8ace95bb2b7429b40f789de03dc55d4add8db61b5c34a871108ae16cc53d40f7844213bc29f850b0aaa1fdc1d2853b0daa1b2456d851b039e078c16d87d681e303c400280f6857b06c415e836a89df200c57187d7058e2ac43ff84ef12ae1d9423480ff15ba1e8c4cc82ff08f21ff44ed80c3085e2a7c4678ae7867e06141b24add89de255c3b28ae30fae2ac41ac8add054a1ff40618221058e1ffc07f84ed05d60b5c4c1866503b6200444d87bd14d212442c742a584420b1c3ff872f0e5a1fcc3fc847906ee201c4ed846901fe0bac33286690cd61b24344869508b216dc21b85390b360a9402483c706f20e444008aa583c61472152c2c705d619ac31b86690c2a2b6411d8115017e076c0c48197054913be57187d7058e2b7455887ff0fee2a9418082ff0eca1e8c110805709dd2b661758663022513be23983a501fe0bac334866b0c8218dc34a83b9022a13bc22e4aa58fee2b8c3eb8ab10b8e276c1d28aa4954f12745724aa588be17742ed8491154a2b643fe80c5085e1e1422b84b10d562a9c44d888895b311ec261876501761e12552c49108be0b1c57287fd08f612b45528765154e1ef407f880103ce0b5c56c845c95cb10bc21f8ae108ad2b8e55882f51336117c2ee849105ba200c4ed80b1088e1ff4217843f0d3a086438684570eca0e9424087f695c3226c3554add95ba236c4004add95ba200a56fc0c309da260a56ecab10ffe1fec2a185410f461fdc4cc892b08f21d943fe89db085e1c34355889b14321e142ed85dd0b0e15dc258883695b7159c2ed4ad98d2a197a56bc5dd092229a256ac6170cd52ac62ed8ab10bb92b4e14e8a8e95a3240421e4ab18ff612e42548ab0946b030c51a417982f21392567c5570f452b360c68acb887e2b2634f8110911310bc21c87f708c62222552c5db0bba15fc5524ac78bb615dc55285dc958b07ec16d4ac3860211ec2e34ac18b0214a2552c7fb095a2a9255fc18f02212a361d28a8c957b1a5436d4abb8a92200255cc2fb156f11fc46f4ab585f2081416f4ab3896a1772558c577106d2abe11f88b102292ab62bb85d895570be44d64aa983f208341f14aa78ff615ec2c68836954b12fc41b49a9840a26a248cc54d12312a8e196831b0fad2a1618d8a8495430be454e4a9983d20b5a00ec01b003a2a6254fc97d058329b438642af85820aba54ec1fd05b52a6e01780ee8cf70d7c344867a946b078c51a85b90b6e) (q (ReplayFast.packedGroup 6 0x7a428e452585be14942e34ad581f203fc3be80d102621144099809b072201a2565c0d51189019e549821b00cd1d2e431801300221b92124c249058e1d6c43180c30e96063c3ce8acb110217741568491067e29a456a897c95971d2c0c28249066e1f54159836a8e9711bc061874b110211bc0618af901fe2b223a5c5dd092210bc07f8aca84930b1c3ad886308de030c2ad881d03320cb41958315065222043ce80f70faa03fc27688cd12d20b5c19f862f0c62073c451889b05d629a410d849104922c8c2ef82a704ce1d2a5bac67906bd2dce17c89ef11ee2d4c3724b718a16150428d4b4586a20c4c0e5826087cb135c54f413f827e003c00283e50e6a2d141894b6f916a29ea46ec6ff0bad019e591806704990ab61b18365055a1fd23eec55111ba081455a8b6f0a5a14ac22487dc96df00c42964b6d817a259a507c541141d0a9659182a496d7106c27a4b698276056a5b3c5410a161c121bec37d07061bd259cc50b0a820dfc47d8b610a391fde1bf851c854b0a941264293852616a42d683f7085a16860408b38852716842d78b6701020a4c3fb4b678b3e0f6c2168b39813e2cf22d0c5610b42167c59c80810fef24fc3fb824896cb17242fb85ec969b16a42d683f7014610b259bc2bf166e092412780271127019c04088930856167c2b085ae966f0afc59c84ff08560da4148822b000e019c0e448a58b5e2cdc2d64623914a14da129c79701ca2d320ebc2cd0a16088c12981d70a76188c36a4b6388b61a542de4b618d2a1b3a5afc3a501fe139c29b4b5d88a2113c1fc839c96b71504285837f0d421b2c4af851d16b302c45abc1cf05bd2d5652f845a8c97064c24e864a96a3156c5a84b3b8f2621940c78b3a96a703945a54b5188fa26624f9c34913e52d3e1bc88f0969b1ba406987969697080c4da4b498b3e0a541b14b47889e113406b8374968b0a341304b4386760b74069878696830104022824e967f291c31084db0be1192e32584f2967b093c0e4822a934b1aec37e84f10bae105c4d24b3b90ca21ac3c984d7094223624fdc0ff069227ec1774b398b5e16b41498b378ac2167a177c2cd06920bba59acb3508ca11a44324b358ee611843ba4b3387aa103c2088b2907852cc62fd892c965f02fc0268116965b01a409a4b2b8262009409a4b2980520e82593c4a314d128d6238854714692c96002800f04292c8e124809d04992c8606280bb0ee520ce19c832b10351e463c88832963f1b5c38886db0d2a115c2d985ec95bb0e9423384d715ba16c42db8a14963b015c2398116962f0a3414881cc962b022c046835696270bcc4774abb81f60b444edc9db05d5294e4c385d68597078c16580b305ad1a0e22085b70a31143619f873c87df1434529438987de17fc3418388945704dc0ba813291ff13144db47f583621fd2476c2b512b11fd60d1808e8f47297c22b46e79146226c47f82e8854b0b7c012806681ef0a943d180f7100a2aec373472f87360f6c14546e781ee201415287a316261fc437380490ff61cbc3fa87d7066e27943de82bd05660d8c1b581a3011e0a442ab824e8feb03dc40282a50f462c4c3f882bf01ee201415287a316261fc4373804906c60dac0bb8357052223b412387bd03e60cec3fa87848dcf03dc40282a50f461b9c58987f08dcf0a943d182bf0dce0a943d182ff06c60cfc3ff80f7100a201c2fb8a2a8fef009c03346e78fee0a943d182ff0dce03dc4028b1506d61e140c28b170ffa02f42518117163718c458cc89b14d12c5e15287a308ea2c423fbc2a50f461b9c22f89990ab611ac3fb4b15836a0daa589ca8505f22a8a588c55713312aee17f82f915752c361d2845c854b0a94401421d843e087430349db845e044a243c2b90b0a14a429585af041a0fcc1cd42a5890e1fc437380f7100a088458682a508be11f423c87ff0ffa10bc24d80ff0a621f5c17a8b0f0d3a08644ed4b0f941610fa4edc9db08b114c607f82c715f22b5417542a5961a088424387f10dce08b408580f7100a1cbc152853f0b8e0ddc17a8807160e03fc3eb85c90ffe276c16384690bee0bac33586670d2a1c4422e85310bd90a9658682a50fae1554243899b0fe10a961638b0d0442121c373822d021603dc402872f0aaa0ddc07f8b0705d61ffc332846911362be415287fc961b088437387f716171514549c0ff08d60e94497845b0b7616dc1758a930a7524be35986af0cda1a2417585b90a75121e07b8805090e17e44034487925e121a584cae114d1121e3978377090e201a3f9ca910c41121e37387f30fee121c116810b14562c1e23e842507860f240148065013602745378507091626ca515c0f7100a172437380ff0ffe276c49687170e2a19b434a8a2a8fe7121c37380f7100a1fcc14e87bd01fe24bc40182210a8a0e9419682ed0fae19a44548689141e2002581c199125a045430c871691b317c446c84f2937315a40ea86f48fe71fcc2a288028fe724bc3f948fb81fe0e944e147f38dce015c07f87f30442200a3fcc0e911891fce11e88d505d91cb608980b5816a03043014487900614fc373872d0fe61fe411085550a921fdc4008057125e23ec33f866d0ca2121c17382ed047608f416782d101fa079414d860691f714fc2aa87f70a92200428582210dba1c12444c345068619b4328823b047a07940ea82a1130a) (ReplayFast.packedGroup 6 0x25422f85bf0b8611e423d847510961df443a83a50a822a4c07f821b044a088c126804904520b2c317811314b202cc30342cb9146086439e845d08b605bc1a742298836065c1dc89f5022902560d287b900ce21ec05f87ef0032005c3ad837710fe08a43be80ff012a02c40738031004a1e7422682cb1146086439e83411096156c1e3434181fe21843ac8839074a15042358a93044a088c22e845b02de10d421b86030d6e1884270841b00a6297c4fa83b885971fbc3178a5f10ea0ce425a8880812b00640d287b904521df407f80bf0fde024c033887b002e21fc4308759107211441bc83930052212c1d2854108d62a4c10d822504460b2c2e082ff049620741a086c70d9e228c10c868b0e7a116c04a8345069f10dc303434190fe019c43d8541034a1ee405f87ef0a1614740f382b50fa90b2e43f806710f61504549821b034a1ee40498557049908a600280e100b60c0c5748109945604220d2c06710f602fc3f7887f0a160064110854303c62dec0d2877d01c211441bc83930a3a212c36383a50da6283a0d2c87f017e1fbc5bd822100ce21ec163801901fe2c2c175884b0cca0e4c44784510162260a05fc093003221fc07582df136a170c17d87b908a21df41c981a48127006443f8033005e1144049820316f61ee2049c019006600bc228847b0efa03fc43f806710f611e4425854108ea21d40e788610eb220e43f782c716f62a4c3dc8225044607fc3ea8383045202ec3ce4067803221fc1cb8067040e00bc3dc8b7b08a1019e00c839710fe0a4c296884b0aa216fc3dc845101c22de200cc87f123a019c3dc82210032024c43d80bf0fde0b1c5bd829310960e9458585450efa037454b8451089e21d41fc84af08ce1d2c49780f90aea14ac2e089250262026c03442938a9e242a0d2cb0b1095024e00c80670f72247443f88610eb206943be847b01ba114422783790986220404987ef05f60b7a049c5430a16088416381e30a3a1b1c36888a30da6194417587390a7208dc11d810505060d6c1908093069d069643f80670f72150c285822101fe2dec05f87ef058e078c1758665111e1b244c1851d0162232205fc019115e247200cc87f00ce1ee4110891d08721d6c0d2829310f6142c2a180190efa03fc5858b7b017e07dc5a386e513de130c25784c105ea22043a5881d063603dc09d80cb84b60c4a05fc7b910f6073c3ac88390fde085416381c105d6199444786c913060b2c28e851b017e0e2200cc87f00ce1ee4149887b0a86142c0d281cf044224740a18439021611ec06e845106f2147436386d11146198432880cb003208ea065c1f705f627bc372401990f61ee43ac88390fde0854163898303820bac055801901950a4e0d2887f00ce1ee4110891d03f2082c37287ef01aa0b1c1498b7b11022b2c22888750722212c1d28b0b0a8a119c3be892f15aa0c044d341a580ce1ee43ad837710fe06941a0877d16162dec425854f07220f0c1e3809f00c90d060d287d5123a037414988810682143619b87ee8683247406e81f4834b1f540e78067123a21ec10880e9034a1df40fac2fb05b9069648e80e900ce1ee443f8b0b16f6212c22784c3110215bc4d0829d0aaa266c40e4067923a07d40d283a90682147c033850d0a4e1f545b983828a4f07c437284df8276109c057817f020d0e0e26f87ee845311ac2a083a50a160b5c32b865f0cba086431b889d02222dc41c181970451143603381cf0a3e24740fa81a507520d043be80ff016203a406a87ef0dca0b1c16b81cb0cae0c34451850c80cf147c48e81f5034a0ea41a0877d10fe21ec2a0806701d203543f786e51526086c0e682590faa137e19b84de8a3f147c4034067923a07d40d283a906821df443f887b0a822d742df85c300cd147e48e8b730fde0c8426fc8c311010d0623d80dd16b908a62b5857109bd069648e884b118e02c407480dd01aa1fbc3be86e5058e03fc0d281cf03960b5c32b88a30e7a0cfc1868807068220745a88526834b247446381f510f603a43f782c701aa1b9442580b10ab611e443f850b0eb62dfc25b8999089a20741bc831501ee08a43ea81e705ae197444e851f084a29bc2b381a48453096418981cd061a04e4114835496ff247446380dd0efa03fc0fa887b01d21fbc16380d50dca02c443a84690a4e20740cc88cd02220d04317863101ee228c44782eb05ae086c0f381cd04b21f52463c91d109611e422784c311022314293881d065a2dcc3f7452785fe2dfa149c4c30a4d07d62a8891d052603a406a87ef0dca07d429589190b0a2e044404293923a231c5c185c308f21f745bf82930fde207415a83290fa92e0e2a8891d08a2113c1fc84c3095e22043a585750a56081410087ef17030cdc3ea491d923a1e725bfc2bf05252df62bf85da94bf03fc2348abe8527155c2e3847908f60a4a497c2eb125e19a422d868914bd2dee23c847b10962de6585877c913f227c088491d90c62de43f7891d0dca22fc06b82f50b861144227881d07f20ccc19788810faa176c256857f00212de619c833511021f542ee85db0afe12b425f874a923b2de417a881d06660c64197888101ee1f542ee825906260c3448e817b02a12de616e82db03ee072c3ea833b065e0c8c440881d01ee1774189830d06a60542585c22116152dde11087b89647013c30343838706)))) (q (q (ReplayFast.packedGroup 6 0x21b4049887f049207bc3f7424988ca0b1c16b865709da086443a88fb16a2212a0f7c465085e2dcc4b9879d10f62ce44258b5110ea297c0cac69f143104fe011801710da024c07f887f044205bc3f7813f030f007440e82f5141504fe00b886d003a207404980ff004621fc110816f0fde2c2c42585550eb60ddc116810b160e21d417a8465085e04fc4c68a69133a220209fc0ff0d3a1a9c451861905da2b9c088401d90fe024c00e8b0b1096155400e809310fe1d6c1bb80ff002e21b4232802304422c2c42588390eb221840c380c1032a07bc028866b0d2a1c3433486890c2a1994364822d02162c1c43a84d909a604fc43d850b0a86254c28e851b0a720a6c1c2855f14b504fe3ad8377003a08b4049810b10fe2c2c4258b0701fe005c43684650046088441c875910c203040ca81ef009202f43ce80b102de1fbc43188a90faa0c5c07b82e105ba07ec10785c30dca0f1c1e488db027e04ec1c78429098e247c0ab41ef8cd618dc3348615045a042c08a823b033214fc126419585d60bb45488343068a18840ee82a1032a04544588234830f005c436809301fe008c43f801d044205bc3f7846510c21d6441c818705d60bb41a1834503de18d430a81dd047608d429f8543053a21ec45487d483bb01440ee41ef8226290c0eec04b0fe5061e43f8093003a2c2c425801710da119407f86650cd6226c31b869514d204444b4870d0922061443a84d1149505be16380c30e9e0baa00ec0930046005c436846501fe10bc43f88610f7205bc3f782c701860b5c32b865f1146086431b82eb0e1a23ec0888113030e0894048801d00b105be0498023002e21b423280ff085e21fc17c816f040a21ec59c884b0ab62dcc3ce80bd031a04444c48631143e21d20e8c97d020319b431f402380461fbc08087b9034b073c0b7c2f905b5040608081cf02de21ec29581a503a21e7412881cf0126008c3f7801710da119407f842f049225dc40e41d184a221fc0498b0b109605bc43d81cf020214b41ca83790442008c3f7801710da119407f842f10c21d6441c82e105b6034c17a86e5103a0704539844103a2012c34e86a703de228c30c8643157617fa0e8c1d103ba29cc22080510d3a1a9c451861915760bb43018a8684a3073c01188990fdd0936583887482df008c3f781cf1132008c3f781cf02de170c16d416f83be1f5443f801710da024c585884b045a040401187ef039e119407f842f0eb60ddc0b782f5103a0934128879d049223d4440425181ca0b82126c515021623cc024806514e6027c4e5424989462b320b7c5c70203024c43f853f0aae1ee41108a9312c9008e049801710da21fc01181011616078c425854f10f5040643087b904a2156c2a889ab1095008e049801710da030c16381cf08ca03fc3ad837710fe218408087b904a20de4011852d10f6079c1bf87d5109605bc56c8049078e170c23e824910e905be425887f0a5a21ec28587b90126005c43680c3058e119407f842f0eb60ddc10d8225049a012402e81130c5e187430d8093002e21b4061875b10c20cfc0b78a6909220c242e980f711020c342ef857f04b2164439a874a849b0f1c2e1824c82df030c23280ff0d3a1a9c10c86190e1a04440b7811284a3030c163846501fe10bc539869300361a7435388a3043218644be82eb0e1a23ec088822502df05bc04880588203024c00b886d01860b1c0e780ff10fe08840f182eb10f61994296889b169d024e12887ef01261ee408081cf03c6076c43d88ab0fa904063be834101261ee443f81010a8a212c24083890a8621ec12887ef065a236c4404389903a0c042e341a58b022202080c1a5052e04021a0c77d002e21b443f85bf0b8215242aa8340820309443f7877d02021d6c431881d06020d8c1b581ad036e1e74481831f100d069643f80930f72088400b886d04a21fbc163877d0c9e08dc06286490f3a228c4aa833f034a207418081ad06c9069612887ef02030cb4194888111ea1f52049c77d0606024c494884a8127155c00b83a9020221ec0d2810110f6005c3be85570752024c10087d504a214321c1c3031609024e18180928203005c436887f0a82118c2ab877d060609443f7842f10c21d6441c85c708fe21d4080835b110104061bf8463085e126c21e869d02021a8a1adc37f0bb617742b3849115a225ba1a0c87b0596212a128c34112ca21fc1ad81cf068209443be82fb002e21b4165896c86b70d044b6887f002e21b43be82fb06820b7c05885570f72088429f8965069f142c21783a508c60dfc29d8aff08810d06128877d05f6171a165c463074a10bc285854106fe147436386cf04321a2c30b845b076e1104143c0f9009202c409942518efa0bec00b886d10fe16fc240847f109621d41d2825105be02c406d80df024a1e74405887b12ce1a74369828716ee283a143c84b0fba093443d821b141d094643f877d0902212c1d2847f10ea117c00b886d085e073c12887b9040a21ec285854106fe147436386cf04321a2c30b896a84a3073c43f848110960e9400b886d04421514128887b0a160dfc4868a0e84a30bec0fd820f11de1b920d2cab1110102fe3288236812b083c3978528812714b429583fb0736001c033c05b0c560944143822a803318743634017834a1ee405f87ef0126019c43d8019002e21fc43087591072) (q (ReplayFast.packedGroup 6 0x16262ed85890f3d191604f80a5049d18e651a88468bdb25c428e4587827e16143e9451f846204521f5c4f307d613d2270c8f50f95105626184ad097e1e42209c37f0d25104626b858683d7080c1ef4001800219140f5440f874a115a0a3cb45061d05160a3814509e5101621784d70c950f7e06f82e287bb13bc33a88a304322b3a1eac1130cb2260a041c08307aa176c42f43d5882a103c04183dd1022169c2ab87ad07aa215c2d582b90f92216c2858555107e14fc3828a7487bb020c207841507ba155c2d343dd87ba217c04185da87bb1eb442d822107ba214c2708415081e020c2d38555107e216c2d5829707aa215c20980170b7e17e428383a5030a19ec50743dd882a103c04185a70aaa20fc42d8017068e135c2338a8c87ab020c20784150a92169a1b0c02900c9082e10582e084c30884176425183fe17b211ec4d71619088e1118602811b0b343a5408b89ae24b41b084f281070f741ef808310ae280c2c285830f92022c19b87e281170cc440882f507ba0f7c1ea833b080a0b7416d8791005e27bc358408384c208f42b383df07aa1454041859304a2168c42d87c9011a022c3fd8411063a1f8a208c7c908220a7440882f506c5022e2aa883f10b614fc3e4808b0a3e104431c829d1021147e3f189290f85023642d808d01160cfc1aa8b150c721f8c28f87c28c73177418981510f4d13861a3886288232a3c3e442518f92077c2b3840f082a16b414b89a110b5020e13083dd0b12138442d85670a86142c1108251010620fc58583a50ee214ec36a86c90f862dc43f181cf1275020e1168411081e155423c8083078623f41bc80490a321b44328826d0fc6134e17d88d284db078c11d42518a2a159c4278393107e1554128826d090211f43f1877109a6214a1c9c50b074a243c184426d881e10542aa82510b8616b413682da81071044041840f08f20f0c47e839300c9099e31c830884c31eb413082b5123909863d687c904c2217c3e483df07aa164c133873e84c308f413087fb10460c5c4084823881e10544114261811623843f1831304c21774178815105b90986130830c91c3103c20a83291022208e2ab88e084c302340458354847b0f7404683df047a16245028a0304c2072c2b388230f5a077c492885b12621b4432889c5052e254a498c7ad011a020c3e187e305b6271417a82c4924b1eb42b3853f10b6155441f8929124a2b4c40849298a161c1636386d304421c12411c557081e1054470881110720ca43f1423d87be0f5442f823d0b261f241ef808d04c210143e4873f86622042202c3370fc60bd456242678a9a0afc4e2423d84ce271442f858510ae09ac42d8567126220442ab87ad1252213c29f88230e7e10142aa883f06121b44196823d0fc61dc417d82da925324a440849318ace09ac2c285570a7e215c28587ad0442155441f89250d8e1b4c38249258f862492494c3dd07be0f5419683330fc622bc3c8492592ee1f8a48ec40f082a155c2d6491196121c3247dc4bd0bb90af615e8903055920e617c88f682d705ac08842818556162c13a426f8502096413788390b1609da3accb0b10191ce658588448503003412c826f062604e43ac87390af2004a13ec28104fa08e2476c3ff098d2326061849b08de175c38487030cc21a844bf459184de096439c8591119120e60fb88388b7316e417346eb8dd6260a2c8c59109c1232641c81f704ed231e260815c84df09bc4f543c580460f1241cc259061a0c4c0bd826f001a1ce41558838910727ac0068883126205ec15548998b9224b2444c2c712f9220e137880704b21ce441cc8390e3d09be12c800d0e7201c4035801312060c4c0bd8355162e0a5413785649073096400681f10f160c4c58b817b011d16462c8857f00251c7e13a858b0e3d201e0fb88ae8fe715e413a451f858e147c4aa4759855609d23a7c39301ce11421fec5db07fa177202ac05513251d2e1a482e6899f0f6c2674739827a24c239ac0c3087d1b7e06086de86a30d4418843f78b5a0fdc2d4472f88f2220a35bc49b088517b60368278850717c414185ec8cbb065c028811484bb0d4412e830c8c7b0bfc31e464986022442321c98b06020d0231fc89b0dfe294a31ec2bf06d518d622585288c57095c138461b827a0c3a303c4b10bb917fe2bb85da8ba712840c984d708ce23622c1c5830aea29422b8c9ef11ee2d4c37c456b83ee082437c453192822552293c1150cc60bb211ec22100ae222411e43ad83c6142c163822105d6199433486c90c2a1a241d6851c8a1b150c286451f8cda1b42286c50b0442260c516853a847b088402b866d0ca2255417686a9047a0b3c0f282a105362612220c6a70da2110449b851c89c3162c2bc8a5089b304f40ad448f827a123a219c63d08650a2e2c1828a8453014c114438b8c7a0e2a219c40b08650eb62a283ac89a711a429841dd80720772114c47304510df61b7837c883711ac5af421d807a08721fdc46b16710e3e2e789fa87130cc45a1437788c623ea1a2c58b11d90d0e2378af88683155458340a78376029a184c54112dd094659988fc849b160c4ba417380fe05ca124c477152d07be0748a62830f036c520413f8b122922049c7c9138d008e0238376803b28c42c0849112ba14a200bc01710da024c00e80c3030e1fba00ec01d103a04fc3dc8023002e) (ReplayFast.packedGroup 6 0x14c433386750d3a1aec388818a93db17741fe85db096215dc391453991ea1eea21dc1e3058e08844ef85430a161994334888f0d921a244c185390876189a49ec1f50fd524de45681f5117b23fc2ee85db096215dc4ff4609819a04ec213831304b6095c304815502ae01c42588010915b0ca4429c5dd0bb612c432ac5771409163e09d80cb002108362c784b1098a01b4106893d001107d606d81f48be308844f645d384420232151c07b0caa0a8a2e6c4d7117916c64798033078d0fae0f28a3e876307ec10786ee831717c42f985b30b9617342cd83eb0316296a0c8c47b03210ebe25688ac84fb08845b341918b62064440a879504fa0ccc439427d90ca0cac3f387b110e20bec24088430442151446d886f14160d3a0c8c5b108be174c3d288130f0e120440684d7126e1f640b0ca59085e12740b085f7103620641d2896b0d56221c44d8817126610f42a48a8082c30bec26b849d0e62202440783ab10a624b42f9869d0d4e1a8410c86510d7e25ac4a184f103220b6c0b08419075e0ec40e7827d15d9296619f83490fe2266e17d82dd05b60c3406780df03961bca49bc80d102626ac1d2881890a710bc24e8973087e1f6405881f48ba716c422f85fb0ba61ebc3bf893714c21e82325ca0b0c95174e2d8845f0902214c4b683470bf6266c2e988409337064c2fd849d066620d442484d7085e22f454688d90d761b1435e85cb0b9a1c2c33f889b0be60d7c52c843c92db17ec22f899b0f361e341a3865890a7120422f896d068e214a558c4d711b1214e5318852954f064c1af8aa5853a1382531c5fb130a298617d82dd016210124c2c8f5130929661bd8a6092db120422f878d068e135c54687988b6311ec2e185b1102a296457587e68bab175421e45b18902117c2d887a50f5e0d1c2fd87a90cb229243db45b18902170c2d8810b12da2bac3ec4a4b8bb612c442f496d901a204c3988809101e050c22f881912da292a2d8c48108be16c45758a62950f2a3443e4a6390ae23e43f24857868e17ec42b87df0cb21fb242bc347065a2124525887c8b631204575834708be16c4429c84109ae2a3443445b1868e135c2d8845f0fbe2a343f545b188be0ca442988570bf60d1c19488f508be1f3c2a385b090a70ca42e88853068e0ca426b8a8d0c5b23d43e8460189e61804278460982ee0d52064c6090c5a032252dc19b0c222bb450984f107d210f252cc32d10e6294e1948a4f91ea1f324b6c34b069a135c11083a50a8a25ac35782190c821a2435d80550a7a067452385e50b2e25b2525c3a513be29b44b54a498bba0ff42ed84b10aee28da32cc4d709360eac44c45b186fe10bc26b85dd0bb612442b383ab087a24b435185b10cb1290e09d80ae94830b9c17481030439251e0368946947f0e1c28e4a2d8f9e0dfc3e2453191461c2c29844a584420d7c33c864d094a0b82515cb5d0066114250fc0b112c124562ab8914941f250c50745538722154c1e34a0f88ba0e9442049f58ab227d24fdcb5b0d7d22f623088bc89cf2d9c23383a509cd27d621483c893d707dc00a49e3902e24cc2a549d78a16150c53a49c78a1627162a18aa48a97152c49c49b589aa28fa22dc4370156116a486c90d16cd13d626b85fb09e90abe2ab82af049d26ae0628aa68d5b17ec3ef87e50f06135c35641ab81b226aa0d0c1ab034126ae06680148bcf07cc10186fa8343068404741ab80be06ac09645398b62179c29c49a78a160dfc568851c8d5b0e940c9849d0d5a25aa4d0c5db0bba0ff42bb84b1111513d624d84f4910f0dfc443499b88f61e4a4c9c8f50f01059614184f309e20594300c097033913d64e9835d09e50fae1af83eb09ea0a84300498592fe1eec197878292ff0ca4195878092eb082400a4973893a03144eb497181b21bc20c8c19116d525be2c2886e92db13cc1f584930d0125ae26b8af0807f00ec01f89c292d3248c3f683310f7525961bf86c91136278c4af495d831613ca2e9c86b0b92174a49bc5fb0f5e1dfc26b8936875710bc387871511361a541d54949819a036437c4937885e24da4a3c15d006a13141cc493b895e13044ff4937818a192a498c4bf123f0024009891e872f0e5c4a44929836e069c0474925826e11440148b5c9237080448d491f80221bda48ec0090022004c374490f933a10f2481c46108ce21023c2c4a7136515ce16985728d271a4c19583150f0923f600580030ddd23e640988e1865a21aa456c4bf111505d609e888a82b7055c0ad8175013206fa445c0110012004c00a48838022004c00486ee90c7004c35c485f8aee293a42dc84910af23d43e24853909223a43e2441388e2104a427c4b50c1920fe23588468a47148c3d485410f69148e2a38543108d0af629185d88107020c15e426f810609ba140c0830501208e04188f88e3f020c38f459181061642408c08311050ab604182ac8feb020c3fa42af81060aba004c0830011004604180108d9b020c36642a981060aa2009c0830025028604180a08557020c15547fb8106251a3f1c08311591f26041891e8f5b020c481408f8106023a3b8c083111515ce07b83150ae6206a3a5c87d065a206239fc92310360cdc3df470590661e6c19687868d6317741fe85db11f612a43c8857f0f011a4e3c3831f01ed19ee2268031089d1836226844f1226183232cc89d0a31))) (q (ReplayFast.packedGroup 6 0x117c240880d09ae10bc32c83ab16ca0a0c419834d0c0204ae35d82190c3a14d44b5405b88c204640b0805b02560ccc0b0811900b604ac24d85c907320d1c2fd83030342135c217865911322364098870f030a2a8444d87df131a018c57d41a186061e0c41c839711de1bb2098c1f512d1016e195832d023205841cc82d3068e17ec181879b062a03dc0c580f912d21d5c2c88949026604c402d81a10df2095c09d83128a971b2c350883708790e661cc832b066604aa1ccc48108be17ec4b683470732152c196865915421f7a2a5c3470902117c2fd865906621f121ccc34708be17ec181812b062a062c39f80f701f216444a4854b122a252402d83988a9716440ff839994861be2095c3030fda20e41cb88ef0df1046608c816110260bdc3f289ed06561e4a08cc12b08be0462095cb0102c104660958481101a10bc2a5403581b20e6408c80348a97236c40c8817044f15041ad412b82c20c0c095845f135904ae1a381610606089c41c88ef072e04ac376852589ae192a1cbc0df1695089e0b08303044e0cac4d6814309021ab43f5422782c20c0c4d68227070f22f43c1422789020ca447a8226806b036401a4227885e1f1446d8a2d044e1a744874227843225ac1d287d08387070c11340c98b760b3c21f843d070e0322063c0c7070e249c1cb43df89b625721ccc05b03fe251a1cbc0c715310bde17b88f711de1bec2f383de854f23dc47781eb0de504ae17b8aea806b07fc02d806d006a000c4a3812b03420e641538978846f103420585f283230a9c3154161872e058411b87e701c60644292423782c2205411b84a5865a21ca11bc161072e20543d8834710e2277c3348615149e088414e81db12a608dc43785450b02152c421439782c220541cb84a50fce0bec49a82dd05b6033c06f89ea894b21cc1fcc32d10290e5e0b08865102a1ec40c8887114a61f9c17d88f50b8e1f342a4886f03be0b2c38088428713199413bc6c90a3909a60aa815700e209a43a384c682c309dc252881b0bee05843d28191103218d43ec80e305f6113c22883f906f20e2440b85430a160e5c44c870f0d922d5c28e4397867e0d243f881f513ba132a1c4c0e310360bec1cb8af305be07ec3df83890de51e8e38a87130b9b1a5434485cc8c6b09dc3d288190442129440d816103220b1c31a833f06921fc43d1845106f224dc40b83970e7e1c1440884270de51e8e06e87048c6b17dc44c88b713bd12960b08277032212943ec80e30a4b114417d85250b8e15542f4ca2b05bd129613b819102c217a416387a5103208843d180b10c6a260c28686571146129422ac45505d518d640b89330a9218d451847a384ee1e9440c8221032205842f482c708a20de43d18817126f078c2a1850b0a3a1b1c45186d3094a0bac22a8a108f47113c25684bf13f215ec2ed45e98f4a135c40c80230442277c33286690cd6223c36486890d2a173440685550b8e17a4058812313060f1c1c888168bd311444f18379138d17362338545074a1e8a252c5430a161b4c30e85e90be109de13b84a50f6e1734402c3330efd173613b84a50b9909de2528161100a09dc49b833309a61e0a49bc4d30fd9215e385889884ef06442fd84a5100a05841a38857066209dc453c31b01ed09de2e481f50f76226438786ff10221cac06e844f08a2124426084af1276175c12d85670b1e0dd4036803304ed215e0fa87ec900b1294382834702c212940c8832d0ae6248c40880dd0eae135c2278451098212bc2c783750e9e21242338a86894b058425284d3130a134c45e44a5894a05822f1c31501ed129646188f512fd0506186814106250c5e1988317100905ee14e84a482c305ec3d281610bc617dc2f2881b103223d446d85db0f7e205c2b388a68bc705ec0b083490fe20cfc2f1899b0fb1178e0bd88130bc6206c24d85c902c20d2c1a68731101e042c163833909ae118421786010d760864385861d12d62d9429ac5351031178e0bd816106921fc419f899b0a631f641d1c8f50bba176c3df885f09620cd43c3416182f6204c0c88161103617dc24d84d708c210bc44c86590e1e1c54406889b0d2a1b042aa83a282c305ec40987a5032214c440c85e30fb205840fa87868bc710bc3d282c713be1994334868911b6205c2a1850b0be2178c313453182f61e940c888570a621f640b0c2fb1026171c2aa880d12060582298c4d710ae05ec40980c50f4a206429886571306236c40b485782f61e1c0bd8a4b0bb9062e208873c82f706440bd818b06561e8442b87ae8c9712740c985fb11b216cc325485785f612742fd85c70f6a15242aa87b310ae1ea20c5c17b0efe062c2e6c7b7065a07d43d0418b82f61dfc0bd8a48816f02dc500417b831617340bd833310d505ee199887d09ae17ec1a3853102f5173626b83470bf6173455386750a6221a22e6c14308c2298a0bdc6bb0b9905060bd814090af27ec2e6418b89ae062c3c9819110ae24dc3c1493d85ba0b6c06780df03ee1bb249bc2fb08c21e641a38a8d0e021e3242bc32d0652264c3cd418b926e062c435832d03ea1f920c5c4d7126e06440c5885712790e8e278843d12d6105c1d14857868e17ec29880230d3a1aec0fa87ed09361184217885709e210f42aa84171395062e19688350eaa21740c5887c90af118442b418b88c20d1c2fd8a8d13be) (q (ReplayFast.packedGroup 6 0x21cc1ac80350eea20ac3a48851052e0a6c150819b0dfe175c2b4803d02be0d54040828d037e10140ab403d8e922144310803d0ca609520cdc665022e09ec07e862083330d640108439007221cc16a826f021a1f9c0a18a5705c208242138014822f1994318851f05d900f6415874910a2188410e876b04f62a4428781c70cd1008601083590872043401e87ed070e050c4c2402180420d1c11b402186b200d40cd82f90ebe00f43bd802111ea236c3bb81df0ec100f601e83590872043424d85c90bf600d43b1819908de0d1c558402d8b0a1524297895904f200b41cd403d8042066c119846f0332126c2e481cf0bf60be41a383330662236418d840b09aa03dc17080b101a600f408b862f0c6218cc385889b0c7e1afc2f78371088613dc2af851707d20f4a119c021039e0d6401a83330eba0cc43b0831b01ee09bc0c382e0807b11bc2fd833d046600f4277419b8042012e0e782da80430d6421c810d00720ecc01082f9068e0c52010c359087200e4010804b0f6e04341d98aa10fa615c4197879a80970d6421c8039021a0ecc010804b01ee0c643cd83170fa60b6c16e89ef005e07dc37c404b86b210e401c810d0766008401a877b0bf60d1c237819910ba20d43aa804b093a124c24c879b13de0b6c16e802f01621be419e85910fa60a740cd84ee80970d6421c8039004200d43bd8347106a1d540258359087200e4010803506de1dea1efc33106660b7454282db01a600bc20e4021868e0d6421c810d00720ecc01a83df0042129617c80c8883b2a7447b8a6a87bf11bc24d85fb0b9206645584315804208de2fd84d707ca1c340d0c8b51281012e0cc846f0bf61aec36288a30e1619fc30c84ef009606820cdc46f0cea19e40cd8633009506862fd82a1053608da025c0c10095066e38588a3105a08dc2da82d1059e17bc3028314804300d43af83470041032619981a10eb9008601a80390ef604341d985fb0042215c35d4021806a04343bd8b3506661d7424d87190ed21dbc2fd83df09ae10bc27a84f306620c6c38b870f0e2a066c3b080f70cda226c34a826f087a26344428187004202ac1058a4101921dda0d0c331150a0b740d08760880b1d1c47643b3868e00d43b1846f03321fb424d85fb0b922ac20d0c26f030d064e0d085d6807300e40c988f5065e1f320f4c83905f22d4c4f84193807226843ca417b9386286c089403b913e0d7a01cc17b032600ec1a3832f007202c450e403d8cfa1b040cc846f0bf607a401e4039833211bc2fd82dd05f200e41cb829d067a0d7c33c867d0c661b0408880fd133a00f201cc2dd05f20e5c4ce8038846f08dc416827b0b6a2cfa01cc1990bf611bc14e835f0cf218cc01c80ff0cb90e5e524877e807311bc1cb8199007203042fd829d06be19d433b867911461c2c44d864d046e043c310837104f500ee1a3803a867b066450482a1046b18cc5ba40d38efe1e7c13780d301ca1b6201dc10d02f6064c4ce803b08de06642fd80f70b9e2ac20f4c5fb09b60f7c46c86bd1136261a01dc2350076287201ec46f09ee26d433a86770cf21c2c44d863303d100ee0cc846f01620b7417c839700720cf41508588807300ec01c803d0a4d0e5e0cc85fb09b60f7c07e88d90d7616d4338433d81620b7417c83070bf60dbc35d870b046e0cf42c4436f833211bc2fd88b8867b02f42e8829b0c4a19bc19e4235833217ec1af867d0d8211bc45c41e988de1ad411b81170886182c1b781e8821f087c11a810f05d909ee548882c83d30ecc0f441ed8a8e25920f4c41d0d361a64340861f0b9629720ecc28f0b3d064e0bd810d0fce07643c180bd08de064a0ecc10d117905ee01a810d0ec61dd41a3820f0eba2cd40bd875f05f214920bdcb350eea083c3ae817b0162064e2fd840482f71dd43bc820f0eba064c46d8777068e17ec2a1817b02c904c60f982030ded043601a81310ece2054409827b072e206c0e787050ae61cfc13783370e62202440782d3094a1e9447583450a6a205c0ec81e9021a159c2b4827304f21c6c03684850de602a40f6410d8b9217dc08645358aae1a92252c1cf0e7e078c4558816872f00d440a876701860bde276898084f70e8c098c27b11f209ec09884a485ab0ccc3ca4131868e09ec17b832902620b541f24131865a21743aa85fb018604c44c043158b321a42025c04b022d0bde01a82a7865a1dea098c0c3033211bc46680fd058e04c2151c0ff031509ee1958329115a264a107c8ff0bba176c2588577123d0836194816591ea1d82098c3470cae197c32d88a30c6e19e4173811706be09ec4a282310545019e2d985cb0865016e10782e2806b005c02d8161006a04c2031c00700cd00d602d8815094a018c0b08b0100b6058401a81318fce04ae1818839072e04664778014806b016c0b08815006a0c543ff4035890200d2033c5510606019a01ac81506560ca401a87950c121f3201ac5d106560ca418a87950f9a1ffc2c88015041a00d202dc05b00c7058423d8b0080b7016c0b0806305ee1f92031c05b10260464470405b82c20c0c02d8063054e1f62031c46102c2046402d8131058e206c24d85c90bee0c0c08588330e7e04ac031855b1212245401185b0825710bc26b8731101e20341d58a7b025605921ccc26f0de506862a5870282630b1c40d849b0b9217dc398880f0216) (ReplayFast.packedGroup 6 0xbe408b884680cf008400080710872019c2ab8023049a0a943ef847d084a066c1e1891316510a962328aab08fa23ec07f878d031a02f4088863111362b5a126c54108e210bc1ad41178ab62622033c021000201c41c1824c8003000403387e9065a21e2033c0710002045c43c4001800221f40108071054a10bc1c1877b09d2142c1a382c700ce0742152c3830ef611943f682f9131621f4424837707f61aac0e7889b143e0b7a000c32d00021fac0388117845a013617c83de80030ca42e480710aae0084116850b022e1f6c3948347085e07441988969059e0b4402680011451045e19480710aae00841c182f913160ccc08b878d10722d4c4f786b8822f15041fd8a93039e086c152404d856a1ca43ed850b045a10e4011842f03a20b3c16880010fbe10941e1819b0b5e162c594400188ca15041fd8117009a0002194c02100e20e0c194835f865a1d8a194c3830949019e1638347153e0b1c061846512fa0cac332889b00cd041e4808308812b118c4b0407180e2236c04a802100e2041c09787a0820f041c0858021065201c2083c095004201c43af812f0f420bec47781f505b61dfc1978038812b01c446d8021012a10e40838254867b04bc0104095804201c4097807108722b1c04a43178b1a024a04ac095021600840388439067a0c5c3ef434f80220024431433d804201c419e87e906fe151c23888fb0f0602f44ad863111361b2422189170d050cf6085832988720c5e47d88f50bba176c1fe84a90aee00440048013042603bc170417d8972178204ac02100e204bc0388439012a2b1c038817d0fd607d43cc832f0c5905f62e8817d108a216c145c29d15b62a3a0bec2210042151418a837f02fa23d414543158bb617741fe857709522472145c47f0f760bec145409580e210e43b183150a92160404a852a862b01c447a87610eda1ddc2a3837f02fa1de2126c5db0bba0ff42bb84a9123d05f6285829d03be17b44a9412f86560ca435840af8f76176c2ee83fd0afe12a44ff4071804201c4057877b0f6e0954093c84902372c2c43e40af80e21d5c3db8021087211fc18a812f13161554212810700460f2412681230236049c537850709161394194858314a205f43e9852b015e2aa2097c02100e21edc18a847f085e13a44248463068e0b1c18b88790a9221f42a289df04420e9454686650cd22a54497889b0c82165c07c832b065210cc3cd8587016206bc0978a82862f01c401087b7062a212443e834708c610ec546431588fe1fb417d8ab9131621e443e884904420a2e1658b59015101c61968070843b0f6c14541bf82160952083c023084a11f42aa898b07860f240938b29139a29ba038c021037e1e8410e833106360ccc07b877f062a094c069807109c600e409e8107015d0c563bf80710956123a038c77f0f3e094c0698071007108760fa8804836706cc3e441bf843a042c0108255043a06fc18380210a920cc418d833301ee08cc58588a90f8906fe10e81bf060f1fac58587de837f0d1c0df407184162da4038858e837f06fc134c73910ed06fe19985c9004210e42918331063603dc119850b04d220f440f873b044203fc217846505da1994334866b0cda1b7c31386890d2a110416782d10be2283c1c281be84d311c402b811684671e6411987d0822f0dfc21783a5076e1a1c44d86c9022d087610e8021060e09a43b1430780422ae416ac549066222a43b042a18b7214ea134c26912d10876010821d0ec60a6e19887bb04d31cac1998aa30f0609bc0d780cd04d212ac25d820b13fe1bc412d806d0e3e055409c82aa843b008410e898b05f609560118340843b0084198831b066603dc10e8523053607d412a429b8ef21db43b0875d0a1608841bf826f030e0b840e7890c84a7034c170421d8f2e1f3c137825305c2082410e86e884f71dc40ac426984de05740ab806d02761bc212ac7830f020bec49e42378276082c0ab421d80160872119c26f11fa18a417082090dde087609d820b16d2055c03587c8841712ac25d858e83e727bc0f4c03905b5071e2d685af0aee167a0dfc60f0b2e137434b41a58a9a2b02066c0cd12e1066e2ac88e6833310bc231840e82b7023c14a85ac822f175418440a98a820d3a01ec77f04061bb201dc50b0a86288a01cc03903fa07cc10186c280731e7c10481f70db10086010803b0f620d6421c810d0fce00f443981a5007100f6010803b0f620d6421c810d0fce07a416a403b804200ec01e81df10de0cc446d8872807b00843e6803d11ea21ca01ec02106b210e408687e70076073c16a8143007a295c170403d80420b543e6826f114d00ee1ac8439004200e443988a706b2008421c803910e60cc41ac8439021a00843f380350eea0d1c01c887305aa050c2fc87cd04de295c1708209002a04ec134818501fe02a40878491007a00ea087c13b02b602ba054c359006a10e459a403b8076044408b86e70c5d00f621c802106b200e401a887305aa1f3408687e7028609bc52b82e10412005409d8269030a2cd41ac803500421dd40608347087200e443982d50f9a09bc08687e70286295c1708209002a02a4105886f0b9217e44158749033200f41af86750cee19e4451870b0dfe19344e985ef0bae043c4a985690ada167434786e30dc212243028a910a1e18ea01ec7cd04de005409d80a9060e))))) (q (q (q (ReplayFast.packedGroup 6 0x45c17c812f06bd047e0008347014a042c069836f0bf2172408f840f166a0be441c8b3b03de0b7208fc04d014a042c19681a081a7034c08f85dd0bb612b42bb8415065e281204fc4790a9e027a069c0a5023e034c0df82350bf6000426b8347154a0f72162c7d104de163c377411f823e06fc16280a4823f029408f81bf065a1f9c18cc469075d0a8623c854f0046027e1c883c70786027c03280271215047e08f8319014a0a84162c8730f6e21f42fd846904420d1c07f841105d90a86052810b0bf2172418d833301ee0d1c07f82a108d20b12150c2a10f29047e052810b06de17e42e480010f5e0d1c07f8319166a08d426b811e881f0d64086835e87df012436483d3942e0f1a1b7c00110d506fe05281bf00990816102829286330294085818d009906861af818d93160be412a40af882225f40d08ace809b013446d80af06320d1c02680a507a60dbc21c82a7080a06342fd83ef0f29063607f82a3031a1e52202c783065e14e21e9c31907a601321f7c0ff031902be02680af06320be455588d105b90c6618c83ef009906360c680bb11990fbe1ac800107de04bc3f24319863202bc052810b09062aaa18cc0af05f20134000840501ee23ec18c8792880b0b6c16e85dd07fa176c2f384a9015a0044201c563062502be1a3804d015e02921f7c10d0fc90fa65858798846b000443240af815e10e4559836f054e0ff42ed85dd144215dc25680210022002451b8013140a17ec35c805701fe0a7411a43df8b0228c42e384450a510f4e23a884e875f17242fc834701fe0b1626b82c516610dbe235846910850cae4218b0b10e10a6e58587c481a700043d7404d814a034c1b7804d075e2122026c36f01a601342f1847506b20cac3cd875705361cfa132c265089d0ebe43984730bf60d1c15143ad81ce05721b7c32d01a50c1e2c585ae84a703540738014824f15ac3e940d381a61fb402681270f6e0be416e883904a5049e0698127014908d611a811484a722fc07586f884632c2c43b40d3809a029418d80f704620ccc2fc810b01a61f7c4b4878308d60d1c07f82530fce135c06682c5882222d4567425384de1cac23a828481a70ccc19883df05f21dfc069825309be00e2118c31b01ee013411880a4853709bc14242338cf62d1a118c307066617242fc810b04660a6c15084d708d20d1c07f811f823e10441ee823105d90a8645780e906b224d41378209021e005214dc78d0f2a015c08f423386660cc423a829b161608ca14dc7f90f190a1625b88c504cb113433d80d506e901361ac804d000223e20b2c4210b16100a08fc34701fe0dba064cb0b108101360648001045a1f94026886a81930294057c00110821ebc5858868806700cc1ba40a586b205941c98165075a02bc1ac8035041a03240b283ad015e02941ac803504921c12052c7eb06b200d4052820d0fd902961ac80350f420b542fc85c911be15241a38221043a047c25389ff0aea14ac49c87df0a8a0e9414d85950b5215942d380a5050a0994162429b95ee17ba08fc2210e5e113c3ef811f0a8a0e9428184d113a61c5c389866d0d120a82057c29b019205941d680af06b200d416a832b025e2a5c3cd429b819205941d6832d015f0d6416a87e9006a0a6c3f684b5015e0c0c08b860c815f0d6401a829b0fda1fac1ac80350f4202bc44b829d0ace2a3a14dc38305350eb60b283af07590ece46d886a875f00041ac8035065a04bc43543ad81920d7e00087e485ab11fc01a420d896a28c20b2c0c90ec60d7c106877a8263035407386f68193000409880c88203142c080895482630bec3b982fb02621dec107875d065e0592098c2fb02620d6419883330ec21d74074880706361d9417082090dee043e087828b898212bc2c7413185f60b5423a82fb05f204c412a8a2b05c104c617d80e906661d72064c0c902620d640fac03508f6038c55c898b0bd104c600080c906b200d409883830f5d04c61ac8035026221ac4348ab910ce0a2c270413183ea0ccc3c940c980021dcc064875f05b60b7406b8130819303243bc43ab81d22652064c0c90ef60eac2e385490eee0a2c0b243ab88ea1dd41a3845f08f21db426b8a8c87270e0c01a430b81d6035c37b42e98ada14620b4c13b061603cc017878a82cf1c2c451816902ce2504174425984b205021b7c5fb06dd081e2a089a680c7081c031438588c225ca1b9c46112d50806100853486df11a4581435b88ce0eaa19ec37307dd0ca623089aa862b15041c942a7918627b2152c5430be106962a283ac80c301844fa40cd8bee2262038cb510c8500b606d80cc804312d41d74001804201c400081a500ce00b419e87ea805b00b40d283590e9506960008071004210e401182a71232069410382a4854f0084000802300e20e0c01682a7062a0ca4424847d1316066c491824311550ca6196802c862b0b1c1a3897d14da0dda016c0710002154428a80210872008c033802d149a24640d289c1054b08741cd847d1316090c0cd402d80e200840008067004600b43ef847d1316066c12188ab12d100b601080710002019c3f683330f0610e41d48969056a0804016406785f2045c3ee40018042000418a8021000204bc010800100e2019c152838306b61d8c07f838708e20ca21adc3831556117c3bc88fb01fe1e64194c18d017a2b244b042a58fd6) (ReplayFast.packedGroup 6 0xf0c024837901fe10bc53940258ece171c398880f1012205401280310fb20be400b87a51032008c26b822101fe11a41e383c906f2105c02e88130e1a1acc35586190cda226c32e82eb04c2291c16780b511e101761bc846909ae20643d2800f065e113c40b84910a16150c02e881b0bee13c435e835104ed0176571885f0bb500c62e382d3021a005c18280310746206a018c767102a17dc19c89fd066e1e1c3f887bf11d6043a012c09d006200943ec85c7001e0194122810d08a2113c1dd89b315c612bc40d83390f0d00c601285c700ba0c12012c5c7001e0be404e8065004e0b82007c025001e20342aa80310b8e019c3ec8109031a0be400b8767102a008c0728065013b027404084291149039607f84d701620f1c07280e908961e1c2ee818f14be206c31985f70942047e35f80a481cb11a4409811f11e5019e007880d0aaa00c42e380670ece048c01188e70069019e033810b05a600c4007880d004a1ccc212816501ca03cc07880ad01b2082c0d9850882cb0e8c2b9411f885e250c355889b131a236c40d4031801e2034240876708f2204c23e881508be02c4018869d043220c43864031885e2634534899d1035003e0188165102e15240c580350ece003c2e3881916161e9417c811f0fb1003e007835f102d062e01880350062059440b83a90316152453c418b8062059440b810d0fb215241d4802505b2202a0b2c031102a02c408f87d902121d9c239824301fe204c074878714be18bc10c8017047a206208fc03100cf03940864031816200c440b806702120e0c3ec87a501ae2062033c11f00ce204c018838d102d047e1d480250062019c1cf87d901e603c405683a30ae6036410581650b1e186c24783130306095c1aa40e5804a0e8c2b9870501b203541cc40d987461cfa033c031102e20642a0847503ea003c3b383a9004a0cc4549855705f2086c3ec884f00ce0ad439f40679126092a018c0311026003c10688ab0e7e1f640848067066100c601880670fb20e8c100873e80631e94018810906ba1d9a018c7a508c610bc21c8549075200940588731101e20243ec82c710320e942a28221125e041400b8ac71016206c10e81cf0b92045c4c0864f0b0a15d432b865f0f7e27e430e861705320a7c2428511023d00960178031004a2af440b402b80ce1cfc3ec4025804a0e443ec4025804a00c4072881507262034128802b005e1ccc39f85730e0a03640738767102628d43d2818b068a06442bc8009027a07c21c9c47d072509461288530872715541e54251805e00c4128839181ca2054075881302120634406838d8162090e0848767012a1a7410c8377103103960588243021203ac072876710261e1c24e82848487090c298881a86df297c3c34251902e24cc2a4852e84871744121881301d6039c38287d88487090c08480e50ece07fc3c342438fb213a421c810d821a2072108c549134507fe1218140821f09bc087821103fe1bca0c5c26311d60942060c49b0b92135c217806101fe2a2c386834d0696065c35986ab0c4219b444d8a670182062a1afc44915790cbe55a87a502121d9c150832e86bb2c2c40c4351839e0b820fac9ad0661042617d835103ea204a014c02902110d4601a8ab9006a0bec40b8351039e0b7c05888190706262c3d2880d044202a21a8c81908fe0b2c4c5880c868f09bc3b0433d89ae1172199c5dd04f712b4498421784b60aa413a42158fea095c1a8421184de043c07386f283e312ac13d4141817a297a076c0c30176204c261878681af0e94286400f81ae1f640a0802f001e084410a8b2501da1c14137857281db2acc01a88c301d9003e1c9814101ae00bc199800f03e2085a199c81d0ece035c3ec802f039e1bcc0e580b11302195c45180ff1112248419f830d0fe1050646d814083e3035c3ec802f03e21bcc05680d50e0a1a4c189826b0bbe12b425f871a819702b4065414181ae1f6401787050e7e03540fc86f281af00bc06b86f303ee072c3df80d701d2050419985dd10350cce19d878682830ccc3f8874702810cce191878686631e943b38255065f1d6440c432d896a1132087c0d5021d04260848132863711e4228431986ba0672183c4ad146d07fe0ff806d04a20d14183857900110c1e25784d88577142c20d422b852208aa149c0ff11990a1658d8a5e848718c444d8241817a2c9a11ac86f108628d43d841ef8aee280a0e6c4b9136d071621182bb060d06fe232803f143628ba0b5c16302d5068604a8ae10331062e05a8a910316189a05fc54313ae077c05f86d083371024578418b838a0baa097c03d002d047e1f688ca815f02bc19e851d1372146208bcaaf0a5502be24b8430814b11a445c406181fe11a4057403d807a045c03080a5023e17ec1a388c30316101208fc11700c2034e2ff804d8042177201ec04d022e018423c80d3045a0be441c88bf07560b6c01c832f0079018608b80a500c2047c09785fb068e0c643f6818b81fe11a40c5412f90e60cb43f3411f81a608b417c8839117e0b6c101803906621be2030c04d022e11e401180d30ab601842a982930486171a030c117009a11e401180d30ab610944c5819b00c20f0c020805d04820914121838d0b5e16b42b0859f0b260a3c0e682850801045e052810b068e03fc08f8117046a2cd42fd80af89ae02ba08bc04d01a6)) (q (ReplayFast.packedGroup 6 0x1f44401826f024a051e035806d0f5a109c37741258ea620642c282b9042e09d40ec8a0c821b1fd410a8257029609d2074c4c31461036e25884c5032a176a012c025014304bc40c402585ea0092034c081011206f2012c02510ee0284434818b00d20494012818b10ee051c4b1887d06761f42050cac5117e0ec4050402580d2043407f887101b61f4408580e90ea60634423883f004a21a40c887b50a4621fc0a381df00ae0b7443e80b10ade209411f8803052e27643d6402580d20434438810b031a211c06d87d106fe054443e856f12ee0b740e780b1012a1a8c44e85210a7e00942914151821a21c40a3c1cd0bba176c2548194821b01a4086887d0bba176c1fe8577110612c425687990247070c434410d80d203a419f887f0bee018206dc0db10d20434091887d01d201a43a98125131e1eb41938802824701a406d8869021a048c092c1c110e1048e0be85dd0bb612a42bf8882821f0b7416d835302a2100c0a340db917e043c4fb80a182aa0b8a034c75301d21de409187d100d202840d68067032e1e62034cb1302d6267c3a980e902461f441b587fb05860d4c0bf8803016a01a409680db06461e62034c069024a26c20b5c8f703d61bba091cb1313ee043c091410d821a1e62074c75302d606cc3bc80e910d20d943a9836305621fd43cc81c389d20706519869f028106ce1b28753125206be158836281d30b7445f80eb01d21bbc3cc89f705b61f440e5830d032f0c8c401416b82d621c20cac5771105064645f88f70dde080c07582e2831721dc3cc82db13de0ec208fc6a1023d05ae1b1836505621f8a0aac0eb0ddd048e17180df0ddd043e10481f70ddd04364f789f70c5228e437740d590fa0cdc19c83210e961f443cc8803036a12dc137810d0dde035411b410d80da0eb2012c025133101ee10a815880b300f443f40258c922cda00dc0ff01860b1c34e86a711460864330861911120bac4e182d7022604440b5827f13b6006c048805900f60e94323802481c30b242e7861c80cf0dac1b181b70f5900a6180806700261ebc4cf88410052219c2a488690c92005c432821d0442135c08b87a30b02033443540298f5e21a4014830110d221b44cf884104fa1b5436b86c90e220dac0dc8865019a21ac47a85db0f9603762b3803a80530b0c15888e5034e057c04282b90f960a5c3d7886d0602267c42083650f5a05fc3fe8029016b2cac59640298b9e088428581df0a8e1d14413884d08be11fc432810909ae0e9413e82ef016a075c36e86db0206166c328868b047201545914013860211ec2e385490aaa0014071830108f6171c2a4855501ba004c3f58799005223d4068c3350fa1004e180847b002e171c2a4855501ba0014087844d01a20384058853f0246142c0aa86f10fbe1e841d2827d0daa1b6c3648695002604343f681b914ea29dc3dd401383821f8439484b511ea12fc25687e70f76004c23381df0aba0cf44df810306fa14720aac155021a23d40c5877f066a1e7a0c5c0d70f1a0cd43e24155909e129c0aa884901ae1eda0aac339066e279437682590f01048e3d988450fd21e5c11089df021221bc427833910f1043e07080b1073a112c48983f3129a00a408688790fd20ce43cb410d821a21243db80d70fd9043608683390efe035c3c6410d8fce1f7c3d0827d11760332014c87d0fd60ce43cc400596ba114400280288213135c33485cd0cd5037606e81ad1249019e180892b057e155c1c18b4100cd03661fb8b4d0b5a0da4448842c816b28ec2fa406786c60dac4948295169900261f38013001200441ba844c804b08bc0e1400f801e00943d288190b8202d2018c50b06fe151c2f686a8804b003c18185570b860092015c053032e0452007c02b001e1d9a015c0310aae0b542e3400f801e1f6416380d9101a00c42ab85c708be042c07f80671026120c084881b085e005c2e48819074a2d8c2858817040200aa084c00f0a61019e07f800f0fb20b1c06c880d0062155c2e3845f08ea205440e881909ae0e9422e86b3043222cc30c866d0e222224175834b069a019c40d88c30f0e039605d8a5e80cf155c398880f10122d9403385330b2e125424f82291195003e00782dc81b300c42ab85c7001e262c23c810d01ca1f62018c12310321e9440681550062152440b80d90f4a1f640f185451616088413e8767021e1b7206cc10901b105562df815482cb15145b389af0475055640c80b50f49048e40c87a50aaa02d2087c2c70cc219b4328898105d60a1c11d40c18bee0302076c42f032a050205ac0b50fb200c400780e58b860b7205ac0b500620b5440680d996161d9a05ac03108f211f40864031804a00c408487d9001e1ccc1d185730e0a036413781af046e1bcc036815d02aa12ec255813913f21c6c15587f2806300d4012c5c7001e1d9c012880d006220542398017103203fc26b83a516160cf43d286b304320be430c87d9021a113c24880671036130c076836e80cf17dc2e489a5056a0362018c4e9004a20343b385c7001e1cc4407881908d603fc19882f90fb20b1c018881301860ddc41086b3044a18643368113022222241d1883300a6058c0cf40319182231438240258b8e003c01284250062008c12a83c9089e09143c2405d8a16150c31187c28063204c3b38465004a06343ec88130ece030c21280230792) (q (ReplayFast.packedGroup 6 0x2b1400a805b009a1f9c06f811881c300dc187404d809a2194070800110e90386026887310ea219446d881501c21dd4061874910a22cd40a340e18bba03840c8c12310850386437849103221f3418080f101ee10bc1bf8463087a1a74070850b0049064621781e70246210c231820700490136439804d16fa1f3446183350f29063640a82f505fe1f9c4c187b083170e944e18b61061105fe10c86d316a905f611080ff02dd03c60b58067034e021a001c00301e10526001814882d7000c0b5415b800606320abc00302f904e6001815a826f000c0ab40d980060362086c003021901ee001807a826b000c10b412d80060852019c0030065019e0018066824b000c1324121800608ca07ac0031251020e001808281b7000c41140d580060ab2047c0030fe9021e00186cc810b000c1f0407d8006241a038c00307c5011e00182a8808b000c1eb404380060aaa020c0030ff500de00187ac805b000c047400d81762afa005c2f106d5000e0228025000600340058037007a1bcc01680430d7211e402088290de10106001800d001600dc01e86f300861ae409182c70006003400586d9044200b402186b908f2011c02086f7013e03fc37482eb0a16150c0f186650d9215541e9405987120baa021c00d0016000c372800d0016000c01686d90082010c01e86f300b21bdc23d8ac3060200942a4813311a60e9437480b10a1a1bc202cc00d0016000c0bf40378016003400186e4805b0034001800b006e1bdc0168301024900b609b800d0006002c03e8087010a239401b86f7133e1ae436c8041008601643748025005a1bc403880d5025a06b43768339066a1be447486c281ab036c11080b1024203541b540718082000c021800b026a03d4099402d801a000c0058071002a0b4c01686ed093a0e940068003001601c400a846d002e0b7426b80b115c901660068003001601f4043808511ca267c35c805902721bc202cc041001a000c021800b00b21bac04a4139801a002c001842f06fe01c400a846d05a600b4376849d087a1a7436980d184fa009201bc00d0006002c03e8087010a239403880150e6e1d0401b8139002e03b406086ed0df2176c2ee857b01a104e60068003001601f4043808511ca04bc37986d900e2005439b8741006e1ba456f86f1002e030437c88f5042625da038c045001a000c0058137008e01c435c804300821a3437b81390db105fe36c814f9616009209ccb0b0ea504de006800300160496379803d0dc903d60d680f4808b0034001800b008a1bcc01e875a81b715143a940d5858e0a5c15c872703b6193a022c557008a010417f88e281a312c426283e6805b06b4020800d00861cac01682f30259028602b828880b302c4062812d035a1bb2012c0250fa2034443880a100b220643a9847f01a9009601287eb032e00943f58125026e21a406280db0f3104de09280b101420344438847700b220640dc83010c9204e409b8451077a0012092c0d110e2028401287eb024a21a412483350f310496050805910320c04068887108fe049443b89ad02461ed44238095024a21dc01286eb0fd504e605080d110e211dc02c88190602237a06ac30103720d941b5864905661b3415b818302fe141c34683c10169029e14a859e8143028443e80a70f6a016440c82ff004a1fac3a9833906421e640418802814f028443e877901a221c401287eb0ea6035419c8321066e1d2c434879910061f440da813901e212ec2558883058a096c10b82a90afa0d9c13888770f5a009c053863881e30574078807a814302840688871029e2acc434414f81a221c40a78b5104a9053e423877908e200943f580c310b21d440a3c01b15ad04e61378753028d03ce4ab803481e303c40a480ad0272053c07986cd005e27a41b34149829208520b5c36b06ca0adc3d640d1804a1fac068880302d60c7c3cc416b82d6036c43e416b804a1fac0688321100505460d6830106d5034601287eb02a205ac3da812f10321d4c068818b108e06340c8819514fe1f441808779146a21a44618197866e21f20cac12f10321d4c068818d06020cfc068887f02d61ed40c5884702a200943f5877908e628d443488c310fa17dc15141918ea604bc40c80d102d61ed40c58847004a1fac0a881ad0fea068c3bc8a3510d2230c43e825d066e1f4410a8257027a052c1408882831b05f40d887f50f5a06ba0bec36502fa0daa0c5c12f1032063412e812f10321d4c068818b0f5a063415883670aaa036c0c885af0b52107c1478883027a0c420c8c87d01a2054428a812f10321d4c0c88593110604f410a4191804a1fac2c583370fa1063609788190ea603440c587ad011e04e4187418b81020b0c2148555114905f616187ac82470c044cf40d18f32048c01287eb025e206415c80d082471e6401287eb02a205ac3da81e3025e20643a9812306c6019c19f8779058e02ec16b865711462222091c17d0ef200943f5833910fa17741fe85db0aee220c256812282fb04bc180881882d704bc40c84e90ea603620adc2fd00cd036e06d85dc82af156415f836306d6055c0e4822b049d055e0bb809b077e056a06cc2bf0aae0bfc2e3863d06c6055c0bb87ad011e0a4414a82af0b5a0efc06c4157810222520aac28b02ad054643b8125824a236c43e4125825e206401287eb0ea60ce419b83210f32) (ReplayFast.packedGroup 6 0xbd4407416982ea05a40dd400191b606340008555107a119c0d74001831a009400087e1035e117c23485c705f61dba0d7c025031a06bc42a850b006a1b6c34a81f5109a00043f0840b0812117407f876f05f611ec0718701000907d6205840908c22bc20d7c02500021f8446d88550a82150c41e87ab05f22aac0978137101d06360c6812f101e009400087e105ea06bc3b781390356171c00385a506d507c63d587dd14a906be01280010fc2203c17a840b08120b742ee80b109220084426846515c90636430802500021f8401e880f05ea17740d8818d035e13920b1c163063102862a280a0805711cc01541eb895e123a0dec4e90379079e27484ca83b313a426341d789d2120a0e6c4e90859072627483a6838713a426440078a0e001a0e0c505000d06ee28080068373142400341b58376001a0d4c1a9000d06ce2558006836312a400341ad89f6001a0d5c1b9000d069627e8006833713fc00341978856001a0cac425000d063627c800682eb108400341698966001a0b2c4bb000d058625c800682bb12dc0034151897a001a09cc47f000d04ce23a8006815b06d4003405d857e04e202dc5f710c1016623e8006809b0094000c001009a01643d5830300ba21542a880ad00b6203a02ec04d00b21eac18180010aae017440780ad815a171a02ec383000e155c181899f158620f44818133109901660268001081a1024430803d101e0c0402c885500ba15bc3e3832101f303c407b4059809a218401e880f0602000402c883d0a8a103420480f90e261a2406b40f9881610345b28ab7000d03ce0998854815b102c204840708be11ec23f884d000e126c21785fd15e901660268555015a016400340ad8aaa013427480f2809b00043b7804d000e102c2068409002e2d9423480ff0e2a1a5419e404d8ede0134000840b0812117c23a847d109a20f409780c3015a203c57287ab09460bfc3c7832100d3020c07b404d809a1dbc205840d00d22d444cc8551107a14fc15d885480d31dbc01187ab16160d0441e404d901e00f443040018002013441e806908d61dba034c06901f2016600b864900b103e6034804d107a000422f885d01f2118c42640f9896a0cb415e860c80d3013441e800108ce001a026c04d0aaa005c4ab8059807a203a026c00108be21743b785550b8e005c01e880f08ca0bfc42687ab0542016442a400190ba102c2048069109a00043d5804d12561dbc097880f05fe2d4400382c7153e0ca419f80d50f1d013642e8069109a00043d5883d026621542a880f9025e203c17f85c70906246c02687c68267103420484070a1615041bf8aee81f32174034884d00021eac02d801481b3142c2a0803480b7154432480d88003102c204819b000220f4443805a8003102c0cd86af0d121aac44d842f0002203c07c876f133a1cd207cc40d0812255c29f80d7844214f2000c001002d01a642e8ab3002a01a423d84790ede20f405680d90f5502b62058409080e015c2a283b90d0a086436984570b6e00d2034cb110f56016402dc8db10a90166206840915b60172026c337066a217447d878e806b10242068536802b04bc0074007804a001c01a805b002a0a8400b812302c100560038549006a016c3d88017007a20541958ac30ee9001e01a805b0f62013443780151086016400387e703c608840d280f9161605943ba804908f604cc18083f880b305740588015108621bc02d80d70f610056437850b00b61ec42a1804d006a001c00b855508f21f9c2e4803d0b8e078c40a801506020b1c11080b10eea0c6c07f837900b1011e0238270806b01a40ba80350f2a02b415c815080d30094056817510ca1dd4097881505721e5402d87b1009a174400387e7018606540cb87ff02d2056c1b3833f00d2277c2678665014e223c2d4818d12dd065e00387e7064201320bac17502b9065602d85550a9208d20c8c1e302f905d619c804c82ab04ec0aa4169815a0434096858b0af205d202dc05b01b22052056c0ad02bb001c3f340198a1600645b8412b84be01c2065c2fd035a0da2056c04d066e1f32034c795006e01ac13781b102ba01ec52b81ab04a605a200ac50b058e08844c1850d0cae228c22a861c800f01a43ba812b0f620bec47780ad002a001c01240ad80d21dd417d80df05b9001e034877505f6267c00380ad10c9001e00382fb01c611ec16f81fb16b902b6034877505f6267c4218007009a1d244158851087202b4437854903f6202a056c46304420e942a2850b04fa221c18a80a906fe1b542b6845b11361b241f580ae80d304bc40a82f505b604bc40a82f503221f3410482dd13ee00540568195021629dc15c806906c605dc01680a306ae032c05385ab04d60c4a0cac2f513ee27bc4ba8976832304bc40a82f5009a0cec1928795028f056c07b404d809a205402dc03d10e90136012814700b621bc285804d0fce21cc09587b10a860bd446987a70bb621940588567132206420a3c04d0fce0bd43ba8147032a2aac3d841958e020caa0a3c87311b601343f38775032e06cc0e087b110ca21bc0ca8491028e1e5405e8a690d3a1b4c10c88a310ea009407f870d054a17ac13041c185ea04da0d9c197090506be0c18364832f065443980218bfe00820cac5dd10e5051e43985dd10e6131425885ff111504660d3804080b701343f382f31626)))) (q (q (ReplayFast.packedGroup 6 0x1b4c0bf8641137e14ec08183b5076e144c2888419009e07d2054c42f0f8a1f3c5168a8904f9007e3e980050f961d8402e879f006a009411087c10e4a0c0409185c70f8a152400b8463074a1f3c44380a9062a0b2c0cc89c3003e02ac2b6856903aa13740fa40058ec201743cf847b040600942aa85490f8a1f3c11c87bf0602001407183a5016214343dd4203958600d202ec55700b9022e010860c80bb0094181820301161f5401e892b0b8e1efc3e2847b00ba0e943e5842f158e1ef41b987cf059a173c34a850b0b79022e01287d30606080c00b803d0bee172426b87bf12562b0c3e289030f96066415f849b06b6086435d808a847300f43ea41e78b5a16bc2b080a6824b0574092401182c206c400841c18a1615043fb400980e2021402281e70011060e1ec81750382060c27242378ec608d6190877a833b10dc081845882631d943ae83470261051624d869d0d76263404b84f3028a0672119c5dd0bb627740f74097812e13ca117c5bb05ca1162115c577060d044e3b985db0bba15dc13d4097812e13c2048c1110122044a016c1c3035206d40438037005a095c1ff8311091a1332114c30d06260d4c4a7414d829a04b2112c06b01c1085e0f28a06842b0cfc4ef420d804217620d1c1a306a60d9a102c55b00b2171a06dc2f106c60d940d480da813309e41398099025705dc10240c98d120a92013c00d004e204a051c1a9036a00b2013c03d10d9003605182ff0f5e00941108077058e0c043b980c9004e117c07f82eb0cd618dc006879302561f2c19b82a710d504ae436807701460bfc3d780250192009c26b82c704420c043b980ff05d619a434486670e22171409585950cca1b2415c85a90ace16143e1886682570a945b283b310cd009e06480a305fe1ebc012822106021dcc03b80230b8203fc5858841013a10a409583c700920194013852d10ce150c06e412b81460c0417f8025004617043b987af1616210404e886d09ae03fc03b8469058e0884175866b0d2a11642db86650d920de41dd812b072a2714433412b81460094180877305fe1ebc58588410046170404e841f01fe11a403b82c704420bac3358637001a1e4c333871110da23cc09580cd076504ae19f83490ffa186c213830d02561c8a064c02501460bfc3d783010ee6032401185c116162104105c195013b0f0c1e4809d06c1032602c80c8833702b41b340dd858e235c13640a3804a028c014833f06c6028c014833f0082069c1b240a381460cfc03b886d06921ff40ad8793066a1f2c15c83628147028c3d785570b8e04dc05187af0aae171c06e879303ae03be056863c81bb028c3d785570b8e117c3b9807716420a4c0c2863c814701dc3b9886d014615542e3805900c2277c2fb866b10d618dc47a80e50f961e4c0ad831d0ff9028e3b980771082028c433805b83c6016c4ef40a38a92171c0eb822480ef028c2aa88410aae1ebc3f282f5004a01dc1b1833f00522c2c3b940a184420b3405088d505cd01de06e87fd0146152443385570f5e14fc012886d052e0ae43e581df00ed037605185551082155c3d785490fca0bd4012897702b6055c16e81cf005e02c406e82b9008222840d380ee81bb06141b18067006e1dcc0da8b1d11620282051c7e505ea082c10680dd0ffa00dc0ab82c3014616b206ec7e505ea083419f80290416171c06e87af057e16b431e813703ae066a106c7e505ea05cc3fe80dd042a1eba06ec7e505ea21b41a480290ee603fc2e3802504420894130838f0cca17dc364886b11ea236c2ed87cb01ba219a105c7e505ea171c012886d0b2a083410b87af02e61ff41a4802904161dca0b9c15706c605cc0204225840601640648772842f0bd410ac2bf06c508362ca87e505ea171c4368025067e029c01485610ee603fc10587af057e16bc10688410fba075c1d28867032e142c2a080370a6e1ff436e866d124108363f282f5026e171a105c0ff08be2c2c13088410cd6199c02c86950e22135c22c85b30be90816146802c840704e42e3416b82d60d8c0da803683f70acc2d683f7039a028c31e40918122067a060c42f08c610fa000c0010181006e000801a82c700040b140af800202ba0fac0010de90676000819c83bb00040ee41f18002284a0cfc001033d06ee000882c835f00041c5418d8002291a079c00111950366000861081af000431040798002241203bc2cd0692088441d405b91aa0282026c08d05d603fc3b24003800629fc0358036806b04bc3df40018002016c41e40018aaa00d4426842f009a000442e840b081a10240dd801708be172450a404d809a000442e80170bee016c41e807580b21c0202dc025006a2134205840d0812118c0cc805b0d5e1eac344854501ad0136026818d0fc1016e1d4804d0fc200d442680250fba03ca01ac00110ba06bc02d804d0fc206bc1e883cf079a01e403b8075081610342048035107a005c0128467163e2b7406c854503e1038e071847b05f6001201ac04d0fc200d4269876e806b01343f083d1079e0f3403c807700ea042c01a8a55040a0a8201ac025035e11a423c840b081203fc22e86af0d1206ec29f8034835f06bc09981bb009a1f840128aab0f5615540fa82fb01c600120fac83d16161dba0ddc04d0fc2171c0c6c18d002d00d62858034835f04cc02680170a921f842e3818d807a) (q (ReplayFast.packedGroup 6 0x258c16e85cf07fe073c0fe8209016204741d08073078a09d42b3803b0eee1db421782cd003100ee01d87a90f6610bc23282068077174c58c8664807327dc05689ef02a60b8c104803a80130bd44bd82f514fa0ae41b1833f117e134c4fb82630f4e03ac18584470012171c0da816b004a04ac20080f7039e00e405085550d7100260758447001100ee022808503b1007e012801f0ec600ec041855716161e8200fc0830aae1e843f7801f0fd200ec071809308f6117c3f280b9874a221c1b94083803e1fa4285803b0a821fbc01e87d901061d8c07180931586117c3f284d7074a0dfc217837313761abc44384170d121e8429b82bf13a9020e3f7803d0fb200ec00f87e90a82020c58587a105fe2c4415f813315261f9410d89a907f5020e3f7803d0fb2007c3f4850b007615041d484d7161603fc20d87a109ce165417f82bf043616b41fb86450399007e01d87ef007a1f643ed87290a9205c40b9845f028a0bfc01282bf074a007c3b180ff067a1acc30c866d0056248407b80830f06063c52f811501720124127821b020d007e0b887ef007a1f6426b8025043a152401d83a915861f9400f811703321fb42b386ab0b9217dc24d88dc828b05cc22f81710fde00f43ec854900760ea439487a102fa1d8c5618025158e1f9411087ed09ae10bc2e485f70f460664496828304320d340a2417d8f42053c01d41738fde00f43ec854902e600ea0b8c7ef007a1f642a4803b02e205ce58885c70f420c040a7876282e31fbc01d813902661d8c3f280ff004a0ddc35981710cda24843eb410785da041c17541718fde00f43ec817100761aac44d81730fda09043c1817d029e1e820bec2ff010505ce01d85db0bba06c40a88a250f061fa405e809482e31fbc3ed872909ae000438687ed0d6618640a08386807705cc3f6803b0fbe11e43f2842f00b21fbc26b81710ec61c34355889b14320e1a0b9c03b0fbe11e43f281710ec601643f787db0e5200020b8c7df090200ea0b3c211000903f615c80048063015c01840f9897e26da071c139012502d603f81a7030202d2049c7ef004a00f43ec83011622171c3d080930fda038c1a480f70bb6168c03340938fd200f43ec803b04fa1b54364830113ae024c002834901f1038e3f4803b007a1f641808025162223d401487a1000a077c1654093804a005c2e4850b0602171c29f803b0fb61ca458880290f420dfc231842f059609f408081e50daa0b4404940bf853a02fa021c0430e3d00ee01d812f0fb1027e0e2800480771f7c58887a102461d8c2aa87db0e52009400b8023013a03fc20b819508d2135c07e803b0fd20a8404f87e501931acc30c866d0cba038a01dc7db0e5204fc334803b019104fe2a184d708d203fc11082eb04c208bc35986190ca2197410b81079522063201dc5970a86135c23480ff04421f6c39486650cd219ac33386c90c2a18dc34a86c10e22085c32e8459033a10d401d834d031a1794079860309e20fc4522403b937a1fb447a800515b600ea07ec76301fe1e841a5859b04c219a433586890d2a0a9404f87e881c708841758261059e0d2c1a6818d03ba1cb204fc763013e1c343f2409391361b2404940d390ce21e44618796815f230c0068812815706241a680fd02ce136c0b8409385d202ba03ec0ad06d501e60c681ba80cb0d941b181a90081017647781e8806b11bc071400581a602ac3e9805d000a1f2c03287bb006a1e7c11c82f90f7e005c2fb89fd00c203dc19f8172806b1f2c01a80650f760bd403c80d50f89019603287c5020e01e43cf4065800a041c05587d300ba042c2aa84790faa008c2fb8339013a1e044fe8061083e10a43a780f7067e019430d830d084e01f412f8092820f02ac3e9805d000a08e43df82ff002e17dc19c89fd028e1e0203cc0790049038e00d834281a702ac3e9805d000a1f043928001002d02ee1108996815700d405587bb05ea02ec06980d588f21c02069c00510a61774248878100ba1f2c05e828481771f14429878111b61f3c02e8005004a176c2ee85670caa12b43e5810716d902ae16380ab0f02034c17f80d50faa0cfc02e800507ca02ea069c0ab0f02001446d87cf00ba1e7c56f80bb91861f2a055c00511b61f3c02e80bb01561e7c4c1865f0c6e0392055c2ff000a02ec02e818f06b211a4149833f11d60d8a02ec02500ba1f4c2ed8567015604cc3e580590f8a117c02e87d3000a03fc0c580e30f9d02ae00280ff027e159c0be87cf01a61f2c232818b0f8a02ac38040d380ba034c3e9417d80ba1f4c09f80e381c606c42ee413f80ba176c3e940e38af60c5a055c03505fe1e7c17a87bb03c601743e9800502fa034c3e540a98036104a03ccb0b0009017601a805d0f3e0bfc2ab82050f8a01e401285c702661f2c1bb800480f3155c01a82ff0b8e04cc3e580050d56226c12080ef0f010176002814f00ba1f1402c81950f8a08b4002810b0046027202ec005004a155414d401f8602267c56340058ec2007c01280050f9601743cf82210faa00f43df81230bb61f142b38315027d007e3b0801f09021f143e980050f9604e424d845f00ba1e7c3e08725004a08841d285450152013c1bc838106f601e437e80ab0a921f542e489e10a5102ae2fb87d480f30864369817f137e14ec0818078809f15141d28221085e10f434e86a30432) (ReplayFast.packedGroup 6 0x20403f81b7008a055c1ab4029800e15240918301043a2b0c08b8575169216b2009c2bf00e6009c2d680f5025224fa003c0070aae0c0c00b803d001e048c58882bf0272004c02280f5057e2cf4013805f039a0f6c05383f68027001c5888139057e048c2ab830300260da4094893f0105004e0038b1102720afc091855706060a540414007800e048c00a4007800e0054009806701ee02d405488490f6e22041a480290172009205ac87901530c84192808d8012007a033c0150602046403382c3006d004e00a8301011a004c00b833f0692046407b408d802a0c040128007001a240c054887b108a1d3441787b30a8a088426b83a50212066435786410d12015429d853d0a2614442cd808d016a0bbc082810301ae036430181f10702013a05ac01f0012174407b811b0bba043c2ed408d90f6135c194808d028e1e5a054c015001a0c0401280070a4602d400f82c70152033c425842f020203dc0ad80f1066a1e32080c3490b9e0402067c301019d02a629183010f5202a408fc9c90b1102d618080250a46003405a87b90f52135c0d08b59015102d6004800d06020094285890303be10bc2ee85db0922159c28d86cf0c2e2c3a003c01502720c040d585c706d606ac02085a5016a001a08cc3650232019a05cc467017103ae07581a68067152404781a7006614a2083c2db05ba06a454d40e78162211206fc5490aae1eca067c1e3015100d6390875f006a1eda058cb0b0eed02a60e086cf0d161b1c10c837f074a0b2c231842f033204e41da84eb040d0176235842f015101161808136804f079c1b44011947a1a741b84009808a005417a81c30162037c0678009133e1ae2004c009004e004402280b1019e005417a81c3020e061c06f86ed093a1184339836d023e0dfc012804f00b902c608f8045002a0bd40e18107030e002401380b100221d744bb81cf01ce1db44b386a3113a070401240e7820e005417a81c312ee039c3af81cf0012009c0088045030e1d7424e811f01621184217843f0d3a1a8c369889d004a142c2a182a50a3616542b380fd0aaa16a208fc107002a0bd40e1804512ee05fc0a48777019e1ba2083c01505ea005c0088009004e11bc02280b103120614068c4d7085e03fc467408593fa03da038c11f14d101163d380148013069400880d10292052c00a82f50012134c45f8121024e1b94042804500e21bdc4bd845f0b9217dc3c8818f0942135c46c80db867e03f41b140d1825e25dc007407d80fa1dea060c78d01470fa43ae407d96162122008c01102561c04095801505ba02c405180250a16005c0e180db01fa06940b58107001203dc06885cf059a009c0e2876d085e0742008c12b002a070c02c897705ba00bc06086b9002201f442440c182560b74099813900b20302008c1b30022177203ec12b002a03f40b580f7059a01f405180250a16005c2e48133004e04e402c842f018218743b6878d0d3a0902068c1330241028e097800f02560b7409580750256028c06887b3108a036c118877681b706ac0c040d1825605fa060c12f001e009c09580c101a2028c0f9877f036200943db837715c20902051c0e701b605cc1b580a312a20a4412341b1836617740d88161146d071601380950d46227418481c10ace073c07e818901320192068c75f01ce25da060c12b0386009c058814f023a1dec0c3875d0946030434e86d301a205fc3bb412b825e0bd4007400582560012023c047000903ee07d8004801300240024043808600120b5c16b0009026604c80048007000c00240f181e200120aac1550009070e4fb8004821f098c08741b396fa0012086c10d000901ee03d8004826b04d400241a984c62282096c12d0009069e4558004834b23d4002419d84de00120cac4870009062e53f8004831329dc002418194fa00120bfc963000905b60b6800480d701ac002417d84b60012036c06d000905ce159800482e3098c1094159911a00120a9c579000905362c58004829707dc002414984120012073c1fd000901be073806f118d051607f875c82831604106411b8236200209bc0f506d1031605880c50f4e1d8a095cb7d066502260408089037904762ee85ff0362058448f408f8b0a0012023c26f029a023c096814904ae04ec0a580470066114a08dc23310f1045643d803d102d041e19f836281f702b40d9813d044a0562075c1f90009038e07f80c308ca05ea06ec7b7007a206c065c11b013b212423c810b0f6e20d43aa80ff0542009443c80230442077c2a1850b0aaa1c0404e82f5032a007c09f80b781ba0fbc33240a1826605742274063857e024c3bd843900d221242ab84d705fe0e940cc86ab0d5e1b2434480a110f21f74031801f043a0ca41cd80730f36252c2d680a7019502865b38afd0381024e21c80690216075c588406985fe156c49585c70ef6117c23c80ff10d6005c26b89430d6618643368141124201a43cd403b818602dc07d8a70807300e43b985f705fe155c15f8025162211e43b6803b0ec61f743bb854115ba021e2ca80838b5a0fdc039403b80721dcc58884790eda009401d877704020cdc00240738b42073201dc5570bee150419b8add000a16540fd403988720bfc016cb11003304dc0eb400985ea124453e8009004e274401c81c3005a06a40da80a3034a06b407b808706c6009400b828d12ee))) (q (ReplayFast.packedGroup 6 0x2c00c85f7002600c43af84d7025e003c11087a3019a27cc07b815b0eba0cec06d4031825e003c014800b000e005c01c8018805304bc00780250026002c018803f003e0cdc07e8363067e016c097800f004a004c0058017003217dc01f801f066e03f41b5818500520104022877e808304bc007800b003200fc00f833701fa0dac003802906c605dc0de809b0102155c59e403f825e003c01f800d12f6002c00c80410942004c01880250a82005c2fb83a9000e2b742ca804901461dfc2ab80828093002c00c8041094204bc00780130752001c15f80c10efd01060058031001215bc0128013002e00642fb85c90bae1c0c365804b16e100fe012800b0062005c00c85f70b92004c097800f093600fc00f80090ade099a01fc37f093617dc2e480c3066e257c53280fd0d46159c44e81c1039e0dac04c83628063009400b800b003217dc00985c9075204bc00780070062037c2e381d7008225ec01f818f008b128423983a501fe0294309833c808300c406f8017001600642fb85c9002604bc007801f00520ce401fc47307521dfc1d280ff057e020c19e859516dd00a6097800f0032005c00585f7005100c60098007016200c400c80130752001c2a485c703ae002c19b801f12f60cec0604031825e003c2a480130a8a005c00580190bee03f404785a90b2a2b72013c44d0cf60e741ec817502d205e40dc4019801604bc00780a900ca03dc01b81b502ad004e00b800b025e003c009870108f2003403a849b0bee006401380c3064203dc038818502ad009e169812f001e002c2e88007046e0ce407b815b0eb90066097800f00261c0423c800d00ea002c003801f00120064013833b0eb9009e0138000803304bc00780190015000638e87890001009e2fb849b031e02f403840139096002c00985f7000e1db4097800f004e1e34014c15b0109009e19d83390119004e005812f001e004c00cc15b015203da009c12f001e1e34005833b001203f40b589e5003d002e097800f002601d4013884900521e340a18027002601d44248025000e006428a812f001e002c588808b00620032005c027002601d400381431092009400c812f001e04cc0068031057e069401f800b035a1772018c76d0a2a1ea40c8801f020e0022014c0ad02a2181c0328aad03060d3a013c01300ea04bc0078007004e2c440128029005b01f43db4029825e003c0138025003214540098075000e0474045824d0019009e00c8013025e003c0038133001a009c0168029023900b63bd8029817a025434e821906ee0092013c12f001e004c099800d00ea001c0138029005701f4012402980260064003811d004a28d400f800903be00c2013c025025e003c0098027002604bc0078133001a117c00c842f044d009e3cd80ef0f6d00660098075025e003c0038025003215242e3801708be04cc0ca800d158e1dec3aa884900fa1edc1bb83a501fe1f74359801f0c3219b406180e30e7a0444029834d06960cd40cf4019802601d4422802510f200a43cb8019000e02c200cc12f001e009400387770f66037c58882bf040a117c0998845001a03fc1bb83a5017a1acc0bd8619009204441278b3d030a0a441b44013825e003c003801700260064006802711b61ddc23780290f2e063c05e80d08053181c0f785da804f04bc0078019001a005c01280070ef61d5441a846f01fe135c031894301921eda00cc12f001e004c0128017000e00643bd88790eaa20d42a484690b8e11e410e80ff109201f41d287b7067a1f7415f80730d66007c01386190cda1cf40c2802b0222265c0c68b2f0166088a00cc013004a001c01680190052171c380854901cd00a62ee8479002600b400c8025000e12b422281ef005100fe19a801e805316fc29480e680331ecc06f83de8027004c0148019025e003c006802d005f03e42ee822b0bb500b6097800f000e155c58882bf08f2230c07c8073004e02240e34019825e003c012850b0032004c00b87b70aae0afc03484d710921504043841a80530064009812f001e00a404987b6805310e4097800f000e00b40098019002e17742488397017a135c4884019802604bc00780070ef61d7c588802908720062014c0070225004e00b800700261dec01280290eda02e40894029804a150c2858007025e003c107875d034a1c0422f84790ee610bc062849d087e1a8c44e8adb1445004e009801f025e003c01280290e0211e40c8800c805304bc009801f029e21240d283350f1a2b7c0574013829e1454097800f000e00240128029028600bc01f855500260c8c07b403f8b8e11e442488d10f4d00be014812f001e0b4c0768076805304bc007802505a6053c00b802900ee00bc0ad80f706920b341f2402f8e3a1e2409f84d7058100a6004822d002e04bc21c80dd015e03543c64013845a0b6c16e807d035200bc2ee8171039608a2003c015000e152409183011586003401285c7158e117c09c8017043a045c2ba8013005201040af803f0f6e21243aa883514a2151411084d7074a12140cc86af0c821a2402a853d0b36165c06c80f303e20dec027403f800e152409183010b8e04e410e8ac3022e159c0ca801708be003408585f70b92126c2eb86fd0e0e086438586c1007e126c2e485f709ae24b4279809705060cec0b14029800e0c042a48123043a171c09c8029039a) (q (ReplayFast.packedGroup 6 0x62008c00b05ea007c19b8005000210e41ac80af000e002c00782ff01961dea006c00100160bfc00382a1000a03a42a482f5003e0b1c007800900221df43b6877b09ae17242fb8025044204243d1800d0099004600b800100160bfc00382a1000a03a4007802b01fe002c2a48005001e0bd400f80090b9217dc4fe80f7004a02ec3338711001b0cdc047802c800b0004007800b05fe001c00282a101820014005800f05ea007c004800d00220092006c00100160bfc00382a10872003c17a801f004a044c19c807c800b000400582f5003e001c0068013003a0cd40024013801e009400582f5003e0024008c0ff01ca198c05d400d800e002c00782f5003e0bfc3cb8743028a0304001c00b05ea007c000800f0aaa11e4012850b044202ec0118543016d0006007800b05ea007c0048007001a004c001875d00022b7c3cb40018026000c3ce80070eba002400688db00021e6a001c0210012002c17a801f001e003401380c300060bdc0e781db02da03f401b810d06cd000e0068009004e11bc00582f5003e030c00782c70ace000c0df842f15be006c27688f10e6a0b5c1bc8491039e076c2ee816710f1000e0068009004e11bc00582f5003e030c00782c709360cdc00b8003005e17242fb8057146a2324008863f00761d340e981e10cca18c43018a0900f100be004800d0936009c237800b05ea007c061800f058e005c00185c90bee232400885d70c7e078c0e981e10dfa1c2438186650c621d3405586a1141206ec1a581ae804f008400582f5003e003400480070efa00a43bd85c9093617dc19b80270eda1554017856702a605342eb891f0dfa04f4385812d03160cfc066402f81fa04342d7818b085200da013c00700160bd400f80290ef60cdc0018777004e03f4004877d0bee003424d85c90042003c236837f03da19940c98567021a062c10a8024805b03f408685a9139e062a001c0fd0042002c17a80070a92023c08685af0316000c01b83f50852045a013c00b05ea007c00380290ef60cdc17f81cf034e279a010c00700160bd400f80f7004e008411a8029800e083a010c01700160bd400f80f7001200341638020804f001c005800905ea007c0068013058e1d743ce802186920f92009c009000e002c17a801f001a004c00e81ff001a0024003800b05ea007c009801d08de1d5400d8384803b0ce43bd401380160bd400f83350349003e00582ff001e004c46d87b68027002c17a801f0672002c007854900260bd400f801d066e065200ec00b05ea007c19b800b05fe1dfc007854905ea007c047801d064203da00ec0fd008e062c01b806b013e056409a807b095e28da007c00b05ea007c17f80070ebe1ee4004800f001a00743db85f706720cdc03089fd0efe006607e8018803b002c17f800f005e0032007c00b05ea007c17f87b3000e1d7c00480130f52030c00e87b7001e197c30b899d12bd003e00582ff0f6600743db80070ebe0bd400f80c3058e003a00ec00b05fe004c3d4837f000e1d7c17a801f0186002423982c70f720cdc2e485f706721adc07e8a6501521dfc353856701ee198408682d70316073c0b680368027004c2aa800b05fe1c84003875f05ea007c00482a1001a1194061803500360072009c3a900160bd400f82ff000e1d7c3dc8359002610e40108337008a0272010c00b05fe001c3af87b905ea007c00480fd034a1edc2fb833900c227f43bf8019867e03dc02383668027002c17f82f5003e001c004800d0ebe030c163803509da003e08f82d6801300fc009800f003203f4004801f007e001c01085490072023c0758025005a16bc0cb802701520ce401980f7018204ec070402780421524007801901fa023c2d781970012007c003803f004a00e401680a9067203dc020877e804300a40078009003e0064010800d018600fc0df80270f6601743d440278052003c004801f0032008400680c3037e00f4217846506b2009c51a81e3103e06944c082c701fe0f5402186570cbe031c0b780510672228c31b821f03760d34048402784d200a2010c007007e009400781a5005a002400f81330042009c0ae83390efd0086003803f004a003c0d2802d0012007c09980a9067203dc060819d024900660078009007e002c0038304801f005401f800f002715540118012801f009401f801900160bd400f89c906b2003c0148007005a00843d987a907f6011605783350efd0086003800b007e0094007802d00320bd400f89c906b200a40108845066a064405780c08043002c17a801f0052001c2a28057016211ac1d2850b146a289c00683790266008422640439092017443c4041806e066a007c00f004900f643d805d1095003e00c803f00160cdc00f82f5001e045401e87b9044202fa01fc00b05fe005200cc00b000e1524097800f05fe0094011801300720bd400c802c80731524097800f00160bfc01180130b0228c40a08161022d004e00380128053002c003877d007a003c17a801f023a1dec19b800700521dcc005877d007a003c17a801f023a1dec0548339026202843ae40298016001c3be803d001e0bd400f82ff023a1dec21c802901fa02a419c80f70eba068c056818b01f6000c01b816500d600c648f817d008500a6003811d0ef6002c3be803d001e0bd400cc337003d004e02c820a8017009400b80070052) (ReplayFast.packedGroup 2 0x2a005c002800111860024008800f00160bd400f80050286000421c800d01a6078c00380ff000600aa008c005000e00a43bd4009800a004407e80070016002417f82f5003e00040a185f700260c8407b8131033a011c0d1815503921bdc0f5806d00de00c2009c00500220024000806113fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  intro h27 h28 h30 h43 h58 h120 h122 h123 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4059,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R u101 Z1941 101),Z3318⟩,⟨⟨(R u71 Z321 71),(R Z4167 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R u124 Z2269 124),Z3620⟩,⟨(R u43 Z506 43),(R u124 Z1439 124),(R Z2482 u128 128),Z3875⟩,⟨(R u71 Z749 71),Z1727,(R u120 Z2790 120),Z3961⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4080,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z926 27),(R u120 Z2051 120),Z3384⟩,⟨(R u71 Z368 71),Z1199,Z2345,Z3710⟩,⟨Z585,(R u30 Z1507 30),(R Z2567 u58 58),Z3899⟩,⟨Z785,Z1763,(R u120 Z2888 120),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4105,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R Z2141 u58 58),Z3483⟩,⟨Z455,(R u120 Z1227 120),Z2373,Z3762⟩,⟨(R Z647 u69 69),(R u27 Z1554 27),Z2650,Z3919⟩,⟨Z811,Z1863,(R u124 (R u123 Z3087 123) 124),Z4003⟩⟩,⟨⟨⟨Z186,(R Z4130 u127 127),Z186,Z186⟩,(R Z1072 u69 69),(R u43 Z2224 43),Z3570⟩,⟨Z481,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2406,Z3820⟩,⟨(R u7 Z710 7),(R Z1653 u94 94),(R u101 Z2729 101),Z3941⟩,⟨Z878,(R u101 Z1898 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4065,(R u65 Z23 65),(R u65 Z23 65)⟩,Z907,(R u37 (R u7 Z1971 7) 37),Z3323⟩,⟨(R u71 Z330 71),(R u71 Z1163 71),(R u37 Z2287 37),Z3656⟩,⟨(R (R Z545 u91 91) u107 107),(R u30 Z1451 30),(R Z2487 u128 128),Z3879⟩,⟨Z765,Z1734,(R u120 Z2794 120),Z3966⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,(R u120 Z2056 120),Z3390⟩,⟨Z387,Z1210,Z2358,Z3716⟩,⟨Z590,(R u30 Z1511 30),(R (R Z2588 u113 113) u122 122),Z3903⟩,⟨Z794,Z1818,(R (R u120 Z2907 120) u128 128),Z3987⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,Z1018,Z2158,Z3508⟩,⟨Z461,(R u57 Z1242 57),Z2378,Z3776⟩,⟨Z679,(R u27 Z1566 27),(R u124 (R u120 Z2684 120) 124),Z3925⟩,⟨(R u65 Z840 65),Z1869,(R u57 Z3106 57),Z4007⟩⟩,⟨⟨⟨Z190,(R Z4135 u115 115),Z190,Z190⟩,Z1108,(R u43 Z2230 43),Z3577⟩,⟨Z485,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2435,Z3830⟩,⟨(R u7 Z720 7),(R Z1657 u128 128),Z2758,Z3946⟩,⟨Z884,(R u37 Z1906 37),Z3226,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,Z912,(R u101 (R u71 Z1997 71) 101),Z3328⟩,⟨(R u7 Z339 7),(R u71 Z1172 71),Z2329,Z3665⟩,⟨(R Z569 u28 28),(R (R Z1497 u94 94) u125 125),(R u57 Z2499 57),Z3883⟩,⟨Z773,Z1752,Z2799,Z3970⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,Z976,(R u57 Z2070 57),Z3433⟩,⟨Z440,(R u120 Z1217 120),Z2365,Z3722⟩,⟨Z595,(R u30 Z1515 30),Z2600,Z3909⟩,⟨Z798,Z1825,(R u57 Z2923 57),Z3992⟩⟩,⟨⟨⟨Z158,Z4118,Z158,Z158⟩,Z1022,(R (R Z2167 u105 105) u122 122),Z3515⟩,⟨Z470,(R u57 (R u27 Z1251 27) 57),Z2382,Z3783⟩,⟨Z685,Z1581,(R u124 Z2688 124),(R Z3929 u115 115)⟩,⟨Z865,(R u37 Z1880 37),Z3158,(R Z4012 u115 115)⟩⟩,⟨⟨⟨Z293,(R Z4148 u115 115),Z293,Z293⟩,(R Z1123 u94 94),Z2238,Z3610⟩,⟨Z489,Z1431,Z2456,Z3840⟩,⟨Z728,(R u37 (R u1 Z1677 1) 37),Z2772,Z3950⟩,⟨Z891,(R u37 Z1913 37),(R Z3234 u59 59),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4074 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,Z916,Z2022,Z3339⟩,⟨(R u71 Z362 71),Z1183,Z2340,Z3689⟩,⟨Z579,(R u30 Z1503 30),(R Z2562 u58 58),Z3895⟩,⟨Z777,Z1759,Z2821,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4101 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z993,Z2117,Z3439⟩,⟨Z451,(R u120 Z1223 120),Z2369,Z3756⟩,⟨Z628,(R u30 Z1519 30),(R Z2616 u59 59),Z3914⟩,⟨Z803,Z1843,(R u57 Z2927 57),(R Z3998 u127 127)⟩⟩,⟨⟨⟨Z164,(R Z4122 u115 115),Z164,Z164⟩,Z1054,(R (R u43 Z2193 43) u59 59),Z3564⟩,⟨Z477,Z1328,(R u43 Z2389 43),Z3789⟩,⟨(R Z702 u94 94),Z1606,(R u120 Z2692 120),(R Z3937 u127 127)⟩,⟨Z873,(R u101 Z1891 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4019⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4156,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1128 u94 94),(R u124 Z2263 124),Z3616⟩,⟨Z493,(R u124 Z1435 124),Z2465,Z3866⟩,⟨(R u71 Z740 71),Z1712,(R u120 Z2783 120),(R Z3955 u115 115)⟩,⟨Z897,(R u101 Z1936 101),Z3268,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4060 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,Z1957,Z3319⟩,⟨(R u71 Z322 71),(R u7 Z1149 7),(R Z2271 u107 107),Z3632⟩,⟨(R u43 (R u27 Z509 27) 43),(R u124 Z1440 124),(R Z2484 u128 128),Z3876⟩,⟨(R u71 Z751 71),Z1728,(R u120 Z2791 120),Z3962⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z932 27),(R u120 Z2053 120),Z3385⟩,⟨(R u71 Z369 71),(R Z1205 u56 56),Z2348,Z3712⟩,⟨Z586,(R u30 Z1508 30),Z2579,Z3900⟩,⟨Z787,Z1765,(R u120 Z2898 120),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4107,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1010,(R Z2143 u58 58),Z3488⟩,⟨Z456,(R u120 Z1228 120),Z2374,Z3763⟩,⟨Z652,(R u27 Z1558 27),Z2651,Z3920⟩,⟨(R u1 Z814 1),Z1865,(R u124 (R u123 Z3088 123) 124),Z4004⟩⟩,⟨⟨⟨Z187,(R Z4131 u127 127),Z187,Z187⟩,Z1076,(R u43 Z2225 43),Z3572⟩,⟨Z482,(R (R Z1340 u94 94) u122 122),Z2412,Z3821⟩,⟨(R u7 Z713 7),(R (R Z1654 u94 94) u128 128),(R u101 Z2736 101),Z3942⟩,⟨Z879,(R u101 Z1899 101),Z3213,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,(R u37 (R u7 Z1973 7) 37),Z3324⟩,⟨(R u71 Z331 71),(R u71 Z1165 71),(R u101 Z2304 101),Z3658⟩,⟨Z546,Z1487,(R u57 Z2490 57),Z3880⟩,⟨Z768,Z1735,(R u120 Z2795 120),Z3967⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4089,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z969 u91 91) u115 115),(R u120 Z2057 120),Z3412⟩,⟨(R u1 Z389 1),(R u120 Z1212 120),Z2359,Z3718⟩,⟨Z591,(R u30 Z1512 30),(R (R Z2589 u113 113) u122 122),Z3904⟩,⟨Z795,Z1819,(R (R u120 Z2909 120) u128 128),Z3988⟩⟩,⟨⟨⟨Z155,(R Z4113 u127 127),Z155,Z155⟩,Z1019,Z2161,Z3509⟩,⟨Z462,(R u57 Z1245 57),Z2379,Z3778⟩,⟨Z680,(R u27 Z1571 27),(R u120 Z2685 120),Z3926⟩,⟨(R u65 Z843 65),Z1870,(R u57 Z3116 57),Z4008⟩⟩,⟨⟨⟨Z287,Z4138,Z287,Z287⟩,Z1109,(R u43 Z2232 43),Z3578⟩,⟨Z486,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2437,Z3833⟩,⟨(R u7 Z722 7),(R (R Z1658 u94 94) u128 128),Z2760,Z3947⟩,⟨Z885,(R u37 Z1907 37),Z3231,(R Z4029 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4070,(R u65 Z33 65),(R u65 Z33 65)⟩,Z913,(R u101 (R u71 Z1999 71) 101),Z3333⟩,⟨(R u7 Z340 7),(R u71 Z1174 71),Z2330,Z3666⟩,⟨(R Z570 u28 28),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2503 57),Z3884⟩,⟨Z774,Z1753,Z2804,Z3971⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4094 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u57 Z2074 57),Z3434⟩,⟨Z443,Z1219,Z2366,Z3724⟩,⟨Z596,(R u30 Z1516 30),Z2601,Z3910⟩,⟨Z799,Z1831,(R u57 Z2924 57),Z3993⟩⟩,⟨⟨⟨Z159,Z4119,Z159,Z159⟩,Z1028,(R (R Z2168 u105 105) u122 122),Z3519⟩,⟨Z472,Z1288,(R u43 Z2383 43),Z3784⟩,⟨Z691,Z1582,Z2689,(R Z3930 u115 115)⟩,⟨Z866,(R u37 (R Z1888 u5 5) 37),(R u30 Z3168 30),Z4015⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4151,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1124 u94 94),Z2241,Z3613⟩,⟨Z490,Z1432,Z2458,Z3841⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1678 1) 37),(R Z2776 u56 56),Z3951⟩,⟨Z892,(R u101 Z1932 101),(R Z3236 u59 59),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4077,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,Z2029,Z3341⟩,⟨(R u71 Z365 71),Z1187,Z2341,Z3690⟩,⟨Z580,(R u30 Z1504 30),(R Z2563 u58 58),Z3896⟩,⟨Z778,Z1760,Z2824,Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4102 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z994 u28 28),Z2126,Z3467⟩,⟨Z452,(R u120 Z1224 120),Z2370,Z3758⟩,⟨Z631,(R u30 Z1520 30),(R Z2618 u59 59),Z3915⟩,⟨Z804,Z1857,(R u57 Z2928 57),Z3999⟩⟩,⟨⟨⟨Z181,(R Z4123 u115 115),Z181,Z181⟩,Z1058,(R (R u43 Z2194 43) u59 59),Z3566⟩,⟨Z478,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2392,Z3791⟩,⟨(R Z703 u94 94),(R u30 Z1608 30),(R u124 Z2693 124),(R Z3938 u127 127)⟩,⟨Z875,(R u101 Z1892 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4020⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4157 u127 127),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),(R u124 Z2265 124),Z3617⟩,⟨(R u27 Z496 27),(R u124 Z1436 124),Z2474,Z3868⟩,⟨(R u71 Z745 71),Z1723,Z2784,Z3958⟩,⟨Z899,(R u101 Z1937 101),Z3274,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,Z1958,Z3321⟩,⟨(R u71 Z327 71),(R u71 Z1158 71),Z2276,Z3652⟩,⟨(R u43 (R u27 Z512 27) 43),(R Z1441 u91 91),(R Z2485 u128 128),Z3877⟩,⟨Z758,Z1729,(R u120 Z2792 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z935 27),(R u120 Z2054 120),Z3386⟩,⟨(R u71 Z370 71),(R Z1206 u56 56),Z2353,Z3713⟩,⟨Z587,(R u30 Z1509 30),Z2583,Z3901⟩,⟨Z788,(R u43 Z1773 43),(R u120 Z2904 120),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1013,Z2154,Z3495⟩,⟨Z459,Z1229,Z2375,Z3764⟩,⟨(R u30 Z664 30),(R u27 Z1559 27),Z2657,Z3921⟩,⟨(R u1 Z827 1),Z1866,(R u124 Z3098 124),Z4005⟩⟩,⟨⟨⟨Z188,Z4133,Z188,Z188⟩,Z1103,(R u43 Z2227 43),Z3574⟩,⟨Z483,(R u27 Z1353 27),(R (R Z2433 u107 107) u127 127),Z3823⟩,⟨(R u7 Z714 7),(R (R Z1655 u94 94) u128 128),(R (R Z2748 u113 113) u125 125),Z3944⟩,⟨Z880,(R u101 Z1901 101),Z3220,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4067,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,(R u37 (R u7 Z1974 7) 37),Z3325⟩,⟨(R u71 Z332 71),(R u71 Z1169 71),(R u101 Z2311 101),Z3661⟩,⟨Z547,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 Z2493 57),Z3881⟩,⟨Z770,Z1749,Z2796,Z3968⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4090,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,Z2059,Z3417⟩,⟨(R u65 Z418 65),Z1213,Z2361,Z3719⟩,⟨Z593,(R u30 Z1513 30),(R (R Z2591 u113 113) u122 122),Z3907⟩,⟨Z796,Z1822,(R (R u120 Z2910 120) u128 128),Z3989⟩⟩,⟨⟨⟨Z156,Z4114,Z156,Z156⟩,Z1020,(R (R Z2164 u105 105) u122 122),Z3510⟩,⟨Z467,(R u57 (R u27 Z1248 27) 57),Z2380,Z3780⟩,⟨Z682,(R u27 Z1572 27),(R u120 Z2686 120),Z3927⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1873 37),(R u57 Z3117 57),Z4010⟩⟩,⟨⟨⟨Z290,(R Z4139 u127 127),Z290,Z290⟩,Z1115,Z2234,Z3579⟩,⟨Z487,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2439,Z3835⟩,⟨(R u7 Z723 7),Z1659,Z2770,Z3948⟩,⟨Z887,(R u37 Z1910 37),(R Z3232 u59 59),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4072,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z914,(R u101 (R u71 Z2000 71) 101),Z3335⟩,⟨(R u7 Z341 7),(R u71 Z1175 71),Z2332,Z3668⟩,⟨(R Z571 u28 28),(R u30 Z1501 30),Z2541,Z3885⟩,⟨Z775,Z1754,Z2806,Z3973⟩⟩,⟨⟨⟨Z87,Z4099,Z87,Z87⟩,(R Z991 u28 28),(R u57 (R u43 Z2076 43) 57),Z3436⟩,⟨Z444,(R u120 Z1221 120),Z2367,Z3746⟩,⟨Z597,(R u30 Z1517 30),Z2606,Z3912⟩,⟨Z800,Z1839,(R u57 Z2925 57),(R Z3994 u115 115)⟩⟩,⟨⟨⟨Z160,Z4120,Z160,Z160⟩,(R Z1047 u5 5),(R u43 Z2185 43),Z3550⟩,⟨Z473,(R u30 Z1293 30),Z2385,Z3786⟩,⟨(R Z699 u94 94),(R (R Z1604 u91 91) u127 127),(R u124 (R u120 Z2690 120) 124),Z3935⟩,⟨Z868,(R u101 Z1889 101),(R u30 Z3178 30),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4152 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1126 u94 94),(R u124 Z2261 124),Z3614⟩,⟨Z491,(R u124 Z1433 124),Z2460,Z3854⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1692 65) 101),(R u120 Z2780 120),Z3953⟩,⟨Z894,(R u101 Z1933 101),(R Z3237 u59 59),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4078 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z919 27),(R Z2034 u56 56),Z3351⟩,⟨(R u71 Z366 71),Z1193,Z2342,Z3707⟩,⟨Z583,(R u30 Z1505 30),(R Z2565 u58 58),Z3897⟩,⟨Z779,Z1761,(R Z2829 u56 56),(R Z3979 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z995 u28 28),(R Z2138 u58 58),Z3469⟩,⟨Z453,Z1225,Z2371,Z3759⟩,⟨Z635,(R u30 Z1525 30),(R Z2619 u59 59),Z3916⟩,⟨Z806,Z1860,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4001⟩⟩,⟨⟨⟨Z183,Z4128,Z183,Z183⟩,Z1064,(R (R u43 Z2195 43) u59 59),Z3568⟩,⟨Z479,(R (R (R Z1337 u89 89) u94 94) u122 122),(R u43 Z2394 43),Z3792⟩,⟨(R Z704 u94 94),(R u30 Z1609 30),Z2700,Z3939⟩,⟨Z876,(R u101 Z1895 101),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4021⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4160 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),(R u124 Z2266 124),Z3618⟩,⟨(R u27 Z499 27),Z1437,Z2476,Z3873⟩,⟨(R u71 Z746 71),Z1724,Z2786,(R Z3959 u127 127)⟩,⟨Z901,(R u101 Z1939 101),Z3280,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4064 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R u37 (R u7 Z1962 7) 37),Z3322⟩,⟨(R u71 Z328 71),(R u71 Z1161 71),(R u37 Z2278 37),Z3653⟩,⟨(R (R Z544 u91 91) u107 107),Z1447,(R Z2486 u128 128),Z3878⟩,⟨Z764,Z1732,(R u120 Z2793 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,Z940,Z2055,Z3388⟩,⟨Z386,Z1209,Z2356,Z3715⟩,⟨Z589,(R u30 Z1510 30),Z2586,Z3902⟩,⟨Z790,(R (R Z1817 u107 107) u115 115),(R (R u120 Z2906 120) u128 128),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4109 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1017,Z2156,Z3505⟩,⟨Z460,(R u57 (R u27 Z1239 27) 57),Z2376,Z3775⟩,⟨(R u30 Z671 30),(R u27 Z1560 27),Z2663,Z3922⟩,⟨Z833,Z1868,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4006⟩⟩,⟨⟨⟨Z189,Z4134,Z189,Z189⟩,Z1106,(R u43 Z2228 43),Z3575⟩,⟨Z484,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2434 u107 107) u127 127),Z3824⟩,⟨(R u7 Z716 7),(R (R Z1656 u94 94) u128 128),Z2753,Z3945⟩,⟨Z882,(R u101 (R Z1904 u69 69) 101),Z3225,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z910,(R u101 (R u71 Z1988 71) 101),Z3327⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1171 71),(R (R Z2325 u105 105) u125 125),Z3663⟩,⟨Z548,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z2497 57),Z3882⟩,⟨Z771,Z1750,Z2797,Z3969⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4091,(R u65 Z69 65),(R u65 Z69 65)⟩,Z973,(R u57 (R u43 Z2067 43) 57),Z3432⟩,⟨(R (R Z436 u89 89) u105 105),(R u120 Z1215 120),Z2362,Z3721⟩,⟨Z594,(R u30 Z1514 30),(R Z2593 u122 122),Z3908⟩,⟨Z797,Z1824,(R (R u120 Z2911 120) u128 128),Z3990⟩⟩,⟨⟨⟨Z157,Z4115,Z157,Z157⟩,Z1021,(R (R Z2166 u105 105) u122 122),Z3512⟩,⟨Z469,(R u57 (R u27 Z1250 27) 57),Z2381,Z3782⟩,⟨Z683,Z1577,(R u124 Z2687 124),Z3928⟩,⟨Z864,(R u37 Z1879 37),(R u57 Z3118 57),Z4011⟩⟩,⟨⟨⟨Z291,Z4147,Z291,Z291⟩,Z1121,Z2236,Z3602⟩,⟨Z488,(R (R u27 Z1367 27) u59 59),Z2444,Z3837⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1666 1) 37),Z2771,Z3949⟩,⟨Z889,(R u37 Z1911 37),(R Z3233 u59 59),(R Z4033 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4073,Z35,Z35⟩,Z915,Z2011,Z3337⟩,⟨(R u7 Z343 7),Z1182,Z2335,Z3670⟩,⟨(R Z572 u28 28),(R u30 Z1502 30),Z2560,Z3886⟩,⟨Z776,Z1758,Z2817,Z3974⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,(R Z992 u28 28),(R u57 (R u43 Z2080 43) 57),Z3437⟩,⟨Z450,Z1222,Z2368,Z3752⟩,⟨Z598,(R u30 Z1518 30),(R Z2615 u59 59),Z3913⟩,⟨Z801,Z1842,(R u57 Z2926 57),Z3997⟩⟩,⟨⟨⟨Z161,Z4121,Z161,Z161⟩,Z1051,(R (R u43 Z2191 43) u59 59),Z3563⟩,⟨Z476,(R (R Z1312 u28 28) u58 58),(R u43 Z2388 43),Z3787⟩,⟨(R Z701 u94 94),(R (R Z1605 u91 91) u127 127),(R u124 (R u120 Z2691 120) 124),Z3936⟩,⟨Z871,(R u101 Z1890 101),(R Z3179 u58 58),Z4018⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4153 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1127 u94 94),Z2262,Z3615⟩,⟨Z492,Z1434,Z2461,Z3861⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1698 65) 101),(R u120 Z2781 120),Z3954⟩,⟨Z895,(R u101 Z1934 101),Z3267,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4079,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z922 27),(R u120 Z2049 120),Z3382⟩,⟨(R u71 Z367 71),Z1194,Z2343,Z3708⟩,⟨Z584,(R u30 Z1506 30),(R Z2566 u58 58),Z3898⟩,⟨Z782,Z1762,(R (R Z2858 u115 115) u127 127),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4104,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z996 u28 28),(R Z2140 u58 58),Z3479⟩,⟨Z454,(R u120 Z1226 120),Z2372,Z3760⟩,⟨Z644,Z1553,Z2647,Z3918⟩,⟨Z809,Z1862,(R u124 (R u123 Z3086 123) 124),Z4002⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,Z1067,Z2223,Z3569⟩,⟨Z480,(R (R Z1338 u89 89) u122 122),(R u43 Z2395 43),Z3816⟩,⟨Z705,(R Z1631 u28 28),(R u37 Z2703 37),Z3940⟩,⟨Z877,(R u101 Z1896 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4022⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4161 u115 115) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R u124 Z2268 124),Z3619⟩,⟨(R u43 (R u27 Z503 27) 43),(R u124 Z1438 124),Z2479,Z3874⟩,⟨(R u71 Z748 71),Z1726,Z2788,Z3960⟩,⟨Z902,(R u101 Z1940 101),Z3317,Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
