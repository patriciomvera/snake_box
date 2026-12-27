import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2313457 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913129596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959873587) (lf 140202699612375) (lf 3440941)) (node (lf 2214731785) (lf 139650795946142) (lf 1974505) (lf 3211631)) (node (lf 10805813403) (lf 1679437) (lf 111225344864161882050265136) (lf 16107044888)) (node (lf 1908903) (lf 122610110881991) (lf 2089087) (lf 16912449590))) (node (node (node (lf 78582687194285503361908741) (lf 125359358771296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11437512780695877238806) (lf 15504023779) (lf 3244351)) (node (lf 29139004465171) (lf 55530505183301) (lf 59930565189677) (lf 3416479)) (node (lf 12819095703) (lf 1712335) (lf 2056439) (lf 125354795368476)) (node (lf 129205167022243) (lf 53332287234073) (lf 8389533793) (lf 1597504))) (node (node (lf 1122313) (lf 33539064504349) (lf 1062977070777794724) (lf 3244363)) (node (lf 1237015) (lf 8412670172895966150788) (lf 132507057823917) (lf 1597575)) (node (lf 123705863938193) (lf 8265082710607389065360) (lf 7986667575) (lf 131952938975276)) (node (lf 3288719403) (lf 1794203) (lf 3178761) (lf 14362001475))) (node (node (lf 95118293049477) (lf 1564735) (lf 62129454243913) (lf 3277151)) (node (lf 10330573015638421438472) (lf 99135754527527676485877768) (lf 110621361578709332567638062) (lf 10469212184)) (node (lf 11611185315) (lf 1531272257522516036) (lf 8255135803) (lf 16107044916)) (node (lf 62126769446959) (lf 16980222109) (lf 3522841) (lf 125357748158536)))) (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (lf 12550824083) (lf 9371954918371161129118) (lf 3391797)) (node (lf 14027202705) (lf 4362592289) (lf 7315742763) (lf 3457393)) (node (lf 1302559) (lf 1712333) (lf 1085498367650955440) (lf 10469408796)) (node (lf 1450121) (lf 9076798002144061472918) (lf 140203773386943) (lf 109963645616186))) (node (node (node (lf 13221601413) (lf 139653010145376) (lf 13221601413) (lf 13221601413)) (lf 94905178124558541550665754) (lf 15504007331) (lf 3375425)) (node (lf 46731190542357) (lf 55531042086981) (lf 62129722662957) (lf 3383707)) (node (lf 18144022470681) (lf 1712209) (lf 2056419) (lf 139648446742556)) (node (lf 26941055131661) (lf 14564384969) (lf 3195139) (lf 14227767360))) (node (node (lf 9740205138888510980100) (lf 68723839311925) (lf 108203214782563847118798886) (lf 3391829)) (node (lf 47830836387863) (lf 98531217821735768159698950) (lf 139104127590605) (lf 14228185172)) (node (lf 6644097059) (lf 5704933395) (lf 17114783975) (lf 12482723892)) (node (lf 4228243495) (lf 16980336853) (lf 3211535) (lf 15302418532))) (node (node (lf 253969) (lf 35738356211743) (lf 15638257893) (lf 3440993)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 140203907735727) (lf 12482723864)) (node (lf 15369281669) (lf 1531272257522401300) (lf 16980598971) (lf 524342)) (node (lf 11216124826914795126800) (lf 69825498701911) (lf 3326235) (lf 139651399532616)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 1387141674136125460) (lf 123710025179345) (lf 3522869)) (node (lf 1812127763) (lf 680003) (lf 15906726059) (lf 3473779)) (node (lf 4228112407) (lf 13758931085) (lf 974931) (lf 10469531676)) (node (lf 1400875) (lf 48934106603593) (lf 1148555359906676926) (lf 117660227125306))) (node (node (node (lf 7231862348606289805445) (lf 139653278580836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9224227824150620029082) (lf 13134568226422340206660) (lf 3547567)) (node (lf 29139004465157) (lf 112713432342661) (lf 132507057873125) (lf 11543830572)) (node (lf 35736342732825) (lf 132505178579145) (lf 1728691) (lf 11543248940)) (node (lf 103915728511147) (lf 1008925627905638600) (lf 3350935) (lf 15435874368))) (node (node (lf 13490069641) (lf 33538661785629) (lf 9076870068535266394310) (lf 3539285)) (node (lf 86871553228934) (lf 1646665) (lf 9298240007368016167116) (lf 15033491552)) (node (lf 8338730055520019054755) (lf 14698586323) (lf 2023641) (lf 13422362676)) (node (lf 12819226795) (lf 16980386005) (lf 3326223) (lf 16913031292))) (node (node (lf 1302673) (lf 69823216705591) (lf 1908967) (lf 3391845)) (node (lf 102814874558611) (lf 1679555) (lf 8855513644349823500462) (lf 13422362648)) (node (lf 10846928735012479320070) (lf 1761367) (lf 16846250171) (lf 647222)) (node (lf 16174686381) (lf 69825364418591) (lf 3522845) (lf 14362992726)))) (node (node (node (node (lf 872488965) (lf 126458199326806) (lf 872488965) (lf 872488965)) (lf 34638307581975) (lf 6913040483) (lf 3506487)) (node (lf 1220629) (lf 1728707) (lf 9224444023324234498218) (lf 3449251)) (node (lf 12819112095) (lf 663631) (lf 811091) (lf 13892812828)) (node (lf 10994736874783114616866) (lf 48934106505241) (lf 8523849793) (lf 131953878499386))) (node (node (node (lf 581639) (lf 138554572243056) (lf 581639) (lf 581639)) (lf 35738222026805) (lf 13134568226422339960868) (lf 3408201)) (node (lf 117108525670533) (lf 125907840311429) (lf 130307900350637) (lf 1105974)) (node (lf 53328528744465) (lf 132506252353737) (lf 8523800663) (lf 116559775957036)) (node (lf 8707655931444491223180) (lf 6107586587) (lf 3514795) (lf 13422362691))) (node (node (lf 42334217805837) (lf 139100906021037) (lf 9076870068535266164902) (lf 3490135)) (node (lf 10330320810210796666888) (lf 44535120437257) (lf 62129856929895) (lf 16912449543)) (node (lf 29140078338053) (lf 14698569875) (lf 8389615723) (lf 14362001460)) (node (lf 16040583343) (lf 16980385949) (lf 3408153) (lf 13893173320))) (node (node (lf 1695919) (lf 96114251522628260181950494) (lf 15638241481) (lf 3359079)) (node (lf 15944730714125) (lf 1925327) (lf 62129856946257) (lf 14362001432)) (node (lf 15503581351) (lf 103367511405016791359471638) (lf 16980599021) (lf 15033172022)) (node (lf 3691421747) (lf 123710025195735) (lf 3309863) (lf 15436734566))))) (node (node (node (node (node (lf 1106053) (lf 17046683727) (lf 1106053) (lf 1106053)) (lf 3691405331) (lf 140202699612319) (lf 3178801)) (node (lf 3288473609) (lf 35738356260897) (lf 16175145161) (lf 3285391)) (node (lf 10537361549) (lf 7315529805) (lf 1085498367919587536) (lf 16912449560)) (node (lf 1450149) (lf 9076798002144061571270) (lf 8523604031) (lf 17046683702))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 11437512784544503480342) (lf 15772459235) (lf 3277119)) (node (lf 46732801122323) (lf 55531042054213) (lf 68726792478765) (lf 3441021)) (node (lf 14966579351) (lf 1695943) (lf 2023651) (lf 126454307012636)) (node (lf 1053937981860438178) (lf 14564384981) (lf 8389533761) (lf 13422362688))) (node (node (lf 40133852209157) (lf 68723570860085) (lf 1892455) (lf 3342667)) (node (lf 30238247673875) (lf 1630279) (lf 139104396091597) (lf 13422878792)) (node (lf 2617548835) (lf 1728595) (lf 2089207) (lf 138550008840236)) (node (lf 3288719399) (lf 15101288661) (lf 3211529) (lf 14362894422))) (node (node (lf 112711552835717) (lf 35738356244535) (lf 62129454227529) (lf 3318163)) (node (lf 1269787) (lf 119311039013061) (lf 132507192090855) (lf 11543085080)) (node (lf 15369281699) (lf 1531272257522515988) (lf 17114833147) (lf 16912449588)) (node (lf 35737416605713) (lf 1008926177527169180) (lf 3195163) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 102266595197074) (lf 1843297) (lf 3424565)) (node (lf 7674638256168252833928) (lf 11806208975238779502624) (lf 7449960491) (lf 3482023)) (node (lf 4228128799) (lf 15906513101) (lf 1085497268139327664) (lf 10469425180)) (node (lf 1908913) (lf 9076798001593970114710) (lf 1148555360443678942) (lf 12482895930))) (node (node (node (lf 11074183301) (lf 126459138850916) (lf 11074183301) (lf 11074183301)) (lf 94905178115550791936065562) (lf 15772442787) (lf 3408193)) (node (lf 29138736029701) (lf 55531042021381) (lf 68726792429613) (lf 196615)) (node (lf 35736342749209) (lf 62128917192777) (lf 2056403) (lf 11543150636)) (node (lf 59926672416781) (lf 15101272277) (lf 3227907) (lf 14362001472))) (node (node (lf 9731907717) (lf 35738221912093) (lf 108203214755541699262988326) (lf 3424597)) (node (lf 47832447000599) (lf 7896134315035445444742) (lf 139104127590573) (lf 14362001415)) (node (lf 6644129827) (lf 6107619411) (lf 17114783959) (lf 524340)) (node (lf 7449468967) (lf 14698586269) (lf 3244303) (lf 16107044931))) (node (node (lf 385041) (lf 69823350956087) (lf 16175145191) (lf 3490145)) (node (lf 10404368998033204142098) (lf 8560262142083443753096) (lf 140203773485287) (lf 524312)) (node (lf 1368103) (lf 119311307530437) (lf 17114816747) (lf 548918)) (node (lf 11879702701) (lf 53332690001951) (lf 3375389) (lf 14227767375)))) (node (node (node (node (lf 1597603) (lf 139652204838996) (lf 1597603) (lf 1597603)) (lf 1387137825643986964) (lf 15101272273) (lf 3359031)) (node (lf 10134659219) (lf 811075) (lf 16040943843) (lf 3506547)) (node (lf 6375596055) (lf 1941709) (lf 974899) (lf 13087506460)) (node (lf 25841543503907) (lf 48934106603545) (lf 1148553160883421374) (lf 123157785346106))) (node (node (node (lf 73735) (lf 131956831289446) (lf 73735) (lf 73735)) (lf 9224218816401005428890) (lf 13134568226422340206628) (lf 3211591)) (node (lf 46732801187861) (lf 125908377215173) (lf 139104396091627) (lf 425991)) (node (lf 53328528777241) (lf 114912724066449) (lf 1126035161941164210) (lf 13087637548)) (node (lf 130303739076749) (lf 1794139) (lf 3416479) (lf 16107044928))) (node (node (lf 1155085) (lf 68723570810925) (lf 9076870068535266394278) (lf 3359063)) (node (lf 117658348609670) (lf 40136939708425) (lf 8855504637150434525356) (lf 15301927012)) (node (lf 1351717) (lf 14295916691) (lf 1908953) (lf 647220)) (node (lf 16040452267) (lf 15101239453) (lf 3211543) (lf 17046683715))) (node (node (lf 1433745) (lf 69823216672815) (lf 16175145189) (lf 3457381)) (node (lf 120409073885339) (lf 1794253) (lf 9372026984762365821102) (lf 647192)) (node (lf 10847144907794593103878) (lf 52232641470487) (lf 16846119099) (lf 1695798)) (node (lf 132503030833297) (lf 105784551419033653416149022) (lf 3522847) (lf 15033172047)))) (node (node (node (node (lf 2483101701) (lf 131955757547606) (lf 2483101701) (lf 2483101701)) (lf 11437260579116744491030) (lf 6778806307) (lf 3522871)) (node (lf 15944596496403) (lf 1859779) (lf 1941613) (lf 3187075)) (node (lf 14966595743) (lf 647239) (lf 811059) (lf 116558702215196)) (node (lf 102816082665643) (lf 53332287332425) (lf 8523751521) (lf 138550948364346))) (node (node (node (lf 1237127) (lf 139654083887216) (lf 1237127) (lf 1237127)) (lf 35738222026797) (lf 1062977070778040516) (lf 3457353)) (node (lf 85771907383428) (lf 125908377182341) (lf 139104127639725) (lf 12483354682)) (node (lf 53330676293657) (lf 132505178546321) (lf 8523800631) (lf 117659287601196)) (node (lf 8707709976289488486540) (lf 1827035) (lf 3522821) (lf 13423370312))) (node (node (lf 95117487743109) (lf 139100906021021) (lf 1908841) (lf 3539287)) (node (lf 10330573015638421454868) (lf 57729259970569) (lf 62129856897071) (lf 16912539772)) (node (lf 55528894341157) (lf 8043744303020015894674) (lf 8389615707) (lf 15033172020)) (node (lf 1450033) (lf 16980287693) (lf 3424537) (lf 116561655005256))) (node (node (lf 927837191354318982) (lf 140200551866543) (lf 1908965) (lf 3408231)) (node (lf 85835946946058649289785356) (lf 1794243) (lf 7584194609) (lf 15033171992)) (node (lf 1035923583015338118) (lf 103367511432038939215052822) (lf 139105067180221) (lf 15301640246)) (node (lf 3959857203) (lf 140202833862875) (lf 3244331) (lf 16107044943))))) (node (node (node (node (node (lf 1204357) (lf 17047347326) (lf 1204357) (lf 1204357)) (lf 3959840803) (lf 140202699579551) (lf 3211569)) (node (lf 5435957257) (lf 4362592317) (lf 1908937) (lf 3309935)) (node (lf 10537312397) (lf 7315497029) (lf 1085498367919587504) (lf 17046683672)) (node (lf 1351817) (lf 8191327264458147414166) (lf 115457101795695841518534718) (lf 12482773050))) (node (node (node (lf 13221568645) (lf 131956428636256) (lf 13221568645) (lf 13221568645)) (lf 1531963) (lf 15369789603) (lf 3326271)) (node (lf 15944596496389) (lf 46734143692805) (lf 68727060930661) (lf 3539325)) (node (lf 14966841503) (lf 1827023) (lf 2023635) (lf 131951865233436)) (node (lf 1417261) (lf 123709622509769) (lf 8389402689) (lf 647232))) (node (node (lf 40133852274697) (lf 35738221977645) (lf 61029942616103) (lf 3244369)) (node (lf 47830433718291) (lf 56630687899719) (lf 139104396091565) (lf 1695879)) (node (lf 2885984291) (lf 5839167571) (lf 2023655) (lf 139649520484396)) (node (lf 7449485359) (lf 16980386011) (lf 3293449) (lf 15033172035))) (node (node (lf 112711552966797) (lf 69823350956091) (lf 132506789404901) (lf 3342687)) (node (lf 32437673631771) (lf 8560262142083443769540) (lf 140203907735787) (lf 426008)) (node (lf 11611185285) (lf 12544182333624451366932) (lf 16980599019) (lf 17046683700)) (node (lf 62126769446957) (lf 1826911) (lf 3244315) (lf 131954818023496)))) (node (node (node (node (lf 1335431) (lf 126458065109076) (lf 1335431) (lf 1335431)) (lf 11363464594523139899412) (lf 12986944728738332016672) (lf 3473717)) (node (lf 1204243) (lf 565315) (lf 16040960235) (lf 3359091)) (node (lf 2080595991) (lf 1679557) (lf 1007735) (lf 102265050841116)) (node (lf 1908873) (lf 1777753) (lf 1148555360443678910) (lf 13893058618))) (node (node (node (lf 13221666949) (lf 131956697071716) (lf 13221666949) (lf 13221666949)) (lf 105015911211163) (lf 8634112179769926238370) (lf 3440961)) (node (lf 46730922074117) (lf 117111747322053) (lf 59930162339885) (lf 1105944)) (node (lf 53328528793625) (lf 53331750363153) (lf 1859795) (lf 11543167020)) (node (lf 90673421238059478307651620) (lf 14564368585) (lf 3252619) (lf 15033172032))) (node (node (lf 110510650499205) (lf 68723839311917) (lf 108203214782563297027211302) (lf 3473749)) (node (lf 84022336846697872777953286) (lf 8486430125394151096454) (lf 130307497500845) (lf 14362402902)) (node (lf 87650737709102135901454371) (lf 5839151123) (lf 16577781975) (lf 548916)) (node (lf 12819243183) (lf 16980336797) (lf 3260687) (lf 16107724912))) (node (node (lf 9961593105864873607174) (lf 34638576148527) (lf 16175145191) (lf 3514795)) (node (lf 10404369013426501148690) (lf 876635) (lf 131407411994799) (lf 548888)) (node (lf 56628540137507) (lf 14564368581) (lf 17114816731) (lf 1597494)) (node (lf 16174686383) (lf 69825364451415) (lf 3440925) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 11363464594523139899412) (lf 1013431976446263456) (lf 3408183)) (node (lf 10403094675) (lf 1614019) (lf 16040943787) (lf 3539315)) (node (lf 6375858207) (lf 1679501) (lf 1007699) (lf 109961632350236)) (node (lf 32438747504683) (lf 53332287348809) (lf 8523849841) (lf 125356808634426))) (node (node (node (lf 188423) (lf 138553901154406) (lf 188423) (lf 188423)) (lf 9224227823600260169882) (lf 13134550210374361710628) (lf 3342663)) (node (lf 46732801122309) (lf 117111478853765) (lf 132507057873069) (lf 1105972)) (node (lf 53330676293661) (lf 132506252353741) (lf 2023543) (lf 109962706092076)) (node (lf 6936768500368374268044) (lf 6376087635) (lf 3449251) (lf 16912449600))) (node (node (lf 24740957921293) (lf 68723570810909) (lf 8781695141208057757862) (lf 3408215)) (node (lf 48930482233367) (lf 44535120453641) (lf 9298226494919463764140) (lf 16107044871)) (node (lf 29140078338083) (lf 14698602707) (lf 16510681304) (lf 1695796)) (node (lf 12819226791) (lf 16980385997) (lf 3277079) (lf 17047249022))) (node (node (lf 1433759) (lf 69823216672799) (lf 132506789388489) (lf 3506533)) (node (lf 120409073868947) (lf 1925325) (lf 9372022478413690945710) (lf 1695768)) (node (lf 10847144912193109417990) (lf 103367511432038939215151174) (lf 2072701) (lf 14227767350)) (node (lf 16174686353) (lf 105785658228184424664121374) (lf 3178785) (lf 15301640271)))) (node (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 11437512784544503578662) (lf 7181492323) (lf 3359035)) (node (lf 29138736029715) (lf 1613893) (lf 62129722712165) (lf 3219847)) (node (lf 12819095707) (lf 778319) (lf 679987) (lf 117658213859356)) (node (lf 102815948431523) (lf 53332287332377) (lf 8523751489) (lf 139650460008506))) (node (node (node (lf 1368199) (lf 139654889193596) (lf 1368199) (lf 1368199)) (lf 35738222026781) (lf 1062977070778040484) (lf 3490121)) (node (lf 116558702747794) (lf 7822338331541218279556) (lf 139104396091621) (lf 524295)) (node (lf 87046201075363972919820304) (lf 132506252353681) (lf 7986798679) (lf 123156845821996)) (node (lf 8707709974640019669132) (lf 1794259) (lf 3547567) (lf 14227767363))) (node (node (lf 95118293082253) (lf 139100905906333) (lf 62129454243941) (lf 3211615)) (node (lf 10330573011789929414664) (lf 99135754527527676485877828) (lf 69826438324327) (lf 17046683655)) (node (lf 55528357404677) (lf 1744981) (lf 8389615675) (lf 15301640244)) (node (lf 35737416622125) (lf 14295867549) (lf 3473689) (lf 117661166649416))) (node (node (lf 1187857) (lf 140200551866527) (lf 15638241481) (lf 3457383)) (node (lf 10478020867438799962132) (lf 1925339) (lf 7584161841) (lf 15301640216)) (node (lf 1368229) (lf 122610110882003) (lf 16980484285) (lf 15435874358)) (node (lf 3557187619) (lf 140202833862871) (lf 3309867) (lf 16107823216))))) (node (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 12550824099) (lf 8265145767599913156766) (lf 3375413)) (node (lf 14026940553) (lf 4362592305) (lf 1925227) (lf 3342703)) (node (lf 6936696433977169445004) (lf 14027432133) (lf 1085498367919390896) (lf 94568469331996)) (node (lf 1908901) (lf 9076770979996205891734) (lf 140204578693311) (lf 13087752250))) (node (node (node (lf 10000375941) (lf 138553498501216) (lf 10000375941) (lf 10000375941)) (lf 94905178124558541550665770) (lf 15772475619) (lf 3350935)) (node (lf 29139004497941) (lf 55530236715013) (lf 62129722662989) (lf 3359103)) (node (lf 1318945) (lf 1958095) (lf 2023603) (lf 138548935098396)) (node (lf 26941055131685) (lf 15101272279) (lf 7584096321) (lf 1695808))) (node (node (lf 9739988966106397196292) (lf 35738221977629) (lf 108203214782563847118798918) (lf 3375445)) (node (lf 30238650343447) (lf 98530627489893313900199942) (lf 132507057627309) (lf 14227767303)) (node (lf 2886000675) (lf 6107603027) (lf 2023639) (lf 442420)) (node (lf 4228243499) (lf 15101288605) (lf 3162383) (lf 15033983072))) (node (node (lf 918820095555379332) (lf 35738356211759) (lf 15638257893) (lf 3408225)) (node (lf 32437539397651) (lf 8560262138234951729288) (lf 140203907735783) (lf 442392)) (node (lf 15369347237) (lf 1531270608053633044) (lf 16980599003) (lf 12482723894)) (node (lf 62126769446929) (lf 53332690034775) (lf 3277083) (lf 138551887888456)))) (node (node (node (node (lf 1335443) (lf 131955623329876) (lf 1335443) (lf 1335443)) (lf 1387141674136125476) (lf 15101321433) (lf 3506485)) (node (lf 1543675923) (lf 581699) (lf 15906726115) (lf 3391859)) (node (lf 6375596059) (lf 15906480325) (lf 974947) (lf 10469507100)) (node (lf 1044931881714614408) (lf 53332287348821) (lf 1148555360443547838) (lf 116560715481146))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 9224227824150620029098) (lf 1876069) (lf 3522881)) (node (lf 46732801155093) (lf 125907840344261) (lf 68726792233005) (lf 10470088732)) (node (lf 18143888220177) (lf 101553901283135817486237712) (lf 1859763) (lf 102266124582956)) (node (lf 90673421238057828838834188) (lf 15101272265) (lf 3326211) (lf 15301640256))) (node (node (lf 13490004101) (lf 68723839311901) (lf 131407143297191) (lf 3490133)) (node (lf 84023517546408279781031942) (lf 8486466157489704943750) (lf 139104127393965) (lf 15033171975)) (node (lf 15235063971) (lf 14430150867) (lf 2023657) (lf 1597492)) (node (lf 16040468655) (lf 15101239501) (lf 3293455) (lf 16912449603))) (node (node (lf 1187975) (lf 34638576148511) (lf 15638257865) (lf 3375461)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 140203773485231) (lf 1597464)) (node (lf 56628540203047) (lf 972894631594852500) (lf 17114816699) (lf 13422362678)) (node (lf 11879686289) (lf 52232909938719) (lf 3490077) (lf 14362001487)))) (node (node (node (node (lf 1089541) (lf 125358687682646) (lf 1089541) (lf 1089541)) (lf 1387141674136010772) (lf 1859683) (lf 3473719)) (node (lf 7748434236364146507923) (lf 1630403) (lf 15772442795) (lf 3252619)) (node (lf 86441664369572614550798358) (lf 15906480269) (lf 1007667) (lf 10469629980)) (node (lf 32438613270563) (lf 53332287348761) (lf 8523849825) (lf 126456320278586))) (node (node (node (lf 319495) (lf 139653412798566) (lf 319495) (lf 319495)) (lf 1548349) (lf 13134568224772871192612) (lf 3375433)) (node (lf 117108525670547) (lf 125908377247941) (lf 139104127639781) (lf 442375)) (node (lf 35736342700049) (lf 132505178579089) (lf 8523800679) (lf 13892943916)) (node (lf 8707709976289488486564) (lf 6376087579) (lf 3482023) (lf 17046683712))) (node (node (lf 24740957888517) (lf 103916399599773) (lf 9076843046387410583718) (lf 3473751)) (node (lf 48930482233365) (lf 57729259986953) (lf 1957999) (lf 16107233392)) (node (lf 55528894275619) (lf 14430134419) (lf 2056315) (lf 14227767348)) (node (lf 16040452263) (lf 15101173917) (lf 3375385) (lf 13422420040))) (node (node (lf 1695903) (lf 96114251527134608856825886) (lf 16175145189) (lf 3539301)) (node (lf 1286173) (lf 1794255) (lf 1974385) (lf 14227767320)) (node (lf 15503515811) (lf 103367511432038939215151126) (lf 1711436586065690684) (lf 14362001462)) (node (lf 1466419) (lf 105785658223678075989245982) (lf 3359011) (lf 15302516836)))) (node (node (node (node (lf 4630814725) (lf 139652339056726) (lf 4630814725) (lf 4630814725)) (lf 11437512784544503578646) (lf 6913024035) (lf 3391803)) (node (lf 46730922074131) (lf 46734412161093) (lf 68726792478821) (lf 3375485)) (node (lf 14966579355) (lf 909391) (lf 13651140118577370775602) (lf 123155772080156)) (node (lf 129205167038635) (lf 48933972287513) (lf 8523620417) (lf 548928))) (node (node (lf 1630343) (lf 68723839311931) (lf 1044961022799544484) (lf 3195211)) (node (lf 116558702747780) (lf 8412634141899923931268) (lf 132507057823949) (lf 1105984)) (node (lf 123705863954589) (lf 8855446076609906966728) (lf 7986798647) (lf 126455380754476)) (node (lf 8707709976289488437388) (lf 2056411) (lf 3383707) (lf 14228676692))) (node (node (lf 112710479126669) (lf 103916332482716) (lf 57731273498697) (lf 3244383)) (node (lf 10330573015638421454856) (lf 99135754527523827993837576) (lf 69826438291503) (lf 17046757502)) (node (lf 55528894275589) (lf 48933972369477) (lf 8523833403) (lf 15435874356)) (node (lf 62125695688749) (lf 16980287645) (lf 3490073) (lf 123158724870216))) (node (node (lf 1140957193) (lf 105015844126878) (lf 16175145161) (lf 3506535)) (node (lf 10478020867438799912972) (lf 1053962173398220994) (lf 7583965233) (lf 15435874328)) (node (lf 1450151) (lf 119311441748167) (lf 139105000063164) (lf 16107044918)) (node (lf 3557187603) (lf 140202833862815) (lf 3375405) (lf 16912449615))))))
set_option maxRecDepth 524288 in
private def p2313457 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34e01d80d289e30c9c278417b807a05ea204c32508110d6e14c835a857f0a5415f44f3864e13ca216c29b0859101e1928406859f0a5c16742cb852e0b2a27ac32709e90b3614b82cc91bf074c4a245d3868a032c1bb45cd8b9a01b2000c00111be174a2d4c5a900011876354861c917b07bc45e49658d4615da346c6a90d19258e2b8822e92c302d4489c0eb0b5700042d585e4877f0efc1dd858e862b244c10841bb86260c540dd495f891a162a34dc4e50b191a0e260844087e315c424684910b1a149c11743ed87e20fb431f45f589ce14122e3c06d0b8e1a6c2fa438989d616321c2c3850a4a0e22311c2770c4601b22e6c6830b99239627388e5127525661df83c10461255e4ab895885830a54160495d816624e24adc34506c52566284850b0626123417f4957852a0a5c172459381661b822c8c5930a4216424aac47712a712c44a8c4230879253e19383210a1125361a283789297139c2c54949884224ea4a3c421084613d24a2c4950345250e0b4843c928305840ce81b4927f06740a843e786960f9c1ba493d8f5a16843d9493b8a92139c22848f38a560a642bf83bd11e524e6108893790e20d8a49ac2a31061190e12487b685df190c1774933842221d406c4931873a02bc497c0e1125b21d4108492b83f608e41084929865a0b82493c34507220a8c1b28925912a10c2491c461054a2484225844702da136434b4921883a107c34b485b84c60804145885b1215247e0fc88f4923b031c061885690bf090c42f464f8546193a489c51d06c5242e0658541043d241623d843e92030b142254699894a10c22edc6990bb5213e2b188050aca1f5427d884f1025178623885548b7b16f42f048ff9076169c3db45c98b9201b2422c87501c116fe2df854101962112439c46f0aa920fe232843c8ce70c3421d46418c820bba324c8730c91193e20c84308c130d142bcc0af06c510e61518463087113ee2bc84fa8b730e7409d80da8b6f02cc48c44fb8ac61d9448985630aca1f5440284fb107d16ce24287e889f7158c2b285690f3a1d9447f890510621edc0fd82110c1e16e4327890b105214844808555123a1fa427d81310e0913ee151845b03f6084430685b70ce618242d9862b08e2120441b883b0f06106444f84fb08612476290891b890a1552485c52112321fa42428555071a0ea4485836292330e6c48a49018aa60ebc48087e8922f0a8c448491585460da2489c0af0e0924162b187d50aca2014482883e921f169c41d49058ac61d942b4879d03f62414487820e9223059c21e490f8166183c2dc864f0a52148423d855508760e34486c29d06d12406290855512020e341d3836512170d1440f4909875e241e23c8554920b14a40a9887a920314a414e82a31201240e0578364920310ec41848ff900a1f54120883f907e1ca247ec065037d177e33685de91f7116c21884390832056c238873e91f300d401b8220916f15fc18688b691ef02bc10b46538d52194a47ac253041d23ce189849105fd23c603682790c471734341862291df05a415d843e91db0ff42c5484b8e321c4c425444f889e063a475c4e50966140a474c4e3084e11420f6c1ed00f5239e211843a91cb14a42c648a18ac62282471c4830a1523860fd8239041d237e34e85a891bb123427981d903a608ba46dc34506ed236616f808505b9235e057839f042214741b248d58abe089a469c43510ab2154107464b8d32192a468c3d90dc1233e1008263045117be2dc85ee919b169438148cb84761e6a44fc239113d232613d827d00f5231e3d784bd0f6523161fe854b0b1d230e13887b69183067411948bf8ad215bc41e48bd83d601ea45dc5a70fc922e623f8554916f15942b382fe916b0f6440448b3848a08e439748b190e20d92457c5430aa922b612282490e8522ae210843a9153132c21e48a7897a10f2452c1f1098a142a451c42310952286273858c913f098c145489d8a8a151c167489b8a4208c244cc2b3087d225e0fc8212862f215421a4067836a06dc18b8066912b19cc345864c8be316f42f846718d4219c2449c4c50afd22461a283648c17059c0c745e38d3a178a300c60b0d321802447c73103e21eca446c4cb0afd0836123888d041a210c315488d848e0a2a3dfc7bf0029222e19c82e891131b243f6807a910f0d4c04b47878f0e1aec00a45b58c1616d42f680fe910b151423385549107036c309c6130d52175a31fc06d05de172434e863e910311cc2aa487f81c6030404b466b8cda19aa43ec34f070d186e2de861a90f711ec21e46a78d521a9a1a8c3510a6518462de861090f30d3c1c1487781ba21d630488738d421762438c8610c1d1a36346851e8b8301b402485c70d361702437c05d037d174631a85b180da16c42e8486d84a621ae0ad820e90d3126c2bb486788e6130421e486583f615dc108886390921a8a430c5b90c9d217e0fd821090bb120428546798d5219e242dc62910b31aa43094857800201b42d4869d0b9116b600085ab8b5a16aa42ac60d10a71a2c339485183f20842317c5bd0c5d213e1e483db05fd2136350864890970f141ea82fe80e301c4039827e8d2f000417785ab0d2e1902424c5b50c15211e19e81f50a1116be00085b10b5d2116309821e90871a84304460380da07a42e3869b0c0521060a0813f00f520fe1e683e105fd) (ReplayFast.packedGroup 6 0x1ba24c5c68d0c0d22461c882a3068a262c38680a90262224432885bd01b6032c3b3498b846e09743a4872f02b6262a4ffc4850f1127ae3c689eb0afd27f643888f693f71e344f488a308f610f40b383d904bd272e06580af1395262e4c588f693f315943c349f793ea12ec4f149f58afe15944f149f386ee25fc06d49f1875e15524f1c78d0792278a4f7c13301b522de25e857f116e14a421d49ed861a110233fc6590cfd27a63c689e913d7159c2b283d50f0d27a62bf83c513cd17862a285e0937b26f42c549e78f1a12dc264878693cb108422b49e387b61e1a453c477114d27861ce89dc93bf092411f874893bb07e44edc0af12712766438821093af04ec49849d58a8e0e8c43c49d383aa075c2c649d18156007407085d910862134109801f120519a60af8212803b006c00e8668939f0824078823083eb242c4db85d283db07d40f649c98aaa11ac23f82cc8c97116c36d80a90c96120441c848508e211ec3f38835059a20bc27c881d138a272441e49cd848e272e135874e939316743da49c783f209ac10f49c58a8e0e9c1c2c3fd07060e142958357118a048401d44f9854610641cf853d058a249c44886470c9a19e42fb844709f20b724e1c62b11af210c42688d68cd322c4109464b8f02192c23d882e8c9702a441381330aa60e7436d8481090a11c441c87e7059a0cac48c86510c9616f433480db081a030406583e5070a20724e0c63b0c2d0fbe1bc837b069a16b432083ef0b7526fe06480c510ad26f626b84469377151c1d3855493730d942f4c64901b912261148091044e08a424480eb0bd20bba2e8c53f073e0d1416280cb0ba208824dbc6590c3122461c988909213150c48449b584de09b42dd49b386920d924d0c201018e26824d8c4e50ad6162a4d7c23f04861d2a4d6c6dd0fa618fa4d5c10d045126a647c86b6934f0d5429949a5826e16ea4d1c1c904412686137821e8fdb2004009800900221a72360c7ed0d81267e2b2856712cd19b64cd866c933b259c26187b28fef131426787f6933712f426487f78ffa004c0048011002919b641687f70986004c004866c93331d8425e875c932f15942b3868e84eb09d413985c885370a6414d8532932b0a441468364932704ac08980da92d302bc49545c78b9225a42d4413d8b8e04f24c8c4a70c81263e1a383628d83002436049678f4e259a344c0090d1126362a187829317183c4308902931300d401980dc930f19c431c49858cee10d2347c7550d1d260e09d81310e3d1a4e3b98013001200443494981868a0e742dc837712ff194c2eb497d873a02a41b1497b8842119c21e497988a2115c0eb84f292ef0a8c21a4975868a0e7449b49738832112a4b8c3a9120d1e1e004878692df1ccc109496d832e107c0a6496b8726256a318c0090c6119b6008866c92d30d241b1468f80260044004868e92cf004c00880090d21255e0578210929f12a421c446f88de251e1d48554924714a42c545dd8bee177244dc54510e518c600880130c611e1e00980110f0d1a2600980110d111b0600986c090df242c2e9826107ca163a3eac2a506d1174630c865906f10c6e18d85d105911f363e6870704761c323e8c467084210fc21e830f05791f3611e824b0e5d1f262a2846b0aa91f1e2a484eb08a11f0e12b805d03691efe3e287f30d9e215a3ddc33d0a151e8612b886e8edb06744b180128e9f07e436482110e67210c30a4713884614ca17dc209040e0bea377c1fd03fe16b236bc04b01151b4e293889a81eb0f042b980f50d9b081c11946c983f2087a362c1f9043903d62b982fb01ea0824119445588aa148c22c40f581ea0bea361c7ed033a067c00486c180221aa2358c7a7033e00243d3819d033e004434846af8a7e248a2e9c5410ba5005636b80148d431b44350469d8db61a7234ac6ad0d291a4e35c86928d231afc348468f8d6a1a3a354c6c90f7d1a2e366868a8d131abc344466d8da619b2331c6df0cc518c635886308c4f1b0c31342ff8d8a0bfa14bc03f052d0d061918340859f0c8c16742cb86460b2a166c32305990b2618d82c8858f0c6c16342c9851e0b22163c28f058d0bfe36082fe8027004c17f400980120bfa008c01105fd00563e680148d431f1c00a469d8fa2005234ac6ef00291a4e3b680148d231e8400a468f8e9e0052345c7c300291a2638980148cdb1f2400a46638faa0052318c7330029189e3dd801485f70bec00a4297852e005214cc29900290bc61788014852b0a5400a429b85360052312c6270c4917a631385e880db198c03645c58cc617122d4c69d0b51045e3188116804318c401045cb8d42172a30fc6a10c3d196633686588c7b19b431e467d8d161a2231dc68b0cf917de345863a829b1aa40a6451f8d22147a2f9c6930a3d173e34a851e8b971a3c28f414d8bee053208bc5f3022d01b62e7806c8b77172c03640218b760082491c29f124525164a78956923b00d448e49218526248245bc295116d237619388dc8b8300cc2e045d38726174a451c29b114505c601b8170819b00d40664173806e05ca0bac03702e9138618f84e0865f0c6419743f7863a0fda1f9c31d07e50fd618e83f4809300cc02440478066011a164c03905910b1e01c82c6819f00d4067489d864e251a1a0c29711390af614a82bc867f0c841a040d186420cfa01dc03b01a1)) (q (ReplayFast.packedGroup 6 0x16b402180dc812b26340fc85430a8a20dc20c83ab0dbe0d042a3881f0a6a148429384850f6e21fc04c809504221c14303860d019604c442c88530e9e24cc110826104c601040b580bf05d20b9c369823506720a7441d845d143610d43a281530362063a43fc98d0a861edc16881f90a8e207c2a28837100614d438280cb0262029c499821110fe1d3c307816f04d217bc07f801900fe1702521c5430eca290612a83d1107921fe0fc85350a4a149c10886070c1e21642f7822110fe03f251fc3ab0a861ca436f83410a8e207c4c6852308f61edc3b2870503f2091c06580a7026228f43f482b3113206141734a3d8732279a51dc805002600443314a398832117c21947958ca619e43ca8378946f148c21e4365815e0a8c1b249e588d227924bdc565096e15fa4bcc42108a225e417a848d12f50b2e01f82ca9437056c2548a1a946b02a448c497388be25ca4bbc45f083225da480c45f08322402519c59f0ed128c62cf86fa945f16643814a2d8b4a2092515c5a10b461eb22f9c6590be528a629f82c5019619fc2234a279276139c1658a258702162a511c125080d23be477842307ba0f2c00442bf86de0c3415f4a218b3e1de250fc5970f590b0618782c0943b165c3db4a1b883211742194a19864e0c942c54a178b361eb250ac41908ba1122508ca11142620241cb880694270e741c9881494231bdc37d838f0df1283e055804301c128361fd856d0b1d282e01282c0934f16942d388388e3302cc05386f68d13095412387b483ab1c6434441d183a207540a842998ada152c4d3429785fe00440098299052e1a2c1fe854b00760e2a105c0130022002417f820b0535281e1b289498a3210c22d5c3b70b5603b20e2c1c503861122450c549114102860ab815f0dde16a405082109223055c2d648fd88ca22aa43bc1f111f91e6621084c112211e46259857e8f1f11944a446bb89ce15242c581250b1902fe05f879b14161aea3c5c1f9041d1aee05f879b0d76277c3c246bb8f3a1e1405f879b0b4a1e4c3c787990dd21d9c35d878b0f121e442a080cb07260d143a481f9015e27fc4ab801d04ce09a4303860f0ca6177c430894d01b6240c09b82d30b811e6605f879b0d761e143cc88770f2216643ce8789874e271445784710f1121de3cc80bf0f361e144ef86e90ece1d2443b878e8f3302fc3cd8a070f091e3e3cc878e90ef0e4c06581f9015e21dc4ab4799875602fc3cd87990a861e74505c5990f091e6605f879b0aaa12043cc878493ab0b141bd457b819607e4304857b0441270629f80cb07320b144ea83790a3a146411089c10895275629f865b0cae186c31d82210a36112a43ec51d06f110261d1854713aa21f409183bb0811282629f80cb058a253204fc09f015a16a24c3c431130e0b72503c5a50f251e662d18798937b0f944de49fb814e04c4422c845042d22e61d688b893f317242dd85a90dde0274108445989ae05ac22640cd88e21162047c08f019927de23082c505c127c623f89f08cff19fc1bd488391061b22049c3870706048c049803a93d70b3c1d482cc9323108417a84b712f725ec4f5843a9167132c459495f868a0dd231bc2dd088e19e431b48b382ce25ea24ec49d13211e5628c84468f13121416641d781960e5c485851d06ed02fe3b3874903f202fc459879909021e140eb87930dd204ec35d895f0f22151c47d85550f120e341d1878f015e255c4eb860f0c1a177c430866b10a616e406089f706c624641b483430f2a0a7416c843b081a10841f282cd071527de24d84c5097a1cbc3ca815b0546240c4f4c519086d257e3b38749017e22cc3cc81d70f261ba41cb89e313d21e3c4af83df04bd073e239843b060e142c28181cf09e927d623f88fa913b142c28181cf113927ae01782bc93d307e405f878503ae1e4c09d80cb13c61e3c4fb825d0e1a029c4f3c92d01b5278e0fc80af12ea255a459c1d70f26169c3c244f3858a111a05fc785046e091c459870d017e12ec27948738a8a0eb443944f38f1a133c279495f93ea12cc4f149478cee184410b40bf8f1a15fc1e683e113f102f605e8005017d23ee2a389469123088430980dc8f9b0d141b1879786ea213432a44f3879a1e1a278c6590c1d075e4f587670f9a13c43cb85450aaa0ebc3c486e9071a26ec3c8834511221e142a080cb03ae1e5415184f30f3a09ac3a486c9120615ee430861889e71e342b183d5078a103c4af878683af1f344dd879109e21e5c2a285550dd2032c2a086bb075e0b2c44884bd13d212dc4f38421046e15ec228845703ae13cc1fd858f04c227fc3a444f191f60ebc3c4889109361f344dd879113f61e5422187850aa213c24fdc45f13f513c625e89e9096e279c3cc857b0b3a1e741fd858f0b16076427848fb8f9a15542a1879d0f0a23ec44849ff815e1d3a47dc78d07aa0f143c384b311f527ee20c834507220a8c218889506c11f3623d87cc91f716743cc47cd87a21e3c3ca889109361e143c683d507b20f143c384bb0e5e1f342428789054627ec33b88fb0e9127ee30887490dd202bc0ad8216912322444f5c3d10f1d22464fd87950f0a281c448879114121aec2218481090a1e6416689c50b3a1e72448c9eb112227fa504c4710f2d281e4dd8791068a1d9c1ec870d0dd20e4c502c0cb140702a409883631403192406d48919122) (ReplayFast.packedGroup 6 0x209c40e82cb13c60eb440840ef8a8a10a4103800d000e15a412d853301de15cc27588f301ea004a077c25b0ad2081c46e80ee82c30ebc1d382ca81df10a4103852b077a0f8400981a10d9a1264276822f01de0a02079c11101b5023e047883b0b321eca032c0f304ae06740328161062606f2079c257001a001c079819d00ca004c0e886cc8447216410dc2230a26086a43ac87501b51db629c8758811f168c2ca87b6800302d40518001011d0476124876880cb003400380f304ae019408e876c917b05dc49a41d181de003445e8940836707e4485411d833a003400380f304ae081c032805d0026232421586cd0ae2047414081d103b206cc24c48c18b361eda2b9c563060f0c4c2bf42fb87920f6c34940b181621bba079c25701e615cc17d88c085c711cc2208a370a16155418382e3067d2636284830b0a0925e60ac86ee913b11cc44e843a92e301840df468580da1a1234dc56b0d351b362b886cc90c7218c2bb4963833606d2118c0f30461124624889628bab12cc34940cf8b9a1754067496f906209ac3bd44b1897e12c43f646138c26087a4b6c26104c6163c2b780be926b081c2148161127d21e606f86130445048e240893481270d3c43c809302460afc002803a926b151c2aa49058a76271a47ec1e3123923b626384b50fd9138e0cf84b509c61262472c0b3068a0e3c49c48918902155243bc52d0875215e00e85548c6315144bc41cf897e073a012c04500490b861708630868315bc2b5856d068100f601e803f08a920fe191832708a9171e4ca85c6805b0e6c01647f78a92289a2bdc3970af500961d080248f8f0e6451441d78a82075a1f6c035137d0c7618e83ec8f3314ec4e647958a7a1e52232c4650f3113e612389fa88c3118427c4787900626b23b6c2070ed91abe1c88a088d03131c43b464f8a922392304c39d0c1118c601f89c8840b08144b645dd88be193a2e7c54b11d916fe210883e819b1514066446f8a8e11ba18dc0390635153e25e88fc8a4f12ec3fb4525896e266a21ac54712e10dbe21387c686971cdc31843418f1a1e1a196c03f13d50b8601f8340859f00fc16742cd807e0b3205cc805001228ea015c90d087500762a1801d0f6d008e0fc80af12de088200ec98d005602e42a180231026151c40f839301960d142a28837100614d43b281f9015e084c303860f10b2194c2ef82210ba6282406d80dd132605bc040801d0b810ad6485861b0b9d02e62a187650056150c01188130a8e207c2a28837131a14d405c8803056a121423d89350fd102e601585430046204c057898d03f2054c2a3881f0726032c36f83410a8a20dc40185350a460ad414e801f087e20c415187e90172224402082e08173150c3f48545106e00ac0118813015e26340fc8547103e0e4c06586df068205bc170804101ba175c2df802b0a86008c40980af0a8e207c401898d017225aa170c55105cd02e605783930196191c32886530b7a174c06d80b901b90ad605781f90726032c1a289b91206006c323865110b2194c2de890b0442174c50480db02de02e608a80810b8102562d689b4805b181c30786790c7a1abc293402b8a861c12011c55100450096196813905c2177406f40238a8624144188765012a005c36f83410a8e207c2a28837131a14d438280cb004a026405c802d00461ca401588590ca61b2415a87e9090a0b9a15ac0cb10061b743e982c508be0e644e0816f02da0dec1bc811506960d342d4865d0b920fd4196804510fe1774170402b8eca07e42eb860710fe08445208828804b26342a18547103e025438280cb0eca00ac4828831002e151441b88030dba1f4c29a852506de0a7415a80250fd20b1422f8399138205ac0b7816d0a9e063c3db84350cde19d442c86530c7a1b241bc88d904d20d3442b44358a86151441b89051062117c4c68547103e032c3b281f90832148421a843102b6126c3a281f11076129441e83df07a215fc3948983046e0fbe0538a3c805726342a18547103e149404a802f00560dbc38280cb0a8a20dc4828831075a1fa422f83ab1052054c40186dd0fa614d43b281f9138205bc0b681650e8a1a041f780a70e51241604a8169012a0aec29189049133148c23c8898947f067c11946818a86151441b898d0a8e207c22f89c102da05bc3b281f90732032c40186dd0fa614d41f7809d015616a43408a4710da28fa523c45f058a181c306879510a628e450d8a45894213821f7c39908be0b1420c82130c0e183c30686530bbe214c06d8a39025e04e41f74a438e66242a1f7c4a1095a0fba369c2390da528fe1ef883c8da7098c3a74095812a0f4c2a188290a8602541ef86d2836301cc27a4095931a150c3b281f90e5206c404a88290a8e207c38280a7125b24b443f4933897615fa43fc0cb072e27ba369c83d0b4a1eda293c32b08c20b720d8c5430eca08dc2a1852104aa094441e87450afe12ec1e483db147502562a18765131a07e404a85430e52151c40f88050a6a148429387050196029c1e881b1107a09543a7821104c2183c2f787b70262098c07e80bf01c6068411a41b187860f3c009412f854e057c21a40958756150c3948547103e151441b88030dba1f4c4c685250cc6023451f883114861d940fc80950fd20afc22f80990e0a032c4e08a3d073208440b7816d025e04a430785bb0bbe))) (q (q (ReplayFast.packedGroup 6 0x1f8c1cc8818856303441c285350e6e102c2d3877307460ac43c6873f0ac61e9c27386bb0b160f2420347378a6a1cda0a7c36d088210ec0a7852f0846004417f800905351cfe29f873e8f4f1df42a088188f1b1dfc2a0881a8ee714d442b889108e21d563bf853f10651cde39b885708e2121416680ef0a7e150436640ef8ef21df4077873f8a7a1dda39bc3a307561bd640a85410ef11b3642b847b08e21214166881901270d3c04983868ccb19941fb46b184121a72321c471137503461c280050a22144c29a87830a7e150441b881f08e215541c683a313b6204a03bc07701a1019603b8064852f01dc14b420b80ee082a300c07711dd14de03b88b683db01dc0f6400980ee0022008c0770021004e03b8012889f01dc464437380ee228a03dc07700f50c9e03b884085ef044447840058a6e047400282b984a608cc08e82370a6a15cc11d87690e6214fc12887b10e1e11c41e6855512ce13ac512836e847708dc2b98535048a091c39687070a7e0f3439f834b08e213ac1b78a250aa908ce11982450c0108ce39685410e7504762b1856f0075001629b8373000a00ee05f8239135e1ed2002c53706e6047429f864308e216e427682370a6a26ec2aa88fb071a0e8c15c82490f461ea41938153000a1a0449e400580ee11c411980050006018411d803b12cd08ce03b80650d221f440058209139e03c411988c9033e1ac40f787a10802252c26842b98a7e0dc428885130db21f3c3da88270fce204409d80af13a2113c36681650d020ae441c882f0656118c15183650ca2193430885bd0bee084c21982dd02ae030c17b82c88d9b01dc2898511015e019429a869d04120d5c2998421105e0d9432886110426054c34089a6889f01dc36d80650a6a1b3434e806102ca08ec3f6803b88020d542c7858b04fa232401d81ef0096113c1c546cd8a6a08240788233033e1fb4200858b09ce269a321c83504921ec215cc4cd057108ee2758427033e08ec229411d823a1e022dcc2b1049218021b9c077046e14d42b9857f111a131425d8373079a16e4105437386660dcc32182470ed214fc3d846438e1614fc3914373846e15fc24d85110a1e14d4238846f137615541c683a30c86091c3d787b30f460dcc3d446438e1e1c942d3871e86670ccc12386018ed215043d545b980ee15fc25d806507b20f344b380090022149c2d386a08a6f08dc1c287b709c6091412382390e8a1ca405f8569060e15fc295c3cd097602e2199c70b0a821c72158c7810a822072129c8ad0f6a094c398404d809a0ac419982ea85730ae422044ed8d121c9c124870e89c7190c41e449980ee2564008800905fe0a6a222c3070afe0f641e281d509761c1a219c0af0b710e1629d83850a721ddc1d38a330ef110ae2cc8780870b14ec29b877d08e214d42aa437388c60dca1bfc39d073e1f7a193c513015e0c9c288839f0af10dce1b2836b854624921adc4270ae2138a193c87104250c9623989ba8647209c1d3881c86431674091883885f31e043ba83df0e150546408872707ba0f2c3f6407987be0f241ed81d480ef01dc03c859d0f4d01de03b8801100a158c0a842f78b5e18d2140c0cb13fd08ee0bf81b484070b141ba40b18162085a03cc0790ffa0c8419384810a0506360b28970820705b42d440ef8a960e1203cc7fd00f207c4077407980f21ff40c08321064e05fc28440798e6e063440080778f4e01e403b8325064e080c13f8599020506363fe818d0ff2126c17b82f90cda0a043c687a70ee608ec290835b0ea908ee3d3878d04c6080411d849b06d620142af87550a7e1064191832502b61e2c303860d10b21a9c34688530d8a087c1a18433088a03042c2838b06e61fc21b5c56314310d6e20c815b06b610cc33b861111c10a0624d87550f4e10640ad856906b610cc33b8611048a0a021adc15b08b6117c3ec87a702a223ec12287730dea1fc40fc878b04d6290a140c78b0ee506b630081ac84071e9c2cc8805003a15bc50c41a18406030c110418d88da20fa081c591100903be190832709021422068c3e1079a004a003c00701de13dc08180d10f6d040e1ec8a1681df167407740f5884a03d2080c48511f503be0038569040e13dc00e815100ca03bc0688831084a058c23d8533087a132425b83bd002503462b48151003a096c103800d001e15cc1ef857f07b20f34009842b0342124424686cd0a6623242c5810102060d6c1be8555090a062c0c680d082a3007419383250b162012077c00701de05441ec81bd8b4e208a0a8c42f003a001c12d8569040e13dc00781bd050215cc1ef857f09a60f34215848d0a6605442c5835b06fa06042aa42818eca07443a24151803a001c2b482070a6606f4217825b09ee003c14081d10e6e05443a24281803a15a4103853304b6003c3aa876502a315cc1ef857f11e6134c1e68151091a0d6c0c3858b06fa215a0e8c24503f2286c0ad885481a3034404541bd87b205de2d38778800f001c0bb882e800f1ed42ce801d117e081c003842502c611ec299843d087e0c3c2d38857104e0dac1d782bc833b0eac42b41778f6a03bc41a8763100201943a18a1b0cee18440ad82450f161e0207ac16310f503be27b8429117a15140bb8471107e114c22b80ef0e861ed43b187810e0609140ce820701ea14ca0cec59d117d03d62aa816106fe) (ReplayFast.packedGroup 6 0x3a407381db090214143bc84d7050208742c28815028e0fcc2a388fb0cbe15543ef85ad071a283a08fc6fb0b3a209411b873d023e1c7c4c1825f044a245405784810ef207e44ff828110a2205430388490a8e23ec42c862d0aaa087414581dd071a1f7c05788510c1a214c30788610bde177c06380c303f21b3c3e287f3125e283c022891d0b9a05540b681490bce208c017882105620a8c1a3843701da06ac07d402f805e153a08fc825046e1bec36787c50fe603dc12d811f0f2611cc4b4855f04ca07ec303860f1092216430e85df10c218b446a8229032e06543bc89ff0502268440a854711f61cbc3ef838d095a04dc48e85cd054a179c0dd8902895b227c50788fc83770d1c1a480ea8323167c37d859d104a24d4256873d0f4e224c4c185690ace15943c982bb12d209940fd86071092187431688d5051606440ed81ba895b25c441286fb095a24561358778895b24d4057882102b6085c307886109021de414088150a8e23ec2aa87df071a245208fc82501ee19a43c982650abe1bec49a80af1042056c10b860d10a6183c43086070c3a07ec410815b0f8a1fcc240877913fe0a0440a88fb0fbe0ac41518519068e10dc256811e8cd315a43344935848e091449a871e92f3255c4bc88f6939312ec0cf81b6938f0f841e68332937f0f842bf83cd09660cca4d9c59f1011170e2cf8826809316a42e18048930f07fc4c3428d85220a343de89030dd926be2d2883c92c7028c4ec89628f230c5c3c5476d92860af2334c25b0ed911a63c88824816311a421f40a18b9216ec05080b082e7108c25b843c8287050c0b942ab816a0aac33489ad90e20da24c3c0a3130d19a605a866892c7028c4d941eb83d6258a397c881104908fe3a1823f0e5d26ae1e682510e1d0d863238360933b0c1c2bf83cd09661b024cbc9970e561d844a0889293371d7c3e48760932f0974395499587c215fc1e684b30d1d262e10480f1147e00424c3c349127121561e4885492e320944adc4730a6d25662cb87b4929702cc428494187c2265a49ac7a70e7924ce265863091bb05ac22a48db91b6237223ec2b308fa0b9a479c943057a10ea46ec37b058a1f6a3fbc48311b919fe0fd87f6872b24041ca82c50cfd237619d82e88f1b0f243c645b9847a16e2469c5a7103522c611e82390e1122a62ce881a8fef262c47047a784ba224c2b2856707c20aea3b6c57f060e209425983cd057518c62b48934862b210c42683148b7f1c8c16287148b731c343a4451384961c22288c2470e0d143e059895a807300d401c894d0d9502c6058820e805f0c340174489915a1d8c126872a8853277c01d8762805f153c25e82bd005e16fa20ac4670c610e6e43882168713238405f411f9356122208dc11f0236041a16fc0050eda1d92023c2df11b2011a1b5c3db06670024009839a857315ac1c4423b8b160e0422842338ada10042c5421182ce22a2002c00504221b9c29f86fe8423001437588dd04660ccc15c823b08e2001437e82110e0616944dd86fa84230014378837108e2110c29a8563115e26ec1c683a30df61bdc15182110e32028c05a86e106d61c0427386bb007a162c3fb81ed0802109c214898d11e50e6e008869486d7001435586ed0a1e0cac23188d302b6055c37185a904ba18cc2bf82c908290cce11d8471000a26ec37d88cd11ba221421082b908e200142b187a70476001423889bb0b4e1bea108c5110a2622c410842b988de08ee00286e70a821be2119c47111ba001408e824904660ccc15c8703046e001428788af137608ec2bf83a30936131437d86fd0de21bdc380839b08c60daa15cc005057222cc381433388e20ea44574233846e16e41198933066524f62398856926b09642bf429780120a5a492c73d09760aea199c237066615cc45183cd0a8220fa281c5630b19022628180890a0923ce00880090d29164613084d707ca16423d3c7a70e01234e287851311a5237600288dc91df168c3bf439b8a220a8c1cd836091bb1c1429d86e69193168c38048bf88e2121416645398f6e14e43d5452b848e0914183857f0e5214ac3a248bd87a61c9a446c3d90e151c36446824704721c3245bc7a904922042451c3cd07c21a4a446c78504821c3a43dc1330e1d21561ed82ba82a30d7403c8150908315b415b843e882b126c4c343a5874a105241fc0090022004c34542bb8022002400986a0856f0aec15b82ff0022004c14a480580121a82400c4e70b9d1ff63d984b313391fe62d18a2c8fe313a403d47a789ce00f43fb46f5934e209a2a9c8070a821dd2158c80906ca2082077c3d90e35034625d83cd0d81001628980050562255c307886101a214443f886f50ff2154c23d84710f4e0b341b280ef0a7e1f8a3fcc513000a0ac405785110a6a15541c689388deb14d424286f50aa91fc62898005056202bc288839d12710ac615887750f520e142a08471100e26ec40487f10b4a20423f8c2b10f520e1423887750a82201c4dd880911f614d42aa80d10ac6169c40784e70d7600f42c581ed0fee10044c684270d811f66411853f0ef11bd61d483af0de91f462b1858a8d9b139c22943858eea14fc4064365873e0d92158c3850a6a0ac43b4853f0a821eac1d186cc8f4f20ac29f877a8f1b0f6c4b3473f8e7e1e9a39bc7ab0a7a1ec2158c0d1070a0ac42d287368ee7)) (q (ReplayFast.packedGroup 6 0x16943bc43218eae0b7c0ae431d8b32170c2cc831d064210aa43cc0a70e5d0c8633f83ab0f0222f413580a7048e1cbc065832110392156263850a8ffb21f448540938746151c04947f787420e6440a442b8fee14ec21547f782ba1664408467f8dca16643818a31000a05741e886f68c270f742a7c3cb00ad04362ce880e8123169440a4035821a024401a450f8c26073a253c00900260a6a1c7c0b3048e2142154c2a9094e153a082c1f1020900860528020856b0e3c287410582ce0412153c5410569008615380208a9b001433f423b8a9a08ea3d3c53d11b50e5629e83948e9f0014441457b8a8215ea397c0050e9d1b4e0ff896281cf0f7c07342818a820a02190c59906411b2600286d28047001401146c588ce2642353c00513fd18e612c89c88163108405842038a7a080a2f3c0510fed16e629e89008ad303dc2dc405784ae015a2afc3a70245140e00286c889bb001436244b187a22152119c54b04650c0e2a185028573152415c42e1898a23b214ac4bd096105860b082e0839f04c405480da82bb0a541ae830308f6073c0ae84f7064a15a40d184bd095a05a426e88fd05a20af419a85238306142a26ec75f133615140b0817d13c905760e7830308f60a542c0835d0abe26ec29184dd033623f4168815d1151137644584dd0ebd148e44286ff09bb0b440ae41cf86060a542c0835d0886179c19282cf09ba068c256816906e6073a26ec443052a0c0c2f38325059e1374517842b04d618e42cc881d0fce0a041d7848313e222b40c2852310cd18e60fc826b0b32207431bc90b136e1aba2f3c4dd060611ec14a855f13762352108c37304211376221830308f610bc14a858106ba1e9c27b8325059e0c744cc81a3095a0dcc4a181cf839e0af41d7818509050c762cc876286070a542c0835d06061374415859d105a120437e89bb0ef625bc40b82cf01960c743f086af0cb6186c364875c89bb0c0c14a85690b0211c44dd875d102e066c37e877b12de0a02181c2950ad21ff40cd86a7090226ec18188fd054613741cf80af0bce26b442845e7815e0e7c3bb89170ca218444b488f7017e056c39684df898a18c226ec295090226ec47e819b0dce1be420a80b311a110561c8885110e2245a181c2950ad21a9c24089bb0ffa066c1ae8443059e0c0c18e85e70de10c7624088788607106422f82a30c6e0e7c05788d70c2a19ec32a863900720c0c13581f90d5e27fc3c8821d12c61fbc3e0815f02ae05bc2d6891d082a0114497430380720a8c22f84190ed61ddc16289270406111c46c82dd09ba137c181831c8c6f0a8c22f84190dce1be43c882c50722056c37184c503e22294282832909ae18da353c7fd0ad20a5439786a711fa26ec24284710fc523f614a88850336179c1d7889b115320644e5877c910b1bfc44286f08d4f0a540cd86a71152151c1d389bb117e11c447e877c8e5f0a542b487fd120a24544dd84850e5d245614a88d58d4e066c454c8a913962352482c443052a15a43fe819b05a20a8c16686a711ae195446a86af1152151c1d388fd8546235c30a80af10a2241430780c110c20e1e1c3834306c923562ce877e914f0f6438e47fd852a15a43fe888b0f4e12044dd86e50e8e1d640658585113b0e7c09880a91402245a445c7510ebe22161d7889a8ffb0a542b4835d08861b943d3848113760b3c3fe875110f30ebc19c848305ca0c3450547fd852a1e9c24089bb073e1d1c3ac86af0caa213448b80a90b091e9e2ce87608e5f16743f246a78b3a1c022b4c2950abe166438182f5068a0e4c3b180af0f0209ac0fc890b0ad218522f3c76f13961f722b4c84d06c5144e0fc8956888b0e4448b4323846e0f64289832282bb0574442419b8472066c11b8247048a1112191c72b0ad218c418384bb064516161ec870886470f1434742f588160c8c091881c839f0bd40e7422d878e2512083c22d020d105609589a482bb058420a401f803e1bba02bc98b0ae20042010c05702ba010c01089848abf16642ce88388a9f25241b344cf859e120a256c477097a0dcc21d44838906222a101c3450722080a0d1c373114d01d603a81a2886f0ee41a480ec85d70a8c41042958b020d7414a40cf896a0aea01bc3a908fe0baa014c029057900d601a80ce806700d4019803710f10fce2d38760852b0394118c59f0eb506de4a089948363169c380419b8ad202fa072c0e50f5a06c44ac41058902019435f84c10d0610f40db81bf0f4208c4296852f0336018403d8121045a0a540828096846312040b3843d0d0214a429784230462259a0d8c0e50f5a1ea437583f303610ac62678966836303943d686eb0f520e7405782b10f6606ec47b87690c1e278c43087ab13ea1e8c3d984810f5a0da448c829d0f5e231c2a7843b08822274184842303060cfc0d8850487e70ac40dd87b302a60e7405784810ed2278c42887ab0c1e27d443087a306d20a8c14e87af118e1102158c0e5142d05ce23d817284cb0f841e68966837706ec2b485670aca1c341f08966837708dc3d988930afe1cc44d587fc8323178c2e440e581ca05262cf8599104d051e0b5811f8082063a072c0e51365039e2b4825b133903962cf86fb0f8a1b3c0c882370b3a209408f87a704b2131438f89830f2625a42af826503f6181c307884910b2187435385df0c5a2354114828b01ca) (ReplayFast.packedGroup 6 0x181c33c830309ae163c00288c5141a0ffc19b881b07aa0a5c15c8819142a103c40b847b115d12661c6839d073e22bc24288bf0fba27143ef4433851e02fa19bc4e50931048e01b8123059e098c3c04123850a00dc3c08321006e098402784c7066e0e7419085130c1e177c1308037009e131c19b84330432030c0fc89d70276207443086070cf209a4133801d0ffe1b640578005134e263c091896d0b1a0ea420084d709ca139c3f387ed106a134e5078045060224842d882c78c6a0b1a263c5130c0e194c42c81f9003a21ba224c79304c61de219ac42d0a650c863a385430642112413082630e92131c3ad80cb0a82013c27d858f07ca2604054870904b60f3419a44c78196013c27d83930b1e0f942e9865b0b7a073c2c244ad8b1a0efc183857f091a0bfa253c3070baa15fa23bc3d50d250bfe17f847688d30c1c2344499941a0f5441f43218642098c3a344958a96163c2c6857f08021234292852709a511de00884a685ef23142a582f7104911a62bf848d0d25112601b8762866f2074462882686430c8401b82cf04c21d6446285a70eb50cd62b9857f07e21a3a188c22f0b1e16341838401092a0c42190c76104c200dc16787590a96163c2c68401080a13a427287630d6a1a3c03d824f8986093a188c01309310bde2c7858d060e100427282ba859f158c2b7879a806f0b3c02780370f06013c01b8765015e0d141c9857509c607e449c42cf806e013c40f804f006e169441485a30abe20ea0f9c33703e62152160c5a50eb50a3e0fd8938851b00141478797051906b61c98371007225fc4c440f3821603ca028ca0d0d6a23142c7858d08ee1d641f284e709ca0e4c3af82cf0d1e14f41eb870901521f341628751075e179a026c46b127500de01b82630e8e10ac05789690c1e21842d1877f02c227144b58776806f0a142d181ad085609a4133804f003a02fc2b7826106ba28b42d282890b1e16343ad86d109ae139427484e703f2144c411860710b2194c43788150802101415d807b066e01f416b838d073e24f43ef847f009a11f402882c1006d0b5e36787f30b6218d4289860f0bbe181c33c81f9015e001449780db0432030c1638519083e27443df42c7889a112416b82c6849f0cdc23e41ad8b4606b2088c10b022227ca0d6c0bf0ade013c12781ad0a2e143428a85590ab600742b882610b1e163450683e507fe139418882f706021a3c14b8289015e0e4c27a4311918a163427382cf09ca163c1f28a0d0e8e0c84349877d12ae0e4c19a86070c1e194c430820312061dbc14e83af08fe0b9217bc2610b1e0f94462826704d214ec25682f70ba6196c308861b0a2626a43a9831085ef1fbc23441ad817e093c2b7804f003a06b42b84287815e144c1c981c7819621d20d6c261017e15bc462824f0b1e16341f284e7059e06b417b838d073e0e4c19087dd0a7615e20d6c2610b1a13942c783ff141a0a1c0e382670e8e1ae43498335035a11f60f6885c835b126c26384bf0e5a1dec0ad81ad11ed0bde13080bf0ade23142c684e70e7e163c1f28289049e013c23e87470ee21adc35c8321015e11dc1a289f300fa0bda23ec261118a1634273873f0b1e0ffc1f2852108ee11f439f852103da120443487ba849f15bc130804f049e09243b08709003a163450684e507ae1a3a2bcc5e708ed15c613087610efe2314057896d103621441f286070ca6174a29dc00b0006003435a868b015e174c27888508a43002c001800d0d6a1a2c057834509eb032c4f944ad80fa11da23ec6a50c221a7c32985d30a261d62045c64912d5017e02f808a88ef163c2c683ff0fe111a63e086cb0c7d0c864628776863b1cf4462873a86231d3431f401f803e23da16fc33d0dad0ace2b88a3e83a7093c0e9423f847e09344654029846e122423b84c102ce07c40df8683062200a2156c4bd06e612b423b876c84d716b4377815511e9074e12387628293087410f816f02da2472086c0e301f903ee0ed88e281df183c4308578809f043424288fb021a013c43980ee809f167c07d80ef009e0f440a485210b3a11a4258414980ce0432027c149021a03bc1d682cf009e11f429d8067875a246a027c0ef021a0eb4167848501f616042ce826b0672120c2f382e5009e06240c282ad0a16142424684f509aa074c1e9806684d7166441c4231814e21420aec3530d3903ee0868101063a0574086867f05be08c4159859f04d503b607680fa84d720543bc882104d6032c19087330a050ace1d6848505650c8611b878b10a2056c053873d04ba1c7a16fc58105be03942c0832085cf1d6c2d28762856721cc1598555059e0b9c29dc185113102860f380a0881326b410b410d863a1604086853b07460f4420485e1059914ee0868885063a19fc0ae87f7046214ec2cf88148a77167c3bc80cb0f320f7c38f415d821a0f4418e410d81de220c29d815d115a26ec240810c81df03bc18e47998262029c3a740ef8b020b7c0ae88ad0eae19fc40380ef014e1dd40658798917b0db447348ad8b0203943ab48a9932e1c22422c0a71089222e1e4868e910b0c74135888307a22882441c747000a05743ba44af91261d82177c4af09460bba083c5710e25017602e81070f8521f625f843a8fef1fdc3ef87f7072e1f7220ec41d088d219e0b388668ffb032c42c86530ff9170e00280e48857)))) (q (q (q (ReplayFast.packedGroup 6 0x7de3b186db006e1e0414087891039064619c83fd0749007e00f804d02f3013c00e8037085616943ad85130502181c048885909ba05ac3fc80598f9211ac273845508a60e04491404d807a190c02c403d82c21204273804d007a193c06688470a5205e422780ef8d7609fa00fc037003e035421585a50eb60a04080809081ab0ebc24288ae803f007c3fc80c3859a271402cc8ef006e00e4140809e8073168c3b0401f806e007c215837f0b4a1f7c3ad87d910461f143f980af03f21a9c28980c70186181c307885910c202e426e892f02da05bc09b87d50f7d007e1668037009e271439f801f026e00e43a3870b0ede1df43bb80af073e0d141628937073e02bc027801d11ee255c4b4815303ee02fc2b7805907ca0fec4af8655109a235c222829d0ef611cc4a98441097e0bfa01cc039015e07e4353851305020354303860f0fde1f043ee881910b221843ea8148803f0b344e2873f081600dc02781910e8e1dac35b870b0ede1df43bb80af073e03bc14586290c5618b43298843109a235c2ed820312ae263c00f81f59326197c1fa40ef83b603bc24081f481df0d141cf80ee83eb22bc162839f015e013c00e895712d207dc28d80bf00b20f94208895f0a12196c32a865709ae16f446b863b088e0b6c07040598ade01620c8c039015e07e428982870c0e183c3f787c10fba206442c85df073e283c0708045029100e6205801d0e121ad43a8875f0eb21abc01c865b017e186c240856f121601440fb844f00b21624423414b8c56210c31486530a261d443af86af0eb1048e3af82810ef901561b8856f078e23142e7827d00a90446289810f83f2181c4978859017301140218148810b18a414540398a8215741c9834506e2032c100821f03ea0a9c30a86190526187c4268659044e08a401c8084813f168c40d4059878e0162042c3b7021e052c1fa865d013e0d8a02cc58b09ca0f5c17f405589ca0a5a01bc285009e015402c803702621d941438782806f01540278729022201641c98345006e20f41308765015e021427d8307079a24e405c81f703f612443ce411180b20e4c1a2804f006e015441e84fb0afe096c3b2879d015e0a3a042c25b0f3a24dc4b4407f8182073a035c131015203f201ac0a90b7a038405481310b7a17c40e780fd01fe01fc01a4059809e015401b883d09f61d9402c82370a55016602780550f0600dc41e8263103e01643b281f9015e20a41ce813b04d2099c28989d70c1e18342f7886110a601ac24d85a7107627d426284bd0fd21d14418836502b60a8c4f4406b8f3a13ec40186dd0afe096c394893901fa03fc21b807f0321016602780550f06098c3ce826904ce00dc41e83d90e5204c4054876503f2091c4ab860f0c1a17bc42989bb074e178423d88370b6620c41cf85dd125e126c1ec87290c620f541e28745127203fc05c834700b201fc243878680ab0214190804f003a098409184fb0b1e0f9400280af049e26040658393068a0c0c035823700aa10ca035c3bf08d101560428321009e0074130812309f6163c1f28005015e093c4c080cb02760c0c02a806b02221234451870b11ca07dc2be84ac8223013c27d858f07ca00140578981019604ec205835d07260d1414681ad0afe18c412d83bf07c61cb418a896b0f9a0c042ec86670ca2169c070840d0c220b544bc8645065d0156112877106ba0e4c13084fb0b1e0f941a2828d015e001408881ad04f21234451870b11ca01540fb872d04b212b213cc2250ee213ec2bf863104b61cb402a870a849f013c190812309f602141278283098e04c44468778849f021419080af068a00141c9804f003a098409184fb0b1e0f944f980cb0ef2283423b83e505721df420787cd115e0b14242876e80ab02bc13c88f10c4201542da897883ab169c3a04085850a048c027801d04c213ec2c78303010a02fc1318777118a1004202844903aa169c3bf41d58d7213a4272807b049e082a042c32102461264027801d04c213ec2c783e5060602bc0ea80850eee1ae44628401080a1de418a86670b4e10343bf832909ca1a4c261847c83ab04c409d81d513060f3412d85730afe0fc415d41d5918a229a042c3210a26183c2ef826904ce048c24c804f003a13ec057826101b6086419b81d5010a234c40a40858642048c02784fb003a099c13481d5015e07e449780050a26181c42c88f90c1e19ac43085ef044a09842c783e505ee096c12c82d70b4e1fec042872485af007413084fb0b1e1004289860f0bbe02bc06d80c303f224bc30688530606135c18e882505ae11bc3ef8a0f008a1efc0aa8471129e208418882b905750c4618684c911550b5e289860f0bbe02bc06d82190c0e19e4002882305ae285421a882085ef163c2008573062215fc24a8209040e0fc42d3880483ab02bc0fc892f000a144c303885911f2183c33588610bde0894130858f07ca0c0c27281d50fde205417b825b0e3a02164be80fd081a021421b42f78ae60efc41f41d584c20c0c27288a10a26183c2ef80af01b6086406181f9125e0014303885911f219ac43085ef0cf208941f284d7080227d417b825b05ae263c0ea897d01fa103421b8319010b02140c841d5800a1c540ea871709a61c8a16bc0af03f224bc41187df008a0b5a17bc9f50606139427b85730afe0bdc0098009002219b448c8626866f) (ReplayFast.packedGroup 6 0x120423e8847091a0f5c1e3868e80330134027801d006e006400f8179043e00cc27d80490b4e0ae43b0404989ce1aec2c583bb080d007e00c804d009e007400f837102f2087c27d8499020200d402485a7015204c401b804f0ec21dfc36a87fb0fca144c0fc86a7062a183c4978939018e18ac30a866710c201141a3828b09ba0da40e182d90b6219942064049888602a409880370eb61de43ef88250a2607e435386070c1e212449780c710b218f4316804509ba0a2c0e184fd03ca13fc18d873d05ba22cc175403588d61f2402c84e702fe08cc11d898d0a5e109c17f403380ee1de200cc01f009a00640198a13006a169c3bf8285103500d65098779050a2052019c019009a00cc01a810106fd00d600c804d003e02a40988037020200d445d80a9026200dc2d387610efe1f2c3fd8755022100d63ad80c30fbd00ce0de8832803300dc01a873f0032048c40c4019809a0d74027801d090215541d882d11426007c0548131006e00cc00c876b0d6e1ddc3a387790ef6239415a81fd03fe194431786110b7a0a2c47b80e10106057c0244033809a0d74027801d090215541d8801f00d6087c50980a9026203dc01b84bd01620efc00c86b90eee1d1c3bc831511ca18ac153828b01f6113a00cca13015200dc03b8019011621fa00cc037026200cc05487ef0eb20c5428981f90d4e18ac30a860f125e0874063828b0bde21840b6816f010603fc00c85c680ef0a0c3ad406b942610ac1428090806b27d4166804d06fe0dc400f80a9026200dc0358077000a01fc01a87b90fae1f8c3b787e103f20c5449782ab0c5618541458083029100d605480351056208c3be8919021f21c42894035800a02a4098803701860c54315867b0bb20a2c0e780e1141e011408787710ef6106448c845f038a00d4328410f81520c5430a851303f21374307893902da05bc4308291123a28d43fa40c3800a1f143f981110ef101fe0278481009a27d41bf801d003e02a407b835d016210041aa83150716176403f4077809e27d40358481059a01341bf84f7003a007c054813101ee00dc1ae86b30ea61d443af87470eb614fc03b80b10eba106448c845f0c8e194432686790c5e16f42f888530516073c07080ff0bba071406380450356180a058c3e3014312f418683090a46110203bc40106aa01dc1c5897d01820642035c04d06fe007c17381f70b4a1f7c00280a9026200dc2d2842b062a1f143f9882303f2185405c892e809b01341c688af07260e7c24288bf138a1f72026c04f003a007c026806b01aa030c32182cb0296013c00e80a9026200dc087876b0d6e1dc43a3876f0efe02c43bd889d088a0324328862f0c220a2c0f080a08163013c00e803711662794396817d03ca02c4145829d1385043e01b80cb021e073c4f285d702d6088a0a5c2cb088602a409880370eee206c3ac87dd129607e435386070c1e212449780c710b218f4316804509ba0a2c0b581c309fe13f44f2831b05ba0a8c40b40c381aa01ac026801f059a271439f80a9006e04c406181ad0246102c027814b0ed61d1c3b7877f08c21dec23d82110e5a079414586290c5618b43298843109a176c1018979131e07d20a5c131006e052c140810f05161d8423d821103ca1caa087c03701960a043a8889d0eb9030e39f80a90eee1fbc3e087590fba2064087894a809b007c01b806b009a192c3c0876313760a0440e404d81aa0134061406b81aa007c01e8161138a1cfc0548131006e0a341a281ad050a048c4b58a030ed61d1c3b78651019203141478939058a16f42f881fd0f9a283c2d5806a851b1cfc3bb87ef0f821d643ee81111031076625e890d0881064632481ce824310b414c40fb867603ea08cc8c507fa152c3e881d9136220041ea828d023209fc0c88121059a0e2c298835505fd0a361ea854b07fa26c4462837104fa0f1414b4285868a281203bc037068614741c580c10a1d007e146801f006e01dc142870b05021c742d3871f007f1e2401f89c4850b00dc1ec82850b4e0a0c3bc4285879a0f841ec80af006e0d741b881010932261c18a86150bb2169c4c487c50fe61de415d87df03f2144c26e84871272183c1a3886106d20a8c14f82a510421a5c362816d10450a0e1408814849f056c21c4077851a001400f8037009e007403b87110e2e1c2c39281f90a260a04303871d10b2040426e871502d6093c02c871f0e4602e44eb4077809e0074146801f09f600dc1ec83e1079a01dc15c82d509ca26c4511858c80ef0f3401b804f09f600741ec80af000a0dc40808499062a185403b877f104a1f2c3fd87e503f2144c4eb80b90c1e20cc430847106d2246414e8283115620b203bc101079a0f8403b820b09ca12cc4d8858d080a01c413f833f039a141a03bc3cd07c202bc12d86690afe0a1414184b30a2601dc00480110c1e189c430891885ab1a4c140883e85731dfc140881a854f07e40fd8766851b0a343ad85a7003e1c243b083e1051a013c27d801d036e096c1e6857d041613944d8858d024a01c413f8407039a27d419f8506851b161400f42878b4e1c92142c4a70efd0a0e292866d096620b213cc5410ff9046608c827e849f1c741fe89b11095007e00f821f8ec607de0fb8781104e00143e787ff006e278c0fc8513103a275c303854b10b2269c26e89f502d61f9c02c80b91069)) (q (ReplayFast.packedGroup 6 0x139c06640c3902a205c40d83ab03a2178440c40758032001c2b18581003a1fac3de8757000a07e403a813b0186034c40580550c0e183c42488590bbe18b40d985a70516201c40781e313ea00d402887db101a0e34507814881a7006406985a7101d034e23d83e1097a0f34360817309ca060c28240c38ac6098413180bf04b60c1c2bf83cd07e21b0203ac019116901560ad878a800f015400385a50f01001e02a80c300aa122420580190b4a20443b1800700ea20bc0ad878b0c0e21640d986f5103a02de1d1805080eb1d8c0fc80050db21f3c3ff8019102212242c0801d027601d440e80cb072e242c01b86150c32216405589a71086177c32c86291172037c14587e7059601140ee878f106a0b141bd83eb13f205543c5407588f616041d18856800f001400c881104c2098c05f82cf000e20bc0ad878b0c0e194c2d3883900a20e341d1881d019604da003c581003a11ec300812100ea001c10380f5084a20e41a8829480eb1a741a980b7041203c44438107046a01d4069413784c60b3c1308581003a22e44b6858d0fce0f94273837b058a20d2090c47b0c02160400e80f707460d3c028883902a2001c358871281f71d643a8875f058a09e2070c01d1121030e2d2874280ab030c09b812b0b02006402a80bf047e048c2c0801904c60804070882710121f143f986cf0e7a15743ad85a3104a120442b83a3102a06cc30a88430c3e05640ca822681c3160400c81210b0200640c883d30aba080413180190eae168c40780e1101612ac431886c80ab160400c805510221d0c3c080fb104d015600c85810246006424480550e720f4c39e40558032160400e812b0512168c02b800503f2015440487c50d9e209424088b910ae1f7c1c683a3102a0b2c06581b30e5e185430c809d0156210c32c886d04d6208432f878f10460b140a540558032168c02b83d303f2006440780e1101621b430388591216201c1eb805481c300643de86c7000a160400e8909064a220401e87db100e0e3440680cb03660b1439786150c32027405588430cb209ac3d383790cbe03820acc91f02aa247c0ac89f882970de41bd80e1876a0fd2061c0e1017e08fc2c080190242048c13182010186209c40485a30aba2094240875b10ae0e8c40a885b03661854421814a818700642c081230242030c0bc8191902203ee3b183ab033a1784240847b106a03ec41c417981aa155c00c85a300ae0f4c100826300321f6c4078481007a26ec457880d100e0e34162885b036609e430a86070297187c48f81a7044d03862b78581003a006424481210246030c413875b10121b443e287f30d9e168c41284811172215c3ef838d0746205416580e11046139c35d878f06de162c20381ed05e6135428240e1819607e400282c5147a0274055814b036609e430b86190bae181c314863b0cb2037c48f828b01c20dea0a5c0cb000a099c134896d07ca0dec32d86110b7a09ac06f80450b75048e3c085a300ed04863a185a300fd030e1e980c282231d8c41a80fb83a220ba061c01910221d5c2d181f9101e120406180fb101621b43038859121626ec40340fb890200142c0801d003224244408325007a1f6c1c68807101a0b1406581b304f2185c30c85d70c0e18a431d865901be247c14587a701c30de4020815303b60f9428c818f08b2162a061c581003a0064130858d141a13941eb86c0811709844b6858d01070f9426b87c680ff1ce43a0806b0e7901de3ba87790efe01ae240819c80bb201c02cc1c710a1015e3ab875b0ec20eac028c481115d007e0af89108033013c00f80190eca138c11b84fb0a55013602585110e55012e12582450e11012603d832703de017200fc04f003e13ec00c82370092091c122819b00961c1c38f8893050d012e00c819b048a013c27d82370afe15cc1e68925009e13ec00c8237079a09142bf804b0b4e149a025c34b09660752024c01f0032012402588b1017d012e02784fb003208dc191875b0e12092c395889307e5012600f8019046e0f640db83f30eb500de065874e803f007c02480370dea1d8c05780050db61e2440e878101aa0d141c980cb0fce140c30a8619109a177c32c890301ba0b4c4a64049803e006412480388067059403081b5037e067c1eb84d080530824014402f88f6182a014c06501e20d5c1598334803f007c01b87810066209c09d8763015e013c00e801903a61c9c2448429046e00dc1ae81f10902215c1c6874f0182032c40e8101005200bc273835b046626343f6402f83e2019436d82cd005e14c4104838b0d3a1004170818c805f01942b7802f089e07cc02482fd024101260f8806505c2015c0c6829a80671d8c3c081f901aa00f417a87e70c6e20d200fc0190492007c160403180960594018402f8ade163c117837d033e0cd200fc0190492013c00e81d30e1210a42b7801f00a100ae1ea80af06ba068c156815313fa12f41b98475005500660278019006620a4017890e8067013c00c80370066207c3b282810f0500ce00c804f0eca0e9c01b87830a261a9c30780c110c226ec00e847b117e16cc1c38830805f013c00c87d3100600dc1ae87830eca0014057851303f20a04303860f103e21644308033105216944eb883d13ea1fa405c8837005e246441840338032013c01b87830eca0a042af881e803f1ad4227833d04fa) (ReplayFast.packedGroup 6 0x2740fc871b007e02fc2ae82630366185430c88430c3e19643c5822704520514024812b01ae017603f89128093098c0d9861510861e2c0fc855d0c3e089c0a285ad0bf616a4302822910b6168c0e0819903d20bb40348912807f0064408809b116e160400e82570032201c02e81b30c2a169442188090f16054c01f827b04fa01240378888807f15bc01f858e80bb095c032856f04c225b44e786a900c200fc1df811b080d00fe032856f04ae273c354816500c207ac50683ff007e222201ec01900662044003809b0e321c6c1b885a50b46202440783a7090207c4192803d02f20ce4116403f80c205940f787a100621f0c18786c280670064408809b116e1dd401f8807006604ec1cb805c8067001c00c881101361dd445b803f100e032c36480bf0ade214430388590366098430785df0b0200744048a0d12da16341ff803300ba03641c683990082168c3ed880f09ce133a019c56f0032049c098871b04ae01944e786a902ca01840f5888903de1f0c16f87a100661334361403f8032169401f409b80321d5a042c87510a101fe1dc83b706ed00de1cc80cb0a820b1422f80371382175c0b5811f01bd01ae1f2837a809b0adc43e40378196194c13c837b07ca25b2010c01d11720e8c49e87c9059a024a003c007006e0084035809b009a01fc3968747014e02141d58176810b22bc2f0847b0efa1dec50d815b128d01fe03f8131010a1cec39580a700b20e341cc88af090a1cd2042c581014a02142d3808a810b22bc2428084811704c41c683ab0eb6029c02c408583ca04c42c0801d0ac622bc2f0845b08f60214053805907321dcc0e887e0810b1d443af875d0732106404580fb0109029627b87590b4e2054061847b0339026e03f813100321ce43ba880704961d5c05380590732284406a87da80ff006401a85a7007f00fc40440778b4e2022035c021000e00642d3806a806b040401a4021806e1604003801902220084026872b0e721cb43a0807f00a20e8c0a7873a804304c42c0801d0ac6006412580210eea1dac35b87710efe01dc3a3848100a222e42058005014e0e341d181370ede1ddc3bd815b042e13e4303860f0c1a212402180450cf2177c2f788530c5a036c06280c90136098414581dd07da16c42e4806d03fa106c34385e30bf202943be817509ce1aec0a6858b080e065c0d483b301d9029622f82c514722914223409b8606228426b877d0832117c279402184960084058811902a2092c0c888af075a0b2c1c681210262160400e80b90196053c35987530e9a1d443ae80cd0bae17fc314887f01be029404d8041008a065414581db03ba03e43af84e711d2263444540f98136029406585410832117c16289c102d605b40c785af0b5a054c34385bb07d60dec3e3865b09c2045c250848b01f206ba0cac74d0ea61acc130826704d225b445085c907ca1d7c2d4816d072903363a880cb0596216432980cd01f6086c27388dc819b1504130896d11420f944ea875e817322bc1c6824b02621d6440b87ef0f821f7400281f9014e01540ad86070c1e24bc42c86790bbe010c02280db032a083406680b903b6126c2fa8818832b031c3e087ef0d96098413382190606228448e85b109ae206420d82c6832312040a8c761029e206a090c581003a11ec4578121026e1d840a7c0a703f224b209bc3db0ac612f41e4814e82430f6c40d84bd07920db4473883e823302c409885810032015c053811902a206740c88824823307e42c0847b115e06741d6814b0fbe032c51e40b1826200644078757100e01440fc80a701960e344f340218202008401ac3a3115e11ec45f80928043006408c840b0202092c0988581003a158c3f587bd101e1f6c3ab848100a200d41d0800503f2029c406832d0162202c02a815b0832117c01040b181620ef41df83bb071609840608798823304641d183d100a2209208cc563101e046440441118b02007400c871b0e0e1c2c39288b9090201440268709071a0e8c002871d0196044439080550c0e216432981b304c225b445083e50b7e0dea088c4bd117a01e2010c6070c1e0084497879110b219e42ef804505a6052406d821912e500de01b85a70b0200642d188110e861e04413819d08f611c4088406b8b021c6c383870b0e3e0eac0ce85e108f61c8c38481d10e4100de003801900d604ec09088110f021c9c41c80510ec60e341d18005014e207401b80cb10fe25fc09b4121800e1694035c581003201fc0908811107201ac413412180321604083813100ee0934090815100ae0644407819d1049064605388510c1e177c0988019032a064401e814b00a1065606580db071a01420c8c581003a05e445c89f110110626060872e82f30b340bc8809012620520bcc581033a271440341518b0201dc2408485117e203c3f280931036015c06581f907dd041e3928481020d04862c0801908f6215c1c68057020e04c405388510c1e177c06d80cb0242052e40483a3102904861c683ab13760172083c71b033a1c7a077c4e70a92193c49d8455089e14a44e980ee81e3120c1e181891289034e294884080eb14fc32d86570c3618ec110851b0899001e00c800700ea0f7c39c40758032001c2ba80f701a601d417c40d3848a0f7c3ab4075800e0f7c03a40cd8596205c3ee815b00aa181c306885910a6137451c816b1032))) (q (q (ReplayFast.packedGroup 6 0x26c4f14077815a1f5202cc7b30dd601643d180990f5a0e843e4855510ae1ec429a85430a8e1eac3b480cb058a01dc32d85bd0e9601f42cb87b507be016c43f870e80df139c1ad806f12cd02c60fc800505460e7c05786bd0f4a0d1422280cb1372191c328804510b216f40d9822101b603cc0e4813c8133102c02c87a30dd61ecc35e87a5137622bc3e488570f5614e43d88399058a1da4065874b03f202643d480af0d5e174432d816f0c2216f430d885101ba036c0d981bb0d120114085813c81330f441e9870f09da029c42880990c0d01663d98059067202c40b080f081631ecc3d486eb01620e4c4fa87aa81631ecc02c87690e961ea437580af067205844dd82e905ca1eac020829d01960d144dc40598e961eb437587b3016227d442b87ab0ed20e5c50f87b503760f7c02d887b00b101e6398888f00f102c6457807c814b0e7405780cb0bd2182204fc0cb0ca609e43ca859106f5026e0dd82528133194c1cc80cb0ffa160c1bd40918f6608dc0dd8253020a00ea045c51309e21aba043c317042901fe220849b0ed21bac42889e1109214544b2407d8b861eda03cc06504ae184c061869080ef0fa41bd407387920daa038c4d9083901be2b7858d0b1608cc13083e50f56075c3b440638f5202bc1cf83150bb20b44037806300e603044f7870e80df102c03883e10e1e02f40374071800a213c2b180e480c71ea44cf857f046e01c403980bd00c501ce132842308f623ca031c40b00c60f8a038c0af08f210d422087ab02a60e6c4b5406f82661ea41ce805b0afe08dc18a85d901b6030435f847b01ea21dc21d84410ed214bc0a98169112e0bc430780970bde0432031c3c1077a11ec07a843b088214bc0b480970d210186027805d90260064382405b815e029c02bc7a907be1c3a028c5950f69012623685490d9900fe5158595033900d644a844480670d141c989dc802f09bc00ac1130a05003e18f868509c1001e003800f0066012400a83df006a00fc38683d10b4e005a013c16702e5005e3bc8027002d00fe1ef82590c620f442b984bb13060f2417d8079096220fc123803e809300542d383d10eb500ce0078007006600541ef80370e1a00d401c877f0e4a206c08c8131007f029c1cb80588073158c2c0801d098a12040f883c90a0a0f6c272820a806f18c41e485268067001c0078563006600540d280190e8e00d445480570ad21d840c884c503e222941e4850506121394347403384b212ba00ac563003200540198039006e02fc03b80190eae1c6c38c823d071a04c41d3880700b21dd201bc01904b218c42b984bb006d00e601980190ac6005438d81310f7a1fac45785e108b6121423d818703160e1440687750eae1f6c4058419048e1c640fc88510c0e1834424885910a618b40978039017e098c44f81e7029100e612c86390ae600de36083c500ed00ce00c8563002a1c6c2c0801d101e1dd4449848100a208dc12c88a501620c2420989f507c60cfc018c071077d005612e83e101a215fa007c03100c200c401f8039000e00cc018802f00de160400e88b90fee0b2c02881f10902003c01d82a7017e0694131801501ee012436d8827103a20bc3f3813b03661854421820f02a600dc41a80538c9e01c4077404984c6001400c855d0b4a052c3e286cf1042032c0d986c90c2a1864055809d1086187c32c8049041e08a4095815700b900c601c800f017e01bc01985810032102c1d5805100a600c41e980a70e4e168c08340538032048a018c6c90196027c40e400f807200cc03f800f0756014c018803e80a701fc019800f07560e340378015007f10ac3c04015807213dc2c08019002a029c39385a5020d00be0f8848102ce219c2608465084a142c171808700e605ec0174031806613b44d380278756006438f808b029500564c184ed00b2024440e400f807201fc276806f0066001c028800f002a269c00bc71f014e009a00ac5810032102c06a8123115e11ec0c5818708b606042f0840b00a213b42c0801d00320054001803f089e01f400b805b0062029c30a829d0e4e041c39187210ce2106434c403f800615bc50680530b1e163402d806307fe0024277807a802b0afc00a85310a5a24fa00ac2bf06a602942d18014801f014401c807f09da01bc04c800f134e009e4c185810ef2205442b8059090a1fda007c07f00de00e40198007004e02ec007803e804f00e401988af0316061c2f08581003a102c04c807f09da01bc0038019004e014c091807d90a21ccc00b40538ade28342c683cf0012067c24681b8802f07e400b8003000a098422781b300fa1fbc3e08149103100fe457818b030e160400e840b013213b42b7801901760d4c1048533007e123c24984970b1a06e4130805302462144397860f019617bc38e813101fd01fe0198007013601fc4d38033000e095c0f880b9018705940c68681079612d400440b9800e00cc04d80650c2601fc2d2869c80ff0eac12b882700fe0f2c3fc816503e21a04067818c80ff0f7403f40a582ba0afa04dc03300a20f4c030407f80ca153c350406f806a00ca034c4b912a101863fc86f480731d8c01982c10b0206742408038807f16040ce83ab0bc211ec216403d874604042f08857059a11ec04940338066026400c88110f7a1b1c00381a50eea00f440385530196026c45b87190156) (ReplayFast.packedGroup 6 0x1ea4057857f046e144c307886112d61eac08085470f4615541cf80d906d2261c4c7829d08761104050842302a600b413282d3009a1c3a068c5290aca159c427811f08f619cc08d401b81a2006a096c0d1093904660688118805b0344016412b81a2188a094c0d10c7d049e06885cc80db0344036412381a21902090c0d10b75047e2b38565099200440048013109e10bc336859d0d21046e0278966823314fc0a440bb874202ea08bc4a9049d015612280548223102c1f1410d88160ec2085c40b067d04262058406819b04fc066410787f20332082c3c7019903fe1e280cc81f7104c06640f9867a033207ac339019903ce1ff80cc81e30fec06640ef87fa0332076c3d5019903ae1e980cc81cb050406640df87b2033206dc3d1019903661d380cc81af0eac06640d5862627b2069c3af0199034637987a5009e001c40140cf85461e42066c7ad0df6013c0038828818b01dc2c540c380ee0034044c58d0b16141404481250132073413f40c18f661c040278007107502ee02289288007000c0f640998006113a03dc00300f5014e03a8099087d012602480528173178402940b19136014a056c4430e6d02ae4f28052814b193c02940a19156014a04fc36f00a502763e48052813713ac029409988ce014a04ac54900a502462a2805280ff11c4029407d88ae014a03cc45100a501de273805280eb1084029406f88860b32006c46b00a5002e02780070cc5000e00186df009e1afa001c00d0006002c34880070d5901ae0fc824712b90196120894a806b056c01a405380a61ec2031c1fb0455014e0278053106d0166063812901b500d601a894e80a7001c37f404d82662112020c4630045006e06580af03f20014323865110b2194c30885bd036608844a6821301ba036c07981c9003602042e0806d058a17e40a1403b8a8622e201bc0b90e6100ce00c8007102600f440f402f846e083c10b81fb014e1e1412d870e805711ec45783d10f6e1eb42cd80228053133425c896680471ecc240874b0dd601643b4855100461e8c05689f1075a1eac3d687a9015e25d404c889703e2054c05281470af5008e3d9848100b215441c6874b000a1da437586bd0f4a1e7c16880230f560b2c06580290f6a00ac3d7803700661eb41d8802f0e62165c3db878f0f620b1401d878500820984136826f00a6181c329837b07ca163c4d885290ada01344b340538196001448f815902a601bc4a985d701a6194c035858e8083157406581f9000a140c39782790c2a1864053809d0156181c30f865904d608a41bd83e70bca0fac075403b8f1e1ec416280cb000a1af43d2879f044a014c04e80ab0076140c13c86190c0e1a7c32c891f06f20f9c0aa85150b5e0bbc2bb403b8ade1e7c3d286bd0196089402980ab013a1e3c3d882c5000a098401d858d0b1e135c1f2837b0cb601d430885bd02da247c135806f0b52054c13080cb0d7e1af43d282750f6e15bc3c7858d0b1e1ec426b83e5058a0dec32d80750b7a05ac0b780df0b76010408481ed031d00ee13080cb03f2001435e87a50f3e04b409c803b123e05640a982730392254c3db822101a61e3c30c858f0f6219641f289d480a707e4002808510a21cbc09681390077181c2cb88591346188a019c3ab00661ea201bc09109d900ae3a5802905a2008c16587ab0f66120402c838d0ed21bac01b803b0056102c1d587a901621052015c7b50dd61eac06582d105960e343d987ad07620194031802a80771ed43b480cb0f0a00ec02988c30e5d018e0318a1c80cb1c3c27681330109014e00287690d7e1e14029885f0f62181c162845f013d00de3a580290f6a1bac3b480230f56032c16882cb03f21ecc2408059071a001435f86bd0f4a1e7c05780a7013a02ac3d4870f07561eb401b87b700c600ac3c2803b0aba019430a86191086187c2ef8659041e055c2d6806f136a08a402987b1058a0dec1f383eb122501be022813901bd019606581f9000a1af43d2879f03660884130864f0f620b1422f816d004a0252031c1f902b621b425586070c1a216442981b31472098432787b0806f1ecc24080590dd602bc3d483ab143d00ae03c87b280531bac3b480230f56032c3d9848100b20e343a581bb006e1edc01487a907561eb402d80850e5e04cc138870f01ce1e12014c7ab05a20e34375835d015e10541d8802b0f5d008e3d9848100b20e343b486eb0e960e8c1d387a90f5a02bc01181bb0a26183c43089190f5202bc16887b30f5e231c05081d900c605a415e40238f66120402c83a30e960e9c03e85810dd61ea405787ad0ed207e41c686bd0f4a1e7c3da80290f5e00bc398825313c2144c18a89870a2a14641a386070c1e212430a88610d460da403b8577053a0c1424d84a305de01fc45586970c4a054c3d8816d029a064c011820509ba031c13b40298f66120402c83a70f5a0e8c3d487b50e961bac057807d0ed207e42a8842f1232191c328864d10b2194c308885310be144c44b886d0f0a08dc04d84ed023a054c447868100de01943d880290bba1a4424d818c81631a240584039814e21fa01bc7ab0f66150c00285630b021da40fc84c70f5202ec30380c10f5e21ac3988037007103062a1858108e604dc49e40bb81960e642b188590ca6242c130858f11420f944ea87b0817312ec15840ad8f6611fc1d480588133)) (q (ReplayFast.packedGroup 6 0x1ca007c00d09ee008c112813b0472003c090400d8ac6002c00084f70046003404e80e5018a043425984c308020022007c13b01be13dc011800b0006158c00085430902003c050809700ee0c2408880310215003e00c806d017a056c22f82a308321e42005c00109ee008c2a1803b001e0cc400a800b13ea004c0a380090276001c37b8141079a1b8200ac00f06620cec27b80230a8602fc1a080990d3616342c7800909d2100c03d400f801611fc04b847f115e13dc01189f5029223ac01d8001000e04ec06f86f7138e07e40a6400b89ee008c000803b0b4a1c0c00c88108003034c00040038de200643ed400189ee008c00386f1000613dc01180070002160437b80d701c1000e27b8023000e003404e811f00060292000c4f70046001c00085430df20364448400186ba13dc011800702760e440078481017a037c000895500d61b8406a8105066500061ae84f7004604ec007800701be1bb405e8581006a09241c883450d56150c0a9800102d2058c28b855b0016083c04686070c1e2164329886104060f9400a896d06c60fd426e80b502061972000c4f7004604ec00386ab001e120401a8153000202fc124801707220d141ae80050a8602f40c1816902c6061406f800b03f201ac3c582090dc2181c329868d0406105c1f285331362162c2c7835909d2026417f80cd01f2017a000c2490aba000201ac0270e05005e1ae85570ade047400b80bf02a6000200bc56b01e202f2000c391068a0b14002854d11c20a4c20f86070c1e187432988610406253408983630166000446783b70091003e2a1841908be003c4bb866f0cee02ec308856f0711003e0038543001e005c2b18702802f117c1c880c2801f001c355815702be117c151841907220d1416280050b0203d42ab856f017e07ec28f85cb006a17dc429863b008e185400b88d90bba16e4223849f02de003a07ac45f0722150c06140f18a5215b421f843d061e0cca069c58101a604ba074c399068a04c2009c2fd0ad60422004c0130011038e183897b01fe259a060c5a10181037e3b4877500321b9a05ec0bd1015025604a878c80231ed42d0802280130044004800b80161a52061c34508320a8c05d8360817b052c3d7406d834a01b2051c4df025500a6014812a80d301a409540a1912604aa04fc1a504a5025e452812a812b12ec095407784ba04aa02ac259025501260518960802b045400a40358be60dd2013c6eb009e1b9402a885708b600d437481fb0472009c37e80490e021aac37680df01b6025c37086f7090e1c64495860f0c1a218442982a900ee02541b382a3090a1bc204ac51906be0d241a38123010d01de37586e51256183c4308239051e0da41a282a30df20404378405581ae1bdc06c86f9068a0e3401a86e90dd608e406f8593051d00d601a812b0c6212ec04b4027806a04ac0138096806b0284375804f006a1bc4069848510ad00d637286eb00921c0401a86f9027a11ec37e81170cee184402a86e6806b00d406f86e0806b0d74024870101ee1c6403b80350df901de0d286eb009e1c1403b825f08f6022203bc97b012d01260248705009e1baa024c481012e23ac07d88ae8007025403b800d000603144d885290ada0ccc024817f1319000e00680950b0e000c07780f101860c2c07a809f0665025e07f80968143036c37b409781da0cca035c34500d5022637080bd0dd61bdc09b80b3126604ac457838d0a86034412586e700d60e3c1a183450c1e049437c85ef10c204f41b48135053a03f42d380e3018212f404480a10882237c2978169046a1a541308189012d01b6030804f036211ec00e80d1097a256c044825f09ca271a031c24100da04a42fe80e90ac203f42f585ed0c3a21240318217028a06620a6c6e104a223920a5c0190df905261d681478df2006440341438a8e007402787aa828307ec12088e4827f059c095413d8a8e03642aa40bb8a7a0b143298679137a080a021c2c50c7a02ec29e89c1019605b40b7804282771b94003874a826f1d2c02781370ec904e624d84a90c6204aa09bc0070dc9011e2fb863b026e011c2e285f88213139408489b081cb025403b8088819b03340724125884a081c29941098b1a04940844137888e112c0e581708247007c091413180360d92095c7310dc6013c00387448163034c05840dd8c1e18344308853140d027e165809e810b091c118408180ea10f202cc2190392029c428860f0bbe016406e8085010204aa02ec7b707be0172097c47f10ad049e06c838281cb039403d4121800e1bda079c55d10c9000e07985890006142208fc0d301b20b2a062c0950189041e0698906818f035c42b402d8e9600b425b80c70f1a1ea2021c2c5065618f432c89f706f20dec021834d07d616b409040c78dd61d2c09780c70f5600b4265873104a2047c26484b712ce1da4289897501fd031e01684c9096e259c01186eb018e10044608106818f10d43d1854706e200b4265873104a2047c26484b712ce0ecc24d80230d7a03441cf847b0aaa1da406c81f90a2604cc2cd832b0c1e183449880850f6e2184335867d008a031c2c58369081a135c16d83f70a0219840ef8126825f1d2c01684b704ca1c3a08fc0af0dd5046e1a2839106c5028621d843d053a054c204402d88f61da4375802d005622f43c6402d88f6008c3cf86bd01a2) (q (ReplayFast.packedGroup 5 0x2e411b800d0832144c36980870c1e007c43080190259008600d87a30e961af43b480090f5e1bac07487ab00460a8c02080af073e00c400280dd0a2608dc014867510c20d941a1813d002e22fc01040298e9600243d787690dd602bc00d87a300820a8c1cf86bd01d21eac0118031000a03642ee80b8800b1d2c00d87a300121ebc01185a10f6a0cac35e87690dd603a40a1839f015e07e402082a3000a1e7c01489190556191c328864d10b218442fb8853112e0b740ab8037093604e42bf8785133e0194023403785860a8c2ee843100fe0b2420b863300fa16a40b581a0806312a40ad80dd112d00a611b800d0a2621c42db402180a200c200dc4850e961af447d86eb0ed2006c3d540098e9611ec0258053001208dc01b8689013e013c0348029055e00844b3402988820084014401b815e006c4b5404f80a611ec3d1874b0dd61af43b4804f027a1eaa027c0af0036046a004c04f0046165402986eb001211ec3a5801d020e04f43d1876901161eaa029c02d0021012e0258023003a1654027c02d0f69012e09f874b005a027c02587a30dd611ec3a5802d0f6a002401185550ed2022c3d585a101b1012e011802d0f6a16840834009804600b43da80090b4202c2004c6eb08f60244016800902fa012c055400988f6024401680750102014c14e830f0012259c24680790097012c16540098ed21e8c1cf87b50e96002400580208063007401881268097004409e400d80ee0032024c3df0019011e1f0800c8007163c001403b8b1a000a017c09b0005001e003802e806f03440714035848603ca00dc393003500ce12a8878804f00cc3d44001800e009c38180011191009e00380010e02169c01340338dee001e0278007000500c607780028043041400640198152263a00bc0ed01fe267c01b857e802b03ac27640038006000447f4003802a204c0018001011d005638280190f6d004e122825100ad003e075800d8dc21c3c003804f0e51002e00080c08007036c41e400189ee00040018023009e1c140058729026e1e0c042860f0bbe00e4019400b800613dc0118001009e01744d74009815e095408783688007000427b84810046013c0638060800313dc0118007000213dc01188cd09ee008c00780bf0016000c1e484f70046003c05f800b0006002427b8023001e02fc00580030ac600042a180b70211002e2b1825b01ce00644df4003801a004c05e841909ee008c005800308be003c05f80a30276012c0ad80070dee033c373401389ee008c005800f017e00042c0893d08e614dc086825b06e200cc044400987920f6c004400f800213dc01185430b02003c0108013000e) (ReplayFast.packedGroup 4 0x8003000e02e2001c005004e00243d780030f6a008c23d803e8013000c3da8005004e008c0048485007d002603787a30046000c3da84a508ba10bc3a58005004e1af43b486eb01261eac06583991382002c2ca80090066029c01a805880171d2c00187b5000a009c00580148013001401380030f6a002c0074007800a009c06b80110007000c011859b000a036c0134003800a009c375803d0f56002406b874b0ed2000c13081b30c32177c01c80488007000c0028027003a213c01d802f0f19000e00280270dd600f43d5801d0ed2032c03387a3005a1ebc020874b03f2002406b8399109e008c3cf86bd058a001c20c8043004a057c001861904c20462004c005004e1bac01e87ab003a019c3d18399109e008c3cf86bd0056155405c87af08b610643b4874b000609840d986190086036a001c003010600ea003c005004e0eb43d183a30f560b1401180d70b3602b41c6841908ba1e7c35e8009002608dc0068055000e029c099804d0f0a181c02281fb0cf2021c51e844700e20a8406484db00c5004e4278005004e02542bf40099436004c02d8946800b008c3a580090f5e006c3d182a300821da437580af073e00c435e80e90f5607e43cf800501b2008425287b5002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313457 : (runProg 6 (evenMask 217) (s2313457,get4 s2313457 0) p2313457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h110 h122 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313457 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1248 57),Z2420,Z3530⟩,⟨(R u7 Z339 7),(R (R Z1604 u91 91) u96 96),(R u124 (R u84 Z2691 84) 124),Z3820⟩,⟨(R u110 Z682 110),Z1905,Z2882,(R Z3956 u76 76)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2201,Z3211,(R Z4048 u91 91)⟩⟩,⟨⟨⟨Z61,Z4147,Z61,Z61⟩,(R Z1365 u28 28),(R u121 Z2516 121),Z3609⟩,⟨Z446,Z1724,Z2760,Z3875⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121),Z3974⟩,⟨Z1067,Z2241,(R u64 Z3278 64),(R Z4066 u96 96)⟩⟩,⟨⟨Z141,Z1506,(R Z2593 u122 122),Z3665⟩,⟨Z493,Z1763,Z2792,Z3914⟩,⟨Z799,Z2059,(R u57 Z3015 57),Z4013⟩,⟨(R u7 Z1132 7),(R u110 (R u101 Z2311 101) 110),Z3351,Z4087⟩⟩,⟨⟨Z290,Z1553,Z2653,Z3754⟩,⟨(R Z572 u28 28),Z1843,Z2830,(R Z3939 u76 76)⟩,⟨(R u84 Z891 84),(R (R Z2138 u46 46) u58 58),(R u57 Z3124 57),(R Z4030 u90 90)⟩,⟨Z1191,(R u110 Z2375 110),Z3439,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1280 121),Z2432,Z3564⟩,⟨(R u71 Z370 71),(R u64 Z1616 64),(R u37 Z2710 37),Z3829⟩,⟨Z705,(R u110 (R u101 Z1933 101) 110),(R Z2910 u128 128),(R Z3962 u90 90)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2221,Z3257,Z4053⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1470,(R u121 Z2529 121),Z3614⟩,⟨Z453,Z1729,Z2766,Z3881⟩,⟨Z759,Z2011,(R u121 Z2939 121),Z3979⟩,⟨Z1079,(R u124 Z2257 124),Z3319,(R Z4070 u96 96)⟩⟩,⟨⟨(R Z164 u20 20),Z1513,Z2616,Z3708⟩,⟨Z500,Z1791,Z2796,Z3922⟩,⟨(R u1 Z827 1),(R u57 Z2074 57),(R u121 Z3036 121),(R Z4018 u90 90)⟩,⟨(R u7 Z1146 7),(R u110 Z2361 110),Z3384,Z4092⟩⟩,⟨⟨(R u7 Z304 7),Z1559,(R u84 Z2677 84),Z3760⟩,⟨Z609,Z1869,Z2841,(R Z3944 u76 76)⟩,⟨(R u84 Z906 84),(R (R Z2143 u46 46) u58 58),(R u121 Z3138 121),(R (R Z4035 u91 91) u96 96)⟩,⟨(R Z1205 u20 20),Z2388,Z3449,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1311 u28 28) u58 58),Z2466,Z3570⟩,⟨(R u1 Z398 1),(R u37 (R u1 Z1677 1) 37),(R u101 Z2736 101),Z3839⟩,⟨(R u7 Z722 7),(R u101 Z1938 101),(R u57 Z2921 57),Z3966⟩,⟨Z1023,Z2225,(R Z3261 u128 128),Z4057⟩⟩,⟨⟨⟨Z87,Z4157,Z87,Z87⟩,Z1496,(R Z2562 u58 58),Z3620⟩,⟨Z457,Z1751,Z2780,Z3902⟩,⟨Z770,Z2049,(R u121 Z2944 121),(R Z4002 u96 96)⟩,⟨Z1104,(R Z2271 u76 76),Z3328,(R Z4074 u96 96)⟩⟩,⟨⟨(R u84 Z186 84),Z1517,Z2641,Z3715⟩,⟨(R (R Z540 u76 76) u91 91),Z1818,Z2800,Z3926⟩,⟨Z859,(R u121 Z2096 121),(R u124 (R u92 Z3088 92) 124),(R Z4022 u90 90)⟩,⟨(R u71 Z1169 71),(R u110 Z2367 110),Z3390,Z4100⟩⟩,⟨⟨(R u71 Z320 71),Z1566,(R u124 (R u84 Z2682 84) 124),Z3776⟩,⟨Z631,(R u101 Z1890 101),Z2855,(R Z3948 u76 76)⟩,⟨(R Z938 u20 20),Z2170,(R u121 Z3149 121),(R Z4039 u91 91)⟩,⟨(R u84 Z1221 84),Z2401,Z3458,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4142,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1358,(R u57 Z2490 57),Z3578⟩,⟨Z440,(R u101 (R u65 Z1703 65) 101),Z2748,Z3861⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),Z3970⟩,⟨(R Z1046 u5 5),Z2232,(R u64 Z3268 64),Z4061⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4163,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1501,(R Z2567 u58 58),Z3653⟩,⟨Z484,Z1757,Z2786,(R Z3906 u91 91)⟩,⟨Z776,Z2054,(R u57 Z3011 57),Z4008⟩,⟨Z1125,(R u37 Z2294 37),Z3337,Z4079⟩⟩,⟨⟨Z267,Z1535,Z2645,Z3722⟩,⟨(R Z567 u28 28),Z1831,Z2807,Z3935⟩,⟨Z881,(R u121 Z2109 121),(R u57 Z3110 57),(R Z4026 u90 90)⟩,⟨(R u71 Z1175 71),(R u110 Z2371 110),Z3433,Z4104⟩⟩,⟨⟨(R u71 Z332 71),Z1579,(R u124 Z2687 124),Z3784⟩,⟨Z657,(R u101 Z1896 101),Z2862,(R Z3952 u76 76)⟩,⟨(R u84 Z950 84),Z2194,(R u110 Z3192 110),(R Z4043 u91 91)⟩,⟨(R u57 Z1239 57),Z2409,Z3505,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1251 57),Z2424,Z3545⟩,⟨(R u7 Z340 7),Z1609,(R u84 Z2692 84),Z3823⟩,⟨(R u110 Z687 110),(R u37 Z1908 37),(R Z2906 u128 128),(R Z3958 u76 76)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2217,(R u64 Z3221 64),(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4148,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1366 u28 28),(R u121 Z2519 121),Z3610⟩,⟨Z450,Z1726,Z2762,Z3876⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121),Z3975⟩,⟨(R Z1072 u69 69),(R u124 Z2252 124),(R u64 Z3279 64),(R Z4067 u96 96)⟩⟩,⟨⟨Z156,Z1507,Z2594,Z3670⟩,⟨Z496,Z1765,Z2793,Z3916⟩,⟨(R u1 Z814 1),Z2064,(R u124 (R u121 Z3026 121) 124),Z4015⟩,⟨(R u7 Z1135 7),(R u110 Z2356 110),Z3352,Z4088⟩⟩,⟨⟨Z292,Z1554,Z2659,Z3756⟩,⟨Z599,Z1855,Z2833,(R Z3941 u76 76)⟩,⟨(R u84 Z894 84),(R (R Z2140 u46 46) u58 58),(R u121 Z3132 121),(R Z4032 u90 90)⟩,⟨Z1196,(R u110 Z2377 110),Z3443,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1282 u90 90) u91 91),Z2435,Z3566⟩,⟨Z386,(R Z1627 u28 28),(R u37 Z2716 37),Z3830⟩,⟨(R u7 Z713 7),(R u101 Z1934 101),(R Z2911 u128 128),(R Z3963 u91 91)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2222,(R Z3258 u128 128),Z4054⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4153,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1472,(R u121 Z2532 121),Z3615⟩,⟨Z454,Z1732,Z2771,(R Z3895 u76 76)⟩,⟨Z764,Z2028,(R u121 Z2940 121),(R Z3999 u90 90)⟩,⟨Z1092,(R u124 Z2261 124),Z3321,(R Z4071 u96 96)⟩⟩,⟨⟨(R u84 Z179 84),Z1514,Z2618,Z3710⟩,⟨Z503,Z1813,Z2797,Z3923⟩,⟨(R u1 Z830 1),(R u57 Z2076 57),(R u121 Z3037 121),(R (R Z4019 u90 90) u96 96)⟩,⟨(R u7 Z1148 7),(R u110 Z2362 110),Z3385,Z4095⟩⟩,⟨⟨(R u7 Z305 7),Z1560,(R u124 Z2678 124),Z3762⟩,⟨(R Z621 u5 5),Z1870,Z2843,(R (R Z3945 u76 76) u96 96)⟩,⟨Z917,Z2145,(R u121 Z3142 121),(R Z4036 u91 91)⟩,⟨(R u84 Z1209 84),Z2389,Z3451,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4139,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1312 u28 28) u58 58),(R u110 Z2472 110),Z3572⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1678 1) 37),(R u101 Z2738 101),Z3840⟩,⟨(R u7 Z723 7),(R u110 (R u101 Z1939 101) 110),(R u57 Z2922 57),Z3967⟩,⟨Z1024,Z2227,(R Z3262 u128 128),Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1498,(R Z2563 u58 58),Z3644⟩,⟨Z459,Z1752,Z2781,(R Z3903 u90 90)⟩,⟨Z771,Z2050,(R (R u121 Z2945 121) u122 122),Z4004⟩,⟨Z1121,Z2276,Z3331,(R Z4075 u96 96)⟩⟩,⟨⟨Z247,Z1518,Z2642,Z3716⟩,⟨(R (R Z544 u76 76) u91 91),Z1822,Z2802,Z3928⟩,⟨Z864,(R u121 Z2100 121),(R u124 (R u92 Z3098 92) 124),(R Z4023 u90 90)⟩,⟨(R u71 Z1171 71),(R u110 Z2368 110),Z3424,Z4101⟩⟩,⟨⟨(R u71 Z321 71),Z1571,(R u124 Z2684 124),Z3780⟩,⟨Z635,(R u101 Z1891 101),Z2856,(R Z3949 u76 76)⟩,⟨(R Z940 u20 20),Z2183,(R u121 Z3150 121),(R Z4040 u91 91)⟩,⟨Z1224,Z2404,Z3467,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1362 u28 28),(R u57 Z2497 57),Z3579⟩,⟨Z441,(R u101 (R u65 Z1704 65) 101),Z2753,Z3866⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57),Z3971⟩,⟨Z1051,Z2234,(R u64 Z3272 64),Z4063⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4164,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1502,(R Z2588 u122 122),Z3656⟩,⟨(R (R Z487 u76 76) u90 90),Z1758,Z2788,Z3908⟩,⟨Z777,Z2056,(R u57 Z3012 57),Z4009⟩,⟨Z1126,(R u110 (R u101 Z2304 101) 110),Z3338,Z4080⟩⟩,⟨⟨Z285,Z1536,Z2647,Z3724⟩,⟨(R Z569 u28 28),Z1834,Z2813,Z3936⟩,⟨Z882,Z2112,(R u57 Z3111 57),(R Z4027 u90 90)⟩,⟨Z1182,(R u110 Z2372 110),Z3434,Z4105⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1594,(R u124 (R u84 Z2688 84) 124),Z3786⟩,⟨Z673,(R u101 Z1898 101),(R u64 Z2874 64),(R Z3953 u76 76)⟩,⟨(R Z969 u91 91),Z2195,Z3193,(R Z4044 u91 91)⟩,⟨(R u57 Z1242 57),Z2411,Z3521,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1253 57),Z2427,Z3546⟩,⟨(R u7 Z341 7),(R u64 Z1610 64),(R u124 (R u84 Z2693 84) 124),Z3824⟩,⟨(R u110 Z696 110),(R u37 Z1911 37),(R Z2907 u128 128),(R Z3959 u76 76)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2218,Z3237,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4149,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1447,(R u121 Z2523 121),Z3612⟩,⟨Z451,Z1727,Z2764,Z3879⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121),Z3976⟩,⟨Z1076,Z2254,(R u64 Z3280 64),(R Z4068 u96 96)⟩⟩,⟨⟨Z159,Z1511,Z2601,Z3691⟩,⟨Z497,Z1773,Z2794,Z3920⟩,⟨(R u1 Z817 1),(R u57 Z2067 57),(R u124 (R u121 Z3027 121) 124),Z4016⟩,⟨(R u7 Z1139 7),(R u110 Z2358 110),Z3357,Z4089⟩⟩,⟨⟨Z293,Z1557,Z2674,Z3757⟩,⟨Z602,Z1865,Z2834,(R (R Z3942 u76 76) u90 90)⟩,⟨(R u84 Z902 84),(R Z2141 u58 58),(R u121 Z3136 121),(R Z4033 u90 90)⟩,⟨Z1197,Z2382,Z3445,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1309 u28 28),(R Z2457 u46 46),Z3568⟩,⟨Z387,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3833⟩,⟨(R u7 Z716 7),(R u110 (R u101 Z1936 101) 110),(R u57 Z2919 57),Z3964⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2223,(R Z3259 u128 128),Z4055⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4154,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1487,Z2537,Z3616⟩,⟨Z455,Z1749,Z2772,(R Z3896 u76 76)⟩,⟨Z765,Z2029,(R u121 Z2942 121),(R Z4000 u91 91)⟩,⟨Z1098,(R u124 Z2263 124),Z3322,(R Z4072 u96 96)⟩⟩,⟨⟨Z180,Z1515,Z2620,Z3712⟩,⟨Z514,Z1814,Z2798,Z3924⟩,⟨Z833,(R u57 Z2080 57),(R u121 Z3039 121),(R Z4020 u90 90)⟩,⟨(R u71 Z1163 71),(R u110 Z2365 110),Z3386,Z4096⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1564,(R u84 Z2680 84),Z3763⟩,⟨(R Z625 u5 5),(R u37 Z1885 37),Z2845,(R Z3946 u76 76)⟩,⟨Z932,(R u110 Z2154 110),(R u121 Z3143 121),(R Z4037 u91 91)⟩,⟨(R u84 Z1215 84),Z2394,Z3454,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1313 u58 58),(R Z2486 u128 128),Z3574⟩,⟨(R u65 Z418 65),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3841⟩,⟨(R u7 Z725 7),(R u110 (R u101 Z1940 101) 110),(R u57 Z2924 57),Z3968⟩,⟨Z1025,Z2228,(R u64 Z3266 64),Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1499,(R Z2565 u58 58),Z3651⟩,⟨Z460,Z1753,Z2783,(R Z3904 u90 90)⟩,⟨Z774,Z2051,Z2999,Z4005⟩,⟨Z1123,(R u37 Z2287 37),Z3333,(R Z4077 u96 96)⟩⟩,⟨⟨Z261,Z1519,Z2643,Z3718⟩,⟨Z553,Z1825,Z2804,Z3931⟩,⟨Z869,(R u121 Z2102 121),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R Z4024 u90 90)⟩,⟨(R u71 Z1172 71),(R u110 Z2369 110),Z3427,Z4102⟩⟩,⟨⟨(R u71 Z330 71),Z1572,Z2685,Z3782⟩,⟨Z644,(R u101 Z1892 101),Z2858,(R Z3950 u76 76)⟩,⟨(R Z942 u20 20),Z2191,Z3158,(R Z4041 u91 91)⟩,⟨(R u84 Z1227 84),Z2406,Z3469,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4145,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1363 u28 28),(R u57 Z2499 57),Z3589⟩,⟨Z443,Z1712,Z2754,Z3868⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),Z3972⟩,⟨Z1054,Z2236,(R u64 Z3273 64),Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4167,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1503,(R Z2589 u122 122),Z3658⟩,⟨(R (R Z489 u76 76) u90 90),Z1760,Z2790,(R Z3909 u96 96)⟩,⟨Z782,Z2057,(R u57 Z3013 57),Z4010⟩,⟨Z1127,(R u110 (R u101 Z2307 101) 110),Z3339,Z4085⟩⟩,⟨⟨Z287,Z1546,Z2648,Z3752⟩,⟨(R Z570 u28 28),Z1839,Z2817,Z3937⟩,⟨Z883,Z2117,(R u57 Z3112 57),(R Z4028 u90 90)⟩,⟨Z1184,(R u110 Z2373 110),Z3436,Z4106⟩⟩,⟨⟨Z334,Z1595,(R u84 Z2689 84),Z3789⟩,⟨(R Z675 u46 46),(R u101 Z1901 101),(R u64 Z2877 64),(R Z3954 u76 76)⟩,⟨(R u92 (R u84 Z998 84) 92),Z2197,(R u110 Z3204 110),(R Z4045 u91 91)⟩,⟨(R u57 Z1244 57),Z2414,Z3524,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1279 121),Z2430,Z3563⟩,⟨(R u71 Z367 71),(R u64 Z1615 64),Z2700,Z3825⟩,⟨Z699,(R u101 Z1932 101),(R Z2909 u128 128),Z3961⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2220,Z3253,Z4052⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4151,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1469,(R u121 Z2525 121),Z3613⟩,⟨Z452,Z1728,Z2765,Z3880⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121),Z3978⟩,⟨Z1077,(R u124 Z2255 124),(R u64 Z3284 64),(R Z4069 u96 96)⟩⟩,⟨⟨(R Z162 u20 20),Z1512,Z2615,Z3707⟩,⟨Z499,Z1787,Z2795,Z3921⟩,⟨(R u1 Z823 1),(R u57 Z2070 57),(R u124 (R u121 Z3028 121) 124),(R (R Z4017 u90 90) u91 91)⟩,⟨(R u7 Z1143 7),(R u110 Z2359 110),Z3382,Z4090⟩⟩,⟨⟨(R Z295 u69 69),Z1558,(R u124 Z2675 124),Z3759⟩,⟨Z605,Z1868,Z2837,(R (R Z3943 u76 76) u91 91)⟩,⟨(R u84 Z903 84),(R (R Z2142 u46 46) u58 58),(R u121 Z3137 121),(R Z4034 u91 91)⟩,⟨Z1202,Z2383,Z3446,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1310 u28 28) u58 58),(R u110 Z2462 110),Z3569⟩,⟨(R u1 Z389 1),(R u37 (R u1 Z1672 1) 37),(R u101 Z2732 101),Z3835⟩,⟨(R u7 Z720 7),(R u101 Z1937 101),(R u57 Z2920 57),(R Z3965 u96 96)⟩,⟨(R u84 Z1019 84),Z2224,(R Z3260 u128 128),Z4056⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1495,Z2541,Z3619⟩,⟨Z456,Z1750,Z2773,Z3898⟩,⟨Z769,Z2034,(R u121 Z2943 121),Z4001⟩,⟨Z1101,(R u124 Z2266 124),Z3327,(R Z4073 u96 96)⟩⟩,⟨⟨(R u84 Z183 84),Z1516,Z2639,Z3713⟩,⟨Z519,Z1817,Z2799,Z3925⟩,⟨(R u65 Z847 65),(R u121 Z2093 121),(R u124 (R u92 Z3087 92) 124),(R Z4021 u90 90)⟩,⟨(R u71 Z1165 71),(R u110 Z2366 110),Z3388,Z4099⟩⟩,⟨⟨(R u71 Z319 71),Z1565,(R u124 Z2681 124),Z3775⟩,⟨Z628,(R u37 (R Z1888 u5 5) 37),Z2847,(R Z3947 u76 76)⟩,⟨Z935,(R Z2167 u122 122),(R u121 Z3144 121),(R Z4038 u91 91)⟩,⟨(R u84 Z1220 84),Z2395,Z3456,Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4141,Z35,Z35⟩,(R (R Z1314 u28 28) u58 58),Z2488,Z3577⟩,⟨Z436,(R u101 (R u65 Z1698 65) 101),(R u101 Z2745 101),Z3854⟩,⟨Z728,(R u101 Z1941 101),(R u57 Z2925 57),Z3969⟩,⟨Z1028,Z2230,(R u64 Z3267 64),Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4161,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1500,(R Z2566 u58 58),Z3652⟩,⟨Z473,Z1755,Z2784,(R Z3905 u91 91)⟩,⟨Z775,Z2053,(R u57 Z3010 57),Z4007⟩,⟨Z1124,(R u37 Z2291 37),Z3335,(R Z4078 u96 96)⟩⟩,⟨⟨Z264,Z1534,Z2644,Z3721⟩,⟨Z559,Z1828,Z2806,Z3932⟩,⟨Z873,(R u121 Z2106 121),Z3105,(R Z4025 u90 90)⟩,⟨(R u71 Z1174 71),(R u110 Z2370 110),Z3432,Z4103⟩⟩,⟨⟨(R u71 Z331 71),Z1577,(R u84 Z2686 84),Z3783⟩,⟨Z652,(R u101 Z1895 101),Z2859,(R Z3951 u76 76)⟩,⟨(R u84 Z947 84),Z2193,(R (R Z3183 u46 46) u58 58),(R Z4042 u91 91)⟩,⟨Z1235,Z2408,Z3477,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1364 u28 28),(R u57 Z2503 57),Z3591⟩,⟨Z444,Z1723,Z2758,Z3873⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),(R (R u57 Z2929 57) u58 58),Z3973⟩,⟨Z1058,Z2238,(R u64 Z3274 64),(R Z4065 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1504,(R Z2591 u122 122),Z3663⟩,⟨(R (R Z492 u76 76) u90 90),Z1761,Z2791,(R Z3910 u96 96)⟩,⟨Z788,Z2058,(R u57 Z3014 57),Z4012⟩,⟨Z1128,(R u110 (R u101 Z2310 101) 110),Z3341,Z4086⟩⟩,⟨⟨Z288,(R (R Z1547 u90 90) u96 96),Z2650,Z3753⟩,⟨(R Z571 u28 28),Z1842,Z2824,Z3938⟩,⟨Z884,Z2119,(R u57 Z3118 57),(R Z4029 u90 90)⟩,⟨Z1186,(R u110 Z2374 110),Z3437,Z4107⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1600 u91 91) u96 96),(R u124 Z2690 124),Z3791⟩,⟨(R Z678 u46 46),(R u101 (R Z1904 u69 69) 101),(R u64 Z2879 64),(R Z3955 u76 76)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2198,(R (R Z3206 u122 122) u128 128),(R Z4046 u91 91)⟩,⟨(R u57 Z1245 57),Z2418,Z3527,Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313457 ok2313457)
