import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2287715 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107700336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 14564368533) (lf 3211529)) (node (lf 1695889) (lf 97318524526761) (lf 121510733455517) (lf 3260747)) (node (lf 100615985504407) (lf 106115691372703) (lf 1071984270166769830) (lf 3408255)) (node (lf 10805829787) (lf 1679555) (lf 62129856716849) (lf 15436316774))) (node (node (node (lf 10000343173) (lf 13422420040) (lf 10000343173) (lf 10000343173)) (lf 128104447402149) (lf 122060220711062) (lf 3490073)) (node (lf 10805715081) (lf 8855234388183685070992) (lf 1008928926708908190) (lf 3473751)) (node (lf 31337759285257) (lf 581699) (lf 136904835915977) (lf 1572871)) (node (lf 88521357631641) (lf 15906513101) (lf 9445818464107209818288) (lf 131952670539816))) (node (node (node (lf 1368199) (lf 16107044943) (lf 1368199) (lf 1368199)) (lf 130303739076749) (lf 136904298930391) (lf 3326257)) (node (lf 46730922074131) (lf 34638307581975) (lf 9445746397716005191840) (lf 3457381)) (node (lf 972865490711134344) (lf 954873085387358340) (lf 1941613) (lf 16107044871)) (node (lf 1335331) (lf 53331750395977) (lf 7986798647) (lf 12483739702))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 1794139) (lf 3350935)) (node (lf 954846693886673028) (lf 3825541145) (lf 1603340847951921188) (lf 3539313)) (node (lf 121506840682645) (lf 99135754527523827993837576) (lf 7584210991) (lf 123155503644696)) (node (lf 92370051022980) (lf 8855446076609906966672) (lf 141303419248833) (lf 1695930)))) (node (node (node (node (lf 1597573) (lf 1695939) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 103367511432038939215151126) (lf 3244303)) (node (lf 1695903) (lf 132503030849705) (lf 121510330736797) (lf 3342673)) (node (lf 118208171532435) (lf 864796144030826654) (lf 7047274569) (lf 3539327)) (node (lf 10671579287) (lf 1925327) (lf 13577312605488242360368) (lf 100066832859176))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (lf 1044928033423917192) (lf 48934106603545) (lf 3178785)) (node (lf 14027071633) (lf 417811) (lf 53332690051105) (lf 3211615)) (node (lf 84628054144109948558278664) (lf 1630403) (lf 136905372803241) (lf 13422878792)) (node (lf 123708011454623) (lf 14832738445) (lf 974931) (lf 1573036))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 1062944631225090188) (lf 136903762043033) (lf 3473717)) (node (lf 5704458261) (lf 93696104703966975552176150) (lf 843875) (lf 3408231)) (node (lf 102815008792731) (lf 98530627489893313900199942) (lf 925805) (lf 10470227992)) (node (lf 11476983971) (lf 62128917192721) (lf 16712016089) (lf 13893025846))) (node (node (lf 7379382255801213173892) (lf 12819226791) (lf 14967070875) (lf 3211591)) (node (lf 30238247673875) (lf 12752216234) (lf 61029808365639) (lf 3449251)) (node (lf 990878240020267148) (lf 119310502125705) (lf 110620845065368920025317422) (lf 11275567144)) (node (lf 30239724216359) (lf 6107619411) (lf 3187075) (lf 15436562534)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 122610110881991) (lf 3358995)) (node (lf 2214731785) (lf 132503030833321) (lf 6510338139) (lf 3391829)) (node (lf 7895918115861830975622) (lf 141300197630113) (lf 57731273269289) (lf 11274616839)) (node (lf 14966579351) (lf 1679437) (lf 132507192074449) (lf 13087604776))) (node (node (node (lf 7231862348606289805445) (lf 14227767375) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102816082665643) (lf 53332287332425) (lf 3408169)) (node (lf 1543675923) (lf 417829) (lf 12986944728738600517712) (lf 3408225)) (node (lf 84628054252200188107194376) (lf 5704851525) (lf 1080992019110232232) (lf 14227767303)) (node (lf 106113677893777) (lf 647239) (lf 679987) (lf 1409103))) (node (node (node (lf 79791760605864921497911300) (lf 16644735060) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 136903762026697) (lf 3408183)) (node (lf 117108257235091) (lf 12752183462) (lf 7315677253) (lf 3359083)) (node (lf 120409073868947) (lf 7896134315035445444742) (lf 132507057873069) (lf 12483493912)) (node (lf 2751766563) (lf 132506252353741) (lf 7449862207) (lf 126456051843126))) (node (node (lf 95118293049477) (lf 1450033) (lf 6510321755) (lf 3375433)) (node (lf 47832447000599) (lf 1564735) (lf 108203214782563847118569510) (lf 3391869)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 1080995317913600174) (lf 1573020)) (node (lf 88859811084653856798556166) (lf 51132995624981) (lf 3285391) (lf 1597632)))) (node (node (node (node (lf 2483101701) (lf 16107044931) (lf 2483101701) (lf 2483101701)) (lf 89464347826474012186542088) (lf 122060287959238) (lf 3375385)) (node (lf 5436088337) (lf 106114751733905) (lf 105784551419033653416149022) (lf 3539285)) (node (lf 13745439023113) (lf 1153027620231053472) (lf 62129453998121) (lf 12214255623)) (node (lf 53328528793625) (lf 6241755205) (lf 141303419117745) (lf 116559507521576))) (node (node (node (lf 319495) (lf 15033172047) (lf 319495) (lf 319495)) (lf 97318390292645) (lf 119311441764553) (lf 3178801)) (node (lf 10403111059) (lf 1387139474911428628) (lf 141302345490641) (lf 3539297)) (node (lf 720660063086346376) (lf 97926090784102505085681668) (lf 13355938164705535475754) (lf 15033171975)) (node (lf 123708011454617) (lf 1695943) (lf 974951) (lf 15033794656))) (node (node (node (lf 92919001325701) (lf 16644751446) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 123709622395033) (lf 3522871)) (node (lf 117108257235077) (lf 104465886920854) (lf 7315726373) (lf 3408241)) (node (lf 88521223397517) (lf 44535120453701) (lf 1957999) (lf 10201194520)) (node (lf 2751766533) (lf 132505178546321) (lf 210014103650366) (lf 1523779))) (node (node (lf 9961593105864873607174) (lf 1369155862660497448) (lf 6510321741) (lf 3490121)) (node (lf 84022336846697872777953286) (lf 106115691405495) (lf 130857454854342) (lf 3506557)) (node (lf 4228112407) (lf 8560262142083443769480) (lf 62129856946257) (lf 1695900)) (node (lf 127004935774371) (lf 12544200349672429731860) (lf 3482023) (lf 14228652116))))) (node (node (node (node (node (lf 1106053) (lf 2031808) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 990910679573102740) (lf 3326217)) (node (lf 1302663) (lf 106114751783085) (lf 123709890928845) (lf 3342667)) (node (lf 118208171548823) (lf 105015911309487) (lf 130857387475110) (lf 3441023)) (node (lf 10805829783) (lf 1794253) (lf 62129722499121) (lf 16107405424))) (node (node (node (lf 11074084997) (lf 13893173320) (lf 11074084997) (lf 11074084997)) (lf 128104447402121) (lf 1777753) (lf 3522841)) (node (lf 11879456905) (lf 8855301943827497287824) (lf 1004422578034032798) (lf 3490135)) (node (lf 48929945329673) (lf 680003) (lf 136904835915945) (lf 1572999)) (node (lf 106113677910173) (lf 14832738501) (lf 9445818464106941382832) (lf 16644374568))) (node (node (node (lf 1630343) (lf 16107823216) (lf 1630343) (lf 1630343)) (lf 792728653582860428) (lf 123709622509721) (lf 3375413)) (node (lf 5704425491) (lf 65425170161703) (lf 9445746397716005126304) (lf 3506533)) (node (lf 972865490711117960) (lf 954875284410613892) (lf 7584194667) (lf 16107233392)) (node (lf 2617548835) (lf 62128917192781) (lf 7986667575) (lf 12886392886))) (node (node (node (lf 110512261177481) (lf 16644882534) (lf 110512261177481) (lf 110512261177481)) (lf 11745452199) (lf 6376104027) (lf 3547567)) (node (lf 954848892909928580) (lf 1405154423445192728) (lf 1603338648525766692) (lf 3359091)) (node (lf 720662262378037388) (lf 99135754527527676485877768) (lf 7449960551) (lf 126454038577176)) (node (lf 94569074278532) (lf 5839167571) (lf 141303889133792) (lf 14228602964)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 103367511405016791359471638) (lf 3260687)) (node (lf 1695919) (lf 132504104607919) (lf 1008927827197329612) (lf 3227987)) (node (lf 118209782145171) (lf 860289795624386718) (lf 7047274537) (lf 10200743943)) (node (lf 12819095707) (lf 1794243) (lf 13577312604388730732592) (lf 12483625000))) (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957384) (lf 53332287348809) (lf 3211559)) (node (lf 14027202705) (lf 3691405347) (lf 53332690018385) (lf 3277151)) (node (lf 84628054252200188107210772) (lf 1613893) (lf 132506789159081) (lf 1695751)) (node (lf 88521223381137) (lf 8707854109071898083468) (lf 974899) (lf 1409091))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693858444) (lf 123709622493385) (lf 3506485)) (node (lf 5704425477) (lf 93696104730988573316399126) (lf 876643) (lf 3424615)) (node (lf 102814874558611) (lf 98531217785703672605851654) (lf 7584194637) (lf 92369177608216)) (node (lf 93469629776035) (lf 101553310987325458780586000) (lf 141303956185305) (lf 116560447045686))) (node (node (lf 86321394720901) (lf 16040452263) (lf 122060556427418) (lf 3227975)) (node (lf 47830433718291) (lf 12752216218) (lf 108203214782563847118798918) (lf 3187075)) (node (lf 990879889489035404) (lf 128106595147913) (lf 132507192090855) (lf 1409180)) (node (lf 56628540153895) (lf 102157552558725185994768402) (lf 3195139) (lf 16107651184)))) (node (node (node (node (lf 1597603) (lf 15033983072) (lf 1597603) (lf 1597603)) (lf 89462576903014139050622984) (lf 122610110881943) (lf 3490067)) (node (lf 3288473609) (lf 106114751766673) (lf 6510338135) (lf 3424597)) (node (lf 7896026205551422750854) (lf 106115624206496) (lf 7584161865) (lf 11275395112)) (node (lf 14966841503) (lf 5436448837) (lf 141303419363537) (lf 109962437656616))) (node (node (node (lf 1105927) (lf 14228774996) (lf 1105927) (lf 1105927)) (lf 102815948431523) (lf 53332287332377) (lf 3457321)) (node (lf 82814444134824463330082835) (lf 466981) (lf 12986944728738600517664) (lf 3440993)) (node (lf 88520954929289) (lf 4899512325) (lf 1117024664621220008) (lf 14228185172)) (node (lf 123705863938193) (lf 778319) (lf 1666396739890462770) (lf 1695916))) (node (node (node (lf 84122371432581) (lf 123159664394326) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 119311307448473) (lf 3424567)) (node (lf 117108525670547) (lf 12752183446) (lf 7315677221) (lf 3285391)) (node (lf 981871590655615122) (lf 8486430125394151096454) (lf 132507057627309) (lf 12886147096)) (node (lf 303139) (lf 132505178579089) (lf 210014640652382) (lf 131953610063926))) (node (node (lf 112711552966797) (lf 62125695688745) (lf 6241869909) (lf 3408201)) (node (lf 30238650327059) (lf 4228309039) (lf 108203214782563297027211302) (lf 3416479)) (node (lf 6375612447) (lf 7969930299079227113608) (lf 1080995317645164718) (lf 1597596)) (node (lf 88859811120685952352403462) (lf 46734814781461) (lf 3326211) (lf 13423345736)))) (node (node (node (node (lf 4630585349) (lf 16107724912) (lf 4630585349) (lf 4630585349)) (lf 89464347826477860678582280) (lf 999917878962077846) (lf 3408153)) (node (lf 5436219409) (lf 132504104607913) (lf 123710025195735) (lf 3359063)) (node (lf 31337759301653) (lf 1153027620231053472) (lf 136905372803303) (lf 12214919222)) (node (lf 53328528744465) (lf 7315628109) (lf 9445818464107210014928) (lf 117659019165736))) (node (node (node (lf 581639) (lf 15034081376) (lf 581639) (lf 581639)) (lf 97318390292621) (lf 136903762043093) (lf 3211569)) (node (lf 84672462880915) (lf 1499191) (lf 123709622460577) (lf 3375461)) (node (lf 7969714099905612644488) (lf 117111747322053) (lf 16040960235) (lf 15033491552)) (node (lf 123708011454609) (lf 1827023) (lf 974935) (lf 15436447846))) (node (node (node (lf 110511187370117) (lf 126458870415456) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 136904298930329) (lf 3277113)) (node (lf 117108525670533) (lf 3825655849) (lf 7046996005) (lf 3441009)) (node (lf 121506840682651) (lf 40136939708425) (lf 7584211051) (lf 13892780056)) (node (lf 303109) (lf 132506252353681) (lf 141303956250849) (lf 1597626))) (node (node (lf 1187975) (lf 1369155862660497424) (lf 6241820749) (lf 3162443)) (node (lf 87421443301523) (lf 106115691405487) (lf 130857454854310) (lf 3539325)) (node (lf 6375596055) (lf 8560262142083443753096) (lf 62129856946225) (lf 14228357204)) (node (lf 100617059377319) (lf 12544182333624451366932) (lf 3514795) (lf 14362869846))))) (node (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 1761367) (lf 3162383)) (node (lf 1433735) (lf 132503030849709) (lf 123709890928797) (lf 3178833)) (node (lf 118209782161559) (lf 105015911309471) (lf 1908841) (lf 3473791)) (node (lf 12819112095) (lf 1925325) (lf 13577312605488510992464) (lf 2031772))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 53332287348821) (lf 3277083)) (node (lf 14026940553) (lf 450611) (lf 1843297) (lf 3539287)) (node (lf 31338296188937) (lf 811075) (lf 128108608430249) (lf 1105987)) (node (lf 123705863954589) (lf 15906480325) (lf 9445818463007429755056) (lf 12215222326))) (node (node (node (lf 1122313) (lf 2031695) (lf 1122313) (lf 1122313)) (lf 1062946280693907620) (lf 136903762043081) (lf 3391797)) (node (lf 1677893637) (lf 93696104730989123407855654) (lf 9445746397715736690848) (lf 3539301)) (node (lf 1269787) (lf 1630279) (lf 7584194667) (lf 2031623)) (node (lf 6644097059) (lf 62128917192777) (lf 17249018089) (lf 13087719478))) (node (node (node (lf 110512261243017) (lf 16644964464) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 14967087323) (lf 3178821)) (node (lf 954848893111279748) (lf 105015911211163) (lf 1603340847951675428) (lf 3391859)) (node (lf 990879889489084564) (lf 99135754527527676485861384) (lf 61030076833839) (lf 131951596797976)) (node (lf 1368103) (lf 6107603027) (lf 141303352131776) (lf 14362820694)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 103367511432038939215052822) (lf 3293455)) (node (lf 927837191354318982) (lf 106114751766697) (lf 1826911) (lf 3277139)) (node (lf 118209782210711) (lf 141300197744817) (lf 62129454243913) (lf 10201653272)) (node (lf 14966579355) (lf 1925339) (lf 141303419363565) (lf 12886278184))) (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (lf 1044931881915941000) (lf 53332287348761) (lf 3309863)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 53332555800657) (lf 3318163)) (node (lf 84628054252196339615170568) (lf 46734412161093) (lf 136904835670185) (lf 1105999)) (node (lf 106113677893785) (lf 1695823) (lf 811091) (lf 1597612))) (node (node (node (lf 40134926016521) (lf 126458065109076) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 136904298930389) (lf 3522869)) (node (lf 10182981044251920580612) (lf 105015642742935) (lf 811043) (lf 3457383)) (node (lf 120409073885339) (lf 98531217821735768159698950) (lf 7584194637) (lf 11543969816)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 140754200363224) (lf 117659958689846))) (node (node (lf 95117487743109) (lf 16040583343) (lf 1810525) (lf 3260743)) (node (lf 30238650343447) (lf 104466155389082) (lf 108203214782563847118798886) (lf 3219847)) (node (lf 1302559) (lf 119311039013001) (lf 132507192058031) (lf 12215091254)) (node (lf 56628540137507) (lf 1744981) (lf 3227907) (lf 2031802)))) (node (node (node (node (lf 873787397950718084) (lf 15435874371) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826477860678582308) (lf 119311441649815) (lf 3178773)) (node (lf 5435957257) (lf 132504104607917) (lf 53332690001951) (lf 3473749)) (node (lf 1253401) (lf 140750441922736) (lf 7584161833) (lf 1409031)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 141303419363505) (lf 11274936360))) (node (node (node (lf 73735) (lf 14362001487) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 48933972287513) (lf 3522857)) (node (lf 10134659219) (lf 466965) (lf 12986944728738332016672) (lf 3490145)) (node (lf 119307817394327) (lf 5704884293) (lf 1925227) (lf 14362001415)) (node (lf 123708011454621) (lf 909391) (lf 2040021) (lf 14228488276))) (node (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 4228243499) (lf 136903762026649) (lf 3473719)) (node (lf 86321931657349) (lf 12282282134) (lf 6644342821) (lf 3309935)) (node (lf 981886983952621714) (lf 8486466157489704943750) (lf 131957302051020) (lf 13087473688)) (node (lf 2751766533) (lf 132506252353737) (lf 210014640652350) (lf 16644489270))) (node (node (lf 253969) (lf 62125695639569) (lf 53332555767885) (lf 3424585)) (node (lf 47832446984211) (lf 4228309023) (lf 131407277777095) (lf 3441021)) (node (lf 2080595991) (lf 8560226109437932765320) (lf 1076488969238724782) (lf 13423050824)) (node (lf 96218610196643) (lf 48933972254741) (lf 3350935) (lf 1572943)))) (node (node (node (node (lf 4630683653) (lf 2031683) (lf 4630683653) (lf 4630683653)) (lf 89464347826477860678565896) (lf 122060287959190) (lf 3424537)) (node (lf 9731940489) (lf 132503030800529) (lf 123710025195679) (lf 3408215)) (node (lf 31338296188951) (lf 140750441808032) (lf 132506789404873) (lf 1523719)) (node (lf 1297054836638023696) (lf 14027432133) (lf 9445818464107210014896) (lf 123156577386536))) (node (node (node (lf 1122439) (lf 15435874383) (lf 1122439) (lf 1122439)) (lf 130303739125925) (lf 119311441764505) (lf 3244337)) (node (lf 1220629) (lf 34638441930791) (lf 9445746397716005191888) (lf 3391845)) (node (lf 972865490711134356) (lf 117111478853765) (lf 15906726059) (lf 15435874311)) (node (lf 8265006124671624773776) (lf 1958095) (lf 974903) (lf 16107536496))) (node (node (node (lf 110512261111941) (lf 131956428636256) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 136903761928345) (lf 3162431)) (node (lf 702645114753925252) (lf 3825655833) (lf 7315431461) (lf 3457393)) (node (lf 86322065875085) (lf 44535120437257) (lf 7584211047) (lf 116558433779736)) (node (lf 95119098552483) (lf 8855446076609906966728) (lf 141303956250817) (lf 13423296584))) (node (node (lf 1302673) (lf 11216124826914795094032) (lf 12839366271999406669900) (lf 3195211)) (node (lf 100615582834835) (lf 106115691405471) (lf 1071984270166769830) (lf 3359103)) (node (lf 6375858207) (lf 12175328519692063703106) (lf 62129856913489) (lf 14362574934)) (node (lf 127005338443943) (lf 12544200348022960848916) (lf 3547567) (lf 15033958496))))) (node (node (node (node (node (lf 1335429) (lf 1695811) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 103367511432038939215151174) (lf 3211535)) (node (lf 1433759) (lf 106114751783081) (lf 123709890863261) (lf 3244369)) (node (lf 100615985488019) (lf 864796144299262110) (lf 7584161895) (lf 3506559)) (node (lf 14966595743) (lf 1794255) (lf 13577312605488510992432) (lf 11544100904))) (node (node (node (lf 10000375941) (lf 117661166649416) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957412) (lf 48934106603593) (lf 3522847)) (node (lf 11879587985) (lf 417827) (lf 53332690051161) (lf 3277149)) (node (lf 84626873552489231146975240) (lf 1614019) (lf 136905372803273) (lf 13422362631)) (node (lf 106113677910169) (lf 15906611405) (lf 974947) (lf 1523884))) (node (node (node (lf 22541666164741) (lf 2031823) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693907596) (lf 119311441666201) (lf 3424565)) (node (lf 46730922074117) (lf 93696104730989123407855638) (lf 9445746396616225063072) (lf 3359079)) (node (lf 155037179559963) (lf 56630687899719) (lf 893035) (lf 2031751)) (node (lf 11208532131) (lf 53331750363153) (lf 17249018073) (lf 109963377180726))) (node (node (lf 6198790635083801870468) (lf 16040452267) (lf 14832853147) (lf 3195205)) (node (lf 1237015) (lf 104466155389082) (lf 1892455) (lf 3252619)) (node (lf 990879889489084556) (lf 114912455614601) (lf 7449927727) (lf 16644243480)) (node (lf 30239321546787) (lf 5704933395) (lf 3162371) (lf 15033909344)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 103367511432038389123694614) (lf 3326223)) (node (lf 1187857) (lf 97318390276241) (lf 53332690034775) (lf 3375445)) (node (lf 6715326495144419672198) (lf 141300197744801) (lf 62129454243881) (lf 1278087)) (node (lf 12819095703) (lf 1053962173398220994) (lf 132507192107217) (lf 11274838056))) (node (node (node (lf 13221798021) (lf 16644636744) (lf 13221798021) (lf 13221798021)) (lf 163830319898658) (lf 48934106505241) (lf 3375401)) (node (lf 1204243) (lf 466995) (lf 53332555735073) (lf 3375457)) (node (lf 84628054252200188107210760) (lf 5167980613) (lf 1117024664621465800) (lf 1695879)) (node (lf 123705863938201) (lf 663631) (lf 811059) (lf 13423181896))) (node (node (node (lf 40134926082057) (lf 131955623329876) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 123709622493337) (lf 3359031)) (node (lf 86321931657363) (lf 104465886920854) (lf 7181492323) (lf 3506535)) (node (lf 102815008776339) (lf 127008023060679) (lf 893005) (lf 100065759117336)) (node (lf 2751766563) (lf 132505178579145) (lf 25502253148) (lf 123157516910646))) (node (node (lf 95118293082253) (lf 8781505959783715651750) (lf 53332555817045) (lf 3342663)) (node (lf 47830836387863) (lf 12550750362) (lf 108203214755541699262988326) (lf 3375485)) (node (lf 2214846487) (lf 128107132035209) (lf 1080995317913796814) (lf 1523868)) (node (lf 56628540203047) (lf 51132995625029) (lf 3252619) (lf 1572931)))) (node (node (node (node (lf 1089541) (lf 15436636262) (lf 1089541) (lf 1089541)) (lf 89464347790445215167578120) (lf 122609976533143) (lf 3211543)) (node (lf 3288604689) (lf 132503030833297) (lf 6510338079) (lf 3490133)) (node (lf 18143619768341) (lf 140750441922720) (lf 7047028777) (lf 1409159)) (node (lf 1318945) (lf 7315529805) (lf 132506789224625) (lf 13892911144))) (node (node (node (lf 188423) (lf 14362992726) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 53332287234073) (lf 3195179)) (node (lf 10403094675) (lf 303125) (lf 12986944727638820388896) (lf 3514795)) (node (lf 119307280507017) (lf 5704818693) (lf 7449976939) (lf 14362402902)) (node (lf 106113677861009) (lf 1712335) (lf 2031828) (lf 14362706006))) (node (node (node (lf 110510650499205) (lf 131955757547606) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 136904298930377) (lf 3506487)) (node (lf 117108525703317) (lf 104465886920854) (lf 7315726405) (lf 3375473)) (node (lf 88521223397525) (lf 1646665) (lf 130307833036972) (lf 109961363914776)) (node (lf 335909) (lf 123709085524113) (lf 210014640521278) (lf 1573050))) (node (node (lf 385055) (lf 1369121227842846736) (lf 6510321749) (lf 3457353)) (node (lf 47832447049751) (lf 1432179319744348190) (lf 128108608413863) (lf 3473789)) (node (lf 6375596059) (lf 8560262138234951729288) (lf 1974385) (lf 1278031)) (node (lf 100616656707747) (lf 12544200349672429731908) (lf 3449251) (lf 1695936)))) (node (node (node (node (lf 9463472261) (lf 2031811) (lf 9463472261) (lf 9463472261)) (lf 92919941079177) (lf 118761685827734) (lf 3473689)) (node (lf 10805715085) (lf 132504104607889) (lf 123710025162911) (lf 3424599)) (node (lf 31338296188949) (lf 565315) (lf 132506789404841) (lf 1523847)) (node (lf 1297089471455674384) (lf 14832771277) (lf 8892402629997261095088) (lf 126455112319016))) (node (node (node (lf 1237127) (lf 15436734566) (lf 1237127) (lf 1237127)) (lf 130304007577765) (lf 123709622509769) (lf 3309873)) (node (lf 1677893651) (lf 34638441930775) (lf 8302034753247350751392) (lf 3424613)) (node (lf 972861642219094152) (lf 918844288368394372) (lf 130857723322538) (lf 15436144742)) (node (lf 8265006124671624741008) (lf 1712209) (lf 7986798679) (lf 2031788))) (node (node (node (lf 92919001391241) (lf 16644833376) (lf 92919001391241) (lf 92919001391241)) (lf 12819243183) (lf 8265118743802991411352) (lf 3277119)) (node (lf 954848893111279762) (lf 31339772715033) (lf 1603340847951921220) (lf 3482023)) (node (lf 121506572230797) (lf 99135754527527676485877828) (lf 62129856897071) (lf 117657945423896)) (node (lf 95119098552453) (lf 8265082710607389065360) (lf 141303956119745) (lf 1523791))) (node (node (lf 1433745) (lf 1369155862660448272) (lf 123709890977949) (lf 3244363)) (node (lf 118207768879251) (lf 106115691372719) (lf 127558852591782) (lf 3383707)) (node (lf 86441664369572614550798358) (lf 1695949) (lf 62129856913457) (lf 15033663584)) (node (lf 127005875314855) (lf 12544200349672429617172) (lf 3178761) (lf 15436611686))))))
set_option maxRecDepth 524288 in
private def p2287715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc4ce83f70192030c065832b0ea6117448a878d0a2a075c2c384e104e6169c26484cd0ffe000429085eb06e21bb41a28607080e125403c42178b6a1fe423b83e3078a0efc2a489b70ab215f42c089af0b6a1fe42a489b90de618c423b899d07ee0cac10b49b7884a26da4d9c8030b6a1fe43fe89b3100127060cb84b692371c8c3fb87f1137e1d4c032822d12261dc43d481df002a033c0a181ab123526fe23b83e3137d26ce23b854913721bcc3588493096119ee3fe8801136e26cc19585490e461fdc1f6833107c6109423b85b70fe6270428285070a2a1ffc3c689c30ea611744dd8065015626bc4ce80bd02861dc40d0808d0cf6097427d49c581ce102a4e1c477137f03244df49c188ee152413889b90de618c436c858b0b0e0efc2ac8217137f26bc4ce42178fe61524064875308ba26ec3c681d7137a1bd437486bf09c213243ff852109f60dec0f28045042d26f62a485ce93771174296806506f526e623b86f10b9d26ce4d989b78ff226d62da8802936715241f1842508ee26c61fb89af8d2e1adc4d6c6f90b9d1a7e4a886708bef12cc2fb869e9357110420e468391061bba1bec68306f922760eb85150439191621980c908ee04c444e864493530a9416449a7878e0d8a477c2d505a609a447749a5883a0da421049a387c6109c19883fb134323cc26f499f88ba14b40328376933b11dc1fc499b8a4e115c2e6499981da03a42f7499783ae25de15282b88d230cc44bb46458c8a1a44474c2b90b620fe2319c8e90c6526560f2821a932707dc45f499181e2170c16342e782920b9a4c7c34709dd26361498283011921c613b887100f123fe31184de8d83173c311c8ff0d811876374861c8bfb17f4311498b8c0e01e24c4c347130f1324275498585e20c6a2fcc5f90c65260e0ff82d0930307941a284fe92ff042c16a467f8cfe0df24bec89d0d2125ee27289798d7a18c24bbc4c909bd25d6082841e92e712a409549718662144c272496f808a08724aec0b912b925b627185ad07f525a6218896892d70cc446e496986620ffa4b3c10505a5259617882d092c710d4027813092c303241fd413382660892353c1f705a11a0635385f186fa17c4340495f80e6092a4aec18902a9188635b862092b714641e2836292b3041416a49578b8207ac16249558a1607ac10a495383d6144410c49518dfe1a6a32fc2f905d5185630586d30cbd033600080cd0bce1bac30a488f820610720c3c4bd098e061c447494f82020232144c2890119253614f828b011919ee0538261011917a62f4867b06f9252e08289029293157424985d8928f132427049458dda17aa4a1c53b0ae209b413382e8831b063423484a092830f8c204493f83ca07fc43184c90b7213b249ec5ab0bad24ee0378932923706b43d4891b0fad24e60d681af0ff924de1358261045524d63748692924b0a344924933924e0234498c149060a0baa493c231124d24be0da85e1063524b6143831304d208aa495c55d0b0924a60a580ba8cfb19f41be492786060ba248dc1a11212023414082310296056448d492583ba0892491c23305dd246e48d801492430c1416948f585f623d248fc4930bad06060c0890985d60bbc0c28908923b0a04046491b83ba090a48cc3030119245e0fd8303059d2456296890a922708ac0e3822c918b11dc25b46c7918a1b1a488c2f905a5243e0fd808c921b226c1fd490b88ba1732484c2650119241e2ae84ec920b0a44116466d8da619b2481c34f083d24062f285cc86770cec1ce48ff8dbe1bda47ec1f705a90cee1bc837706760f8247dc1b908b6050247cc01511ef0c9c194837691eb0bf404648f38d821b7c34a48ed83f623b2478c25f11df061404648ed85fe0b3a475c28703f608aa474c5f90c91239e1db83b906f123960fe808c91c70a1c04648e18db21af637986bc91bf08b411581c703c50e761bc8377073a0d0a2fbc5f70d6523761f183fa91b713243b148bb91761a4246cc8d9051a0a4440048d98f520a6c3de46378dda18da406c80d0029116622e845910bd235e39988330119235622e845310a1234e37486be8fb71f6c38f801491a31e343d085dd0f45233e14d822a919b117422388589197174c464c6fd0d5d231e440862e918b1bfc36b48c38256193e32786ff0c31230603c837d0c0e1bb433e48bf85a20b540c781108d6b1adc35a48bd8de222ee37986b09173221c36c48b78b0e174c45ac6fd0dad1b2e37486ca8cb317f432c48b38d761bf637f86fc91631b2c3748702915f15742c348ad892612ca455c48d0ba522a638186538dd2194a453c1ff09fd229620488a38e062286374869e913f062c235464d8bfa193244ec6f30c35226e2fd864a8dc71b8c2d945ff80f2014430286eb0bfd22660a482ea912f170427685af05912256037824a8c1f19bc2fac0790bea183a449c06f015922460d4888f83760232446c449104d222e32386f48bf717ec34b4889808a02b2443c6f30de1221635d88838dfe1b1a440c6ff0c9d17be00080790bd61bb430345ed800217bc2f6487f8c9221f636f86c090f71bcc3484879800221de1be85ed0dce19fa323c5f70c8d21d61ed829d0b4521ce379864490e31814375863890df0b9412341a583660694046486d836a0c62435c7dd10d31f8c2afc33107ed07be0f7855f09d9219e20485b1058d) (ReplayFast.packedGroup 6 0x28fe3268a3e9483148427d4a278012289a3f8c7f1057128fe0eb82b8947b124424b88c0947701240cd81309473013c28c821c946f011c10c40b387ce03a40594a3587ce0fe2519c013002200243664a318ffe28be1a7852109f128b651681308dab16f40f48561058a22a42ea456980f21b542b44a2d8c22187a515c3c3118128a600980110d191bce00986f2928b07a44a242a181560a82513c01300221b724b7c68f0d5e0ffc25b832b077e0dea4a2c1e71331183e1d8860f064123de29d8570903f1e543c785ee9037062405c8112902f01bc121481385f20c4c4c6810105a5203e1468312901b27f40084809852620161eb80ac8fe321cc328449b85ca0c34123415182a2126c23547c5829a197a3d6c2a7055217b23c8c149060a0bb23b9c28305260b9a3aac5490f410b9e47a82e701191cce0a18139087a044a397c1d70ed11c3e15282c68dff0a9416246f380221ada376c5ed0a9e19fa375c24704861544009800903c11ba63fb823500121fdc119823500221b320c0c08303011b9e2e18944802b1d0c00a46e58e761b9236fc70d0dbd1b763a386dc8da31c6c36846cd8e461b3235bc73310191ab639b86b68d471cfc356468d8e1e1a8a345c7130d1919f638b868a8cc31ca433e432980860ca21c7c26d11ed0d561dc835486a30ee41a8435387720d4a1a6c72f0cc10c861d8832086970ec41a5434987620d22190c32106990d2e190834a86930c841a4401380260e3a004c009071d0046008838e802b206c00a46e59026005236fc75500291b7640f80148da31f1400a46cd8fe2005235bc80f00291ab640b80148d471dcc00a468d8f220052345c7ad002919f640280148cc3202400a438b87160052194c32900290e061c08014864f0c9c00a40018cc20002320c6610c81180e330860280f31ab403c43eb8dce0faa335c6e70cd5199e376867c8bd71bb42f546638dda199a32ec6eb0cb905fe331817e8c6b198c31a46758dd219d22d9c6f30b65182635b86088cf31adc35146778d6e19e2313c6df0db9184e36f86cc8c231b7c33b45398dfe14e2059c6ff016516ce37285b28a731b4429c43eb8d160faa306c68d07d505fe313817e8167184405946098c2602ca03cc60d00f117ce3048078800317cc00048f78a7616342b8435988560d6215ac2b512dd0cee47b833a938f26dc4e34999806e26624a1c3bd128506060448180873b23dc1ce45ff806a17fa4a2c429128907be2e081ee81f7068407d46078a56181a512c445120507ce01c81f281f300dc07c41f1807207c21f5c32307d50f361d783cc8ad30ed42b444998766126219cc31f0671014601a8050869b00ec1a6434b80760d2a1a4c03b06910f2e1d783ca8cf7147c33d499b8bb6266a033c03d00cd01a601e806887bf0edc1ef43e1876e0f821eec3b707b9044601f8110822700fc089410f807e043a104c0410411081e02082068417010410544a18776128219fc327067d0d0619383408adf0ef42b74571877a15c22b9c3bd0ae5128e1dd84a286ab0ca41aa435186520d422bac3bd0ae90d4e1948352831b0eec0c64a238aba288626484ec943f0d3c27c494587c603c4204460b8c1601e230bc001128a185a50ec5d50b0e09cc2e9858702fa09d430ac61505ed286e0fe826e8bd717ac0004a1980aa089250bc5850b16156c13a88c091e3029c4784a15851e0232371c6ff0dc50a1614b82850119284e11982e8912701844494a1184da0232507c2e5048528362e98a0b891a1062504c10d05a5281e16881fb11210ea61d383a9048d28160ef82249407041420d496f817a0adc4b78142940300fc02082ce93ff01940a149fd846a0ba24fdc1d70e9527e614f83db0b4127c64f8824493ef0a3418e462987e60fda302c60500f10d662588359080d067603c819d0c0b1814375862893eb01fc03e830a8da70eec1db84c48c2b185403c460b8da6182a4f9c5cf039a150412549f18a82173a4f7c3a7091527b6152895693d7119c17549e98fce124c3f2489387b2224a4f3c06f02c5274e17885d6938f271c4e94343864e0d0a4f2c9c706860dea4f1c34f083103ee06780fb027918ce15c863304290fce2d683f309c52786082841c93bf0f8c1fc49dd877a0ee4280490f85a60b44080890e93b7041409e49d9868a27224ebc9cb05a127560fd82d093a7168c2d283a70a760e3a4e8c4650831273e07384089157156445549cd81aa050a4e5c30105fe02324e4c32b06e1271e193832906e1270e14c88e2937304140a049b7877a0edc2d149b38b4e138248dc3e3081521de1c6848a8de30f142c546bf81ce123420e469b83ba08cc121469783ba07e411981ca8d27052c0b2467b83fa15b427d4607853a123e031822a87d30fa424784068bcf01bc0d5816a842f1ff44db88010cf626cc10b8802892b1bac2f38000842f0f143f983c3077e15244db87f50fde1c842da87f907c611dc10b85c50b8e181c4dc86f30d3a1a4c35b8697133a0fdc24a80c301960cac3c6837103ae0d142e786f50dd21afc27085a7099613342038001091e21da349c4771359181e2da87f90a9226dc28a891b0f19125623b899d07ee032419589bb0ea5085e2da87f908ee0f143f983c9077e15244db8217092a173a2bec24f0b0d125623b83e30a921fd43f787210dde1bc437a86ff0de61ba434d86d90d26)) (q (ReplayFast.packedGroup 6 0x2c8e1f180c913392c861e2850d12552c7e29e82368a03148c2804b1d84da0c1a561cac306c92c6e2a483310a262adc0908abc918b15241e28691118a1ad43614b19949222c427840f9816203e21acc6b506b20fda45ec5cf117a12c24c3c5070b7215744c34a238a0e288a4c4c5bb0aba262258ac4a50bc92ba63eb85dd0fd62c542a48ae8962b177c3f387dd08622c4a574c7d70bbe1f9c2ee87eb16361d442118b050b6a1f8c23b84250b9e1f943778967157e1bf41788ae8960b1f5c29087e9162a2c645824b1b8fae177c3f3894b88662c4a1f4c5490a2a074423b871d0fb21f7c06480cb03ae030c3a884e109ca25c42a185eb0bda169c26483350fba19a433f85cf0fd211741a586ef12a20fa44a587e492e70b7c4b94b19857616fc2a484c90a5a1e2c282871d0fbe2c5c35d88d30dfa1b6c2ae8a1c962f075c2704b1589ce15dc3f0871f0447172416982d5139606dc0a0822300c214c21b5c36b036e0502589c5b50fc5230e461870e9623194c381891e914b0b4416a82f101ce22942ec4b0f86aa11141a94b0d882a13fa585c8bb07ed2c261f18406960f0d7c27588830ce12c1608287e49607124c51e860f065e0d7a580c7e90a0a0d144c34a2b879228aa57fc0f115fb10b44c885b10811166e2d2859b04c215d2342c1d70d092bee1a2840c94a311bc23a8a508c231424264861095f30f1428c85888d8f24ac36384ea8c231a7435086bd0c22184c2718361042213ba072c4eb0d961c0c56740df81be001407248e395ee2aec4e581a311c60c5257bc1b105320c72327c2c90c9e04b257ac87b0d3925ce0648973132d2bce2fd86569347142426483e3084e268c198846d09be23cc1fb49a3884e0d1c2df83e309920cc44d184df0d761b0c4a886770816101c1af8361091a0efc08c84bd08b61d42536c50512e2138453687dc921b03244864af187c60fb43ee842710d52bbe28781eb0aba0b244a784ec95db19e43674aeb91522922574ca490fd12b9e0d580e295cb11dc37a86f9126a1ad44ce84b7017a065c0a14ae388761062570c3cf07552b7e198851712d223cc2724add83b60ae2564c14b05d50a764c88ac90dcd0a2614e8288940f281c18d4adb88821062538c331099210d42df834713462374347869511061844275857906bd238647084de921b0b840eb8a710b5e16b448682b895b3065c26049079106241a56bc48d098929c60eb8a7095ab188435a812b0d7e12ca569c3d506f5253e30986548907120c1e884c6916b272c16882d3040a253a331c0ef01d617ba155c2ab055a17aa300c3390cc618022fbc4330bee1b9a34fc5d3116a1612107c5050a421fa42a484c90b9e1bbc37a86f71106234c313820f09c10d8e26084c7091a0efc203869f06c52b4614a8318959f16ec24985d294cb16ec4a886fd080e29942e9432d88620ffc53e832d1181045e2198116959b13fc27c826b040d25f61fd897d02592b2e2ed83d508ae131a564c6790cad232e46584b0958f10a44df4ac58216240a46ec42911b92ade2198477156e173a561c6110d29277e21489de958310cc1e4819b11892afe1a784f909fe295c135838d0ae12a1e21985490a2a013c1988abc822f11dc1f185bb0926267420481170965256e1e285190b9e1bd437b86f90cea189c35a895b0b161614258827304ea15745434abd88ee0f142e783650cea1bd2107c55d0b72161c10784ec9577272c18b4ab988662672261c317063a0bc413884c2956f1bd449a83fe912b0a4c44a480980de202255ac16f02f612ca559c199025d2ac6127827a955f09641298214955b132c26f4aab8cfe13342f64a8b8cce2a5454588c08c7f080c27d427b80f218fc13d4aa98ab61752340c3131412263223ec68108f92a9e23d8aa58a9a173a551c3af076612c2550c323063e0fda54fc3af076a16120e8c4cd03a125161628945058d2a7610e81c304352a6e0f9821a951301cc1d5454b8a862a242a586669533156450f46f390661bca261c58b0986175a54bc0e705a52a5617a82f3131507460e884e0872b11bc2594393872a0e4c1ff43c3878611d42584a9387ca1b8a548c3e508c60fe2302c17102e6175a0cfc605033d2a3e1da83b30ba52a3619183250dc52a2e2b085d49513150c27283350ccd2a1e24b860e94d303240eb8a68950b0824007811095070bc42ea4a8185e20c4a53fc55d0b72174a2a1c5430996138253ec3e508de0fe253dc55b0a86161a45bc50f0aba22da53cc21503ca13ea53bc08700fa0a8a53ac8b50b0d29ce13685708de700243794a7189c61b14361864d0bf60ae42d8896094df0c7418b8301131929b629084c90fd129ae20a82d494671fdc5194a69886a25b2514c0091451299e01b80350259295e52b841e8cd716e43354a65868a298e2ac84f88cd719ac3d68349057213ac530c6130c911a16264850b09c117a61e685e90d09297e35e867294bb0cc434a887d09c5296e3e48013001200443684a598d7a1382470c8e10b0d295e08684a108312956134820894a713e427f826b0ae1294606180cb10f1293e2e988a3080d293619884e2898712341df84c294971af436c88ae87830f1c1e08a3c923f16ec48f4a498b7215742ea497381e20f8c21986430c96254431085fb12e5291e0f58a45899213ba521c1e5043125ce373897307f125b628b833112d9) (q (ReplayFast.packedGroup 6 0x45438f852715761f941aa80f107aa0b243f38651085a21ec5918b129577083c3e082a503d617040fa82df0b6a1f8c26480c9132e190c4408883059213bc53ac0e7068a107a4fbc9f70fb929b62e08aee8b631704078842f068e29b420585b10b5a0b244a784ee94db170435286a10cb2184c16485af09dd271e219847709650f5622b85db07aa0dc41bc802500ce02840518acb098a11944e349e9841e1f040fa80f10b8610143f389e9123e1c2438386590cf22bf2464c5d7119212ca4fbc51113a707d42da87e3086a088a496ca750ba9238638086bd09bd21a62a488e08fb7030406385ea86c70aac16442b59492157453a41f58fae0d8c3c581f50fba083c3e085bd056a141429385210fd61fa42a481eb0aba132427686c90d7a2c5a15ac20f0f8216f43a883630f1607d43ee845d0e3a1f643ef890b0bba177c3f587e70b6a1f8c28a81d70a920b6c15284770b9e1dbc37786fb0dea06b437e864d0c6a234c15c84e50a860ad419a827104ea09cc1898a3d13a515e637e8ace86c707d43ee875100ca14b422e820f0ede1f5c3d381ad101e0504496818f061507d63a8836303ea1e2a2b4c4df14be0d7a1e3c5290bba17320fac3c70fae07d449a86f50ad2173c4fb85df0fce11dc58945698ad217341f4c52907d115a62ee83e98a921faa0facb13041e1f041e385bd0ede06b40fa846d08ee1f9c2ef84c70b9a13041df85050a522b5c24687eb0a921a7a0fac1f508620fa20fac1f507d31f9c2ef89f683eb1dbc0d683c707d20f8c3f283310fc21c7c4b480bd027a050c08180ff008a017c02c808d0fb60a1c0fa85690a0a14a43f58549157915a611381dd0f4d0fa61f68868878f0d5c1f484490fca11543f183e308b61f9c23b8abb0846083c3e085bd0e3a1f7c347893512a21bf437a86b31282101c2eb85d30b9e29b455a834705e615e429b83c70ad12b5e29185290fd215743f54abb8892116c4f44a6f835a035c09e4a6d8fce108c224845513d21f8c23b84b087d3112422d84550fca1f9c1f487e293ef1dbc3eb87a7035a27da4edc6c910d721ec1fb44c38b8207ac4a9835b09dd0d8e3a883630fca112426187e10e3e1dbc3eb87a7035a0c5c18e898d0206064c20e44c38ea2130c3f385b50fc611dc0eb87d70bba1fac2a486c112e1165e17881970625130e52e83630fca11242da85cd0fc614140eb833109861b1427284e30a9213243f5851b0fd1130e10787c105b61734282864d0c6a265c3b787d7035e0c7413882b486c70d5c10787c10b860d8c3f4851713b6165c52e85b50b9a1f8c28d83e3084e1fac2a481d712e21aec36188d30dfa17ec36d886b0ede11b43eb81af098529762ef87d68b2f0d8c3f489db16261f9c21583e30b2e1fac28d85cd0bba1f5a4edc3570e3e10141a8842308b611543f387e307c611dc57885970d1e1fac37e851b09f21564567436386c61f5a4dfc55d16310d8e5898a5d068e144410787c103d6170c20283e3084e276c3f385df037226fc236836309821dbc022814311f6033c0c88112937f0d1c10787c10b860d5c4df49db868e144410787c103d6170c1ab89da94bb0d1c288820f0f8207ac2e1835708b611543f387e313b711dc4dfc4c915e213bc3098694928f039c16a43e988ee2bc2107c20f16250dbe2a481d7128d083e1b787eb041e108c2a483e90fba111422e84570fca1d444df87e687d30dbc3f58549041e0cc41f4844908821d443f389a381922ada1f4c36f0fd6144c1ab8549041e108c1f4871f0fca0d441f185970fce116c3a882230f16268c497c523114d165e1ab854907da11dc4d7886a86df0fa43f0871f0ede1f5c3d3829514de0c540d889ca84470cc4486420f8fae0fa42e687e10e3e083c28d85230fd61e2c2a481d714da234c37a85cf0ede11dc3d387e7036a29ba107c20f0fca0fa42e685050fd213241b787eb0a92088c35d8b170d221e2c29687dc86df0fa42e685050a521e2c293871f0fba0d4c19889750ea210d448642238dfa220c3f485b90aba174c5808a0a841f1f5c1f485cd044610a421284270ea21f9c3ee81b90a4e14b43f5878b06de11b410742238fae0fa42e687e10e3e276c3f3822308da1dbc0da84c714ba1fac2cb83db139624ba52ec22308da0fa43b781b5098e0efc1f185cd0a0a1524572878b03ae29b436186770bf60dbc3ee833106ca25841fd80450ea202f40a1436f87d2131c3f0871f07ae2aea111c3e307d217341f687e10e3e29743f5854915ca1e2c0eb8a6d0d761b0c4a885fb10d60fe429080bd01921fa43b787510b7e06b4111814301ce0dbc56b894095cb14b429187dd1347268c3f44a5d8a0a266c294851b14b9276e282847713b61fac294851b0a4e29763c587e90fba2bc40eb84c914b9276e3eb83e90fc21c7c2a489db0d2a21f453681d70ede238c3c549db88ee0f8c1f68b2310d62c143a843e995d216d42e385c50fc61f5c2ee85df0fd61f9c2a484770b9e1bbc37a86f7110624d431383e913b60f8c3f249db8fce1fac4ed83ff12d20cac3ee8abf0fd2261c283892b068a0efc1b849db817a03243b78751035a276a1f4c5b50fc61f5c2ef87e708ee17743f585490b9e1bd446989350b8e2ba41fb886b133a0cac1f4878b0dea24d423b83f901921d4403289bb077e2b92593c51503ae0852117c22f0a712c962b0855b1181) (ReplayFast.packedGroup 6 0x2c2e2ef85b516162bbe58b81e505ba1f2c3e7847716321f34222810903fa15243e885cf0b722bba084c04104160234084890296332c8c563868f0af615e258bc2dd0f912c2e2ef804103ca07ec0ff8b01107620fc58582d316270be400f4b0b8b72042c56a88369603272c5804b0595961f0a580cabd01192bf616e87d295e716942d1826b15e314ec2ba4aef8aba1bbc44189aa895709c42968227045a2a0c2da84aa95d317343a9875f0ec629a42ee87610eca2b562ae8acf116226ae264850709d912ae29689ab1576108c2e68ae515aa2b2c53485dd05ba1d743b087650b7a11dc2a485cf09561d8c1a7890303221062572c42315ae29a43fc875308521fea56bcad715ca212c216884895cb10cc214885295af1d743b084250ebd2b56296804113562aec21185cd004a02340fe8acb14d2177416e875d0ec61d843b285bd0a9211dc25585ce95970b743a949ab88460174020852d03ee16d44d581fb011a00961bf83b7077200941b849ab8b6a2b2c56a86cd0ea6041c219842905a61ff43fd819313552b56044842314d2272c50482d3020e1ab421286e4959702243fc86b713962af608382d29577108c3a787c314d21f3c2198aab8b6a1f2a1fec52d00ca08b2191c323063e0ff2541c52d14bb018c1164a5383120442527c34f1206294c20c8103071a1282255c6f70c4e1bbc37e85070aba24ac25585d29453080c16a4a15827a00840a049f78f1a0b843a949f58f1a12e616d87c2804b00941a14057869e240c50f841909fe294c01f83bd04d6127c25c8385011a0de41b88057068527c61eb837a93d31e74111c4350a2e088a10bc2170ff5274e3be874916461dea4d2c005001e07824c0c227014608a2107c1ff05a2083c17c877086d3010c16a841506d222fc114822b000a003c14781e291cb097c50a488b83fe148c27d436986d20d423bcc779145121fe58584b081cb0d1c2dd842b092603942d68a4e8fbf099413481ca8fb327dc16442a983ae0aa405f82b88f4f0fec2d684de8e3f07941124665878a12c224ac4cb15550b5e08082d68673125433283388e3b04040a0424f84a6093c27645ed83a617b230fc1d709c908de12582430aa208da1f4c1b107d1187600f87ec8a8b0a444af43e9834602320fac093012a162a03bc095012212d203ac95703d616bc276401f841e1f040fa82dd00ee171403b801f008a07d410787c10fae177c2ee87e70fd6152403a81cd054a16d43f184770192173c44582b880eb21fc3c587d700ea08b203bc01f008a21fc3c587e10e3e1f5c03b87e90a461dbc3d38af7051a0c7411581a311c901de43f878b0fae007c02287e10e3e1dbc3d38af7051a01dc18a831d0c7a065c0d187e7011a09a411585050a5214b42da87eb0fba23143f1401f803e1f5a185c335156d007e43f878b003e01d614687a6803f2c4c30f87e700ee01d40fa87e10e3e1c743ec87df08ee0c2c2ee87eb003e0c4c0cb80c902621dbc30d861d034606c444386b3011a173c55389c7158209342a28a3c803f083c3e085bd10fe1e2c0fa81150fc21c7c178830f13d20fa43f289f5130202340c9818b031e274c0f2801f045a073415280c90fe21bfa00fc1f5022a26940348021003e058c3b749d38456089c01189a500d1260617883e90bba1fac13682690a9213ec3f482b58a0e0ad2185c61f00ea0c5418e818505e221fc3c581f5022a083c18589e900fe09a43f283e90b9a089c11584451297008c03443e9841e1f042de887f0f16141429483e915ae24b43f5461f8c7a1dba03bc87f0f1607d421180770fce29a429687dd086a2c4a03bc94b03e901d60fa827116261f5c3b7863d0fce10cc58982710fae1dbc31e87e708ee07d4064820f0f8226042ee87eb0b7a01d43478699126a1bf42fe86f50262173c0cb857b00ed01d613887d70ede18f43f38b1300ea187a4c0cb1304e221fc3c587d70ede18f43f384770f4e07d406487e10e3e0c5418e8af7032e068c0988645011a186c0e68265110e27c231ec5df036a0c7230fc1f5019221fc3c5871d0fb21f7c23b8b23157229f41ff89690fca16a419a87dd088a14b42e685dd0fd615242e786ef0df21bf435a8ad51582065c592807795060c4a03ac5b50fc6083c3e081f504e2187c3f3819901da01d403b887f0e3a1f6406484770c8a10cc09381db03a6186c13b887b0c7a0fe41f385ec8c3f26043f2861f032e274c3eb461f8882083c3e081f501da21fc3c58a5d0b6a17343f185050a460fa429680c90fd21f74093869110fa187a4c0c20f0f820a944c049d38bbe0c724c0c20f0f8207d407689810c32274c55d812f02e60a745894abb83ea10a45894a698bbe17324e9c20f05ea1f024c0c20f0f8207d444082f5132121fe4c0850510fe1fa429089d30fb917be0f481e70bdd27de108812c9303083c3e081f514d203c42e189f710fe1fa416f85b50fc610a406489970c8622044a882c91302246a534c87f0fd207d410787c105be083408a87e50b6a1f8c06489970c9619242fd887d14d21f742908445069e240c5668419001e043e0c8810e93ef083c15287c090ff07d410787c105be17040f589f710fe108c22b8451088a1f9c3f187e501e20a945918af3059121fe2858b1315761fac10787c103ea0b7c064899710fe0dba55dc20f0f820a944fb81eb0b82139c0fa82df041a)))) (q (q (ReplayFast.packedGroup 6 0xabe2a486c10955041e2bb85b50a5a2b942f28457003e0abc3ff81ff00ae13ec11582d505a222fc1368063020d0abe57285b90aba12ac35d88830ee21ea44d5893303ca123a10fc0930bbe0abc58982710af216d42968ae505a2079410f81fb0c720d9c4738423088a2cba31ccb170ef515e62968ae510762c4c16881fb0efe0d9e1f48312855f09c42ef852d15ca15e41b3883b055e216a2bcc5b50a5a2b9441982af10990d9e2198b19003e0be416882d3038e07fc42a810b0d46077c3dd42f78b762b52157c1ff0456018c4eb409384fe09c4157809304f90abe2968ae503fe08ac4ee8063055e275c40042af8a5a07fc11585b5161609fc5998433125e0d3c1b38579025109fe2ed85df100109f643085dd0ffd024e2da8b0b166611dc21980c9057614b41ab820d0b72024c0cb8199012e09f41d9849105ee1a3c49a86f50b9e151c2a782af04fe2a3432042f78b7211dc21980c915420ffc19a88bb04fe18ec31c86670cba158c2ea825105ed22ee38088870b9e151c320827e84fb16e423b827111762a8453e83ff066a09f43808707110e1ad42e78aa30962151c2f4427d8b722a3c2e982530ac609f4320c64106f922ee34789350dfa1bd435985d30bae173c258855905e215041df859f06262002279c43309262c8c13ccaf51281024e2da8b0b166610cc049812909262c8c45d89c682531fec2ee8856812716d45858b3308ee10cc064852d088a024c38486fd0bfa25bc022821f128e04a2049c445099216e42da8b0b166611dc21980c90a5a09c4572820d151e024c2e985d5091a0bc420c82d1068a079410f84f3110625ba049c4c90b722ccc23b855904a6158c04989c70d5e1ac415786e3151a221c13c83e50b9e18ec2a78666812711145998477086603241388357091a124424b841d0832039c1dc80930b9e15042a78279141a18ec2ee88190ccd28362f287d70b3e1ea454c877081271bec37a85fd126a04a41ff8093066e17fa2bfc2e3042e2c142ee8afd0bbe14b416e8abb0afe11442228b2d165515fe1718217160a177457e85df161e04240e685b5165211dc21982dd01922c643e685490b9e1bbc37a86fd126a234c55c84ab0b5216b43e884e1069e15fc5064b01862609bc1f449cf8d9a177400a42178a5a09c457282e30b9a108c2288457088a273c10b8b01003d2ca616e87ca961f0b743e74b01960a2c0457b8315106623d2580caf7062a0bc447a8837165220ea572c03d008208aa10bc52d0b9a111422b845108460b8c138801f15de1fec3fe82170ff211dc59189350d66124c2bc83bf0961274e0ff8b0e939f14b42e6845704e22b9410789cf13a61ff24e7c5cd088a114413889cf003e2bbc3fd83e30ff1274e577801e939f173421189d30f021df434785bf12a21dc400f82f90926273c1694aef85f20c52572c76d05ba0b8a54cc3d91265236e57b874885c70b8c58044ab8a9219b2171c4ab11b614b4255810905c61d3c2de81cd0ea6177c3b084770e9a077c0ee86df0a92173c37786f50dfa234c336876315ca247c2ea8a990ebd2b96178801f15921d2255ec5bd152a262c541c4970bad19b6264850709c10b8e2da875d095614b45418b3105c61d8432dca690ea50b8e3b285490a5a12ac2da875d15060aec1ab820d094a11dc2e786ef05c6220c32d866d15ca15ec55e875e95cb12943b2875d0a5a0d5c5728425157b2afc1a489870ec52a0e2118457088a1d843af84770af6236e5988764895709c429685cd0846114422b84450eba1d843af83e3092611dc2bd876506db12ac157836c8b0708ac489820a8b0316ec24989510dfa250415f891e89571abc37784b10b9e0efc2a085a486db16ec53288db0dc5042629684ab157a0db43b281090b9a114422b84450eba1d843af84770af7124c2c18acf0b0215ec45e45838e021c1c44386b50b9e160c25841098b8e2af4084836d0eca12ac138852d044e07943a9875f0a5a177c3b08493150616d43ae854907c611dc5774ae98dde173a541c75f0b7614b45744109957a0db43b2852d04e208b402e822703ca2a0c22285b50eba04243b187530bbe2c5c3b04b358b72288a084c75b03fe07e40fe81090dbd0db655e84ab0a5a09c4116822706da2cc62ee8752960316d43ae436d93361d8429685cd08a211141b6875d0ebe0f8c23b85a50a822bcc2498aef8b9e29943774abd895614b4138822d044e2a0c2da8aef157a173422b844506da2c0416e8b35136e2cc459587cf0af21f2a59ac84316621f4a580cb0503fe2bcc4004abd8b6a0174020852d0b8e2c040128abd1609041e083808c8af32b1c2a0859f164615642bc868e960301042ee884305ba1f4c0fb81fb16020052599c7fd0bba2172594c5bb092611dc48f88c90e02047c43d89de96171fe42ee884e95df14b4138822d044e2a0c577805d00822c143fb8abd83ee07ec04686cd157a0c1400f4aef895616d42968271045a01741138a831616173422b844516520b745978b3115de1b42598c04103f6272c046831b03060b4a597c83b10662c6441b4b0b8bbe14b4138822d044e2a0c5858b2983ca07dc0fc8b28965b0b743e58b190f9d2cae16e87cc965316d416e87cb0f9e1f4458bc4770d0716e42ae854913561a0c2e74b0b8bbe15dc2da805d008214b458583290d6e1b94193838116320f84356844506e1) (q (ReplayFast.packedGroup 6 0x1a603f806911d523764e58a09011922e60fd830305a122be1e2895b092622f2157c58f055e22bc252857705c222e43cf85210b6a1e6408e879b11b7111455f48b98aba16e445c88830dfa26ac0f28965149122e635d82b3095522be1708792855f163c08a80930b6a209421980c908ee152415785cf10561bbc37a852303fe1bf449a856905a20fe42ac82f10b521752157c477055d163e08a84111122024c2c788b891230b743ea458f84f216d4594453d862a0c5c14383e888230b74170878884f310dc58d40e58a1a157407241f983f213ea08dc411160a14f408d85db0822024c08f87fd0ff61fcc21b82790b0716d43fc45638a12291220ac00f1325047e20885b50ff214a4208811f05e21a9c3fb88a505a6105417882d1141207ec04680550f51047e20880930fe6046c2ed84110ffa14f423b811f0e0221ec0648968823f14a42c185590ad20ed429e85b502361044049858f0b72159c2b185d70bb610d43f787210782047a2c7c4110ffd160e08d84110baa16e429485770ffe07fc2b485950f52089c0ef81dd05aa042c4e745758a121324526456983fe13ea29ec4110ea5104e0a5816884d71424264898e8237104408d8b0482430cbc19988788237048429485cd0846104404985b5024a1fdc452828904d60c1c0f287530ffe1fec3f987f90662142426485b9068e046c277430785aa063c168411b8d921b3c43d867911ba046c48d426b86a60a240868a0903261082092c92f03fe010c09241218a521734208809315ca0484582892f03fe04965358350824314a40498125077e0482092c5a50b1e168a090c5290b9a0484220844d0846104404981250ab216742a087fb0fe61ffc3fc8331068e14242648568824b1fec3f987ff0ff20cc42dd83470a12132458341218a5217342118411012616d413585a5077e1d4c08fc7f30ffa1ffc3fc833108ee142408f84b70d621acc43d867512d204841b2411f8662049408f88ae84d7024c29485cd04d616d422f8ae506a610442c785a307420f7c03f807d014a08ac18380550aae0e3429e84a108260b34174801e860f244c115822d11be08f418382d3082b042c3664307860e0b34177818d084109ae135859d0b460e841ef807f0b0509ae2c785a50aea01fc13584148aeb15d41c283df0b0702942c1458f8a76163c2ba8af300fe105649b894b044d104629485dd0b9a108c14d80930b6a104420a844111222ca4587847705ba03243e38969066222ee49a8ab70d6615042d283bf13820c72448c5290bba0a6c57289b711b6007c47a831490eb16742d183a101520f7a20ac093082216d4294829b15ca17744db85cd08be105433d88910977177418e441585361054113822b004601a403f887507b615d429d85a4882b0a6c57984bb07b60c6c134820b000e01a448944118a520a6c57285dd136e17342088441140e0d444e5892f11760f6c57982d4882316d4294829b15ca17744db85cd08be1044209841511760434497831b05a22bcc0fd80a9011922ee14d8ae5136e0bfc4e582cd045613fc05285a515e2168a209c2d513a61082208c52905362b942ee89b70b9a104c20882d305aa24bc4e58af301520c72275c88509d522e616e87c6915f2b0c4b448ab8cf21b0a452c00b00060034366473b807e010416a42e3844e008c1154055851e015410bc1df0459024e171852d042e024c58282dd0e761f3422285b50b9a2ca42ee80c908ee2bf42a485cf0dde1bd437e8935157216a42bc87d1055f0acc157473b8b6a2ca408ec42d04f1024e1718217023a024c2da87f90e761c8c3eb85b50ff210cc3fb84a504f217943fd88a505111cee2968ae50fee16d42528433003e09e42f287fb088a1cec02e822d045600bc0fd837b07b20234452c30514111cee57287f70e76042c08686cd122607dc031891905a11cee48b841d05a60c1404684a100c60f641c189e48127007c08e85dd01260be416880410cba0db442181890f05197617c82d103fe010441f81890f0104762da821705c614b42e68423088a047400f865b85f20b4c32f86398172294a08ec7fb0b7604743fc458180c6272a10bc2170b6a14b42c086391336115c53485cd0fee1ffc02b81ff125e190427d82d105aa010c1818571031e22fc1c2808d000a0d0c03189f08c8307fc27d82d105aa063c58e46398e7620ec42d820f0ffa062400f421785c614b458782171609160604985810c71062617c82d305a207ec1b38299011a062432f463986da1ff441d873b1666238c3bf45818a5a115c2e6827f06db16e42ae85490a0e0ad42c382f10dae0b4444181e513550b8e29682e30ec2115c32d42e381260db417185b50eba1d94252852d0b021d8c0ff88a709f60d3c2ac875f15ae16ec24983e3114916062da875d0a0e15742bfc54908ee161c45c85ce85c70db43b280930a5a1d3c2de85b50eba11dc2a485cf0dde1bdc37e82e30c4e11142bc87630a0e22ba2bcc34f143e22ac20c436d8b6a1d7429684770ea60a6c2ee85cd084611143af849307c60db2171c75f094a16d43ae8ad70b010ad62a482b484f316ec08e421f8a5a085e22b8a68823b124c1f18217023e047413c899c842f10b423b84b30d5e1ac44a8887b1282046c4ef4109874a0d0a083c3e30b7e124c17b855d03ca2292049c57f042e0b8c08481cd04e2024c10f87f7020d) (ReplayFast.packedGroup 6 0x88c3f948e581921d9a444c955118e27b230bc247048615040e6858b043a0efc44440f98c2e03e2355c23304822a841238541001a286447286970dd6284c53885b505e22074422874510ca145440182f911ea1f5404781b10b7a0b6c15286d51556194438086ff0e1e175c2ea817b0ab6182c2fa86ab1576173c37d86f50c9a234c49b861f003a02c42f74abb82f6211440e846d08c605ac1be80d708f21d9c0788498955721cc44389370b9e02f4236816a954308cc2da800d0ee6200a120c241142529c62da87a2923b003434d828f1239248e12382430a82073427048e5942609040068923031629c4472869a94e316d453881d70f452a660eb87a094e3294c2da8a70951715244324a7185e2219443189179492245c3804a6b926e1f4215ac7a1056a1e7a530c37b06e614841aa4a5b8dfa2922529c23305d20bbc0c58241001a28641428a530dd51f7e1528990848308cc0068a1900e601bc00988f505de062c49983090fbe09b4120853e94a708cc00681dd102e0bbc3ef818b011929163fe88010fe603943ff46eb848e154c3754a3d84be28f24eec9dd0a16145443049dd8f42141c3cf4957854a27744ab4a3d8ee60c22515c5150a2e20b24bdc54909c90b9e40087530fe61e344fb85170a9225ec51c4201838e0724100881705cd289e224845d11bd287602689a690ef0e1443b4a19829a248a060c0c1146927c613a827312b507ce2f5862b03e5168e17d82ec82c31f240b081b10e36168c47a87c08b47058438d87c9034625343ea85dd062905863d285a30f821e9414a81610e361f2447a806f02ce21bc0a685530aa2296a2d1ca1915a1167623b8aaa897711dc1ff438d80e2092a133c5d704b6174a0b0c7a5071a099c50c8161052a2b443e0871b0f9223d4037816310de119c1d38a5a871b099c50c838c88231f2c11187c6871b1c6c3e487c10f4a0a545688551046a27c447a4267943206d41338385071a122c1efc5b50fa9099e38d87c907d2068c4a681b50f9e06b43a7815b032e11b425d87cb08661f541ef8541055e186c35884b7077e104413385a28823032429385290f8e1e24208896287bf1f540da871b0f920fa40d1894d02b606c450e82670b42167429383de84cf09b413382ed0f81287638d87c907d2068c4a6839f0b4209b418a4a198bba1f520b0c1610f49285e43d88e8941b0a6c18e44bb8912120452d4161852a058425d87d4940f08c41214a05829a0baa035c1b100d605aa4f8c06f048d19562bb8b0a89870b6c0eb84c9054a17040f582c90ca2195435e85f90c26130c27149e5869e2b324e9c50b13a5277632c86c493af149c2e649d3899217040f5893714c213ba4e4c51b0b9927060a681688ad708d42a8856b0a7d265e22d83aa88d70534235499380be04e221fc5bd087d041e212810681670304059498f951e287221fca8f15150cb654f8a1680af10fc02b432386460cb23ecc2df0fb1251616f8944918b143446244c38a22130a205c5bf0815048618f812087830ecc1e04989876a2c924b7c3af1455230e16e88c290cf170c43345ef807217ba4b2c5c315fd01d62e080748cc700dc33148b78b7222da4adc3b314790cee473833a8d4f0b74353436f8a1e0dba19cc31f0671252e2868a70903f1c4440f48ef8e7623ba154c2e1055110560068414928f141c4c445458aa6151249fc43316450f5629383d4926f0b6c4cb480983762022059c2ad016509e616f827886a30a3c1a846918a121a42012c02511cd249608a8b048c1f00ec307418180fa060248cc27f166523ae17087a2900b211c513435580860d521a9c04306a51fc603788048fdb072410446a7854a03243f882c88ceb04541ce804500ce25f405289c88b6308c4174440b884e0d1c1f184c90a120cc427186bb0d86254433b85fb08160d841fd858f81ce011405e813e8b0308d417743ab8a52176c2e6427983d614442d8423d80da00140178023047208f417580ad0756056c0a940b98b1e09e417080b90f450a6614c8a5c8567036c36e40b98b020acc1ab88030aee1efc3f6828d108e1d1c17c83130306197c1748927017208cc04686dd00aa0b440ff852e8c730be416845818cea200a1a8c1df14310ace401882f05661604431855d0a0e1efc1a888590d4e0b5408a858110c6157428387bf06a218e432f87ec8d4f16e40f28ad486a3218c2dc8351127e1b2c38185d28b03211c3a381ff0a4a0b444e58063053208aa159c82f092621642c082b306a21efa159c1e503fe218c2dc855d13561b2435e82b30cd916062498859105e211c3a385410f7e0d440fb85810dba042c33ac9110fd916060fd828d03be092c03688dc86a30a34423874712fe0d4436e805d14090d46353858112490abe44385ce84f30abc17083510b6a09e22b4c513078a10dc2a485cf117a1bd437b86f9092e19d431386b50b0a12dc2ad856103362c0a13cc2790f310d4615785b506a209e43fc43518b1e23ac48c830705aa0b4439d85b5055e0d5c2528577022a0bfc49b8523041e277427f83e9011a0a641718351041e148c17f82f912fe15a42b88385071a122c4ae80e102c924de13c884c92330abc286893691d7163c0ff82af0b6a09e41e2884d0a1a2462034c8eb03f60a1c0348023044d24de1e289198a9224ac36c82b3122f1af425548bf8e7622fa46fc04306a1))) (q (ReplayFast.packedGroup 6 0x8041e2842b0b6a20cc1f184c5866211dc43f429d906e044441d81150fee0a743e4865b0c390a7624982a5053a0ad2088c8370fee0e1c1c483b707760dfc173875b022208fc3e4899101e2195c31085571046115c26281b50ef1155e3fb82e70eb610bc027812f025a065c06486d3089a20ca11fc7f705ce196c3f041118eb60834045808901020edc1bf82a50c3a1f2431c82f90b6a0b4c4198111000a003c03382090686088c11f882285cf116c173453f94be0d8229ec3b907762b6a100c843108e0ef41db82010fee17742d082950f6514ee19883e309260d1c3088406871b077c1c644998926247c2cb84b287e30be418b42018402211a173c1b90da50a8e22a84510eb609e4411420187120dfc2ab82a310860ee41de82e7040220fa173c54105cd0fbe0eb82db04310dee1dc8081076e11441b888e7067a019a181c4770d821a42173c38707120dfc34288d30dea1fdc14a87790c7a20ec2e7847705690af616d89ec8547210c3cb82a3108e0a4429489b70bba1fda15ac5b510650a8e1c4837f0aad092620d883684830ee41de84f88403146c27c41c795ee23d429e4109860e22e404640f58a462402079c109003b00341198241003a03cc3c881c7157e03d20bcc1790255072e525866c838f0a142a9824681eb090411980f30f22247400e8385001a15bc0e380f5039a090c0eb81ca838f0be40e340f58ffe245c40040f3803a0e14355800d000e08cc120800f01e61dcc34d824704860ea42a08553074207342b781c705e223d40d880ad02d602f40708061040203d43e942018402277416d89370c861924440887d13da139442683311055071e1198241001a1dcc12181c7160108064ee87990f3e1e243d085b90992157433682a50d761b1446988830dfa1b8c32686f509da17542e782bd07e225da079c01d001a08cc12080f304020a8c47882b503ba2474124814915a90ad6079878c85471a6c3c6420181e608cc12082ed029224743c641cb84e20a1415a40f381e6072c50940f381e6007411982410402091a0e5c0f3003a08cc12081cb049208062a98800839709c417880f3039a12e452981ca81e7075c119824101e6091c2a0820d0aee27743ff87c30cda13240f585c1120e1aea079c2710ffe152456b401d801a286411982410026284c1778149003a091c29f828504be03cc2b941cb90c222243e940f3803a08cc1778149038228f200ec241046600341778149123a284c17881cb003a1e343b980f304861e7c0e68916803b072c28a81d70396284c178801d0212245c3ff401d8396003450c80130a8209041198a1305e214d4355877301e60be447a801d05b603d648b87d0803b06c4047801d0cda248c272883d0fa2213440a873d0b5e169c19b8335066220ac55586510c621b6438089450c2e175c3b189f101ea216a00ec6c50c9a1aec52d87d1003a29aa0e5c00d1432004c2a88541048208cc1778149123a284c17888010f421dcc07982f90486277443087d3039a132427082db12ad051628a81d9066e25ea084c20103ae294c10080f304660904400810904e2090c0a288028213001c50c8233048203cc1008a53100214542a481c10f860a9435587f90d2e27d44018145048609240e5810903ca09745938633054618c405e80a7014602ac35e816b12e20e9c24587f3047f115c290837a828b071c0a2420181e61a5c3c641c1840208cc0e08203039608fc079869705ce1e32100c6ab0b6d070611980f30d2e1aac50c8241048e1bac0e082010a66250c31f42018d2e08cc101824706061e320e0ca190466080c34b82410dd6091c355892d0b6d0516079853a81eb01843f840f381e60be450940f38466003434b8773040229cc53b89b30466090400686ab0ee6090c10084a512aa07341238541153e070456187d512ee0a94428881d0e8a2114321864b0c92191c28a85bd0dfa17e443e86f5154e150c4bd85cf07de0cdc236847302ce152c1be81450d52000430480f501e610fc24c82750bae0b045934ac385b61f5254fc233001a1dcc31e820094ef08040068a1904661dcc34b82410dd629da4d9c2330482003450c86970ee61bac1008955142623d40478a73136629de31e886494e718f43d149b385e2007431e87d4803b0a9416d8515017a05ac2368243039a091c2a085cf15561bd432886d90e02234c54f897b12460c7c00e85a715860b1c05885d702f617ba100c955001a08cc120877314321a5c375824704020c742f18313071e171427d4955801a0fa417d8a1291ef032423b84330b9e1bec37a864d126a23a229dc2e7047e23dc29084fb0a76284c1198a1903ba09043758a7291ef090435581cd03ba286411982e7047e1bac181854112aa1fe43e187f312e21b14469864d0dea24dc2e780bd08da11dc49c816a860718e4496895512b20b4446f830311ee140a4aac9550ff124b6290894309f50b9e355800d04660904123877314a629dc11981cd048e200413881dd125a098431f85030a42237c4ac87f90fe60cc4173492d8a2a15244fe853f05e215642c386d9125a1af44d94a3d84660904123800d147929de119800d0482091c3b981dd14a629dc51eca3d14252b5e28a8a4b0d092b561d38166958716bc2d382c4957f0bc45094abb91061bf44c38a7f068a282a550c89b126d1afe35f85d684c309842b849558ea6) (q (ReplayFast.packedGroup 6 0xeb215ac303054615dc15e82e1041a16ec2de8115076e21243e583bb10960ad44128a2b009e0ee21ddc303057a16f41db87cb0b762124151857705c212941b68825009e14641dcc1d70b4e152427086c50c3a18d45218638876f032415183ad85c20e262d385ab03ae145415c864910fa0dfe2a484e086db148446d4303857a0b8410685bb0b7204542d485ab0ffe1fec3fc80c903ae088c15c87f30c960ad41b642a3857a16ec2dc83030ffe1fec3fc880101920b8410681150b5216ac0eb822305721fcc32582a306db17ec55c87fc86070af42dd85b9060609f442a884d10c2088c415844513ad0c0e2de85bb057a0b8410681150b5216ac1bf830310ae213c0648a9904460ae4416864b056a17ec55c885c8607009415e85bb0bba146c2e6873b06060e2422083b7040a237414f80250e760eb41b6877a876f2c3416a43ad83ae0b842d485ab0192088c15c88290c9617ec55c4389904e088c424430385c216a42d584451336212442980c906050e1e44d82b886ff0b8410681150f9a1f4c3e5851b01921044222834f0546240c56687cf01ce001c219867486f7088c41542bd857a21421b6c3e906390d360cb812a85cf145427042bd819216f43ea880305c216a42d5861d0f0a1efc17c87c513fa201415e82e710be0c0e55c8a3f0d310b9e012807301e606d4243816b02ce02dc0a486dd0006263215ec5bd0faa0b9c17c89fd0f8a201403980c90b5216ac15e885f15721a6449a864d0dea27cc15c42bd804a0be44fe87c5100a01cc07981b5090e05ac0b380b70dba000c015802105790b9e01282f913fa1f14402807301e611b423b885f036a05ac0b380b702921b74001802b0042263415ec24b074202b449942b58546015e29084410b9a14842da805685470d3c1ea429d92f2138a092c1250b9909261988960847f218c2948860840306b44074025804a211a08bc3e30115009601287f7022e20ec29e8837043e208c11f82010b6a20cc2a48947048322143484117840208fc01283b9076e1574120883701ca2b3c41187010a5a1af408b883308a20dc419585490992141c26f4117840208fc2ae8241106e2b3c38386b50cf21c0443d80e5104600941db83e3084a11dc08b83f70eb60cac4dd424187720eec20c83b907762b8c419823f040211144118549060508fe01283b9077a20fc088c52309f10096012879681df0d1c2034025804a211a044c1eb144502060d68312804b1fdc077883f004a09042908823040215240eb80890b961414040883b0f920a9416d823f0b7a044412486090592011402786510eb621cc0d68143017a24da124c0ef107e0ee41de8556822308041e283b90776039c20d8837092603c421588bd0eb611dc537883281df00943e4820101de2bac15e40ef81de1b5c3178201004a1f2416d855d03d61704287808110760a94403872b05e60bd408882c914da194c267870314fe12444b7892b0b1215344f8411185e21fdc040883b004a1f2416d83b90776039c088875b054603c41244111810220ec01287c905b608fc10081ad062609c410d8af9008a208c22e814081df08042ae80250f9207ac2e0808110760a9416d83b90776220437e82c9159e039c41b841b08920a8c3ad408185ce0222012c0250222165a012c837053a0d3415a846d047e08341008081076e0dfc0778823004a14540eb852106da20fc1bd8a610806036c033437b8992124c100832b09c61aec196c6fd14fd00961bd802481df0d3424985bb053a1d6c21682b505c20804403872b075a14641e281d708e211e42a4869f0ac2156c33380ef0d721b8438484b50c0a0cb2077c04f085a080439583ad0bfa18d451c8275131603bc559437f869a0a74044820d04020ee41de85cb06da0dec41180e509f220fa1b6c34d056a11dc419434d869a022215ac089056a0d3641d82e78bbe1fda15ac29d0eb6124c21682b505c208041de851503ae15ec2e788bd116e1bec1e2883f0c6a208c2908a78856b1524100429d8112171c11f808904021cac3fb861d0f66177c0d682f9122218e441d831301fa09c42a4836d107e080c1a680d500e2050c0b5804500b611b4411842b115d08fe1c3838906fe1de2088c3b907761124501408b866215244d8408984021fdc04482e105b61d6c3e482e7053a16d441d8837106615bc249842507c61312044c7f7070e0e241bf811105e202243ad8779035a0c5a044c23f01120a8c41d8457089a022a151c7c90b7a0a8c0278823088a114441b883301e213ca151c7c90b7a0a94100857707720ef415a80f1054620fc12085211456075c304855783ca140a151c0f1054a108c15181eb1066032432742b587720eec41b8ae3088a022e2ab8832811302242b98836811308fc08a811105e2083420283b9011602241de85c905a60b4427c8a84847f044417883b907760ad420c85b5106e0b4c41985bb01ce13cc11f883a856b1f2415283b90776106441b85a1107e0904290882304460ad2304c2c9118e08622d0c0f10402132453641c98392081a088c111053a165e3ad857387720eec5718833083211142abc22310450a761dc83bb08921062088c201106e044441d8493053a1d6c2ab87c90b6a20cc21283e30ade131641183c5098915be2da88330402242c2908107107d155e10085571046242c290883f057a22a44a445578926) (ReplayFast.packedGroup 6 0x1840a04129805206342ee85df0b2a04a4224843b06da1d92094c4170b2e117422a85bb109204a40c388268b2b063401485dd0b2a16a43b285bd0b561f4a2d4c595005217742ef85b50b8a0db42d58a4f0b5216f43e381870f9516ae2d0801e86db12d43b0875d06da061c3ab45a98b7a1f3a2cec59d0f12152436080aa8b43041448845978b76214a2cac029082e12fc00f863900820cfc0db82bd0b761eda2c9c7bf0aa61544402459181fe04fa2bdc13d0286040c02f808c8ae714842b7c4490b99155e06a80cf0db906ae14b81ab1125061e21881868a7b14f42128431104d14f6424842b1049014e06a80530285133e03084ce89ef018404644cf8356050a0c6c18d099d13d629184490b9a0d3c0328a2f0b260de2279c5a9066210c41fb44cf8b7a1f0a262c5b90b7a1f4225fc5bd0b761f3225ac5bd0e9d0a1602c8a15027e0a140158224860f148c2968352841f07fc291892f120219ec02188df060e181c046418d831a200a0e0c5a70a2e29320d7c95909ee25d20c6c18d041e116c2dc85bb0ffe1fec082861d0ee21ea40e081af027a2854241c0cf0d9911961a989748837176c4e444178b761d7a0c6c18d041e16e42dd87ff0ff6112408289590b9a13dc20f420f80521d4a0c6c5e50aee00a430e87710f5216ec39d8753025211240828921041e078c20e81ab031a12842328166882b16e42dd8854882716e43b142b381a60aca0c4c189008218e2208c16502d2060c04f81be88030a4c0f143e9879a12c21edc0110026002435140ab8b4e02aa034c47700d10f5601f8043083d0ef634888f304910eee05e832b0775092621a8248877711b420143b98f6e16fc3dd41c783ae1e1a087c10f0831009601281c68213009408440f3804a03ca00ec0250039070601281c0876f00944e143ad804a1baa1b3c02506cd062601281888713009446e437f804a238a1b4c02507d10cfe01288b485130094144433d804a1a02004c0250011004601280108607009440642e3804a263216cc0250ee5004e0128012857b009440942a3804a272a142c02511e109f6012890e84e70094142423f804a23ba10ec0251299083e012893a8407009448441e3804a24ca0d2c02511e90236012808c831f00940d241878b52049e23b808a823f063c20e40dd84e6183a055c1d706fd015e0398243075200ac0b540298b7216f401480570f46218c3ea81ff013b043440140578b7a02ac02b85bb0f9a10ec3e580c908820272055c0290b7202ac3cf80250b721ffc3c0861d0e760622055c02500ae0454055852303fe229c27d873b05a20c1c1b48a108157009401485bb0f361e343b4878b0f0e18e417c873b040a0fa43404057805216f42dc80570fa21e2429180ab14d21f0a055c5bd0b6a015c3e580c9013b16a43e78477157224d437a87c30eda173c0b085490fa5015e2da80290b7216a42d380570f3e213405583ab10c2152406e821f14d220ac2828435013903762dc87fe815716e401480570f3e02ac11f827d0b9902ae2dc805710b616d442680c90b5211dc2a48069935e2ae202bc057015601a42918a6907562002055c025022a16ec01480dd0b6a01a4497888b0a4607fc2e6873b05a20b54183826d01ce02344c080ab0bca043631c861c815707340ff834f0a46222c08a85ab023e165411580450caa032415c864b0c4204b42198435105101a601480570f42146c46885cc80af009408a85bb005203742da85a90aee01a402b810d125e222c29181ff041e29a439d82d105aa190413684170212069405584bf08da1fcc3fc8435011502ae05280ab045504362bb85a90b4e1e643c984350a261d5404ec24906622682034c0250aee04542dd802901ba16d4086888b0a4607fc107836d0b9a1cec48082d112fe0c1c4e18069061e272c11582e30ae20274070887702d504362bb80290b521e643ce80c908ee2ae43aa89ae81bb00943cd892f0a4607fc20a804311be22fc52082d1060e0014136808d1302018c0f1828f045501ae29185210f2500a601482bd0b7a1f5440182a30f0a18743df848109120be44fe880480530af415185bd0faa00a42008785004a200c3df861d05f203cc32f892715921b740a4800300d60232027c2f90c3900a615e82a3100616e443185bb10b216f43ea830310ca080c4178517009e075c19e85e101ba02f42018785036a120c19f802902d5037617081150b4e16ac15c864b0c9218842fc887d043a086427184e104e20794195854108060e2408681270016000c06e4127804a178409385030ada16440c34127804a178427a89f913960b64073841715b2049a086c0250bc213ec2d284ff0ada0f6c02189cb011a043416c4389804a17840da886d01b6034c26386dd07b600344e5433d857a0a8c40185b910c616ec42c85bd0faa0c0c4328203105e145c02781d70e8a21142d3885f086e0cf405e84030f0a0cac27186c30cee0d841a2861d0f8a295a19ec517009e0b842d582b90c96192431085f9147604b4098821d043205bc5584203804a10e428e8ac5069e240c01f8a1f09fe15b410188dd0dba0f6419e83708607009415e81d70b7a1f5440182e10b4e14541c48549017a13843c288d30c3a1efc3e286f505f203cc2e789fd08da2014039816b082606c436e800312650af62da82a2856b0c3c16942a38b720a8c15a884d0192))))) (q (q (q (ReplayFast.packedGroup 6 0x112422e8a270ff61fcc24983e301620d642e9826705ea15640c681118d5e2544371841309d204443ff41c3819e16420e0c1c303e1032e06583370316226c1ff418b81962b720b7c281140d005e3fe89b5002d054e2a485150b9e188c30f40dd91021bf435f870e80eb0ba40a982ee802f037440087f908ee001c3e1807505e60bd439087f51006045415280170ff6124c21283e3031a1abc4a886fd0dc6104c2e984e90ffe146c5324017800e1f0c3fc89f50ee201d43eb878d08ee1ea407980dd10020bcc17a87210fde1fd440181c1022a03e4366801703ae05bc3ff851b13ca1fcc218851706620db40c586310ce6123413d8419068a0d7c50e83c10bde151c0618ade84f7085410c804d04f5062e218836d0d6206320b7c2a503d6142c0b786510d920b2453a8a4682df142c26481d7054a0de206ec00700ea1fe408a87c30f1a11dc17982f50e421fbc3fa80dd092217440eb85150a9215fc2e782750dea2a54469854a81bb11dc39087f503ae14542a485cf0df61bd437c864d11a61ad449b84e507ea063203ac7f91006070423b8075100203743fd8493084a0f8c48f80b10e021c1c3f9887b0cf21ad4293846e81bb1fe440181c1000e11dc3c687c30e421fbc3fa8115054a27d406e848d092205bc0eb818b10e61af444389370b9e030c065854f092a16cc1f984190a2e0d3c3f9418b8ca21c3c073841c82df0fec3ff40dd88ee1c843fa85d70e121c1c32c86b50e1e27b437f80e70ffe07a451287f308620d4a03ac7f908ee200c00385770bca01d43fd8421123d01d63c687c30e421fbc3fa84b900ea1ffc2b987f301ba062c1e2851908620db419886510ce61ac438083650e1e19941e185d9009a05bc1bb40dd878a14642188493092e0db419883610ce60d7c13a80dc899b073433644b593121752241c0c31469062e21888c882a7062c0a940758aba143c5248aeb116201d2237c4b107ee104c1df89d888431c04203c88713790db6218836c819b079c06643fb83ae0a944f6850b099219441bcc8730d7a24dc1f985b286c310c41b0437788de26221b5c14b0b0200421b0c51506da0cc41e286730db20d942c4835f009a15842ae860e86a72ad40c64285873a00bc1bb4269812a12da07cc0cf01f108fe0f5826a8413193449b41c18382115440141c18ffa200c22e8449084604543fa87210ff21fec3f983e3092611dc1ac84c10d6221ec2af418d896612d4258410781aa120a07cc0ff125102c6249847706b2247a055c24d040d00c6038816b02c600c423380aa81530cc43d740a1820e2192003c00703820aec401818d0ffe1fbc39085b50ff20284022806506a61fcc4ba80b10ff502860c680a906aa08240c680a90ff61fe43ff80a10fe6102c0e6820f0f5102c61a38509022a0f8c213833108160d840e981db0ce219cc4a8887b1236101c1fd817b016203e2107c5291209063639d818d041d082648a852d133e24041ce8379005e16641fe40a9820a25d40a0830706a608fc20e807d014e02a4250822d13760e0c0178342835f14a40d7418d83fe04144ba897f031a23f41428328835f0a24115401d807a04fa003c7fd100616d4391878d100607043fc8007003a1fcc29089010fae1dc40d787a8803b075c23b87210fea045428b843106d61ac438084c1091a124c4f087fa800f1fe423b87210fea070408a80070ff6124c21287d70ee21ea400e84cd01ce25044a888a10d5e1c0c26040a186a629144ba87fa800f0414050897500860d4c4ac82d3083a09a40c98421041202340a0800f000e2b9a279c7b70f5e03943de41a182920682050c105027e04f4050823e872b12441ca41c18ffa200c22a845d089213cc0e084230b52039c01f8101026e1ffc3fd87f3148a1fe424983470a520a244a0822b0d42079430985628b53200c22a845d0892070421187ff0ff61fcc3fc834708261a84309859d85aa07942b1459781ca213a2cac0e5002913de06a80cf0dc913ce0e0842310061fd43f787210f1a1ff43ff844908ba11543fd87f30ff2124c1f183470a22101c1b6869c899b0b5452a82d28997216422a8848898b098c3f644c184ce12cc2588605096b02640ce41a18342058a210c03d09ed105e005814b13ce0232066c0b10199104e2498b08880300dc01d891b0e690fc603886b683c7035c0f143a3894210821b6c3310d7a21ec0eb84e306d625b426584cd14a10dae19886bd10f618a44b441c18382200c3fe8455144e117421187fb0ff21fcc24983e308ee0dac28d835914c6174a1acc3e30e021c1c43d867906b10dae3f987f90116200215ac0cf01aa1ab20f1c0cf01aa1ada0e0c449100506be0d581e2831b07fc16740ab8746122a014c02901561d9c0c685bd0b761f5442c81878b421872094c1b7034e0232055c18d005204a40558413082a131422481050b9a1cec169897505460dac1a940ab80520ad42da80ab088211242228761096a1d743ab8477030e13cc3b286950a3621f4092874b13f60702055c2b50b9a148c28d83d506da06bc05585bd0fa502ae1ea85cd0a0a16f42ce87890a921f3c05581b911a61bd42e7846d09820c743d2849f05c50db601484b5003e1d343a4840115dd0ad60148417097e1cec19f8029082e06dc2dd84bf07e21f92094c18d005204a42098415098a1124082841f00860d4c16982b50546) (q (ReplayFast.packedGroup 6 0x75c26489d312a60d6c271402788b616d412687f880430d5c01085b506821fe43a980bd1002038406f8223016e1e3430e87a903560f041b58151140a11ac17787fb0326123411882ab061204943ff402190020084016838d0ffa0eac3f9802700561c8c3d4861d0ee2035406d87530ff2088c3c681c50a8a05bc2a88009029a063a1d5c45709dd093613f880107561e340eb82230ea609341bb851b0ff6102c3ff44ef8a4e2b4a1c6c58307da12941f543778892173428d8376838b23641c640558e4628cc374855100aa091a063c4770b7a124c1f1806701e217dc37382f505e6066c352869d1316196443d8ab9018e071213fc27f000113b647f85ce89d303cc3a6440d89261032261c2fb0b610c0e5028302898308d416c824689730da411885a2831f11fc0c744958b5e0b9a23ac8831102157428781eb112d007601f801c88df12044e0446583b617b2230c89901190fe61df858487a727a441440f588ea03d21e6c3e507f10a5e1e98297079905e61d9846082e305c40bc42ab84aa02ee57a80ba838b1f6c15581c50b6511861d88b09106907162d381c50591109e12c85d4884303cc3d2441381e61a8a208c00b00061b7a1ffc42d11590fee4f5880480cf124c03343f38f7603cc1b586a2800300a42da80008513141c144406796222644033896487d700a400043e983ca2cd21e8c0db02d50f362a985a48787034c06d86e487830f442a98a88805f00bc19340d981b200521cdc45b073300a4003439781a6036c36f40a5814a0e4e244848106d50de601d803909dd0dde293846484f7052c17280e10056205a0bbc55704f505d637e888102ee05d449e82c6847b0e0c11e420f9546083a06ec02901b908f603e823c86db145c1b6435988560d621b2c5b9137d072e28381ca867b280419e436185e61b52057c5bf015d0c96192849482131cec084435f8052230a11fc5c3047d02262dc808886bb1444261435380521a9a05dc5bf017509ae2df826a869717745064323836e264a158c0290e1d098e01486fe8393098c0e442918b0e16241cb83ca8513292426488e084df08c4137427b82d601c436e427388f6153c2e740ef87c625ac347834712a2271407741258a52176c4cd812484ab109c4b5424d88b6173210aca9d1535084e18f832509bd063e0c781668417052c0b281ab88fe121c1b5405b80b627320c6c52b05122974046410b86860dca07cc05f028503be441859c81770f8c21380ee815f109c1a3891b15da13c2052c14b082202ea033c8a3127901564988272808f0e741a18067014a0dc2000c0070ea61fd43f787210ffa1fe406481ab0ee21ea430e8047039a0ac402a82f1015e20040eb81d303b61e3446c8545000215041228a050dd1000623b8ab70b9e0abc26a83350dde1bd430d86b10dc624d404a820b07ca0f9c0cd85eb0002262c1be825b04aa14e2057c0070ea61ff43fc8047019215dc40181d70f1a15245638ab70ff60cc43f9852d088a240202ac2b1039a1dc430e87a901e6032439087ef0fea0154400880303ae1e3446c854503a6076c07c85410a8e091412586e900e2118436680af0dd903e623b87210fde1fd45638ab70b9e0abc3fd84d5066a0cc437786f50c361ac438087f30dc624d404a85d50bae11141f283e7033606642468419000217ac1a7837d131615943ff40558192200c2a484770b9e0abc37a86b10e0224d40c64047800e1ff40d58753086611dc3b8861d0f5203cc06487230e421fbc3fa88f70162200c32886b10e02011c3c6821310022364294821505e2082c2a3854f04d203e412682f304b61f0c56787fb05a62824085808d00aa1b32134c0c9086611dc05886b1033609a432240f99182185407c8a7c842b14a42a087210fde17542eb85590a6e167c1df84b70336153c4ad856704b21ffc37f888b0f85084e00387530ffa06ac0f8c54911ed011e003875301921ff421981ab08ee02c438086b10c62186c47b87210fde1fd451d81f10a92082c11185470a9e083c128825704ce084c10a8491008e135c33f83ff0f5a0e1a107c5f512b61a241f4420b892e05c44e341f1819210cc23b80b10c3628ec380880311ee1c843f785d50bae247c2ac85370ff6088c2a787f312b6159c51841c38a9a26220dec25709d9025621983ff096e04c404a839306ba0f3402886030d1106ae3a980b913ee200408d8802831b10cc53e87210fde1fd42eb85d5092e15842ad818d12de1fcc25b819b064506364ef87fb0bae2924222848d13c61ffa03bc077025d04fe3d683eb0dc504461f386e281f31a64326897681eb0cd41ff40b190e6285a043c4910bad00c61cc839b09c9005e48d86690695001e3fe89b50ff21c8c00387c3002e200c0588031084a10c43fd87f3122a019429685e509ea1ea4107829103be077411588f9041603fc09f807f010e050406781bc8063005c40180070f8602c415284770e46045401887710f52187407980f5122a019429685e5041e06ac0ef828511f20d5407d867b011903d63fd83e309261c843fa87f311be0d6456784c10ab20442018c0171006001c3e180b10ee200c43f9891500ca14b42f287a90522083c48981df03861b32018c771002e200c00387c301621ea4018861d01f203cc366403180b203540ef8031041e065c40080f5118a1ffa058c2a508ee1c843fa81150846) (ReplayFast.packedGroup 6 0xcec198854113450cee006800300161b943a3870d03421adc1c284490e6e0cec39483e307361d0c093c431024d0e6e05285530e2d0e16386800300160684452801d807a00fc0a0801d035a038a19dc0a507420e943a38043007a11741b940a5801a000c00583db0dca0e6c38980a50e8e055c03d8043007a1c94396803307461cdc1c287290a5a0cec228845d0d6e104404980c6870b0f6c1d1873707361c4c006800300161b9405283850e861d1c0428043008215c407285010e7d0e8e1ed83830106010c01f83a287b71d1c1ed844107a90f6e1cd8713014a1d0c39b81a10e8e055c3968033001a000c00586b7079a108c22b845b0e5210441e7c2dd0192006412a43cd801a002c00186b70e8e00f401f872311f6087c53484110e52148c05b80c912950e6e0528743070a021402180410ae20e4c281873e8727055c1bdc1eb166a1b2435e836e853b0034001800b053a1b32052c74700f6021404180a506b716d446b40a58e8e010c02080a50e7e146c27f40a5801615dc3a3800d0006273c39184e7014a1ca41bd80bd01920d6c386437b853a1c4c0168156814b0e1429380a486b71c8c14e871302ae002c3a3800d000616f401e803f11f600743728423089214ec39b429d8e8e14a4020803d119d093623983cc80ef066c03b4211818a2b720dfc0bd027206b434641a18b6a1d1a0abc73b0e3502de3ff80b702ae216c39f83cf0f761e043f4829d10c60684171863c816f218c10880b70f3e1ffc39f8781004a1fa205bc2110ec6055c42d873f037e1ffc42687810fd21eec0da829d016e121c23f83db07e608d416c831904860694011880906f502de0b580b7020d08460ab885b0bbe1ffa0abc21102ae0e6a06fc065020a037c4768128842308443b181578ffe0f3c0ab8781035a1fa43dd829d02c6119c25281a101e6052c351824d13de1cfc15e82e3074e0f6c11a824300461cca126c73f05c60a740ab84a50726091c125848b0462008c1cf80ad011908461ad8157049a0e9c10884a507da21dc2aa424d82ae1ffc3f487bb0f020e4c426886302ae11b41088861107a205439e824c87830f2413a858a82af0844430886302ae0e6c3b1883d102a1cf43c087e90b6a213423b824d8782093214ec0f30e7e0a721ccc49312a21bf4204891f01ce0bc416941578732055c1f543ff8c720be426282e887d71cfc3c087e90f7606b42f38165034a05241718312873312941cc434183be05ba070c5f301c2230209ac129026a23b20abc34110c50386232854281bf111c4dc40b781be055c05b814902ba0384171802b141e0c620abc15709710f4618e8317052606921a0c341079f1fa43dd8781019e03542094341868221341088861107a205439e876308ee09341a0884d0ec6037c1cd87e907831eec3ff821110c21cfc2a488f7039a075c3cf852d05320eaa1cdc763042202e443042118ffe08441cd439381e61cfc1c9848909021a8c1ed807109810eae0d284c308c10e6e3f487ff0e7e1e0412bc38d03620da40d28256871b0c5c18e829f03490d6e42683418b6a218a164c39302c90aae17c8080853b01bc03881a515921a8a14bc369097208c40ac8246827f00a409f428b88aa173213fc4710b9d09b601180ac84af0a2c18a424d8ad220aa108c5dd10c5082e18e831706020eda0a8c93502a1070646980ee837f1ffc3dd87810fd206d424280f3024a1a8c069820a824b01c41e841078972059a075c8870052116c07589bd024a001a075c87b0a46237c27f80410b8e116c21183f707c603ac3be40ef8a92144c26f40eb8052001c012861c8003000440140918c3a1ea4079810701e605ac0b2807102961b3203cc5130042200a00bc0eb002d006607880c9054a00a434786991102254432685fd0fbe0b2448d82b9025a04ac0b882570fb2006404885ff00f20d1c31680ee83570c7418a81b70349064e224841e82d3149c485402d85b600b2092c5b51616213c48a829b0a52265c5728315063a04a4136887481df08440e0405584ea086a010c27f0041009e26483310a2e0a744a940219002008429485cd00aa200401085290b9a108c3fd80270fe6237c01481690ea604942da892f0ff21ffc06480ee82d32004010852907361732092c7fb0f86009c3f98801004214a42e68115124a16d43fc845f094a06aa013c801004214a42e6899b08a20faa010c169004e1ffc3c688010fe6008409281d70ff616d43fc822308161d4a010c5c9004e1ffc010878c82d3009c3ff878d1002149c01040278f1a200428d85cd0b6a1fe401387f304460e6c3a94125899216d43fc83310f1a145c014822303ae1d4c271837708921b143e189f503d60a9432686590c6a25dc164858f043102961e7859a804304940c980210ff60156220843b07d500863f981930042116c226875304461fe2010c27f0c3a1ea43b88193004220041cd840501e61fcc3a9845f04f202943e186cd00e211bc02a8489052e05ac0b48149037d0496092819283570a940148331086a032439087f507c60954078897d0d1e1a6402588810bfa1f7c164812b02e2095c0cf419384fe17320c7c0290992142c275868482a31acc1ff402184fe200401087f30a4e173401087f3024b1144013c45707d5008600080bd100200844cb845b0f1a009c3e189f5005a106c3ff402d926e192443e85f90a2e))) (q (ReplayFast.packedGroup 6 0x58c27b8761017a05b4138802304f6070c3ce883910221ce428784c50c721f3c152836103d618cc0ea81cf0329086e3bf87e70ffa1ee41638023140a27bc1bf84c30349008e3dc830d0045067e3dc824b12be0a020cac19f0092086c3178475065a039c2468194833f157428785f5033e266434484750c321b5c4b18290858f0a740d1816102ae0bec18a428f8ffa1dfc2bb885f1232095c3f342818f7203cc038806f0dca015c181400d869e117c007800c84f7070c3ce82e10ec209ec49c877e84f7070c3ce87fd05b61f3c17087610f7202943f34207851e0a040234133825207ec09988ec83871dfc3dc87fd051a1f9c0e1831d00460c4a0e1c7b901e6058410e814b02b20d04372417b82960b2207cc1b701f1056e1e7846e820f06dc0ad40238efe015c0d882f905fa0bec17880f300de041c236817b02c6105c172886f08ce1b9440b83a90a820e3c4f7802303be02b410383ad07ba082c2f185cf09d6296c377417b820e11b43bf80f300ae023c17c87cf05e213dc1e18761109621dc42f89190bba05ec44a83a70aa905ee16e82a5017a16f44088739039a00ac15c86e50c86192c32380b511021bf42fd86f5058e26442eb85d50b9e05ec429848d038610742118a90820f1dfc02b806f01e606c40b5810709ee0f0c13d437f821e055c11d8149020d0dce12b861c834f069c041436980be05021b3c2f30ac215f4131435b80ae0baa1a1c1e515020b1216bc30d05ae06fa19fc101008d097637e844515760f3423741838096269a053c2f915de0c5c12e8183014e011a15ec2bd0fd50c9e4ce891885c707ac26482db054a00a4064835312ee274c31980f101da190c3248349110617e4337824f07de01242fa42d9853a06ac0d3815680eb003c11980f300e90af63c180f30f790a8e2138262841716d4432418180ae011c0c083128007000c10540df8006037a09ac00302690a7600183d0852f000c1d542578006095a13ec003071909e60018296820f000c083423d8006130210ec003097100be001802e8357000c0d5418d800606320d7c003035d04a600181288407000c2bd4025800600920dfc003076d069600183668343000c1c4419380060dfa0b0c00306d1056e001833e82af000c171412780060c9a08bc0030715043e00182d88217000c1c040a580060af2046c00305450216001827c8107000c10e407b8006080a02bc0030349011e001808c80871524427404180060e7c1d380710292056c1718057049621bc118823d011900fe3e084210ed900f63e1876d02c21f4a019c4970c0a12ca00ec43908310036087841e801711dc28983310a92049c2d684ec8007000c3a385c90079000e0068003001600743a3803d0a5a198403d829d008e1b94021803f01ca00ca01ec00d0016000c452801d008200f4115828d0cf901ee00e8747008601041ed839a803b068400e4033883e1ab200ec003001a002c3458085010601ec46b801d006619843a38043001a000c01f800b139e029436f810b03261ab2085c00d0006002c02386e508ee10c408b40a5801a000c0058747008e1b9454389ce806701ec042808311ae0034001800b008e1b943a381570e4a1cb401986cd0bba0294222845d0d5a1b7c16f80c6814b0294023807b07c2010c01e800302150076452800d0006002c13c86df0d160034001800b00f6021404188d7068619843a3801d08921ab40ab803d001a000c01f800b037e2a8412a401d8006002c00e43438e8e0294001845d06860d6a13cc00d0016000c1b986ad00f6021404188d70d16011c3a380a5008600f41a182230cc2111413c839c86e70034001800b00f6021404188d702ae1a2c02389730dc90d6e0238747014a01ec021803d0b9a09e61b9852707c1011e3a3800d0016000c023845b0dbe01ec0428083089a235c22b866108821ab41f1842302ae1cb401982dd00320922023c04707060a72023c00d0006002c1ad800d0006002c4528747008e00544cd8661007e00f447d86df0d16055c13c841a86b70f543564047801a002c0018747007e00f445288fb0dbe1a2c0238661010a020c03d822306b5011e3a388a5007e00f447d8003001a002c34580a500860e4c1e685b5008d0a7614e874281d7139c1ff40b781d602da20dc41b016d07e60fc80b689eb28a405b44f1930602da1dcc4e707711056273841480d701ac05b44ef945e02da262c4e7098913ae52080b689c715ac05b44a38d2e02da237c579016d11ae49780b688c3299405b445f959a02da19fc33f016d111e53c80b6887719ec05b4413943602da208c903016d081610280b683fb07f405b434f869e02da204c56d016d07fe0ff80b687e7139c29843eb8a3e02da1edc523016d0f3e29280b6879b148405b43a58a3a02da1d1c4fd016d0e8627d80b6873713fc05b438589f202da1aac4e706a90dd6273852e8677146c05b40a586ea1ca419d874702ae1cb4019800d0006002c052842308b6113422084110d6e0f3c39b40a5801a000c00580a50d990e0e1ea873703420f32052c08307060cec05283a1074e1d1c2ef84bd07aa128a1bac33b014a0e841d28747008600f422b8372867702941d083a50e8e055c021803d001a000c00586e506761ca41b98375088a14b429385210e6e1c4c3a180b703d60bda19dc747010a020c03d835b014a0034001800b0dca) (q (ReplayFast.packedGroup 6 0x1e8c14687be810b07fc1e784f1060202340df848e8103192c32485fb10fa1e9a02fc059042d000e02f8081000602bc04280a10cc207743d740a180be020400180fd12221f72042c0af03be017c04080030f5d0206057842100ca037c29685b508ba0d54142405f800620bc3c281ad00be035c12c405f8f0a02bc428805f0266155a02fc785035a1084001882f01be2164032805f083604040df8081011a0b3430380a080bf23b409481388007061c057810501fa000c0c28003083a02ba001c1050202000c09a8137010a108420a81cf08aa108c07380af039a017c2cb8347123622ac2ba4085837e17740d782cd0635017e0828101037e1df415587e48007017c00181b70109000e05781430056041408081bf01fa0d5c210818d00061b741ba89128007000c0c680af028600ac0828101037e03f421080e304420432071c9130b6a0394071418d82860f1c057802b020a03f40c2c6dd026707743df4003820a04040df8133059a08ac0c2835708420dd40e18002826704040df8312820b244430e40e5856a033c2ca40d1919a223441740af815e000c1438132815f02bc0c681f703f6089406881c304d5034621080af031a07dc0fd82250252041416785bf01ca09ac05e85dd01a22c2c21283e3064e0e6434740e5815e06340f281f703f608940948105059e124c210857701ca29fc18187050c26109c03283fd0e3a06fa167c2b50ef9041608283690341089609480f9067e04f20c6c2d7044a017e02f8085811a0212057c0af00ca063416b8224831b02bc466842108ba1164032813503ca07ec1678101031a0bdc43242cf83ee04e4135c5570f0902be02780af0842259c16781e505a6039c0808137037e08b42e5882f084606fc11685cb10b20d1c13586cf0cf20cb2135c1bf045a172c1358858815f10840e7828b043e086c417885910ca21441a3850d0aba0c3416781e5152e02ba167c2d7059e04dc112430d88420bc4046830d06ca017c38f4427966a20b2210c65d0c3910760ef87be87230e4419c40d983ca039c20340d181a2036220dc45913fd0f7604c819d09650e5e07983dc858b1d443a484e9072d0a1e143812881330264259429b83ca0b0457d83a284b3019422981428133026425841858536061410f8314830b087c0c2408f85e2015c2eb85d5058a023c29b825912b507560ea80c512ed0ffe0e183fe829f0d6c0a7804683e30b840eb81f083b3076451b4407805226a202ac04900a9068604689d503410efe2ae8a7f0b0a008e24683bf0045061604681bb0005027e1258245013e0614203440d8ef6177412b87e2880f099402343ff853a0c540dd805687e3001c0da88de87bb078c1ee43e1814e24421eec0f302ca05ac0a583f0823b04140dc814100c202344b340518c020142000c0010239038600080e0818f00040634019800200621ebc0010bd10f560008878864b000419243d3800218520cec00103390f4600088708243000409043c3800215a21dbc00115790ed600085ee8767000433143b1800225121d7c00115290eae00088c0873b000423e43938002152a1c7c0010be10e36000866686fb00041be438b800217d21c4c0010c150e0e000898a8703000433f437f800217ca171c00113310b5600085fe825b239442840978c6a17f4024812d0262039c04b899505a900761a7801c823b142c17140c7823a031a00cc2dd00310db62a489ac868300041b641758b7a05d20c1c43703050cb62dd840c862317740b44303894a178a172c4a509150b2625284a0804712f40114291898e008a0ddc1bb004506a60d48022851f11fc01141b98372008a145c44300450a061eb802284f7127c0114261893a008a12ac487004508e62428022836706cc011421f8bc2008a10dc44f0045073e22d80228387177c01141b58882008a0cfc44d004505e60da8022816f112c011400180022112006c3cd088a0032003c4570045000600088410fea177405b400180021e5401485490a2a001a05bc7770c3a0b1c3d8400787660ed41d7869e800300041ed8029000e1d6405b85cd084616d441880c9043e008c22b8441104220d40bc8af504a902de0e180230b6a20c421981c3004611dc55186af0dfa2a3a003c0010b6a20c41ed8029000e24542e6856f1042108c22d833102f2008c34e8477016d001e2da88310052070c0118477000e2a3c2ee8701080e2102000c3b507620ebc01484c9000221042a485070d8d000642281cf04361e5401489970002265c01185290bba05a42b7828b104214f40cf88308437073c42283b507621fd40c7854910821ec42ee82d90c39073e3ac81cf0046211410d821f87660ed41d78029086611dc465421b8b6a20c20e7c759108a00a42da88310fea073c3ca821f104210d40cf41cf908a0ed41d88223031e20842a4899b1081070e42285df0fe9067e1da83b1075e13242848331160d06562ae86bb11a61bf436d898e82e305c4541402390be16d4011410f834605840ab8a0680471f9c3dc87fd04361dfc1638023032a043c13c8312821f08e408741958fce212c147885d0ffa1ee43bf82c701e6086c42f827b03861e740cf827102ae0dfc0878311029211b443b823b02c6098427b8761032a0f4c2a4851503ae0f342e786fb0c6a111a0cac77f0f721f9c079884b051e21743fe82c70622043c11d81570292) (ReplayFast.packedGroup 6 0x206ec24b0001023e2a88000804b077c00040198526000200ac8650042006400a878280331e0c00c81c30279006630e819101921d04012808f08ee06243e98afd0032067c42b800111b206bc03881df021e037200ac191011e1d9430e8025000223640798201002a015c06a805f0b9603e20c8c5b50325023e047813d804a187207fc1ad019e112407f813c811f236400081c308ee00a440c87410c3a052c10e8313009e015c17e82fb0fa6105c15280bd019e1d942198afd0032215c06e85cf0a8222540e6827301621944380808e81bb0a9418982f100521bbc37d888101ba19342e582b9039a06420d7c5cf0a82071400041a9846200020d2c2430001044e40d811300fa0d6a0cfc2bd002906763a480f10ef902d60a080b5028506562c582530b09004e1f18029002625020b0c4c302c1064e206884e82f724e430e809101e60a3c12a836b0d9900ae40184e3052a03cc0bd8193005e20140a681950dba01c4125802b02c506561ad89a5112900be14a895f134a0a544af807301e61b74017802b15c201040b141939006065427185410aa6064c40282f1140905ee14a817a832b087c14a846d08ee1e14428812502f709e40b0830f0b1a09ba092c0f3056604940bd86dc8327200c10f85cf0dde1bf448f85d510b215641a783a2802721ac34e401180260024008832881b311141a783cd082203641cd41918686089a08bc749005211dc08b87650a92002c2e787570dde1be437e86b500020a340c8825d0ebd06462128498822f177412b801e8217042c08b82e4831b11e4552409984ce02641c1418788ee173a0c2c5bd05ea0ebc1da836281170cc42a4808b0b9e16b40e086f482ff15243784175852a000202ac2c100aa076417140238dea1b6c38185cf0b0a174c236802282d317744eb413787ca0f5209ac25b037904ce17882f900ce1f52090c8eb0ecd04764488766822302743ea410d83920ba2082c19905ea03b40ba849702fd040602582e2811f023c564409b8b0e026c2c240fd855a0442041c21f062e0c540d48082804f10e401340df931e161c2c282510137026c1e840af89e20fa4168402d8a9200b2054c1e5144207fa050c491072a099c04c80330339009e1a78411018e1062000c7bf0202000405480270f5e028400587bc804f02a43df80af0f4a009c01480a10f7a000438a80df0f6a11dc00c87b70a92097457440c783220b22057c0a901421ef4000802701be1ed43d48477017218743b581890c721e1c2a482af03ca0be43648631166a2c9c1028271034900b615485150d7a00b417384e503a20ce42d78210803310cc00c40a98f5202a43de83730ed5006600c893e81531efc08080a90f0e00040f88026815302a43d787a90f7e14b42e68451088a1ed43db876b0002009c3d587150326031c3d240a980021efc0058100805b152428c88730d7a221c15481d10c3e150c13f812080031efc3d481c3004e1c5405485cd005a1ebc29683cd0f0e16d43da81c700021e94044c61d07c218e2016c02d0f7e1ea40e180a90b9a02243c3854907b6009c2da87b501921a444a586bb15761eda054c7bf036a1edc0cf87b507c6001c3d78423005a009c38a854901521e1c05787a50177006412440af8f7e06d43db819f0f6a0f8c00387af07e2009c1de846a81531efc00387af033e1ed4111802681131efc0448026805b1ef401687870f7e1ea43b58179069500b63de87bf004e00b429387af0113088c080402d8f7e1ea40e180270b9a16d400387b504461eba013c7bf004e02bc06f87b5004e11dc3df80a10f7a15242e786f511a6002c3d7874d01761e1c2e280290d0a03f2013c0df0f6a1d3405d87870f7e009c2bb802d039e14542a487a9037202242e683cd0152187c46986f50b9e11b418e83170522097c1504089804e15243a680bb0f0e14543df802d039e15dc38a85cd07e602243d2811d0772038e0ca836e811307ac2a4851501121a0c44186cb08da1b5c38183be805b009c06f87b50e9a1efc00587af08ba00b41e685cc805b1d3401380df0f6a11dc05d87870a921b04342402781be1ed43a687bf004e00b43d281cf08ee11243db83e30846117405483f70d1e00a41cc402d8f7e1d34013845d08921edc06f87b5039e11dc21187bd01761e1c01683e30f5e02a44ed823e805b037c3da87b707c611dc3df833b01520fdc24984610d1d009e3de80df0f6a1d3405d87870f7e071c013833b0b99009e3a680e30f4a173416d85270f5e00b41ae858f004d038e1bb87b70b9a05a419d840b0f5d037e2da87be814302843df40bb81c61efc05d84c90a5a14a43de83070a0a15743d480df0372070c2da87b501521524434828904e2261206fc7bd0aba16e43d783c509e611242a48a0b0d3d02ee3df80df01c61ea405d81018b6a1ed205dc47702021ef418885dd0f5e02a42b784310f6e0f8c24980bb07ed040623b800b0a921a0c3d785cf03ca019437a822911a61332071c7bf07b6037c2da87b501c61ebc48a802901fb11dc3df87a90bba1ef42a485cf0dde09743db80e587c61094249846081c71efc2da87b507b6037c23b800b0f7a1ea42ee80030b9a15bc25f8a270f6e0e14249855906b2174a06fc7bf039e1734057c1c30f5102862ee87a8813b1e8c0508803015e0272027c04f062502be02781fb062605843c240a19006)))) (q (q (ReplayFast.packedGroup 6 0x286515801f0a2e20ba04cc481000d02461b9800680ff212407887ca80fb098444f4059803e0484170805880b70a2c13d888e80b3046c4484025804a05ba029c7a30087007c00a402380ae0bb2009c04300b20244011801f1002001c0d68013008e055c18982fb0c39004e00f891908ee00a43a08819002a04540b6801308461174224882d10ae0d0424986b10e02030a009c01f1002001c48c8477035a03ec02980e70206215c24984250026067c198805b1059014e00f8801035a28540cf4023803e01644008007035a008c178805300b2024448c8043003e1d0440c801508ba1124416885706821c0448f405380b201f403f801f1002001c0d68053033e033c0fd861c8123016400f80b5100101ae128858680b3010c01480590a92061c37786f50dee220c37e88d30c4e01ac26485070aba0dbc1bc8a7f149224ac2c38497026a0f241e8406b80b2152402181870df21ad437a88d3126a1bbc37e8951001611dc01483ed012203440508505079a01ac1098727104e14f40a281d10926120c01985eb0131034601481150846034420080330926030e13383dc8143010c02c800b0a92061c377809101420394413861d000e03cc11582b5099d028602187f30ff60f340724091889201642a48043030e1bbc37e800b003e02440508b150b990286224802908de001c0d680ff0c3a03cc11580530cc102462a481870df21ad437a88d30df6193437786fd001611dc0148115079a01ac39387f303ae054c0a282e7066a18742d087c7126e030c1fa80a10649016602c81c30466187202cc043039e1dc449c817b0122035402d846d02861fcc02c833102a61e32086c03307b902d600f823480cb206c177404380ca11543fc81cf0846007c22e8825109e11242658493078a010c45e8007035a11b411d87e280cb01942c1409b82fa026a032c065038616d411987e280cb16d403287e304661fe2032c01f162a16d430e810d1616000c3e5820d00521cc400f804303021bbc37b88830dfa189c0bf806507b620941e285130b0a15641c283a103f2237c0fe81290406078c0034065800601940ad8849159e156427581fd025202d4089814082ff157428384c914fe07bc24b809a821b007c58a85b5161618743cc810d02fe010c0c0417f8dea234c1b7410d8f3200a44058731003e010c0eb851503021bbc37a817f12a21bf4469882509c20f342d6825d1092124c48f8acf05e215642758385068a103c07382d3021906062e7800708da06b411d417f8a2a075c01486ef0dea1bdc37e88d30c4e150c30f817f065e09c44f885d705e20c4c0bcc1ad000d05de0ab804e81af035c0034169833607d4098416181e6001a097c239000d03ae0bc8007800e1e12041c21f02c2020a053c2d5025d008e00c8312801b10240d48412800f001c006877102d2070c01183cd0301008e3b88007003e1e0c0b481ab0385001e00687490046001c0d34023803e1e0c0bb876905c21dbc2a487710e5e18e448880a7038623dc0d3400d803e1e0c3b881770ed20dec3b780eb0ed9001e3a482010eea05dc3b4801f0f0607c400f87830e920324014876d0ee205dc3b481c3000e00340ce872f06a6145449b854903ca191c2758559004508060bb82230ed1076643986bd110e0ae430f83bb0b9d05de3b8876f02ee06ee09e823682ef007c3c1817703571dd400581a78b6a1dea0bbc52d02ee06062da877b08ee007c3c185490052069c2e74177803e14b43c1876f0b6a1dec23b8683027a085c0f2848f0301010600f87848013007c3b3861d035a03cc0bb855703561b740388163029a0104004808f043906ae0a5820102c601bc039805707f505de07985570d2605da083c1070149069e377825d01ca1df20b4c2330edd00b617081d70059021e043849104ce0f4a0a8c175045216940ec83d900ad027e152803c803f069c2bb8021048605a400f81510aee00842ee833108ee03244b48ab702ea1a542a0887d0aea073418e809f062905a600f8151086e15dc01085dd067616d40c980c908ee0cc44b481751175007e2bb80210bba020c00f816180ae06ec13e41518aee00840d5816908a2064c0b08477047e17740d380c9003e095c3be8151032e09f20d3c577004217740d3801f04ae1d220d5c577004217741b9877482c315dc0b08020834f15dc122861d048e069c0d5829f00ad091e2bb8020834f0c5c0d381aa848b177401042438b6a103205dc42f07c602ea11fc44502d108d63c18235003d046e08d809c802b00543d0415182a2277a11ec25d10910586003816880030584000417b82f60002015c02b000100be0178000824b0494000405f80be000211dc397000108de1ff8000813f027c0004235858e0002119c2d9000101d603a8000840f081c000423189460002115c297000108a613c8000844b138c0004221853a0002020c0410001087611e8000842f130c000416f82de0002100c581000105de0bb800083f7105c00040f381e600020fbc3ad000107ae509800083bf0d4400041dd846e00020eccad10001072619e8000838f1ba400041c5901e00020abc1570001070624d8000837f0ea400040a5814a00020dec9fd000101be037800080db01b400041b7847600020d7c2830001064611a800080e301c400041898466000209ec28d0001043e123800080e701cc00040f9848a) (q (ReplayFast.packedGroup 6 0xa42a484c90aba2c84022869f0dae1b8436c85cf04fe125c44186e30bfa1af425481ef09560adc05d40678576016402180df00fa01ac3ae80b9027a209429680950166025c03f884900be019c2498025018a0bc417a82f30c321abc1898077032e029a04bc029088a025a02fc2bb00fe2124033802505e2186402f40b38052108c2168849012f0364454815a812b209402180b910161cc401485490992141c2ae804500361b5c37e8acf047901ae0148549022e061c21980b901921bbc37d86f50dee23dc55b80690dfa17f4469862709b60c7c19a83e507ce299c0b881691312038403585d480b3037c4288111013a1d9c23b85bd086601642a481870dde1be437e86b5006621443b38549030e1be435a8ac1086611dc37a893501821bdc31388d30dde22043a2881d025a0a9408e80f514fa03a41b380e080b3005406f8767022221443a2881d025a016404b83310129025e428847701be1d9c2198111054a032c3a2881d025a16f404e8ab70976151c2a7868f0d321934082809703a6134c54980b2812b11dc21982a5019616f407881d309ba13540c382af0dde1bec37a86510c361ac438080fd020a24d404a84650bd6066c1bf83af054503c621985bd08ee23dc058854709a2194438080f105e60a8a078c47708660a9406585bd066a03bc0e984dd030e1bbc37180fd026d03be219847704d202c430d86b10e0205c410740e9886603a455b84bb09b20e1a074c4db09ae23da06fc0df002601f4074857706060172074c07d0012005206fc0130f45037658882ca819f132433681cb0d76234c44186fd0db6261c1bc824f12560d241e480ce81ab16f41d785d681271e8c3b381790125033e337838b092e29fa059c38f07aa18940a380b2818f0c7418a814900ad007601380c70039033607d8850818f0264234815c817704c4095804b01e203a41c4860c815f049417640ad81b61b72051c54905c21b5c37086d911021934157803708f200b200cc01902ae06bc094814f0116001a04dc263019a0ac202ec13d00b9025e088811d025a25da049c0d704b1022e03886dc81030504402407d802e200a031c06f00c6001c05181430272112440d40798292052c10b804680c701bc01780070282048417281bf00c601e203dc1790626055c09482ed031206dc003815f01aa033c08540798312042a02dc12900b501ce0a28073005d01b60a4804680c701b41d3839f04da037202fc34d062501760bc831c80b7057c0db82ec803715242e7818d04fe141c2648585079212b4257805b0c321aec25584df056e006c098405b8a0e161c26480291102220c1b389ab04ee07b431d8637045e0e32022c55d0dde1bdc44186fd0c4e07bc53f809b1491009637e8029092610b401285590ba500964a8888101e2124c0338113080d005e00b85828043031c20f401782c600842a480250f1a088c3f982e10192075c0148021002e1fec02282b904ba190a022c0250f1a075c01080290b5e0b9c12e86ba802f00943c6802103e20b8411180c903ae145401487ef0e4210a44868337066a005c49b82b90f8616bc15387ad05ce1a1c35d86c511a625442fe80970db60f2c0ca83b306fe04ac0b98940802f10a411180c903ae145401486430c9619244a885fb10fa093434282e70726005c1924025804a1fcc010800b004a1fcc1988063008a06d4264802101de2aec35d404580c6017415280250fe601e4198802900421fbc39083db001615240da805b0ea62b2c06484350102022c3eb8977031611ec23981cd03a60114103812904f6047c1754045845a089c02281e50c9e039c074841f07aa0d1429f8aac80b7002c02d8103040e017a031c05d004a1fcc39087fb0176058a02ec7c302c600943f98021019201743fd88df129611aa02ec0250fe6008403182f10662152414481ff0c3a04244bf823100b9018e01287f3004215242788241015d01760ef86cc804b00940108029003e1fbc39084770a922c542e789150dde1bec37a86f70df21d4c04988810dfa193449a88d30c4e1ad4064843311d200cc53e8ac1156e03d406084db01c226241b380df0ba9009602e87c30fae009417588b9060a081c023815900c60a0403780ac80bb0aec30e802505d60bbc132805d038e01cc0a8807b02bd01760a6807d0611009609481210282081c03a86cd00ba01c4012804702b20a04056416380261d4a03dc15900f5001e0b1800682bf059c003415d82ca001a0acc1b3000d054612a8006829b0a3c003414b8346001a037c06f000d01c6038800681ab035400340db81b6001a0a4c1b1000d033e067800681a7034c003407380e6001a0a2c489000d05060a68006826b0574003413382be001a094c149000d04960ac80068243052c003411b83ae076202ac2bf00a900b60f8802c822b04cc401411385860a6a081c17b0ee1014617081d48037006c02840ff803e164a07dc1930ff103ce3a2801f0e8103463b3801f0ec900e640e801f103100de01b8039080e1c6201ac03500720862055c1e1034a2c7c06e402f82d6001a015c02b044a1872015c43303ae0454106812100521d1440e835708ee09a447b80b10c3a05d400385410a8e153c358870101e608a4017815100662014015820f0f8a02aa020c5150ec9002608a80090081030e00384810003001c05a80010c3902d600381250c39) (ReplayFast.packedGroup 6 0x19443188701007e0ec40c281e702320fba003c0310c86192437e887d076e150c1c6400585be0a941b0851503ae15242de805f0b9e0abc05f80c50dea194431888d3076206140e88054800700e40088031011205e400180a5002e004c06b830302ea0c4c17f808d060201bc017800701320554002800f0155005e0088179014a00243f140118022005c0158011002e004c0bc803100d600743d1805d038a0c0c30e80d7002605e402c8057013201bc07f81c1000d00760bc80d700e6004c106837b0002219404c81750c3a006640280ff032201d407c81f700e2078200bc0090f96002401880cd06f60092008c011002e00ac018808902f2000c06b810700260c0c0ba831305fe0234180806f005e001c04c895d02aa13d44d281dc802f0024033875c801b052c0a4804700ae0032008c011005200c4012806b005600c401281790026035c04987a300ba0c0c00b8859087a10ec101401781ae05e40e282f1054a00c420288df002e079406e80e70646015c30e401787d60e6a008c0110e8a004c3854011801201ac15282db03ae00a4018861d002e00e40bc801d0092145c21180410026035c05a885900e6008423680990022089403a886515160c0c00c805f02a6046c18c83330ca20bc404d404185b600240668549009a010201cc0090071012630e800902f2007402480cd0026035c05a886500e60264034404982f20b6c0188549078a0134020801301ae02d4039846d0132054c15788bd100a0cbc3808491092e14d421f404185b605e401881d70c3a002442880410922125c03d82f100ae018c05e805f126e11e432186fd096900760bc80090062019c00980d7105e007442c4017801200c4035861d080a124c00b8423085600e4014803102f20104024801301ae051404c882f100a089403a81910606006403283190276018402b406b8faa004c3a740178062124c014861d002e034402080490026051404c886500d30894402401780620b6c15284930052145400b854906c20f1445e869f08e211e42ad838d009a03541d583af0e121c1c07b86590cf2219a026c515006209d41e0804d0dc218d444e4049805201040098000808305e4004803110a201ec17880570bae018c38480bd0411005e28a82a505b600242a48361002e00e63ae802b8b6a1d9a00bc017002620ba00bc2a505b600a4004803111aa004c4288001023611b435887010219002e3158383009209d410a4009806211dc0348009003e005c01481d7001610cc0f880c905c2088c13488f70c3a02c401c80f30102151c32886b10e0203bc13384930922215c1c683d7096e065c015803d05f20722015c3af03d2098a005c0690012007c018847700560344020800b0a92054c3ab8187055e0cac37786f50db2234c1b783cd01ca1d7c22284ef069e15641fc83708057004c004c07d0056024403480090ece00c40f88864805700c4004876700d20834181806b005623ac03f402b80d2142c05085050aee00243b383ed006204b4015407f857600c403f8302810300c42a7830a80ff15dc01880090ece10cc3a2881d00d211dc1f6802903ae04b4111890d04d223dc058882f066a0cdc26885470c3618c438080ef02e2021c1338aaf0702124c33583a5005501ae01883030aee01a400487670faa0b7c01884330e8a20741f681d7013e04b411180e901e22432004c009100501a61f6802500610026018800902f20c0c110861c80cf004c4284031806201f40e1861d01d6088202fc5490b9e1bec37a864d11a6125415c405b80b6055a018c0310b6d0166017815d00e204840a080750db900fe1ea85eb155229ec13a83ae806301f4018821b037204bc06b805f0c3900c6075812f006202dc30e805f02c216d402540318c3a019c30e803f006100ee2ae86bb11a6063c37e86db0076263a01fc2f9037a03ac09785b5007e01cc040815c807f0be40f5804a8063016430e8069017a036c16280d3007e0b84018403f807e1b42034c0eb025e00bc0ae806f0252015c0ab8312806301641bd82a506c215242bb81d70052028410683ed126e190c324864711021bf454685f910fa1bd42a181d10b9e00c41ce84630bae174c02a8559080e07941d085b50a65019e2da808310c9017e0b0805e80b30164538405f805e100c0ae80710242049a02cc07d025e03ac30e81bb02c2012c0ae802f0242022a025c0d3015900864e880210831009606f802500a61e3c38887990e9615240c384330172032401486ef0df61bdc47b8ab700d21bf42fe862703b6074c26d833507ca0f9c0b8816907aa207c554825114f5009606f807d00b2010c03580250f96012c02f865d0fc5017e28980290a92157459086d70fc6220c0548638809701ac412808500d6209401485490a0e15740258849159e1c1430980a90c721f8a025c5070a5a101406781cd05320682012c0590086037c03e806b0eba02e440587310a9204f40338513078a01dc1ed83c308e211e402580c5017e0c9402f855b0702119427086bb004a04fa02fc5490b0a1b6415b8a5880971cc440583c308f211c421b851300be101403f85610ab60df41c686690642012c1d7838b033203b41af404b886e012c0cd8a2d030501fe21b83c50a260a9401485490d3e161425486d70dc21bf432685fd0baa08444bb812b02620bcc0e9810080ef10dc1e28513054a))) (q (ReplayFast.packedGroup 4 0x234c01a898f03a215842f581f3001608640918032801f1874007820b003e030c07f400f85f206f42da800f10ca00440ba804b03120bb409a810e801b000423680078c3a0be431c8205000e052c02d804e800f01b40bb40058002027401885b500490006001800507be000c00280010052001c0068043002a18740b0804b0026052c0a4800f008e015c07f81a902820bb2009c17500b200440478191021e01bc0998022801b132416e8507001a00dc4a78378801b1574283854909920b74018800900ee01142e7801b0dae1b8436c88830dfa17f435e8b35149229fc25582c1094e12a415b812a800f000c0028001000e010c00a80530c3a05d4112823100960034008c05900e6026440240078006001400085b500060b743d1861d027a00c42bb83030462012c03c80030062016418c8011022a2162000c003000a001c28585b9099200c400181d7000200f438c85490146157417388b3131d00061bd861d0b6a08340008865028a02640ba801880231d14018846d01320f0c013882e800f000c00285b5000d003e0a5814902ae015c02381a9015e043a003c00300620014000814501321874402822506060884063814b02ad001600480310e621f2c06680250b7a0b7c2a481d70a2a0a940518361078200142388479000e00b402889370552) (q (ReplayFast.packedGroup 2 0x16e400082bb000e152401d836e800f003c0004003800a00c40008003001200340058731019a0f0c2a485150172054c0eb85cf000e187402f86f505f202fc06288d313d606f40e883910de5002e00680050062000415d800300520b840eb800f0a9214541b6805f0b9e0abc35a80bf018a1bd431886d90e02) (ReplayFast.packedGroup 1 0x3e8001103a00242da880a8003000415d80050006001c28585b900121cc4066854901c5001e00280030a16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287715 : (runProg 6 (evenMask 217) (s2287715,get4 s2287715 0) p2287715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h26 h30 h50 h60 h62 h63 h64 h92 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287715 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4075 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,(R u122 Z2159 122),Z3352⟩,⟨(R u71 Z322 71),Z1209,Z2362,Z3666⟩,⟨Z525,Z1585,(R Z2645 u123 123),Z3882⟩,⟨(R u71 Z733 71),(R u101 Z1890 101),Z2869,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1000,(R (R Z2222 u105 105) u123 123),Z3437⟩,⟨(R u71 Z365 71),Z1231,(R Z2432 u127 127),Z3721⟩,⟨Z560,(R u37 (R u1 Z1672 1) 37),Z2681,(R Z3909 u32 32)⟩,⟨Z785,(R u101 Z1934 101),Z2909,Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4124,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1121,Z2255,Z3551⟩,⟨Z444,Z1358,Z2484,Z3780⟩,⟨(R Z597 u92 92),(R Z1762 u114 114),Z2753,Z3931⟩,⟨Z811,Z2022,(R u57 Z3014 57),(R Z4034 u29 29)⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,(R u71 Z1165 71),Z2276,Z3613⟩,⟨(R Z490 u90 90),(R u26 Z1408 26),(R (R u50 Z2563 50) u58 58),Z3832⟩,⟨Z691,Z1842,(R u63 Z2815 63),Z3953⟩,⟨(R (R Z914 u90 90) u114 114),Z2061,Z3310,(R Z4055 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z966,Z2193,Z3385⟩,⟨(R u71 Z331 71),Z1215,Z2373,Z3696⟩,⟨Z532,(R Z1604 u127 127),(R u50 Z2650 50),Z3886⟩,⟨(R u71 Z742 71),(R u101 Z1896 101),(R Z2884 u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4107,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1020 u92 92),Z2227,Z3469⟩,⟨(R u71 Z369 71),(R u57 (R u26 Z1245 26) 57),Z2439,Z3752⟩,⟨Z568,(R u101 (R u65 Z1698 65) 101),Z2691,Z3916⟩,⟨Z794,(R u101 Z1940 101),(R u57 Z2921 57),(R (R Z4002 u22 22) u32 32)⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,(R Z1127 u94 94),Z2259,Z3568⟩,⟨(R u26 Z456 26),Z1365,(R u57 (R u50 Z2490 50) 57),Z3786⟩,⟨Z628,Z1787,(R u62 (R u50 Z2764 50) 62),(R Z3939 u14 14)⟩,⟨(R u65 Z849 65),Z2031,(R u122 Z3092 122),Z4040⟩⟩,⟨⟨Z189,(R u71 Z1172 71),(R u101 Z2317 101),Z3644⟩,⟨Z496,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2606,Z3861⟩,⟨(R Z703 u94 94),Z1853,Z2829,(R Z3960 u14 14)⟩,⟨Z922,(R u57 Z2076 57),Z3318,(R Z4060 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,Z973,Z2201,Z3401⟩,⟨(R u7 Z339 7),Z1221,(R u63 Z2385 63),Z3708⟩,⟨Z541,Z1652,Z2657,Z3899⟩,⟨(R u71 Z749 71),Z1905,Z2891,Z3986⟩⟩,⟨⟨⟨Z87,Z4114,Z87,Z87⟩,Z1051,Z2234,Z3509⟩,⟨(R u1 Z389 1),(R u30 (R u26 Z1293 26) 30),(R Z2456 u64 64),Z3759⟩,⟨Z572,(R u50 Z1726 50),(R Z2696 u114 114),Z3921⟩,⟨Z798,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z164,(R Z4137 u60 60),Z164,Z164⟩,(R u7 Z1137 7),Z2263,Z3574⟩,⟨Z470,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u50 Z2547 50),Z3801⟩,⟨Z644,Z1813,Z2783,(R Z3944 u29 29)⟩,⟨(R u50 Z868 50),Z2051,(R u63 Z3231 63),Z4045⟩⟩,⟨⟨Z290,Z1182,(R u62 Z2332 62),Z3652⟩,⟨Z503,Z1553,Z2619,Z3874⟩,⟨(R u7 Z713 7),Z1865,(R Z2856 u127 127),(R (R Z3965 u14 14) u32 32)⟩,⟨Z940,Z2124,Z3324,(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4095,(R u1 Z38 1),(R u1 Z38 1)⟩,Z994,(R (R Z2217 u105 105) u123 123),Z3432⟩,⟨(R u7 Z343 7),Z1225,Z2404,Z3715⟩,⟨Z548,(R Z1656 u94 94),Z2666,Z3905⟩,⟨Z765,(R u37 Z1910 37),Z2905,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4118,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1103,Z2251,Z3545⟩,⟨(R u65 Z424 65),(R (R u26 Z1312 26) u58 58),Z2469,Z3764⟩,⟨(R Z593 u92 92),Z1734,(R Z2722 u61 61),Z3925⟩,⟨Z803,(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3010 57) 63),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z181,(R Z4144 u60 60),Z181,Z181⟩,(R u7 Z1148 7),Z2267,Z3579⟩,⟨Z481,(R (R Z1393 u89 89) u123 123),(R u50 Z2554 50),Z3827⟩,⟨Z680,Z1819,Z2806,Z3949⟩,⟨(R u50 Z880 50),Z2056,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4051 u29 29)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1204 u22 22) u32 32),(R u62 Z2343 62),Z3658⟩,⟨Z514,Z1580,(R (R Z2641 u113 113) u123 123),Z3878⟩,⟨(R u7 Z722 7),Z1869,Z2862,(R Z3970 u14 14)⟩,⟨Z947,(R Z2140 u58 58),Z3335,(R Z4070 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4076 u32 32) u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R Z2165 u105 105),Z3359⟩,⟨(R u71 Z327 71),Z1210,Z2366,Z3670⟩,⟨Z526,Z1590,(R (R Z2646 u113 113) u123 123),Z3883⟩,⟨(R u71 Z736 71),(R u101 Z1891 101),Z2875,(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1006,Z2223,Z3439⟩,⟨(R u71 Z366 71),Z1233,(R Z2434 u127 127),Z3722⟩,⟨Z561,(R u37 (R u1 Z1677 1) 37),Z2682,(R Z3910 u32 32)⟩,⟨Z787,(R u101 Z1936 101),Z2910,(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4125,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1123 u94 94),Z2256,Z3563⟩,⟨(R u26 Z450 26),Z1359,Z2485,Z3782⟩,⟨(R Z598 u92 92),(R Z1763 u114 114),(R u50 Z2754 50),Z3932⟩,⟨(R u1 Z814 1),Z2025,(R u57 Z3015 57),(R Z4035 u32 32)⟩⟩,⟨⟨⟨Z186,(R Z4159 u60 60),Z186,Z186⟩,(R u71 Z1167 71),(R u37 Z2278 37),Z3620⟩,⟨(R Z491 u90 90),(R (R Z1419 u32 32) u60 60),(R (R u50 Z2565 50) u58 58),Z3833⟩,⟨(R Z699 u94 94),Z1843,(R u63 Z2817 63),Z3955⟩,⟨(R (R Z915 u90 90) u114 114),(R u57 Z2067 57),(R (R Z3311 u126 126) u127 127),(R Z4056 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z2194,Z3386⟩,⟨(R u71 Z332 71),Z1217,(R Z2376 u126 126),Z3701⟩,⟨Z535,(R Z1605 u127 127),(R u50 Z2651 50),Z3895⟩,⟨(R u71 Z745 71),(R u101 Z1898 101),(R Z2885 u64 64),(R Z3983 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4109,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1021 u92 92),Z2228,Z3500⟩,⟨(R u71 Z370 71),(R u57 Z1250 57),Z2440,Z3754⟩,⟨Z569,Z1712,Z2692,Z3918⟩,⟨Z795,Z1957,(R u57 Z2922 57),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z159,Z4133,Z159,Z159⟩,(R Z1128 u94 94),Z2260,Z3569⟩,⟨(R u26 Z460 26),Z1367,(R u57 (R u50 Z2493 50) 57),Z3787⟩,⟨Z631,Z1788,(R u50 Z2765 50),Z3940⟩,⟨(R (R Z859 u89 89) u113 113),Z2033,Z3095,Z4041⟩⟩,⟨⟨Z284,(R u71 Z1174 71),(R (R Z2325 u105 105) u125 125),Z3645⟩,⟨Z497,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2615,Z3866⟩,⟨(R Z704 u94 94),Z1854,Z2833,(R (R Z3961 u14 14) u22 22)⟩,⟨Z926,Z2086,Z3319,(R Z4061 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4090,(R u65 Z33 65),(R u65 Z33 65)⟩,Z991,Z2203,Z3408⟩,⟨(R u7 Z340 7),Z1222,(R u63 Z2388 63),Z3710⟩,⟨Z545,(R (R Z1653 u92 92) u94 94),(R u50 Z2659 50),Z3900⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),Z2893,Z3987⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,Z1054,Z2236,Z3512⟩,⟨Z410,(R u30 (R u26 Z1299 26) 30),(R Z2458 u64 64),Z3760⟩,⟨Z577,(R u50 Z1728 50),(R Z2699 u114 114),Z3922⟩,⟨Z799,(R u37 (R u7 Z1973 7) 37),(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,(R u7 Z1139 7),Z2264,Z3575⟩,⟨Z473,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u50 Z2548 50),Z3823⟩,⟨(R Z647 u69 69),Z1814,Z2795,(R Z3945 u32 32)⟩,⟨(R u50 (R u26 Z873 26) 50),Z2053,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4046⟩⟩,⟨⟨Z293,Z1189,(R u62 Z2335 62),Z3653⟩,⟨Z505,(R u63 Z1571 63),Z2620,Z3875⟩,⟨(R u7 Z714 7),Z1866,(R Z2857 u127 127),(R Z3967 u14 14)⟩,⟨Z943,Z2126,Z3327,(R Z4067 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R Z2218 u105 105),Z3433⟩,⟨(R u7 Z344 7),Z1226,Z2409,Z3716⟩,⟨Z549,(R Z1657 u92 92),Z2678,Z3906⟩,⟨Z776,(R u37 Z1913 37),Z2906,Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4119,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,Z2252,Z3546⟩,⟨(R (R Z436 u89 89) u105 105),Z1341,Z2479,Z3775⟩,⟨Z594,Z1749,(R u101 Z2729 101),Z3926⟩,⟨Z804,(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3011 57) 63),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z182,Z4148,Z182,Z182⟩,(R u7 Z1149 7),Z2268,Z3585⟩,⟨Z484,(R u26 Z1396 26),(R u50 Z2557 50),Z3828⟩,⟨Z682,Z1822,(R u63 Z2808 63),Z3950⟩,⟨(R u50 (R u26 Z884 26) 50),Z2057,Z3307,(R Z4052 u29 29)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1206 u22 22) u32 32),(R u62 Z2346 62),Z3661⟩,⟨Z520,Z1581,(R (R Z2642 u113 113) u123 123),Z3879⟩,⟨(R u7 Z723 7),Z1870,Z2863,(R Z3971 u14 14)⟩,⟨Z948,(R Z2141 u58 58),Z3337,(R Z4071 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,Z2170,Z3382⟩,⟨(R u71 Z328 71),Z1212,Z2368,Z3689⟩,⟨Z529,Z1591,Z2647,Z3884⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),(R Z2880 u64 64),(R (R Z3977 u14 14) u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4105,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1017 u92 92),Z2224,Z3446⟩,⟨(R u71 Z367 71),(R u57 (R u26 Z1239 26) 57),Z2435,Z3724⟩,⟨Z563,(R u37 (R u1 Z1678 1) 37),Z2683,Z3913⟩,⟨Z788,(R u101 Z1937 101),Z2911,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4126 u60 60),Z141,Z141⟩,(R Z1124 u94 94),Z2257,Z3564⟩,⟨(R u26 Z454 26),Z1363,Z2486,Z3783⟩,⟨Z599,Z1765,(R u62 Z2755 62),(R Z3933 u60 60)⟩,⟨(R u1 Z827 1),Z2028,(R u122 Z3089 122),Z4037⟩⟩,⟨⟨⟨Z187,(R Z4162 u60 60),Z187,Z187⟩,(R u71 Z1169 71),(R u101 Z2304 101),Z3632⟩,⟨(R Z492 u90 90),Z1487,(R (R u50 Z2567 50) u58 58),Z3835⟩,⟨(R Z701 u94 94),Z1844,Z2819,Z3956⟩,⟨Z917,(R u57 Z2070 57),(R (R Z3314 u126 126) u127 127),(R Z4057 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z2195,Z3388⟩,⟨(R u71 (R Z333 u69 69) 71),Z1219,Z2382,Z3703⟩,⟨Z538,Z1641,Z2653,Z3896⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),Z2887,(R Z3984 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4110,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1022 u92 92),Z2230,Z3505⟩,⟨Z386,(R u57 Z1251 57),Z2446,Z3756⟩,⟨Z570,Z1723,Z2693,Z3919⟩,⟨Z796,Z1958,(R u57 Z2926 57),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z160,Z4135,Z160,Z160⟩,Z1129,Z2261,Z3570⟩,⟨(R Z462 u14 14),Z1384,(R u57 (R u50 Z2497 50) 57),Z3789⟩,⟨Z635,Z1791,(R u62 Z2767 62),(R Z3941 u22 22)⟩,⟨Z864,Z2034,(R (R Z3103 u92 92) u123 123),Z4042⟩⟩,⟨⟨Z285,(R u71 Z1175 71),Z2329,Z3647⟩,⟨Z499,(R (R Z1497 u94 94) u125 125),Z2616,Z3868⟩,⟨Z705,Z1862,Z2839,(R Z3963 u14 14)⟩,⟨Z932,Z2117,Z3321,(R (R Z4062 u29 29) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4093,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,Z2205,Z3412⟩,⟨(R u7 Z341 7),Z1223,Z2389,Z3712⟩,⟨Z546,(R (R Z1654 u92 92) u94 94),(R u50 Z2660 50),(R Z3901 u22 22)⟩,⟨Z754,(R u37 Z1907 37),Z2894,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,Z2238,Z3515⟩,⟨(R u65 Z415 65),(R u30 (R u26 Z1300 26) 30),(R Z2460 u64 64),Z3762⟩,⟨Z579,(R u50 Z1729 50),Z2700,Z3923⟩,⟨Z800,(R u37 (R u7 Z1974 7) 37),(R u122 (R u121 Z2975 121) 122),(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,(R u7 Z1143 7),Z2265,Z3577⟩,⟨Z477,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2551 50),Z3824⟩,⟨(R Z651 u69 69),Z1817,(R (R Z2800 u114 114) u126 126),Z3947⟩,⟨(R u26 Z878 26),Z2054,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨(R u7 Z304 7),Z1201,Z2340,Z3654⟩,⟨Z509,(R u63 Z1572 63),Z2626,Z3876⟩,⟨(R u7 Z716 7),Z1867,(R Z2858 u127 127),(R Z3968 u14 14)⟩,⟨Z944,Z2132,Z3328,(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4097 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z996,(R (R Z2219 u105 105) u123 123),Z3434⟩,⟨(R u71 Z361 71),Z1227,Z2412,Z3718⟩,⟨Z552,(R (R Z1658 u92 92) u94 94),Z2679,(R Z3907 u29 29)⟩,⟨(R (R Z779 u14 14) u32 32),(R u101 Z1932 101),Z2907,Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4122,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1109,Z2253,Z3547⟩,⟨Z440,Z1346,Z2482,Z3776⟩,⟨(R Z595 u92 92),Z1753,(R u101 Z2736 101),Z3929⟩,⟨Z808,(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3012 57) 63),(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z183,Z4149,Z183,Z183⟩,(R u71 Z1161 71),Z2269,Z3606⟩,⟨(R Z487 u90 90),(R u26 Z1397 26),(R u50 Z2560 50),Z3829⟩,⟨Z683,Z1831,(R u63 Z2811 63),Z3951⟩,⟨Z891,Z2058,Z3308,(R Z4053 u29 29)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1207 u32 32),(R Z2351 u14 14),Z3663⟩,⟨Z522,Z1582,(R Z2643 u113 113),Z3880⟩,⟨(R u7 Z725 7),(R u37 (R Z1888 u5 5) 37),Z2865,(R Z3972 u14 14)⟩,⟨Z950,(R Z2142 u58 58),Z3339,(R Z4072 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,Z2191,Z3384⟩,⟨(R u71 Z330 71),Z1213,Z2370,Z3691⟩,⟨Z531,(R Z1603 u127 127),(R u50 Z2648 50),Z3885⟩,⟨(R u71 Z740 71),(R u101 Z1895 101),(R Z2881 u64 64),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4106,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1018 u92 92),Z2225,Z3467⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1244 26) 57),Z2436,Z3746⟩,⟨Z567,(R u101 (R u65 Z1692 65) 101),Z2690,Z3915⟩,⟨Z790,(R u101 Z1939 101),(R u57 Z2920 57),(R (R Z4001 u22 22) u29 29)⟩⟩,⟨⟨⟨Z155,(R Z4127 u60 60),Z155,Z155⟩,(R Z1126 u94 94),Z2258,Z3566⟩,⟨Z455,Z1364,Z2487,Z3784⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1773,(R u62 (R u50 Z2758 50) 62),(R Z3934 u60 60)⟩,⟨(R u65 Z840 65),Z2029,(R u122 Z3090 122),Z4038⟩⟩,⟨⟨Z188,(R u71 Z1171 71),(R u101 Z2311 101),Z3633⟩,⟨Z493,(R (R Z1494 u89 89) u94 94),Z2594,Z3854⟩,⟨(R Z702 u94 94),Z1851,(R u63 Z2824 63),(R Z3957 u60 60)⟩,⟨Z919,(R u57 Z2074 57),Z3317,(R Z4058 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,Z2196,Z3390⟩,⟨Z334,Z1220,Z2383,Z3707⟩,⟨Z540,Z1642,Z2654,(R Z3898 u14 14)⟩,⟨(R u71 Z748 71),(R u101 (R Z1904 u69 69) 101),Z2888,Z3985⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4111 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2232,Z3508⟩,⟨Z387,(R u30 (R u26 Z1289 26) 30),Z2450,Z3758⟩,⟨Z571,(R u50 Z1724 50),(R Z2694 u114 114),Z3920⟩,⟨Z797,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z161,Z4136,Z161,Z161⟩,(R u7 Z1135 7),Z2262,Z3572⟩,⟨Z467,(R (R Z1388 u89 89) u92 92),(R u57 Z2499 57),Z3791⟩,⟨Z637,Z1799,(R u62 (R u50 Z2770 50) 62),Z3943⟩,⟨(R u26 Z866 26),Z2049,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4043⟩⟩,⟨⟨Z287,Z1177,Z2330,Z3651⟩,⟨Z500,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2618,Z3873⟩,⟨(R u7 Z710 7),Z1863,(R Z2853 u127 127),(R (R Z3964 u14 14) u29 29)⟩,⟨Z935,Z2122,Z3322,(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4094,Z35,Z35⟩,Z993,Z2214,Z3424⟩,⟨(R u7 Z342 7),Z1224,(R u63 Z2392 63),Z3713⟩,⟨Z547,(R (R Z1655 u92 92) u94 94),(R u50 Z2663 50),(R Z3902 u22 22)⟩,⟨Z758,(R u37 Z1908 37),Z2904,Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4117,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),Z2241,Z3519⟩,⟨(R u65 Z418 65),(R u30 (R u26 Z1305 26) 30),(R Z2461 u64 64),Z3763⟩,⟨Z581,(R u50 Z1732 50),(R u37 Z2703 37),Z3924⟩,⟨Z801,(R u101 (R u71 Z1988 71) 101),(R (R u122 (R (R Z2998 u90 90) u114 114) 122) u126 126),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z180,Z4143,Z180,Z180⟩,(R u7 Z1146 7),Z2266,Z3578⟩,⟨Z479,(R (R Z1392 u92 92) u123 123),(R u50 Z2553 50),Z3826⟩,⟨Z679,Z1818,(R (R Z2804 u114 114) u126 126),Z3948⟩,⟨(R u50 (R u26 Z879 26) 50),Z2055,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4050 u29 29) u32 32)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1203 u22 22) u32 32),(R u62 Z2341 62),Z3656⟩,⟨Z512,(R (R Z1574 u29 29) u32 32),Z2630,Z3877⟩,⟨(R u7 Z720 7),Z1868,Z2859,(R Z3969 u14 14)⟩,⟨Z945,(R Z2138 u58 58),Z3333,(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4098 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z999,(R (R Z2220 u105 105) u123 123),Z3436⟩,⟨(R u71 Z362 71),Z1228,Z2415,Z3719⟩,⟨Z558,(R u37 (R u1 Z1666 1) 37),Z2680,(R Z3908 u29 29)⟩,⟨(R (R Z782 u14 14) u32 32),(R u101 Z1933 101),Z2908,Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4123,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1115,Z2254,Z3550⟩,⟨(R u26 Z443 26),Z1347,Z2483,Z3778⟩,⟨(R Z596 u92 92),(R Z1761 u114 114),(R (R Z2748 u113 113) u125 125),Z3930⟩,⟨Z809,Z2011,(R u57 Z3013 57),(R (R Z4014 u22 22) u60 60)⟩⟩,⟨⟨⟨Z184,(R Z4150 u60 60),Z184,Z184⟩,(R u71 Z1163 71),Z2271,Z3610⟩,⟨(R Z489 u90 90),Z1402,(R (R u50 Z2562 50) u58 58),Z3830⟩,⟨Z687,Z1839,Z2813,Z3952⟩,⟨Z902,Z2059,Z3309,(R Z4054 u29 29)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1208 u22 22) u32 32),Z2359,Z3665⟩,⟨Z523,Z1584,(R (R Z2644 u113 113) u123 123),Z3881⟩,⟨Z728,(R u101 Z1889 101),Z2866,(R Z3973 u14 14)⟩,⟨Z952,(R Z2143 u58 58),Z3351,(R Z4074 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287715 ok2287715)
