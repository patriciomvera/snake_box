import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11275567144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 128107668906181) (lf 15638012073)) (node (node (lf 253969) (lf 102266795671606) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 14698586323) (lf 1007667)) (node (node (lf 6641530511650192507012) (lf 15033172047) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 123709622395033) (lf 1139548161054703836)) (node (lf 4228112407) (lf 96114251527134608856825886) (lf 1013430876934635680) (lf 3195211))) (node (node (node (lf 4630814725) (lf 16912711804) (lf 4630814725) (lf 4630814725)) (lf 56628540137507) (lf 1925327) (lf 59930565189677)) (node (node (lf 2214731785) (lf 12482895930) (lf 2214731785) (lf 2214731785)) (lf 3154468903) (lf 134704738771141) (lf 2056371)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 531454995955236886) (lf 68725718605909) (lf 8523849793)) (node (lf 53328528744465) (lf 680003) (lf 59930430971973) (lf 3219847))) (node (node (node (lf 1237127) (lf 138549740404776) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 15906611405) (lf 15906480301)) (node (node (lf 7674638256168252833928) (lf 15033172032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 8191327264458147414166) (lf 974903)) (node (lf 396334361072533512) (lf 101716973658265) (lf 139103053717709) (lf 3326211)) (node (lf 11208532131) (lf 97926681115943859833552900) (lf 61029808365639) (lf 13422878792))) (node (node (node (lf 92919001391241) (lf 139649520484396) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 14027432137) (lf 16040960209)) (node (node (lf 86321931657363) (lf 15302418532) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 5973385289) (lf 8255266875)) (node (lf 102815008792731) (lf 12550774941) (lf 8265145767599913156766) (lf 3244321)) (node (lf 55528357437477) (lf 56630687899719) (lf 7047274569) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 12483526714) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 8560262138234951729288) (lf 8255283307)) (node (node (lf 647215) (lf 12214460470) (lf 647215) (lf 647215)) (lf 59926403964965) (lf 14698569875) (lf 549504032302579762)) (node (node (lf 47830433718291) (lf 16913129596) (lf 47830433718291) (lf 47830433718291)) (lf 29140413874196) (lf 1008925627771322520) (lf 140204578824415)) (node (lf 10805829783) (lf 140200551866551) (lf 6778806307) (lf 3178833))) (node (node (node (lf 10000375941) (lf 100066832859176) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (lf 7449600047) (lf 9003002018649834406036) (lf 9224480056518695862450)) (node (node (lf 118209782145171) (lf 138553498501216) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841255) (lf 123709890978005) (lf 1024065)) (node (lf 88521357631641) (lf 1728707) (lf 468429893160960036) (lf 1278087))) (node (node (node (lf 22541666164741) (lf 102266124582956) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277372936) (lf 647239) (lf 13503584176538449985582)) (node (node (lf 10134659219) (lf 17046683712) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 9076798001593970114710) (lf 7986667575)) (node (lf 119307280507029) (lf 1531963) (lf 1826911) (lf 3178765)) (node (lf 12013887651) (lf 117111478853765) (lf 4353927054535982366758) (lf 14228185172))) (node (node (node (lf 6198790635083801870468) (lf 12080144436) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123400) (lf 15101206729) (lf 15906709713)) (node (node (lf 117108525670547) (lf 13422420040) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 53332287234073) (lf 16980599003)) (node (lf 837756402579759250) (lf 16980025517) (lf 123710025212121) (lf 3309863)) (node (lf 29140078338053) (lf 8486430125394151096454) (lf 7047258153) (lf 10201071640)))) (node (node (node (node (lf 1597587) (lf 13423050824) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 745551) (lf 16040960235)) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 486415151055273996) (lf 46734814781461) (lf 2007251)) (node (node (lf 47832446984211) (lf 123159530176596) (lf 47832446984211) (lf 47832446984211)) (lf 12148056213) (lf 14967070931) (lf 140203773386943)) (node (lf 12819095707) (lf 140200551833759) (lf 15772459235) (lf 3244383))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 7315628109) (lf 15906726061)) (node (node (lf 11879456909) (lf 139650460008506) (lf 11879456909) (lf 11879456909)) (lf 16040468655) (lf 1761367) (lf 16443547861)) (node (node (lf 7896026205551422750854) (lf 139653278580836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653869361651925158) (lf 121510733455517) (lf 3187075)) (node (lf 123705863938201) (lf 55530505183301) (lf 128108474179749) (lf 12080701492))) (node (node (node (lf 40134926016521) (lf 109962706092076) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222823) (lf 1695943) (lf 17114718439)) (node (node (lf 29138736029715) (lf 1597519) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 48934106603545) (lf 16577781975)) (node (lf 7969714099905612644488) (lf 549473243359428634) (lf 123710025195735) (lf 3260687)) (node (lf 24741763391523) (lf 125907840311429) (lf 8781695141208057757862) (lf 15033491552))) (node (node (node (lf 86321394720901) (lf 13893009460) (lf 86321394720901) (lf 86321394720901)) (lf 58827831877675) (lf 8265082710607389065360) (lf 130857723101360)) (node (node (lf 117108525703317) (lf 123158724870216) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 119311441764553) (lf 17114816699)) (node (lf 10537361557) (lf 138550948823212) (lf 123710025179297) (lf 3211583)) (node (lf 88253503491431971867082756) (lf 3837319128084159971396) (lf 128108608659657) (lf 10201194520)))) (node (node (node (node (lf 1409359877) (lf 14362574934) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 1679555) (lf 15772442795)) (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 396363501956268052) (lf 2023635)) (node (node (lf 84023517546408279781031942) (lf 139652204838996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638307581975) (lf 16846119067) (lf 1148555359906676926)) (node (lf 14966841503) (lf 4362477601) (lf 15772442787) (lf 3309935))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 14027432077) (lf 15906676941)) (node (node (lf 14026940553) (lf 647232) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 4353854988144777674774) (lf 2023543)) (node (lf 18143619768329) (lf 9076653868811560468630) (lf 123709890928797) (lf 3252619)) (node (lf 1008894837821505688) (lf 55531042086981) (lf 9003056068993060733092) (lf 524295))) (node (node (node (lf 92918464454789) (lf 123156845821996) (lf 92918464454789) (lf 92918464454789)) (lf 97318121808009) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 46730922074117) (lf 14362894422) (lf 46730922074117) (lf 46730922074117)) (lf 11879686313) (lf 48934106505241) (lf 974937)) (node (lf 7969822190145161560200) (lf 12819325083) (lf 123710025162911) (lf 3211543)) (node (lf 55528357404707) (lf 8412634141899923931268) (lf 1908841) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 125356405981236) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 5704933395) (lf 974931)) (node (node (lf 99516339626117) (lf 139651399532616) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 119311441666201) (lf 68727664902236)) (node (lf 14832345237) (lf 35738356211743) (lf 8302034753247350751392) (lf 3211591)) (node (lf 99517145063587) (lf 114912455614661) (lf 128108608430249) (lf 125354526933016))))) (node (node (node (node (node (lf 1106053) (lf 11544002604) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 8560262142083443769540) (lf 1049465172316979368)) (node (node (lf 647185) (lf 12214337590) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 14295916691) (lf 811091)) (node (node (lf 7822230218758660702340) (lf 15301640271) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557179428) (lf 1008925627905638600) (lf 2089087)) (node (lf 6375596055) (lf 96114251522628260181950494) (lf 1859683) (lf 3244363))) (node (node (node (lf 10000343173) (lf 17046929534) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 1794243) (lf 68726792429645)) (node (node (lf 3288473609) (lf 13893058618) (lf 3288473609) (lf 3288473609)) (lf 4228243499) (lf 134705007206597) (lf 1859795)) (node (node (lf 118208171548823) (lf 139652339056726) (lf 118208171548823) (lf 118208171548823)) (lf 531458844581478422) (lf 53332555767885) (lf 1040481)) (node (lf 53330676293657) (lf 811075) (lf 59930162274341) (lf 10200743943))) (node (node (node (lf 1368199) (lf 139649252048936) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 14832738445) (lf 139104127590605)) (node (node (lf 1204243) (lf 15301640256) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 9076798002144061571222) (lf 8523800631)) (node (lf 88520954929301) (lf 101717040857256) (lf 121510330736797) (lf 3350935)) (node (lf 11476967587) (lf 117111747322053) (lf 4353927054535982596166) (lf 647175))) (node (node (node (lf 110511187435657) (lf 100067638165556) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123428) (lf 15101206733) (lf 16040960177)) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 48933972287513) (lf 8255135803)) (node (lf 120407060603027) (lf 16980074669) (lf 9371954918371161129118) (lf 3178789)) (node (lf 29139809902597) (lf 98530627489893313900199942) (lf 7047274537) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 1278016) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 8560262142083443769480) (lf 7315742763)) (node (node (lf 9961593105864873607174) (lf 13893025846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416805) (lf 8043744303020015894674) (lf 2023669)) (node (node (lf 30238650343447) (lf 17046683727) (lf 30238650343447) (lf 30238650343447)) (lf 3557064724) (lf 1794139) (lf 140204578824383)) (node (lf 12819112095) (lf 140200551866543) (lf 7181492323) (lf 3244369))) (node (node (node (lf 11074117765) (lf 102265856147496) (lf 11074117765) (lf 11074117765)) (lf 96218610196643) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 5436219409) (lf 125356808634426) (lf 5436219409) (lf 5436219409)) (lf 11879702699) (lf 9002984002601856041108) (lf 16980549861)) (node (node (lf 118209782210711) (lf 139653010145376) (lf 118209782210711) (lf 118209782210711)) (lf 100617327796375) (lf 139103322218715) (lf 8389402689)) (node (lf 123705863954589) (lf 1859779) (lf 486444291670442020) (lf 11275395112))) (node (node (node (lf 40134925950981) (lf 11543248940) (lf 40134925950981) (lf 40134925950981)) (lf 468400752277356552) (lf 778319) (lf 16040943847)) (node (node (lf 10403111059) (lf 13422362691) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 1777753) (lf 17114783975)) (node (lf 119307280507017) (lf 279255615845777434) (lf 53332690034775) (lf 3162383)) (node (lf 15235113123) (lf 125907571875973) (lf 4353927053985891008550) (lf 14362001415))) (node (node (node (lf 7379454313395251101828) (lf 13087703092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 123709085524113) (lf 15906513073)) (node (node (lf 117110136283283) (lf 13893173320) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 6510288921) (lf 16980598971)) (node (lf 981886983952629915) (lf 16980025501) (lf 123710025212113) (lf 3309867)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 57731139051561) (lf 10201096216)))) (node (node (node (node (lf 1597603) (lf 1278031) (lf 1597603) (lf 1597603)) (lf 6641602578041397330052) (lf 876623) (lf 15906726115)) (node (node (lf 1302663) (lf 125356540198966) (lf 1302663) (lf 1302663)) (lf 11879686315) (lf 51132995510293) (lf 2007219)) (node (node (lf 47832447049751) (lf 125358553464916) (lf 47832447049751) (lf 47832447049751)) (lf 9002839869819446395028) (lf 16846151899) (lf 1148555360443678942)) (node (lf 14966579355) (lf 860289795624386718) (lf 15369789603) (lf 3318163))) (node (node (node (lf 13221798021) (lf 11274936360) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 14027432133) (lf 139104127639781)) (node (node (lf 14026940557) (lf 548928) (lf 14026940557) (lf 14026940557)) (lf 11745452199) (lf 4353854988144777773126) (lf 16443547829)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 9076653869361651925142) (lf 139103053766813) (lf 3195139)) (node (lf 123705863938193) (lf 55531042054213) (lf 9003074085041039229124) (lf 12214255623))) (node (node (node (lf 40134926082057) (lf 13892943916) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289447) (lf 1827023) (lf 16040911023)) (node (node (lf 46730922074131) (lf 14227767363) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 53332287348809) (lf 16577781943)) (node (lf 7969822190145161576596) (lf 549471593488007194) (lf 140202833862875) (lf 3293455)) (node (lf 29139809902627) (lf 125908377182341) (lf 9076843046387410583718) (lf 15301640199))) (node (node (node (lf 95117487743109) (lf 116560312827956) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 1728595) (lf 130857454665904)) (node (node (lf 99516071190661) (lf 125357748158536) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 119311441764505) (lf 16846250171)) (node (lf 10805813397) (lf 138550948757660) (lf 123709890961617) (lf 3277119)) (node (lf 88255274378863047984037892) (lf 3837319124235667931144) (lf 128108608659625) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 15033663584) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 1695919) (lf 12482773050) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 414379549934518292) (lf 2023603)) (node (node (lf 87421443301523) (lf 123159664394326) (lf 87421443301523) (lf 87421443301523)) (lf 279253416822489110) (lf 9224371956933029675162) (lf 1148553160883421374)) (node (lf 1318945) (lf 35738289045536) (lf 8634112179769926238370) (lf 3342703))) (node (node (node (lf 319495) (lf 123156577386536) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 14832738501) (lf 15906676909)) (node (node (lf 11879587985) (lf 1695808) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 119311441748167) (lf 1040503)) (node (lf 396334361072549908) (lf 101717107974313) (lf 139103322218701) (lf 3260675)) (node (lf 1008894837687255184) (lf 55531042021381) (lf 9003074083391570215076) (lf 1105984))) (node (node (node (lf 92919001325701) (lf 125355869110316) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 46732801155093) (lf 15033172035) (lf 46732801155093) (lf 46732801155093)) (lf 11879686289) (lf 5973401625) (lf 2056315)) (node (lf 1269787) (lf 9224227823600260169882) (lf 140202833862815) (lf 3277079)) (node (lf 55528894275619) (lf 8412670170696942895236) (lf 7047274597) (lf 17046757502))) (node (node (node (lf 774704907479523460) (lf 126455917625396) (lf 774704907479523460) (lf 774704907479523460)) (lf 102816082649251) (lf 6107619411) (lf 974899)) (node (node (lf 117108525670533) (lf 14227767375) (lf 117108525670533) (lf 117108525670533)) (lf 12550856883) (lf 123709622493385) (lf 16980549869)) (node (lf 8117288054694580748428) (lf 69823350956087) (lf 1013431976714764448) (lf 3227975)) (node (lf 125905424130211) (lf 119310502125765) (lf 15638241481) (lf 126454038577176))))) (node (node (node (node (node (lf 1204357) (lf 12080873524) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 385055) (lf 13087719478) (lf 385055) (lf 385055)) (lf 1053944579064422562) (lf 14698602707) (lf 811059)) (node (node (lf 1237015) (lf 15302516836) (lf 1237015) (lf 1237015)) (lf 3557179412) (lf 977398781112287384) (lf 69826438225983)) (node (lf 6375858207) (lf 105015911309487) (lf 6913040483) (lf 3260747))) (node (node (node (lf 11074084997) (lf 94569274638376) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 1925315) (lf 68726792429613)) (node (node (lf 5435957257) (lf 116560715481146) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 9003002018649834406084) (lf 1859763)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 68725718556749) (lf 1040449)) (node (lf 10625756950164884619280) (lf 1614019) (lf 486445941139456068) (lf 10201653272))) (node (node (node (lf 1630343) (lf 98967589650476) (lf 1630343) (lf 1630343)) (lf 468400752277372964) (lf 8707854109071898083468) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 15435874368) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 9076770979996205891734) (lf 7986798679)) (node (lf 84122774184073) (lf 101717040857240) (lf 139103053717661) (lf 3178761)) (node (lf 11476983971) (lf 125907840344261) (lf 4353927054535982596134) (lf 1105999))) (node (node (node (lf 110512261177481) (lf 102266661453876) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 123709085556881) (lf 16040927441)) (node (node (lf 117108257235091) (lf 16913031292) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 5973385241) (lf 17114833147)) (node (lf 120409073885339) (lf 16980074653) (lf 9371950412022486253726) (lf 3309861)) (node (lf 55528894308389) (lf 127008023060679) (lf 57731273269289) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 1278019) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 8560262142083443753096) (lf 7449960547)) (node (node (lf 1187975) (lf 116560447045686) (lf 1187975) (lf 1187975)) (lf 216197523944275980) (lf 1744981) (lf 2056437)) (node (node (lf 47830836387863) (lf 17047347326) (lf 47830836387863) (lf 47830836387863)) (lf 12416622741) (lf 6376104027) (lf 140204578693311)) (node (lf 14966595743) (lf 140200551866527) (lf 6913024035) (lf 3277149))) (node (node (node (lf 13221601413) (lf 11274813480) (lf 13221601413) (lf 13221601413)) (lf 100616656707747) (lf 6241755205) (lf 15906726117)) (node (node (lf 9731940489) (lf 126456320278586) (lf 9731940489) (lf 9731940489)) (lf 11879702695) (lf 9003002017000365523092) (lf 16980549845)) (node (node (lf 6715326495144419672198) (lf 126459138850916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642742935) (lf 123709890977949) (lf 794689)) (node (lf 123705863954585) (lf 1613893) (lf 486445941139210276) (lf 11543085063))) (node (node (node (lf 22541666230281) (lf 11543273516) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824421) (lf 909391) (lf 17114718443)) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215841098488869093392) (lf 48934106603593) (lf 17114783959)) (node (lf 101715094446217) (lf 549473243359494186) (lf 53332690001951) (lf 3211535)) (node (lf 8338730055520019054755) (lf 125908377247941) (lf 9076870068535266394310) (lf 14362402902))) (node (node (node (lf 1155085) (lf 109963242962996) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 14027399313) (lf 130857723298000)) (node (node (lf 86321931657349) (lf 116561655005256) (lf 86321931657349) (lf 86321931657349)) (lf 3691405347) (lf 5973286937) (lf 17114816747)) (node (lf 981886983952621714) (lf 16979959965) (lf 123710025212065) (lf 3244337)) (node (lf 55528357404677) (lf 1646665) (lf 7047028777) (lf 13087473688)))) (node (node (node (node (lf 873787397950718084) (lf 1695900) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 16846266603)) (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 11879686309) (lf 414379549934633028) (lf 2056439)) (node (node (lf 84022336846697872777953286) (lf 126458065109076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 14967070875) (lf 1148555360443678910)) (node (lf 12819095703) (lf 1144019321196232862) (lf 15772475619) (lf 3178861))) (node (node (node (lf 7231862348606289805445) (lf 13892911144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 14832771277) (lf 130307900350637)) (node (node (lf 10805715081) (lf 1597504) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 4353854988144777773078) (lf 16443416757)) (node (node (lf 18143619768341) (lf 139653412798566) (lf 18143619768341) (lf 18143619768341)) (lf 9076626847213796245654) (lf 123709890928845) (lf 3219847)) (node (lf 123705863905425) (lf 46734143692805) (lf 9003074085041039229092) (lf 12214919222))) (node (node (node (lf 79790579942186610048679940) (lf 116559775957036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160359) (lf 1958095) (lf 17114718383)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 11879702697) (lf 6510288983) (lf 16577650871)) (node (lf 7969822186296669536392) (lf 12819325107) (lf 123710025195679) (lf 3326223)) (node (lf 55528088969251) (lf 8412670172896167502018) (lf 9076870068535266164902) (lf 15301927012))) (node (node (node (lf 112710479126669) (lf 117659824472116) (lf 112710479126669) (lf 112710479126669)) (lf 96218878664867) (lf 5839167571) (lf 129757943038128)) (node (node (lf 117108257235077) (lf 126457259802696) (lf 117108257235077) (lf 117108257235077)) (lf 12550840499) (lf 123709622509769) (lf 16846119099)) (node (lf 10537312397) (lf 1564735) (lf 123709622460577) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 3837319128084159971336) (lf 15638257865) (lf 117657945423896)))) (node (node (node (node (lf 2483200005) (lf 15302099044) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 1925325) (lf 1941613)) (node (node (lf 927837191354318982) (lf 13087752250) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 119311307530437) (lf 2056419)) (node (node (lf 100615582834835) (lf 125358687682646) (lf 100615582834835) (lf 100615582834835)) (lf 531458844581576742) (lf 1810525) (lf 9408965512754617893054)) (node (lf 35736342749209) (lf 565315) (lf 1876069) (lf 3252619))) (node (node (node (lf 581639) (lf 125355600674856) (lf 581639) (lf 581639)) (lf 8486285992611741450374) (lf 15906480325) (lf 16980484301)) (node (node (lf 14027071633) (lf 14227767360) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 122609976631495) (lf 974951)) (node (lf 396330512580509704) (lf 101717107974297) (lf 123709890863261) (lf 3285391)) (node (lf 1335331) (lf 97926090784102505085681668) (lf 9003074085041038983332) (lf 1597575))) (node (node (node (lf 110511187370117) (lf 126455380754476) (lf 110511187370117) (lf 110511187370117)) (lf 128104447385737) (lf 12396644407632502292496) (lf 9372022478413690945710)) (node (node (lf 46732801122309) (lf 15033983072) (lf 46732801122309) (lf 46732801122309)) (lf 11879653521) (lf 53332287332425) (lf 8389615707)) (node (lf 1270064574955216914) (lf 12550840477) (lf 140202699612375) (lf 3244315)) (node (lf 29140078370853) (lf 8412670172895966150788) (lf 57731273498697) (lf 10470227992))) (node (node (node (lf 918828891648401540) (lf 138550545711156) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361715875) (lf 5839151123) (lf 1007715)) (node (node (lf 117110136348821) (lf 14228774996) (lf 117110136348821) (lf 117110136348821)) (lf 12282388643) (lf 123709622493337) (lf 16980549853)) (node (lf 2214846487) (lf 34638576148527) (lf 1013431976714698912) (lf 3342663)) (node (lf 125905692565667) (lf 110514274869385) (lf 15638241449) (lf 138548666662936))))) (node (node (node (node (node (lf 1335429) (lf 12215091254) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 647199) (lf 109963377180726) (lf 647199) (lf 647199)) (lf 1417261) (lf 14430134419) (lf 679987)) (node (node (lf 30238247673875) (lf 16912449615) (lf 30238247673875) (lf 30238247673875)) (lf 29140413874196) (lf 1008925627905540248) (lf 4686022498755334094910)) (node (lf 10805829787) (lf 105015911309471) (lf 7181475939) (lf 3342667))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 1925339) (lf 59930162339885)) (node (node (lf 3288604689) (lf 117660227125306) (lf 3288604689) (lf 3288604689)) (lf 7449468967) (lf 8117540287063797563540) (lf 1728691)) (node (node (lf 100615985488019) (lf 126458870415456) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091735) (lf 12839492374438441861196) (lf 1024097)) (node (lf 10625756967207516225552) (lf 1630403) (lf 486445941139456036) (lf 1277959))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 1122313) (lf 1122313)) (lf 468396903785332744) (lf 663631) (lf 1957999)) (node (node (lf 1812111379) (lf 16912449600) (lf 1812111379) (lf 1812111379)) (lf 26941055115281) (lf 9076798002144061472918) (lf 7986798647)) (node (lf 101715094462613) (lf 101716906541208) (lf 139103053652125) (lf 3211529)) (node (lf 15235080355) (lf 125908377215173) (lf 4353900032388126785574) (lf 1695879))) (node (node (node (lf 110512261243017) (lf 12080119860) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 14027432081) (lf 16040927409)) (node (node (lf 99516339626131) (lf 17047249022) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 6510288969) (lf 16980599019)) (node (lf 120407194820755) (lf 12148121757) (lf 1843297) (lf 3211559)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 7047258185) (lf 102264782405656)))) (node (node (node (node (lf 1335443) (lf 1597596) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 647245) (lf 7181459499)) (node (node (lf 1302673) (lf 117659958689846) (lf 1302673) (lf 1302673)) (lf 486415151055323172) (lf 51132995624981) (lf 2007267)) (node (node (lf 47832447000599) (lf 117661971955796) (lf 47832447000599) (lf 47832447000599)) (lf 16443187381) (lf 14967087323) (lf 140204310388927)) (node (lf 10671579287) (lf 140200551833775) (lf 15504023779) (lf 3211615))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 7315497029) (lf 16980484331)) (node (node (lf 10805715085) (lf 138550948364346) (lf 10805715085) (lf 10805715085)) (lf 12819243183) (lf 9003002018649834291348) (lf 16980549813)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7010591510958326464662) (lf 139103053766869) (lf 3162371)) (node (lf 88521223381137) (lf 46734412161093) (lf 130307497681093) (lf 11543830572))) (node (node (node (lf 40133852274697) (lf 13087637548) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402149) (lf 1712335) (lf 16040943791)) (node (node (lf 1220629) (lf 647235) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 5973401685) (lf 17114783927)) (node (lf 6789122479188201341064) (lf 549473243359494170) (lf 105785658228184424664121374) (lf 3244303)) (node (lf 1351717) (lf 117111747289221) (lf 9076870068535266394278) (lf 15033171975))) (node (node (node (lf 1207006482650996740) (lf 12080242740) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 32438747504683) (lf 15101206673) (lf 130857723297968)) (node (node (lf 99516339658901) (lf 117661166649416) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 123709622509781) (lf 17114816731)) (node (lf 10805813403) (lf 102266662387868) (lf 123710025179345) (lf 3309873)) (node (lf 55528894275589) (lf 57729259986953) (lf 15638257893) (lf 109961363914776)))) (node (node (node (node (lf 1089541) (lf 14228357204) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1695949) (lf 16040943787)) (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 8707655931444491223180) (lf 414379549934632980) (lf 2023651)) (node (node (lf 84023517438318590189256710) (lf 138552693194836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 30239992635415) (lf 14698569883) (lf 1148555360443547838)) (node (lf 14966579351) (lf 35738356162593) (lf 15504007331) (lf 3285391))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 100617059360931) (lf 15906513101) (lf 16980484325)) (node (node (lf 11879456905) (lf 13422362688) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 4353827965996922093590) (lf 1135041811574325428)) (node (node (lf 13745439023113) (lf 139654889193596) (lf 13745439023113) (lf 13745439023113)) (lf 9076653869361651826838) (lf 139103322218709) (lf 3227907)) (node (lf 725166411895472272) (lf 55530236715013) (lf 8707908163813707907236) (lf 12483354682))) (node (node (node (lf 79791760605864921497911300) (lf 117659287601196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447402121) (lf 1712209) (lf 140203773485287)) (node (node (lf 29138736029701) (lf 14362001475) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 5973401673) (lf 974953)) (node (lf 7969822190145161576584) (lf 12819325099) (lf 140202833862871) (lf 3178773)) (node (lf 29140078338083) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 16912449543))) (node (node (node (lf 112711552868493) (lf 123157382692916) (lf 112711552868493) (lf 112711552868493)) (lf 129204361732267) (lf 6107603027) (lf 974947)) (node (node (lf 117110136316053) (lf 138551887888456) (lf 117110136316053) (lf 117110136316053)) (lf 12148170915) (lf 123709622509721) (lf 2072701)) (node (lf 121506572181645) (lf 35738356244535) (lf 1013431976714764496) (lf 3342661)) (node (lf 95119098552483) (lf 3837319128084159954952) (lf 15638257833) (lf 123155503644696)))) (node (node (node (node (lf 4630683653) (lf 15436316774) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 1794255) (lf 68726792478821)) (node (node (lf 1187857) (lf 109963645616186) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 121510330785989) (lf 2056403)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 531458844581576726) (lf 53332555817045) (lf 1040509)) (node (lf 35736342700049) (lf 581699) (lf 55531981545509) (lf 3187075))) (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 13758931085) (lf 16980484269)) (node (node (lf 14027202705) (lf 14362001472) (lf 14027202705) (lf 14027202705)) (lf 26941189365801) (lf 9076798002144061571270) (lf 974935)) (node (lf 396334361072549896) (lf 101717107875993) (lf 139103322218653) (lf 3293443)) (node (lf 2617548835) (lf 97926681079912863791333380) (lf 1892455) (lf 13422362631))) (node (node (node (lf 110512261111941) (lf 138550008840236) (lf 110512261111941) (lf 110512261111941)) (lf 128105521225897) (lf 123709085556937) (lf 16040960233)) (node (node (lf 10182981044251920580612) (lf 15301640259) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 797232803100295312) (lf 6510288981) (lf 8389615675)) (node (lf 87421711769747) (lf 16980074677) (lf 140202699579551) (lf 3178785)) (node (lf 24741763391493) (lf 1630279) (lf 57731273498665) (lf 92369177608216))) (node (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 837765199746654370) (lf 14430150867) (lf 1007699)) (node (node (lf 117110136283269) (lf 14362001487) (lf 117110136283269) (lf 117110136283269)) (lf 12282388627) (lf 119311307448473) (lf 16980484317)) (node (lf 4228128799) (lf 69823216705591) (lf 1013431976446263456) (lf 3162443)) (node (lf 125906229436579) (lf 128107668906183) (lf 128108474212521) (lf 139648178307096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10a249cc3c70949 0xc7249dc5330a8e 0x24f610f85c50d0a 0x9a2212c4250029) (w 0x5249fc5f7046a 0x19c24a0c1f9040e 0x6ac04e49438e22 0x1bbc21449458366)) (q (w 0x1a5c38949478dda 0x20424a4c64d0c36 0x1ca447b894b86da 0x1ca445b494d916e) (w 0x1d024a8c8f7129f 0x19ca3a0c0010e86 0x1c024a9c46f05ba 0xd0418949558a6e))) (q (q (w 0x43c06788310fde 0xc7418f8497043e 0xdbc13f82eb0386 0x252415a8357113e) (w 0x23b421484cf08ea 0x14fc29b852b0a76 0x23ac46687010a3a 0x1c641ba86b90d36)) (q (w 0x1b2c47a86cd11de 0x23dc3678887129a 0x2526389868b129e 0x105439b879d0f05) (w 0x7b41dc89578002 0x169411081110dc2 0xc7418f834f0b4e 0x12b24acc2eb0b0a)))) (q (q (q (w 0xeb43f7886d01ee 0x169c2d2810f03d6 0xbac4ac88ed063e 0x146c0ad8359113e) (w 0x10a42c2850b0a56 0x18dc317863d11e6 0x232c3df89490c3a 0x1a2c47588cd11d2)) (q (w 0x1c641ba86b90d32 0x1b2c47a86cd11de 0x253c47b894d10a2 0xd6638986cf110e) (w 0x22dc1ac872d11e1 0xf5c29b847086b3 0x19b4105843305ba 0x16d42d987010cde))) (q (q (w 0x178c47988310c6e 0x23dc1ac85d90bb6 0x1a5c36588f5129e 0x23ac46687130d16) (w 0x14ac29d842886b3 0x25361c4836e9293 0x1c0449dc93b1021 0x256e082831e92b3)) (q (w 0x13224aec2e30609 0xb94181495f890a 0x21440f588f292c3 0x25644b1c63f0c6e) (w 0xe2444f82e50606 0xd6432688eb119a 0x23ac466893a92b3 0x1c044b183029277))))) (q (q (q (q (w 0x221c49dc2e31276 0x25661ac864d12b2 0x258e00087390e6d 0xb8c44f8389110d) (w 0x2564436496585ca 0x1e843a649598e2e 0x259e000808b0e66 0x16144b4c1e10b4d)) (q (w 0x25b61b5881092d7 0x24ec436495992b2 0x2564367888712da 0x105249dc3590c9a) (w 0xe3444f86e10dc6 0x1e0c045809f013a 0x1cdc39a87390e9a 0x7bc1dc80010e66))) (q (q (w 0x232c3df85a70b4a 0x1cd63e088eb11d2 0x10c439887950c55 0x168c00084950e5e) (w 0x182418181eb03de 0x44c11182210e6a 0xc7c18e86890222 0x232c3df84cf08ea)) (q (w 0x1af42c283750dee 0x1322304c2e30bb6 0xb8c30488ef12b6 0x23ac46683e90caa) (w 0x1ab447686910f82 0x194447a86bd06ea 0x21b435588f306b2 0x24ec34587170d5e)))) (q (q (q (w 0x7ac4a5885086b3 0xe2444f82e50606 0x23cc4368359110e 0x1a2c35586af0e2e) (w 0x11bc2be43599276 0x18ae17283048c13 0x254239ac1e50605 0x1b1c49e435986b2)) (q (w 0x1ce60e783028e6f 0x8fa475c21f0639 0x7ac181493b838a 0x252e0ee8302927b) (w 0x1d0e04587430ea9 0xc823aac5fd11e5 0x256636385c50d0a 0x256e44f835d1021))) (q (q (w 0x198c12281cf0b69 0x23d24b6c2bd0cce 0x6d404e48f58bc6 0x39424184a892df) (w 0x25ce23f84be92e3 0x10a24bac4db11dd 0x17124bbc53d0a5a 0x64428d4979843e)) (q (w 0x25f617f801492f7 0x25fe0c780cb0259 0x13124c0c5fd0b69 0x14dc254498388fe) (w 0x261e29c84a8930b 0x1276351849d0b71 0xcc419a8195025d 0x1d343d087809313)))))) (q (q (q (q (q (w 0x245a4c5c08b082a 0x20b24c6c6af0d6a 0x1d54418498f8682 0x22743db80148eab) (w 0x23343e08940913b 0x264624180cc9283 0x16024c9c0e50029 0x235400a499588d2)) (q (w 0x265e1a0886691ab 0x266627f80e502a9 0x130a4cdc2d91095 0x11d424c499d8d9a) (w 0x12aa4d0c4cf133f 0x1ac435185931326 0x268e24084a89327 0x9ac13481c10429))) (q (q (w 0x269e0c5809c934b 0x1a6c19b49a9855e 0x26ae1718306866f 0x541d283a70811) (w 0x16142ed85a8935b 0x8b417e8334935f 0x26ce11680149363 0x26d61f286d10989)) (q (w 0xe6a4dbc6f106b5 0x194438a49b986ee 0x26f637287009377 0x1c024dfc23504cd) (w 0xcca4e0c43d0876 0x6da4e1c6cf0722 0x27162bb8581031a 0x271e16c863f0ce9)))) (q (q (q (w 0x272630e851d0e01 0x20e24e5c6370b69 0x1af435f883f07ca 0x273e0fd8266939b) (w 0x2724e8c2d504d1 0x70413549d38462 0x14042c049d584d2 0x10a24ebc1b108d2)) (q (w 0x276e37389d98dd2 0x27761188385065d 0x16a24efc3890665 0x1c9441149e18b06) (w 0x27960d8815093c7 0x1514356847f0951 0x130a4f4c0f113cf 0xbf44be49eb8d3e))) (q (q (w 0x27b61bf88c892fb 0x27be2ab86cd0e2d 0x230a4f8c0190615 0xe3404e49f38c6e) (w 0x82418949f58716 0x1e063c0841493ef 0xcca4fcc5930b69 0x18ec2de49fb8daa)) (q (w 0x27f635883c7040a 0x27924ffc3c70b65 0xdfc18f49e58a02 0xb543394a018d86) (w 0x1a1c24c4a038caa 0x281606d84e3060a 0x2961f980a507e1 0x1692503c4750969))))) (q (q (q (q (w 0x6ea303c6070c1a 0x174a0dcc1b9011e 0x6ee1f289b50d46 0x1836317863d13b1) (w 0xf9a4ecc19102d1 0x1cca504c3eb0bf2 0x8844b34a0b8f42 0xc7c18e81110446)) (q (w 0x283e2c285a6941b 0x284609283e50989 0x1cc6398877f0829 0x26ea509c46d0139) (w 0x8d42e749bb8dca 0x3d42554a158ca2 0x18b42c885b2942f 0x286e16a809c9433))) (q (q (w 0x1c4a50ec4810949 0x121425f4a1f8aa6 0x16542e64a218aa2 0x18bc3364a238c96) (w 0x1c02513c64d144b 0x130a514c6ab0c6e 0xf4c2dc4a2b8246 0x16e2516c6b10416)) (q (w 0x28be2c783c70be2 0x1292518c4810959 0x1e7c3ab4a33879a 0x37e00080df0e5e) (w 0x1d5e0c680bb0139 0x1dca51ac20b04cd 0xe0c3a8c7510f2e 0x36c18543838116)))) (q (q (q (w 0x28c62978a308ee7 0x28de2ef821f0489 0x28e601c803b0641 0x174a475c6c711d5) (w 0x163c36883e50be2 0x28f609283349477 0xf5a4b7c1ad12dd 0x16d42dc843d004e)) (q (w 0x28fe516820b04ce 0x169a520c2e51295 0x4ea521c6f90cfa 0x25243804a45820a) (w 0x2526355869d0b22 0x291e02984ed0279 0xa12524c18f02d9 0x1e12525c2b3038a))) (q (q (w 0x92a39ec4150e7a 0x180433a478583be 0x239c486860c949b 0x2604498460d8dca) (w 0x210c18181cf03d6 0x218434e868d1296 0x208c306898186da 0x1bac37288b105ca)) (q (w 0x29460f58930949f 0x1692529c6e51045 0x187432189310766 0x1b94473890d13b6) (w 0x295e0e7896094ab 0x16d252cc0db0931 0x210c4988a5b8be6 0xdb4430894b03d6))))))) (q (q (q (q (q (q (w 0x1a344b081cf0c1a 0x1b9445882e50d3a 0x1b94529887f0dd6 0x29542c289308c1b) (w 0x239c48689db0c86 0x24d42f089810dca 0x22c417288f90c1a 0x1b94529887f0dd6)) (q (w 0x24c42ff85b48c1b 0x1a344a581eb1086 0x21824c0c1cf0d3a 0x25844c08a5586da) (w 0x1bac37288b105ca 0x297635e89349303 0x1b94529898110fd 0x24344ed863d0c1a))) (q (q (w 0x502306c6e511ce 0x276e271898180a6 0xcca529c3ad0935 0xecc24d4a5f824a) (w 0x298e1d9899e94c3 0x1262530c4dd14c1 0x2922532c5a90d06 0x85c1224a498196)) (q (w 0x29a609284c494cf 0x1252535c5850b49 0x1e0c20a4a6d88ea 0x29be36088988f07) (w 0xcd2538c36b1045 0xddc4754a738252 0x17bc2da4a7585d6 0x29e6162824a94ef)))) (q (q (q (w 0x29ee1e285fb0b65 0xa0a53ec475092d 0x29c43064a7f8556 0x64c0b6460d8dca) (w 0x2a0e0f289609503 0x2582542c3ad07e5 0x33c1824a8783d6 0x33c3154a89895a)) (q (w 0x16142e14a8b895a 0x293c538887e951b 0x1d340454a4f8dca 0x2a3e1f085c68e9b) (w 0x2a4608786c9063d 0x24c2549c22d1311 0x85c1244a9583ca 0x2a663438496952f))) (q (q (w 0x259a535c3b314d5 0xc0a54dc10b020e 0x19fc24b4a9d85c6 0x162c2c68956953f) (w 0x2a8e34a83309543 0x129e2538691095d 0x269a257c0db0281 0x269e19a8333056e)) (q (w 0x146a552c45b07e9 0x15142544aa78a5e 0x2aae34c84a49553 0x19ca556c2e30641) (w 0x1e1c20a4aaf8c22 0x1a2c31e87008f0f 0x165c3544ab18d2a 0x19442e64ab38d96))))) (q (q (q (q (w 0xf7c2594ab58d96 0x2ae608284b6956f 0x255dc3ad0929 0x12ca55ec79f0e5e) (w 0x9a22a5c47b0a96 0x1c5a55fc2dd00ca 0x220c37886cf0712 0xc12560c89b1192)) (q (w 0x139406d8a999532 0x1edc04e4ac38a3a 0x2b162c78ab48f6f 0xc12563c6510e25) (w 0x17c51a4ac98cf6 0x2b2e23a84b6946b 0x16de2de868f0b6d 0x16f622a844f0ce5))) (q (q (w 0x1c4a566c7271181 0x19b42da856b0d16 0x230c2fe862d0b22 0xb8c54e893d039e) (w 0x14b4214864d128e 0x2b3445d88b50a7a 0x1c62567c8831016 0x30238cc71b0d2a)) (q (w 0x1a9c4d3471b80c2 0x4940ab84c3036a 0x22dc45f80670aae 0x1b3c26584e1099e) (w 0x2b463dd88bb067e 0x33c0928a7d117d 0x272569c15902ae 0x26ca56ac38f0722)))) (q (q (q (w 0x2b541998331023a 0x1b3c030805b12fa 0x484199497d867e 0x1c5c32a86a1013a) (w 0x26ce3678ad50e32 0xac0a7832d04c1 0x10a4296807f0052 0x251c38b87130c9a)) (q (w 0x26cc16e871b0886 0x147456985730ad2 0x1eec4be833f0d9e 0x26ca4bec8b51176) (w 0xa1c4be856d036a 0x2b443dd88bb067e 0x2b345618acf0fd2 0x26ce520889a92fb))) (q (q (w 0x2b0e4be882d0de2 0x1934214853d1015 0x1c5428788bb116a 0x2b3456186cf0e2e) (w 0x2b0c1c489b29587 0x2a724d9c97d105a 0x20b44418ac383ba 0x20c24bec9b312fa)) (q (w 0xe9c20148f591ea 0x178441f49b3874a 0x20f247ac8f50bda 0x100a567c1eb03ba) (w 0x12d221ac43b086a 0x1aec52e4ad1820a 0x1104308842894bb 0x53a569c6730cea)))))) (q (q (q (q (q (w 0x33c1854ad7823a 0x2946528830295b3 0xccc198812113a5 0x2b6e38f88c893a7) (w 0x47c261497d92fa 0x1a0c24885a895bb 0x11d426784948923 0x13d44f5871695bf)) (q (w 0x1cd24f5c6cd0aae 0x2b8e41c8ae185c6 0x2b9632686310ce1 0x2b9e2fa86510ce5) (w 0x2b4a1eec3a507b9 0x190433849b39366 0x2ba6171831c95a7 0x2bae35f86c1111d))) (q (q (w 0x216a576c2e311d5 0x1aec5374aef83ca 0xe043a8808a94df 0x2bc608281528ea3) (w 0x13062608699098d 0x16da263c6570e29 0x1d7a579c63b040a 0x1d7e045874b0f3e)) (q (w 0xd3257ac4910929 0xdd434b861b04da 0x2b942b587190e26 0x2312136c64d0c62) (w 0x1c4c1ba86cb11d6 0x20b404e855b0e32 0x9b44cd82db05a6 0x19341b0889b0dbe)))) (q (q (q (w 0x22d429e8977128e 0x202c17187bb1176 0x2b344be88831192 0x36c4ae426d8e3e) (w 0x2be62378ae495ef 0x9b64be826d1095 0x2bee3ef81e50ff1 0x1eec56d8af915a9)) (q (w 0x9b445d88b512ee 0x193438a4af9959a 0x2324367894715fb 0x251e45d88b50e3e) (w 0x22d44bb853d04da 0x2be657c8acd1176 0x2b6a57fc06702b1 0x1eec45d826d15aa))) (q (q (w 0x251a56dcaf905b6 0x22d44bb8adb0a7a 0x9b61368acd1176 0x13023dbc8a30f6d) (w 0x19543384947824a 0x9b6136880a92ef 0x22c456dc0db0c55 0x1f6c367833895f3)) (q (w 0xcca580c0410086 0x1fa581c6d50256 0x1c6c0ac84430052 0x9b4425407f80c2) (w 0x1224066426d92fa 0xb4c04e411b8236 0x13d42bb497d85b6 0x2c1e2ab8b0588d2))))) (q (q (q (q (w 0xc1a584c62b1135 0x2c362d38b0b8d0a 0x1dfc3cf87950c51 0x1e7c3b14415882a) (w 0x18a600081f30e5e 0x169a397c1290665 0x1a742e7477f8d0a 0x2c3e2c981cc8f2b)) (q (w 0x26a2588c0db0609 0x9441a349a98176 0xecc2d64b138672 0x2c5e2a4871c962b) (w 0x98258cc21f048d 0x1ccc0004b1b80b2 0x1a5c34585ba8e67 0x2c7e0878320963b))) (q (q (w 0xba417381e312c5 0x1b3c378871c9643 0x450587589647 0x11d408784b49417) (w 0x1b441f285cc964b 0x2ca62ab857a964f 0x25fa595c5850b89 0xe9c1f4497f8082)) (q (w 0x197622a865c87d3 0xfaa1f3c3a707cd 0x114c2b043eb874e 0x159622985648ac3) (w 0xf6a2cdc3ab0b35 0xe941ec43db874a 0xf561d283d487b3 0x158a245c3a90915)))) (q (q (q (w 0x10c11f456388a6 0x8f6021823c847f 0x4b249dc2b31275 0x104098412d8082) (w 0x4be020812e8263 0x1a2227c44f08e1 0xfc0354069807e 0xf5e1d283d680d7)) (q (w 0x1d5a238c6ad1461 0x1ac4517475788a6 0x28c61c48b22945f 0x46208bc039022d) (w 0x111c22e41198072 0xf8e01e83e288bb 0x15a02ac03700a9 0xe741de4057806e))) (q (q (w 0xf061ce83c0877b 0xefa2a7c44b0a9d 0x113432443bf873a 0x89e01d82268c93) (w 0x89208ac0390229 0xec11442258076 0x28061758a008453 0x28224eec2fb13b9)) (q (w 0x176c5074a09874e 0x2a9e2408aa6941f 0x6ea55fc601157d 0xeac4a441bb8da2) (w 0x12be27284ae9293 0x25aa591c4d11649 0xeac4c9496b8bbe 0x2c962678a7c9327)))))))) (q (q (q (q (q (q (q (w 0x28fa550c3a31541 0xe454d4a3f8012 0x16f62de89b29537 0x28324d9c33f13a5) (w 0x1cec00049d38d8a 0x639f80008e77 0x22a39fc74f0115 0x1d4c045474b8e96)) (q (w 0x1d2e3cf874a8117 0x1e02399c7a10e65 0x1e743bd474f8f42 0x1cee3cb873a8ea7) (w 0x22a000c7930001 0xeac00a408b8f26 0xe961d280148757 0x5220cc4190029))) (q (q (w 0xe9c00a43a98752 0x108e2118014874f 0x523bdc8d10029 0x213c00a4781919a) (w 0x1e5e41780148f27 0x523cec8e70029 0x203c00a479f91c2 0x203e46c80148f43)) (q (w 0x52417c86b0029 0x221400a484f916a 0x1fb63f6801490d7 0x52442c8e50029) (w 0x44214401591ba 0x2600484288023 0x10a2009c0130851 0xe7c1f144298f7a)))) (q (q (q (w 0x11441f443e38892 0xf9e22883e687d3 0x24ea1f5c45107d5 0x1141d347bd8086) (w 0x1dee3e2877a874f 0x2822214c7c70851 0x1ba4553445188a2 0x1e063e087808f8b)) (q (w 0x1e5a3c9c7af0f25 0x1f6c3ce47978f56 0x1e7e3ea879e8f3b 0x203a3d0c7a90f41) (w 0x1f2446a47a98f9a 0x1f1e3d8882e8f83 0x21aa3e4c7bb109d 0x1e943f6480f8f6a))) (q (q (w 0x20be3ec88848fdb 0x2c8a00ac7d10029 0x188c0f9484f8d92 0x2af44b187630f06) (w 0x21ae1d284ac83e7 0x1752442c0110f81 0xc7a2e8c5d10d2e 0x79440e48b585c6)) (q (w 0x1a9c25648cd9002 0x1ac42dd48d18d26 0x23662c4868891ab 0x12b246ec0590181) (w 0x258a470c441087a 0x24e2472c2e705d2 0xe244db48e78d62 0x1644354493985f6))))) (q (q (q (q (w 0x1b441f4493b8d62 0x1fd24dbc4c10986 0x1fba504c4d709da 0x23e24baca0912ea) (w 0x146a504c7ff09da 0x165430d4a0d8dea 0x11bc33a4aa78cae 0x2cbe2378580965b)) (q (w 0x536132814d04c5 0x2cc6346869f0951 0x2cce0c780cb0261 0x2cd649285e91075) (w 0x2cde36586570b99 0x92a361c6c30639 0x10f41eb4b3983c2 0x91a59dc5b90b6a))) (q (q (w 0x221259ec21903a2 0x443d048858026 0x4444e4b3f8026 0x4c3c94b418026) (w 0x1dac1394b438022 0x4c1d442738002 0x130c0228485090e 0x243e4476b8982)) (q (w 0x1f1a5a2c0130022 0x2d1e00980110012 0x2d0a5a4c0110f3d 0x214e429863d0012) (w 0x68602681a10281 0x1e1a5a0c0091681 0x16a25a1c51f0a46 0xeb42d44b4b8766)))) (q (q (q (w 0x2d3e1b5881e969b 0x2d4648e81e110ad 0x203a5a9c2b70479 0x222c00980090022) (w 0x2d56082813c9117 0x85c1898335019e 0xbcc1258249039e 0x21c64388b4696af)) (q (w 0x2d1e2c285df0b4d 0x2cfa577c1dd15dd 0x22ec5a24b3f8012 0x85c0828338968b) (w 0x9c4398874896b3 0x1be148828f00de 0x2212148c5490969 0x85c2e747498012))) (q (q (w 0x22162d382450b06 0x2d6e1e285f10b65 0x2400980110f2d 0xeec3994835906a) (w 0x143424b4b5d8932 0xdb44224b5f88ee 0xe841ce849896c3 0x2d961b5880a96c7)) (q (w 0x149e39e878d0a4d 0x1cf624b842d0931 0x1e361d483ab0d51 0x2d9e1b4836b1005) (w 0x91a5b4c58d0b8d 0x6c1244b6b80a6 0x1cf4293401b848a 0x2db65af84970a4f)))))) (q (q (q (q (q (w 0x2dbe3f0836d0fb9 0x2dc6026819f0281 0x216a5b9c6371039 0x11a42be4b758c6e) (w 0x2de635f8a0696ef 0x2d225bdc63710f1 0x241431e80130012 0x2d26231857c920b)) (q (w 0x24125bec63d1689 0x1ba45a249058c6e 0xdac3ee4b7f8dce 0x1d2647e87489703) (w 0x205a47ec36b102d 0x21cc520885506da 0x24008882e9707 0x9225c2c9090026))) (q (q (w 0x24ba5c3c24b037e 0x1cf43c34b898d66 0x2e2e33f86e10dc6 0x155c3048ad50e31) (w 0x2e3e2fd83d6971b 0x1cfa5c8c5930b75 0x8641224b93833e 0x1243c24b9583a2)) (q (w 0x2e565ca89630f0b 0x1eca5cbc6511265 0xbe44074a399472 0x2e6e02983f49733) (w 0xfca5cec4ed11d9 0x11dc24a4b9f80a6 0x2e8e05381409743 0x23aa167c76f059d)))) (q (q (q (w 0x9dc30d476f85d6 0xeec0f38a64974b 0x165c11c85ce83cf 0x2ea62fa8ba78da6) (w 0x2b1a18cc3190491 0x20344c54bab8aae 0x16244b14bad8f4e 0x1bb43894baf8f06)) (q (w 0x1a0c2e34bb18c9a 0x291c0be89da9767 0x2ede2c385a4976b 0x2ee6153829f0489) (w 0x23621dfc777077d 0x39c3e042f185e2 0x11e424c48d981f2 0xe941e280109777))) (q (q (w 0x2884201864b004e 0xf9411c85cd0816 0x163c23484f51476 0x1f6c48688f91246) (w 0x1aec35f8a5d14de 0x1a442d94a218d72 0x29f62688a7c977b 0x26d24cfc4d1133d)) (q (w 0x12525dfc129090e 0x25a25e0c5a50d06 0x191c2e14bc38c4a 0x2f1e32c8714978b) (w 0x2f2634786a30955 0x1bcc1c486cf15f9 0x2f2e2ab897295fb 0x1ac41e38bc90b71))))) (q (q (q (q (w 0xb6c2338ad2979b 0x28de0f08a3695a7 0xbb617682ef0e65 0x426086810912cd) (w 0x2f3e17e82ff0749 0x2f4623d847d12ad 0x2f4e179833d0669 0x12a45eac03107b1)) (q (w 0x16a25ecc4a517af 0x2c2e0f28b0b03ca 0x286a5edc3ad0809 0x7141404a1b85ba) (w 0x2f760f783068503 0x1112140c2b30501 0x1de41f14bdf88c2 0xae438a4be18e66))) (q (q (w 0x1d6c08b4be3856e 0xc8418e873b0302 0x272e2fe89ca97cb 0x12a25f3ca4f1451) (w 0x163c2e94be98d4e 0x2f165e2871297d7 0x2fb617b833b1525 0x2c2a5f7c18d0ac9)) (q (w 0xb1451b4b0b81b6 0x2fc63a08776946f 0xf5a5f9c3e10b85 0x7945a34bf58066) (w 0x19b4158865c968f 0x14bc25442b18cea 0x12ac013815497ef 0x1a0c2e14bf981ea)))) (q (q (q (w 0x2ff608284c097f7 0x2f6e2d4804717b5 0x12925ffc04707e9 0x11d42594c0188fe) (w 0x2fd65fa85b29807 0x12fc0cb80c90259 0x8e419c4c05898a 0x452603c2fd0da6)) (q (w 0xbc1334c09818a 0x2c841824c0b8046 0x73c56c4b218616 0x303e0f285ac981b) (w 0xc0a585c3b31615 0x344182477f8efe 0x1d3439f873311ca 0x2f162a48bc49823))) (q (q (w 0x12aa609c1050669 0xc6409f4c158d32 0x34c06c87328633 0x43c1f08aca982f) (w 0x7544ab4c198d8e 0x1a1c25b41d58c3e 0x4b40ca87169837 0x12fc260869f090e)) (q (w 0x1a1c1904c1d8aae 0x43c26c83e1096e 0x8644b34c1f8d8e 0x1e3c2a742198436) (w 0x259e1f084b88437 0x19ba610c1bf0605 0x66c0a04c2385b2 0x28161d98a04984b))))))) (q (q (q (q (q (q (w 0x309e24a867f0df1 0x226a614c3e10965 0x2ecc2594c2b8e52 0x1c4c0cc8714985b) (w 0x27fa617c6510d96 0x155c38949ff8d62 0x2b162f78ac49863 0x284a619c19b0275)) (q (w 0x272a509cae7185e 0xf7c60149cb8d56 0x192c2ca85ce986b 0x192c2ca8b26986f) (w 0x30ee35585b29873 0x30fe2f78c3d8b1e 0x16a2620c1db12c5 0x1cd2621c3030d0a))) (q (q (w 0x1b2c4dd4c458d0a 0xa7c14d85c49377 0x25563568954853f 0x311e0ac818902a9) (w 0x55a624c33f127d 0x2f2a625c33f0242 0xcfc4df4c4d87ca 0x2af43ba83bc937f)) (q (w 0x1b542798982877b 0x4744cc4775824a 0x161e2c38bae989f 0x2ebe24c86830b49) (w 0x1894628c1eb0efd 0x265627d899498a7 0x315600880090201 0x132425f84f70259)))) (q (q (q (w 0xe9c3d485570d9a 0x10a400880130752 0x1bac37a8b84825b 0x14c27481408deb) (w 0x17e41f285d489d3 0xcdc19745d58da2 0xcde40a8b3e865f 0x82c0fd83a70ba5)) (q (w 0xbfc53948158b1e 0x98c05b826694e7 0x2c2e2f58b0a967f 0xf7262bc2fd074d) (w 0x8c0ab4c59804e 0x192c2eb4c5b82a6 0x1bbc38b4c5d8b2a 0x13bc4c24c5f8aa6))) (q (q (w 0x63e0c7812e930b 0x9aa274c1a309d1 0x19c1354c6180ca 0x1154229871298c7) (w 0x319e32a871498cb 0x12a425280eb0749 0xbf417f87c898d3 0x31b621e83dc98d7)) (q (w 0x9aa637c43d0ce9 0x31ce02f8c718416 0x258a065c0cb031d 0x8d419a418f83ae) (w 0x17c1e5840698eb 0x2ece5d984b680bf 0x16463bc20304d5 0xbf45494c7985ae))))) (q (q (q (q (w 0x98c01282689527 0x8c41c7833098f7 0x32e065893898fb 0x31fe02080430669) (w 0x12ac254843b07b1 0x7e410383a89903 0x320c35383129907 0x14b428d4c858906)) (q (w 0x322624586a8990f 0x1c52645c36d1095 0xcc2646c6f10712 0x255a647c335032a) (w 0xfda1d8c3b1076e 0x1614547445b88b6 0x4a42644a8f8bba 0xf642564129890e))) (q (q (w 0x2a4e0078a929923 0x324e2cb822f0b9d 0x12a401880c90755 0xe141984c95894a) (w 0xf9a1c2c2fb0462 0x31fc4c443e7808a 0x2fae2f98bea9313 0x130a51ac5ff1469)) (q (w 0x2c6a1ffc4c907fe 0x1b4c5f54b1b8406 0x1a2c2da4c97846a 0x2fec25b4c998d2e) (w 0x4c008879c97f7 0x7bc2d44c9b921a 0x14d400943b7876e 0x87c60f4c9d8a52)))) (q (q (q (w 0x32861e384aa993f 0x1aa651c0b900d1 0x311c0984ca5816a 0x32a61038312994f) (w 0x1a5c59d4cab81e6 0x17745a54cad8d16 0x71411e4b4b8b0a 0x24340048c9a995f)) (q (w 0xad415d861a9937 0xfa2658c6950d2e 0x1141f543e9808a 0x1146022845087d7) (w 0x2d0237ac6f30de9 0x165459b48a39146 0x2a9e3768aa6966f 0x23625a0c63f16e9))) (q (q (w 0x18dc61f48d981fa 0x30e62fa8c3896eb 0x29ca094c6d50251 0x18fc4294a738daa) (w 0x2de62678b7890a7 0x2d6a53dc63914f5 0x163c53b4b5b8b1e 0x29a636a8a6894ef)) (q (w 0x31f2618c6cd1861 0x1ab44c24c3f8d9e 0x31ce2ff8c72930b 0x29aa02fc5ff00bd) (w 0xb5c58d4a6b8bba 0x30662668c189637 0x2052549c00d1525 0x13e450848158be6)))))) (q (q (q (q (q (w 0x28d651a8a3e9423 0x2eb24d3cc7f134d 0xe845e84a3f9026 0x2eb60078bec8743) (w 0x31a21dec39d0779 0x1a8c64a4bd18d6a 0x2fee3628bfa97db 0x862084c0390211)) (q (w 0xe741d842198076 0xec62258b6c873b 0x2db602180450ba1 0x28424c2c47f1309) (w 0x345d64a118daa 0x2fb63478bec975b 0x1c021d8cb630761 0x31a652786ad0a5e))) (q (q (w 0x28325dec6a31779 0x192c30d416582ca 0x2e1213cc2790c62 0xc82506c6410c62) (w 0x31f617186c7043e 0x2ce264ac6ed0e29 0x1d7c0d24b398bd6 0x155c27b857a834b)) (q (w 0x18e43168b848ebf 0x2f0e2ef8bc29967 0x32d6498837b1125 0x4dc2d185a10495) (w 0x11d453e8a07092a 0x168e2438adc8b43 0x16d253ec62f1115 0x10ec5c74add8c5a)))) (q (q (q (w 0x1e625c7c5bb0b6a 0xbdc5cc47998116 0x32de0f5830a9733 0x2ebe1d984e1175d) (w 0x19343384cb98bce 0xfa42644cbb8c5a 0x19cc21b866e997b 0x32fe2398496886f)) (q (w 0x8a639987670451 0x125a660c0d903cd 0xdfc361449781b6 0x1a0c38284b28d87) (w 0x135c47585c70b92 0x179410f83e10d92 0x2a960288aa49987 0x3022662c2e31521))) (q (q (w 0x282e06e80d51416 0x302634286770639 0x244a05bc0b700d1 0xcc2663c8370bd2) (w 0x1b4c11c8c07028e 0x301e13688bc828f 0xc6e191867b0635 0xc8e49681e510f5)) (q (w 0x332664783850139 0xc82361c2eb0d85 0x22ea083c2ef020e 0xd9419b4ccb8e52) (w 0x105e20f8421082e 0xe4a20fc6cf18c9 0x293c38c841f082e 0x2642298455121a))))) (q (q (q (q (w 0xc8204cc7250136 0x87c361409b818a 0x107e3668c1c882f 0x2ce2210c1050991) (w 0x774185445380a6 0x243610f831a88ab 0x22ec66580991211 0x22ee36a8a5e8133)) (q (w 0xcd2484c21d0491 0xcf41894a5f823a 0x120c1d44c1d85e6 0x332e0ff821118cb) (w 0x1d96000876503e1 0xcda666c3b314b1 0x333e2a2852f0a82 0x20842a185311709))) (q (q (w 0xf1c2534543922e 0x2d0431d885e99a3 0x12a40188bce99a7 0x335e1ef83f299ab) (w 0x23bc4878b0b1239 0x336e33d830699b3 0x14b40b2c48502c9 0x337e27888e699bb)) (q (w 0x9e2670c0cf060d 0x12a213cc5950de6 0x1aa2379c67b19c2 0x27045ea45138a26) (w 0x12a25eac4a50952 0x129a670c4a50062 0x16ae2d58ce3875a 0x339644186c71189)))) (q (q (q (w 0x2724a2c0991289 0x2644b7409d8132 0x252604c894892df 0x25f24d3c099134d) (w 0x2644d9497d8132 0x27d604c89f49367 0x26a256ac09915a9 0x26400949a98132)) (q (w 0x1dae04c876a8027 0x22008c0990021 0x2645c640098132 0x286e04c8a1a971b) (w 0x4b2509c0991425 0x26462a412d8132 0x327604c8c9c98ab 0x337a04cc0991991))) (q (q (w 0x339e29c8cc988fe 0x2bbe5678aef1049 0x2e12674c5411689 0x138c6664ceb8dda) (w 0x33b632885ce89c7 0x1ba53cc1dd14f1 0x60409f406f8a16 0x24ac29f882299df)) (q (w 0x244429f881699e3 0x2444271892499e7 0x10c19746798cf2 0x2b2606d8ac899eb) (w 0x22f267ac04119e9 0x195404e4cf79592 0x1c5c38a855f19f3 0x1142624cfb95aa))))))))) (q (q (q (q (q (q (q (q (w 0x1cb44954cfd8082 0x246267fc6bb1192 0x163c54a4d019622 0x293c5e786a919b6) (w 0x26146008ce1019e 0x1f6c35c86ad0a6e 0x13bc23f8a5d14de 0x2a5635d86bf1246)) (q (w 0x2a5466dc729126d 0x340435d8cff1192 0x2a5635d867b1086 0x2472681c3c716e9) (w 0x247c6818d058e6a 0x341e33d86bd0d7e 0x15042a28b3718a9 0xf1c66f85f10956))) (q (q (w 0xf94278847f0d5a 0x20744668b4c9a13 0x4ec06789e70956 0x233623f86ad0cee) (w 0x26ec328832d0ba1 0x279e2ec85e91126 0x2d3627581a31199 0x16542eb832b0d51)) (q (w 0x1bcc2a08b450cae 0x1ae4461888303ca 0x206a685c6ad0dca 0x24940f286f30a8a) (w 0x34244f38d0b169a 0x26d44b981050aba 0x4cc18086b907ca 0x341c278847f0d5a)))) (q (q (q (w 0x207a4f3c6c1152a 0x11fc66f8b4d8a8a 0xc8c5a686f299bf 0x13c435e89e719be) (w 0x1ab41808d0708fe 0x18f4230866c93cf 0x176459b88350ca2 0x4142ae8d09119a)) (q (w 0x11fc27884c5097e 0x13ac0d1883f1072 0x20ec35e86bf139a 0xc0435c89e7105a) (w 0x2b12466ca950266 0xa541b749cd87ce 0x16d41aa866f0a8a 0x18dc4dd86511452))) (q (q (w 0x273423f86a90bde 0x1ab437283010d72 0x18bc5be42958b1e 0x26f42a2880a86ab) (w 0x1944389855d06aa 0x1b9435c872d117e 0x273654a86bf0d5a 0x206c1b68a7910b1)) (q (w 0x23044788b3500a6 0x233454a8295139a 0x1af45a68a28852b 0x233614a8a950dca) (w 0x233435e83230605 0xa56180867b052a 0xc8e416872d1075 0x4c3c04295852a))))) (q (q (q (q (w 0x273639388c6919b 0x1ca446049e78e5a 0xa544f38929166b 0x2df61e484a6852b) (w 0x249266fc5f51569 0x341e33d872d0e6a 0x2102684c7351185 0x34364168d0b8e52)) (q (w 0x343e48783e51589 0x33de14a872d19ed 0xa5467b8b111221 0x17d433642958cf6) (w 0x8e44c44cf78ca2 0xf7c22b83f49a23 0x19442f78ac50cda 0x2b9c01280b69a27))) (q (q (w 0x32408040b7945e 0x12ac4ce80231a2b 0xfac23f855719ce 0x17ec2068403016e) (w 0x2de35883c708d2 0x245268bc90f09f6 0x345c27a80b71a1e 0xf9c562891e816f)) (q (w 0x3240b981009a1f 0x26144ce8ce10af6 0x155c23f84ef0a6e 0x261632889148193) (w 0x1b9435587130192 0xcb42e74d178aae 0x17bc328899d0e32 0x24cc23f84ef0b1e)))) (q (q (q (w 0x155c68b8917112e 0x1d5a05bc0b71a1e 0xe3c573857716da 0x26ec2348651132a) (w 0x247c27d85370bea 0x1afc35e890f15d6 0x32635680c8932b 0x26162ab8713130a)) (q (w 0x1af435c86e5132a 0x248427d8c4c932b 0x1ae44ca89171266 0x215a4cac6bf0d7a) (w 0x14c4aa863f14f2 0x1afc4778cd90bda 0xc0435c86e5130a 0x1bca4c2c6bd0266))) (q (q (w 0x30c434686ed0a86 0x11fc277865103ca 0x245c4998921125e 0x1ae405b8995130a) (w 0xa5454a81330602 0x2de36086bf0d7a 0x2da379c7351225 0x243d440b78e52)) (q (w 0x33dc2a9863d0022 0x11a45d38a250e26 0x247c37285f50ca2 0x1af435c892115d6) (w 0x2b2405b49858d7e 0x26562348cf6816f 0x202c29c8ce307e5 0x14c2f68a47019e)))))) (q (q (q (q (q (w 0x119429a8576948f 0x41452388b688cb 0x25cc4ce83df07ca 0x231435c847f09de) (w 0x1afc45f85570d7a 0x29e63728ac6948f 0x155c35e88c50d72 0x2b52563c6bf117e)) (q (w 0x1042bb871708d6 0x13d425f84c10d3e 0x1af446286b907ca 0x22fc2ab86c11106) (w 0x2b1c463826d0d7e 0x277a564ca47117a 0x30945c649df85f6 0x230c5628651008a))) (q (q (w 0x2b2445b80531616 0x36c56388c704da 0x22fc4418a47117a 0xa5454a80b7118a) (w 0x1b6436086bf0d7a 0x2b542328834816f 0x30c438c86ed0dde 0x11fc2778cfd0ca2)) (q (w 0x20a435e883f0d72 0x2dc41c85570d82 0xa5614a8a950d7e 0x20da232c6511861) (w 0x19ec05b82951622 0xa562c986a8816f 0xe9236cc6431379 0x10a441fc0110026)))) (q (q (q (w 0x2a561e983cd148f 0x3412563c0090425 0x23ca564c6bf0cf6 0x1cd2585c5ed0bd2) (w 0x4c00a4b8d8cf6 0x3002612c0110012 0x11fc27786a919aa 0x4c3d44c4d8a6e)) (q (w 0x1b6266ac0090022 0x15fa36cc6ab0a76 0x31542554cd989ea 0x441d3897298ab) (w 0x14d42778c9d0012 0x315e17f8c56993b 0x208a671c4870d51 0xd944114d1794aa))) (q (q (w 0x346e54a85b89a33 0x150a68ec2310139 0x2faa2a1c48d199e 0xce268fc23518ae) (w 0x3092690c38905f6 0x286c5094d238a82 0x1744617838f07ce 0x248411a86e51376)) (q (w 0x19445b686bf15d6 0x8541324d258bee 0x10dc05c863f0012 0xb742ae86730cde) (w 0x24a2693ccfb0e26 0x1a742c78d270e5a 0x8d45d38c370b9e 0x19445b683010d72))))) (q (q (q (q (w 0x2dc67f8d250bee 0x34a439688909a53 0x24f442e4d298d82 0x2d3635e8b4c9a57) (w 0x26f4496863f1a55 0x24cc3568b4d17ce 0x33fc35d867b1a52 0x347c3544b4d8d7a)) (q (w 0x34a62f9858f145a 0x30dc5b68ba71a4d 0x1ab469485f70ca2 0x231c23f82350dca) (w 0x2d3446288bf1106 0x33fc05b83010d72 0x2d3636086bf0d7a 0xfee25483fb0959))) (q (q (w 0x2d32693c6ed1275 0x2b365a68acd0e52 0x8d42e98c7b18ad 0x179c6294b4d8d4a) (w 0x1af435f891e98a7 0x2b3439688bc923f 0x245a695c67b1622 0x163c33c4d2d8e52)) (q (w 0x19442ea85cf11e2 0x246c44882350bee 0x2dc35c8d2b124e 0x1afc35e8acd19fe) (w 0x2efc5ea45d58d82 0x33846948597074a 0x13bc23f8c4d1802 0x2dc35c85370d5a)))) (q (q (q (w 0x1afc49187db0baa 0x1aec33d8d010d76 0x175a33cc6bb149e 0x2da566c6570b2a) (w 0x1b945d586f71a4a 0x19e62ea86b90cf2 0x1aec5d5ccdb1191 0x280c04e46798cf2)) (q (w 0x2efe2348c2f12a6 0x2efa3cac7951861 0x1ae45b685cf0d3a 0x33c2534b6d8bf2) (w 0x2db63288b6c977f 0x33fe2fb86510ba1 0x2db65b68d0187ce 0x2fb464ec5291939))) (q (q (w 0x33f42e78ba70b2a 0x1ae42fb84ef08fe 0x19442ea80b7046a 0x155c277847f133a) (w 0x2dc11a85d516da 0x11442e74b6d8cf2 0x2c4448744518bae 0x1e525f6c6bf0cf6)) (q (w 0x13945ce47958bee 0x17543ca8bec973b 0x8d432886b9016e 0x19e633c8b6d016e) (w 0x225a3cac6510f29 0x220c0648b6d8e52 0x4cc2ea86c115d6 0x32633c8a6f0602))))))) (q (q (q (q (q (q (w 0x22325f6c6e50e25 0x19e406486c11622 0x2c4448a40c98cf6 0x15dc29485bc8cf3) (w 0x4ac30084691436 0x25cc67e84c307d2 0x2dc35c84ef08fe 0x175452e891f0aae)) (q (w 0x32435e86c1112a 0x19ec06486bd0cf2 0xecc2f585a8816f 0x1b9c3748a948193) (w 0x1aac29b8c4d1802 0x32633b80c88bab 0x5544d4802f04c1 0x28d22f5c05b18b6))) (q (q (w 0x26a40a746798be6 0xcbc19a8b4d1816 0x245602d833f046a 0x272031c0630139) (w 0xcc4199823b0242 0x16a25a6cc7f15aa 0x1b143fd4c0b8cee 0x152438c4c4d8fea)) (q (w 0x34a61ba86471a4b 0x273a49dc93b1529 0x2b544d949cf845a 0x2b545814d2b98fe) (w 0x1bbc54a4b03813a 0xf9c1fc8cf69a5f 0x34c6562863716ea 0x19b4699c0bf0cdd)))) (q (q (q (w 0x11a40da857e9a6b 0xfa4261869f19f6 0x49427b85570982 0x34e632d84509a6f) (w 0xcfc695809d0d4a 0x286c49f4d3b846a 0xccc38684c29a7b 0x2e1269fc6a10d3e)) (q (w 0x240964d418a5a 0x44009879e825b 0x18404e4d438012 0x35160a981590246) (w 0x27a26a3c0110fd9 0x8cc04e49e989e6 0x270405f844e9a93 0x2dd4593866d0cde))) (q (q (w 0x1c4a6a5c58f0bde 0x308a6a6c6ef0aba 0x7940644c238bee 0xf4c10788d48193) (w 0x131e37684c69a9f 0x285a573c46d15cd 0x8d41974a1787a6 0x1cac49b4d51867e)) (q (w 0x24c26a9c6bb1192 0x315c19a4d558192 0xbf43ce4beb97d6 0x338a6abca73066a) (w 0x29dc019879d179e 0x18dc5ba86ab149e 0x21826acc58f0fb6 0x356453b81fd1296))))) (q (q (q (q (w 0x1ae46a986370d56 0x1afc4918a6f0cf6 0x24545f54d5b8d76 0xf5a5f5c33f046a) (w 0x293c6ac89c1000e 0x1f6c2ea8b750d56 0x28841f68cdb0b1e 0x2fac4218d5b1256)) (q (w 0x4943ed86b90bde 0x1ffc35f892314de 0x175635d88c9016e 0x24c2510c67b0605) (w 0x175635d85d5171a 0x8d42fb89151aad 0x2e3609287db067e 0x8e435484bb0ba5))) (q (q (w 0x17bc3558d5905fa 0x354c3068d550b1e 0x13dc48c88f91256 0x210c2ea84f309f2) (w 0x1ffc53786b9171a 0x1aec35f8923016e 0x175607088228977 0x29be05b872d0fed)) (q (w 0x173c38c832d1a7d 0x155c32885ef1862 0x12ec35c858f14de 0x90418083470fd2) (w 0x1b043f286bf0fea 0x2bec5104a6f816e 0x29be12080b714de 0x285a5c6c72d1235)))) (q (q (q (w 0x18dc6a54a178d62 0x336e37286ab0ca2 0x248269fcd310975 0x22fc48d8d3f0e56) (w 0x336c25d472b8d7e 0x1cb4394892899b7 0x1cae3958cdb1a97 0x322a66dc51d1575)) (q (w 0x1cac33d880b1296 0x1cae39588c1139a 0x1cac6834ac99592 0x1cae33d872b1a12) (w 0x24742f481e50b4d 0x19dc4aa861d1a7e 0x1cac25d86e50d7e 0xecc4c288ee8cef))) (q (q (w 0x24742f481e51816 0x1afc33b890f1a7e 0x19de39586f70976 0x1d7c29d80090ed5) (w 0x1304242804512de 0x222a3b5c557133a 0x25bc3af852b0a76 0x196c3b58041024a)) (q (w 0x19dc2ab87130cae 0x12ec36086b90dca 0x279232dc72b14de 0xff41d3811d01c2) (w 0x18d45d385b70796 0xff62f88657166e 0x275c296853d19a9 0x343c57586bf07fa)))))) (q (q (q (q (q (w 0x28840e781dd10ae 0x1afc40c84bb0d7a 0xff635f867b1a0a 0x19de4ce869f08c9) (w 0xff43afc557024a 0x1bbc00943fd8976 0xff45b6476b8dda 0x1b04537865b0e56)) (q (w 0x22fc3af888287fb 0x1afc537872b07fa 0x24721fec4bb0d82 0x243c47780c91a1e) (w 0x1fd456484fd0a02 0x12ec35f86bd016e 0xd8442540c987fa 0x119232dc80b1136))) (q (q (w 0x1ca43fe475f8dca 0x13dc3f4875f130b 0x2dc1fe80c90e56 0x4c6a340c98976) (w 0x1c9c44b43fd8012 0x295c4df472b9122 0x347a3afc0670bf2 0x1a4c35282350cf2)) (q (w 0x1dd45fc83a68cf3 0x21624ebc12509e6 0x2b546058b1b03d6 0x5449280030766) (w 0x8d425d891111e2 0x1fdc39687e891e3 0x24465c688be8fef 0x1f2400185f71229)))) (q (q (q (w 0x28444eb88f10e5a 0x1a4c35382fd0cf2 0x8d46a8833514e6 0x24440928323067e) (w 0x1b5c06486bf0d72 0x19ba191c0b70fee 0x286c21b8d4d14fa 0x1b9432885f7185e)) (q (w 0xc8c57588290f6a 0x32425d86c10d72 0x34ec0308d3c8cf3 0x1ae46a88cf50242) (w 0x32441c833f0976 0x1b5e05b86bf0fea 0xe24453875f1a01 0x2dc3fa84bb0dae))) (q (q (w 0x1afc0648839046a 0xfcc05280548daf 0xc8c33c872a8ebf 0x13dc33b43238d82) (w 0x1f7c41c81250aae 0x32425d86bf016e 0x8d43ca46778646 0x12ec19186770dae)) (q (w 0x28ac04e46778d72 0x254c38c869f056e 0x19442fb84650f2a 0x1ed433cc4f70aae) (w 0x19dc57587e51052 0x1ae425d80c90646 0x2172064c6c1016e 0x1cb4462432386da))))) (q (q (q (q (w 0x19de06486bd0977 0x34da191c323103d 0x4942ab84c1008a 0x247c27b86c1112a) (w 0x297435c80b70ff6 0x32435e8677124e 0x3ac07f878c808b 0x3260078d10816f)) (q (w 0x19de0128033080d 0x1ad418982071901 0x38407687c08d73 0x38407687a88daf) (w 0x1fde0f2830a8e57 0x18dc1eb803314ed 0x2bd453047fb96ea 0x18ac44e485d8766))) (q (q (w 0x23c63178852913b 0x169a36bc0f10dad 0xa941c14915988a 0x2dd421d87fa93af) (w 0xf456587ca8ff7 0x3b43e349e58072 0x1cb4392892a9423 0x230439188c89443)) (q (w 0x4145bc4a2b9442 0x38c07987c894bb 0x18dc2fd85b494c3 0x29f631e887094df) (w 0x2042031c03f00c5 0x151c64d4ac987c2 0x2cde1b288a895eb 0x4520d2c0a10349)))) (q (q (q (w 0xd8442f41158eb6 0x2e9e38f88c6971b 0x32ba5fcc105140d 0xdac40d4c0b8566) (w 0x2d4e5a98bd2995f 0xcba680c35d1015 0x53a67accf51a3a 0x21aa682c061035e)) (q (w 0xd9440f486b8752 0x53c0d4809c9a0f 0x6a602d80ed1a0a 0x1ea2684c35d1031) (w 0x892687c1f9040e 0x982688c7330ece 0x8c41304d1d9436 0xb4416b809c9a3f))) (q (q (w 0x275269bc1f704c2 0x12da69dc6011436 0x29a269fc47d018a 0x200a534c6a718ae) (w 0x322c4054c5786c6 0x351e38f887c9917 0x33c1b084551095 0x2c26584882d1016)) (q (w 0x2012650c6b11941 0x18ac4044d5186ca 0x355621783bc9aa7 0x202a6abc3651015) (w 0x29046454d5986da 0x2d44d34c8b9136 0x4946adc15502a6 0x17ec2014d5d8daa)))))))) (q (q (q (q (q (q (q (w 0x16145e14d5f878e 0x311662285a89787 0x33a26b0c1810969 0x11b42054ce98a5e) (w 0x359623984b29ac7 0x2aa26b3c6011ac5 0x20544df4aa981e2 0x205611a86d30be6)) (q (w 0xe9a4dfc6ad1551 0x312a4ccc99901ea 0x286c16e8121134e 0x4740aa4aa9867e) (w 0xe942554d6981c6 0x32ac02081f91906 0x3dc35a81550626 0x8246328c809ad7))) (q (q (w 0x3dc35a831303f2 0xfe033805b007e 0x319617480d50609 0x37a6b6c3651161) (w 0x310a6b7c2e705d2 0x7fc3cb4d7183d6 0xecc42847978422 0x73c2d44d7390b6)) (q (w 0x231c1af889a9aeb 0x35e601683d89aef 0x35ee01c803b0635 0x2caa691c52f1a45) (w 0xf7c5fe4d7d843e 0x87c2f185c912b2 0x2d861b58b6097fb 0x13026bfc62f0e91)))) (q (q (q (w 0xf2c2db44c18246 0x360e2978a949b03 0x30b2645cc8b10cd 0x134e26985e507c2) (w 0xc0a616ccaf10ed 0x335a472c8e503ae 0x335e13385d3008e 0x2eea6abcd571135)) (q (w 0xdac40c4bbb81aa 0x2d944334d8590ea 0x2f7606e8bdc9b0f 0x21726c4c1ed135d) (w 0x2a326c5c4df0bce 0x179c6284a8d8bb6 0x363e0f58a9c9b1b 0x1ae25ebcbd71801))) (q (q (w 0x35ac24183130412 0x321201fc0f7007e 0x179c30346b98d6a 0x1ab42408bf6990b) (w 0xbe4071831297ef 0x14602882189ad7 0x12aa10cc36b10fd 0x332e1e38a2f1996)) (q (w 0x3334399874700ad 0x333634382e705d2 0x32fa6c8c5910b69 0x28a265fc6a90a3a) (w 0x14cc5a247fb8ff6 0xa942e24d938a8e 0x365e5c087e29b2b 0x21920b2c53302c9))))) (q (q (q (q (w 0xb1459c4d999aa2 0x34766478d1c9673 0x22ba293c527153d 0x3e44174a9f971a) (w 0x18ec33a4b8d81ce 0x367601683d69b37 0x367e44b833b1081 0x27e25c0cb810ff9)) (q (w 0x67c3a649f983fe 0x28863818a209b43 0x272a3cbc2090f2d 0x30a26d1c6371292) (w 0x170a6d2c475099a 0x23ba1cfc39f0746 0xec26d3c3e9128e 0x1a5c30d43b1819e))) (q (q (w 0x36ae0fc882e9b53 0x1a742cb8cab0f19 0x3845084dad8d1e 0x29ac14485a89423) (w 0x36c629d87009b5f 0xecc2c28daf0699 0x36ce1048da29b5f 0x2726dac3eb080d)) (q (w 0x31863008a1b18c2 0x49e093815f0199 0x286c630823104c5 0x27041ee415f8c02) (w 0x36e602982489b6f 0x2e4a5c6cb8d1041 0x14ac19b4b93833a 0x4400488cc9b77)))) (q (q (q (w 0x298e2668a62919b 0x29aa6d0c19d1b41 0x184c2cd4dbd8c3a 0x28f636a8a3c9b7f) (w 0x4fa0d2c0370349 0x19fc2934dc196b2 0x19fe176831e8a4f 0x4ae020812b0139)) (q (w 0x9826e1c2e90609 0xbcc5cc4dc580c2 0x35e621f8d789733 0x2832659c6371965) (w 0x16746694a0d8c7e 0x2b363658acc99a7 0x277a263c6cb098d 0x1b3c69049df8d9e))) (q (q (w 0x35363668d4c9a43 0x27e2691c5371a45 0x3bc50849f98d66 0x2ba60228ae89423) (w 0x51a45ac0451169 0x1ac424e414785fa 0x32ae1a08caa893b 0x2a3a6b4c33d1ad1)) (q (w 0x1aac5374a8f8d8a 0x359e0328d6694df 0x49a6d2c6c51b49 0x114556412785fe) (w 0x1e5636687949b8f 0x3225a6c6d31699 0xcfc69540c985fa 0x34de0068d369a57)))))) (q (q (q (q (q (w 0x6a22efc5df1af9 0x31fc04c41a98006 0x2de35a80b68133 0x19e22f9c5f317d5) (w 0x1b3c67d46798d9a 0x17ae00185ea97d7 0xfa1d1c3a30b0d 0x1ac4665403f8682)) (q (w 0x2f563568bd48b0f 0x3472269c6c509a5 0x1a5c6d64ccb98fe 0x274e6bd89d299f7) (w 0x36ba01bc0371999 0x1b4c06445dd8bba 0x33363678d2a8193 0x2622efc6c70bbd))) (q (q (w 0x1b4c2f9409985f6 0xfe35a803e8be7 0x217258ac5e71629 0xd0467d485d89ba) (w 0x1b1e3638bfc99f7 0x315a2d0c4d10b41 0x1abc43c4bfd86ca 0x18c2024c578d56)) (q (w 0x24009878c9a3b 0x35ee27a83e89a57 0x166a4fdc33b13f5 0x31d20e5c6190396) (w 0x16922cdc33b0da6 0xec2e346198c46 0xd74457403d807a 0x81c6d54c759042)))) (q (q (q (w 0x17842ed88f29afb 0x2b7e1d98ade9b57 0x36b607982110625 0x3206033805b1901) (w 0x1f1a028c04b00a1 0x1cec08a4daf85fa 0x372601983a4822b 0x372e1e980f5094d)) (q (w 0xa5a5bec0f516f9 0x37366bc83d9087a 0xe9256ec59115b9 0x373e2528ce101d2) (w 0x2a426e8cce117a1 0x190433a4c1b9836 0x373e6e784a89ba7 0x16ca60dc10f1835))) (q (q (w 0x1e2422e4dd58c72 0x18e42db474b8e96 0x13244bf851a8f13 0x375e1758a9092ff) (w 0x2f326ecc0531671 0x2e403480250046 0x8e1e384090806 0x338425283c3148d)) (q (w 0x2e60f28c44804b 0x291e4238361100d 0x2d2a5e6cd750625 0x19ca145ca6b0516) (w 0xecc05c4c458c02 0x2e826bac5e90173 0x10c424a4ba18a42 0x14ac2de44318b4a))))) (q (q (q (q (w 0x1e261e287889bb7 0xc2a472c8e512c5 0x377e06e8ddd83d2 0x1f741b289610fcd) (w 0x1ba42958a289bc3 0x2fd65fa85b49bc7 0x26ba6cec43f1b39 0x7542d24de5839e)) (q (w 0x7565d083a30b52 0x3026f3c33b02bd 0x7743b94de980ca 0x7ac6d188aa9bd7) (w 0xdb43b98849039e 0x16a26d1c80910ca 0x119440c4ded8746 0x37be411881b103e))) (q (q (w 0xa026f8c549109d 0x286c6f442818c2e 0x1c542ad8cf88c2f 0x300c47f4cf98e2e) (w 0x27ac65e4de98892 0x27ae2ab86950d3e 0x32f64a2853d0c11 0x1c642be86551289)) (q (w 0x19c431c86029be7 0x2514156823b086e 0x14f423185050b02 0x118c29e8df28477) (w 0x194402089ea9be7 0x27ae2ab87191be6 0x1d459786170a09 0x156c4f78cf9128a)))) (q (q (q (w 0x118c38a86550e2e 0x17141f783e29beb 0x6146b043ef8b96 0x134425889e48b97) (w 0x37a62258de89ac3 0xb6e23382db1ba5 0x22ba6e9cadb1151 0x24a26fbc6e50de2)) (q (w 0x1ca4490837513de 0x27ac4104df98e5a 0x208429e89289bf7 0xdd46fd8d4a9bfb) (w 0x1ca437786ed170a 0x37ee39489211bf2 0x34aa6ffc1e10489 0x1cb46574d2b8022))) (q (q (w 0xdd4392860d13de 0x38063968876995f 0xdd4392860d13de 0x26f2657cdfb195e) (w 0x3354701c63d0a76 0x32bc6c24e0598be 0xddc63a4caf9bf6 0x31d639488970e52)) (q (w 0x32226c2cdf10e2d 0xce411e81c7001e 0x141430b8b79020a 0x2e1429e8075165e) (w 0x317c2a4864d0ca2 0x6cc23787170e2a 0x123467c8091011e 0x1d636787d90962))))))) (q (q (q (q (q (q (w 0xbcc1ba81331a96 0x1ca4410872918ea 0x32262f482448c2f 0x24bc1628dfb83c2) (w 0x8ec1b38a7b10be 0xce46cf833b042e 0xbcc18a87d90666 0x37cc2a4870917f2)) (q (w 0x1afc3ec84b1091a 0x1bbc5c2869d0d9e 0x4cc6a5823b8dda 0x1ca463a84d106ea) (w 0x185e39488210c2e 0x191c3288b2b1265 0x85c2f487150e13 0x41419983391b3e))) (q (q (w 0x1b3c18a86bf06ea 0x24bc3468c7505e6 0x29ee39486170d66 0x1afc38b8549140d) (w 0xdd430b868d14f6 0x185e63a86cf09a2 0x2eb41048b8d0625 0xbcc18a88411b3e)) (q (w 0x1ca430b887c94f7 0x14442454617995e 0x8f400781c70d52 0x2fe62148d2a9657) (w 0x31d63268e031115 0x2ac2695c3771011 0x14745924df38a76 0x222e445862f137a)))) (q (q (q (w 0x201c1b5835f1a55 0xcec5954d2b86d6 0x297417983330672 0x1c542a489bb0caa) (w 0x12c41ba848d0e2e 0x1b3c35787250c1a 0xddc6cc4b2b9a56 0x34ae65786171656)) (q (w 0x366631e85471379 0x1834380861114f9 0x37d44384e038a7e 0x1c5462f87b10c9a) (w 0x381e367848d0a7e 0x381c1a38a5d0665 0x1c5462f8e030d26 0x1b3c30687170a92))) (q (q (w 0x1c941ba8133100a 0x185c5958d2b10c6 0x185c5958e01195e 0xddc44b4617995e) (w 0x2c5e3238b1694bb 0x1ca444b8af70c2d 0x37d41a383329657 0x12d45c281050a7a)) (q (w 0x1c5462f85490c9a 0x37e423a8d4b0e2e 0xc041ba848d0266 0x13943ec8617008a) (w 0x20843948b2b0d9e 0x2bdc44b4b2b8e52 0x34ae1708304995f 0x2cae30b80db1656))))) (q (q (q (q (w 0x1ca45958adb1bed 0x2bdc4484b2b8c2e 0x2cac30689ef0c2e 0x19d26fac3750e4a) (w 0xce41a3825504a2 0x25f40604df98666 0x1c041b781b90886 0x37e434982fb1b32)) (q (w 0x12bc09d8047020a 0x1934612863d08ce 0x1c545f5855d0abe 0x36c18081330e2e) (w 0x27bc3e886cd0c2e 0xdd43928b2b0c1a 0x37e20dcc72d1bea 0x18f42318693148a))) (q (q (w 0x317c3268cd51c0a 0x223c36789110e2a 0xc041ba813315ee 0x2cac306861701b6) (w 0x249a0dcc1b90e4a 0x46409e83ef1376 0x1cec3a0875b0efa 0x1dcc01082a9054a)) (q (w 0xb9c1748a590706 0x1a1434382e305ca 0x236c3e78901060a 0x67430b80db008a) (w 0x13940dc81a3033e 0x4661ba8b2b0e4a 0xc141728365114d 0xdd408c89ef1032)))) (q (q (q (w 0x2cac306861701b6 0x9541a341198e4a 0x275a0cec3330672 0x176c2c285c515b6) (w 0x31d404f86ab1126 0x1c5462f8cf90c8e 0x172c6b087250c1a 0x185c268804508ea)) (q (w 0x26ec44a87b51112 0x211a0d1cb2b06ea 0x187431f85db18a2 0x14ac6f189bd1126) (w 0x68c3458df31116 0xdd444889bb112a 0x68e595861701b6 0x1b3c31e86fb17f1))) (q (q (w 0x33e20dcc2fb0c9a 0xd8c1404255965a 0x15840c982819272 0x1c5438b81b904aa) (w 0x94436782fb033a 0x64e4ef83471a42 0x2c040c985150501 0x1c5438b82fb1a42)) (q (w 0x2a1c45141938d9e 0x2cb431e8853120a 0x67467c834704a2 0xc0458083330672) (w 0xb84588419d8d9e 0x6e40ce8dd28373 0x4140c987150c9a 0x1b3c38b8549096a)))))) (q (q (q (q (q (w 0x12c423a804509a2 0x4cc39283010c1a 0x6742a98dd2833b 0x12c418081330326) (w 0x1c5c2a484b5020a 0x1344392860d0d9e 0x68c0cec475008a 0x185c1ba8af70e5a)) (q (w 0xcda08cc1191656 0x190c61e41a38c7a 0x14fc1b741b99382 0x19346cc8c2484a3) (w 0xa0668c893684ab 0x1ca41b1ca71126d 0xfbe08c87250707 0x46449b836515f1))) (q (q (w 0x21fc41187250e52 0xb9468c88b08887 0x110a233c937060a 0x46608c872507de) (w 0x32f4096c64d0259 0xfbe4a286090a5a 0x2fe4221c53d1691 0x321a257c7130c9a)) (q (w 0x26a433844d1890a 0x33aa2afc44308c6 0x1b344f78c5f13d6 0x110c2688b848b97) (w 0x19341c989450322 0x1b343ec87130576 0x24ca268c5cb0aae 0x15ea2eec5dd0f2a)))) (q (q (q (w 0x254a30bcb770a0a 0x375c45747cf8c02 0x214e37684ae8fa3 0xbcc63f833b0f55) (w 0x14b44298b849117 0x2b544a28cbd0c12 0x1b3c2ab85cb071e 0x1d2429cd4b0fb2)) (q (w 0x32ca11dc2f30476 0x24bc4ca8651143e 0x178c2f488f71266 0x87449948a38bda) (w 0xc940108acd0212 0x9245c3824b133e 0x4e409a83df16ae 0x154c14884b3170a))) (q (q (w 0x238c48386cf0a92 0x1f6456a809f08ea 0x1822192c6bf09ca 0xe6a257c4af0a5a) (w 0x46445184af064a 0xbcc42989210d9e 0x1f641c7894515aa 0xc943778cea864b)) (q (w 0x23dc15b85dc864b 0x32cc5828945125e 0x2e142af853d0886 0x1b6c37786ed0e16) (w 0x1f6426885cb0aae 0x177644b88af05d6 0x177446dca911241 0x352c17588210232))))) (q (q (q (q (w 0x23da2eec897115e 0x32cc582892f1bb2 0x1c2c5c2855f0a7a 0x172c2ab86ef0dda) (w 0x210446d87d909a2 0x217c1758d4b0bba 0x225c1ae8367115e 0x157e08c87291042)) (q (w 0x177631c85fb0cd9 0x110c257852d19d5 0x1f644a285570c12 0x248458186cf1a96) (w 0x254a385c7d9187e 0x236e2ec85db172e 0x15fa480cc1716b9 0x1c2414887cf0a0a))) (q (q (w 0x1d9c3a68225021a 0x1f5c24681331202 0x11d425888e3120e 0x210446d846f013e) (w 0x250a112c6bf09ca 0x1b6c2d384af0c3a 0x12be23782f10b12 0x1b4596825d0181)) (q (w 0x9bc147828d0c3a 0x236c25782250582 0xe4456a8a1b08de 0x1f646a589450476) (w 0x24bc35f8475187e 0x35f406181cf14f6 0x12c45d68b8d0626 0x22bc1b3885f0e16)))) (q (q (q (w 0x4cc41084e506ba 0xbcc18a8d9f0d9e 0x1b62af87291082 0x7841cd81390495) (w 0x141445185dd125e 0x2cbc38687110522 0x2514237853d0886 0x8ec1c78ad5064a)) (q (w 0x1b3c08c848d0266 0x11d416284e50fb2 0xbcc42989210d7e 0xd9c42f806d1a96) (w 0x1b62af87291042 0x2472112c3890661 0x60c2a7423b9b7a 0x15e04f805684bb))) (q (q (w 0x27bc618838d0259 0x155c25886f119ba 0x9be57b888e825b 0x3692146caf7100d) (w 0x155c66c428f8a92 0x32bc43e432588d2 0x1d42e58920895f 0xb946fb88af0712)) (q (w 0x194203407585c2 0x4cc03a8b108abf 0x20846a5887d095e 0x126a036c06d0e52) (w 0x179c1d98baf1392 0xd7c175880880eb 0x12be1b581191522 0x170c27a83df083d)))))))))) (q (q (q (q (q (w 0x1d42c285db1022 0xcda2e5c8070d82 0x1d9236cc6d91bc6 0x20441cd8b4b0516) (w 0x107c60b84f51b42 0x3641ef82230442 0x172c2e185c501a6 0x20742ef85850bb6)) (q (w 0x30c45d886470db2 0x20646f786cd0aae 0x183408c8133095e 0x204c3d3880d0ace) (w 0xdac40386c109ca 0x32fa145c72500da 0x2dcc40e87011292 0x2c1c16e8dda883f))) (q (q (w 0x11a45018b0309ea 0x1946da44af8c02 0xe4456a8a1b15ce 0x26f431e833718be) (w 0x2c944d0851d075a 0x222c51384af1032 0x1b3c120833b0c02 0x36ea257c46905e6)) (q (w 0x2c1c5d885cb8a76 0x1bc19b47098aae 0x18bc31e81e1058a 0x14744de8b670c3a) (w 0x206423a8b250e7a 0x2dc42f48cc10e12 0x12bc1af88011012 0x183420f80751022)))) (q (q (q (w 0x1c941b58813101a 0x1be17986cf09ca 0x29ac30e85cb0e01 0x155c5d886d9103a) (w 0x159c30688191bde 0x2c544e4849480eb 0xc4c40e81cf0766 0x107e179833b1b66)) (q (w 0x1b6440f828f1761 0x12be5b9881d1a26 0x14c2578b3916cd 0x11d420f88010bda) (w 0xdac272860d00ea 0x29e203ac6cf0e4a 0x283c19b881f0aa6 0x101a20fc61d0c7a))) (q (q (w 0x265433a83eb04b2 0x73c1038db7083e 0x1804189881d144e 0x11a4179833b1b66) (w 0x289a12cc6cf0e12 0x12be23486d90bf6 0x26f45b381e1083d 0x16844b5441f8b96)) (q (w 0xaf45b3881f0a3a 0x19c44ca87010a92 0x107c326862f1762 0x96440084af103a) (w 0x11a438488190d7e 0x1bc06780751022 0x1b41b5860d091a 0x1be14586cf0e4a))))) (q (q (q (w 0x306a03ac18b0725 0x18bc48242598d92 0x107e1b5806c8517 0x107c257c72d1035) (w 0x25142be406f80de 0x21d220fc6550cc2 0x154c20f8d4d1522 0x1ec46cc862f10e2)) (q (w 0x2194175853f137a 0x201408c886306ca 0x2fb22d0c06f00da 0x18bc4388553083e) (w 0x14fc4de87b11b32 0x201403685a10d9e 0x15744bf441f80de 0x107c70045a1890a))) (q (q (w 0xb94440406f80de 0x331448d441f85c6 0x368c5f38aee8b97 0xc04392877315b6) (w 0x1b8437185268db3 0x14fc36c806e8a4f 0x1c26036836d06ca 0x20245fe81eb16e5)) (w 0x14743b98adb137a 0x36c03684e51532 0x384c70900de 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,468400752277372933),(17,574473397201542202150809305240),(18,604185469449262325870014120137),(27,137488699468181013729531797458985488031748),(30,531481937547378695),(31,65289853472984818926297241),(34,974901),(40,1582208708279871308746537518120969),(42,9740061028098951421956),(43,9740533932449715003396),(47,8449545644995675234437),(49,905319193217540233),(52,756688309946753156),(53,900812294115631236),(54,9408974518844092063769),(55,9408938402634556407833),(58,860289795624386721),(63,300845505733192607123278528083850012336273),(69,14942214005766452543494),(76,74355837817346209709605008),(77,4353679326865300561939),(78,95668115996806),(82,3837319124235667931153),(91,619044376439724661944037318790),(92,3837377677628094717993),(100,8523359633541422145688),(101,77076917049169904617586839),(111,207993875130454222513822023684),(131,531454995149824019),(132,1764762774112797123438590556241924),(138,1338772741642229448518014897012740),(139,10256777031044749778962),(140,46733606772761),(141,66195256380948201331654803),(147,7748456757111532191891),(148,999917328065290387),(149,968374536876777616),(150,77077323003651861807284381),(151,963857191877664914),(152,963870386419851410),(163,8523251546599267180693),(166,70124191552762045392953493),(175,60755311661705892692476038),(178,9335052420825262547101),(199,982944340424173133789904551940),(201,347130056165856227377730769459305816178814),(206,42374274285746444148284704500843192345),(208,3579064689608527872017),(209,1139541013557887132),(210,29017097570010325697363977),(212,55617007930405251917725829),(220,76473782561668018007220429),(221,70126220906306276448059542),(229,126459139874987),(234,11419141317886702109080378855371554576453769150468),(243,31435797948646747076198405),(249,11419197076555677939049360733958707010131013451780),(268,1144053404110143540),(269,14462814860124271362078),(274,77078097640791172657332390),(275,10847144907794660253730),(276,2068969203979851894350259825983492),(285,71637267491291341035053129),(286,1035923583082487970),(287,1035927981531652258),(296,9335065932721710071980),(298,631425893596722156934989586528),(300,3247018808627530489881),(302,12913288357932669026327),(310,995364242830393397),(311,7896026165964574203929),(313,2150098839976533167854894152990724),(316,129208119943341),(320,139650527117436),(325,139104127500388),(326,819740899793084441),(327,1004359347591618633),(328,8227779330014840504342),(330,75566940623002805772632227),(335,4353900032388126613551),(344,9372008967614943248592),(359,14905257468874591666192),(365,127557107556497),(374,14499438109751106387972),(376,4501537034272000925731),(396,2109588495269298967992738181750792),(397,34088551759894),(401,139103656788012),(402,1148541614467653792),(407,855785096552431766),(411,128657491853468),(426,139104127500352),(428,1148555358832754760),(433,139650124464252),(449,139650124464193),(450,9076640358562769789097),(462,2150185509078721673959301611405318),(463,531485236149411907),(464,262469585527588075253608267780),(465,250093812170447533423001124868),(466,887298196832829572),(467,109412279795844),(468,950348591616016516),(469,1022406185653944452),(472,368943612318593516847716016210),(475,3837377684774920298501),(478,207996898847158477818741964804),(479,15052993565896005427204),(480,11953940565911115702276),(490,1026937276964864197),(491,954875284611965060),(492,1026932878649892996),(493,1026937276696404100),(494,1026937276964839556),(497,179226167279687),(499,14362935495),(500,15436677319),(501,15436792007),(503,347127729509823168305958626104857093783638),(509,73752592523266994701131924),(510,1053962173263577112),(511,74357535088955371766227094),(522,269902968788186869195566759980),(523,572013781484757033),(524,923326993851793540),(527,102266795630643),(528,9076798001593970114583),(529,986377388634980484),(530,1058434982672908420),(532,128657491853447),(536,257522057164262568514707628100),(538,8560284664479895593158),(539,130857454641328),(545,1013431975707672733),(551,1008921229187940496),(552,74357719596934553090203814),(553,3726571092053426774041),(554,29140078370836),(557,31435650374687562141933576),(558,1513262256791060496),(562,1148555359436939479),(563,1143983582906589204),(568,1139531116543770772),(581,981902380739747986),(584,3837377677628765667349),(587,3394597273064513642521),(590,8560320693827207323812),(595,990910679573102740),(599,15033663553),(605,15435874401),(608,8191327264457341788313),(611,140203505017022),(616,5172638446277141518888777635045500),(617,31133418946813199529615398),(625,3726625153942532038681),(628,3578997148809330630676),(649,74357940935343790536409266),(659,2515323353119938016674011127701524),(673,128657693253756),(677,4353868500592994476102),(679,12913288357932669026334),(687,70125372288515545213771921),(688,1008928926708973726),(689,1144037465621479582),(690,1144036915530088606),(707,571997517122971441599870042246),(717,8523220020303370723478),(720,5172633493307874108342654270357656),(721,9076798002144061104275),(725,544758907138806078456575311908),(731,1062977070777794724),(734,70125851980432551737630896),(741,67707741537262434251087897),(744,1071984270166769830),(746,1143998427992055934),(750,1071982619355881673),(751,495452590638030889),(757,534847829968333896031388483717),(761,69823915515782244624154758),(771,499958389490360388),(772,1013431976714305681),(774,139105066270805),(779,68010268698601198112211096),(780,4612154448320548937796),(788,2028404381750012634529708617285636),(789,3959857172),(804,1648386740300103726),(813,4295442476),(814,1144045712696983726),(827,8560226109437932511365),(828,77077544409622788701364358),(831,973056536625236998775969464324),(860,64383085249239957564981382),(865,69822948237350),(867,67103352950386161659338793),(875,729669461565677652),(876,5132006769239334080648253257719833),(889,8412670106915603628073),(890,138002401026172),(900,9408938479601712635929),(908,140203706269886),(909,62870636635070971071570060),(917,7895936133009253769302),(919,74356870862036485904154771),(920,14352044320389790793794),(921,14499438098204019703812),(922,55528894382121),(923,4058752127206357917737),(924,11073396786),(925,14794586003383372529668),(926,396363501956341780),(927,14610172612439680614406),(928,15089733908562725355524),(929,15089787958356128956422),(932,1053962173800874068),(933,237708971168674583382570696710),(934,14462598659850004201478),(935,14499618272979467206722),(936,2555776748051376657561661292544006),(937,3252551),(938,1049448671051579432),(939,1004400035360940166),(943,5354813653491273922465216791248900),(949,140204578537635),(951,463904850439495721),(953,46732801245209),(954,968391031162069145),(957,89070240825423),(959,486445941139087396),(960,900808995714924616),(961,14610298737421724516418),(962,3837138964855463813125),(963,15053020595190753755202),(964,1044961021390299300),(966,619044377583409274917980520580),(969,774708206148550700),(970,9408879932815281823910),(971,1031423831544315944),(972,13540261456164526620678),(974,1144003375592931454),(975,1026909785281298532),(976,89070912028804),(980,963859390498111574),(987,837765198806908986),(990,126456052408487),(992,954852191243370580),(994,1139532766214004890),(995,810737003167514676),(996,89070240825408),(999,1071980419862569105),(1000,76169189383011244670640153),(1014,729666712316706840),(1019,55528894308372),(1021,76473782561667468117049544),(1031,819744202422255670),(1034,69823915515782244624121992),(1047,1134996176338190460),(1050,1053962173263708200),(1055,8634058123378244501636),(1063,423386199433338905),(1070,31435797989182994966454308),(1077,604181237950387018668943917188),(1080,1053962173263806516),(1090,40878588658345829868817308748528033828),(1102,6862918458832794853396),(1114,34088551882774),(1117,7932955736791659724953),(1126,1053962173263970376),(1128,990909029164671124),(1130,8707894651364685938852),(1132,815240603533221972),(1134,62870636635070970534658181),(1136,9003078578194030895252),(1138,119988322805685195720671236),(1139,8449599696438547857609),(1141,463904850171019305),(1144,139104127500332),(1146,126457260343401),(1150,139102449475668),(1154,1139541013557887076),(1156,3837386664484639416328),(1158,463904850170945558),(1162,3984965149811403989028),(1167,15436791927),(1181,619044377030187124733630783666),(1182,55528894382125),(1183,8523224525002375504008),(1184,7379512873936181411912),(1186,1013405584475791494),(1187,8191327264457341984921),(1189,29140413947945),(1190,9408699765738094035100),(1191,13422796872),(1192,16913072200),(1193,1071984269763879057),(1194,1139548160517742805),(1195,2150158270771006118228631549427716),(1196,4058752127205888016406),(1197,109963310071866),(1198,3691421716),(1199,9076798003793328914582),(1200,3959857188),(1201,14647012050793696116740),(1202,9408740302525538148403),(1203,35667112131297494144983062),(1204,3984965149814423920681),(1205,486445391383207977),(1206,604186980938614244832480403494),(1207,1013405584475758726),(1208,9003002018649833939091),(1209,9076798002144061595846),(1210,117661167190105),(1211,1148547661311639727),(1212,35667370430758769427669033),(1213,75566055071195379099230367),(1214,97318390186118),(1216,3246955742287815188500),(1217,9076770979996407218326),(1218,138548666179608),(1219,73752777004220180549836948),(1220,609131183648982553635815882898),(1221,2150158270771006118235229424582662),(1222,134702322122836),(1223,833265447134036008),(1224,7859114700806403817619),(1225,567045152502920110435027959940),(1226,1148547662855545033),(1227,833258850064269364),(1228,4320650957624447180485462869581960),(1229,97318120980524),(1230,9408839395470833500310),(1232,47834460618772),(1233,9003002020299303198868),(1234,4706083584322330994628697533776004),(1235,74355727132375418508853392),(1236,105015240040582),(1237,30240126828564),(1238,574469467638996418572978274436),(1239,56631627382820),(1240,9076626847213192241302),(1241,609123930057148854766536884358),(1242,8523368657784919367830),(1243,67103352950441143751065734),(1244,292766415063482400),(1245,140204712976574),(1246,1148557009576886492),(1247,9335025395928627650713),(1249,9408668240540568117398),(1250,68010194893607202471477392),(1251,1139538263033618601),(1253,1139536614974103716),(1254,16912228416),(1255,70126146975197199200444552),(1256,8560118008751278309512),(1257,17115575208504905251150354186911219716),(1258,8560118009301034098824),(1260,860289793879400594),(1261,3136275277845557878804),(1262,6899911046515867852950),(1263,1148520721666203798),(1264,1022374296796299300),(1265,17046929473),(1266,963835197349601287),(1267,2064481),(1268,1139528917520195737),(1270,1143949493952536631),(1271,1148555359034204350),(1272,29139474128901),(1273,139104126533696),(1274,1148522920890466438),(1275,73752924434039987816964244),(1276,1062977070777671843),(1277,64986773391292577327947926),(1278,8560320691627378450601),(1279,8707908163813708046537),(1280,69822948237334),(1281,1148545462288375977),(1282,454910296507981849),(1283,4353854988144777797654),(1284,1144024266716463193),(1285,14124386227962115924295612256487645190),(1286,130306759041148),(1287,59380540940324),(1288,729669461565677620),(1289,77078245412911491317088390),(1290,77078097843478997297979561),(1291,8449581680390569140357),(1292,1099007517265797316),(1293,97318121750662),(1294,9003002020299303198916),(1295,9408965512754617917659),(1296,15033425985),(1297,1108014716520554694),(1298,1139541563380924624),(1299,1148557008972873936),(1300,139105000005852),(1301,2080992),(1302,8560320698775009304709),(1303,1040457422299799716),(1304,1148548761762881719),(1305,73752924596188818204934349),(1306,604184865318429923084078465157),(1307,3800484178484351311913),(1308,100063477383175),(1309,1040457422434017446),(1310,7932928714643804045465),(1311,47152018080079915230937104),(1312,32439150157865),(1313,4612172464368527310884),(1315,102816551452716),(1316,119859250946199),(1317,128655344099495),(1318,1062963874759049385),(1319,16980598910),(1320,9371972879432282423341),(1321,887259710033141780),(1322,1144053404110143532),(1323,11073445941),(1325,73753182900152593737392292),(1326,9297978736455878959163),(1327,74355727132375418844422291),(1328,815240603264786496),(1329,454911396825079828),(1330,31435797948646748888268820),(1331,752158315597078564),(1332,7969961814379738636420),(1333,486445391383535689),(1334,414379550068875332),(1335,1139536614974365860),(1337,968375087236694163),(1338,463906499706937385),(1339,1099008066954502308),(1342,9335119983066211582004),(1343,1053944579265757355),(1344,1004422576154566802),(1345,55529297059881),(1346,7268485587786221010952),(1347,55529297059885),(1348,73752592523266994364391474),(1349,73752592523266994364440629),(1350,531485236082286662),(1351,463926292795432998),(1352,391847256133091353),(1353,74356833941526190025367704),(1354,1053968221517553861),(1355,752158315597078536),(1357,1582191373794443236556237485244420),(1358,3691421732),(1359,1134993426082119724),(1360,255045572327589054522597621764),(1361,9261121310098747441318),(1362,31435650374687562276347921),(1363,1148547663124029610),(1364,4990007607910206294059358627102854),(1365,9113790571682373214404),(1366,531454996156563478),(1367,1067482319874031792),(1368,139104798605517),(1369,77078245471474781429055651),(1370,1148545463832297670),(1371,7342335617775384059986),(1372,5571448183400665071686),(1373,887259710033141842),(1374,14351864145614343290884),(1375,905324691513983121),(1376,999868390804242486),(1377,30240126902313),(1378,140203236565190),(1379,579421832369809290518511001762),(1380,900805694293991495),(1381,4353827965997123420182),(1382,1148547113099509926),(1383,1026913077574344741),(1384,5571448186699267104850),(1385,130855642439825),(1386,1148522920622030982),(1387,55617339931263982684496008),(1388,9999654948),(1389,46733204037657),(1390,1099007517265797284),(1391,454914145738465353),(1392,55529028624425),(1393,7895963123816195350581),(1394,1148547111555825837),(1396,34088551882790),(1397,14362787959),(1398,463904850171043881),(1399,1026915284315185189),(1400,7969822190145161560087),(1401,1044961020786090153),(1402,76776124651994073097543806),(1403,46732935602201),(1405,8412471985915394564120),(1406,140203504656567),(1407,65289410679062857581273236),(1411,1148541614803312841),(1412,756686655309914132),(1413,125357748199465),(1414,3984965149811403948052),(1415,8449410519962276364451),(1416,46732801359897),(1417,4989943235632810845048863850692758),(1418,486444290798067748),(1419,9408965512751395758175),(1420,3837386668332527419400),(1421,6789181034780523896965),(1422,1112518865702125732),(1423,4353823444802960932889),(1424,14647012061240600199174),(1425,4353854987594887520281),(1426,50583374045204),(1427,8781695141208057897161),(1428,9408852908468806017184),(1431,1013430876934242449),(1432,1130524467246309524),(1433,117659959255191),(1434,15033409632),(1435,1139533861563924538),(1437,604184865318429938479321612420),(1438,3837170490052855488520),(1439,8560118005452542083217),(1440,139104126533676),(1441,123314344747336099095494722),(1442,128657491853376),(1443,486445391383273513),(1445,463926292661215268),(1446,77077544224957612397109392),(1447,139103657435238),(1448,8412679162495584509989),(1449,4990042272649342409390900605296790),(1450,680091923922452488),(1452,9076653868811559428119),(1453,9003074084491283243209),(1455,427891998285537300),(1456,139098757431340),(1457,48384216424468),(1458,16980025408),(1459,16980025388),(1460,4353900032386247475235),(1461,3837251552646923583513),(1462,138550679445558),(1463,139098421821464),(1465,139104126992484),(1466,139103724937412),(1468,51682885672982),(1469,1139541009933041716),(1470,8117540287063193231493),(1471,139105066909760),(1472,99516003876888),(1473,9335007363379719790633),(1474,1135035763589218428),(1475,468400752277348360),(1476,1135041808419487844),(1477,1010196249772833259991398309908),(1479,604186074244249558057103949956),(1480,9003074083389556687011),(1481,119686534126683053747281926),(1482,65965048824849939653355528919397318662),(1484,99517815881782),(1485,31435318297265438485454873),(1486,116561655046169),(1487,31435318265738591692202009),(1488,562999987106652228),(1489,3246847647099859902472),(1490,75566645439072129009442989),(1491,16912474176),(1492,1071983718397567139),(1493,17047715966),(1494,74356833937021490886369432),(1496,140204243247326),(1497,292185285143085369019565654038),(1498,3136275277845490769940),(1499,486447590608248900),(1500,499956736397221924),(1501,396363501016621075),(1502,1062977070777917636),(1503,990910679573102613),(1504,32644834507276465109377092),(1505,563006585048506409),(1506,5172633493304110454576081011466310),(1507,9408965512754416304303),(1508,1022435876964696212),(1509,77078097811945552831226054),(1510,4949363559935925648426429181608004),(1511,887309743919513732),(1512,544758907139085341769740632196),(1513,9076622342513851834518),(1514,626473226154834541713504747720),(1515,4949472510447811757483962417119432),(1516,604183656060523895077528502472),(1517,4381515518200931344485162485579785),(1518,454910295165779973),(1519,8707854107422362206348),(1520,212947450041573385342862540804),(1521,1148555360443162791),(1522,160627567726412864958653021312499385942020),(1523,139103590645886),(1524,9003002018649834152084),(1525,9408965495708496035974),(1526,1148557009711120606),(1527,1144036915530088609),(1528,11990680904179520684036),(1529,35667370430758769427931209),(1530,604186074354943536047022768328),(1531,1139531116745236628),(1532,75566940623005555088785586),(1533,33249297426088779860983830),(1534,16980074540),(1535,5054876298941544603718),(1536,9003002018649968648388),(1537,4353854988144777797702),(1538,609131789255712101706524459157),(1539,995412074270556213),(1540,54429986775078),(1541,126455314186407),(1542,11074183221),(1543,3984965149812410720297),(1544,12961311729172318836749695477174288388),(1545,9076626847213796245527),(1546,9113790569483148492948),(1548,3800421139085892444185),(1550,9002835366218879410324),(1551,3800421132487614578713),(1552,29140413898787),(1553,1071986469189820585),(1554,1053965472738410592),(1555,4612172457770585071684),(1556,35667112131297494145056841),(1557,12483272762),(1558,139103254085684),(1559,140204511649951),(1560,1148555359906701527),(1561,725127920196173844),(1562,7342335617775384059989),(1563,1108014716520554662),(1564,129208120172745),(1565,9335115478367811158212),(1567,9408668240540568248489),(1568,982954919004746136508650536964),(1569,468429891147571236),(1570,1071971074013790377),(1571,7969822189595405746312),(1572,8523220017553987543176),(1573,65288746528717261757423752),(1574,1035945572240908312),(1575,64382716314359581811826824),(1576,486445941139087405),(1577,563005483657895981),(1578,332154474455812797205619935741225945235608),(1579,139104663404596),(1580,1026937276964839561),(1581,7969822190145161576581),(1582,1108014716453175462),(1583,1148553160010981566),(1584,60755311621173496046141574),(1585,70125113957525223174865049),(1586,5704687635),(1587,1148555360443285679),(1588,1139540462795399294),(1589,100617327509568),(1590,1067478470241067140),(1591,1044949476518174896),(1592,70126146975193350909526149),(1593,8449514110450958409861),(1595,70124486732196270763475077),(1596,8560118007651766509701),(1597,8560118009301034123397),(1598,463901001746030614),(1600,4949472509238775234862699766775945),(1601,7785341243557791547526),(1602,499958389288804420),(1604,454889953395261476),(1605,1139512972386238505),(1606,1148553160883134647),(1607,9076626847213796245663),(1608,4949472510447701054496573549084804),(1609,9076870068535265927331),(1610,1148553160883527870),(1611,1040457421293019305),(1612,1112518865903722660),(1613,1144042962843959422),(1614,74357571995958167096451285),(1615,3800421132487614603289),(1616,8449581680390569533588),(1617,941344691298836612),(1618,900812295256481924),(1619,4381530368342877960579801465110664),(1620,73751264213560905203613829),(1621,9002826357370692771973),(1622,74659729681894429093560452),(1624,1112518866104737967),(1625,130307497607292),(1626,9371972910221762240575),(1627,55528894341140),(1628,486444290798067732),(1629,1148547112965374128),(1630,68010268631025209777987718),(1633,38387195193896963911598121),(1634,391847256133115929),(1635,1026937274548166740),(1636,1031445275377049801),(1637,609122116668419432823647404168),(1638,9408663734191557648528),(1639,139103926198485),(1640,8449599696438547783828),(1641,130307496837164),(1642,1053962173935091798),(1643,2743307479841811935775876164741025327001182276),(1645,995403825450491986),(1647,1148544913740734662),(1648,9003002018649834406021),(1649,75566940623001156840734867),(1650,126456051982400),(1651,8449622213886928822429),(1652,1139539363417989184),(1654,9408947490659057287334),(1655,3246910701343672049672),(1656,1144053408405110880),(1657,1139532215987470420),(1658,57430765657765662059315344),(1659,1148547662855405769),(1660,77078245480478680806457478),(1661,571996911368631905544590999686),(1662,1108004270019068039),(1663,1148544911861424294),(1664,12550840384),(1665,1139537714687418569),(1666,55616823408919120069165201),(1667,139103657484390),(1668,117660295012438),(1669,138549739921448),(1670,16912810024),(1671,7896021708000048857174),(1672,1338772745269375909803418336673796),(1674,6641530511650326749316),(1675,139654956302380),(1677,604185469892033728732838142116),(1678,534852968530387177594783252633),(1679,55617340003333672759754888),(1680,1148520721598955670),(1681,1139539363417989216),(1682,140203706007647),(1683,77078097856988695796269234),(1684,140195182403647),(1685,12012920852),(1686,138552692867137),(1687,9408970009756571443397),(1688,1148557008704413910),(1689,1071986469257224337),(1690,130857723297937),(1691,55616971036922052972101768),(1692,631423777496863933121885970598),(1693,60755311598652198971572358),(1694,69822255308815611099938950),(1695,4353827965996116385811),(1696,76170960725379559961370748),(1697,1053967671761666148),(1698,4381532844222661455497714086346886),(1699,138550545735732),(1700,8523156962210663760006),(1701,16913268801),(1702,140203706245335),(1703,8707894651364685750405),(1704,139100771745844),(1705,102265050800148),(1706,269896318663066720822047588356),(1707,16979066938),(1708,16979959872),(1709,609131788111892360949530804372),(1710,65289927187904619238072468),(1711,8449581680390435315910),(1713,8560262138234951311496),(1714,7785057475544413298758),(1715,972888033719558289),(1716,7969817698090406273160),(1717,9002839869818506780819),(1718,1144053404110143546),(1719,207993875831552096154192756740),(1720,468429891147571245),(1721,8412616112100734443564),(1722,454910296507981865),(1723,99514124337210),(1724,125357748953229),(1725,1035951623917723847),(1726,9297974257601974780028),(1727,9335119974269716103252),(1728,8707908163812029923461),(1729,9335106469518751998149),(1730,631424986975923670550732791833),(1731,16979066932),(1732,463926291520135173),(1733,3726679202636424093732),(1734,486444289992597549),(1735,55529028624429),(1736,9003074086690508021924),(1737,1139539363417530432),(1738,35667370430758769427734575),(1739,139098421887000),(1741,1044961021591421101),(1742,116561655931021),(1743,9297992278594801811496),(1744,118477608307068424572575750),(1746,463922444504834121),(1747,569519521424157798756376035400),(1748,9224484556820459643050),(1749,125357748199527),(1750,73752924434039987816833157),(1751,6752319077326712242228),(1752,9335178535360133865677),(1756,3837251556495415623705),(1759,1067479570826682530),(1760,4989943235028163053393220659781640),(1761,3556933651),(1762,55617081717386495296479377),(1763,30240126844950),(1764,887299847174111366),(1765,8449599696438547390597),(1766,564561111473924030507882152068),(1767,604181238061297200778131513478),(1768,604181238061297200779406622854),(1770,9003056068993060806852),(1771,391847256401567769),(1772,3726571101399275610137),(1774,29140078198789),(1775,46732801318917),(1776,1139494272165511192),(1777,139103590686939),(1778,90716622331972),(1779,60755274759210546018631814),(1780,963835197349601359),(1781,382835108404863001),(1782,17282012691426659095524608977703845892),(1784,1004350551364132889),(1787,140204577882170),(1788,4990057133068006830747202719252630),(1789,454889953663721510),(1790,1135028615890567264),(1791,3837377657285250457638),(1792,123157382438964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2e56d872d1151 0x1c24037806d06ca 0x130a036c709095e 0x18f46d8406f9af6) (w 0x13241ff83e8895f 0x1be03784c887ff 0x1c263678ad519f1 0x21da386c2bd0735)) (q (w 0x27d22e5c8910b96 0x13443ec812d197a 0x27bc32a87291042 0x1abc34685571862) (w 0x1b43578d4b00da 0x18242968d42825b 0x1f544a28beb0886 0x30c432a8557103a))) (q (q (w 0x32f46a0857c8887 0x195423788210366 0x155c61887091762 0x1a343458d4b0fb2) (w 0x1b43578729025a 0x1a44345806e825b 0x251429f860880df 0x224a268c87d100a)) (q (w 0x22ba304c8970d56 0x1aac221476595b6 0x2ec430483890eca 0x155c346868b0e2e) (w 0x2741f7828c8887 0x7bc01b428d8caa 0x1fdc5888773027a 0x11427285db073e)))) (q (q (q (w 0x2b6c45643ef81b6 0x110c146838907de 0x27404f84d1116a 0x19540ca81050082) (w 0x30c438b806f0c8e 0x1a2c08c855708ca 0x4b4258806d0d1a 0x4b4700406f8e52)) (q (w 0xdb440d412d80de 0x24943b981eb10b2 0x1b439489290d56 0x1be096872d00de) (w 0x422096c3890e15 0x8765c38249043a 0x1a4c25a8b590b89 0x1c542a486470d16))) (q (q (w 0xa36346868b0e2e 0xfbe43a86af1241 0x110e62b8b8910f9 0x2c9428e8c330c2d) (w 0x12340998b230a92 0x4fa268c10f09ca 0x22bc6d089f500ae 0x306417582230e8e)) (q (w 0x2a4418d890d0cfe 0x241c3eb84e50232 0x15e08787d911c6 0x24cc32882910e25) (w 0x361426880d900ae 0x2bac2728897021e 0x375c432405788ea 0x1abc43181191aa2))))) (q (q (q (q (w 0xfbc346868b00ae 0x15e037806d0e52 0x172c268c6af1a95 0x15a2e5c72d0232) (w 0x1b403785cb04de 0x85c55f882884df 0x161444385c50fee 0x191c44a8a630bb6)) (q (w 0x1a2c38a89bb19f2 0xc041a280db0d1a 0x1ed444b86090266 0x46402b826f198a) (w 0x2bac03685cb0e52 0xe34630467f80de 0x25940e788290716 0x1dcc3fb8a63083e))) (q (q (w 0xc041a280db1622 0x1ed439486090266 0x172c02b826f198a 0x19fc08c806d00de) (w 0x1b439483ee80af 0x1ca4221426f80de 0x4e410e441f80da 0x1f3c14f88410736)) (q (w 0x185c14887110212 0x2084293894505e2 0x22bc47b8709013e 0x46424681330fb2) (w 0x37a4394872d0d1a 0xa341c4838f00de 0x2d8c02b84750b0a 0xeec592851d14c6)))) (q (q (q (w 0x1b427285db1342 0x2e2c17845278d7e 0x43414f87430212 0x11d408c813b0736) (w 0x209a09dcb630b0a 0x281c3e78139043a 0xe6430b85490e22 0x1c2404f813b0336)) (q (w 0x1abc3d8886d10ca 0x298c28e83bb0a4e 0x4cc5b18b251342 0x27946f4868d091a) (w 0x1614146838900de 0x11d4272841f0bb6 0x15c036826f0d7e 0x17140df89ae8277))) (q (q (w 0x1b8c3a786490772 0x1d34178879b0dc2 0x11d408681090e86 0x4262c285db0d7e) (w 0x2ec430b8cbd1a81 0xe6a178c7d9128a 0x42609a8109053e 0x1c2404f82f10522)) (q (w 0x238c3ec88af1042 0x464392848d0266 0x37a4394868d0d16 0xe241c7806f13ca) (w 0x13942ed8585051a 0x15c03686bf08ea 0x42450342f181b2 0x251404f86170a92)))))) (q (q (q (q (q (w 0x219440287090a7e 0xbc435787b110d2 0xe3c1c4813b01b2 0x16141468de913ca) (w 0x1c9424681330bb6 0x1bc036868d0232 0x1afc23a805709ca 0x21ea06cc41f04de)) (q (w 0x23da084c9330d5e 0x300c53183df19be 0x152435f868f0d5e 0x1a2c34686510e26) (w 0xf7c66f886c8277 0x1a3c09d8c0314c6 0x194438985490d7e 0x217a09dc68b0d1a))) (q (q (w 0x284c50688f71bb2 0x166c38688410ce2 0x11bc1488105026a 0x1a4c35787d90e12) (w 0xe3c38985530d7e 0x1a2c34686510e2a 0x141461a8cde8523 0x1c2429f8945165e)) (q (w 0xa443d8887d100a 0x1c542a4838f0276 0x36408486510e26 0x46424681330e52) (w 0x1b4346868b0d1e 0x11d402b84e500de 0x36620f826f0d7e 0x1b406c84d110ed)))) (q (q (q (w 0x2d540c940d98e5a 0x7bc45380370712 0x2c443b98adb0fee 0xc0427287250266) (w 0x1c2404f88d701b6 0x246c3e6868d00ae 0x1aac48e80d90e5a 0x1bc03687291242)) (q (w 0x15245688df8806f 0x4cc62f87171966 0x114272868b0d26 0x123435b803708ea) (w 0x1c2423780d90602 0x1a3402b87290fb2 0xe243b2406f80da 0x1ca406c805700de))) (q (q (w 0x364396819c80df 0x22aa084c057006e 0x1aac084838915b6 0x36402b806d00de) (w 0x2494355892880df 0x1ca4396806d00de 0x1cb40ce805680df 0x1bc2ce86b7006e)) (q (w 0x1b406c8301091a 0xdb429f86d88213 0x12342ce86b71012 0x1bc08483890602) (w 0x2b6c036805701b2 0x4b4146410981b2 0x15c27285db0b0a 0x1bc01b8475008a))))) (q (q (q (q (w 0xde084806d01b2 0xdc493812d1375 0x1bc2ce86b70212 0xc0402b806d091a) (w 0xe0c01bc0d90e5a 0x1ca423340578e4a 0xdc02b887f01b6 0x80c01a40378e4a)) (q (w 0x124c6f6405780b2 0x310202cc5230a3e 0x13bc5e5406d83de 0x3660df862880df) (w 0x98a084c6e51451 0x16445fc411983f6 0x8d467f412d8d4a 0x64e54a8dd48277))) (q (q (w 0x2ca20cec60113f9 0xbfc39741bf89de 0xa3631a8d9084df 0x1a9417f8a2d0845) (w 0xbc631c86748523 0xfa42378d490f29 0x6fc58385770312 0x33f40378bb1193a)) (q (w 0x155c23f899d0d9a 0xddc548406f89de 0x19221c1c2eb037f 0x33ba1ccc44d0f32) (w 0x794125417f82fe 0xf842f085c68777 0x6d4515441f8d7e 0x124e2fe826a88cf)))) (q (q (q (w 0x4ba268c6ef0a35 0x8441d3412f8312 0x32a228fca2f03fe 0x217a291c2f30676) (w 0x7fc1d445278e52 0x24cc39488c48b97 0x349c69786a88c13 0x8442e54617895a)) (q (w 0x19261198d388b97 0x20b233fc6510bad 0x1b66461884b03c2 0x19fa384cca702a9) (w 0x17dc55a467f8d96 0x37402c885c8e17 0x13742f38a6501aa 0x17dc50a40d58766))) (q (q (w 0x17f46cd44dd8d9e 0x1cbe1168d368e1b 0x202a3b2c4ef1801 0x1b2c676479581fa) (w 0x1e5460688668f33 0xd5c15a827e8f2b 0x2a9c26381c30f37 0x12b43ca85ba8f9b)) (q (w 0x1b9c5bf8ce90c86 0x1f3e355869d0d3e 0x2b523fbc6e51455 0x207e3678331157e) (w 0x214e179833b13ed 0x287a42ec55317d9 0x1b3c11248698dde 0x21de24083fc844b))))))) (q (q (q (q (q (q (w 0x16aa445c5e70efd 0xc2c18180cf0d0a 0x224614181cc8b57 0x12e244ac46d0ce5) (w 0x43c12c8bfb1a52 0x236e2f28db89147 0x259a480c9611135 0x194464649118a92)) (q (w 0x24e636f86889237 0x250e38a82b50c35 0x251618182e51aad 0x2fdc353869917f1) (w 0x25263568173130e 0x24c40678cb710fd 0x15dc2a988611452 0x293c4aa863f08d2))) (q (q (w 0x24d24b3c4fb0a6e 0x57c064884312d6 0x3dc18683111ba2 0x16040c686ad12ce) (w 0x24c43ed84810c3a 0x154c43085511452 0x18fc29b84690aee 0x32627d8a4f12aa)) (q (w 0x2441628c611085 0x23244e288b11372 0x3dc1af830d0622 0x18bc4a4819b031a) (w 0x1f6c3568581095e 0x293c4aa863f10c2 0x15dc2a980c91132 0x252627d853708d2)))) (q (q (q (w 0x21fc4b3c1eb1355 0x218406488991292 0x15dc51485531262 0x14dc23489550c7e) (w 0x32606784fb149e 0x441d283a90949 0x226621480130012 0x18bc44c80c917ed)) (q (w 0x293c3568955095e 0x230a064c53709f6 0x226641688c512d6 0x20fa4a4c6ed178d) (w 0x2aaa41fc3c90786 0x7fc5c749558d16 0x60408b497f800e 0x18620c0c321063a))) (q (q (w 0x11f423d83a1073a 0x1ccc02583f4873b 0x2a944c5874d08b2 0x121c08f84c488b3) (w 0xb421f83dc8c33 0x261e28a8a808e9b 0x5524c5c5ff1b01 0x4943ba89b11332)) (q (w 0x19c279833f0daa 0x267e2c78a5a9333 0x17e603385f904cd 0x370a4d5c6250efd) (w 0xb9c18140d181a2 0x44422c49c183a6 0x162c60483210552 0x17242a686850b1a))))) (q (q (q (q (w 0xf84269841f0a96 0x11662f686bf043e 0x19ba269c5fb13fd 0x228a2a5c5f50c96) (w 0x153635e85e107c2 0x22451c52918a9 0x33324e2c62d0c72 0xcfc08e82ff1a0a)) (q (w 0x8b46e28ccc9393 0xcca4ebc33f05fa 0xbcc007811d16a6 0x1c9449a49e5867a) (w 0x12b447083d8926b 0x24ce394893291c3 0x2b5a304cb4f0c11 0x1b7c37c49eb81c6))) (q (q (w 0x13ec6af49ef8c4a 0x189458a49f788d2 0x24b6543892c93fb 0xd4a509c0d71bb9) (w 0x13cc2544a1585ca 0x8b408c4a1f88fe 0x28ae02d8c708233 0x26f2516c06d0f05)) (q (w 0x18dc496425184a2 0x182443d88ad0646 0x249c1288934948b 0xc8c14386090976) (w 0x249e3928a4e8977 0xc8c49686ab0975 0x2914304887b115a 0x2452191c9331a0e)))) (q (q (q (w 0xc8c46244bb8bd2 0x18261b287a08647 0x1f241b287210fb1 0x1e84006800b0006) (w 0x1f6c006800b0006 0x1ed402080431a42 0x24c04680950f6e 0x1eec39487d88e43)) (q (w 0x13440b889d88f6f 0x11c42a98c5f0902 0x12bc31783d90852 0x293c06489bd17ce) (w 0x14dc3e487250f3a 0xd2400680030016 0x3263db86ad0e42 0x21ee00a872d0f75))) (q (q (w 0x34001800b0192 0x22b629f87a08193 0x10a2462c7250f75 0x24b662f87150c9a) (w 0x944149856b15c9 0x18bc5d8861b0e02 0x6c42be42518c9a 0x134438089d90cc2)) (q (w 0x10a4295855310ba 0x2c35286a704a2 0xc8a128c4af125a 0x19443ea861d168e) (w 0x14ac42e8de30e02 0x18bc456870090bb 0x33343d5885d0852 0xd2404684af04a2)))))) (q (q (q (q (q (w 0xdc3d2879d0e42 0x1ed43db88c50f92 0x2c00180c90f82 0x1eaa128c7b1001a) (w 0x1aac66687d50e6a 0x1ec417282510d26 0x1e943ce8721011a 0x1edc46287c9006e)) (q (w 0xc06487c10f6a 0x1e945e9800d0016 0x10c02087c9006e 0xc06487c10f6a) (w 0xce2046c00d0016 0x23435086e5072a 0x25404980430082 0x1edc39083490f6a))) (q (q (w 0x5439687c88083 0x34001800b0082 0x1b3c46287da802b 0x257200ac7b5002a) (w 0x23643d04041819e 0x23636685a08087 0x91a049c0531631 0x21a204ac2450146)) (q (w 0x1ec2064c6cb0ca2 0x2f9c1b587d51b1e 0x1f2439287290fb2 0x34001800b0f5e) (w 0xdb43ec4015802a 0x5600a87bb0e52 0x5600a853f0f6d 0x259a128c62d0cd9)))) (q (q (q (w 0x5443d439581b6 0x1e8400680030016 0xe001800b001a 0xc8a005c5ef0645) (w 0x16fc1f4400d927e 0xfa62df865c802b 0xc8a1f5c5bf07d5 0x165419144298b1e)) (q (w 0x163e3288322895f 0xc8a2cac5cd0645 0x173c19145a18ba6 0x173e2e883228b9b) (w 0x8fa2e8c5d70645 0x16fc11e423f8b7e 0x174e2df87bc847b 0xc8a2ebc5f50645))) (q (q (w 0x1b4c19145ef8be2 0x17d62df86028be3 0xc8a2fbc5f70645 0x1b2c19146038da2) (w 0x8d611a83228ca3 0xc8a2cbc5970645 0x195c191464b8c96 0x194e32983228caf)) (q (w 0xc8a1f2c3e50645 0x8bc19142398472 0x8ce1198322845f 0xc8a32ec9b50645) (w 0x6ec19146cb9476 0x1b4651783228377 0xc8a369cab50645 0x16fc47a47219566))))) (q (q (q (q (w 0x1e9655383228f3b 0xc8a3d5c8850645 0x2d6c19147af9752 0x1ed656283228f63) (w 0xc8a3dbcc2f0645 0x26ec19147bb96ea 0x1f5653b83228f7b 0xc8a3eccc370645)) (q (w 0x2c9c19147db9872 0xac62df82b090bb 0xc8a434cc5d0645 0x16fc605427984f2) (w 0x51e0a3832290f7 0xc8a228c4510645 0x16fc67245f38be6 0x11962328322910b))) (q (q (w 0xc8a33cc6790645 0x337c19148ad9a62 0x23665668322918b 0xc8a47ac9950645) (w 0x131c191492d99ee 0x24ce69e8322898f 0x313249acc230645 0x340c191493f8b7e)) (q (w 0x247e2df891e92cf 0xc8a4cacb4d0645 0x335c1914815902a 0x1fee3fd8322936b) (w 0xc8a4ddc5bf1b4d 0x325c19145878b0e 0x166e2cd8322945f 0x36fa51dccfb0645)))) (q (q (q (w 0x324c1914a458b7e 0x288e511832294b3 0xc8a52dcc490645 0x4ec19141b98372) (w 0xffe2df83fe8277 0xc8a3ccc7990645 0x137419147cd8f9a 0x147e28f832289bb)) (q (w 0xc8a2fcc5f90645 0x16fc44c467f8cfe 0x267e4cf83229133 0xc8a324c6490645) (w 0x246c191470b8e16 0x152e2a583229237 0x27920e5c5bf0395 0x32419145bf8b7e))) (q (q (w 0x17c411a85a08193 0x11b42af43238bee 0x150c435446d8c02 0x157e0018425019e) (w 0x1f042af86091139 0x1f1c37b87c9006e 0x1f042128cce8abf 0x1ab44358003006e)) (q (w 0x182600180370f82 0x1f0435680430abd 0x20bc021c609006e 0x1b5c435455f8e52) (w 0x123421287a10a86 0x1b3c3c644258006 0x150e001880f1732 0x1fb437b86ad0849)))))))) (q (q (q (q (q (q (q (w 0x13c425f44258abe 0x1b5e52388808c13 0x2da2117c22f0b9d 0x14dc3b2478d87c6) (w 0xc04e47658d5a 0x203e0018992813b 0x1d5a440c00312dd 0xc4be47578006)) (q (w 0x25be00189b2913b 0x2b524bec00313e9 0xc4d449938006 0x26ce00189b69353) (w 0xea220cc0030831 0xc4d643a98006 0x108e0018422935b 0xe921d5c0030755))) (q (q (w 0xc50d43a58006 0x27960018bce936f 0x320a4fac00317a1 0xc05b4a1b8006) (w 0x17ce00185f2816f 0x2faa33cc0030cf1 0xc4994a478006 0x298e0018d449267)) (q (w 0x2aa2435c00310d5 0xc35c4a718006 0x161e00185868d73 0x57a51dc0031475) (w 0xc6e8415f8006 0x29e60018d3a94ef 0x373a53dc0031bcd 0xc1484a818006)))) (q (q (q (w 0x2a660018dc88523 0x20fa40fc003103d 0xc2e5483f8006 0x172e07b8a1e8007) (w 0x2a965dd80dd0745 0x6a4553c1210139 0xcfc11a85f89553 0x2a161ef8a848bf3)) (q (w 0x25f415789930725 0x1c4c3378d350332 0x252c42c4aab8e2a 0x2cdc40d82e506da) (w 0x2162559c9291036 0x249459b8a870c7e 0x2ad640d89290c6e 0x17642ed86511555))) (q (q (w 0xd9454388a8957f 0x9fa562c81b1153 0x19bc0fd861b05aa 0xd942fe89cb04aa) (w 0x151c2998c250b22 0x1fdc5628925137a 0x206c4608a211256 0x17dc555425590b2)) (q (w 0x22a449247f78b1e 0x206c42c82550d56 0x24a440d8ab506da 0x1fda12acab31076) (w 0x206e37287f78ca2 0x168241dc6cf1919 0x543ba485987ce 0x192c30d48a99332))))) (q (q (q (q (w 0x92460c6e7095e 0x30b2012c6ad1a46 0x173a12ac92904aa 0x163c38949258bee) (w 0xcf41798dac9253 0x266631b87d49257 0x16ea510c6cf0b7d 0x3ac2c34ab38d46)) (q (w 0xc24e451f8a3e 0x163c38a449d8906 0x10a43cc4ab58ca2 0x123c37c4ac58016) (w 0x2b362c983aa891f 0xf9a568c2fb0449 0xcfc09d893300ce 0x95659a825495ab))) (q (q (w 0x16942c185850e15 0x24e6175893895af 0x12fc38c80150b1d 0x924026873e95cb) (w 0xcec1894ae7972a 0x10a42694aeb85e6 0x297e17f8a5e95f3 0x318a580ca4b052d)) (q (w 0x4744ef4b038c02 0x180c1f28c04960b 0xb5c168809c960f 0x2c8e3458c149633) (w 0x40600780070201 0x203e1e384ff101d 0x1f3a20aca2d0829 0x1f3e37486e7152a)))) (q (q (q (w 0x24bc4578a831081 0x112422685c2945b 0x2c9e26b8c28889b 0x204a594c4ed1735) (w 0x95448581090a7e 0x1ca43968725120e 0x17ec40789fe9657 0x1142f1844c93ff)) (q (w 0x332467388a2965b 0x13ec50c83eb08fe 0x228e35883c713ee 0x13ec29a8c0107d5) (w 0x1ac445183c713ee 0x280c44083249147 0x1c9445c432588d2 0xfac192890b1103))) (q (q (w 0x140403384690816 0x1cb445c43258bfa 0x22e2501c25513ef 0x1fc445188fb006e) (w 0x17f41808a03064a 0x228e38f8906864b 0x11342f0832511d1 0xc965968833008a)) (q (w 0xc9448185db0899 0x2cac45c4325808a 0xc9619285851206 0x241a226c03711f5) (w 0x2fc41e04a038e4e 0x2ca62f68b289657 0x204e45189bf1025 0x22d41ba855715c9)))))) (q (q (q (q (q (w 0x26cc08281251112 0x23fc23f86030aae 0x204c4854ae5864a 0x23fc47d847f15ca) (w 0x139c26b84e104aa 0x2ca43f883ed0996 0x1292409c4470892 0x1d9429b88ff1aca)) (q (w 0x1ab4225844909fa 0x1d9439182548ecb 0x2caa3b2c0451146 0x11f418181e503a6) (w 0x13f457284b30d0e 0x1d9448589f704aa 0x1f0c2258449091a 0x1141d688cf081e))) (q (q (w 0x112e34f846483a7 0x4140928aad1111 0x114121844b1366 0x90e2ab84f7064a) (w 0x258445086f108c9 0xc94451890b0486 0x280a121c3250f76 0x240c12182550f76)) (q (w 0x74c47d83b31bd2 0xfd41f8804b075a 0x17b459487f11026 0xc942248447008a) (w 0x11343f8404b87da 0x272037c67900de 0x173c34e82330f6e 0x22e403783e70da6)))) (q (q (q (w 0x2204485858f12a6 0x20cc1f683250bee 0x12e4fb82550096 0x1be30183e50b41) (w 0x1dea0e9c3890f79 0x90e00980110012 0x111e35586430f61 0x794380861d1229)) (q (w 0x192c51244498bd2 0x18bc31e82428897 0x1c9448588f50192 0x32645c89f704aa) (w 0x952121c4fb04a9 0x13f412a444d8a6e 0x12ce2b4825488cb 0x95227dc53f04a9))) (q (q (w 0x6c412a41b38366 0x13f629c82548363 0x95222fc45f04a9 0x14f412a45378a76) (w 0x14d629a82548a73 0x952231c46304a9 0x154c12a453b8aae 0x14fe2aa82548a7b)) (q (w 0x9522a9c55b04a9 0x15ac12a45558ab2 0x15662b682548aaf 0x952234c46904a9) (w 0x11bc12a446b88d6 0x156e2ba825488df 0x9522b4c57304a9 0x140412a456b8ade))))) (q (q (q (q (w 0x13d627a82548a03 0x95227bc4f704a9 0x15c412a44ef89de 0x14a629482548adb) (w 0x952295c52b04a9 0x154412a452d8a5a 0x6b60d682548aa3 0x9520d5c1ab04a9)) (q (w 0x160412a41b5836a 0x15c62bb82548adf 0x9522b9c57b04a9 0x15e412a45758afa) (w 0x9562bf82548aef 0x158a2b0c5670ac1 0x159c22745638ace 0x141e2b38506889f))) (q (q (w 0x140a284c5670a11 0x113467945038ace 0x13fe27f8b7c8acf 0x17722bcc5fd15e5) (w 0x1b14614446188c2 0x9612180248af7 0x34420c9c41b0325 0x1794049457d8076)) (q (w 0x15fe3628b268127 0x153206ac04b01a9 0x14ec389454d89b2 0x17761b58a3e8b03) (w 0x103c04480870106 0x251a2f2c4130822 0x177443746798a76 0x104406488e90096)))) (q (q (q (w 0x20c0448087081e 0x11a433a404b8826 0xc942f2886e8107 0x1a64389404b8096) (w 0x11a431b866117aa 0x2ec2043c44d0ae2 0x15c2044c6cd0a76 0x328a064c573017a)) (q (w 0x100c104821101ee 0xf1c36885870812 0xc962f782430a3e 0x102623185350ae1) (w 0x1292207c47f17ad 0x100a208c50f0a22 0x15441f287db107e 0x22e2209c4690486))) (q (q (w 0x12e02589070e52 0x1c6228fc2091ad5 0x195404e45878aa6 0x14ec27b84be8bbb) (w 0x1f8401b884a8bcb 0x145c28c86a88da3 0x144e28885128a2f 0x4140538a970669)) (q (w 0x136026813d0282 0x10120a0c6630b0d 0xc5c2e3433588d6 0x4c56343178d0a) (w 0x14663928b44880b 0x161e52787250f9d 0x293c3b2c72516c9 0x1f0e34e89ca8ef7))))))) (q (q (q (q (q (q (w 0x1f0c4938c8b1059 0x20223bdc77b0dd6 0x118c2b747c385ca 0x7060e0823c8f9f) (w 0x2a6a3edc04b13a5 0x12c55047f18096 0x7ce02581f29027 0x1e0a39fc04b0e7d)) (q (w 0x12c04547838096 0x1d0e02587428117 0x1d3a3c3c04b0f0d 0x12c398474f8096) (w 0x1d4602587508e63 0x30421d0c04b0741 0x12c5a148338096 0xe8e02583a290df))) (q (q (w 0x2e4a0d2c04b0349 0x12c02848818096 0x1d2e025874a80a3 0x752444c04b12ad) (w 0x12c02c41d58096 0x876025821c80b3 0x11621cec04b0739 0x12c55244598096)) (q (w 0x228e0258ae69143 0x19c2025c04b0829 0x2c420ac09107d2 0xac42d8844500f6) (w 0x1c8c29b846306d6 0x293c28c86370dca 0x1dec10686e70dd2 0x8364b0886680f7)))) (q (q (q (w 0x226c3bd81cf00f6 0x83203dc9270dd6 0x226c3bd81cf0412 0x73c10645b18dd6) (w 0x1eec54285a09173 0x14c12382170016 0x1dec0e786950d3a 0x1ec445b85ed09c2)) (q (w 0x1b9c3748a4f0a32 0x161c45e86370d56 0x1440c18706919f 0x220c1bf8a010d86) (w 0x191c1f9811f17a6 0x16842e683df07ce 0x14645b88b30186 0x85c12282bd0ce9))) (q (q (w 0x1eec1d6843300a2 0x1b6c34a869d0016 0x1384375889b039e 0x1ec445b85ed0d76) (w 0x1b9c3748a4f0a32 0x161c45e86370d56 0x22e43bd88cf0fd2 0x20b4375889b0ef6)) (q (w 0x146403d84190b62 0x249c37386e9149e 0x1c94106889a80a3 0x1dec0e786eb0422) (w 0x2904416407b949e 0x1c9444d884b10ce 0x1440ff81fb03fa 0x1dec52786eb00f6))))) (q (q (q (q (w 0x1ee5298c3a80a3 0x94208fc6511251 0x17c4354420d8c96 0x175c209421185e6) (w 0x11fc30183e50c12 0x120429488e684a3 0x1ac456e8d1a86ff 0x161e28a85628827)) (q (w 0x14622d0c7251179 0x19ca2d8c52b0a6e 0x154c3888609936e 0x1b3429d87168d77) (w 0x20e30080828d87 0x2a3c10b8bff04c1 0x27236dc4d707c2 0x132414b8195056a))) (q (q (w 0x1d2434f8ad30872 0x1b346a687131762 0x1d2221cc7190ce2 0x1c4c5d88ad30dde) (w 0x1c1e38c86cf1326 0x1f6c05180a10735 0x21cc17188b50226 0xfc41fa83410042)) (q (w 0x223436d854d0fe6 0x243c26b83e10e0e 0x234c38c83750872 0x19c422b85d9039e) (w 0x18044768935002a 0xb6433785fd1226 0x190431887488143 0x10e623786708147)))) (q (q (q (w 0x77c15f82c70fe1 0x14c04988db167a 0x11bc12a46db843e 0x193c317866e8e0f) (w 0x118c237809d0e92 0x1ec6234840a8ef7 0x28a23edc63d1afd 0x227433848b580a2)) (q (w 0x233e27a85709173 0x169c50785830421 0x23a62c7893491cf 0x293247ac53b097d) (w 0x154c38b48fb85b2 0x23f448b48ff8722 0x92a47ec8bd0e52 0x36a44a4490397b6))) (q (q (w 0x1d22483c2af0556 0x1dea485c52b0a6e 0x1edc29e86bb136e 0x17dc37287bd023e) (w 0x1dee53388688d77 0x245610b85830ba1 0x19b2493c53d023d 0x1c52494c5b30866)) (q (w 0x193430d897f0f36 0x6cc04e49538b22 0x26ce090814e92af 0x229441b88fd1705) (w 0xc0a4e5c729122e 0x23f443985570142 0x28616c863f0ce2 0x154c3a48ba50725)))))) (q (q (q (q (q (w 0x1a2c38987150a7a 0x118c05089bd0d1e 0x23f443982e50ce2 0x1c9448c86e5114a) (w 0x18fc4e5872d05b2 0x1c5a050c729122e 0x27429e851b0322 0x274e231846f0e92)) (q (w 0x27de38b80750ae9 0x27dc29d8bf3121d 0x1a2c348858513a6 0x242c5f389bd1226) (w 0x28432386550c9a 0x1b9447e8873008a 0x23b42f087251232 0x272c39682d90106))) (q (q (w 0x28639489170c7e 0x10a4fbc5e117e5 0x2d43f9872f1636 0x4a40928327065a) (w 0x14ec1ff808f0aea 0x27dc4878a470d86 0x1a442c289d3138e 0x242c5f389bd1226)) (q (w 0x11432386550c9a 0x23b437288fd10e6 0x18fc16c8083002a 0x264a021c9190d9e) (w 0x10c338871508de 0xb6431f80a10d9e 0x1ca448b86e50e5a 0x10e4e587251232)))) (q (q (q (w 0x2f9c4468d8f1225 0x1c4c38a85571326 0x246437288fd10e6 0x7ac48940a188de) (w 0xdbc27d8a9d17ce 0x284193c6cf111a 0x245c39688fd10e6 0x215439289190e52)) (q (w 0xc9c43940a18086 0x1ca448b872d11fa 0x10c42a87251232 0x1f6c4db8670864f) (w 0x284389853d0aa6 0x1ca448b86e50e5a 0xc9c4e587251232 0x2f9c54389128143))) (q (q (w 0x2154050864d1216 0x1c9448b89190086 0x21cc452872d0e52 0x22b4379404391fa) (w 0x1aec38988370a76 0x21cc328858f0dca 0x1c9448c40a191fa 0x23f443982e50142)) (q (w 0x2052050c72d1a5a 0x282193c5f3023a 0x2232021c8a50086 0x28647e887315c2) (w 0x331c2d08ac51231 0x113438043ff8482 0x1ca414045f38d5a 0x2f9a140c9611162))))) (q (q (q (q (w 0x79435dc93119e2 0x1cb439489370502 0x1bce0d888228503 0x23e41218ad917ed) (w 0x326c0f5877f0bce 0x18f431f862f10c2 0x1ab422687010c3a 0x65c0a84815949e)) (q (w 0x16f41ee89b70062 0x15bc12a85370a56 0x1804033840d0de6 0x345a379c59d08d2) (w 0x24642f383b31ae2 0x1cb43948937102a 0x23e428086f29397 0x246401b87ff1396))) (q (q (w 0x1ca449b872d102a 0x24dc35d82811086 0x147a140c72d0e52 0xc2a28fc6b30682) (w 0x272010c021003e 0x4740708d05024e 0x99c16a823e824f 0x1c02d8a2b1256)) (q (w 0x8fe10486b30682 0x222235dc72d08c9 0x1ca446446f383b2 0x1bca1b1c363102b) (w 0x2742310c6270c42 0x11a420642338466 0x181c1cc46f38c02 0x170c0528183054e)))) (q (q (q (w 0xecc6d28acb151e 0x2b721ccc3e10b0a 0x90c1ec49cb8412 0x3c0758a77095a) (w 0x35b24e8c6b5000a 0xdd457649d3950e 0x280e5438a549403 0x24c2512c53315e9)) (q (w 0xdac43f8be71406 0x280e1b288b1144a 0x21845f389d31261 0x14042b74a3f86da) (w 0x22c2526c4690362 0xd944308931150e 0x17ec39c8adc94a7 0x1bf450189d31262))) (q (q (w 0xb941b68861147e 0x86447c83651162 0x18dc31f8a528433 0x210a37ec36b10fe) (w 0x16445208bf50bfa 0x151c51289d31262 0xfb452787010a8a 0xdac43f86fd0432)) (q (w 0xd94458836d10c2 0x8643558a508433 0xd9443088b105ca 0x8661b5887f06da) (w 0x1bf616281e114cd 0x2b605980ad080d 0x1cfc3f887530f19 0x338a39cc10f0216))))))))) (q (q (q (q (q (q (q (q (w 0x118c1eb475385f2 0x3ac07f841887af 0x210e680889a8f1b 0xfee1ef8d6507f5) (w 0x2bfa4e9c4690cd9 0x11344b84a038a02 0x17ec0114a2588ca 0x2946234856e947f)) (q (w 0x15942ba4a538486 0x15cc234850494ab 0x363c4784a778aea 0x62c04e4a858516) (w 0xb24160873e952f 0x6d423582548583 0xb244c986c28593 0xaec03a42c98a76))) (q (q (w 0x1c5c03ac99312fa 0x2a863458a9b8e26 0xdba552c1b50139 0x1d42b94aad850e) (w 0x13dc36187130192 0x1c9430640758d9a 0x2b1e24183a88c1b 0x2b660da81ad0139)) (q (w 0x13bc23f86cd11e9 0x2b9e287856095cb 0x55a579c6bd1765 0x21e257ac0670a02) (w 0x3d43d44aff8bfa 0xbc3c04b1b81ca 0x1fe03f856e805f 0xa0a015c02b11b9)))) (q (q (q (w 0xcbc345838715ba 0x26dc16c8121191e 0x7ec58781190556 0x46619f82fd045a) (w 0x23e4141c725116d 0x4643c082ff199a 0x9aa1c3c06100b6 0x270c44f89b714ae)) (q (w 0x21b439288f9160a 0x22dc28f82ff023a 0x23cc19f85d9070e 0x204252bc5e10bb6) (w 0xb540908b298352 0x295c3c08a2b136e 0x17842ed88f30232 0x23e252bc33f0bb2))) (q (q (w 0x227c4ef8b2b8e4a 0x16c63b4b2d950e 0x2cd639688b6965f 0xbf459bcccd1655) (w 0x8c463d8b398f02 0x22dc19f89b7013a 0x53c02d8b389687 0x2cd45a18121035a)) (q (w 0xaa59ac8b7067e 0x1cb416e81b508de 0xb7413589d50f02 0x7dc0a6402b80c2) (w 0x8b4596885105b2 0xe1c0a2878111e6 0x22dc0158b3500b6 0x27540174387867e))))) (q (q (q (q (w 0x34ac4e1402f84d6 0x26dc090872511f2 0x2cd40678387005e 0xae45b833f0056) (w 0xbe11681f904cd 0xb743928ccd06c5 0xbc3c0820704d6 0xbe17988b7067e)) (q (w 0xbc103c061166d 0x22dc015886d05e6 0xbcc10388b68057 0xcfc6828810805f) (w 0x2de458b85c4840f 0x414092832d11de 0x85c1b18ccd040e 0x1ad466588ed0e4a))) (q (q (w 0xcfc189868b0d1a 0xbcc45b8a570d7a 0x8b43678cca870f 0x3cc392878106c6) (w 0x161445b833f070e 0xbc17982410eaa 0xc0a017c9410056 0xcfc367833112ca)) (q (w 0xd8c170830286c7 0x73c127828311f2 0xa0e017886d0056 0xd8e5bc854906b1) (w 0x1dfc31383bd1ae1 0x23bc082836303d6 0x227c45d83330de2 0xb9c17282e912ca)))) (q (q (q (w 0x295c19f893d05c2 0xd8e36780170f7e 0x3d46238aa502b1 0x132c26784d511da) (w 0x14ec26f88ec870f 0xe1c47789bb1152 0xe1e02d833f0996 0xef619f81251651)) (q (w 0x281a454c33f1651 0x22a4082832d1a4a 0x1bb452548a98462 0x2506367871d1462) (w 0x144c35681f311ed 0x144e46587bf0a16 0x158447b86ed0be5 0x144c23d81f30012))) (q (q (w 0x25042a484b508fa 0x76c30e82970396 0xf3c62185a50c0e 0x2740398035075a) (w 0x414090832b065a 0x5c2c288cb0f7e 0x23bc32388510d9e 0x1aec0aa41cb81ea)) (q (w 0x22a447680f50396 0x16142e286470482 0xe1c1de88ef042e 0x98411886bd14ae) (w 0x16c1b1885105b2 0x17f459588b7067e 0x21b4120802b0eaa 0xae14188b7005e)))))) (q (q (q (q (q (w 0xbf44eb82dd1999 0xac3c08b2b005f 0x148a015c8b70506 0xbf466641cb8d6a) (w 0xa0e1688d1e83e7 0x33c168c9c91021 0x1b3c1998965060a 0xbfc19f872511f2)) (q (w 0x22dc28f886d023a 0x21b407182d086c7 0x23cc08e833f165a 0x22dc1b1872511f2) (w 0x81c04e42d18056 0xccc06682310322 0x35ac345869114be 0xbfc19f80e30402))) (q (q (w 0x1c441ac4207823a 0xb6423783330ce2 0x1b3c666863f0dca 0x1cb4394828111ee) (w 0x2144103886d0e4a 0xac17f811d05a2 0x354a015c33f116e 0x53a103c0cf01c2)) (q (w 0x6d2168c4670baa 0x2c14103814f0e5a 0x47419f806105a2 0x81c6668280840f) (w 0x1634314420785fe 0x15f2168c41f151e 0x1a1c6104363854e 0x2fec25b82a70afa)))) (q (q (q (w 0x1ea21c3c6bd1766 0x7ce02d806103e6 0x32021dec4f70cf1 0x1a2c34c81cd03f6) (w 0xcfc1c2827b0d2e 0x27213dc22d05fa 0x1c94491446780c2 0x2fc02f447b917e)) (q (w 0xb74249405f98e6 0x2fe105805b067e 0x28d4156832b0351 0x1a4c352833f1456) (w 0x124e19f8aa888fb 0x333440c85fd08f9 0x272205fc0bf08f6 0x81c43a447d8e56))) (q (q (w 0x2fc3d4851f0a27 0x2fe23d8703117e 0x8b40fd81f31995 0xcfc05f800f05fa) (w 0x21d205fc47b0d9e 0xab4249452392c2 0x73c40c826b04ce 0x1ea41f5846d0606)) (q (w 0xbfc17e84dd10ea 0xcfc35282e105e6 0x8d226ec06708f6 0x333440f846d07d6) (w 0x137623d833f09ba 0xbcc43a82e11279 0x2cba2b0c0bf123a 0xcfc2b0885705b2))))) (q (q (q (q (w 0x158617f82fd0f52 0x11ec666808f15a9 0x3cc65b88748bab 0x2d2c6b74607819e) (w 0x1f2c0998cb70606 0x2fc48e88ef11ae 0x73c68788750c53 0xcfc00b89b704d6)) (q (w 0x275233cc061011e 0x3334030833f05ba 0x145c0b546bb88f6 0x19d44c886b5148a) (w 0x53c0da80bd0a06 0x2c146b480e31392 0xcfc3d489a5023a 0x23c4db80610d9e))) (q (q (w 0x19e205ec47b199a 0x215c35d80bd000a 0x175423d8ccd017e 0x1ea41008512817b) (w 0x1cbc16b8c7904d6 0x33340478061017a 0x22fc19f84dd0ac2 0x11ea071c47b0e06)) (q (w 0x181c2a1420188fa 0x21d43728d6b15d6 0x18940f5892107de 0xcfc18a8a6b1696) (w 0x1ad4575426b88f6 0xd4038849288fb 0x21d410387a91032 0x9ac4878b1b08fa)))) (q (q (q (w 0x8c41168257049e 0x23bc23d8703117e 0x1c60f58628806b 0x180400b81cb10ea) (w 0x38c05f891d0bee 0x343c29188a684af 0xbf40178225039e 0xcfc23d86cf14be)) (q (w 0x1ea458d825689bb 0x180401a8a5f09ba 0x2fc48e80e30bee 0x95e19f847b0d9e) (w 0x243c5a581cf04d5 0x247401a84dd04ae 0x180447785f7017e 0x7dc017403581c6))) (q (q (w 0x1e402b849284af 0x1ea440c82830e56 0x22fc19f820703e6 0x206202bc47b0e06) (w 0x95c02b887506ce 0x297c3d4405788f6 0x95c02b824f0406 0xcfc071803510ae)) (q (w 0x292a01ac47b0d9e 0x6a41b0832d192a 0xcfc13082830d9e 0x187440c82d9052e) (w 0x85c2e285a50c8e 0x98452b85850d7a 0xcfc16c800d1606 0xeb405f891d08f6))))))) (q (q (q (q (q (q (w 0x11ec0f98035005a 0xd454c83a510ae 0x10f403b8b00801b 0x313c1ee4057883a) (w 0x19d2071c00507b2 0x10f42198057049e 0x333403082d701c6 0x3417f8b0514be)) (q (w 0x11ec367833f10ae 0x19d2006c035017e 0x10cc21e824f049a 0xbfc666806101c6) (w 0xd419f80bf08f6 0x81e072899080af 0x15c103815f07b5 0x184071841b02d6))) (q (q (w 0x2c141008ccd1386 0xcfc00282ff023a 0x15e01a80bf08f6 0x57a071c6af1955) (w 0xd402b8a99067e 0x57e23d8ccd011e 0x2472100c46f0181 0xdca038c0bf00e2)) (q (w 0x342407188dd035e 0x21d40e583d50866 0x57c05e825300e2 0x3414380bf199a) (w 0xc400b847b046a 0xd402b83a5005a 0xcac0d48818801b 0x8c402b83a5001a)))) (q (q (q (w 0x1c52006c035067e 0x332c33389930d42 0x99c13086cf05ba 0x3452f81f31532) (w 0xd423d86cf067e 0x73c6878522801b 0x7cc11288a71996 0x3400782fd045a)) (q (w 0x3623d86cf067e 0xd64028a111a09 0x14542c389df02d5 0x49c06681290322) (w 0x357427b8125090e 0x38c4e64057867e 0x13e400a80570f92 0x29841188d5d09ee))) (q (q (w 0xbcc2cd8bd313f6 0xcfc36a81251362 0xcfc0d4880a80e3 0x2eec02c40bd824a) (w 0x230c1d98d8b0612 0x9a40e7820b0bb2 0x33d417082af04c2 0x24404b8231134e)) (q (w 0x13cc45b88bd017a 0x55426584f709f2 0xcfc00b805b029e 0x219c3dc86d5024a) (w 0x5402b405980e2 0x3574118823509f2 0x1f2417f8a7304de 0x1b5409289b100b2))))) (q (q (q (q (w 0x3844054057867e 0x202a02cc00d00ae 0x15c02c87c901da 0xcfc36a81251362) (w 0x33d202bc72d001a 0x130c62d8555036a 0x1a9c02b84f714d2 0x1b54092833f1176)) (q (w 0xca44d34059801a 0xcfc62d85eb036a 0x13dc02c86d5024a 0x6d40ab4071801a) (w 0x544a340bd80c2 0x269c04e8af50332 0x28f41188235017a 0xcfc27b807114d2))) (q (q (w 0x16400686d5024a 0xbcc2cd400d80ae 0x166392887e80af 0x1c61a5868106a1) (w 0x2fe08c8a2b0f8d 0x2fa066c33f136e 0x2cfc66640bf867e 0x2bfc19f82fd03f6)) (q (w 0x1b3c2ce8a5f0f8e 0x3332093c33f10fe 0x1f1c17f811d006a 0xcfc43f8127045a) (w 0x19c28087b0806b 0xd63928034824f 0x1642db83910281 0x4840d6814f0062)))) (q (q (q (w 0xcfc57f80bf019a 0x16c002859d0e5a 0x86a01ac0350416 0x2fe39e8b5f0e9e) (w 0x336353869912dd 0x27411889b704c1 0x11946238159036a 0x21f20a0c33f0e5a)) (q (w 0x1474226886513de 0x2c8c2538845070a 0x1c0a08a990406 0x55408e803510f2) (w 0x311c0ac81b5013a 0x50619f872d08ca 0x1a640afc38506dd 0x21f4356844d0952))) (q (q (w 0x1cbc666887f0e3e 0x2740a087c705fa 0x56408e81b1036a 0x119419f8155188e) (w 0x9ec1b741418e5a 0x1ab42268a2510d6 0x36ba0b5c05b08ca 0xcfc3678c3f14be)) (q (w 0x5ac6a341a98462 0x16c0d4887f0e5a 0x106c524416b8282 0xe941ec817b04f6) (w 0x54c253811d1af2 0x119419f81b109fa 0x2f220d4c05b00ce 0x7dc13a81cd1b9a)))))) (q (q (q (q (q (w 0x25c58c823105fa 0x297c3458c80835f 0x5ac0d787c70906 0xd419f82310352) (w 0x16c033872d08ca 0x6b40a9416b8282 0x1840b5809d0242 0x1cb4232833f0282)) (q (w 0x18466680588283 0x3d407287c705fa 0x27741b7416b8282 0x55c0d6809d0e5e) (w 0x1cb4232833f017a 0x3d407287c701e2 0x7320abc16b0282 0xeb46f282610556))) (q (q (w 0x8b4232869712aa 0x27438f887d089a 0x48417e8ccd10fe 0x3d407287c702ae) (w 0x21e40b5833f0282 0x2740af872d006a 0x55c090872f01e2 0x50407a80e50f8e)) (q (w 0x11420afc16b067e 0x17c42cb81470576 0x34258809d02be 0x3d407287c7045a) (w 0x51e0ab81210282 0x11bc23282dd00fd 0x4840a1872f028e 0x3c43e3816b02ae)))) (q (q (q (w 0xcfc0a080f501ca 0x154c2ee40e58e5a 0x264c35087150e2e 0x21fc367872d199a) (w 0x5dc2b740f58e4a 0x184060815900fe 0x85c52f407f836a 0xa454789b10f8e)) (q (w 0xa6006833f0292 0x1fc0148ab9029d 0x11b443684cd07c2 0xfac36280c10e9a) (w 0xcfc56a89b708de 0x21cc23a88790962 0x1c9443f86cf001a 0x184047803501ca))) (q (q (w 0x1fe39680f5036a 0x4743e380730401 0x23c3978b19036a 0x302039c061067e) (w 0x53c56a846f0052 0xcfc280886d00e6 0x1b3c00688790962 0x18401a872510fe)) (q (w 0x1fc58c872d036a 0x2f2014c0f5011e 0x3d403f802900e6 0xe1a014c33f0e5a) (w 0x41431580171a7e 0xbf419788a50f82 0x1b3c66689930132 0xc5412088d31232))))) (q (q (q (q (w 0xd6022800d067e 0x1a941978649154d 0x12c419f8ccd1326 0x1ce11a85f1001a) (w 0xf842558acb0069 0x4140a2814b09ae 0x27941978a570056 0x1cc52f86930d4e)) (q (w 0x1c0c3678ccd1326 0x19c022800d067e 0x356a01ac06100b6 0x24da03fc33d05e6) (w 0x17c4609409986be 0x2f61ef83eb1596 0x175c060c3e70ba1 0x2082072c7990b1e))) (q (q (w 0x2d9c42f40f596ce 0x14f429585748243 0x190c31980108283 0x111c2818536828b) (w 0x5144de87cd0022 0x8443a984830912 0x288408e842900fe 0x82449581ff0a86)) (q (w 0xbcc19e8313062a 0x1b9436786af06d2 0x165c46c8890828b 0x49e3008126828f) (w 0x12a20a4c53f0ae9 0x12a0a5cce11a2a 0x260a025c61f0c46 0x32c4ef415789de)))) (q (q (q (w 0x57e21686f88197 0x122a0b5c9e91005 0x236425e8ae7089a 0x7240078721038a) (w 0x1e9438981990f36 0x109c32884c70cae 0x2f520bbc6ff0dce 0x14bc50e41a9889a)) (q (w 0x1ba42408bd4835b 0x66457341af8a5e 0x3a407d84188393 0x25cc0cb856283e7) (w 0x200a0cbc3e50cba 0x212c39681f789f6 0x212c39481208403 0xfac6af4121908a))) (q (q (w 0x80e2348243064a 0x2382103c4690ae1 0x164c0e38989061a 0x1ad4179800f000e) (w 0x29142d784ac838f 0x11342f981c7016e 0xbcc35a86cf0d52 0x8465b38844838f)) (q (w 0xc4c07b8a93016d 0x1ad4179833b1436 0x2de23f84830d32 0x86e090830106e1) (w 0x1f14330816f0ae9 0xdbc478853d0e26 0x293c2f9844d0d9e 0x86c392872d0502)))))))) (q (q (q (q (q (q (q (w 0x86e09083011096 0x296a06cc0d905a1 0x8962ed807305ba 0x362116c7291095) (w 0xc0c3158c6501ba 0x1eb442883e7145e 0x48442482e5109a 0x2094368800d0962)) (q (w 0x93642d821b10aa 0x1e4c118805f0925 0x73c06789c904ce 0xfac4b083051006) (w 0x19c2ff8327139e 0x2124172885b049a 0x4843928861067e 0x1b4400684b11096))) (q (q (w 0x17e10d8855104a 0x1b843c383b90861 0x16143a086890dc6 0x73c0ed85f918ca) (w 0x1eb403382250606 0x11d45ee8045109a 0x34267812105ca 0xe6409d42258da2)) (q (w 0x89442883e70bce 0x3425884cf00be 0x215439286d110c2 0x1143d688490436) (w 0x17e412884b0242 0x27da10dc72510c1 0x3552112ca8f06c6 0x1dfc17382e90042)))) (q (q (q (w 0x212a010c3031886 0xb9c610424d8e4a 0x200a127c0d10afa 0x23c42f9425786ca) (w 0x9a63788ab484cf 0x8b442f825700bd 0x95e2778c0080bf 0x9ae35584fb1379)) (q (w 0x2d2c48d8a831091 0x212c39282810d9e 0x216c090824115de 0x2934401426f80be) (w 0x1cb445a826f10a2 0x1b44425872910be 0x212c394885f0402 0x23c45a389268403))) (q (q (w 0x21542f9861d1682 0xa0442f86e50402 0x17c39487250e5a 0xa5202fc84b0242) (w 0x10ac1fb420185fa 0x13c40cb426f885e 0x11bc2ba419788fe 0xa062f68b6a84f7)) (q (w 0xa0e36085e312f1 0x26a14ac2bd0491 0x74123409b85de 0xaf43d540198032) (w 0x371c152822685a3 0xb8c0878a910a9a 0x55e3668156854b 0x5ac116c22d10bd))))) (q (q (q (q (w 0xb9e2a4857e82d7 0x23c423883ad15ad 0xbbe35689bd0c3a 0x119459881af04cd) (w 0x33c17788610e46 0x179c570882512ba 0x17c42388b510b6 0x8b41f6816b07ce)) (q (w 0x1a4c5f441218242 0x8b65fe884882d7 0x2a1442b84ef17ed 0x25743968383019e) (w 0x93443089bd1096 0x17c42381210fc2 0x8b410881218d5a 0x21442a281208423))) (q (q (w 0x2d841cd819b14a6 0xddc40185450e5a 0x2142090c05f108e 0x132c2ed88570732) (w 0x15cc08f807508d2 0x1b043d6853d0282 0x1b44527805f108e 0x936430810910b6)) (q (w 0xc7c3ad817d022d 0x76c40d873b0732 0x2eec181882503de 0x35cc27085e715c2) (w 0x21141b78a4d10a2 0x93447887010d5e 0x66c0fb810910b6 0x215401b86d10736)))) (q (q (q (w 0x1c9452788610242 0x1eb4394885f0e5a 0xbac1a486c1109a 0x48602f884706ee) (w 0x1d6c1668081022d 0x16141cc829f063e 0x1b440d873b0eda 0xc0c41281ef03b6)) (q (w 0x13842f38ae11776 0x1b4452688511ae6 0x2154422836f006e 0x1eb438085f30d5e) (w 0xbac1a486c1109a 0x1c0c02f884706ee 0x206084885b0dca 0x214453a81271049))) (q (q (w 0x215c1f584cf0732 0x1b043d686d100ea 0x176c381805f108e 0x90c428405f823e) (w 0x17c42a8211010e 0x216c04088f10a7a 0x86c09086e50212 0x140b6405f83ee)) (q (w 0x149c396805e8103 0x186c1ab871480bf 0x17c11641178c9a 0x1c2a02fc72910be) (w 0x4862d28a6b0b06 0xdfa0b6c379063d 0x13bc25441f78486 0x2acc544421188fe)))))) (q (q (q (q (q (w 0x17c425421b8d62 0x65e301819680bf 0x65a116c6830739 0x65e23f8b0717ee) (w 0x4c6241847f0261 0x230a126c6d50401 0x226c2a28a87116a 0x17c1b5886706ca)) (q (w 0x1ebc0604267917a 0x3062cb82390be2 0x55211cc2671015 0x113a0aac153194a) (w 0x1e54256429f9a66 0x12346ac8238859b 0xbbe23483d68473 0x2aaa184c1ab12ad))) (q (q (w 0x3652186c6510b1e 0x60c59343258552 0x1dd441b4327896e 0x25ca194c8390fbe) (w 0x1c941cc432b89de 0x293a196c585007a 0x17cc37386e90a32 0xe84193874a8677)) (q (w 0x16941f88c850c4e 0x1af42f3803d0b86 0x1cb41f084d70b0a 0x16142e182a703b2) (w 0x2a3c1f085e70d7a 0xf8426b85e7014a 0x4fa01ecd89135e 0x29602783f50152)))) (q (q (q (w 0x17a054c2191045 0xabc38a413f92d6 0xb6e16d805e8433 0x1c5a193c62f14f9) (w 0x14941d143499326 0x2f146d240d381a6 0x1fea1a5c6c507c2 0x1ca443e435180a2)) (q (w 0x25cc1fc857086c7 0x113460086cd0a76 0x2b6412a436f8d5a 0xdfe394886686e7) (w 0xe0e5c284fb066d 0xe0e1c185371bf9 0x243a102c20500bd 0x23e21c2c7f5006e))) (q (q (w 0xe1e49189310d96 0x24741f2858f0b9d 0x17b42ec8ac511e6 0x1e6434e830c873b) (w 0xf5601b87f88743 0x4c0048011074d 0x7f60fe805e87af 0x2fd21b6c36d00bd)) (q (w 0x8343ec84690d16 0xe1a1edc429083a 0x17a42f6839d0e3e 0xfd610b821f07bb) (w 0x17a458583e51239 0x1eec6c183508833 0x23dc1a8c6ab116a 0xdc4b383fe884f))))) (q (q (q (q (w 0xffe45f88ef1242 0x180c36587d9084d 0x17b42ec83ff084f 0x944278819687ff) (w 0x24744978037198e 0x9041ff8b0b1186 0xf7409985e9073a 0x65e10f8217062a)) (q (w 0x48c02e8d630139 0x6ec2cb86530f3e 0x180c03785cf0c32 0x1fe448e841909f2) (w 0x1762f485d91616 0xfd42138725117d 0xe741c3819700ba 0x17b42ec821f042e))) (q (q (w 0x1c94463405d8bd2 0x16c20cbc93700df 0x22d431b872307b6 0x65c05487bb078e) (w 0x10a410b85d90f32 0x14b41c14197843e 0x245c01b88c68377 0x173c3258350870f)) (q (w 0x85c0cb88f707ce 0x17425885ed0bb2 0x1c7c40a405d843e 0x85c2ec879900ba) (w 0x47a02ec21f0852 0x1cb429e41978a92 0x24bc1d0811f0516 0x1e6434e88c30e52)))) (q (q (q (w 0x17a42ec821f042e 0x1c94498439d80ba 0x230c2f4805d073a 0x26f202ec5e900ba) (w 0x17a1cec6ad0a82 0x19c445c82bd1bfe 0x85c5f1809d08de 0x1474380868f01ca)) (q (w 0x133c43683b3092a 0x21cc41385d708ea 0x17cc3fb830d157e 0x21d4456832710f2) (w 0x1edc2c7853b0a7a 0xc9e3728651023e 0xdca03ac53b00e9 0x1af4546437388d2))) (q (q (w 0x90c2268c908743 0x2b8c44743db8d5a 0x1c21eec91d10ea 0xdf61be8ae90542) (w 0x19d41fac63b00bd 0x14621ffc2bd058a 0x217220cc62f0c7a 0x14ec08f44278bae)) (q (w 0x10b639487e88857 0x365a218cad300bd 0x10ce21687fd008a 0x111e372872d0855) (w 0xff40f0851111cd 0x18fc317863d00be 0xff2227c6af0c3a 0x14f40bb84518a6e))))))) (q (q (q (w 0x113c39689bd06d2 0x1f7c54187e30d5e 0xf9c3fc813b0bce 0x47c3f48447115a) (w 0x246c3f383ed0dca 0x10b43fe413b8d9e 0x24a209dc13b02ef 0x2b943f944478c72)) (q (w 0x7ac01e8b4b0fea 0x1172227c3ed002a 0x1d1c02a83f704de 0x1b4399809f0f16) (w 0x1fd45dd8121148e 0x7bc0ed81e50732 0x1fcc2708b4b15f6 0x113c02f863f0be6))) (q (q (w 0x1c0c21987a30fd6 0xfb409d80150bc2 0x1ff43f4872d0dca 0x17a02ac59d085a) (w 0x187431f877f03d6 0x1541d987f30be6 0x1cb4372813b0bc2 0x15621687fd0fd2)) (w 0x1fe431b826b0fb9 0x1ff43f4872d00aa 0x55885a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,1031440325292630162),(4,128657491853445),(5,15638241382),(6,100616656592982),(8,128657491853459),(9,128657491853475),(10,13423403111),(12,468396903785209861),(13,468400752277372933),(16,31435797930625202546573318),(17,574473397201542202150809305240),(18,76473192148753622219956320),(20,6752319071829623316532),(21,7379521881134630494280),(23,9408663729243419861145),(26,77075773269963194342907957),(27,5704785945),(30,31133566489232894897692717),(31,65289853472984818926297241),(32,9999671349),(33,116560715481153),(34,974901),(37,20771398466877199747995272954974978054),(38,40877493286893090413891211649672708113),(40,16980599013),(42,9408663719891463217176),(43,824258248953741414),(44,139650056855604),(46,57728051781671),(47,1409068),(49,905319193217540233),(52,756688309946753156),(53,900812294115631236),(54,119989614136321549866778630),(55,16912474236),(56,34088820228122),(57,9408663729242681507942),(58,9408965498459422662752),(61,5132034007548562481046757296480276),(63,74356907723997784650727572),(64,981886983952621701),(65,1062960024790573152),(67,631425893818074077520604078176),(68,140203504885856),(69,1823983139865886726),(70,631424986016823653483358371992),(73,3800358072196287201305),(74,468396903785332753),(76,1144017121837039740),(77,531454995149791251),(78,11678236816),(80,954863183339356201),(81,1067472972682731604),(82,31435318265738588806365201),(84,17047724158),(86,8560194582591139094669),(91,9224331419586164859049),(92,3837377677628094717993),(94,35560885542374875663647067468961865813),(95,20937491106743614853318567857196613652),(96,1071974371340607590),(100,999920078052008032),(101,77076917049170455245963416),(102,7785381783651287769232),(104,3556974611),(105,20771236202649517957442891528949252100),(106,30528955996465790372315142),(108,140212952286124353107652145537883232583684),(111,207993875130454222513822023684),(113,9334867750697464701061),(114,9408947487359381061734),(122,99516272312364),(128,810737553594581141),(131,531454995149824019),(132,140204712960220),(138,1338772741642229448518014897012740),(139,77078245480484731140980923),(140,8560320675132556468377),(141,66195256380948201331654803),(143,140204511576166),(147,905332388095271008),(148,999917328065290387),(149,968374536876777616),(150,75566940623002806913810636),(151,963858841145106578),(152,959382731321753751),(157,9408663719893409538072),(159,774678516448665641),(160,9408979008708079255648),(162,77078356084358839050379412),(163,42373158743313214712928752920243232870),(164,8117553795110544859232),(165,4949452702198146668784348896100503),(166,70124191552762045392953493),(170,534850550051423518200377278596),(171,9408807868623033122912),(175,563017030878994501),(178,9335052420825262547101),(181,990910679572963476),(182,4353724365611158724630),(187,16912678936),(191,396351403905458184),(192,688330328327437770552456183826),(199,982944340424173133789904551940),(201,73753109117679898526916813),(203,140204510593119),(206,1031441426146500777),(208,3579064689608527872017),(209,1139541013557887132),(210,3541982045879048273929),(212,626473226154816525665526415456),(213,88521357631584),(214,9335151500017132019908),(215,9335079442423094091976),(216,88521223381088),(217,88521223315552),(218,88520954880096),(220,76473782561668017872805990),(221,1053963819376672864),(223,3210026235240525479961),(224,783718705347731559),(227,2843689420110694271630564221203735257310617696),(228,1004424227301351521),(229,7859137233649222713477),(233,1148557005751246950),(234,1393938149156091566049246176426864532124647428),(243,31435797948646747076198405),(249,959379431444684949),(251,1031444725486919776),(254,125905155678252),(256,75566940623002805772673187),(257,8449572673190710648928),(258,125905424130092),(259,999920078052466784),(262,1058473471150522470),(264,9003002018100078084192),(268,9408965512754617524399),(269,584376917663399194188616998962),(270,141574580214289189704131051279444653178884),(274,1315884179831969530346907214614195100960571396),(275,10847144907794660253730),(276,2068969203979851894350259825983492),(278,20771337627079354349598598020185767940),(279,8781695123062290407526),(281,8560118008751278063718),(282,100616656707686),(284,16980287552),(285,71637267491291341035053129),(286,783718705347706983),(287,70126146961678702662951015),(289,119311307448416),(294,75566866768464819942514851),(295,163424407639797053169464451076),(296,968391031362732128),(298,999917878492004448),(299,9003002018100078477408),(300,3247018808627530489881),(302,12913288357932669026327),(307,1139505274261504064),(308,140200484757606),(309,9408979018055337353312),(310,995364242830393397),(313,2150098839976533167854894152990724),(316,129205167038566),(317,999920074293911648),(320,328785315336847385),(321,495452590436704297),(325,139104127500388),(326,9003069581441411424420),(327,1004359347591618633),(328,574473397312222656696186904738),(330,797194311400996872),(335,71939794175223253010284641),(338,5963659799190456697560755823984665),(344,9372008967614943068263),(352,14610114067294798987270),(356,631424985869231678797584212064),(358,73752592523266994365308992),(359,14905257468874591666192),(360,40878588658329509370252511807982084132),(365,127557107327020),(371,1004359347591594057),(374,14499438109751106387972),(375,954878033189175392),(376,1044961021591658672),(388,95668317429856),(390,1148555359772541030),(395,35667149065308140458106903),(396,2109588495269298967992738181750792),(397,34088551759894),(401,1017922379719188582),(402,4353900032388126728239),(403,9408978987260488450100),(404,59848580335907143879557144),(405,9076798001594171441248),(406,2393581855892634962867146916962369),(407,855785096552431766),(410,65289410742128094764662880),(411,128657491853468),(413,1139540462392672352),(420,9408965512753543831696),(421,5172633493303593941235667999301705),(424,1139539363954753638),(426,139104127500352),(428,1148555358832754760),(433,138550545227828),(438,16979828780),(439,77078356025829638228484192),(441,8191327256759149731936),(446,265742618141777946),(447,12080619572),(449,1053963823470313568),(450,963886878691082305),(451,138552693194777),(458,3726625139097782820889),(460,20937734515468317633197828346332389382),(462,1148557009039827149),(463,531485236149411907),(464,60480052568134),(465,30529029805961730265759748),(466,108312768168068),(467,109412279795844),(468,116009349562500),(469,124805442584708),(472,368943612318593516847716016210),(475,3837377684774920298501),(477,3837377660034230853640),(478,9408807860375689306208),(479,15052993565896005427204),(480,11953940565911115702276),(490,1026904284635766849),(491,128657491853511),(492,1026932878649892996),(493,5132014195973871723601123439837280),(494,8412679167999451922518),(497,179226167279687),(498,118210990497894),(499,14362935495),(500,1144045712696524903),(501,14362927207),(503,1103499564772147252),(506,15906676780),(509,40545916528975950091537754915636707415),(510,1053962173263577112),(511,8560320688869471559721),(514,70730204146705235658997925),(516,999917878827917408),(519,604183656060523896177241456840),(520,9003015531098185310404),(521,8560320698775345209508),(522,76775497462688417328537703),(523,572013781484757033),(524,139104127500415),(527,463924643527991334),(528,9076798001593970114583),(529,120407396073604),(530,9335011857087903858753),(531,1071980970558169190),(532,15369789542),(533,1148555358362189920),(534,10201571352),(536,130855642210348),(538,8560284664479895593158),(539,130857454641328),(540,1071986465498603616),(545,134698496720948),(547,9003083092240293970125),(548,76473782561661412211859497),(549,1139539913911959654),(550,139103053717600),(552,76473192162267165987962904),(553,3726571092053426774041),(554,29140078370836),(556,2089328376143321511229624991162374),(557,31435650374687562141933576),(559,114912724066400),(560,130857253314761),(561,14027432032),(562,119311307055200),(563,783719254499467401),(564,14027399264),(565,114912455172192),(566,905332389907341457),(567,14026940512),(574,7859137233649222844564),(583,4612235516961259937813),(584,3837377677628765667349),(587,3394597273064513642521),(590,8560320693827207323829),(595,990910679573102740),(599,15772442726),(601,122610379333728),(605,486444288650321956),(608,8191327264457341788313),(616,9408839397670125191322),(617,1062975421309165769),(625,3726625153942532038681),(628,3578997148809330630676),(631,119311441764448),(634,119311441666144),(635,119311441272928),(637,139103053258848),(638,121510330343520),(639,990909029500002437),(640,119310501748832),(641,977398781112287329),(643,977398780306587745),(644,977397680794959969),(652,128657491853439),(655,1031423831812808851),(660,121510733455456),(661,139103053766752),(662,121510732996704),(666,121510330736736),(667,139103053652064),(668,121509793472608),(669,140202699579488),(670,140202699612256),(671,122610244640864),(673,631424986902096203095028564022),(677,1062978718166024294),(678,9408303396187145691161),(679,12913288357932669026334),(680,122610245099616),(681,140202699120736),(683,122610379268192),(684,122610378874976),(685,119311038685280),(687,729663412841750553),(690,1144036915530088606),(691,139103052759124),(692,121510599204960),(693,122610110832736),(694,122610110439520),(695,990910679237263456),(696,999920078052524128),(697,999920078052130912),(698,999920077515260000),(699,8191345279406278180960),(700,125907236135081),(701,3800452665933491224649),(703,463922444504809545),(704,9408965512754617835616),(711,17114718310),(714,9076870068534930620518),(717,6752323580378127450214),(720,14228119636),(721,9076798002144061104275),(725,66498890031570548171382820),(728,1139539363417284704),(731,1062977070777794724),(734,70125851980432551737630896),(735,74355690229874573739974759),(741,9003002018100078354585),(742,9076870068534930358374),(744,9076870065234516426854),(745,100067035111527),(747,15638012006),(751,495452590638030889),(754,77078097766906256881295456),(759,128108474212454),(760,16577388646),(761,1139548160517644384),(762,1049464070926041191),(763,15637749862),(769,16577650790),(772,1071984268623028382),(774,139105065934913),(779,42374132442590650273090883088098410644),(780,9076770979995400216723),(784,2211032737889233837254991509766148),(789,3959857172),(805,16040943718),(808,17114783846),(813,4295442476),(827,8560226109437932511365),(831,1148542163082330214),(860,7859263336088862007444),(865,1148555358362910816),(867,67103352950386161659338793),(873,1148545463496523878),(875,100059450884140),(876,1026915284315275301),(877,2109625636493197938334576721207319),(889,7969898771131109802080),(890,138002401026172),(894,6161680950509936418857),(899,999917875270656096),(900,534854781291855219797137703048),(901,1148542163082354790),(902,1031438675689709737),(908,140203706269886),(909,62870636635070971071570060),(920,1751958535203815490),(921,14499438098204019703812),(922,55528894382121),(923,4058752127206357917737),(924,10779734354274032176319467837779868041422905065476),(926,396363501956341780),(927,1783450743219552262),(928,15089733908562725355524),(929,1841997538375368710),(932,1053962173800874068),(936,311980235037580650697946431494),(939,122607426191521),(943,5354813653491273922465216791248900),(946,16980025471),(949,140204578537635),(951,463904850439495721),(953,46732801245209),(954,968391031162069145),(957,609137531025688538342926655524),(959,486445941139087396),(961,1783483732595408962),(962,3837138964855463813125),(964,1044961021390299300),(966,959379432719794325),(971,1031423831544315944),(973,105014904578210),(974,109962437927015),(976,89070912028804),(980,963859390498111574),(986,140203102093414),(987,140204511060070),(989,139103590449254),(990,140204712640614),(992,954852191243370580),(993,102265050800179),(994,1139532766214004890),(996,89070240825408),(999,990910679035936864),(1000,76169189383011244670640153),(1002,1099008066819752038),(1004,1108014716520022118),(1005,1139541012484096084),(1014,729666712316706840),(1016,163424709612943488351884935172),(1019,1148555359772024934),(1031,8449631219985866236036),(1033,31133492715769044853112836),(1037,1148557009039466598),(1047,1134996176338190460),(1049,1338770269389075937576639440928772),(1050,1053962173263708200),(1053,140203705983159),(1055,1053962173867958469),(1057,12147228730),(1063,423386199433338905),(1065,9003042532902391062676),(1068,74357498213481072429416550),(1076,1108014714238320742),(1079,15053020599040051159106),(1080,1053962173263806516),(1083,8634035609228868255768),(1085,94019519832167),(1088,14610114065644726198278),(1090,100063544926272),(1092,262470491963644302907209203716),(1093,486444289992597540),(1098,1071984268153323665),(1100,8412471961729494417453),(1102,11879686302),(1104,16783511628191130986471309726858780678),(1105,1159728594007875671700569129997916985918373894),(1114,16980418780),(1116,1071986467646316702),(1120,1139540463868788838),(1122,1148542163283918950),(1126,1053962173263970376),(1127,8191345278856522702944),(1128,990909029164671124),(1130,8707894651364685938852),(1133,3800358068347996520473),(1138,119988322805685195720671236),(1140,1148547658962772070),(1141,463904850171019305),(1146,77078097771412606093410400),(1149,1062963874759024809),(1150,14228562004),(1151,9408965512750926389344),(1152,102258876784676),(1153,35893375125102029574022451082675167268),(1154,1139541013557887076),(1155,77078245444455934121615535),(1156,3837386664484639416328),(1157,9335106465120100548692),(1158,463904850170945558),(1160,67401968339036117913903126),(1162,9076870049834910638119),(1167,14362271847),(1170,1071965574308085862),(1171,1148555358630625376),(1173,9003042532902390931589),(1174,1148547661311844454),(1177,6789226070776260657254),(1178,1071986465297473638),(1180,4612217497064990793783),(1181,619044377030187124733630783666),(1182,55528894382125),(1183,963853891127795736),(1185,631424986976139925256530575535),(1186,139092516315172),(1187,8191327264457341984921),(1188,1148553160681832623),(1189,29140413947945),(1190,9408699765738094035100),(1191,13422796872),(1192,16913072200),(1193,347129557624302459926446891839801653633196),(1196,4058752127205888016406),(1197,109963310071866),(1198,3691421716),(1199,9076798003793328914582),(1200,3959857188),(1201,14647012050793696116740),(1204,3984965149814423920681),(1205,486445391383207977),(1206,604186980938614244832480403494),(1207,74355948493304303560368272),(1208,9003002018649833939091),(1210,117661167190105),(1211,1148547661311639727),(1213,75566055071195379099230367),(1214,140200551866512),(1215,604186074244249558057104089251),(1216,3246955742287815188500),(1217,9076770979996407218326),(1218,138548666179608),(1219,122608030015634),(1221,8707894637617837539461),(1222,134702322122836),(1223,833265447134036008),(1225,140200551833744),(1226,77075810226508333615022182),(1227,833258850064269364),(1228,1139544861512597606),(1229,97318120980524),(1230,9408839395470833500310),(1231,9003074083387744747622),(1232,47834460618772),(1233,9003002020299303198868),(1236,12819243169),(1237,4612154448317528776740),(1238,70125667436400930001584260),(1239,56631627382820),(1241,55617339931267281554931848),(1242,2743307479010192540067842427035027538925133892),(1243,11879653534),(1244,292766415063482400),(1246,1148557009576886492),(1247,9335025395928627650713),(1248,3557105699),(1250,130307497607301),(1251,1139538263033618601),(1253,9003069581441411489961),(1254,16912228416),(1256,564567156693471053442960220256),(1257,1071986469257158752),(1260,860289793879400594),(1261,3136275277845557878804),(1264,1022374296796299300),(1265,17046929473),(1266,108314177724548),(1267,2064481),(1269,55617340025843423485517960),(1270,1143949493952536631),(1272,29139474128901),(1273,139104126533696),(1274,66498890031626628634001540),(1275,4353927053985891147849),(1276,1062977070777671843),(1278,4612140928723895820324),(1279,8707894644217054699652),(1280,860244157368016937),(1281,60755311598650549368684640),(1282,454910296507981849),(1284,1144024266716463193),(1285,14124386227962115924295612256487645190),(1286,130306759041148),(1287,59380540940324),(1289,29140078239749),(1290,549471593689333786),(1291,8449581680390569140357),(1292,1099007517265797316),(1293,950359038520238226),(1295,9003002018100078125204),(1297,1108014716520284262),(1299,1148557008972873936),(1300,139105000005852),(1301,70126146975193350909665413),(1302,9298185936130511175733),(1305,73752924596188818204934349),(1307,3800484178484351311913),(1308,100063477383175),(1309,68613218786218541195608166),(1310,7932928714643804045465),(1311,69218973125754597615665304),(1312,32439150157865),(1313,4612172464368527310884),(1316,119859250946199),(1318,990902429477445728),(1319,16980598910),(1320,990910678767501408),(1321,990909029500059744),(1322,628940038920796285070933737568),(1323,7379521881134630510695),(1324,9076870068531105128550),(1326,9297978736455878959163),(1327,9076626847212990832787),(1329,534855083523274103454310801556),(1330,31435797948646748888268820),(1331,752158315597078564),(1333,486445391383535689),(1334,414379550068875332),(1335,1139536614974365860),(1336,609131788074976354255292801160),(1338,463906499706937385),(1339,67103500519891230627397728),(1340,7416419872882348507272),(1341,7416415375880193605790),(1343,1053944579265757355),(1344,73752592536779443454361757),(1345,55529297059881),(1347,55529297059885),(1349,73752592523266994364440629),(1352,391847256133091353),(1354,1053968221517553861),(1355,105015038714000),(1357,9408965512753543651472),(1358,3691421732),(1359,1134993426082119724),(1360,9408965512203787837584),(1361,9261121310098747441318),(1363,824254399589310608),(1366,102266662256685),(1367,1067482319874031792),(1368,139104798605517),(1370,140204511314022),(1371,7342335617775384059986),(1373,887259710033141842),(1374,14351864145614343290884),(1375,9408965508356436205669),(1376,999868390804242486),(1377,30240126902313),(1378,140203101831270),(1379,117112149655684),(1380,900805694293991495),(1381,4353827965997123420182),(1382,125909316288644),(1383,1026913077574344741),(1384,1148520721666203814),(1388,95668317397088),(1389,46733204037657),(1390,1099007517265797284),(1391,454914145738465353),(1392,55529028624425),(1394,1148536116775272544),(1398,463904850171043881),(1400,7969822190145161560087),(1401,31435871735624143372337174),(1403,46732935602201),(1404,1062975420436652134),(1405,8412471985915394564120),(1406,140203504656567),(1412,756686655309914132),(1413,125357748199465),(1414,3984965149811403948052),(1415,8449410519962276364451),(1416,46732801359897),(1417,4989943235632810845048863850692758),(1418,486444290798067748),(1422,1112518865702125732),(1423,4353823444802960932889),(1424,14647012061240600199174),(1426,50583374045204),(1427,4353895523839958990921),(1431,70124486732196270763614341),(1432,1130524467246309524),(1433,117659959255191),(1437,604184865318429938479321612420),(1438,3837170490052855488520),(1442,128657491853376),(1445,463926292661215268),(1448,8412679162495584509989),(1458,16980025408),(1459,16980025388),(1462,138550679445558),(1463,139098421821464),(1465,139104126992484),(1468,51682885672982),(1469,1139541009933041716),(1471,139105066909760),(1472,99516003876888),(1474,1135035763589218428),(1475,468400752277348360),(1479,604186074244249558057103949956),(1480,9003074083389556687011),(1486,116561655046169),(1487,31435318265738591692202009),(1488,562999987106652228),(1489,3246847647099859902472),(1491,16912474176),(1493,17047715966),(1494,74356833937021490886369432),(1496,140204243247326),(1497,292185285143085369019565654038),(1498,3136275277845490769940),(1499,486447590608248900),(1500,499956736397221924),(1501,396363501016621075),(1502,1062977070777917636),(1503,990910679573102613),(1504,32644834507276465109377092),(1505,563006585048506409),(1508,1022435876964696212),(1510,4949363559935925648426429181608004),(1513,9076622342513851834518),(1516,604183656060523895077528502472),(1518,454910295165779973),(1519,8707854107422362206348),(1520,212947450041573385342862540804),(1522,160627567726412864958653021312499385942020),(1527,1144036915530088609),(1530,604186074354943536047022768328),(1532,75566940623005555088785586),(1533,33249297426088779860983830),(1534,16980074540),(1537,4353854988144777797702),(1539,995412074270556213),(1540,54429986775078),(1543,3984965149812410720297),(1548,3800421139085892444185),(1550,9002835366218879410324),(1551,3800421132487614578713),(1555,4612172457770585071684),(1557,12483272762),(1565,9335115478367811158212),(1567,9408668240540568248489),(1569,468429891147571236),(1570,1071971074013790377),(1573,65288746528717261757423752),(1576,486445941139087405),(1577,563005483657895981),(1580,1026937276964839561),(1586,5704687635),(1587,1148555360443285679),(1588,1139540462795399294),(1589,100617327509568),(1590,1067478470241067140),(1591,1044949476518174896),(1597,8560118009301034123397),(1598,463901001746030614),(1600,4949472509238775234862699766775945),(1604,454889953395261476),(1606,1148553160883134647),(1612,1112518865903722660),(1615,3800421132487614603289),(1616,8449581680390569533588),(1621,9002826357370692771973),(1622,74659729681894429093560452),(1624,1112518866104737967),(1625,130307497607292),(1626,9371972910221762240575),(1627,55528894341140),(1628,486444290798067732),(1629,1148547112965374128),(1633,38387195193896963911598121),(1636,1031445275377049801),(1638,9408663734191557648528),(1640,8449599696438547783828),(1641,130307496837164),(1642,1053962173935091798),(1645,995403825450491986),(1648,9003002018649834406021),(1652,1139539363417989184),(1669,138549739921448),(1670,16912810024),(1678,534852968530387177594783252633),(1683,77078097856988695796269234),(1690,130857723297937),(1695,4353827965996116385811),(1697,1053967671761666148),(1703,8707894651364685750405),(1711,8449581680390435315910),(1715,972888033719558289),(1716,7969817698090406273160),(1722,454910296507981865),(1723,99514124337210),(1724,125357748953229),(1726,9297974257601974780028),(1731,16979066932),(1734,486444289992597549),(1735,55529028624429),(1737,1139539363417530432),(1739,139098421887000),(1742,116561655931021),(1743,9297992278594801811496),(1746,463922444504834121),(1749,125357748199527),(1760,4989943235028163053393220659781640),(1763,30240126844950),(1765,8449599696438547390597),(1771,391847256401567769),(1775,46732801318917),(1776,1139494272165511192),(1781,382835108404863001),(1784,1004350551364132889),(1787,140204577882170),(1789,454889953663721510),(1791,3837377657285250457638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ac29b895307f9 0x42431b8369089a 0x1fd2084c6af0dca 0x14dc01e83fd0112) (w 0xda44de805f0a56 0x276426841218d5e 0x1c5c1af8129090a 0x14f4295836b0fea)) (q (w 0x18f402f83fd007a 0x54090863f0c5e 0x1fe437283ed0276 0x1cb402a87e30212) (w 0x1b3c21687fd0fd2 0x18f443b81c68243 0x1fcc2f98ae50c5e 0x4243fc81210766))) (q (q (w 0x1fa439680550fc6 0x1b3c21687fd0dca 0x1561f6813b002a 0x1f72084c3e10741) (w 0x14ac22841218612 0x103427a83ea8253 0x26120e3c4070277 0x9be1a387dd06d6)) (q (w 0x18fc02f8d8f1b2d 0x1f72206c6370ff2 0x2c45ef443389f6 0x15bc16f85050802) (w 0x22e44d482af136e 0x100623187150ce2 0x1fba227cafb1bc1 0x199c22780830afe)))) (q (q (q (w 0x11d43f184010b1e 0xe744de87f30d5e 0x154c3fa83fd0c7a 0x28a42a4853b0a7a) (w 0x15d2200c6e50866 0x1c4c32a86650242 0x48637284330802 0x26f4200c40d0fc9)) (q (w 0x10cc090868b0d9e 0x2744db84388243 0x1f8c15a8553089e 0x1abc30d8bb10e2a) (w 0x19344de868f0d16 0x10cc51481210c5e 0x26a42ba41218dca 0x113c4db85530e2e))) (q (q (w 0x1abc3f1868b0cea 0x1b945148121137a 0x1f946c78b6e8867 0x10cc23487ef00aa) (w 0x1fe44de86af0fc6 0x1002219c6e51452 0x1b9433087130d9e 0x18f431783fd0a7a)) (q (w 0x29ec13783128803 0xbcc63686770062 0x2d41f5894d080e 0xe4412184f50612) (w 0x1c5c3f786551326 0x1f9436780550e26 0x18fc5148121081a 0x50437d86e5023e))))) (q (q (q (q (w 0x14f420087e90ae2 0x10cc31e862f07fa 0x17841cc87f88063 0x133434b868b17ea) (w 0x11a42ab87ef1762 0x289c18687f5127e 0x4a43f9862f0112 0x4840188537089a)) (q (w 0xc63d187030dca 0x1fa202ac5fd17e9 0x48601887ff0e4a 0x8f2094c0dd03cd) (w 0x323406582b9038a 0x26c5f240cb95a2 0x79e2168b80838b 0x2ff211eca750fd1))) (q (q (w 0xb8c11e87e71296 0x5de0bb81e70fc6 0x6418c829d0fe1 0x2f8209ac137026a) (w 0x230a00dc8db0036 0x177c39b813509d2 0x230a0f3c21f12b2 0x79e2ef81e70596)) (q (w 0x1ccc3a180190341 0xf8a0d0c7790efa 0x6c14e81a103ce 0xe4087810b0b1a) (w 0x25641cf82830b92 0x178c36081070e6e 0x230a0f3c4eb043e 0x55c489423d8bbe)))) (q (q (q (w 0x247411e8037196a 0x1724082810f07be 0xc5439b89590bbe 0x79c10f85e30d82) (w 0x14d45c241e782ee 0xf1c0fb8cc91432 0x1ac447b89210bf6 0x9be22688b4847b)) (q (w 0x159c45a423d847a 0x139411e89170573 0x1a5c09642cb89da 0x14dc295867512da) (w 0x22d42fd84690cda 0x4b602886ab0c6e 0xdc24b8b651009 0x147414186830ace))) (q (q (w 0x79c16588b509f6 0xb2e0bb838702ee 0x178c39b837b118d 0xfb400a8ae5126e) (w 0x79c165823d1242 0x8f60f382cb04de 0x57a045c08b059d 0x7d406d83c1085e)) (q (w 0x1d0455e87770ec6 0x2ac4c083f70032 0x2602053c053014e 0x29c09a808b072e) (w 0x87c2f180930db6 0x29e14e810b0072 0x1d0c02480191745 0xf8c3bc877d0e66)))))) (q (q (q (q (q (w 0x6c14e810b014e 0x29e2f1821f0072 0x2e7423485fb0815 0x1c7c50440ab8996) (w 0x2ac51f897502ae 0x1d0c00b809f00d2 0xf8c3bc877d0e66 0xa7405384cb09da)) (q (w 0x19f42c683df0036 0x1cdc01c81050216 0x25641cf82830b92 0x178c12086c1020e) (w 0x8f40f3859d043e 0x43c4ac406982ee 0x29a04fc21f0bc6 0x1cdc33e81e70b3a))) (q (q (w 0x172408382830b1a 0xe7c04f806909d6 0x178c4ac81770d82 0x13a404540a7843e) (w 0xa740858039026a 0x1aac26289208117 0x23542dd85090d22 0x22c22d83ad163a)) (q (w 0x1b6c0e780a719a6 0xf8c1f680530126 0xf7c00d829d0342 0x41408585830b1a) (w 0xa0c2e487370072 0x1b040838959073e 0x13ac0f3821f0bc6 0x6e0bb809f00d2)))) (q (q (q (w 0x23f2034c4111965 0xd7c455408b8472 0x1cdc2ef88c306ee 0x2ff4455409f8bc6) (w 0x21e446183771296 0x178c39b85df013e 0x24ba04fc2830d0a 0x27e2ef809f0e4e)) (q (w 0x29e3938d87118d 0x2aea055ca6f116d 0x17ec48b85b710de 0x334c05588f709a6) (w 0x1d640c084590e4e 0x640e787330e82 0x25744a583030136 0xe7c00d8133014e))) (q (q (w 0x178c4ac80390d82 0x1a0c3428583043e 0x27c141858b0b1a 0x29e0238294813f) (w 0x1cda04fc72d013d 0x177c49840ab8bc6 0x11fc1ef84c50d9a 0x87c2f186c10b92)) (q (w 0x4d6391809f0996 0x41410f85e312b1 0x177c4894135826a 0x4d604f84df026a) (w 0x203c4ce806909a5 0x1ac447b8937078e 0x27fa034c47f142e 0x285c03488b713e6))))) (q (q (q (q (w 0xc8408288bd08fe 0x87c36082e30b3a 0x139c26f84cb0036 0x1c8c04f87270e5a) (w 0x23f44394069826a 0x22c65088f682af 0x2dec4ff408b81ee 0x285c045887d10da)) (q (w 0x1674034815708fe 0x137c265801b026a 0x1c9c396809f09ce 0x27c26a872d117e) (w 0x18fc09f891c80d3 0x32ea045c61d0c6e 0x1e6c15587190aae 0xd7c1b4897f04fe))) (q (q (w 0x293c326861b0d56 0x9ac40c409f8b22 0x1a404585df123a 0x4d627d881c8117) (w 0x23cc09a8a4d1039 0x178c36085c907c2 0x4d6034801b043e 0x1b040968ac90b91)) (q (w 0x4fe034821f0bc6 0x4fa0afc3e10b91 0x1a42ef813504d6 0x14ac29e8206826b) (w 0x23cc1458501027f 0x178c360815f12d6 0x1874034801b043e 0x4d431f805f0c6e)))) (q (q (q (w 0x4b4498408b8116 0x1b040af88f90bbe 0x248c034821f0bc6 0x1c94461408b8116) (w 0x87c2f1812c826b 0x57c45b412d80d2 0x4d4392812d117e 0x177c10f85e30d82)) (q (w 0xffc124408b8116 0x17ec2058047118e 0x140423485df125e 0x22c490815f11ee) (w 0x6c10f85e30d82 0x22da045c3eb00d2 0x4b6136880b149a 0x57c034801b0e52))) (q (q (w 0x5de36085e3043e 0x17ec20580a70ce9 0x5dc476850108d2 0x6c561805f0c76) (w 0x178c10f815f00d2 0x5dc48940a78d82 0x29e1418585014e 0x177c0bbc7291185)) (q (w 0x14042348d5f0303 0x253a0d0c0690036 0x1b042f1821f02be 0x29e05381a102bf) (w 0x68623485fb0ce9 0xc0c4ae81e30389 0x716141858d05c6 0x6c099821f0d82))))))) (q (q (q (q (q (q (w 0xfac05387cb11ae 0x1ca445f40a78116 0x22a11cc08b03eb 0x204a053c0a706fe) (w 0x26c24a8ba10a4a 0x126400c86851472 0xc5426784750506 0x23f410f85e30d82)) (q (w 0x17ec1018403075a 0x22c1f5806908d2 0x57c28080a70472 0x8e404580690036) (w 0x71200cc08b0302 0x1b0418a8a39073e 0x12c4099821f0bc6 0x22e171801b0032))) (q (q (w 0x219443f86f10d85 0x2ac53a837506f6 0x219c04580690032 0x30ac457408b8116) (w 0x23ac1bb89ec814f 0x1ca404c40ab85d6 0x2ac45888c90116 0x1c9438f8d768133)) (q (w 0x22e04580ab0132 0x14ec00d84f70d8d 0x6603480190116 0x17ca00dc36100bd) (w 0x1a646386e506aa 0x22e441800d1059 0x73204cc3a50955 0x2ae2cc822b04fa)))) (q (q (q (w 0x1e0a0afc2f3187d 0x37c47285210a4a 0x9c414480c70df2 0xc1436f834d069e) (w 0x31e18181d703d2 0x27da06fc6a51475 0x5fc39f41818b0a 0x243416382bf12c6)) (q (w 0x1b6c46d8b3d03be 0x24e10f80530126 0x213c38281850701 0x1a1417585c707c6) (w 0xaa43b88779006e 0x1fc416388a282ff 0xaa40bf83210216 0x87c08381df0e66))) (q (q (w 0x43c1f1410b83a2 0x42c604831b0b8e 0x77c0e887330ef2 0x5fa085c21f020e) (w 0x1ce4486832105da 0x91c04a8bb90092 0x6427280930216 0x1b0410f85e3020e)) (q (w 0x24e36685808093 0x17a04ac28706e1 0xb6402f410786ce 0x5fe16b805e8217) (w 0x17a0e2c20f00bd 0x190402f41d18c7e 0x80e318805e83bf 0x17a107c2870429))))) (q (q (q (q (w 0xa5c02f407780ee 0x8ae143827e842b 0x1f211cc28705bd 0xa1c109407d850e) (w 0x1e603c805e8427 0x17a11ec2870c89 0xb4c02f42478c6a 0x9ae149805e8493)) (q (w 0x17a137c27500bd 0x271c02f427584ee 0x9f61438a7e84ef 0x2d4213fc89d00bd) (w 0x283402f4283850e 0x6760ce805e8513 0x17a145c57900bd 0xa1c36c428d851a))) (q (q (w 0xa56386805e8527 0x17a14bc2870f35 0x9e402f429d926a 0xaa6143840484f3) (w 0x17a15fc8e900bd 0x23ec02f42c79a9e 0x28e051805e8597 0x51a167c8b900bd)) (q (w 0xa1c1334147850e 0x17e597805e84cf 0x1fb2143c3d51185 0x4400482d38abe) (w 0xa1e143891285af 0x220c44680370fc9 0xecc27081d485b3 0x14dc4de41d58bd2)))) (q (q (q (w 0x2b7216fc6ab0c86 0x4c16b42ed8bfa 0x1a243078a1485af 0x85218cc2e5008a) (w 0x138a0e0c87b0382 0xc2413d432188ea 0x1c4c38b865512fa 0xd864d4867084f7)) (q (w 0xd9e3f7803711d9 0x1b941b4c1d10be5 0x1ff401b891686e3 0x31a41ce82d686f7) (w 0x44c0b643818e06 0x10245f7856e8227 0x33841ec841b08c6 0x42c041416d894a))) (q (q (w 0xbc623182f0870f 0x15bc2ba85510a09 0x2a60548baa872f 0xcda1cecd931015) (w 0x1404103439f8a7a 0xf56394880a8783 0x16342c58a0b017d 0x15fc1a58acb0306)) (q (w 0x1e9c4088ac914ae 0x1b3c30686bd101a 0x133c1ea88211046 0x1f74403800d08ea) (w 0xfac093880b006e 0xdc3ee800d0962 0x2fe4058725100e 0x319a1f1c6cf11fd)))))) (q (q (q (q (q (w 0xfde3678ad9071e 0xe0c19b845f0add 0xe3c4a487170a7a 0x336c2b743fd8d9e) (w 0x274031846b066a 0x133c23a83f707fa 0x1404164881907d6 0x208c1f180370fba)) (q (w 0xf54410860d0e4a 0x282c18240639016 0x2b2c0c186850b1a 0x11d4564857f0696) (w 0x5427083bd1032 0x20042f180631022 0x1af440687a7017e 0x208430680370fba))) (q (q (w 0x208c40386cf07aa 0x242205fc80b0e4a 0x1cb405f42c38586 0x1cb440540bf9016) (w 0xcd619e89ea8593 0xcd42a181f9005d 0x57c6668ad900c2 0xbcc357860d01c6)) (q (w 0x202c01b87dd067a 0xbe1ea8821100e 0x20742c583b10289 0x11d42bf83990696) (w 0x5427083bd1032 0x20042f180631022 0x2fc40282c9005e 0x1af43d388070d9e)))) (q (q (q (w 0x208430680370fba 0x202c392882307aa 0x18e1af8820805f 0x18c4028ac317f9) (w 0xbc4008a751012 0x18e1ea88211016 0x73c29582ed0705 0xbc0318a9d0d56)) (q (w 0x183451483d51042 0x2fe40583d51042 0x38e1ea81d11041 0x20c267832d1021) (w 0xcdc044810b1032 0x38c380852b0a6e 0x1c94411860d0d7a 0x176c03183d51042))) (q (q (w 0xb8c05f881d127a 0x2062071c80b005e 0x5427083990bca 0x1f7435e87a71022) (w 0x202c3928823006e 0x1a2c05f881d0bb6 0xe1a071c0e30d22 0x207449e80e303a2)) (q (w 0x208401782e3017e 0x2042017c06307aa 0x2afc267832d024e 0x193440e881907d6) (w 0x14dc19b809f0112 0x1f7435e87010a56 0x1c94411860d006e 0x1abc031880b091a))))) (q (q (q (q (w 0xf54410802f100a 0x14f41e08810805f 0x2dcc19b8a6b0a56 0xdc3ee862f0c7a) (w 0x1c9441183d51042 0x1cb4017861d1016 0x5fc130402f9016 0x1b8c1a64035806a)) (q (w 0x2141be82a102ba 0x1141bb831d044e 0xd4039406385ca 0x18c4038235067e) (w 0x1b4000875d0ed2 0x319440081cf03b6 0x208c5418bdd12c2 0x2ab401b87250fba))) (q (q (w 0xbc40687a71016 0x640482e50602 0x1aac4b081cf1331 0x20240178001103a) (w 0x7844cc881c8003 0x1bdc07a86af039e 0x5141888998806b 0x65c5bc40638d5e)) (q (w 0x2f4c51e81051032 0x20742f48245042e 0x3d4162803500c6 0x208c328860d0dee) (w 0xcf4179802f0e4a 0x20145b280370fba 0x7e40a340358002 0x133c35f87a1017a)))) (q (q (q (w 0x346558125023a 0xd4400859b046a 0xbcc19e89950122 0x1bdc07a86af005e) (w 0x1c9441180370fba 0xd6000880516ca 0x19c0e78b151021 0x1fdc11982630c3a)) (q (w 0x2b1440e83410bee 0x18e0178ab5055e 0x1cb4125817d0349 0xb1402e81e11372) (w 0x207414c80631002 0x2ad43db8ac50726 0xbac18e831f042e 0xd440386c106ee))) (q (q (w 0x1bdc07a8809005e 0x208c01b87dd0c1a 0x44028b650e4a 0x208c0e887f68003) (w 0x1bac0178d8f0e4a 0x2004000835f100a 0x2dcc4cf40359016 0x20743558303039e)) (q (w 0xd7c40282e3006a 0xd6000802f1002 0x4561835f1009 0xd60008bfd006a) (w 0xbc39281d31045 0x202c0008035100e 0xbe23182ce8003 0x56201ac1e113f9)))))))) (q (q (q (q (q (q (q (w 0x208202ec0f300b6 0x47a000c00107aa 0x208c31e862f073e 0x1cb43928a4f0be6) (w 0x440b87291042 0xfd43ea40639016 0x1cb415c882080db 0x1ce40580010e52)) (q (w 0x1ab44de862f0345 0x52042c001102e 0x27e57284ef06de 0x201c32386cf0e25) (w 0x1f74408854d13ee 0x14f404384650486 0x26f404f80851032 0x208435685670dca))) (q (q (w 0x202c00088170e52 0x207403185850d7a 0x278c405872d00e6 0x180444a40019016) (w 0x1ff43e8892080c7 0x1ac047813080e7 0x21607e800080d7 0x2047c36b0001)) (q (w 0x41c000409f86da 0x8dc1378b0e817b 0x54c0308aa6817f 0x2030cad902b2) (w 0x3ce50180e38362 0x12a407ac4fd0001 0x41e00d800081fb 0x2092c3650001)))) (q (q (q (w 0x88441940f181e2 0x45638a808263 0x51e3928ba6828b 0x220c41683df0645) (w 0x1d1c6c7894b0ebe 0x160c34285890e66 0x2d2c53285a901ba 0x1ee445981eb1776)) (q (w 0xc8a0a9c3b30bce 0x22da0aec5830b0a 0x4cc27d8a4d02a6 0x1c8c0008725028e) (w 0x13ec52641538152 0x137c27088b702bf 0x1c940a3800102a6 0x249c05441538152))) (q (q (w 0x5fe6c7882682fb 0x65e35987970625 0x20b2077c0ef0001 0x23c42041a38e52) (w 0x1c9405441a38346 0x74e1f08bb2834b 0x5fe414817f1079 0x2fd20fcc37f10f9)) (q (w 0x1a4c35285b307a2 0x219c60388c6844f 0x133c47a87a88467 0x8de1d483a70996) (w 0x6ec5168afd112d 0x2a740008a4d02be 0x22ba0afc7250152 0xc0c44b82e51076))))) (q (q (q (q (w 0x29340dd864d153a 0x2a442081dd0002 0x8643ab42618e4a 0x14dc33887cf1562) (w 0x14dc66a42638c7a 0x8ec4de426f8a56 0x211dc6e51452 0x1a2c11d829989f6)) (q (w 0x1b94049811f0e26 0x17d406083dc8477 0x19c416789b70456 0xad404e846f1a6a) (w 0x1abc30d8715022e 0x28a44de868f0d16 0xfb42a9862f0532 0x19fa150c6e50126))) (q (q (w 0x7ac41c85f514ce 0x1a3c1f782bd136e 0x19b433882cf0bce 0x18f4231891d137a) (w 0xa841378cd51452 0x24c37b83ed07ce 0xa8629e85530dca 0x1404157c385117d)) (q (w 0x14f466a82630573 0xb2623486e50126 0x9bc16482b9040d 0x952137c6e50126) (w 0x24c38c89a90572 0x140448142b98dca 0xb3c14188bf070a 0x20e42c282b90aa6)))) (q (q (q (w 0x18041f582bd123a 0x24b433885d90bf6 0x11a4137862f144e 0x9be3728093091a) (w 0x9bc47782a10475 0x26f211dc6e50126 0x9be389868b0532 0x274347868b1285)) (q (w 0x1b942ab846f137a 0x40a141c5530c5e 0x261c2fa817b149a 0x2ab400780070182) (w 0x1c5408b82970726 0x1a3c34586af0c36 0x17cc0448a29137a 0x1d5c4db82cf144e))) (q (q (w 0x1b94483809d0162 0x18bc14186710aa6 0x22f2003c2990c9a 0xecc01e40438086) (w 0x1b94003826e8113 0x22da003c62f0c9a 0x14dc5a240c186ce 0x5bc00041038a56)) (q (w 0x1a645588b4509a2 0x1c08185751536 0x38c2ba41178dca 0x45e08b80370242) (w 0x1bdc08b852b0705 0x1f1416b4117800e 0x62c0db816f04ce 0x11941b885750c7a)))))) (q (q (q (q (q (w 0x45c021844d0be6 0x45e00386e512fa 0x504137c3090001 0x244003863d05ae) (w 0x363c5fe4283822e 0xe24514888d050e 0x10c47e88731216 0x1c37282830702)) (q (w 0x6d448585748507 0x45c003828308ca 0x15d40a083828507 0xdc09081b50283) (w 0x45c00386f70506 0x40c13785748507 0x1c08b80910506 0xd7c4e88168822f))) (q (q (w 0x1c6432a826e82d3 0x1c37b8141022e 0x5061b58168822f 0x79c0b4c96b1125) (w 0x5c41ed8c7b02fe 0xadc0a08aad068a 0x1c644be8191013a 0x1874330866b0cd2)) (q (w 0x17cc1b887c50902 0x11bc2ad811f14ee 0xb5c37285691452 0x23408b8463000e) (w 0x15a4231800705ae 0x47c08b8469002a 0x23445f41e78dca 0x22dc442858513ee)))) (q (q (q (w 0x1c0f388c3168a 0x47c234801508c6 0x1b9408b85691452 0x327c51b88f2811b) (w 0x31ec1ee817f02d2 0xd140b8826707b6 0x2740a082b7155a 0x1a20a0c48d0322)) (q (w 0x19a40a0851b05ae 0x17cc1b8861d0cd6 0x1c6453b869912fa 0x23432380930e26) (w 0x156c08f80070dee 0x28a4234846f08c6 0xc437281170ad2 0x236367834880d3))) (q (q (w 0x1c6434586611379 0x350a049c6e50e2e 0xebc44440898112 0x4441108271076a) (w 0xc7c18e807107e2 0x22428584d102b6 0x230c17585e107c2 0x224c3e988df1156)) (q (w 0x8ec30e81d114d6 0x1a2c34c870f137a 0x1b94514811f000e 0x6046a1407186ea) (w 0x1a440c8851b19aa 0x198432a89bd013a 0x10c03887130c8e 0xd6448f809312fa))))) (q (q (q (q (w 0x234034846509ee 0x11bc23485691452 0x47c08b845708c6 0x1a626580070dca) (w 0xb9418181eb013d 0x15246d2889f10da 0x140425989bd0d5e 0x1b942f9804300d2)) (q (w 0x4442bf88f28223 0x12cc514854908ea 0x17cc021850100d2 0x9fc38d41118dca) (w 0x7940f580771072 0x19541728303013a 0x335411d88a710ea 0x1c0218111123a))) (q (q (w 0x15b429e85530a76 0x1b942f98a290ad6 0x1a425989bd0d5e 0x2b3c1224111824a) (w 0x20aa08bc443107a 0x914172817f0712 0x1ef419381eb0606 0xb3c33882bd022e)) (q (w 0x85c2a9856b0b1e 0x1764345868f01ca 0x1abc088881b061a 0x1b942598a29137a) (w 0x44637b80690a76 0x7940f582cb1059 0x219c45e80db0616 0x5060928042822f)))) (q (q (q (w 0x14141438117006e 0x26f435781110062 0x28a42b5853b0be6 0x44637280690966) (w 0x3940b4c6fd1069 0x179c04486510e16 0x140423288cd0fb6 0x335416b83ab074e)) (q (w 0x241400980090022 0x44431e81d106aa 0x14ec29e84b31452 0x1a600386e500d2) (w 0x39438585d902d1 0x441d583a70da6 0xd5448280130012 0x194408f842b0a7a))) (q (q (w 0x74431e80070dca 0x25f40388a9a8113 0x23cc22b8071811a 0x15cc06480931226) (w 0x14ac04382070ae2 0x1c3728d430a7a 0x23631e863700d2 0x22435e861d141e)) (q (w 0x242c03a890e81cb 0x4841ac84d709c2 0x1c3728087173a 0x135c466407580d2) (w 0x1d429d853d19aa 0x1d2203ac63d000e 0x33541d484cf004a 0x14f400980090022))))))) (q (q (q (q (q (q (w 0x1b343d440258a76 0x2400884cf046e 0x81c295890b0026 0x1b9403a8025010e) (w 0x9631e8069000e 0xb5c41a83a7024d 0x1d600980090022 0xd62088c007027e)) (q (w 0x14f40d7815714d6 0x29ac3e0411f8dca 0x2400888cd084a 0x7ac088811f0026) (w 0x1a400380e512d6 0x74431e86370c3a 0x22435e8025011a 0x115c0388092811b))) (q (q (w 0x15cc06488bd116e 0x14f404382070ae2 0x940468103168a 0x1b9431e80890d7a) (w 0x26f2012c069000e 0x1c62b980c91542 0x1a4372853d0a56 0x1b940384087804a)) (q (w 0xe0a038c02500d2 0xe0c03840898dee 0x23600380870dee 0x22600380870111) (w 0x24e32a82190ce1 0x231441a80b91199 0x350c1d383ab1036 0x26f435788711452)))) (q (q (q (w 0x2400980110112 0x942f980870e92 0x347205cc0070dca 0x2e2072c4690126) (w 0x39446685e71b4a 0x28a44de8d430d16 0x14ec2a98cd50112 0xe941d3808d0a92)) (q (w 0x2400882d70e92 0x1a40038b450026 0x21c37280250be6 0x21e4fb8384800f) (w 0x22f445f89750731 0x247c38180870f72 0x176414380c10b0a 0x20b401b8836810f))) (q (q (w 0x10c06580a08113 0x23401b8116811b 0x21c6b383470112 0x19d41f58031050e) (w 0x191c2c78ad9013a 0x6343ab86af0a76 0x26f403882630126 0xb7c2318ab10f9e)) (q (w 0x942f980070a6e 0x1c02003c6e500d2 0x112a012c6930d42 0x152018c4690bae) (w 0x18bc20e85910d56 0x1a60f08b4a80ab 0x54c0f587730241 0x2b6427b8a6280e3))))) (q (q (q (q (w 0x1c038809e810f 0x50439280899b0e 0x1074317833b026a 0x6da046c0070152) (w 0x15c40c689b7082a 0x1c05485b10f9e 0x4d2049c4630c7a 0x1c05487250112)) (q (w 0xc4c0e6878c8113 0x97c12d825304fa 0x11940db8a548143 0x2e6356800702da) (w 0x2e42e584ef0125 0x19c41f48091012e 0x945b3836b0142 0x118c15885f50b62))) (q (q (w 0x1bac34f869d0d5a 0x18f404481410be6 0x1c054808d0a32 0x5cc0a1814a804b) (w 0x13bc10889830f9e 0x24404b80b88127 0x2ab4085867107d2 0x1bac23182b10bea)) (q (w 0x17cc34f80250126 0x18f404481410d5a 0x23428c85b11562 0x9600a80070152) (w 0x2361b6872504cd 0x1c0548089004a 0x219c541882c804b 0x2a409a87251136)))) (q (q (q (w 0x1c44334089800e 0x24e05481350e4a 0xac430081250111 0x1c05485190c7a) (w 0x1682050c02508d2 0x2e600380a90126 0xe1c044cbfd0111 0x18bc065c33b0172)) (q (w 0x9601280a1083a 0x2a2050c1ed0c41 0x9601280070eca 0x9601282991169) (w 0x11342d8803117e9 0x18dc214800b0a6e 0x1c05488b50d56 0x180c1f340e5804a))) (q (q (w 0xd7c1158a59045e 0xaac13582390126 0x192c460866f1a6a 0x1c01280310282) (w 0x794480403181ca 0x24c433882d04f2 0x1c0401886af0bee 0x1b9c0a087250532)) (q (w 0x2a40728135004a 0x2ff43e14031800e 0x794049830306da 0x2a43928867026a) (w 0x2512049c0e5000e 0x1c413b410383d6 0x94049882d0bee 0xc428c8463026a)))))) (q (q (q (q (q (w 0x1c054872510ce 0x96047814101ca 0x94246808d0001 0x9600380a90832) (w 0x26dc018c1ab0001 0x219c4418ae1105a 0x14ac45a87251186 0x1c600380a9004a)) (q (w 0x1a9c34c8b130665 0x26a40c381890a36 0x219c1498944811b 0x1214244812e8127) (w 0x5bc156851b065e 0x26dc0db809d068e 0x1ba42b68071011a 0x2ec4d480250a56))) (q (q (w 0x236392809280e3 0x1c0205dc9b704fe 0x15c428d866b0d22 0x1c405d8187031a) (w 0x22d437480070152 0x220a038c0250a56 0x39643380bb9b1e 0x22d417d81350e4a)) (q (w 0x11a40d780b88223 0x4441ad85150ae2 0x22d437480070152 0x22f2088c0250a56) (w 0x4d4392886702a6 0x2ab40888465022f 0x2b640d882490556 0x9429588b500e2)))) (q (q (q (w 0x23c4d480070152 0x54c085808880e3 0x4d43928867117a 0x2a4012852b116a) (w 0x6a2044c121000e 0x224240846514a6 0x14ac45a86e90242 0x232044c071004a)) (q (w 0x19ac2ba853f136e 0x1c420d833b03a2 0x14ac45a80070152 0x5244db408d804a) (w 0x281445b809308d2 0x1c40d28867117a 0x22d404681350112 0x1c05480250a56))) (q (q (w 0x219a038c08f013e 0x281445b405980b2 0x16602c81410e4a 0x9429580e30ae5) (w 0x106c06540898242 0x23c012852b116a 0x26fc08b80a8811b 0x224288800106da)) (q (w 0x9429588b50242 0x2e2044c08f000e 0x23c012852b116a 0x74404680588173) (w 0x14ac45a81350172 0x23c00380a9004a 0x8d413240598112 0x31444d780930bb2))))) (q (q (q (q (w 0x1c94461886703d6 0x4040db820f016a 0xeb42b881730a7e 0x18740e8846914a6) (w 0x6bc0d689a319c2 0x16435684810676 0x1c420d80890266 0x22d400380a9011e)) (q (w 0x202cc0250a56 0x1c0d240718366 0x219c6c688b68113 0x18740e880891186) (w 0x23c20d833b0486 0x164012852b116a 0x2261378a7680b3 0x16604f80590171))) (q (q (w 0x40b28adb1135 0x1c9443388bd0aa2 0x23c00380a9004a 0x2341ca81d08127) (w 0x24c45f8321116e 0x22f443381350242 0x22d404787251106 0x1c05480250a56)) (q (w 0x54c04f408d80b2 0x1c9443388bd011a 0x1c054808f026a 0x236012852b116a) (w 0x22d404780e51185 0xcec0e880590a56 0x1c94012808d0836 0x25ea003c0070152)))) (q (q (q (w 0x154446740258a7e 0x236377892680b3 0x231a049c2750c35 0x7cc02140b586f6) (w 0x842021c03705ae 0xc1405cc0cf01ea 0x1ac429a8a328197 0x406275800681cb)) (q (w 0x2542088c0fb0001 0x14c400041018202 0x47e00388f6822f 0x6ec000412f8bda) (w 0x4fe1ae8000826b 0x20a0c5330001 0x5262ba81438a5a 0xb1a0a5c007174d))) (q (q (w 0x14a42544153848e 0x19b20b2c48108ca 0x1ca44974169853e 0x5be396800682db) (w 0x1a84551416d82da 0x5ce29d80a882e3 0xf5c0c986a301c9 0x11a42fd8d5f1432)) (q (w 0x1ac40fb8243078e 0x1ca4003891681cb 0x163c054417f8e5a 0x1ed421583e68303) (w 0x3e607c8000830f 0x8520c4c18f0581 0x371c3d941918ba6 0xc0a01dc0390076))))))))) (q (q (q (q (q (q (q (q (w 0x63e6ef8c65031e 0x20ba0c9c46318dd 0x25da07dc0fb01d2 0x14f4184827f0512) (w 0x11a41038a530aa6 0x8920d4c4fd0486 0x545728921054a 0x1d9c02288f70b0a)) (q (w 0x6ae3eb88e30e66 0x6ac0468289057d 0x7bc0ed884101a2 0xb940d4830303ca) (w 0x27c000803702fe 0x454f8729034a 0x5b43968729013e 0x191c4fb8020811b))) (q (q (w 0xe24134883b0bb6 0xdc02287250152 0x363c44b87d703d6 0x1c3948a87115e) (w 0x5b449e86850e5a 0x94447b41a9811a 0xeb42d489af0bce 0x6a449084ef094e)) (q (w 0x5fc27e81eb0e52 0x1cb40038001006e 0x24f43428cb7019e 0x402046c08d02da) (w 0x5fc27684eb01ca 0x2a20d4c08d006e 0x3a400041ab8a7a 0x6b62a2800081d3)))) (q (q (q (w 0x23401b817f116a 0x25840e7821a835f 0xfcc45783ad05ca 0x2b9449083e10036) (w 0x427e81a919a6 0x1ca447b8053025e 0x2340728015035e 0x362097c03702fe)) (q (w 0x2484036812f01ae 0x1c9406581cf0152 0x22bc17289610c56 0x167407288f70036) (w 0x1f5c01b817f0d62 0x6bc068800111c6 0x6e396808d0e52 0x93c54883790261))) (q (q (w 0x2fec25b82a70d0e 0x238c3eb81a903a6 0x23dc0228a130bc2 0x5fc046872d01ca) (w 0x6c0d78729006e 0xe6c192883280db 0xc140c481d70d0a 0x4e409b810d0616)) (q (w 0x178447187d700da 0x6c0228a1301a2 0x1cb407288f7009e 0x1ca401b817f011a) (w 0x93444b404f835e 0x13bc05c8a8112ba 0x1b627e86b108fe 0xf841f98053009d))))) (q (q (q (q (w 0x6a42f0806d1242 0x1cb407288f70002 0x1ca401b817f011a 0x61c0d2404f835e) (w 0x23439680e5009e 0x185a027c03702fe 0x349c377876b0086 0x1a5437a87250152)) (q (w 0x13c34e86a10d3e 0x1ac409983ad079a 0x1cb427e8729011a 0x10e000803702fe) (w 0x1a7c3588a8b1bed 0x13f40218729034a 0x5fc046872d0002 0x17f42dc404f806e))) (q (q (w 0x11542c981cf1082 0x1ac406780fb0616 0x1ca401b817f011a 0x10c00d8001035e) (w 0x73c4b088ae8037 0x32cc2a488d504f6 0x1a8c2398481164e 0x225c367801b095a)) (q (w 0x1c9405481870a9a 0x10c12b8921009e 0x1cb407284fd11ee 0x1ac439481af0002) (w 0xdc0bf8045011a 0x1a6c4c783128037 0x133c1cc40438d16 0x1ee446188b71b56)))) (q (q (q (w 0x15ac5ec404f917e 0x1b634c868b0aae 0x22f2046c007118d 0x13b408040cb82fe) (w 0x366359885281af 0x230207dc20b1315 0x1aac4cc41018c5e 0x4be359892a821b)) (q (w 0x72a05bc69f016d 0x17ec3c440ff81fe 0x4de2c881528263 0xa5209ccac713e9) (w 0x17f44e541538216 0x61e005820c82ff 0x1e7208cc5fd0231 0xd0402e418994ae))) (q (q (w 0x2fe0fe80be80bb 0xa42031c2dd00c5 0x1aac0dc41a585fa 0x6be33d83168353) (w 0xdca0d8c5fd047d 0xcfc03041b38a02 0x44e364811280c3 0x74a0dbc6c513ed)) (q (w 0x1b8418c41b98d8a 0xe601c8a0a8377 0xcb20e5c6c50731 0x1bc405441cd8d8a) (w 0x74e36780a883a3 0x2a20f3c6cd0151 0x1bbc05441ef8dda 0x7de32880a883e7)))))) (q (q (q (q (q (w 0x2a2106c3890151 0x1934054420f8e22 0x86e32a80a88433 0x2a2110c55d0151) (w 0xe3c05442258722 0x8de1c680a8845f 0x2a211dc38b0151 0x154c054423f8cb2)) (q (w 0x93638c80a8848f 0x2a2127c7150151 0x1c4c05442518e2e 0x2a638e80a884a7) (w 0x212bc7030ac9 0x584000416382c6 0x96e2a3800082c3 0x2073c0e70001))) (q (q (w 0x5e400040e181c2 0x5d60ba800082f3 0x2076c0ed0001 0x14e4000407980f2) (w 0x60bd800084bf 0x19b2063c2e5018d 0x52c234817b8302 0x52e2f688b70bc6)) (q (w 0x6041258047038d 0x11a40d0866d057a 0x314c45b40478e3e 0x222c46141c78486) (w 0x15c416a87568497 0x22dc234808314a6 0x6dc45f424b8496 0x5cc2c2864704c7)))) (q (q (q (w 0x118c20485f70ce2 0x266c45b83d90326 0x602133c8c3070e 0xb3c0c982698bea) (w 0x118c204824704fe 0x2abc41f426b87b2 0x15c40c681ab136e 0x6362348a530c02)) (q (w 0x6ac0048c530405 0x15c2138c7270e3e 0x1a3434582530cc2 0x22dc13883d884eb) (w 0x230c35a8867031a 0x128413a843d0d62 0x63638f87270946 0x63441685e9181d))) (q (q (w 0x230c35a88670c3a 0x15ba0c6c3ad0d62 0xad404e846f06c2 0x1a3c10c861b049e) (w 0x16aa138c68d0d16 0x2d141e7826b0c4a 0x6ac1238271107e 0x128c25087270e3e)) (q (w 0x219c41681e5031a 0x9ae35888c30d6a 0x9442b9821b152d 0x1a3434582530192) (w 0x7ac312824a84eb 0x9c45a283cf04ce 0x9d40d5824704d6 0x1c7c25084a3031a))))) (q (q (q (q (w 0x230c35a88670e4e 0x86c04e418d8d62 0x111433880af0497 0x9c45a284630f9e) (w 0x602057c2470356 0x17645864267941e 0x77c0f58267086e 0x230c35a88670e3e)) (q (w 0x2ea133c61d0d62 0x1ad4433871f045e 0x22da05dc6b11186 0x274031826b9116) (w 0x80c12781eb0176 0x1c7c346868b0c22 0x1ac446186b510ce 0x71c5df40638c3a))) (q (q (w 0x18c5a281df04ce 0x1ac446186b510ce 0x91c4db81ab031a 0x602031c7270e3e) (w 0xb3c05dc6470212 0x2bc45b81c70ad6 0x219c4db80630106 0x63435888c30d6a)) (q (w 0x1c7c0b988bf048e 0x9a433a40638e4e 0x71e121856b0ce2 0x155c5a282190ce1) (w 0x9fc0e380af0a6a 0x2be35881ab048e 0x64441820d1201 0x94c12886470302)))) (q (q (q (w 0x219c0f2868d0d16 0x71e35888c30d6a 0x17a40c689ab015d 0x230c35a886703ca) (w 0x1c7c41681c70d62 0x86c12740af8e4e 0x71e0f284ba831b 0x1ac446186b510ce)) (q (w 0x2be057861d105a 0x60445b8109117d 0x94c12184ef0c8e 0x1a2c29481ab04ea) (w 0x42635888c30d1a 0x90c2778263116d 0x6045a285850812 0x1a2c12986470432))) (q (q (w 0x42435888c30d1a 0x42407a80628213 0x18e393871f015e 0x3112057c203059d) (w 0x2adc5114263936e 0x189413188990bae 0x230c56f88b7015e 0x147411985570d66)) (q (w 0x91c2a486f70d16 0x22fc23a84cf0d7e 0x18c065872702e6 0x3222133c71f0432) (w 0x230c14982bd042e 0x175c0c386730b9a 0x9a6416868b0d1e 0x290446186b310cd))))))) (q (q (q (q (q (q (w 0x220c106889b1786 0x1ee43f482690092 0x93c03180cb1166 0x1a34345871f0432) (w 0x9a6416872708d2 0x9a428080e30add 0x91c2348263015e 0x99c38f82190e4e)) (q (w 0x5cc14788be84cf 0x9c614989fc84d3 0x274461846f015e 0x165415b85f70016) (w 0x22dc1f3826910d2 0x1a3c10c824f04ce 0x5cc123868d0d16 0x18c06587270e3e))) (q (q (w 0x230c138843084cf 0xadc2fb800b013a 0x6042e88595049e 0x91c346868b0d1e) (w 0x99c5a280630196 0x5cc1f388b70356 0x22dc2bf87270e3e 0x5cc45f84750a92)) (q (w 0x1c9c38f80630196 0x18040c9846c84e3 0x2b45ef4277936e 0x1acc1e286390466) (w 0x1bdc16d8bc31186 0xfac13b882d00c6 0x99c5a2827102e6 0x1c9c38f82470356)))) (q (q (q (w 0x7041878330815b 0x230c35b8bc300ee 0x2b42fd865f0cce 0x18c37b868b0d26) (w 0x20b400c8883041e 0xfac10d809d04ee 0x99c5a2827102e6 0x1c9c38f82470356)) (q (w 0x2f0c21840778c8e 0x20b423088c3013a 0x2b65a2846304c6 0x8bc44d876f1105) (w 0xdd441680ad0476 0x1a2c03b824f04c6 0x2d1423182470d1a 0x1c9c38f81ab04ce))) (q (q (w 0x37ec416407784e2 0x77c15e82171186 0x19cc2e6846104c6 0x1dc2eb81810cda) (w 0x99c5a2846304e2 0x1a2c34781ab048e 0x2f203bc7270e3e 0x1bdc46186b71786)) (q (w 0x4c40e78046815b 0x2b42fd83c50c72 0x94c39381810bc6 0x1c7c345868d00ee) (w 0x64c09d404780c6 0x2744db827700ca 0x22fa032c60108d2 0x95417584f51522))))) (q (q (q (q (w 0x8dc0c588831136 0x20b2056c375044a 0x1fa4056804700ca 0x604234821b0366) (w 0x1a2c346825104a6 0x11e38f872700ee 0x2d1409dc0710291 0x1fa4056809d008e)) (q (w 0x94439384690366 0x1dc12982190436 0x11e38f868b0d1a 0x9540c580710139) (w 0x18c39384b10a0a 0x1dc129821b04a2 0x11c38f868b0d1a 0x97c5a240ad8266))) (q (q (w 0x1c409d85750293 0x22fc2648195013a 0x9443938691015a 0x11c00a82190436) (w 0x1a3403b82530302 0x230a056c71f0d16 0x22fc35983e10742 0x9542ba84f70466)) (q (w 0x1bdc05687e915b2 0x60410d86470e4e 0x1a2c346807704a6 0x18c02388b70e3e) (w 0x8cc359804e815b 0x2740ca80250992 0x2b4231846f168a 0x60435e8047002a)))) (q (q (q (w 0x94c128821b0432 0x1c9c03180cb00ee 0x1a44346868b0e3e 0xc404e40258dee) (w 0x13e2b980c9008f 0x1a4c4b7822f0139 0x3843e440638d16 0x39c3e4407781da)) (q (w 0x191c12640ad81f2 0x386081809e8193 0x2a60e8820d0151 0x3b607880f5094d) (w 0x268a081c20d049d 0x4443e4418b822e 0x14a44d140e981d2 0x64e0788a1e8223))) (q (q (w 0x133c2b98173117d 0x38446141958996 0x34d411c41c1916a 0x1f64325854b0566) (w 0x96c5a2810104f2 0x175c44d85f10282 0x22dc172861d1106 0x35439a877f15c2)) (q (w 0x9043dc85e903ca 0x40206ac1c1000e 0x50415482130386 0x1eec0d48033013e) (w 0x230c005810d00a2 0xc0412081c101aa 0x2c269816881ab 0xd5c391824e821b)))))) (q (q (q (q (q (w 0x220c17285f11136 0x230c0f28ae10606 0x40432584af021a 0x14bc6748b7f06aa) (w 0x35406580070a82 0x112437589008203 0x40445a88c303ca 0x35606a80cb0d5a)) (q (w 0x354463871f02f9 0x18e43168b45139a 0x187406a81c71186 0x43606a89cc8203) (w 0x354463871f03e5 0x2b3c25d88c28283 0x5045a281df0c72 0x40430a861d0482))) (q (q (w 0x119407880fc8203 0x6040b0825681fb 0x111c2ba800109ee 0xbbc21f841b0f9e) (w 0x1f542d98bf50066 0x94214800b01c6 0xc2c4b080cf1136 0x4b41f6826d091a)) (q (w 0x35446389cd0202 0x73c01287d48067 0x35408088c70066 0x2a541f38a228067) (w 0x134c0c5869908fe 0x119407e80f101da 0x10a401980cb0d62 0x3544e681010016)))) (q (q (q (w 0x1408389868067 0x18946bc83d90002 0x1f3c2b981c714a6 0x119407880ed01ea) (w 0x3544e680e3118e 0x7520a0c0331186 0xecc3118bbb0252 0x32c09681c709c2)) (q (w 0xcc46185e90282 0x231c45987b9139a 0xf94011403381aa 0x136c2f780cb117e) (w 0x1fa426580d709ca 0x126439e83be8047 0x2c440f186870e82 0x34606880db0ee6))) (q (q (w 0x85c2f8800b10b1 0xc2c14088830172 0xcc3f481dd1586 0x1ac445b8429021a) (w 0x3562ec814a8173 0x2ed42f8804d034d 0xb84441876113b6 0x2c4457b8b2101a2)) (q (w 0x32c06d80d51382 0xd1c3f488b30f72 0x1674080810d0602 0x8e12080330046) (w 0x1ac44b081cf0fa9 0x2be405c81071136 0x231a011c1010046 0xa6c114404d813e))))) (q (q (q (q (w 0xba41dd8281076e 0x14c57089c10d0a 0x1fa445987b90606 0x230c0f285e90066) (w 0x123401040b98046 0x1dcc06540218f72 0x17a40f280b90042 0xcc3f480231186)) (q (w 0x8e2eb89d28043 0x19d42ba803104fd 0x6a432581688067 0x1441a886370016) (w 0x316420540b9800e 0x59c08d40d18806 0xf5c2ca40d58022 0x1a740f981ef0203))) (q (q (w 0x74c129410d83ee 0x4a616b8b448237 0x4340be81f70201 0x155c0cc86088203) (w 0x17dc0fb8253049e 0x210400c88968283 0x5860a181288297 0x95428785bd1199)) (q (w 0x2d120b3c4cb09c2 0x50c1c181698e52 0x59a0ccc4410c22 0xea404c416795b2) (w 0x1ad400480130022 0x266294846501ee 0x69e5ce84e10fdd 0x40a0d4c96b125d)))) (q (q (q (w 0x79c195410383a6 0x79c12941c182e6 0xecc5e041c782e6 0x24bc48b85e709c2) (w 0x50c05141d591ee 0x55c0f1c1eb0147 0x187428e8bc10b5a 0x1a1449e80a2841f)) (q (w 0x28c0f185a68147 0x187410783b302ae 0x28c27080ca8147 0x7bc46640a381ea) (w 0x86c0b3415783e6 0x197c30886630cc2 0x133c0d388ef038e 0x59e220815711da))) (q (q (w 0x18440f1c1431199 0x78a107c0a30882 0x256a0f1c0a30882 0x8a608d88871272) (w 0x31444486dd0df1 0x7641148549096a 0x11d43df88cb0b3e 0xee400f81c711de)) (q (w 0x2c9430e81d51486 0x1afc28e88ed14da 0x55c10781c711de 0x80c30280a302ce) (w 0x1c07a844103c6 0x21b4394826c803f 0x75405188ed003e 0x1c28e861d01ea)))))))) (q (q (q (q (q (w 0x4340a08830803f 0x36ac2f38b0b0302 0x7e220801f0bb2 0x752051c16d1185) (w 0x1c28e861d02ee 0x5a200fc01f01ea 0x2e1400f862d0882 0x18b42208143000e)) (q (w 0x13dc094401f803e 0xf5c0b981e7097e 0x100c2808128818b 0xf5c0098011074a) (w 0x110431685fb138a 0x2e12008c01f08d2 0x4e003844102d2 0x59e0e9822f049d))) (q (q (w 0x226468587290351 0x7c30e85d70c02 0x4c10180070022 0x161449c80a682d3) (w 0xa1c05a82d908ea 0x8dc12a82430196 0x91c126811b1352 0x1c2348d0d04c6)) (q (w 0x3d406840a78d7e 0x11041f580a70a02 0x29e00f84690ce6 0x1c05381411a19) (w 0x230c1498a42814f 0x187428e82410e52 0x37fc49741418406 0x50610180070282)))) (q (q (q (w 0x5042f48177125d 0x1c0fb85cd042e 0x11a433982bd0c26 0x1ca444c4141803e) (w 0x5040d482410c3a 0x1854003861d014e 0x4400981690406 0x440fa89208023)) (q (w 0x312008c143000e 0x71c34f81f303de 0x460cc84410022 0x8441640138e3e) (w 0x44009806e814f 0x1be3378013800e 0x71c0f981ef0705 0x12420a0ca6d1242))) (q (q (w 0x126c23b84790142 0x179c27083b3092a 0x147401188f703aa 0x167447187d70026) (w 0x28600380f5122e 0x286050864b0269 0x240a068c43501a1 0x231c0f08469058a)) (q (w 0x180442085850bb6 0x5cc12a4169800e 0x231c05a872501c6 0x1c0b483eb02db) (w 0x5b20b4c48d08d2 0x5a406883eb000e 0x123423480a10b3a 0x34428080b481a3))))) (q (q (q (q (w 0x93a068c007091a 0x71c1f341698302 0xddc463416d8b2a 0x21d2039c073115e) (w 0xd8a0bbc8bf0036 0x24820ccc16f0036 0x1cb42778897037e 0x1c01b80cb0e52)) (q (w 0x338417982e10e5a 0xbe416986a70d26 0x32c099819905ee 0x5bc45741a9806e) (w 0x66417a87290352 0x66607a80ca82df 0x297445741a9806e 0x75610c861a837f))) (q (q (w 0x5be0b7872d0351 0x6a627b82470981 0x127c1e989e51275 0x78e071857683b3) (w 0x21f40fac723000d 0x1c7c0fa88c6841f 0x95e11783308453 0xcca0bdc5f702f5)) (q (w 0x27212dc1d3041a 0x322133cad90e0e 0xdd425c8bfb0a92 0x9b63608b1e8193) (w 0x13bc0b98409081d 0x191c00c818084e3 0x9e61fc857684ef 0x6e213dc173128d)))) (q (q (q (w 0x96c1988105042e 0x6e60e982fb041a 0x6ca01cc1830071 0x92413f81b3848e) (w 0x9f612385748493 0x6360e8823b0319 0x8de15d82370139 0x860f28b4b0041)) (q (w 0x9fc10c82030cdd 0x91c0d580090bea 0x15cc3e780a707b2 0x3d40788465094e) (w 0x20b445b80210196 0x15ba010c0a301c6 0x1404234812d0332 0x86071802107da))) (q (w 0x15cc0a881731665 0x5f60f9817c814f 0x840ccc0bd10cd 0x8644b580228043) (w 0x50c12f8013168a 0x22dc28084690ade 0x28c31280e313fa 0x47)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990879889287708812),(1,1031440325292630162),(3,2072672),(4,128657491853445),(5,15638241382),(6,100616656592982),(8,130306959982688),(9,15906611296),(10,13423403111),(12,60480052191273),(13,4362510361),(15,1067474621144481888),(16,564551438443828428613429493804),(17,37886101400538133457269854891678179364),(18,16442695744),(20,6752319071829623316532),(21,7379521881134630494280),(23,8781713141308351840300),(24,10805829728),(25,71335183646433400054349868),(26,4612140928723895820329),(27,5704785945),(28,1927039382102855715632537296625685),(29,12214247431),(30,31133566489232894897692717),(31,65289853472984818926297241),(32,9999671349),(33,74657847821232495856713768),(34,974901),(35,95668317323360),(36,255041340201673087950111580166),(37,20771398466877199747995272954974978054),(38,8322023468),(39,999920078052245600),(40,16980599013),(42,9335110973117775282345),(43,824258248953741414),(44,8117553798962057125984),(46,7969808684294551576709),(47,70124486732194070666453036),(48,65288746551240207293907040),(49,74053458720922223359688830),(50,61964864630086630942498912),(52,3800484189480675549225),(53,527426234952074045781106040964),(54,611611296406903128170872504416),(55,1071984269495500896),(56,10805715040),(57,9298122885734654246967),(58,70730204146716775429972008),(59,89070710726720),(60,9463439404),(61,5132034007548562481046757296480276),(62,918813498284212269),(63,74356907723997784650727572),(64,981886983952621701),(65,1062960024790573152),(66,14295670933),(67,64986551989824697419333728),(68,67103500519891231566921824),(69,689098026283089960),(70,8322285632),(71,2072757),(73,75566645439072129009442860),(74,138550948823085),(76,70730314867715269306032224),(77,531454995149791251),(78,11678236816),(79,2072620),(80,8154019383015287554093),(81,1867876),(82,31435318265738588806365201),(83,36558151335218112317509066960193699936),(84,9076870063034755113086),(85,8670771451595771379875),(86,99516675170368),(87,1071985917890379820),(90,138552693424252),(91,959382731389051049),(92,139103590482022),(93,1076429586952806473),(94,1482796),(95,8449433042359063699500),(96,116561655562312),(98,70730204196261326381629536),(99,309504959385030716764241199110),(100,2555875795345253558786373227896854),(101,1736788),(102,7785381783651287769232),(104,66800567683327778716557357),(105,20771236202649517957442891528949252100),(106,70729687520766035332595859),(107,13422501913),(108,1031424932129874068),(111,8375637053915691892838),(112,139094999433269),(113,10805780576),(114,125908377215072),(115,12147925139),(116,117108861214784),(118,972894630654976096),(119,12147957909),(120,14295441557),(121,7416419872881677336672),(122,14832803936),(124,12147925125),(125,1062975419631083653),(126,1098995421160874080),(127,959367338091946117),(128,589330189420595642534363709536),(129,1126030761277186174),(131,1531948),(132,9039904512341401403456),(133,11879653420),(134,9261337509270549151846),(136,9002997515050206527584),(137,391848905400533023),(138,1338772741642229448518014897012740),(139,14832853205),(140,1031424931324518553),(141,1126030763625996414),(143,109959485063240),(144,139098422247448),(146,2072763),(147,905332388095271008),(148,128657491853464),(149,968374536876777616),(150,46246024718670291624525877),(151,1031424932129742981),(152,125907840344228),(154,128657692524640),(155,1058471820808724524),(156,8117540287061851127940),(157,999919527759323232),(159,1532085),(160,41875509627918102196711690596690600004),(161,14832853088),(162,9003002018649834012804),(163,2064511),(164,1053963823470084160),(165,9297978760649094578279),(166,70124191552762045392953493),(169,125908041408556),(170,534850550051423518200377278596),(171,1130515670078832712),(174,891813342875525219),(175,4624887092308903265530597916188708),(176,1053963822531018848),(177,14698111123),(178,9002997513396912554080),(179,1126030761008685182),(180,1126035159524556902),(181,990910679572963476),(182,5071211539351892587326175722651744),(183,12013019161),(184,1130507972424163494),(185,122609975935072),(186,1220749),(187,117659824472089),(188,1810581),(189,1062963872611156070),(190,120404979794016),(191,1099007517064077481),(192,16040050790),(195,129207985897574),(196,900820541056557159),(197,1098998720098902164),(198,135252481007742),(199,119989023840511192033763334),(200,584362711161498060632718368812),(201,1098999269787607193),(202,66496823604414527245557824),(203,69217792390006044389163048),(204,4295393324),(206,1031441426146467884),(208,1062975419631140960),(209,12148080680),(210,70126147132839679772483753),(211,954873082366599253),(212,7932991751842769649760),(213,122610244370528),(214,16980353237),(215,3837386676579804274711),(216,8449424030210529992807),(217,7416374831387845312608),(218,88520954880096),(219,495452590436966473),(220,3793266213130324684526150419669065),(221,481930244065239066),(223,9297996782744185086015),(224,968391031161602144),(226,125905155432492),(227,1126030763155767392),(228,1004424227301351521),(229,2555841132721848326258724927250438),(230,257522661737852841371265212481),(232,16845856894),(233,16577388670),(234,9224435015574619504766),(236,619044377030200638281493291191),(239,15906480172),(241,8191345279406278123616),(243,16577650814),(247,16846250110),(249,16846119038),(250,2072703),(251,16576921702),(252,16912908340),(254,125905155678252),(256,75566940623002805772673187),(257,15906725932),(258,125905424130092),(259,999920078052466784),(262,105015911309438),(263,98964570341428),(264,9003002018100078084192),(265,6641584561993418833965),(266,8707655929794820931628),(268,16040943742),(269,16040452222),(270,141574580214289189704131051279444653178884),(272,122610245099646),(274,105015642677374),(275,71335183677954198863241349),(276,1040448),(277,837765199679471661),(278,20771337627079354349598598020185767940),(279,105015642808446),(281,1135028616360788032),(282,100616656707686),(283,1076465326852538494),(284,797232802831663149),(286,9298226494919463764013),(287,131407411535998),(289,119311307448416),(291,122606217838688),(292,7416388338886380355628),(293,131402243899518),(294,130856783429758),(295,1126035162746306686),(296,1126035161672564862),(297,1126035162746568830),(298,999917878492004448),(299,74355727132375419448508542),(300,3247018808627530489881),(301,6899911046516069023870),(302,12913288357932669026327),(303,14832738400),(304,5111664922796543355705331947053101),(305,1071971074013733022),(307,8191327241914669015136),(308,67402263486945695179022400),(309,7379184073773209264164),(310,391843407506751513),(311,11678261344),(312,604183656060519391477229404256),(313,2150098839976533167854894152990724),(314,9039904516195732144224),(315,131400095686697),(316,549711876332686419442076483680),(317,65289927250955012343316576),(318,8117504229126297337952),(319,11879563308),(320,328785315336847385),(324,130306758639660),(325,125907236102188),(326,9003069581441411350572),(329,1026913078312542245),(334,1071986465028489260),(343,117661972496470),(353,3837386673830488252424),(355,8707894651364685422636),(358,73752592523266994365308992),(359,1071986467646193708),(360,40878588658329509370252511807982084132),(361,729666712316706881),(371,1004359347591594057),(374,1099007517063979172),(375,954878033189175392),(376,1044961021390094432),(397,34088551759894),(401,1017922379719188582),(404,59848580335907143879557144),(433,138550545227828),(436,1139548158973181996),(451,1062960024320213036),(459,544759813796547567840174211168),(462,139103926198336),(465,30529029805961730265759748),(466,108312768168068),(475,3837377684774920298501),(492,1026932878649892996),(499,14362935495),(501,14362927207),(506,15906676780),(509,40545916528975950091537754915636707415),(521,8560320698775345209508),(523,572013781484757033),(527,463924643527991334),(528,9076798001593970114583),(529,120407396073604),(531,1071980970558169190),(532,15369789542),(536,130855642210348),(539,130857454641328),(547,9003083092240293970125),(553,3726571092053426774041),(554,29140078370836),(560,130857253314761),(561,14027432032),(562,119311307055200),(563,783719254499467401),(564,14027399264),(567,14026940512),(574,7859137233649222844564),(583,4612235516961259937813),(590,8560320693827207323829),(595,990910679573102740),(631,119311441764448),(634,119311441666144),(635,119311441272928),(639,990909029500002437),(640,119310501748832),(641,977398781112287329),(643,977398780306587745),(655,1031423831812808851),(666,121510330736736),(679,12913288357932669026334),(683,122610379268192),(684,122610378874976),(695,990910679237263456),(696,999920078052524128),(697,999920078052130912),(698,999920077515260000),(701,3800452665933491224649),(703,463922444504809545),(714,9076870068534930620518),(721,9076798002144061104275),(731,1062977070777794724),(734,70125851980432551737630896),(735,74355690229874573739974759),(744,9076870065234516426854),(745,100067035111527),(747,15638012006),(763,15637749862),(780,9076770979995400216723),(789,3959857172),(813,4295442476),(860,7859263336088862007444),(875,100059450884140),(889,7969898771131109802080),(899,999917875270656096),(900,534854781291855219797137703048),(920,1751958535203815490),(921,14499438098204019703812),(936,311980235037580650697946431494),(943,5354813653491273922465216791248900),(954,968391031162069145),(957,609137531025688538342926655524),(962,3837138964855463813125),(974,109962437927015),(996,89070240825408),(999,990910679035936864),(1047,1134996176338190460),(1055,1053962173867958469),(1057,12147228730),(1076,1108014714238320742),(1088,14610114065644726198278),(1100,8412471961729494417453),(1104,16783511628191130986471309726858780678),(1114,16980418780),(1126,1053962173263970376),(1128,990909029164671124),(1130,8707894651364685938852),(1133,3800358068347996520473),(1160,67401968339036117913903126),(1162,9076870049834910638119),(1170,1071965574308085862),(1177,6789226070776260657254),(1180,4612217497064990793783),(1181,619044377030187124733630783666),(1186,139092516315172),(1189,29140413947945),(1198,3691421716),(1199,9076798003793328914582),(1200,3959857188),(1201,14647012050793696116740),(1204,3984965149814423920681),(1205,486445391383207977),(1207,74355948493304303560368272),(1208,9003002018649833939091),(1210,117661167190105),(1219,122608030015634),(1222,134702322122836),(1223,833265447134036008),(1227,833258850064269364),(1229,97318120980524),(1232,47834460618772),(1233,9003002020299303198868),(1238,70125667436400930001584260),(1239,56631627382820),(1241,55617339931267281554931848),(1242,2743307479010192540067842427035027538925133892),(1243,11879653534),(1248,3557105699),(1250,130307497607301),(1254,16912228416),(1261,3136275277845557878804),(1264,1022374296796299300),(1267,2064481),(1272,29139474128901),(1276,1062977070777671843),(1280,860244157368016937),(1281,60755311598650549368684640),(1282,454910296507981849),(1287,59380540940324),(1293,950359038520238226),(1297,1108014716520284262),(1301,70126146975193350909665413),(1312,32439150157865),(1316,119859250946199),(1319,16980598910),(1320,990910678767501408),(1321,990909029500059744),(1327,9076626847212990832787),(1333,486445391383535689),(1335,1139536614974365860),(1336,609131788074976354255292801160),(1338,463906499706937385),(1339,67103500519891230627397728),(1340,7416419872882348507272),(1352,391847256133091353),(1354,1053968221517553861),(1358,3691421732),(1374,14351864145614343290884),(1376,999868390804242486),(1377,30240126902313),(1379,117112149655684),(1381,4353827965997123420182),(1382,125909316288644),(1388,95668317397088),(1389,46733204037657),(1390,1099007517265797284),(1398,463904850171043881),(1400,7969822190145161560087),(1401,31435871735624143372337174),(1412,756686655309914132),(1418,486444290798067748),(1424,14647012061240600199174),(1426,50583374045204),(1432,1130524467246309524),(1433,117659959255191),(1437,604184865318429938479321612420),(1442,128657491853376),(1445,463926292661215268),(1458,16980025408),(1462,138550679445558),(1474,1135035763589218428),(1475,468400752277348360),(1479,604186074244249558057103949956),(1480,9003074083389556687011),(1487,31435318265738591692202009),(1488,562999987106652228),(1491,16912474176),(1494,74356833937021490886369432),(1499,486447590608248900),(1501,396363501016621075),(1502,1062977070777917636),(1504,32644834507276465109377092),(1508,1022435876964696212),(1510,4949363559935925648426429181608004),(1530,604186074354943536047022768328),(1532,75566940623005555088785586),(1537,4353854988144777797702),(1548,3800421139085892444185),(1550,9002835366218879410324),(1551,3800421132487614578713),(1555,4612172457770585071684),(1565,9335115478367811158212),(1569,468429891147571236),(1573,65288746528717261757423752),(1586,5704687635),(1589,100617327509568),(1598,463901001746030614),(1600,4949472509238775234862699766775945),(1612,1112518865903722660),(1622,74659729681894429093560452),(1624,1112518866104737967),(1625,130307497607292),(1628,486444290798067732),(1633,38387195193896963911598121),(1640,8449599696438547783828),(1642,1053962173935091798),(1695,4353827965996116385811),(1716,7969817698090406273160),(1722,454910296507981865),(1724,125357748953229),(1726,9297974257601974780028),(1735,55529028624429),(1742,116561655931021),(1743,9297992278594801811496),(1746,463922444504834121),(1760,4989943235028163053393220659781640),(1765,8449599696438547390597),(1771,391847256401567769),(1781,382835108404863001),(1784,1004350551364132889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x29c0b3c21902cd 0x11bc0138b45013a 0x15bc1ec82470356 0x35e400087cf0ae6) (w 0x3c407a8b3101c6 0x3d4529846501da 0x8414980230196 0x40a010c0e3105a)) (q (w 0x1d8c0f8402383a2 0x742c488a10e62 0x32e42d685a5176e 0x7627083b30bce) (w 0x4c03a8219059d 0x15bc12381ab04be 0x9e280846904aa 0x6ac08380810001))) (q (q (w 0x15cc6bc83d9048e 0x3d40718a530f9e 0x1d623280ed01e2 0x82040c1a3104d) (w 0x57c47b40218e52 0x1c03a89171aea 0x28c010804d03ca 0x29e28e8140809b)) (q (w 0x13400380bd10f9 0x1c420404d8042 0x136010804d0207 0x6ac1f3877b1709) (w 0x1c2b987cf02e6 0x27842e8414183ee 0x13dc1f38245042e 0x2840fb81810282)))) (q (q (q (w 0x17a447b80690766 0x15ba034c00703c2 0x1a4280846901a2 0x140c6898680d3) (w 0x1b41ec8001013a 0x1f3c6bc846f048e 0x3b4529856f0ae6 0x32c07a80f108ca)) (q (w 0x1c46382c500d2 0x13401080e30146 0x2d12010c0210206 0x86c05782cf03be) (w 0x1c42b8809d0356 0x294c23482430062 0x63404e404d81ea 0x15cc237824700da))) (q (q (w 0x196a034c7cf0ade 0x1b605181e512c2 0x662050c22f0499 0x3e4169406d80da) (w 0x48439480b481f3 0x1ff20a0c48d006e 0x293c1b441218242 0x21f400d812082bf)) (q (w 0x32c0af80bd0e52 0x1b6010806d0282 0x57e2eb82d10ce5 0x60401a88b708d2) (w 0x784065896b03ee 0x25a201ac6250bd2 0x8441f38281122a 0x7dc0c080850d6a))))) (q (q (q (q (w 0x22dc135896b10ce 0x3d431285e903c2 0x57a0c6c7e9006a 0x27410d889903ee) (w 0x11a4529803100e2 0x189401a80f5031a 0x28c2f4806d03c2 0x21a201ac08d0042)) (q (w 0x1a642a489af07f6 0x12a42b883ad107e 0x90c2348111094e 0x114c12288f7042e) (w 0x84449086bf09b6 0x1c43e898d010a 0x6c01b80cb01ea 0xd416287290242))) (q (q (w 0x28c03681e10bd2 0x6c04040358042 0x8401a882d0fbe 0xd62808a508043) (w 0x71a036c0970365 0x155c05740818d3e 0x4a2088c219048e 0x7bc11282cf03be)) (q (w 0x57e08d824d03e6 0x2be05784310251 0x6360f78219038d 0x15c2050c21b0141) (w 0x4600882890356 0xa240628123005d 0x71c34f81f30986 0x63427b817303ce)))) (q (q (q (w 0x26629a8098805f 0x236a062c6470045 0x48e02984d91b82 0x11bc05781ab02bd) (w 0x2be1178225013a 0x38c077898f1405 0x1494613415f8482 0x12c1d98ba1003a)) (q (w 0xecc5dd8ba11886 0x38c09681950bce 0x15d200ec8b30f72 0x2d140d5813b008e) (w 0x19cc10181df0436 0x22dc3008469070e 0x8cc00e87e9140a 0x32c37b824110ce))) (q (q (w 0x8405180bd1336 0x1afc360808a803b 0x86c35081c6808f 0x72025c0870626) (w 0x424138408b80ea 0x2444492410982e6 0x43c1ba8217049a 0x1141718a9104da)) (q (w 0xeb430f8bb68333 0x76c06784ad045a 0x18ac012869f0d12 0x93c17286df12c2) (w 0x574057889b076e 0x66444181d3020e 0x42445f83e70176 0x13445b80d70bce)))))) (q (q (q (q (q (w 0x1ee4010808b0fd2 0x3d443380450146 0x8c412b401d803a 0x7605e801c808b) (w 0x74c5d680eb0f91 0x232026c0ff08fa 0x85c04d401d803a 0x17dc2c183a3136a)) (q (w 0x29ac2d285250086 0x2f040778cb91742 0x7ac0f68867132e 0xecc2708b15039e) (w 0x90402387b90bce 0x219a021c0a30c4a 0x22dc023c15f025a 0x234010801d0086))) (q (q (w 0x2492021c8830196 0x72c05d808b846a 0x1ee445b83e70bce 0x26e26784b10146) (w 0x26c1f680470195 0x32c0108043001a 0x10dc5a24043811a 0x7dc2fb81811446)) (q (w 0x71c11b8250808f 0x2be0b981e703a2 0x5ac01f8d8f10cd 0x119405180f501e2) (w 0x220c021801d0042 0x38c13c80ec807f 0x5cc0e0846501ea 0x3ae01f8043117e)))) (q (q (q (w 0x403e80b30add 0x13fc0a883c31666 0x3d407180f101da 0x3ac258806708ca) (w 0x10c010801d007e 0x5642ac8250807f 0x25bc0668c8102d6 0x8c4117806302e2)) (q (w 0x3c40308091012e 0x119401f81d3067e 0x34a01fc0210086 0x32e45e085a503da) (w 0x13943128ba1162a 0x234021c3b30bce 0x26dc2de40638f72 0x9542b880310286))) (q (q (w 0x5cc27a860108d2 0x2d1410c866c80fb 0x2460a1825f0026 0xc4038824b04c5) (w 0x11a46f8809114ee 0x22dc03e88bf0c02 0x1fa444180cb00c6 0x28c010801d007e)) (q (w 0x11a4018826280c7 0x11a03ec18114a6 0x6ac25c89b707c2 0x2492023c549048e) (w 0x96418d83e1042e 0x2ec023824d06ea 0x136c36088b707ce 0x4e2023c8bf021e))))) (q (q (q (q (w 0xf2441f809d0156 0xc403884831436 0x268c25484a702d6 0x844023824314a6) (w 0x363c43386b5010a 0x1fa400e80210146 0x18c07a803f1106 0xc41238a76808f)) (q (w 0x604032823c8063 0x98c04182190436 0x11a40488031136e 0x8445f809b0c02) (w 0x32c023803f003a 0x32c3dc80428063 0x13d404885708087 0x10c45b860108d2))) (q (q (w 0x84051803102e6 0x231c01f87e9003a 0x10e0e980448063 0x1f2018c0070061) (w 0x3d40f5826b141e 0x5ea022c8c70c4a 0xf645078463087a 0x12a425681cf0486)) (q (w 0x21407f80b7009a 0x8402288670d6a 0xc407a8047007e 0x28c00e88c70c4a) (w 0x13bc050804e803b 0x3d4023801d02e6 0xa2200ec0070062 0x2ec0e6829d02fa)))) (q (q (q (w 0x38c0134031899e 0x23dc2f38030804f 0x20a013c241004e 0x42c28084690022) (w 0x1ca401389208023 0x1ca409040278196 0xfe0a080ca8063 0x6d43834027804e)) (q (w 0x27400a81a8808b 0xbc022821b0302 0x1ca427b81730022 0x28c010801d004e) (w 0x7406580370062 0x9e394801c8023 0xbe44b8d8f03f1 0x160c34786a51799))) (q (q (w 0x7dc05d85f70b2a 0x179c1d983e7007a 0x23da01bc92107da 0xd04077803701e6) (w 0xf9c0454037805e 0x1161f68b4b0176 0x49c03683eb1265 0x7ac02288f700ce)) (q (w 0xa619f89210052 0x8d452f80df0645 0xfb41d983e7007a 0x29e44174045867e) (w 0x19c02e8d691896 0x2b6402288f70a02 0xcfc01482f30086 0x9c490803703a6))))))) (q (q (q (q (q (q (w 0xa6051801d0042 0x12c10d80a704e9 0xd046be80ef010e 0x168c1d984e1005e) (w 0x340f384f702e6 0x344103402f8962 0x13dc013802f11ee 0x84051802902e6)) (q (w 0x7401f80110196 0xa603a8011800e 0x3d452980690129 0xbe008846501c6) (w 0x93412980131961 0x2b642ac81ef047e 0x320425481590132 0x1ad41a080f70d72))) (q (q (w 0xde00884650042 0xa601b802f0051 0xa601480270ff9 0x1ad407a80850951) (w 0x84409f8072805f 0x21f407a86b5010a 0xa409980270036 0x15a01bc01d0022)) (q (w 0xf4000841b1492 0xeb46bc83d911ee 0x84425682431242 0x2f4017813f04de) (w 0x1ad405180f5010a 0x367c02180b701fe 0xdc013887d112e 0x904014801b02de)))) (q (q (q (w 0x1c008801d0042 0x7bc04c8b308023 0x4200ec0f708ca 0x1cb4008402193ce) (w 0x2d9407088668023 0x109a010c0210146 0x39c07c40278302 0x4600880208053)) (q (w 0x94a010c1f702d1 0x860c080210392 0x231a017c2f70749 0x44051872501c2) (w 0x4201bc0110e3e 0x4201bc037041e 0x1c7c01b403d8e3e 0x23c46340378022))) (q (q (w 0xf40088725006e 0xde003887c8023 0x4201ec6b10021 0x1aac0084045878a) (w 0x12e3598010808f 0x42026c2090021 0x17f4008404f8c6e 0x1761fa801080af)) (q (w 0x42031c5910021 0x16dc00840658b26 0x1c62dd801080d3 0x42039c5b50021) (w 0x16bc008407587a6 0x20e31c801080fb 0x42043c3cb0021 0x7fc008408b8bf6))))) (q (q (q (q (w 0x25610580108123 0x4204bc1fb0021 0x18b400840998b72 0x28e46a80108137) (w 0x42053c8b50021 0x2ef400840ab9932 0x2de65680108167 0x4205dccb30021)) (q (w 0x2a5400840cd971e 0x34e59d801081a3 0x4206fca6f0021 0x372c00840e193f2) (w 0x3ae56e801081cf 0x42079cbf50021 0xa2c00840f9833a 0x4260d2801081ff))) (q (q (w 0x42090c28d0021 0x118400841399722 0x54649d80108283 0x420a9c1530021) (w 0x3ec00840d981b2 0xe001801081f7 0x420acc9c50021 0x2c008415d9876)) (q (w 0x57e66880108017 0x420b4c4290021 0x28ac008412f825e 0x5c624e801082d7) (w 0x4203dc07b0021 0x5fc008417b8a3e 0x5fe0c3801082fb 0x420c3c4130021)))) (q (q (q (w 0x111c00841998362 0x1460288010833b 0x4208cc1190021 0x7f400841a58402) (w 0x6ce16380108363 0x420d0c1a10021 0x71400841b5840a 0x2fe05f8010838b)) (q (w 0x420e4c2f10021 0xbb40084197832e 0x73611380108397 0x42072c0e50021) (w 0x4c40084137826e 0x15602a80108263 0x420e8cacd0021 0x76400840b98172))) (q (q (w 0x58c110851a8023 0x45c0c584230a0e 0x62e563803d03e6 0x231a0ecc5ed173d) (w 0x6b405341db8036 0x1c240358154835b 0x1ae073803d0952 0x55617181dd060d)) (q (w 0x820f0c3ad00d1 0x7dc0b480a7004e 0x1c8c4f380b900a2 0x5a40c0816c8043) (w 0x674086402783ee 0x9c34681690302 0xed406e89a0804f 0x5040bf81008173)))))) (q (q (q (q (q (w 0x604005802708d2 0xa4056400b82d2 0x840a3800a804f 0x1a2005c021000e) (w 0x22ba010c087038a 0x97456540298c56 0x1fc08e8002815b 0x77c5fc407f983a)) (q (w 0x120456381b3026e 0x12b446886a30d3e 0xf42568699007a 0x406561884081bb) (w 0x57a022c0450889 0x43612180f5010a 0x1ca09bc1b10271 0x512032c0650362))) (q (q (w 0x10ec0ae4139807a 0x64a079c04701e6 0x1fca0a0c03d01ea 0x25d40e080d7034e) (w 0x9320a2c00b002a 0x107c1ba868305ce 0x135c57981af063a 0x2c2f086bd07c2)) (q (w 0x23340318092828f 0x7bc049415782ae 0x55c0a38cd500c6 0xb3c2378463013a) (w 0x6ac0b9824700ba 0x87c00c8647049a 0x6a413340938016 0x1c490415789ee)))) (q (q (q (w 0x13dc04084be82bb 0x51c0ae817303ce 0x2c10f80190c8e 0x191c10f81468103) (w 0x23dc0a588411242 0x2b4601414b8016 0x88c0c28750815b 0x307c12c84b9014a)) (q (w 0x43c06440a5821e 0x178435e83e11bae 0x6c45b40c98016 0x76c43e401b90da) (w 0x4dc07480dc821f 0x4de392822881bb 0x62c0b181ab0a35 0x1a7435181d1022e))) (q (q (w 0x1cc03a80d101d2 0x3fc07c812100ca 0x17409b8057036a 0x91c13f4075807a) (w 0x22c23481a10066 0x41c142403380ba 0x367433782150436 0x1d41c3812100ca)) (q (w 0x15c0da80ff0216 0x372032c05d026e 0x5dc1f081d9075a 0x5406b801b0382) (w 0x4dc07280f5017a 0x2c416805d0fd2 0x15d423780ae8037 0x9a44ed819b14ee))))) (q (q (q (q (w 0xcc31580c11136 0x4dc433823301b6 0x2f400587e90196 0x94032882d0036) (w 0x6e04f88c70e4e 0x2732019c1b91135 0x70c1154065835a 0x1ee406480a480eb)) (q (w 0x2c1f085e10d7a 0x2cc1668068814b 0x9bc13e40af807a 0x19d4059c2d5136e) (w 0x2bc1d683f108ae 0x70445f83e10bc2 0x3d407288b7002a 0x1f425640af8016))) (q (q (w 0x4240d286a901d2 0x26c09481f30902 0xf402b80af0106 0x74c3f480e501ae) (w 0xca03ec0f5026e 0x4dc43383471482 0xce005882d0bc2 0x1524038865f04a5)) (q (w 0x120c0b8857f0006 0x129c35184730d3e 0xeb40198085095a 0x3d403e882d03b2) (w 0x220c0e983e1007a 0x540e088bf014a 0x19407280d7116e 0x2c09b87e90036)))) (q (q (q (w 0xe74031807a8007 0x36c053804f0a3a 0x13944338727021e 0xcc5b289cc8067) (w 0x37ac433403380ae 0xcc41689cd011e 0xc065801b0fd2 0x6ac02c80888067)) (q (w 0x19cc04d81290436 0x11a405986750392 0x2b6c5604059826e 0x164060826912ba) (w 0x1fa4433823301b6 0x2c09b80070196 0x164098816080e3 0xc7c21082ae80b3))) (q (q (w 0x220c42181b705d6 0x94c1ba80d90c8e 0x1a743518251004e 0x1cc05580e10b06) (w 0x13402586bd026e 0x9bc1cb40278016 0x4dc00f821b0cc2 0x220c60c82ae803f)) (q (w 0x7cc00f811b038e 0x9a401380830252 0x13402c80c1002a 0x15c038804b02fa) (w 0xcc00180cb0fd2 0x4ea00fc00b026e 0x97c02240278356 0x8e40588027168a)))))))) (q (q (q (q (q (q (q (w 0x68433682190436 0x9ba013c4690116 0x6ac08d85750436 0x20c04d812903e6) (w 0x4dc23480270026 0x8640f7811a804f 0x1660a18148808b 0x118c095895f0251)) (q (w 0x1642ba8a7708de 0x9a4050826f008a 0x74c01380c1002a 0x7c41680491106) (w 0x1fa400d87b91166 0x4dc01980030196 0x43c3fe40038016 0x7e39480028037))) (q (q (w 0x6a013c72d0005 0xfa00dc01f035a 0x6e001801b0e5a 0x6fc6eb4033817a) (w 0x48a01fc8af112e 0x2c0b7839b06ea 0x258c69f813c8093 0x2e1c0cf8881043a)) (q (w 0x14c02487850586 0x74c06c8841058a 0x24842f083e1007e 0x7c47b87d711c6) (w 0x4fc0478211028a 0x21407a8033021a 0x1af400d804b026e 0xce0058003004e)))) (q (q (q (w 0xcc01380310005 0x2d4047801a8007 0x12aa001c003003e 0x4cc001401b82a2) (w 0x1d7c0f489f0803f 0x262013c01f07e6 0xd040e88197005e 0x5ec0cc804d00ae)) (q (w 0x192017c00b0006 0x25c0e540318e5a 0x120c07380d1074a 0x20b407e80f501da) (w 0xc401e816508ca 0x3445e440338006 0x59423281cb030e 0x15c0018031007a))) (q (q (w 0xc0788032807f 0x3d4241806a8067 0x119401e814101fa 0x1aa024c0030062) (w 0x119401e89710422 0x122026c0030062 0xc541a18241062a 0xc407280330482)) (q (w 0x115c2a481e280a7 0xeb423983f10afe 0xf423284a70952 0x2c1f084d70062) (w 0x1d405140658006 0x59c008861b0222 0x86402280630046 0x1c7c5a281d303de))))) (q (q (q (q (w 0x22fc03280130a6a 0x22dc02988830eea 0xcc2f180e5002a 0xc401e88c702ca) (w 0xc4003800b0006 0x1ba008c00301e2 0x225c03082d50c9e 0x12ac0688a9d0e52)) (q (w 0x2540fc8ac70952 0x15c01f81cf012e 0xf40b2801108ca 0x122011c0030062) (w 0xc407283150686 0xc407a80648067 0x20c401988290652 0x39400a80230f3a))) (q (q (w 0x2c00f8031091a 0xda011c031000e 0xd0c02640338e52 0x15243928044806f) (w 0x1ca408f89210afe 0x12a40688473006e 0x442328211094e 0x8c120803d02ca)) (q (w 0xc005803101ca 0xc4003803101ea 0x68a008c00301e2 0x4407b803d005e) (w 0x9dc0a340238006 0x6a01bc00b043e 0x220c17981d300fe 0x740e088bf006e)))) (q (q (q (w 0x3dc0b284650e3e 0x22dc00a803d0022 0x2c001803101ca 0x6e0118031011a) (w 0x24409c401d8e4a 0x225c0978c1d01ea 0x39400a811f0102 0xf400d801d0e52)) (q (w 0x4407b803108ca 0x1c00580030046 0x6e06580118062 0x16c016819104c9) (w 0x76001800b036a 0x74011c2ef02a5 0x15c08580ff13ce 0x330a00ec01100ba))) (q (q (w 0x220c45b88bf05c6 0x13dc2808867105a 0x82016c0030016 0x24a010c05d0116) (w 0x219c41688831402 0x2bb401940318016 0xde005809306ea 0xb463e80e315e1)) (q (w 0xd0c433882d1106 0x279c392800b0006 0x11a4045866c805b 0x220c0188277007b) (w 0x40a018c05d105a 0x279c018803f8e52 0x9dc01e80368093 0x1245b6803780ba)))))) (q (q (q (q (q (w 0x744f3802d0062 0x17c1d2401d813e 0x42c07f833f0232 0x6ea016c00300ae) (w 0xa8c139860b091e 0x1b7c315834f06a6 0x41c0ad889b05ca 0x1e400089c118ca)) (q (w 0x1ee4459801701c6 0x2b2a000c0030036 0x22fc6d283e10072 0x9a444d81570c56) (w 0xd400a88b7020e 0x2fc56c871f032a 0x43e48c6b037a 0x8cc433808d105a))) (q (q (w 0x279c18a86bd1166 0x7c00d801d005a 0x600880030016 0x401ac729105d) (w 0xc27b827a8073 0x1261068338807b 0x3194026c1830229 0xf844e0857f1596)) (q (w 0x47c49084e108ea 0xfc39487d711c6 0x54392803d0066 0x1af401c80170042) (w 0x7401689e7062a 0x2c00d801f0002 0x17412481a08043 0x2e402640398006)))) (q (q (q (w 0x15fc5658c65007f 0x2484270847507c2 0x1ca43eb88e3023e 0xd8c01c8015007a) (w 0x401081bd0e4a 0x7418a86bd13ce 0x27c005801b003e 0x140404386f28003)) (q (w 0x2b200ec00300b6 0x2445f850b07c2 0x15cc3c8846309ee 0x38c134818f0aea) (w 0x3ac00e88b709c2 0x1af404a80250e3e 0x220c17187b91166 0x26001800b0036))) (q (q (w 0x49c2b8817307d5 0xc00584690a02 0x8401280d28043 0x7443e480970e3e) (w 0x1c9c00080570012 0x2b0c41640098022 0x8cc46388830012 0x26008800103f2)) (q (w 0x1404033801d1359 0x4d42b9401d8006 0x38c27b8173031a 0x564034404d8006) (w 0x9c05683ad0a16 0x1d14026892107c2 0x63c6328791157a 0x5c04a8a9d03ae))))) (q (q (q (q (w 0x20bc2f084e105c6 0x1ca408f88e3112e 0x1c9435e801d0076 0x2c00d80570482) (w 0x26dc00981a0802f 0x4e001806d0042 0x142c01380bb03c1 0x1e4455e854f0e8a)) (q (w 0x11d41f081130af6 0x7a4490818f18ca 0x17842708a9d009a 0x238c44b811f05c6) (w 0x25c009803b0e52 0x90402b8017037a 0x5e00d800b0e4a 0x763948101112d))) (q (q (w 0x7e4004872d002e 0x2b644d940098002 0x16c0b582d5136e 0x15c19f81190f92) (w 0xfb409640218006 0x2a2026c0030036 0x15242e1889b0c8e 0x15fc1f0868505ca)) (q (w 0xf445f894b08ea 0x74c0268015116e 0x20b42f1804d8e3e 0x219c46389e70042) (w 0x2c00480010d7a 0x16c01a40218036 0x2b2c56c8105029e 0x15fc1f085490142)))) (q (q (q (w 0x4c23a84cf0056 0x1af4006833f0232 0x6c001872d0e4a 0x31445740538016) (w 0xf8434282e50b86 0x47c01e89211296 0x21042f18261002a 0x1c9402981f90e52)) (q (w 0x1af400480210e5a 0x26001800b0002 0x7443e4809701bd 0xe72010c04f01f6) (w 0x2b0c416802100aa 0x29c2029c011014e 0x16c0b581cd0d2e 0x12c43e480f30a06))) (q (q (w 0x3419f81190042 0xc027800700ae 0x7744a240218022 0x14c4418021105a) (w 0x1c3968867014e 0x1da000c0010012 0x5d410a40098232 0x6d4085814d0ba6)) (q (w 0x86001800b00ba 0x219c44180410001 0x10400480008083 0x33c4338b090006) (w 0x15c01040098002 0x209c39280368043 0x84004872d10c6 0xb9436b40218002))))))) (q (q (q (q (q (w 0x84067895d060a 0x55442040218002 0x7e400b8729112e 0x1cb400080cf0042) (w 0xd8c00440178012 0x2b459087908043 0x2c941f0857f0a1a 0x47c49084e108ea)) (q (w 0x1ca43eb88e31082 0x1c9401c8015007a 0x33c35e802d0042 0x5c004872d0002) (w 0xa2010c00b0036 0x62401581b90e52 0x3419f8013099e 0x36001800b0036))) (q (q (w 0x3439484551081 0x5c01081f90e4a 0x406780090e5a 0x240bc80a68013) (w 0x8c07f40018002 0x35404e40098022 0x86c00bc46f08c6 0x1a7435282530aea)) (q (w 0x2dc06981cb04d2 0x2a740718077039e 0x1c7c00988b7004a 0x400780051106) (w 0x6c001805710ce 0x31a010c0110016 0x96c199889b06ea 0x1ee4459871f03a6)))) (q (q (q (w 0xbfc19f8009003e 0x144e68021023a 0x231c43382330002 0xc2010c0110006) (w 0x2b0c01089e7174e 0x8441688671106 0x28400b85748047 0x9a40718077008a)) (q (w 0x3c38f8039116e 0x2c00d800305fe 0x20b42f18023009a 0x219c463802113ce) (w 0x2c00086bd0466 0x186200bc0110036 0x8600184f703ce 0x225a011c729002d))) (q (q (w 0x2401080230296 0x143928039002a 0x2c00b872d0002 0x142c05d80688047) (w 0x1e3c01380ad075a 0x7a455e87330e8a 0xf8418181cf03ae 0x248417185e109c2)) (q (w 0x844718897023e 0x4c00a87290076 0x30c35e824100ae 0x74005801b0e4a) (w 0x1cb4000802303f2 0xfc5654013802e 0x11d41f0857f1382 0x210408f892109c2))))) (q (q (q (q (w 0xf439487d711c6 0xe400480150066 0x30c00286bd0e4a 0xc5400b872d0002) (w 0x2c00d801f0026 0x894233814e8013 0x33c021833301c6 0xc0e9800d067e)) (q (w 0x85c02488ae801b 0x7744a5824505ca 0x1ca442085e3058a 0x7e439281d3001a) (w 0x4c08e82ff0012 0xc00080170e5a 0x3604f80098016 0x75433782d50455))) (q (q (w 0x4941ce80630432 0x22009c051009e 0x3c02b801303ea 0x1c39680a70002) (w 0xe72009c00d0012 0x4c10980cd00c6 0x13c39680a7001a 0x3c0048047000e)) (q (w 0x60088001000a 0x2a002c21f0015 0x170400540078d7a 0x36267801a8013) (w 0x6a007c4750035 0x16fc00540119806 0x105c00540138006 0x5e0978002802b)))) (q (q (q (w 0x2a00eca750015 0x3074001400b8032 0x7e07180028033 0x6a001c0ef0005) (w 0xc017401b832a 0x86000804b0482 0x24e2011c13f0001 0x22fc00780110012)) (q (w 0xdd4126854902e6 0x191c1758007063a 0x22fc0c68058800f 0x54003800d0036) (w 0x226c00f800b000a 0x1c7c0e940058046 0x6404887c90026 0x231c0028883002e))) (q (q (w 0x84025882d139a 0x1ca4002c0010006 0x22bc00e8896800f 0x8401180071082) (w 0x4c01a4007800a 0x64048872503a6 0xc0028007002e 0xe01080010096)) (w 0x1808f0001 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h64 h94 h96 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3960 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z901,Z1858,(R u120 Z2692 120)⟩,⟨⟨(R u7 Z304 7),Z4034,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1072 u69 69),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z487,Z4118,Z487,Z487⟩,Z1288,Z2267,(R Z3205 u128 128)⟩,⟨(R u7 Z722 7),Z1577,(R Z2487 u128 128),Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3978 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R u101 Z1896 101),Z2760⟩,⟨⟨(R u7 Z339 7),Z4054,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1141 7),Z2157,(R u121 Z2941 121)⟩,⟨⟨Z525,Z4145,Z525,Z525⟩,(R (R Z1365 u28 28) u155 155),Z2335,(R u64 Z3268 64)⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),Z2553,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3997,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u101 Z1939 101),(R u120 Z2795 120)⟩,⟨⟨Z386,(R Z4072 u96 96),Z386,Z386⟩,Z1184,Z2218,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z572 u28 28) u140 140),Z1434,Z2372,Z3327⟩,⟨(R u65 Z840 65),Z1737,Z2606,Z3916⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,Z1017,(R u120 Z2049 120),(R u120 Z2888 120)⟩,⟨⟨Z467,Z4092,Z467,Z467⟩,Z1235,(R u60 Z2237 60),(R u57 Z3123 57)⟩,⟨Z628,(R u94 Z1534 94),Z2430,Z3471⟩,⟨Z877,Z1773,(R u60 Z2655 60),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3964 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z905,Z1868,(R u37 Z2708 37)⟩,⟨⟨(R u7 Z316 7),Z4039,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1083,(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2275 u124 124),Z3251⟩,⟨(R u71 Z736 71),Z1592,(R u57 Z2497 57),Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1149 7),Z2166,(R u121 Z2945 121)⟩,⟨⟨Z535,Z4151,Z535,Z535⟩,Z1378,Z2356,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z785,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u58 58) u178 178),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z415 65),(R Z4078 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1196,Z2222,(R u57 Z3015 57)⟩,⟨Z576,Z1447,Z2382,Z3372⟩,⟨(R u65 Z854 65),Z1753,(R Z2619 u179 179),Z3922⟩⟩,⟨⟨⟨Z188,Z4020,Z188,Z188⟩,Z1021,(R u120 Z2054 120),(R u120 Z2897 120)⟩,⟨⟨Z473,Z4103,Z473,Z473⟩,(R u57 Z1245 57),Z2241,(R u121 Z3137 121)⟩,⟨(R Z646 u69 69),(R u94 Z1544 94),Z2462,Z3505⟩,⟨Z881,Z1814,(R u60 Z2662 60),(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3968 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z910,(R u37 Z1879 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1102 u30 30) u150 150),Z2126,(R u121 Z2933 121)⟩,⟨⟨Z509,Z4133,Z509,Z509⟩,(R u94 Z1331 94),(R u101 Z2313 101),Z3257⟩,⟨(R u71 Z745 71),Z1598,(R u121 Z2519 121),Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,(R u37 Z1913 37),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z363 71),Z4064,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1165 71),Z2170,(R u121 Z2980 121)⟩,⟨⟨Z545,Z4157,Z545,Z545⟩,Z1389,Z2362,Z3318⟩,⟨Z797,Z1724,Z2583,Z3904⟩⟩,⟨⟨⟨Z160,Z4005,Z160,Z160⟩,Z1001,(R u101 (R u71 Z1997 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z443,Z4083,Z443,Z443⟩,Z1209,Z2227,(R u121 Z3039 121)⟩,⟨Z594,(R (R Z1471 u30 30) u157 157),Z2409,Z3386⟩,⟨Z865,Z1757,Z2643,Z3926⟩⟩,⟨⟨⟨Z284,Z4024,Z284,Z284⟩,Z1032,Z2059,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z479,Z4107,Z479,Z479⟩,(R u57 Z1253 57),Z2251,(R u121 Z3144 121)⟩,⟨(R u94 Z684 94),(R (R u94 Z1548 94) u96 96),Z2468,Z3608⟩,⟨Z885,(R Z1839 u164 164),Z2676,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3972 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,(R u101 Z1890 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z331 71),Z4049,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1129,(R (R Z2141 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,Z1358,(R u101 Z2322 101),(R Z3261 u128 128)⟩,⟨(R u71 Z751 71),(R u64 Z1626 64),(R u121 Z2532 121),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R u101 Z1935 101),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z367 71),(R Z4068 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),(R Z2195 u171 171),Z2999⟩,⟨Z551,Z1393,Z2368,Z3322⟩,⟨(R Z807 u96 96),Z1729,Z2591,(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z179,Z4010,Z179,Z179⟩,Z1008,Z2022,Z2847⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,(R u120 Z1221 120),Z2232,(R u64 (R u60 Z3058 60) 64)⟩,⟨Z598,(R u94 Z1476 94),Z2415,Z3424⟩,⟨Z871,Z1761,Z2647,Z3936⟩⟩,⟨⟨⟨Z290,Z4028,Z290,Z290⟩,Z1058,(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨Z483,Z4113,Z483,Z483⟩,(R u121 Z1271 121),Z2258,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u94 Z697 94),Z1559,Z2483,Z3644⟩,⟨Z892,Z1845,Z2683,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3961 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,Z1865,(R Z2697 u124 124)⟩,⟨⟨(R u7 Z306 7),(R Z4035 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1073 u69 69),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨Z490,Z4120,Z490,Z490⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2270 u124 124),Z3211⟩,⟨(R u7 Z723 7),Z1579,Z2488,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3979 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,Z935,(R u101 Z1898 101),Z2770⟩,⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1143 7),Z2160,(R u121 Z2942 121)⟩,⟨⟨Z526,Z4146,Z526,Z526⟩,(R (R Z1366 u28 28) u155 155),Z2340,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),Z2560,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,(R u101 Z1940 101),Z2796⟩,⟨⟨Z387,(R Z4073 u96 96),Z387,Z387⟩,Z1187,Z2219,(R u57 Z3012 57)⟩,⟨Z573,(R (R Z1442 u96 96) u124 124),Z2373,Z3328⟩,⟨(R u65 Z843 65),Z1749,(R Z2615 u179 179),Z3917⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,Z1018,(R u120 Z2051 120),(R u120 Z2889 120)⟩,⟨⟨Z469,Z4099,Z469,Z469⟩,(R u57 Z1239 57),Z2238,(R u57 Z3124 57)⟩,⟨Z632,(R u94 Z1535 94),Z2432,Z3488⟩,⟨Z878,Z1787,(R u60 Z2656 60),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3965 u14 14) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,Z1869,(R u37 Z2710 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4040,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1089,Z2112,(R u121 Z2930 121)⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2276,Z3252⟩,⟨(R u71 Z739 71),Z1594,(R u57 Z2499 57),Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,(R u37 Z1908 37),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z344 7),Z4059,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1158 71),Z2167,(R u121 Z2977 121)⟩,⟨⟨Z538,Z4152,Z538,Z538⟩,Z1381,Z2358,(R u64 Z3280 64)⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),(R (R Z2566 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨Z157,(R Z4002 u96 96),Z157,Z157⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z424 65),Z4079,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1199,Z2223,(R u121 Z3036 121)⟩,⟨Z581,(R (R Z1468 u30 30) u157 157),Z2383,Z3382⟩,⟨(R u65 Z856 65),Z1754,(R Z2620 u179 179),Z3923⟩⟩,⟨⟨⟨Z190,Z4021,Z190,Z190⟩,Z1022,Z2055,(R u120 Z2901 120)⟩,⟨⟨Z476,Z4104,Z476,Z476⟩,(R u57 Z1248 57),(R u60 Z2242 60),(R u121 Z3138 121)⟩,⟨(R Z649 u69 69),(R u94 Z1545 94),Z2463,Z3524⟩,⟨Z882,Z1817,Z2663,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3969 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z911,(R u37 Z1880 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z327 71),Z4044,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1104 94),Z2135,(R u121 Z2934 121)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,Z1338,(R u101 Z2316 101),(R Z3258 u128 128)⟩,⟨(R u71 Z746 71),(R Z1600 u96 96),(R u121 Z2523 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z950,(R u101 Z1932 101),Z2784⟩,⟨⟨(R u71 Z364 71),(R Z4065 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1167 71),(R Z2191 u171 171),(R u121 Z2981 121)⟩,⟨⟨Z546,Z4160,Z546,Z546⟩,Z1390,Z2365,Z3319⟩,⟨Z799,Z1726,Z2588,Z3905⟩⟩,⟨⟨⟨Z161,Z4007,Z161,Z161⟩,Z1003,(R u101 (R u71 Z1999 71) 101),(R u120 Z2839 120)⟩,⟨⟨Z444,Z4085,Z444,Z444⟩,(R u120 Z1212 120),Z2228,(R u121 Z3040 121)⟩,⟨Z595,(R (R Z1472 u30 30) u157 157),Z2411,Z3388⟩,⟨Z866,Z1758,Z2644,Z3927⟩⟩,⟨⟨⟨Z285,Z4025,Z285,Z285⟩,(R Z1046 u5 5),Z2064,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z480,Z4108,Z480,Z480⟩,(R u121 Z1265 121),Z2253,(R u121 Z3149 121)⟩,⟨(R u94 Z690 94),(R (R u94 Z1550 94) u96 96),Z2472,Z3610⟩,⟨Z887,(R Z1842 u164 164),Z2677,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3973 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,(R u101 Z1891 101),Z2748⟩,⟨⟨(R u71 Z332 71),(R Z4050 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),(R (R Z2143 u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z520,Z4140,Z520,Z520⟩,(R (R Z1362 u28 28) u155 155),Z2325,(R Z3262 u128 128)⟩,⟨Z758,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2537,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3992,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,(R u101 Z1936 101),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z368 71),(R Z4069 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),Z2198,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z569 u28 28) u140 140),Z1422,Z2369,Z3323⟩,⟨(R Z810 u96 96),Z1732,Z2592,(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z181,Z4011,Z181,Z181⟩,Z1009,Z2029,Z2850⟩,⟨⟨Z456,Z4089,Z456,Z456⟩,(R u120 Z1224 120),(R u60 Z2233 60),Z3105⟩,⟨Z599,Z1499,Z2418,Z3427⟩,⟨Z873,Z1762,(R u60 Z2649 60),Z3938⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4029,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1060,(R u57 Z2076 57),(R u57 Z2922 57)⟩,⟨⟨Z484,Z4114,Z484,Z484⟩,(R u121 Z1274 121),Z2260,(R u94 Z3202 94)⟩,⟨Z700,Z1560,(R Z2484 u128 128),Z3645⟩,⟨Z894,Z1846,(R u120 Z2685 120),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3962 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1866,Z2700⟩,⟨⟨(R u7 Z314 7),Z4037,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1075 u69 69),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨Z493,Z4121,Z493,Z493⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2273 u124 124),Z3231⟩,⟨(R u7 Z725 7),Z1590,(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,Z938,(R u101 Z1899 101),Z2771⟩,⟨⟨(R u7 Z341 7),Z4056,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),Z2164,(R u121 Z2943 121)⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,Z1372,Z2346,(R u64 (R u60 Z3271 60) 64)⟩,⟨(R Z780 u14 14),(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3999,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z992 u28 28) u148 148),Z1957,Z2804⟩,⟨⟨(R u1 Z389 1),(R Z4074 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1193,Z2220,(R u57 Z3013 57)⟩,⟨Z574,(R (R Z1443 u96 96) u124 124),Z2374,Z3351⟩,⟨(R u65 Z849 65),Z1750,(R Z2616 u179 179),Z3919⟩⟩,⟨⟨⟨Z186,Z4018,Z186,Z186⟩,Z1019,Z2052,(R u120 Z2891 120)⟩,⟨⟨Z470,Z4100,Z470,Z470⟩,(R u57 Z1242 57),(R u60 Z2239 60),(R u121 Z3132 121)⟩,⟨Z635,(R u94 Z1536 94),Z2434,Z3495⟩,⟨Z879,Z1799,Z2657,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3966 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,Z1870,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z319 71),Z4041,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1097 u30 30) u150 150),Z2117,(R u121 Z2931 121)⟩,⟨⟨Z500,Z4131,Z500,Z500⟩,(R u94 Z1326 94),(R u37 Z2278 37),Z3253⟩,⟨(R u71 Z740 71),Z1595,(R u57 Z2503 57),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u37 Z1910 37),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z361 71),Z4060,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1161 71),Z2168,(R u121 Z2978 121)⟩,⟨⟨Z540,Z4153,Z540,Z540⟩,Z1384,Z2359,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z791,Z1712,(R (R Z2567 u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,Z997,(R u37 (R u7 Z1974 7) 37),(R u120 Z2834 120)⟩,⟨⟨Z436,Z4080,Z436,Z436⟩,(R Z1205 u56 56),Z2225,(R u121 Z3037 121)⟩,⟨Z586,(R (R Z1469 u30 30) u157 157),Z2389,Z3384⟩,⟨Z859,Z1755,Z2641,Z3924⟩⟩,⟨⟨⟨Z247,Z4022,Z247,Z247⟩,Z1023,(R u120 Z2056 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z477,Z4105,Z477,Z477⟩,(R u57 Z1250 57),(R u60 Z2243 60),(R u121 Z3142 121)⟩,⟨(R Z651 u69 69),(R u94 Z1546 94),Z2465,Z3547⟩,⟨Z883,Z1818,(R u60 Z2667 60),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3970 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z915,(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z328 71),Z4045,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1113 94),(R (R Z2138 u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z514,Z4135,Z514,Z514⟩,Z1341,(R u101 Z2317 101),(R Z3259 u128 128)⟩,⟨(R u71 Z748 71),(R Z1603 u96 96),(R u121 Z2525 121),Z3810⟩⟩,⟨⟨⟨Z87,Z3989,Z87,Z87⟩,Z952,(R u101 Z1933 101),Z2786⟩,⟨⟨(R u71 Z365 71),(R Z4066 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R Z2193 u171 171),(R u121 Z2982 121)⟩,⟨⟨Z547,Z4161,Z547,Z547⟩,Z1391,Z2366,Z3320⟩,⟨Z802,Z1727,Z2589,Z3906⟩⟩,⟨⟨⟨Z162,Z4008,Z162,Z162⟩,Z1005,(R u101 (R u71 Z2000 71) 101),(R u120 Z2841 120)⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,(R u120 Z1215 120),(R u60 Z2229 60),(R u121 Z3041 121)⟩,⟨Z596,(R u94 Z1474 94),Z2412,Z3390⟩,⟨Z868,Z1759,Z2645,Z3928⟩⟩,⟨⟨⟨Z288,Z4026,Z288,Z288⟩,Z1050,(R u57 Z2067 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z481,Z4109,Z481,Z481⟩,(R u121 Z1268 121),Z2254,(R u121 Z3150 121)⟩,⟨(R u94 Z695 94),Z1553,Z2479,Z3632⟩,⟨Z889,(R Z1843 u164 164),(R u120 Z2679 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3974 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,(R u101 Z1892 101),Z2753⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4052,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),Z2145,(R u121 Z2939 121)⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,(R (R Z1363 u28 28) u155 155),Z2329,Z3263⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),Z2541,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z966,(R u101 Z1937 101),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z369 71),(R Z4070 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,Z2207,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z570 u28 28) u140 140),Z1423,Z2370,Z3324⟩,⟨Z811,Z1734,Z2593,Z3914⟩⟩,⟨⟨⟨Z182,Z4012,Z182,Z182⟩,Z1012,(R Z2035 u56 56),Z2858⟩,⟨⟨Z460,Z4090,Z460,Z460⟩,(R u120 Z1227 120),Z2234,(R u57 Z3111 57)⟩,⟨(R (R Z621 u5 5) u14 14),(R u94 Z1532 94),Z2420,Z3445⟩,⟨Z875,Z1763,Z2650,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1062,(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z485,Z4115,Z485,Z485⟩,(R u121 Z1276 121),Z2262,(R u94 Z3203 94)⟩,⟨(R u7 Z710 7),Z1564,(R Z2485 u128 128),Z3651⟩,⟨Z897,Z1848,(R u120 Z2686 120),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3963 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,Z1867,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z315 7),Z4038,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1076,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2274 u124 124),(R Z3237 u191 191)⟩,⟨(R u71 Z733 71),Z1591,(R u57 Z2493 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,Z940,(R u101 Z1901 101),Z2772⟩,⟨⟨(R u7 Z342 7),Z4057,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1148 7),Z2165,(R u121 Z2944 121)⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,Z1373,(R Z2353 u14 14),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R Z782 u14 14),(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u58 58) u178 178),(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨(R u1 Z392 1),(R Z4077 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1194,Z2221,(R u57 Z3014 57)⟩,⟨Z575,(R (R Z1446 u96 96) u124 124),Z2375,Z3352⟩,⟨(R u65 Z853 65),Z1752,(R Z2618 u179 179),Z3920⟩⟩,⟨⟨⟨Z187,(R Z4019 u96 96),Z187,Z187⟩,Z1020,(R u120 Z2053 120),(R u120 Z2892 120)⟩,⟨⟨Z472,Z4102,Z472,Z472⟩,(R u57 Z1244 57),(R u60 Z2240 60),(R u121 Z3136 121)⟩,⟨Z638,(R u94 Z1543 94),Z2435,Z3500⟩,⟨Z880,Z1813,(R u60 Z2661 60),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3967 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u37 Z1873 37),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z320 71),Z4042,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1098 u30 30) u150 150),Z2124,(R u121 Z2932 121)⟩,⟨⟨Z503,Z4132,Z503,Z503⟩,(R u94 Z1327 94),(R u101 Z2304 101),Z3255⟩,⟨(R u71 Z742 71),Z1597,(R u121 Z2516 121),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,(R u37 Z1911 37),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z362 71),Z4063,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1163 71),Z2169,(R u121 Z2979 121)⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,Z1388,Z2361,Z3317⟩,⟨Z795,Z1723,Z2573,Z3902⟩⟩,⟨⟨⟨Z159,Z4004,Z159,Z159⟩,Z1000,(R u101 (R u71 Z1988 71) 101),(R u120 Z2836 120)⟩,⟨⟨Z440,Z4081,Z440,Z440⟩,(R Z1206 u56 56),(R u60 Z2226 60),(R u121 Z3038 121)⟩,⟨Z593,(R (R Z1470 u30 30) u157 157),Z2406,Z3385⟩,⟨Z864,Z1756,Z2642,Z3925⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4023,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1025,(R u120 Z2057 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z478,Z4106,Z478,Z478⟩,(R u57 Z1251 57),Z2250,(R u121 Z3143 121)⟩,⟨(R u94 Z681 94),(R (R u94 Z1547 94) u96 96),Z2466,Z3550⟩,⟨Z884,Z1828,(R u120 Z2674 120),Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3971 u14 14),Z35,Z35⟩,Z917,(R u101 Z1889 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1125,(R (R Z2140 u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z515,Z4138,Z515,Z515⟩,Z1355,(R u101 Z2320 101),(R Z3260 u128 128)⟩,⟨(R u71 Z749 71),Z1614,(R u121 Z2529 121),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z954,(R u101 Z1934 101),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z366 71),(R Z4067 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),(R Z2194 u171 171),(R Z2998 u124 124)⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,Z1392,Z2367,Z3321⟩,⟨(R Z805 u96 96),Z1728,Z2590,Z3908⟩⟩,⟨⟨⟨Z164,Z4009,Z164,Z164⟩,Z1006,Z2011,Z2843⟩,⟨⟨Z454,Z4087,Z454,Z454⟩,Z1220,(R u60 Z2231 60),(R u64 (R u60 Z3057 60) 64)⟩,⟨Z597,(R u94 Z1475 94),Z2414,Z3412⟩,⟨Z869,Z1760,Z2646,Z3935⟩⟩,⟨⟨⟨Z289,Z4027,Z289,Z289⟩,Z1053,(R u57 Z2070 57),(R u57 Z2920 57)⟩,⟨⟨Z482,Z4112,Z482,Z482⟩,(R u121 Z1270 121),Z2256,Z3158⟩,⟨Z696,Z1554,(R Z2482 u128 128),Z3641⟩,⟨Z891,(R Z1844 u164 164),(R u120 Z2680 120),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3975 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,(R u101 Z1895 101),Z2758⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,(R u7 Z1139 7),Z2148,(R u121 Z2940 121)⟩,⟨⟨Z523,Z4142,Z523,Z523⟩,(R (R Z1364 u28 28) u155 155),Z2330,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),Z2551,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3994,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R u101 Z1938 101),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z370 71),(R Z4071 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1183,Z2217,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z571 u28 28) u140 140),Z1428,Z2371,Z3325⟩,⟨(R u1 Z814 1),Z1735,Z2594,Z3915⟩⟩,⟨⟨⟨Z183,Z4015,Z183,Z183⟩,Z1014,Z2048,(R u120 Z2886 120)⟩,⟨⟨(R Z462 u14 14),Z4091,(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z1229 u96 96),(R u60 Z2235 60),(R u57 Z3112 57)⟩,⟨Z626,(R u94 Z1533 94),Z2427,Z3469⟩,⟨Z876,Z1765,Z2651,Z3940⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4033,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1070 u69 69),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,(R u121 Z1277 121),Z2264,(R u94 Z3204 94)⟩,⟨(R u7 Z713 7),Z1566,(R Z2486 u128 128),Z3661⟩,⟨Z899,Z1852,Z2689,Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
