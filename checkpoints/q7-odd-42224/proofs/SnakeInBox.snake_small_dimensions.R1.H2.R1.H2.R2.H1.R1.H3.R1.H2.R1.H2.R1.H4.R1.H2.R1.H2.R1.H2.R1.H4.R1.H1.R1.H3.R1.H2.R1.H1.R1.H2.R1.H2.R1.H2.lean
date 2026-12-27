import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 98531217785703672605851654) (lf 13798732086115580952630)) (node (node (lf 10805715085) (lf 138550545711156) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 120960574849172) (lf 3424537)) (node (node (lf 720660063086346376) (lf 15436734566) (lf 720660063086346376) (lf 720660063086346376)) (lf 12282282134) (lf 53332690034775) (lf 3375433)) (node (lf 88521223381137) (lf 139100905971869) (lf 13355992209000642732074) (lf 3506547))) (node (node (node (lf 1368199) (lf 123155772080156) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 1925325) (lf 69826438225983)) (node (node (lf 15944596496389) (lf 12482797626) (lf 15944596496389) (lf 15944596496389)) (lf 97318524526761) (lf 1745097) (lf 3211559)) (node (node (lf 51129237069845) (lf 125359358771296) (lf 51129237069845) (lf 51129237069845)) (lf 94905178124558541550665754) (lf 53332690051153) (lf 3473749)) (node (lf 1351843) (lf 96114251527134608856825886) (lf 8389501005) (lf 10201653272))) (node (node (node (lf 92919001391241) (lf 123156577386536) (lf 92919001391241) (lf 92919001391241)) (lf 90673421238059478307602444) (lf 663631) (lf 3187075)) (node (node (lf 17044108140563) (lf 117660629778496) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 122060556427418) (lf 3522863)) (node (lf 1302559) (lf 33539064438813) (lf 1876069) (lf 3375457)) (node (lf 55528088969221) (lf 140200551833775) (lf 8523735147) (lf 13422362631))) (node (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 1008921229322191048) (lf 3211529)) (node (node (lf 13745439023113) (lf 116561655005256) (lf 13745439023113) (lf 13745439023113)) (lf 103366241058964) (lf 139103322218715) (lf 3244349)) (node (lf 14966579351) (lf 106115557187741) (lf 1612353544697462822) (lf 3506535)) (node (lf 1368103) (lf 565315) (lf 7315529777) (lf 17046683655)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 31339370061833) (lf 40136939708425) (lf 8255135803)) (node (node (lf 11879587985) (lf 12214362166) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 12618104422856248672278) (lf 3195163)) (node (node (lf 50031738724379) (lf 17047347326) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 69825364418591) (lf 3490121)) (node (lf 123708011454621) (lf 9298010295745849426076) (lf 1958123) (lf 3449251))) (node (node (node (lf 22541129293829) (lf 139648446742556) (lf 22541129293829) (lf 22541129293829)) (lf 10994736881380318601250) (lf 128657491869900) (lf 17114579134)) (node (node (lf 46730922074117) (lf 116560715481146) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 1646745) (lf 3408169)) (node (node (lf 85837127663780156267462668) (lf 126459138850916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 104466222637210) (lf 15101321437) (lf 3408215)) (node (lf 1351717) (lf 106115691405471) (lf 68726792429613) (lf 11275395112))) (node (node (node (lf 24740957921293) (lf 139649252048936) (lf 24740957921293) (lf 24740957921293)) (lf 130303739125901) (lf 1712335) (lf 3285391)) (node (node (lf 47830836387863) (lf 138551351017536) (lf 47830836387863) (lf 47830836387863)) (lf 31339638579221) (lf 68725718605909) (lf 3473717)) (node (lf 4228112407) (lf 35738221977629) (lf 1603340847750348836) (lf 3514795)) (node (lf 55528894275589) (lf 4362592317) (lf 140203773485287) (lf 14227767303))) (node (node (node (lf 1695889) (lf 100067638165556) (lf 1695889) (lf 1695889)) (lf 4228243499) (lf 5704933395) (lf 3162383)) (node (node (lf 31337759285257) (lf 126457259802696) (lf 31337759285257) (lf 31337759285257)) (lf 34638307581975) (lf 123709890928845) (lf 3375425)) (node (lf 35736342749209) (lf 139100906021045) (lf 16040911047) (lf 3457387)) (node (lf 56628003282983) (lf 46734412161093) (lf 974931) (lf 94568200896536)))) (node (node (node (node (lf 78582687194285503361908741) (lf 102265050841116) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920724719606218145800) (lf 1477224663142137864) (lf 14020088513050138345532)) (node (node (lf 5570256915) (lf 116560447045686) (lf 5570256915) (lf 5570256915)) (lf 4362477615) (lf 122060220711062) (lf 3490077)) (node (node (lf 10404369013426501148690) (lf 126458065109076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772715033) (lf 140202833862875) (lf 3244363)) (node (lf 8265006124671624773784) (lf 35738356244511) (lf 7315742821) (lf 3391869))) (node (node (node (lf 40134925950981) (lf 102265856147496) (lf 40134925950981) (lf 40134925950981)) (lf 129204227498147) (lf 6241755205) (lf 8523849793)) (node (node (lf 46732801122309) (lf 126456320278586) (lf 46732801122309) (lf 46732801122309)) (lf 797232803100295312) (lf 6241869907) (lf 3522857)) (node (node (lf 103914386137229) (lf 139653412798566) (lf 103914386137229) (lf 103914386137229)) (lf 1548349) (lf 1013431976714698912) (lf 3539287)) (node (lf 29140078338083) (lf 140200686117047) (lf 139104127639725) (lf 12080701492))) (node (node (node (lf 9887797121270329483268) (lf 105564659515436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130304812884109) (lf 1712209) (lf 3449251)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782356) (lf 68725987057749) (lf 3408183)) (node (lf 10805829787) (lf 68723839311901) (lf 1941733) (lf 3424613)) (node (lf 99517413499043) (lf 106115691421873) (lf 1076488969238724782) (lf 15033171975))) (node (node (node (lf 1695903) (lf 109963242962996) (lf 1695903) (lf 1695903)) (lf 91277957943850287122169894) (lf 51132995625029) (lf 3293455)) (node (node (lf 10330428896601853558792) (lf 14228774996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 93696104730989123407855638) (lf 139103322218653) (lf 3522881)) (node (lf 53328528777241) (lf 106115557138605) (lf 1892553) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 55530236715013) (lf 679987) (lf 105563317338136)))) (node (node (node (node (lf 319495) (lf 10469629980) (lf 319495) (lf 319495)) (lf 792726454291169416) (lf 876623) (lf 16980345020)) (node (node (lf 29138736029715) (lf 126456051843126) (lf 29138736029715) (lf 29138736029715)) (lf 4362477613) (lf 1843415) (lf 3359011)) (node (node (lf 119857371906203) (lf 125358687682646) (lf 119857371906203) (lf 119857371906203)) (lf 35737953443865) (lf 140202699579551) (lf 3440973)) (node (lf 2886000675) (lf 34638576148511) (lf 59930565189677) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 11274936360) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 15906513101) (lf 1024097)) (node (node (lf 98966516727957) (lf 109964048269376) (lf 98966516727957) (lf 98966516727957)) (lf 3557187619) (lf 104576584825608357357961242) (lf 3391789)) (node (lf 8117288054694580748428) (lf 68723839311931) (lf 1925351) (lf 3244383)) (node (lf 24741763391493) (lf 105015911309471) (lf 139104127393965) (lf 12483354682))) (node (node (node (lf 112160656195725) (lf 13892943916) (lf 112160656195725) (lf 112160656195725)) (lf 8707709976289488486540) (lf 53331750363153) (lf 3522821)) (node (node (lf 963857191877664902) (lf 16912449603) (lf 963857191877664902) (lf 963857191877664902)) (lf 103366241058964) (lf 51132995575837) (lf 3522871)) (node (lf 10671579287) (lf 68723570745373) (lf 65428391780423) (lf 3359079)) (node (lf 125906229469349) (lf 106115624304800) (lf 909393) (lf 15435874311))) (node (node (node (lf 1140957193) (lf 117659824472116) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 1531270608053633044) (lf 3522835)) (node (node (lf 88520954929289) (lf 15034081376) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 139103053652125) (lf 3211591)) (node (lf 87046201075363972919820304) (lf 139101174472877) (lf 1646761) (lf 3359091)) (node (lf 127005875314855) (lf 97926681079912863791333380) (lf 8523800631) (lf 13892780056))))) (node (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 98531217821735768159698950) (lf 8389615675)) (node (node (lf 11879456909) (lf 139650057355316) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 1761367) (lf 3473689)) (node (node (lf 1269787) (lf 16912449615) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 69825498701911) (lf 3408201)) (node (lf 106113677893785) (lf 139100905906333) (lf 16040960235) (lf 3539315))) (node (node (node (lf 1630343) (lf 125354795368476) (lf 1630343) (lf 1630343)) (lf 58827831894059) (lf 1794255) (lf 115457101795695841518534718)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 1745049) (lf 3227943)) (node (node (lf 51129237020685) (lf 126458870415456) (lf 51129237020685) (lf 51129237020685)) (lf 94905178115550791936065562) (lf 53332690051105) (lf 3490133)) (node (lf 11476983971) (lf 96114251522628260181950494) (lf 8389500973) (lf 10469212167))) (node (node (node (lf 900803498022609030) (lf 125355600674856) (lf 900803498022609030) (lf 900803498022609030)) (lf 97318390292645) (lf 647239) (lf 3195139)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 1810525) (lf 3375413)) (node (lf 2214846487) (lf 68723570860077) (lf 59930162274341) (lf 3408225)) (node (lf 29140078338053) (lf 140200551833759) (lf 7449960495) (lf 13422878792))) (node (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (lf 4228259887) (lf 941365585509941392) (lf 3227913)) (node (node (lf 31337759301653) (lf 117661166649416) (lf 31337759301653) (lf 31337759301653)) (lf 1499191) (lf 139103053766869) (lf 3211583)) (node (lf 14966841503) (lf 139101174472891) (lf 13208400242012120989734) (lf 3539303)) (node (lf 30239321546787) (lf 581699) (lf 663601) (lf 17046757502)))) (node (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (lf 10920724719606218145828) (lf 1477224663142154308) (lf 2072701)) (node (node (lf 14027202705) (lf 109963377180726) (lf 14027202705) (lf 14027202705)) (lf 26941189365801) (lf 12618104419007622332438) (lf 3244315)) (node (node (lf 50029859659795) (lf 117661971955796) (lf 50029859659795) (lf 50029859659795)) (lf 31339772813337) (lf 105784551419033653416149022) (lf 3539273)) (node (lf 106113677861009) (lf 1564735) (lf 16040943787) (lf 3187075))) (node (node (node (lf 40133315338245) (lf 94569274638376) (lf 40133315338245) (lf 40133315338245)) (lf 96218878664867) (lf 1679437) (lf 140203706269886)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 1008923978503880856) (lf 3424553)) (node (node (lf 85837127663781805736230924) (lf 138553766936676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 855787295844155546) (lf 15101321425) (lf 3424599)) (node (lf 24741763391523) (lf 140200686117051) (lf 59930162339885) (lf 11543085063))) (node (node (node (lf 24740957888517) (lf 98967589650476) (lf 24740957888517) (lf 24740957888517)) (lf 97318390243469) (lf 1695943) (lf 3293443)) (node (node (lf 47832447000599) (lf 139650862661696) (lf 47832447000599) (lf 47832447000599)) (lf 33538930286613) (lf 51133398294557) (lf 3506485)) (node (lf 6375596055) (lf 68723839311925) (lf 195719848296484) (lf 3539297)) (node (lf 88253503491431971867082756) (lf 4362592305) (lf 140203773485231) (lf 14228185172))) (node (node (node (lf 1302663) (lf 102266661453876) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 6107619411) (lf 3211535)) (node (node (lf 31338296188937) (lf 138551887888456) (lf 31338296188937) (lf 31338296188937)) (lf 65424633159703) (lf 139103322218709) (lf 3408193)) (node (lf 53328528793625) (lf 103916399599773) (lf 16040911015) (lf 3285391)) (node (lf 56628540153895) (lf 55530505183301) (lf 974899) (lf 98966247473176)))) (node (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 10920724719606218129416) (lf 1646791) (lf 139104127525053)) (node (node (lf 82814444134824463330082835) (lf 117659958689846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 15101255893) (lf 3522845)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 140202833862871) (lf 3260747)) (node (lf 8265006124671490523280) (lf 35738356211759) (lf 8389501035) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 105564391079976) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 5167947789) (lf 1040481)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 864788446778294416) (lf 6241869851) (lf 3195179)) (node (node (lf 121506572181645) (lf 139654889193596) (lf 121506572181645) (lf 121506572181645)) (lf 35738222026805) (lf 1892581) (lf 3359067)) (node (lf 55528357404707) (lf 140200686117039) (lf 139104127590605) (lf 12214255623))) (node (node (node (lf 95118293082253) (lf 11543273516) (lf 95118293082253) (lf 95118293082253)) (lf 6936768500368374268044) (lf 53331750395977) (lf 3482023)) (node (node (lf 84023517546408279781031942) (lf 15033172035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11363446580124630417428) (lf 53332555767837) (lf 3424567)) (node (lf 10805829783) (lf 33538661785629) (lf 1876133) (lf 3457381)) (node (lf 125905692565667) (lf 106115691421857) (lf 909421) (lf 15033491552))) (node (node (node (lf 1695919) (lf 12080242740) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 51132995624981) (lf 3326223)) (node (node (lf 10330428900450345598984) (lf 14362001487) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 93696104703966975552176150) (lf 139103053717709) (lf 3547567)) (node (lf 35736342700049) (lf 106115557138589) (lf 1892521) (lf 3457393)) (node (lf 88859811084653856798556166) (lf 55531042086981) (lf 1666398940255895602) (lf 10201096216)))) (node (node (node (node (lf 581639) (lf 13892812828) (lf 581639) (lf 581639)) (lf 1400875) (lf 12175328519692063703106) (lf 139104060407996)) (node (node (lf 46730922074131) (lf 138550679928886) (lf 46730922074131) (lf 46730922074131)) (lf 4362477609) (lf 1761481) (lf 3391779)) (node (node (lf 119859250970779) (lf 126458199326806) (lf 119859250970779) (lf 119859250970779)) (lf 1531963) (lf 8265145767599913156766) (lf 3375445)) (node (lf 10699336765825203077155) (lf 69823216705591) (lf 8389501029) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 13892911144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 15906611405) (lf 1024065)) (node (node (lf 116558702772373) (lf 12885549120) (lf 116558702772373) (lf 116558702772373)) (lf 3557187603) (lf 14967087323) (lf 3440941)) (node (lf 8117414157133615939732) (lf 33539064504365) (lf 1892515) (lf 3277151)) (node (lf 55528357437477) (lf 140200551866551) (lf 1067481769849749676) (lf 12885426183))) (node (node (node (lf 647185) (lf 116559775957036) (lf 647185) (lf 647185)) (lf 8707709974640019669132) (lf 5436416017) (lf 3547567)) (node (node (lf 963870386419851398) (lf 17046683715) (lf 963870386419851398) (lf 963870386419851398)) (lf 12617949348) (lf 68725718556701) (lf 3359035)) (node (lf 12819095707) (lf 95509714830349899919622172) (lf 61029808136231) (lf 3408231)) (node (lf 125906229502117) (lf 869299194305052832) (lf 909361) (lf 15436144742))) (node (node (node (lf 2214731785) (lf 123157382692916) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 12544200348022960848916) (lf 3277079)) (node (node (lf 10805780631) (lf 15301640271) (lf 10805780631) (lf 10805780631)) (lf 104465886920854) (lf 8265136760400524181660) (lf 3227975)) (node (lf 106113677910173) (lf 139101174472861) (lf 126459139653800) (lf 3391859)) (node (lf 100617059360931) (lf 125358017413317) (lf 7986798679) (lf 116558433779736))))) (node (node (node (node (node (lf 1327238) (lf 138548666662936) (lf 1327238) (lf 1327238)) (lf 1384489) (lf 1035941177416278150) (lf 8523833403)) (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 65427317907479) (lf 3490073)) (node (node (lf 32437673631771) (lf 16913129596) (lf 32437673631771) (lf 32437673631771)) (lf 104465886920854) (lf 53332690001951) (lf 3424585)) (node (lf 123705863938201) (lf 7084401006900703232156) (lf 1941739) (lf 3252619))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 1925327) (lf 17114710238)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 1843401) (lf 3309863)) (node (node (lf 85835946946058649289785356) (lf 138553498501216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 855787295844155546) (lf 6510321697) (lf 3539285)) (node (lf 1368227) (lf 106115691405495) (lf 7315497005) (lf 10470088732))) (node (node (node (lf 900812294652502150) (lf 126455112319016) (lf 900812294652502150) (lf 900812294652502150)) (lf 130304007577771) (lf 778319) (lf 3227907)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 53332555817045) (lf 3391797)) (node (lf 4228128799) (lf 68723570860061) (lf 195720318328900) (lf 3440993)) (node (lf 55528894341157) (lf 7084410014100092207262) (lf 8523735143) (lf 1105999))) (node (node (node (lf 1302673) (lf 138550008840236) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 5839167571) (lf 3178765)) (node (node (lf 31337759301641) (lf 123158724870216) (lf 31337759301641) (lf 31337759301641)) (lf 31339772796951) (lf 121510733455517) (lf 3244351)) (node (lf 1318945) (lf 103916399665325) (lf 1958119) (lf 3391851)) (node (lf 56627600613411) (lf 680003) (lf 1657385143260282928) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 10920688686960707141640) (lf 1477220814650114056) (lf 8389615709)) (node (node (lf 7674638256168252833928) (lf 12214460470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 12618104422856248573974) (lf 3277083)) (node (node (lf 50031738740763) (lf 123159530176596) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 105785658228184424664121374) (lf 3162443)) (node (lf 123708011454609) (lf 35738356244535) (lf 1925291) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 102816082665643) (lf 5436448837) (lf 140203706269886)) (node (node (lf 29139004465157) (lf 123157785346106) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 1794139) (lf 3457321)) (node (node (lf 121506572230805) (lf 139653278580836) (lf 121506572230805) (lf 121506572230805)) (lf 103366643761306) (lf 15101321377) (lf 3473751)) (node (lf 29139809902627) (lf 106115691372719) (lf 139104127639781) (lf 11543830572))) (node (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (lf 130304007577765) (lf 1827023) (lf 3326211)) (node (node (lf 30238650327059) (lf 13422362691) (lf 30238650327059) (lf 30238650327059)) (lf 93089501971846011145191444) (lf 68725718605853) (lf 3522869)) (node (lf 6375858207) (lf 35738221912093) (lf 1603340847750348836) (lf 3375461)) (node (lf 95119098552483) (lf 4362592289) (lf 140203773452463) (lf 14362001415))) (node (node (node (lf 1433735) (lf 105565196386356) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 5839151123) (lf 3244303)) (node (node (lf 10330320810210796666888) (lf 139651399532616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 93694038668630720082395158) (lf 139103322218701) (lf 3440961)) (node (lf 18143888220177) (lf 139100906021037) (lf 16040911015) (lf 3375473)) (node (lf 56628540137507) (lf 55531042054213) (lf 1007699) (lf 100065759117336)))) (node (node (node (node (lf 73735) (lf 10469531676) (lf 73735) (lf 73735)) (lf 11342766245) (lf 647245) (lf 16980476124)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 1761493) (lf 3440927)) (node (node (lf 120407194837147) (lf 139652204838996) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 140202833862815) (lf 3293515)) (node (lf 1335331) (lf 35738356211743) (lf 7315742765) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 11274838056) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 6241755149) (lf 1040449)) (node (node (lf 117110136316053) (lf 139650460008506) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 8255168603) (lf 3244331)) (node (lf 121508719730837) (lf 35738222026797) (lf 1925349) (lf 3277149)) (node (lf 55528894275619) (lf 140200686117023) (lf 139104127590573) (lf 12214919222))) (node (node (node (lf 112711552966797) (lf 109962706092076) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 5436448841) (lf 3490053)) (node (node (lf 100615985504407) (lf 15301640259) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 53332555702301) (lf 3473719)) (node (lf 12819112095) (lf 68723570810925) (lf 15906676901) (lf 3506533)) (node (lf 125906229436579) (lf 869299194305052832) (lf 7449976913) (lf 15301640199))) (node (node (node (lf 927837191354318982) (lf 13893009460) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 1531274456545771588) (lf 3358995)) (node (node (lf 10330428900450345582600) (lf 14362992726) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 93696104730989123407757334) (lf 121510330736797) (lf 3178821)) (node (lf 53328528744465) (lf 139101174472885) (lf 1876169) (lf 3482023)) (node (lf 100616656707747) (lf 55530505150469) (lf 8523800679) (lf 109961363914776)))) (node (node (node (node (lf 1122439) (lf 116558702215196) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 1695949) (lf 139104060407996)) (node (node (lf 29139004465171) (lf 139650191573046) (lf 29139004465171) (lf 29139004465171)) (lf 3288670225) (lf 1761433) (lf 3457315)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 34638576050203) (lf 9371954918371161129118) (lf 3391829)) (node (lf 11208532131) (lf 69823216672815) (lf 7315693645) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 90673421238059478307651620) (lf 15906480269) (lf 8389402689)) (node (node (lf 116560313417877) (lf 13893107776) (lf 116560313417877) (lf 116560313417877)) (lf 3959873587) (lf 14832853147) (lf 3457325)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 1925283) (lf 3318163)) (node (lf 29139809902597) (lf 140200551866543) (lf 1957999) (lf 12886007872))) (node (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (lf 8707709976289488437388) (lf 6510223377) (lf 3383707)) (node (node (lf 1253401) (lf 13422420040) (lf 1253401) (lf 1253401)) (lf 12617949332) (lf 68725718491165) (lf 3391803)) (node (lf 14966579355) (lf 106115557187765) (lf 1612353545167495238) (lf 3424615)) (node (lf 1026915284316102818) (lf 106115624206496) (lf 893009) (lf 16912449543))) (node (node (node (lf 3288473609) (lf 125356405981236) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 1531274456545656852) (lf 3375385)) (node (node (lf 88520954912905) (lf 15302516836) (lf 88520954912905) (lf 88520954912905)) (lf 12752183462) (lf 9298154428528259072156) (lf 3260743)) (node (lf 106113677910169) (lf 103915996946589) (lf 1925227) (lf 3424627)) (node (lf 127005875298467) (lf 56630687899719) (lf 7986798647) (lf 117657945423896))))) (node (node (node (node (node (lf 872488965) (lf 139648178307096) (lf 872488965) (lf 872488965)) (lf 22542605918217) (lf 1646665) (lf 8255266875)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (lf 8781505959783715651750) (lf 12618104422856248672326) (lf 3522841)) (node (node (lf 32437539397651) (lf 17046683727) (lf 32437539397651) (lf 32437539397651)) (lf 35737953558581) (lf 69825364451415) (lf 3457353)) (node (lf 106113677893777) (lf 9298023808194401632412) (lf 15906726059) (lf 3277175))) (node (node (node (lf 13745036271621) (lf 138548935098396) (lf 13745036271621) (lf 13745036271621)) (lf 10994736874783114616866) (lf 1925339) (lf 17114710206)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 1843353) (lf 3375401)) (node (node (lf 85837127663781805736280084) (lf 139653010145376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104466222637226) (lf 12986944728738600452128) (lf 3359063)) (node (lf 1400995) (lf 106115691405487) (lf 68726792429645) (lf 11274616839))) (node (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (lf 130303739125925) (lf 909391) (lf 3252619)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 53332555816989) (lf 3424565)) (node (lf 2080595991) (lf 35738221977645) (lf 195720318328868) (lf 3490145)) (node (lf 55528357404677) (lf 1581121) (lf 7449927727) (lf 1695879))) (node (node (node (lf 1433745) (lf 139649520484396) (lf 1433745) (lf 1433745)) (lf 3154468903) (lf 6107603027) (lf 3244301)) (node (node (lf 31338296188949) (lf 125357748158536) (lf 31338296188949) (lf 31338296188949)) (lf 31339772698647) (lf 139103053766813) (lf 3277119)) (node (lf 18144022470681) (lf 103916399665309) (lf 1892519) (lf 3441003)) (node (lf 30239724216359) (lf 1613893) (lf 1007735) (lf 92369177608216)))) (node (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 10920724715757726105608) (lf 1477224663142154248) (lf 8389369917)) (node (node (lf 1812127763) (lf 13893025846) (lf 1812127763) (lf 1812127763)) (lf 3288719401) (lf 14967038103) (lf 3391773)) (node (node (lf 10404368998033204142098) (lf 125358553464916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558553) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 8264866511433774596240) (lf 35738356244527) (lf 1941613) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 100066832859176) (lf 40133852209157) (lf 40133852209157)) (lf 102815948431523) (lf 6241787981) (lf 1040509)) (node (node (lf 46732801187861) (lf 125356808634426) (lf 46732801187861) (lf 46732801187861)) (lf 864788446912544936) (lf 6376104027) (lf 3506473)) (node (node (lf 103914654638229) (lf 138553901154406) (lf 103914654638229) (lf 103914654638229)) (lf 104466155389082) (lf 15101304993) (lf 3490135)) (node (lf 55528088969251) (lf 106115691372703) (lf 130307900350637) (lf 12080021511))) (node (node (node (lf 9887797112474236461060) (lf 102266124582956) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 103915460010125) (lf 1958095) (lf 3350935)) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782372) (lf 53332555767885) (lf 3359031)) (node (lf 86441664369572614550798358) (lf 68723839311917) (lf 1603340847750348836) (lf 3391845)) (node (lf 99517145063587) (lf 96716463925156082222497824) (lf 1144045712696983758) (lf 14362402902))) (node (node (node (lf 1433759) (lf 12080144436) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 1744981) (lf 3260687)) (node (node (lf 10330428900450345598996) (lf 14227767375) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 93696104730989123407855654) (lf 123709890863261) (lf 3506497)) (node (lf 35736342732825) (lf 139100906021021) (lf 1892581) (lf 3408241)) (node (lf 56628540203047) (lf 46734143692805) (lf 1007667) (lf 102264782405656)))) (node (node (node (node (lf 188423) (lf 109961632350236) (lf 188423) (lf 188423)) (lf 11879653543) (lf 745551) (lf 16980476092)) (node (node (lf 15944596496403) (lf 125356540198966) (lf 15944596496403) (lf 15944596496403)) (lf 3288703017) (lf 15101255881) (lf 3178785)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 140202699612375) (lf 3342667)) (node (lf 2617548835) (lf 34638576148527) (lf 68726792478821) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 100344827939109294114897932) (lf 8523620417)) (node (node (lf 117110136348821) (lf 12885450816) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 6376087579) (lf 3309867)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 1876131) (lf 3211615)) (node (lf 29140078370853) (lf 105015911309487) (lf 130307497500845) (lf 12482723847))) (node (node (node (lf 94568470151309) (lf 11543371820) (lf 94568470151309) (lf 94568470151309)) (lf 8707655931444491223180) (lf 6510223433) (lf 3514795)) (node (node (lf 118209782161559) (lf 15435874371) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608667668) (lf 68725718556749) (lf 3506487)) (node (lf 14966595743) (lf 68723570810909) (lf 1892455) (lf 3539301)) (node (lf 99517413531813) (lf 106115624304816) (lf 7449976881) (lf 15301927012))) (node (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1531274456545771540) (lf 3490067)) (node (node (lf 10268893333) (lf 15033172047) (lf 10268893333) (lf 10268893333)) (lf 93696104730988573316399126) (lf 139103053717661) (lf 3342661)) (node (lf 53330676293657) (lf 106115557073053) (lf 1876137) (lf 3539313)) (node (lf 100617059377319) (lf 55531042021381) (lf 8523800663) (lf 10201194520)))) (node (node (node (node (lf 1237127) (lf 117658213859356) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 1794253) (lf 2089087)) (node (node (lf 46732801122323) (lf 105565599039546) (lf 46732801122323) (lf 46732801122323)) (lf 4362477585) (lf 1843413) (lf 3309861)) (node (node (lf 51129505521691) (lf 139652339056726) (lf 51129505521691) (lf 51129505521691)) (lf 94905178124558541550665770) (lf 1843297) (lf 3424597)) (node (lf 11476967587) (lf 69823216672799) (lf 7315693613) (lf 10200743943))) (node (node (node (lf 79791760605864921497911300) (lf 117659019165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651596) (lf 8707854109071898083468) (lf 794689)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 14967070875) (lf 3522861)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 128658297356450) (lf 3342687)) (node (lf 55528894308389) (lf 140200551866527) (lf 7449960551) (lf 1105987))) (node (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 1433647) (lf 123709085556937) (lf 3178761)) (node (node (lf 18143619768341) (lf 13893173320) (lf 18143619768341) (lf 18143619768341)) (lf 12148048020) (lf 105181121531399715726917660) (lf 3440955)) (node (lf 12819095703) (lf 106115557187757) (lf 1612353545167495206) (lf 3457383)) (node (lf 1026919682362613922) (lf 106115489988768) (lf 892977) (lf 16912539772))) (node (node (node (lf 3288604689) (lf 126455917625396) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 14832803989) (lf 3408153)) (node (node (lf 10805780629) (lf 15435874383) (lf 10805780629) (lf 10805780629)) (lf 12752183446) (lf 1826911) (lf 3342663)) (node (lf 123708011454623) (lf 139100905971885) (lf 7315742763) (lf 3473779)) (node (lf 127005875364007) (lf 98530627489893313900199942) (lf 7986667575) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5416b4ae187da151256fc2d315bb17c423b49f9950a1ab64fc86ac94cb1844532847695b71d442a24ad58aee2b5256cc1f5135d2b5e06585ff05e12b562cd892c87530ea4192c11306492b4e1fe85608f2f0aac15180748ea71514343c7970ea51a063c486808cb7196c3434ad1862a232a335c66b00c12b3e36280f4959b0ff42ae4acb816a0b72564c96505a92b1e0ae811a8ca7194c3564ac582ca0e2c1ec46ab8f121aaa561c0a5155525be4b786aa8e231c4420d4ac185360c6401c8213157f03d44cbc6ad0eea1a0a38ec9970e392af63a786a88a47148c0774abb87da153a55cc17701dd2ade0578ab589a62ab2559c59f0a8d2ac627f8526955f0fb44f54aad87da11f2555c171155300e407a4aa780aa04fa552c0ab08f12a8e1bc886695430dec0c1861b087a04fa07cc0f904312a7e0fa82fc8e2706e41094649883619243894a9d83c2158254dc1e7072e0bba342c7490d092a6618082fd017e0e2c07783cf152f25bc3404a958ca61d4c2a34a9386760adc4c74a9188ae103a547c5fd03d60bba546c0cb123d26261bb83d707be0ed44c44a8b802e00641794a8983d6082a543c1eb041d12062718480950b02ac16b47278f3a1c9a541c3a506512a061aa82ce94ff062c15683dc94fb0d7416d4a7b80c20e8c373c66f0ed61b9a53cc15714ef022403a4a758f4a25c2539c53b000929c61d986268e1b022413c80748c831904386841a83270adc19982ce83230644032819294df11942444a6d81560b442f8847894d7181418f4a698a96299e4b282ce830b060c0c288c294cb1e5438fc7890e3d29561538a5494c717e41cd82f0877308bc19343b7845a01d408983b9065108b611683b694c302ec16e470f8e1e106a1dbc3b7064d297e12086918b1e185232bc6570d21297631e880494b70a9c1ef4a59877a0efc03a4a578a2618a252ac1cd0431294e089832c941b08bc19643a7874e2832519c15106520cb40aa8a3294a30a8403a4a4f89ee26de1b78618805718fc420402989e21862013c029004e26dc3f3802b095220da526c4f114970e0430c4a4987160bfa523c4a9102d291627b89e586f618624d6c827135a202a4dbc02b004e002c004800d136e2792521c3d914830ecc1da8074936f12a4251849d11c2238c23284790e42194c3a985770a96239a3acc9b70eb128fe1d282fe947b1de423c4a3b87760bfa51cc3470696219251bc53d085128d63bc82d4946709f403a4a3186f21862517c1d1139d1a3e3c9868e945b06940024a2b8b1e28a6261861492a7185429a8952944f075c4e74a258b6a1852511c1570c511bf63b586fc944325e42b04a1f8c7623aa50ec4bb0c29286e1d882fe8f2f1dd43cb4a1981760b7a50bc7570d9a0b4a50ac1a30009284e1d88626942307d40024a0f83ae274212ac25304aa10f402c4a0d875201d2505c47714131d4c3ba8720940f07dc4fd4a0583ea0bea501c9a50a4d280613b815500e927fe3de897093fb07d418049fb875a0bea05ec0bd020127e632986c88d27196c34946bd8eea1af24fbc2a500e91d3e3c9874e93eb073c16d49f387560ca24f8c37505b527be1d5862893db16d44f449eb88ca11e24f4c3790c2d279e1ab84db0c211a263c686888d731e4c35c46c793ce1b1a4a2c7bd1289279e3c486ba934b269438e49e58af21fd24bdc97b0e9d278e3d8800493c30a9c0eb821893bf1b244eec6530ea6152a4ebc5b50c2d0b361a489d7059a276e4a386ea93b31eb400249d786920f3a359c78d0d6527563d0897093a70a9c10c49d186e20b6a4e7c37f05b527362da861c93470dc44d1465d8cba1d642ae49cb8f9623c403a49c98f7a00124e3c2410a9a1aec3a8c7890ea127163dc800493870dd430c499d8b5a26724e0c2f3137f25cc35349bd82ba04624ddc47f0c3126e60d082da936f1e743b649b581de1b3e367879d0cf926ce030841b0cd61e3438749b182c218a24d7c2fd0602057c06c49ad8c2e18642d8895a935713dc30c49a98716269e27f86288e8f1d243a349a58f261d0a4d1c1db05b51d763c4875c93430dd416e46d98cb61b623cdc79d0f35267e08b84c08da71e24369472b8f121caa4cec5b30851266e2c786168d9b196c366499981e21b1636289978f2619fa4cac3b10c511de639186ca8cbf1de42f9403f80c200fc334878b0cbd264e2fe855e932307842af46738dfe193e030864f0ce5263e0db82ce931b0d544c5c1c5059d080e0d182029313061c03a498782fe063403a4985812a0b724c1c1bf059d260615b861105a225fe32887948e47195c391497d856e0b4211cc25d04b2067c11c497b8f261baa3c8c7930f2125e63a689778f3a1d624bac6e912e71e7436749718a6e00124b7c7890dd925b609581270096041c082896b80020184321878d0cd5191e00086458c8e19124b4c2cf12cf151c4b2c6c912c71dd43a94961856a0b424afc72512bb0f3c378c65b0de1256e27184f30851256624880bf05e1255e1d883bb070925563c9871c92a71384276842892a3019403383c4929f000420d86450f0a1c424a6c4eb0c29252e1ba86168ca31944363464d8002193c32649498d9e0bc24a3c7930d8925160e780049287228c45788a912830fb423a493f833e001249ec1eb0abd24ee2ff80cb091524e627384f9085124de0f785c70abd24d6183830f0fd5) (ReplayFast.packedGroup 6 0x1a46348854697b309e42e84bd789fe11442984bd58fca048c1204401819617fc15e83110d861b2c4b987270d0a2b5c179848b01e20e641cb81eb007200cc32a86fb0801148e06584650d861b2c39386850e46148a5e9c0ab06220b4c364865300722a1c055831105a61b2c36486850e12194c1888bc900722aa41078a9102d6079c33945238f0e148c23b4bd1837e2f3e1f6854a979b0dcc16e4bcb97020b4a5e4c03302ea03d25e3c0390425066e10f819a8cdb11a4061866c978b0a54024824097870cc430c4bc188d211da5dfc9e510192ef6525881297771ac43854bb981560b425dbc59f15752ed6497857111d52ece3c18bb183a20b6a5d7c6c10d052eb651787849757000435b8226975306a416d4ba7945e1e025d2c91d093623aa5d1ca2f13892e8601c8a909737079c5cd4b9f871618a24d4cad713521e1a2f3c3970bcd2e7610e896a9737078c5754b998376151a5cbc0f10d9e298a5cac3ef08f92e4e36b871909150a2e57581e7051608420d5c1e30356083a339c4430ce6100a5c8c1bb15652e3e5c7880b066a20425c7c337069a213a5c6c06505612e2e0dd8212971317e417745e7857a079c10e82ef0bce0c7a06dc15901b52e1e46988f70fa225aa39fc64f0e7d1cbe397874912d52e1615a879305a22e064a386d0865f0eec1974a3385720aec32349ad87760c9a192c35f05460aac19247c78b36210a192c3a7064a01d23d2c4bd06591e7640481bf10451e4e15a82f08f1b0ad4177478b903626b23c4c06b14651e1e2ff8b808f0b1f4c00247838fbe00123c0c7a100091dfe3da80048efb1f2c002477b8f9e00123bac7a500091dce3eb80048ed31f8c00247678f5200123b2c7c300091d7e3e384288e931f14002473d80260012399c02300091cbe3df800484070084101440588961012387c7c70009100e22184028803110c20043ff88860ffa201c3e3080510061f1840087ff0f8c1ff441b8e7a106a030c73d00c1000639e80008d471e1435146fb8f0a1bea379c78d0e1d190e3c686428cb31e2c32c42718de609c2049c6f30125004637980108d631bcc35846bf8de61afa34cc7890d311c163c487048d2b1e4c34a46778f2619da338c7930ce11b763c986dc8cd31d24334464b8e92192a38cc7490e5d1c263a487088cf31dd433c46758eea19d238ac7750ee51c1e3ba875e8d831dd438344b98f3a12e20cdc79d033519b63ce866c8c031e1c30045f38efe17ca34ec7810be51a6e3c185f28d331df42f946958ef617ca2c0c7670b0119e63b485808cef1d942c044b98e6612e221bc719086d106e38a841a84e31b04138419b8d32066a33ac69d033519c634d819a829f1a540a740938cf2024a336c675012519a633b809280c319c403046598cd2018232ac66d00c1004632c80108c97195400840018c9600024b6c34112d92c7e2fd8b1e95d7005c5754a3380e228ca01fc015007d2a8627c8aa0926f17f449b4a63857a298a0f8c01903e107ce00c81f287f30f841fc450f888a143a285c4450a151436222850c807b005401e403b802a00ea201c01b0805100600d840087ff006c1ff40d3802e034a386c44f0e1929e62268a788087007402144638892118a230c44908c1036600f80d881b7007c06d420384f6080a100c0210401174622785d08a3b113428e45cf889e173a28dc44d0a35011600e8044965b09fc59640fd803a03f25c1c3b107b92e0623280cb091119be33780608c5b0ec431646438c8600025bfc3ed081929560208a548db71e7436d4a01811228025bec5110c512dee4be8b798cbe1b0a345c4730cbf1e7432f45b78f7a068400245af8b6e16bc2144645821e0004322868a96ef12ec3144add95ba0b4205ec01f003a02f25bac07516e7007c5b8c02105f52cc64538b3096df1f9c0df8800876f0dac1db4b6d8b06189a5b5c357067e20425b4c3ab064d2d9e284850713651a5e34b806096cb14cc3ed46978cd21e2c34b4b638b92189a4a4c38b0f3a25225b0c5c50ac51dae2e2855e89fb107421184fc8dcf0e8437380608cdf1dac3374b5f837e21825aec2b5151d2d6e25e83288a0722b445a850311550f6e1af83ab07b508ce1b58233064d2d664b382d296af0b4c5aac6ad04152d4e232847696a31f6c00243a986c20ea25a7c0bf09112d3605f8302846b08d41964b4b875e0eb403a4b4995ee25a25a3c1c5036e210a5a2c2b5131d2d0e05787e496830ab44fb4b3f87820f0c03a4b3d855a01d259dc46509152ce617e81f700ea035417f4b378a66248259ac5eb0bd22c4a599c5a314c92cc63dc8074965f17c41648478965b162c11b4b2b839a08bc1294b29856e0cfc16a4b2788d61404243418180a6060409f4b25819603c2591c0bf09152c8606180f08cc71e143314b1f87fa2c76205848716371c9c3804b19926217f444e4b17854e0f5a07ec08501fa010a58acad70d9e03ca589c2d116231de423b4b0f81462c1238bc71708352c360558b04961706fc1094b0995122c1e55e8546960b03d4581c6c505a12c0615b833305a12bfe15a82f295fb11642074afb83ee0bf257cc37305b12bde2f786110d0e151a57ac46507da11e4579ca090a892bc6268847692eb0c3c1c682bd079e25d456b4aef8bda11da576c2b515012bae06380c312d52ba60df8ae7856a0b4a4bec33f12f92b960f0830095c7)) (q (ReplayFast.packedGroup 6 0xec40f08b611265178601680a501ba1f7c48188d90fba333c497857111d600e41f6845d1102334c35787550e961c94390865b0d8232d420888c90932247461183111136309455d85e1135e0832611c039155203c40b28c2301962fc444d474b87da029423e8bcf099607043a545438a861512669c0a50e4627ac5d2445d862e117251eca3d05a5333e2a08205005a155c252857a982f06fc15a8b56974b126448e474b8a8a06bc2a1445d837e305a016c92509a60294016889b0e96211c2bc85730aee23ac497892b08ae17f45d283ed08ba1c6c390830b061e25dc3608963110223242088545004a167c2e988650abe07844f0474b814a0c4422e892b0ade15d449788eb0bfa07ac01c8aab0cfa1a0c4bb86530422176c2af445d89a602946678ba4805b24942698171014a03743a5884708ba00b466b8cd508ae23ac2b8857512562e9439287210cb6258c07780bf19a6220416f8be197c20bfa669c1bf0bba151a4d2c2df05fe0c040ce83ad04011d2e2bc857711d624ac22b8ba5134a335222ec4d302e2029418b83191102232422e88eb0aea24ac5d28c250e421c7c4b187450a8e177466a445d8072115c66a874b0cb603b405f82ff076218cc499402d900a0254492817109a6334c4238cd7120623643ee8cd508ae117447585710aea126c497892b123a2e942fd871b0e4a25dc32d80ef005a02fc17f830103c20a042af82010b8e06546644cd78e961d0c32d895515522e9447585751255335629384ff0c7e18cc46489951265334e49284d3100a05c404a85790aee23ac4958aad0e4a196c07780bf0c7e18cc17f88c919a30ec44994ccf8e4a196c0b880f501de1c844b1871b12ee240c46c80cb123a126c4758aab07da00d401788470ae624bc2fe8545126e152c2e98aeb032e157a5d2cb53155a2e92666c7070da900b601680a101e916662cc8b98999711ac236894e99930324062896a998f06ec14b859f1611331615f82c10c85330e2fe81eb061a15843b187610db21c6454785f1090d06e618881b899830dcc4084cbf88ae00e42cd8cbd87da151460184108b870ff401c870b0e621d8c206840f167615842ae83ef07d2116c06280c903ca170a65dc6810e893236198834b069e21ac4278c8d05b50a562de855c837300e42fe81eb150e06ac179821103720a545754cb98b522e6265bc4790e3a03c265ac319014a05bc5544c9186e232425c9c5fd08ca0ff40658b9305e532ce38c86d69963217c1bb8820995f20341bb884a995b248c655c499123532a62a982da994f126442f41db98ee076a652c6c10e41328e1be8c9e99430c4418c8886993f0b6c64ec1d11391326e15583de99330ec41ec4c9796960f6264ac8710ae221fa1ccc399072e1952649c5330a6e2d42648c3d907be0aac5204c8f805a03c20a1c14301e12a6e15e8a9a98cb0af40638c64991b07444e24c8b915e14dc4e24c898e9e321e1fb81c10a95321619c833f10d9320e2338474990314f44e44c7f93fe231263ec5370ed131ee29b878498f305ac06380f298ef0dcc1b8880a98eb0ba419041db85b6076c0ea89d898e7303462089b298e323ec46a87d5136531be0da854298db16fc2ae4713805a1c4a635c2ef17360bc2634c1730ca9319e1098197042131961cc82f098c70ec417e45438b3a16442a187170c9a11a404d847898c324142144c5f91e210a262ec03302da03d262dc0bf05fd316615b8bb898af0e2c3134c5589fe18921cfc297053621421cec39f073a19aa629c1bf0a8d31461988379150a06dc4274c4f835e151a626c11d0175192621886488b87190c323866b0b861c42625c2bd0cbd31261ba83811025311e1bf838110153116016800f042510c623b843108f11926324873509bd310e32186a08973119c08484cb187a12e2620c3e507c211e261fc169029603ba61ec467095e11da37ac0ab16011a5e32c866b0dea190c234847708f210c41fc41798d2e05e261dc3e50cbd30e641d8428986f197c38d4c35905628bc3b34c338b3a1c42618c1c90a9530be1f689df93be0b52616c3790cd1308e144829718460f7a615c331066a0b6c43281d10f0530a622b84110e06309e3a78bce949302fc5244c25835206ec16d8c2386e22192610c2b7062e1f7c4828bb915260cc43348864983f1b24559c963036e2aca60ec5910a8d306e23384c508ed30662de8626982f152c3ab87550d9a1c8c16985f1154930560f080bf0601304e0db8317150a1b2435e86cb178a090411e804d00960302320c241047a013c11086410cc919a61ef83d9075e1e5a060c0ab056e087c10e82210e221c5c323864f08d2041c0608668982322f42144b5f836e2d7a607c6cb0e462a92606c017002a03c2605c6ad042530261c18618980f06dc5e34b4d83c22d3237dc6fb14660ffc169855d180b1c1c3644abf862e2afc5854bdb97b61aa25ffc0a509a62ffc5614c038e9e1c0a4eec9dd0e4130063ab854a97ff19fc4aa8aac97fb17141fe8bfb8bf61d8c2ae4bf98d62196c5f84bf79412151a5fac5b30b5a2fce43a842897e3084c10881a903c20b7c1808095017e03c25f7c5830ba12fb60f08beb85fa0c040af80d897d305dc0b7882097cf223c2144ab988ca2ae45f2c48917c71c9c33e4be186020a040ce820097bf07544e44bdd814a134c23b4bdb8e9e152a4d7c1e1135d) (ReplayFast.packedGroup 6 0x117622e849511521ee42c78d11115e229466b88850b3e0c2c427886b06e2185a452c831062e343a3dcc45d0936228c24a88a90f7222944578d118aee20c418b886b19530dd465448a5914a335c442830b1a1f252c43547b988ba126c45184951152154445788a50ae622c43dc89f78ea22b82452c831062e21ac685837505b606a45eb88a1898618623dcc7451146170c45684570aae18cc45a87b9102205c4269852709fe18a431283b317dd1ee645387b906f6344430c857b09ce13e4686842914822db222ec5c3115a229c3dc88a1114a117441885770af215cc45788a3116212544548cd7110a343c68988111a1a18cc45a8a43148227da689c5fd07da02940b884d3155a1c6c392872112ee196c4b1893701ea03bc2a28035005e2bac2e981ed0abd343e1ba837b06f221ac408884f056a02ac26981c505a61de45564cd78aee22bc2bc88a307da170c4568d0b19ae21ac687837b06f2204442784d3038a27745564d0f9a1615dc457857911460fb42e188ad114e1ee464b881109a62ab439089631336151264bcd0d192e2d2c4fbc17b13ee0f5a686c1871a130ab41ef4cd786ea335c16d445d9a12221424d8495114622a422e8d0b8156342c435445d9a1e20441bd8d11115e0fb422e8d0d10d5344630c84e7133a185a687c5c3115a05c455584d30d021d1422b85270c6613fc4ca88b49a1334244358495093622a44518d0b06ea343616d89c30352130c30b858f0aaa2f5c4574d0b86ea2612684cc17015612544544c178b8622b468488b10bfa07ac68588a30aea22bc57481bf182e1b0c364897712c6157c2eb85469a17170c4568d0911620ad445088a51a160b4c1688ae9036e0cc445789d7109d342e15a81eb0bfa00e468186c30d961b244b986850ca62a3c5e48a87042206b40de826315d5342645088a50ade15c445788a315d206fc22b80390d961b2434287090ca603c45e48411041e0fc45cd4d0793ca2042682c1bf0a95340e17986cf01e134062698cff88ca11dc67cc48719b725543944c518156148c57445c38b86336c4278c51115e1264455849f1152129c25287ef11460fb467c8cfb116215cc41881bb19ea151c435875513861c8c2618cee99f3314445785c319b6167c4274cdb914e28c41bc84ed09c233dc30b4c51893e22a42e18cdb094a0de4451884f0aee20c414b8cf906ea21ac1bc884f036e00e418b8c0b18a133b638c86ca99d70a5c5e34ce7850a17423dbc0ab1709170e673858f113e1264455849f1152170c66d88af0f6e22c467d8cea99d31514607ca0908e91ede66d8571094e1fbc67486188b871264455849f1152119444f85c3116215c42b78573114622bc41884a707da1fbc67a831910d6303c1bf8811109e06ec67645c399ce127c45484991156163c44f84a5114633ec45785b50aee213c4188cf905320cc43db88a1114a0c642e18811070221ac0db8a8519fb1ab45e34cfb87fa17ec23283ed15ea15143a687550e4e1c24245840d01c233e625387ee8b87170c65a4cf78b6210a2679c7570d622f1a673cce7129a22a2673cce719e6227a67ac0ab08b933ce25384a50fde1854674c8a3093222ac45784c309e233bc4088725014a196c67485d5116133c638e80ee981f0cc41c0838310d6213c0e28c0e99db1264455846519da029423c4cef88ca11bc4a14ced8e42258c2a583ed19d712944514ce98ae215cc4518831094e32d43f74ce7914e254a607cc0f150933960ea82da99c712245f180ee92b7229c4ad4ce182e203ba661c3fd1985337e38c876099bb1bb41e74cdb8c32185c270899c99b3160c30b49978072084c4cb80f299af073c4e24cd58b12189a669c31905362f1a668c977052b0a54312499d914e26724b7c96f0421333e4bb8560994713ac30c4c8d86960ce44354c8586723232615cc2b06662202612c89f068a32141a1881319462142611c97305dd308614082830c4d2f5e1f68aad147b28242a749b184f626c2007c0a7147a03d433f894712aa0b4c0078aa4947b002c0068a3c96c30ee43c14ac195ae32cc3c349b1834608da2f0c3b5136100b6052802d0bc2211c536c5790ae615dc475892f125617545d249a5814a05bc18a834901de1bbc33f45d587da17ec1fe8af513d61c6c39089770d8215742ea840a8e97075c1b282da8ddf251c4aa8a6c8bc30814016846f023a03742f0892b0ade15d449788eb0dde1a1438487230e3232d4464874b1102126448e85fb07fa2cec05f80cb113602ec4d2474b8072029418b8aa902ca2e942fd846507fa2d4c207848709862f5a377c5e1125615d447580390ade24bc01680a50dde1b2c3a58317158223245b08aa901e2059405f8499123a032c44d8c21147e22ca5b0c90311b21f745d285c38cfe255432d80a50bf62d4c26585c295830c5c052890311b21f740b7829b196a0d2433f865b05a20f3c4aa86350bd617c41c584771266295c26585c312391d2e35785e1125615d447580390ade24bc05288810e96232418c816f05362b0410881a903c207ac44d82db06622a623a5c8810ec21784495857511d615bc497802d093224742fd83fd16c219f43938b3b017e032c3a5889a96c3247435787610bc224ac2ba88eb014a308c2f0892b0aea23ac2b7892f123a0ff42fd8311113615842ae81e10b8a334417e49af82c203623a5c2ff0602))) (q (q (ReplayFast.packedGroup 6 0x377e44d830f1191377645c830f1115376e0ac832e9bb307dc1e082fc9baf22e418a88709bab17ec2f6856119be122a54ec9771539374e43d83151185374619f8343109528460108a109b9f0bfc0ac8a829b4f369c43b4dcd90fe0c544634dcb90fa0c544624945928a0b6a6e4c42709f5371e26184d3189218626e2c1cf13b1370e2a389209b83073c3b44dbf86d20ca26dec80f07020b6c0e7877e9b77130c2698a4b101d36e63ef8ad90f05365e6cb82fc9b6f073c3c24db591820a6442e4db3917e0a6442d4db1918e0a644314daf918a0a64430428787aa0a1c68c4dad91960c3c44e4dab91220c2c43b4da990f60c2c44a4da7862a22fa6d2c3a507ad368e0e78782969f13fc5a74da18b36151a6cfc33106f62d0c16a4d9d926a1fb26cdc5f50ed52b4656888829b33230418a88789b2f07d43c14d9591260c2c43c4d9386fa0b626c5cd8b1b1a221a6c5c3151b15288e03a8a4114460f726c8c18f07b9363e26884749b1b21b418587f09b1724d4434415982b203626c4c0a7005e03d26c3c7510a8d36166c28833062a1f9a6c2c313062e1fc26c1cd8110660c1c4174d8186260c244434d7f89b62d4a6bec9270c5e24926bdc0af01461fea6bcc357069223226bbc92d11da245455b88829aeb206c2144a7782a229da6b9c8b5068a20a26b8c34106411cce002877b0e66007c2484d6f83d635526b6c75f000935ae227844d0c49349e69382f29ad30ec41eb4d67837e0aec04c82d2860703541814d658b3e07142a34a718b1e2532092c5cd14e10446092812b09660442132c26504c2157a6b1c1b5039228cc321809d05a135860da86469a4b06fc2a74d19830e05ec03a4cfb83060f7a66bc3b107b20f5c695870c928712ec5bb8cd70c4922ae1fe8c02914717b430842e585ca22cc4a188310ae615dc68c8579116222bc4518d250c7222a44568cfb1155357e0b283dc9abb0ab41528a4107b229e43144d5b83120f7a4ccc0cb056a02ac4cc8bb897cb05ac2828be501e5356639b850c9aaf0ecc4c34d298196196c36c80f3028a2b5a68ac1e703c625aa4a1c9431a29349e10380f0991715c4255494385ca22cc6948c8b110a250c18881eb11463554455c8ab05ca349c4594d558bfa032c1fe8d55091617c41798ccd999a15826aac5fd1a7f34fc3964d538be2122a6a8c597035e253a6a7c5fd01960ff459d4d159a2a22c26a6c211137e0bd26a5c09b0152190a6a4c0970c8d351e3938b3a98071514601840a9a8b28245704d1985ca22cc2bb8d189a87255423a494392861fba6a0c3ed163934fe38385608a03141428089b29a7b1c1c3904d3b92ee34e627f82949a5f0ec4509856b05f9322e4a182e5116634bc44f86390c5e22b445a84990bc30ec417f85e101b1250e17288b3094612a424e84a71152228c45588ad08ca250c6454d37862a028c0b78acf15c534d633586550c8628cc04c82d09a67166c0df8b07161534c62cd8c529a5f0b9431d88b29a4b127c6924d2d81b20bfa695c15305fd343e0c3817b1696343a692c2e51a4a22ca694c4a51a49349e24c8d258c7222b24a1c3ed080e166c2a0846f09a22bcc4a14cf587da33d2691c6291a43123c17f49918b7a264268fcb1b0819329665284109a3b27e46694d1b87fa103a332c5f50cc92b362fb85c5159934662cd88ae98a30c446284d17816a0b7a68ac53b1389344e66f848c9a2332641d8817b1a1f1e5c1eb454388ce150a4dac9b50f25342e2dc861c8ccb17142ae465987fa158a027c6590cca013a683c465090d33be205855d12ee1c02619c5911865339e1bf8616982f0e2c1e74ba381462aaa581cb0301dd2d3615a80ab0a462ee237bc58319cd170e19888a087f30fe432686f685cb170c45682e50c7e227a58fc2b51305256e27186188f7310ec30c4503829626ca22ec311160e084a172c45d0a060b9430b85c3115a18cc45a861909c6256c2c186250c4e0ed428d47598eb21572172c45d0b860b943dc8831133b15e425547b985ca11742e187b90aea12aa4cdc8a116a51ee6457845d05ca22a428187ef1156342c30c84c316a61c844b1899b0f71255e20384aa8a070b943f785c3115a0dec408817106ea21ac0518379109e255c28188b092af15bc2b98571115e20c4451829700722afa281c5c30a0622b431988b48a07117445585fb05ca1fbc1bd881106ea21ac0518379109e0cc428188310aee15e445788a3038a167c1fe85470e9a1d5c4bb86cd0aba0b5c2de830b14262212281c2e50fde170c456837b102205c41ba886b01460de44278331062e06dc14b8c1705ae221436586c907621a1432980ef169a082a172c45d1156170c45684a3095222a44518465163e20c45d188af0ade22c42fd83fd133a0cc41ba837b06f221ac408884f036e02bc269847719fe1c6c39284ff0a061c9c366862912ae2cec16b82d505ca22124cec5c3115a2e8c457856f0c2e26742d686190c6612ec45a86250c52335e1d985d097472c7c4188cd70e42258c5d185470b1e167c4f4884e974706fc0dd886b1746213a66bc4a3115212a42a0845d1156170c4568cef0986134c6834cd18aae15ea58fc45d1156128c45484650952228c2e188ad0aee15cc45788b107da115c2fd83fd08162c7c38084ff19a2140a452c5bd0c491ee62a38b99035206fc42789cf10d5117622e849d0fdd) (ReplayFast.packedGroup 6 0x347c30884dd1a2619c44e386990b02332a4e3c3f1038e012c60185e3138d19c615e85fd03da087c0d985610ce21d6a689c48b0d3b1c6434e45818b7e08842c046998eba344c34c4d1f87fa0af430185fd0b361e3c3ca89770cbe1d442b0855d1b4215140f685bf038e0fac6654d1398da332a60cca41140735741eb42f787be0f5c1d98d18842b15dc3eb88fd112e0c2c43e8a0f10c2168c17b8d5d07be0f5c1d9898704290bde198837306ba208c172860305ee246431c8921093e243c49dc46509b6029453242f78932085631c892081cf0a542bb80e70fae23f44958215167a37b444b8375061621f210ac57701ce24ac2b982951b9623141878215112d039e2b982950aee15e417b893b1a26362c6ee80e701d636f446388870bf60ff40658a031186127c6e983ed0baa2cec0748d1e9407231c1fe85fb0a3e115c2558a031b76306431486250b7a0a142ae85d10eb61d842c1874f0c2e231c45d87bb116e0dfc624885102e237ca60cc4ff0a36288c0b18c189b7b15cc07380eb061e22646de8cd91122127c31f8dde9b77107c21384e30c3218541bf85ba94070ff42fd80e301d237aa075c8c1061e224a073c499092a366427f8dd31bbe039c6dd830f1b8d039e22b80e701d203ac5018aac81cf115c1f68dd70822039c38287450a4d377e44a830f1185375e1f68457194a2ab26e9c891061e22fa6ccc6290c4a0a146e94d138ae60a542bc8ddf1b3208566898dd90932125410a86251ba7174421084270b06185430b838109f5085624a84990ae615dc2478517060207d410a853f05b610842c283811b4f13ec30a4d999bae366424c84951ba6369c22b83ed1be2104407480eb1bea163c57087570eaa1b343918ab508f22ab42f884c30c3218fc6fbc33110da204c16a81c5070621426fac3ed08ae185430b84c3155a1c8438f89630e8a1514293859f09fe18fc314862510a20f042e883831b9310846e44df187da1c0c4aa874f0a8a163c30a84c3155a02ac6f4c63f10d9377e2418d129b470f0c06c4d13999a0f0c06c8a1194220c02295c52d0a560232666c2ff135e18a249dc2f7052a23246ef893b123a2b6e24c896b8c7e249249dc4831b711d6638c875485ef15cc14a8579167a1d641c583b3076a0eac1728adb0fba240c46c87df120a23ac497889b14820c2c15e8077055a22046898827005a244c24a849f123a24941fe80cb1276009417b81e11b46086217bc5fd199a0bda49dc17108ae032c1fe85fd1a361c0438589730e4e25dc32d82f71276123449b80ed03da11b428280a112d535ae4fa87829a270dcc6864adb8ae615dc6b58d131bda186430b801d0042018c3e187b50986163c21d830b0f6227842dd84270b06189427f85290a361f4c24a845713960fb45708adb0eaa1d14384852701d61042689c33106f60de41ba8d131b5237a4185887110fe203422b85fd1be2038c07480a510ee12546ca83fd1bd7346c380872712ee37aa6f8c30b1096167c6d4817110fe17f443987af10de37c45708877092a36541fe8df30ec215742de86250a36107c21384e30b7618526f9c0cb07fa167c2fe84570d0a1c2438c80ed081624ec246802f07d613fc2a38625036617442be8cca9be317f4185874d0eaa1c9c4bb8723156a21dc24a8d9507fa032c6f5c55d091a31562de8c549bd321a4407884d056e028c6c8c59f038a348656485469a27127c24c8dab1b2a344c18580ab1116175444c4d1390e221fc4068cd9814a17523accb3d052a15e43ac82a507ae0f7466c837b0c5214b46c84cd9854a0f5c14a889b061622041b98d91104e127c01689128eb315cc66c8d6b0c52189c27f85bd0ba2108421385830eb223ac497889b1446247424a8519122601d401682ad104e34641ee4a238bfa0ff40658d130ab91d666b585731bda18541bd837906ea14a427d8da9092a146c6ca806514460a24690830b1116226442684570bf61d62690c87110fe21a442584570bfa1d661fe859f0eb2179266cc06d0f6a1f7c18587b10c4e0dd466c85d0967b0ec45b983b11bb218a42268b3d1a4234646f483dc967b37641d88629089a14b428a8b3d170534861d88d910c5211346904d9180ce01bc1528d909a430ec43148d211bd30ab410b807502c20bea690c3b107ba34ac3148573142617442138d210a351d4e3a986109aaf0d540e282d4859735741eb8d5707bd0a562bb88010af21fd43fc87a10ae6200c6f4833105960a543ff863f0c721fc46f68804852b127c24c87fb0ffa2bd414a859b10090b2e198809505960b743f54de98af21fd46f48deb10090a561fe85fb08ca0fb457a84790b1e1c6c30a89770a520a526f6c5731aba185c30c83df07ae10ec2978df29bd715cc401857710021fe43d08deb0ffe18fc3f88ded1be2357430b861907be0f5c21d8df382aa29046868df3128610a26f9c43b084e160c27d8625092a146a6f8c7ff08ae0dd41bd837906c61fac3f287e905ca071415b85470e9a1d5c4bb86cd05aa02546bd84950ffa17ec1fe8c030aba0f9c2de84811bdf189c31281630a3537b62c7859f0c2e0de43f44deb893e12643fd87fd07da17ec1fe8de50ba617746774de587da37945704de98aee20042b988030af21fd42cd86390ffe127c24c87fb0ffa379e1f68ae10bf60ff46f2c74d180625dc6f1c5d90ab9378600f80210601)) (q (ReplayFast.packedGroup 6 0x19525c4c1650a61256615e8b888897112c22689589c8b0d8c30b470f83a21c3a721c37514c1390622789088c5b02cc16e444f889a113c3164e3f894612843fc8c2b11bd38f60d282009c7706fc184820e94430ff45108ae096bb0c245ae4e39832e2cf271bc36913e938d614981b704792d161848b449c670b0406182f29c6306fc6298e1f92ca064a70ec1bf14ce314a705c18909e214c24cfc4e7133d294e31988f894a314dc4964a37889e113431289088b9f18fc49145af868e0ad4183836b9aca0714533432586c234341d38d46850f0ad418382ce849b14ec02a41d3829203ba08bc90f0156200202ac36b045e045c4d68a37084209342e789bf074a015208bca3708420dac001822f022e0c945b485cf00aa0e9c0c383de80ab08bc1b5805500060c94129819d050d045e51b836b000608bc02a8e1d03a6280408b81cd14a2096c0898e0a822f093408b863b1065074e1178e1e822f0dac5d8836b022e08bc02a81d3049a0ee41c5863b14a616ba51bc117146d38be49481bf10fd0bd6294862485db0bd42f582ec9c5b259c37a4e2b87ee1532714c3ed1115389e36280ee9bbb182c31c8d7c9b0317dc43c4a539b0221b41868868937f18ec31788ca849b0dac11780551c3e0dac0018117045e01540e98ddd19ee0c9412689bf14a5382e21d813c937f2324144892b06d626fc16d8880937f08bc0df83130a7624bc70589ad064e226c1c589be9c471de457449bf951226fc5ae4ddd845e01541b58e2294a7211c5298a5180062cac1548a508b5f231c43688c5110e377469841d383a616bc12d4e2585362102711c1a104b5388615a8ad69c3f06841294055822e015267bc5b919ed015602a8a369bbb0ad46ee8a8e9c3b0dac1dc454f8b36153a3dcc7b90c2d386e01b8afc97130e6c5c44a338c3218542da8384941b02b4519411786d6045c5064e19815611da594cb2905b5385e022808c9c2b070c5194e13856e355a708c175006603ca10ac5a90429383e4aa8ade965306843bf497f8c062ca44bf86108cf7161c19340d38cde19ec0694e0d837a06b43234e0b8c6a24ca704c6cf05e137de3558cdc957b2af455d4ddd8db21d5a602c5fd03d62ba460285609b1b134c05784651625359e2718614969b17ec6ee4459806a11624fbc5fb13ed1ede18587b6963f0c2c5a646f586122c7a336c3150de90ace04d866c855f0abc03382b28d2f310434b4c1386a6304a693c3111a4d31ae1888c6a97a70ad45e94d1d989237da59ec3e11679250e21389429a2b0c5468e4d0f86ee343a4dac30b1369140622285009993006468a4b67802e332239ec44516cd12e630484b88e5f1cf43974bcb86162f2a69bc5fb0cb934ae1a48d369a230ddc6884b6186d62d82665c3e5199532be18b8d6695b3000c56c499986162662642c3c31a552ba61848ae883370b0c0cd466d858219b2615c3111add03ae06e80ea984b32146124789867230aa339c01b0ce501960328788926b24d46c64c7798ee32ba703c0b30f01216642c8428880b008c2024e0588ce11a43268e048347068c1004e058dfe1c5c1ff8c6c9c070a6c1054bcb856a02ac5e582f29c032b5c6ffc6d90d3537f635682ce9bf711941fe83ed0ac234f669e84789bf31ac41054b1196220b526a1c65f0e992ebe6a1870288b311640ba840f175e03ca6eec3fd0e9a1d543938ddd0e12122c2df840b08aa332a6fac5b10c2d37ce0658ce09be3115c20546878d0e1842618c3f1186137b61b881dc9bd724242144ddf93ea1da26eec3fd0cb9374e1f684788827104c248423980aa08e26e7c5ad0c2d36f61d28dbc9b9707e45f54dc7874a0bf2652cca508e936f61b18dce9b770dec6d6c4f90c35367641b831710e1362e1bd8c96962f0de458b4d4787ae0f641528d18938f1d4c434831110591d4e1858317105d0b2e421887d0612225a075c0e70af237746d68573059615dc3a980eb0c66377a075c5f5093203ac56683fd138e127c6e949c787da271a68fc0a5156930665048aba967b0fac1f8894e94070fb46a787590a9527de1fe83ed138e15820afc30102be0bf24e3c75b0ec2255438c89eb01c62cea3e5cd8b1b3a1fc23a9c8c5061e225a14ac8050616226a10ac3ed0ea5039e2bb80e7042a0a5431d88c4852b085407382950932137214ac0e7042a0a5424f84dc8d330eec31344dd8c7218ec461429581ce166c10a8573052a15e426e86990f862b643b24699852a085407386990c7622fa34cc6990c76230234cc59b0ae6271c31d88c689bb37740758dd3138e0b2e463830f113108560738573052a15e459e82150b361a6424f849913ee137450187cb0596240447889c711e91f2e3ed87cb138e1f3a501c8df0f860b2a4fbcdab1b2a27dc4e3888b061621c24fbc87f061622624e3cae10bf617541fe874d01c6351a26ec3310b360dc41b9835d05ca180c4e384dd103e203c412881d01960ff423285fb057a344a26ec6030b3627dc30884db1122242c42d8911119e1f2447784dc93ef166c3ca89f71122242c42d8911119e1f244778d1e938f2384471893b102d1a6610a86990c72239234cc5730c7223e46d4889512461f4c507885f138e0b9434c882106e6343460c49c786ba0eac501469986b21f4447b88d30b36180c26e8917092a24341f684db0ea5137615e860306b217f42cd80cb07fa) (q (ReplayFast.packedGroup 6 0x24a2744c5fd1d113a3e44c85ff12353a36741891c9d1721742fd88629d1317ec4494e87892a127c742c9170bfe2252741c5fb125d3a061c189aa9cff2d1c5af882a9cfb24046ee89329cf30de473c4939849a1da2034c06912710c960348324849b01a4126405580d201525a0c069168133de0348cf685ef01a417b4a7780d229da6a3c0691a8d362e0348d8a992f01a464b4d0f80d2343a6aec0691ab934460348d109a3301a468c466980d219a2648c069192130b60348c2c8f2f01a43cb442980d210a25a5c069169528060348a00967f01a459f4a5980d22962520c06914812ce60348b3896eb01a45ba495380d2254a4c3c069130d26260348988948701a452143b780d20eda1d3c069074d01d603480749cf701a412680049cf317ac30b89d70b1e38744964e77909a17fc42e469f8d3e100a73ac92f0696231a739c069049a1e0a738cc610696399a737c8870bfa231a736c80f0bfa2092735c63f104139a672c83491ccf221c2ff88c09ccb139c2d88dea9cc714ec3b44e6190ce397e1aa8932823704dc09f84bd0235397614786729cb720bc44b88911caf02ac4a643db8662395c31483db097e0ca272cc80f0bfe207a630c89b0bfe24721edc62706620ee463083571cb20f6c3da875f0bfa17245a84e59901e35d42fe85c910490f6e31483b900d21dfc2fe85ff16a21dec09285191a321e5c1ed4c61913631842fe85c9125d395e19883b912021da272aca3911920d544284c2585ca309419988c89af335e4413834b1025394e30c87b90c2e00a42708d750b62202a728c33111961ee430c86171ca230442d8858710a226b419d82e49ca32ddc27383bb1bfb204c6e5c33d05c928de0348829049a1da2480ca370bf217d444c89010ae620ba579c58f15e528de2fa8dcb0bee28da6e5c9010bee03746fe84991b9620fa6fec5731bf9393e2f580ab11be17a470c4e418bd220f441b884710861f1c71fcd4500e1382e29d877e9bfb2404319884097fb15cc2b78842972715cc2b88836920317dc4808633092a2e2624f891694a70a5c27e49018bee17d44808a378c6632b2480c5f71202242c3198a0d893224324e8c1bf062e17ac36686b105a60b3c58580a306620a2440e83df07ae061c0bd83ad1395240629986330ae224024a6c5eb037e166c5ac49018bee23c44808cf5120b126447249018bee23c424c892091fb23d449548f98ef22ee247ac1bf062e17a42f580ab19ea0b4c47588e50d961c8c57848f191c6242c67a891891bf1de416948bd8986279243ac53b0f0920ee26185e90bd6127c24c84f11216207c05583491625206e5d289248ff3244441280ab06922cd227ec5eb1bfa084a226c91b092a2442225c9190b6a2172224c4f709c613cc6ba407187da2a92034ca3700e220ec034844b11e901a651b8b8909fa24140348573120228dc224844d0ff221d447e857911be18cc47c8e0b103633644a688f0911f1d3c6b248758aee01a241dc58f00d215cc4808a370aee15e447e88df089623d43198acd11f21d6c24f874f1075112e2258a3690772b84478476b87fa34da33cc3fd1be117062e086788e1f0d4c4b0469f8c9a1bfa27ec069146e18e447c849911ea15e446f84fd093e15dc47888fd0b362b344bc8ae089fb01a42b989008397032c3db400180021a7c0e5406980d220ea227c3fd090d0fce1f98544884b07ac3b54423941a0b5a20ec381135503b615e82ee80e706840ee406980d228dc038c635117901a60388875040a108c0398069084a107422780ed1aea0dcc6ad82b10e1e0b6a076ce4f0ff2113c24c88f513a223c4076888f019613f40528a53007230ac07889010cfe14cc4aa8aaf11f9294e22784a511bd274624f844e92130ac41ef40ed81da393c3fc444f972623e2076c44f1212294c227890900e221d41028499093e129447a88df007203b227ece4f0ff20c6418888bd111e39040388875172623e424c88f51c9e1fe418c88bd0622223c24f8e3f11be00e410280ed97fa14cc47e84fd02ca03b227ec20500e601a427e89d1056103b624f88f107da108c212841d031235d405289eb0e4a1c8432d86c112c603b420880bf05fe0f4c16d81a90bba2aea5fec49f11be126447a807300d224042bd8bfd1346196c15884fd02ca394227ec449089a14c41ef837506e613f2728c49f11e2108c0398425083a06246ba80a501da02fc17f830107a633941004e4f9726129c47c4e3f9726129447c4b938c6628da4e8c70f13a101c651b8071062e2e4a038ca3700e22e4e3fc8b89894e294a038ca3700e2223c31988f90932129424f88f511be23c46158cf5120214cc47e4071946e01c447a844b8932294a038c44b071601c2453c16507b101c606e848300e234b2362c0f10d8a2ba2225ca371c9e22f43178633120a23e4253844b056e0ad4172888f093236f2225c41d0846109472788bd146e18bc482844d089218cc47c8e0b1aea129c3fc80a30896223c24c849f1b7a23d425288f1114e119446f833d00722c4c58284c31711112e20e8423084a393c45e8a370c5e241422684490c6623e47058d75094e1fe405185f908961b444a38ae911fa14cc4808e3f094a12640f588f111be2e4c47a4e4f8c6a28da726c36d13ad2c3e0b88b0e9c7f125471f88f49c9706dc16b444b95ae112c47a4e4986d20b72723c03d0cc6) (ReplayFast.packedGroup 6 0x1d7a4e8c92d1c7e245247ec8f5080e15ea47ac61909861ee430b857713ae16b447e894318be30e447a8858929b394473748fd9202212448a886711eb06dc72748a78662112c06e849513563ab474f833d05ca36f474447f98662240430c87b90c02147c22587f9114e237c2bc88b911da23a44a185fd09f6222c3e18c9691bf186426188df093615ea46fc5e90bd63afc7488e97015611dc0df88de914f0cc430c87b90c2e15d42d688b911da250c21447f989421e2a300c51f089617a42f585730ade15c43fc88a711ea18047208317007227440558b1309a223f2300c9010ae615bc45388f51ce215c428f80dd095618043a98d850762284c314856b091e0bea300c60b0ae2147c06e88f50956120c2b9856f114e1fe42ab844b0bd23b3c36587090e4618045fe8071107918064808ba108061bf430082e305d6231467a88be91eb229c3fc856f0ae6112c24a88f5129a0c5c72c494d889615cc2b787f9114e125447a894d14a63aac72cc639108d23d648080dd11ea0c5c3a98d851a5e212247ac8f514a63aac41f88330bfe34bc4174a53918a34bc74c48f59202232c424892d1cf200e40df8a5310cd229e3fc85710ade15cc22582c71b3a2e4c31c8ea68ff315c42b785730a3e112c48087f91cb239c473b8e41062e0cc428f85e90072274405588f511fa2bc4462833f0e4a0b9432d83ab114e2aa24e8c90f1226166c4e84e779cb2147c3fc83310c2e163c73e83171ced39f62b985e917fa38fc41e4e778662186426186170b1e1ee42b9856f0a3e1fe472c844b0bd200e44e880ab19ea386472787251cfe196c2d88aab1d8e208a4e8c5eb117e23bc467890f037e151c3ab86cd0cb61ac44e882d3195e084c1078891014e0a7463c8cc89ce321244968cf51229396622585730ade147c3fc8495120a0cc44a68d69067e0d5c1aa82e5045a39c473b8e5907560f641ed862902f6107c28d422d866208b46e5ca131bc2335a6b4c7df11923184604ccd71425253628f8e7c920b0cc448080dd0c2e1ee430c89ab0b1e138c482894d16ea0c5c5124b75901230e41a985b1105528962f58039037e151c3ab86cd0d620b4c10980a30512204c6b48e58929b231474c88231b7a372a482c8291bd60d4c2d888668ff315c42b7857308960b1c2f58d9d1726239c0df878b11c202ac4a68ea305a51e2e48088ed089622e419880dd092a3a6c1d88c9907ae3214044818f135623ac19f835505ca2dd442a806d076d13f63bc8070889718fc22584fd0c763a0c40d44fd8c7e1e2c22585730ade15c43fc84fd093e18ec18a8c09108d1fe62b88a1e88971e2c31f83150bd2182c3fc8905194e112c2bb8ecf0d961c8c51284991d7e01c4748444b8c7e2414653860b0ff2101c3c583150bd2112c76786cb0e46289424c8ebf1d663a5a512c90d00e22482225c63f120a329c30587f90f160c54512849908963a5c01c8ec0944b0c542f485eb121a21040558b130072130c7608a24994f125424f8e94952b249c49884991da5241630587f9080e1e2c31f83150bd215cc2b784fd093e3b3c3658723120a01c46048842920b0c54604883c89fb0c544208e25124200e40df84fc8ff318fc3fc883b9d76241474e47f98f1618fc18a856f0ae22e4c472849f0d211e2e31f83c712020d2c3c589331036120c7468ed71ce11e2e31f833106960d1c1a4833305ca1e2c18a85e90c2e18642c784c3152a3b6c70c8e4f0e42258c6538ee10ae63b8c41d84f10bf61fe2771cae11241329e2b789d7194e3a2a770ce7f0f3a093401487849db72434278881c952b0cc430c83490c7e2a542bc88e509e2205a54ac90106960cc41a3863f0692186476f8a951d763b6c2bd4a958c7e0cc41a5834706921e2c2b785711dae2a5276fc92709e220a23c5c49f0f1626ac4924ecf8bd62ee416882cf1d9e243a76ec6190b62139c62f4edb91d6275c42a4ed989ce16c461c4a95906e238444588eb11ce06fc0558ae90c2e1b242c78a949daf0ccc17283bb05fa15ac3134ed59da624c2116c60b06620d2c1aa8c2510a20eec4d6822d05fa159c0d14ed38bf6247a768c63f12193b3e05181c51d9b2074765c85b1d930e0c3dc86170c3216c4763c4e708513b1663089e51cb13b0e2fe88949d8306dc14984fc9d7f244475ec5fb12153aee24d84a51d293a864878eab11c10bae1e385e90bd63a9c01c8ea101562ee467a86cb0d922c4c49588970d0a194c26180f10c320bac1bc8e7f041d3a864488913121e1bd40df86c909fa258c14b85471d42216a75cc92f0bfa226a75bc8910bfa244275ac63b108d3ace74e8cf51d213ac648e8a5712492896512885e94530e0c4eb444b8a8217a42f58e8b1d6217ec485891d0156112c5144eb18bd217ac488892f015616d4514ca2916253026348803918120a6c27e4c0981ba17a42f581bf1cfe24ac08b890f160a2c4c0b784c31812208a348c5e90bd6238447388eb01562ee40df86c91626258c26186909d5f24a42fe88969d1f13cc6084e899d123a3a756c8c10bf6231a755c0391d5317ac0df82cf09fa1b242ef8a949d4f17ac47381bf059e3a8e4b28ea29d4b27a442f4ea391d622e44738b910a8e2154750c58f13d13a7e40f85fb10493a7647485fb11c53a6e44585ff11c53a6644b85ff12313a5e42285fb107d3a564918e938bf6245a748c9190bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x2adc23a80b1041200dc40984c3098a133c30a86190b1e0e0c1b788510c820b9258cc5710ade060448284a31dae18fc4208921121a239418981bf07da29a62f58a68920b023c4824b0f8c7e2a8e31d8924952b023c4e8c63b1009241631f87fe8303060448249418bd22502482c905163217d42fc8898920b398c2fc8e0a83030604482849d13a1294e2b98579080927460478573120124162b989048c63231c29d89c8830306040478499094e0ede40385f70ff906060c089d1093a18c41db4637893a2412318c49d0c62249c31e89328c6317dc318891c8303274424e8181076f232c2fb88c0830306044e8849d120a15bc25484a30bd618dc424892d122a23b418983b68c6f17dc31b89168303274424e89050ade128c19881810bee232c1a48347144b18643dc86171052399443349d1811e201c3f886370ffd09361988349068e0ccc3f287e90fde093430c87b90c2e139c2d88d6c929b17ac489892b11d60ede0df83ed14d1060619885e90bd6242c41f88c112320c4c1a48347066606fc40f885d05ca37841db84a911c60fb42a587570eaa1b3439182d308ea02542618180920b3b542fa85f71235240640385f5100523f62dc8dac91bf16b430a48758afa26ca3c5ce551af22324199878a907737f41a4833310211fe643a89228f172d84459434b917e0d2c489473789ce13e45f3454d92ca1532348c4f3085114961dd83048a1f13cc25bc4e31bd50f6e27683da890b0a5c609444b89e60f6e2d9861485d7172450941fd83fa2faa116ce7111d9051e48585ff1121023e480844b011e051c54a822d0932230c49185fd1cde2252116c14712020374116831707b508b6480808f028e2a5474a844b1d5a3a242878331194e3afc05583b1107617a42f58bb90d961a1439180711d2215dc74b803918b603c20a3c08f0ae615bc2b88147045a126424a88411242239467a890c828f240404785730ade15c40a380dd058e0c5c3a98d851b3a2ff4420850f093e390473e83790b3e20aa116c901011e15cc2b78571028e112c06e82eb045a12ac72088f10bfe121425b85250a1e0cc47508cf514a518064958cf51225149672d8c608a1f0ec464c852d0c5112de46488bf1cae2312242c8e711d6395c470422d9202023c2b9856f0ae2051c743849f108224844728925007208b475442eb9202023c2b9856f0ae2051c22585e90c16294c24284b71d9e1b2c36487230ca6258c2878071107a22fc5c8803905d62c2c42d83b105120de41eb450f8896023c48085730ade15c40a384b7090a182c3488b92896f3a1c24f8d2f1185121606e844b0ade240404785730ae2051c52983310c2e1ee430c858f090a12ac01484e105ea2dd42e488f1144a1d7c60885ff19ae222a242c5710ade15cc225849f120a1e2a0a3c92711da127c738408f8896240406e8601028e0c5c1ed808f01ce20cc7378752811f03744808601028e0c5c1ed8495192e023c499884915aa27421edced501ce3a5a0a3c08f07b618042258485092a12dc2878e6f1d72051c75b450f9192051c45f44b7920224cc0a38914890b180404786391d19051e05584d11669023e1ed86010a3e03742f487f90a4a15dc2bc80e711be23f404784951d9e1b2c391814706f6121475b80711d5d12161d88a130c52123c28b8a070ba210842c18da6828f17a430c8b710986386475b408f8a3e03742f584ab1d22115c047837906d63a2a047c9010bd6185c30c89ab0b1e130c74f80a302e22c3c1688015005e1b2c36486850cae1d1c4b180ef024e149c2a28547011e051c24284b707c206d432187370a1d23f646f87f901ba1494073857707b6180422585e91d5a231424a88bf09fa3b3a46fc7f901ba1494073857907b6180422588b9129a2a8c74e45258ff2180429288df062e1d4c7378e9691bf14943fc83db0c02147c06e88df080e393c47e84ab06f639bc75b8e6d0156134c59a4e6f8762348a727c8df0a4a0f6c30084951d2e00e45878a451d3d2c3e2f58b0e91bf14943fc83db0c02253446f849b154723a447085fd01562cd444584d316e20dec40b48df8c02253429283db0a3e03742558ebf0aea02ac59a88df09a60dec74f494d8942125474e452587b6180422580dd0bd636144198ead092a126c45f88b9015614923fcc90107b6180422588cb126217ec48f8495093623b43fc82050aee2744496858f0b3e2a8c30b47f99202245405585eb10920c5c292c039166a149458643db8c02147c22589010ff2253472783db0a3e393c19889ad16e23ae419f835706aa0b9473683ab064a0f5c00182a713b126b631c88c887b72404225894d066226b45b88331089624044a689ad1d720cfc17283ab07b20f5c044862704f20ac42e8842107b52dc61d88a130c52335c2478b70935b0cc47378c25077626b417e862704fe068a727c3311d5a3a3419f835705ca3a7c1d586290c4e0f5c1ec827902f6343e2e884270a35253619887e3119624cc4988e6106ae17f4414889d114f343c33447f986621804225890101ba185c3dc86190b1e229c4a687f9062e325c4e880e70ea60ec45098b770b0630e24e8c9010bd221242bb89d0992f23d4073883709363a5a47ac8ed0af221223fcc901089618044a688a70662185c2c786190f72147c2f487f911ea23f44e8894309f6325c75b8e3f1d5d325e5098d8b0b06) (ReplayFast.packedGroup 6 0x13c44db4c6990962dd41b68a7f8b7216c430c84e117e50a360b48173199235341468c6b14fe31a2635ccc90cd631ac107405580aa2092634c16918d12f6e1f68bdb19a52fc634086ab17e12af655e8cd29d4700e41084c0190560df475182da8023012c0e3802f0022300275cc5d512552b964bb8ae50ac1364e0eb8d929d6f11942274eb383f212645f54e358b362b8266fc3fd1676337c2b1483190620d9c40441d983b238d2751cea31b8b075c6e24ea39d4620aa757cd6310813aae0b9866a9d530b6c17e825b833a1e12118c2bd05c904ce09984e700d233dc118825a9d4f0d9c6b54bb386fa2eca069c01701a53a8e0e887669ce739cc4134c6b8d4e1aa44b98c8918d53a5627c8e949d432cec5f180f08c9319245774cc581d620ba61acc3513ea289c4ec4225844a19da635ccc518d5001e003804e9c0f0e0416e838113ea381a74dc5b918213a664db881296f3181415b8b7905a53a562d9861c89bf1c1c341410f88ce11a408744b3886212cc26f4e15977238545424e0f928e383a34bc00b015606fc0198039035a1a5a04fc2bb013d0f961f283e1119e2a943f94d938166364a49cc93910cd3a3e67287689d0f18fc4934e6783d6380a6b1c9f50f09108e33586551ac6108a0cbc19703e5027e04f8e669d0b27d43be4e838a6a2fca73ec347131d39e62c78aba9cef28bc4e44e7187da2ebc2054bc1813e2f02734c3810706212a733c46916251a4627186909ccb07ac5694e63945e001272dc0af12c1395e30b86190b1e130c6078d249ca3155430b4e4f8b62213264ec851193a0b821fbc3f70a95390643083ed10a938d60ea87669bfb24e445a4a6f94de37f2705cb7506da16e42d8861909c610a26fec48d07fa23826eec6170b5a01a25d6cbad10bd36b62f789689b4f138c2798d809b3f138c747405590c601545a84d9d86d20b6a6c7c4491039360629a84288543073410c82a1055201d269ec46507da34f45664d79893a1dea680c0af1a01284619b83331019073e0e7877c81af035c5084d6d87da303c2a54d698946207256ec94712aa2b72697c4a31215343e19382fd034709ec0d14d058c0a0adc32f4a5194a21da266bc4f91bd5329e4128c9787fa205a646c3471c69056e1a6880c826f0d24405411b8236056c09b4c2589a602bc5a94b618fc622d473d8866952b005c00d8b3b0f99108e21182ce94ff06bc323451d8a3a124251cc3ed0e9e3412514ca3911020d3c425494d991a30944404905920a249c4a0c63f119524163198635118524061a482d6917b023c6c088828c6f0ec453f8a708413082431445f7838a217a2f5c7b9085114960f085248b4b04e40ff89fa876f20a451488668413146403a41818b4a01341204147831605f407d807503fe0bea09cc18b02fa01d2047c1810412129c0c081390412127404781471d120ec417f8a1305fa18a406b80d50506343a104c08f02722d846538e6f028f18dc48041398bee12741db85f7094614cc16385e9117a15cc2b884a7041204e474c8e9b028e2a541f68d310eaa1c8c23a84d11d0904e625383b1024a284c314856b1b8e0bec00f80f701f6035460483dd00ea146c3cb8083097612fc09c8388841317dc25385710ae622f41db84a30a660f1c2f485eb12262364481892b1ad2249447588470662115c1f681bf179e25343ab87550d9a1afc384872305aa104423a8ab7016200dc10484c5099e209c1b0837705ca21942cf8640917b17dc1db84a30a6617a430585730ae234bc74c8e9b152a051c1f681bf179e1d54391847908ea02bc2618ec48bef14cc04788010bee12543fd85730ae22dbc3fa8bcf07da1d5c3aa86cd0e4622f440284950ff617a424c8d8f0ffd22f604785e90bd6367c48245f7811e0edc6978c96876f023c1db849d100e126431987fe876f023c1db85f7094e377466b45f7811e0edc251856f0ae615c425385f70c660b1c49688ed122a21241f681bf0a961d543918d77128222f441445f7924e17dc48b4cd7926617dc48e4a5d8a2e18920c0c181011e2974744849d194f1fb42fe880294bb15cc52e4c978fda17fc3fe4a698b5a216252ec18114d2127452e4b7586da185a59cc8091db220aa58ccb1910bd29a652e8d831cce3a2454a84a909463a6c29c81470a663a640df83ed0c7629a463083311cd21ee459acec70c312a5641785ff107d29766c1808f0fe21fb42fe85ff10061ff424c849509361ffc3fd87f514ba023c2f4856f16de20045e783ed0eaa29a43918331120b228423a463d88ae300a126c59f15e906060c08905166a127459a84950aee023c2f587f101ce20043fd85790fea12641f687ff0c7a20141268a9514d20b440e28d7b0fd23b243f24b35811e15cc5b084a70ae62dd258cc5b108512a562f486cb0d921c8c4b1847514561512538cde1167e2ce2482c905093229c24edc9db079d29c6482808f14e2129c5b04a71920a023c53884a70fe129c648284a7152a129c0478d850a6620045b7808f0bd6093416786c912c612943fa8bcf0a8e29c43fd4905811e2c645ba8b35120a2dd6756863f1d292dc61c585bd09fe18aa5b0c7fd0bf6200a59ac49d0fe1241624e8904963306042b78571163220cc46188c51172115c4d681bf116e22ec04787f10c3e17a42f58e51094622fc1f68bcf14d21d5c3aa86cd0d7e1c2439182d50822)) (q (ReplayFast.packedGroup 6 0x22b41c68894802f0f245878a15002e3cbc5878a15002e21d4434838b0c5213fc2328b7d1b7e20340b780a51bf63ba4671867f0bf625543a7887f16a62d8c2b984c317e620b430a83db0b7221f45c8884a9bf72c3c50a8017071621d44348dbf101a029405f8dfb105a2df443787af10e63aec5b18bf307b621f40d78ee09d772c3c50a8017071621d44348dbf101a029405f8dfb1c7b38f41824dfb8ae615e42bb887f05f621c46fd887c9b7f2df431384f100521854734858f17ea160c43e8ab9105a07047704ab98ae637642e84875961e285400b838b071a21ac43a887b019617fc31484ff15720294406836f136e139c7644875819618a427f87870e62196c7748eba8e6f189c30c8b770d1f1ee430b858b8b0610a213fc58b04fe174200bc01701ba0e2c2418ccc802f005c232838b0c52189c43a82e5071e0e441c688890f661cdc407816f1dd219fc4aa8bdd112a2df434748759b7e0da419384bf0f723ca200bc0cb0a86032c1c586270e6e203c0b780bf1e26052400b8b7d1e320da4172838f0d1e19fc79b468f9e320dfc4268737101e0294446868f12aa3cc426184ed0256049c5f38049009a042443a4f318e6e203c05286150b062f9c1ed8897155e3cc279bc5890e6e203c5f383db112e3cdc2b984a5105e32d44454f37901e029444c85d51e6312944454f198f723cc239bc3811496185c2c187369c7b308471e4e7b8c121a526dccdb9108d285631d8881161e120c50a80dd0c760e2c31f82ff1e32249250ac63b113618ec1c688b301961f7c1c5862909fe1e1c398865b1dd2209c1b38e7b14292c3e587838d0716037479b8ccd11253cde79b8b0e9e73119c23b4f3787160e346918f329e6b06ec1054f3394ae150a798c6170b062f9a587c38b161e21e452b8f2f8c7e21ea4cfc517133d3b263dc861716da2fca587c2e50c760e2c587891d06d20c9c31387b90c32162c5ad8428961f0e2c7978b0f0c760e2c52b891d06d21ee430b8619064e161c7644f2f86d23caa796c4d3024d3cae19386290c4e1ee428b8f298b1610a26fdc1e11bf52af606e80e715790576197815d097e146a793c14514f5323618a81b7191a1b1c5424b7b8c062dea67cc4451e2d2f8e04783e319f20f9254ac483152a2f8c60641d3829a3c820a2c14503a53c965578cdb1d6d3c8e76b86cb0d0a1b0c4bb80ab011e03bc174855e9e4305140a48ce29e3f02ac76b8f1d8196389a78dc87911e323c441f471d8e3a2d4a6fcccb9037637e43ab4f198c52145406c4f178886341c4794f158d82103a5b9c329137b18a425f89bc87730ee43c24a158c4e0c9c0d38b2c90632dcc4188327142a0bf2418c31b06ce20c407388289e270bfc4444ea99d522252788c86701ce20aa739c85f14ae2172161c2c3043e29aa6a8cc830a9635442a24a2986a23c424a6ca291ce625325bdc2b716f53c461a48880990713246414901815e2402787c2ef05e207bc0f68aea9e1b06745f54f0b8d2218625a8c1a116a134b65f5806f050234b2784c2b90c85108e14f84229bef00e46fb4f07806a2d9a27ec46509fa19b2782c369137639226cec3811d09073e0e78d9c9bef0cd46fb4da79b4e1852781c5ad18bd3c060df8c0b1dff06fc0c94efd903e203c61588249bef0a4c6fb8b8a959f028c5674efb89c62fca567cacf05ad2f6e31f8bda9df3378456c80049def239448b88951856248a662c0cb1989354e01c829b042133164b987271aa50c3e1e3830f19893bd66728784953f2a7c3c24ef38e4e113a6a9cd5315ad3b0643181fd13b110be1f585a7085e300a257c4af08d6121a755c1e115a5382637a8b8116b937fe6ff8a8e9c0b129c4824019803600642b04c698b4e15125edcc6910f52af618c8315105916362c681a70a7d17a61878e091dd1150e31f889488f3352c75541c183762af20d7c0a507da32d45ed867f035e07044aa874f0a8611e2050c36f06da202a00ac4650bd100460508010800f00540034d01811e3402510c5fb144116062ca8580927b17f449e45e98bd2381237dc08f0df51a5e00a86969c0317fc700401187e200425f2c0c917c939f67268ec099bf17ec66f4c35988e30d2003c079000d29be2fd8a6e9c630c4c71845818c0e16024dac08f13692e160478b8482670e0c0994e67862639f2186c30d1ccd39962ff8e648543000c1504b3988762ce20e5c5ff039510962fa84249bf717ec6fd4bcb811e2f2a4bfc33f12fd1ede04787b691fb0e0c47e4cc59942331275bc5fb1d6d2b4e2fd8ad296530dcc5944793811e1e4a3c6c08f0f193bc605989e2929b0f1c4a64eef86ea27d2776c04104310fce2ce83f29dd7040c1944ee982de029407746498bda192202ac055116132ce56b8cb31a9d254e2da89529dcf25843bc8aae9dcb31ac40f4cf182de02946788aae9dc312944384b238b0a14fa572c3fd0e4e2c8c5724ed987da300a755c1691d553b5e15a8bb88d471a8c0f84ed59ca619b454282e51cfe0db45ba8e4f0b6218642708c389da716cc42c4ec1866231ac7604cf799ee2152767c331171e3b1672786191d8a185a727c4ed1a1529fe1988c6b0c32185c3dc880f09c22f9c1a68e4e82b70cc4635815b14fd3b2627084289ca70cc41a483471ca53b162d884e11ae93b0630b86190f7216b42708d75069a216253fc84b14fe2dd275dc80d18d7) (ReplayFast.packedGroup 6 0x2d3c71e496f987e1ce428648bd81561b0c365872712ee1a143918eb701ea30f401a850d04ca1cfa34bc6eb128e1ba43938ed710e221fc6a788788d1321fc0e588988cf73b5c28cc2b50d862c144b983f9806a00bc78741d38c76209c0e98bb310ca0fe44b582930a3e126440d84a511d600e45fc870b0ec614642b7892b0383167c0e04519925e3a341fe84799bc6346a1fcc63b12d618ec0e980dd093236e21e6c59f1bc9074e31d882703a625aa1e5c96f079d074e44d88d912061f7400781d3108e0a6c14688b3057a126448e8c61019625d456b86d50dae194c34282e10793129447542e18536003c01c8d4d18ce03c40f38478851b003c44d81d306ce126448e8c61094a226c0658465108e0a6c46c89030fba003c4758c2b007224bc299892b07da32dc04a809b01520b8414681a9132d074e75384990af215cc459891d11d6074c49743939bc20eec1b38327127e0b6a06fc16508ca17ec1fe8eb70916103c27f80df08a22d4c2618530871f34b4100426987760bf200bc60308ca005a0e9c2bd1965049e041811a802f0af4700400f87920e4c31a80170716003c18c830f109215cc2bc82fd126223b40f089f7022315dc496400f801e02940b7811d0726119424186350c76005c4998907078e0fe42c783cd110622f40e9812702220c6c1c7866d056e0e1436586c9160a16d43918963125a13f4476857910921a5c2a34111824e18d400b8393001e05bc1e688831e3e22740528465090622f40e983f90b1e18ec49988b506da219c1e581110cf62122088c39302de3c7c31a801711b6241c3f08c8d0a3209a4265809f022119ee31a8393002e0e2c2bb857905fe24b447680bf19e1049e00b8635079a220c00780a50726119431d8933071618642618e1916261c9415b8693116a3bac09343cd801e18d41c9863b002e24cc1c5867b079a0da426988b5124e0e3444e82ff05fa02fc25281e11dd223b43418cf10ca624b42bb8d53109119ee007811d08de037453043f9801e02940b78635072618ec00b89330716185c30a84c3079a220c78f8add113a19fc62d8ee8879b003c05286350726005c31d893307160da445a838d113a0bfc05f871d1dd1003e31a863b002e24cc1e38829001e0c645688849047f0e046ef400f802e18d441486890b1e0e4c23284830c7624cc46d89070fc20e2c4d78883117a02ac0e9867b06de0e0c45a8867071e19b415b86cb0d921a1439186bd154a10c41e683cb160a003c0778007018a08fc1fc821f1e0d19ee30c87b90986139c5898deb056e19ec45a49af8702292c3dc84e70b0a37aa344c39308ca18d431d80170d1224ca3c5ca2d17d51a2630b861507020dbc2618883116a02ac2e5c2b71625049e0b780a5024d15b624c89268a3302ac31a801711b6241c3f081b7182632345428d2b04d21b2c01986851e4d10261988335066e28921c9c635002e0c1648f84991d0d005e31f83cd002d034e31489af1475005e06e846f002e034c1c583050c5213fc2328be3062a02ac0478f21152a120c67180bf018a0e4c51d82e506660e3c33682b70d861b2c3648b13001e2c1439387230d7a258c26184871e2e27ac21886190c2a10242c783f90a322674420885f0d2e16d46e145198c4e160c5be85190f1610a228cc4a510a90fe619982c7078e08ec1c2811d000e146411f8241043e07141fc451980fa0a4c01f439381a6005c18a80ab08ca023c1c583050c5213fc67180cb112a2df4729839317ce0f6c3c58897109a071454283a38d92258c6b2439396da189a088c0ab074629ec37286e30092385434486cb0cae0442069c3cd002e15b41728391071e0e4c1c583050c7e0b9433686c912c61b2c342833305c6189c3148315078e034c48b8b7d0a2a1f3c47980ab01de172c214851910ba1e2e27685b90c291466163823b0f1610a42c186170c2a13c41c240d38c4e295c31485170d1e1f4c47b851905ca19b436486bd0d96195c342833305c602ac18a80ef01ea172c2148a5f1ce60e0c2dc88210c2a130c04f812b00f2034a52fc8f705ca0ccc16383c70476267c14c8a5f0709172e2c185cb0c2a01d42618077013e034a52fc11d085613e40038a5e8adb18fc1c5830508de005c1c9856d0e6e0db4739838b060a1cdc1988017062a267c54286cb0d0a0dbc4108ee9017e28ea4cfc1c5036e24842c4c577108115b631385890c4e295c5be82c7157210a41ed84a51e350e4e1c5830507260cc439b439387160e4c172838d1126295c31f887487270c141c5856d07263ccc449456d82de05dc59b8be9122e267c1b7856c966f295c7724393802e0c5476b830507162e441c983958c7e245a1c9c017062a0c141c9839507163cac1b6863f07163b5c3658685015603bc06182b5160a1b244b186270b7a39cc691857111ca362401a8b8703622edc59b4d239e46248a5c8c6c912c6189c3148a5716fa15b41b6885d0f1610a45b6c5830a5218523c5c3db123207145db84a511c515b63dc861716da10a2182c63b002e0e2c1e3878b071618ec00b80ab062a023c691889b172211941e686290c4e13fc67180bf1bf60c142b68e3c9bf715cc2bc8577125e3ae44754b918c760e2c5c84d23802e0c541c5863b13522e4631f8eb093533b5c361872712e60ad44d4401781ba005c187838b1a463332587c0e7108d28562e8862690eb))) (q (q (ReplayFast.packedGroup 6 0x20dc473829b079e2a6437681e10ad61aac31282f51e6a144467b861484a3037c08784a505f215cc2b78499079637842e680dd199a2cfc052816f001e04544218cf1155e02fc39283010de2196c2b583cf01ea189417a82890532009429586150c320944415411582de003c08a42f9821e3784252849901be047423780dd05f218ec0168ccd01a60f0c59f82e500ee108c28cc0d9035d108e23280a502de003c2bb8a27084623a446e88551d3a0a641e78a990dd21bac37681e112ee2554340855f086212e477485bf0b8e03246394423814a05bc00783c7084617545578db112bd108e052816f001e0f1c6d78e9112520f3c54c83fd153a1ba217cc10f094a126406f80a502de0474007846f01ba238c31d802d199a108c0d7883f05f20a6c54c4423878e15dc513891910ba36d4130c59f079e25ec5704201835e368c66641af85fe0c041e08201033a2862087c0df021e12940d7849904c202940b7800f0a3222243d9888d10d2222c299889719e22abc06487250de21b341e7829108451466299866e84c3155c052816f001e224c43c88e31cb60ad43db86c30d96194458280c712e61c2437680350f1a0f3c13085e30a6619cc20583ed123106be08784a50c92037c24c8e89014a003c0b78519152a1a2428f8635035e2224434888b0baa225c4a9884d05320f3c37486eb0dda1c9c4a389550d023adc70a8c3d12dd06be0b7800f0d2e072c33783cf12a60a64425410f8c92037c0878573094a14cc24c83cb038222243d9888d111620bc0d788968383029406585ff1dd217a433f81c105c90f2e3e688f311a2238c41f81af1231043e252864909323a2406f816f001e043c1e5868d111620bc08ac29b02291a3623280a502de032c2f48ce305ca13fc1b486250c521bdc30b43cb9126238c48d883f03d60a6c01c83ca821f192424c8e8901be02942bb810f0d1a226444585d5112d1a362f4868d05c9043e74480df014a05bc007889311e62344471891b12320fb434682e5057a1ccc261847d0e36043c3924733878e185430c858f06fe15146da895d0ead1a361b48e371646185a337c00f0196072c4388cf110f9146674480a5112623cc468887911c6246c28c8e5a8bd3003c15e80cb0bd1192606f85cd8c7600b2202c075167e173431343858922104c20241c192aa0da44cd410f92e6196c0874115879e2a5c65a410f87f203d206fc0df0632037431d8b0f01ce2af452f880881bf0e147358385022a070406f860b09660b9431f810f0983217c1c188fd0c2e18642738b18821f003c33686510dda18fc3e888f711a61b2c39186c30db602ac14c810e89670dbc1f2c3bb0e6d0f2649088e519ea21021c2c115038202ac06f80dd07ca0e142618499103e034c23285cb10210e1605582c7078e037430c86150932207c0698811070a19b42da86cb10461c8c55783c881a70eec06943e58a3e0704055808f01be182c23780dd005231ac1c182e50cda0adc36186cb0e4e1c8c24c84b308ca0f9432444b3838219b432886ed0d961c8c36186db0a3e02ac06f860b001e0f1c3e688f311a221746da810f879e05a40b982b709820c7c190821d0cde1a3439a810f09662c4a324ccf90cbe130630386090c9105560018732822b070406f800f022a203c0e5881f0c7e12644104115801e055408a863f092e225208ac11509ce13e426181550156003c24d809f15ba1b4433f863f181a234c47b88950852239415a8ed70f1a15f458986cb08ce1c8c23e83ed07d20fbc490894f0a6607b4491411582aa003c1e389b708722ee436489630c7e225408a84978396245a08ac6150b1e18641c189b709360f142d985ad0852297428b84c10c52045424b43c590be2394442892082ab003c1e3802909e231ac1c186150872163c0e98bb90d961b243918963094a29841ed8a570a222df43128951050a118c1e281550a6129860558a61039627ac714889694c3217447188851231295e1ed8478910b071455d41d394ae144c0e981550c4a125e14283c488730ad415b888483a7295c2898497087107060e98f2f03a6203406f8a61005239a427886150b1e126443c8dbf078212944388a6d105a070443e8bf50b5a14443128a7b8a661742536c5730aee21fc6f3887c94c3074c06f880d18d613c430a80291cd20a644358869057a003c1e38499094a21e4560897509fe059431484398a62254421c846283a7074c73580df14bf0e045258a2d8c2e1ee42738a258b0a10a250ac5ff198927de3dc85258c2e11e62d68428879b27d43b941d381be293411980010532126440f84a5102e074c404803903822fe4411870b0ec615bc4128e9f194e11e20e9c4a5102e207c2bb85731046209474f8ca7079900065268233001e000440481d3104607041e4c4a5102d08ce6238ec51015074e40484a50a66205c24c8efc8003203c3d18815040a15dc2b984990af2208c7368825103e205c1fe8a031aaa175466281ed013602a43a680010b3e2b8206fc1d30c76209c4b5888113ee0f240558a6d108e11bc3008533001e02ac5368847053600e429283cf02e605a468a81b710ca06f40d688d912061f744978499123a08cc36186cb0e4e1c2439180de846719b469a82e504be0eec1198a148a4b02ac37586ed128e1a04355866d01e2084417280bf0a4927de440800f1136072c5d249af8c52) (ReplayFast.packedGroup 6 0x40bb824d90b6127c0e9c63f10bd05de00082330492074c0bb863f1122127c44a41d386620d1c4d5887682ef08cc0e98a4f05ca09340bb838d0c7e12545c48e210da2251c122849f124105de0008249093e21ec0bb849510f20a644ba424d8c7e15dc24f884083a7000411982490c7e000443b811d078e3b6c4868615136e12940e982e512160e346d98e2112ea1b440b28947048a243c1ed8a570a222df4298895108c5092652584f71b3a20f2122c1c5050d08ce31f8aa3000218ec24f8912812316a430182bd0bfa0bc436886dd0e9e1e4434a831f0642151430880910962088410f8b3c838318ec48941a789fe16f4511415b9e3a258206fc1c91ac10006000863502b6220c06f834910520d1c43383331bf9056e00080df0c6a056c45a8339081224ca0adc0010c6a3a1c31a800101be056c414835112660d344338331049a2dd20adc6350002056c5268e8682b7000431a80df12660d3c49c400181be0cc431a80dd00020c641878abd02b60cdc1a882e507ca2c3a0adc15b05ca0ce419a8c35161d056e1dd8830826f139c5f9400f801e04dc425400f869a0d1c406400181be003c146815b00020d247298e6a82b70a3400780df05ca284419a8337046639aa000c00f01be056c146800f01be0cc430c87b90c1611bc39b83bb0002069c252863f084620820d3c571093213ec014c4bb1b31000606f8331001e1cdc146802908de0f1c06e81a7095603741e3846f01be0cc40078029051a1cdc0d383bb1cfa000453f81c10795069e1de86170c321ee42418499032213ec21384bb097a0cb40aa81a714b208dc124824508c2385a148c51b0d1e1892146c00f01be0cc4516861884a3185c3dc8a248053003c06f80290692394c73580df1ca60d1c19886170c321ee4273863f163100a600780df08de03740148251051a0b9419b8ecf13390a362bc80df08de0374146823b0e962f6a146c3310c2e18643dc85770b7612ac2c182f484a3037c19886170f7211bc12882e5171e284419b85b10ae63b3c6ba85171b31094606f83310c2e09440adc15b1e5d09464fa85730aee2c8a014c00f01be0cc4014825100523cba128c63f1ac5080606589b4801f003c31d8200801f037c198846f01ba003c3c482dd05ca0e4c05d400f8c761f7446c890301be0cc4007889b04a20b9415e8d6b108e2b6c48e8c6101962b5c36a86d70ca61a1414688eb094a25aa146c03905c203ca128c96b051a00b4413423f87da32da100c0df1452253208ac0a509a60a6a06fc635078e037c08a831915a221242bc88ed040208fc4148573014a24c42bb892d0baa0c12116c56d123d080631a80df040224ca08ac0df0c6a3a1c06f8635022a220c12882011266129411642518c6a037c0078499123e045444181cb113a02ac06e8eb30af224c447685d50221045606f863504a221241008933149a20a408a84a511d9094606f86350932247c1008933149a15dc2bc8573105224b44768cd9126108b631a80df109211bc476822d1a2a04540db83b6849b186472785b109c237aa100c0df078e26fa087cc67042207a45b340df8c6a11bc06e80df014a043c18c8abd04a2080431d8b0f1916039c41f84a5106e2ff4557872112c60a441268f1085230dfc4e782618c2e06a473c4201821e037c12880dd08de047418780e704022af2128c10f01ba039c18c84990055043e06f816f08de0374087825104c20a444ce80d305ca18fc007887b1c4a19ba148c10f04c211bc06e8c8b04a2098408780df023a11bc06e8ccd133a0f0c28c4261821e037c13085730c7e15c416642618c7e098408780df10f60a44087825101be05bc007849b11ca15dc17c89208523126c16642518c7e094408780df0ae215cc1664251821e003c12884970c7e0a4444a449781be043c128863b0c7e108e44a891703822492128c10f0b9e098408780df014a05bc007849b0c7e21ec12888e484c3126c130810f01be18fc166c8e5022a2102130c10f01be05bc007846f093615dc31d802d1b32145c31f88e512420b3414c8260859b217c1bf86170f722c6214fc68912350a6e38e8df28523125c43d4251811e234c47b867b1129043e06f80a502de003c06e810f04a20a442b984a50846120c06982e50a66173441b88e710e20a6c0df82b705990a46128810f01be05bc00780dd0846120c14f84fd0c92034c17285cd05220a6c1e786eb128e19b4770429188ca120c052816f001e1e9c41c8835105a3a5c76a82910b9513f614f842308ca120c128810f01be02940b7811d001e0f1c06e84a509fa034c17285e9022a21c414d866f93b619b22f4c82d0b96130c51944fd9d6a045450f429f884611942418251021e147c06f80a502de003c06e85770af2034c17284fd119a1f0446e88711d3a172c3368291856e132c26c86c30d96194432f86850dda181c77483cf0de6032414f82910cd513f6052816f001e18d42f4808f0cda13f454a86c30d96194449488fb0e4e1a143768eb7079e30fc45e45e990fe175443e45cd814a173465a867f128e25543368aaf10f9173641684fd108514ae0528d7e8847108c25280df0932238c08a883e8847094408780df02de003c2bb85790932246443c88e305f30fb437789a50dd602fc1e78a3b0bbe0b9457089650cd9094608780df014a05bc00784a505f215cc2b785cd04a2)) (q (ReplayFast.packedGroup 6 0x22f440186ef10fe2f0c3a28911089a1704422828b118e291441280a302e218cc30a88030dde21fc498815b1132284c6ec8bee8b831b1c3a28911094223a430e880300722f0c45e86ef10fe291441285c11c5e06dc49f47459786187445e88030dde21fc00088c7111222c415b87451b1a25323a2c6ef10fe187440180ab117a2f0c00088c7111222c462c86cb0e46306c36489630e121a1448d849b11d2115c3a28845155625323a2c6ef10fe23fc46b87d90aee24a41f6854b0a8a10440058c6e8c3b187425189108c3b1bbc43f8639125e1b1c39b89e5104a30943908963111222c415b8bc31b1a12a4474874511320c24422857712520fb430e85448e8b23a43a2894d93ca20923a2c4570dde21fc2698c250e3e1d143198931076218543148a1309fe2fbc13c8d5f0a4d18762c7859f0c3a0de4431493f90c624e61bc89cc91a30f7c1ec82ab074d1a7e0d6869f174122f640186ef10fe18cc18b893101ce2112444c3630c3120ee1d2832690630adc19f82ce841329041044323856e0c8a3e6c039159d1ede29a89288e270a5c38947b380ce01bc0c747938e9e2e623c5c4ed09c21492159c10705651e2631789308e97136c10a4737893a246a17ac2f5176d1cd660c8d1e8e6712a42bd472b927e29f238ec3ad130d1bc61ef83d9075e2d02377c6ef16a20b6a377c6ef12461bc437bc49f12211bc63778923094e200c3788001104a0dcc46346f18dde248c19884a70932200c48d8001014a1194463835d06ea0dc4458892f10c6180c26d8b328ddf1b1c1ba86e98c7224ba363c63f118d1a960fa8eed14e11a6e497805586aa0d5c19f8054851718d40148930835706ac145469781ce00a21f2c59b0a890c162cf82051b0a1fc40db8b990eae1b34549889f060a0ad431989ad1196221c1f283530966204a182c2051b0a167c5cc8757036e1fc4366823b0d2e0b4c2e783050c311a5e72a89688b8305c4567426b8c0a08842e04197897e2b1a01fc0cb01560ad4047871b0e4a25cc39386cd0cb638841798b3b05a603c4077814504d6349c005807b007e01841fe86a5032d1a3e0478d048d1b06dc14b82d50d8e090233dc67b19711a261ef83d703160e9a343c605064229ac082810717391a0606a83af05fd19ee2d486868ce71b543838ad28cdf11b42358ccb167a31a2336cad312f2151a324c9651a6117a621c82ce88c3118442844338b560904219854887470e8c1db420780723c020cbc207032d173e19882cf05ae0adc051889f06de204a2e6c5c703d2158a2b6c29d0421150e0db820a881307ac204451988ca166c0478d43157513f601a817501e5137e0518df289631414082848d0e56053a24bcae50e99118e0738d8488c316c474d442381522e52204c69b0db20bca1f2c2cf05ae0adc05183051d32227a1f1c9dd155d0f8626f8ad28797032c3938a151a6e2dc424643c399da353a1dfc3bf118103ae0758ca110650d9e1b38812877f14cc61588c6869f0d3c25188be869f27fc25488c5094e0d3c1c9c3bf11910d3e48288b911860fb424e88c108ca39dc1e1847507260d3c38d43c38986134c5de434f88de0d3a1dfc4a709b90ef60db82b5061207ac5aa8a80876f0adc0e2833b059d0e56428839f180d0e3e1c78bea872721442b9856f118a08cc1a8c3ed181e2eda1a7c727117e231c75b84ff1b310ce60528df2866f18d448a8001100d0c1605580a3117e13dc40942f9883e109c2dd42f594122aba150c2971e690a460fa82a08467231442881bb1065075e6f08005016e068416f402b82961e4a014c001005608cc00783c700523a040eb82910ae6127c250849505f20b9441d83950c7e2fa404788211246239405182f485f30db41f24291801e08cc0eb80291d020f1c705883b093e18fc148889483af00a40eb863f093e21ea0ebc1d706fe26ec16c402980020be418282e500523b44000887701ba20746bd808f066e05bc24c84a5121623840ad88910ae6244417acb0105ea0ff43618651071625dc376855d0bb60f3a014c37f0ae61ee430b86190b62317c2708028860b00041b68b750f7218642d88c5f09c23b4217cc38311fa3b7430b40518866014217ac2b716022c0c170c6c3017e25dc75582fa859b18ec4134291893e0b1c0008821069e09320e7ce2712c105de2da8da6801f003c0bb81cf0f5203743c541cf82ee003c06e8ef882ef12540008177001e20f42b981cf1d7e242c488881d02de216c1a680dd0af20a6447083fd199a0e2c1e786e90e4e25dc569855d03c216f41808625017e13fc24641cf80020be2007c1770002003c41e882f101220ac0b7834d0c76211c0e7883f05320b840e982cd1059074e1b48ca30c321cdc27183bf0521073e00084951079003e0bb823305ea05bc0e781d3001e0c1424f8542860b0c1419c863f069f05bc24f82cd10f50ce631f8b8883a7127c782854303a6000414c82e10c7e09320e7c30502de00041e3885b112236cc485834d05c2073c1668876860b000424a82f98c7e283217ac177000218fc14642e185ca2e3c4ba42cd856a028c14dc0cb16050a3640e849f104109364868495122d092631381a70c5105de000817704660924126802b907a127c015424d89660b940008577049a000414d849f0c7e2484146887a8537243c43b828d838a387c6b2428787c60f846f888cc82ef) (q (ReplayFast.packedGroup 6 0x3cc078816502e202543ba817506ee2a9a373c28b019617fc01c8311040a01b403187ad056206ec14b899704260594353894907b908e614582390f9e1b966158b6484730a2c188869b084201b40018499092a1e143be85330016174436289c5057a08e4363cc57151d08e614581eb0622108403680030daa1b5c32986851d462b0c14482970eea27641bb82388d8b0eac313469f86221b1234dc41f0d3e1f6c2b887c3000615bc3eb86d90f0200e41458311040a1a6c24c849f0f9e1df406583ed19ea119465b87b1012a0b7c6f682dc8d37000c34d87e28d3f1f8c001869f0d8e1e8234fc7e3051601ac011801f06221a7c3eb85750f8630ac3e784990a391b663f180030d8f129c34d469f851607ac6cd875b0e9e1d8c35886d900da01ac0318003054225644ec8b311c8a0d7c3ef8da11a6206a416d87b08d3718cc3c2466187160f5a30ec94b0f6111e627184788b870cf472d44f5875626f44f944e583060074001801f1de204020bac4e509ea1d7a077c00108ee2bc43de84c313861f7a004c7bf0f8a004c37383a102ea1b9407780f30012191a2c5c7db0a661f5a2bdc095015e04040c1877488f313cc3af444d963a315467743238c7e272214fc63b0fbd0a2e6f087b4823f31b439e40c18622005a02ac1c505e900ee1b1868907b20ab41d3400b8016248c253803b10061bbc43f80c1125e0154422828b118e0a7c2268825023e244426d83230e4a1c7c3668795177217bc30885770b3624a2226c055108a200c01d828b118e002c49187db064a22c437b80c1125e0154422880300760a2c463829f0af223a4377887f18b21b244b185771c6a24a2191c6ef10fe02ac005892316a632aa14fc6ef10fe1f6c1ab833f104a0c944584055818224bc377887f00aa002c49184a50016248c37b880311d200e42268323053e0814060892f08f2136c41287890016248c0c486ef10fe00ec40187db193234445c1836110c60a2445881b719fa2a4a23cc00b1246126448d8465018224bc01d86ef10fe023c56e85cb0c5e1ca44588931074a26ba226c8030016248c377887f113212644cc891a87b7259c5424323918e030431d892e853f200c377887f0156244408fc00b093e248a060c8030016248c06088c700021bda060c00b12461bdc060800b094a248a060c6ef10fe002c491803b100623fc3ec80c11262047c44c8499123605ae232803f1352170c70c411f818224c4474800b124605ac1d889950af62df429483db08f21852060c80311d21bbc43f80ab0016248c01d88ff11ae1f6c3ec829f108a33d401c89290b16113444c84991b7a246c4588465056e18142e58c59160a130c36186cb02ca279436d8723185a20944f5843110c6132c0b6811f07de0304191444d8016248c4748803053e211401c844d1955162e005892306621e2c5e1444d90061bbc43f80ab007623fc3ec803f1332170c5a9429f90061bbc43f80ab0016248c01d88ff0fb21264656816b113200fc5a984c311122f0c458839b053d05ae0058cad1246126440186ef10fe02ac01d87db1b1615dc6de8825125222c455782b7067a23e201dc8030016248c377887f0fb637341858317113221142bc849f0aee039c4748911125224c405583ed0c5e24bc6568aaf0e42258c2c58c2d0e3a2c5a005c00b117a12a437488e909462444377887f001605ac44c8309108a0c1c463844d0e6e18cc49889430aee00ec494872107da258c2c583790e8a17aa2c5c8630b3e15120b5c44d0a3e1f6c251849d0c7224bc31989310d8e284c60483b112860dec3148dc90a3601bc2e8403b88ca002c22684c30dde21fc23a8c2507da209449484e709f215dc21488450b5a0c4c30b837b118d002e363800b02d6200c22686e91c8a1cdc21d84830b15002e37486ef10fe22c415b800b0c3a05ac401844d0c7e231c39b84a3122212a46c6857b104a0dec6ee400b8d362444377887f0aee24a431c892f040a18740b58803089a130c46b87db0fb21cdc254846511d2027c22b83ed08ea329439089630a963594319800b036a218c49886430cc200ec03b863f118e290458b469b82d6128c401461d8dde21fc34d816b1006113419886ef10fe185c3dc861d127e231c214834909ce209230ec73709060cc430b87b90b17162c31989308b17113428f89430b1637ba0b5c44d0dde21fc31f86390c66231c4978931128605ac19886170f7210a43a2858310c6189c19d83ab116105ae3198639125e113430e89310c7e231c26186ef10fe235c3ec87b712222b7433f86a90e06253442289510d961c8c5a9891b02d6126c474416b979200e4554869f152205ac72e8bc692a3244406e86ef10fe3b5c62c8899116239bc069494d889a130c377887f0c7224bc30e87b712222b74381809f01ba147c46b87d90aee15e4255892911d2120c1f68457155a375c017840b0e4a100c36686f91e122ee23dbc63f118e18cc2268931128618e4497861d0dde21fc27984290e8a218c4a682d7038a1eda4a6c6330c7224bc31f88c7089a24c427b882502e2187426186ef10fe1b2c3a384a111d2115c29384ff092a18a448d83b102b6226249fc6ef10fe231c73a83470b62218a34fc1bd0e121c8c5e0869e8c3b1bbc43f80a3015618723a2c3791be9187648884f71049113622686e88b831c444a78e0d18ce1ab4418444d8c3a) (ReplayFast.packedGroup 6 0xc2415a80ff0202060c3ba8d8d06ae0cf41a9878305ca39344ec40ff851607ac18480ff07b20e2c339878c828b01b403182dd134603fc48440ef8006018c036806b139612a43b2849d0ef6051407789e2828b0a2c00e8003003e15ec7118aae81df000c24e877b08ca0fb4125878500420a2c16384e50eea134c23a871b0e4225dc4b187151cca115c319876900461d7c07783df051218e43c186170c32163c25d88a50bc903be001824b0f0a03fc31c82d904c21e0a009c145000600243c087670516004c18480ef13c505161458003056a0af44f1835d05c9004e198806300da01ac4e5800304961e1400981830eea03bc4f18d8d1af103be125800301de1e12009c00304961e1400989e301df0dd405ec6390f05004e031806d00d6272c001801d003e12743bd846502020254198824b0f0a0b1c58980bd09a20dec3c1400980c601b403589cb00061d9c12587850516004c1888001139200243bd80ef0936324c3b285fd03d600e40a289e3056a2f4c0db89d905820cc41bb8b0d02e21dd2160c0ab05160ad401c80030002272418882c10512084435386af12e61a143c68ac515510b0618883df07ae05941c58aa90d9e0bba0a2c0030ece00243bd80ef09361d9401c8c93051607ac125806300da01ac4e5800113921e1418889a313b20ac414b82110d5e1a14561877506e60f7c0b28985155103be001806300da01ac4e5877309361d94001828b0622092c3c28bff0eea00044e48cf513c60dcc1f6803908ae10443818ba9184d002600183d30eca15d400183d30eca018c036806b13961d9c3b9800304961e141458c5113c6119406585ff00022724188843d03d6331c319811518ee0b7404a80ef0e361c944b989770cb60bcc1768937057e0b0415e814500110f4e24180dd12ae092e145806d00d6018c0018499093e1294253877b13961d943c080cb000211944e483d30ece092c01c83110ee60fb467a8cb713c602540528bcd0ee90f4e00184a70f02018c036806b093e272c252876509321dec232828b0f8a004c1e989e3061600fc03885770ee5155e2ab8bd88dcb155c399458d8aae163213fc55704fd1b662ab8be0871f155c1c744058aae2fba1c2c557070906be2ab81ae80171014005469b8aae3bda30ec5571df917462ab8d0e8b9329cc00541fd83fa002a2d2c5571d5915ce2ab8e8a8ae3155c74f456f8b4a002a2b5cb6300150bae175800a828f051c00545699726002a0d1c5570345159e2ab8e6c824b049400545658aae366229fc557128507fe0ff800a8a7715ac00545398b92002a299c53b001507e60fc800a89df15a400544e98ae6002a21ec5710015080e2ab820287f3155c2e843238aca002a14fc567001508e62ab853e804714e4005402184721f0c011828b0f8a004c00184a7093e12643c0877d0f9e008427487a88043000c01184a70f02127c3be80010f7a12643e784650516032c11c87c3004210f421d83110072092c3eb83ed19ea1ec465b8095014a1dd40c48373027d08e625280238842107c036806b00061e1401187c3093615c428d85d10c660a7a011c23900061e14010843b0842107c145806d00d6018c27789cb092a1f3c28d83f9064616e444489c5057a14cc01187a88a670fe428e86e70fad0c8e00183230f0914761458533001630ac2bb87a889df08e400087bd00061e14010843b0b1e0a2c27787d70c721f7c2dc88890f5a27144e187b106160edc4b2888489df000c3c280210b660c8a125c6e5051508e600187850f4208e43d484a30efa0fe424e87cf09de1f5c12586d889df12a43e18465004210ec2c7800309de1f7c2dc87ad03760bd45db80950eaa270c55087230f622adc3ba44ef87da134467442398db2108420f806d0ae608e2191c6390fbd008600184ef0f0a008419143f980060c8a0bac0030c6a1da414582e3061e00a2010c4ef083e01ac010851b02ea1ea40018785084201b4011c0230ae6174431240238c661f8a010c1750f5215cc2bc87c3004212743d0402182ea1ea42bb87d7000612543be83ed004200740118ae10a96167c0d489d313b1008e1458003004601b421085d10d8a271415e800b0bfa05d43d485770fae12543be83ed09de1e1422b80dd01ce1efc3e2874d0eaa25cc384841118ae0fe2011c4ef083e01ac011801f0a3913be24c81750f521f3c24f828b0f8a004c001877d094a129c3e1878109d30f4c3d8830b015600fc55785770fad0f4e00087bd0516032c3e18021003a1efc3e280130ae615dc4f0800b0fae1eb450183ed0b3e071c0d98b4d15c10a7e312876882eb018c036806b000605d44e483d30002272c31f87d309d2185414f43d382ea1e8400189c9094e0bc631f878482eb1a6c0ba87a1093a129c20f806b0a36000c3c284a30c5218e43ef894b0f7236ec1e980bc8497129c210841f00da15bc11cc5d1093a37ba0bac1750f861294210869b02ea1f0c24d841f00da15c42e88dee82eb000c11c87d702ea126424a87850efa32fc67a861d0fbd05d611c87d70072101c145831101ba081400187cf019605d43be84ab07da33d42328cb70f620254052877509de06241b98af91ab604fc12581dc82eb1f3c11c87d70d36107c145806d00d6018c001849f0f0a146c0ba82bd13de2cc20bac28b019617fc01c83110dce05d433e8973173e0bc20bac4210006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c49084850ffe17dc47286e706620d8c1bc82e510be126c48b84650dee008a373c90d00c6230c24287ff0bee23940558921058e1f4447b86e70936245c23286f7112a36a437746f7893636f4172868f0e9a3592373c90d00c6230c24287ff0bee239437389208de3099421e46e78ffe217c2bc8841062e06fc48680ab0fa223dc24d89170dce2254377c03f13351b9e24d891708ca15bc6de882105ca0cf434786c30c9d17de055892111860fb42fb84c308fa1c844b18ee30a96163c0e28ea48bef0fb444482e5056e186419883790bee277a242c921093a245c242888905ca0adc25488e50c320cc41bc837b10be20840e280af146a2aba242c6691242130c0e5885f06f205f4172849d122e11941f684750d1e1c6a1a8c33d05a9072e24e891708ca0714254835111c9018e461890d090a130c0e582e51c8a0d8c72687b90b5a217c21484e7097a208454180af06a6225415a80630ffe127429289168cd312a44724525921a11942c48b1080c722541a980af058e234c47b8da91cb61b2c36486850e46194c5a98917093615dc47288410846317403141cb921a121446185750a4a23943ff81cb06f20dec42f83151041072e24289f7095a139c30b89d71042163c0e5885e8a4b2434292849d122e119430282b70986023c61b84768a4b0254057882106f62a8427385248b1306dc2c4448591861f4446988f711120b9415b86190c2a24e4198837b0b1e16b42d9885f104210a405784ad0aea23946498577108206dc14b868d05aa304c02680490d861b243ff87270d7a08f424e821d0442245c39e8eb683971f4446988f70aee12144204023912a0e6c0e5400f924a003c31a88c300461a44518885f0cd2128c3ff85771082128437488e5007206dc522882101460a5c605806a8cd32484251863511861b9c42084e900461a44518885f11120b9423782c70ffe0e8c6d4857907f6239433488208dd30c5c25187fe8dcf18d446180230d2228c442f888905ca128425188e50ffe00e418b83b70d92194c14b8b8a8047128401146878612331a011c8e50c6a230c3a2885f148a208423784a30ffe008c334c31512420934566888f0eb50c560518577108205de18b81b700d600e43648653052e084a007c925124e128c3ff831505ca1b3c00784a1040e230c0bb8028840f0de43a28f0a82ef081c0bb8920840f23941028e25040d003e493892509461b3c18a82e50ffe217c34388c3001e12840db8293056e23943348bc68d0f1a1c367c7ff062e039c420468786760adc343836b12411a2667588e48d0f1ffc5228821014615dc42084a1036e0a5c0358cfd11c90c564938a4f062a0eac1b18b72862b249c705885f149e208425187ff1186118c0078315014606dc03586c90ca6334c339c4a111c919a635489471ccd193e3ff8a85062e15e442045ef818a03c22e4c3fd0bf62cec3ac8ae084eb00d457e415385fe0bf405f81e101e6333c33e4149874a3694044c3d904ea054c044807480fb07ac18482b5011e0bcc5ae8149151238ec131807d1c8d09960f58309056a023c0558bcb15ce30145ab80cb018e1b0c36483ff12ee194c37f82651c7600cc327417d8af613440be82608b170a9c595400380061bc201dc003007515ee00188d08adf000c45342098006082228ec0030e5513960018e6289a3000c344400b8006002a258c0030b9104e600181388907000c2b741478006051a192c003064911e60018b4085ef000c17b4459800629da226c0031a8d0fee0018d8a87a7000c6ae43a780063442178c0031a310bbe00186688583000c648428b800630b2130c0030f2d092e0018b4a8493000c50041ab80062cfa0bac00314810556001870c828b000c53c40ff80062622077c003148502f600183a68173000c4b84075800601d2036c3410d0d01ae1a98e4a80c700e40d580f08043028c670401f81460d5c4b040058006001200ec4db015e0d5c00482d50d961944391879500272bbc30840098bde17c453240038006092c3c2863300060024102801d0f0205d44e4824b0f0a15e43b2845700260a2c2fe876901ce007c24a877b019635541fe8639049211640f781ed07961e0c1c583ab0cfa1c0452282e51a361dd401781711be612c404b872e803f000c0048205003a1e040ba89c90aee1dcc00f858f0b36167c3c189e913b1007e0018769003e00242bc824b003a12ac241806300da01ac4e582050f0205d44e487850eca115c2bb877315c218e43aa87510f061c8c3a387711a3e17943ba828906f60f7c30c815502ca130c558401f800600242bc87650aee1dcc031806d00d6272c1f6824b003a12ac07382050f0205d44e4878508ae004c14585fd004216f452e86c50ebe0b9415e86270716007c5708c030e9a156c611401f80060024102801d0f0205d44e485770ee6166c2cf87830e8a276200ec00304961e1400485790eca115c00985770ee60a2c2fe806d00d6018c24e84a30ef6272c31983fd07da11942268768802713a4004c0090006004c25087648027000c1258785017a000c00989c9080e002424a877b0ece008414584a3148a1e0428e8c2b07f6008c3af84790902270c05c40138006004a004c00900062724009c24b05e10026001824b0f0a018c036806b139600243c084a90eca1d9c145801d003e004c07787730b1612743bd814513c6) (ReplayFast.packedGroup 6 0xec444a8ec306220af46ff8a8f08ca11a4368891712aa1d3c644849b11ca0fb457085a71aa1067e0078ea907ae0f6418881eb051237e442f82a3028a18a20cac60305ca06461ae812385b60eac5b483d70c4e067c1218b2c81eb210407a80f78aee248207ac8410122243400088c30af22394507885f1d5e024448680011186003c198835d06e60b9441086030e9503ce247862b19aa155c1fc83dd07ae0dcc3d9409181ba003c305846f18f624843fc84950942093474988e501ea21040918d6311860cc41ae837306e20b94410885f0b5203dc0c88091112a0b7c0d4866d1afa07846314091801e004430183fd0fa2234c47b80cb057a19c4689846d0c8e02441cd8399124e00d40b683cb0cfa03ca0c8c84102a7039c139892681ef003c63d89210942239407a88410246230c6b1837310421fe41b8885f00220d741728603066211bc12683fd092a3a4c06e87d111a602543c2819515b2225406582bd1a2611b4323827301960ff406e800f0fa223dc49380e70796024433e8399006a03c207ac46f049a1fe425088e507fa31ec49084951d260374007860b040a1a6c01c825b06620a4446186350632249c0eb819117d2054c1c581ab077603dc1c38289049e0b7c04a8beb01ea07841f0424f81ba1b6412780bf008a03cc046868308a23c52148c25b001e0dc442f85a903762fb4336425b85b6096c5f542738c5e003a0e9c4dd001d069616c81a908b9048e06e8635059e249a07bc31917e23372007c29111862494007887b0c6a03dc3ff8001121a1074410892702460a4c42f834d059e210425088e5007238945f48319092a09340e982e512ea22546498bf11d260ff40a986ed182d03de0918291118618d44938925001e21ec139849d0aee128c6498917108212a42b288e509fe03dc44a8875198503de091800f10f61e140ea81a505be03dc180412392420a444618635124e2494007887b0526217c14c812309461ffc167884103760c6420e8be9062a0da41728329094223946fb8a49132d0ca61728291118618d4007887b09461ffc492841d17d2249c1678841063221d46fb8672862b0a4446186350246249449386190c2e1a442718583092a37ba167c2050d2d048e490829310be167c14888c30c6a249c492800f10f6243400087ff093a245c254846511ca048c42084e91d26159477184ff1de61d32091c291118600043ff800f10f612a447283ed124a127448b84650526217c14c859f03760c9c17a87570eaa025435f87231c9211d417284c3066a292c120812310410a4e492800f09ca21ea148c925001e21ec1ba829109860b3c6b18293093a21044908917062a10f425188e5121a0fb423284750e42258c5d6832783762eda18ac925001e21ec167829306ea358c37242cf862a0c9c16780ba864f003c43d89a112490c56148800f10f6249423f89a0833b0dd416d81dd1c86067424a8bea859f003c43d8925059e292a186ccf315750b3e49284f909ce10a4007887b06ea161430b4127824e03ba149c925001e21ec1ba8ef48523003c43d89c3124909ce007887b124a0da477a42458a6a26c20f9c95914c607cc0618c4284270104148878483cb0adc19e82ce839707343c2419386c60e941938a8300063694139845882d70d8c268411384960f72058c2970a85018e490885f0b3e0f12011c3d50652044c23c400f801e2434492808f004618d400089270ffe018c42f84c1104202bc058834910820c4c0b589210b6a393430a82e50986172c24e8465122d05ae1898001037e24043648963037e1ffc2a583ed0cd102c62548577093a13a44728921122e0ff45578f251a761c6a031c00f121a008c00087ff011e2494031892101622104254849d09d2239448b85af1aca119424b8894816307141a38635124e0c4c058824503262252058c1c500021ffc364896309522edc4724063921a324c0478635124e00043ff85771082072c30a84c305260c4c0db8347093a15d448b88e5013e119403183fd112a064c36186cb0d9205ac39389770e46194c243848b0b9a3ce47018213029602c40f28037170d072e14c85b30b5a10a425680010ffe023c31a8927036e0c4c0318895093a15d448b88e508ca05ac0c9c9010326208425982e482d70ff43e888f70d861b2439389770ca6121c24585cd0426052c28680370e7d018e0db8347168a1ab41864023801e243449288c30046249c031849d0952245c472846502d6217c0e589210aee324c42083150c2e1864242c7b90b5a0f2629f8428862b127448b84a911ca324c1fe8589121a119404787d111a623dc198836306f60b9441082b7015e149416a84c309b2132c36186c90c2a1c9c4bb86bd0b1e121c2458c6d0b9a2f1428141cb90be12a447283ed038a072c26188890c321854172833106f6163c15b88210a8a02bc564416b86f227b43a286190f72248421483ed0a7e395c274884080c724940078023124e230c48687ff0d9e018c18a816b0c2e18643dc85f7090a217c58c89ed0a7e10f41e445f78aee126c2fb88e4890b02ac42081b715ce1b24329849b0d1105ae486816b11850c5646188951b9605ae24d837906f6239442f8821062a17da031c925001e008c49386cf0ffe230c48687d111ee245c0b58895133a372c069884109560cc41bc82e50aea217c15b89210b3e3872011c8c3121a)) (q (ReplayFast.packedGroup 6 0x12da021c35f02f9003e03f84a10ff201fc24a800f09ba182c6be807f09461ffc021884111ca00e4048887b01aa018c47b88d3122e1a6c1fe83a7076202d44108b6b115a028c15b897d160a1b2c364816502da1a14384865307ba03c42068289188a043a03fc1d300fe22b4139892700c60d7c1d583b880ff003c3058d7d030a2434048887b001e0cfc06a81470ffe31643618973011e1374031815d10420e9c44a8c650086210454d86cb0d0a02ac31d860311ee234c3e881530992126c4728aa902f201fc62c86c312e6023c63286c90ca61b2c34286db01560adc5e381bd0185061600784dd00c6057441083a7112a024443d890d028e1ffc055833f01aa3164021884111ee1f4448b84650801030e01c80f118ce0844061864518e9054e486809110f6003c19f80d5028e1ffc62c86510f2a1b2c39180ab0c06010c42088f711a61f445a981530c210576486809110f6003c19f80d5028e1ffc62c86510f2a1b2c39180ab0c06010c42088f711a61f4426d852b13ce054e48b85a10b26177c24d88e50072108c79c809f0b81051e007863b012221ec48680d5028e136c057897d0d961c8c12741479042018c11d88c3030a051c6588c9a828f2084031823b1186061465880ee81ab010c420809110f60354374890c81ef2bdc69040d580862104048887b0612225418988c3062e1ffc06a818b0496051c0218841012221ec1848895062e1ffc25488e5062603540c28821015e003c26d88c30c16127448b846508ee35f438d87270435035606a80431082024443d8309112a0c4c461800f0c162e0c6be40d580862104048887b0612225418988c3062e1ffc031868104c1010e0a980f71042018c6c9887b02ba010c06a8895060e061411d88c319620f7a06aca9f00c6068c48280d5042606aa0d1c0f71042018c0ae823b1962060c1ea824b0f0a07d452a40d582ba018c3c280d5039a281435283af1209057607b882100c6364c43d804305520a9c4618905060e29c444a40f9827207dc07c8a0681ef03dc048887b02a6003c25184a9121a239426d80af07da014c23e415382a6010a07acc6d0ac21574388826d0d45014e50483e4808715e447285771242024443d8053115a010c410800f01ea245c24a890d09b602bc1f6847d0ef225f207ac57911ca014c456809110f60adc047800f0aee24840218821068a23dc3e880f5121a128c3ff84e901460ff44be8b7b0d861b24235846d12ee258c5698c6d1b4238e41f2405380c60574461835f0f0a162c02181cd054e08bc12a808102ba230c031835f14b5010e0ae88c300c60ddc22680630396090c0ae88c300c60ddc0d182a704a6014c1ef82f1050208642bc804284870574461806306ee0a9c13e82f107bd068e031815d11860ddc1538cfa82bb18ec00740f588ca03d20acc4db0025018e031809110f503ce35682d6816b09a431481a302b9018e0ac800f09522394317892700c62484007885f0b46056405a8895011e127448b84dd0946267c649890d08ca03cc00e8821030632641b088ad056e1a7410dc3b1033f269c75b40f3922e003c30188ad147609a405f81e119260ff46ea406390be056407984a911ca07142a0800f0946243403183ed0eaa1c8c24e8917165e119428c860d08e903ce0ac866910be07142a0800f0b46056405a889506aa182c2038dad1afa1374251890d00c61d5c3a886cd0f2a0edc07989e7115a32641b0882082b3217c05a889502b223942ba8243124105664cf800f0b461ffc1aa819f124215dc4208317052e18bc5e389270d521ae44a3823d15262a1410d88ad121a0cbc51d849502b1067e0cf8d65133e003c3ff8355011e1d3431789270d9e2a1454083b7049a17c4456826915ca14ec34c419f838a067a121c1c5001e0d54250890d1aca259432740f5815e136c58940b5856a003c42f80b50ffe0c2c07a8921038a26340cfc6c912c6003c2d1854681eb1ffc185800f056a162454086c90ca615dc4208297178e15d447240b5801e217c1aa80b510822d1414b86c912c603d400783bd192503d6007885f0b4606dc6e140b5801e18ec42f85771242071400785a311860ad41aa808f1b421d5c3a889630d9a1e542518d57121a02bc4108325115a180c2f984730c21024605a82db01221ffc05a8acb121a358c00781a90f0a18b416e8ce51762208404a892110be136c1ac85a9033e239407a843c833f0fb42a487550ea21c8c3ca88a308f502d63c2853301221ffc3c2819f108236dc16f80b5012a14dc48680910ffe003c49084a90b36239457a849d122d067e3c280910ffe090c48680b505be07540cf4243801e137400780910ffe1e1412181d505be02cc41084db012a0cc41ae837105ca217c30185a30c221e5438f824f893a2d4c48b424381221ffc0ebc4a9040a33420cfcdb701eb024437287fe81e7003c308863b09b606144104091833e248464981d701222434007800111860dcc41084db06ba0b94301837110be0cc407a820501ba234c47b85a30c221e3c3cc879512e61b6c358871f0a56245c24d88e5037222543178927076203cc0d741d7833e3bd4490419f84e6067a0dcc311057a179c0dc419f81ea024448680011186003c4938195033e0cc41b983711042217c26d867a833f003c048890d0002230c493819501ea1fe43e888d311ee048c172819f0716) (ReplayFast.packedGroup 6 0xd0c2cf85470e9a1d5c3aa875112e61c9c4bb86bf0e121e542c0855d047a18442ec85c7043e10bc2578d1b00b6117c01a8c65089d0436470890f037600e40b48bc7041a0c4408641698376167c583404f8a221fec31a8915059e20f4487832310b606ec18c88a9066a0a642cf87c90c7e062c4708cd30d521ae43a7823d048210cc2a4821d07e20d341e2817302de05a4027434d921e0c644548635122a14443fd82cf0c7e062c1c5838d0c4e2244668818486330c641b481c0863318d448a8e85107a14443fd8323063218ec31f84df12250c6618c885b0532167c08e834d02de2dcc1c583cf0f261baa288c63f02a501961eb83d900ca11e2287c47907b91416125818d000513ee0838109094d049e1eb83d902fe11e2059c18301660bdc09383d889e316ec213829286470c8c27888bf06e213ec48a8ce70582244c31c850382fe0634130817507ad13ee3178617122513c61918ce703810c8e27889130b7216c462f837f0c32096c25d86330c7e245445f86250a7e0c8a278c63b117e0dc45d8877c89db18bc48a44eb82fe063403a4391856a023c4e08e3a86530ddc2b7410d83c2318c44840798c062602006c21b0c51001e0df83131b5a0ca415b86c30d921b6c32986bd12c62c2c11e82411a4a10cc006821d000e01e41c88477021a0c821a5c8bf06960d1c1a48ecc89cb0d7c2bd83d7031a02f20a4c149147d138629b877c89bf0aa430c44dd8a1e1862265c1b7062e0a5c2644177814605da264cbc717762e821a2c6fd0e7503d61ba82d8805f0ff422b87090e32346c245848d005e11b42828647088101ee04782b705a21b0c4b98c650a462b5c1a28999072e01ec0bc405b80b603d20dcc05b0371130602d86f080fb016c03e426580b6099225bc05b0cdd00fe02d803e8967016c619406d80b601b2255c05b1aa1129e02d894e800f016c003401580b60052252c05b1679127e02d8cc8809f016c027449980b6332a24bc05b16cd0e6602d839882f3016c0bc439d80b60e72249c05b1825121602d89b288ef016c320447380b631ca20dc05b0835117e02d86f288b3016c38b444f80b619aa030c05b00c1110e02d8b9a8883016c32a441980b62baa20bc05b12d910560c6824a832f02ac18b8cfd05a9057640e8bb90fc9051e0378b8c828b21847208855007230a2099c0b301aa0df40998c9e827b04f40cb800e826702cc06a80010f02074431d88050266292a06ac7e90002214203fc37512960f5c1ec82a5028a1014315405d82fe01d202dc05b11f601fc02e88dc80ff01fc481805f8c72062a02ec07f12061164477844308820fb42cd8c0280b715d4649805d11ba23cc2fd805a80bb01fc48186390355016e22c88ef0832105c20a805f00ba016c0a3815d01aa113a0a3c45911de324c0a388fa81ab01fc48180d502fa1fda22cc07f1206111e31c81a28123084c204407f812206ac03f44458426186a048c4b1012221cc222844711763bbc3a44447888a01fc31a8907059e12743fb444580fe12c404888730c7e22ec1ba849b19a218cc239890680ff11dc47984b10bf6116403f87610e32117c477809110e61114223857911ba18cc48384a30fee18fc51188bb111a11ee1ba8dca88ef12c423b8cd111e612c42fd807f0ec21c6422f84a111dd11de22c84b1012221cc31989070c7e22ec1ba8473929612144e1445f888a110c683445991e611640a987f688b312c42fd8419082e105402f805d00b6062c0d188dd11de03540ae844f907215dc6384147888a110c22081468813096c21444018396186201fc30b007d0f862fe840887970c5c3e64395862e0e520adc30b02b5073e18581ce878b0c646fb43bd811e2dea1dcc5fb089d0ebe18b8ba2874f0c2c26f43878b3e22121a2c30b1e3d0b3e06e82ce865f0c2c710432986263bfa18ac30b1dad0aa60e58eda831f147c0c742938a3e13ea148c51f095509ce28f851a801f14c4007418d831a003a0bfc17f001d096e270800e84ab14bc007424f8a5a003a126c493001d090e28a800e845f1444007421b8a26003a109c4ed001d07de22f800e83a713c400741cd8a52003a0e5c4eb001d06ae24c800e8347127c00741898312003a0c5c4a5001d061629d82fc828f11946a040918122051c47d808f094623bc254815d11b9054e253800e8123051c47d8091011e1fdc18b883901ce15e448388dd0c66003c24f815d11dd051e04881470fee0c5c0a941478122051c45d831302a5051e0a3817d1205051e048857710720c2444684450886129c007849d094623cc47786331a02241c6e5837b103102460a3809102fb129c0be41478122051c0bec639001d051e3fb8091088a110c0478499093e129447988ef11ba00040558eb701aa22ec67f87311072136c366881912fa0c941724091828e23bc04888390af2051c47780911072023c46e815d0aee23ea0aec447088611041f68cee82a715dc41c4091888a023c0488f170e5a1c1c03f40918936110c220808f11ba127404887f6828f240c087814702a6128446e4153811e035425187f6828f241c2228447011e20e425187f7092a00a447988bb0aee128447d88dd00fe288c3ad888d0e9e0ec46b28b1710ad043e24f8633001d03562218441012300e420780910e01030e35680b0816b0d4c4c5409192ee01fe22184470ab9018e3dc86190b62))) (q (q (ReplayFast.packedGroup 6 0x6ac42e81a310b611940c5885501aa028427485d50a6738fc04a80a5109631dc16e453190c2166c0c588550346216c72081ab10ba035405080dd040a00e467a81a5109a334476041a59096119418880cb196e0254052880b18ee06241ef8289034912be6158c9281ab028406e80d50a61117e1fe84af09160ee422f80c91ab1141630c87b90c2e139c42c85830c4e11ee31280b382c61412050c0a110a218fc2b740a18a66216c3f4856d093a2174232854b10ce12a423d884d0ade150c415856510c202847208cd108ea0f1439286cd016613c419883750dea212a278c6190f7213c430b40b390c20dec72b83d910960eac05945658952215424e885d192615942c5c37b0c321ee430b84e714d1159642d880b09a60ff40f585650e362d4c61280950b132684425454b8c6615ba21dc8891c8a10ec278447b8ade18cc299885b0fd2150c415856d0ade162464988610952390424e885d08ca219c05084750e42258c23d884b1cfe152a23dc63f08f62142050c56d0a66216c2b787e90a8620ac26184d30c32185440580a11cd1162624e885d095221542b9863310ce162475b84ff132a162a2c4c3fd10a61eac39686c10e0e37c470d85cd18da0fa428085890b1718fc42845899b960dd41bd884b1a02202a2b7c1530fd115b63f481530c7221922b2c5ff199d0e1605f83848a8713a42bb886109522154251885b1c82127442e81530c720ff4232845710ca39c4189ca2b1805016e050882b09d22184047858f0662214c3f4831310a20d8c1bd884f10160adc05185351e220b442bc86c30d961b2442a872712ee1a144b18ae10a8e151442d81b507d612540d1885d07fa0e9c593805a8a6b028c2bc85350a6f18cc0d5453590aa21743198d3d0a63068c42d43138c6a0b3c43340a190c2184c2c7833118a61d5c36683130142202c427837b1c622142189cb5f0a620b9444488510626240416b885b014614ce25187e88a632d7c15b81e516be0c5c3f4849d02a6128c42e851b10b514be025804900db0af4036452d9bb628ea294c0bf1435149621383f880bb149402e83dc8a4b06341ee45238e0e199228fc5a91275147636489630a89146e61280af146914662188c3d0a2b117c6ac41a18212041424240d781ae000c28888c0800700140d0800289c30adc27043d187d616ac60143518c1211ac6894303856e0d420fac62f125503e63198914808318cc4144003800607d40208d7880db0b0c03640418a2a054a001c0f90006010423c83d10605145631b84b1094615dc2548633122a23b449684570c720d3449984d30a270fec41440f9889e03e2286c6391101141625d827289db220c45a892d10ce138619d8d90822702bc17a4041843203e4020811289bf074c30c44dd850a101225bceef0ee90d9e25b835d06cd12de660889e889f0a9409c436986d20dd444f44339dde0012217c0030a0a05fc23c83d687b721a41e7cb29101d0f160928138871b0cc41ef83d902ea0eac1558dd105c90d3623283fd1ce10cd60fc8dc6853f182c19f83571cc228dc45a40bd837a029c573408598f2127a040c35f0af60a9c0c98b17017a020404282530432080c14f432391da0c6620388f512660c64198836306ea0de445a888310ce0adc18b857506d624b218cc933080e23d430b86190b1e130c18c88670942245424d8575123e24b42328b990eaa1c8c5a98e19012a0b7444143199266101c47a8063122a24cc3a289d70632220c517823908790c6649986190c2e16c40c888290f7237ac25e84c30b1e275c49687e1037e02bc5eb88ed0952201c18c833d116a2a0c260889c863324cc30c86170b62130c4eb892d032220a4057858f037e2f5c47684a9100e0c5c1ed406380c6185a0e3c8cb0e8a13720d9c08f15fd00ce019856c8323139c66b40f58322201c07a8001122a044631f81a281eb232c0e388cb036624cc07a811106ba147441d41b38366232a07ac8b51052232c0c888071ae6180c31c81ab01ea013c48f8ad51275044608889150346250407ac4471266270c23f8dc101e90446088820506320fb447a43198322201c00088cb064624cc1ba83190e42258c10286170b1e2b8447a43238c720c8c3948191100e22742bc81ab09d223b46a7891e8633064440380010632232a191c191100e0004465895506330c6441480a508fa130c26d89c312650c660c888070002232c0e3c3731bbd06ce1ba8dde8323377c0c8886706fe06560be8932832331f44968191122a12a447683ed093a13a448f815307fa167c31e41919b82345a0b9c1cb0c2905be34c89911b8d05a62e28d3682831b1448a404f89c2013a086c25b0426317a039c2130c29013e0868913009e22fc1ba8323028201cc16d4141809e22fc086891306ea3a12086c4ed009e22fc08681911151043602f863911c20c8c42d804f117e243c2cf81ab1216043414b883d09d23af41fe81410a8e1d342ed865c828306ac2748ebd02a6039c48587fb032a187c191814110b5043602788bf0356242c0a987fb11c2065430f890f0646216c3e488cf021a20f427480e71d7a05a40a0c1a9038e06cc0a085e11121050647083fd0f92233c15e8d55019607bc0f08d1308d611b43238739028205bc220850d08b629bc58d8d1a82df0af46328d290da61d5c2c084b68283009401a82190882050423c416987fa) (ReplayFast.packedGroup 6 0xf4e0528bbe86bf1d3c1f2433586be00ca152c24308f109ee2c7859f16ea00ca122c3790e8a1ee430c853f17e5071e0e3813907660a941eb417587a60bda0a8c82302a212dc413859b02ea15e40d584e9102e207c2b883fd0346379440e417582a212dc31c882682a3208c40682b702ea209c274824504f620a419a8151093a125407383d50c2e18643dc84f10b6214fc6ba4151904613a419a8457103e0c4c40e8d6901ce0f5430b861902a20be46c7858303650f56198837906d600ca1dec58f0b3e185c1c4c37900650c4e1fe83ed06260d3219ac1a302a606ac40e87e5103e02ac2ea427b901a05d4413824509d20adc302863304f60c6e0d5881e84f7023c566875b0e9e1a546b28465006620741bc8150848b15e440b4175901a0c6c305817507120a9c3178245101e0cfc13d86390346207418a832582a61f9213dc33f0c06166c15b808f0d861b24328865f12c61e542a286110c7211c4146424590522e0c31c8dd909d505d631c862f10520f4c0e383d7031a05d20e3c3d907be0ed423c41518c321d1422440238aee372c07a83fb1052008c2178205125a23d424a849b122a35dc30b83ed15e5008e6e585130006372c403842f01ea220c01188b50c160f1c051857706320a4449681c709c200ca011c3a510760bf40a880230489054641d858d066904661af83791165008e49c82a7074a2a0c0118b5b07aa054408c42638e4e11ac32f84b5077103261fe83b9091a11ac0648484841f131423a41f988d2119c25341db894222e207cc0f90282128452288b8835b18cc0c5414183b603e601981ad107a03e445f837b03f200cc487804f10ee0dec55986c915260b944448e450f72074c2dd85830c6605020d6c0f9041d008e0d683a50045083e45f837b07f6013c192889110ee22a415a833b06d6243c0fcc6191d2a185c2738f0281f322fc1bd80f9009e07e441e842f1b5607c20fcc04f10ee0c5c0f8c1530ff503e645f837b03e220f40278877061222446e580f883e322fc1bd844d1a1a05d407c41db948a076c20e886c83b7076c0f884a31b0907c616389c909461f2c24a8ad883b700cc4d581a306f60e041b7889f09461fc443683a3118a125464988c107fa132c0dec577106506ce3128627076a09ca01dc44f0075058e0b18272811302241eb41ad90760bc413d8dc6834b13cc30a416d83c2157c0fc41458aba158413681f081ab0c2c5d0870b0d9a02f4358803909922b9c107829d0132127a019c03310ca18e406a40b7893e0264221869e814307ac0d940338066214431f80d480b7134c0528dd68067028402d884b06ea00cc06a86170c321ee42dd8427052611fc16e40a180b6212c1ba803301aa02840d2882b02da06b405b885b05b606a40a241ad80b616220d2ceef13b105b602d884b093603541ba86330a0a219a02dc03301420374047816d109a06944158e7f062e016c1bd8dcb10ce06b442a849b094221746de885b109e02ac2328b78835b016c0d2882b006621840508cf50379016e06a880b0c66028405180d502e206944158317006639fc0b6884d01ba219c6e5833100b60f2c16b861510aa1b2c261849b09421c8c42e8b5310b506960b6884d0066218406a80a101ba081427483fb032615e4405884f10aa115c0b880a3056e0cf429a88671e2226546e582d109fe016c36586150e8e130c293416d81aa0694405837b035a1134686817502d906b60d2880b06f600cc0d641bd948a216a0d6ce7f1056218405081bd10aa33d40d641bd81421eac20384c1035b26ac42d41a581420c2c019886101aa028c0d2882b1cfe2ba436186cb0d9225dc342865312c60ebc42a843d127a2a242eb8c52834b0474019886101aa02840d2885d0936125442a885b0876347c4278725067a1b3418a41a58142028c06a81710402056c1c5833107ae0f4c0b640338aee0354019884b06ea270c6498617077a14fc0b64033834a162c40585751056213405080a301aa214c42a83af0cfa1a0c4b98653192600e415a808f062207ac5ae8a871a063a8c13181ad037a00cc20c41a59056162c40580d50142324c2ba885508ae00e4654884b075e1a0c3608d1b10ba39bc0b6c63310cd03560b68c930346216c0d5885d08e6163c0ed886501aa05b4274882b0142062c42a803901ba21847208cf51096270c0d281d3033a2132239c1db10ca0354722884f02da13a441580a10c2e18540b9833106ea130c42d884b01560adc18b8bb90d961c8c5a981ab10b905b60ed886501aa028406e81ab0346217442d846502da391442786170c2a0cc41ba837b0986212c40580ab056e2c4c18b8f11105615dc29a886082db163c0d5885d0346216c232818b10aa0354050816d10c214cc57a416d8356028406e8531109a03540ed88651b7a213c42e81a310b611940c5885507fa15cc2bb83bd0aaa20ac256825b13e200e430c884b06620dec05582b7062e202c2e58ea1160a2ee426c80c902da1b0c36589770d0a1c8c63685cd08e514c62c781a310b6062c42a81ab10ba02840658c2b0b9220ac2bb8860877b16b476941db81aa02840d5818b0346217442a885b0a62324c2fd83fd0a8620ac01c8c2b109a0ef442581db09b6029467f84ff132a18bc43343bd8bf6119418b80ab1d4202fc51f83bd109d150e2bb853190c2166c29885431055152e01f80708a87)) (q (ReplayFast.packedGroup 6 0xbd213fc1a30ff6062c3fa83ed03561ff423284c308ea0ef46a242718c32373c048406795c2019c3a6426d84b6084c6c0425f8986134c52587e4848b16dc16d423786a63632112c1eb096107a600088008373101c66841ad8622331a0cfc6190c4e11ec20040859c2202120bac2b7067a36320b0c03317621d9208fc0290fcd03fe1a787f081830b9431788490182247a077c3711762001202dc05d054a18a201ac2bd073629aa005c0ef192600d4005888300b603fa077c05b006a002c44180ef01ff21f431783d281df016c20e800b110603bc317888081df00d4005888300b606ac43c83fd08ca03bc1dc85230e5903be01a80ef0fd6016c0d588790aee20b461588690016220c31a886d1b7a21ac01c83fd0b8a17d443787af0a0e142407f8c150ac61d8c3ad87610e12346c206842d08b60fbc52486050b8a17742f1811f04be09c4275821d026f0a2c019411f890a089424b40ff80720ff42e285f51a6e2cec66f87010e5a07a468d840d0e0e10b422d811e81df054c02dc00b0c66220a029c579138d00d60058883035a21c2005c00b0fd6054c6f4800b0fd6054c286800b0fd6014c649849d10f212a443881530aee20b4251887713da00d4019805b07d202a414b85fb07fa21bc3d780670e021db470d80ef1426189443484ff03d634fc75b40ef8bf60ff422b85bd07f217942ae825f0b2a1d8428087191d6d02a621084271b9e237c1bd829280cf17ec1fe872712ee34e475b405b87fa11945d78df080a7002c3f584a310ee21f40a984a9093a21c443c863907da115c232888106260f14274882d006a11d43908963064e00cc1bc8c9b01dd00d626184d3177d002e21d80350346062c0d5887710e221e40298869001615dc649882d07fa265401c84ff1d6e1cb43608707081e17ec6f1400b8876014c43483b10c5210ec029886901ba00d40d5818b10e221e40d1887710fa0f4c07f870307621ca402d882d00722dfc1fe81fd05d60fb4208845508b6166c437824f04862e0c1c6800b051209840338033046e0c9c0dd82f50a5a1d5c3aa80a9014a21ac35f8723190611da02dc19f09d1014e01a81ab10f2062c43880dd05c6016c43e83d300a6039c4e340ff87da0d7a02dc577095e20b2029c035035621e40c58871034621dc0298c2b1a9e20b439485770e9e38d443e4053887600d40d58879031621c40d1887709d220b4649887d07da17fc065846510de1ebc01c8cb70152026c052880d0312014c1f6846508ea130c26b84ab0e9a1d5439387090912104427f8451001d00d601a8c95006a21c424d84a10af221e42fd8877087620b402d85bd04fe032443489c7019607ac08a880d01fe0b941d5836107520cac31484bf04e503fe15e82f30daa1c1c2af40c9876226540648273084e0fe461082fc8193058450d405b905a21e443b846508761b14435857510fa112421d831101960af41f08cc70c0600cc1228880806b10ec01a805b10fa15dc4168297006627b4286405b806a10ec06484e9105a00e414b803301fe14e402d88770c7222041bc86190f723bea02dc0330c72016c440880d18ee23f409b861881ff00d421d80c909d220b414b8033007203fc24a8a5d10ee18e402d8881101a1d1447e8bf281ff00d421d84e9105a0a5c0198039051221e45098869138e032c313838b07660eac07f886b101a0af40b88b14819300d414480c910ee125443c83fd0bf605d43b085db0ab9063e0ab83dc82eb21e41fe843b01ba21bc3d78709174220b407380ed10d237644ca8b83190a284c292827281db0ff438482750bf6355406581ed03de00ba064c43b0c7206e44408755048a1c8c0198d1f052e2034416837b02e900d621d845701ba063c416857709d2039c43e80350c72220420f83bd10ee17941f68ae10b7a300c3a68a130c4e1b142ad855912e621a41c580ed10d500d621d857710fa13a422b886f0f5e1db43b787710e4e25dc3a78705037221dc24a88791a360ff42fd8ad3006a37c4636855d04da0fac28080c8837318e457083bd1101063e22b8039031e21f4221877103721c1468d841110f20fb424a88768887063c43e80390876115c31c8881077a107c65e8876883f12541de85e50b7a06cc20f842709c6359c51885ba8373063c43e80390876115c3bb87710d621c1420883ed10ee125431c88810372138c27981b30a722fca0dcc039040a185430c837900660be40dd8b8b041a271c0f083b1132a0bec0b08272831f324c0c7843b089614343b8870517420ff443c89ed006606e45fa84050a2e0ecc31441b98eee1ac43b686db12e621bc30b8e45066221ac0dc8e6f10d1063e102843b08ae03742218877089616f42f286390b1e220430b861506f6130c4068171192614fc149842107f2155c033806f0766063c3148b8309fe271c2938cbb1585112e649843b0d8a21ac1028a1310d2271c15e81eb1d461a9c4b986c68887110c2864449942621a2221c49510f2115c21d84430bca16f450984af10d1110e225858f1ace3a0a21dc86d0002044443b43d387a621b40a987eb000210760d1887687a722040a981ab03461fac43c887708ca0fb41e984c303a6096c1098475101a2fcc39080a5077a1d144b185d50a9200cc27481bb10590f4e0d18877035621e423281530fd622041e98dd30baa1c842748963105a0c9c1f2ca310065) (q (ReplayFast.packedGroup 6 0x41a00dc0ab180a006c0df826481fb077c12e40ef92322c7c40040bb88de03e41b2409181de07440278161012204cc1a780ba812303f40484127824e243a073c639113502460b08091193a039c4d641ff85ee367a0e8c1d101ce18640ff81d102c2367c29e823f03ff07441bc8691138607460e881fe847f05844e441ff82c202444d6828505b5058631f80908183205c30e87e48123068c04881ff01fe013c0b0828b10260b1417280e71192180c19881ab0316030446088b90b3614ac46287210bba324c2bb86c11a3600e441941ff82a60584073804f000227420f4c3bf1171058604881a306fa013c0a9878100022722093c1e91189030600088c11276204a048c091050a0e7c16040918346054c0c58091050a0df40d580fd024e03043bd41278122062c142816081fb0a1416e409187420242060c3a1012206ac027823f018209bc1d480fd03fe30044048843076e20bc64988471a9e336c29540fd850a371409382a707be13ac07e828104310ea6027809507520edc69e84e8876f0de44e1825b042630e21d4c3a909d218bc42343a99a7a013a137c2850fce371416d40c1818201543178804818306ac10281ff050a00e4102837d012a03041bb82e50efe0c440658b9681830a1416d81a904de06ac027825509d60a8c1c183d70716270c1d48897018224aa1d4c3ed07c507fe142837d03fd08fe1d080f51196212447681a303560a1448a8153123e0df440382dd012a08fc0ffc2ef071e07fc5f5423f8072119444e84af0622032c11f892c8743068c0a983368123232c048862f119108ee07580fe83a3074400242078c321ee430b829305f212ec5bb8c9309ba189202ec23b00b900ce103803281df03bc01942f984760be207cc23b01f1050611d814082330464019439f8a0600ca1cac23b09d90e36685803287071394019406380c600ca040c08100650ca61948032828f08ec0a3437f847636ca0cec23b03390df65d8803286f31d1401943778af600ca1b8c23b072908ce11d823286db08ec72a43659d0200ca157c23b055d0d7e58b8032866727b401942ef85de00ca160c2c100650cae11d839e84c30984019422b845600ca151c2a300650bde2d88032848f091c01942f3847616ea178c38300650a9e153803283bb08ec0ee40578476015a158c23b0561095e12b803284b3096401942eb8b7200ca12ec25d00650b161b2803283a3074401942ab855600ca15fc37700650a2e1be8032850b0dc4019426f934600ca0ffc1ff09d509b61d285d0829b07ac71982f3057e05346a58c8f0c85053613786e30df2000415e856107fe1e1c310814d0741026e04d8b20824b049402d4043808600ca12fc28507f107e64e183750a7e0a62083c4db08fa1c9436681f90605024e1628107012e11b404987310915094e1d583d683f31c7c3ca871b036a07240478603056e279c32f85970b4e07e20b5c171079500ee01d816a80570534015425184a600ca104c07f0fd9035e44380d7106506ce76f89e482371f94065881e81870de408d80c30065017603783b5028e0172091c04f10ed046e1988379131e00ca034c11b1386138c034411b86ea0942034c3750f72270c02a828b00d2324c05483c880d30dd4145812300aa09b414887fb100206cc092820900d22e9c278406989d21f9c09283750c2e163c4e1805504be01a417b82f10e8a15ac041811b006602540dd82ea85170a2c02a426d887a15d440081b38a820dd402a81b30fce381c13641b38a8201fc3f683750c2e163c4e18055040a334424d89f10352151c3a68977084a24f440385bd0a7e06ca175cbd70fea126c3fe854708ca282a14cc9c30f720a4a136ca0f09e101fe02a807f04da0a2c0c2c3b1030a284a138c45307a1034e34e848680ff01fc400857501a609b613687f081a7015406984950c66201c064c0c91425034e1488e6f051501fe03f87e70a82334424d84a104e20a643f8833701a6185c3f7858f1c621fac152c2db1e1a0e3a14cc0551b960a2e319880684e309b43f88dbd06ea0de41bd87ef0fd600cc3f28d7b09c109b631f805481cf0dfc019407f80aa09b440380e70aee13a4400807f0c7e1fc203fc1931b960ec403f87ef0fd60adc1ea426d8c660152117c24b07ad015602a822f0fd5015602a80918066339c1bf8090845f08bc40081a30ff606ac3fe846503161fd41f6826d0fde015401982710fe218d4403846306660a2c30a86190b1e0e0c3f28d7b0a3a2c02145c4c303a62d0c2e5426d80aa00cc1b68b75012318642d88090845f015401985b504d9015602a81a30ff5015602a818b0fe9015602a855104d9015602a87eb04e21fc414c8635100e20041f6859f03561ff4232806709d21f9c0dd832705ea1d5c3aa86bf0e4611d4261861914960cc45ea405580aa06ac3fe405584e21fc431a880708c601543f281d3136e18543f7827f1002237c2d98429045e18a4312828514f509fe1c38965076d01562378d7b13aa0154400427184fe2004138826d84da1852138c27f100209c41b187ef06ea1fac15b81a30ff6023c1bd87e51af60de4019833103561ff40c587f50b1e16cc2d68429095a15dc3f381b70d1a0b5402686c30ca21c9c23287f319260ff475b85810916052c0b4851484ff09fc1f2827f034606ac3fe818b0fea1fec4e186190fd60dec0e287e51af6) (ReplayFast.packedGroup 6 0xdec76f83d907be0e941258083011604f208dc2970152220c18b81b71266397c1be86c90ca62f1c07bc18b11d9017e07a88cb00be201c054888306a606dc102819502a6128c254849d122a23b448f80af05ea146c49682b7192622d41b1826c80bf03d446580a9110605dc47680f700be24ca07bc60b01a903d631f83a081ab02a4441831902ee23b2064c35709b602bc07b40c7922a031c4658e05066d031e0548883037e182c063880719ea0c8a063c49d0952010448f82f511d9030e14b81b7030103060c4800c816f084c1c640a9816e201c0548511069d02de52880b7012203d442481bb0182232c0d581a3123e062c48a88ed05ea02540528bcd0019030605b80dd03460cda05bc94101ba024407a8849052e030408e8171016e030c49681bb0b3e18e44998319033a23b444e87350622013c4cb84951519030e31c893306ea394416c40b7816e24b46548639126502de04880f5109206ec2cf863912660dd430c80b708fe013a060c00d06e626e43b440b7812a182c30c831909862f5c47640a982a602a400683730c5902a608e80910c7224cc1ba8acb0c2e0a6474782f880bb0b940df81e480830e2409b8139075a0a8c1eb400d8152010414681530fca017441380a9105218d440981ab016e0034404818b102e33440608333195236f414b800b05ca06dc19d80bd856e065a054c0b700ba209c00680a90346062c0a9881d19a21f9400088131952054400540a980ba209c05b800d101202a440b85750952128424d88230fca2074000881303f2002c00d80c9101d02a605b80a9103a35a424a815d01a902a602e8827001a02dc2038cd1101211bc31f881303f20ccc054800b052e06dc103833106c60b9415b81970fca127440f8c97017a284c407830903d6030a05ec49d103e003440480b70b7a0fe42ab83b305060f7407d89fb17f6203c3668b44816f00344048c93104602dc21e881d102e031c0058cf50fca054c06a805d104e02dc40e800d1012324c41180c7001602f421e881707da33d43f2849d103e119472b815314721dbc22b8829077a0d8c1c482e5052e09fc2f283090b7a284c40740c780ba209c05b80bd105202440638153040e18fc62440c7801a20246498823012206ec05b881d087a205c5db87570d620a5c16380bd10521f940008bc710260c440c283da817b324c411805d104e10f440b800d101218d440980bd0016024414b81bb0b3e18cc0a987e5033a00e422e880e817b10f440b8c93104602dc40e800d101233d43f2863302a502de0d18041017a002c64988230946128440b800d0f3a02dc0d1818501a902f624a81a3192601744138091021e20a431f88131892252c3dc819f0a720bca02ec0c71046324c0638823017a002c048800d101218ec31c862f102620a40d5805d02a6068c2ba80c101b206ba063c0c700be205a063c00d018e15040dc40c7801a202405e800b012206ec14b843d102e05f43f28039018e08346698b8b03c2204c18883db18c60492063c00d101202f400580910d521d3c1938639051902f6305800d101229d4411879d017a04940be87e5062e031c08d816f04d214ec362416f801a202453a88230f3a05f43f283170b360b9441886c90c72258c0d18549103a0fb40c588168237023c698874d0eae25dc366816f10620b92063c00d101205f43f283170c1629d441180bd024a166c3ce880f0236031c5848cc70512094a08dca75104600343ce817d016e10f440b40b7901e003440487e5062e20543d1803919ea20740d184950c3a046c05b839082bb1f940068809019218720a8c00d1012205c01c8317011e068c0d5881d103e18740558c970a523a8206ac63f102502f61668812816f02dc65780bd0072078c32686ff02a21a0c63c80d5093e100c06584fc82a302dc05e8caf03c6193437f8457011e00e432986c112c62c2c5488411183a0a7420183eb093e12645f240b788ae00e436586c90d0a1c243298c79082238ec58583f1053a02da063c2e516d60f1c40782b5001a20240f585670fca1e8c0ae88170182125401c8151103a0a3c14e80ab0c72340c58280c702f105763f287a30942126c40e807b103d054640782b5001a20240f587e50c3a3a8c3548495128e0572092c62f1051003600684e880cf037c220400d801a204c31a806710520b3c25187e480cf29d4411800d1026019c31a8829059e1f9440e8a4708ae18e4413849d0626207a033c00d102618d441482cf064900362748a7510460544408839f00b600342bc88170b3e068c40e8ae10e9a25dc566831a80b70a9c1c1400d94ea208c1cf8579102e054440888290756016c092800d03461b1413c881f103a0e0c2cf8066873f29d40a888110c72209c1b1863309ea20a2129c33504a5025e04b85ee86fb0b5c4be81b716c10d960518ae90d961a141d38aab11c50d6605584db06ae11f43bc831486870f0c18a422587160892038c5a907da02ac0e2834300e217c42a68d56868707142d48a3c80f702ac185807a858b02ac1f681c50b52277c2f88e3e85830d643a5428b86b2147a140c805123a211c44d80a5155e1c6c3938d4f09d109be0db817106a60f2a112c2250f19099619f834304bb0244005423f8b5200720efc8050002244a0e8cbcf0eaa1c243a6872707da0ff42328eb702a6102c2908d6c82c311942a54133815e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c39389770c5e062c45c8c9301b206e42de805b09fe064475b88c0837306ac46085a50cb1057e01c80dd0422324c06cc1e103d6221c0af8301035603620dbc0dd037236141b681b713f109ae2cf85c8829b17f40a6411d823a0a4a02cc11d00b1015e08e8056801b0bc400641d383a600320bdc17b001904b6096800c826304c4006412f825e003209ac1350019061e0c3800c8307060c006426989ee0032131c36f001909561b0800c84a70e04006424b86f60032121c373001908fe27c800c80b7189402d42378c52016a116c62700b5089e315805a843f090c02d421d876a016a10dc3b300b5083e1e0805a840f145c02d41f98756016a0f2c3b100b507761dd805a824b0d0409241d98bf6117a03ec1bf00f901b61a0806c8397310428c407b868214ba000c00100f5071e2fd8262818b04442e74093818a024a03cc33f00f107061848390837304441b8401f8616007a014c4d30051030e1a980c2803733d400d41b388ce083a0d7c59504d506861f2800680d70c5c035406586ba01920cfc33506ed03ae18780ea800f001c45f4111800204440034195837e259a08fc00d0c2e0bdc1758b3481130bf404482fe805302940b8812a800f02e408f890f0b3e0f1c1bf863500b6233c0e08123069618fc0c588e10a221fec231802902ee003400382a9136e0b9208fc11f0a221fea08fc90f0c6a016c1e380dd059e02440058463023e06fc31d863f12263b2c00681950d92194c669819d831623820cac2c70692054457141918436016a0c4c49d123106160e3805a8283028c0558141001901ae051806a830317b42f8834102560c7c024821f043a106209fc13f001905e64ac8b810b8505be14b82b70676172c54984930d1a10d436486bd08ed04ee00682bf027505760fe87728213139c00640d5863e0c84113810901a9056643b889101ea25820a8c0a5014621da09ec68f0d8504e612d8614826f029425c410d83960432092c31f1ae208740d04009815611940048b1281ef03dc4dc8125012207640ee412581ee0b6a083c58505e503de07b883d020e0444419410786ea211c07b8447107903de198809101ee211c2d18107024a20cc1b9835d03560034172883f09b6180c30887950e3e14ac08d41258002046e0a987e6820f396407bc3751066000428887e681b7071411f40d588361ada05dc4df001902de2bf8baa816b3b1c00640a987120de405b84090c31018e06d832c80bf0a9c1c483de80b702a4441805b00be0c2c403806309462452031c05b0152220c02f830b100e0c2442483071196018c499815311ea15dc24e84e908ae24b448f83bd07da22aa031c6390152220c02d805f0616054c403405f8152220c02f8915016a128c24a8807123e18e449980bb066203d403140bb80b6032c0548883017600340b880a3039d02ee31f80ba816b017c0d18914811706fc716405f8116201c02f815281430afc006405f8c72022c4038933128202a4441805b056a12a424e88ed123e115c050800d046e05d402f40a188ca02a4441837b0c32130c0c88dcf125a0fb41a68e5709d22122045c0a91106016c15a80010156232c05a800d014218e4499808b06f6185c47686190b1e064417b8dcf125a0fb40e2851d05a5028605a800d0002232c05081b312650286054888300b60a7c18a80a10aee15e449688ed0b360fb428e40a180b602a4441829f062a1b244b186c31092028449681bf179e03da050c84912e6016c054888319260284065822c816b000446580a9110602ac02d80b5125a15dc42480d5053e136c18a86cb0d92194464987230ca61e540f58b53123e126c4768ea30bbe004a06ac93301aa0cca05ac001119602a444180ab016a1b2c364865112c61e543918001119602a444180ab023624cc045810717a223b208dc0a911060a7c2cd8158820f232c47a83bd15c102d6054888300b60ad44b080b515d22b9c14f833d109206a44998081116903e60f580b081eb0d1c1a980f90019017e02188b480b7017c499863900b5022e305831880bf017c424889d0116201c0018e048117227402f80a91092220c06e80f5001a028c0458107066e232c1c48022811731f4496889d00be02a4424805b110618fc270808a820f016c0318389128103d644e805f1092016c1fd89408117232c0c988b480b7017c424889d0152220c46d87e100b622d40458933053e15dc0d18579137e24b448a88ed00060fb440382c501560ca4083800c8117227402f88490742232c00188070152220c1fd800d014610bc1c4805b116a0adc2bb839480b7017c424889d00b6064c07a405b926626fc499805f1092227405488830006201c2bb805b034615e4496891500e223b202fc89d0116017c0548883023624cc14f89bf065200340d18915015e136c09288b51b8e0e9419a8089147d0496054888302a606ac403891f062e11942e5411b8116017c06380f58742232a063c389026e095430c408b80be02a44418639126618fc465832907120104199800d00c635ec063892c80bf046c40380f51196022c02f800d0152220c2518639122a24cc1bd86170952127430c88ed123e064423285ad125a0fb472b411b8116017c00680f5119602a4441863912660dec07c80bb0c2e02ac30c80c7032216b4496408b8152220c0a9880701ea017c00681a3122a02ac46581890236) (ReplayFast.packedGroup 6 0xbbc0bd818704c208ba0aec3d707b20a8c2754147831a3422022c15f034e06ac0a9818b19a205740db8143118a069c022892b0122057c42181531002068c48781ab1232225c188862f03660f5c1ec8147049e055411341b7828623140d38045125602442d181531002068c48781ab12320cc41ae8243115e180c49d41b3871607e400b88ae834f01140bec639125505d6156807482bf011449583cd088e057a0b1c4a111cd057e022892b028623141ae88af0c06090c19880910b46243c26d86110f2a1c7c31c8045125606ac0a989190a5620020a6c2f90239038e1ba840102a6038a0a5c1cd00b501160a188c506ea01140484143878e18fc093c1530346049a09fc4c3027d04d610f823680b3016412c4133872e0e646a484168263128c489412f83ca08b208ac1e507b901b61cd806d07ea0492087c3ed19d104260fc8236820f0fb409940ff8182090c1ef4075843a086c03a40f18b06016a076c1e5046d03ae172833b0015038e62689a081c307140578ab506a628d206ec24b0212186a06bc18307bd0346125823f0c3500de4448036818b06fc5338d24801f16f42e281dd0459001e01b88c9001e111c0034037806e003c0878006806f003c00380c5106600dc44384a301a222e40d1849501ae33440fe800481af003c00384951182115c3f880391926346c38089771d562faa068c00f0942001a01bc00f000e076c06888c5006e002c04880c5046620cc2cf832b05c608ec07f8bc70d521d3c2a483e70d561dc435786850072003c00384950346230422b80cb0bca03c42de809500b608b4240816281a300dc00580ff018a20cc0078007094212540f4403785c60314419800f000e360c01b88c5094212542518c93117223046b787f0806f003c003803709461fc201bc00f000e031441984a105c6360c06e81a3092a0d94182800d006d033e1348618818b003c00384a3092a3be4274800f000e068c25187f1092a230425088b9116e1eec44380eb018a03b41c586d7065e2b5c00582bd06d20912062c237034e08b201bc00f000e18640ff8616801f003c63f40318072050c554400f819e20cc007886d116e06fc06287f101a2035c07080e3119210f445c83ed1472115c3818411006200dc5e887570eaa1afc3918ab70366127446084651cae11d40068263099e167c1958477113d038e31c80d081c303143f88541019e1b9206bc0c50fe212a419880d1018a1fc40678833001e21b445c863907da232472b8465093a2302068c0c502a61fc2062c0cf1066003c4368cf51172062c0678833001e21b40df80ab062e03442cd88c904f6227c15b82d30d961c8c062859f19ea22dc3dd8c1b07ee12cc06b80e10ba61bea070c0ab02ea2d4c00688a081af10f445c40d1801e21b40678833037e03444648547018b0c5c05587570eaa1b3439180c50c32130c56f40d1801e21b40678833062e02ac0df863901ae23045ac800f10da0adc15a889f01a2221a06bc0cf1066003c4368317015606fc0ca82d70a8e1d54391860f16a50346317819103ba08da067c0cf093a035c05c88c50af222e41f6800f10da1fc449a80ab01a2167c0e2851d15cd0346007886d0af222e405c88c501a218e446484e9019e035c31980e10c2e118417b820701190386198800d062a1de455b40d18356033e06b8579117202e4462800f10da1eec46081610fe203841c9406783a20ff42e48a211db2033c06881ef08b6019a070c5791172003c43687bb01ae02e4462816101c61fc206bc579117202e44628205110e03843f880d702fa2324071c15309d2115c18940e1817223142bc88b9001e21b405580e11182175427440e1801e21b40558537017223140d58639119213a4071848f05fe06ac31c88c903ba038444f40e388de003c436823700b602340ee820f080a1084213889f0c2a185c08e84e10019038605c88c5001e21b423781ab09d2294c27080e113fa124410384610c2a185c11c800d08420472070c48f19020232007c00f0c6101163dc81070c2d003e08a800f128a20ca007c11501fe0384007840701220d3c45b87bb040a0cac09788c1054a221c07580e303d6032c098820b008a08ca098c1eb0d4e1abc4b9872712ee1a14176814d1325045608a812f8936003a08ac0e1001e03fc04888c108ca18e446482530af220cc2ba88c50b3e2e645048bdc81c7221c075811481c3062c007c0e101c6003c0de40e381c211bc4d68bdf05be0d3c62680e2811b016c12f8236808b038c4d6400f81c20d3c237800f011a038a007c20501c222e407f8091069e23242d181ab118212bc443838f19ca07541988045001d038e62486190f72373c0848c1081c303fc45c8091118a167c1f68ae101b21d5c3aa88c10d9a1c8c07081ab1ba611f455a86390be2130c4648d1d0c31038607f80a5012a06ac31c88c918920b7206cc59f15c21d5438483ed07fa175413580e1081902362a98c4d05bd01160c580ff01221e5438f87990d621e3c4bb8727117215dc419832b0c5e057c0d588c10b4a11941fe83b9091631b40a580e30395003e06c846f040a0abc195860b01ba22dc317818b117200e40db800b1926057c07582db05be06ac46085a5071e2fac23281fb008a31341b3812f026204d4301861109ae06e43808d1b08a20234007821f00e906e61fe872712ee31b40ec40d981ba)) (q (ReplayFast.packedGroup 6 0x9841ef4005800a231431f8127000b001401384e900820be40268029121e125401088970c6603b4097827300de1012010c04510fa008c1b188af056e01340108801049605c40518029121e125448c803706160a6a011c005009a008c022887d056a013401088010052243c01b802700820be430c87b9098609a402b84288053013401b804100420014274802708de02041258363115e00a444b863301da04bc2bc8049080900a6022887d056e134c40081710156235418580ef062a18cc0e7802916262b7424d86c30d96160c33f88e70db6195c1168d8907160602040c04d000a008c02680211002011443e80ab006e009c02082f9000a13a446a87d5061603bc18a849b0d861b2c4738723183618cc30c87b9098610a404f847d084615f42c183e900ee129c45781b103da066a026c03700820084400800509d2009c2c783c7008a21f404788d50faa15e40d588e7123205041fe81a3121e0d0c2328897032610bc457824b056e024c0408605010e0b540e181b10c9a02a4283804d08b206bc2f9404d89b201341f4843108aa1c7c21b40a988ca034a043c4650279020607681e500f7093c10f850e806f009c02082f9078e011443e80eb06a600dc11f81d30852160c319807783f208b201fc0ab007d0106010800509d2009c022887d07120bdc175835f08520e2c4ad80a9023e1864487811709760104457833d00ee008e44b8633004501de400804510fa0c2c5c2838501dd01061c48081048e1e92010c00509d2009c022887d0946054c001803b093a12a44878897115e2464473863307fa00840c2824b09a6340401484ff01e10086002838903090016421804510fa0104400831700422d1c00280270b1e0f1c14b807700f6225c043890f0942239c5e3814101e5021e14b804510fa0c5c46a87d501562a1436586c90d0a1c8c3298bc918362f1c38980b111ce078424d8dc7123222bc232816e80f701dc4218021052e0104400804510fa2d1c002807b017a243c043824a817b210c14b804510fa20045a3807b121e033c043c04510fa09bc0b1407b808a21f415a884310020c5c055819716ae239c0f5843c80ef210c010829700822004022887d168e001403b88970356068c0c58dbd121e239c05e88ae80ef210c010829700822004022887d168e001403b8401049605dc0b14077808a21f415a88431002243c0cb80738316239a031c5bd025d0106022887d00422d1c002849d0946054c48c890f0082225c2548cd100e6018c12583630a360adc457407381f6120a031c041112e054c1ec863303c901064218021008a128c487849d1232054c43e8b47000a0ad45a283090a361b0c125818312e608941ec40219086011443e804110020c5c1c4802705ee0bac214895b022e243c00286190152047c26184bb15ba19fc01083af017e239c03188970c6603b2031c04510fa104c0774041808a001402082cb008a21f40208897056a0e2401382f705d610a44ad890f093a02a408f8d8d123100161988843008a21f400283170596200402080eb0292371a002c3311086009c1e3804510fa001424e880100c603ac07a82f9168e0d4c14b80370156130c11f84291c1e161c354883b178e225c47380f90879018e1988027008a21f41bc82eb08521864054811f09760cf41728633021100161988027078e011443e87d5123201cc07580f505f20d4c01b846f098608fc21485871076018c44b80051002045c01fc03f16a500160c184d107b209dc1588087020204b411a800480e70cc4013804510fa0de4175842912b61864054811f121e12f4057833d184a0b943928a830d9a196c44b8ae70672010c5b74027804e109c21086170c2a092c03984a3023a054a039c04510fa391445780270c2a130c30b824b06f20cec2138421011e20040518073121e04740c588e702ee210c27481ab12320d0c5a983fd19fe225c38d84ff02d203b2039c801008a21f472288af056e009c30a84c30c2e092c1bc833b02e6015e0b18171008a21f40518379084e05dc22b884309d2125448c863300ae2c0c1858897025e03b42de84ff0ed61d042934057923202fc065889703ca03b417d8273042e063a013c0dd0852009c0d2890e804f037421480270c6601ca013c027112e011443e80dd0852034472288af067a0adc057812f01da1ee430a84ff0712130c10980571b1a2b7448c8743093a126c40088e702e2115c293405788de011443e805710862d1c18b851b0312200202bc4e9000615e41fc80498522123c503402781ba10a40688e45115e009c3dc86150712130c1098029808a21f419e82b7015e23543ea80571b1a396c48c86c30d961b2424e86db0d0a195c391880102e200840148bdd1e5a012c024818105d204cc18e81b10ce9015e171804510fa0c2c165880109d212a424e808d11ce246427f83fd1a01009e30b83891c8a22bc1cd8605008a21f4068833d056e02bc21588d50faa18cc10981b71cb61b0c36586db14d635c403d82c3044213ec09281c300ee009c02b864b07ce0fbc21f81f711cd06de022887d061604e60a9880081bb04e4319861701ba011443e8d67121e02bc0db8897056a04e419883890c2a12ec046823700b613a41c58b4705962e1428d80bf09de124448c41b7836e287407641b78c6604e20d9c2ef082a05720d3c18707bd02260f2808882bf) (ReplayFast.packedGroup 6 0xc600b8075028e087423c81ab0af2068c05080ff002a002c485807111c5005e0fc82e504ca180c03a8147043a11e40d585790346005c018800b024602440a984db042a1fd2018c1531af61ff43fd87f51dce1fb200bc0a101fe0e8c00540138012007410f8479002e004c08a4017802e002403d801c802f00c410f81910012007423c800503f201d417286030092005c0a3807380e601f60d1857900fa013c6d5407d8516090c005830b00e2222a039cd95034615e407f804f00470b044714017803a07e41728049000a00c40048023002b07e4172838b034615e400b8891024600540e28b8115d9005e301828b002e0f6c13f888a8047087c23c8191034615e4485802311c5012600e81f905ca180c03a8031032200240028049028e0cc414280a10016365418581a31122166c49d4049803a01d4018819100120014013c04903f20b943018075031a0e2c0d1809104ca166c0a3800b014210e4013893b0da22b5c44840499126068c2bc80911216051c471800b07da0d640504031843e002400e8049000a002400e821f00e600c42d4819100fa054c3fe87ed034615e43fd87f5007f00fc274407d803a002410f81f905ca00c423c800502a6068c2bc87fb0fea008e13f800b004603fa039c1e50026143a018c005003a087c0188049849e143a018c0910016087c23c838305ca01d40a380a102a61fcc3cf81a30af21fec08387f4804f0cfc30189470dba1e444be83210c2202540818121098604ea00ac38b03f208c456b40098346009c00280090122013c07b8153035606ec2cf818b002a008c3fa88e317ee14aa004c0270012244c0a98015805a0082004c0090016009c00280150062036c41e4031806201aa00ac0270016002400285a9038a03240f840098016009c00e80050012211c48981bf015e005444d81e50356057448e811906061b2c3918aaf010500564238005002a00de00d8cf5176900560028847004e02bc57486c912c6194c36189730fba0074402804305ca0cf400a8407087a321c03e4015908e0c2400288eb093a3b9c48e4009801600740028357001200dc41a87a7107a20bc3e384db015e07940d5815d107e0cd417282b70c0625fc00a893b16dd00de0058357037e00dc18b815105ae00c636586c90d0a258c18b81bf06ae166c018854f1692307462784cd0356242c0c587c911c200e404b84a4806f07c4018c1bf0b360322004c00b06ae007400282b5006220d43d3883d0f8e136c05780150fce0c2c0048079107e01241724015815e136c047804305ca180c4bf89e7036a07243c7879512ee1d4471a83f30ad2005432f4031801600141ab86490de9009e0d1801d0062009c163824301120f6a013c00b004e001401b8073108e20f4038818b106d01ce01b800b004e001418b807312260a5c6998039033901ce0058037004e001467a80730107062c4754073862e00140e283550b52065454240378016009c00f81f10236062c00e8005009a0b9401b81530fe900de30182b70b520d5404783270e9a1d5c3a886cd0f2a384c34586108063009c00e8005006e013c12180c101ee054c0d580ff009a0f640dd859f052e0b941c580750316020c018802111d60c441864031852e167c0dd803106220c3400b88e280631ff43fa82f50062025409f403780160014013803700e6211c48980ab183e2ba2039c00b006e0c2c15a8005004e07142d48967131900de0058027003a001401b884712260c24663804d087a0b9413f88ea806f062c00285a900160d5400e8087093a01341728cd100e616a4045883f0ad200dc13f408b8b520d540454087856a1f9c3fd87f506120fb40624027803a030405080268103010444d4073811620f202bc1ed094d01160e281128047136c16085ed004500fe2e482e7144100de1f68465011e2bd46748545059218346a1403188ca008e2d4810e803f054c010401d82a6001c00f801d0346077a010c0551009007e0888054803b18ec0034005806e015c002401383ca2bec2754005803a004c010804510fa0014495808f034615e448788e709d2136c0578023035624641fe8cff09fe03b200ec8970042011443e800512561f540d1890f09b606ac48c803f0271004e421804510fa0204010804510fa068c48780051256004c5a385a30039004e00980230346243c0d5891908ca0084022887d015e001449584db06ae06cc19a85cb115d004e00f8013121d007e25188010942011443e8005112e0084495801f0d961a1405182cb1086239c01c8b2500e5004e0c5804510fa225c010800512560d5c1658e5b0ca21e5436486530d961c8c34280af09b6210c46a88e716a6246424e8801007200c4211809b18ba004c24f85df042101ce1268918809306440844021806e015c010807300910086002892b0c72210c010804510fa020618b81388043015c01b8049004201ce011806f818207941ee813508f100860938021008a21f45a38843009a0a5c4578a930d92194c0a98801178e01ca024c04900af00140fa4049912e012401b81a31002011443e8005125600841aa890f022223143ea804d115e00040d58918809b03040fc825507b1012601b8152808302840af4037800a05f2010c005125618e401040298142060c013c3df07b2087413040218042008e0a188c4804302840ae8005125618bc05080c1043a))) (q (q (ReplayFast.packedGroup 6 0xac0a740138002171415e86050bf21b6c4bb879b00260c84332862308ce04141ff83450a1500563198000802718146254011800201b4002400f849602ea001c0531115000600186390001000e001800f0121000e00280030026220400780150002128c4028011037e005c0b880a3094223ac01c816b157e0cc419e828905ca07e41eb40178006004c4408015094620140028001001e004418b81bf11b21f741e38081056a12844758039002e02640538019123a032c0e081e30c8e1b84042867d0cfe1a0c4b989470ca60cbc4c18bc706b60a741cc4019892a000a00bc80511d600e4002869f01960132008c4a3100a023c46c87dd0022211c0b880a3054e13a424a84a1123a23ac1fe8457002e226c0f283d70662046415b80930032007426384d500461d8c3ad87610d9a1d3c38483031862346c13a81b501be009c07284a7005e181c2df82230ced008e1fe80630ab9007615b83fd014605c4047801d039206d406f86430cce1a840a287630eb61d84349874f004e1c24095854504ea014200ec08f05aa1b0c364897712c615742e9854680332c0c17082d0802f056c10083310cc1004e00780330029000e00780150002001400980171226000c00c89128037211c402889b003610f200cc02d1009000e44080af00860b940018847037e0c0c3658723156e12a44754003867a0adc26980af11b21f741538003095223ac55b8dd7185e1c943908025035207240da869312c60864274820315c2163c2ce859104ae13ec0238128802f003c00a84b10712185c17b86190bd612ec0464013801e0054002800b0026005c4898081005200dc4024017801e005405083790f7202d430c4013802a003c009801181420044423401381420034008c2a70031003e25880050002005400e800f0026004410280170c722014668802d0942013a00bc0050002005400e800f002600441218089079e06b400b401181ee00ec07b8023002e00c40088639113607946cb40318c722362008c5790092013c24a8639057a17f43ee88eb123a032c1fe867100ae024c00882710061015e2c0875d18d9012631c802c804703dc1218023055a11e403a817b07b100ee17281f900c9008e121801987ae0f7c0c3807480270054007837501120074000800500d2004c1028019004612846684019835a0f3a009c015001e10cc07b400f803a005400080050016003c0098d650d0e1d5c3588017062e0e8c15082e503c2371c07340178c722012009c00f0016007400280131aca1a1c3ab86cd00d60822009c015001e0814005801d000a092c30b80130b1e04bc03b822d087203ac0248e1d138e1fb2007c001001e39640058005001e35943ab86cd002a00743f381c50032004c1258363002d0066005812f00ee1d4c07585e8801f001400581c5011e007400a8001003200ec1a98d650e9a1d5c4bb86cd0c72201405184e105ae0b9414a8dc7001e05b201dc00b0af235943aa870900760b941d1863909c2201447580e90156115c68d8913009b125448e403b83f2095403b823707b20f5c0ab81548033002c00e8015078e000400285790076006403f8193002d00fe27082e4803335943aa8709050e023c3a6897700321d5c366872706a60714026803f00b6125402b87ed1126050400883fd05aa31b41388b2705720aec2534057811e35943a6897700321d5c3668353038a0ad44c582d5061602b404e87fd07fa071c5698c6d04e2015a02dcd7b0ff636ac0ac404d8fea222c051830b0e1d00ee00a824b002608b410e807508f2069a00ec1d7007603dc0028001002a12a401d801d009a016c31c845709461274027891d09a60d3202dc18304860f640ba83de809b18e4475401d807600541ba89c30002004c00e403b83ae00ea01fc1c509a603842f88d6c8077002c2548001000a35943aa8723007e18e401d88eb156e04c201dc4a919a20054005803f000a35943a887550e121d34047800300760b9421c84e10b0202bc04e804d000a25dc00c84a90002128c470849d1a5e0ff433c81c70ce2129201fc00509520054000803f1cb2000c073805b094618e4489405b811e35943a689770032167c31c88eb11b2019c24e891c807f005401f8cd0809b128c448404980160e2c0fc80eb1c1100fe0c1824b07b205d406b403186a2129a013c5910b3a12cc24c8e7a801b003430b8b390c31008e3dc8617029a186200ac015000d0076116805b093a02ca00ac63f00030074000801502a601540118388802b007401380150459009e00e8075031a0f7c15580010c32052c009c6170f72004a011c01d00020dd40058363000a092c00bc2e501461382009c58305e5002672287b905e50006002801d0012004c0d18579122606ac475891d000201bc00184e919b22012000c017035615e447581a31226081444d800102a60a02000c1ab123a068c48987dd018201341ec82e50662090c0a9800b0002201200bc1ab123a15e447581a312261f7410281e5043a226c0a98479100a0a040b080ff001500561ec83d702fe0552009c009000a007400980ed046e06ac0fc821d00ea0b9423c81470c06099400a8017004601cc04840238356166c0d18d951b5601f449d80a0802f06ac0a985790b36068c3fe87fb0fea00fc3f6401583f20b9430181ab0af2068c00b8031004e0054011890a804f005c03a81ab004d) (ReplayFast.packedGroup 5 0x17436186cb0d92195c4b185470012000431a800704ba001419e82c7014a08142c7802d0712186c22284c304b6321c009801707120bbc1bc8be6802f000431a8007001205940bf84eb031a04ac1308059008e08ac07e4013811e0adc000860518761b6c4b9833d001205e454582b3153600d40f180b6801f001400784db0026002c057859b00f1004e0048090801f000430280050c6a001c0048021014a0974047833d056e316436186cb0d9225cc36d8c3b0e46258c00b802d003e130c5a9802302f200d454582670332003c009801c801f00142ce8591001d008e1c482ef00be20ba007c2b7067a00043028009073605e401a8267001d007e00480010c6a0f94003401d83e6072471540178012000431a800704ba0cf462c86c912c61b2c32b80a5000a05940bf84eb031a09840168389002e130c109812b008e007402c82510b1e06a42a3401d800218d40038009071209f40ae4017800218d4003800907ca00b2009c0010736001457080128023028405d400d801a211a007c19901a90026000862f000a002414b81bb002a0044007800b0356054c01081a3009e005c01c83270eae1ac410681e1003a2fac44d401d801e002c00a80010c6a00740034017802a005c0008635000e003c011800a801f00540d180150012007c0028011000218d4003801500120a5c00b859f11d61f0446688e11116003c0a9807f00d606ac36186cb1b7a1c8c1728137092500460008635000e00540048297000a06ec00b859f0022054c01081a30622013c18680228023005400581a3002a0024008801f804a180400f4025802a00240078177003d004600a8009002e23ac3e088cd11c2003c05780108013000431780150346001400480f7000218d4003801509d2054c01081ab009e009406c801d1239009600480010c6a001c00a8017004723ac00ec0e3001d0026000862f001200540d14009802e002c002801d002a00244898847004a23aa004c0010c6a001c00b8005001e06ac0a9802300aa35ec00484e9107a01144784009800a07140008635000e167c2a384e10e9a0b944bb8e4506c6002456685871076224a011c83711c2222c0578193007d0076002800b038a005c2cf8015003a008c4898847004b0e1c3a6897709d20004566881a8047001415a800f06a60dac185801e801f000431a800f000d007615a88eb11c2054c02a8547061602ac50b40198c5e000200bc01503150046002859f03760d4c14b8d870d760904025823d178a030c36f800106122d1415a8b571b5a031436186c903ce078c4b9865312c62c2c2cc801104521ad435b86b30cc6191c030841b073a00f4066810b02ce)) (q (ReplayFast.packedGroup 2 0x211c06389c6801f024405080c10082004c4e387e6801b054c00c8009000218d4003800f0142003405d8080801b008400480010c6a001c12e800f0182028400282e30026003467a8011003623aa009c2a707bd003e00480010c6a001c007833507060574124819e801f0064172800f000a0024010825d037e) (q (ReplayFast.packedGroup 1 0x431a80070012001400680910016054c00c8021062e003c008800303660e24016400380160084055830b000606ac27485d51b290046048800b062e) (ReplayFast.packedGroup 0 0xb9002a002400081a30c6a001c0018019122606841bc810c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h56 h58 h64 h66 h73 h92 h113 h120 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z966,Z1788,(R Z3024 u60 60)⟩,⟨⟨(R u71 Z362 71),Z4032,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R (R Z2168 u105 105) u122 122),Z3434⟩,⟨⟨(R Z593 u92 92),Z4123,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2383,Z3652⟩,⟨Z795,Z1545,(R Z2722 u49 49),Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3973,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R u101 Z1892 101),Z3231⟩,⟨⟨Z451,Z4051,Z451,Z451⟩,Z1209,(R u124 (R u108 Z2263 108) 124),Z3500⟩,⟨⟨Z659,Z4147,Z659,Z659⟩,Z1470,Z2437,Z3712⟩,⟨(R u113 (R u65 Z847 65) 113),Z1577,(R u56 Z2767 56),Z3896⟩⟩,⟨⟨⟨Z184,Z3992,Z184,Z184⟩,Z1102,(R u37 (R u7 Z1962 7) 37),Z3318⟩,⟨⟨Z494,Z4071,Z494,Z494⟩,(R u57 Z1251 57),(R (R Z2325 u105 105) u125 125),Z3543⟩,⟨Z705,Z1508,Z2541,Z3758⟩,⟨Z880,Z1597,(R u56 Z2808 56),Z3915⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),(R Z2058 u120 120),Z3352⟩,⟨⟨Z548,Z4105,Z548,Z548⟩,(R (R Z1339 u89 89) u122 122),Z2358,Z3601⟩,⟨(R u71 Z749 71),Z1529,(R (R Z2618 u49 49) u52 52),Z3791⟩,⟨Z917,(R u37 (R u1 Z1666 1) 37),(R u56 Z2875 56),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,Z987,Z1822,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z368 71),Z4036,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,(R Z2193 u44 44),Z3443⟩,⟨⟨Z609,Z4131,Z609,Z609⟩,Z1396,Z2401,Z3658⟩,⟨Z800,Z1551,(R u113 (R u101 Z2738 101) 113),Z3861⟩⟩,⟨⟨⟨Z153,Z3979,Z153,Z153⟩,(R Z1049 u5 5),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,Z1220,(R u124 (R u108 Z2269 108) 124),Z3509⟩,⟨⟨Z677,Z4153,Z677,Z677⟩,(R (R Z1496 u89 89) u125 125),(R u108 Z2462 108),Z3718⟩,⟨Z864,Z1582,Z2771,Z3900⟩⟩,⟨⟨⟨Z261,Z3998,Z261,Z261⟩,Z1112,(R u101 (R u71 Z1988 71) 101),Z3324⟩,⟨⟨Z500,Z4077,Z500,Z500⟩,Z1291,Z2335,Z3568⟩,⟨(R u7 Z722 7),Z1512,(R (R Z2564 u49 49) u52 52),Z3763⟩,⟨Z884,(R u64 Z1610 64),Z2843,Z3921⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4017,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1143 7),(R u57 Z2074 57),Z3382⟩,⟨⟨Z560,Z4109,Z560,Z560⟩,Z1358,Z2366,Z3614⟩,⟨Z764,Z1533,(R u116 Z2626 116),Z3806⟩,⟨Z924,Z1723,(R u57 Z2921 57),Z3941⟩⟩⟩,⟨⟨⟨⟨Z61,Z3964,Z61,Z61⟩,(R Z995 u52 52),(R (R Z1844 u44 44) u52 52),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z405 1),Z4041,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u56 Z1191 56),(R (R Z2222 u105 105) u123 123),Z3456⟩,⟨⟨(R Z625 u5 5),Z4135,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1402,Z2411,Z3665⟩,⟨Z807,Z1556,(R u56 Z2754 56),Z3874⟩⟩,⟨⟨⟨Z157,Z3983,Z157,Z157⟩,Z1056,(R u37 Z1910 37),(R u64 Z3268 64)⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,(R Z1231 u120 120),(R u37 Z2281 37),Z3515⟩,⟨⟨Z695,Z4161,Z695,Z695⟩,Z1500,(R Z2485 u128 128),Z3724⟩,⟨Z869,Z1586,Z2788,Z3904⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4002,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1122,Z2011,Z3333⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,(R Z1311 u58 58),Z2341,Z3574⟩,⟨(R u71 Z733 71),Z1516,(R u116 (R u113 Z2568 113) 116),Z3778⟩,⟨Z895,Z1634,(R Z2855 u120 120),Z3925⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4022,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1151,Z2122,Z3388⟩,⟨⟨(R Z570 u44 44),Z4115,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1364,Z2371,Z3619⟩,⟨Z771,Z1537,(R u124 (R u116 Z2681 116) 124),Z3828⟩,⟨Z938,Z1728,(R u57 Z2928 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3969,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1017 u92 92),(R u37 Z1880 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z443,Z4045,Z443,Z443⟩,(R u56 Z1197 56),(R u124 (R u108 Z2255 108) 124),Z3477⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4141,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1411,Z2427,Z3674⟩,⟨(R u1 Z823 1),Z1565,Z2760,Z3879⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,(R Z1075 u69 69),(R u101 Z1934 101),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4067,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u57 Z1244 57),Z2299,Z3528⟩,⟨Z700,Z1504,(R u121 (R u113 Z2525 113) 121),Z3753⟩,⟨Z876,Z1591,Z2799,Z3908⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4007,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1126,Z2029,Z3338⟩,⟨⟨(R Z541 u73 73),Z4099,(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R Z1335 u89 89) u92 92),Z2347,Z3579⟩,⟨(R u71 Z742 71),Z1520,Z2611,Z3784⟩,⟨Z905,(R (R Z1655 u92 92) u128 128),(R u64 (R u56 Z2867 56) 64),Z3929⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4026,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),(R (R Z2141 u44 44) u58 58),Z3410⟩,⟨⟨Z577,Z4119,Z577,Z577⟩,Z1384,Z2375,Z3644⟩,⟨Z782,Z1541,(R u124 (R u116 Z2693 116) 124),Z3833⟩,⟨Z952,Z1735,(R u57 Z3012 57),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z1791,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z363 71),Z4033,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),Z2170,Z3436⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,(R (R Z1392 u92 92) u123 123),Z2388,Z3653⟩,⟨Z796,Z1546,(R u101 Z2729 101),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3974,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1038,(R u101 Z1895 101),Z3237⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,Z1210,(R u124 (R u108 Z2265 108) 124),Z3501⟩,⟨⟨Z670,Z4148,Z670,Z670⟩,Z1472,Z2439,Z3713⟩,⟨(R u65 Z849 65),Z1579,(R u56 Z2768 56),Z3897⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3993,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1103,(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,(R u57 Z1253 57),Z2329,Z3563⟩,⟨(R u7 Z710 7),Z1509,Z2560,Z3759⟩,⟨Z881,Z1598,(R u56 Z2810 56),Z3916⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1137 7),(R Z2060 u120 120),Z3353⟩,⟨⟨Z549,Z4106,Z549,Z549⟩,Z1341,Z2361,Z3608⟩,⟨(R u71 Z751 71),Z1530,(R Z2619 u52 52),Z3792⟩,⟨Z919,(R u37 (R u1 Z1672 1) 37),(R u64 (R u56 Z2879 56) 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3961,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z992 u52 52),(R (R Z1839 u44 44) u52 52),Z3158⟩,⟨⟨(R u71 Z370 71),Z4038,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1183,(R Z2194 u44 44),Z3445⟩,⟨⟨Z612,Z4132,Z612,Z612⟩,Z1397,Z2404,Z3660⟩,⟨Z801,Z1553,(R u101 Z2742 101),Z3866⟩⟩,⟨⟨⟨Z154,Z3980,Z154,Z154⟩,Z1050,Z1905,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z456,Z4057,Z456,Z456⟩,Z1222,(R u108 Z2271 108),Z3510⟩,⟨⟨Z678,Z4156,Z678,Z678⟩,(R Z1497 u125 125),(R u108 Z2466 108),Z3719⟩,⟨Z865,Z1583,Z2772,Z3901⟩⟩,⟨⟨⟨Z264,Z3999,Z264,Z264⟩,Z1114,(R u101 (R u71 Z1997 71) 101),Z3325⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,Z1300,Z2336,Z3569⟩,⟨(R u7 Z723 7),Z1513,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3764⟩,⟨Z885,(R u64 Z1615 64),Z2847,Z3922⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4018,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u57 Z2076 57),Z3384⟩,⟨⟨Z563,Z4112,Z563,Z563⟩,Z1361,Z2367,Z3615⟩,⟨Z765,Z1534,(R u116 Z2627 116),Z3823⟩,⟨Z926,Z1724,(R u57 Z2922 57),Z3942⟩⟩⟩,⟨⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R Z996 u52 52),(R u116 (R u108 Z1852 108) 116),Z3204⟩,⟨⟨Z410,Z4042,Z410,Z410⟩,Z1193,(R u108 Z2250 108),Z3458⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,Z1405,Z2414,Z3666⟩,⟨Z810,Z1558,(R u56 Z2755 56),Z3875⟩⟩,⟨⟨⟨Z158,Z3984,Z158,Z158⟩,Z1058,(R u37 Z1912 37),(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,(R Z1234 u120 120),(R u37 Z2285 37),Z3519⟩,⟨⟨Z696,Z4167,Z696,Z696⟩,Z1501,(R u121 (R u113 Z2516 113) 121),Z3733⟩,⟨Z871,Z1588,Z2796,Z3905⟩⟩,⟨⟨⟨Z287,Z4003,Z287,Z287⟩,Z1123,Z2022,Z3335⟩,⟨⟨Z519,Z4089,Z519,Z519⟩,(R Z1312 u58 58),Z2342,Z3575⟩,⟨(R u71 Z736 71),Z1517,(R u116 (R u113 Z2571 113) 116),Z3780⟩,⟨Z897,Z1635,(R u64 (R u56 Z2861 56) 64),Z3926⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4023,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),Z2124,Z3390⟩,⟨⟨(R Z571 u44 44),Z4116,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1365,Z2372,Z3620⟩,⟨Z775,Z1538,(R u124 (R u116 Z2682 116) 124),Z3829⟩,⟨Z940,Z1729,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3970,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u37 (R Z1888 u5 5) 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z444,Z4048,Z444,Z444⟩,(R u56 Z1200 56),(R u124 (R u108 Z2257 108) 124),Z3479⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4142,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1447,Z2430,Z3707⟩,⟨(R Z833 u49 49),Z1566,(R u56 Z2764 56),Z3880⟩⟩,⟨⟨⟨Z162,Z3989,Z162,Z162⟩,Z1076,(R u101 Z1939 101),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4068,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3530⟩,⟨Z701,Z1505,(R u121 (R u113 Z2529 113) 121),Z3754⟩,⟨Z877,Z1592,(R Z2802 u120 120),Z3909⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4008,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1127,(R u56 Z2030 56),Z3339⟩,⟨⟨(R Z545 u73 73),Z4101,(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2348,Z3589⟩,⟨(R u71 Z745 71),Z1524,Z2613,Z3786⟩,⟨Z908,(R Z1656 u128 128),(R u64 (R u56 Z2868 56) 64),Z3930⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4027,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),(R Z2142 u58 58),Z3427⟩,⟨⟨(R u108 Z579 108),Z4120,(R u108 Z579 108),(R u108 Z579 108)⟩,(R (R Z1388 u89 89) u92 92),Z2377,Z3645⟩,⟨Z787,Z1542,(R (R u116 Z2696 116) u120 120),Z3835⟩,⟨Z954,(R (R Z1761 u66 66) u97 97),(R u57 Z3013 57),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3958,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z970,(R Z1814 u97 97),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z365 71),Z4034,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),Z2189,Z3437⟩,⟨⟨Z602,Z4129,Z602,Z602⟩,(R (R Z1393 u89 89) u123 123),Z2389,Z3654⟩,⟨Z797,Z1547,(R u113 (R u101 Z2732 101) 113),Z3854⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,Z1041,(R u101 Z1896 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,Z1213,(R u124 (R u108 Z2266 108) 124),Z3505⟩,⟨⟨Z673,Z4151,Z673,Z673⟩,(R Z1494 u89 89),(R u64 Z2451 64),Z3715⟩,⟨(R u113 (R u65 Z853 65) 113),Z1580,(R u56 Z2769 56),Z3898⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3994,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1106,(R u37 (R u7 Z1973 7) 37),Z3321⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,(R u57 Z1254 57),Z2330,Z3564⟩,⟨(R u7 Z713 7),Z1510,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3760⟩,⟨Z882,Z1600,(R u56 Z2811 56),Z3919⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4015,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),(R u57 Z2067 57),Z3372⟩,⟨⟨Z554,Z4107,Z554,Z554⟩,Z1344,Z2362,Z3609⟩,⟨Z758,Z1531,(R u116 (R u113 Z2621 113) 116),Z3803⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),(R u56 (R Z2882 u52 52) 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z993 u52 52),(R (R Z1842 u44 44) u52 52),(R u64 Z3161 64)⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,Z1187,(R Z2195 u44 44),Z3446⟩,⟨⟨Z615,Z4133,Z615,Z615⟩,Z1399,Z2406,Z3661⟩,⟨Z804,Z1554,(R u113 (R u101 Z2745 101) 113),Z3868⟩⟩,⟨⟨⟨Z155,Z3981,Z155,Z155⟩,Z1051,(R u37 Z1906 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z457,Z4058,Z457,Z457⟩,Z1225,Z2276,Z3512⟩,⟨⟨Z685,Z4157,Z685,Z685⟩,(R (R Z1498 u89 89) u125 125),(R u108 Z2468 108),Z3721⟩,⟨Z866,Z1584,Z2784,Z3902⟩⟩,⟨⟨⟨Z267,Z4000,Z267,Z267⟩,Z1115,(R u101 (R u71 Z1999 71) 101),Z3327⟩,⟨⟨Z505,Z4079,Z505,Z505⟩,Z1309,Z2339,Z3570⟩,⟨(R u7 Z725 7),Z1514,(R (R Z2566 u49 49) u58 58),Z3775⟩,⟨Z891,(R u64 Z1616 64),Z2850,Z3923⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4019,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R u57 Z2080 57),Z3385⟩,⟨⟨(R Z568 u44 44),Z4113,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1362,Z2369,Z3616⟩,⟨Z769,Z1535,(R u113 Z2633 113),Z3826⟩,⟨Z932,Z1726,(R u57 Z2924 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3966,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u116 Z1000 116),(R u37 Z1873 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z440,Z4043,Z440,Z440⟩,Z1194,(R u124 (R u108 Z2252 108) 124),Z3463⟩,⟨⟨Z629,Z4139,Z629,Z629⟩,Z1406,Z2418,Z3668⟩,⟨Z811,Z1559,(R u56 Z2757 56),Z3876⟩⟩,⟨⟨⟨Z159,Z3985,Z159,Z159⟩,Z1067,(R u37 Z1914 37),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z482,Z4064,Z482,Z482⟩,(R u57 Z1239 57),(R u37 Z2290 37),Z3521⟩,⟨Z697,Z1502,(R u121 (R u113 Z2519 113) 121),Z3746⟩,⟨Z873,Z1589,Z2797,Z3906⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,Z1124,(R u56 Z2023 56),Z3336⟩,⟨⟨Z525,Z4091,Z525,Z525⟩,(R Z1313 u58 58),Z2344,Z3577⟩,⟨(R u71 Z739 71),Z1518,(R u116 Z2580 116),Z3782⟩,⟨Z899,(R Z1653 u92 92),(R u56 Z2862 56),Z3927⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4024,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R (R Z2138 u44 44) u58 58),Z3401⟩,⟨⟨(R Z572 u44 44),Z4117,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1366,Z2373,Z3632⟩,⟨Z776,Z1539,(R u124 (R u116 Z2687 116) 124),Z3830⟩,⟨Z945,Z1731,(R u57 Z3010 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R u101 Z1889 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z446,Z4049,Z446,Z446⟩,(R u56 Z1201 56),(R u124 (R u108 Z2259 108) 124),Z3483⟩,⟨⟨Z652,Z4145,Z652,Z652⟩,Z1461,Z2432,Z3708⟩,⟨(R u65 Z840 65),Z1571,(R u56 Z2765 56),Z3881⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,Z1098,(R u101 Z1941 101),(R u64 Z3280 64)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4069,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u57 Z1248 57),(R u101 Z2311 101),Z3531⟩,⟨Z702,Z1506,(R u121 (R u113 Z2532 113) 121),Z3756⟩,⟨Z878,Z1594,Z2806,Z3910⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4009,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1128,(R u56 Z2031 56),Z3341⟩,⟨⟨Z546,Z4103,Z546,Z546⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2349,Z3591⟩,⟨(R u71 Z746 71),Z1527,(R (R Z2615 u49 49) u52 52),Z3787⟩,⟨(R Z913 u66 66),(R (R Z1657 u92 92) u128 128),(R u64 (R u56 Z2873 56) 64),Z3935⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4028,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),(R (R Z2143 u44 44) u58 58),Z3432⟩,⟨⟨Z583,Z4121,Z583,Z583⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2380,Z3647⟩,⟨Z790,Z1543,Z2700,Z3837⟩,⟨Z958,Z1773,(R u57 Z3014 57),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3959,(R u1 Z36 1),(R u1 Z36 1)⟩,Z973,Z1818,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z366 71),Z4035,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1177,(R Z2191 u44 44),Z3439⟩,⟨⟨Z605,Z4130,Z605,Z605⟩,Z1395,Z2394,Z3656⟩,⟨Z798,Z1550,(R u101 Z2736 101),Z3855⟩⟩,⟨⟨⟨Z152,Z3978,Z152,Z152⟩,(R Z1046 u5 5),(R u101 Z1901 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,Z1219,(R u124 (R u108 Z2268 108) 124),Z3508⟩,⟨⟨Z675,Z4152,Z675,Z675⟩,(R (R Z1495 u89 89) u125 125),(R Z2457 u44 44),Z3716⟩,⟨(R u113 (R u65 Z856 65) 113),Z1581,Z2770,Z3899⟩⟩,⟨⟨⟨Z247,Z3997,Z247,Z247⟩,Z1109,(R u37 (R u7 Z1974 7) 37),Z3322⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,Z1288,Z2333,Z3566⟩,⟨(R u7 Z716 7),Z1511,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3762⟩,⟨Z883,Z1606,(R u56 Z2813 56),Z3920⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4016,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1141 7),(R u57 Z2070 57),Z3375⟩,⟨⟨Z558,Z4108,Z558,Z558⟩,Z1349,Z2365,Z3610⟩,⟨Z759,Z1532,(R u116 (R u113 Z2624 113) 116),Z3805⟩,⟨Z922,Z1712,(R u57 Z2919 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z994 u52 52),(R (R Z1843 u44 44) u52 52),(R u64 Z3174 64)⟩,⟨⟨(R u1 Z398 1),Z4040,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u56 Z1189 56),(R u108 Z2203 108),Z3452⟩,⟨⟨(R Z621 u5 5),Z4134,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1400,Z2408,Z3663⟩,⟨Z806,Z1555,Z2753,Z3873⟩⟩,⟨⟨⟨Z156,Z3982,Z156,Z156⟩,Z1054,(R u37 Z1907 37),(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,(R Z1230 u120 120),(R u37 Z2278 37),Z3514⟩,⟨⟨Z690,Z4160,Z690,Z690⟩,(R (R Z1499 u89 89) u125 125),(R u108 Z2474 108),Z3722⟩,⟨Z868,Z1585,Z2786,Z3903⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4001,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1119,(R u101 (R u71 Z2000 71) 101),Z3328⟩,⟨⟨Z509,Z4085,Z509,Z509⟩,(R Z1310 u58 58),Z2340,Z3572⟩,⟨Z728,Z1515,(R (R Z2567 u52 52) u58 58),Z3776⟩,⟨Z892,Z1627,(R Z2853 u120 120),Z3924⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4020,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),Z2117,Z3386⟩,⟨⟨(R Z569 u44 44),Z4114,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1363,Z2370,Z3618⟩,⟨Z770,Z1536,(R u124 (R u116 Z2675 116) 124),Z3827⟩,⟨Z935,Z1727,(R u57 Z2925 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3968,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u116 Z1003 116),(R u37 Z1879 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z441,Z4044,Z441,Z441⟩,(R u56 Z1195 56),(R u108 Z2254 108),Z3469⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,Z1408,Z2420,Z3670⟩,⟨(R u1 Z814 1),Z1564,Z2758,Z3877⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,(R Z1072 u69 69),Z1931,(R u64 Z3274 64)⟩,⟨⟨Z485,Z4065,Z485,Z485⟩,(R u57 Z1242 57),(R u37 Z2291 37),Z3524⟩,⟨Z699,Z1503,(R u121 (R u113 Z2523 113) 121),Z3752⟩,⟨Z875,Z1590,Z2798,Z3907⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4006,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1125,(R u56 Z2028 56),Z3337⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,(R Z1314 u58 58),Z2346,Z3578⟩,⟨(R u71 Z740 71),Z1519,Z2594,Z3783⟩,⟨Z901,(R (R Z1654 u92 92) u128 128),(R u56 Z2863 56),Z3928⟩⟩,⟨⟨⟨Z334,Z4025,Z334,Z334⟩,(R u71 Z1163 71),(R (R Z2140 u44 44) u58 58),Z3408⟩,⟨⟨(R u108 Z576 108),Z4118,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1367,Z2374,Z3641⟩,⟨Z777,Z1540,(R u124 (R u116 Z2688 116) 124),Z3832⟩,⟨Z948,Z1732,(R u57 Z3011 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3972,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,(R u101 Z1891 101),Z3211⟩,⟨⟨Z450,Z4050,Z450,Z450⟩,(R u56 Z1202 56),(R u124 (R u108 Z2261 108) 124),Z3495⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,Z1469,Z2435,Z3710⟩,⟨(R u65 Z843 65),Z1572,(R u56 Z2766 56),Z3895⟩⟩,⟨⟨⟨Z164,Z3991,Z164,Z164⟩,Z1100,Z1957,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,(R u57 Z1250 57),(R u101 Z2317 101),Z3534⟩,⟨Z704,Z1507,(R u113 (R Z2537 u97 97) 113),Z3757⟩,⟨Z879,Z1595,(R u56 Z2807 56),Z3913⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,Z2048,Z3351⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2353,Z3593⟩,⟨(R u71 Z748 71),Z1528,(R (R Z2616 u49 49) u52 52),Z3789⟩,⟨(R Z914 u66 66),(R (R Z1658 u92 92) u128 128),(R u64 (R u56 Z2874 56) 64),Z3936⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4029,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),(R u108 Z2156 108),Z3433⟩,⟨⟨(R u108 Z585 108),Z4122,(R u108 Z585 108),(R u108 Z585 108)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2382,Z3651⟩,⟨Z794,Z1544,(R u37 Z2710 37),Z3839⟩,⟨Z961,Z1787,(R u57 Z3015 57),Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
