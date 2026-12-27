import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 138553766936676) (lf 548883) (lf 548883)) (lf 35737416622121) (lf 68725987057741) (lf 3260687)) (node (lf 10805715081) (lf 9298023808194401632412) (lf 107598678076773038304034852) (lf 3227993)) (node (lf 121506840682645) (lf 1646665) (lf 139104396091597) (lf 14228185172)) (node (lf 11611185315) (lf 696403) (lf 114852675792889672658288700) (lf 15436447846))) (node (node (lf 11074084997) (lf 132504104607889) (lf 139103322218653) (lf 3424553)) (node (lf 117108525670547) (lf 105015911309471) (lf 57731273498665) (lf 3408231)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 132507192090799) (lf 13087473688)) (node (lf 96218610196643) (lf 119311307415701) (lf 14093889002892771967038) (lf 2031798))) (node (node (lf 22541666230281) (lf 94905178124558541550665754) (lf 8523604059) (lf 3440961)) (node (lf 1253401) (lf 96718788228420168508112928) (lf 128108474212521) (lf 3359091)) (node (lf 53330676293649) (lf 15906513101) (lf 9445818464107209818288) (lf 13087506460)) (node (lf 1044931881915957412) (lf 6510288969) (lf 141304358969537) (lf 15033983072))) (node (node (lf 9961593105864873607174) (lf 139101174472891) (lf 9445746397716005191888) (lf 3244363)) (node (lf 972865490711117960) (lf 55530236715013) (lf 130857723322538) (lf 3408255)) (node (lf 8265006124671624741008) (lf 62127843418185) (lf 2039991) (lf 125355600674856)) (node (lf 8707709976289488486540) (lf 136903761928345) (lf 3227907) (lf 16107823216)))) (node (node (node (node (lf 1204357) (lf 16644964464) (lf 1204357) (lf 1204357)) (lf 62126769446929) (lf 68725718491165) (lf 3408153)) (node (lf 10134659219) (lf 69823350956079) (lf 127558718357668) (lf 3440993)) (node (lf 8117414157133615939724) (lf 99135754527523827993837576) (lf 130307497500845) (lf 15436144742)) (node (lf 11342749829) (lf 679955) (lf 141304224522429) (lf 12483739706))) (node (node (lf 13221666949) (lf 1378133375235407890) (lf 139103053652125) (lf 3309867)) (node (lf 14295441557) (lf 35738356260921) (lf 62129454227529) (lf 3309933)) (node (lf 18144022470681) (lf 1794243) (lf 62129856716849) (lf 123155503644696)) (node (lf 1384489) (lf 120960574849172) (lf 70927023841345) (lf 125356808634426))) (node (node (lf 92919001325701) (lf 104466222637226) (lf 53332690051153) (lf 3547567)) (node (lf 31337759301641) (lf 1153027620231053472) (lf 136904835670185) (lf 3449251)) (node (lf 123708011454623) (lf 15906611405) (lf 958563) (lf 125354795368476)) (node (lf 1342130966160039970) (lf 53332287332377) (lf 141304224686305) (lf 16107724912))) (node (node (lf 1433759) (lf 103916399599773) (lf 9445746396616225063072) (lf 3211601)) (node (lf 10404368998033204142098) (lf 97926681079912863791333380) (lf 68727060930661) (lf 3539327)) (node (lf 3422855203) (lf 62127843385361) (lf 140754200363224) (lf 138549740404776)) (node (lf 7449485359) (lf 6376104027) (lf 3350935) (lf 126458065109076)))) (node (node (node (node (lf 1335443) (lf 17047683198) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 139103053766869) (lf 3244315)) (node (lf 1220629) (lf 106115691405495) (lf 13208364209916567371846) (lf 3539297)) (node (lf 6375612447) (lf 128107132035209) (lf 69826572574827) (lf 2031751)) (node (lf 15369347237) (lf 51132995510293) (lf 139104060407996) (lf 13423263816))) (node (node (lf 319495) (lf 1343636) (lf 9298167940976811278492) (lf 3309881)) (node (lf 14295408773) (lf 35738356228129) (lf 132506789404901) (lf 3342703)) (node (lf 18143888220177) (lf 1679437) (lf 111225898279995991730552880) (lf 16644243480)) (node (lf 31339370061861) (lf 1540282755513466950) (lf 70926889525345) (lf 123158187999296))) (node (node (lf 6198790635083801870468) (lf 1548349) (lf 106390194929471083827036192) (lf 3375433)) (node (lf 84628054252196339615170568) (lf 680003) (lf 9150666052579047833768) (lf 3391869)) (node (lf 106113677893777) (lf 778319) (lf 1007699) (lf 138548935098396)) (node (lf 129205167038635) (lf 123709622493385) (lf 141303956250817) (lf 17047249022))) (node (node (lf 3288473613) (lf 12953559197) (lf 1876069) (lf 3473749)) (node (lf 120409073868947) (lf 125908377182341) (lf 139104396091627) (lf 11275395112)) (node (lf 11208532131) (lf 132506252353741) (lf 8389615675) (lf 12886310976)) (node (lf 11879702695) (lf 1810525) (lf 3547567) (lf 126458870415456)))) (node (node (node (lf 4630585349) (lf 132504104607917) (lf 139103322218709) (lf 3178785)) (node (lf 46731190542357) (lf 106115691372703) (lf 1071984270166769830) (lf 3457381)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 69826438324271) (lf 92369177608216)) (node (lf 1368103) (lf 102762974708232082422267924) (lf 69826438225983) (lf 15033876576))) (node (node (lf 1368199) (lf 35737953443865) (lf 6510338139) (lf 3326269)) (node (lf 2080579607) (lf 96718788228421268288241712) (lf 132506789388489) (lf 3457393)) (node (lf 53330676293661) (lf 7315497029) (lf 141303419314353) (lf 11544002588)) (node (lf 89464347826474012186542088) (lf 1777753) (lf 141304359002361) (lf 16644571200))) (node (node (lf 95118293082253) (lf 68723839311901) (lf 141302345474209) (lf 3490121)) (node (lf 720660063086346376) (lf 1613893) (lf 7449960547) (lf 3506557)) (node (lf 123708011454609) (lf 1827023) (lf 8389566549) (lf 13087604776)) (node (lf 130304007577765) (lf 136903762026649) (lf 9482770506746634698944) (lf 138551887888456))) (node (node (lf 5435957257) (lf 12684992669) (lf 107598678076773038304280612) (lf 3408215)) (node (lf 51129237069845) (lf 6912811079) (lf 139104127639725) (lf 12483354682)) (node (lf 55528088969251) (lf 132506252353681) (lf 2072701) (lf 1695916)) (node (lf 12819226791) (lf 68725718605853) (lf 3195149) (lf 139653010145376))))) (node (node (node (node (node (lf 548899) (lf 131956831289446) (lf 548899) (lf 548899)) (lf 62126769446959) (lf 68725987057693) (lf 3293455)) (node (lf 11879456905) (lf 1564735) (lf 130307766132901) (lf 3318163)) (node (lf 121508719763613) (lf 44535120453701) (lf 139104396091565) (lf 15033491552)) (node (lf 125905692565667) (lf 6107603027) (lf 114852675792889672121417788) (lf 16107536496))) (node (node (lf 13221568645) (lf 8855301943827497320592) (lf 139103053717709) (lf 3457321)) (node (lf 14295408787) (lf 9371810785588751483038) (lf 62129454243913) (lf 3424615)) (node (lf 12819095703) (lf 1679555) (lf 9372022478413690945710) (lf 10201194520)) (node (lf 100616656707747) (lf 120960776315076) (lf 2105473) (lf 16912924796))) (node (node (lf 40134926016521) (lf 94905178124558541550600218) (lf 8523603999) (lf 3473729)) (node (lf 18143619768341) (lf 869299194305052832) (lf 136905372803273) (lf 3391859)) (node (lf 87046200935750735069642768) (lf 14832738501) (lf 9445818464106941382832) (lf 109961632350236)) (node (lf 1044928033423917192) (lf 6510288921) (lf 141304224751857) (lf 15302418532))) (node (node (lf 1302673) (lf 12685107373) (lf 8302034753247350751392) (lf 3293515)) (node (lf 1269787) (lf 55531042086981) (lf 1941613) (lf 3441023)) (node (lf 1335331) (lf 62128917192781) (lf 2089143) (lf 126455112319016)) (node (lf 8707709974640019669132) (lf 1008925627771322520) (lf 3252619) (lf 2031695)))) (node (node (node (node (lf 1335429) (lf 138554572243056) (lf 1335429) (lf 1335429)) (lf 11216124826914795094032) (lf 123709890978005) (lf 3424537)) (node (lf 10403094675) (lf 69823350956063) (lf 129757741613220) (lf 3473761)) (node (lf 8117414155484147122316) (lf 99135754527527676485877768) (lf 139104127393965) (lf 16107044871)) (node (lf 15369314469) (lf 1744981) (lf 140754468831452) (lf 12886392896))) (node (node (lf 13221798021) (lf 12684927125) (lf 9298167940976811344076) (lf 3178801)) (node (lf 10537312389) (lf 35738356260913) (lf 62129454227497) (lf 3211631)) (node (lf 35736342749213) (lf 1925315) (lf 111225898279995991999184976) (lf 125354526933016)) (node (lf 26940786663461) (lf 990910679573102740) (lf 70927023743073) (lf 16644522042))) (node (node (lf 110512261111941) (lf 104466222637210) (lf 53332690018385) (lf 3178821)) (node (lf 31338296188949) (lf 1153027620096835744) (lf 9150666052579048063144) (lf 3187075)) (node (lf 88521223381137) (lf 14832738445) (lf 958547) (lf 126454307012636)) (node (lf 96218878664867) (lf 48933972287513) (lf 141304224686273) (lf 2031683))) (node (node (lf 1695903) (lf 139100906021037) (lf 6913040483) (lf 3342673)) (node (lf 102815008792731) (lf 125908377215173) (lf 68727060930637) (lf 10200743943)) (node (lf 2886000675) (lf 62128917192721) (lf 8523849851) (lf 139649252048936)) (node (lf 7449468971) (lf 14967087323) (lf 3449251) (lf 131955623329876)))) (node (node (node (lf 1597587) (lf 106114751766697) (lf 121510733455517) (lf 3277083)) (node (lf 46730922074131) (lf 106115691405487) (lf 13208364209916567371814) (lf 3375461)) (node (lf 4228112411) (lf 8560262142083443769540) (lf 69826572574823) (lf 16912539772)) (node (lf 125905692565637) (lf 102762974726248130400632900) (lf 1153060608667254972) (lf 1491023))) (node (node (lf 581639) (lf 12617810068) (lf 9298154428528259072156) (lf 3359035)) (node (lf 7822122132367603810436) (lf 35738222010417) (lf 132506789404841) (lf 3375473)) (node (lf 35736342732825) (lf 5436448837) (lf 111225898279994892218925104) (lf 138548666662936)) (node (lf 26940786647049) (lf 1540282755513466902) (lf 70926889525313) (lf 125357211287616))) (node (node (lf 7379382255801213173892) (lf 35738222026781) (lf 106390194929469984315408416) (lf 3408201)) (node (lf 84628054252200188107210760) (lf 811075) (lf 9150666052578913616040) (lf 3416479)) (node (lf 123705863938193) (lf 909391) (lf 811091) (lf 139648446742556)) (node (lf 102816082649251) (lf 136904298930389) (lf 141303956119745) (lf 123158724870216))) (node (node (lf 5435957261) (lf 16980123837) (lf 59930430971973) (lf 3490133)) (node (lf 981871590655615122) (lf 7822338331541218279556) (lf 132507057873069) (lf 1409159)) (node (lf 11476967587) (lf 132506252353737) (lf 8523833451) (lf 1409091)) (node (lf 12819243183) (lf 53332555817045) (lf 3178761) (lf 131956428636256)))) (node (node (node (lf 4630618117) (lf 132503030833297) (lf 123709890928797) (lf 3309861)) (node (lf 46730922074117) (lf 140200686117039) (lf 1908841) (lf 3506533)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 69826438291503) (lf 11543969816)) (node (lf 56627600613411) (lf 102762974726246480931749908) (lf 14093889002893577404510) (lf 15302312036))) (node (node (lf 1630343) (lf 171527639466008) (lf 69825498701915) (lf 3350935)) (node (lf 100615582834835) (lf 96718788228421268288241696) (lf 132506789388457) (lf 3482023)) (node (lf 35736342700049) (lf 5167947789) (lf 9445818464107210014928) (lf 12215091228)) (node (lf 89464347826477860678582280) (lf 6510288981) (lf 141304359002305) (lf 138551351017536))) (node (node (lf 95118293049477) (lf 1423172670715281436) (lf 141302345441489) (lf 3539273)) (node (lf 972865490711134356) (lf 46734412161093) (lf 7449960491) (lf 3539325)) (node (lf 7084274890716363292816) (lf 1958095) (lf 7852564565) (lf 109962437656616)) (node (lf 130304812916909) (lf 136904298930377) (lf 9482770504547611443392) (lf 14228774996))) (node (node (lf 5436088337) (lf 16980091053) (lf 107598382910851810972958756) (lf 3424599)) (node (lf 85837127537679366701088780) (lf 98531217785703672605851654) (lf 139104396091621) (lf 12886007872)) (node (lf 55528088969221) (lf 8265082710607389065360) (lf 68726792364093) (lf 14228488276)) (node (lf 16040452263) (lf 53332555767885) (lf 3162383) (lf 126459138850916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644882534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416572945) (lf 68725718556749) (lf 3326223)) (node (lf 14026940553) (lf 35738356244511) (lf 129757943210180) (lf 3375457)) (node (lf 6936696433977169445004) (lf 44535120437257) (lf 139104127590605) (lf 15301927012)) (node (lf 15369281699) (lf 5704933395) (lf 114852565098911132447113276) (lf 2031788))) (node (node (lf 13221601413) (lf 3959840803) (lf 121510330736797) (lf 3522857)) (node (lf 10537345173) (lf 9371806279240076607646) (lf 62129454243881) (lf 3457383)) (node (lf 14966841503) (lf 1794253) (lf 1974385) (lf 13892780056)) (node (lf 100617059377319) (lf 120960776315028) (lf 70927023841393) (lf 17047142526))) (node (node (lf 40134926082057) (lf 94905178124557991190806554) (lf 1144037465621381278) (lf 3506497)) (node (lf 31337759301653) (lf 1153027620231151792) (lf 136905372803241) (lf 3424627)) (node (lf 106113677910173) (lf 15906480325) (lf 9445818463007429755056) (lf 13892812828)) (node (lf 1044931881915957384) (lf 5973286937) (lf 141304224751841) (lf 15435874371))) (node (node (lf 1433745) (lf 12685107357) (lf 9445746397716005191840) (lf 3342667)) (node (lf 32437673631771) (lf 55531042021381) (lf 68727060930667) (lf 3473791)) (node (lf 2617548835) (lf 62128917192777) (lf 1892535) (lf 131952670539816)) (node (lf 8707709976289488437388) (lf 1117012018828214424) (lf 3293443) (lf 2031823)))) (node (node (node (node (lf 1597573) (lf 139654083887216) (lf 1597573) (lf 1597573)) (lf 106114751783085) (lf 139103322218715) (lf 3473689)) (node (lf 10403111059) (lf 69823216705583) (lf 1062977070777794724) (lf 3490145)) (node (lf 8117414157133615890572) (lf 99135754527527676485861384) (lf 8855504637150434525356) (lf 16107233392)) (node (lf 125905424130181) (lf 46734814781461) (lf 140754468831420) (lf 1491011))) (node (node (lf 73735) (lf 1540260) (lf 8265136760400524181660) (lf 3309873)) (node (lf 117108525670533) (lf 35738356260897) (lf 57731139051561) (lf 3285391)) (node (lf 35736342749209) (lf 1925339) (lf 111225898279995991999184944) (lf 126454038577176)) (node (lf 31338833174565) (lf 6376022039) (lf 70927023743041) (lf 13087801408))) (node (node (lf 110512261177481) (lf 855787295844155546) (lf 106390194929471084095537232) (lf 3227973)) (node (lf 84628054144109948558278664) (lf 565315) (lf 8855486620552901755048) (lf 3219847)) (node (lf 106113677893785) (lf 663631) (lf 958515) (lf 131951865233436)) (node (lf 102816082665643) (lf 53332287234073) (lf 141304224555201) (lf 2031811))) (node (node (lf 927837191354318982) (lf 139100906021021) (lf 6778806307) (lf 3391829)) (node (lf 102814874558611) (lf 117111478853765) (lf 68726792429645) (lf 10201653272)) (node (lf 3422871587) (lf 101553901283135817486237712) (lf 8389615723) (lf 1491116)) (node (lf 7449468967) (lf 14832853147) (lf 3482023) (lf 16644735060)))) (node (node (node (lf 1597603) (lf 132503030833321) (lf 139103053766813) (lf 3391773)) (node (lf 46731190509587) (lf 106115691405471) (lf 13208337187768711561254) (lf 3391845)) (node (lf 4228112407) (lf 7969930299079227113608) (lf 69826572574767) (lf 17046757502)) (node (lf 15369281669) (lf 102762089264516544363790356) (lf 2089087) (lf 1695926))) (node (node (lf 1122439) (lf 12617810068) (lf 9298167940976408625308) (lf 3440955)) (node (lf 1237015) (lf 35737953509409) (lf 136904835915977) (lf 3408241)) (node (lf 53328528777241) (lf 6241787981) (lf 132507192107217) (lf 139648178307096)) (node (lf 57727649128457) (lf 1540279456575832086) (lf 70926889394241) (lf 126456722931776))) (node (node (lf 7379454313395251101828) (lf 68723839311931) (lf 123709890961569) (lf 3424585)) (node (lf 84628054252200188107194376) (lf 1614019) (lf 1925227) (lf 3441021)) (node (lf 123708011454621) (lf 1712335) (lf 13651140117477859147826) (lf 11544100904)) (node (lf 130303739125925) (lf 123709622493337) (lf 141303419248833) (lf 126457259802696))) (node (node (lf 2214731785) (lf 106115557073053) (lf 59930162274341) (lf 3539285)) (node (lf 981886983952621714) (lf 8412634141899923931268) (lf 139104127639781) (lf 1490951)) (node (lf 93469629776035) (lf 123709085524113) (lf 8523833435) (lf 1597612)) (node (lf 16040468655) (lf 68725987057755) (lf 3326217) (lf 16644833376)))) (node (node (node (lf 2483200005) (lf 132504104607913) (lf 139103322218701) (lf 3227943)) (node (lf 10268876947) (lf 140200686117023) (lf 62129454243941) (lf 3539301)) (node (lf 14966595743) (lf 8560262142083443753096) (lf 110620845065368920025317422) (lf 12215058456)) (node (lf 56628003282983) (lf 102762974726248130400518164) (lf 14093889002893577404478) (lf 15436529766))) (node (node (lf 1122313) (lf 1531963) (lf 8523620447) (lf 3375425)) (node (lf 711652314142883974) (lf 96718788228421268288176160) (lf 136904835899593) (lf 3506545)) (node (lf 53328528744465) (lf 7315628109) (lf 9445818464107210014896) (lf 102265050841116)) (node (lf 89464347826477860678565896) (lf 5973385289) (lf 141304358969585) (lf 139650862661696))) (node (node (lf 112711552966797) (lf 1423205656064114716) (lf 123709622460577) (lf 3162443)) (node (lf 972861642219094152) (lf 55530505183301) (lf 16040960235) (lf 3359103)) (node (lf 8264866511433774596240) (lf 1712209) (lf 2089209) (lf 116559507521576)) (node (lf 6936768500368374268044) (lf 123709622395033) (lf 3187075) (lf 15435874383))) (node (node (lf 5436219409) (lf 16980091037) (lf 107598678058756990325784612) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 927851487757353094) (lf 132507057823949) (lf 1597575)) (node (lf 1315073083908046852) (lf 8855378520966094717072) (lf 114852675792889672658419804) (lf 15033794656)) (node (lf 16040583343) (lf 68725987057749) (lf 3211535) (lf 131956697071716))))) (node (node (node (node (node (lf 1106053) (lf 138553901154406) (lf 1106053) (lf 1106053)) (lf 62126769446953) (lf 68725718556701) (lf 3375385)) (node (lf 14027071633) (lf 69823350956091) (lf 129757943210148) (lf 3408225)) (node (lf 8117414157133615939732) (lf 99135754527527676485877828) (lf 139104127590573) (lf 15435874311)) (node (lf 11611218085) (lf 745555) (lf 114852675792886373586534460) (lf 16912842876))) (node (node (lf 11074183301) (lf 3959840787) (lf 139103053717661) (lf 3244331)) (node (lf 10268876933) (lf 1581121) (lf 57731273269289) (lf 3506535)) (node (lf 1318945) (lf 1925325) (lf 62129856946257) (lf 116558433779736)) (node (lf 8486322024707295297670) (lf 118761551593620) (lf 70927023841377) (lf 13087752250))) (node (node (lf 79791760605864921497911300) (lf 105015911211163) (lf 1843297) (lf 3522881)) (node (lf 31338296188951) (lf 1153027620231151776) (lf 132506789159081) (lf 3252619)) (node (lf 123705863954589) (lf 13758931085) (lf 1007733) (lf 123155772080156)) (node (lf 1044931881915941000) (lf 53332287332425) (lf 141304224751809) (lf 15436636262))) (node (node (lf 1302663) (lf 16980091067) (lf 9445746397715736690848) (lf 3178833)) (node (lf 50031738724379) (lf 97926090784102505085681668) (lf 68726792478821) (lf 3506559)) (node (lf 2885984291) (lf 53331750363153) (lf 17249018073) (lf 16644374568)) (node (lf 3288719399) (lf 1117015867454455960) (lf 3326211) (lf 123159530176596)))) (node (node (node (node (lf 1204359) (lf 16913465468) (lf 1204359) (lf 1204359)) (lf 132503030849709) (lf 123709890977949) (lf 3522841)) (node (lf 84672462880915) (lf 69823216705567) (lf 1892455) (lf 3514795)) (node (lf 1302559) (lf 119311039013001) (lf 1957999) (lf 2031623)) (node (lf 11611185285) (lf 51133264076869) (lf 140754468700348) (lf 1597622))) (node (node (lf 188423) (lf 1540244) (lf 9298167940976811344028) (lf 3195187)) (node (lf 14295474325) (lf 35738356228145) (lf 62129453998121) (lf 3309935)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 111225898279995991998988336) (lf 131951596797976)) (node (lf 22542605918217) (lf 6375923735) (lf 70927023611969) (lf 116561118134336))) (node (node (lf 110512261243017) (lf 103366643761306) (lf 106390194929471084095537184) (lf 3227975)) (node (lf 84628054252200188107210772) (lf 581699) (lf 9150634525732254580904) (lf 3375485)) (node (lf 123705863938201) (lf 647239) (lf 1007715) (lf 16644276252)) (node (lf 102815948431523) (lf 12691792317210304249880) (lf 141303956250849) (lf 16913031292))) (node (node (lf 1187857) (lf 12953559213) (lf 7181492323) (lf 3424597)) (node (lf 120409073885339) (lf 117111747289221) (lf 13429734148749317144652) (lf 10470088732)) (node (lf 3422904355) (lf 101553901350691461298487312) (lf 8389615707) (lf 12483657786)) (node (lf 7449600047) (lf 122060556427418) (lf 3514795) (lf 125359358771296)))) (node (node (node (lf 873787397950718084) (lf 106114751766673) (lf 123709890928845) (lf 3522845)) (node (lf 15944596496389) (lf 106115691372719) (lf 13208364209916567142438) (lf 3424613)) (node (lf 10805829787) (lf 8560226109437932765320) (lf 69826438324327) (lf 85772107743256)) (node (lf 8412490009117514285188) (lf 102762974726248130400632852) (lf 70927023726687) (lf 14228570196))) (node (node (lf 1237127) (lf 104465886920854) (lf 1826911) (lf 3277117)) (node (lf 1677910035) (lf 70922862534705) (lf 136905372803301) (lf 3441009)) (node (lf 35736342732817) (lf 7315529805) (lf 141303419347121) (lf 92369446043676)) (node (lf 89464347826477860678582308) (lf 1540282755513368598) (lf 70926084087873) (lf 131954281152576))) (node (node (lf 1207006482650996740) (lf 68723570860061) (lf 123709890896033) (lf 3457353)) (node (lf 88520954912905) (lf 1630403) (lf 7449976939) (lf 3473789)) (node (lf 123708011454617) (lf 1695943) (lf 8389566565) (lf 12215189544)) (node (lf 97318390243469) (lf 136903762026697) (lf 9482770506747171569856) (lf 16644636744))) (node (node (lf 3288473609) (lf 139101174472877) (lf 107598678076773038304280644) (lf 3359063)) (node (lf 1286173) (lf 8412670172895966150788) (lf 130307900350637) (lf 1491079)) (node (lf 1351717) (lf 132505178546321) (lf 8523833403) (lf 13423181896)) (node (lf 12819226795) (lf 68725718605909) (lf 3178765) (lf 138553498501216)))) (node (node (node (lf 10000343173) (lf 132503030800529) (lf 123709890863261) (lf 3375401)) (node (lf 10537312403) (lf 105015911309487) (lf 57731273498697) (lf 3359079)) (node (lf 10671579287) (lf 876621) (lf 132507192090855) (lf 105563317338136)) (node (lf 10846892702916925472774) (lf 121510599237781) (lf 14093889002893577273406) (lf 16107618416))) (node (node (lf 22541666164741) (lf 94905178124558541550665770) (lf 69825498701855) (lf 3408193)) (node (lf 819742003734659206) (lf 96718788228421268019740704) (lf 136904835899561) (lf 3539313)) (node (lf 53330676293657) (lf 14027432133) (lf 8892402629997261095088) (lf 105563585773596)) (node (lf 792726454291169416) (lf 5973385241) (lf 141304358969569) (lf 14228676692))) (node (node (lf 918820095555379332) (lf 106115557187757) (lf 141302345375905) (lf 3195211)) (node (lf 972865490711134344) (lf 55531042054213) (lf 15906726059) (lf 3383707)) (node (lf 8265006124671624773776) (lf 53331750395977) (lf 2040039) (lf 123156577386536)) (node (lf 8707709976289488486564) (lf 136904298930329) (lf 3195139) (lf 16107044943))) (node (node (lf 10805715085) (lf 139100905906333) (lf 107598678076771388835266596) (lf 3490135)) (node (lf 85837127663781805736230924) (lf 1035941177349128326) (lf 132507057823917) (lf 1695879)) (node (lf 11342749859) (lf 8855446076609906966672) (lf 114852675792889672658419772) (lf 15302230116)) (node (lf 1450033) (lf 53332555767837) (lf 3244303) (lf 16644866148))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b242aa45ff8da617fa331c68f0cfd196634786588caf1aec35c462f8d761a92301c6bb0cad155636285548bff1b0c2aa43218cc60c82114c62f0451018630180608bf717ec03045e58bfe0182002c5e50009179e2f3800486070f041814435886a242a110c00d044121be03188c49077156c469465f86a6197a08bc3c7119501ae03581168be7222c43f4523805a17ca1c6c54b071914762d388c285af0b5c450421f898e087a0afc08702bd117e027886e833f00c40cf436d869a0db2174c2cd05d111161a9851c85cf0b341734047805a011a17dc03305f50dbe1a6836e86fb173c47b42f385ae117a02ac2d505e500d601a805480a300d40284053806a014a1aac35506f90dee1aa837a86ff0d541bf40bd806e02f205fc037017d069e01c81a685eb0b5417a435986b2111217fc2d705fd0bf616b82fc86b70d6c29140d7806a035a36fc51308d6124a300c60100c1177e2ef80048c671b7c31946ab8dbe20ea107c21b041e01b2308c1cf0491178607480050bc2184232fc3210a3a197c36686aa848f0f741b9846283bb091c0ee434b86920d2c0f048eb91d6160248dc26912330744124448d89fe123248bc4430882218248ac59d0afa143c271854092270e341c946198c320182181c44d06060ec230cc5fb0d961862488c50f0a790a96032806305491ab62b585808c031ab4300490d8ad6167a485c90b12190bde16a82f6871b154c1c6847c921f0e041cb40d981760362486c5430a8a0d2426e832e829b05340ab8324852f0a6414b806c92170b5416b8312886b0d6c1aa8542885f0e041da4325886a0c9421748bd809622f20c6c18d090d087e10f804d038910e61c384390761242636a857c8cf715ac2d3859e829701640a5810c8c9b1b1c32645eb889e17ac33d40d78102007c06b8050920f20ac3674875898a21d2482c5711207100c2c046658cca0c82480c263046523fe1b3830a91fb23e4456858091f7099411648f98ab20ff41cb48f7898623d61ed856891e715441cb466d8cda0c24369865291e3094411648d585be2352477c279045923b62ac858511d722b41cb48e98afe214c299488f85f21252106c217041a01b21cec39d00c11a66447869891cf09bc11648e58aae183e274857e8c171b2430545f18be2183a2fec5fd00c1238e17c88e188d61242311c0af045d17b62f68622904f209c0de46218d92188246fc18b045923760c882329197026446548db90ae114a413c8270c411956413865491b30d9422948d784a6235a330c6610641235e09982ba91ab11ac23b48d388fa154c1cc48cf878e233a468c2df10f9233e16f8394919704d446548cd8796232e02280d4919301740f248c7904e182a110c221031a070c2438489068a008c17948c580ca085c15282c8918715642b5843d07fa167c460c29d0b0122fe20c83d3075519de36f8676917b06340e1465d84e6163a110c18d05e21222108c221042201b22eec5dd0cba0c8203bc56b0afd01d603b8075057d22ee26b84d908ed22e61c083b2916f15dc11f48b583f607d40e248ad8daa19be364866e82bf04640af40eb915a01b407582a1049522b60e688ac9167144c29548b183161caa457c65f064122b614f82489157109c1d2429585260a52454c43d0b3d045e08b88a38496093c08d88a2914b09b42c748638992229214ec84b0d9d0a6e14d829d00d905c60e28171038d1a7e431869e914f073c0ef48a587c215a2451c1f700d9228601d845e913f06442838486913b060444a46158da6185244dc4e30a7d056e27d8486823b1184234811d02b522660c38215038d225e1a283430b15225613d822c91270f7c43948918aa2160222fc55f05fd057e22f815e911f1aec36b488d85d61222445c2d505ae0c6214ac29500d9222634c86bb0ce1221e0d182368c2f17c430b48858d6a1a563698694910705fc11648818a06163243fc31b06320cfc17b45eb8bd61a2243ec381073121ee139822e90f30274117485590aa19b243bc5070b1921d62e185688f7f1efc00b48738b8a15a2438c5c70ad11e9e17584848d2f1b2434b46f98f4e1be400b486f8982062c0e1486d897e15a2435c6dd057921a6425868490cf02a41174865873e163a431c6df0d65218603083210bfa1b3432f485f87a6217620d83a490b30f4c42c485b884e163a42cc4190749215e322868d8d1e1a32368c44f0da22156369868690a720b435a485190961aca427c0a3045d20fe15f86dd907e1b72351c6c90d4521361ff8139089d16262c4822e90971b7c36e484984720afa423c6a30d921b8a422c43d089d210e09982c090831b8c364867a907f1b7c31e46c18aaa160436086df0d9d20f6203858090771b042aa45f380c2011c2fd86cb0be520e605782328c0b01640f245e980c217a430248378806113a41ac4ff0322121a339c091045d17be2f78672906304fc4184833905e0aea418c2bb0b0220be31f882d8da61b42410c8210b1920ae36f869e905309ec3bb48278d921902412c00500c2177c36685fc8bc700142f0c5e30bc1208e35d86989043140c3bb46478be2191a40fc6d30cd9207604882329037001419085e10d8e198240cc4190b15205e139858c902b0de410f85428c5703bc127439d8bf61b2c315415384de061c116414782a6051c036432b8656005a1cac3950a960e72409c2eb0745) (ReplayFast.packedGroup 6 0x265e4448392932b08e409f8207008a0d9425780d50c1a182c32b86410d1214c415f859908a1264e13988de9323198c353498f831608c24c6c4190b8a163a3e8c9230f55162626485890ad11a2e301868a832708e410387d08307060c0c9832a904f209c160498b8f1215c43d146f984aa1be24c4c6570c85261e0c584888da716bc36945f9830e098c116411381fa03fc08980570bf217f2429c5610f45025e01482f4807f00fc04b80d4904b0e1c1c4881a8edf02e405b88248e7b01dc429852c8df3094412c876f0e7a08b40c086f9045d261641186d70afd25ee21e859a92eb15fc429852a923f156404c840712ea25b243fc21904de0b2a3a9c6d90d1a1b5433786cf0cee0ff41e48559070225ec094891f0ea6024443f448d83221232234c5cf06e60f6c23448cd8472026409988cc870715641c183f712e6160247ac4bd11e917fe13785fe93071ce43e0863a92e31d2c055897093031cec05586c290fb0efc43e497f84f2027c119497d8ab20f241fe89750af9210e1038842921f08e43c54129877e243a072c0e5025203f24bdc3fd070210f447c83b30186113a4bcc55907fa15f436a866f0d2e1564116822f02ee024423c855311f125de1e488f8906315641fe883092eb1b54337839492e71b54337839292e31d2c04f86b892df016408645ff858e0b2c10b829a870b089423685fe844f089c1c285fe83db07b40f481b692db15c412b883c91cf07a432f483b84020a2415c47db8322239a354c695103e0b940bd883a847f1f6c11f44ef89de0c8435445198a3216724b5c20502760b024b4c74d04f21e0a4b3c74704f21df24b2c27104de1ce2142c40509d615f2068c0d1050a218214cc2cb05320b1a4b1c03f02f606f24b0c4db03911f6e11385e28da704fc15d458b8fb61b4a098c4fb0b150106020813101a91f86281850b0fc1141627d85050fc31f8400a800d0026005a37cc09f01561be24afc25302720aea4aec09f01561b1a4adc3f3089d00b6017802d01a51bc619a83330729192e13d827d0e71177633285dd0bce192c11286f105d10a1616882cd073104b6096828505750a3e2bb843f051d0a362bb828d0a2a16724acc5610ead255e0558955831e08d24a9c25104a608b411787550e6e009c04f889d0d01254614388f6929f03241da45bb8b761e8c2b0880e85330a64108494d8ea209e43c3483f84a2094c116822f0f0e1d440c78181013e1b222ddc83f0b75252e289859a851f0a3c2cf45bb8f9216ec2c747c984f61e122ddc7a10f921ee43c285cd0b7609cc117822d004e2274362808b0fca164427c850b03b2091416183ef05320d623e4c7c910121e1413d89498a0616423e4c7a10f0a081c39882390f561f243a7825312912146428852c9293158c2b28811119620124a3c665017217a24a2c5070b21250e2b087968da700343694941850e235a49fc2cb058e0a64106493d8ac21db2389c00d0e2524ee2ae89398ac21e92068c02f005a034249bc0b70bc524d631e884b0b4124ce144828b0bc924ae0d582c0822f02641ff892b022d24c634a86529257182440f88ce907f20fc2b0892a925f15dc14388a88113022405e492d827e04cc3a3492b8b1e24a613d876c924f1e5400a800d00261b0a41fc5c3107e24962b0879e907f20fc491c5610f1120fe2e3883f124315843c54885910a14b235ec68d0d79247e1e4809907fe0e5a41fc5b90b8a230c10382390abe15843ce87990f4a04fc143883f11ed24762bb88a89217094411748f78aee2282420c59b10820ec2469c3f307f61992465c577050e231615c86dd1141230e2b0871c915f225438d48a18a261672445c5e50c9e0bea43fc271045d1c362af88068c27140c2c94245801a1c32074c0610c0218a430981c901d2091240ec43b087e218209ec041027a03523e8c045095e06f23e7c7790f0614043bac00d0ee91f361c283968f93227413d822f0f8f02ac04f86c48f87060411647c1813e08ba3dfc36310c11eb60c7822c8f1f001431481c88eeb004c00a863a8eb3157c3c0474184fa163a390c17710391c56425859c8e27005400986a48da70054369470d802a004c36247098b8e17143d847038e061ce2382c489090e0d161a280548e07094c3b74701918e035237fc2730dfb171c2c746fb84061394430460584d21812379c0ed04951bc623686aa8ddf1d8427487648ddb0fb412746d380261b321abc2d5075103ae012805e80d709a4075406780ce01aa16bc35705ad005e38680168d971c0c36546c98e261b22363c6ed0d8d1b1638886c48d871bdc36146bb8df61aea366c7010f7d1ae638486b88d4b1bbc352468f8e0a1a3a341c7150d051a0637886808c771bcc31d432f8dfe0cba179c35705e50bfe1ab82fe85fb0d5c17e42fb869e0b3c17d432f8dfa0cba00ac015065d0036006832e8027004c19740178f92005a365c7c1002d1b263e780168d8f1c8400b46c58f9a005a361c78f002d1aee3d680168d731f1c00b46a58e82005a347c7c3002d1a0e3e880168d031d6400b463b8eea005a194c329002d0c8e191801685ab0b5400b45e78c76179a31cc63b0c7117d631d85f486431a0c19040618d060182002c683000919fe36386808c3b1b1c30e464f8d8e193a114c6cd0451192636688ae8bbf1b342ef45f98d9a17e22fdc6cb0bf5189632486248aab)) (q (ReplayFast.packedGroup 6 0x1f02384c55709d21bae235849d08f1159e0c3871a872f0e5c227451d838a05c40d343cf8e36225439940398072230a1bfc5c10ba2203215bc251012223f215ac7b10ba21fca157c7af0ba21faa073c55912d9033613c8234807324ec2af85610aba00e426481ff038e00f40e0819906fe0adc15782b3056a08b41188091019a1e7c28e8569061e19fa066c55f0ac21e743c686f50f261324289876d0bf209ec13c892313161e8c39d89510dd21b8437285f10c2e20b431780cd079e02e43cd80e7111a101c3cb451d8ac20df42e187990f4610f42b5851d13d21e5c20180af0e750dfe2b08039099207fc0e3804b0382281c1bf85670dd617443cf46eb8abe15842b483d707b6124a2b3c55f0aba13240e381c10f6e16fc18785670cff15142a181fb09ba0d6a2dfc37d0f6210f41188091045a0944264856910ea168c3dd856b0b7e1ecc2ab88fd0f5e02bc39f8403026a1b422dfc489090e223416c84e312fa1eba1bfc5610f16157c2b084c903fe071c02581c10332281c1bf83d707b6159c249c22d046209c40598011034e01a40fc815d05910dfe2b0855d099215a423488710b460dfc243888d09c61e643d187970ad615641fe87530af90dfe2b485a310e2157c2b0879d0f321e8c249879a807307fc26481c103320ee42b4803906fe15742af888d0b7e1bac37d867f0f6611a41e187ee8df71bec3db83c30b9e1ec237dc3b908d217441e187f28dd70ee43de83c308d21fe233fc3b90dd6157c2b485a30df611a433f86cf10561b7c2af83c30fe11bee3dd87b50aae13a4289822d079e094448346eb877215a41e187088cff0f0c3fb822d0aae13a412880768b7f15a42d1871f0e6a1cb439584690ba221c4394872f0e66124e289856b12f6211c1e7c46b093a124a1bfc4c907720dfc23487af077e1c7a1bfc37f077e0f0c3f3437f8e4e0eec394428188d217441bf41a187721c743c5846907861e6201cc4c9077215a42d181ff038e012c0e08039140e0abc15982b50b7e15742b0855f045a08c40488a0d12460a041e1879312761e5c3ca86f50f1a1e743cc8577015e028c2e785c50e761b0c3cf87a303420824450806d0dd21b840878617105a039c1f883f90812204c4e885570f35039e10480fd0b06039c37d428192460a9c26483b90ad2168c0ff81c70096070401c8a0706021c8c37587250e4e1cd405780a30aee1c5c36381a100da043c457873305020f3c39785cf106a1ca43958a010806155c46043cf854e149410482030bb21794223867f079d28362b08a0b8bf21db22dfc4c907720abc2b483bb077e1ca42e287330b7e1c6c2fc89228b7f15c42ac83b90ad2168c1dd83bf0e5216fc2e787350e5e157c38d822d0e5a09e445087170dc220b44b64a098992013c0e34a07899201340e34a018b5e22a23d5c26704e61eac14387b89167158c21e88108daf04fc11c8a00823f047c05e444b8dae195c367884b093a144c459844b0b35281601a80de9407036c00f80de8e2b15ac28980770e7a1b3c15787149207101c09448e98ff21fdc2d287f28107070404181c290a3100c36847458ad6240a389c7450e250d862b584e90952214428885150aae15fc47486cf06c20da442589170b3d266e17c83c1087a266c2a785531081232e2d688ca8a031f9428084f10489280602283cd01a927fe0c2822c85db0bb41d349fd91e615f24fdc279107127de2b684e70afd27861fc89e0896312c441a415182a227da4fcc21d038127de0a2806c8b0b15442c249f5853a16724d1c055064e268a4f9c13f0b6a0b024f8c49d13c927be010805292ef1a6403b4891905a207c1fe85b5112225da4f6c6dd0da51bee27586fa88d3174c2b4443585b20e8a1f5c13f07920ff4227402387b6173c1b983130636008c0288081010611a423383eb086927ae09f88a901a617c437449e98b3e21a4227485190a216722efc0930136177a4f3c3f710c12176057885c93cb228428988509263212c450430788ee24c418349db8ade10e44ed858093c7061c24349e18ade16024efc20502820b024eec5cf096e15a24e2c5131389276e416867893b318bc33849b982a2051414b89b893af11dc2a7857c93ab0e1c220851305f221024e9c289051621824e8c2030df621842b6857e939f1454288886091fb0e041fe88fc8da31b442c0467b909619ea4e6c2bb118e034a4e5c01f004e070a41bc135106d0e5e1cb868691d313a425488e8939320b403b49c782ee064a0cec513051206744e2c8a1092f211c24b4907920e01da4e1c68d06060e4a470c49d0a26238236fc49d0dbd270605481910461238e28988e2937f0fc42c049bd84f208ba4ddc4b7091126464c883b69373083416249b786ca11423dfc8a10a9e1242294c5290f7e15cc2ce4989830e2252297c2bf131214ba42ac855072526b62b989ac936b0e041d849b3860e12444d8c82b0ca126be1448203057d26b62ba88609357029411749a98aa612424d3c41107491efe1b587be88ff154c23f49a590d225ea4d1c4b7090a0cfc0fac5450a7607d41ad49a1896e13ec2428487112e00ac02a4603893e11ac301485790ae0afa1cbc81f072d267e128899d82ee08b2424c13f109119f62af84cc8c0719e433e86950c0618bc23e8309035e12524cdc4910d4e1a8c33186e3076215444bd48b38b5622ca4ccc81f0cf1) (ReplayFast.packedGroup 6 0xfc420c87a30ad613a42ab85a50af9032617c83c508d6128c4d9830906ba03241db83b5086e152c2308477083213a43d140c5878a156c16f80c48743128c28985ab13350d1625f886d0316263c29a8489090e0e841a24537846214d6014848883f701942ae803903f61e2a28ec29d11ed07ee3cf87a50ea607ec2ec84fd93121db21a0c267110507ee2d187910b8a1e8c47881fb0f3612fc2af84870f3a0f1417c848909c6144c25182d90e2a15242a584910d4e1964331894f061107ee25484e90aae1c540e3c55f0f3901962ae8039098a07ec03285c30b9e230c2b087910f4a1e8c3cc83cd0a3a1e5c0e3879b0a6a094444183410d861f04116873b030e09643b84341831223c20e3c4c50316071c1a084c51376121c27e80548a6b168c1fe85590ad6160436a866f119e026439d85351106056c39245358a6a1cea28ec56b087a147439d80af0ea608d429ac2790ed914762d18135080614740bf818903161b0c3cd884f0aae0944368451d91e204d420188370d0e20b436882f30aae138c243879a89bb09a4076810a88bb127c235888e86f3157c39641c7838e14dc2434341803e08c2183c2dd05c2206a032c56100ca08543b642c985be156c23e40c58d421a9c40f866310fa031421740658abe13142b4855d007201941e9830706ba0dc4164818b131e12240148054860f151422e8542859313142b4806507a60ee401c85610f221e5c3ce879b05be156c17c849f08d60c1c4d984e312210196262855d0072158403241fb898a157401c85d1043a15a42af8561059201960fd853d0a860d041bd806509b907ee22e85450a3a01940fd83788a3b0d6c193837b09bb021428e445d89ba14d41ad867f00ca0de645a89ef03810b2610e82c903820714010805300ca20541bc835b09ba1512164c21d0cfe11741bc82c903f2069c005805302e1161e1c08407013223b22c1c55b11a90d0e1d383a506860bd2293c09f0461124e2fc8782872f127c23582df0cde1a5c467847d012205dc11842f38b0e151c2c1411f8d3e14b2046c08d023d0ade144851b0b390a062ad81a084e7262438d41a182720ffc1cb40fd87b621ca063c56b09d227c201cc039118501a61dd83fd0ab210f42b586d50d121b8c2be844d0a4e25ea01cc5610071012e1c0837e807303f40258525099200e42d185690abe0f5c1ed855d0f4a16ac3d887e70fe209cc4744039807215743d2403981fa012c01c84c900d21e2c37b82b703421e64063879707ae15a4179855f05021e743cd8513093a162447885be856f132415b44698f82056c44186ca82b702ac0ad40c7887a031a034c04b01fa01a215bc3db08d109ce32e827310f6264c1f8822d0b1a02443f784e30ab6124c444812880d313243c587a30b8e21c406583d707b61e5c3cc813500d103f60258039099203f42b0855f12761e5c3ce85ad0a260f5c2b48589111a08b4118879b04a202bc24e873b026616fc3d185c5056e1e622dfc55709d21cf22c4c3d70dee05dc0bf818903161ecc361879b0146213c2c482510f4616f62ab87b68acf0994117449382ee062c37587ee86ff0264203880c81fb012c07e893b06fe094426485610abe1e643ce83db10e61e8c24984e309d21db44f1879a892715ac2ac85ad0afe1c5436a849d0cde1e6c0c582310912024416c887c86ff15843a9822c81fb24ec02585b70ac203f215bc25104ce248c497828710d50ad6347809f0e910abe14189e881fb10f4483813f077e1e8c065809907fe1ef422785470d2227a430b828305520a1c07e892301c6087e133824a81971cec13e80ca82b7062411a40cb8e761f04116822f02fe2602034c43d077e157c3ce80690a261ef422785471349012e26480cb0ad215841eb83db0aba012c0ad821f0f4a1e643cb843d0b52241a10fc15b0992032c025855d0ad20f5c39487350e4e169c15b85671161056e26480cb009615742b483db07ae0ee42b0871d0f4a1e7c3cc87970f4610f42d7813f00d21ef42ad879b0316056a034c3f107fe1d0439d404b819615843c585610f3e13242ae856907b6157c2b0821d009605fc15a81c5043e0c3c2a1854509ba0d6c03481fd055d0ad633f81a706ee01a40fc82af85920b14138815c80970874264856907b60f5c2af856113f2281c0e3804b0925032e26485a30f5e0dfc2de87f9056a10f449285d10e3e1bec06382af07ae1cfc2df40c78702204c06580c70fee23e23d7c93b118215843d7879e9183168c460856711fa25b62b0879891fb173c49247298e5e0df43944567887a23f44838567056d241e09f881291fb10f42ab856b118604fc1e188fd0ac21e5c116823104a202bc36884030e7523f60c3893c9183168c26488c10e5e1cac1be818b0e520adc4468726856f15ac1dd855904620adc11648c19182062c475c5610f3523062d184c90ac21e7c3cd837d0f3204fc21e8813111a1e5a409c3c30ab20ff43de480d8ab223aa3dec44f0d0a1a1c33b881f1172031409447bb89d21c2434d86970bde1b544fe47b789d225dc38445bd8b7a17442e3880a8b7b1edc2e187ba86ff0dfc3de85bd0f6d1fe62e785d30f6d1fde4cc88b88503132417587a710260c641898349009a0a023dac6bb0ba2005a3d9c3a50746028c16a47af8b861e8a01cc56100721d4e0c3876c8e7f061c3b84725845e027c361472384e2))) (q (q (ReplayFast.packedGroup 6 0xe9a06ec5610342204201bc0dd12b600da06ec04f009202a4118818b068500de05480dd04621c9401b817f05aa0e9a468c55b11a125760c584bb0462029c382495b813a02ec06e48ff91fe1e020d0c56103410e5e1cb8688909b0eec426495388ba0f0417c8990920b081c46548ff8eee0e843c142c184c61e1a0d0c1a10fe90a0641d88ff0576241416041a18f72068414080a90fa216bc3db86e1105a08bc11887c9101e1e1413c81910e9e1ffc2ab87ee926302ec3624281834202a4471822e834306841408952922f02943a742819262245c46c41a1926202442d782810fda203c2ac843d07760e0405281a10e9d0a0649880910b5e1fb421e83bb07022364444826713fe1d3c14087fe9267099c1164931926624c24a9c7ed0fa2203c12a807a92631fb4498880e92a309643a747a789721e9a31ac43b12b515562aa8634929f26c4184465987020b7c32c87e6929316bc2ce82b70a2e1fda226c55b089924fe23582df132e11f2499c7c9045d24c603d825911aa1d3a497c55b0ffd245e44e8784889b0b7c301412f8ad610f42d786ad0da2276c36c812f02821a34430835f0899244e15c82bb040a050a488c2ad089d241e2c8858f09f6176a07ac0f502420412428c13904b22142482c205126523fe09581370bc923f61358944911710f44da434f869e222a476c58f0b22140c2ed48cf85be1a5440f8913119d23a6097844e91c7098c3c248d9813a029c36248d5814a242a460c2790f0918662b58618917b0e0437086e7103e198c4e146dd92be1b743db45b382fe0624362433b846206241a14113910608bc11680270d89006e19d801b0225142620b824489ef122c28484f7048a102c1d1442992e61ab2007c5b31011001e00780070d71058620a84290489046627a848a8217041c085811900fe0582056c425015916de2db88d891470f143ea47958f2a1d6c24f87628f2b12b425087d484eb1e5413a41518f2a05422ffc795127d0eae3ca85fe85331e5414c400d8f2a0032009c795002508363ca820c802b1e5400a42978f2a0a5a14dc7950535083e3ca820e84231e5410842ef8f2a228a035c79500d50a563ca829480db1e5403641478f2a051a07ac105021a0fb407a40ad815a0bbc1d548b9874600a41d248978822108c122409787460e9444b8096916b130c2b448b3895611e2458c58f083a103433f82449153170c3a644278fda1d3c213880e866b113c19a8450902f203c3c28949101118762e3881685b70b6c1c9461b8b8e09842c645238032148a0bec61d12650016002861b02f9224617c83b0911f09e44d54237866a2182046c08d046d21ae43588f680970efc025488d83aa08ca35ec8ad0af914ce29986bd136d222613e89aa910b099c11747e5832224023cac7e50ac21e5243dc205057921c641780768e4317143904815902a1baa436c2690f8512d63ff880909d2203a18ac31d062a12d401d48438ebe081c3f9483f8ad622a241bc18113f51dae3af875b0ed61d8a418c8a90f311ff641888370ff612943fe4837894212ac40148318ec21d9424e8762904b13a4240481d8b1a0d242c74043808623fa3b5c76507421daa354c09b0d511f3604987cc8cf708b411780ab0cf61db240ac51311091c86210858e8d3b06444fd437b898e0dea33dc09f03021b0a125c0ef0495193e369867b0c7918662018139087a0f044f44567880e0e041de880c8a5302942b341438c32050a28fc181031e1b22270c55b0cea1a741cc872108f90fbe0e884f30a3e1382181c3df0b110bee07783ee83df0d34294419d8b5a067208ac3cd102901ee1fe85590b4e15ac2c086cf109625ec1dd8677070210f41d886d50cde0e4c36c868d060622a40f788b9022a0d4c017844f089a01ec2f2864f05f60ccc2fd86670a260db22eec2cd0bb914a62d58528872f156c1cb47bb8ab61eea38ac5a50e29112e2d5844a860f0b34183427584ea26e240dc353139d20562db8994902716d4418476f805e1dba3fcc351122d1fde1a8881c8b7f16942df47f18aea27523d7c55911210b46168882485fb254c3d7422185fa08822dec5a50b79031e2d280c68fdf095c48247e7893a238a1f5c5b507d51f862d689ae8047130c01143838ade0e0a142c55905091f3e11c896a8f7b155c4fb4583893e160a062c0c101891ede2d7892e8f6316b44a847af84aa20fa3bcc7530f9d019e03180668eeb15844594771814a25723a9c4f90fc1141627a850485ff1de43ba42458fca0912075c34701d500ee01d82fe8e83170c440473f85be16342c784e307e2265c46a449588d6156c1c082f9077a0b7c24a865993b20e622f9c04f0be500f61de82f90702156c235849f05be11f4349869b0cee19642f783b506120e6405a803d0122037239ec19513461212394c5f30e4b029c0c48230898b13142b446fb81b6020401a46cb897a2232353c1d1049d1a7e17583a682bf013c070831b02be037233fc4f90b19197646380ce8bb3065c1194589898a173c2b4454b8c820afa29ac239108510d625182f90cee20ac4d483b4876f159440242fd898222f20fdc6a30dc623da0e1c03b05f9020e0418053038503261418930818b01942ae80390f221e943cf81fb0abe1e741a2879b018a0e843cc40c58946144c47182f90d421a9c34a882d0cb2198c0628797076e0f4c21a80c8876f) (ReplayFast.packedGroup 6 0x1864c48784808f0c142db8518803301843a783ff13c602643f1813f079216bc00c8809008e1ba437086e70c8e17c440f868d057e1f8406a839511d201f41cb82070a45011e00c88090f0a01843a783ff13c6026438787cb027e0f242d780470c7e1904322881f0c161a3418f80d50c6a23a422983630b3a01e440d4047827e16bc15f820703050066030874f07fe278c04c870f0fc604fc1e485af0a4a01d437486e10dce191c2f8881f0d1a0afc06a839511d2114c03e80190de20c141b680470cce08042fd40758a4a01843a783ff13c6026438787cb0fc604fc1e485af00ea18fc3208645103e182c346839501aa18d4474845300f21bc408c40758a4a1e14030874f07fe278c04c870f0fc604fc1e485af057e097434886870be2207c34a80d5072a01d416c831f13d2167421f81e9041601140da838d0fae0b8c3ff84b909190e3621d85af0b3a149438787cb1292201447384b109ae136449784790ffd0c7e2a388f284bb1d3c2d7884c830726243b34119860a1462030c0610bb61e142c7867f02c1018603087c1022501863b389e3027e16bc11c89f70d0a1a44343884b0c8e207c34a86d3057e0804102878508fe01841f888ec80c31e1428185af06a6278c09f870f0a4a03dc1e485790ae60c7c08c843f0c0201844ff86370d5e24bc3ff825d05c615dc1ca83930b3a0e34250844482330cc4388859f0a8e15dc1e385910fa20b641718161082a18b43ff8183023115ce3c285030f9616bc1a980f70af215cc4f487f70b2213540b045738aee15cc2ba825d0c72199223fc5af13c604fc11c89f70d22191c15f820504021b4c342884b06a617c434380f707921b5c048896b087a24bc3ff8773095a233a199c333066e11fa28cc36d0cd2199c32485fb0ae614624ffc7d713fb12e441a878493ef278c4fb89f987e2234e47687848ee716bc2bc87730b3e15dc12e4773808a16bc09f82390e1e0f2431b86390c021dcc2cf86e90be202e4069477387e215cc476877311a527de2d7813f0792211200dc099047218243058615103e190407f8395057620ec3e7801a93e31c744f7c5610e6122a613e88a9045d278e06e88c30be922a613e88830ee117d606e8730808f0f241ca845301aa01e4378830506da011c2fa866a8b6f16744f1859e866b101c41942e9879210f443e833505d114be21e8934889313e40e881de873b0fc41ff88a90b1d082e1ce820a86c70fec1b1845287c316bc40d85b707c2080c224852e93c710fc40d49d98d22114a136c26d11d907be0f7859c922316bc2ba843b1222167a06ec0dd0f7f24ec40840cd814a03320afc09d014e1a0a06ec15f01ba1e620cac5131056212c3df415f832a04e406e80a90f420f64081c55f007608bc19d83a510c6013c264815f020603824eac0a9067708c40c5833a87431e743cf83a10f21264e23f86d492bf21e4361447f8d2e19bc23f839282831b3c36d86d91096191c346859d02820af248bc187122e08d2474c43f11d107be15f814188a607a40f7407d82820afc03e84528f4f1e1413d878b9106186646c822e86a70d4c1a885a08273037409c87988a931a5423e413982721e2a240c95f046111ee23d8549090104e606e87571326065406e87a30152275439d89cf04b2100c09c856b0b5e20c430c86e90dc21e44323882d057a160417982070aae138c3cf87a70f35275606e89d1911e1db24e7c789045e26b6131876c93470aec31e884b1061264e0ca89a301521d5444e827b046a213c4c949a3934616bc0ca80dd135a248c3c488890f6e1cec374813904a6191c15e82070eda1e7c13d8740935b02a444240f3849203cc12748558e821e7a36ec5af0db906560ca878b81ba1e2a2dbc81b135a16721f0c5a10b3e15d440d43c793d2113c2a88854872f0f1c2db4195832a268c06e8797087a0e5a079c12101e50e5e06e83e1072e1e8c12c807a872f0e5c141878904ce2214124822d013a029c4dcc1730d850e5e0e383ff0b5e26e43cf85c30ad212dc261879b0f220e5c42649b98b5e144c2d089b90dcd24d61038513126a0afa4aac0a712a91a96117822d013a029c0c086a493871e043a088029377029406d462d81da1a9c0094195934603743cb873b087a03740ca879b0c5a156c2d788890f460ff448686e1105a2354356419581ba0654316c5290f1106562d781950f460ff42ac890d0dc220b4356876d04aa248c05287e4832b029413e82350f820652039c45300e603ea0f7c07d00c207bc316820a914f060445349b98d1a213621e884c936709543e88785120221b40c786c49363063c35c499780f2114a1f0c0dd07c20f643d04857840e215c4db43e181ba0f843cc488b840a04dc15f43e181ba1e2c4cb80dd07c2268a419c55904b220ca1f0c3e10b5e0ee43cb873b0f2210f442686850cee222c17c81c6935f10f44f4483390661ab24d4c78504f608bc44e88d8934b064411649a381ba1e824cbc99707b21e1413c8622832b06140ca499984fa188a012c02505e9265e07b8997014a259c117457b8af60e4a4cbc0dd0f2e22243d188d500f5265627d85c30b19264e0c786809323201425387d692fb05dc23e48bd8906163241fc43d07fa22f441f497b89f21db224cc50f033212620cac1950d851e261438788925f24bc3f64977832a0614362496b91ba1e124afc3430056)) (q (ReplayFast.packedGroup 6 0x203c3e48595054e000400c81e9008e0a3406e825d101e05dc11a809113f216bc1e480e9027e1c3c0c18079005a035436988490c0e182430582071096207c344835312220c7c1ca8453089e0b3437885190f0a20244a482df100a12c43ff4047800205dc023822c80e721a44db4047803207a41368923050a01cc153859501ba09cc42980470c9502ae3a88527046a220c05542738e661c6445486dd0e2d01ce1428273054e01ca139c28500320a9c2ca80dd0e6609cc38c428584da248c00c8285051a011c147864b12990a3e4ce8000815702ac3a8428d854e165406e80190e6600040bb88ae850b00640008177054e165406e8239079d09b600c81b7000107a6000801903d20a1c3e881771266203a12ec2390e6107a61438923036f05dc1168267058106ce3e3874e82831e140a0874e83070f242d780e9036600b44244019836e0a9c2ca80dd03d100062ca82a70716000400c818310a507be0c388ee83d3046403d41bd84c6269207dc25104b2242c07d86f883071654153838b030606de0db83fd0ab216bc343881f105a1ab44858091025106de21e83ea836b17e444189828307006406e88c28233096438b86f91216046438d413d8ad618f431f884b105a16742be850f113500662d7800101ba006409e82b105521cc41e4880f0f4215ac1fe85590eea1b4209ec5af0bea0f2409f82390fc61f2c387880f0ad60ff42ac89e9087610fc0c1813d0fa1060e3c285f90ecd050643687c6827b09540a086ac8033037400085d7027a006414381618f0a17e43e840ab81561b2208cc86d0ee100662d78731079204fc387880f0ad60ff42ac88131066094412a87850fa21d3c0c3886d0f8e1f943ff80190d0a1a44343884b0c8e20b42ce82bf0afa143c0ff84e3096a23242a0853d0c0a0dea00cc7850f9616bc1fe856b13d210ec1a885590352114c1ae81610232202410a818300321b84416857d09c615040ef854503a20734259835a830715ac31e863f109620b448a41198b5e15ac4f4843b023213a42db829d0af904f606e8001027a1cc43b385af027e1c3c1e48289051606d404c880f0ab209643a287af0daa1f8c3e5863f0c121a1c337828113be14d401f88cd0c9a060c17441b58b5e04fc38783c905120a2c143880f07fa15643f187cb0e9e1e143e8826510da1f1c46e87ff036a1ab436d86d90c8e1a344f989df040e060a0dac2870fa21d3c132886d0f8e0a0c37989b2830717a4335855907fa15ac31a845302c221841b684e705be264c2be41618ab213b41998908827b037400085d70e6216bc09f8767027a0ffc419880e827b04f42d7813f0e1e0f240b0863d0c7e1904322884b103e20b4310868d06a618d43e5880f101215ac1fe85590b3a15f43e684530a1e135c271835d066e150429d83210cca13bc0ff849b0d5e258c0f681b7088a066c2f341618e9e1b4c0b0878510da1f1c48541618df2203a09ec7670b5e04fc38783c9040e1f2c40788490ad60ff431e863f13d20464425882d08760a142db40198b5e23a40f74001800225b400c41178cba0afa00cc7f50003278c00082670032248c32580d1008f0ffc04c8287027e0f242d7804711ad00663e4800193c6006400080d1847201ce2b08057818a1d5a023c161005b1914346813f079216bc03c80468003006406e800105060a1c491821f005a03dc442808b0ac202cc3d6876c805b087c117808b0ac21db43088980800300644f183c90b5e01cc000802d01a208bc04880e900ae220c1f8858f073a170c04fc09f037903a609f813d040a182c2a540d1827e16bc10482bf0c7a212c48e402d87e2248c2c785c30b22060c09f83c90b5e08241b582bf0c8a1a3421e84508003278c00c807307e60fec1ff8673036a0004001c561008100062bb813f079216bc08b863d0c7e1904319884b103e182c1a9828f0b3a0a34016851110360344000800301d1045e09f85af0da60afc103811705f906d61f889230b1e170c2c881b503070e743c1818310da08cc4bf81bd8156005a0dac3f10b22138c09f83c90b5e15840da82bf0c7a1904425860b005a033c1f983fb0b5e0d4c09f878d01720f820dac92307fe08bc10380fb836a220c2fc80fb045906d639b875510da027c055868083070e743c181d50c561d4a0b0c6410c8a182c346899701a90466104836b11b60afa08bc22f110608b44c480fb804e260a039c073124616bc09f83c90aee26ba074c54d01d101e62d7843f11d227a4343881f063d01ce0398561141601e2023c3c908a618d431e863f0c82212c40f860b008d01e63ab8207008101ce09f83c90b5e0afc31e863f0c821914425881f0c161a34474845300e601e433980d480e70f2422986350ce6011e1e4802d06a603541ca831f0de20b3402340578eaa1d043b2404190aa1db200cc9e300320a0c143804104721f443b3821f110a022c089404180320a1c02083f107fe1f443c2826d0e9d01064f185af027e1c3c00c828905160a1c14183c90fc61f443c28919043e23b407183ed02c210b43a78331103a02642ed852513121d9c07d80570082182430586150d1201ca02bc5e90bf619ac2fb836d00ae276207dc0990fc604fc1e485af0dae045c155801a80af17c430b803f00ae03ea08bc3010132011436b81170c1a1ffc2f684b1132206f200cc9e3003201f611c80758ece) (ReplayFast.packedGroup 6 0xa1c129886a809b007406882390ece203c2ac85a90ad601e4404804d031612ec07d82310122121c24484e305b205cc2bf413d831608c404884bb01820c040c681a30f8e0c7c3a7404d81a21e842b2801d01a208e43b38805036201340f4810f830e08c2026c091005a034400e807910121f5c1b982390ece131c407856b0b5215643d087e30e1e1c4407d81e9030e085444c85f9045a070402687d104f20694143874f00da04cc1588407021e1b3c36d813d1096185c15e82b701fe01c410541e981a21e120d8c0d1101e007406887ff04721d9c2d483cb05be1e140c3822d0bf209e43e8891f0e9d01e600e80d1101e1e8411c876703621f5c0f484c1076e08e43b3818b046203ec2b585a90ab201e42bf86cf10961ec40b040958bf21e1203cc56b0b52138c03c87850f8e06f404a41e981a2149440785590f421ffc25a83b70b52127414e82a90e2906c606887a1076e0074068880f0ad616a411c87670362062c1168785037a09e404ac7d1012a1d3a0d8c52501a2203c2b585a90ab21ffc25a829d05520b4a068c2a701a200720d6c5a90b5a202a0c6c9cb010505ce456887c81d30a9c068409585620a1c28e401d803a02542d4880f13521cc204ac01d0ac21c7401685ad012a0c0c3cf4095805a157c1ef85ad0f3a1e7c1be89dd035a1e4200ec1b1003a1e82002c4a909d20b7c158840704b21b54198866f0d2e11dc2a9846d000900f60a780a501c100762af803c800b0e6c00e8095000900f60748173031a00f4402802d03e220240f4828f05d21f5a147c38b06020aaa0f4c1e90fae013c0f88809098e22643c241e983d215ac3ff82df0f0a061c066874f03eb0e041de833283e307c40c581e90ad62284370882d05621d3c066878483e307d40f4c7a7101d00f60c68173036203a4016838b054e06dc01e41db8992013c16b8728836f0c0c1ef818b097e06dc504848705ae013c22f81f111be0c6c0ed8375044500f601e802d07be1c941c5803b0f2213242f9403d87160c040db803d0ff607a440389890f0107a616f83bd070215ac19983370e9626f43c0403d805a0c0c01e879e836f062c25f853703d100f6180802d07be0e2c39281e903ea0a3c2bb8923007a20041338879060900f60db803c851f2284372879b0c5e1f9a0fac56b03e9097636a86970b0507d645086e1105a156414e82b1058107a60c584bf0e0906360d8871c82e706c4074871d0f4200b43ce818d0f2207a41be879f0a8e15ac2bb87a31246224c2e288891266099c442849b097a05dc43c858d0b1e029c3cd84e3081a2054079820702e61a020f4c02d0f3a0f7c0c6879106fa1e7c45086e1105a07a425e88730f460ac44e8873a83d31e743cf879b0ab60a743d1876d04f6225444e818f12bd06363ce802d07020ef40c685470ad615dc3d1892311261714499826709361cfc2c684830f35063601683df031a1e7c4ee81ad8f3600f40bb8231012207a40d68756831b128c1de838105f222842898195138a1b9c37288410d6600c4331862f06a20a3c12e875680ab2014180849b093e128c3ff88090b9213ec1b6818d00aa0c9c1b881f486db12ec27d8484836306c41a9436b8f0a0d8e0c781810d890d4e2b083b6866f0244052831f0e950cce2ac840712e60ac2198c55905be13a44c28824863f09642b343058d1e0d043d442cf8b1e16342068500836306c411dc56113de26a440741b18ac2123c4f780e9005a0b3c0d8823b05f90ace3a182b30eed0bf63eb880905d30f7402784c706e600ec18d423b836203a44f78561059e0e2c180823b05572574404423b836206a42b5856113de03a43ff823b0c620aac15882db8e9e1e1413c891685571f8c3e5856b0d9e1b544258697121a16742c1851709da110419041b181d227bc2b081b1059e0aac166c9ff10110aae4f785610ad60b3407489ef0ac215ac36786db0daa212c323866f121a167415b85170f961c3c3b382ab04db156412c840705d209b20d8c7ff036212843b341b18ffe15ac01682db03620ac406dc7d70f0a1d3c1ee80da836315ac01686cf0db61b5442586470d2e24342ce82b70a2e1d9c3eb878507ba06c43a780db829e029406680db031e060449841b18e1e1f2c2ac825903620ba427687f885d304dc43d41b18e1e1f2c235847708f20b8c0d882bd026e1fe216dc56b0ab200b418082db05621d3c06c88d5137d052e34a897c81b31d3c3c2814f014a033413c818f0302052c362803501b10b6e2ac86cf0daa20ac34b87670ffe11ac16f847d035a1172169c5590afe1b5434b85830ffd0b3e2b588a10dc220b4166c2b105550a7624e84e905390b063a4877f0567061c06642b18ab2096441e42ab8f0a223c3a7429d8ad61c5415989e484bb081c1de82f9051a110c0ce825c851f0b3c1698490851b0e041de8890850b01b40fe854284e715ec2c1426d87021fe41de82da84bb0be428984a30fe214c42968491066e0da4237886083d3127c24a41858a2612742df410b8b661d9a074c0e9021626b43c4410b850e1f4413185610f0903a6074810b0307060c116417f830a061c0bf8189831218ea0c2c755031e060434041838f0a060430c410b8e6203a6117822d004e230c43c85610d8606043b64079830a121a023c0ed0216023a016c00100331e642b087f480030064023800100ea203a000c0470032)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae2ac80030ffe001628985bf040e0022001c04b0006001401680ab01a3173c1be83448157000c002802d015603362e2809f068902ae0168003000a06b42b080ab07020efc06881ad0f3e000c002818b097e1e8c2ac856b11e20332068c56103521e243d1856b031603ec1bf88fb0e7502ae2b0838b054e02aa066c8a1090e1b8427189c8815706dc38e4083897e062c1108082806b128c17c89c50ad61e8a002c0350009027e26480fc806b000c2b084fc800b214c0028561000600b41be856b0b5200d40f7876c80470ef44684009893a144c274856b00ee16f40c289750d9e0824101834d1056212c36f859d006205940684005835a000c00e80050012202c0118923050e06943a689691106027c11740238926000a004c005000606b400e80091246008c4008287034a050a011c003035a00742ad80230097157c2b0879c8047248c2bb87b10dd21b84323882d1282008c3c38751030e09e4055402389d21be42bf4009835a17e40d480090f0e15ac07d804b0e71002607b826502b606d2002c003035a06a400e802d0012248c2bb8287000a202c38587df0e5e1be42af88030f06061c066874d01ce101c36786db1066212c323813702560adc10582b8800b008c00280b38abe1fea002c023050e15dc00181a9003a00b4223838b0ab60de41ef81db0abe1f5440387dd0e0e1f140d884e900ee001408840238aee000c016838b0f621b8441681690ab602cc01183db03b505a6400872b01ce0b02059c7b10dc220b42bb80030ab6008c05987d901ce0aca059c577050e001a011c7330232183a004c38b0bf200241ed81db0e3500262fc81ad0e3614a42af87830f021ddc39c877f0f0e15ac15884e904b9001e45088470fcd000e4ac802d000e171400e80030abe05a40608023001212f42b0889f046e17140598267056a248a059c58f0b1a207420684f5124d0026003802d0b8a000c0b480c100460e2c004892305fe157c00e85610f3e24143ce40098b8a05b4133858f0b1a2074206800909f2004c00680f3016622320b4c007005a171400188f5005a000c1be8007005a00740b489230b8a0bfc491855f049e0ad418189050e5e08b444e8879031e005a181c72d045a227443c89b0856b1e0c4828780849f248c13d8783120a1d620b4c5c502da099c2c7858d103a103400484f9002603cc0ea89328013143426f824f01e60024008808b0bb1000e0b4802d000e0074001819f8b2a0e2c139828f033e0bba147c5c5051d08de1288236833f17142af8305033e248c43b82b50e420c0a0cfc16d0b1a163c40e84f5081a141438985ad033d0c1613e826704f6248c15a83038e9a24143a542b585ae16b43c1400382d200b400382b5000620a42e288208007000c00342ff84a609443908228800723ac292800304fa09ec39c83cb01322334304881f11a10ad615a82ef8ac21e4215ac169000e0ad4016422984a21c0c177858f04521632177c41d0a16164a16bc8cd118e250215ac5c50ac21e7c2d682b504a2163c2c6881d081a25ec49342b5833e1cec154c27d0e4105a60b4802d000e17141c589a1000e157c29282a90f0209ec4e142a9805a17142b087910f36129c2ad8381077a24a439f428f896e13ec2af873d090d08a627c840d0e2505a60168007003a15840b4855f0e3a08a4139c5c504a221dc11bc58d0b1e207427a840d05fd08a61ef85c50f3e1e7448289230ad224cc13388bc82d3158401680070e3a157c0b4416d884222920b4c4cd1125001e42989590abe001a0a5c5e30bc2189c12181eb12c1013632d86e906120ebc48640218c8e18943e7883b0bfa08a40b4816d0371001e01080c1005a0134003802385ae008a003c04d000e1584052c4b7106a1db2003c0210ac208dc3cd801d0b5206940168795014a094412a8923000e1e441e58045032d001e3a580070f0102963c8879d0b52156416f8045077e0e042b582f90f261e343b6844d0612052c21786510cb6194c491884b0c8e1aa41c282b7014908de2b585a90f121e6c3ce87910f2a0f2c022876d02971e4416f846b0ab200d40fa82f910da0c24147814b0ca5065e16f855907020be41848653103e1a5413940bf808a16a431e86510d9e1f3c096883b061a1ab43de8236814b1f3c3b7401b879616a400d4021809a0084177802c80430134016837d004100f64d582a8804315842b585a9005a1c740108035856a1e6a010c3df029e029401e89bb135608c413c8021032e00d40088063017d0ad63c882b50e750bbe2b0871d05a70f7c4ee42b585be07d200dc133080e006c46641e98d9e1b6c425864703d224320a1c77f0e9209e4116822f031e060415a404d8abe0132088c56b0d9e1b6c42586470b3a243415c82bb0a2a0444104814285531a9439c429d81da0a7408341af88ee15f40d7838f07220352003c86d000e25c4480818f0d7203b414e84dd020e0164177429d881e107c316428f8e7625fc4c08900809b15843d18561009a1d5a0f8c17f045901362b081ad009a1e7a0f4c83b05760444489404d8ab20074026879c8363096437c85290e95013610384a50eda06c43cd819111e201320d8c4e9030a267c40a41a582660cd20cfc8cd118e14d20bec2590a6a20bc1584173883e0432068c17d033d018610388c4809b24140de8922803b007406882390ece018402640798b5a) (ReplayFast.packedGroup 6 0x218405c8208821f10e41fa85ea82071144345830a81c30e8c45c80a105a9013e17c84a10ad616a4103819d009e2382018c561006202ec0e3802901c2043c3ad87d30786040a087c029078a1d5c081c029020604c415380c501ba043a098c7890e7604be1328622821f1d1c4b384688207155c063879881c30f4c00487570b121e7a00bc0b10146005a018c0310095031e2b5843d036d010e2ab85a909d221c429a4031817615843c880290aae1e4c3c680310dea1cec02180af10be1e62018c0c70ad616a437a8030818f1e4c3c686f5018d00c617c83c502f205ec11c8557026600c42bf87bd13c211d4276866105a2180c2f180b7076900c636786db1056191c495845c805f00bc0188952808708e402180dd887a193a063c2f9078a0114250846b047216a409988270402081406383f908120374303861f007e034c0dc819b0edd03762d4882b1096124428b87f913a62432063c133078a011411c85570ad616a409b86ad05c21b3c36d882b0c8e17c422e828101a6066c49b40bb8006250a054c40b0a11027e20c85c50261025e24b859c809f144c2b5882b0d461acc371852d0a62252c27284eb06d21fe2024c5c50832027c04b404387820a242d784a705f2266c0218517080204ba021c5af05f2266c101851713a6010c32a89de8057011c212841302e500a6014802b0f4100a605d8595054e00a4063804901ba02a442c804f0ed101262ca82a701ba0a9c0a780490eca013e1ec80a9020501260548049131e27043aa4049821e0f6405483a50092038422c886313a9012602780490685043e087855f0ec5043e054890b00121d84087877e818f02ec014802b0b2a0a9c0d480c7027202a442c87a2818f06a405d8595054e04e405d80290056053c06381c6829f0f6405482d306fa1202063c0bb005200ac0a780c713821db2063c02b0f3e081c063879a829f02a44e74029805200ac3cb40bb80561c7201bc0af115500ae01482a7005627bc2b087ed0ece00dc1ea81a08013155c2d48008805700ac11d403d8a3e1e1a015c3530ad616a40d480290b2a0a9c4f780dd0ac21fb405483d5007a08c40bb83a7074a0b6401583f1026e02ec3ff41378aae1284235847d0d32160205dc97705d602ec37d895a805300a400185a9101e045e016801f01e22022085c6a10cf212442cb89b481e31f240d840d98b3a111426d84d9116e0e042aa402981b200a206dc1b506c5036600187310aca26a4001880f01e21f442bb8731022e042c16d87d10aee000c407810b100a09542ac87310fc61c3c00f8809005a111c00e876703d216041f880d90b3e1b9c331828d01b50366398874f029e10dc12380d88217000c40285590e621f2c387802d003a007c11b82b1021604dc36786db0daa1d9c42586470cde1a5c2ce859f056e145c13687f9059a1ffc23584a105c613b423b4117850e1f44078c00301e21cc2085c38105fa0ef417e880907160ccc17482df05561ffa078c78504c6060a00fc01f0051022e3b388830f821f1c0858234803f15840b0801f00e9009e1418789043e099c49988850492009c04589b8803f007c014c0030f41007e2b28029005a15840b28239040e05842bc80c10b5a201400f87d10f62232c37482530c8e1d3c15f8421024e16ea00fc16104ce15844028711005200b400f82a1053e01b4078874f0842051c3a78785028225ba078c165077e129411c82070b5a04cc04c82bf022e24d431e83af0329007e01d816104ce158401681a90a4a03c4265824f003d00a62b282870fa20a0c0b08267005a158401480f182c203c42c8841d081a091412ec9190f0903c62838784805309740d4803b0ac214942658161050600b42b0801f84ce092410f87d70f0a18444588919003e24041b181d501e2164420e8244803f022c3628029003e0c5c22d831884bb06a40b085610a4a0c04268824f113e1e12127c561100a05941e584af008a15843ff87e705f20b7c4a741618a4a05820b2c52502ca058400189a8825f0f0409742098b5e08220cbc3bd032d08de2d4833483df156c0f741db893e076a110c5a506c108261e189ea84070fd44ed4197893e065a0f7c3bd0cb1076e2ad893e834b16a40d241b78b6a21420cec4a5033906d6134829c8363172416741af850e1b72034c5a500d10616135844880af243c02b403380660d3a0bec263114d05ce134862c82db09c433d4025868e00920b2c0030e610586001880f0157000c404801d02ca06b40b081a50156000c3c281ef0e9d05a643687110496092437981cd03a21b140a38169048905860b080aa82d3016c0b94161850e000c0b041658156000c0d6816502d20b6c39841698ad6000c15886cf10962284073416581560a1c00187310fa2238c3c5415b84aa050e12c8118815702ac00180e7900a15943d040ab835a000c05580e7101e000c40480030ece15ac001801d02fa044408c412b8ab21f3c4f386ac82331e143e881410fc9044612a890481cf000c40780ab000620240018767000600743c281bd007a24143e840ab835a039c0558003101d02ae00180ab101103f62ac840509da15f2055c48f0ffa02ac00187ff00061d9c274846b0a2615ac2ac801d040e031c2968815055a1acc35f86b5105617c434a882d035e1b7a073c003101e039c01ec25904a200f408c40e7891e1ff40d680031012)) (q (ReplayFast.packedGroup 6 0x1cea043c41907a6171415f863d0c82212c305859f01aa10dc048846508c222fc19f808706a9020e00187ea80c716bc2d687f280bb14942e1858d0b1e13c420887788083099c05d898d0ac2015c03087570f221e6409f85af087a215c02040218042006a018c8ff0ef900862b08026803700c43d08031101e00840ad801a80a702c405186c4807f228415b820a8037008401887d7003600fc2ca8565100a014c3f682f9101e16a401480c1054e062c11880b1014602bc362874f034604cc0c6849b097620240ca863d057a07fc3c281bd011100fe018802100361f5c02987ed004200fc018801b0aca20143eb8029078a0a1c3e882830182062c09782310e9e024405880a302661b140d18887031a02d425d80cf1012181c289843480a700a4407856b0b5202ac09e880e807f0a1c3e8828300360084018802901820a9c00e87ed031606f411880b101461b140d18887031a05d405e84bb03a6018c0298223037d006e02e8031101e006c3e887d70ece00843c2803f0d3a1d3a01fc78500520f1412a8287008a08e42b585a90fc61c3c3e5813311ae273431e863f0c8202d405b8633109620b43058621121a167401f80d508820244041854d048222dc07181eb09b6023c3c7816302ce05ac362819303720bc4404849b0919020e2b580770d5a0cf426b80f90cca090c120816f0bcd0176018801b0fa200a43b382390fae203c2d487ed05ae1d3c00f88090796156402280210f0a13fc1c087670fae064413c84b1046a20144c8809105f2122c16c866d0731006e0188767003608f40108031101e050c01887d700520f1411e80450472008440785a90f0a04643f2813301221c0415d401b803600841418031005f1e143f282630162028c30886c4803700c43f6801b00021fd200dc0310fae00a43f6880f050608f43b380210fc61c3c027801b02310086018880f00ba1f44143802f00521f5c01087f5079a1ffc2ab85a901820f9c063883f0e9e1fb4057833a80bb0254017404d809a02e2017c0310f4200c43eb80290ece00843fa813f101e1ffc01780830fa100be0188767006200a440787ff00421fd43c287d7079a04fc2ab85a90fc61f2c060859507ce10f401780c7005a04c4402874f0fda20241f7804d01720914150841306b20bea026c86d084a017405680a0804300c440787ff054e00a406080210fa20a1c12a804d012e1fb43d087850fae1f8c38787cb0b2a02240ff82150442202204dc84f022502260c382310162028c36281a3037e05d402981cb00c60a8c0448886812f00c43d08031003a203c2d487d700520f2c16f891f04aa0e0c0d482870fc61c3c3e58093025a0aec15c813b06a6007c2b585a9093e0be4105851b03ce025a049c3810aae15ac31e863f0c66212c40f8385121a167443e84430126026c0a5404d80621d9c01880210fa21ffc40780290f0a1f5c02687ed004a020e3f1870f010600a2012c12702661d3c13c841b015e00940864083878a011411c8255050e155c2b585a90576273431e863f109620b448687bd0d5a0fa41d683850105013601880210fa21ffc014823900621f5c1e5880f04aa1f8c25682df0aae1c3c3e585a9070602fc425838b008a0a1c2b580c107ca0e04486859d085210dc22183f1080a0134093846306ba0c3432d86530c8e1a54416883b117604aa026c255050e16a415d89cd0c8e0132010c095004102e6134891b04960912050c6c50142137204ac031012900d63a7803512361e12010c0310ece1e840108352814b1e14131871104b2013c3a78141053e20e4035c14701b500d63c2874f028200d202cc2651071013e12882590f0a1d3c0a08168804300c43eb87ff00421fb401483c5008a12b4223880f0b521f8c38787cb009e0be403580a50c0e18f4328830906160b74037823901a60afc05c8201040a0162052c0310fae203c3ff844700d616a4425890d088211ac17c84ad1056124428b845d03361e1401087ed0fc61c3c014806f010609643a78141083626cc26e8025804a0ea2041c3c5008a12b411c85a90576273432380b7060e0132037c785024e04cc3a7814101b627ea035c5a90f0a0be438787cb009e00a41e28045095a1c443f1828b0512020c31e865106120c2c16e805900de1f3c035895081070be423584ad0aae19dc415845d0922066c2cc851707620e1c1c483070612194c34a847708fa13b40bd82d080b317ec333836e804308f4407856b0b521c443f1870f005202ac16f81f50e9e05043c28269004220141f7803505420a7c107806d028e016406d81dd020900d6134824b048a240420f805d09ba0d8a010c38105be0f1402284ad0472155c2b585a908d60be40cb844d085e0c2405c80b70ca2196c01086aa8063214c01a80310ac2157c3cc80a5074101861e283c30fa500d62d48031005201842b08a0d0f121584060808301a206642af87910f3a00d43cf4061806200a403087d10ac21d5c2af80a50f3a015c088879e80c302ec01880290ac204e4052855f0eae1e7c02b856b0b521e74030876d0506098c3f280b1014618443614057854e015a070c0e1074900be21e802f021d00c642988eb006202ec2b08138829f22e43d9413984b2094409bc6230e7504c625684e9040e0d94299410f808a0f0c21e813f047215ac2d484a105f2266c28b851b02060d7c1b3810f13a6) (ReplayFast.packedGroup 6 0x2304045401d8042001400e8029034a009c3e88255000a007401481a50ab2007c2b585a90e1e1f2c01880330c7a18fc320884b105a1884486859d01fa01dc3de84410126197c239847503d900ce002801d0ab2007c2b585a90fc61c3c3e58001060200a43e7883b057604b42f485e500661ac401a80fd0f7a04aa01ac3bf0d9e1b5433b884b0cde10bc06c80b7018608942f182e510f900c6002801d005206943a7878504f20e041df856b0b521f8c38787cb00020c0423580310f9e20ec09685e90bfa00d41fb84050cca1ef428b89f4806b156440686c1044a177a018c46b09420e041df85590ad618f431f8647109620b4354822709c2243407e87bd08821772013c74f0f0a09e4388803502820a7c0358232804300141c08029077e15ac2d48283050e1f44027837f0069001605d80050352008442781f0800b15843ab855f004200c400280270b5e018c3a0877c804f02ec002802100ba000405d83d7000a00dc014856100ae00c44968799004e1e7c297879c804f009c0024031800a00844c680ba800b157c00080bb07ae00142b080290042030401d87a3008201140184041805216a42b5825504b21f4406082a70f321db439d813f078610f40578059106e063c361804707e20abc37940318f461e6c2ab856b0b5200a43cc86f7027e0f0c21e80c70da21db439d83f1006100162af802901820004010856106fa02ec1eb803b00820014022c4bd05d60c6418980850d3e02c402840418f46096409b4031906e0382002c7fd000a1e7a010c021005203a42b0825100521e644d680030fa100162d6879b0f461e742ab8004804302ec00080210abe094401480410ac2099c13d837d00ae1f443c18781120a1d52010c0bb00020f6c01082eb0d9608ac1d3402180020df40108924804b0b9c23e8179039208fa010c0250fa20944014800106fa00840d680310f0e09e43a889410c7a212c3d8870c806300041ed8251005200c40d4855f10ba00e44a0874900121d2a01cc5770c7a18fc425882d0f6223943fd40318aee0a1c12880310072081c15c863f105a23943bf82790e9100e639b82790ea900c62bb8029128218f431f884b105a1ec447280b2804b098c49e4021800200a406082390072157c3b087690dde1d943b187fd0aae1c5200dc029000e00743f640078472026c3b34003850e01ca000c03100421f4400385950006006c2bc82a7004a1fd400081af0e9e109c13e8906804b006c0038003004a06c4404801f0fda10644a287848063006c001807d0051008600380030fae00a41e2859500360a9c01080310fea000409f85af087a1fb4022890707e2225c22786910c8e012415f81ff0f0a06440c2404985060972022c267003500c6001801b000e099c0d88809003e1fb420c88fd0f090086001801b005208e400e87670fda099c04d4007800e000c00d80210fea00043f687c90135008601080070006026c012c0030f92006a010c0210fa20a1c00d800700061ffc3eb8029078a16543f6801f003a20240d8827d0e9e02640118675103e1e84323856511ae201402a846b05f2042a010c01b000e000c13381b11012007c04d87ec800f00a400180070fea006c2ca802107161d9c11c8579054e1f2401287d1035e109c46940258006001c3fa801b005204fc3e487d7078a008421e8025101216bc2bc8785102e140c44b83ef087a1ffc3eb8767095a01141e28711100a133c17c899b0f42040c287835d0a7e2464150820e804b16bc014813f00061d9c11c87d7003604544db885701221a443d582350c4a271a003c01b0006008420c80070b92023c3c2400780621f442bb8287000600843ff87d70ece12b401480450472070c40484d30b5a081c003880500920afc0128784809318f4320884b0c42167424c81ba8063006c001802108321ffc3eb8767095a099c0d8858f0b2220242d184e3040e039c3f38513023d0086001801b022e1fb2001c029003600840018041018200c443a80650b8615844c480490fa201843be404984ce2194442403180360084001802900921f4402082a7006203143cc8061835e032a018c9890aca00c2024c2670bf20d04499884f0311010606683d30091000e010801b000626243bd40078b5a001a010c021003600a402080610fa2256411c8083010e26542b0825104f609f43be85af125a15dc4d14087812a020e2ca8083013e0a3a041c239033e020c2b082a90abe1e4411c8577008a1e7c39d85ad040e04cc03c88a3010d020e041855f04e624143f440618b2a0184001875d04ce26544c6855f0ed50186133899500c215842af83a10f31018611c85c5131a067c2c7881d0b1a103427a858a8083008400d8029008201843e8407393da1eda030c2ef017615dc044806100e6170c04b875f027e16bc21e89e907e2023c3aa4097812e170c13e885a812f08e42b0873b035e1e62039c08900c2018c04b87650ebe10f43db813f00e5025e04480958176266411c80630aee24b404a82bf0c7a212c2b08830812b081c42181af0e99022605d85c50ac2106404485ad0f3e1db4047c27b0c25022605d82a90ac2015c0208757008a022439d8133078a17142bb808f0576235c114408f88320f4c2e2863d0c82212c305859f01aa10dc0488461117e269c1b882f5103213c400640898ac20f142bb879f008a015c10380870266))) (q (q (ReplayFast.packedGroup 6 0x1dc400e81d70469005603880df002a0064188856881a3086406140938ad61b5435b86e30afa14ac2cd83f10125033e2e888b4806b0b1c16582a5024607cc01a40cd84ee030a05fc0bf0f4100e603982c7058a022c01c40cb816208ba063c0b105d903164b2822e8153009430d83490151030e49e8784817f02f43b381530f0902f63dc80010ac6204205dc3fd0f7502e6235849f0591004e02180450082028400940b79022169440740b582da1cea01bc25f012a022c0478047006e00d40e6834b049a0fb42194093886e0d7404940a98a1a0cb404f403b8116023c023803b058901fe0f281df00fe046c05440ad84de255405640b392861fb2033c29104c6009c1628067008d02b643c86cc8157022c0478034815307dc01a408580f2021449340a5814a199201fc08f007d02963f185610f25002627480088037155c00d40a3888e0572050c4470861027e223842c8137111c2154097888e0f8a04ac4470649006623380188127118400c408f82b20062045c149003102262078018810f103400c408588160062041c455003102060ab801880fb115c00c4079882e006203bc41f003101d620e801880e7175400c407187be0062037c5d3003101b61e9801880d7055400c40658b9a0062031c3db00310186137822e80a3097c013814500a2011c14982c480bb156416f84ad08f61a6c34b85ef0daa16141cd40078ab2101c35e8006805b148401a40118022073c43680f2804f00b4013400b805a002a02cc02d029d015e016835680ab00b413a4051805a0542027c02d0bfd013601683aa809300b414c4047805a0832022c02d0651010e016832a808300b4191403f805a0a5a01dc02d053500e60168210806f00b414a4035805a01b2019c00112761b12018c67d0ad100ae247802a8017123c005402d805a1bda017c5cb110100b62b08710805707f41ad40098db21a6c004402984ee19fa013c2cb058e085c14a402584c21bf2005c4c7043a0b14165802502e2002c0e24025823602041878284804319bc010401594062812009c32f002a003400982d507450086344801e803b046c07a401b8ada139c2be400b83f2069a004c57d0a9e22ca003c0990ab2240a002c0010f7e000449d85630f41000e49d8001800a1e840058009000a000400182eb0f0a141c0c8848a80070024005838b0af200142ca82a700061d3c21380070f0a09fc47640078002001400583d1004e000e00287ff000e00143fa85af005204cc07b800900161654153801d0f0a09ec4c4801b0ece008447683f10822225c01287d104a6000a012c7850fea0fbc0e88919100a03cc141846b0942028c1d3823305b205dc1e1843d003e27a434385470a91008600280090f0a09ec00d85250b5e00a4099800b0af21f8c38787cb077210f40d787d1102e0fc444b839f003e13541f7804904661a143488687100a27a40bb86771096191c312869508d612842a385510aea168444581ed08f211f41d98339128d007e1e18844803b002400580050b2a0a9c2ed878504f6163c33f8896800f0014004800b000e20242e488190a061e12003c00b001200a40998005003e007400382670fa201e41a9401f840e01d200ec0050ffe00742d68009001610640148133057e190c32b878504f626242c8876709c612ac296851306a500760058005006a1e12005c0050fda00b400287ed003e20240788009803a00040058005101e056c00487f5005200843b3823901ba0074005800505060a1c01787d0801700143ff80050f420074002880f0f0a009412a800b0fa10096002880f0aae00243fa8029004a03740028785003a00a400487f5027e203c2b585a90fc61c3c11c800700161d9c13c87d1030e1d3c3f7823108061b3c36d80911096191c30b80ff057a03940388565007e2012012c0050f0a009400e880f0aae00a400487f505060a1c3e8804d0e9e0f0c0634025803a00141dc80090fea203c2ab80c70e9e02bc01480c1054e1e1413c89fb00360d8c012825500561f42012c00500121fd440780c70e9e10f4014813f0ad616a406082a70da2000c1f880470fa1002600e800500020f4400482eb0f0a064427b402185d613044c3400980120082005c263109e0d8c1164009800a1ffc3c28009003a203c2d480010052002c3e88255004a1d9c04d818704f21d3c4a08565007200c2012c005003a00041e88025004f21743a74025800a203c004801d0f0a00d400587d104aa155c2b585a90e1e1f2c01489410c7a18fc425882d0d5a1ef420483b7056e009448682050ff10096002880f0b52155c12a8029128218fc41686ad08121f2c3f187bd13c20c8431486610c9a190431086950c7a212c319801d071615ac3878001060211ac25082b712c60092005c01d000a1e1401a8009101e155c00083d10b5200a406082a7014a098c013806f013603dc15d87670c7e010c41688090d5a01dc1b983f109c600cc0be800b0302073c10d81e300a204740758539063900d600083d1000a0a0c14387d104c62464054861100671c440a74009803a00144078001005208e400387a10ece09443c281870aca201400480319012131c10a8231038202c405181a30d89007600287ed003a007c40489fd0001007600287ed005a00143f687ff000a203c00e8021800a1e8200ec005070200a41df856b0b52007407d837f0e9e) (ReplayFast.packedGroup 6 0x8c2b585790002007c00a8965008a156c0208809096a003c255857d00161b5435a86970031004e3d080bf0052001c3e885790046000400f801512ca010440484b5001e004c34986b300330d4c02284ab0046144c384852d03fe06ac161828300b9004e0118001003e0104007880907e21f4400a8353109620ac4b28023008a23dc36f828303320b0c046801300fa08b2008c01512ca00ac008803b0072091401f802504690046013803d006a00c401980110d89001e001802900321e840118001003e1cc42b5857900ce01042d184b5000d00663e8802904ae008c2bb801b005a000c0148579096a000c0118001003e006401087a08053008c000801f0006006440780650052011c2c740178046005c00c800300c2023c029402f836608ba011c00300461e8200dc01d13e1002e41682f3105a1a542ab802f0afa006c171856f0ae2002a022c0030ffd010e001800480830064010403f8062022a009c109002500f60838012807701dc00940398112004a01ac05b002500ce0778012806303b4009402f8aae275a016c3bf0b0d00ae0018140804b000c1b5401d800600743d0400f9012003c3dc80190af2168c2d880b70076013200ec02511b201d400e80bc804f0434009402580c202f2011c5630f7d00860398049007e00e200fc0030f71001600287b8802f000c00087b8802b01ac009c0030e9d002e12d86390149000e0098003013a026c00c808f014e005a001c8c30136002c001807e8017026c49d80230032169c2d5805f010a214a001c4711276026c00c800b0006008c00a8021003e15dc3e880270049007e010893b002a017c00f8003001602cc2ad809b0032012c2c6801d08d612740bb807b08f20b1406486928043008c001801500be02cc04d83c9002602442b0804b003a05dc05d87a2802b026c00580151276165406080190046012c068808309860084162856100f2046c015854306ee05b4051401f89c6007c02f8021802a24ec2ca809b0032002c02580d10106130c16285450a7a046c1bb802d0055007e27184e910a6187404d40158006002c05980a10ab611c449d80230182026c00c80130122007404b8069006200bc0418853024e0ff42d3800c8017002c04d400d804204a2005c0031286171c2e8805f0016168c2b087a3003a008c1fe83c9002602440bb80350f361eec0e3400b801a000c00a80050b46008c3938055003e2484399873507fa156400c8037001615ac395871909d212ac2be89790896012a00ac5c10135003600685c70b720054490400d90a6003404d4015800224e2006c013014e02740018023054e00642e0801d006e0054047815f02ee0254347856b0019007e00280159242174402f401380c2026a006c3fd0ab613a42d8857d00961b5434b86ea80071574006800300a2013c0658014801b000c02885c70052013c42780130822108c00680178ac21b0a009c6ff00050026028802e8007000c011806302ee00d40198075013600640098867109e015c02c803d02fe1a3c34180450082010c36386230772155c2b585a70e2604d4201843d003e27a4346828300121ed400b80d10589018e00e809a8047157449c806f0136006404780870af2004c03680b3014201c402f804b010602042b0871d016a0264011879100c6033a043c09b003201bc2b087a30b1e20740148087124d01c604d8019011e01bc05085790ad6004c03680b3012601c42b0871d013e02d2049c4e90aae16942b4849b009608b4289817701261a5c384406d80da0162050c003124201fe01b88ea804702cc0118671104600640f785830172017c271817701a2020c03f8038813f169427480068137000c490406f800601bc49040138026030a01dc03b0185025605680c280cf019c061407f80fe030a030c0610185004600880c2811f1f0c061402f805e030a045c6a7018502163a080c2809b0134061408390fe030a03ec1d7018501ee0ec80c280b7016c061407989e6030a03ac181018501a60c380c280bf1e7c2b0880880bb07ec36f4025845a02a430d80250a160754376809e80ab16e42e3873500021c7a028c27b018500a601480c2809f22740614047810e01d412240378fb6030a01ac191018500ce0c780c2804f0144061400b804e002c397402787760e0403d806904a219bc33988f880170e2c2e8804b0ac2131404b800b04a201ea00ec22d003309bc0614015909e00cc35d401384de1f0c009806f002a213c116818f0082011431180a0802b09bc3e180950e46255c00e401384de0fc400a80130166053400c8095006e1584045808f015601f40418923008e0b1402581f7045a1f6c117834b02ee061c0c7809101ae0bdc02f831503c2138c38e80270f4602d43cd879104ae0172013c75b0ec20e041df81da803309bc3e1806b0e46040411a818f0039004e00a801300aa05b2009c26f109e1f0c03080b10026010c2b08084802b09bc3e1887f009a013c1658027058e21bc0238125024200544278035013601e4036801906aa031c361409b909e1f0c117801381620e7c0094035815e00d200ec041008a026a00ac26f009e005405980271246013443f83f1003900d611a81d7020900763cf87a3016a1e944c5825701320e041df85a51019005613782c70596011c0928213004e01344378035003a025400a871c803b011c13787c30e46)) (q (ReplayFast.packedGroup 2 0x400f880f0012003c00d8045000e008c09a809907fe156c00640098b560024404400f8046000400f800b101e0334027802e8017000c021801d0e62001c01185a7001602641fe80450ab604d4006400b92ca031404781b2800f005c059801d0006008c000801f000e00443d080bf0052001c00987d10f96) (ReplayFast.packedGroup 0 0x18005006e000400b80b28003000c003800b0046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 6 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h27 h43 h60 h90 h92 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1187,Z2343,Z3386⟩,⟨(R u71 Z365 71),Z1550,Z2567,Z3727⟩,⟨Z691,Z1818,Z2793,Z3922⟩,⟨(R u90 Z895 90),(R u57 (R u43 Z2067 43) 57),Z3181,(R Z4012 u22 22)⟩⟩,⟨⟨(R u65 Z64 65),Z1228,Z2371,Z3510⟩,⟨Z473,Z1591,Z2651,Z3786⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),Z2836,Z3947⟩,⟨Z944,Z2158,(R Z3236 u59 59),(R (R Z4047 u27 27) u60 60)⟩⟩,⟨⟨Z158,Z1470,(R u43 Z2394 43),Z3616⟩,⟨Z546,Z1632,Z2689,Z3833⟩,⟨Z778,(R u101 Z1934 101),Z2909,Z3967⟩,⟨(R Z1018 u92 92),(R u43 Z2228 43),Z3297,Z4090⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1530,Z2482,Z3665⟩,⟨(R Z598 u92 92),Z1728,(R (R Z2748 u113 113) u125 125),Z3882⟩,⟨Z809,Z2023,(R u123 (R u121 Z3029 121) 123),Z3993⟩,⟨Z1126,Z2269,Z3321,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1202,Z2349,Z3433⟩,⟨(R u65 Z415 65),Z1562,(R (R Z2591 u113 113) u122 122),Z3760⟩,⟨Z702,Z1842,Z2798,Z3930⟩,⟨(R u90 Z904 90),(R u57 (R u43 Z2080 43) 57),Z3200,(R Z4034 u27 27)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1256 u26 26) u27 27),Z2375,Z3524⟩,⟨(R u90 Z482 90),Z1607,Z2659,Z3816⟩,⟨Z759,(R u101 Z1898 101),Z2869,Z3953⟩,⟨Z970,(R (R Z2168 u105 105) u122 122),Z3268,Z4059⟩⟩,⟨⟨Z181,(R (R Z1495 u89 89) u125 125),Z2437,Z3620⟩,⟨Z554,(R Z1657 u92 92),Z2693,Z3861⟩,⟨Z794,(R u101 Z1939 101),(R u57 Z2916 57),Z3974⟩,⟨(R (R Z1046 u5 5) u22 22),Z2236,Z3304,Z4096⟩⟩,⟨⟨(R u71 Z330 71),Z1534,Z2487,Z3690⟩,⟨(R Z621 u5 5),Z1735,Z2764,Z3886⟩,⟨(R u1 Z819 1),Z2030,(R (R Z3104 u92 92) u122 122),Z3997⟩,⟨(R u7 Z1139 7),(R u37 Z2278 37),Z3328,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1217,Z2361,Z3445⟩,⟨Z440,Z1580,(R Z2615 u59 59),Z3764⟩,⟨(R u7 Z714 7),Z1863,Z2808,(R Z3934 u60 60)⟩,⟨(R u90 Z908 90),Z2135,(R (R Z3209 u122 122) u125 125),(R Z4038 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2379,Z3586⟩,⟨(R u90 Z486 90),Z1612,Z2674,Z3825⟩,⟨Z769,Z1905,Z2884,(R Z3957 u60 60)⟩,⟨Z981,(R (R u43 Z2191 43) u59 59),Z3278,Z4072⟩⟩,⟨⟨Z188,Z1500,Z2460,Z3652⟩,⟨Z570,(R u37 (R u1 Z1677 1) 37),Z2698,Z3874⟩,⟨Z798,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),Z3978⟩,⟨Z1058,Z2260,Z3308,Z4102⟩⟩,⟨⟨(R u7 Z337 7),(R u90 Z1538 90),Z2541,Z3712⟩,⟨Z644,Z1758,Z2781,Z3900⟩,⟨(R u65 Z840 65),Z2051,(R u57 Z3112 57),(R Z4002 u22 22)⟩,⟨(R u71 Z1161 71),Z2329,Z3339,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1223,Z2367,Z3469⟩,⟨Z453,Z1585,(R Z2643 u113 113),Z3780⟩,⟨(R u71 Z736 71),Z1868,Z2821,Z3940⟩,⟨Z917,Z2141,Z3231,(R Z4043 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1411,(R u43 Z2383 43),Z3604⟩,⟨(R u43 Z500 43),Z1628,Z2685,Z3829⟩,⟨Z774,(R u37 Z1911 37),Z2903,(R Z3961 u22 22)⟩,⟨Z994,Z2223,Z3291,(R Z4076 u60 60)⟩⟩,⟨⟨Z287,Z1516,Z2477,Z3658⟩,⟨(R Z593 u92 92),Z1712,(R u37 Z2712 37),Z3878⟩,⟨Z804,(R u101 (R u71 Z1999 71) 101),(R u57 Z2952 57),Z3986⟩,⟨Z1115,Z2265,Z3314,Z4112⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1543 90),Z2563,Z3718⟩,⟨Z659,(R u43 Z1773 43),Z2788,Z3908⟩,⟨Z868,Z2057,Z3158,(R Z4007 u22 22)⟩,⟨(R u71 Z1172 71),Z2339,Z3373,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4158,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1191,Z2345,Z3388⟩,⟨(R u71 Z366 71),Z1553,Z2580,Z3756⟩,⟨Z694,Z1819,Z2794,Z3926⟩,⟨Z897,(R u57 Z2070 57),Z3182,(R Z4013 u22 22)⟩⟩,⟨⟨(R u65 Z65 65),Z1232,Z2372,Z3512⟩,⟨(R u90 Z476 90),Z1603,Z2653,Z3787⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),Z2858,Z3949⟩,⟨Z945,(R (R Z2164 u105 105) u122 122),Z3264,(R Z4048 u27 27)⟩⟩,⟨⟨Z160,Z1471,(R u43 Z2401 43),Z3617⟩,⟨Z547,(R Z1653 u92 92),Z2690,Z3835⟩,⟨Z780,(R u101 Z1936 101),Z2910,Z3968⟩,⟨(R Z1020 u92 92),(R u43 Z2230 43),Z3301,Z4092⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1531 90),Z2483,Z3668⟩,⟨Z599,Z1729,Z2753,Z3883⟩,⟨Z811,Z2025,(R u123 (R u121 Z3038 121) 123),Z3994⟩,⟨Z1127,(R Z2271 u107 107),Z3322,(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4163,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1205 u22 22),Z2356,Z3434⟩,⟨(R u65 Z418 65),Z1563,(R (R Z2592 u113 113) u122 122),Z3761⟩,⟨Z703,Z1843,Z2799,Z3931⟩,⟨(R u90 Z905 90),Z2117,(R (R Z3205 u122 122) u125 125),(R Z4035 u27 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u90 Z1331 90),Z2376,Z3545⟩,⟨(R u90 Z483 90),Z1608,Z2660,Z3820⟩,⟨Z761,(R u101 Z1899 101),Z2880,Z3954⟩,⟨Z971,(R Z2169 u122 122),Z3272,(R Z4062 u60 60)⟩⟩,⟨⟨Z183,(R (R Z1496 u89 89) u125 125),Z2440,Z3632⟩,⟨Z558,(R Z1658 u92 92),Z2695,Z3866⟩,⟨Z795,(R u101 Z1940 101),(R u57 Z2917 57),Z3975⟩,⟨Z1050,Z2238,Z3305,(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z331 71),Z1535,(R u57 Z2490 57),Z3696⟩,⟨Z628,Z1752,Z2767,Z3895⟩,⟨(R u1 Z823 1),Z2031,(R u57 Z3106 57),Z3998⟩,⟨(R u7 Z1145 7),(R u101 Z2304 101),Z3333,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1219,Z2362,Z3446⟩,⟨Z444,Z1581,(R Z2616 u59 59),Z3775⟩,⟨(R u7 Z719 7),Z1865,Z2811,Z3936⟩,⟨Z909,Z2138,(R Z3210 u122 122),(R Z4039 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2380,Z3589⟩,⟨Z488,Z1617,Z2680,Z3826⟩,⟨Z770,(R u37 Z1906 37),Z2885,Z3958⟩,⟨Z982,(R (R u43 Z2193 43) u59 59),Z3279,Z4073⟩⟩,⟨⟨Z189,Z1503,Z2461,Z3653⟩,⟨Z571,(R u37 (R u1 Z1678 1) 37),Z2699,Z3875⟩,⟨Z799,(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57),Z3979⟩,⟨Z1060,Z2261,Z3309,Z4107⟩⟩,⟨⟨(R u7 Z338 7),(R u90 Z1539 90),Z2553,Z3713⟩,⟨(R Z647 u69 69),Z1760,Z2783,(R Z3902 u22 22)⟩,⟨(R u65 Z843 65),Z2054,(R u57 Z3116 57),(R Z4003 u22 22)⟩,⟨(R u71 Z1163 71),Z2330,Z3351,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1224,Z2368,Z3495⟩,⟨Z455,Z1588,Z2647,Z3782⟩,⟨(R u71 Z739 71),Z1869,Z2824,(R Z3941 u22 22)⟩,⟨Z921,Z2142,(R Z3232 u59 59),(R Z4044 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1418 u26 26) u27 27) u60 60),Z2385,Z3613⟩,⟨Z522,Z1629,Z2686,Z3830⟩,⟨Z775,(R u37 Z1912 37),Z2906,(R Z3963 u27 27)⟩,⟨Z995,(R u43 Z2224 43),Z3294,Z4077⟩⟩,⟨⟨Z290,(R (R Z1521 u22 22) u26 26),Z2478,Z3660⟩,⟨(R Z595 u92 92),Z1723,(R u37 Z2716 37),Z3879⟩,⟨Z805,(R u101 (R u71 Z2000 71) 101),(R u57 Z2954 57),Z3987⟩,⟨Z1117,Z2266,Z3315,Z4115⟩⟩,⟨⟨(R u7 Z343 7),(R u90 Z1544 90),Z2564,Z3719⟩,⟨Z674,Z1788,Z2790,Z3910⟩,⟨Z880,Z2059,Z3178,(R Z4008 u22 22)⟩,⟨(R u71 Z1174 71),Z2340,Z3382,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4159 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1199,Z2346,Z3390⟩,⟨(R u71 Z367 71),Z1556,(R (R Z2588 u113 113) u122 122),Z3758⟩,⟨Z699,Z1831,Z2796,Z3928⟩,⟨(R u90 Z899 90),(R u57 Z2074 57),Z3183,(R (R Z4014 u22 22) u60 60)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1253 57),Z2373,Z3515⟩,⟨(R u90 Z478 90),Z1605,Z2654,Z3789⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),Z2859,Z3950⟩,⟨Z948,(R (R Z2166 u105 105) u122 122),Z3266,(R Z4049 u27 27)⟩⟩,⟨⟨Z161,Z1473,(R Z2433 u107 107),Z3618⟩,⟨Z549,(R Z1654 u92 92),Z2691,Z3837⟩,⟨Z787,(R u101 Z1937 101),Z2911,Z3970⟩,⟨(R Z1021 u92 92),(R u43 Z2232 43),Z3302,Z4093⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1532 90),Z2484,Z3670⟩,⟨Z602,Z1732,Z2755,Z3884⟩,⟨(R u1 Z814 1),Z2028,(R u123 (R u121 Z3040 121) 123),Z3995⟩,⟨Z1128,(R Z2273 u107 107),Z3325,(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1210,Z2358,Z3436⟩,⟨(R u65 Z424 65),Z1568,(R Z2593 u122 122),Z3762⟩,⟨Z704,Z1844,Z2802,Z3932⟩,⟨Z906,Z2126,(R (R Z3206 u122 122) u125 125),(R Z4036 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2377,Z3550⟩,⟨Z484,Z1609,Z2663,Z3823⟩,⟨Z764,(R u101 Z1901 101),Z2881,Z3955⟩,⟨Z972,(R u43 Z2183 43),Z3273,Z4066⟩⟩,⟨⟨Z186,(R Z1497 u125 125),Z2456,Z3635⟩,⟨Z568,(R u37 (R u1 Z1666 1) 37),Z2696,Z3868⟩,⟨Z796,(R u37 (R u7 Z1962 7) 37),(R u57 Z2918 57),Z3976⟩,⟨Z1051,Z2241,Z3306,(R Z4098 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1536,(R u57 Z2497 57),Z3708⟩,⟨Z631,Z1753,Z2770,Z3896⟩,⟨(R u1 Z825 1),Z2034,(R u57 Z3110 57),(R (R Z4000 u22 22) u27 27)⟩,⟨(R u7 Z1148 7),(R u101 Z2311 101),Z3335,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1221,Z2365,Z3452⟩,⟨Z447,Z1582,(R Z2618 u59 59),Z3776⟩,⟨(R u7 Z722 7),Z1866,Z2815,Z3938⟩,⟨(R u90 Z910 90),Z2139,Z3211,(R Z4040 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u90 Z1340 90) u92 92) u122 122),Z2381,Z3593⟩,⟨Z493,Z1623,Z2681,Z3827⟩,⟨Z771,(R u37 Z1907 37),Z2888,Z3959⟩,⟨Z989,(R (R u43 Z2194 43) u59 59),Z3280,Z4074⟩⟩,⟨⟨Z190,Z1504,Z2474,Z3654⟩,⟨Z572,(R u101 (R u65 Z1692 65) 101),Z2700,Z3876⟩,⟨Z800,(R u101 (R u71 Z1988 71) 101),(R (R u57 Z2929 57) u59 59),(R Z3980 u22 22)⟩,⟨Z1109,Z2262,Z3310,Z4109⟩⟩,⟨⟨(R u7 Z339 7),Z1540,Z2560,Z3715⟩,⟨(R Z651 u69 69),Z1761,Z2784,(R Z3905 u27 27)⟩,⟨(R (R Z859 u89 89) u113 113),Z2055,(R u57 Z3117 57),(R Z4004 u22 22)⟩,⟨(R u71 Z1165 71),Z2332,Z3359,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1226,Z2369,Z3501⟩,⟨(R u90 Z469 90),Z1589,Z2648,Z3783⟩,⟨(R u71 Z740 71),Z1870,Z2829,(R Z3943 u27 27)⟩,⟨Z924,Z2143,(R Z3233 u59 59),(R Z4045 u27 27)⟩⟩,⟨⟨Z141,Z1447,(R u43 Z2388 43),Z3614⟩,⟨(R Z541 u107 107),Z1630,Z2687,Z3831⟩,⟨Z776,(R u37 Z1913 37),Z2907,Z3964⟩,⟨Z996,(R u43 Z2225 43),Z3295,Z4078⟩⟩,⟨⟨Z293,(R (R Z1525 u22 22) u26 26),Z2479,Z3661⟩,⟨(R Z596 u92 92),Z1724,(R u101 Z2729 101),Z3880⟩,⟨Z806,Z2011,(R u123 (R u121 Z3026 121) 123),Z3990⟩,⟨Z1123,Z2267,Z3318,Z4122⟩⟩,⟨⟨(R u7 Z344 7),(R u90 Z1545 90),Z2565,Z3721⟩,⟨Z675,(R Z1813 u107 107),Z2791,Z3914⟩,⟨(R (R Z885 u22 22) u26 26),Z2060,Z3179,(R Z4010 u22 22)⟩,⟨(R u71 Z1175 71),Z2341,Z3384,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4160,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1200,Z2348,Z3432⟩,⟨(R u71 Z369 71),Z1557,(R (R Z2589 u113 113) u122 122),Z3759⟩,⟨Z701,Z1839,Z2797,Z3929⟩,⟨(R u90 Z901 90),(R u57 (R u43 Z2076 43) 57),Z3184,(R Z4015 u22 22)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1254 57),Z2374,Z3521⟩,⟨(R u90 Z480 90),Z1606,Z2657,Z3791⟩,⟨Z758,(R u101 Z1892 101),Z2862,Z3951⟩,⟨Z969,(R (R Z2167 u105 105) u122 122),Z3267,Z4052⟩⟩,⟨⟨Z164,Z1487,Z2435,Z3619⟩,⟨Z552,(R Z1655 u92 92),Z2692,Z3854⟩,⟨Z788,(R u101 Z1938 101),(R u57 Z2915 57),Z3973⟩,⟨(R Z1022 u92 92),Z2234,Z3303,Z4094⟩⟩,⟨⟨(R u71 Z327 71),(R u90 Z1533 90),Z2486,Z3689⟩,⟨Z609,Z1734,Z2758,Z3885⟩,⟨(R u1 Z817 1),Z2029,(R u123 Z3084 123),(R Z3996 u60 60)⟩,⟨(R u7 Z1135 7),(R Z2274 u107 107),Z3327,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4165 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1212,Z2359,Z3439⟩,⟨(R (R Z436 u89 89) u105 105),Z1569,Z2594,Z3763⟩,⟨Z705,Z1862,Z2806,(R Z3933 u60 60)⟩,⟨(R u90 Z907 90),Z2128,(R (R Z3207 u122 122) u125 125),(R Z4037 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2378,Z3555⟩,⟨(R u90 Z485 90),Z1611,Z2666,Z3824⟩,⟨Z768,(R u101 (R Z1904 u69 69) 101),Z2883,Z3956⟩,⟨Z973,(R u43 Z2188 43),Z3274,Z4070⟩⟩,⟨⟨Z187,(R (R Z1498 u89 89) u125 125),Z2458,Z3645⟩,⟨Z569,(R u37 (R u1 Z1672 1) 37),Z2697,Z3873⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),(R Z3977 u60 60)⟩,⟨Z1054,(R Z2249 u60 60),Z3307,Z4100⟩⟩,⟨⟨Z334,(R u90 Z1537 90),(R u57 Z2499 57),Z3710⟩,⟨Z635,Z1756,(R Z2776 u22 22),Z3898⟩,⟨(R u1 Z828 1),Z2035,(R u57 Z3111 57),(R Z4001 u22 22)⟩,⟨(R u7 Z1149 7),(R (R Z2325 u105 105) u125 125),Z3337,Z4147⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1222,Z2366,Z3458⟩,⟨Z451,Z1584,(R Z2619 u59 59),Z3778⟩,⟨(R u71 Z733 71),Z1867,Z2817,Z3939⟩,⟨Z913,Z2140,Z3219,(R Z4041 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1388 u89 89) u92 92),Z2382,Z3602⟩,⟨(R u43 Z497 43),Z1624,Z2684,Z3828⟩,⟨Z772,(R u37 Z1908 37),Z2900,Z3960⟩,⟨Z992,(R (R u43 Z2195 43) u59 59),Z3284,Z4075⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1510,Z2476,Z3656⟩,⟨Z583,(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3877⟩,⟨Z803,(R u101 (R u71 Z1997 71) 101),(R u57 Z2951 57),(R Z3982 u27 27)⟩,⟨Z1114,Z2263,Z3313,(R Z4111 u60 60)⟩⟩,⟨⟨(R u7 Z340 7),Z1541,Z2562,Z3716⟩,⟨Z652,Z1763,Z2786,(R Z3906 u27 27)⟩,⟨Z864,Z2056,(R u57 Z3118 57),(R Z4005 u22 22)⟩,⟨(R u71 Z1169 71),Z2335,Z3372,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1227,Z2370,Z3508⟩,⟨(R u90 Z472 90),Z1590,Z2650,Z3784⟩,⟨(R u71 Z742 71),(R u37 Z1876 37),Z2833,Z3945⟩,⟨(R Z938 u27 27),Z2156,(R Z3234 u59 59),(R Z4046 u27 27)⟩⟩,⟨⟨Z155,Z1469,Z2392,Z3615⟩,⟨(R Z545 u107 107),Z1631,Z2688,Z3832⟩,⟨Z777,(R u101 Z1932 101),Z2908,Z3965⟩,⟨(R Z1017 u92 92),(R u43 Z2227 43),Z3296,Z4086⟩⟩,⟨⟨(R Z295 u69 69),Z1528,Z2481,Z3663⟩,⟨(R Z597 u92 92),Z1726,(R u101 Z2736 101),Z3881⟩,⟨Z808,Z2022,(R u123 (R u121 Z3027 121) 123),Z3992⟩,⟨Z1124,Z2268,Z3319,Z4124⟩⟩,⟨⟨(R u71 Z362 71),Z1546,Z2566,Z3722⟩,⟨Z678,(R Z1817 u107 107),Z2792,Z3920⟩,⟨(R u90 Z892 90),Z2061,Z3180,(R Z4011 u22 22)⟩,⟨Z1182,Z2342,Z3385,(R Z4155 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374563 ok2374563)
