import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478410 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449603) (lf 155653) (lf 155653)) (lf 1351813) (lf 16175079633) (lf 974947)) (node (lf 13758603405) (lf 7449468971) (lf 68725718605853) (lf 1153061709118554302)) (node (lf 14295408773) (lf 137451705688234) (lf 59930162520133) (lf 3350935)) (node (lf 990879889489035404) (lf 15637995657) (lf 62129722662989) (lf 17046757502))) (node (node (node (lf 1089541) (lf 17046683727) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 46734814781461) (lf 8523800679)) (node (lf 1695903) (lf 62125695688745) (lf 139103322218701) (lf 3252619)) (node (lf 48930482233353) (lf 11732696719070832476190) (lf 4353900032388126785574) (lf 3178845)) (node (lf 12819095703) (lf 876635) (lf 16980517101) (lf 102265050841116))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 122060287918278) (lf 17114816731)) (node (lf 11879587985) (lf 1378133375235407890) (lf 17114603743) (lf 3293455)) (node (lf 10404369013426501148690) (lf 4026925088) (lf 7584161893) (lf 3342703)) (node (lf 123705863905425) (lf 5436448781) (lf 110620845065368920025317422) (lf 13892911144))) (node (node (lf 92919001325701) (lf 11476967565) (lf 1794139) (lf 141304224653533)) (node (lf 15944596496389) (lf 1515689) (lf 9445746397716005126304) (lf 3326247)) (node (lf 3394345040695296950284) (lf 15369609413) (lf 7315742763) (lf 1695751)) (node (lf 1017906985415508131) (lf 663631) (lf 508967238281003088) (lf 131953878499386)))) (node (node (node (node (lf 286739) (lf 14227767375) (lf 286739) (lf 286739)) (lf 1368103) (lf 1728595) (lf 1007699)) (node (lf 647185) (lf 11879702699) (lf 68725718491165) (lf 141304359002353)) (node (lf 1252017190627065862) (lf 8389107771) (lf 486445941139456036) (lf 3227975)) (node (lf 6375612447) (lf 1044953874766020804) (lf 13429788193594314408012) (lf 10201096216))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 57727649128457) (lf 396363501956268052) (lf 8389615707)) (node (lf 1140957193) (lf 7583703057) (lf 121510330736797) (lf 3326211)) (node (lf 396334361072549896) (lf 140200551866543) (lf 1071984270166999238) (lf 3277151)) (node (lf 2214846493) (lf 1794253) (lf 15906676941) (lf 13892812828))) (node (node (node (lf 581639) (lf 138554572243056) (lf 581639) (lf 581639)) (lf 1342130966965370923) (lf 122059885166742) (lf 9372081034554964132026)) (node (lf 1812127763) (lf 1507476) (lf 17114587295) (lf 3227927)) (node (lf 102814874558611) (lf 680003) (lf 132506789404901) (lf 10200743943)) (node (lf 1008894837687255184) (lf 6241755149) (lf 140203907735787) (lf 126455112319016))) (node (node (lf 11342651529) (lf 15906250917) (lf 6376087579) (lf 139105000063196)) (node (lf 10182981046450943836164) (lf 1531963) (lf 6913040483) (lf 3178801)) (node (lf 88521223397525) (lf 15369543813) (lf 16040960235) (lf 14228185172)) (node (lf 1315106069256880132) (lf 1712335) (lf 141303419347177) (lf 1597519)))) (node (node (node (node (lf 1335429) (lf 15301640271) (lf 1335429) (lf 1335429)) (lf 10847144907794593103878) (lf 14698586323) (lf 679987)) (node (lf 9961593105864873607174) (lf 12819226795) (lf 139103322218715) (lf 141304291885296)) (node (lf 1253527) (lf 1564735) (lf 1062977070778040484) (lf 3244363)) (node (lf 6375596055) (lf 1044953874766020744) (lf 16175177963) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 15302656100) (lf 13221568645) (lf 13221568645)) (lf 468400752277372936) (lf 121510330785941) (lf 8523833403)) (node (lf 3288604689) (lf 132503030849705) (lf 9298167940976811344028) (lf 3326217)) (node (lf 7969714099905612644488) (lf 1144019321196232862) (lf 1071983720075411622) (lf 3178861)) (node (lf 2214830097) (lf 1794243) (lf 62129856929895) (lf 126454307012636))) (node (node (lf 1630343) (lf 12550758563) (lf 1777877) (lf 68727731888189)) (node (lf 10134659219) (lf 12819308695) (lf 141302345474265) (lf 3277083)) (node (lf 120409073901723) (lf 1728707) (lf 132506789404841) (lf 11274616839)) (node (lf 3422871587) (lf 15906513101) (lf 140203907735727) (lf 12482797626))) (node (node (lf 86321394720901) (lf 1062946280492531852) (lf 14832853203) (lf 572024230805094494)) (node (lf 117108525670547) (lf 4501284810151336230938) (lf 15504023779) (lf 3227955)) (node (lf 121506572230805) (lf 8412670172895966150788) (lf 16040943787) (lf 15301927012)) (node (lf 1351843) (lf 1712209) (lf 141303419117745) (lf 1835075)))) (node (node (node (node (lf 1335443) (lf 16107044943) (lf 1335443) (lf 1335443)) (lf 11745419427) (lf 14698569875) (lf 1859795)) (node (lf 1695889) (lf 16040583343) (lf 139103053766813) (lf 3162371)) (node (lf 1253401) (lf 8523341871) (lf 1892455) (lf 3178833)) (node (lf 14966595743) (lf 876621) (lf 139104396091621) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 17047486590) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 972894631594852500) (lf 16980599019)) (node (lf 14026940557) (lf 132503030800529) (lf 69825364451359) (lf 3162383)) (node (lf 7969822190145161560200) (lf 4094042145) (lf 57731273498665) (lf 3342701)) (node (lf 123705863954585) (lf 1679437) (lf 69826572574767) (lf 102265856147496))) (node (node (lf 9739988966106397196292) (lf 1053944579064422562) (lf 1777817) (lf 68727664771132)) (node (lf 14161240211) (lf 12752191654) (lf 141302345441441) (lf 3195173)) (node (lf 1286173) (lf 55531042021381) (lf 16175145129) (lf 548871)) (node (lf 15235063971) (lf 15906611405) (lf 9372022478413690945710) (lf 116560715481146))) (node (node (lf 112710479126669) (lf 1433647) (lf 9224371956933029675162) (lf 572022031244836926)) (node (lf 14295441557) (lf 105015911211163) (lf 15504007331) (lf 3326269)) (node (lf 720662262378037388) (lf 14027382981) (lf 62129722712165) (lf 16107233392)) (node (lf 11342749829) (lf 14027432081) (lf 9445818464107209818288) (lf 15435874371))))) (node (node (node (node (node (lf 286725) (lf 16913031292) (lf 286725) (lf 286725)) (lf 1876133) (lf 15101206673) (lf 974931)) (node (lf 918820095555379332) (lf 4228243495) (lf 68725718556749) (lf 1153061709118423230)) (node (lf 7822122132367603810436) (lf 137451705688218) (lf 55531981545509) (lf 3178821)) (node (lf 1302559) (lf 14564335813) (lf 68727060930637) (lf 85772107743256))) (node (node (node (lf 2483101701) (lf 17047347326) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 51132995510293) (lf 2056315)) (node (lf 1695919) (lf 7583703087) (lf 123709890863261) (lf 3285391)) (node (lf 144128933447761928) (lf 12819325103) (lf 4353927054535982366758) (lf 3277149)) (node (lf 14966579351) (lf 12175328519692063703106) (lf 16175177933) (lf 10469531676))) (node (node (node (lf 73735) (lf 131956831289446) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 122060287918230) (lf 17114816699)) (node (lf 14027071633) (lf 12416491669) (lf 15101321375) (lf 3326223)) (node (lf 87421711769747) (lf 1597507) (lf 62129454227497) (lf 3252619)) (node (lf 725166411895472272) (lf 6241755205) (lf 110621361578709332567638062) (lf 116559507521576))) (node (node (lf 92919001391241) (lf 15906201765) (lf 6376104027) (lf 1153060609606910172)) (node (lf 46731190542357) (lf 1515673) (lf 9445746397715736690848) (lf 3195179)) (node (lf 3394471143134332141588) (lf 13758931077) (lf 7449960547) (lf 1105999)) (node (lf 1351717) (lf 647239) (lf 508967238281003056) (lf 138550948364346)))) (node (node (node (node (lf 548883) (lf 14228774996) (lf 548883) (lf 548883)) (lf 25841275035683) (lf 6107603027) (lf 1007667)) (node (lf 253959) (lf 11879702695) (lf 12839352759550854397980) (lf 141304359002337)) (node (lf 10268893331) (lf 68723570860061) (lf 468429893160960036) (lf 3342663)) (node (lf 2080595991) (lf 972891882010476680) (lf 13429788191944845590604) (lf 13087473688))) (node (node (node (lf 4630814725) (lf 131955623329876) (lf 4630814725) (lf 4630814725)) (lf 216195324652584968) (lf 414377900465750036) (lf 8389615675)) (node (lf 2214731785) (lf 11216124826914795094032) (lf 139103053717661) (lf 3350935)) (node (lf 396334361072533512) (lf 140200551866527) (lf 1071984270166999206) (lf 3318163)) (node (lf 2214846489) (lf 1925325) (lf 16980484301) (lf 116558702215196))) (node (node (node (lf 1122439) (lf 139654083887216) (lf 1122439) (lf 1122439)) (lf 11745452195) (lf 1777753) (lf 2072701)) (node (lf 3422740499) (lf 12349374612) (lf 9371954918371161129118) (lf 3277079)) (node (lf 120407060603027) (lf 811075) (lf 15638257893) (lf 10201653272)) (node (lf 1335331) (lf 7315496973) (lf 132507192090799) (lf 131952670539816))) (node (node (lf 6198790635083801870468) (lf 15906152589) (lf 6107586587) (lf 140754468831452)) (node (lf 10268876947) (lf 34638710399027) (lf 7181475939) (lf 3309873)) (node (lf 88521223397517) (lf 125908377247941) (lf 15906726115) (lf 1835015)) (node (lf 11342749859) (lf 1695943) (lf 141303419347153) (lf 1695939)))) (node (node (node (node (lf 1597573) (lf 15302516836) (lf 1597573) (lf 1597573)) (lf 11342766243) (lf 14295916691) (lf 549504032302579762)) (node (lf 1187975) (lf 16040452267) (lf 123709890977949) (lf 141304291885280)) (node (lf 10671546515) (lf 4228341807) (lf 1044961022799544484) (lf 3260747)) (node (lf 10805829787) (lf 1044953874766004360) (lf 139104127639781) (lf 15033630744))) (node (node (node (lf 10000375941) (lf 15436873830) (lf 10000375941) (lf 10000375941)) (lf 468400752277356552) (lf 121510330671253) (lf 8255266875)) (node (lf 5436088337) (lf 11879653521) (lf 9298154428528259072156) (lf 3178765)) (node (lf 7969822190145161576596) (lf 4228358193) (lf 1908841) (lf 3195245)) (node (lf 2214797329) (lf 1925315) (lf 69826572574827) (lf 131951865233436))) (node (node (lf 1122313) (lf 15771984035) (lf 14564368537) (lf 68726792364093)) (node (lf 10403094675) (lf 12416508055) (lf 141302345474257) (lf 3326235)) (node (lf 120409073868947) (lf 1859779) (lf 15638257833) (lf 11275395112)) (node (lf 3615787041520735256611) (lf 14832738501) (lf 140203773485287) (lf 13087752250))) (node (node (lf 9731940485) (lf 129754184630412) (lf 16846135515) (lf 572024230805094462)) (node (lf 14295408787) (lf 4501284810151336165402) (lf 15772459235) (lf 3309875)) (node (lf 121506572230797) (lf 1630279) (lf 15772442795) (lf 15435874311)) (node (lf 15369281699) (lf 1513254010252525584) (lf 9445818464107210014928) (lf 1835203)))) (node (node (node (node (lf 1597587) (lf 16107823216) (lf 1597587) (lf 1597587)) (lf 15503515811) (lf 1744981) (lf 16779067602)) (node (lf 1302663) (lf 8781505959783715651750) (lf 123709890928845) (lf 3187075)) (node (lf 13745439023113) (lf 8523341855) (lf 61029808365607) (lf 3211601)) (node (lf 10671579287) (lf 745551) (lf 132507057823949) (lf 138548666662936))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 8560118005452542083208) (lf 990909030104334484) (lf 16980599003)) (node (lf 10805715081) (lf 1080961229026295952) (lf 1576312102422429726) (lf 3211535)) (node (lf 1269787) (lf 4161241136) (lf 7584161895) (lf 3211631)) (node (lf 88521223381137) (lf 5436448837) (lf 69826438324327) (lf 11274838056))) (node (node (lf 9740061023700435124228) (lf 11879669925) (lf 15101272277) (lf 68726725247036)) (node (lf 945840594210685075) (lf 12752191638) (lf 9445746397716005191888) (lf 3227941)) (node (lf 33537319477269) (lf 11953868503918561476612) (lf 1925227) (lf 1597447)) (node (lf 11476983971) (lf 15906480269) (lf 1974385) (lf 15033909306))) (node (node (lf 13758505101) (lf 4228259887) (lf 1810525) (lf 141304358985919)) (node (lf 10537312389) (lf 138001528610971) (lf 15772442787) (lf 3244351)) (node (lf 990879889489084564) (lf 14564253893) (lf 68727060930667) (lf 16912449543)) (node (lf 11342749829) (lf 132506252353741) (lf 9445818464106941382832) (lf 15436636262))))) (node (node (node (node (node (lf 548869) (lf 17046683715) (lf 548869) (lf 548869)) (lf 15369281669) (lf 16174948497) (lf 974899)) (node (lf 253969) (lf 7449468967) (lf 51132995575837) (lf 1153061708313116862)) (node (lf 1237015) (lf 137451504222362) (lf 59930162274341) (lf 3195205)) (node (lf 2214846491) (lf 15638143173) (lf 68726792429645) (lf 92369177608216))) (node (node (node (lf 4630585349) (lf 15034122324) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 414379549934633028) (lf 8523849851)) (node (lf 927837191354318982) (lf 3288670225) (lf 139103322218653) (lf 3293443)) (node (lf 396334361072549908) (lf 12819325087) (lf 131407277777063) (lf 3211615)) (node (lf 14966841503) (lf 1695949) (lf 139104127590605) (lf 13087506460))) (node (node (node (lf 188423) (lf 138553901154406) (lf 188423) (lf 188423)) (lf 1342104577880973346) (lf 118761350283414) (lf 16846250171)) (node (lf 7674638256168252833928) (lf 12349374612) (lf 140202833862815) (lf 3227925)) (node (lf 102815008792731) (lf 565315) (lf 7047258153) (lf 3187075)) (node (lf 1008894837821505688) (lf 7315497029) (lf 110621361574202983892762670) (lf 15033761832))) (node (node (lf 10268844169) (lf 15906201741) (lf 6241869907) (lf 140754468946156)) (node (lf 46730922074117) (lf 12416524441) (lf 9445746396616225063072) (lf 3309867)) (node (lf 3394471143134332141580) (lf 15369674949) (lf 7449960491) (lf 1695879)) (node (lf 55528088969251) (lf 778319) (lf 508967238012370992) (lf 139650460008506)))) (node (node (node (node (lf 9518817198302440767492) (lf 1835087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 5704933395) (lf 811091)) (node (lf 647199) (lf 16040468655) (lf 12839492372788972978204) (lf 141304358904033)) (node (lf 10671562903) (lf 8389107741) (lf 486445941139210276) (lf 3162443)) (node (lf 4228112411) (lf 1044949476048404616) (lf 132507057873125) (lf 10201194520))) (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (lf 468400752277372964) (lf 414379549934518292) (lf 8523833451)) (node (lf 3288473609) (lf 11879702697) (lf 139103053652125) (lf 3178761)) (node (lf 101715094462613) (lf 17114325167) (lf 1044962122311188646) (lf 3342687)) (node (lf 18143888220177) (lf 1794255) (lf 9298240007368016167116) (lf 15033663516))) (node (node (node (lf 1237127) (lf 139654889193596) (lf 1237127) (lf 1237127)) (lf 12550791339) (lf 5973385241) (lf 68727732019293)) (node (lf 5570224147) (lf 1343636) (lf 141302345490653) (lf 3293463)) (node (lf 120409073885339) (lf 1614019) (lf 128108608659625) (lf 10469212167)) (node (lf 2617548835) (lf 14027432133) (lf 140203907735783) (lf 138549740404776))) (node (node (lf 1155085) (lf 96768433094796) (lf 4501428942933745877018) (lf 2089087)) (node (lf 117108257235091) (lf 34638710399019) (lf 6778806307) (lf 3326257)) (node (lf 121506840682651) (lf 117111747289221) (lf 15906726059) (lf 1835143)) (node (lf 11342749859) (lf 1827023) (lf 141303419347121) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 15435874383) (lf 1204359) (lf 1204359)) (lf 11745435815) (lf 1794259) (lf 2056419)) (node (lf 1302673) (lf 12819226791) (lf 139103053766869) (lf 141304291786976)) (node (lf 1237139) (lf 4228341791) (lf 1062975421309026468) (lf 3293515)) (node (lf 10805829783) (lf 647245) (lf 15906726117) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 16107962480) (lf 11074117765) (lf 11074117765)) (lf 128105521225897) (lf 990910679573217476) (lf 8255135803)) (node (lf 10805715085) (lf 16174686377) (lf 9298167940976408625308) (lf 3195149)) (node (lf 7969822186296669536392) (lf 4228358177) (lf 62129454243941) (lf 3244397)) (node (lf 10625473221738958618640) (lf 1925339) (lf 62129856929839) (lf 138548935098396))) (node (node (lf 22541666164741) (lf 15772115115) (lf 1843417) (lf 68727664902236)) (node (lf 14161191059) (lf 12819161239) (lf 141302345474209) (lf 3178785)) (node (lf 981871590655615122) (lf 1613893) (lf 16175145189) (lf 12482723847)) (node (lf 11208532131) (lf 15906480325) (lf 8855513644349823500462) (lf 12482895930))) (node (node (lf 112709673787525) (lf 129753781928076) (lf 14832853147) (lf 572024230804963390)) (node (lf 10537345173) (lf 4501275802401721630746) (lf 15369789603) (lf 3195197)) (node (lf 88521223348365) (lf 1468216364241534982) (lf 9224444023324234498218) (lf 15436144742)) (node (lf 15369281699) (lf 15101206733) (lf 9445818464107210014896) (lf 15301640259)))) (node (node (node (node (lf 1597603) (lf 16912449615) (lf 1597603) (lf 1597603)) (lf 15503581351) (lf 51132995625029) (lf 1040503)) (node (lf 1433735) (lf 1450033) (lf 139103322218709) (lf 3195139)) (node (lf 18143619768329) (lf 69823216705583) (lf 4353927054535982596166) (lf 3244369)) (node (lf 12819095707) (lf 876623) (lf 16175177957) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 131956697071716) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 990910679573102740) (lf 16980598971)) (node (lf 11879456905) (lf 3959840803) (lf 15101321435) (lf 3244303)) (node (lf 50031738707987) (lf 4161241120) (lf 62129454243881) (lf 3285391)) (node (lf 123705863938201) (lf 6241787981) (lf 69826438324271) (lf 13087604776))) (node (node (lf 92918464454789) (lf 11879669901) (lf 123709622493337) (lf 141304224768237)) (node (lf 1220629) (lf 12349390998) (lf 8302034753247350751392) (lf 3211559)) (node (lf 51131384602653) (lf 11953940561512599404548) (lf 7449976939) (lf 1105987)) (node (lf 15235080355) (lf 8707854109071898083468) (lf 62129856946225) (lf 125356808634426))) (node (node (lf 10537246853) (lf 7449485359) (lf 68725718605909) (lf 141304358887615)) (node (lf 117108525670533) (lf 138001260044443) (lf 8634112179769926238370) (lf 3277119)) (node (lf 990879889489084556) (lf 14564335815) (lf 68726792478821) (lf 16912539772)) (node (lf 15369314469) (lf 123709085556881) (lf 9445818463007429755056) (lf 16107044931))))) (node (node (node (node (node (lf 286727) (lf 17047249022) (lf 286727) (lf 286727)) (lf 15369281669) (lf 132506252353681) (lf 1007715)) (node (lf 385041) (lf 7449600047) (lf 68725718556701) (lf 1148555359906676926)) (node (lf 17044108140563) (lf 4094124061) (lf 486445941139456068) (lf 3227973)) (node (lf 4228128799) (lf 15638143113) (lf 13429734148749317144652) (lf 102264782405656))) (node (node (node (lf 2483200005) (lf 125358553464916) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 414379549934632980) (lf 8389615723)) (node (lf 1187857) (lf 7583703081) (lf 139103053717709) (lf 3318163)) (node (lf 396330512580509704) (lf 17114325179) (lf 131407143526567) (lf 3244383)) (node (lf 1318945) (lf 1679555) (lf 16980484325) (lf 10469629980))) (node (node (node (lf 319495) (lf 139653412798566) (lf 319495) (lf 319495)) (lf 1342130966160039970) (lf 122060287819926) (lf 16846119099)) (node (lf 1204243) (lf 1507492) (lf 17114587355) (lf 3211543)) (node (lf 120407194837147) (lf 581699) (lf 7584161833) (lf 3219847)) (node (lf 1008894837821472912) (lf 7315628109) (lf 132507192090855) (lf 125355600674856))) (node (node (lf 11342585993) (lf 11879620749) (lf 6241869851) (lf 140754468946140)) (node (lf 46731190509573) (lf 12416524441) (lf 1859683) (lf 3326251)) (node (lf 3394471143134332092428) (lf 14295801989) (lf 4501501009324950700074) (lf 14227767303)) (node (lf 55528088969221) (lf 909391) (lf 508966138500743216) (lf 1695811)))) (node (node (node (node (lf 1106053) (lf 1835215) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 1745107) (lf 811059)) (node (lf 647215) (lf 11745452199) (lf 123709890978005) (lf 141304224686305)) (node (lf 10671562903) (lf 1423205656064114716) (lf 1062977070778040516) (lf 3195211)) (node (lf 4228112407) (lf 1044953874094915720) (lf 139104396091627) (lf 13892780056))) (node (node (node (lf 11074084997) (lf 139652204838996) (lf 11074084997) (lf 11074084997)) (lf 468396903785332744) (lf 121510599237843) (lf 8523833435)) (node (lf 5435957257) (lf 16174686383) (lf 9298167940976811344076) (lf 3227913)) (node (lf 6789122479188201341064) (lf 17114325151) (lf 1071984270166769830) (lf 3195235)) (node (lf 2214830105) (lf 1925327) (lf 1957999) (lf 125354795368476))) (node (node (lf 1368199) (lf 15772016811) (lf 15101272277) (lf 68727732019261)) (node (lf 3025491222364862709779) (lf 12819308711) (lf 141302345490593) (lf 3195163)) (node (lf 102815008776339) (lf 1630403) (lf 16175145191) (lf 10470088732)) (node (lf 3422855203) (lf 14832771277) (lf 132507192058031) (lf 139649252048936))) (node (node (lf 1207006482650996740) (lf 129754184630436) (lf 14967087323) (lf 69827243663455)) (node (lf 10537312403) (lf 4501284810151336230954) (lf 106993846205060452603936802) (lf 3195187)) (node (lf 86322065875085) (lf 125908377182341) (lf 16040943843) (lf 15301640199)) (node (lf 125905424130211) (lf 1958095) (lf 141303419314353) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 15436734566) (lf 1335431) (lf 1335431)) (lf 15503532199) (lf 1728659) (lf 2056403)) (node (lf 1433745) (lf 16040452263) (lf 121510733455517) (lf 141304157569248)) (node (lf 1302679) (lf 8523341883) (lf 1062977070777794724) (lf 3342667)) (node (lf 12819112095) (lf 745549) (lf 16980484331) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 16913268860) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 990910679573217428) (lf 17114833147)) (node (lf 11879456909) (lf 16174686353) (lf 1826911) (lf 3326221)) (node (lf 7969822190145161576584) (lf 4228259873) (lf 7047274597) (lf 3309933)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 69826572574823) (lf 139648446742556))) (node (node (lf 22541666230281) (lf 129205167022243) (lf 15101272217) (lf 68727664902204)) (node (lf 10403111059) (lf 104465954029718) (lf 123709622460577) (lf 3178789)) (node (lf 981886983952621714) (lf 55531042086981) (lf 132506789388457) (lf 12483354682)) (node (lf 11476967587) (lf 13758931085) (lf 9372026984762365821102) (lf 13893058618))) (node (node (lf 10537279629) (lf 129754184581260) (lf 14967070875) (lf 572024230268092478)) (node (lf 10268876933) (lf 4501284809600976371738) (lf 15772475619) (lf 3277117)) (node (lf 121506572181645) (lf 1892551) (lf 1941613) (lf 16107044871)) (node (lf 1384613) (lf 16174948557) (lf 8892402629997261095088) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 16913129596) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 51132995624981) (lf 974951)) (node (lf 1433759) (lf 3288719401) (lf 123709890928797) (lf 3227907)) (node (lf 18143619751945) (lf 69823216705567) (lf 4353927054535982596134) (lf 3342673)) (node (lf 14966579355) (lf 876611) (lf 139104396091597) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 138553766936676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 14967005335) (lf 17114816747)) (node (lf 14026940553) (lf 3959840787) (lf 140202833862875) (lf 3260687)) (node (lf 10404368998033204142098) (lf 4161142816) (lf 7047274537) (lf 3309935)) (node (lf 123705863938193) (lf 7315529805) (lf 69826438291503) (lf 11274936360))) (node (node (lf 9731907717) (lf 15906250923) (lf 15101272217) (lf 141304224768221)) (node (lf 46730922074131) (lf 12752044182) (lf 9445746397716005191840) (lf 3227943)) (node (lf 2213753419977885646860) (lf 14295867589) (lf 7315742819) (lf 1597575)) (node (lf 15235113123) (lf 1695823) (lf 62129856913457) (lf 126456320278586))) (node (node (lf 13758472325) (lf 4228243499) (lf 51133398294557) (lf 1153061709118554334)) (node (lf 14295474325) (lf 104466155389082) (lf 1876069) (lf 3309887)) (node (lf 990878240020267148) (lf 15638143175) (lf 68727060930661) (lf 17046683655)) (node (lf 125905424130181) (lf 132505178579089) (lf 1007735) (lf 16107724912))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeda427c3650869 0x7a428c499095a 0x6dc05243b38766 0x19041db4853837e) (w 0xbe413948558c7e 0x1ae43a286e890af 0x216631586568dd3 0xe8c34f87430e21)) (q (w 0x21761ab885b801a 0x109c42fc0dd0599 0x124425083b690c3 0x125425383b690c7) (w 0x34350869e90cb 0x1a743a386ba8d3f 0x1382350c00d0122 0x75c12c4867880e))) (q (q (w 0x312434c27704e6 0x1442435c12b00a6 0x10a2436c59d0406 0x1aac361486f86aa) (w 0x1b0e38586ab8122 0xb32385c07704ed 0x1d14356487181fe 0x21ce048805b0d72)) (q (w 0x196243ac1c10149 0x104c21b4877890e 0x103c22040ed81da 0x128c24983b690f3) (w 0x9dc05c85fc90f7 0x110a43ec59d056e 0x12dc338487f881e 0x220e0d783409103)))) (q (q (q (w 0x14aa442c5b70bc5 0x186a443c4f10a9a 0x3cc16448898c7a 0x223620784449117) (w 0x2192447c49d086d 0x219633286670b2e 0x1c3a448c49f086d 0xe8c35d88938e8e)) (q (w 0x67c0aa48958122 0x226627d861a912f 0x226e3e98757003d 0x139244ec41301b5) (w 0x202c052489f8802 0x1fbc00f48a18ed2 0x228e1b085148fdf 0x1992371c7470dc5))) (q (q (w 0x3ac16448a58b4e 0x22a6079889c914f 0x1452367c7470d9d 0x1a9c36648ab86ca) (w 0x1b362d086648d4f 0xe42456c1ed058d 0x292457c3e907d6 0x14dc28548b1832e)) (q (w 0x84c16e48b389d2 0x219631b8864916b 0x111245bc62b0cb1 0x18dc33148b986ee) (w 0x22f62e880a49177 0xb1a45fc5990a21 0x169c28848c183e2 0x7c416648c38406))))) (q (q (q (q (w 0x231e278850e918b 0x9ba464c2910149 0x85405248cb84a2 0x1edc3458864919b) (w 0x1392432c7ad0f6a 0xeda467c40108be 0x234e31c88d18c76 0x29246ac32705b5)) (q (w 0x65c46448d7855a 0x21320cbc303060a 0x4c2464c63d0c86 0x103c21b4131837a) (w 0x236e128830491b3 0x1a0a46ec6170885 0x238634588df8982 0x238e194832b0149))) (q (q (w 0xb32472c3230601 0x1c3c1d148e783fa 0x23ae27a851091d3 0x143a476c3770891) (w 0x93447248ef86ca 0x23c6192830291cb 0x239405288f3828a 0x23de305865891eb)) (q (w 0x1b3247cc4090885 0x117c09846cd8d1e 0x20ac34788248263 0x19e42ff867691f7) (w 0x19e630884288cef 0x23f60cf84770995 0x158e2ae85630a0d 0x23fe05680ab067d)))) (q (q (q (w 0x7160e280950391 0x199c2c7859f11a1 0xa4c18041c98cd6 0x23462b485d70532) (w 0x1a1a480c6250cad 0x1a72481c30308ee 0x13a428449058e8e 0x242608888b8920f)) (q (w 0x1c3634d870d0745 0x10d2485c377088d 0x1854340490d86be 0x1634279850e921f) (w 0xac615880a48b1b 0xcf2488c4110869 0x152c2894913834e 0x10d248ac4f106ca))) (q (q (w 0x304052491786d6 0x15fc32b49198332 0x1afc39e86fc9237 0xfca48ec0910642) (w 0x24435c869b0e32 0x34c23a81548d37 0x19941e988d2923f 0x66c0aa41c98392)) (q (w 0xc0417f86471243 0x142430386569247 0xddc2a5852c924b 0x18e4431492789e2) (w 0xb72431c66b0cca 0x6e443a49298222 0x24ae18882de90eb 0x492496c25504e9)))))) (q (q (q (q (q (w 0xda4289492f820a 0x6bc171879c9263 0x66c0ab49338682 0x69c040817c926b) (w 0x3fc417844d024a 0x112c21a493781ba 0x40c0d7835f024a 0x1e7400889370f6e)) (q (w 0x1134092401181ba 0x4043db882f035e 0x1e04008801f01f6 0x4b43ce810501ba) (w 0x201c41188d30c2e 0x192c46489350cbe 0x962008c0d10c76 0x10d2096c28f03b6))) (q (q (w 0x24de30b835f08a2 0xa7449cc08104ed 0x90413a493b867e 0x5f4308813b05ee) (w 0x24f61aa83d70852 0x1a8e1d186a30e25 0xfd4389c08107b9 0x69c41c844d127a)) (q (w 0x208c42888d30c46 0x20bc3ce88070c72 0x37416180ff01ea 0x24f61b5851487eb) (w 0xf7249fc21305b1 0xbd24a0c3630066 0x250e13a813b0482 0x6024a2c3610a1d)))) (q (q (q (w 0xb9416d49478102 0xd5421649498222 0x253608882da9297 0x253e285860d0851) (w 0x8ca49ac0d71269 0x444222495180a6 0x2556274850692a7 0xe8a4abc1af0679)) (q (w 0xc1c4ab47118e22 0x256608a82dc92af 0xb324adc3d70a29 0xb84163495d8406) (w 0x218a4b0c1f712bf 0x258e41c88638d1e 0x2596170821705b1 0x258e425859f12c5))) (q (q (w 0x24ce18382a71265 0x24438c87450d71 0x234c499896292cf 0x18f43f288071046) (w 0x24ce31b89610f9e 0xb62431c59f10c5 0x8b418889698412 0x218c42582a70676)) (q (w 0x201c41188d31072 0x18f43f2830703c6 0x24cc31b89610f9e 0x21042d2894490c7) (w 0x234c30a85330a8a 0x25843e788071046 0x1edc43189458c6e 0x115427248638c6e))))) (q (q (q (q (w 0x25b6183834092d7 0x7a4b7c3111299 0xb2407780fb03e2 0x218c31b88070f02) (w 0x8244a2822c92e3 0x25843e7831105be 0x2040bf893503c6 0x21444b882c311a6)) (q (w 0x18dc40386391046 0xcfc31e863b10c6 0x234c0408181034e 0x201c31c882310a2) (w 0x25c416188630c6e 0x218c153896290c7 0x1f3c403882311a6 0x24ea431c63712c2))) (q (q (w 0x234c31e87e507ea 0xb1c31b88071046 0x9d21fac863059a 0xb7c0ed893b8102) (w 0x7c00883f50622 0x24cc3db80ef01f6 0x1e0432e82c7059a 0x218c403882311a6)) (q (w 0x16ac33540118c6e 0x18e43db885107eb 0x18dc403882311a6 0x218c16389330022) (w 0x1976274851c8023 0x24235dc6bb0121 0x182421346e98dd2 0x2166184885890a3)))) (q (q (q (w 0x22c2431c3090cb1 0x22c616e82db052a 0x234e2078451086d 0xb7a499c5770cd1) (w 0x1c5c1d149458412 0x111c20a84ca8e2f 0x13e430d4963888a 0x25ce2e6852892e3)) (q (w 0x1c1a357c7430d5d 0x1a6400647078e86 0x6ec0c046998e8a 0xb5411e497580ee) (w 0x7ac128826c92ef 0x13c427985d892f3 0x190c3e9885492f7 0x25f63ab80a490ab))) (q (q (w 0x12c24bfc6250cb1 0x143a258c4b50752 0x182421244b58aaa 0xfa42fd49818cb2) (w 0x44409b498387de 0x261e20184e2930b 0x2626196832f0149 0x262e3de887b0f3d)) (q (w 0x14ba4c6c6170cfd 0x22024c7c04f00a2 0x249c3ca48818b5e 0x4344664991842e) (w 0x14ba466c2db05b2 0x142a4c9c3ef07d6 0x1a0a4cac60d0842 0x2376260845511ba))))))) (q (q (q (q (q (q (w 0x265e2e485910bf1 0x26662a785cd0bf5 0x12c3a781310e95 0x21ec3d04131809a) (w 0x1c1c39a47d38fa6 0xdc61a683708e6b 0x17e243dc6250ce9 0x1dc0bc499b8b46)) (q (w 0x267e1ec84ae933b 0x19524d0c44d0f25 0x243c4b949a38aee 0x1cf435f490f8b9a) (w 0x1b663a386d88d7f 0x16bc2f2473d8dba 0x16dc3ef49a587e2 0x1ae43a286d4934f))) (q (q (w 0x26a627885308dab 0x145a36ac6d50121 0xf642fc49ab8b3a 0x189432a49ad879e) (w 0x26c612a8300935f 0x185c2ba49b38c8a 0x134c2fb49b58c32 0x1f5c4be44d38bea)) (q (w 0x13402782d68beb 0x25f6088844685af 0xb7a4dbc4c10d0d 0x1a0a4dcc04d009e) (w 0xb6a239c47308de 0x1d1c39d49bb822e 0x1c3e1d185c10e1e 0xc0239dc6450601)))) (q (q (q (w 0x4fc17a49bd84a2 0xadc15780a4937f 0x270e22a84da9383 0x4ca4e2c4c10802) (w 0x13d40f049c788be 0x250e4a1817c9393 0x20f24e5c25304dd 0x324e6c5450a8e)) (q (w 0x224c392469d8d3a 0x1a1a449c4bb0746 0x241436349cf8c86 0x1afc04846c7801a) (w 0x24161bb85288d7f 0x19624e8c4c109bd 0x13a428f49d390a2 0x269427049d58b6e))) (q (q (w 0xfb447e49a58d0a 0x247e0b8891e91fb 0x13f22ecc3ef0bb1 0xfbc2eb44fd86a6) (w 0x132e1f684ca8baf 0x87a2eac3ef0ba9 0x12c035421f809e 0x24661f6891880d7)) (q (w 0x25ea4e7c327139d 0x114084497b87de 0xfce1f083f28213 0x1621bac04906e9) (w 0x10c02d40598086 0xd6e1a2835a80b7 0x171225dc3e50975 0xf9c2e045c587ce))))) (q (q (q (q (w 0xd761a2835c8b83 0x13ba2e1c3e70b85 0x11c10844ef8696 0x241e29b89068423) (w 0x1f4a496c5971259 0x1f044c547d38fae 0x21ce02188729317 0x2342481c6471205)) (q (w 0xd340e448d187de 0x1c3e1f3870e8393 0x2332432c7a510c9 0x1aa400648cd85ca) (w 0x36352800c8d53 0x242352c6bd0121 0x1b0404846b98d72 0x1af637782c08123))) (q (q (w 0xb02360c6f10581 0x1c541d142c18de6 0x13be39784ee8747 0x1ad235cc7450d71) (w 0x1d1c37a46b58e8e 0x1bc63a387048ddf 0x1a72379c7470e65 0x1d1c474469d8e8e)) (q (w 0x13be3a384ee8deb 0x1c2235ec7470d79 0x1d0c36247058e86 0x1b263a186c88d8b) (w 0x1b7a36dc7430db5 0x1d0c36046df8e86 0x36395800c8d83 0xe8a048c72b0121)))) (q (q (q (w 0x1c0435843a38e56 0x1ade38086b68d63 0x1b82369c7010da5 0x1c0437346e18e02) (w 0x1bb638086ec8dcf 0x1aa237cc7010df1 0xd4c00f46a98e02 0xd361a6801e86a7)) (q (w 0x7a1d3c3a7003d 0xd0c00f435186a2 0xd3e1a7801e8687 0x7a1d8c3b1003d) (w 0x1fa400f47018eb6 0x1c563f5801e8e13 0x7a395c7bd003d 0x1fdc00f472f900e))) (q (q (w 0x1d0e3d2801e8e67 0x7a3a2c7fb003d 0x200c00f47478f16 0x1e2e3f9801e8eb7) (w 0xeda00fc7ff003d 0x4c1db401b8036 0x7600e83b68027 0xdd21dbc75f076d)) (q (w 0x1c521bac3e3068e 0x1d741a147158eca 0xd3e028834e8687 0x1c22380c0410e01) (w 0x1d941db47098ec6 0x1cae3a9872a876f 0x1cca397c7810e5d 0x1d3c3a147338ee2)))))) (q (q (q (q (q (w 0x1d163ba87448e87 0x1d1a3a7c7690fdd 0x1df43ad47478e96 0x1d763b6878a8eb7) (w 0x219200fc779003d 0xdc041475f8f52 0x94438a80a4806f 0xd3421d4771849a)) (q (w 0x1e9600d874e8f17 0x202c12882550026 0x1fa60a983b08f7b 0x1fae23a86470609) (w 0x120424486270e21 0x1f2a3f7c65b0cae 0x184a3f9c7c70afe 0x17406247f789da))) (q (q (w 0xc9c321830080bb 0x51419282fe8ff7 0x994131803e8fff 0x137420086909007) (w 0x13cc30d480789be 0x23a6323847890cb 0x724ebc9b30035 0x1a824ecc2510e76)) (q (w 0x1cb24edc3430e12 0x118c25d80b10d56 0xcf419d86590312 0x22524eec62510f6) (w 0x1a824efc2a30af6 0x27863f8880d0ed6 0x1a863df87bb0d41 0x278e41885450f89)))) (q (q (q (w 0x14222e9c5d30a51 0x1ca425d49e58aee 0x1e9600e87a493cf 0x19ac31c863b0b56) (w 0x6c3a149e98cce 0x6c44d49eb803a 0x18ec2d589ed803a 0x27be333866b0c72)) (q (w 0x744f8c01b0e8d 0x18e431d85ab13e7 0xcfa4fac6670cd6 0x3bc0ab49f7854e) (w 0x4a4fcc18102fa 0x19ac31c863b0b56 0x3bc16449fb8cce 0x27d64fd89f493fb))) (q (q (w 0x27ba4ffc0fb0301 0x1cfc2e049ef93f6 0xbdc14085650122 0x27ba2b2c6310ce6) (w 0x11a409f45c18fae 0x27be206842688d3 0xbda4f4c9fb13d1 0x1b943688247027e)) (q (w 0x19aa500c0910d7e 0x4c4f64a038b42 0x7660ec861a93db 0x281631085b70ce5) (w 0xcea503c3f109c1 0xd542854a09862e 0x14b414b85d69417 0x18c45024a0d8a52))))) (q (q (q (q (w 0x284614a821e941f 0x1752509c1af0f59 0x24d40be4a158ad2 0x2866354871e942f) (w 0x1a9250dc70d0e31 0x49a50ec3190636 0x7a50fc0450086 0x18ec4fd801b003a)) (q (w 0x165c2d586671036 0x4c4f549fb8b42 0x82408282de93d7 0x288e18b89569443) (w 0x19a23d2c0130f49 0x1aa512c6390b26 0x25415d4a2780ee 0xaea515c09f1453))) (q (q (w 0x78c1378275016e 0x87410d822d04b2 0x115422040b78412 0x28be0ed82de945b) (w 0x28c61b0854b0a1d 0x12d2519c4150c35 0xc7c33a44b586c2 0x16cc2bc85e2863f)) (q (w 0x15e42758508946b 0x16dc3108670946f 0x28ee36f82109473 0x1caa507c317141d) (w 0x28f6009801d0036 0xb1251fc3170ce9 0x18e43344a418402 0x52c166801b04d6)))) (q (q (q (w 0x2314040807d0e56 0x290e3e0817b0302 0xfa51ec7c11479 0xd5c37a4a4586aa) (w 0x10a2523ca370a1a 0x1a7420686130a06 0x19ca281c1e503ce 0xc76318831d0b72)) (q (w 0x79427689950c25 0x184a525c2bd1493 0x19c2526c3490696 0x19d2527c3e707ca) (w 0xd72528c1870312 0x103421384290786 0x1ae435d87030d3a 0x18c40c8831e94a7))) (q (q (w 0x10343638108863f 0x102c23184268d8f 0x6ac0c8812494ab 0xa940d9833e94af) (w 0x294418f812494b3 0x4fc2b24a5b8c62 0x297639284ba8acb 0xcea52fc5a70cd1)) (q (w 0x49a530c29f0626 0xd7400080550212 0x1ae435f87030d96 0x1a3c40c4001943e) (w 0xc5419e4a63901a 0xd142144a658356 0x295425d4a678692 0x141427786dc94d3)))))))) (q (q (q (q (q (q (q (w 0x103421486130422 0x1b7410844ef839a 0x10b41e3858a94d7 0x1bcc281869d0056) (w 0x299c31884ef14d6 0x1a7436e44ef839a 0xafc21482110056 0x16dc0e684ef0c22)) (q (w 0x8c42f282330aba 0x299c50f85470bce 0x4ac05980b1010e 0x13be226861d00ae) (w 0xc744f3c6bf13cd 0x29ae30e8631149e 0x1232536ca5513cd 0x10a2537c6a30e46))) (q (q (w 0x1592538c4270786 0x1bd45388611081a 0x16f425d87250d9e 0x29545358a6d0b7e) (w 0x19d43398a5912ae 0x287c52d8a67062e 0x113430e8631149e 0x15401582328acb)) (q (w 0x29ae14285e492af 0x1c0c15e87f706b9 0x29ce38b870d0d52 0x179c14285050459) (w 0x178a53ac2a10bca 0xa0c143822d0a0a 0xd4c30d4a778542 0x169c41e4a7986a2)))) (q (q (q (w 0x15dc1f985e694f7 0x1ae453ec6690e32 0x27dc540c31314ff 0x11342a38a1f054e) (w 0x1afc2da86a29507 0x178a351c48d0e46 0x2a1615386a31266 0x29fa540c2a71501)) (q (w 0x1a6453e4a878022 0xa0417b82bd057e 0x19a42bb85e3150e 0x2a1431a84671502) (w 0x44213842912ae 0x29f60d782a714ce 0x151c2268a1f14fd 0x1b4c09f4a7f854e))) (q (q (w 0x16d4140871705ee 0xc4c33485770bc6 0x1824205840d14fe 0x2a0c0d78a7d0c22) (w 0x287c1538a670022 0x10b2140c44d0a8e 0x179c53ec3bd0776 0x4414086690aee)) (q (w 0xa062268547054e 0x29fe18a81ab13ed 0x2a061f083e70bc9 0x151c1538a7f0502) (w 0x1a2c34488348503 0x212c34788389507 0xa061408a859506 0x15c543c1b30255))))) (q (q (q (q (w 0x11342b282811513 0x11402181288503 0x2a2e31d801a8acb 0x2a363d6868b0f6d) (w 0x604334826b0599 0x2a360088a8d151f 0x27dc0f1811f0465 0x37418b82a7059a)) (q (w 0x47c19f4a918a8e 0x80c4184a938466 0x1d7431c8a8a952b 0x231404082010cd2) (w 0x20d43d681810b42 0x18e400d4a8b901e 0x9ac00f86690296 0x5ec46280810402))) (q (q (w 0x1a3c3d9881b0302 0x2a3454882cd1516 0xa0614080dd01c6 0x1a7c35d85b50e21) (w 0x3ec3a34a8b8d3a 0x8c1184a8d81de 0x1a2c3c94023845a 0x29c45374a978f3a)) (q (w 0x2a6652a842714df 0x11042f386171265 0x112c26e837707e2 0x1b7c0e682109537) (w 0x1c9c54ec2330462 0x295453684bb11fe 0x18c419f8a510cea 0x27c254fc3170c3a)))) (q (q (q (w 0x18e431d80350102 0x2a3c0c088c5059a 0x1e0c54d8a9f01ba 0xcec3cb84b7060e) (w 0x1a545078675063a 0x1d242ed8547054e 0x1874336878f0f1a 0xd654b83170c62)) (q (w 0x27c60f889390039 0xd43cc868f0f25 0x18e431d89f2806b 0xa0401a49f38f1e) (w 0x1f9434587da806b 0x2a3e18d869a8503 0xc6415385e714fa 0x20450b82de952f))) (q (q (w 0x19c42db87df016e 0x187422687a114da 0x1d543ea85470bb6 0x18ec31c89ed0c46) (w 0x285e3eb85770cd2 0xb7c2f280b7134d 0x6bc092810507e6 0x18ec4f683b9142e)) (q (w 0x2a5c2bb86690c72 0xc6418d86ab0e3e 0x1f543aa87d70622 0x151c2ed844d1512) (w 0x18bc33a40b7854e 0x16e435d8a6d0dea 0x179c2f18a7d0b66 0x16e453649a78c3a)))))) (q (q (q (q (q (w 0x19a431186750ce6 0x27dc0d589a70aee 0x1d542a382a7016e 0x2a2430e87d50fa2) (w 0x18ec4f640b7889a 0x1a3c3ed49a78cd2 0xc3a05bc0b70fc2 0x47c35d83410dde)) (q (w 0x8cc141831b00ae 0x151c153822d1526 0x285e0f187d50eaa 0x18e431d808113d9) (w 0x1f843eb85a10cd2 0xb343d08181142e 0xa0405b80dd01c6 0x6bc09240b78f0e))) (q (q (w 0x3bc07d889a8503 0x2a5e0f28508942f 0x199a01ac035016d 0x29a433a40b78022) (w 0x2a6e355872d062e 0x296c50f831d09de 0x18742268631149e 0x1382277c0b71522)) (q (w 0x168453d4a918802 0x4c00d801e94f7 0x169454fc81b003a 0x16ac54f4aa18b32) (w 0x6b40954aa38b42 0xfec27041ad80ae 0x27ee4fd866a954b 0x13be01a85c109de)))) (q (q (q (w 0x2a9e22589d11341 0x18e43c7801313e5 0x1e3c4fa49f38c76 0x209201ac03509de) (w 0x4f425d44ef8d16 0x1a7c12382bf05ee 0x1a9431881e703ca 0x1afc39486bb0dc6)) (q (w 0x14341dd83f293eb 0x6ac35c871913ea 0x296433a85e7146a 0x18c418b82a7067e) (w 0x1e924fac61d063a 0x27d441547a59016 0x20243f687670b42 0x27d6277882f0aee))) (q (q (w 0x27d64fa85a7104d 0x27c04a82bb13e1 0x3bc07d81570e9e 0x202c040818102fa) (w 0x6bc19f4aa98f4a 0xc5c1538aa90f56 0x18e431d85db0fb2 0x27d447d882f0cd2)) (q (w 0x2412277c7d909de 0x151c47d49f58b5e 0x202c4f444ef89de 0x112c44f882493d3) (w 0x1e4427789e89557 0xb3c4db4035806a 0x3bc3ad81e1058e 0xeca277c2cd01f6))))) (q (q (q (q (w 0x7c4100818101de 0x15b42b584ef04d6 0x67434344ef8efa 0x5f40778157098a) (w 0x16b41d483db0302 0xc1c44144ef89de 0xaec517826c936f 0x1d6c04f809503e2)) (q (w 0x3ec077893502ae 0x16b41ed818102fa 0x13bc31f867b0c82 0x1a5c2bb85e30b5e) (w 0x1d6a277c5db0d22 0x207c00e80130036 0x1a8c4f78a8a8cf7 0x1a8e2f185e714fa))) (q (q (w 0x1c3421687210919 0x1a8c2c085790a0a 0x79416680dd1512 0x123615381e303ce) (w 0x178c52382850d75 0x1aec1f98a6a8e43 0x1c842c086f50e36 0x28dc116823300ae)) (q (w 0x15d2246c2a7091a 0x13ec12985e30b5e 0x3bc214875b0a0a 0x78c16680dd01f6) (w 0x184c15f869e8e43 0x171430f851b041a 0xa1404886a50e7e 0xafc09e80ce8a37)))) (q (q (q (w 0xcfc549869f023a 0x1c6435c83130416 0x146c2f283f30e3a 0x8b4119805500ae) (w 0x18d41d08397054e 0xa245148156819f 0x20449c893b02fa 0x7431f8720823b)) (q (w 0x3ec077875b023a 0x102c06781e3059a 0x1dec277848d08c2 0x29fc40f881d1002) (w 0x1ed42ed86910cda 0x20b422682a7136e 0x13fc01a879b0fc6 0x103406f8428827b))) (q (q (w 0x15e428287170d52 0x15dc351420b8b02 0x10a41aa89570a2a 0x1184320861b0812) (w 0x4762d4811c8513 0x186c28a840910dd 0x47433d863f0b2a 0x1d6c0e584f50512)) (q (w 0x37407d80ef1512 0x4f441f8203059a 0x29fc34889b70f6a 0x2074400877b054e) (w 0x1e6c416844d0fc6 0x49209ec5db006a 0xa2622680df020e 0x1bd21cbc0df10b5))))))) (q (q (q (q (q (q (w 0x123651b8a470b02 0x8c2277c61f0a39 0x16d42f1451b9442 0x184428187248af3) (w 0x16f41168a990976 0x19cc52a8a6d050a 0x187431883170cea 0x1a3442689b71512)) (q (w 0x2074400877b106e 0xb7a281c849089a 0x74c3ad820901ae 0x8c2351c1cb03ca) (w 0xd5c38b47218422 0x292c28586330c6a 0x1a9434f84ed03ca 0x24ac52c46338d56))) (q (q (w 0x47c14282308c6b 0x296419f86730c66 0x213430e8631062e 0x37c07288370d1a) (w 0x2074400877b0a06 0x1a7a281c8490f36 0x10343ad87270396 0x3ec07784bb0046)) (q (w 0x16f416682851532 0x19cc1018a5514da 0x18c418b87b50cea 0x21344db8a890c3a) (w 0x20043bd88370d1a 0x21243cd844d103a 0x78c18b8a928b7b 0x20dc34682cd109a)))) (q (q (q (w 0x140c41f85bd01ba 0x2a6a281c8490f36 0x2a2414f861d0c62 0x1dec41b868d109a) (w 0x16f6424844d103a 0x142c12183570b11 0x26240f286a30a12 0x1dc03e87310d3e)) (q (w 0xa9414f86b90d4a 0x1814300861d109a 0x207c40e88010ef6 0xa7c31942438efa) (w 0x20043bd8243054a 0x20fa121c7b5103a 0x5ec0c0824312ba 0x38c06f80e50f6a))) (q (q (w 0x1e6c28185bd01ba 0xc540d5833e8487 0x16f630e8a5a8a07 0x2134300c68d106d) (w 0x1a8e424844d0b7a 0x26242e8821d0535 0xbdc42688450482 0x18142ff861d0c3e)) (q (w 0x2122392c77d103e 0x115440346018c02 0x1a4c3188675096e 0x2943928601109a) (w 0xc54281829d00ee 0x60c424877d103e 0x1ed40bd813b0302 0x90c35180dd01c6))))) (q (q (q (q (w 0x20b43f1813d0f36 0x734118413d806a 0x14cc43642438466 0x211427885471092) (w 0x140e2a2883f0a7e 0x137a09ec035027a 0x20dc351c4c108aa 0x79c1194725909a)) (q (w 0xc7454d472780aa 0x2a24392861d0c62 0x212453f881d0ef6 0x201e3cd87e3089a) (w 0x2572392c61d0e49 0x6744d2492b81ba 0x41431a49a5898a 0x6cc11881290412))) (q (q (w 0x29413c863300ae 0x2074400877b134a 0x37c153877d103e 0x18ca31ac79b01ca) (w 0x213418e831714b2 0x1c9403b88370c6a 0x5ec0c0892b107e 0x201c06e80df01ca)) (q (w 0x29fc40e88010ef6 0x212415389b70f6a 0x18ce3cd87e3089a 0x19fc31ac4c1106d) (w 0x153c1bb85290c2a 0x1a12392c84d0b9a 0x201e26088671312 0x187430f87251089)))) (q (q (q (w 0x100426084e08e4b 0x27a641b884d134b 0x288627a855510d9 0x18ca514c4f50a29) (w 0xd4416813d13d2 0x12dc548883693d3 0x27a431883170cea 0x4f431987e30e4a)) (q (w 0x148209ec035105a 0x146c094463386ea 0x27a60d986a48e4b 0x4f2517c6d703d1) (w 0x1f1201ac0350a06 0x2a1a09ec7cf0d16 0x16f433a8a6d11fe 0x1874318831d062e))) (q (q (w 0x1f343a887bf027a 0x1e7a09ec7cb089a 0x4f406e80e31486 0x1f1209ec7850f9a) (w 0x1f0c3e6813d0d1e 0x18ec2d58a3c827b 0x1f3433586670c72 0x4f601a87b9027a)) (q (w 0x20443fa876f1129 0x145406e886e8a07 0x299c44a45bd859a 0x1b6c0f44a37943e) (w 0x8cc02381cd0d4a 0x28dc072811f0462 0x160c2bd847d1502 0x6cc53086570cb2)))))) (q (q (q (q (q (w 0x113448d8a7f0682 0x73618482a70c56 0x7a40f082090045 0x13cc1d981cb04a6) (w 0xb3455480ef01f6 0x118423280cf0406 0x160c2bd86db0dea 0x196435286bb0aee)) (q (w 0x1eac0d98a610cae 0x29fc4db8341104e 0xa9c2ed862b1236 0x1da43f687670612) (w 0x1442067c1cd1012 0x33a36dc4f10a96 0x176c32586910cda 0x41c2da86b89487))) (q (q (w 0x1c6c38c869f0dea 0x179c2f183f30e3a 0x194c4a58514820f 0x13b454b494b8aee) (w 0x292e275885a948f 0x109252dc95706b9 0x1952535c349068a 0x141a53fc4830b06)) (q (w 0x3ec3ae4a4b9496 0x4f2543c7ad01de 0xc5c3394a439486 0x1a344204a8b8c3a) (w 0x2548c83d1062 0x180c1778429062a 0x62268a890c0a 0x13d4177c5550a21)))) (q (q (q (w 0x20d41668a870c0b 0x190400e4a97952a 0x18444a1861b07ae 0x13d42de85150812) (w 0xb3407780fb003e 0x1a3440d87b30406 0x3ec302872e9287 0x1edc10182cd01de)) (q (w 0x2a4454b89431096 0x156c2ae857d1516 0x18162bb83090c56 0x2064545868d1041) (w 0xd024a1c3e7101a 0x2a6e1528a978366 0x2aa63b587f11129 0x2ab63bb87fd1129))) (q (q (w 0x2abe3bf88051129 0x19d44ee87591125 0x1a34557861d062e 0x250c54d8aa9155a) (w 0xf1c23e860514ca 0x298432b8659090e 0x1816226862b0612 0x252a449c40b0849)) (q (w 0xe8c39b494389ea 0x20ba558c5871297 0x157454588250d1a 0x2ace184862b0cae) (w 0x20bc30e831710f5 0x1c5c23188250d1a 0x196435583c71566 0x29845328a9b0cae))))) (q (q (q (q (w 0x1fb43b3862b0612 0x290c302882b1012 0x45c0524a43827a 0x82416f81e10496) (w 0x2ac546823109ea 0x80c35d82cd014e 0xcec3ca8311062a 0xa9c2bf86f50682)) (q (w 0x1d243c4874b0af6 0xf1c530878f0f1a 0x121c3c1847d0cae 0x2ace184862b0cb2) (w 0x157452882a51129 0xc5c545833d0676 0x1e64346879d0c3a 0xf1c23e87931566))) (q (q (w 0x18ac53086570cb2 0xc243c687490f12 0x13d454682cc9567 0xd640f3894e956b) (w 0x290c5598790956f 0x16d43554a43827a 0x1c6c38f81ab0dea 0x2a2408383f3024a)) (q (w 0xa9c39385e30bce 0x1c5a083c44d148e 0x37c21186a90ac6 0x178c3938a47020e) (w 0x152c2954107854e 0xfca2dac4f50436 0x16c438fc6f50e36 0x2a2444d85b50fbe)))) (q (q (q (w 0xb3406e80ef01f6 0x1d5408387dd0406 0x16bc2f387d50fa2 0x1e1c22682a70bc6) (w 0x1e8432a8a7f08fa 0x291c1ae45b1861a 0x1c5c38886a90e0e 0x109c01483bb01be)) (q (w 0x19443138629084a 0x1f443aa85b10c12 0x113415385e70faa 0xa1c44a45b18f0e) (w 0x189c31484830356 0x195c32d83410676 0x178c2d885b59536 0x1f543e88755054e))) (q (q (w 0x86c29545b18f0e 0x52c4f64ab389f2 0x5ec03e80811136 0x2ae63eb8a170302) (w 0x1f7c55dc54f1565 0x2afe2d785bb157b 0x295c12286e30d75 0x159c338867304fe)) (q (w 0x156c2758ab9157e 0x602122c7d50eaa 0x9fe50b889b00fa 0x2af22b3c1ab0511) (w 0xc6433985af0b7e 0x31c13f85670d76 0x91438b86f50d52 0x1f443aa8a89156e))))))))) (q (q (q (q (q (q (q (q (w 0x1134523861d0faa 0x3942118a4a848b 0x1d54523824501be 0x285a122c7d50fa2) (w 0x80c16685679442 0x91612287e48dc7 0x11f424187db0d1a 0x1e1c2d887e10caa)) (q (w 0xa41ab83969443 0x189c3148507084e 0x288430386090ca2 0x1e8437187dd148e) (w 0x1f543e88755061a 0x16c43f08787089a 0xe5e521813d0fb2 0x1f94510c68d0fb5))) (q (q (w 0x1f841cb89011497 0x290c3ec813d0b62 0x3744a18a16872f 0x1e842d8c203059a) (w 0x63c19f4943861a 0x74c0958125044a 0x9e451b82490356 0x5ec0a180770bea)) (q (w 0x72c50b827f0302 0x141438b86e70d52 0x1844306840b081a 0x2a24213842d156e) (w 0x9263ea87d10eaa 0x172431f89890d0d 0x12dc309861d0fca 0x27b4212846d0a02)))) (q (q (q (w 0x1c5c16084610816 0x1f5c3ab86a9001a 0x363ea87d10eaa 0xb06388870506e9) (w 0xdcc55ec4550715 0x7442a787df0a42 0x18742008a490bee 0x172c51087e50d26)) (q (w 0x9fc0a189c10bea 0x340e584ed1572 0x15dc22687d70eae 0x1f6407280df0fba) (w 0xdc40bd813b00ee 0x3740c0807d0102 0x60403b807d00d6 0x16143f0824901ba))) (q (q (w 0x250c3ee857f0afa 0xc3432786530f42 0x1f64226813d0c96 0x28861cb8a430f0e) (w 0x292614f83190675 0x22540d5831b0679 0x1f94560ca49157f 0x1d5423e87db0d1a)) (q (w 0x2b0e54d87d50fa2 0x2b0c525c97f1495 0x15fc2be85850fc2 0x2154320811c9587) (w 0x13d42de84090c36 0x1e8416680ef142e 0xa9c1a081af0406 0x1f5c32587e10d22))))) (q (q (q (q (w 0x4762bb8787089a 0x1f6424386e30f41 0x2b0c3ee811d1496 0x1e1c3ec813d1442) (w 0x4f208ec3971486 0x10344df439790b2 0x13d42de89bf8c22 0x20c454a82cd150e)) (q (w 0x2aa436885610afa 0x18ac3b5880d0d7e 0x11f424386530aee 0xcdc0954a218906) (w 0x1544ab82f31487 0xaf415f869f027e 0x1b444df84290c26 0x287c00086a50d7e))) (q (q (w 0xaf417a4001889a 0x5ec352869f0276 0x3944ae87af0ede 0x15f400080dd01be) (w 0xe741cf855f0ac2 0x11f424386530c56 0x173440340018906 0x28dc4d28818827f)) (q (w 0xcdc1794957889a 0x15943738231048e 0x1c5c0218047000e 0x78c1664007912a) (w 0x1c1a5850b134b 0x2252525c17b0276 0x292c561c74d0f46 0x2052525c95d0a06)))) (q (q (q (w 0x99c20088b31332 0x1e9c166818103c6 0x25742818a4b1032 0x44ab80dd0846) (w 0x11f424381cd0c56 0x29845328a210906 0x73622686531536 0x255e38884ed0d3d)) (q (w 0x4f41cb811d0399 0x1c3ac89dc839b 0x187418b817b0276 0x2b0c51b8aaf01ba) (w 0x120c23e84870c56 0x11345328a611536 0xf9c5458820800f 0x299400080069333))) (q (q (w 0x26643298a9b14c2 0x157454540018c56 0xe5c0e68000800f 0x3ec3844001827a) (w 0x13bc40a41cd81de 0xf9c1f184e709e2 0x13be4b4822c872f 0x25a62e4863f0cfd)) (q (w 0x4f4315800110c5 0xa8615085788003 0x141a2bcc699145d 0x9f4387486389d6) (w 0x28860c282f09333 0x28be315830b10ed 0x292e142827d0459 0xa9c1848a09019d)))))) (q (q (q (q (q (w 0x20bc09f8828819f 0x1da4405861d0c3e 0x1545218726827f 0xbcc17a82bf0d3e) (w 0xaf43fb4769848e 0xa4013850a8fef 0xbd430782bf01d2 0x4fc3fb82470ed2)) (q (w 0x12042328467104a 0x1fb4315857d112a 0x1a9436283c70612 0x1d9c40480910dca) (w 0x147c36d8828804f 0x6bc4db812b044a 0x1c8c412848b027e 0x2a6c5328a610d7e))) (q (q (w 0x24ac3b388091056 0x80c1d0855d0abe 0x1cdc2bb83c70b0e 0x202454d8a610122) (w 0xa64138a650ece 0x3a607d80ef0e9d 0x195c32c80270051 0x299454d8a610c56)) (q (w 0x20ac55583091056 0x408e813d019e 0x90c12389be8003 0x1aac55a80ab0b7a) (w 0xc5410186d30dce 0xd0419d87950e2e 0x18ac153891b0af6 0x29843c687490f12)))) (q (q (q (w 0x9e2bb87830612 0x1e541018ab505dd 0xcf2014c5770afa 0x22f2067c3151442) (w 0x1d2c16f8807022e 0x8c43ce82090f1e 0xcec0558311062e 0x225405382a50682)) (q (w 0x1e243c98a610e92 0x614179413f8f1a 0x33c19e82bd048e 0x1c5c373813f062a) (w 0xa4530878d0f12 0x1e0c32b80270f32 0x1964241847d145e 0x9e3c883090c56))) (q (q (w 0x1e7425b861d147d 0x9c2258aa709be 0x43c8862b0f26 0x8b2000c13d023a) (w 0x250c3ee402783d2 0x13043f240298afe 0x24ac3ee40cf8fb6 0xc6454781071512)) (q (w 0x12dc067861d0cea 0x195423e87db09c2 0x1d5408e813d14fe 0x179c1f887d50fa2) (w 0x1e1c3ec844d054e 0x291c35440cf8002 0xeec4ae87170fba 0x109406e80df01ca))))) (q (q (q (q (w 0x19443138629084e 0xa42f380cf0c12 0x1f543e88755054e 0x4f43c387d9089a) (w 0x72c00640298002 0x1a0a006c787089a 0x13844c483fb10aa 0x1f5c3ab84c110ce)) (q (w 0x914067c001023a 0x1f7432a847d0906 0x1e1c3ec87a10dc6 0x17e2083c001027a) (w 0x17d44e085cb0802 0x3455c827f0286 0x5ec04080770276 0x37406f80e50302))) (q (q (w 0x16142bb86530492 0x1b8c3ee81070afa 0x1f5c3ab811d0fb6 0x1e843c387d9089a) (w 0xa43f0813d061a 0x291c42e400d8002 0x37c072895d0fba 0x193c213842501ba)) (q (w 0x182432886270c52 0x1f443aa813d001a 0x1e1c3ec844d0faa 0x1dc0c0400d8002) (w 0x41e49387dc8053 0x15f43f086e30fb9 0x2a6c560411d8af6 0x72c0118026827f)))) (q (q (q (w 0x257444a8a170506 0xd0419d87dd0356 0x33c3f082a71236 0x1c3436b813f0fca) (w 0x1f543e88755023a 0x120c23e86571536 0x19643ed84870f42 0x4f43ec8787001a)) (q (w 0x16d42f140278002 0x33c3f0411d854e 0x1f443aa87db023a 0x1e1c00687d90faa) (w 0x4f401386250fca 0x33c3ed400d8002 0x25743ee857f0fc2 0x109c06e86250fca))) (q (q (w 0x9c304800d0c9a 0x1f6409e8787089a 0x80c36d40018002 0x9e41e8843001b) (w 0x17ca067c4f110d9 0x20ec4f184010b9a 0x3bc3a2411d8a66 0x13d401d81858f62)) (q (w 0x257443689ab09e2 0x1c42041cb8406 0x20443fa811d1562 0x15dc01386050396) (w 0x196432b847d0906 0xc243158533145e 0x1e2a2853f0a8e 0x2013c80d1551))))))) (q (q (q (q (q (q (w 0x1e62003c13d000e 0x1c3ca8797019e 0x151c29f85450a66 0x33c41540078002) (w 0x14cc00388271052 0x42a3853f0a8a 0x476243897e800f 0x1f743ef80cf0fc1)) (q (w 0x151429f8547000e 0x220a000c0010a66 0x3bc1664007854e 0x45420b88b88397) (w 0x1ec407d8184848b 0x91e27a886c830b 0x285a124c2031355 0xb2213fc2c903e2))) (q (q (w 0x9fc16342bf942e 0x10e213fc30d0f42 0x130443c42ef8c32 0xd94177851285e7) (w 0xadc1ff899a85eb 0xffe17182dc8743 0x38602a80e10255 0x147410786c306e9)) (q (w 0x1ad435d43758a3e 0x58c0b3818d00de 0x119e0fb82c688cb 0xc0a158c2b90561) (w 0x26f43ad42b98292 0xc2413f448b8572 0x144e2ab88be84ff 0x27b22dac4a713d9)))) (q (q (q (w 0x16f63eb85930b4a 0x172e0fd81ed1135 0x199c33284910b79 0x27b4250866a8c0b) (w 0x181431d86390b7a 0x185428745bd8fae 0x7262cc86650392 0x16d63eb84950b69)) (q (w 0x1992302c451109d 0x1254333464d8c72 0x89c095464f8c76 0x17cc14685d88ca3) (w 0x13dc30d428d8bfa 0x14c14e82368d87 0x1b4e31788948d8b 0xcfa36bc40f0869))) (q (q (w 0x1b4a371c3190546 0x6944dd46d38c5a 0x1442372c44712c6 0xb7a373c6690c2a) (w 0x80444d47238436 0x1d2e23d86588e6f 0x148a3abc53513a9 0xa6419845238412)) (q (w 0x16cc44a467d8cfa 0x189c32b47698b72 0xa8c4ef88950feb 0x1fd62bd87f48547) (w 0x1fde18c831b1129 0x1962403c6070a0d 0x11f444a48558c52 0x37c072869c9173))))) (q (q (q (q (w 0x22fe2bf85e2917b 0x37409549438fba 0x266e07f889092c7 0x216e2be81e510b5) (w 0x26ae22f845b0001 0x26de260868d0cfd 0x492403c8070cad 0xb8413f49bf834e)) (q (w 0x1f7c06787dc93ab 0x27543dc853f0a8a 0x27543dc49df8a66 0x27564ef87e10a8e) (w 0xafa083c541020d 0x10b215fc2c703da 0xd5416687d901ba 0x145c279847b0b6a))) (q (q (w 0x16640fe85130dce 0x13c429988c28a27 0x144c3f0853b0fbe 0x28944d345138a66) (w 0x102430d45b58fae 0x16d423d865f084a 0x23bc28787d906aa 0x16640e484f11462)) (q (w 0x151c29f87e10fbe 0x14cc3eb85130f72 0x24e20e4c9d50fc6 0xb8415f450f856a) (w 0x144e4b087b8857f 0x7260e487dd0a8a 0x151c08382170f71 0x171c27b8904820f)))) (q (q (q (w 0x3fc24f843a8b6b 0x1524067465f881e 0x15262a488c6819f 0xac2477c4c10881) (w 0x8f409c8135032a 0xd6a11ec2e5042e 0x215234cc6990e06 0x13ac4ab47038902)) (q (w 0x255e307850890ab 0x10a44d3c60d0a0d 0x189c2be865693ab 0x2826428865493bf) (w 0x227a4e5c5911395 0xf6c4ad489f88b6 0xfbc4c6844887b7 0x28ca4adc3eb07da))) (q (q (w 0x191c33d498d8c82 0x1ea44f54a218c7a 0x7bc1a7852c8f53 0x8ea0f7c4f103fe) (w 0xdc20ffc239017a 0xb409b40318062 0x86c16e423b8266 0x12fc320868293d7)) (q (w 0x223e227888e947f 0xe2211fc067047d 0xe941f483eb0062 0xfbc1f6867e9487) (w 0x10d4079834c9517 0x1bb438b4a8f886e 0xe341ea83708ddb 0x18f41814aa78bee)))))) (q (q (q (q (q (w 0x1ccc07787ae9553 0x38c24384269557 0x2ae62bf8900956b 0x2b060f681fb0e5d) (w 0x19ca562c6251409 0x16fe31083190b7e 0xddc48288810881 0xb740d0867c9103)) (q (w 0x14ae10b852b05b2 0xb6233ec21705b9 0xb72563c215065a 0xd42564c04d009e) (w 0x1a02565c1ed03f6 0x2aaa566c643064e 0xb62555c7af01f6 0x5fa567c2dd0342))) (q (q (w 0x4542244ad18292 0xc8c16c4ad3882e 0x6c3974ad5842a 0x7256bc823003a) (w 0x1aa56cc48f0936 0x9541824adb817e 0x3dc0fd82ca95bb 0x14f4153822c95bf)) (q (w 0x2b8e0ed821e95c3 0x2b5e411801315ad 0x5ec03e81490e5d 0x9041394ae58302) (w 0x2b9e09d817305ee 0x288201bc3d7006d 0x1f5c4f64a218c8a 0x174e27b85d293db)))) (q (q (q (w 0x2a8a550c5931541 0x3d45464aa38b2e 0x3a607f80e8951b 0x16d22a4c5990a91) (w 0x166c25a45b58a9e 0x28c62788a30896b 0x143a457ca43115d 0x15340f7450f8b46)) (q (w 0x153622c890883df 0x1a82458cac91161 0x88401a46a18ea2 0x24263d38ac2806b) (w 0x2aba521c8191559 0x1143634aad9042 0x1a661a286988d8f 0x1da24edc70113b5))) (q (q (w 0x150c53b476987ce 0x29d62a18a7494ef 0xb0211ec5510479 0xf9454c42c187ca) (w 0x2abe1f28a6c9533 0xa8a529ca6714a5 0xd1453942a38552 0x18fc32089ec94e7)) (q (w 0x103c4474ac38c86 0xd261a486c6911f 0x2a62160c3470581 0x53447446c794ce) (w 0x16442e385749533 0x164433d45c784aa 0x8043ad4ae98b46 0x1b540da4aeb83e2))))) (q (q (q (q (w 0x1b5607a82c8836b 0x29e41d983b10c91 0x784148833095db 0x422577cacf05b2) (w 0x1cea365c6bf0d96 0x534181473b8ada 0x9ca579c64715e3 0x24439f4af5849e)) (q (w 0x19d4143867095ef 0x2bee03e827695f3 0x9b257ec20310e1 0x129405b4aff8496) (w 0x27be06f89ee9603 0x236a55bc0e5156d 0x19a246dc14d0c8e 0x199a581c5a70c76))) (q (q (w 0x1432582c66507b2 0x14d43e44b078afe 0x210a29ac7c70f96 0x20f229cc5390a86) (w 0x14d429c883b0a7a 0x14e62d4801c8a6b 0x72584c1f110e1 0x23d2585c5ab0b2e)) (q (w 0x20403b801d0c8a 0x14e2586c01711b6 0xa9c41a45398b2a 0x16a449e4b0f8f8a) (w 0x14e413a493d83e6 0x12a41ee4b1183e6 0x2c560f185089627 0x2c5e139826d0aee)))) (q (q (q (w 0x5c4bc82b311ad 0x96012869891af 0x78234cc9510189 0x16dc42284f90436) (w 0x20fc42685410bc6 0x2c4413a85771616 0x7c446d8251161a 0x28ec50e4951853a)) (q (w 0x28ee0f8826c92f3 0x1fec1288b0d12a2 0x7c413a495184a2 0x212258cc251161a) (w 0x254458c8b0b15d2 0x1514413495191b6 0x7c40f04b198f86 0x2c6e12884f90436))) (q (q (w 0x9b40f0828b0575 0x78416782c68517 0x276412884fb03e2 0x20ca4ecc8db003a) (w 0x281419f81a712d6 0x25ac41c4b1d8c4a 0x2c7658e833f034e 0x25ac58fc1a7067d)) (q (w 0xf443488b1d106a 0x9b413a829d07b2 0x27644a8864b03e2 0xf6658682510ff6) (w 0x25ae4e085a304e5 0x28ee1288b0d1475 0x1f3c3e488850f95 0x2c760c78124910b)))))))) (q (q (q (q (q (q (q (w 0x1e7448e8335089a 0x11f43b44b21905e 0x16dc41487f90636 0x2a0402182871642) (w 0x8c432b86550bc6 0x147c2dd8a429643 0x188418d89af08fa 0x210c42584e90632)) (q (w 0x2214590883d1056 0x3742bb80a70412 0x9d414581e105c6 0xa740f882c7059a) (w 0x26f430a86231476 0x25ac29a83d90622 0xba43fd87ff11ae 0x2c244a889d90772))) (q (q (w 0x236c1288b0d1622 0x27343e5428b802e 0x16ee58d828a87b3 0x18865678ad50149) (w 0x1ffe25684990039 0xc2431585770cad 0x236e40f87d711af 0x22ba4a8c6190891)) (q (w 0x3ec38a49d98896 0x5f40c081491477 0x34c51d87a89487 0xb341678303061a) (w 0x14a430a8901058e 0xeb41d783a51326 0xfb44e7882307d6 0x270c4074ad587de)))) (q (q (q (w 0xfa41f6865508f6 0x273c4e1c8230c4a 0x1c52586c3ed07de 0x2c4616680f30202) (w 0x236c2bb85e91619 0x1ea2586c81f1036 0x208c52189af090e 0x203c34684d909a2)) (q (w 0x15dc1d683af074a 0x1674457880b103e 0x98c46d82511622 0x2c3412f898304ca) (w 0x273c411425f9036 0xeb4551825e91b7 0x18dc3448a8a84bf 0x290e188833a9307))) (q (q (w 0x1f02586c1fd12bd 0x236c4f64b1192c2 0xe941f7862b0c4a 0x236e1d683af07da) (w 0x2a9a590c59d1035 0x78c136887100fa 0xfbc118822d00a6 0x264c10483eb07d2)) (q (w 0x22bc22f878e954f 0x1c3c43184230256 0x21c440589d90906 0x15dc3f381e3044e) (w 0x2c4459088130a8a 0x206c1d68aa315d2 0x13ac1e1899893b3 0x118c4ec85090a1a))))) (q (q (q (q (w 0xccc19c86750ce6 0x17b43498aa7053e 0x1ea4336825f0fce 0x195c1d783a5061a) (w 0x204c2a2861d0caa 0x2c845518ae90c4a 0x15dc40d83ad1622 0x2acc56a425f902e)) (q (w 0x205c12f85fb04d2 0xc244f683e907de 0x189432b83af074a 0x206c1d68aa315d2) (w 0x1154457425f8aee 0x241c0f18871101e 0x195c18687a904be 0x15dc1d783a50c4a))) (q (q (w 0x2c845518ae91026 0x2a2a12fc81b075a 0xc244078ac30d1a 0x9a646d83a50cae) (w 0x2a8c574825f1046 0x97e2bb881b075a 0x17b610084130e29 0x256c30a82d50a61)) (q (w 0x208c40b86851516 0xfb41f7861d0c3e 0x9a44e145fb87d6 0x15dc1d68aa315d2) (w 0x97e40d825f0bd2 0x9a60f882010e29 0x5e20fcc1f915f5 0xe1421b48af84c2)))) (q (q (q (w 0xa7452143858876 0xfbc34685f90d0a 0x97c40d83e907da 0xd040d384e092b7) (w 0xfa41f6829d0bde 0x69c22784dc9387 0x27661f483ed0682 0x290e3b083df13b9)) (q (w 0x21c458485ed0709 0x12ec338438581fe 0x1c0c44a85ed8aba 0x1aac39683850f52) (w 0x27641528a430636 0xf7c1d683af074a 0x11ec40787e70ec2 0x236c32b8659078e))) (q (q (w 0x3ec3b843859492 0x26410182cd04de 0x13724ecc7650142 0x4fc3c78457037a) (w 0x27b44ec88130afa 0xe944ee8ad3062e 0xeb41d783e907da 0x1f9c3b083eb07be)) (q (w 0x19641e3847b101e 0x208c12f8a4911b6 0x196423d89c312b6 0x4fe40d880f11b6) (w 0x1ea24e1c2e30da9 0x202c243847d027e 0x19644ad8823070a 0xeb41d783a50cae)))))) (q (q (q (q (q (w 0x208a09fc8db101e 0xe1630e85fb0d1a 0xe1409f85590f81 0x1c5209fc81b101e) (w 0x17ee07780fb1182 0x17e40bc84d502fd 0xb2212dc25b04c2 0xfbc12d45fb8bf6)) (q (w 0x96e12f881b07d2 0x185c4adc2d101b5 0x52412d830505fe 0x17ec10081f10e2a) (w 0x9d403e871484b7 0x276616782f903c2 0x138212dc25b0599 0x9d42f7817702ea))) (q (q (w 0x3bc07d877104de 0x1ea42fd825b0586 0x4fc184830d13da 0xebc1f483ed074a) (w 0x1d941d680a10132 0x4fe40d880f04be 0xfac1f6844f10f1 0x138425287a884b7)) (q (w 0xcfc19d81a7060e 0xfa41f683a5062e 0x19922f7c3ad075e 0x17bc4f68a438c7a) (w 0xebc1d289831046 0x1a3c2fc829d075a 0xfa412f83ef1036 0x4fc40f85ef901e)))) (q (q (q (w 0x260e3b88304827f 0xb2a545c2e30591 0xfb44be4aa785c6 0x2ace407845707d6) (w 0x264c29482d312a1 0x25461f583ed07de 0xb4c4de86170891 0x28c1f6821f059e)) (q (w 0x3ec4c1499387d6 0xb3430c861713b2 0x28404c844905be 0xfac56982690eca) (w 0x26f451d498387da 0x27661348617059a 0x28b251dc8bd0d75 0x264c4c182d113b2))) (q (q (w 0xfac1f68ad312a2 0x27b42fd85f7056a 0x206c18687a90612 0xebc1f783e904be) (w 0x17bc40f83a5075a 0x96c40545fb827e 0x11f42f686f484b7 0x1aac35d872d04b6)) (q (w 0x240454d83c714a2 0x17ec4bf83411492 0xa743f3876107be 0x18941c28ab30f1e) (w 0x207c2f9868d1046 0x17dc15a87c10bde 0x206c1f483ef027e 0x74a09fc80f04be))))) (q (q (q (q (w 0x104c1a8425b89da 0x1a1a12fc1f5040e 0xe161f683ef0c6e 0x13722f7c9ab09b9) (w 0x1ea425285fb88aa 0x1e3c4fb81a7035e 0xfa41f683a51566 0x203c09f83ad075e)) (q (w 0x3e4545481b903e 0x9a407d82cc92a3 0xfb456981550ee2 0x1d941f580a10132) (w 0x27b431e83030602 0xe941c28823062e 0x206c18883af075a 0x5bc1364385903e))) (q (q (w 0x1ea40a48269059a 0xebc1d2833f035e 0xaec09f82a7075a 0x28c04c831105f2) (w 0x1e3c09f82210bb6 0x9dc4ae85ac9037 0xe943b8807d01f6 0x1d940508099075e)) (q (w 0x5543b2c13f0bb6 0xe1432583ad0142 0x8842ed80a30576 0x1a40fc13f0132) (w 0x9a440f4983861a 0xe944c187a90572 0x4fc1c283ad075e 0x260c3d4481f8602)))) (q (q (q (w 0x4fc1d283ad075e 0xa741364993870a 0xfcc2d98a1a9357 0x26bc2f185e708fa) (w 0x151c53f87e707be 0x9d24ecc385027e 0x8c402b89d90aee 0x1c540f082091356)) (q (w 0xb3440580fb02de 0x264c0a4826910e2 0x188c56182fd1046 0xe9440d881f0c2a) (w 0xba43c7813f0a8e 0x205c2a58a0c8e2b 0x15dc2d685e30b6e 0x176c1f583af074a))) (q (q (w 0x151c41186150c96 0x246a3c7c385027e 0x1f5c315813f0612 0x25744098715070a) (w 0x28438a815701a6 0x1a1c4114715875a 0x1c564e187149017 0x1a7a40bc2a70675)) (q (w 0x201c49287ef0056 0x291c3f3876107be 0x4fc2a383850afe 0xe941d787a9061a) (w 0x2841d68155018e 0x204a015c3850e2a 0x554069802b12ba 0xae1d680a10e2a))))))) (q (q (q (q (q (q (w 0x2861f583ed15a5 0xf7e2c184890cb5 0xfae23d84e1101d 0x1d9238ac20304dd) (w 0x1ea44f6830504d2 0x202a3b0c30d0612 0xc4418187d7062e 0xac1f683ef0676)) (q (w 0xaec3b0813f054e 0x28c04c83af074a 0x88409f85db075a 0x28401583850c96) (w 0x1d943c7826e8057 0x1ea44f68ac304d2 0xebc1d2830d0612 0x2841c2864b075a))) (q (q (w 0x28c15d82a70056 0x264110813f0bb6 0x19640d383ea8133 0xe9456186910682) (w 0x192c2ed83e907da 0xa9c015838511b6 0x1a5a050c099027e 0x69c23d86850bde)) (q (w 0xcec1a086590622 0x236c1f483ed07de 0x88409f85db054e 0x28417486490132) (w 0xac1c2864b075e 0x1f40bf402b875a 0x160c32d409981f6 0x258401587c08143)))) (q (q (q (w 0x28e17082c48057 0x12ac24a84a70f51 0x9a63648108827f 0x2a6215dc5430a11) (w 0x19142e34385882a 0xec21b43a589ee 0x95409f43ad886a 0x3f41b6843c827f)) (q (w 0xd8c1fc8392875f 0x23f4221439380be 0x12642cb8ad687d3 0xfb6015885287d7) (w 0x23d2052c02b0149 0xac0cb43ef8056 0xfe60158874832f 0x27022a1c02b1161))) (q (q (w 0xac46645c78056 0x1d8601588e28bdf 0x723b2c02b1311 0xac4eb401d8056) (w 0x6e015801a8f1f 0x27c2009c02b0025 0xac15847c18056 0x8f6015823c8563)) (q (w 0x2b62372c02b0dc9 0xac29c47d78056 0x1f9e0158b0a8a73 0xa2a3f7c02b12d5) (w 0xac2dd428b8056 0x188601586208b77 0x1812015c02b0ffd 0xb3c2974605881e))))) (q (q (q (q (w 0x19ea3ffc90f0b9a 0x12943db480b8c7e 0x12943d5480f9072 0x17440524813904a) (w 0x1a0c34084c91037 0x144222481f8eca 0x190c30d4445809a 0x214e2a789729047)) (q (w 0xd0243ac1050251 0x153c2f948b1854e 0x1a3442448cd8b9a 0x98c3fd48db8d16) (w 0xebe25483ae91c7 0x1d1247ac4f50c35 0x243e00d801d0026 0x249600d801d0699))) (q (q (w 0xdbc1b5896b876e 0x4c00e875c92e7 0x103c30d49898036 0x45c29282de9327) (w 0xf441e680a5118e 0x6c00f43cd87fa 0x65405a81c687a3 0xb7a0cac17b02fe)) (q (w 0x129c4c443fd864e 0x231e278861a8a4b 0xdee21b837b0875 0x1d12432c63f10c9) (w 0x19fa4d5c015001e 0x1eda4e0c6370d16 0x199c582866507d6 0x275e2ae899887d7)))) (q (q (q (w 0x17ba032c0650149 0x26ea2f7cac90eca 0x14b24ecc0a50eca 0xfe44c3452d8436) (w 0x27c62cb8988930f 0x4c00d801d0e65 0x286e00d8746941b 0xdbe1b782050a29)) (q (w 0xae2516c3d3095d 0x131c3434ab38c86 0x165428a4ad58c82 0x2941c9801295b3) (w 0x87410d84c906a2 0x242c2e98415009e 0x1534122854b124e 0x721c9c11106ee))) (q (q (w 0x286a264c63f0c82 0xe4a50dc013003a 0x52406d439388b2 0xa644c3876495f7) (w 0x14434589c111be 0x115c2218617088e 0xe324c3c4c10222 0x14b24e0c02f007a)) (q (w 0x18e4361452d89f2 0x13e40f68aee8d87 0x36a577c2e1042e 0xfa620b811507d2) (w 0x45406d88fd15a5 0x87416c48fd882e 0x2b241f780a505f6 0x1c3c338421d828a)))))) (w 0xad395f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033769),(3,508939745993400345),(6,15839584485),(8,16980598910),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(17,468400752277372933),(18,25390246427773483714945030),(19,67703757013528611200942096),(20,990879889489035409),(21,1139539363417579677),(24,1026937276964839561),(26,66498742336049359281422377),(27,108312365498509),(44,1188963496839159812),(45,1188972292932182020),(46,62870636635070970534658181),(50,783713206849839238),(53,756688309946753156),(72,14942214005766452543494),(76,120956816408709),(80,563012082002927676),(81,11342741652),(82,95668115996806),(91,140754468700286),(103,16175128805),(112,3246811622151735681029),(116,89070979162196),(118,990910679572750483),(131,1040433776088129594),(132,152834129715218),(142,572025877857533981),(150,128655344099495),(152,1013391289078743064),(158,66498742336053757865033852),(159,9335047913925221113884),(194,1035916984737120284),(202,67707963172961480080547988),(203,9224214298506116071558),(214,3246811620502199762961),(218,193132549993065123368197554182),(226,123156108116120),(228,837727260957450298),(229,11007139987),(230,89070979162191),(236,137453047685283),(247,8523427179288354660498),(252,1062946280425365637),(255,8560118005452542083217),(261,10323070841751853614848975874992248702853730844676),(264,1324114368627269666),(270,8523238036349738246288),(271,1035923583082487970),(285,7969822190145161576581),(286,596756922371390669638341820550),(287,8560118009301034107025),(289,468400752277348360),(290,15503917203),(291,132506722279587),(292,132506722279620),(301,3726467505962992566307),(303,1031441426817523846),(308,218255071567890),(319,102266930438205),(320,396332711805108244),(324,382823562593116179),(325,126456387887261),(326,633902075796053851399440351440),(336,4169450608248966471721),(337,20771479569277307081933195874920546310),(344,1085464828318040198),(348,1126004372997906579),(349,4169450604950028886052),(351,102265924067386),(352,477433793344012359),(363,12752191623),(375,1022435876964696212),(377,1148541614534860998),(378,8560320693277451124884),(398,572022031445876783),(399,572022027821768727),(417,89070240825411),(420,3136320309993406652420),(422,887298196832829572),(423,109412279795844),(424,950348591616016516),(425,1022406185653944452),(429,1459212463857246212),(430,1459221259950268420),(439,1062975421309165701),(440,1026937276964839556),(442,19608344260406572436205103977051848710),(445,990909030104359060),(450,999920078253678749),(457,140203236565145),(459,125909315944527),(464,1153054011731583121),(465,14942340130748496445506),(466,132506923622587),(467,923326993851793540),(470,990910679573217413),(471,972894631258988677),(472,986377388634980484),(473,1058434982672908420),(475,128657491853447),(486,4848067892790204226146120817295494),(488,72544183235001126378045552),(492,1080989266169692265),(493,1031448573240443021),(495,563012080996155421),(500,1144037465151144083),(501,9445877019149641695260),(502,1013405584475791494),(503,1126002721717092486),(505,184723389906960),(506,140754468700365),(508,1013405584475758726),(510,140200283259030),(511,11141324950),(546,14497235079),(562,1025940459859831897639683003135656416650510340),(563,1507497),(564,10404391516031340994578),(569,1153061707172241598),(581,76171550863545236857061500),(582,7971266780119782930207345771823140),(600,1135030266232471708),(602,132506520928461),(605,192420910940190),(612,140204578537635),(613,1144037465621479582),(617,72846562344937564032180400),(631,7010591467518891991076),(638,1053968771944571042),(641,564532698138107373520033136656),(647,1085480221480878237),(649,12482723880),(653,7010231148761906864136),(657,6161744005855139651654),(658,9335106466769972969685),(661,77682044239945896927101097),(662,127558852591779),(666,1080990369708310633),(668,130307497607331),(673,101165875511440),(676,1139543212379906244),(678,15503868057),(689,499958389490360388),(690,48380659310599),(691,8892362070107790417978),(700,30225580627235338146856964),(710,1085496718383685828),(728,4645132360385797285379549113589818),(730,16175161575),(733,12550693021),(734,9445872502354197561402),(735,69827176489007),(736,1153060607593234490),(737,13503584177088541573166),(738,13503584176538450182190),(739,132503030710406),(741,837762450497617978),(745,1148547113166889158),(746,1080995317913796782),(747,1144046262788374702),(748,1144045712696983726),(758,866596415396075995577409290270),(759,1148519071391883408),(762,837765198806908986),(765,1013431976714698912),(768,1157565308879208560),(770,15369732309),(784,6899911038818682273926),(793,12027808617996175032358),(794,140204645802108),(806,140754468831467),(807,140754468692181),(808,26598175997108993214586900),(814,4353927054535982620742),(815,123709353918621),(827,69826371108926),(828,396363501016604692),(829,1135035763589218428),(830,127005942423702),(844,4219177000815758872965461175509028),(845,24483625881570601938845702),(846,14499438098204019703812),(847,14647012050793696116740),(848,415961757322706005379592093700),(849,1153061707440685216),(850,14610172612439680614406),(851,3318039),(852,15089733908562725355524),(853,15089787958356128956422),(855,3252489),(856,3350793),(858,3219725),(859,3350797),(860,14351918195407746891782),(861,14462598659850004201478),(862,1769946542816641042),(863,14794640053176776130566),(864,1787960941326123026),(865,139103993389266),(866,6789163018732611969033),(867,307041169782271833354883268628),(868,3252503),(869,23575750718060684598444038),(870,139105000104161),(871,3219739),(873,2576170576490284032236265043787782),(874,12349317273),(875,120960776315076),(876,3219749),(877,129757876101284),(879,3252519),(880,3350823),(881,69826572050464),(882,9371954914521528074390),(883,9335115478367811109028),(884,11252865191024542220294),(886,11252991316006586122306),(887,3219773),(888,3219781),(889,3219821),(890,14499618272979467206722),(892,3350845),(896,89070240825351),(897,68725584134173),(898,3252551),(899,3252549),(900,89070240825423),(901,1062946280089821329),(902,14352044320389790793794),(903,277332120402588647808542720046),(904,14610298737421724516418),(905,8707854109071898083485),(906,129757741449386),(907,15053020595190753755202),(911,32039854998555396720312336),(912,727940178934465571109608898568),(913,127006345027734),(914,470448650246597637117340491784),(915,3837377657284981891077),(917,756693807639068712),(919,1144003375592931454),(921,1026909785281298532),(922,2990405),(923,837760251273035834),(925,130307900031163),(926,2416933),(929,729668911339962396),(930,1035916984536039526),(931,729666712316706840),(933,121504424476732),(935,954852191243370580),(939,4686004481607575838758),(941,1134996176338190460),(942,123156175143044),(943,959352490993614876),(944,1148522920890466438),(946,140200551514246),(948,2576145827663652890332513010057222),(952,56523591565106137722306692),(965,544758000333823975430472908932),(967,981896881705017491),(978,1053962173800874068),(980,1053962173263609884),(990,8043735291421103841364),(992,8707917164962292981917),(1001,8634089657920746111004),(1003,1053966022695624867),(1011,139104127500451),(1012,8080516166485946712196),(1013,121510733242538),(1015,8892253974920707539078),(1017,8855464068462991482920),(1018,68727060914236),(1019,2576128490155799620174094440464390),(1021,17114292394),(1023,77380661380308928101400761),(1025,8744639490483469484165),(1027,4612172464368527114300),(1029,9408974522701309378684),(1031,1144053408405110812),(1033,1139532215987372060),(1035,62126568210473),(1037,9408924976504311513222),(1039,9445881521099397791878),(1041,140202900865211),(1063,1031445275444158674),(1064,553993337607725076),(1065,1148550411634622662),(1066,2048768509300306193827614299308036),(1067,8707723493135885754508),(1068,8389492795),(1069,1393944954803470532306562123364968728857985028),(1070,144296506903552030783294527340900364894212),(1071,1343509),(1072,738640922329915474),(1073,486447590608248900),(1074,140203505000658),(1075,77380144799411771899379857),(1076,8707917147370107027596),(1077,4219177000815758872956664008613908),(1078,132506722279650),(1079,887257510808535060),(1080,14295531677),(1081,23575750763100529028571140),(1082,680091924392255496),(1083,563017029335351325),(1084,122060287942854),(1085,572025880072405054),(1086,9445818460808204812433),(1087,122060287942806),(1088,574474002033400406681507020918),(1089,32988570296345),(1090,628946083992408995423637078056),(1091,1071983720276500646),(1092,139103389237435),(1093,14295695507),(1094,118761551610006),(1095,139103322153108),(1096,8302007727800892760212),(1097,414381199403425860),(1098,2150158270771006118235229424582662),(1099,1004422574141300882),(1100,137454725775523),(1101,837758600931737658),(1102,959351393092796563),(1103,9445818456959310536864),(1104,954858789118541908),(1105,1062975421309100196),(1106,140754468946149),(1107,12349284499),(1108,117108324352147),(1109,1062975421309165732),(1110,12349415587),(1111,6309529655118650359956),(1112,62126433837088),(1113,56631627382820),(1114,101166412488854),(1115,68725651243067),(1116,170158797617887948390144828080598986915846),(1117,1153061709319864540),(1118,118780098020886115820675078),(1119,4612194985665400447024),(1120,1507491),(1121,139103792046306),(1122,1335444),(1123,137454457495762),(1124,138001259675772),(1125,1062952328209137827),(1126,9445881516151260635344),(1127,9445818456959310102681),(1128,9372072021308731138235),(1129,14765695124),(1130,140200283406486),(1131,15905824827),(1132,120960776315028),(1133,1157565307067269232),(1134,1153061707440439446),(1135,1153061709118447806),(1136,1148557009979449534),(1137,140203638874277),(1138,16778748079),(1139,15369314452),(1140,8191345281055680061594),(1141,1062977070777532579),(1142,127008492896406),(1143,1148541614534836422),(1144,137451504132250),(1145,137451504132253),(1146,137454323122339),(1147,68725651243059),(1148,122060287426643),(1149,1157564206683127892),(1150,1144037463943184531),(1151,4160888841),(1152,69827377856572),(1153,1148548761561579707),(1154,130857454854370),(1155,59380540940324),(1156,386269332112014665571836854288),(1157,127008492945558),(1158,990910679573217485),(1159,1053968771273293926),(1160,990912329042010308),(1161,10805035068),(1162,127008962683044),(1163,8449599696438547857613),(1164,1004400035360940166),(1165,563017031214735420),(1166,311984466277949301900057903110),(1167,121506639339669),(1168,981870491076845714),(1169,7010605014608906477714),(1170,8634058123378244501636),(1171,15504023718),(1172,12349391001),(1173,1875989),(1174,1139539910891700364),(1175,680091924392255508),(1176,1044961022799282309),(1177,139104999932013),(1178,119859250946199),(1179,138003474981069),(1180,1062962223813787805),(1181,1062962223411134621),(1182,1031448573777649827),(1183,104465954054307),(1184,8707854109071897698437),(1185,564556877576940471276024578096),(1186,12751912999),(1187,990904628702060692),(1188,12752068761),(1189,13466600604851732316226),(1190,12752191641),(1191,31435797948646748888268820),(1192,1745049),(1193,118761350283417),(1194,486445941273698372),(1195,486445941139071012),(1196,12349390995),(1197,7748492800202000990355),(1198,1876116),(1199,1384612),(1200,169),(1201,671084725137514504),(1202,15503704233),(1203,12433456811741953523718),(1204,1153061708514549982),(1205,1053962173263945860),(1206,32438814507037),(1207,12349284415),(1208,137454457340067),(1209,1053968221517553861),(1210,990878239953158289),(1211,70124745022643748983726216),(1212,2576118583008154340842962262556678),(1213,1144045712361414830),(1214,122060287819929),(1215,69827377725500),(1216,4612100397977322422332),(1217,563012078579982361),(1218,972878685320454280),(1219,140204712927385),(1220,128657894621388),(1221,8634089657919538003996),(1222,17114611931),(1223,130857454854279),(1224,1040424432856498200),(1225,16779067605),(1226,3837377677628765667349),(1227,9445881516151193338032),(1228,277332120402588647808542720049),(1229,1013428677710069917),(1230,720662262378037393),(1231,9298226489421435977940),(1232,123155503587413),(1233,130300517498972),(1234,1212453),(1235,486445941139333188),(1236,1071983720276738214),(1237,126454709936230),(1238,9445818464106203160752),(1239,69827377856604),(1240,137454725611707),(1241,15772139707),(1242,1071986469458567338),(1243,1148555360108134625),(1244,1556615),(1245,12752191647),(1246,137451705688227),(1247,725127920196173844),(1248,1044949476048150661),(1249,1286297),(1250,1153061708514468060),(1251,8301863583471933505684),(1252,1031417784297619619),(1253,1085496714625056931),(1254,131956697014313),(1255,140203706269883),(1256,9445881507354093748384),(1257,4612100397977322356756),(1258,32644834507274265884655636),(1259,277332120513269112250800029745),(1260,1148519071727353990),(1261,3286111874179291240596150509764612),(1262,314474553264132463241363570694),(1263,68726658211900),(1264,67701543152012896275398660),(1265,125359359328361),(1266,1067410293070250020),(1267,28715308981086772334297094),(1268,119686534041107513800335366),(1269,127005942374550),(1270,1053962173263855674),(1271,414379549934166035),(1272,1139541012886798540),(1273,1139548708125474840),(1274,127558852821103),(1275,62126568054816),(1276,66498963696978244198965388),(1277,140754468700272),(1278,12349317267),(1279,990879889488969861),(1280,91300921726224549449579196280135836598322096230236166),(1281,140754468872412),(1282,572024230469492798),(1283,9445746397716004733009),(1284,4612172457770585071636),(1285,887266307975430180),(1286,1053967671761666148),(1287,69826572509243),(1288,1035932928931324066),(1289,123155771564057),(1290,1080995318115123374),(1291,837758601670074426),(1292,12433402761948549922820),(1293,1053962173263577112),(1294,14610393306415822405638),(1295,48380189507591),(1296,138002401026172),(1297,69822948024345),(1298,139103993372892),(1299,6198813157480253694084),(1300,1062975419295498403),(1301,131953274978463),(1302,9298167940976811344069),(1303,68725181472797),(1304,129757876101325),(1305,16779067611),(1306,4685981960310971211824),(1307,144294679174493007316924108101138809782288),(1308,572024230469492830),(1309,14124629646585805067005501169647878150),(1310,1053962173263708200),(1311,1153061707440677054),(1312,12349243525),(1313,140754468831419),(1314,6051198665896525602885),(1315,486445941138989091),(1316,69823015280681),(1317,499956736397221924),(1318,67078128689202),(1319,69827176611919),(1320,572024230804463647),(1321,136127570000526968320373729493003760877572),(1322,427891998285537300),(1323,427890345192398868),(1324,34087612129297),(1325,802216581217927524743138058265),(1326,215510655123486),(1327,139105000005852),(1328,32989308641321),(1329,141304223629391),(1330,32989308510233),(1331,48384216424468),(1332,12913148741945502449684),(1333,50583441154115),(1334,1927046815486374483271816646361094),(1335,168797668150216576959330845958709253996564),(1336,396363501956341780),(1337,1360506088001651258648640794260587015095500804),(1338,4169419068205819093033),(1339,4169419062158102487081),(1340,1125988977083465860),(1341,139104126632036),(1342,396363501889232916),(1343,563017031214604365),(1344,62129386938416),(1345,141304359002224),(1346,141304223744112),(1347,123156175167516),(1348,396339308874858513),(1349,1253524),(1350,89070979162136),(1351,66498890031626627358703748),(1352,1157550457016418404),(1353,31434358922440823045038101),(1354,15033737316),(1355,32988570263569),(1356,8191345281055680061597),(1357,32988100501521),(1358,119989724978912830534524936),(1359,1080992568060772464),(1360,1139541013222342768),(1361,139104127500400),(1362,77380144799411771899748512),(1363,11007107220),(1364,139100973129882),(1365,1026909785482362908),(1366,628911625031406149845175746576),(1367,235235206968407448680176680966),(1368,277331515939669833294834925634),(1369,1148522371134759059),(1370,4612082381929343852569),(1371,31435797948646747076239365),(1372,572025879736918076),(1373,132507124949155),(1374,1013424278656811144),(1375,172881056492390895521514946633975912857606),(1376,1144007225158811774),(1377,140204578537530),(1378,572025879736934462),(1379,140200082006185),(1380,1507463),(1381,950352441181880454),(1382,140754603065531),(1383,12349391007),(1384,8117409651884117090444),(1385,21103969179244888091607775611196112962),(1386,140203706245310),(1387,1144042962843959422),(1388,1058471821681655972),(1389,941344691298836612),(1390,137454725587098),(1391,101166412406917),(1392,508963385493471268),(1393,1035923583283822759),(1394,628940037776863938931837796478),(1395,4787195889157687396940901815640114),(1396,1135039613155098748),(1397,138549539258492),(1398,76776087542300703139610756),(1399,1144041311428747427),(1400,1126020316118081693),(1401,120409275457693),(1402,1062978716488294540),(1403,13540261456164526620678),(1405,7748474770410060284051),(1406,15369674909),(1407,792729752691826828),(1408,1153060607928541310),(1409,139103590645979),(1410,140754468946125),(1411,4612194982366663966756),(1412,14295523485),(1414,1876137),(1415,131956429094961),(1417,71334482607099957166186636),(1418,743153319124181090),(1419,6494019602855209246818),(1420,1026937274548166740),(1421,15503679651),(1422,3246910701343672049684),(1423,10805035056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478410,get4 s2478410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c454580eb0e9d 0x8b257cc2c70402 0xcfa585c209053a 0x168434a4b119332) (w 0xd4a590c6670cd2 0xedc009801d0036 0x129c21786c30c36 0xa7c19f442f892a)) (q (w 0x1a7a591c6a5143a 0xc344bf4b2583ca 0x13ac2ae8508964f 0x6a40d886a49653) (w 0x2cae1528a1c8d4b 0x2a2c07580f714f1 0x2cb61718ac90c7a 0x7c4597c2010eb9))) (q (q (w 0xc04147821e9663 0x12640bd4b3385be 0xb7c0ed8300966b 0x5244ce80a483b7) (w 0x12c032499d802a 0x2cce0ed8b3280cb 0x6d2055c0ab0369 0x2cde19d833d054a)) (q (w 0xb64571c28f15c5 0x284416d4b398602 0x171c13b4a1185ba 0x1d3a59ec59d1677) (w 0x3ac07b80f91182 0x42c5084b3f8592 0x181c337851e9683 0x18c0dd812e8a3f)))) (q (q (q (w 0x6ee1a8878a825f 0x8dc15682b30149 0x15fc32d41eb83d6 0x1e2e51081968cdf) (w 0x150a47cc8f9084d 0x44409a81330176 0x7560ea82c68177 0x28460888a1105ba)) (q (w 0x1a9419e8b2b0681 0xb8c05d46a59492 0xb8c28c8a109657 0x2d0e07b834e9423) (w 0x1b944f58b4581d6 0x2d1e17181110176 0x20ca08ec30d0239 0x284622c8a11168e))) (q (q (w 0x292372c1110dc9 0x42c09a4b478646 0x22d45a14b4981d6 0xb9408880bb0dca) (w 0x116450882e51692 0x2b2c1a684388dcb 0xb2c56f804d03da 0x1b9209ac0f9026a)) (q (w 0x4d2372ca1100d2 0x4d617280691692 0x1caa508c41715f5 0x36a57dc20703ea) (w 0x2d0e0a482b90c2e 0x5e401f84751459 0x142a516c07d0302 0x169c5214b4986b2))))) (q (q (q (q (w 0x139c0f1850a9697 0x6d25a6c889059a 0x53459a40b38166 0x189453f8768966b) (w 0x2d460a2817a969f 0x2d4e07b88c10e85 0x230e2a584f11185 0x2d5615281b1067d)) (q (w 0x1622292c4950a49 0x22cc1ab894b9296 0x81c3a24b57920e 0x8041664b5983ea) (w 0x79e0f38b4896b7 0x1caa465c1f11195 0x142a5a4c0eb01ee 0x6a5aec42310aa))) (q (q (w 0x29025afc14915ba 0x6740aa4a4181ee 0x19d4317876896c3 0x1b4c3394b638cee) (w 0x8041d94b658ed2 0xc045b0830496cf 0x20043128a4c96c3 0x2cbe59782cc949b)) (q (w 0x20413087eb095d 0x19da257c17902f6 0x19723f5c3e707ca 0xacc041465d8a6e) (w 0x165c12a892d04de 0x2dae453875c96d3 0xd9448a825f0871 0x2db607a82c484bf)))) (q (q (q (w 0x13be188833309dd 0xf0e1e183c70a19 0x26740c0807d0e8d 0x4ac362833e933b) (w 0x221e10b88868d8b 0x12b45b7c5ab0cd1 0x2dce279851096e3 0x18f45b8814d1435)) (q (w 0x1ba637482aa96eb 0x1c2a5bbc0550255 0x1eb25bcc3ef056e 0x11f40134b7b823a) (w 0x199a5bec3c70aba 0x16943344b7f8c7a 0x2e0e2ae870e9703 0x2e160f681fb0e8d))) (q (q (w 0x1e4a5c3c8ad1519 0x12641c24b898dca 0x176614985d8870b 0x18bc18786f90e2d) (w 0x184a37cc6310c5a 0x18f42e040cb8196 0xb8416445c18cce 0x3bc07d872a9717)) (q (w 0x7a5c6c79f0b76 0x3ec1a14b8f81f6 0x2e3a5c8c7a301de 0x7b400f4b8f81de) (w 0x2d7c5b34b9383f6 0x2a1c24c82cd1312 0x18f42dd8b2116e2 0x17da5b3c7ad0eda)))))) (q (q (q (q (q (w 0x23f41f4837f06fa 0x2314100875d06ff 0x2aba1f4c5a1059a 0xa7c1f480dd14ae) (w 0x1dac14e8b0f054a 0x16bc33a89610f8a 0xfa64d086310ce6 0x8cc525811f155d)) (q (w 0x278c279886c91fb 0x199434a88fd0a66 0x12b44c486390b2e 0x6cc0d580350932) (w 0x19d41f4833f034e 0x26843b5864b0ce6 0x1f143d68b890dca 0x2d9c3ed863112c2))) (q (q (w 0x1a565b387db062e 0xb22537ca6f10a1 0x2e5617088ad150e 0x19d414f8a5713cd) (w 0x9a450e49e7867e 0x4940d689e70636 0x25843e24269835e 0x109c428840b04d2)) (q (w 0x2034590847b13de 0x1f6c31e80e30ed6 0x9a637289a11446 0x2e0234acb890d2a) (w 0x16ec54649e7895a 0x2e2607d875a9703 0x2e5e20b81150885 0xb22102c2051679)))) (q (q (q (w 0x1e0c13f8b3d9702 0x3945bb4b99861a 0x9bc126897a96ef 0x21b62ce886d0bee) (w 0x21b24bdc17504ed 0x119c5c64b9b8406 0x2e7618682c904fe 0xb1a365c0450d95)) (q (w 0x7c45764b9f8406 0xb1c16489fd0072 0x2e860f8875a95db 0xb1c16489fd0072) (w 0xb341708b8c9747 0x1cac0078b78974b 0xae42dd85770fe6 0x2de6170879f135e))) (q (q (w 0x28f25d3c2e10f99 0x2e243da4ba9829a 0x1f9c12982749713 0xae0bb84990056) (w 0x16a5d5c70714b5 0x1b0450e4bad8d5a 0x8cc309805703a2 0x10941998501045a)) (q (w 0x1dac4068659135e 0x265406f8625062e 0x1e4c11089e31062 0x268420d8695106e) (w 0x2d72360c66d0dca 0x37c360848308fa 0x2adc3f8876b101a 0x1e4c418822113c6))))) (q (q (q (q (w 0x268420d8695106e 0x492360c66d0dca 0x19645aec6cb066a 0x15f42844baf93de) (w 0x2ebc23e889509d6 0x1b04544894f06ae 0x1dac40689e31062 0xc6c18c82210fe2)) (q (w 0x1a5441b87930c4a 0x19b437289a10836 0x16ec543895c8d83 0x1f6c08e87ad0d82) (w 0x106c34a8837062e 0x2a1c16646c18cda 0x26860f187ad0b76 0x268408e8269106d))) (q (q (w 0xc5c3ed87930d82 0x2d7a360c66d0dca 0x36c04086170832 0x6560a4819515a2) (w 0xdfa475c1f511d5 0x12bc0d3833f053a 0xb34100875d0292 0x19b42bb857f106a)) (q (w 0x20c42dd85af0c96 0x16444c4437f92ba 0x30458782770742 0x5340d381c7067e) (w 0x1f404c8181028a 0x16ec0ca875d0402 0x11ec1bf89ae895f 0x8842dd8a87095e)))) (q (q (q (w 0x16bc336864b0d26 0x2a6c5be865686ff 0xc244bf8a651492 0x474339837f0fb6) (w 0x1b0420d862516f6 0xdfe33686e50f26 0xac19f81a70001 0xb343ed8a8707d2)) (q (w 0x9a40f187ad16ce 0x106c1bf88370d2a 0x1b943c986c10442 0x6cc35d42698cda) (w 0xfa613e86e886ff 0xb1a257c11d1729 0x12bc41b869503c6 0x1f14336841b05c2))) (q (q (w 0x42c16d426984d2 0x8040f8872a895f 0x10340a0469583ee 0x7f457d446b88d6) (w 0x1e7c0fd87428d83 0x34c0eb87469343 0x18f455480390602 0x2bee3c3879b0592)) (q (w 0x8e2587c47d0cb1 0x2b3c4ac82b1170a 0xd1c1a5851c92b3 0x21de1868876868f) (w 0x2d9e3d781f716d9 0x22d407b80eb06a1 0x44405d89531592 0x22d45a2495388ae))))))) (q (q (q (q (q (q (w 0x115c08880bb12a6 0x2d160f6875a92a7 0x1b0616388a70d81 0x44405d89eb1691) (w 0x43403249eb88ae 0x117c1fc81330272 0x2d264a982688273 0x8764ba821d02f5)) (q (w 0x10aa4bac8a70d29 0x117c05d49a7934e 0x12dc22a8b9696f7 0xac411f80a496fb) (w 0x50c06d423f8ab2 0x85411c41138226 0x2e162ac82b1047e 0x2ebe00984a30301))) (q (q (w 0x292419e8189166d 0x27f434a82c6966f 0x2d7c322801a9763 0x2ece24984a316bf) (w 0x1dc0cb864716bd 0x2b440bd81978102 0x1d145dac1491766 0x26ac0c282cd0402)) (q (w 0x11c118428b8516 0x15c34d49ab8086 0x2b84119820f0d37 0x2ed2570c53d054e) (w 0x80400f8bb5802a 0x48a5dbcb8f059a 0x2bc433d4bb98a36 0x28d43fb4af19442)))) (q (q (q (w 0x2ecc0bd4bbb854e 0x29f434d4bbd8292 0x4860218121023e 0x2efe12683ed02f9) (w 0xd161a2834b0a0d 0xb341008bb50e65 0x2aae3d785bb1556 0x31c27683590d41)) (q (w 0x78c34a85090a1a 0x2ed65c682cc8d43 0x7a5e0c5dd0675 0x5ec0c0814900fa) (w 0x2ede2dd8bb69787 0x2e8616380f71741 0x2e263da80ef1711 0x27a2390c2430e41))) (q (q (w 0x6240da49e98356 0xa2e14587b0836b 0x2f16568808116bd 0x7441174bc79766) (w 0x292435d86bd039e 0x2f1c34a422f9536 0x1af63cf8bb5171a 0x1a5424984191531)) (q (w 0x2f1e3cf8bb50d7a 0x1ea25bfc4a516fd 0x2f2e2cb8bc98922 0x27ca5e6c4a50cd5) (w 0x1684366866b0942 0x2f3e2488a1a93e7 0x19943338b050b1e 0x13b450c4bd18c7a))))) (q (q (q (q (w 0xfd625083f49433 0x2f4e31c863b0f51 0x2f4c3338bcb0cc9 0x18f43664bcb87ea) (w 0x199c2488a3c97ab 0x18f452183f50b2e 0xdfe0d5837e97af 0x1da25ecc5a11485)) (q (w 0xcf433981ab0366 0x2f76171896e97b7 0x2ae43e38795102e 0x3d443b87b297bf) (w 0x1e6422b82e30176 0x2ee312826917be 0x270c5a9c8a716a5 0x2e661868b991516))) (q (q (w 0x1e1415388bf0f29 0x22fc1718b98917f 0x22fe28c85350b6e 0x4440de80f50265) (w 0x1e643d982e308ae 0x9a405d830d117e 0x1d5c10489288177 0x20fc424879b05c6)) (q (w 0x6cc28140bb8176 0x160c18c831b08fa 0x205c4bf88b10af6 0x189455c87c70cae) (w 0x16dc15385e2917f 0xccc5024ab98afe 0x19b42bf8ab9110a 0x1f72442c6250a32)))) (q (q (q (w 0xc344428ab99556 0x14d413488bf0612 0x11f455f48858a32 0x25fc54d89df0b0a) (w 0x195245fc6250cae 0x148255fc4830b0a 0x2edc3f042c18582 0x16fc45f8bdf8612)) (q (w 0x1ff441e811d0f66 0x22143e587771032 0x1092442c2690c4a 0x1414105840b08c6) (w 0x281451c831b15c2 0x2b8245fc3bf089a 0x82c34f837f0512 0x22fc31787110dea))) (q (q (w 0x178c107820d077e 0x2adc3ab8a350bca 0x2124153844d0b6e 0x1dec400881d107e) (w 0x221428c85350f9a 0x2e044ae40bb8176 0x2e6417187870f06 0xc6c05983410417)) (q (w 0x28142df88770bca 0xa9c4d58a4f141e 0xa262db86250a7a 0x1e1429ac2e3173d) (w 0x270c3d942898512 0x1894144879910ee 0x14d43cd42898176 0x25fa144c0bb0512)))))) (q (q (q (q (q (w 0x15e23abca9b1172 0xcd43298b7713de 0x2b842bd82430eae 0x29fc2f285e30d36) (w 0x281418c831b068e 0xa9c4d58a4f089a 0x16dc31284ff0a7a 0x1ee41018bb48af3)) (q (w 0x15e408e8a05062e 0x11f455845798c4a 0x189432b897f078e 0x2edc18b87e0910b) (w 0x22142ae86731173 0x4743d98bdf0cae 0x18942bc88190ffa 0x2aba2bcc4ff04d2))) (q (q (w 0x22162268a9b1476 0x221419a89630599 0x1a6c570824303c6 0x281451c85bf0636) (w 0x178c2f283bf089a 0x22162db853d054e 0x18bc38687310b15 0x178c1df88850c5a)) (q (w 0x14f415385b70bca 0x1dec400881d1092 0x13fc14485790f9a 0x3d410e40bb8176) (w 0x1e543d782e30fba 0x11ec18b81a71076 0x25fc19d83410afe 0x2eea10ec6250cae)))) (q (q (q (w 0x8441188043015e 0x179c23e87170dc2 0x15fc4d78345148e 0x13ba144c319054e) (w 0x1e5417182c703c6 0xa2651a8288868b 0x281a1a2c2a7068a 0x13be4d785e708f6)) (q (w 0x69c277857f1571 0xd1433a833f096e 0x293c336869104d2 0x29fc43b82a7139a) (w 0x21dc10e83090c4a 0x87615386250176 0x7a2055c0430155 0x1b7436c86f5000a))) (q (q (w 0x8c411982430422 0x25fc3fa847d0156 0x29fc43b82a70682 0x82c18d83190c4a) (w 0x189443b84ff062e 0x14f614587de868b 0xd1419d83090415 0x8742a38a4f10ee)) (q (w 0x82e31280bb054e 0x1e143e482e313d5 0x82e05d82690416 0x2ae42a382a70511) (w 0x189453f8983062e 0x1c1c52d8424843b 0x1dbc28189e90816 0x12dc277857f0ca6))))) (q (q (q (q (w 0x6ac0d985b30b72 0x19cc33a833b034e 0x293c226826913ee 0x189453f82a70a8e) (w 0x1a441348a4f043a 0x1b6a10ec6250cda 0x24ac51b42898aee 0x25fc3fa8a9b08fa)) (q (w 0xc643128a7f089a 0x102c5a743458636 0x194c52d8a6b084a 0x2c8c2f385e50e0e) (w 0x29fc15380570d36 0x1cf410845798c4a 0x8c4119824303d2 0xcd42b28b770af2))) (q (q (w 0xa9c18c831b068a 0x7a62a3844d09fe 0x295408f82431179 0x6ac153837f169e) (w 0x29ac4d585b90366 0x69c25b84ef0ca6 0x27dc33986750676 0x11342a38a4f03d2)) (q (w 0x1a4413482a7043a 0x82c31280bb0cda 0x87657986bc83d3 0x4a21a2c79f0622) (w 0x644072805b80b6 0xcfc15486ab14ae 0x1c5c37a86b106fe 0x19cc33a85b30b72)))) (q (q (q (w 0xc2423e87b9068a 0x1f1c3f9891b135e 0x1efc3dd875104d2 0x18942268a7f023a) (w 0x19d452a8bda8323 0x1ee406e83170612 0x6441018bb5059a 0x1eec226811d14fe)) (q (w 0x189410581e90ea2 0x7a6171894c8323 0x1eca105cb370ce9 0x2f0a1a2c30d17be) (w 0x108c32844ef8b76 0x266427588630a12 0x15e655f865508fa 0x11f445c8b830ce5))) (q (q (w 0x25fc52489010906 0x1ff408e87b317be 0x9a431281910f96 0xf3c25941918176) (w 0x12ec26f84e308c2 0x2d54355872d08ae 0x20743bd841b02b2 0x2a9a1e7c4b7034e)) (q (w 0x2ac07a823303c6 0x29442dc83cf0f6a 0x207413486730cea 0x151c153833f0f36) (w 0x1bd452e8b628157 0x2d540d4842b06ae 0xcfc19d815b02ba 0x5762a382a7146a)))))))) (q (q (q (q (q (q (q (w 0x179c28383bb0df1 0x160437c43cf8c0e 0x18bc0ae83cf879e 0x20043bd80ab0c12) (w 0x151c153833b103a 0x2ac29a883e8157 0x19b4348879b17ba 0x2ae0c887cd1092)) (q (w 0x179c10881210461 0x128c4a3415d948e 0x16ec4d98b8915e2 0xd040d3842b8f6a) (w 0xc441538269000e 0x1fda22bc3170fc6 0xd244f78a7108fe 0x82411681e50d3e))) (q (q (w 0x38c092810505be 0x287418d8311089a 0x2ddc18b8a35061e 0x1c9402b86bb0dde) (w 0x11342a38311066a 0x12ee18d8319054e 0x294c09280090d95 0x113440e877b01c6)) (q (w 0x151c4fa85e28013 0x288415c875a8a6b 0x1b6c51888eb040e 0x243da85350aee) (w 0x12ec41f84f10a96 0xcd45bb872500ae 0xc6418d87e308ae 0x20043bd8311062e)))) (q (q (q (w 0x151c1538845103a 0x79445e4009889a 0x16e455788fd06fe 0x11341e786730cea) (w 0x6cc0d581af0676 0x115e2a382a7067e 0xb3433a80dd155d 0x1bbc18782030c62)) (q (w 0x6bc19d844d06fe 0xa9c19f81b30356 0x20740048457107e 0x14d63e6877b1002) (w 0x19cc2f283bf0df1 0x6bc29a85b90bc6 0x2ac004833b067e 0x207442482a70a8e))) (q (q (w 0x2ec0c887cd1002 0x2ae3048a6e8013 0x19cc33a85b9155d 0x18b431780aa8177) (w 0x6464c887968157 0x1f72083c1070fbd 0xb9c5a44535961a 0x19465a8899c8b17)) (q (w 0x119a358cbc10cad 0x1ac433946d985ce 0xa8c54b46b18c4a 0x1b861708b9c8dbb) (w 0xcfa004c9610011 0x28da37cc1b30552 0x1e5239eca5714aa 0x254a443c797110e))))) (q (q (q (q (w 0x9f44ee48bf85ce 0x23f631286730676 0x93412a83b707d9 0x4924a3c26f1272) (w 0x1b4a4a9c1af01c6 0x295c05d496394e2 0x18244b149918cea 0xc108802292c7)) (q (w 0x6c41a0400380b2 0xfca108c2a90047 0x26662f185e5077e 0x1ae438c82a70b6e) (w 0x1e343a4831b0632 0x192c57d82c6933b 0x102c23f846c9357 0x2674001872088db))) (q (q (w 0xd0435786df0362 0x1e343a483190d4a 0xe3c28547054e 0x29f40b083cb0bcd) (w 0x19c42368769090a 0x1afc394896314d2 0x1abc07380588797 0x1e343c487490796)) (q (w 0x843a340e78a8e 0x39c2258059048a 0x1abc36f87970e42 0xc6c18c8a1d133a) (w 0x4ec153878d0e92 0x18f44de85471552 0x45c05240598622 0x12845e740e7809a)))) (q (q (q (w 0x40c00780a4848b 0x286c166815302a2 0x91433485ab04c6 0x26cc4728059014e) (w 0x2aa41808003066a 0xc44134841b0f0a 0xb6a001c63d02b2 0x75c1d88155021a)) (q (w 0x12bc16b82c701ee 0x2aa41718a8b0602 0x2400180598c7a 0x1e1a001c1590622) (w 0xc5c18883cb83d2 0xb1c453873688db 0xc23646af9182 0x252417089aa8007))) (q (q (w 0x2400183170622 0xa9c2a382308007 0x11b602180470ea2 0x162083c53b020d) (w 0x28945d440599386 0x1f1c252830313ce 0x18f42a385410f3e 0x19a439d8b748e6f)) (q (w 0x18f41818783094a 0x1afc37b830e8ed3 0x1bde18d8319062e 0x1da618880590ed1) (w 0x128424889b30f51 0x1da41344949894a 0x1e823b4c0030012 0xc5c3b487871386)))))) (q (q (q (q (q (w 0x7bc37340038006 0x129415c821711a2 0x1e0c3cb88870f2a 0x112c53e41ef8c7a) (w 0x118425e8b6509ba 0x179c50d85b907e2 0x15dc2d585970bc6 0x1e343c487490cd2)) (q (w 0x13442668b9687e3 0x165c12a8a4316c2 0x6a41f88491048a 0xcec19f81a702b6) (w 0x18f413482a716aa 0x25843c2415b82b2 0xb1a0adc15b048b 0xcec15382e312ea))) (q (q (w 0xb8c4608b2c87e3 0x24001815b0012 0x1da62a3878482b7 0x15043e382e30d81) (w 0x642360c7690a8e 0x1b0436c853b0a82 0x28cc50d415b82b6 0x1e544f38a2509e2)) (q (w 0x2cc3cb8a51079e 0x178c2f385b70b72 0x1d2432586690aee 0xcfc3c1878d0f12) (w 0x1e1425282a70676 0x2ce31e82690f06 0x6461718b531515 0x2e1c16443cf9386)))) (q (q (q (w 0x168457446c185c2 0x149624e852491a3 0x2c0a49ec4f51279 0xb9c56f49758932) (w 0x12be17184ae933b 0x7aa2f7c2e50bdd 0x17fc28f41eb802e 0x81600782048a3f)) (q (w 0xb1a2ffc2e716cd 0x88400049ab85c6 0x27762dd8ae48003 0x2152310cac90c41) (w 0xeac5b4434b8696 0x279e34789f290ab 0x1a6a4f5c68f17a1 0x189405540438086))) (q (q (w 0x2ee30e80ba8157 0x1942021c3e10085 0xf8457046518b76 0xc36080b28d37) (w 0x176c004815b0f06 0xc8c51285d68167 0x1da40f788870f2a 0x2cc299853b0a82)) (q (w 0x19b40ad8783094a 0x2ce2ed800904d2 0x176c00188170489 0x7be0598787060e) (w 0x175e09e82a7163d 0x2c40da46c18f0a 0x1b020dac33d0676 0x1e0c252864b12c2))))) (q (q (q (q (w 0x2420d80b303de 0x2ce13485db0006 0x7be18382e30d5d 0x56c0f7800307e1) (w 0x2ca001c5db0166 0x1d0a001c003079e 0x16044d340b38216 0xcc42a415b86ae)) (q (w 0x28ac48f43f1925a 0x187400146af84ee 0x1b0608a8a108007 0x1da62ed861d0011) (w 0x1b4c0f1885f1511 0x179444283bf0d36 0xc6c2db83470bc6 0xc2268a810632))) (q (q (w 0x28721a3c547054e 0x2a242148a711756 0x11b41a3853c8d37 0x9a4001844d12a6) (w 0xc445998105062e 0x1b4e3b4863d0442 0x2156009801d14f1 0x1b4c3aa83470fbd)) (q (w 0x3343654347862e 0x6b453384bb0d36 0x192c071800712a6 0x11b418c831b0ed2) (w 0xc2268a810442 0x27a2066c547054e 0x6b639287210dbe 0xd044a4893302b9)))) (q (q (q (w 0xc44001864b0dee 0x1da431e83190636 0xa9c5408a1d0dbe 0xd3c10489a882bb) (w 0x78c0eb8207045a 0x105c34d80dd059a 0x2aac27888890812 0x1c644cc85af02ba)) (q (w 0x3340d680570d72 0x11342a3846d1502 0x8843b4863d0602 0xc441348003054e) (w 0xd1c28c83190636 0x69c37b834082bb 0x3343d084a5006a 0x11342a381ad00ae))) (q (q (w 0x14640ae87550faa 0xc4418c8317068e 0x1da432581190836 0x3361348003054e) (w 0xe12014c3ed0051 0x16dc29e415d897a 0x18f433485770bc6 0x151c134876905d2)) (q (w 0xa9c00189f7035e 0x192c08c841b006a 0xc4fb81a70ed2 0xefc1078908835b) (w 0x179433b862f0a3e 0x16dc442855b0bc6 0x124453587b10f52 0x6b423d84a50942))))))) (q (q (q (q (q (q (w 0x151c13482a70ed2 0x27dc0d981ab035e 0x884226846d0fd6 0x48454e41ad8006) (w 0x179c2f185b913d2 0xd1e00181ab054e 0x1d0c204820710c1 0x115c12b86c30f5e)) (q (w 0x2e5c5358b610f52 0x11ec25284a10922 0x199433484d1099a 0x6bc3b4864b0c7a) (w 0x6b428c83470aee 0x27dc3f5822108da 0x151c0668003089a 0x24ac05d41ad84d2))) (q (q (w 0x1e8422b86310f5e 0x423d84a514d6 0x6cc3f5846d035a 0x27dc0d381af0356) (w 0x106c13480cd089a 0x8843b4864b0232 0x1f0205dc61d0006 0x169c4ba86e7046a)) (q (w 0x23e2066c1f7144a 0x6b623d84cd09a2 0x281433b8a5712c5 0x16dc59983110df2) (w 0x18f405d87bf0f92 0x6bc2b286e30ed2 0x254c08280e314ce 0xb6a11ac003089a)))) (q (q (q (w 0x258411a425785c2 0x87610e879e846b 0xd1e2b981df09f9 0xb5c08a803914f1) (w 0x95c16382c9115a 0xc4410e803985c2 0x12dc5e342d78c7a 0xe163e485b70cee)) (q (w 0x6145c880ab1409 0xb8416488ad01ba 0x8d416b87eb070a 0xc22682690176) (w 0x23b20c2c7690c3a 0x16ac51e84bd082a 0x115448542358cd2 0x19a42cb823485af))) (q (q (w 0x8d631e8bd7035a 0x8d41c2c2e10cf9 0x2ec0718953020a 0x1874001844d04d2) (w 0x87211ac1850ed2 0x9a405d831112ca 0x61611a81850c3a 0x1be43f580ab1321)) (q (w 0x115e001861d089a 0x2f1c35e84cf1669 0x115c06e879f16fe 0x9a405d87510f76) (w 0x18740c282350ed2 0x287c53384568977 0x2e2a22bc003089a 0x147e22b84cd81ba))))) (q (q (q (q (w 0x61611a81850976 0xc05d8a230a25 0x12e45394235830a 0x1434350899506ae) (w 0x177c0f182030f8e 0x16cc19f82cd0bba 0x69c06e80df01ca 0x1be422b86730cea)) (q (w 0xc5c318831d027a 0x1d443cf87b9094a 0x192c08c841b0f7e 0xc13480bb0ed2) (w 0xe11a81850c3a 0x147c18b82bf0f41 0xe0c282350006 0x2ee0c580c90d95))) (q (q (w 0x1e1a0c2c10b138d 0x1d241058317167a 0x189443b87830f1a 0x1e120c5c61d1732) (w 0x8d63cd818b08ce 0xafe4d584af15d5 0xc7654588a71741 0x88c319445790ee)) (q (w 0x2d5c15f83110676 0x207441f86a50e0a 0x18bc3128a4d0ef6 0x115c30586070c5a) (w 0x88e30e853f0006 0x12602480470a41 0x13a4024896f0415 0x12630e8a4f0a7e)))) (q (q (q (w 0x88c02486d50f5d 0x2ce419181388093 0x1df43da87e301ea 0x12431186310c4a) (w 0x88428c82690446 0x1ed2024cb9f0c3a 0xc3418e41398daa 0x88c5cc81388447)) (q (w 0x18742c540498092 0x88e0fd8b448273 0x1f3209cc1390f99 0x21dc09c42bf917e) (w 0x115e31282be8273 0x6f41628bbd0d29 0x22fc25cc79f01ea 0x115c09c861d04d2))) (q (q (w 0x8d4024861d04d2 0xc5c18488fc8273 0x18743df87510f72 0x12430e8269117e) (w 0x12415f82350272 0x12630e8269046a 0x4e618b83090415 0x1e142a8821712b1)) (q (w 0x1e5c3cd8ac90316 0x1d120c5c61d0012 0x3d40de8201177a 0x82e3d88b6d0b76) (w 0x3ac07b8b1b0e85 0x9a41058b7b01ea 0x1e82105c11d0c3a 0x1894527874d0272)))))) (q (q (q (q (q (w 0x18743368ac915da 0xc740c5811d0416 0x2d243e441398316 0x7fc310418b8c3a) (w 0x154410b8aef03da 0x3ac07b879f0e86 0x18c31041ff81ea 0x12e422f8217047a)) (q (w 0x82e33681ff1592 0x8f40308aef0165 0x1863cf845f070a 0x2ce33681ff0595) (w 0x8d608080f30e8d 0x654254849716bd 0x8f63f38668832b 0x3f607880fd0e8d))) (q (q (w 0xafe4d98af31435 0x4a18ec5a11799 0xc644bc44578946 0x12ee01e834c8973) (w 0x2940318977026d 0xc9419182b107f2 0xa94011406385ca 0x144e1928b4687f3)) (q (w 0x19a228fc63d14bd 0x16ec074453d8c7a 0xfec2d187128b17 0x177e2c287f68b67) (w 0x24e2305c3ad151d 0x18865798af111a2 0x18ce2dd80e912b9 0x19f608080f30eb9)))) (q (q (q (w 0x49a117c22f0c25 0x41412b451b8a36 0xf1c23189d68d37 0x145a350c90112fe) (w 0xc942e3459b8b36 0x9e2c280268d4b 0x1af630c84f90c15 0x1ac017802d05e9)) (q (w 0xd941c78389017e 0x2fe0f8801e805f 0xeb421a835f12d5 0x1f7c4b287b885eb) (w 0x1bd452e8ad2875b 0x4743cd46d3949e 0x2b441b187468dab 0x16ec04085b3151a))) (q (q (w 0xc4436a8783057e 0x187400483170f0e 0x4e2373cbdd0f22 0x1e4209cc2e30092) (w 0x187433686e504d2 0x1e0c25182be8def 0xc4418b87870daa 0x1b9e37b86e70f22)) (q (w 0x1b9a105c20b0315 0x27ac3cc46e797ba 0x1b9c18b86f70f0e 0x1641e546f98006) (w 0x1b9c18b83110df2 0x1e4402c87d88797 0xc4418b86e70796 0xd8c09883a680b3))))) (q (q (q (q (w 0x20425185b315a2 0x1e0c2dd8a8d057e 0x5400787468263 0x5e44d188568797) (w 0x294328807708f6 0xc941e585c707da 0x16ec54681310646 0x189430e80090dee)) (q (w 0x4c636a87830f36 0x1e1c184861d11f9 0x1e343a480590262 0x18c4b241318f36) (w 0x1f34422855108be 0x4e4024811d0efa 0x18e30e800905c6 0x2bbc085899d0eb5))) (q (q (w 0x47442287cd070a 0x19b417181390092 0x18e09886f700c6 0x187400482e30415) (w 0x1bdc17180490272 0x612105c0630262 0x2b240308695037a 0x19b40c581ff0166)) (q (w 0xb8c09c804905c6 0x82c30e80090dee 0x1e62024c0630262 0x12437b800313ce) (w 0x80445380be80c3 0x18400182e3058e 0x16bc55185f880c7 0x138c24884b70cee)))) (q (q (q (w 0xcf414e81a7119e 0x100422f868f0676 0x2cc5ea81ee8167 0x163c5e440b38006) (w 0x2fe3328b050cce 0x1bdc03180b3079d 0x126030804900b2 0x1e7a02cc47d1125)) (q (w 0x1863e5868f063a 0x2cfa031c4a31419 0x2ce024879105c6 0x4c620085590bed) (w 0x2db209cc61d0d61 0xd842cd418585c6 0x1e0c5c087868317 0x1e6c4ae830d0612))) (q (q (w 0x19a40ae8aa0837b 0x1ee20aec4a50c7a 0x2f2a0f7c7cd0612 0x19ac2de84a51446) (w 0x7fe2cc868f1696 0xa7416687c1171d 0x29ec19f820312ea 0x1f8401a8317034e)) (q (w 0x574512864b09fe 0x106c08c87b3094a 0x187413481ff0006 0x2d2c0d6853c82bb) (w 0x254c3f08a7b020a 0xc0ae830701c6 0x9a422681ff09fe 0x334233415d8c3a))))))))) (q (q (q (q (q (q (q (q (w 0x12940fe82cd171e 0x7fc0ae87cb0f66 0x336001861d04d2 0x1244009801b0205) (w 0xb3429e83f10942 0x56418387e114f6 0x5743e581fd019a 0xc20d811903fe)) (q (w 0x33627f861d04d2 0x211452b85bf155d 0xc5c31883090cea 0x57630e844d143e) (w 0x2a240ae85670f41 0x33c10182cd01ba 0x18740668009089a 0x7fe3528b32835b))) (q (q (w 0x186422a80e7088a 0x144415b82af0c2a 0x80c20085551736 0x9a4336859d019e) (w 0x88430e80cd0012 0x12d451041ad835a 0x7fc436420b8c2a 0x80c20085550416)) (q (w 0x1df43f18105019e 0x6b4183830d12a6 0x1134134866d0442 0x6b630e80cd0012) (w 0x155c15a84011735 0x9a43368203176a 0x1e820ffc61d0012 0x25745c48309142e)))) (q (q (q (w 0x155c0f7420b848e 0x187400481ff0416 0xc344b087cc83df 0x33606681ad03de) (w 0x293c5448a5714d9 0x6b630e844d0c4a 0x6b20f7c1b702f1 0x1874312887b0b7e)) (q (w 0x82e3478a0283ff 0x3c03e82011675 0xa6c1698448863b 0xb241398077014a) (w 0x21ec25b82fd05f6 0x187431286730b5e 0xa43b8429b828a 0x1dc1f74029849a))) (q (q (w 0xd4414d802904e6 0x51418e834f0b8e 0x142a14dc5bb0292 0x158c1a58711164a) (w 0x100455e42fb80b2 0x12c17d835506c3 0x19cc52782690536 0xd3c07280df01ba)) (q (w 0x1ccc55f85450686 0x5242dd8145063a 0x18742268625019a 0x5140a4831d0e02) (w 0x13642fc404b8b76 0xd3c14e84010716 0x2d7c1b8806b067e 0x5ec0408077034e))))) (q (q (q (q (w 0x464025817f0132 0x16ec06682690836 0x189433985af0442 0xb32025c0dd0c3a) (w 0x5fc182838584c2 0x12c1e7c14d0c8e 0xe1c26e404b81ba 0x1dc420380c50bee)) (q (w 0xa6c0b4816f04e6 0x16bc43d84b70b8e 0x52430e86250ce6 0x263a14dc145063a) (w 0x1d1414d83878a9e 0x9a40a28149063a 0x189433985af0b76 0x153c294429b8c3a))) (q (q (w 0x16ec1a9834f07e3 0x16ec3a283870132 0x3bc5e243878132 0x13c2984387870e) (w 0x10641a8828b069e 0x2641c38a990c32 0x12c50f81ff0536 0x21ec33984b70b5e)) (q (w 0x16ec30e844d04d2 0x153c1c6404b8c4a 0x10040278ae3069a 0x2d0a145c34f05be) (w 0xa2c17f429b81de 0xa2e14d85bb0132 0x1154206886f0715 0xc741a784010d96)))) (q (q (q (w 0x14c14d828b028a 0x2a24092812b020a 0x293c11085bb04d2 0xa2e30e844d0c4a) (w 0x5ec130825d128d 0xd8212ec2ff02fe 0xa4139807700d6 0x88408c834d0b8e)) (q (w 0x9740a4834f028a 0xc744dc85bb15e6 0xa2c06e825d028a 0xc6c18c833515e6) (w 0x1874134804b0622 0x20403b878a8097 0x1d6a035c17f02f6 0x1ac0a28149063a))) (q (q (w 0xa2e2dd877d1712 0x2bcc12e86e11719 0xad4098425d8622 0x65c5de41318e56) (w 0x65e00a80ef15a2 0x97433985af0262 0x16ec30e82690132 0xedc3b841318c4a)) (q (w 0xad4137870b04aa 0xc7434a872b0a1e 0x4c40a681450292 0x1874004828b0096) (w 0x8343a2404b8b76 0xe340f2854f045a 0x14c02b89db0802 0xc6419983350e4a)))))) (q (q (q (q (q (w 0x27bc13483110636 0x151455b834f08f6 0x187422680cd0e66 0xb341f688ae8263) (w 0xe2a12ec2ff049a 0x13542688179144e 0x374549829d0bf2 0x141452581ad0802)) (q (w 0x21ec33985af05f6 0x151455b8abf0262 0xdc4380834f0e66 0x16ec066841b0232) (w 0x29ac1348bb30946 0x11ec4d7822113de 0x18742268625149e 0x1f40f7831c8263))) (q (q (w 0x9a409881ef81f6 0x101c34c41318c3a 0x9cc13b877103c6 0xccc4d983b70b8e) (w 0x2ecc25184930622 0x21d2145c61d04d2 0x13441c5844700a6 0x2a4c14e83390bf2)) (q (w 0x141452581ad0802 0x19cc25b85af05f6 0x2adc55f828b10f6 0x1c041a787330a8a) (w 0x5cc0a2831d06e2 0x26bc527813102da 0x16ec066841b0c4a 0x29ac1348bb30946)))) (q (q (q (w 0x113430e847b13de 0x95403e82748263 0x16ec33d8aeb0eb6 0x9dc0bb80a28517) (w 0x1a542dd872b056a 0x7bc30e82691766 0x2de20f7c61d04d2 0x9d416282f905fa)) (q (w 0x1a540f7817302e2 0x128c5d9828b0262 0x9a4025847b0926 0x12e30e8009019a) (w 0xbfc1db8265177d 0xedc289413195e6 0x99403b83050c8e 0xcfc0ff857883df))) (q (q (w 0x5fc0d380dd04cb 0xc4433981ef02fa 0x1ccc1a185450262 0xc04c81970e02) (w 0x16ec066861d04d2 0x11344d7847b0c4a 0x5bc16641318aee 0x13a436941ef84d6)) (q (w 0x101c43542fd89d6 0x9343b8842307da 0x7bc17e8b170a0e 0x9a4001831b066a) (w 0x28342bb861d089a 0x16ec0098343019a 0x5341db85c70292 0xd860a285910b46))))) (q (q (q (q (w 0x69c27584e91621 0xd0c0148181162e 0xfc43a243718b76 0x7bc1b880dd03fe) (w 0x171c1b086730b5e 0x1c041a7854506a6 0x5240098a0d076e 0x120c098814d028a)) (q (w 0x18944d7847b08fa 0x33430e82690006 0x168c2c885770b76 0x124c0a6806a8263) (w 0x16ec3be8b890cf6 0xd865d28b9c80d7 0x26bc23d81970d2a 0xdc630e82690aee))) (q (q (w 0x19e20380670189 0x9b4126877107da 0x28f42e3869503de 0x5140a48013076e) (w 0x1ac0988371029a 0x9a402585910b46 0x1d0a025c61d0012 0xb32098c103118a)) (q (w 0x23c20f7c2010066 0x171c12a87a90c8e 0x8040f7827704ea 0x191456e4371801e) (w 0x1c3c10682c0870f 0x14143888a4b0d3e 0x23a423d86550afa 0x31c20c834b05f6)))) (q (q (q (w 0x19cc25b83710262 0x191c181831110f6 0x106c08c87a908c2 0x1d343d187a70006) (w 0x151455b8625157e 0x187422680cd0f5e 0x7fc36942c1870e 0x15f420587f706e3)) (q (w 0xf7423d8655084e 0xb3406e803b1512 0x1fc13b85c70306 0x2afc001800f0402) (w 0x9a41fd844d0c4a 0xe1417f407f8c3a 0x185c4ad82c8870b 0xe141668261060a))) (q (q (w 0xc6c18c8b5c870b 0x1ec21c5c44d1512 0x21ec0ff84b711da 0x37406a80d10716) (w 0x4c4063861d070a 0x1e8c3a682c100fe 0x106c3d380cd0f5e 0x216c28340d18232)) (q (w 0x16602c834b0a16 0x184c50e81d10d3d 0x8cc116842100ae 0x2adc02c83330716) (w 0x18743128abf0a8a 0x13445cb40d5889a 0x2a4c14e81ff8bf2 0x12dc2d78a4b035a))))))) (q (q (q (q (q (q (w 0x140406a887b0ce6 0xf7423d86550a0a 0x31c068805906aa 0xb041fd807f0262) (w 0x1e9c134841b0232 0x189455f874d0f46 0x3343d78545156e 0xfa03fc61d089a)) (q (w 0x8c4068c05306c6 0xb0610082df0412 0xe2c2be840b06e1 0x11ec4f78655084e) (w 0xb0406e803b07ba 0x66c0a887a907f6 0xbe414e85c70306 0x7bc13a827704aa))) (q (q (w 0x9a4001800f0402 0x2afc3a687a30f4e 0x151430e844d0c4a 0xee03f80cd0f5e) (w 0xc4443d84b70bf5 0x20c259878f016a 0x60e20087b50c3a 0x8b41998b7d10f5)) (q (w 0x151430e82df0412 0x93413781e30646 0x1ed40c1807b014a 0x111a03dc0150b8e) (w 0x60e26880c50702 0x16bc4d685f709aa 0x35443d8673096e 0xf7423d86550a02)))) (q (q (q (w 0x93412a80a50f52 0x1ec13b827303c6 0x1642e383550802 0x31c06b814f02a6) (w 0x1fc01d8131002a 0x106c08c8545156e 0x1e8c3d3800904d2 0x3343d78abf0e9a)) (q (w 0x113402587b50c4a 0x7dc1b0403b8c3a 0x12c3da803b0f3e 0x12dc20a88e88077) (w 0x1874181831110f6 0x191c2bb89af08f6 0x1ee2c885a30f52 0x218c02983551005))) (q (q (w 0xccc19a87f70e4a 0x275203fc5450aee 0xfa0a7c2fb01be 0x19cc0a7835500be) (w 0x1d343d187a700fe 0x26bc23e8625157e 0x151455b82010aee 0x187422680cd0f5e)) (q (w 0xbf4065403f814e 0xc18d838b00bf 0x1fe30e8625157e 0x49403f82650ce5) (w 0x2754062841d034e 0x101c01f80dd005a 0x9b412682f9014a 0x9a4001854503de))))) (q (q (q (q (w 0x3343d787a70c3a 0x11f4312874d0f46 0x8042268577135e 0x54c098800f0b8e) (w 0x1ec0a881190836 0xfe2c885a30f52 0x54c09882010145 0x1ea403d81190836)) (q (w 0xfc3cf85910b46 0xc6c18c887280ff 0x295c1f4414f8f4e 0x21ec339833f03df) (w 0x1740d3812b029e 0x93405280a7080e 0x1fc06e803304da 0x171c01f80210f3e))) (q (q (w 0x544098800f0402 0x168c3d4807b02a6 0x1d34312803b0b22 0x46402587b50f4e) (w 0x113413480030836 0xb1201dc61d0012 0x12e110803f974e 0x16203dc0d10e49)) (q (w 0x4a406f8053148a 0x8416f8105024a 0x346483857880ff 0x32a098c2e11709) (w 0x1a7c09284e9081a 0x187422688bd0972 0xc6c18c86bb143a 0x2dfc3478bb68197)))) (q (q (q (w 0xec30e82690006 0x1ecc34780be829f 0xc01d863d029e 0x36a01dc61d04d2) (w 0x16bc0ff40bf822a 0x35443d8673096e 0x9ac13386550a02 0x464000817908f6)) (q (w 0x31c02c84010836 0x2afc3dc81c9156e 0x189452787d10eaa 0xc2406687dd089a) (w 0x78c30e82690012 0x13b402b80ca81b7 0xccc06a822d0466 0x113455b8625149e))) (q (q (w 0x13645cb40cb8c3a 0x3420a7c4010bf2 0x15dc0a740d1889a 0xcfc25b85af01a2) (w 0x171c065887b0ce6 0x78c06d81a7036e 0x226c00a80c7059a 0x9a400187b916b6)) (q (w 0x1f440e487550012 0x113431280cd0fba 0xec1848a170c3a 0xc2401d8a171716) (w 0x141458581e08197 0x195412989cb00b2 0x1d5423d87d313de 0x113455b8abf0fa2)))))) (q (q (q (q (q (w 0x2bfa068c7d309f6 0x5d406dc3ed0b8e 0x23140688001036e 0x5c20d81190f72) (w 0x156411c40d183e2 0xad40ffc2e10426 0x99630e81f10012 0x342133caff07d9)) (q (w 0x2413480cb04ca 0x1f7430e8625149e 0xec18481c9019a 0x292c0d640cb889a) (w 0xa7443d86731526 0x140413b850501aa 0x27bc32a859100b2 0x9a423d87d302e6))) (q (q (w 0x1f443aa8a4f0012 0x2adc0658625157e 0xc240e480cd0fba 0x34630e844d0076) (w 0x27b403f814b0761 0x16442d1828f0522 0x274157827704da 0x6fc0db816b0bea)) (q (w 0x4640688001034e 0x293c00482690836 0x2afc3e881c90eaa 0x113431280cd0fba) (w 0x285c3dc80cb0c3a 0x60a03fc03b0612 0x17d426985f9096e 0x354127857110f6)))) (q (q (q (w 0x19542c8850104e6 0x423d87d302e6 0x1004065841b0232 0x2afc0e48ab700b2) (w 0x189452787d10eaa 0xec06687dd089a 0x187413480090612 0x27b42c88af481ab)) (q (w 0x5b40b583ed0b66 0x171c02c835501aa 0x31c06b814b0286 0x78c100889b002a) (w 0x293c004826900fe 0x189455f87d10eaa 0x1f743dc8ab70196 0xec18481c9019a))) (q (q (w 0x36a03fc61d089a 0x34400081b702d6 0x1ee403f801703e2 0x24134841b0232) (w 0x32c184803b0c3a 0xc2450b80a280ff 0x34601d807f03ee 0x9b412580670be9)) (q (w 0x740a38b8b02de 0x7dc28782b51396 0x19c0b5826680cf 0x7dc15a80d1002e) (w 0x9a418480cb00fe 0x19e01d861d0012 0x2fa03fc8d10bf1 0x9ac130801b136a))))) (q (q (q (q (w 0x4f40bc84930946 0x9ac0a740bf8836 0x124c26a807e8197 0x171c20080cb02fe) (w 0xb3457580bf036e 0x2413481191712 0x12dc33985af0efa 0x1f8c31883170cea)) (q (w 0x1fe30e80670076 0x94c13a81770599 0x124c25188d1003a 0x5d416640bf83e2) (w 0xfb42e3824b04da 0x7c405f8001036e 0x106c08c87cd00fe 0x19c3be800904d2))) (q (q (w 0xfa03fc61d0076 0x88403381ff1712 0x2403f81f7056a 0x47c118403f8c3a) (w 0x184416f86c70412 0x171c17b833f033a 0x9dc2ad8241053a 0x234449a867b04ea)) (q (w 0x9a424984a302e6 0xc5c33a877d0012 0x1f8c318861d089a 0x151401f813b0076) (w 0x334033883f0f9a 0x414113812880ff 0xa4417b82df12ae 0x9b42bb8241051e)))) (q (q (q (w 0xfb419f85c704ee 0x40d381b702d6 0x4643e6854500fe 0x2422682690836) (w 0x1df4066883f0c3a 0x19c3f18631062e 0x1fe01f813b0076 0x14aa05fcb890095)) (q (w 0x219c5d3815d0bd2 0x92c0ef80a5014e 0x3740b7827704da 0x88425b877d1716) (w 0x272c33d81470926 0xc5c3188675017e 0x19c15a82690fc6 0x1874004807f0a1e))) (q (q (w 0x12a05fc03f0076 0x19c03f80bf02d2 0x1ce42c4404b807e 0x156c28586a906ae) (w 0x6c30782bd12ae 0x52c06384a315ce 0xfec50583dc80ff 0x93c17b867b0c1e)) (q (w 0x5ac1f682730482 0x151455b807f0002 0x50c3e688d10b8e 0x78c57581f70296) (w 0x18c401f813b0096 0x20fc3be87e3062e 0x2403388010ef6 0x9a4001841b0232)))))))) (q (q (q (q (q (w 0xec066861d089a 0x12e252820a807f 0x19d419f829f155d 0x1f8445c80ab063e) (w 0x184544804b1032 0x49453385650006 0x106c08c813d034e 0xfc252864b0076)) (q (w 0x12e30e844d04d2 0x186252868f13f5 0x6a025c9610095 0x9ac33486390c76) (w 0x5fc00f80810396 0x110a033c8c50132 0x52c551866b09b2 0x4f400f80d701b2))) (q (q (w 0x19c16681f70402 0x12dc02580dd118a 0x1f8418b86310cea 0xfc32584a500c2) (w 0x9a4001841b0232 0x2f2a01fc03b0c3a 0x1e8418487b50d1e 0xc01d803f0f66)) (q (w 0x220201dc61d04d2 0xb7c10f854f08aa 0x185430b824d04a2 0xc6418182ff12c6) (w 0x159413483110636 0x244a9810514ce 0x6bc18387e3103a 0x11343e680e31512)))) (q (q (q (w 0xfe01d830d0c3a 0x19cc33a8b290e79 0x15144a783571512 0x1422025c61d089a) (w 0x181c316862f1296 0xa7c4a783570096 0x12e001833f044e 0x38c53381af0256)) (q (w 0x20fc2a2881d089a 0x186066803b061a 0x25042e381510cf5 0x19e019877d04ee) (w 0xd5c34f834900bd 0x17e4ea8a4708c2 0x1fe533857711a2 0x19c23d89ef0d95))) (q (q (w 0xb34069810300fe 0x287401f89631366 0x184188831b0632 0x2ddc54485450802) (w 0xc20d81190f9a 0x15944a9815904d2 0x11340718a67035e 0xc1c3f1861d0012)) (q (w 0xc34066883f103a 0x2e9c16d403f8076 0x1fe110831100cf 0x187433981ef0ce9) (w 0x1c341ac8bac817f 0x18b4317842914e2 0xcfc47f80bf0c12 0x1594001822100fe))))) (q (q (q (q (w 0x38c53381af0256 0x20742268953020a 0xec18680cd107e 0xccc4a2822c80ff) (w 0x151403081e30622 0x20fc03f87cd007e 0x254c082830d019a 0x2a8a01fc44d0076)) (q (w 0x17e533857700be 0x258c02f86af0cd1 0x1f2c1ec8a891646 0xc366883d1032) (w 0x15944a980cd04d2 0x11340718a67035e 0xcc010803f0c3a 0x46420d80d30206))) (q (q (w 0xc64554803b02b2 0xb3431e83110636 0xc340254021807e 0x38c53381af0256) (w 0x1e3a025c44d0076 0x7c33481530942 0xc044de820104c6 0x12c18880211552)) (q (w 0x20f440c87cb07b2 0x9a4001863d17aa 0x8601f80cd0c3a 0xfd431c863b13d9) (w 0x12e3f0868f0d9a 0x2584010405f860e 0xc01d803f00be 0x1ba010c61d04d2)))) (q (q (q (w 0x1ad40af81630792 0xc6c55486bb0276 0x38c19e8b770622 0x1ecc54d8a49035e) (w 0x1ddc40c8bb70f96 0x113413480030d9a 0xee31e80210c3a 0x12843d98bd30d99)) (q (w 0xcf40d3813d094a 0x46402583171446 0xc20d803b0c96 0xee010861d04d2) (w 0x18740558aaf0ce9 0xee4b0803a807f 0xfe3f58a67007d 0x11fc0af80c90281))) (w 0x1afc368846500de 0x25c6b90d66 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(1,8523751509),(3,508939745993400345),(4,1135039056016490581),(6,15839584485),(8,16980598910),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(16,69824693116953),(17,32988570296337),(18,25390246427773483714945030),(19,4543569269174935269188223979733008),(20,37388999974604824394311863982533689476),(21,9335047886985575506069),(23,70126147119328881896915096),(24,1026937276964839561),(26,66498742336049359281422377),(27,108312365498509),(28,16778772649),(29,139096744435737),(31,21103279495599207555299496089727664134),(33,24483551959483569500528649),(36,116556756066328),(37,521106857366625991253727844749796680230201131377669226500),(44,11419141317886702109080378855371554576453769150468),(45,653658938586595961818792984580),(46,62870636635070970534658181),(49,70730573176184845100097636),(50,95668116070537),(51,1135011569769349160),(53,623992510262232784664035033116),(61,2286085024700424842115170750126668008780988441),(72,14942214005766452543494),(76,120956816408709),(80,563012082002927676),(81,11342741652),(82,95668115996806),(85,314473947694449545498090242068),(89,14228119576),(91,140754468700286),(93,351306061514465296),(103,16175128805),(112,3246811622151735681029),(115,11678179472),(116,89070979162196),(118,990910679572750483),(126,7859042644861767557144),(131,102262165545018),(132,152834129715218),(137,945843343459516563),(142,69827377668125),(144,1724205386172506985245828880474121),(150,128655344099495),(151,55616823408919120069165201),(152,1085460429935984774),(154,118761551372441),(156,572025879736598588),(158,66498742336053757865033852),(159,9335047913925221113884),(173,34155991781794751376367636),(194,11007139993),(197,1085495068914720932),(200,10470236188),(202,67707705053654086235357331),(203,8302025727902194286739),(218,235232183805371243908013686790),(221,66498779121444518171295876),(222,1135033010379792408),(226,123156108116120),(228,837727260957450298),(229,11007139987),(230,89070979162191),(234,12349399203),(236,137453047685283),(237,1126004372997955734),(243,3837377684775725506565),(244,1556633),(245,6789163018732545753224),(252,1062946280425365637),(258,1085493414882017413),(261,139104395993308),(264,62126433738769),(270,8301890619914110435356),(273,1135000025904070780),(279,778599036777880125035969581058475839635425631396096442374),(282,959355791273533464),(285,7969822190145161576581),(286,1139548159443943587),(287,72844569817319787793203334),(289,468400752277348360),(290,10200875032),(291,132506722279587),(292,132506722279620),(299,12752068758),(301,3726467505962992566307),(302,68009087958330353023877254),(303,8523427205130031890566),(308,123153826103381),(319,102266930438205),(320,396332711805108244),(324,127008962281581),(325,623993114466888174946688843900),(326,633902075796053851399440351440),(333,855786744074911891),(336,4169450608248966471721),(337,20771479569277307081933195874920546310),(344,1085464828318040198),(348,1126004372997906579),(349,4169450604950028886052),(351,7527127368817571987480),(363,127008694321302),(375,1022435876964696212),(377,1148541614534860998),(378,8634067138275356352722),(398,1085497263172853893),(417,89070240825411),(418,1080987614016569405),(419,126459139874987),(420,3136320309993406652420),(421,250093812170447533423001124868),(422,887298196832829572),(423,109412279795844),(424,950348591616016516),(425,1022406185653944452),(429,1459212463857246212),(430,1459221259950268420),(439,1062975421309165701),(442,19608344260406572436205103977051848710),(445,990909030104359060),(447,14462598659850205601798),(451,15772115098),(457,140203236565145),(459,125909315944527),(464,1153054011731583121),(465,14942340130748496445506),(466,132506923622587),(467,923326993851793540),(470,855786190627356712),(471,972894631258988677),(472,986377388634980484),(473,1058434982672908420),(475,128657491853447),(481,468429892825489444),(485,89070643503128),(486,4848067892790204226146120817295494),(487,990912327095394452),(488,72544183235001126378045552),(492,1080989266169692265),(493,1031448573240443021),(495,563012080996155421),(501,9445877019149641695260),(502,1013405584475791494),(503,1126002721717092486),(505,184723389906960),(506,140754468741325),(508,32988100534289),(510,140200283259030),(511,11141324950),(533,76170628526341551580741660),(535,9335178528212301586645),(555,8634089657922894405765),(564,10404391516031340994578),(565,10404346509174138716187),(566,11275214855),(569,1153061707172241598),(581,76171550863545236857061500),(582,7971266780119782930207345771823140),(599,12751937683),(600,1135030266232471708),(605,887299847174111366),(612,140204578537635),(613,1144037465621479582),(614,1384469),(631,72543666586531284470890608),(638,1053968771944571042),(641,564532698138107373520033136656),(647,1085480221480878237),(653,470448650246597637116870688776),(655,139103590645947),(657,6161744005855139651654),(658,139103926198485),(662,127558852591779),(666,102265923600442),(668,130307497607331),(670,139104060407995),(673,101165875511440),(676,1139543212379906244),(678,15503868057),(690,48380659310599),(709,102814874509396),(710,1085496718383685828),(728,4645132360385797285379549113589818),(730,16175161575),(733,12550693021),(735,69827176489007),(736,140754468700218),(737,13503584177088541573166),(738,13503584176538450182190),(739,132503030710406),(741,837762450497617978),(745,1148547113166889158),(746,1080995317913796782),(747,4462655055601273897209296209821737),(748,1144045712696983723),(751,172884213794315999364966709908897563541510),(758,866596415396075995577409290270),(759,140199075192976),(762,837765198806908986),(767,1026913634041495580),(768,1157565308879208560),(770,15369732309),(773,8117540287063797284998),(784,5111763977948327552600923400544380),(793,125906632024148),(794,140204645802108),(806,140754468831467),(807,140754468692181),(814,531485236082286662),(815,123709353918621),(823,563012082607030332),(828,396363501016604692),(829,1135035763589218428),(830,123159597826197),(842,11074158632),(845,12752068631),(846,14499438098204019703812),(847,14647012050793696116740),(848,2576175538527602074723399330398257),(849,1153061707440685216),(851,3318039),(852,15089733908562725355524),(853,15089787958356128956422),(859,3350797),(860,14351918195407746891782),(861,14462598659850004201478),(862,8523418200130002264198),(863,14794640053176776130566),(864,102814874501267),(865,139103993389266),(866,3732381840981658258953351840604180),(868,3252503),(869,2877899257575767162896),(870,139105000104161),(871,3219739),(875,120960776315076),(876,1384601),(877,129757876101284),(878,170159960631519699615196740596903419453446),(879,3252519),(881,69826572050464),(882,17047486617),(884,277322144661395773644951650310),(886,11252991316006586122306),(887,3219773),(888,3219781),(889,3219821),(890,14499618272979467206722),(896,89070240825351),(897,68725584134173),(899,3252549),(900,89070240825423),(901,1062946280089821329),(904,14610298737421724516418),(906,129757741449386),(907,15053020595190753755202),(911,32039854998555396720312336),(912,88859885123836129285840904),(913,127006345027734),(914,470448650246597637117340491784),(915,3837377657284981891077),(917,756693807639068712),(919,1144003375592931454),(921,1026909785281298532),(922,2990405),(923,626465668966360755496542871580),(925,130307900031163),(929,729668911339962396),(930,1035916984536039526),(931,729666712316706840),(933,121504424476732),(935,954852191243370580),(939,11602063187182798281337353501989484480219945574406),(941,1134996176338190460),(942,123156175143044),(943,959352490993614876),(944,1148522920890466438),(946,140200551514246),(978,1053962173800874068),(980,1053962173263609884),(990,8043735291421103841364),(992,8707917164962292981917),(1001,8634089657920746111004),(1003,1053966022695624867),(1011,139104127500451),(1012,8080516166485946712196),(1015,8892253974920707539078),(1017,8855464068462991482920),(1018,68727060914236),(1021,17114292394),(1023,77380661380308928101400761),(1027,4612172464368527114300),(1029,9408974522701309378684),(1031,1144053408405110812),(1033,1139532215987372060),(1035,62126568210473),(1037,9408924976504311513222),(1039,9445881521099397791878),(1041,140202900865211),(1063,1031445275444158674),(1064,553993337607725076),(1065,1148550411634622662),(1066,9224425999028039336070),(1067,8707723493135885754508),(1068,8389492795),(1070,144296506903552030783294527340900364894212),(1073,486447590608248900),(1074,140203505000658),(1075,77380144799411771899379857),(1076,8707917147370107027596),(1080,14295531677),(1083,68727664713757),(1084,122060287942854),(1085,572025880072405054),(1086,9445818460808204812433),(1087,122060287942806),(1089,32988570296345),(1093,14295695507),(1094,118761551610006),(1095,139103322153108),(1096,8302007727800892760212),(1098,2150158270771006118235229424582662),(1099,1004422574141300882),(1100,137454725775523),(1101,837758600931737658),(1102,959351393092796563),(1103,9445818456959310536864),(1104,954858789118541908),(1105,1062975421309100196),(1106,140754468946149),(1107,12349284499),(1108,117108324352147),(1109,1062975421309165732),(1110,12349415587),(1112,62126433837088),(1113,56631627382820),(1114,101166412488854),(1115,68725651243067),(1117,1153061709319864540),(1118,118780098020886115820675078),(1120,1507491),(1121,16980435173),(1122,1335444),(1123,137454457495762),(1124,138001259675772),(1125,129754922877091),(1126,9445881516151260635344),(1128,132507057733756),(1129,14765695124),(1130,140200283406486),(1131,15905824827),(1132,120960776315028),(1133,1157565307067269232),(1134,1153061707440439446),(1135,1153061709118447806),(1136,1148557009979449534),(1137,140203638874277),(1138,16778748079),(1139,15369314452),(1141,129757943210147),(1143,1148541614534836422),(1145,137451504132253),(1146,137454323122339),(1147,68725651243059),(1149,1157564206683127892),(1152,69827377856572),(1153,1148548761561579707),(1154,130857454854370),(1155,59380540940324),(1156,386269332112014665571836854288),(1157,127008492945558),(1158,990910679573217485),(1159,1053968771273293926),(1160,990912329042010308),(1161,10805035068),(1162,127008962683044),(1163,8449599696438547857613),(1164,1004400035360940166),(1165,563017031214735420),(1166,311984466277949301900057903110),(1167,121506639339669),(1168,981870491076845714),(1169,7010605014608906477714),(1170,8634058123378244501636),(1171,15504023718),(1172,12349391001),(1175,680091924392255508),(1176,1044961022799282309),(1177,139104999932013),(1178,119859250946199),(1179,138003474981069),(1180,1062962223813787805),(1181,1062962223411134621),(1182,125908377247907),(1183,104465954054307),(1185,564556877576940471276024578096),(1190,12752191641),(1192,1745049),(1193,396363498399146006),(1194,486445941273698372),(1198,1876116),(1199,1384612),(1200,169),(1202,15503704233),(1203,12433456811741953523718),(1204,1153061708514549982),(1206,32438814507037),(1208,137454457340067),(1209,1053968221517553861),(1213,8707655926496084861077),(1214,122060287819929),(1215,69827377725500),(1216,4612100397977322422332),(1217,563012078579982361),(1218,972878685320454280),(1219,140204712927385),(1220,128657894621388),(1221,8634089657919538003996),(1222,17114611931),(1225,16779067605),(1227,9445881516151193338032),(1228,12396720984770830794768),(1229,1013428677710069917),(1230,11342651525),(1231,9298226489421435977940),(1232,6088155213235491242012),(1234,1212453),(1237,1343641),(1239,69827377856604),(1240,137454725611707),(1241,15772139707),(1243,1148555360108134625),(1244,1556615),(1245,12752191647),(1246,137451705688227),(1247,725127920196173844),(1248,1044949476048150661),(1249,1286297),(1250,1153061708514468060),(1252,1031417784297619619),(1253,1085496714625056931),(1254,131956697014313),(1255,140203706269883),(1256,9445881507354093748384),(1257,4612100397977322356756),(1258,32644834507274265884655636),(1260,1148519071727353990),(1262,76774906955182486582362238),(1263,68726658211900),(1264,67701543152012896275398660),(1265,125359359328361),(1266,1067410293070250020),(1268,14610172612439882014726),(1270,1053962173263855674),(1271,414379549934166035),(1272,1139541012886798540),(1275,62126568054816),(1276,66498963696978244198965388),(1278,12349317267),(1279,990879889488969861),(1280,91300921726224549449579196280135836598322096230236166),(1281,140754468872412),(1284,4612172457770585071636),(1285,887266307975430180),(1286,1053967671761666148),(1287,69826572509243),(1289,123155771564057),(1290,1080995318115123374),(1291,837758601670074426),(1292,101855726990728045499826180),(1293,1053962173263577112),(1294,14610393306415822405638),(1295,48380189507591),(1296,138002401026172),(1297,69822948024345),(1300,1062975419295498403),(1301,131953274978463),(1302,5111721881336940489491647099371653),(1303,68725181472797),(1304,129757876101325),(1307,144294679174493007316924108101138809782288),(1310,1053962173263708200),(1311,1153061707440677054),(1312,12349284485),(1315,486445941138989091),(1316,69823015280681),(1319,69827176611919),(1321,136127570000526968320373729493003760877572),(1324,34087612129297),(1325,802216581217927524743138058265),(1327,139105000005852),(1328,32989308641321),(1329,141304223629391),(1330,32989308510233),(1331,48384216424468),(1332,12913148741945502449684),(1333,50583441154115),(1336,396363501956341780),(1338,4169419068205819093033),(1339,4169419062158102487081),(1340,1125988977083465860),(1344,62129386938416),(1345,141304359002224),(1346,141304223744112),(1347,123156175167516),(1348,396339308874858513),(1349,1253524),(1351,66498890031626627358703748),(1352,1157550457016418404),(1353,31434358922440823045038101),(1354,15033737316),(1357,32988100501521),(1359,1080992568060772464),(1362,77380144799411771899748512),(1363,11007107220),(1364,139100973129882),(1365,1026944422648774684),(1366,628911625031406149845175746576),(1368,277331515939669833294834925634),(1369,1148522371134759059),(1370,4612082381929343852569),(1373,132507124949155),(1376,1144007225158811774),(1377,140204578537530),(1378,572025879736934462),(1379,140200082006185),(1380,1507463),(1381,950352441181880454),(1382,140754603065531),(1383,12349391007),(1384,8117409651884117090444),(1386,140203706245310),(1387,1144042962843959422),(1388,1058471821681655972),(1389,941344691298836612),(1391,101166412406917),(1393,126455314186407),(1397,138549539258492),(1401,120409275457693),(1403,13540261456164526620678),(1404,116560581828692),(1406,15369674909),(1408,1153060607928541310),(1410,140754468946125),(1411,4612194982366663966756),(1412,14295523485),(1415,563017029738209340),(1417,71334482607099957166186636),(1418,743153319124181090),(1419,6494019602855209246818),(1420,1026937274548166740),(1422,3246910701343672049684),(1423,10805035056),(1424,1144053410352070876),(1427,69827377725469),(1429,14496768148),(1431,123156175159442),(1432,15033737362),(1433,9224407969235226394774),(1440,8486331028607679537299),(1446,76472306565390754470731844),(1452,1035953819450753126),(1453,1212549),(1455,981896881503445139),(1456,9224353924389289558162),(1461,1008907482473635972),(1463,139104999932109),(1464,139104999809181),(1465,1062978720246833316),(1467,3247009785483343634437),(1476,1134996176539451420),(1477,1384596),(1478,842265499294564380),(1479,1080952981548081264),(1481,1080956830375624816),(1482,15033770012),(1483,14899937427),(1487,1876152),(1489,138550814417020),(1491,138550881255464),(1495,579423948506412369943207182469),(1496,12349317160),(1497,1013431424743874707),(1499,1080987618177687664),(1500,470448648770826581074912641032),(1502,8301877094271084036243),(1506,8117549279965843980435),(1507,8302034735102186291228),(1508,76473192180283217255039004),(1509,1153060607928533020),(1516,140754468872379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1214538846b02c5 0x254c5bb804a80bf 0x2b435f86d100be 0x207418c83410256) (w 0xc6c2b2803b023a 0x840d780e3067a 0x4141888067089a 0x6bc08e8953067a)) (q (w 0x12e01d8021089a 0x26cc02fcaeb0c41 0x74a030c7b50536 0x1584529835d0cf2) (w 0x2c3c51b89df0abe 0x2ddc11382250e0e 0xc05586e9143a 0x299c2b283190636))) (q (q (w 0x24041a0812b015a 0x1134010897f0906 0x1fe3128a4e80cf 0x494082806100ce) (w 0xba4025803b0012 0x11341a0829d0622 0x17a055c0210c3a 0x1844d9825d01ae)) (q (w 0x8ba02fc7b50efa 0xc6c30e85450696 0x1844ae8aaa80c3 0x2fe06e82e90236) (w 0x161a064c34b0a15 0x89c11480c90bda 0x1ca439880bf0252 0xc37486bf0d72)))) (q (q (q (w 0x37c2b283190636 0x120c23e862501ca 0x24044bf841f0846 0xa7405580dd00be) (w 0xba402583110682 0x1134134803b0012 0x87205fc0210c3a 0x293c05f40cb9536)) (q (w 0x2ac06e805f0c4a 0xec0048341053a 0xba402583110196 0x17e30e82690042) (w 0x15743948a690ce1 0xc6c50f8a370d7e 0x240431280cb0632 0x844bf848308fa))) (q (q (w 0x17c0d3842b089a 0xec174804b0622 0x8aa055c61d04d2 0x1a7c30981d1039e) (w 0x1842c3839f0abe 0x20451e40618c3a 0x1e7c57989b30302 0xdfc3798060817f)) (q (w 0x18619b831913d2 0x8c44ae85450edd 0x107c05f8061008e 0x37406f80e5023e) (w 0x189419b80030156 0x120c23e847b1202 0x69c215802112fe 0xba4025831100be))))) (q (q (q (q (w 0x293c30e82690076 0x17c0d3842b0c4a 0x12c01d861d04d2 0x2072023c31105d2) (w 0x11a025ca4f0c4a 0xa4137404792c2 0x1ba434a804103f2 0x162014c221053a)) (q (w 0x1cac1a187010a8a 0x232c4ae807d0a06 0x5ec0a281490052 0x37c07284230302) (w 0x157451b890901ba 0x11f4241857704fa 0x25fc480867308f6 0x12c13480030c4a))) (q (q (w 0xcec058829d0076 0xcf40d581af034e 0x8430e844d008e 0xed42c8828a8053) (w 0x143c5c4806b177a 0x9a43da81f70b76 0x6bc01481a70012 0x8430e8047067a)) (q (w 0x279418e40598076 0xc942a281e509da 0x2ef4215883f0eb6 0x39434f895d0b76) (w 0xfc4f480dd01be 0x200402c87cd1492 0x9a4014877b0f6a 0x2c401d804b0012)))) (q (q (q (w 0x6ac0d781a70676 0x18742268047067a 0x22cc3ef40098042 0x1ee435481cf12ca) (w 0xd2c3ab87170c26 0x107c4ae87dd13be 0x37406f80e50846 0xc6c188861d0096)) (q (w 0x18943e887550632 0x844bf848308fa 0x2418b803b0fc6 0x1ee44ef85348053) (w 0x69c0d98001112a 0x106c08c802900ce 0xc6418d861d0096 0x11ec08e87d10eaa))) (q (q (w 0x844bf848308fa 0xec00483170fc6 0xaac3ac86ec8053 0x9f42ae80010dd2) (w 0x19cc23d847d0906 0x464312897f1202 0xec02580030836 0x69c19d80b10012)) (q (w 0x1874014833d0356 0x11a417840478042 0x39434f86cf057a 0xfc4f4837f01be) (w 0x18c4339867504fa 0x12c3bd87e31002 0xcec05880090076 0xa419e81ab035e)))))) (q (q (q (q (q (w 0x11c010861d089a 0x863148b0e8013 0x1f3c3a9864307dd 0x1a9c37f40298f3e) (w 0x15c09483210212 0x2405384cd0052 0xee22680df05d2 0x247201fc4830141)) (q (w 0x113417480090aca 0x1a3446f403b8076 0x1f140df80be808f 0x237a014c79f0052) (w 0x210454888310c86 0x324458805992ba 0x108c01482270452 0x96a014c0dd08f6))) (q (q (w 0x1641558505044a 0xa9c4ae87f280bf 0x1a7c120805f0bb6 0xe8c38883010dd6) (w 0x29ac32d86230c4e 0xa44c0865911ee 0xa64b0802101ba 0xfc4c0835700b1)) (q (w 0xd0409480290906 0x39406f80dd0012 0x22c042818f089a 0x4aa014c3110076) (w 0x1d4201dc341015a 0x1bf401d86bf12c2 0xa417480090642 0x114092403b889a)))) (q (q (q (w 0x2401d8a89123a 0x2c74226802905d2 0x196a014c029089a 0x2254241803b8b0a) (w 0xd02022c02113be 0x2ad2014c02904f6 0x113402fc8770c12 0x2044ff40298052)) (q (w 0x2b5c39780618946 0x26f412a8af30572 0x1cba033c8390f6e 0x27740be80d301f6) (w 0x2b5c2dd84a30102 0x191432388390f6e 0x3ec5d7406b8c86 0x2bcc15c870100ee))) (q (q (w 0x1dac4de825507de 0x10618080410e9a 0xf645c784ff00b1 0x262c5c680be80b3) (w 0x17544b280590a8e 0x130446f89cf0d1a 0x115c277405980d6 0x29e2042cb8f003e)) (q (w 0x18c0c0408b81f6 0x178c2bf808b12ba 0x237c02c868d010a 0x9544dc83ef00ee) (w 0x2bcc15c89bd0602 0x2f4385405980d6 0x604100899f145a 0x1dc02c8a870eba))))) (q (q (q (q (w 0xae44de89b907de 0x166035864b15e6 0x1c6c031c5471331 0xfc4b286f50f3e) (w 0x1ecc2ea80210fea 0x130446f89cf0d1a 0x16450987a304aa 0x1ac18081b30836)) (q (w 0x2160d381af0012 0x2864e78903112d 0x247413c82870109 0x6cc0d582e90082) (w 0x69c0d7806b066e 0x19c18880090052 0x69c0d7806b0602 0xa618880090052))) (q (q (w 0x1304020c5af139d 0x9344dc83ed00b2 0xc0418680090836 0x1f144f1807a80b3) (w 0x257410082c505c2 0x2a1c3ae898900ee 0x95412680a5089a 0x51402c876d137a)) (q (w 0xc0c1868af30572 0x343d740598602 0x151c2f185770afe 0x17543d989650f3e) (w 0x237c4e7868d0b5e 0x1eb412a824d0982 0xc3419a833300b2 0x3618880290602)))) (q (q (q (w 0x1cbc56b83ed00c1 0x9541268af30572 0x1e0441c87b7137a 0xc440048301001a) (w 0xe9a006c029061a 0x5a40a482cd0402 0xfb42dd824d05fe 0x1e0441c87b715ae)) (q (w 0x190c322864700d6 0xc341888009001a 0x26e453c400d8052 0x28c395402981f6) (w 0x3ec5ad40598d2a 0x19e23b889680c3 0x1dc0e68baf0e11 0x15c405283ed137a))) (q (q (w 0xc0c18081450526 0x1ae3b18af30572 0xc34071848702c5 0xc0c3d3813b035e) (w 0x190c260868700d6 0xc4440680091042 0x1b7444a400d801a 0x1ae01087f5007e)) (q (w 0x1a0c34084c51035 0x1d54035407b8d1a 0x422042c7d10faa 0x2bc329812913de) (w 0x1a1c2d785e50bc6 0xaa404281c90982 0x1bec364807b0fc2 0x247419080a70366))))))) (q (q (q (q (q (q (w 0xc4400489b9089a 0x21600687d50eaa 0x15c4038829d04e1 0x172c44d83410ad2) (w 0x2b1c08a80e70baa 0x2594170893f04ae 0x1c63f088b10f72 0x49406e895d1285)) (q (w 0x16bc03883330392 0x130434686870fc2 0x63c02f87a111be 0x11340068311030e) (w 0xfc38f85e480e3 0x1f5408380210fea 0x2ae02387e10fa2 0x172443485a313d9))) (q (q (w 0x1a0451f8077056e 0x1f72056c68d00f6 0x178c057c57f0b62 0x7243d080ad0fc2) (w 0xa1c13d80ab061a 0x1c4042808704f2 0xc444dc844d001a 0x162038c00d0fb6)) (q (w 0x7e45c78059822a 0x884170893f04ae 0x2a441498714810b 0xa94000804507da) (w 0x1ff43d980850f96 0x21614e89b90836 0x2c35686cb00b5 0x1ac45886b9000a)))) (q (q (q (w 0x2408c80850552 0x1efa002c577089a 0x1440c88b10072 0x196432b847b0aca) (w 0x237c2608687145e 0x11c3158309089a 0x7dc5c782c4800b 0x25ea005c2e1127e)) (q (w 0x20f402dc95d0406 0x1f2c1528001008a 0x20643fe87b30016 0x28da042c29d0836) (w 0xd02043c0dd0f7e 0x1f2a002c309000a 0x196423d80010016 0x21a005c41b0f66))) (q (q (w 0x11ec000895d0072 0x19643fa803f0a06 0x464005891b0042 0x18ac184844d0836) (w 0x6cc0d781a7008e 0x2a1c02c4005800a 0xb8449f825703f2 0x2572005c7ad0442)) (q (w 0x1144188a9512f6 0x2c3e282a50002 0x1fc4406841b053a 0x2a02cc7ad0ed6) (w 0x69c00087c5056a 0x11ec2bb80590682 0x46451786590cae 0x2e31583090836))))) (q (q (q (q (w 0x1fc43b5806b1069 0xc54002800b101a 0xc4403883090626 0x4543974071801a) (w 0xb8449f825703f2 0x11402d8840810f 0x21c3e782a50002 0x20843bf841b053a)) (q (w 0x15dc32c847b100a 0x1edc31583090cae 0x21a02dc7e5145e 0x69c00087cf056a) (w 0x1edc20d805b0682 0x15dc32c847b145e 0x1f9431583090cae 0x1dfc08c806b1096))) (q (q (w 0x1f9418488051042 0x1f9418983150012 0xc44004807100b7 0x128c4334071801a) (w 0x17441f6408787da 0x128c055c68509c2 0x13446e40ad87f6 0x2c634684c1015a)) (q (w 0x2b0c058805f0f41 0x3744df40bd889a 0x268403a82cb00ba 0x237408280b1074e) (w 0x17611084070d1a 0x1d63d4874b0155 0xb8449f82b100ba 0x45c31f86410c46)))) (q (q (q (w 0x23740738407022a 0x1a3426086850ba2 0x24242af837480bb 0x187c29f86570042) (w 0x1d343d3879f0f62 0x16bc31183b90162 0x130434285cd00be 0x17403a844d0d1a)) (q (w 0x39c02f80a7080e 0x130434285d111ba 0x113431f86410c46 0xc4c18a868d1372) (w 0xc4400680bd0612 0x3ec165407580e2 0x17c1d38b930f66 0xb8449f8257022a))) (q (q (w 0x212055c9b9089a 0x69c32b83410aee 0x4640ac84a30002 0x1eca042c7770836) (w 0x2143e540bf945e 0x1f8405f83450156 0x4c26483d0810b 0xc54042863f0c82)) (q (w 0xc4403a87e10626 0x1d60388623001a 0x1d4042c00d0fb5 0xc4c18a800a8157) (w 0x1d400683110156 0x9da005c075106a 0x15dc3dc808103ee 0x195c458829d0f42)))))) (q (q (q (q (q (w 0x1ac0c3834110ee 0x1f543aa800b0c46 0x1c4561800d0fa2 0x14ec2a383ac80eb) (w 0x80c4af87b88157 0x9ec1a081a70002 0x46448d87dd00ea 0x1c4311800b0836)) (q (w 0x24d42214075801a 0x3740bf84c108aa 0x9e448e818f024a 0x1c94000805707da) (w 0x9fc04082e10f72 0x1f4c03a8333066a 0x2b0c05588770f42 0x106c08c87550faa))) (q (q (w 0x19043118617001a 0x26e4005844d0c7e 0x1d603883110012 0x29c1d380991211) (w 0x1452055c9d9022a 0x1a540098a0d069a 0x11ec2bb81150156 0xfc01086590cae)) (q (w 0x2b1c49a805f0fea 0x884170893f05b6 0x1134184891b1372 0x1efc3dd806a80bf) (w 0x69c458406b88da 0x196423d806b0002 0xc5402f841b0232 0x1d402fc3090626)))) (q (q (q (w 0x188c30a800d0622 0x2c038863f0c82 0x18fc005805f010a 0x185400683110c82) (w 0x3402d80710c46 0x2c72005c3110012 0x190c3f1400d830e 0x236c46f405b8c6e)) (q (w 0x17244c4405f80b6 0x1a0c3408b05098e 0xc4441b868900d7 0x17c41a800b00b6) (w 0x10aa02fc3110016 0x1f3445881a7035e 0x15c414985d512ca 0x1a2c34385db0602))) (q (q (w 0x16c18888df0982 0x2c41b40718016 0x21645887c480eb 0x2c02d83110072) (w 0xb3448f853c8157 0x8b42f181e30aee 0x24742a382870506 0x20343b587c511e6)) (q (w 0x6ac0d983371426 0x1d455480390156 0x2c02d83110012 0x1f6a02fc05f00e2) (w 0xc4402f87e311c2 0x1f3202fc00b00b6 0x1cc138406380c6 0x15c42b48341053a))))) (q (q (q (q (w 0x4542ea875b0446 0x259449f8ac713b2 0x22c43e68ba704ae 0x88c16540718efa) (w 0xb8449f81151712 0x1ae438c806304ae 0x1c40d781b3066e 0x236c34686870b5e)) (q (w 0xc4441b88df0982 0x18e005881d0ef6 0x45c08a82230261 0x1c6424877d04ae) (w 0x774137898d11a1 0x24bc16f872315c6 0x184166875b01ba 0x12c409e407595d6))) (q (q (w 0xc4c03140ab838a 0x2372031c05f062a 0x236c3da80e3125e 0x190431f867b0162) (w 0x4b416f40bf9092 0x2e2408a81130fde 0x56403a80810f82 0xa7446880bf0156)) (q (w 0xc4420d81190682 0x18fc33d86170efa 0x1d600588490c82 0x1ed4055c4a3106d) (w 0x2fe0d381af027a 0x106c08c807100ea 0x190431f867b0622 0x2e22038c00b05d2)))) (q (q (q (w 0x88c16580dd0502 0xb8449f8105022a 0x2fc458407584ae 0x19ec03880750f9a) (w 0x46403186410c7e 0xba400583110836 0x374092406380be 0x45453c81fb0596)) (q (w 0x95c170893f020a 0x1c600489b90022 0x2384541806b1069 0x1d600d885480d7) (w 0x24035c01100d5 0x212064c311017f 0x2400888e100e2 0xac04540718622))) (q (q (w 0xae101895d0396 0x123408f840b084d 0x1a74042c1e50486 0x27bc01588310e4e) (w 0x1f1409e854708f6 0x1dac406837f0072 0x69c19b8a130fe2 0x46406489b900e2)) (q (w 0xc4c174800b0836 0xc44004801111c2 0x2c0202fc06300be 0x113402f40638d16) (w 0x1c6030848a80bf 0x175203ac3b700e9 0x1d2064c5710526 0x11cc58286650ad2)))))))) (q (q (q (q (q (q (q (w 0x20da065c6810cce 0x336005831111be 0x76c0ef843f0c35 0xc5402140d18602) (w 0xefc03887e30626 0x16bc39285e50bc6 0x151c34b84c10d0e 0xe43e686010bb6)) (q (w 0xcd4199800b0622 0x1c602f80cd089a 0x1a1c34682d70ba9 0x11342608125020a) (w 0x17344978b3281ab 0x35434b86350d0e 0x38c22683350072 0xc44180824d04aa))) (q (q (w 0x1ed406683070fc6 0x1c602f800b00e2 0x2bac3ad824b1275 0x179c22a8577172e) (w 0x151c1f687250086 0x2c42518849027a 0x190c3be81190982 0x18fc320867b0772)) (q (w 0x20dc5d182e100c2 0xc543da8ba3174e 0x1c402d83070626 0xccc188841b089a) (w 0x16e005805f066a 0x178a038c01111c1 0x1d72066c91d050e 0x2acc18081d700c2)))) (q (q (q (w 0x49408281da81ab 0x35416680dd0052 0x1c419a80111566 0xc4402f800900b6) (w 0x16c03887db089a 0x1f1a014c0090622 0x151c2a087c91186 0x83412d40db8a76)) (q (w 0x27bc41889e103ca 0x1714334847b0056 0x2b5403a855b0b2e 0x1c643a089990b5e) (w 0x2dc402b86b90d56 0x26e43e28b770e4a 0x2a042b280110072 0x4401c806b01b6))) (q (q (w 0xc54188844d0012 0xa417682eb0626 0x16c03883350666 0xa6004831100be) (w 0x79453b83490851 0xa0c461822d1062 0x2a24082891d1666 0x151c092800d16ee)) (q (w 0x20343d687c501c6 0x4419a83330ed6 0x1134004831100e2 0x4401c8029017e) (w 0xc4402f800900b6 0x16c00480710fb6 0xc1c3d6406b8622 0x24038806b01b7))))) (q (q (q (q (w 0xc4402f805b0052 0x124439d8ad68053 0x16e3338b050cca 0x58c0b380a90175) (w 0x208407181af12a6 0x4ac22680290012 0x6bc189866308f6 0x4402d87e5060e)) (q (w 0x2c043db80e30622 0xa4004800b109a 0x163c425405f889a 0x1f3c2488ad71162) (w 0x17c01c8667160a 0x16c3f28307035e 0x2c043db83110022 0xa4004800b109a))) (q (q (w 0x22c42d0884a80b7 0x1ae18383ea80bf 0xa4004805b1071 0x1c6407866880b7) (w 0x1c4a9869b0f9d 0x441888a8500e2 0x24226800b109a 0x1f92054c05b0052)) (q (w 0x12841838ad71362 0x19a441c80710922 0x2c42680110152 0x1c600483110052) (w 0x2a1417487370199 0x6cc19b813d1072 0x1f3c02f81a70356 0xc4420d81190072)))) (q (q (q (w 0x15dc00888210efe 0x213402d80710cc2 0x2a601480090016 0x6bc02f80390f9d) (w 0x1c400883110152 0x240058029109a 0x1cec2d58ad680bf 0x2c426831115e6)) (q (w 0x2312054c0290012 0x105423c83b102d2 0x133c26c8ad7172e 0x2c842cb85ab00c2) (w 0x46401c80a9027a 0x443c083110836 0x213402d80710cc2 0x2a6004800b0052))) (q (q (w 0xd5c1f9828712cd 0x29c4ea85e70bc6 0x54409280a5031e 0x21044258ad70a82) (w 0x297c2d085ab049a 0x1f9455483010e76 0x2a43db830701c6 0x20843bf8311089a)) (q (w 0x19842bb80110f02 0xa4426805b00e2 0xcd419980090016 0x2b04163400b80be) (w 0xa65c582e101de 0x8601f80210545 0x172403a84a31549 0x1154271403f8cfe)))))) (q (q (q (q (q (w 0x202a02fc3fb00b7 0x1c646f8a3f0162 0x2c19d8a650041 0xfe31f803e814f) (w 0x1e6251807913f1 0x17451e874b0001 0x1744311864307da 0x1a1405686830b92)) (q (w 0x4644dc8a3f0982 0x1d4a02ec44d0836 0x16a054cac905c2 0xcb43b283ed080e) (w 0x14422a844680b7 0x174260805b009a 0x1efc05387ca80b7 0xb843dc87510f76))) (q (q (w 0x1f1a02ec29705b2 0x1f2c270891b079a 0xfb44b28a3d1316 0x28fc4dc805d0baa) (w 0x190c31184c10d0a 0x1d2a02ec8df0c7e 0x244c00040ad8c46 0x174056c0ad0163)) (q (w 0x106c08c88df0c86 0x22b45c7405d8016 0x2ee3e582e11716 0x22a03cc3a900f1) (w 0xb1c16682cf03c2 0x15bc30d84170d2a 0x124c351408b8ae2 0xfb403c808b00ea)))) (q (q (q (w 0xc9c196832f0eca 0x28f2045c4c10cfe 0x1e4320863f12c2 0x2a43b283ed0116) (w 0x22e193832d065e 0x423d88b70fc1 0x336193832d07da 0x17404588170ef2)) (q (w 0x2c20d811900b6 0x2f1c05387b880b7 0x1763a887bb0f7e 0x2ec02e82e11761) (w 0x17440b8bb680bb 0x12045c4c10016 0x22c3f08a6514c2 0x2c260805d102e))) (q (q (w 0x46432180ac800b 0x12045c00b0836 0x205c0458779019a 0x16c34684c100ba) (w 0x16005841b0232 0x6408a83fd04b1 0x2e40818097132e 0x9dc0198ae30106)) (q (w 0x80c4ae805f04de 0x1143d7859d019e 0x1a344b0879f053e 0x6cc14e80210f66) (w 0xcf419d81a70356 0x1e8c3a687a70982 0x2c20d8119000a 0x865ca87c4800b))))) (q (q (q (q (w 0x2a1c03b84c9103d 0x16744ae82771272 0xa7c0228831152a 0xcec54d81ab053a) (w 0x20343f8800b067a 0x16e3b687ad0ed6 0x5dc128876500b1 0x9dc1378a8700ee)) (q (w 0x2a4454a859d12ba 0x6ac14e829f008a 0x16c19e833b1536 0x1db40108817106a) (w 0x1fc4406876b0f5a 0x2c0048119000a 0x16615c8a78800b 0x1f344fe8223058d))) (q (q (w 0xfc33d405b974e 0xfb400080870926 0x1c419683270eca 0x1df440b884911b6) (w 0x106c08c88370982 0x265c33d403f8016 0xfc02d405d8926 0x2712002c0050f6a)) (q (w 0xc9c16c403f8d1a 0x5245d9819680bf 0x25a42508bc880e3 0x2c0434584c1007e) (w 0xfe00280090d16 0x1ecc40b89610f3d 0x1a2c580800b007e 0x20d201fc009000a)))) (q (q (q (w 0x199458289890b1e 0xb1a041c6670932 0x2a43e282e11596 0x186c20b8083102e) (w 0x2c1424c80750ad6 0x4400586670cca 0x8203ac0050012 0x2c03a8a83102e)) (q (w 0xfc3d6803f000a 0xfe005833c800b 0x160028075835e 0x1eda03dc76500f5) (w 0x1400480750052 0x91c0e5834c810f 0x155403082030492 0x212c03a87b70f02))) (q (q (w 0x2c04387cf102e 0x11203ac0050012 0xcec54d81ab053e 0x20843bf800b067a) (w 0x22e0048005100a 0x1f3c04580751081 0x1d60048005010e 0x2a140d78b010f6d)) (q (w 0x14004803f1072 0x2c04387cf102e 0x140048075109a 0xc9c4dc8058800b) (w 0x1b1201fc0610b76 0xb1406e8a170426 0x16600581f705c2 0x1f4c2fa81bf0001))))))) (q (q (q (q (q (q (w 0x237c4b485d1065e 0x1a340ac84c1136e 0x1ee44fb80758fc2 0x2c20d811900b2) (w 0x1134002803f0612 0x7ac029812680b3 0x84c45a8acf020a 0xb8416280dd142e)) (q (w 0x21743ee408783ee 0x18a44ae8243084a 0x374072811f0c12 0x1f443aa8a090caa) (w 0x1d2045c9ef0faa 0x1f4c2ad808b015e 0x69c19c800108f6 0x56420d811900b2))) (q (q (w 0x11340e480870f72 0x1f6c0028309007e 0x166002803f0612 0x101c01a807900b9) (w 0x1ec04a81bf056e 0x1763be884911b6 0x1484107820d1401 0x11041b98377108a)) (q (w 0x180c306840b08aa 0x109c42884090c22 0x11344f7877b103a 0x1aec142899880eb) (w 0x90c11888bd0e36 0x20742608075023e 0x6ac153877b1002 0x151c00589f70366)))) (q (q (q (w 0x128c249867b0ab6 0x27dc0d3803508f6 0x4644b087cd00ba 0x1f8c0ac800b0836) (w 0x16441b803f00b2 0x11e1938046807f 0x15fc2c18a5b0859 0x48437885e70ca6)) (q (w 0x6ac153800506fe 0x175414485e280b3 0x80c06980a10b5e 0x17619389b312ba) (w 0x179c241847d0e3d 0x1ebc2bf8a090542 0x1e8c28d805900ba 0xa9c52c87a70e9a))) (q (q (w 0x2c3d989f70a8e 0xc3419389610f3e 0x178a02cc44d000a 0x22f42bf86bb050a) (w 0x257411882430f5e 0x6ac02c80dd023e 0x1ecc4fb8547054e 0x1e9c3a687a3008e)) (q (w 0x25843cf8a5911ca 0x1418683270606 0x1418687ad0016 0x2124023883680b3) (w 0x6bc4b087cd13ee 0xfc00580590f6a 0xc3418487a080b3 0x1f8c18387b480bb))))) (q (q (q (q (w 0x1401f805900ba 0x71c06b8178807f 0x4b41d380bd05be 0x27404b809f0522) (w 0x21a413987c10586 0xa743f085a31272 0x2c08c833f13ee 0x174040806104fe)) (q (w 0x18fc56189610f72 0xc2401f86430c82 0x128c3ed4059800a 0x1ee402c81a70002) (w 0xc2402e8ac312c2 0xfc321841b0232 0x128c0e34059800a 0xb7c06b817f02f2))) (q (q (w 0x25c04f8291025a 0x21a41398aeb0586 0xcfa03ac0811272 0x21242d18075053a) (w 0x18fc33d864313ee 0x1d602d8ba30c82 0x1d40d380ab0069 0x19ec18387b500b6)) (q (w 0x190431f80590fc6 0x106c08c803f0c86 0x20a01fc0050016 0xc9c05f40599506) (w 0x27dc3e2405b807e 0x32c345800b00b6 0x2400883270072 0x1042f14039807e)))) (q (q (q (w 0x5c4543893301a2 0x1642a380d5059a 0x6bc19c8a130042 0xc0c065868b0072) (w 0xfc0088005064e 0x4402c40398012 0x106004803f00c6 0x2c02089f70041)) (q (w 0x2401f806302b2 0xdfc04289e08083 0x20343f881b30356 0x1419c87270ed6) (w 0x1c7c53a405b93de 0x109c216815b0816 0x3744d28a9280eb 0x156c418805b00ea))) (q (q (w 0x12b424c89890056 0x20342a3803508f6 0x8402c876d0fe2 0x1040d381b30672) (w 0x2c20d811900c6 0x44325844d000a 0x56401c8009007e 0x12442cb89ec8043)) (q (w 0x2f2c3338665060e 0x1f6a015c68b07ea 0x44015800501b6 0xe40108009007e) (w 0x1843974021800a 0x8441c85bb00e2 0x25843e7402b8012 0x212c01cc9f7006b)))))) (q (q (q (q (q (w 0x23240d7800b0d9a 0xac3db830d109a 0x20e40048021000a 0x1f3a015c0210012) (w 0x129454280290bae 0x1edc005841b0232 0x2134008806b060e 0x1401587e50612)) (q (w 0x2441c80090042 0x113c17940058042 0x12a424b89888013 0x45c06181c28017) (w 0xa622789d08043 0x2dca015c57f104d 0x8426d403f8b2a 0x130420784430052))) (q (q (w 0x2bdc2e14021889e 0x113c4cd402987ce 0x7043724041881e 0x16e228843880b3) (w 0x24540fa8207069d 0x1ae26481d880c7 0xf407f840f00b5 0x127c3ae803d90e2)) (q (w 0x12a4438840f00d6 0x20dc184833a80b7 0x1a5c34083110fb6 0x15cc139829d0b8e) (w 0x186c0b9856b0ade 0x6c08a863f113a 0x16c00a86c10226 0x127c25580ff081e)))) (q (q (q (w 0x234a02dc4a9092e 0x16e02d806b81fe 0x1c6209845b086d 0x195a03ac45d1335) (w 0xc341fc87030bbe 0x3cc16640798c4a 0x20e078819480f7 0xe1a042c64516c1)) (q (w 0x18ec3f3408781a6 0x602045c66b0cce 0xc7403e80990326 0xcf40d482a280fb) (w 0x2c8204bc7030676 0x177435040998c7a 0x21ec339833b1202 0xc2404fc6250c3a))) (q (q (w 0x1c1c38e40a1862e 0x2a62e68acc814f 0x6c1a683510869 0x2ae1db801d0026) (w 0xe2056c49d016d 0xd201cc9bd0622 0xe43f28307000e 0x182c3ce87b7035e)) (q (w 0x1a2c3c080f91336 0x4420880ad150a 0x2aa01ac49d08b6 0x4421a835f1132) (w 0x4043978035081e 0xd622d849d01e6 0x3fc01a868b0041 0x86447849d01f2))))) (q (q (q (q (w 0xd61b3835f1249 0xf7c44a82a30045 0x227a011c7f50e06 0x196434681a708f6) (w 0x1fe404f8847067a 0x82a01cc62b0612 0x1043d840ad893a 0x225418a80388083)) (q (w 0x18ac53086570b0a 0x277c40a87f90ee6 0x1c40dd40399076 0x1dd416688c50402) (w 0x1e43fd884680e3 0x1d140d78251067a 0x3e407981010f2e 0x1c0c01c87df00e2))) (q (q (w 0x1fe43b983f913be 0x20ec020830d102a 0x11c3ef40399086 0x25fc311862b108e) (w 0xe423d830d0cb2 0xc3445888331086 0x22540c681648073 0xcf40f3827b00de)) (q (w 0x1c5c35b83f90682 0x21dc32d86070b0a 0x1dcc01c8829090e 0x277c2a288150ff2) (w 0xe6186883b0e06 0xa0c11681e31355 0x1dcc022829f0676 0xc342a288150ff2)))) (q (q (q (w 0x1044a888288083 0x1e5c41d81b10352 0x28a201cc039035e 0x191448740418a72) (w 0x18fc48740478c8e 0x7c43a2406f8c82 0x143cb40718402 0x2be07f80f51052)) (q (w 0x17ba05bc0710599 0x2e6172810b025e 0x2ee4ce81ed0e89 0x1d1205ec0391089) (w 0x3d405c81ed03f6 0xb8c00c8b408173 0x7ec4458744817f 0x210a065c2e103da))) (q (q (w 0x26f4056831113ee 0x211451187df0c7a 0x2b60d788470072 0x11c0f082cf0601) (w 0x1f7c49e8b9f04a2 0x1c405684f51446 0x1d1442388330f92 0x1e5c05787b10202)) (q (w 0x22b2023c0b701f2 0x1d1402380ad85c2 0x122023c0b70202 0x11c4148049800a) (w 0x239c05f4047908e 0x2be023879701d6 0x1ec43e4849d0179 0x117403a813501da))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c05780b30826 0x1d602388471066 0x224424e80bd0f61 0x14414845b086e) (w 0x2bc5c587c8815f 0x20a420980f31066 0x2be0238075000a 0x20a405bc0f312b9)) (q (w 0x11c03a80af000a 0x10e42478972808f 0x1ba03ac865086e 0x1f5c30d843506d6) (w 0x404079874509ea 0x116c207886500ea 0x20ca037c0471066 0x86023866d0042))) (q (q (w 0x1f2417080cb058d 0x1bc01088450072 0x86023805b0f62 0x2ec5ac80390f91) (w 0x1e5c17188a7058e 0x1ec40108829000a 0x2fc0384039908a 0xe407a82cb0172)) (q (w 0x143cb82e3008e 0x20cc4c380211052 0x20a40028797008e 0x40416240218042) (w 0x11e34488ba8073 0x1be2078453086d 0xffa038c4591309 0x26203ac04d009e)))) (q (q (q (w 0x113c22484cb08de 0x14450888d081e 0x24c02880750796 0xff400b809d0136) (w 0x21ea03ac04d009e 0x22842078449096e 0x1df41ff83cb000a 0xb7c188861d00ea)) (q (w 0x1342fa83fd0f02 0x24c028804f002e 0x1d7203ac09d0136 0xcc400288a10012) (w 0x541ff82df0796 0x13c00b800f009a 0x27404d809300a2 0x1792004c07505d2))) (q (q (w 0x13cc56c400f8a82 0x13c401040158406 0x13627b8020802f 0x82027c51909f9) (w 0x173401040518a4e 0x24e297802080eb 0x8204dc5190ba9 0x152c010409d8a9e)) (q (w 0x2e62a98020815f 0x8205dc5510041 0x13e401040bd842e 0x3362e780208197) (w 0x82068c3770041 0x249c01040d58436 0x37e48a802081b7 0x82071c9710041))))) (q (q (q (q (w 0x2aec01040e58ba6 0x3c636d802081cf 0x82081ca310041 0x16d401041078a92) (w 0x44e48280208213 0x8208ac5190519 0x153401040cf819e 0x4761d280208237)) (q (w 0x8208fc90b0041 0x1ffc01041218a5a 0x49e4298020824b 0x82094c8c70041) (w 0xe4c010412b919a 0x4d63618020825f 0x820a1c5191665 0x97c0104147885e))) (q (q (w 0x52e4b280208293 0x28520a7c6bd0041 0x18c01041538a32 0x86054802080c7) (w 0xd1a054c5190191 0x146405f40c98a32 0x56e28c85d8817f 0x11ec2928b270eb5)) (q (w 0xecc32f860b0e86 0x113c477872f069a 0x576004834f06a2 0x58e22e85250155) (w 0x143a7815d0eb9 0x4ec1888aa882bb 0xbe228802e8277 0xec41d981630165)))) (q (q (q (w 0x1d1c33686e5074e 0x11020b1c00902ba 0xdb4589416588a2 0xae015882a82cf) (w 0x2462052c0090149 0x242e341698012 0x5b6004876082d7 0xd420b7c0090ec9)) (q (w 0x241a941718012 0x5e6004834c82ef 0x2a3a0bdc0090fd1 0x240dd417f8012) (w 0x52600481488307 0x8fa0c3c0090c15 0x240a7418d8012 0x4c60048130829f))) (q (q (w 0xd20c7c0090975 0x16ec5b040098012 0x208a01ac01904a2 0xcf20c9c7fb0192) (w 0xc0a0cbc3150352 0xd94083419d82f6 0x41e3e2853f13c6 0x2daa0d6c52505e9)) (q (w 0x1d433f41bb81ee 0x1e4c0028824838b 0x20d20e3c9c300b6 0x41e3e28547020e) (w 0xb8c54588c10375 0x209400287930377 0x10e41aa8b4c8393 0xd6c39a85888397)))))) (q (q (q (q (q (w 0x51c5a68907078a 0x26cc29e831113ee 0x18f420d855b0b2e 0x264471853c828f) (w 0x112c07081470a4a 0x284c0f18a950396 0x65403d84130f5a 0x72408387c501e6)) (q (w 0x6ec3c9883712c2 0x51e4628b2e81c3 0xd419384950131 0x3840a3867d137a) (w 0x2660e488370c7a 0xc1c51180071509 0x12544f8864c81c3 0x38404584a70a4a))) (q (q (w 0x20dc07f867d0f5a 0x18e407086648117 0x149424a87ad13e2 0x38641b84ab094e) (w 0x4d430d863b0011 0xd54459850b09ce 0x2a5420980e10876 0x22c166814703c6)) (q (w 0x72408387c50f26 0x2643ed883712c2 0x3cc0a4408b8376 0x13d40bb406380c6) (w 0x38606a81e08133 0xeec1ad80a707e5 0x16ec041875c814f 0x41e08588d48107)))) (q (q (q (w 0x42e15982ad0149 0x1eb401ec03d0105 0x1f1437287931306 0x4d604589610392) (w 0x1eb44c189510f25 0x1f140458135038e 0x1e4a09ac9610392 0x1f143d681bb1306)) (q (w 0x4e20a3c08b12c2 0x72402d8839062e 0x1f6c0a3808b0612 0x4045ad4135826a) (w 0x2fc59882ca8273 0x195a0a3c96105c6 0xfe43158197004e 0x1f1418689df0e06))) (q (q (w 0x1d72013c08b12c2 0x50c4de830301ae 0x9c3ed81390c86 0xd0419e829f0622) (w 0x16c3d68a13061a 0x25843e2808b0392 0x25fc23d88d8832b 0x20a0ddc08b0392)) (q (w 0xb343d687db0402 0x20e40dd830d0612 0x22c3c981c9032a 0x1eb401e87da832b) (w 0x724045830d0612 0x7242288194807b 0x26f20a3c831028e 0x9c41c87db0c86))))) (q (q (q (q (w 0xcf414f831100f2 0xc340d7834113be 0x3e433e87ad0f26 0x20343f8876b01fe) (w 0x25843e2808b0392 0x922013c831028e 0x7240a3c55506ca 0x9c0cac135106a)) (q (w 0x9c3f880a0804f 0x1d407341bb8116 0x72433e81bb1072 0x39e0138135106a) (w 0x7c4070c25101c1 0x9c0e4867d0196 0x10e2073c0e70fb6 0x17445b41bb86f2))) (q (q (w 0x11ec010805b0fb6 0x724207812506f6 0x9c09a8835013a 0x8607382c90116) (w 0x277c04f80790f59 0x1f6c09c803d0106 0x8441c80a10dca 0x1f1440687f10ed6)) (q (w 0x20c401381c912c2 0x6ea010c08b032a 0xa5412c403d86fa 0xdc343827302da) (w 0x10dc21c800b08de 0x20d403a80e70392 0x1a1a005c027026a 0xe0c21d846f02de)))) (q (q (q (w 0x24c30a89890016 0xfdc01e812701ca 0x1d40e485eb080a 0x844628027013a) (w 0x2e0738135106a 0x49c2738b150599 0x2c2fb857701a2 0x6544f180e71062)) (q (w 0x9c04e807512c2 0x342005c135106a 0x67c4544037804e 0xb4c4e086870eba) (w 0x24c30a82cd02de 0x5ac2f88037024e 0x1d40e4800b056e 0x23141648027013a))) (q (q (w 0x39c09a88350042 0x2c2098b2e8017 0x1a4c07381c9118a 0x2e045864b0042) (w 0x861f183e70a39 0x185c31c863b0359 0x6c0098708804f 0xa9c0074037803a)) (q (w 0xf622d800a801f 0x2a02dc68b0015 0x127400540838d1e 0x24e22e800a8117) (w 0x2a072c4a50015 0x127c00540e7837e 0x49e346800a824b 0x2a09ac4a10015))))))) (q (q (q (q (q (q (w 0x126c005416d8946 0x6ee1fd800a832b 0x2a0dfc4c10015 0x131400541c7897e) (w 0x72e261800a8393 0x2a0e6c4010015 0x101c00541cf8806 0x74e26b800a83a3)) (q (w 0x2a0ebc45f0015 0x123c00541d988aa 0x776248800a83b7 0x2a0efc4930015) (w 0x6e400541e1897a 0x6de0db800a8373 0x2a0e0c1c10015 0x136c00541e589ca))) (q (q (w 0x7ae26f800a83cf 0x2a0f7c4dd0015 0x22c409400b89c6 0x9e01e802683f3) (w 0x6b20cbc307032d 0xc3404b41ad807a 0x7ee0458666812f 0xda0ffc1bf0cfd)) (q (w 0x53c4c9420983ba 0x208431b808b029f 0x2cac3c6420b88a2 0x8361058809000a) (w 0x3dc38480d10241 0x2024002878d01d6 0x75c106420f8416 0x2024002878d041e)))) (q (q (q (w 0x106c024420b8416 0x3e4045806e841b 0x83e045843680df 0x404079812102b9) (w 0x103c037878d041e 0x834404845101a2 0x6fc43c406f8416 0x1efc00788108243)) (q (w 0x27405c80af1032 0x3e1f383e100de 0xb8c037c0050f19 0x7340f340b9858e) (w 0xa9c05687be8417 0x22c01e81871502 0x14ec0018809081e 0x54c3324003801e))) (q (q (w 0x6fc341867f0532 0xc410863700b6 0x822001c00f0bb6 0x163c331400f826a) (w 0x20620a9c1ad004e 0x6b60018a631406 0x1992104c1bf12d1 0x6b400786390b1e)) (q (w 0xe001881914c6 0x6bc0f581250f4d 0x245c281400f834e 0x195c01b857f032a) (w 0x1a0c311863f0c82 0x23404483110666 0xe741cd8395011e 0xc40e803d081e))))) (q (q (q (q (w 0xdc0ca8936835b 0x79a106c63f0c82 0xcf2061c1eb0186 0x494484820f861a) (w 0x68414c80a50186 0x6b410686830cfe 0x23c04680891502 0x20741ce839b072a)) (q (w 0x3c20784430006 0x14ec068400f807a 0x3c088878c8343 0x21e40d0840f0886) (w 0x3440b2400f807a 0x189430e86708343 0xf941f3800f1042 0x3e40c8003103a))) (q (q (w 0x7f410380f915b5 0x37c0a4838f0712 0x18e01e806306ca 0x18a06fc53b0a66) (w 0x6540f34063815e 0x42401b41498376 0x5240e681e703b6 0x820d6c00f007a)) (q (w 0x86408853709d2 0xda0d6c1ad0c3e 0x15540f3858d03b6 0xf40a481cd06ca) (w 0x1c22007c1ad001e 0x6fc410403783ea 0x1fc41041ad8c3a 0xc03fc81d037e)))) (q (q (q (w 0xe22007c00f035a 0x78406881090012 0x2082084c1cd007a 0x187402541f58096) (w 0x15042f0404b8006 0x20741f383e10afe 0x7f4455420d8006 0xe5c15385770f7e)) (q (w 0x140c06f8a810bc2 0x2241f383e1041a 0xe6c1ca808f011a 0x20840938819073a) (w 0x7d2007c00f0096 0x1ba025c003024e 0x20240ec81ad12fa 0x37e30f80d1001e))) (q (q (w 0x4bc29d852307fd 0x140c1f383e30222 0xe541cd808d041a 0x1e341ce8089011e) (w 0x1a440078809000a 0x37c02588190006 0x22610688188097 0x29403281cf0721)) (q (w 0x34408f810f011b 0x72c046408f88b2 0x44c14b808f08b2 0x2bc06880db002e) (w 0x1be007880900de 0xe2201bc207006d 0x27406881d9039a 0x7940b481e6811b)))))) (q (q (q (q (q (w 0x17cc2fe80cd03b2 0x12e02583d307aa 0xc40ec80d10721 0x274037800f0096) (w 0x204404481cd011a 0xdc010403180de 0x202405c80310c3e 0x1fc0ec8b97001e)) (q (w 0xe018861f0006 0x28ac060824b0149 0x3e0ba827704ea 0x860f889cb0f81) (w 0x6c00e801302c5 0x4431d86390063 0xdc2d288a2806f 0x6ec0f240378c2a))) (q (q (w 0x1be00186b88097 0x1afa03fc0030121 0xc35540898006 0x23e0018ab0811b) (w 0x1ba2048c0031129 0xc0da40b98006 0x33600189e88183 0x11206fc00306fd)) (q (w 0xc03c40458006 0x25e001809680f3 0xda001c0030045 0x1ef43fd40238406) (w 0x15dc4d7882e806f 0x5cc1008275006e 0x2d7c3de838702ba 0xde3d2847b0b76)))) (q (q (q (w 0x118c0c482a50121 0x43e43d833b067a 0x422089c40f0341 0x103c0688165013a) (w 0x6540ed8ad6813b 0xd94302858d0213 0x76c427411f8aaa 0x14417412f8822)) (q (w 0x191432387a482cb 0x5d60ee87a482d3 0x151c58c80cf1055 0xc20c4c2210a7e) (w 0xda0d0c1dd026a 0x5e201bc16d03be 0x20403e83dd15a2 0x3a43d281bb0b46))) (q (q (w 0x1e20d6c5bb15e6 0x6b203cc30d13be 0x1eac57987a502da 0xc443b387ed00f2) (w 0x199a0d6c3170fb2 0x157404741b583f2 0x1843a7408f878e 0x16ec07483cf178a)) (q (w 0x6d602d81b480c3 0x199c582858f02e9 0x5d641588fb0cca 0x19a0ddc1e103cd) (w 0x73e319895d01a6 0x199458285970f49 0x181c15d41f5905a 0x5520fec57f0caa))))) (q (q (q (q (w 0x55648f80d300c2 0x7d6416863d03e9 0x1eac01bc03700c1 0x1fb43e1887b00f2) (w 0x209c30e80b30ece 0x12dc4178b8b041b 0x11dc0fa8155039e 0x17e20aac1bf033e)) (q (w 0x11bc2e0419f82d6 0x73e174882d03ea 0x220a10bc61d10f5 0x9dc3c8830d053a) (w 0x16a41ed89ab0f56 0x258410682030c66 0x18543218169105e 0x55410b83110606))) (q (q (w 0x6fc41781cf096e 0x554193868282ab 0xc3448041698c86 0x73e2bb85a1105a) (w 0x1e44106c1af041d 0xb1c2c582e30f56 0x7645cb421b859a 0x86c10081f10e9e)) (q (w 0x80c0d688268437 0x5020d6c3111366 0xcc0af874f018e 0x9dc46586d100da) (w 0xd041fc829d0112 0xc340d78703039e 0x3742c587910f56 0xc6c0d682cd1356)))) (q (q (q (w 0x1d9c3e185bf0436 0x5544b0862505d2 0x832019c169105e 0x2f64416406d80f2) (w 0x32430d40338066 0x199c23a8471060a 0x20b40fa863b114a 0xc3403087aa8113)) (q (w 0x26bc480814188f6 0xc6c00141558056 0xc34562815f8632 0x2240aa86330f56) (w 0x1d9c3f680331056 0x27a019c169105e 0x1eac415830d02be 0x1d9c3f68633019e))) (q (q (w 0xc440a587c28113 0xdc3d5820d00da 0x1fb404488270166 0xcc0b4882f0ece) (w 0x18ec0ee86668067 0xcc41681f5006f 0x22642c87d88067 0xed42d640cf8066)) (q (w 0xb8c57c41558752 0x5a6273861a82bf 0x16ac2cb80370f49 0x1e9201bc0cf105a) (w 0x19ac31c863b026a 0xde01b81ad8cca 0x9dc13a82af04b1 0x80c124824707ae)))))))) (q (q (q (q (q (w 0x33c41641cf8756 0xc2c3814037806e 0xc1898096819f 0x3a2001c309032e) (w 0x7d64ae8555048e 0x69c3d589c30001 0x1fb441588b10006 0x19641e3847b0ece)) (q (w 0xe3ec83090c56 0xd04230829d0041 0x299454d81a70122 0x7c40c287910002) (w 0x1f6453087670fda 0x17e42e880a48043 0xa7407381b7105e 0x69c19e8341062e))) (q (q (w 0x11ec3ec83090002 0x3a403e874f017e 0x7d4413857d0042 0xc0e6847b0aee) (w 0xc243158659078e 0x1f644b087c3006e 0x71c34140218066 0x45430a87a502de)) (q (w 0x155428881cf10fa 0x156c4ef88270406 0x65c1fc80cf0122 0xc0e680210f56) (w 0x1f0c5308659078e 0x15dc3b387ed12c2 0x1f64184862b006e 0xad411c40038066)))) (q (q (q (w 0x7dc17080bd0176 0x1fb4050882e8043 0x28610180f080fb 0xac03e81cd0255) (w 0x15dc01987d90142 0x20b2001c003006e 0xdc2bb8003035a 0xce0e381c48007)) (q (w 0x29201bc3130121 0x18cc3ec407d81ce 0x2ee18683090f56 0x150a05ec08b0cc5) (w 0x166038811100b2 0x1eda034c06905ce 0xe43974071824a 0x2fe44588ad1582))) (q (q (w 0x6600c803d030d 0xb8400280bf105d 0xe2034c0690f3a 0x230444587430402) (w 0x1e0c2dd80fc8073 0x7340f240bf8f0e 0xf3c5e240f1807a 0x104c1b3817081fb)) (q (w 0x4ae2098170822b 0x5be0e081b90149 0x274a090c03d0241 0x18fc0964185890e) (w 0x19c0548687139e 0x190c19383010606 0x4b60e0813680cf 0x4ca09bc0950a85))))) (q (q (q (q (w 0x434075813708b2 0x7540b8413385c6 0x2b3c09981d70476 0x43417180950a86) (w 0x4340eb8442812b 0x2560f48095034a 0x24a402c829500c9 0x4b202cc2e303d2)) (q (w 0xb5414a80a500ca 0x16604a805880cb 0x15d2086c5850121 0x66c23c404d809a) (w 0x4ce24a8910825b 0x61a09bc3551165 0x254032419b81c6 0x75c171894d1252))) (q (q (w 0x1e4524810e80cb 0xc9c0a1407992fe 0x61c08a843c8287 0x1b5a08ac08b007a) (w 0x13a42e241a5807a 0x4320d6c50710c6 0xfe432d89df0e06 0x6e607c843c821b)) (q (w 0x822097c03d025d 0x150440341c1824e 0x6dc03e41c58afe 0x73e4ef809080fb) (w 0x16c43c837903cd 0x75604586d7037e 0x54e0e681bb02a5 0x6ee0e6812703cd)))) (q (q (q (w 0x1e52065c0cb02ed 0x10444274177800a 0x7d60ca801a83cb 0x19a2104c61f0cb9) (w 0x34c21d421b8116 0xd5409940d981b2 0x15dc2cb80310a0e 0x876045821b16de)) (q (w 0x7962d281e50061 0x161430e830d00f1 0xf410e40798afa 0x2cc2748537043f) (w 0xf40b4821c8447 0x2dbc01884110a82 0x2cc10d85970116 0x88c01e819a82d3))) (q (q (w 0x163c2cf80310822 0x5a43cc8083017a 0x2ca018c0b30116 0x164c0f240bd807a) (w 0x2cc04580310f2a 0x9c059821b017a 0x1cb42f640318166 0x6a40d8808d0122)) (w 0x24041e387490f12 0x189430e86590902 0x46c0310f36 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117522257818525302825),(1,17181605972),(2,696345),(3,508939745993400345),(4,128657491927237),(5,1153043564894748832),(6,396351403905458196),(7,594282551679184483799188873365),(8,16980598910),(9,128657491853445),(10,15772459204),(11,15369789542),(12,120960574963859),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(16,16174620774),(17,16980599013),(18,25390246427773483714945030),(19,16980598997),(20,311994743918519630106273644550),(21,8855464092652247294036),(23,8560320691627177083032),(24,139098422501400),(25,9445881521099398406246),(26,137453584736419),(27,2150158270166174260042788589666310),(28,117110337667100),(29,563005484933161020),(30,1777877),(31,129208187396260),(32,1031444174589952163),(33,24483551959483569500528649),(34,2535551290036503357078804080230406),(35,1148557009375559900),(36,14228119637),(37,9445818454210262966432),(38,9224444023324234039398),(39,1053967672365301863),(40,131406874599526),(44,2080921),(45,17249067261),(46,102265051390013),(47,140200283406502),(48,990908478804697172),(49,15369674854),(50,153),(51,77077876279852940481675367),(52,17047036030),(53,14765695133),(54,314474552636889109992757731334),(55,1751925545827958790),(56,1144035815682195484),(58,140203907735654),(60,314474552932194654903769210886),(61,14295531667),(62,11678261405),(63,1823983139865886726),(65,17249050865),(66,8670951602178003009682),(67,129205166842003),(68,954865383973421140),(69,16980353237),(70,45943866888591899489443864),(71,33854018617341321618866242),(72,262470491963644309505084358662),(73,14564368537),(74,1302681),(75,37783101169427679793094662),(76,125909316288644),(77,1080995317913337959),(78,16174981222),(79,4686036000755170132028),(80,15839567974),(81,11342741652),(82,11678236816),(83,378346903550689284),(84,131957435752551),(85,8634067138275356352716),(86,1384611),(87,15638241382),(88,66498742336044955194589225),(89,14228119576),(91,15369674899),(92,33851730937316415532826630),(93,1031440871289684029),(95,7858997604461138116632),(96,28714275882353851172585478),(97,1153043565163249809),(100,125359560679527),(101,124804368728166),(102,1783450743420952582),(103,68725584125981),(104,1630310),(106,11208515686),(108,990909029164474515),(109,15369289830),(111,1765436344911470598),(112,1017916331130118246),(113,137453047668838),(114,16980353181),(115,10805813393),(116,89070979162196),(118,990910679572750483),(120,1153054010523689120),(126,990894732896010387),(129,129757741686886),(131,1148520721665958035),(132,1144042963045359742),(133,11879653534),(134,20771236185310196051184892922088890374),(135,1416267480898418142244565332915862368057368582),(137,14899912806),(138,139102516428948),(141,14094114918),(142,132506923262054),(143,1144046811872927870),(144,17114505414),(146,14832803997),(147,17249067249),(148,137454323122278),(149,117112149655684),(150,75566055071195379098968215),(151,15369724117),(152,132502493888670),(153,1139531116745236676),(154,16980353229),(155,108308808376356),(156,1745029),(157,139100770787355),(158,66498742336053757865033852),(159,9335047913925221113884),(160,7822261729108886716477),(161,9408965480314326663271),(163,16175112405),(164,9445818455309774659789),(165,12752068710),(167,1126020867618938982),(169,77380587593326035186917586),(170,1135039063399366875),(173,1144045712696500327),(174,89070240825369),(175,14228332628),(177,1139499775965560959),(178,139652204838937),(179,71334482607099954548801669),(181,16174686366),(182,14832738461),(183,11678261401),(184,116009349562500),(186,1139548158906204244),(187,125354526933077),(188,108312768168068),(189,986391133604241540),(191,8117540287063797284996),(193,8117526748223207784580),(194,4612082381927867457556),(195,990910679573217442),(196,116555279663145),(197,1085495068914720932),(198,8892159401528294408350),(199,108312969625746),(200,10470236188),(201,1148543263399436391),(202,14832804045),(203,3959676957),(206,9224358429639325270148),(207,9445818464107209818270),(208,139103926198399),(210,14765695172),(214,906210194015879852349821845550),(218,1148557009978294300),(219,10805829789),(220,990910679573102745),(221,1148550411030593752),(222,1135033010379792408),(223,2089183),(224,17114734827),(226,563012082606833724),(227,17114587355),(228,17114587295),(229,1826975),(230,1974481),(231,20771236180361458430016390423505928198),(232,16174948497),(233,14564335777),(234,140204712853717),(235,1777817),(236,217),(237,14832853205),(238,16980353243),(239,14832853149),(240,1827035),(243,1153043565163249872),(244,1556633),(245,1153043565163249824),(247,999920078052524192),(250,1053963823471042707),(252,139103052660764),(253,140754468946133),(254,4612194980716792324132),(255,140754603163886),(258,1085493414882017413),(260,60480052568134),(261,1153054010657964248),(262,68723637723161),(263,68723637747741),(264,62126433738769),(267,69827377741886),(269,139105000063189),(271,76473782421998696674402402),(282,959355791273533464),(286,1139548159443943587),(290,10200875032),(292,132506722279620),(351,7527127368817571987480),(375,1022435876964696212),(423,109412279795844),(429,1459212463857246212),(439,1062975421309165701),(451,15772115098),(464,1153054011731583121),(471,972894631258988677),(481,468429892825489444),(487,990912327095394452),(492,1080989266169692265),(505,184723389906960),(508,32988100534289),(599,12751937683),(655,139103590645947),(670,139104060407995),(709,102814874509396),(733,12550693021),(735,69827176489007),(738,13503584176538450182190),(767,1026913634041495580),(770,15369732309),(793,125906632024148),(807,140754468692181),(823,563012082607030332),(829,1135035763589218428),(876,1384601),(879,3252519),(881,69826572050464),(887,3219773),(888,3219781),(897,68725584134173),(912,88859885123836129285840904),(915,3837377657284981891077),(921,1026909785281298532),(929,729668911339962396),(931,729666712316706840),(935,954852191243370580),(941,1134996176338190460),(943,959352490993614876),(978,1053962173800874068),(980,1053962173263609884),(990,8043735291421103841364),(1017,8855464068462991482920),(1021,17114292394),(1035,62126568210473),(1067,8707723493135885754508),(1068,8389492795),(1080,14295531677),(1083,68727664713757),(1087,122060287942806),(1093,14295695507),(1107,12349284499),(1109,1062975421309165732),(1110,12349415587),(1112,62126433837088),(1115,68725651243067),(1120,1507491),(1122,1335444),(1125,129754922877091),(1129,14765695124),(1131,15905824827),(1132,120960776315028),(1138,16778748079),(1141,129757943210147),(1146,137454323122339),(1149,1157564206683127892),(1152,69827377856572),(1153,1148548761561579707),(1155,59380540940324),(1158,990910679573217485),(1165,563017031214735420),(1167,121506639339669),(1168,981870491076845714),(1169,7010605014608906477714),(1176,1044961022799282309),(1192,1745049),(1194,486445941273698372),(1198,1876116),(1200,169),(1206,32438814507037),(1215,69827377725500),(1217,563012078579982361),(1228,12396720984770830794768),(1241,15772139707),(1245,12752191647),(1246,137451705688227),(1249,1286297),(1252,1031417784297619619),(1254,131956697014313),(1263,68726658211900),(1285,887266307975430180),(1286,1053967671761666148),(1287,69826572509243),(1292,101855726990728045499826180),(1293,1053962173263577112),(1296,138002401026172),(1297,69822948024345),(1303,68725181472797),(1312,12349284485),(1315,486445941138989091),(1316,69823015280681),(1328,32989308641321),(1330,32989308510233),(1349,1253524),(1352,1157550457016418404),(1357,32988100501521),(1359,1080992568060772464),(1363,11007107220),(1364,139100973129882),(1366,628911625031406149845175746576),(1378,572025879736934462),(1383,12349391007),(1387,1144042962843959422),(1391,101166412406917),(1401,120409275457693),(1406,15369674909),(1411,4612194982366663966756),(1412,14295523485),(1419,6494019602855209246818),(1423,10805035056),(1463,139104999932109),(1477,1384596),(1481,1080956830375624816),(1483,14899937427),(1487,1876152),(1491,138550881255464),(1500,470448648770826581074912641032),(1506,8117549279965843980435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478410 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e544ae88cb0469 0x2cc3a4878900f2 0x9142bb80310f36 0xcf414e83170f0e) (w 0x1e6c480808d0682 0xc6404f40798062 0x19d2046c6250b7e 0x59a04fc61d0182)) (q (w 0x1d1c0c083af03a6 0x16ec1e78bc50102 0xc5c3c380bf057e 0x1e43c1809f0622) (w 0x240423d8577011a 0x2cc3a487890cb2 0x1e6018879b0c4a 0x49409c80fd0305))) (q (q (w 0x1e1c05f87830b76 0x1e6c0598309061a 0x24c2018c0790062 0x286a03cc207015e) (w 0x812040c1dd026a 0x5ec04d80a500e6 0x190c181890302a2 0x16c018879c80e7)) (q (w 0x2042b481fe813f 0x443ce86650cce 0x54a040c09f0062 0x6ea04fc08b081e) (w 0x20ba05ec1dd038e 0x2fe02d88fb0b6e 0x7a060c88b1725 0xb1a00fc8ad114e)))) (q (q (q (w 0x306170882b0182 0x30207ec0051055 0x7a060c799000a 0x7e06082e715be) (w 0x1e62060c63d0601 0x9d207ec0fd00ca 0x19241ea83d704a2 0x185c21a81870156)) (q (w 0x5460f8818e8157 0x1d1a0a9c2010255 0x6c009816782ba 0x23140a982cc82d3) (w 0x4e401a812a82a7 0x10c411e41838c2e 0x54c21d418f8822 0x5de0bb882682a7))) (q (q (w 0x66e10185a70a29 0x5cc0a2816b10ad 0x5a20b9c3871366 0x7c3e54169803a) (w 0x1e6c002882c8353 0x594092806a8363 0x4342448aac8377 0x43618688050efe)) (q (w 0x4220e9c11f02c9 0x1f9406e88d31366 0x277c0868a65001a 0xc440b281d31082) (w 0xa7c54d8703041a 0x6ec3db830d0682 0x26f2006c0690f9e 0x6940c380090c8e))))) (q (q (q (q (w 0x29943f289b30212 0x103c42089df021a 0x594006844b023e 0x2a6c381820d0622) (w 0x1edc1868341053e 0x3603487cf0376 0x20c084c01103f5 0x360b2800d109a)) (q (w 0x140d78071105d 0x1060f9804080e3 0x1c4417806b0f6d 0x360068005035e) (w 0x1e0a035c2510e85 0x8d2038c00500ca 0x3e4079810102ba 0x1c401c87aa8203))) (q (q (w 0x15741ad81ac821b 0x18c2e287af0732 0x1c6439080551332 0x1bc37886df0e7e) (w 0x2a6c06f80cd00fe 0xc5c18a82e30f06 0x1d34458833b14c2 0xa9c2a380710f56)) (q (w 0x1eac18b875e80ab 0x1d7c3d5406f80e2 0x1e8402a830900e2 0x44c3d5407f821a) (w 0x187433a84b700e2 0x1bc3d0807f0c62 0x1e8408680550612 0x37c4a8878280ab)))) (q (q (q (w 0x1be03887ab0e9a 0x1c43d585b90ebd 0x2aa44de817a80ff 0x1fc037833f0622) (w 0x15dc2cb87a90bc6 0x1eac09c853d16de 0x7e43da863d00e2 0x1c43da830f0dde)) (q (w 0x15417482a70a8e 0x32c070406f8f66 0x4e416180f30202 0x7f41e1802480ff) (w 0x151c2bf8a47160e 0x4fc131853c804b 0x1bc19d83110182 0x1fc16682a70f6a))) (q (q (w 0x1eac3d98055021a 0x943d7406f80e2 0x8cc063806f12ba 0xb3446281e30e86) (w 0xa9c02a813900fe 0x1c43d5874d0a8e 0x1e7a02ac7b3021a 0x156086805505c2)) (q (w 0x154038809d0f55 0x1cc06b892080ab 0x23944de83030286 0x402037c9b30c86) (w 0x257403887ab09ea 0x85c231808e80e7 0x1fe48086250ce6 0x1eac03982031155)))))) (q (q (q (q (q (w 0x191c47a407380e2 0x257408088590f42 0x16543d484110aee 0x1ed403887ab0b52) (w 0x1eda039c0730b4e 0x1542748537043e 0x1c43d580730f5e 0x23e038863d036a)) (q (w 0x1eca060c617031d 0x19ac3d08083141e 0x1d7c0fc80550a7a 0x32e32580710f56) (w 0x1ecc0478a0f0f41 0x192c3af80cb0b42 0x23e02a80710f56 0x189432a847b0349))) (q (q (w 0x13a429b850706aa 0x1ed403987af00aa 0x32e03887ab011e 0x94406587fb0f6d) (w 0x78c3d082cd0202 0x1ebc02a890710b2 0x1eac04787b500e6 0x10440c140cb80e2)) (q (w 0x48206fc193019b 0x2984014820906e6 0x1e8402e8a9b14ca 0x1d344b0879f01be) (w 0x15fc03887ab00aa 0x1cc3d780cb0afa 0xa63db808f0f6a 0x176038840f0f55)))) (q (q (q (w 0xc2418b810f12fd 0x15f430f87a30e9a 0x1cc3d780cb0b0a 0xa402a86250b7e) (w 0x1e7c04787b50f06 0x248a039c19112c2 0x110c5cb82d100d6 0x187c33a84b7007a)) (q (w 0xa402a86250072 0x64404787b50f06 0x1cc3d0813900ba 0xd202ac0710f56) (w 0x10dc0c382c30156 0x1eac01c87a9032a 0x26f40c3403980e2 0x1eac01c864703b6))) (q (q (w 0xc444d9803d00e2 0x17403987a100aa 0x6443c180290cda 0xa604780710f56) (w 0x22da01cc03d03a9 0x255407140558616 0x1044099818706aa 0x2dbc2bb859715ae)) (q (w 0xf404580270cd2 0x17603487cf0a8a 0x78c06380250465 0x2c24438813902ce) (w 0x17442689830052 0xa9c20d85450efe 0x3442580690f9e 0x1e72012c0590f3a))))) (q (q (q (q (w 0x94417800500b2 0x22c30240259082 0x1e740128005105e 0x2bf4417405d80b2) (w 0xa4012879d000a 0x260c425402580b2 0x9402c879d001a 0x1a43e7805d109a)) (q (w 0x86412589c8801b 0x1660928028804b 0x102019c0330019 0xa2020c365025e) (w 0xe4001405d81fe 0x75c04040398106 0x2f401cc039000a 0x5c401c844080d3))) (q (q (w 0x4c00e801b069e 0x4e0df81c100d2 0x11a00dc0050f85 0x4e2d08013026a) (w 0x7629b853f0f8d 0xa01cc049104d 0x20c009800d0092 0x4c01e809e8027)) (q (w 0x4940d840138106 0x1240c4404781ca 0x34408d802e80d3 0x14cc1108069081e) (w 0x20f2017c00d0a7e 0x15140178039013a 0xbe006853f0a8e 0x4944bf830d0051)))) (q (q (q (w 0x7840f7406988f6 0x1c60c0802880d7 0x32039c1bf0019 0xc440ce4083824e) (w 0x185403f83690f4a 0xfc32c82490316 0x155447582030a22 0x1fb407e84ff0176)) (q (w 0x9ba03fc61d0c4a 0x844d985f702b6 0xc4414e855903ee 0x1b410683410f86) (w 0x194c0308029035e 0x343f6876708f6 0x5b40b981688043 0x1962036c06103be))) (q (q (w 0xa418686570042 0x209c059811900da 0x3431281cd00fe 0x4c4168003024e) (w 0x50432a402181fa 0x189401085770cae 0x49c0068013105a 0xcea010c0fd0006)) (q (w 0x2340d981ab0172 0xc5c3f68767067a 0x1a442ed87d90612 0x2cc001866d0c96) (w 0x11ec05981190162 0xc5c31883090cb2 0xa9c47d406d8fb2 0xa046c33b00ff))))))) (q (q (q (q (q (q (w 0x4f2047c82d11f6 0x23c1538047163e 0x1f6418b83070052 0xc04682210232) (w 0x11e41687d9062e 0x11c046c9610f85 0x57c018404785d2 0x21c0d04047808e)) (q (w 0x11c3ec851f12ba 0x9540424087905a 0x147c31981a103ba 0x20b402387d9010e) (w 0xeec1df850c810b 0x20b403f8002810f 0xcfc09d816080ff 0x3742c58029035e))) (q (q (w 0xf0404381e3059a 0x21e2c085e7077a 0xc4418d80431771 0xa40d7833f0dc6) (w 0x21c16680dd0b16 0x2cc03f863d02ea 0x19b40178085104e 0x10e41680470fb2)) (q (w 0x29c1f98a190a15 0x8cc0b18057018e 0x10c0f1820103e2 0x21c39387ed0ece) (w 0x2cc03f863d02ea 0x19b40178085104e 0x10e41680470fb2 0x19a40d082550099)))) (q (q (q (w 0x17942bb85af017e 0x1fc0ba80430bce 0x18f4336802f0006 0x23441680470fb2) (w 0x176c010806c805f 0x192c33680030d22 0xc0418021805e 0x10e193800c805f)) (q (w 0x5b403040478042 0x34c033805e809b 0xc0c5c582e10296 0x1c3e140578c86) (w 0x34014830d00ae 0x1ef202bc0fd0042 0xc0402b8af3009a 0x840068643008e))) (q (q (w 0x11e017802b0112 0x34026c05b0005 0x11e023882d0042 0x1d3a02bcacf0215) (w 0xc9c08389bd1482 0xb8c42c87d90c86 0x84006882d0056 0x13401780470f22)) (q (w 0x40a015c021001a 0x19043d287d911ae 0xac011882d0c7e 0xbe010800d0c86) (w 0x105c06d80d50e9d 0x5c03c802f0c36 0x3c00040178056 0x25844ae87c301d2))))) (q (q (q (q (w 0x195c2bb82031386 0x1f64315865908f6 0xda007c02b0176 0x33c04b8211032e) (w 0x15ec2c1800f0052 0x3f43f687670cae 0x1f64315802b0176 0xc093805b105a)) (q (w 0x1ba001c021001a 0x18cc5cf832705c2 0x5c0158021001a 0x16c00640038006) (w 0x5e2538b6e801f 0x110a010c1db02d1 0x32015c1170396 0x6540b4402f838e))) (q (q (w 0x11e03e8028806f 0xa026c0930371 0x7c1ec40498092 0x17e095817e80b7) (w 0x62012c1f30049 0x114443f40198826 0x19e321800c80c3 0x32036c63f0019)) (q (w 0x1d4006406f8c82 0x1e62e4800c80eb 0x3203ec32f0019 0xcac006407f865a) (w 0x21e194800c810b 0x32044c1c90019 0x1a04006408d8d0a 0x24e341800c811f)))) (q (q (q (w 0x3204bc67f0019 0x514014400d8d0e 0x29e0a68028813f 0xa2055c0f50051) (w 0x3ec01440b181de 0x1de03b80288167 0xa205cc1df0051 0x39c01440bb82da)) (q (w 0x2fe0db8028817b 0x70a014c17d0051 0x16440cf40c782b2 0x19c021800c8197) (w 0xd40538304801b 0x2a418040a784a2 0x23a006c043001a 0x1dc01440a98086))) (q (q (w 0x18603980608053 0x25a067c1a30259 0x14001409780e6 0x2a06ac03101a3) (w 0x27402d40db80e6 0x20fc02485410a6e 0x17402c88d280b7 0xb24456810081bf)) (q (w 0x8840248ba701c3 0x39e4de810081cb 0x2884074c1951219 0x7d2077c03d0c2e) (w 0x26cc3ad805f02f6 0x3bc09c8303137a 0x16446c40f3807a 0xc4407940f580ba)))))) (q (q (q (q (q (w 0x6bc511833f0fc6 0x3ee01e82a701ea 0xb3421c81e3026d 0x247c035803481fb) (w 0xc1405a80fd0202 0x324052816b162e 0x3bc30d88e50056 0x13a406f8a230fc6)) (q (w 0x21240e6840f013a 0x1243cd803d01f6 0x16c07287cd107e 0x53a01ac04912a2) (w 0x15dc15385e30b6e 0x9c10d89cd107a 0x12401e80130116 0x744aa40138f8e))) (q (q (w 0x30421a835501c6 0xf400988d90202 0x9c10d85770116 0xb32009c0350092) (w 0x40200ec11503da 0x4c024801d015a 0x9341804013806a 0x9e1d080a4803b)) (q (w 0x5da01ac09f0605 0x5da02dc0ab00ba 0x20fc4628a8b022a 0x2834007864e80bb) (w 0x4400b861b09f6 0x20fc00981010182 0xb8c460401780ba 0x5dc07b80eb0e66)))) (q (q (q (w 0x7200bc05d002e 0xd200ec067010e 0x1cca01ac067010a 0x10c52089bd095e) (w 0xe40bb806705c6 0x1ae0f4817680bb 0x1f1a043ca2f0005 0xc4404385ff102e)) (q (w 0x1743ee830900d6 0x9a02ec177002e 0xcc0478a0d010a 0x20c0338075023a) (w 0x7440eb80da804f 0x1fc052808302de 0x17441e809503d2 0x2544019c1770072))) (q (q (w 0x15602a80168073 0x20f40398a910415 0x15423d80071446 0xcc01e830d0f8e) (w 0x15601c8795002e 0x11ec2bb88cb030d 0x17606686590cae 0x23944de804f004d)) (q (w 0x17431186250c36 0x20f4188829d1366 0xf4003820d0682 0x5c0d7830d0f8e) (w 0x1f7406680390f2a 0x62003c03300aa 0xb34100816700b2 0xcc003805b118a))))) (q (q (q (q (w 0x41409140078072 0x15c11b805305ba 0x4043ca8213035e 0xb8405180dd01f2) (w 0x5e00381f70066 0x7dc00b805b0599 0x1fc16c4007800e 0x660158130802f)) (q (w 0x186c0478079009d 0xae02189b2804f 0x292019c11100c1 0x29a01cc01d006a) (w 0x19c054404f80ce 0x15606f800280a7 0x2e405d802b02d1 0x6c42bf88590f0e))) (q (q (w 0xae002841b0102 0x34c02bc0b302cd 0x19c053802900e2 0xe403b80bd0056) (w 0x6c42bf88590f0e 0xae20d80050102 0x1660368079012d 0x20c05c80bb02d2)) (q (w 0x16e002802b0f32 0x1c4069802d02cd 0x1dc0e88029018a 0x29c01a803902d6) (w 0x112016c00100ce 0xcf41a08315054a 0x9e400e87870612 0x69c05f80bd014a)))) (q (q (q (w 0xac3cc805b005a 0x2043c487490362 0x19402a841b000a 0x2043cd402b800e) (w 0xd600781fa805b 0xd201cc00500a9 0x6a008c7cd0022 0x194015878501be)) (q (w 0x32c1d081688057 0x7ac06180c6806b 0x5a403781db019e 0x103c01e814900b2) (w 0xf72022c07300c2 0x1e40b480090b46 0x31c01780b5006a 0xd607881cd0332))) (q (q (w 0xb418684870cdd 0x188c43b4055800a 0x69c10783110126 0x20c03981d90016) (w 0x1543cc802d039a 0x1403280070056 0x122401d400b8006 0x1f443aa80908077)) (q (w 0xce019800a80b3 0x33403a89bd004d 0x9e033804300a6 0xbe01780370069) (w 0xbc0a4802103cd 0x5a2010c03d039a 0x246a017c06f00da 0xde3c380358c56)))))))) (q (q (q (q (q (q (w 0xc0c4de80d90e8d 0x10c1aa847b0272 0xdc0e2865b00ce 0x1c186857f1306) (w 0x298438181ce806f 0xec3c383f9032e 0x1e243a48799004e 0xb7a013c007061a)) (q (w 0x186c06b809b00a2 0x26cc00e89bd02ba 0x14c09c80cd0606 0xd0200ec0670086) (w 0x242028c1af061a 0x195c18a857d0e06 0x18ac186803b067a 0x14414f82a500a7))) (q (q (w 0x1ff43bb801d0fc2 0x31a028c1af000e 0xf40ca804b0742 0x23c046802f0112) (w 0xbe019800b0056 0xc4401780790041 0x9c0d78051067a 0xcc015830d006e)) (q (w 0x78c50540218016 0x1ec27381950876 0x5ec30d8a9f0202 0x26cc18189bd02ba) (w 0x1f840338139019a 0xa7c152831100a6 0x15141868341067a 0x1e640d787770ffa)))) (q (q (q (w 0x1c01b80210106 0x8600580330056 0xa9c0d7896d0fc5 0x4242ed801d004f) (w 0xbc0228848805f 0xb4005802b0212 0x3ca017c0330042 0x20c42480270086)) (q (w 0x2c015802f001e 0x2e0198021005a 0x176c00e80350f71 0x3c02281a8801f) (w 0x1943c2801b000e 0x3e005802b061a 0xc440a980e70f71 0xd54311862b08f6))) (q (q (w 0x71448d865b067a 0x3c04181a90fe6 0xac0d78007061a 0x2c03287850036) (w 0x1943c2801b0022 0x85400b400b8016 0x4603e89ba801f 0xa200bc6d90015)) (q (w 0x286c02780bb02ae 0x2c40aa856d0e8e 0x2e2c13b826d0166 0x29402a804700ee) (w 0xb84008800f0216 0x1c00585db03ee 0x5e00b8003000a 0xb84008800f0319))))) (q (q (q (q (w 0x2c00b801f03ee 0x1436c8080801f 0x16005800f0006 0x1400582e101c1) (w 0x2e0588056800b 0xb32007c1010599 0x1e12008c04f0016 0x1200bc7c312a2)) (q (w 0x7dc00c40138026 0x660d4803d081e 0xa7418b805d0f71 0x143128341067a) (w 0x1e1407a81af061a 0x6e01e80130032 0x6400d8119002d 0x4e402f40178836))) (q (q (w 0x240418680f48033 0x5c00380130afe 0x2a9a00bc005007a 0x3e402680ed02a2) (w 0xa7446580588037 0x29241a0831b0aee 0x277c01d87031536 0x288c0d7820d1202)) (q (w 0xc40038019061a 0x1a400b8013000a 0x6a003c0050026 0x14009800700d2) (w 0x12401e80f5007a 0x1e0318005800a 0x12009c3650009 0x145c00240178b3a)))) (q (q (q (w 0x6e2d480048033 0x1200ec3690009 0x1454002401f8aaa 0x9e4ae80048043) (w 0x12014c8eb0009 0xfc002402b837a 0xce0578004805f 0x1201ac0a10009)) (q (w 0x8c0024037825e 0x5600a80048047 0x1201dc36f0009 0x169c002403f8406) (w 0x9601280048087 0x12022c19b0009 0x2dc00240418082 0x12e0a380048093))) (q (q (w 0x12026c1290009 0x6c01040058132 0x2312004c00902d2 0x12433481790866) (w 0xec02280430046 0x80400c40218086 0x1c06a401d803a 0x1bc20a804c800f)) (q (w 0xbc01a801b02d2 0x1940038033007e 0x6400e8178800f 0xfc00b801f0052) (w 0x12409c8004802f 0x12c06a40058042 0x6e01c80308033 0x1f8401388cb0201)))))) (q (q (q (w 0xcf414e8577062e 0x189418683410cae 0x3a00ec0051092 0xa9c3dc85771196) (w 0xd0418b8657053a 0x25843128ac5061a 0x3440d7801d007e 0x1c00c801b0062)) (q (w 0x334074867a801f 0x543f18037007a 0x740078013141e 0xc406881af000a) (w 0x16003801b0032 0x5408082ef0011 0x4c01b803d0082 0x3740134009807e))) (q (q (w 0x192c0158003030a 0x94023400f81a2 0x1e14005847b0002 0x18ac4b082cd0cb2) (w 0x3c000c0110f0e 0x192c0158005007e 0x344016800901a2 0x14000400b8012)) (q (w 0x344040802b005a 0x5a000c03f0012 0x188c3c3800d172e 0x42438659145e) (w 0x1400180730896 0x2c040802b005a 0x194003800901a2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h48 h58 h60 h64 h86 h90 h91 h94 h100 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478410 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4099,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u90 (R u86 Z907 86) 90),(R u100 Z2054 100),(R u57 Z2920 57)⟩,⟨(R u86 Z293 86),(R u7 Z1145 7),Z2339,(R Z3259 u123 123)⟩,⟨(R u90 Z486 90),(R (R Z1495 u89 89) u94 94),Z2547,Z3613⟩,⟨(R Z704 u94 94),(R u100 Z1854 100),Z2765,Z3938⟩⟩,⟨⟨⟨Z35,Z4130,Z35,Z35⟩,Z970,Z2126,(R u57 Z3010 57)⟩,⟨(R u71 Z331 71),Z1189,Z2369,Z3322⟩,⟨Z564,(R Z1579 u27 27),(R Z2618 u179 179),Z3742⟩,⟨(R u71 Z748 71),(R u37 Z1885 37),(R u86 Z2794 86),Z3964⟩⟩,⟨⟨⟨Z88,Z4157,Z88,Z88⟩,Z1023,(R (R u107 Z2217 107) u123 123),(R u121 Z3143 121)⟩,⟨(R u71 Z368 71),(R (R Z1256 u26 26) u27 27),(R u107 Z2414 107),Z3388⟩,⟨(R Z625 u5 5),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u60 Z2658 60),Z3825⟩,⟨Z802,(R u37 Z1909 37),Z2829,Z3989⟩⟩,⟨⟨Z181,(R u86 Z1108 86),Z2276,Z3198⟩,⟨Z451,(R u91 (R u90 Z1422 90) 91),Z2485,Z3506⟩,⟨(R Z674 u142 142),(R u100 Z1750 100),(R u37 Z2710 37),Z3918⟩,⟨(R Z859 u89 89),(R u37 (R u7 Z1962 7) 37),(R (R Z2880 u64 64) u184 184),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4114,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,Z2064,(R u57 Z2924 57)⟩,⟨(R u7 Z306 7),(R u71 Z1158 71),Z2349,Z3292⟩,⟨(R (R Z519 u27 27) u43 43),(R u32 Z1504 32),(R (R Z2563 u58 58) u178 178),Z3645⟩,⟨(R u7 Z714 7),(R u100 Z1865 100),(R Z2777 u22 22),Z3946⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,(R (R Z2141 u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u7 Z335 7),(R u32 Z1202 32),Z2373,Z3327⟩,⟨(R (R Z571 u28 28) u140 140),Z1594,(R Z2641 u123 123),Z3754⟩,⟨(R u32 Z761 32),(R u101 Z1891 101),(R u86 Z2798 86),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4163,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1047 u5 5) u22 22),(R (R u107 Z2222 107) u123 123),Z3155⟩,⟨(R u1 Z398 1),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u107 Z2427 107),Z3425⟩,⟨Z631,(R u37 (R u1 Z1677 1) 37),Z2674,Z3895⟩,⟨(R Z810 u96 96),(R u37 Z1914 37),Z2834,Z3994⟩⟩,⟨⟨(R u100 Z187 100),(R u86 Z1115 86),(R u37 Z2291 37),(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z465 u26 26),Z1447,(R u57 Z2490 57),Z3545⟩,⟨Z679,(R u100 Z1754 100),(R u101 Z2729 101),Z3922⟩,⟨(R (R Z889 u22 22) u26 26),(R u101 (R u71 Z1988 71) 101),Z2896,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z943 u27 27),(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1169 71),Z2358,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u107 (R u91 Z529 91) 107),Z1553,(R Z2589 u122 122),Z3665⟩,⟨(R u7 Z723 7),(R u100 Z1869 100),(R u86 Z2783 86),Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4147 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z995 u28 28) u148 148),Z2150,(R u57 Z3118 57)⟩,⟨(R u7 Z342 7),Z1215,Z2378,Z3359⟩,⟨Z594,(R Z1603 u96 96),(R Z2646 u123 123),Z3810⟩,⟨(R u32 Z772 32),(R u101 Z1898 101),Z2807,Z3975⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u86 Z1054 86),(R u107 (R u100 Z2251 100) 107),Z3168⟩,⟨(R u65 Z415 65),(R u91 Z1373 91),Z2473,Z3446⟩,⟨Z641,(R u101 (R u65 Z1703 65) 101),Z2680,Z3899⟩,⟨(R u1 Z825 1),(R u101 Z1934 101),Z2841,Z4051⟩⟩,⟨⟨Z284,(R u86 Z1125 86),(R u101 Z2307 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z473,(R Z1470 u157 157),(R u121 Z2516 121),Z3557⟩,⟨Z685,Z1763,(R u101 Z2742 101),Z3928⟩,⟨(R u90 (R u86 Z895 86) 90),Z2011,Z2905,(R Z4089 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z954 91),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨(R u71 Z322 71),(R u71 Z1175 71),Z2365,Z3317⟩,⟨Z546,(R u32 Z1562 32),Z2594,Z3689⟩,⟨(R u71 Z740 71),(R u37 Z1876 37),Z2790,Z3956⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1018,(R Z2167 u122 122),(R u121 Z3136 121)⟩,⟨(R u71 Z364 71),Z1227,Z2398,Z3382⟩,⟨Z598,(R u32 Z1620 32),Z2651,Z3817⟩,⟨Z791,Z1905,Z2815,Z3983⟩⟩,⟨⟨(R Z163 u36 36),(R Z1075 u69 69),(R u107 (R u100 Z2258 100) 107),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z431 65),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2480,Z3489⟩,⟨Z652,Z1732,(R u100 Z2692 100),Z3911⟩,⟨(R u65 Z847 65),(R u101 Z1939 101),Z2858,Z4056⟩⟩,⟨⟨Z288,Z1129,Z2325,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u90 Z482 90),Z1487,(R u121 Z2529 121),Z3604⟩,⟨(R Z699 u94 94),(R u100 Z1845 100),Z2754,Z3932⟩,⟨(R u86 Z902 86),(R u100 Z2050 100),Z2909,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 (R u86 Z908 86) 90),(R u100 Z2055 100),(R u57 Z2921 57)⟩,⟨(R Z295 u69 69),(R u7 Z1146 7),Z2346,(R Z3260 u123 123)⟩,⟨Z488,(R (R Z1496 u89 89) u94 94),Z2551,Z3632⟩,⟨Z705,(R u100 Z1855 100),Z2767,Z3939⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,Z2135,Z3105⟩,⟨(R u71 Z332 71),(R u32 Z1191 32),Z2370,Z3324⟩,⟨(R (R Z567 u28 28) u140 140),(R u91 Z1590 91),(R Z2619 u179 179),Z3746⟩,⟨(R u71 Z749 71),(R u37 (R Z1888 u5 5) 37),(R u86 Z2795 86),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,(R (R u107 Z2219 107) u123 123),(R u121 Z3144 121)⟩,⟨(R u71 Z369 71),(R u90 Z1328 90),(R u107 Z2415 107),Z3390⟩,⟨Z626,Z1659,Z2660,Z3854⟩,⟨(R Z805 u96 96),(R u37 Z1910 37),Z2830,Z3990⟩⟩,⟨⟨Z184,(R u86 Z1109 86),(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨Z453,(R u91 (R u90 Z1423 90) 91),Z2486,Z3519⟩,⟨(R Z675 u142 142),(R u100 Z1751 100),(R u37 Z2712 37),Z3919⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),(R (R Z2881 u64 64) u184 184),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4115,(R u1 Z16 1),(R u1 Z16 1)⟩,Z918,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨(R u7 Z311 7),(R u71 Z1161 71),(R Z2351 u48 48),Z3293⟩,⟨(R u91 Z522 91),Z1510,(R (R Z2565 u58 58) u178 178),Z3651⟩,⟨(R u7 Z716 7),(R u100 Z1866 100),(R Z2778 u22 22),Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z991 u28 28) u148 148),(R (R Z2142 u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u7 Z339 7),(R Z1205 u22 22),Z2374,Z3328⟩,⟨(R (R Z572 u28 28) u140 140),Z1595,(R Z2642 u123 123),Z3756⟩,⟨(R u32 Z764 32),(R u101 Z1892 101),(R u86 Z2799 86),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4164,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u86 Z1050 86),Z2223,Z3158⟩,⟨(R u1 Z401 1),(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2432,Z3427⟩,⟨Z632,(R u37 (R u1 Z1678 1) 37),(R u100 Z2676 100),Z3896⟩,⟨Z811,(R u37 Z1915 37),Z2836,Z3995⟩⟩,⟨⟨Z188,(R u86 Z1121 86),(R u37 Z2294 37),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u90 Z469 90),Z1448,(R u57 Z2493 57),Z3550⟩,⟨Z680,Z1755,(R u101 Z2732 101),(R Z3925 u48 48)⟩,⟨(R u86 Z891 86),(R u101 (R u71 Z1997 71) 101),Z2899,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4121,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z945 91),(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z319 71),(R u71 Z1171 71),Z2359,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u91 Z531 91),(R u32 Z1555 32),(R Z2591 u122 122),Z3666⟩,⟨(R u71 Z733 71),(R u100 Z1870 100),Z2784,(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4148 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z996 u28 28) u148 148),Z2161,(R u57 Z3123 57)⟩,⟨(R u7 Z343 7),(R u86 Z1220 86),Z2380,Z3372⟩,⟨Z595,(R u32 Z1608 32),Z2647,Z3811⟩,⟨(R u32 Z775 32),(R u101 Z1899 101),Z2808,Z3976⟩⟩,⟨⟨Z141,(R u86 Z1056 86),(R u107 Z2253 107),Z3178⟩,⟨(R u65 Z418 65),(R u91 Z1375 91),Z2475,Z3449⟩,⟨Z644,(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100),Z3900⟩,⟨(R Z833 u145 145),(R u101 Z1936 101),Z2843,Z4052⟩⟩,⟨⟨(R u86 Z285 86),(R (R u86 Z1126 86) u94 94),(R u101 Z2310 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u90 Z476 90),(R Z1471 u157 157),(R u121 Z2519 121),Z3560⟩,⟨Z687,Z1765,(R u101 Z2745 101),Z3929⟩,⟨(R u86 Z897 86),(R (R Z2033 u36 36) u48 48),Z2906,(R Z4090 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z958 91),Z2117,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨(R u71 Z327 71),Z1177,Z2366,Z3318⟩,⟨Z548,(R u32 Z1563 32),Z2607,Z3690⟩,⟨(R u71 Z742 71),(R u37 Z1879 37),Z2791,Z3958⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1020,(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨(R u71 Z365 71),(R Z1233 u96 96),(R (R Z2404 u43 43) u48 48),Z3384⟩,⟨Z599,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u60 Z2652 60),Z3820⟩,⟨Z795,(R u37 Z1906 37),Z2817,Z3985⟩⟩,⟨⟨(R Z164 u36 36),(R u86 Z1103 86),(R u100 Z2260 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z436 u89 89),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2482,Z3491⟩,⟨Z664,(R Z1734 u36 36),Z2700,Z3912⟩,⟨(R u65 Z849 65),(R u101 Z1941 101),Z2859,(R Z4058 u48 48)⟩⟩,⟨⟨(R u86 Z289 86),(R u7 Z1137 7),Z2329,Z3241⟩,⟨(R u90 Z483 90),Z1489,(R u121 Z2532 121),Z3609⟩,⟨(R Z701 u94 94),(R u100 Z1846 100),Z2755,Z3935⟩,⟨(R u90 Z904 90),Z2051,Z2910,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4101,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u86 Z909 86),(R u100 Z2056 100),(R u57 Z2922 57)⟩,⟨(R u7 Z304 7),(R u7 Z1148 7),Z2347,(R Z3262 u123 123)⟩,⟨Z493,(R (R Z1498 u89 89) u94 94),Z2560,Z3633⟩,⟨(R u7 Z707 7),(R u100 Z1858 100),Z2770,Z3940⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4133 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,Z976,(R (R Z2138 u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u32 Z1199 32),Z2371,Z3325⟩,⟨(R (R Z569 u28 28) u140 140),(R u91 Z1591 91),Z2627,Z3752⟩,⟨(R u71 Z751 71),(R u101 Z1889 101),Z2796,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1044 u5 5) u22 22),(R (R u107 Z2220 107) u123 123),(R u121 Z3149 121)⟩,⟨Z386,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2418,Z3415⟩,⟨Z628,(R u37 (R u1 Z1666 1) 37),(R u60 Z2662 60),Z3866⟩,⟨(R Z807 u96 96),(R u37 Z1911 37),Z2832,(R Z3992 u48 48)⟩⟩,⟨⟨(R u100 Z185 100),(R u86 Z1112 86),(R u37 Z2281 37),(R (R Z3206 u94 94) u122 122)⟩,⟨Z455,(R u91 Z1428 91),Z2487,Z3524⟩,⟨(R Z676 u142 142),(R u100 Z1752 100),(R u37 Z2716 37),Z3920⟩,⟨Z868,(R u37 (R u7 Z1973 7) 37),(R (R Z2884 u64 64) u184 184),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4118 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨(R u7 Z315 7),(R u71 Z1165 71),(R Z2353 u48 48),Z3298⟩,⟨(R u91 Z525 91),(R u32 Z1516 32),(R (R Z2567 u58 58) u178 178),Z3661⟩,⟨(R u7 Z719 7),(R u100 Z1867 100),Z2780,Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z992 u28 28) u148 148),(R (R Z2143 u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R u7 Z340 7),(R u86 Z1209 86),Z2375,Z3351⟩,⟨Z575,(R u91 Z1597 91),(R Z2644 u123 123),Z3757⟩,⟨Z769,(R u101 Z1895 101),Z2800,(R Z3973 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4167,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u86 Z1051 86),(R u60 Z2239 60),Z3166⟩,⟨(R u1 Z402 1),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2464,Z3428⟩,⟨Z635,(R u101 (R u65 Z1692 65) 101),Z2677,Z3897⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),Z2837,Z3997⟩⟩,⟨⟨Z247,(R (R u86 Z1123 86) u94 94),(R Z2299 u173 173),Z3211⟩,⟨Z470,Z1449,(R u57 Z2497 57),Z3551⟩,⟨Z682,Z1756,(R u101 Z2736 101),(R Z3926 u48 48)⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1999 71) 101),Z2900,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z948 91),(R u121 (R u107 Z2102 107) 121),(R u121 Z2939 121)⟩,⟨(R u71 Z320 71),(R u71 Z1172 71),Z2361,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u107 (R u91 Z535 91) 107),(R u32 Z1556 32),(R Z2592 u122 122),Z3668⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),(R u86 Z2786 86),Z3954⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4149 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1014,(R Z2164 u122 122),(R u57 Z3124 57)⟩,⟨(R u71 Z362 71),(R u86 Z1221 86),Z2381,Z3373⟩,⟨Z596,(R u32 Z1609 32),Z2648,Z3813⟩,⟨(R Z780 u48 48),(R u101 Z1901 101),Z2810,Z3978⟩⟩,⟨⟨Z155,(R u86 Z1058 86),(R u107 (R u100 Z2254 100) 107),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z422 65),(R u91 Z1384 91),Z2477,Z3469⟩,⟨(R Z647 u69 69),Z1712,(R u100 Z2685 100),Z3907⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),Z2855,Z4054⟩⟩,⟨⟨Z286,(R (R u86 Z1127 86) u94 94),(R u101 Z2311 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u90 Z478 90),(R Z1472 u157 157),(R u121 Z2523 121),Z3599⟩,⟨Z689,(R (R Z1787 u36 36) u43 43),Z2748,Z3930⟩,⟨(R u90 Z899 90),(R u100 Z2048 100),Z2907,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 Z961 91),Z2122,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z328 71),Z1182,Z2367,Z3319⟩,⟨Z551,Z1568,(R Z2615 u179 179),Z3691⟩,⟨(R u71 Z745 71),(R u37 Z1880 37),(R u86 Z2792 86),Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4154,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1021,(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨(R u71 Z366 71),(R u57 Z1253 57),(R u107 Z2409 107),Z3385⟩,⟨Z618,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2654,Z3823⟩,⟨Z797,(R u37 Z1907 37),Z2821,Z3986⟩⟩,⟨⟨Z179,(R u86 Z1105 86),Z2262,Z3186⟩,⟨Z440,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2483,Z3500⟩,⟨Z668,(R Z1735 u36 36),(R u37 Z2703 37),Z3913⟩,⟨(R u65 Z853 65),Z1957,Z2863,Z4059⟩⟩,⟨⟨(R u86 Z290 86),(R u7 Z1139 7),Z2335,Z3246⟩,⟨Z484,Z1493,Z2537,Z3610⟩,⟨(R Z702 u94 94),(R u100 Z1849 100),Z2758,Z3936⟩,⟨(R u90 Z905 90),Z2052,Z2911,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4102,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u90 Z910 90),Z2057,(R u57 Z2923 57)⟩,⟨(R u7 Z305 7),(R u7 Z1149 7),Z2348,(R Z3263 u123 123)⟩,⟨Z494,(R u32 Z1503 32),(R (R Z2562 u58 58) u178 178),Z3635⟩,⟨(R u7 Z713 7),(R u100 Z1864 100),(R Z2776 u22 22),Z3944⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,(R (R Z2140 u58 58) u170 170),(R u57 Z3110 57)⟩,⟨Z334,(R u32 Z1200 32),Z2372,Z3326⟩,⟨(R (R Z570 u28 28) u140 140),(R u91 Z1592 91),Z2633,Z3753⟩,⟨Z758,(R u101 Z1890 101),(R u86 Z2797 86),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4161,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1046 u5 5) u22 22),(R (R u107 Z2221 107) u123 123),(R u121 Z3150 121)⟩,⟨Z387,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u107 Z2420 107),Z3424⟩,⟨Z629,(R u37 (R u1 Z1672 1) 37),(R u60 Z2665 60),Z3868⟩,⟨(R Z809 u96 96),(R u37 Z1913 37),Z2833,Z3993⟩⟩,⟨⟨(R u100 Z186 100),(R u86 Z1114 86),(R u37 Z2285 37),(R (R Z3207 u94 94) u122 122)⟩,⟨Z458,(R u90 Z1434 90),Z2488,Z3525⟩,⟨(R Z678 u142 142),(R u100 Z1753 100),(R Z2722 u181 181),Z3921⟩,⟨Z880,(R u37 (R u7 Z1974 7) 37),(R (R Z2885 u64 64) u184 184),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4119 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,(R u121 (R u107 Z2093 107) 121),(R u57 Z2927 57)⟩,⟨(R u7 Z316 7),(R u71 Z1167 71),Z2356,Z3304⟩,⟨(R u107 Z526 107),(R (R Z1525 u22 22) u26 26),(R Z2588 u122 122),Z3663⟩,⟨(R u7 Z722 7),(R u100 Z1868 100),Z2781,Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z994 u28 28) u148 148),Z2144,(R u57 Z3117 57)⟩,⟨(R u7 Z341 7),(R u86 Z1212 86),Z2376,Z3353⟩,⟨Z593,(R u91 Z1598 91),(R Z2645 u123 123),Z3767⟩,⟨(R u32 Z770 32),(R u101 Z1896 101),Z2806,Z3974⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u86 Z1053 86),(R u107 Z2250 107),Z3167⟩,⟨(R Z410 u137 137),(R u91 Z1372 91),Z2471,Z3443⟩,⟨Z637,(R u101 (R u65 Z1698 65) 101),(R u100 Z2679 100),Z3898⟩,⟨(R u1 Z819 1),(R u101 Z1933 101),Z2839,Z3998⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R u86 Z1124 86) u94 94),(R u101 Z2304 101),Z3225⟩,⟨(R u90 Z472 90),(R Z1469 u157 157),Z2511,Z3555⟩,⟨Z683,Z1758,(R u101 Z2738 101),Z3927⟩,⟨Z894,(R u101 (R u71 Z2000 71) 101),Z2903,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z952 91),(R u121 (R u107 Z2106 107) 121),(R u121 Z2940 121)⟩,⟨(R u71 Z321 71),(R u71 Z1174 71),Z2362,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u32 Z1557 32),(R Z2593 u122 122),Z3670⟩,⟨(R u71 Z739 71),(R u37 Z1875 37),(R u86 Z2788 86),Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,(R Z2166 u122 122),(R u121 Z3132 121)⟩,⟨(R u71 Z363 71),(R u86 Z1224 86),Z2382,Z3380⟩,⟨Z597,(R u32 Z1614 32),(R u60 Z2649 60),Z3816⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),Z2811,Z3979⟩⟩,⟨⟨Z158,Z1067,(R u107 Z2256 107),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z424 65),(R u91 (R Z1388 u89 89) 91),Z2479,Z3488⟩,⟨(R Z651 u69 69),Z1729,Z2686,Z3908⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z2856,Z4055⟩⟩,⟨⟨(R u86 Z287 86),(R (R u86 Z1128 86) u94 94),(R u101 Z2317 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u90 Z480 90),(R Z1473 u157 157),(R u121 Z2525 121),Z3602⟩,⟨Z696,(R u107 (R u100 Z1799 100) 107),Z2753,Z3931⟩,⟨(R u90 (R u86 Z901 86) 90),(R u100 Z2049 100),Z2908,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4129,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z966,Z2124,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z330 71),(R u32 Z1187 32),Z2368,Z3321⟩,⟨Z557,Z1569,(R Z2616 u179 179),Z3696⟩,⟨(R u71 Z746 71),(R u37 Z1883 37),Z2793,Z3960⟩⟩,⟨⟨⟨Z87,Z4156,Z87,Z87⟩,Z1022,(R u107 Z2209 107),(R u121 Z3142 121)⟩,⟨(R u71 Z367 71),(R u57 Z1254 57),Z2411,Z3386⟩,⟨(R Z621 u5 5),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u60 Z2656 60),Z3824⟩,⟨Z799,(R u37 Z1908 37),Z2824,Z3988⟩⟩,⟨⟨(R u100 Z180 100),(R u86 Z1106 86),(R u100 Z2267 100),Z3187⟩,⟨Z444,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2484,Z3501⟩,⟨(R Z673 u142 142),(R u100 Z1749 100),(R u37 Z2706 37),Z3914⟩,⟨(R u65 Z856 65),Z1958,Z2866,Z4060⟩⟩,⟨⟨(R u86 Z292 86),(R u7 Z1143 7),Z2336,(R Z3258 u123 123)⟩,⟨(R u90 Z485 90),(R (R Z1494 u89 89) u94 94),Z2541,Z3611⟩,⟨(R Z703 u94 94),(R u100 Z1852 100),Z2764,Z3937⟩,⟨Z906,Z2053,(R u57 Z2919 57),Z4096⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
