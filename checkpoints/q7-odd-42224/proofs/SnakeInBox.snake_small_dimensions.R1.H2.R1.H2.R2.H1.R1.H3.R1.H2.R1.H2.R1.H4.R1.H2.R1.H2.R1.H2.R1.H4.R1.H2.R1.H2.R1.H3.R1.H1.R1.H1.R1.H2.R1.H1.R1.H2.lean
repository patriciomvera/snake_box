import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2457980 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136350717116456) (lf 286725) (lf 286725)) (lf 10994736881380318601250) (lf 1925339) (lf 508967238281003088)) (node (node (lf 385031) (lf 1597519) (lf 385031) (lf 385031)) (lf 26941055115281) (lf 1777863) (lf 572022031244836926)) (node (node (lf 18143888236565) (lf 138553901154406) (lf 18143888236565) (lf 18143888236565)) (lf 105015911211163) (lf 53332555735073) (lf 3326247)) (node (lf 24741763391493) (lf 9445602264933595545760) (lf 7449960491) (lf 548871))) (node (node (node (lf 10000343173) (lf 138550008840236) (lf 10000343173) (lf 10000343173)) (lf 486415151055323148) (lf 13758931085) (lf 974931)) (node (node (lf 2951695242168969035784) (lf 17046683715) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 132504104607919) (lf 14832853147) (lf 141304224751809)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 7181459491) (lf 3342661)) (node (lf 99517413499013) (lf 112713432342661) (lf 132507057873125) (lf 12080021528))) (node (node (node (lf 22541666230281) (lf 139650057355316) (lf 22541666230281) (lf 22541666230281)) (lf 8707709974640019669132) (lf 62128917192777) (lf 1876181)) (node (node (lf 29138736029715) (lf 1867855) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 68725718491165) (lf 3252619)) (node (lf 53328528777241) (lf 69823216705583) (lf 1908841) (lf 3342675)) (node (lf 11342766243) (lf 57729259986953) (lf 9298226494919463764140) (lf 92369446043676))) (node (node (node (lf 9887797121271134789636) (lf 13087801408) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040468655) (lf 132506252353681) (lf 8255266875)) (node (node (lf 116560313417877) (lf 136353669906516) (lf 116560313417877) (lf 116560313417877)) (lf 12752191654) (lf 9298167940976811344076) (lf 3326223)) (node (lf 1335331) (lf 35738356162593) (lf 136904835915977) (lf 3195245)) (node (lf 468396903785332744) (lf 630851) (lf 132507192058031) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 102266124582956) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 6241787981) (lf 508966138500743216)) (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 62125695672337) (lf 14564368585) (lf 1153061708313116862)) (node (node (lf 414348759850500108) (lf 139654083887216) (lf 414348759850500108) (lf 414348759850500108)) (lf 855787295844155546) (lf 53332488618016) (lf 3326251)) (node (lf 10773132750418740527108) (lf 565315) (lf 16040943787) (lf 1695751))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 97318390292621) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 14026940557) (lf 116561655005256) (lf 14026940557) (lf 14026940557)) (lf 106114751766673) (lf 53332555817045) (lf 141303956250849)) (node (lf 4228128799) (lf 139101174472877) (lf 61029808365607) (lf 3162443)) (node (lf 8412526040113757855906) (lf 125907840311429) (lf 130307900350637) (lf 1597464))) (node (node (node (lf 79790579942186610048679940) (lf 109963645616186) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 101553310987325458780586000) (lf 8523817079)) (node (node (lf 29139004497941) (lf 16107044943) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 123709890978005) (lf 3350935)) (node (lf 53328528744465) (lf 11732696719070832476190) (lf 66527500755017) (lf 3277149)) (node (lf 15503532199) (lf 468414498119122952) (lf 62129856929839) (lf 105563585773596))) (node (node (node (lf 112710479126669) (lf 116561118134336) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 5704933395) (lf 8389607532)) (node (node (lf 1677885448) (lf 126458870415456) (lf 1677885448) (lf 1677885448)) (lf 16711688377) (lf 1826911) (lf 3244315)) (node (lf 6644080675) (lf 4362469408) (lf 132506789388489) (lf 3285391)) (node (lf 6789194545579406164104) (lf 745539) (lf 140203773452463) (lf 102265856147496)))) (node (node (node (node (lf 1089541) (lf 11543371820) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 7315497029) (lf 141303419314353)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 136904298930377) (lf 141304359002337)) (node (lf 103914654638235) (lf 106115557187757) (lf 9445746397716005191888) (lf 3162431)) (node (lf 99517413499043) (lf 1614019) (lf 62129722712109) (lf 15435874311))) (node (node (node (lf 7231862348606289805445) (lf 13893009460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739125925) (lf 778319) (lf 549504032302579762)) (node (node (lf 11879587985) (lf 131954818023496) (lf 11879587985) (lf 11879587985)) (lf 132504104607913) (lf 68725718605853) (lf 9482770506747171700960)) (node (lf 1318945) (lf 9298010295745849426076) (lf 4353900032388126785574) (lf 3293515)) (node (lf 1368103) (lf 8412670170696942895236) (lf 132507057823917) (lf 14227767320))) (node (node (node (lf 110512261111941) (lf 123157785346106) (lf 110512261111941) (lf 110512261111941)) (lf 7449468971) (lf 132505178579145) (lf 1153058409375531192)) (node (node (lf 46732801155093) (lf 16912449615) (lf 46732801155093) (lf 46732801155093)) (lf 3557179412) (lf 139103053766813) (lf 3326217)) (node (lf 87046200935750735069642768) (lf 12953575599) (lf 62129453998121) (lf 3277151)) (node (lf 1035923583082487970) (lf 114912455614601) (lf 69826438324271) (lf 10469629980))) (node (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 51132995510293) (lf 17249050861)) (node (node (lf 50031738707987) (lf 139653010145376) (lf 50031738707987) (lf 50031738707987)) (lf 1116998273120764072) (lf 12913153249393756454942) (lf 3211553)) (node (lf 11476967587) (lf 141300197744817) (lf 136905372803241) (lf 3219847)) (node (lf 8560118009301034123400) (lf 1695949) (lf 9372026984762097385646) (lf 109962437656616)))) (node (node (node (node (lf 2483200005) (lf 15302230060) (lf 2483200005) (lf 2483200005)) (lf 59926403964965) (lf 14832771277) (lf 9445818464107209818288)) (node (node (lf 5435957257) (lf 16643981379) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 6241869907) (lf 141304358969537)) (node (lf 121506572230797) (lf 103916399665309) (lf 9445746397715736690848) (lf 3350935)) (node (lf 125905692598437) (lf 11953832472922519257092) (lf 62129722466349) (lf 17046683655))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 6936768500368374268044) (lf 1827023) (lf 2039989)) (node (node (lf 1812111379) (lf 14227767375) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320616) (lf 68725987057741) (lf 3162371)) (node (lf 53328528793625) (lf 35738356244511) (lf 130857454854342) (lf 3244369)) (node (lf 10846892702916925472774) (lf 15503794375) (lf 139104127590605) (lf 16107044888))) (node (node (node (lf 109962438189188) (lf 136351925076026) (lf 109962438189188) (lf 109962438189188)) (lf 4058562945784431853606) (lf 132505178579089) (lf 8389615675)) (node (node (lf 83418980732527781374738436) (lf 123159530176596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 123709890863261) (lf 3211535)) (node (lf 123708011454621) (lf 17114325179) (lf 128108608659625) (lf 3228003)) (node (lf 26940786647049) (lf 8560262138234951729288) (lf 132507192090855) (lf 15302098972))) (node (node (node (lf 253969) (lf 13422362691) (lf 253969) (lf 253969)) (lf 35737416622121) (lf 50583239688212) (lf 572024230805094494)) (node (node (lf 12483526811) (lf 16913301628) (lf 12483526811) (lf 12483526811)) (lf 549473243359428634) (lf 17114603743) (lf 3309861)) (node (lf 24741763391523) (lf 141300197695649) (lf 1925227) (lf 11543085063)) (node (lf 58827831877675) (lf 1794255) (lf 62129856946257) (lf 123156577386536))))) (node (node (node (node (node (lf 548869) (lf 138549740404776) (lf 548869) (lf 548869)) (lf 96218878664867) (lf 1053962173398220994) (lf 508967238281003056)) (node (node (lf 647199) (lf 1695939) (lf 647199) (lf 647199)) (lf 62125695672361) (lf 1827015) (lf 140754603065566)) (node (node (lf 51129505521685) (lf 139653412798566) (lf 51129505521685) (lf 51129505521685)) (lf 855787295844155546) (lf 53332622934096) (lf 3162411)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 4501501009324950700074) (lf 1597447))) (node (node (node (lf 11074084997) (lf 139649520484396) (lf 11074084997) (lf 11074084997)) (lf 486413501586505740) (lf 15906611405) (lf 974899)) (node (node (lf 9731940489) (lf 17047249022) (lf 9731940489) (lf 9731940489)) (lf 106114751766697) (lf 14967070875) (lf 141304224686305)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 13060772241828601151522) (lf 3211591)) (node (lf 125906229502117) (lf 117111478853765) (lf 139104396091627) (lf 12482723864))) (node (node (node (lf 40133852274697) (lf 105565599039546) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 53331750363153) (lf 1876149)) (node (node (lf 46730922074131) (lf 1867983) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 35736342732817) (lf 69823216705567) (lf 66528037642343) (lf 3178845)) (node (lf 127004935774371) (lf 44535120437257) (lf 1957999) (lf 94568469331996))) (node (node (node (lf 86321394720901) (lf 109964048269376) (lf 86321394720901) (lf 86321394720901)) (lf 11745452199) (lf 8855446076609906966728) (lf 2072701)) (node (node (lf 116560313360516) (lf 138552693194836) (lf 116560313360516) (lf 116560313360516)) (lf 12953526453) (lf 9298167940976811344028) (lf 3178773)) (node (lf 2617548835) (lf 4362584112) (lf 136904835915945) (lf 3244397)) (node (lf 468400752277372936) (lf 745549) (lf 140203907735727) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 105564659515436) (lf 1597573) (lf 1597573)) (lf 102816082649251) (lf 7315529805) (lf 132507192107241)) (node (node (lf 1695889) (lf 15033983072) (lf 1695889) (lf 1695889)) (lf 35737416572945) (lf 15101272265) (lf 1153061708313116862)) (node (node (lf 414348759850450956) (lf 138555109113976) (lf 414348759850450956) (lf 414348759850450956)) (lf 103366643761306) (lf 123710025212065) (lf 3178801)) (node (lf 95119098552483) (lf 581699) (lf 130857723322538) (lf 14227767303))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 130304007577771) (lf 1695823) (lf 811091)) (node (node (lf 10805715081) (lf 123158724870216) (lf 10805715081) (lf 10805715081)) (lf 132504104607917) (lf 68725987057755) (lf 141303956250817)) (node (lf 6375612447) (lf 139101174472861) (lf 61029808136231) (lf 3195211)) (node (lf 8412490009117514285188) (lf 125908377182341) (lf 139104127639725) (lf 13422362648))) (node (node (node (lf 79791760605864921497911300) (lf 12482895930) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 101553901283135817486237712) (lf 8121147495)) (node (node (lf 46731190542357) (lf 16107823216) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 139103322218715) (lf 3178761)) (node (lf 53330676293657) (lf 12953575611) (lf 66527500754985) (lf 3342685)) (node (lf 11745419427) (lf 468418346611163144) (lf 69826572574823) (lf 10469531676))) (node (node (node (lf 112711552868493) (lf 123158187999296) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 12470404363979179180050) (lf 8389607516)) (node (node (lf 2147688456) (lf 131956428636256) (lf 2147688456) (lf 2147688456)) (lf 16711622825) (lf 69825498701915) (lf 3277083)) (node (lf 3422871587) (lf 106115691421873) (lf 132506789388457) (lf 3309935)) (node (lf 8560118009301034123428) (lf 876611) (lf 9372026984762366017742) (lf 105564391079976)))) (node (node (node (node (lf 1409359877) (lf 13892943916) (lf 1409359877) (lf 1409359877)) (lf 1053944579064422562) (lf 7315628109) (lf 9445818464107210014928)) (node (node (lf 2214731789) (lf 15436636262) (lf 2214731789) (lf 2214731789)) (lf 91882494582086001678942224) (lf 1117015867454554312) (lf 141304359002305)) (node (lf 121506840682651) (lf 106115557187741) (lf 8302034753247350751392) (lf 3211583)) (node (lf 125905692565667) (lf 1630403) (lf 68726792478765) (lf 16107044871))) (node (node (node (lf 73735) (lf 116560312827956) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 909391) (lf 2072825)) (node (node (lf 14027071633) (lf 136352864600136) (lf 14027071633) (lf 14027071633)) (lf 132503030800529) (lf 53332555767885) (lf 9482770506747171700928)) (node (lf 18144022470681) (lf 9298023808193998979228) (lf 4353927054535982366758) (lf 3342667)) (node (lf 56627600613411) (lf 1630279) (lf 139104396091597) (lf 15033171992))) (node (node (node (lf 110512261177481) (lf 15302344762) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 114912724066449) (lf 8523849851)) (node (node (lf 29139004465157) (lf 16913129596) (lf 29139004465157) (lf 29139004465157)) (lf 29140413874196) (lf 123709890928845) (lf 3178765)) (node (lf 87046201075363972919820304) (lf 17114341567) (lf 66527500509225) (lf 3318163)) (node (lf 1384489) (lf 128107668971721) (lf 69826438291503) (lf 13892812828))) (node (node (node (lf 918820095555379332) (lf 136352327729216) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941189365801) (lf 50583239802948) (lf 16980484317)) (node (node (lf 10404368998033204142098) (lf 15436906598) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 12913288357382577569822) (lf 3326241)) (node (lf 11476983971) (lf 141300197744801) (lf 132506789159081) (lf 196615)) (node (lf 8560118009301034107016) (lf 1679555) (lf 9372022478413690945710) (lf 11274936360)))) (node (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (lf 59926672416805) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 3288604689) (lf 16644595832) (lf 3288604689) (lf 3288604689)) (lf 132503030849709) (lf 6241869851) (lf 141304358904033)) (node (lf 121508719730843) (lf 103916399599773) (lf 9445746396616225063072) (lf 3178821)) (node (lf 99517145063557) (lf 11953868503918561476612) (lf 68726792233005) (lf 10469212184))) (node (node (node (lf 22541666164741) (lf 131953475846196) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488486564) (lf 1958095) (lf 2072805)) (node (node (lf 5570207763) (lf 14228774996) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 68725987057693) (lf 3187075)) (node (lf 53330676293663) (lf 69823350956091) (lf 130857454854310) (lf 3342673)) (node (lf 10847144907794660253702) (lf 1035941177416278210) (lf 130307497500845) (lf 16643981336))) (node (node (node (lf 109962438246537) (lf 138550948364346) (lf 109962438246537) (lf 109962438246537)) (lf 11879702699) (lf 132506252353737) (lf 8523833451)) (node (node (lf 99516339626117) (lf 15302557780) (lf 99516339626117) (lf 99516339626117)) (lf 1564857) (lf 139103322218653) (lf 3244303)) (node (lf 123708011454609) (lf 140200551866543) (lf 136905372803303) (lf 3309923)) (node (lf 57727649128485) (lf 8560262142083443769480) (lf 140203907735787) (lf 126454307012636))) (node (node (node (lf 385041) (lf 13423370312) (lf 385041) (lf 385041)) (lf 62125695688745) (lf 990910679573102740) (lf 572024230805094462)) (node (node (lf 14631010459) (lf 17047519358) (lf 14631010459) (lf 14631010459)) (lf 549471593488007194) (lf 17114587355) (lf 3211559)) (node (lf 29139809902627) (lf 141300197630113) (lf 7449976939) (lf 12080021511)) (node (lf 32438747488291) (lf 1925327) (lf 62129856946225) (lf 15302197288))))) (node (node (node (node (node (lf 286739) (lf 139649252048936) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 1679437) (lf 508967238280806448)) (node (node (lf 647215) (lf 14227767363) (lf 647215) (lf 647215)) (lf 35737416605713) (lf 14899937478) (lf 140754603065534)) (node (node (lf 144131132739452940) (lf 136355548954736) (lf 144131132739452940) (lf 144131132739452940)) (lf 104466222637226) (lf 53332622934048) (lf 3244331)) (node (lf 29140078338053) (lf 9445602264933327044768) (lf 16040960235) (lf 13422362631))) (node (node (node (lf 13221568645) (lf 102266661453876) (lf 13221568645) (lf 13221568645)) (lf 486415151055273996) (lf 14832738445) (lf 1007715)) (node (node (lf 10805715085) (lf 13422420040) (lf 10805715085) (lf 10805715085)) (lf 97318390276241) (lf 122060556427418) (lf 141304224686273)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 1062977070777794724) (lf 3227975)) (node (lf 125905692565637) (lf 125907571875973) (lf 132507057873069) (lf 12885426200))) (node (node (node (lf 40134926016521) (lf 12482797626) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 62127843385361) (lf 1745077)) (node (node (lf 29139004465171) (lf 15435874383) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 105181121531399715726917660) (lf 3293443)) (node (lf 53330676293661) (lf 11732417495893935505438) (lf 62129454243913) (lf 3195229)) (node (lf 11745435815) (lf 57729259970569) (lf 62129856929895) (lf 98966515908636))) (node (node (node (lf 95117487743109) (lf 12885549120) (lf 95117487743109) (lf 95117487743109)) (lf 12819226795) (lf 8265082710607389065360) (lf 68727732019293)) (node (node (lf 18143619751945) (lf 139652204838996) (lf 18143619751945) (lf 18143619751945)) (lf 12416622761) (lf 9298154428528259072156) (lf 3227925)) (node (lf 2885984291) (lf 4362584096) (lf 128108608430249) (lf 3309933)) (node (lf 468400752277356552) (lf 745551) (lf 140203773485287) (lf 94569274638376)))) (node (node (node (node (lf 1597603) (lf 11543273516) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 5436448781) (lf 132507192107185)) (node (node (lf 1695919) (lf 1867843) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 16711950553) (lf 140203706269886)) (node (node (lf 88521223397525) (lf 139654620758136) (lf 88521223397525) (lf 88521223397525)) (lf 104466155389082) (lf 141302345474257) (lf 3244337)) (node (lf 99517145063587) (lf 680003) (lf 1941613) (lf 15033171975))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (lf 103915460059301) (lf 663631) (lf 811059)) (node (node (lf 11879456905) (lf 15302459464) (lf 11879456905) (lf 11879456905)) (lf 132503030833297) (lf 68725718605909) (lf 141303956119745)) (node (lf 4228112411) (lf 103915996946589) (lf 4353927054535982596166) (lf 3244363)) (node (lf 8412526037914533249156) (lf 8412670172896167502018) (lf 139104396091621) (lf 647192))) (node (node (node (lf 92918464454789) (lf 13893058618) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 101553901350691461298487312) (lf 8523800679)) (node (node (lf 29138736029701) (lf 16643981391) (lf 29138736029701) (lf 29138736029701)) (lf 29140480991253) (lf 123709890977949) (lf 3211529)) (node (lf 53330676293649) (lf 106115691405487) (lf 66528037642313) (lf 3211615)) (node (lf 15503515811) (lf 468418346611146760) (lf 62129856897071) (lf 13087506460))) (node (node (node (lf 95118293049477) (lf 15302393920) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 1744981) (lf 68727664902236)) (node (node (lf 17593863929864) (lf 136354475212896) (lf 17593863929864) (lf 17593863929864)) (lf 106115288703145) (lf 53332690034719) (lf 3326235)) (node (lf 3615787041520735256611) (lf 141300197744829) (lf 128108474212521) (lf 3252619)) (node (lf 8560081976655523119240) (lf 876635) (lf 8855513644349823500462) (lf 11274838056)))) (node (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 7315496973) (lf 9445818464107210014896)) (node (node (lf 2214731785) (lf 16107044931) (lf 2214731785) (lf 2214731785)) (lf 91882494649641645491191824) (lf 1794139) (lf 141304358969585)) (node (lf 86322065875085) (lf 139101174472891) (lf 9445746397716005191840) (lf 3277119)) (node (lf 99517413531813) (lf 1613893) (lf 68727060930637) (lf 16643981319))) (node (node (node (lf 319495) (lf 123157382692916) (lf 319495) (lf 319495)) (lf 97318390243469) (lf 1712335) (lf 2040037)) (node (node (lf 14027202705) (lf 138551887888456) (lf 14027202705) (lf 14027202705)) (lf 132504104607889) (lf 68725987057749) (lf 9482770506747171569856)) (node (lf 35736342749213) (lf 1564735) (lf 4353927053985891008550) (lf 3178833)) (node (lf 56628003282983) (lf 12027628456416746422278) (lf 139104396091565) (lf 1867800))) (node (node (node (lf 92368641532036) (lf 126456320278586) (lf 92368641532036) (lf 92368641532036)) (lf 7449468967) (lf 132506252353741) (lf 8389615723)) (node (node (lf 46732801187861) (lf 17046683727) (lf 46732801187861) (lf 46732801187861)) (lf 29140413874196) (lf 123709890928797) (lf 3326221)) (node (lf 106113677893777) (lf 140200686117039) (lf 132506789404901) (lf 3342687)) (node (lf 22542605918217) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 116558702215196))) (node (node (node (lf 918828892453732493) (lf 138551351017536) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416622125) (lf 50583239802900) (lf 1153060608667254972)) (node (node (lf 10404369013426501148690) (lf 16107995248) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 549473243359494186) (lf 15101321435) (lf 3178789)) (node (lf 93469629776035) (lf 106115288670369) (lf 9150666052579047833768) (lf 10469212167)) (node (lf 1400875) (lf 1794253) (lf 1974385) (lf 13892911144)))) (node (node (node (node (lf 4630814725) (lf 131952938975276) (lf 4630814725) (lf 4630814725)) (lf 216197523944275980) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 5436088337) (lf 16912449603) (lf 5436088337) (lf 5436088337)) (lf 106114751783081) (lf 6376087579) (lf 141304358904001)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 7181492323) (lf 3195205)) (node (lf 125906229469349) (lf 117111747322053) (lf 13429734148749316948012) (lf 11274616856))) (node (node (node (lf 40133852209157) (lf 136351522422836) (lf 40133852209157) (lf 40133852209157)) (lf 8707655931444491223180) (lf 1712209) (lf 2072789)) (node (node (lf 369322658980069395) (lf 15033172047) (lf 369322658980069395) (lf 369322658980069395)) (lf 8855301943827497287824) (lf 68725718556749) (lf 3195139)) (node (lf 18143888220177) (lf 69823350956079) (lf 127558852591782) (lf 3162451)) (node (lf 10847144907794593103878) (lf 1646665) (lf 139104127393965) (lf 16912449560))) (node (node (node (lf 24740957921293) (lf 139650460008506) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 123709085524113) (lf 8523833435)) (node (node (lf 117108525670533) (lf 126458065109076) (lf 117108525670533) (lf 117108525670533)) (lf 1515687) (lf 121510330736797) (lf 3260687)) (node (lf 105563922071696) (lf 17114325167) (lf 132506789404873) (lf 3342691)) (node (lf 216195324652584968) (lf 8560262142083443753096) (lf 132507192090799) (lf 131951865233436))) (node (node (node (lf 647185) (lf 647235) (lf 647185) (lf 647185)) (lf 62126769446959) (lf 14967054535) (lf 572024230804963390)) (node (node (lf 14631256219) (lf 131956831289446) (lf 14631256219) (lf 14631256219)) (lf 4501284809600976371738) (lf 1843297) (lf 3227943)) (node (lf 29140078338083) (lf 7121298999747529801888) (lf 7315742819) (lf 12482723847)) (node (lf 58827831861283) (lf 1794243) (lf 62129722695729) (lf 126455112319016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967589650476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 5436448837) (lf 508967238012370992)) (node (node (lf 9961593105864873607174) (lf 14228676692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 15101272277) (lf 140754602934462)) (node (node (lf 414348759850500116) (lf 138554572243056) (lf 414348759850500116) (lf 414348759850500116)) (lf 104466222637210) (lf 53332622835744) (lf 3309867)) (node (lf 10773096719422698307588) (lf 9445602263833815416992) (lf 15906726059) (lf 647175))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (lf 97318390292645) (lf 15906480269) (lf 1007699)) (node (node (lf 11879456909) (lf 13893173320) (lf 11879456909) (lf 11879456909)) (lf 132503030833321) (lf 1810525) (lf 141304224555201)) (node (lf 2214846491) (lf 106115557073053) (lf 1892455) (lf 3342663)) (node (lf 6641602578041397330052) (lf 117111747289221) (lf 139104127639781) (lf 548888))) (node (node (node (lf 40134926082057) (lf 13087752250) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 62128917192721) (lf 1135043460841767092)) (node (node (lf 46732801122323) (lf 15436734566) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 105181121517887267174711324) (lf 3326211)) (node (lf 35736342700049) (lf 11732696719620923834398) (lf 62129454243881) (lf 3244381)) (node (lf 127005338443943) (lf 468418346611163204) (lf 69826572574827) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 13893107776) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 6107603027) (lf 68727664902236)) (node (node (lf 2147688468) (lf 15302656096) (lf 2147688468) (lf 2147688468)) (lf 12953526441) (lf 9298167940976408625308) (lf 3195163)) (node (lf 3422855203) (lf 35738289045536) (lf 136905372803301) (lf 3211631)) (node (lf 128104447402149) (lf 876623) (lf 140203773485231) (lf 98967321215016)))) (node (node (node (node (lf 13020446852) (lf 13087637548) (lf 13020446852) (lf 13020446852)) (lf 129205167022243) (lf 6241755205) (lf 132507057660081)) (node (node (lf 13825851536) (lf 1867971) (lf 13825851536) (lf 13825851536)) (lf 62125695639569) (lf 123709622493385) (lf 141304359002353)) (node (node (lf 88521223397517) (lf 139654889193596) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187765) (lf 123709890896033) (lf 3309873)) (node (lf 125905424130211) (lf 811075) (lf 68727060930667) (lf 1867783))) (node (node (node (lf 13221798021) (lf 12080242740) (lf 13221798021) (lf 13221798021)) (lf 95119232770189) (lf 647239) (lf 679987)) (node (node (lf 14026940553) (lf 126457259802696) (lf 14026940553) (lf 14026940553)) (lf 106114751733905) (lf 51133398294557) (lf 141303419248833)) (node (lf 6375858207) (lf 139100905906333) (lf 4353927054535982596134) (lf 3260747)) (node (lf 8412526040113757855876) (lf 7822338331541218279556) (lf 132507057823949) (lf 1695768))) (node (node (node (lf 110510650499205) (lf 116560715481146) (lf 110510650499205) (lf 110510650499205)) (lf 4228243499) (lf 123709085556937) (lf 2039929)) (node (node (lf 46730922074117) (lf 16644694136) (lf 46730922074117) (lf 46730922074117)) (lf 3557179428) (lf 121510733455517) (lf 3227913)) (node (lf 87045020344130017658339344) (lf 140200686117051) (lf 66528037642281) (lf 3244383)) (node (lf 15503581351) (lf 128107132035271) (lf 69826572574767) (lf 109961632350236))) (node (node (node (lf 112710479093893) (lf 126456722931776) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715651750) (lf 51132995624981) (lf 8389492828)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 69825498701855) (lf 3178785)) (node (lf 11208532131) (lf 106115691389105) (lf 136905372803273) (lf 3187075)) (node (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 13087604776)))) (node (node (node (node (lf 2483134469) (lf 123156845821996) (lf 2483134469) (lf 2483134469)) (lf 59926672416811) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 3288473609) (lf 16107724912) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 6376104027) (lf 141304358969569)) (node (lf 121506572230805) (lf 103916399665325) (lf 9445746397716005126304) (lf 3309887)) (node (lf 95119098552453) (lf 46734143692805) (lf 68727060930605) (lf 16912449543))) (node (node (node (lf 581639) (lf 15302295604) (lf 581639) (lf 581639)) (lf 130304007577765) (lf 1695943) (lf 2040021)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 53332555767837) (lf 9482761497348356702400)) (node (lf 35736342749209) (lf 35738356244527) (lf 131407277777095) (lf 3211601)) (node (lf 56628003266595) (lf 12027736546106338197510) (lf 132507057627309) (lf 15435874328))) (node (node (node (lf 109960827576452) (lf 131953878499386) (lf 109960827576452) (lf 109960827576452)) (lf 7449600047) (lf 123709085556881) (lf 8389615707)) (node (node (lf 46732801122309) (lf 17047347326) (lf 46732801122309) (lf 46732801122309)) (lf 3557064724) (lf 139103322218701) (lf 3162383)) (node (lf 123705863938193) (lf 12819325103) (lf 128108608659657) (lf 3162467)) (node (lf 26940786663433) (lf 7969930299079227113608) (lf 110621361578709332567638062) (lf 123155772080156))) (node (node (node (lf 139271) (lf 139650862661696) (lf 139271) (lf 139271)) (lf 62125695688749) (lf 46734747664404) (lf 2089087)) (node (node (lf 120409073885339) (lf 16644866168) (lf 120409073885339) (lf 120409073885339)) (lf 549473243359494170) (lf 140202833862875) (lf 3227941)) (node (lf 1351717) (lf 141300197695665) (lf 9150666052578913616040) (lf 11274616839)) (node (lf 32438613270563) (lf 1925325) (lf 62129856946281) (lf 116559507521576)))) (node (node (node (node (lf 9463472261) (lf 136350985551916) (lf 9463472261) (lf 9463472261)) (lf 486415151055323172) (lf 15906480325) (lf 1007735)) (node (node (lf 5436219409) (lf 16913031292) (lf 5436219409) (lf 5436219409)) (lf 132503030849705) (lf 14967087323) (lf 141304358772929)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 6913024035) (lf 3227973)) (node (lf 125905424130181) (lf 125907840344261) (lf 13429788191944845393964) (lf 11543085080))) (node (node (node (lf 40134925950981) (lf 138550545711156) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488486540) (lf 62128917192781) (lf 2072757)) (node (node (lf 1220629) (lf 15034081376) (lf 1220629) (lf 1220629)) (lf 8855301943827363070096) (lf 68725718556701) (lf 3227907)) (node (lf 35736342732825) (lf 69823350956063) (lf 130857387475110) (lf 3227987)) (node (lf 96218610196643) (lf 40136939708425) (lf 9298240007368016167116) (lf 17046683672))) (node (node (node (lf 9887797112474236461060) (lf 12885450816) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819243183) (lf 132505178546321) (lf 8523833403)) (node (node (lf 117110136348821) (lf 131955623329876) (lf 117110136348821) (lf 117110136348821)) (lf 1564839) (lf 139103053652125) (lf 3293455)) (node (lf 123156108116112) (lf 1581121) (lf 132506789404841) (lf 3178861)) (node (lf 468400752277372964) (lf 647245) (lf 140203907735783) (lf 136349911810076))) (node (node (node (lf 253959) (lf 1695811) (lf 253959) (lf 253959)) (lf 35737416605737) (lf 1827033) (lf 572024230268092478)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 53332690051105) (lf 3309863)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 7315742763) (lf 12885426183)) (node (lf 10994736874783114616866) (lf 1925315) (lf 62129722499121) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p2457980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8241ac8877150a16344d88240953b219c0474a9b952e210c54cc31b15292a5e2538966952b08241824a938bb61a1208cca35094e046418d8a588233219c430893b023216a44364a858ca6199a08cc86710c2129c08c8a5992ce210a51aca85146a0aa414c866308da29640474a35950a129c51a8a7c952303441684a7d94e229f2547ca050c4e199c546c5950b1e29fa53ec9670f4529ee2f1868494e303445134a6d81a227fa51ac66308da0c9c1a58a6f059629f41be82e714fa0c9c2708425084608fc4e58171083228d45388a7b14da06b2542c4a7150a289a545c29715130a940474a6d94da090a543c2ad0536023a542c0d10f492a0e2d8852494db008c5364a8181f60c1a53fc9ff08ea060c0bd846908ce247208cc93b0412046411f49b1936221b208cc31b023129f60aa8a708ddf1bbc043414f810e053c377c6d70ede1bba53dc9b1048529e62d88a2a94ef035416849b587e20fe42724769936a021a36ec7690db929c6271832714e129d6121858d0ccd29c65378a7114e7108c2704a7194b229bc2708425130a08fa537c4a1060d29661f883f909c1292e5258a5894db02dc212806709c929ae068879a94d30cd41c14a6786220d3c1c14a65908e24ec3e34a638a16056c496896d0bc61a2a530c96d011e0a641c14a4988b6292208cc119061529762c685249457066429244659456119452e4a5f894e28b252ec4a70cd6194c3df4a5b838a0b8252cc61b0c3a108c2c2840294af0cd42e1867a93ab19244ea49a98aca26a252ac5c3127d294e1a8808e94a305fc3fd49af8d3e26ba527c4f9090922be45785530a921ff2526c5410d3e1e743d785530a961eac3db845b1359292e1c8839307a922be3f8854b115d29262a0854b0c26177c437446588ca28ac3d28a458d3e0d4c4bb4a43855e2572344c35d011d11965158a43148a1e94331846d094e139c2328688948f10ec21a861a8d131a743ce82b106a60b9c1c244658d3a138c0aa879d0f5e0ac4047846506aa178c2d784e1093e1a22522ca2b0f69290e2538a2b0f7229062cb866e947f0c4c1834a3d8cd628ee313847294730abc0474a378b2e23d251ac3f307fa1382519c4410c11139e4c4893288cb023c2f186150c3215a420c846489c7139c1fa84e2946307244e04a2f8c460b42516c6530cd528ae2538a2981a2285a513c98905a128962c482109447062c10382388387062c0e1820702e9288615981f180a607c250fc6530cf928763b786b9000d1c7e3b6871e8d9f1db43674a1b8bbe14e250cc0d5142f27f41684a158cb2284e25d866a94230bb416c47338e660fba507c4430795283619182d8941703440764a0986960b82503c51d0a3e2472502c4b508e9280e3138474940311041e649ff85a627f6317847493f706cc29849f986fa27de1548299011d1c2e38580868db31b6404349f584fe0da24f9c48b0a3527c6143836893df0b944f6c1c905c127ae0a2836893d3032c4ec49e7888214224f2c72d07dd278e09f836493c303444efc14b01cd2776146836893b7050407349d98282275e02380ec93ab192c48149d380e204924e8c0d108ed109e2138124939f070417049cd83020792397c7490d870fbc361872e939701c412149c984c605cc10949c7808e03a24e2c2c11265270e2a88441079527061dc85570a7926fe2ac81ea937b034416b41af86960c1a0d4c1a9001206ba4ddc4230b0e100a4dcc4a101f526de0438349136b1b743b48714936702c404746e3800e036435c876f0dc526c60d28193001d26be2ef84f90d0526b62ef899f0c3526ae27a8484853f0a7c04749a9877224f24d3c5df134b0ee429c49a3839214ea4d0c5df12c5267e15a82a1011d26761dc84848e5302c4130808e8d771aec39483ee93370b041674999888e18224cbc30709461a324cac6530cd1264e16082d493230f2404c83c6931f0344340c2d1014718bc23b401f83da007c05180568cff1a0430f867e931b197c17a498b80ce261a4c4c6290cd5261e047897d840a25f24c2c205011d260e2e5860093031cac1f7497f862e0c1a4bec357060925ee1ad808e92f31a444bbc4f90d0d25d61dc883892e7062c0f44971840e0c2a4b7c34d011d089610e82250afe08024b6c355011d25ae25a850892d30a9c0cc81f292cf196433549658c4e19aa0dfc18b052e06fc0f6496386a61a121ecc00f07220e4c1ec496184be023a4afc29d038a07c24aec29d011d256e1a7830692b30d3c34349578b620aac22d86af0c3925561dc853c92a712dc23c46e78ee21b9a4a8c2a3032a0bb40f4494f929e0a8c1538870929f202c158881c910f221c007494d9176023a4a5c847001d252641b85691075251e04383ef0db225163b8872a9287156429d4941827e0da249fc4e90cf124f60e4853c815316c415682430152187249dc4d9099a100a49cc4bf0cd524de03382428dc31c9c364c0870d921b8249ac4bb0a0924ce0bf82ce92630554047492f85560e0a496c15b011d24ae16082d09253090c11f81710425249e0a5836492470674491492588c2145a491c56b056607cc057861c9243001c04386bd0ee21b6248fc0070d831b0435f491d800e0fbc35f876d0e59246e32c866892331184159861a8e171b5c3b7870a922f0c6c180823e922b055c0474913864e05641c143ff87fe003a488c28706c5) (q (ReplayFast.packedGroup 6 0x26b2531c6af14c5139621984e4940f0e3c503498b8636262a51fc34b147d28862b98a20945715645154a65909a29924b4c56b12d1257e173895e92af15a44ab41bd806a06f20dcc035037106ee01a81ba88d70e342354523871e148a2ebc4330bad112e216844a87330e241cc44f3886213ca278c43109e10e6e1c4839a809700cc0254049806601221dbc037076d0ed601b83b4889310b4224444d885a1132512c3590d191ca621d8728875f0e441d74463886a118a2f6c43b0bd90eb61c883ac87630e441d845eb887617aa2f7c43b0bdd17c621d85f08be710ec2f943bb87260eea4dcc2671449045e08b89b886071a7c53340b1860602c45354a8986a61a741c24a7d940619aa535c6bf0f8e2966535892a8eb30d2c1be40b1860602c435f87d2816302c435fc4bf108d02c6058831106960df4173838305e60c0c3cd87c101a21afc3f186490ca61e6c06887d10f961dd452c87590fb92966329879b01a21f443e587750f9a193c23686af0fae12d4114846508f205dc2c68411072a2a343ec46bf8fa21f2c3ba869f0d7e1f5c4d887dc8dbb1b7404349b1896a2a3a35fc69d14cd0c0e0588303087610e4215878910fe1afc426876711ae25861a9868c8d7f0c0c3d780d110fe1e242158439087602c419382f306960e0c1be82e70fea1a3446b86530c92258445f86af119626c42a786bf0ed2163c3964961953a08a2181c0b1064e0b2c236811906062a7c53e83830d3e2584311864915221efa4b0c0b1064e0b2c236811906062a7c1be82e714fa0e0c34f8aa51562194c52c82c1125619a416780bf01a216340bb81250f5208ec033806d12c1296632988450efa212c3d188570fd203443acc54f0d7e1da42c78a590e5b1d6416882d70e5a29fe16282c30306247a3b4c67b0c0609ec3b446bf81a2194c2e385cf0b961afc3b6872d0eb211e4333841114fd1d662568a888d7f034435f86fd0eb218bc16282c313a2001c0de803b003a07823acc7590d7e0b4c0c1817b000e148c55bc4690c611da633c8603025e0a3c1a2c76906892ac642e87bf155f03444954a9f864e0d4452980670242049407180fd001200ac2008a9e954b0c9c357838314a6019c4928121094603f253ec30314f928be0688a2e94fb2a9442884b514f92a964b3892b096a03443d94a8d94fe14942bd85690aaa2a32181c0b1064e046423682cb06960c0c00580e31316049254ec1771106281431384650b1a2a724a2c4f107de25143a646bd8d7a001a54fc213047107a602681e8951312f41f7496192c2023a53ac54f11e92586101800e88cb12d43334229896a27fa058c22908ca219c32782cb0e5602c454f472b81622582114ca8914ea21843958a9910ce046418d84650452048407b8403024a193c23682cb01c600b454f80b5085208ac1824a9f811e0a5c12e82f105c11cae3958a898f922ad43d2472b8e5629d642182c115221e923b3c649155228b2395c46504be0cd443381190c9e198c1ac831b10ee2a1c04786490d66029c05a8125017e287c274851710d612d45528a8888cb1e940688ab10f4a2ad43e4846510ce0c6c39584b510d6055c4c3472b8f4a2ad43e4872b15320c6c232886710c229b40bb8a9f0ece08e4103830701ee0434201800f083e00c405589868e571e940688ab108ca1e9455a87c910ce0d641ab831b10ee023c48a8653014a21ac25a8a6d02ee29d2232c7a501a2219c430811908da0b2c55a87c908ca2ac4181c31b15321cac5578071045e100c07b83028e572a7c3b3872a956b0344559c4bf144d11963d280d110ce046423682cb08ca2ac6495884288cb0d5c18d808f00ce1194557c125155b00ac0714aab89ee1a1a35cc007030e1ae43b786f4955312f425682c105a2035c063846f0cb20b043188669059e05a42be891c954f12d44b34aa582ee27fa551c4f908b6122c2884a8990ce2a1c438886510be1dfc25a8a050c4e199c2c6858f0b2a090453f820515121faa3b3c31b0ecd1cae18d872b024a048411c80f70b0e038c20180211543106c05b4a9f86362a7611d8243040e01b40074229863608a41824a9b81e60bea4c2c20706091d9e11983048e570c6c4c282388d8303cc00386c10dd1175622e851289cb0fbc2ea872b0ee21d9a232c31b02420c0618082388233119408c84e4951b124c1dd89b58cf224ee274848489cb129c538879e823311b43318119136a24ec4fb84e4884b108c212823e89cb297c2724a6f894e19aa272c4a709ca259c42387c689cb2a34331846d136a138c253831114de13942118425047e081449683830d3e211c3f14a8d86960d4c2538a2d12ce217251ac4f90d1926ee34d89769277046425387c9108f03545134119894e28d408c884705560a8c14c82a91276023c21d843913621a7c345493b8696259c426808e908f0c9c0ac84a7108e244c1be869f0d5e0b9c4d88967127526c6215878910fe232c46b87af0fea03445468a849277133407f84a7136224ec06889ff02ee26ec4c584a7108a1df4425885d0fd229942bc8a8514b3165453f49bb894e090c11c858d13762a14451493b8f461ea449d49b1912e215c49dca951275211e253896706960c9c26684a7109a211c52980670f4603444ff8177048626ec11c4119946a219c430893b1536219c51a811904be218449d84a7153a019c52c88610636) (ReplayFast.packedGroup 6 0x2efe5c78bbf179e2ef211ac06705c6294c11a4bd782d218c25e8c5c70cf51cbe39784c2979f19645e686690cd6165c2c784bf096a12b45e880bf0186033c321886d11821f64446878f10322f543998125023e1b1c07782c7179e0bda5e8c64317a12f5619183210f852f4e3eb80db10c12f4659a886d1182239c3a2869f11f619245848b23176e2ce6020828f01da2e6c0f1809d0c0e172c59c4bcf866a0b8c11aca0d046a0df25e6c4bd179716543334bc9885a10c42814bc7871a0e242394bc5967a0e625e1c9d701da11e401d8398978310b42198600977f0b2c5a38bbd8c86236a5a3c28d0cb22d1c1b48147165a19a433585970b2a163c2568b4b1776033c07281e303ca00d40b186c50dee06225ddcae1166a251a5dcc8110ef220344a34bb7918222343c78946976b122c28a4bb38c761fea5d8c04301d92ebe2e2852c975b0c8c5d44bab866a294c33e84e912492ea6171899f070d273601d89cc974f1bd40c44ba585c628325d1c35305c60e025d0c1470d89087602080ea82f305e40fb821f043a105402f4b9f89f22494344868a973b247c5cdc1e502c6078a5cccb8d107d2c8e3248b22972f06f40f14b8f97121ef4471885b171e2abc41f4b9580e210a25c9c17703c92e4606180e8971f2e245c6c64311f12e2e469800d001620aa5c4cb6f170f18ec46d4b8586762e0e1468362954b22ec5524b6f96be2dbc5b24b778b722dda5c0c4550a2d2dfe4e3839896fb010409e80ec96f716d42de8b788b7316b42dc8b7991960034005800e96ef23d446185b3001a002c3b74b7588b6145a5b9c27107052dc631f8b6c96df18fc5578b6d8c7620da5b5c14b06d12da644589e496cf0b8c1be494b81b6252a5b2c63b10a52d8e16182c50306247c56f4b618082051c0764b5f8c761ed25aec16f05c12d6e16082f696b305141b2474996761d225abc1df002a078a2e4c6bd123e1b642e489e496ab06844304b5386762ae25a8c04703c12d3e01980ea969b01b43b644ed89da14125a5c42d0866181a5a3c339026e2d1a203c409080e11e25a4c71f07312d1e1468366968b10b421885069687104423c4b4184f6011c59fc44103c609543034b3d807600740f24b3b88ea103c23b47498d861d242624b1b96322c6a59cc6fb03792cde58c84f0966b0e341c48476966704dc19c836496632b8436b871b07322cbe01d80e8965b09e419b836296571a4c3528908965318ec4364b278c7623ea592c74d09e12c8e32f8b219622039a58fc1610f992c7609b80e696371b7454f4b1988ce125c23a4b178082052407540a18292028258ac04101d12c4e36b86d90e361af4234847508ee103c1cc4b11825204ac33e4b0f8dde054a586c433086219e2585c38d071e18c2050c041051e111c05043438cbe13bc1a14b098cbe0d042e7867a960f271c4314b058fea002c006876096070cec56d4b018896141a57fc3350cf52bf60d0819110552bee31a88f895f300240714af78aa228ca57ac63315a92bce09f80e693e7116c4f94af18b96193433c4aef81c60492576c467095211d21a1c3430cf92bae27d868295d300e40764aa580162a92573c33b13c52b9617489f7070d2b0e4338ac28ee3002c3b84ae382fe2062570c03301d12b7e19e833f0d892b164188ac495bb052c09f87d695b7197c56b45398a7214f413585ee95b3035c48e4ad78c9a172c33d4ab180162ac256ac63b11ed2b4e1948ad18b6a19d254ec00b15392b3e27584ef128d2b36020814901d92b2e023855103c92b26409881d0b662aee0058aba958f11a423a4ac5801a002c3e64ac3801a002c3f7449d893a03ca560c0db101d2afe06d8124957b001c38381fe957700343ae4ab984fe0d8a558c00d12951dc600687709387011c4e14aa5801a221a54fc75109e12a76006880e951f0c9441b4a8d872e11e2535c2830c11299e21786e1076d292e2f28538930f0c6c0338238930309f42c7894691470c6c49b489f8ca6287c1b283630cd604ac24b84f10136226e3648754912f17942c543ab875600bc2df824291270aac3578382861b0d64186488f81ee28fa445c2c3058a247a441c3590609013602680b6910308141038757011d01ce0148072835b08fc11c85a50b62003400581ac90f7219c104800b040e1fba201c31b130d0eee21b83ba876f10bc1db43b5885e0ed21dbc38b076d0ed61c583b4801b0034201400b8016100a007c897001d2186445800e9057227c00747a98f52003a407c89b001d1fbe430800e8f9b20ac00747839126003a3b8c7cd001d1dbe447800e8edb228c00747618fde003a3aec80f001d1d6e43d800e8eaf220c00747539102003a38cc783001d0ff61fe800e87270e4c00743f387e6003a1c8c391001d1b1e38c86c68e131c6438447018e321c02379c7190de51bb638c86ec8dab1c6436a46d18e321b421f7c75307dd021e3a98086800f1d4c003446b8eda11aa37ec76d0df91bde3b686f68dcb1db437247258eda1c923a2c77113011af63b886bc8e831dc43b0473f8ee21d1238ec7710e391cc63b787308db71dbc36d46d78ede1b5a388c76f0e211c0e3b787028a471d6c291473d8eba148a398c7570a4511ae39f846a8dbf1d0423546db8e7a11aa1f7c73107dd021e36f80868daf1b5c04346c58db6021a003c6c5000d1b1e3638006948f291c52549ad8d3e))) (q (q (ReplayFast.packedGroup 6 0x1edc2c78b9f0f7101de03c8b8f0cb22ce40c480770f16221445c88330582060446f8c07138a24ac3348815019205e419387d4830322e4442878b0cb230046034077971e2ce403c818906be196417e8aaf0cd620a441787c5096a20d40c0883b00ee201c193827280ef196433584bd095a12d433482fd0b2607f406180cf00ed09ce418889306a621043248baa83032abc32c866b096a20d425e84ad05fa1f1441886690b1e165c403832704e6060442042738f8a201c193882f10521ccc1af8b1e846b01b43e6418186a60604489418983121e2c44288b9180a20ca0c4c65917de2abc17e866b0cd21dec414882f104e12d425684bd17be2cb459986d9128e1b9c2be857f0e6a030c06780f318321af203cc079177d06061548a60824f0ce4093836482f319642bf859305ea205419a892e80f32ef45c786591672060448d8079031219ac06780c3017e0bf41af8659096a12b425e8471046a164c0bc8c0b00ed05e63e58323112a21fc5d4407793ca05e403b804105022e720bcc7450de22c8c1398178846b2f545a38bed046a0b245fb8b911179062632c81890cd50b262bd82e30e2e2bfc1c0418985fa246c1af8659096a12b425e81890b2607f421588c9175a1f420fecb15165d06265ea8b4703122c3438b418997aa2d1c0c48b3517ee15f42bf82c9162a2f54570835f03fa00ec07685d1161d07f65ea835f0ba207f436c86e7153506265ea818885930b2455b4b2380fe054c5a742fd8cb224e20c4cb230e2d01e603c859701962f5417e40798cb219ac59a85950b2e163c1af82cb0cb212fc25a84ad18160fbc3618b2f0e0e1be4375807b00f201041478b9b03ca07fc0c48a9b167a11da597cb350e8a039c59786f108ee054c3178129024f049c17b4b2f965e2e9a605c64311812e9e59a86bb18212e8e12684e4972310b4217881111820f1c4ab88a48ba3174438b4b478c921c5e1718ba3070e208c1558908846b21fc40682350f950bf605f82fc8a4328745d342fd97ea0bf41a3c6430fb10bf632188c3046907f61f586d9010e1b9c35e871701e60b1c29081fd0c620bf4324834683032e3c32c81810cd50be62ed868283032e3c6058659097e12d425684bd168e164c612886510be1dfc399827302f201041408b9b03ca06045c886c684e7279413980c3019e247c16381f705f604b417a42738e66039c094812701d20be417b803b03ee0b2436341798e661bcc36a89e50d92054c13980e70186033c0bc891e984b2f7c5968b331839308e06d8752984315ec5e74c1b88662f3c46a4b47971e302c5ed84bd095a12d425f8b470cb22f7c5968b331846306c19687d10eea1f2c6108c1e984712f425684b5097e19644088779101a2ee4610c6c50dba15f42bf86eb0e6a030c067891f01e6306260dcbdf165a2ccc25e84ad168e306c60e4c1f8eea1f2c4a34c1d8c862eda5cfc5df173d306e25e84ad096a12fc32c83e707d615f42bf8735017e030c06786430fb21e3c08f86c5123e03bc60cc2c705f51cd657087350d8a1b743758a9b08ee18c416382c9123e03cc01d8b3d05f20d840764c15896a2faa54dc62f08d22a6a5a3c2cb168e2f6a605c91b171d2ed627c8bb496732e3c59c884f181630544124c17855602c260ac7a318270344422877d05ae2a44513818302f618bc16284bd143a2744608c71b16fd303e25a8a2c981b09e419e836298172ce45ff4c0997be19a4337836906c6195432b84bd026e095c4a34bff8c86214a59ccb8f16721ec43d687730f4e19645df87a11256266c4b38669018e035c0bd84b5082612b436387b30ece1ccc3df858f0d361ee25dfc6430f692ce65c78bbf16721e2c44288b910662ffc603c2c10cb2271449582cf12ce19a406080cd02f6104c003891f0e0e279424d82fb05ee093c0ff4c0590d2300e1608b2d16662f7c49582cf0db203040668bfa97ff0b04442878b0cb20fb45ff88691802237c34e88e50c92265449582cf0afa0304066817b0dbf18c436386de97ff22e4442878b0cb22ffc46c8c0311be1a6c4728bcf0af62652601c6591803163c3344bff8582052c168836901820334145827916660b3c5fec6d917f705ec35e4b398cb22ce455786690cd620ec3bd8829105e12d420984ad106a1abc34d882710822cb45998bdf179e15ec4a342958db2021c35e870f052a2e6a5f3c20304752ce632c8bcd17de0d7c55786690cd620a441785970b1e12fc25a84ad100e1f1441a8733064e1a7c4208b1f967202fc06180cf024a01b458f4b398c922c243a28b3917cd2c7e414877b163e1b1a5f7caaf168e209a5dfcb8f177e2ef432c8b3117de19aa5fcc70f05292fde1f787650b392fd6321881897e7190c47d4bef896a2fba5f8c06d10c12fbe5f586af17db190c47a4beb8c86239a11ac23502492cc65988bda97d30bec17a812d01e52f9e39986f31646054c0734bdb8c8621b22e8c3410ba219ea598c659165a19a433584b5082612b45988b3317b62f7c5f08be30d362f94324833b0cfa227c3c0894497cb1e64450894697c71e4c44a894697c31e34444894697bf0a2c5eec14706d12f6e21988bd11922f3c34d88d4966319642bd8bcf16612d863ee832d10392cc63218bd88e6b2d8457086230c42192c17a847706721b5c5988a670e6a011c22683ca97b323d4473869b11f52f3e324833b0cf5) (ReplayFast.packedGroup 6 0x71414e8c6b004607aa635c08900ae257a1abc1c506ae0b82634c32b09be19d2633c243047a0c44109493d86fe0e0414e89308887110c1e64481890224f2632c6530cf12e7e2b88b9f0ca1318e3ec80db0edd160e1ac868483f317140fc858298c306340cd882a98bf08f41984c5d86b225da23eca1b0bbe11f43414c5b8c3e19a262cc6370f61315e2208c55828212ec2844c53838a0d741704c51854a228a627c5971329313606882d494730d2c17081c51472311252ac3b9134a29542424c4b8c9a0cf42e9867a989321a41438814988f21b41438818988b0c4c498837c8d331a6443b869510e1310e35486ad10e1310621e8502987f0d2c1bf4c3d86a60b841c281c5126130ee2c6861c8d331a643558908987321ac35588ea986f10ec21c868280a7014c0f94c35829a0d8417a8165048e248201ec0cd007a03b20f7c1eb015a07ba619c0fb0615264e06889929863035406487b08fa7194c5094771833e063c1c9853c84d31f4c3b8426584ca09a40ba4c2f9406199a616c69d06a60dfa615c4410a0530a62e5852e984f03244ed4c258f46308625d8c1b8192289a5dfc4b1177d30663148668982717a41aa86849823025c4db4c0984961424282809f025e1b1237ec6fd0d89092612682490a5d301e06282d0980b177c60045d98bb22692601c5551435300627c869b0d052ff6316852e97df13e43454be582c60b3a5f0c6550b2619a24b2c4b512ca28124c0c2910b2a2602248c4b50a090ade24886a908b60f541ed802500aa02ac05682b70a32127c5234bd58186033c35e4bcf89562efe32b866a976b19ac3348413175b12ac4f24bab851605341b44ba985ae0b3c066888a974f1b6436286bd111603041684ab782aa294c55b493d8ac624f25cfc35308ff11fc3434b9d83c62f7c1b4836304a604dc4db4b91867a0cfc4a345478a8e17343034b538b1e2d4a5bac27d1302251c5a9c6550cd12d1e2e785c7128d260e220854513052ce60a0893496630b4453f82d6965f18d44294b238296277258fcbdf15bd2bfe25a866e9597184c394861c956f27dc1bf4aa98882141a54dc17f03c929862748506949b196c5264a4f876e0f1a526c65d128d292601c83ca93e7197433c49d9819227624d7c3990d8e1c824d6c04701d525764ab8a5312ba0dfa4abc155055e0e1a49bc283159524be1468aca915f04ec1b247cf8c4211a429886bd0e460ed23b3c45108510ace13182b28dc300744e842b382e6084214fc2b3053d1b7e0c18bfc8bbb14bc29681b50dc20ed2223c0c905a10f4e21e861685930c9c1c342b78d52116c248851a85030bd417b857f01e61bb43994273902e0c9c3eb41fd851a25020edc447029225aa03cc51707a6145203bcb8f00ee15042a9854b0a9e01e43be88451096213c3d188531092215442b8643104a03444d3885d03fa2f7c16b82d10306076c4458adf06c501e603b854f0a96154c2a08b8f04e601e43d8883311b622a446e88df056e23641408957138a2052140c28110d10ade16088b9110a1e2c32c89a711ca192451682d10956301c06080cd059e19a40bd857d0dbd0a0645c88850f16300a03cc54f05021e9c3b987ad0f421ee455387b300f2293415b40798a9e1ee42a987ab0a82152c3db87b5154e1ecc22d87ad0ee61e9c32c85dd0f3e16c403c82b78ece1efa03cc2b700f10a062a5854f0aa61f3c32c854b0aa615041648aa7126e0a045578669106220b441c88350b1a116c35786130a2e26b42e184e90cf22102140c5410c9224bc2a0828113e626bc45749f38d3a2ed24eac4b514e10b2632c854b0aa615045538aaf0cd219ac3bd8829105e20b44138835082612b45ef8b2d1666251c2bd8bcf10820b245da492f925e23c249bcaaf106d1f3e3c98895119220ec45888fd01a21d9c5138909096a23ac245872d8772293a139cbbd04e62efa2eec5dd0f4909ce3968b8f0cb201dc2a7854b0aa61504553827306460bf43eb87dd0fb21f4c3e787db0d5e116c5ba89ad0cd213a449787e30b1a19e42e18612925f19244ea88b708b6122c4e083b9039a0f6c1ea8025072122ae25f8a2c8e6b1b242cd8593095a1cca396cbbd171e01dc396854f17da1cd4449c64311862ea239ac54f17da1abc5f58643096a1a7451688fa8e5b09cc5df45dd934e2d4c3df42b78d3617443d94273971e01dc32c82730bba19ac2a78bed096a12b425e891b0b1a19642a98541056e1cb4431887710d6116c5ba864914aa184a396c65917be2cb45998c1b0e5a2d4c2c98be48e5b2ee46108822856f16342a585410e6a2f7c5968b330e5a0adc40d88c50f2222442c989468e5b205c2c9872c8e6b154c4318a4910d50ade2ef853b0c261854230825d056d1cb645e8be08e2f23c44f988b68bbb2e3c03b854f1661174625a866a85931a6c140c8ab134e23a2139c5530a96153c32c82150cd619a425a84ad097a16345f68bdb1662190c460888d04e62fdc61088fa84e7150445688f311ce116c03cc5df0c2501de5c78077109e1e8c03c8c13104907f642180d1109621143be8a91137a289c314817f0cd2202439680b10b1e0aac42b4189855224da0c0c28d1812180a0bcc5dd0c3101e65ff807796722e3c32c807900ee1ec43d387730f5a1ebc3d082c112560b3c4b38669018e035c0bd84b5095a12f4554891f0f661d9c32589e50f7e)) (q (ReplayFast.packedGroup 6 0x287c19d8ab106361d8c0bb8cbf8476090c03688808ec721fc3c482cf11161d8c2ce46db8826194c43f878908561b6c167888b0e9e32f64f2857b0cf619e419f84f08db711b416687af082621fc21580c90182130c39787430afa1b6c3184cbb919632cc13788cb197615a44614cbb917e229c3d7814b135932e6577866a925f1924497869b11ad32de2bd8cb589e219e2308c435087209c430883690262145a4b8c955119610d421c843b0d361864345827112e109be465826f19671fd42b588c2991b065c6464a11832a2842137c26f119d32be3c4842b06890a560bf8ca9019a0b5a137c54110ce1ebc13788bf052a32b64188b178c86230a14ac2951176034458b8813194705fc16b4b1781a2219c4aa88cb086a10ec15586190d4a234c05884ff8262039a14ac86712aa232c43f8789086e10ac21a84390876121424488a7008e18f44698aef138e2c5c07581390c8a20c406080cd1946186434e88d70c9232a414a8c8b09fe28b2654c87f0f1210ac273893317c212ac25c8b68994709c415581e502fe204a137c8cb086a255421d86af0c321ebc2a082ab102609c44618569114e011c0f2817f04dd24be324892e986f18d44614757834206443ab4aef87f20fec21c83f108761964329825f156125561fc83fb12aa2ddc46949558b1a0fe41fd843907e210ec4aa4987850a251a4b8c33506c5255e31a88ce92ab265433488d70cb22894558493d8d1e30da497cc3711ad09be321883084bf289446b42378626255c4b7893c8387070c18d8207131608dc137872b04bd17c646d80d10f6917ae46f883b0f722754475426f950e16dc11f425f8636262c1038cad110608dc1fb8971130e17ac12f87fb10da2e0c47a425f8696081c18d898b13ee08e40c8816f046e1094657800904de24c45774237863625c4103898b001a261411b823f0b162a1c12f81c30be108de11b831b12e2081c4c5898712aa21b211bc1c306be25c400685a50636262c1038cad130a08dc33189871951172625685c88ac3046443441c383860c6c4b882071316261c3fd892f0636081c6518a8704e232bc4b8898b130e07340ba81771106255411b88f511b621b447d8cb30ac223da659c6530a9e26542c7859517060da460681e50cd60cfc04a8cab895a2eda497c31b040e328c54381cd02ea25c44c5898702ee25540e187fb11ea21b4456892f0f69328e0e1831b12e2081c4c58987039a05d40c881ad130a0cd43fd88f5040e0c6c4aa89711316261c655495586360d2c4c247658eca0c6c0048971040e27dc4c58239032232bc11b866315de10942704765863624c41a689848e570cd44c245f1910617c22b0c56112a908de11b831b1316081c659459f84c217ba11bc2370636081c4c58971130e18cc47b426581a21eea11bc237063625c4103898b130e23e447a85b904ca064412042378636081c441831b12e2081c4c58987196a32bc18d800912e2081c4c58987042a09c46518191046e32dc2a788f91182223447d8649060a0cd4395859f197200322cfc5790b16170c33d86030c0e197420583ef0eca167a65cc4df15dd32de18d8971040e262c4c38ca303161fea651c31b12e2081c4c589871946090265ac23f1947328c47c4caf863625c4103898b130e18f447c831b040e262c657823f0b1a26544c5831b040e25c44c3888311f532be1038caf13160c6c4b8898704e227dc19a836310d932ce4b8898711f132c626e8124995f0c6c4c24cad9516288a655cb8310d932a619a83590ff623e447a88f3194e2e0c43b4ca78ca62b5a652c4d50a25261e0c989870481328641d828d0fcd0996103831b060a262c4b88a8704ca06b24c3c5a919410996103818b130e09940474ca38b7a16ac00641ad847e16dc0d64ca18b76003264fc7990d2e1e3264ec90d11da1a6c4824a0f808a283a64dc0d3111525c618d80f712e132660618ac68bf3197427586790bf2140a64bc34d0611325616082fb059e08643344c93830a222a648c4b508f1323e2d18674991b01b41214c8b8cfa095c33c420d869a08341824c89840a08e2643c0f7060d32162c38304990712e43374c81830605ec48f4c7f8b5e16845c546ef8dde054263ec4e9144931d618d83069887178c30a4c3d8b6e16945c54c1f81ee1292604c2e718791f3e1c687ce8757032c63a42bf874e0eaa15cc2b901120afa3b4cb0d0ed12dd61488b7496272cd45894b1b88622c6a3e7c62b0f9d172621985c8968f2d1460443ab80520eaa55bc327156d2d062198b468aa315445a04acf88622b3a51cc2e714712576173895c97c723245f147718fa2307a2b7c5590ee10a76173829c8a8f09ec2a342b78ade0ada61cc2c1088d07a615281e883130c9c0c44a67806e299a564c5b915912dee6218c388bb315742ec45b98b562dea2d3c5a70b712b4e3528ad29577204c55d4ab1909a2ac254ec8cf153901ce210807290b32cbc42c4c7b86362d34092422d91ae002c1164c79964e243a5d7c46708d21b1c5d74c7782e607425d7c7270e660ed45d74c75897e11d22a2c205060910562208545078d042620a810898e715c435486509243011401f892098e31324269800c845b235c006876c844f01940178023045a089c1188307016e10a408980fa98df07244af4c6d855e014a0f4c19703d131ae2b2895492bf156429e429d92be) (ReplayFast.packedGroup 6 0x2a1e543880313aa1fda543c2cb0c4629fc59185ea94ff2a444714237964623d201fc03f046d070e01f81c28ecb00fc3b241ad807e06b2531c03f18e1294e01f8c44936700fc4d94a39807e28e24aec03f12b9290e01f8c08947f00fc55b4931807e24c24fcc03f15c90a7e01f829e93ef00fc4fc400b807e002a4cfc03f1515003601f800c931700fc5294689807e1a224bdc03f12f525b601f896c92e300fc531496f807e2a1a4b0c03f133d255e01f898a925b00fc4964403807e100a4aac03f12dd023e01f808e922b00fc48a445380e208e4212802b02490f762dd89548743013c1d0845307b90e9e06e83a708f525560d283a90a4924f61ca847a925f21344704921832e07b4012802108f5235e01f8a4291a7187c2e848cf8c6a1fea465c0c10d8d231e31a88da918713d42668c1e917f18d443648bb8c6a23d2453c03f13ed0156055805490ff1924311883110fe2a44470487f8c92219e418884d8c8223da418c6370c6a188c409ca9111b51fd631a88f28f5f18d447342b787720ada3c4c63d11b51d5e47b872b8c76242a37ec8ff1166270447b45398a0a1024283448186760d9221dc9d511c110e617584810ca1084e0048212886f0534137c29106d100fe01f86fc84bf0b9c170403f807e235c137825f10cd10d61df852c81170a8c058403f995a10dc61b88cf0c9209bc433808b007e10d431682c1109a0d2c17081b10392231c2a18c28886b1ebc5488434886f09bc43382e7011510d645d864111850fee17282d88117022c3fa43f985ee0d8c093866b09362dd2137cb1701161fd421b843b04de231c0e4853e84df0fe4137884d0cb210e421d86690cd60fec19a868c885718c428f818687f720c4137884d0582196401f812710fe1e2421582f706c6126c4c043f984de213401f8b0311ad09be13788d7086a0cfc19e88c311ae0fec463899511ae00fc2ca858f07f2194c01f887f0f1210ac57883690cd6125c4c043f991ae0d7c43f8789085604c41fc88bf029a251c2558a2c87f30fe44ab443584de235c329803f15ae231c1fdc08b0fea10dc0e4895f11850fe646b8663007e17d421a84390c9e1acc52f851687e3165464142ff8b2a19ba045c2ff0dfa00fc58b883115de022c1fc83fb07e219a43358597094e230c40986411176174425f88bf04d205641938a3f023e2134206c0bf12550bfe37e8c37007e2bbc33185f5086a10e421d8867051a230c32088bb0ba222fc1b183690cd60cd409884a70d1a1acc28b425f887210ec4b040fd8b2a1304337408b87f203f404586fd007e1ebc1fc83fb07e20bfc12f86690b2e204c18d831104d207f4433425f8dfa10e421d86530d1a235a045c3f9011603f2046c1651579022e12f808b04de235a045c6fd0ca619dc01f85971026022c20688c7011a1cac56b408d83a620c437e803f118614e461b88cf011a074432988c715ae2bc409785cb0c920bcc1688335186e233c3d7803f0a9e074c316852f04a60b84178835f01d2010465745398f5e034432088ba881b1ebc37e803f1186149c61b88cf0a9e235c32986490bea10dc1fd843b0a7e14e40d88557114e011c0f1828f04f617ec2ff867b0cf20f2c0978a6684bf1bf421c843b132a097a0c0c5970cd1022e3d788cb07f203ec0c08305007e074c2fa808d011610345d280db021a220415d8b66881b02341fd840c83030c1404683fb030210360b8875704210606433803f051a022c0e985f5011a0af40fa8c37119e1bf4331854f10fe1e2421583f901f603fc46988130b2e2f8411086090cde19a45b58181081a195c39748d3807e17d404583fb07e2220403682430c8616fa465c3350696219c5c1803e8dfb234c31d88c2852b326c16b41bd8dfa06f2137c4390876289201fc8c30c6a09bc21d843512aa232c01f861712420a5445f87af04e20aac5b58866852b22fc3d788d3102624bc43382b10fea0a54656492f84e22daa490c7af04de234c21d843512aa232c01f86130c2e09c443f878908561abc34d886711ae24844098a2d06d2051c09b8363132a2f8419e859b1982251a490c955119610d421d803f0c2e0a9c3fa826f11a6184c34d88d70ca61abc43388cf125e13f43d7827110fe1e242158a2d06d230344ca8bdf08262c4436486d90eaa32fc2568cb70e891b6e53f89bc8c232f5436c426f807e255446584350876185c30986a50d4622fc433827116d61eba01fc26f007e234c65d843512aa10ec46586a30c3209c41fc83fb07e224f446b86db156218f445d876304d21844253863f143220c2308c43512aa10ec46586a30c2218623b1c4db063e19d236dc33b06c500fe13788cb162e20c436d88130ec622fc2a088c30ad615a43fa88a702fe09fc654803f03c91d8e2a088cb10fe1e24215897111ae230c2b585690fea229c606817f126609fc16182c506c6079419f89208db709bc58b8831119e232c43f8789197232ec27e892f12e2235c4ca84130db633043b18cb317521eba659c183196533062568cbf917610dc21c8cbd890e121236dc97111ae265420988cb094e184427e895510fe1e241fc808b07f60fc436d892b05a20b5c558888b02ee1d8c5df8269063632fa3b1c74f0ca621fc2158cbc8db71b6c45d80d10f5d1b6e4b888d7132a104c46584a70c2213f410a895507f2022c1fd83f10db60fb45df849704d2)))) (q (q (q (ReplayFast.packedGroup 6 0x18e39580af0ee61e9c3d68b07051a153c4f5879b17461e8c1ac82e10362073c0e681df03c6023c3d4817702fe00e4031879f06362a6418380f7001616ec1d489cb006202d408b84289747187c3118127165a10dc58bc9210db12c1e3958649015e1efa577c31310b1107620e84e0956f16bc2d08a9c950f067c0c7880e94ff16ec2d48a9c94931a5434b88ea945f002c006876e8c27184c05a861493e3187c5a98bcd13c925ce0e6853c9243188c16882cf0032031c5fd4911827630d2433c0af0f691cae057872b0f7520c62bd8ba28e5702bc29bc6350f690e861d08a9c8a0f13ec34340af815e141c5228cba815f02bc55b864b11e602bc55b864b0c46190454888dc83d3314420141bd826e2e9a057c62303d232ec55b80af037a2a4443441bd837a07243118c6b0e56177c53f8537037a0724311895f076620c454888de906306f42ac8623162e153416882cf18b605dc2c68525072a0f241e380e50bfe0da2395c1bd0c46250c29bc5f105a102be320886d0c8232ec0f481bd0392141c27c8487090a02bc47c85df0a0e06f431182d101921f6462d8537146e2062057ccbb0c82141c60088f50a0e32ec0de864109f21a3419a862305a203243ec8363015e311a1cec4c9073907a62838cb30d2207a419a835906ba18f427c86830bbe28bc28384fd0c3e188c4a6884f10d2237c16880bf01922e943ea82f71222055c0778815065e047a0f4c9790a0d02be27c8487090a072429b868d06ba1a2416d8915054a07a46528393015e25ca29bc4d50bd214dc0478915054a329449080af0726062c0f645078a0e1cac325886715de141c3118a870e56192c283883110cf28bc46e48318e56141c65781bd0392307c0a58a2f13e222a446d855912be14ec1d985df11be219c4188441102a0da40cc8271149207b24f8c9c111b520c641888de90cf052c28389f111bd20c62a688db13822c5a283c5071062219a283c50715df32bc0de81c906a6097a283c50713471904436450790ce192c28382369063192c11b4507995e141c2ef81bd0abe268a283cb070cc620c435b8caf0c3e190433488e702962dac1b283350d0e13a428385ff11e92b8e31e887494df07242af8ae28907120c5124a4b949623d2531c0f70aa1292e2a688ac933b18f448741bd837a28bc3b2ccbf0fed0e76269848714c6002c1c98484837b06f43b28353073a1d9449e81bc8ecb2bbc0de839d148a1d9249ec69f12ed21fe4e0845d039e023a3b2c87f0c46190465c472d81620aa4201471d891614622bbc63b121d1546005800d10c10e76517839c8a7f229c4e54489826226b223dc55311590e8e00581a6873b2674395839d11b20e8c3ea8c21074f2e1c47143a391b606f432588dd127a237c2a7861f0c76238c1d188a9008e11042a889c3079a03341db87230e3a0e6c20884b90ccd0e8e2ab89c1077226940e781cd149624c41d18313111e220c4438aa507ba26e21d1c84f152e01da1cecb070c820e744738c210fb10e7632088e70c821cac32588f30c8226741ce81bd127a23d21cec72b160e19044ce864b106217d42a7878f111a0e742bb88ad008e270c2a883b3076e0334060853d0e4606c435e817b03c10e760de83530c3e12241dc848509f60e9c05f839d14de11ea1cec39d07460e440e6800d0bca14fa1d3c62312560b4c4298a8b0eca2a643b783a7001515462a8872d13852c1e32089a18c7a23e24cec87f19522392396cacd1812275a395c83111da1cb4418872a83130624201493d8d3a2682396c831125d0e9e26e83a6837b188c0de872d15221fda396c1bd197d08de32088f2837b2adc11b8cbb037a24f443480d1160e13e4325872d10dd24f627c864b10de121c24283b30772218c0238553138e02fc06487c909aa24f41e4472d891626720deca2f156e08dc65d81bd19861cb46638cc511b613e42438485199330141dd4cc58c96331460288dc998b13e434d8487090a33141dd4cc791be190447a472d8c96187c396869b08b613e42458a6f0a211cb646f872d11f9330e0de8ab70c9608dc65d8cbd1986240460289068e5b123c3964cc38c9613e4341863d198533162aa85df05bf1a2c16f853a998723742ef88de9983330c46e4cbd8d221a6c48341bd956e192c311828d0a9e2d2c5c1836905a22f7c167812901ca05ec0f1803504a606f255bc83111ee188c5488ab696cf13e465e4ab790620f4e32088e0846f188c11b83d3150f2a4446c48138c76239a1e9c237183e08dc1e987f70ff6275431d880287a708dc40983d316ce23e21e9c8130296330432582371976188c5438ab71522237460185df0aaa330c1d988a90aa6011c4fa8369102a09c42d883d30795204e11b86230c76204a661c8df0772300a660c237106223b4470872b91ee20c44ea872a846f08dc65fc6410ff508de320886d0c82219c473814b046e26b445642378c9623cc65d83b9046e286e2ae8a1a934f15744d34cbb90fe188c6548cb995222392659c87f164d32be43f88f119522394656c9d518f132a643f8c9b8c8223ea641c637118d31c63448c458d0a178c0474c378c6a18cc47c4c1f945e21a251fca3f13f1302609c8a66974b236426d87d496cf275446d4b17945e22a2581c3350d0d2bbe43f88fa95cb0a1c5b54ae38bbe14ea55bc5f509fa2a1a558c63b11c52a2e5288ae30fc9) (ReplayFast.packedGroup 6 0x1bee19f833d0ca61bec0688995161a163c2ca8a7117be12b45dd46fb851a0cfc19e8653198a13f4639854f132a2c342c7859506d224e45168911095a078c01a86e50c0e172c5cb86fb0f4e1d120fec1fd1731274e3f0831903862a546498ceb09b2274a0fec1fd19572fb441d41fd83fa31dc3f34771809603aa0fec6a90ca60a346558cfd161a0d8c19f833d0ca62f3462781fd08da27745168b5317be04c425384ad177601dc3b88bb9017e0c6c321823499fb0bac4674cab97060cfc19e8653179a2f7c5168b5319551aa635487b4922300cc4884c7385d61eea467c64310791aa632187a08ac716ec2d48ac485d718d431982ea887318e421c883885d70bac2b144398ae21aa421c42eb998a233c175848d18e5158e47a8639119e23e43c7888d118220dc32987b519fa23cc2b182eb03920b8452b853a99fb339c6534cd5826e335267dc88b174e2e841374cf989ae16f433a432f89b60cbc33a4c05899609a2467c63315f6233c65d8c050a6e33cc67c8635111933e653884a711563314354848d0c6a1f6467c8ab910322abc597840308c2055c28d4cf98f1e2d8a67bc12b0ddd2e8609b8ba0980b301457d4b9797362e5a602c8bb180a233a67ac5fb06c530166028cf38c6a2302602c537197618d4446878f180933c631c8836846b070c11a812499df18e43d04ced808e078a675cc8717151b6e36d8a9099cf194c19f8ce719d31d744c0899499cf034467384bd144d339e5ee86530eba2d4c5c84ce5803a222a0deca91137a0b0c0c18365181a2f7c0de4ce3937a060c0bd8ba696c72f7c5488b631379338653884bd01a2263c1cb8cdf96a62da266ec00b19b7136409240538ae60a7c02981c503d5014e2b9829f00a6023a66cc9cf101d2a061c5838f0a591d76256866a83230acc2008a80831b06440ca818d03361d720c8c7e50342064266bc24d0e1533560a386d899a72fac41a4cd18c7223b2662ccc506be11b422588350c86239c662ccc506be11b42258c0f199f2db441f4ccd83aa03b2649cc930fc1332e1728802998b303c31f8b8c805300a41d74cc385ca1fea560c81f15821f7a65fc9cf18c532ee31c8ca4832306443b04cb98fb220640e1876e983f033c60f4cb3840a06b2657c1a5141d32a62d8861c994b18d441b4ac183862b02649c0db1055322e023855303c931de32187fa98d7190c47b4c5b827e24823a4c74914052f5606d800e965306cc5ea49218196039a225c9210f4a21ac434844b13aa21d239dc8bf10e51b46129852e88972484594409988f214240768099080e0f0c225804b0da21cea628c06d0fdd261e5f0898688d7222c2358630988f05fc5fb4c3597c22da2156c403055a228a0f6c03903d9307e01d80ec980b26f40c1899501a216542c78b69944e0b442568b68974b2a4464989bc963f1d5427849e18b56082411d470b8e160a4a490cba513c21ec446c878b110a22e4471814b06d224841db8271109e249c4ca8c050b1a086c0bb8815063608ec4518205129927865d289e10f6622f4444878d11de0344168865314e218bc16182c5095a12f416b89d1132a00744458a1d13ca1bd45f0857b030e2c7c33d49e193c2303c3de4c098392250a5d2cba51025301e04b8015174d30160a58ba915be300e04b80ea97f7222c167438d871a0e2444289d10f4d2e9631d87b513c2236a268c4d115892e8e21984310cfd2c5e0cb81ec89a30c7c2684297852e3222583c88b02fa0b3a568c63b10312b1e1d28524948b06943f74a1b818e2b1a395c32f15a1134607b84d08dcb0274377441d80da049408e80310942107236fcb2d0dbd036637280d8876f24ac1db899a8de31bc4311c5d10c451bc660686f106ca1cac1b441b98d7a1bec0dc43b780320b0419d865f05ee12041db8362941f16c44b7824293e30c14170899184c631da4afc2090b1524863ea87d311c5244604a86ee90ff0a141b448678b662b12268c4d1023d1cae1458ade8de304d40a186c48c47320414a45d1858a301a272c33f115d0a5614a82ce890701b444341519916139433c40af875200c2022c0af0e56192c3db8b0702a2301405787b9015e1ed439580af0906072463587ab0a9a1e9c3d680450c3e188c4af83b30c761ef432087b105a2035c3358471095a0f244c889f10d9e0122241c045015e1e72226c3c9132201221dbc0b9122101160228151148a2c1a16fc821064e1f820a8c0af02a21ef43d9861f0f6a19042e887b082a302bc5af4063801600343d440458e562c1c32580af0c3e188c022806309fa121c24587ad0f4e1dcc3d287b10f56154c16f81510f790b7e3488c0512ee1ee419a8b8280c702bc3d2806310cd054616880c7059e2484334866b19021c8c39b8413095a11c44f883b7078e26442264063808a074c583872b0c9e02bc16582f10f6619043d8849300c60ee450d87b8822f04c44f34045815e1ed4057872b03a6193c16582f10f4a2c1c08b84f9090601143dc85df0aaa1a6c16f404588da045c27e80af0e561dcc3d3864b0c46153c43f87ab05a227745c18921186204a439186f1076e054404e8045079521fe1dc8557138221fc0e781cd07b6023c02787a8890702bc32087b0822f02bc39587730f4e1eb458387b30c821ec403187b90bbe155460189a507661eac2a98a0f022e120c3d141178c3e188c0938b2d162d)) (q (ReplayFast.packedGroup 6 0xb5a000ca2d095a12f44c38b99132a2f841b48cf5128e279438480930dd200040c282248dd32c1c48f40638386018c26c86e91729233e1cf88ce95ab1364517432f8d461f14197880695831a8c3f2832f0f81278663d8cf913c219d43b18c0488ef042c324847690cf1a8c26d831f190e1d8c6478b76889720ec3e286a309b60c7c3b18c87191e219a175c10b0c9233143d842b791561ef20dec0ef020d042e675863b19d6190415b890b19d6238415b810b037a33dc42c41bd856e06f445587df020a2414321883d05d62004225881f033233ba225c10b056e22643ca88cd0ca61d745f642eb8216034415b88ab0fbe04146788904837b0adc082890506762164321883d037a200445587df0896207c0cc82a70b620bac18d89ca8897042c22588d3828e21fa225c10b056e23343ca889919f506f615b81bd020a241419d88590c8620f42b488cd0f2a226437887df0896207c17581c307ba0fca225c2b7113223343ca810b13ea051c67d42eb856e0cd419d8ac110b10ade31982b70c7218dc1af844b05d6011446942b78c6e18e415b804505d6231a469c833106a20fc46982ea856f0adc0de4439862e1f1418d8806862f0c6418b87c2856f20cc08282eb1076193441c8439056d06f663f8ad50379112e4198045089620ca63fc63303792fb6329836506c604dc0a382750d9233d433448cf8b5e1492418c995145a104c24b8830837b2fb44858ceb021631fc467883d19fa207c1e98199008a06f42b58a8319ff0e544c74cfd97da33ac459890b119e20f41e9810b119a1e5444c8a71097a0e5a67dcba515bd0e5e068898f072e30d263fcceb0c822fb463f8859021633ac4708cf78c862abc41e4c7f99d6190463f4cf58b36164c3994c7f98fe042c5f6880119d6242c4708105115624143ef8643107a0344678cab905ae207c0bb8cef8b620ab263fcceb0c822fb44708105120a22cc08583351002011c67588cf107a31fc3ef89bd02ee05fc40f831b158201c450748cf97da33ac16588ce99d72fb447b4ac186362a646438a9c8d53207c3ef8ac10d5133a628e852c97db18d45f64ce7975232040608b3098ff04fc06480ec987b321c6758c3d1395316606e8124806f00dc01983ca97db18dc678804505d6236a5cac4550b6e2e52085c10b0f752db61608858946305f448e46e987520fca197c5b5065d042e08587a1008a0bac62c406386362a646438062895f15244564367806e00d4298410b8c721eea082cbed021604140688ce713c60d9a085cce7067e0cf40828bed0c920344570846d071a2a4407a889e820b28c45b68c7e81eb18a4586405d867e2e64065813f174a1ba456f805d020a042c25780f499cf31fc3198ad518fd336e40089f5103d28c631f8c7e86cf2fb45708b3517da19241b38ba3198a13f432e8a3098ff17d4196804518fe192465acca51079325631c8c6a98ff18e42fa832d0c92011446785f5065a192447b4bed97da19240228cef0f7531ee18f831d0f8531ce1b28363013633da5f6c5f517d9261e13a8986844f0fd41134baf8cb232520fcc59103f118863108bae8cbb194c32e429587120a52354c31b0d511b9621686e4846b0c6c11a4661838631ea0fcc66103f101de0e9807693c30c744f04a118642284261ec5b5187930262d68c7e97db2d7c1964bb38c761f625ccc0c716d30b141684b63806600d43bb828d128b153c0f143e1867e0cf45d986f107c20fa41f5863b176d11263018607081611222fbc2910287050c1b44295852a3394168432d998a13f40de8797113a2344483832d0bee03444a2836713c61974518cb1d16c52516468889d0f2e0cf419f889f81a203a416889bd002a28c22fbc1bd107e06f45c6432d837a1ef20fec51f0c6106f60de81d303fa1e4c4648895065a20ec51684bd0bee0344168862f05860b1416b89d1003a30d435c45f783fa1ee223bc6530cf6331427e8363049a227a196cbed03fb07f4196865308da17dc06882d114e218bc25e8b0d137a2b841c6847716a600745b445f7973206f419f8a2d095a26545a98653179a331427e8b0d0f4e1d144a2874d0bee32d24a2c653067e25145868773145a12b45a98bcd16ea2e441b4809d0c0e170c3db8c090f69251651684ad16a6194c5e68cc509fa172c2a18a81161a25145784b99865a0bac44c8795119a339c3dd4a31858633ea196c32d03f9252e18b8bf486cf051c14883668d53070c6438305040a0824407891518e62a72196c1bd066a0cec4558c4f0d5220943e3880905ca0cb40ca82d9139e252a3a4c839106e28c441646a9837a1aa43a488290ef6194c5e68b0d067e28b45a98b99095a32fe1b48147172131ce0368cda8e93194c5e68c4f161a22ac19f833d066a28b4256874917bb0c5c0ca82e505b2190c65f474996a61de44068bb90df72dd45ee41fd8ca619ec67a8668837b331427e81fd037a200c3cb889d11a2241c14686f10df60d9c3de80d1026e051c5b1865d8cb619743a44b638cf619f42e78b1a8e93189c3a446fb8f2e234444e8b630f7906f60fe86fb0ffe1e4c464889519d206f46394ce983fa1bec44a88c90f261ffc5b18c7383fa1ee437dc6fb17061ddc3f687f30ca628b45e684ad06c60d945888b748df71bec3bb87ed0fe631cc06886e185a229c431784bd19be1b844de4c738df61e725ccc65319d1) (ReplayFast.packedGroup 6 0x6f619a81bd025e01741b4849103ba08d41468c76846b190c47d8bd912ee239a0fbc823102e26ec40e41bd85e601740de831f136d075e25e82fe837b300c1b4416b8cae1d7202ec10b0c9201740ec81d706c60d9404d813702d6194c5168995037a19ec25684bd0af609345dd80d10ef620a44a3416b821619240eb8365026e04fc1b1809b02d601740ec8cc509fa1e5c42d889d0cbe19ec33e824d081e2e8466a80c3019e247c37382c7093a0bda0dec10b0c9206f40ebc16b0216192402e81d906760cf43be884510b622ac51684ad097a08d40fb882501a22a4434081d7065e2e8211ac33f17c2261c65f41f782d60cec5ff416b8216192402e81d9198a13f4082816b06c60d9404d813f026e07dc11a8797107e227414a80d104f209d432e8b1c846b07dc085864902d60d9409b813f02620d8c04d805d03b2194c51689950cf6129c25684bd049a15ec5dd80d1046a1dec414898683ef01745c6810b0c9205ac0dec365026e0d8c04d8653145a265433d84ad097a09342bd8c1c82d70cfc19e816b052a22ac19f833d02d60a540858a2d095a129c324899500ba07640de8131028e07dc06882350ef620a43648cf483ef051c19f833d052a042c51684bd095a19244ca865300ba07641758cc4837b0cfc19e816b052a07dc0858a2d094e0cd4324805d03b20cb466281bd03ae02fc06887c50872201c64382b700e22a6456242958216192402e81d90f2e20fc44e80d1137a2a4434082c3003a0cbc5d38ba106d2025c50541f782d60cf419f810b0c9201740ec8a2d095a12f40fb8be1052a051c5dd80d10ef620a45c84295821628b425e84ad0c92265402e81d906d22d3c10d8987137a20a20fbc10b0c92265451684bd095a129c329816b067a0cfc02e81d9198a13f40fb8131028e08d414a432f99ca26f211ac0bf01a21f1411a880683ef042c32489950b1a05ac02e81d906d2075c13880d10f8a10e440381c3065d05ae19a805d02d6316c0e981f70fc2332c1f089cf19250f8618c8c6105b107de0fb833d067e28b45f084ad097a0f840a38c1c87c32f841b48285183907de62d816b066a07765ee8bf483b32c3432988d082d705ac0de8147067a0cfc0ec8a2d17c212b425e8c1c83b301745c641bd867a0cfc02e8369169e27d414288030fe61fb45168735132905ae19a8c5b00ba042c3248cc5037a04c40ec8653161a042c3248cc500ba316c19a81bd0262076451684bd094e265432982cb087204140fb80bf0186033c072846f03ba05ac18fc6430f1d05ae1b0833d174233543a0816a83bb1f043f28c87153204940388b0482d7042c324859d07d615f448f863102d6059c0ee41f782161924662805d18b60cd40de813103b228b425e84ad132a194c0fb833d067e0bae27e829595c22eec36e857b0ea22cdc33c41d993a620820dec10b0c92316c19a81f700ba0cb41b48271037a194c58681d883ef02445ef87c108061f920ecc10b0c92331402e832d18b60cd41b48271037a265451684bd095a194c5a7833d067e13f408286dd0dae1d443af8cb70b3906f616584390fc2208454c81bc83af042c51684bd0c9226541b480ed012e2cd45a7833d067e331427e81050cba1c2c56f8c1f13ae07640eb871f0eba2eec2be857f16260e64051816c837b2bf461e405d8216192466284fd020a0c7c31f805d16ca0cec32f8aaf16662e8c1b183650cf61dec41482eb013609341f081f70c21017631f831f037a074c573829500ba20920fbc2c703ee2632207cba3166a0f8218fc1bd0216192466284fd08da18fc2078c5b08422e8c1b18365013604c409b8477089609d418f80d1071a2b841f0431f8d462e8c27e877b10521f141f084db063e1d8c05f8c8f0b66134223bc105112a1e4c41d881d174a09d4362442198b6103c31f810b0c9233140828335084218ec43387d8889731ec403863b08ed108619e8105112a1e4c464883b103a2e9407acadf174221fa02ec10b0c92032c59a813f169e0d9454880f500b9103e31f81bd03a6198c0858649198a13f4082846d042a0c7414a82eb01a20e3421089bd1522285c3408ae1003a222c2078747098a12542dc8780852b041409f80cb06ca0da45a780ed067e0cf404b82930e161c3414a882e87c3192432e8b1b0cf906f62368b890216192466281050c7e06f41f0872b08961f9c56089bd0c762942225c1bd0c7e2f7c606844b17460d8c1b2827f026e201c3bc880d19c5112e0858649198a041431f81bd07c20cd431d844b151626f2395c83b103a1ffc2dac17f13790f860de863f027e032c1b28369169e03b404b85b50fce1fcc1f045b5819604fc076836904fe07644de8806837b042c3248cc5020a06f431d8bb30e5623d20dec31d0c7e042c3248cc5027e032c1b28369169e03b419a8097180a1a8c2da8675094e06f41834c05820a23241f0883a963b042c3248b1d0cf51cae26d872a80a301440184b1d963a335a4f0c06d04811cae351872a8f031f740e1800f133e323223bc81908431a8c2da82a70cea2784253817714d90cbe64687cc85d70cbc41d42b7846a048c48a80f712de32ca014c42100510a5606a82950d01018e3c0874480031ed431d87ad0ee61ef423b82b70f361ef408287b90f5a1e9c3b987b505d60cd419d833f067a1e8c031879f0c8600043d04bed8dd2089606b8093830a))) (q (q (ReplayFast.packedGroup 6 0x5dc00e858d186a337c40b82ad0bd5017e001804d106a2a9c001804d106a20bc0ee404d809a034402e846d00f60b4451382c105860b1425e89bd02da2b841c68681003a1af40038a1d0e261be438d834907320214129824b072e017c0c3407b866a08d402e833509fa085c03d804d0f2a23340dd8107022217942f48ce10a4e23dc45986fd0916155c1dc81cd011e26ac1d0880e82230d7c00182f1100213e4466879500f6013419a81e91166122c08884010bce162408d81f7067204a442c8cdb061a2a6407d41f780ba2abc5ef89b6822317d419a85ed04d60b82083c33509fa06ec27c88cd0f2a017410b807b03ee22cc24581070802179c2c4811b04c20ce442c8305061a044407d411b866a092c19b8859060a0c3408889410fbd0446088811b0baa023a130c04d155e01744db81bf828e09ba083c4f900f607dc459848b13520bfc46687950bea000c331833506be2a742f6849513560914044826b04ce0984083833910b20c1418680f7094205741998513079e0f440df8b1707b10bfe03d85f5066a0fd41fb844f0bda091413382ff06722164182830d01f6046c088851285ff0fd403d804d01a20bfc07d830d063f24ac42c42ff919a1e5426c8513026209bc02e8aaf136d07de466879519c201320f4c795119a33820b6c12901cd01ee19a831f046a2412026c003063e20ec17f88290ef620bc27e833509f21a342e1804d06d205ac5a981d70e8a3354001816b105e20a40eb8b530e8a1cdc1b4813f0f8a1dec02e807b04a60cdc412816d03ee1f9a0b6c16d03d2150c2a6874883d3189430f86030a5e16343328597107228f441b8807072a28aa0b6c669106e16342cb8807033207a2026c00310760cd4138824b050e328440382eb0f8a05b419c88250872100c54a81c3190e055c0338ac50f9a115c026416d800620a43bd882f02d90c7e19a89ba862f05ac48e42ff800620f419a8234857314d429783c107690ade4b7861883471a6c27c845509b2068a14aca7f103d068e34585170bc62452031c91509b22492001c003002f01745f94003992a005c19a8295066e0ce40018659182a19aa001c003028e04fc09889bb0cb2018c0b58b5303ae3072031c46d11921e4c44a87dd0d9205ac3358669094e33d403b881d16c2018c3ff400380060da2031c2e5139e06545ea82d8800726ec32c897709f21a3417e866b0cd2129c25e8b4f1816163402e8063052205b44ee85fd0bfe1b5c1c5800307121b2c1e3877080c705ac13884fd08da22543ee8987103a2d8403187ff00ee24545ec8267034608ea031c81d03a60b944e78c8d17aa018a0eec14b16d6092c0ee812f0921077625a805d0692077438a4295802e2ffa110c69b188905b60b5810796a6075c37d8946802f005c19a8107117a052c5a2410780ba23541f383e507be0214041807d086610b427c89770d1a1a6c464816d177208844bf87d101de04fc06584bf020d088618c8c87060a099c2c4808f122a26140338c2319ba1d4a0b6c2870b2e181206dc3070d0e01a625180fa80c706341fd8760802f0cd402e8063026204fc0a58017062e0c14110833500ba018c098813f0296005c0b68361028e04dc17980db136e091412b8068843f265c07d4069826204fc0a5805d01b60c5c182814705e611b41af806915ba1f2c3e1820909f225dc512869b0fba17b40b58b5303ae27bc3a287c10e6e07de2a78b9d008e1122034c317060a198c6438069130a100c03381f717a6218409281a114e6107405688a283ef0c5c6438985060a0824201806703ee190c56a812483ef190c6314069902e07dc2fa84f90d1a023c111858913720b8455d800905ca136422b80690572144c05b848b00b1036e18b83050ef21dd43c689850412100c643871900ce036c66e405f8aa633b200bc06306c2052c0a38137027e0bcc19a805d002e0c6417f87cb0eea165c4db824f02d62f840de805e802f01745f98335060a07d403183610296051c09f8131002e2b743e589770d36087c3ee4017866a2fac643830503ea085427c89770d1a1a6c133858913720034047840509b201a409280bf166a05ac5f087330daa0cbc00b41bd897a06f20b6c063029604fc19a816d056d088647888230fc626141048c87045a1db426c8071157d087e2cb821e82db018c1b0814b028e04dc09f805d066a05b42cb82f3052a085c4db824f043f05ac5f081d700bf1aec36980178442087c00b805e858f26e434242238b120aca031c2eb00c5085e44c8889046a22820ddca3511d905b60dd8cd102da32744bb41bd8b3619ba0ddc639121905b6524897680c70b1c1b481bd00ba0a1c142827f05e605ac5f082230cd619bc30f86250b36086c10b8063147a01fc1c480eb01ce32641f789e5002605b437f876b0e3e0e640dd85d7078a10d2111cbe102d60bcc19a84bd00c601fc07384bd096a05ac05f80c3019e2f8410a82ff060a0c7c4f2891f02c226e4111866917e60cbc6008bea865f190c51b42238cca088a18fc889114226ec44a42238d761b4c02f822285ff0c643f187dd13761f5a111c30503ea088c0bb82d90c86330a031c349136e018c38941bd837a0bae49c8627075506f60de82c784960da20b6c16b131205b448e42b78c721aa447642958f2a1e643c68c9f12ed08d634b897683bb05ac335866f147a2f1c32a84110d85) (ReplayFast.packedGroup 6 0x21d4436892b10861284302880b038601e41d287ee80f31e9431380d110ea21b4495884309421814405831b0b4e155c03c83590a6901e6436855710de21d425085f50f4a189c068892b0bae193c3bf886510ee1acc3298ad715e204bc274807902622454505824500820d122d3c0d11256210c0e18a450a4a230c26844a18f4a189c43a886d10e215a467f84a11506169a313c86d0c8221a2302c17f0c09187e0608b68862f2e6418b461188de18c2302c5970bd7306416745e78636070c62881248baf046426a88688bab210c55388748b73070c43d89e10fdd169e405877f10ca217c5cc85a7030a16ce37481bc8b4f26f43d241bd97c206f40b589e489431dfc432885f02ee128440582cf17c20b5c0de816b17320b0c56c45818ada2b1a147c27b051e1b722a2c4bb148114e61288019131a0bdc33d858102ca02e455e453589f20c14343868d0d3607a20a1cb53177e03f44a38b75028513ce00c8ba689a316ec2d48ac28943064c522449d819e2a32248c28f04f6251a23fc30503d21a1223bc45f0c351166329810b0c92287c33d8363132a17ec418444b887219043da443980021ec221ac12912210d361a6854488432f8433784b913c910762e28ce8882b2efc1b18365026a2dd2207c209114e08fa204c31b1262081464b420f841e0c12200c10b11ca000c3df425186820bd4128867a87f719e433f824b14990fe65f08bb487c315ac65441f7829614140978b45169e07da1ecc14b097628b45b5824b169e285459c8509168a04bc04f89b687a719ac32c8852879f19641fc43c38ad607ca110c2b11512056c11043c185c60b821cec1a90056009c193811c85cb04a407542c7817618c200bc017030a2ea2031c4f916ce0be41ce83a11991017633b800311721e2c442881511c6018c16388d900ba0b94419405d82960da41428275124e2f8402e86c5136e005c18cc0cd125501760a5812f02da14e4282805d019a03042558a3085cb000c5de42c78d36000c40a88df0b2e0d7c62484fd110a22e427c82e510660b1c427836917c219a43378a25027e195c2e1872f08121812172c4f9102a237c2cb82e518a619a432c884f06b228944f789cf0bda26e42008318858f2f8432c8baf12ce30e4334849b0b361cba11ac2c70619018e00188e3102a08d4419806311b2052c572836911be09c4493833511b615ac343868509f6176c6388aa508b2068e2d7861c80c7317442786590786317442784f905f224ac61887d503460d74031894c834713e417c8aab03462a9211ac00311c620541728c53011e08d442786590cd2165c1e088de8787060446f43c18b1a248c46d423586b21a1c34282e109f6088c18c406382ae018c11a8924857f0c6c0368031057e082411c4235899a2a920c7c18f03d5046e08d863704690eae1c5838910f21054448432f89ba133c2a84235823618d400188da823723dc00183d280bf279432b8bb4802f222c00b405d859e2ea431489e5095619aa026c4090e5d005e16880c10dd1001e4bc8812800701740038b2700ba001c45088d50f32243c00182351211000e003805d0236243c62d87e30c9e000c23680171082191c5388a9106c601341e784a7058209c4411813110ba16c44ab805f0636245c0904017800e005a026c05d000e228446a879900060f3c09b804c8237001c02e811a86330c34182831901f5098647986431071001e13083e1000e333c197863b00061e3c44688c1078223d2197c0030f2e234444e83c284c3001c130832f0667204c47742ff811e25ec53d4261800e0f8466784f90d361a1c17c835900f618ec62d826080f72abc42d400787c2000c236807b07560344548836314e20f3c16182c5097a04dc0a382ff137a2b84340838d003a1b1c00387210df20ccc1cc407b87c20f6403d43eb955e21621f0c63f0c8623e41f0864311ea1e3c44688c104690f8632183d9065e239a1ecc69b12ee0d6460085e309f20be40478c5b079e04c449284a712ce2992130cc010bc613e434d87d9122a31c41308925099a28ba1e8c08f0d1217a434242218d1208821e7c00306c90f162d38b770b4623d21e1c90707830d8c13e8365026e227a03dc32f00f620d21d5c82f0ef620a441d8235800608d21d0c69b15450e5e34d845b09f21c72199c9c7030d0cbe0018926846b0d941b1813704690bfe0b58287037a2f8413a8be284c313645c0423583ae05ac5ba404d86c606f40b589868007013402e800318f1085e2a1852e809b085c19a8979042e01340a58812809b013406880e6842f000c57d80031216000c4688797009a034402e821711de052c16883690582092c0b68c111415085e001889d11a21e5c02680d1066a25dc27c8cbd0d1a0b442e1862f05860b144e88b3b137a05b400e889f143a092c38d839901d215341e1860683ef226c27941e98b12099c2f6404d96e201320eec46708e906ee3f084d911dd0136001883f171a000e02e8003009a210455781ba8237046c48641bb80ba01340018841066a017c42e411b80ba044631a88fa80bf01744ea88f101a2228446a8799144e2a4425384ad097a12fc16182c50fc626f4340801d072a337c61a891d1212208c2bc8b950636321c116404d8006013403d805e820f11fc328407b93aa1e3444488bd01a211b41688a270c520b0425e84bf10a21f5c4de86810cd2)) (q (ReplayFast.packedGroup 6 0x1f6c344886b064e0a8c2c68c8d126221840c58be690730b9c1be483186661f6c193883100ce262a418ca9702491a2634487b29037272411e468980061a2240bc4bf185d204e0e485e88fb71f6c66947fd8c8620d20c8c1910e391fd660c89328fdf1ebc47647db8f660ccc40b88bd11121e3400b81bd0d131a2446c47b783920b9c510898b0e911e5632088d88f2316cc34247838c9e2dec524810b11e11e062d986828bd70b9c2f5473584121c7234cc5b315d51a2632088e6826b0ce409a8364884f109c435467392aa0c1a2f5c31506960c142508c3f0b7f096c4d9447f87020e1c15a898a884f000c3d9425d94ae0b8206dc38104ba26ca007c00f01b50c0e10381c318650a6e453823881b718f4483858d132a2422007c87110ae0d3c438800f06261f7418a8907061e20ec3dc8c21074223aa007c871190a06bc06d8215001e241c39a84a31591003e43886771106036c1158303120a25f414d88eb035e3214331800f10760b8c3218a530b7e0fd407d430385d21a6461f429b925a0c0a007c88310e2036c115898512fa1ee46428c210fba223c4988b79001e02c4211846f11bd036e4418c850b1a20741598a0907820b9c41d87ff02fe036c2f5890681b7220c64282b307821a4c14d847f0d0a036c31e84fb0d1219cc4dc893116f22be421344f391a613ca3b8c6590cd2259c5d7849b19e913ce16082cf02fa0b4459984f3066e09d41b1411386361064211806d0226229c2298243122e0814113808e89df13bc58885048ed71ea400188870c821dba336c96107050fe632983f885ab12fc06a82d50c5219b2293c64902150886293822083d3149c0f4447f8a4e11fa08aca6f02290eae29383aa87a30f4408a476393de04523b0cc6f02291d7629389f08ea7250c08a474993da04523a3c9a702291d064b981148e6f149c4c8472d93520452370ca55022915be2b781148d13304c08a447d88fa045233fc9a5022917662ec81148c8f225c08a45f3945604522f6c9bf022917a64e08114839f073c08a41c7838e04520e6c1cd02290ee61dc81148bc3178408a45e58bd204522efc5e5022907260e481148abf157c08a45598ab204522b2c5650229155e2ab81148abb157408a41d18a4e07422eac5270bd914ee29d81148a7b14f408a45b38bbe04522bac5270be50eee29383ba8aab155408a455b8ab604521bbc5270ae90b26158856b0c39077625681dc85371a4c4ac426d8d3a1a1a000c003000109861308183059d098632c899b0cd205ec12040c785a2035c06385b2846f0a6c62141818cb2060208ac115046e2372110c26d0be504562ea89010f6e000c43787f511fe098441c80d10442191c4748ab312561f6c42a815906260b2440d811506ee02c2164c7b7000621bc1108261107226f40bf82c8822b1edc001886f0c8e23a4130883901a217544808ab30fb605644958855023211b433f811485930b9c3fe422191e61edc11b88dd000621bc3fa88ff04c220e406882210ffa191c474863b120224ac42a8ab30fb6056416488fd0c0a1cb440d42c98c8e23a435782210ffa098441c82a110aa271440d82ab02b20b22110c23704c220e43fa88ff0f6e191c47488dd000621bc11086a70d5e1a7c48088fd120622ac3ed81590116313c40d422191ba23cc3db800310de098441c80d10d1218ec480822112060b4445582c10e6d08863db800310de191c11088e88d1323f434487b704c220e406888c511221e4437047378fb600fc42a4115824a045415e473586a61a4c34345398cbe14e2395c2f10e3b0d2c182467f838619fa38ac62905a11c360cb82968dff011416089670cb2266c25c84ab16a618c41f781690a451bee13e836113ce2aa4255812f128d1be614689ea8d03035c340801d05ad1b7e46b837c87f72d041fd86028603095c303411581c2043408a80e3114e00ac1808382821b043420446d3870e0e0415489548d530ba451f46898baa240222bc34b08ad0a86189868902aa24c44aa82a08d130e041c382b512a9063e0e0818e8cff01b43c1466592621024102810f047d191e4798261107208dc46e863b120227543db462785820bea235c04508d50fe600b83f88127033404945e797561b7a2ebc70b19ce1b122eac63b11e516e632b84ab0ccd169e2cb8a6a8a6b0a0c4e64023804602da280c58d1509087609e821c87430d3c49e4397872e25c41d042a185420dfa250c8d7070d0986165826087b30f645ac446f80da316222bc2e7139d0ea60e08174857b0c6c2048120848324ac160866b0826011418b846f048101362cb8b530cd219bc30486570a020132091c5a10b5e002a04fc13f0192278c1688369067e0cf416182d7180e03b2016c02d00f32f6c413404182920104284809f03c900b603c8875005a21ac436877f10be268c43485d5023212d450d82bd024602fc1148c2f08f21e940c1817b08221b1c3908b7e8247070c18d85e70262142421e87ef00da048c07b84d10b720ea421442bd83862912120c57d0c6101e60168875101621ac0bf877f10ca217c27384b909560b3c16b8be105860b1448e80cd0f4900b6436887503a6175c3d2862701a224ac421807910c6275c098802d0b6a202a016c31b038600b43f7806d034a048407b84d1141e16e412082430852081422b82bc805b179c0e1802d0fdd01e63d2862701a2) (ReplayFast.packedGroup 6 0x2e1446f43e595860f7e006800b0ed50e8e00683a287af11741eb43d3914e0e1a192c4d50f0101f61a9807c83371a74158837e810b173413b8606810701243a7874d0e4a1d141da841c80fb235c32183c1038201f434988f9096a0bb43da876f033629f405f80cb141a1f6203ec2ed0d0e0e141bf8a4309d204c4192830f00fa1f8425b850480fb12d41e9406388ba056c082404987ce0f941ef8085010601f45db806300921a22031c06311810e761dc848b0909076622d855d03ab0ee424583d480c7075403188a483ab33cc466840b03aa235432481d883ab0ee40ea88b9081623441ce848b0d231354242406380c61a26321882e89a7115426984f88c8f142405984f885f3135417c45e1891a19d22a8c45b0c3914ce449815b12c2146e4c5837e8a33056c04789610bc2186a1fdcbc107f5145e1af8c168a2b196417b42518cbe0942045c35f0115087e1ac821e837300d40dc423586b208d2250c2e70941144e2b58a78865b149c19644fd89fa1ac2288c4fd0d69124e27e849289c313f4270450f89fa1ada231c4fd08c5138e27e84e2820b1464082450d8a260412285c5170209142628a810489f3144408244f78a3604120adc15b020913d627a8104899b133408244cb89960412264c4c90209121e24381048917122c08244e58a1a041226dc50f02091186230810488bb1174082445b88b6041226cc50b0209135e27b810489ab13e4082445588aa0412269c4d30209123e26c8104891b135c082444f889e0412223c69b020910ce26a810482af055c082443189b60412217c6af020910b63518104884f1a44082440f8d5a0412206c69f020905660ac810488031a5c08243c78d4e04121d0c48f02090bbe1dc853c80c71eb40ea88b900c621941778105008a034420581d9125623541d0884a80c733cc46680630a9a10343f9804917822d2c2c68287102210bc21683c7072a17cc460406385de041420687f3009223242af840f11aa16cc34d8919084e25b4432869b00c61002213c69b0b662fba207c04508160762206ccf3119a10bc21683970f590e7625a8bc8872f154c02383ca866712340824049809233cc466410382060b42024c049020a0bbe218842d03aa22e420588d1096a140a0eac641118101264608333081a23541ce88c900920e5c3d6404985de103446a851f0c5a21f403e8787086610bc2168045077622942a48b6711720b3c29982d115222e641e580190d7a07543668048873b2304207839d10c9103e2a1840d11aa0bbc28f862d086610bc21680450d3e1eb42998353081e204430382711226111c3e8440f90fa02143c38933059e187c0c281b8881b011417786251619102e31d88c085df230420588c9008a150c177440b808a0bbc2a488a5081618ec0ec440b91aa102c3d6864111720e5e001839710c9102e0828bc90c76234425a8332880322e400187ac873b1eb400183338c8222e2177c42f086614b214dcb45168e12e45d6429382962d145a78369124e0a4c337866b0a122d1c32b840b0bfe005c5fb429382962d3c5a28369124e092c25c84ab04e6017c1f780170e1e300c1494273886e12ac25c814b168a2d3c1b4892713be017c37d8b75019a1b3c02582e483eb03dc63a41898c6e100207ac14b06d2249c12584e5168a2d3c0c480f4832b238c32088f88313052c1b48285168a2d3c4ef80cd160e2e9a082c10511cd05ce0fa8646813b027407541058c822364082842682bf2cc464080d717f504165f5833311b204143eb84bf108e20d2082c19510a21f6c0af8189032a21443ed810511e20c441a7898510c201b40af8273040a082413083330cc608ac0b9888f14e509ce188829a84c30c4449888a71911057e0ca8851020a23c43ed8311069e2614430815f0462220a0afc7db034a00ac45381a100da0c440af8665024a0e7408982ee820b04143f741738fb601b41888125057a008407b808f15421542082c8d902e623ac082886b066619dc3ed86630c9e1ac413087d7114e065442887db0622223c1a58383153219942a885bb11cd098619988ab11b1065647387fd11b20ccc0af87f9117a22243c6818b858209820b9c7db042a05cc46c87b3000621ac13987d70bea062c47687830d51062e46c87b30006062c4288beb155e20d20c5c7db042a05cc435827305561f5c46c83330cc6070c0c58c17106a2f4c0ca840d023a049407b84e0881b1f6c0e18bf085df1f6c08e840f14c506563ed81c30b6e2d544e5417399a6236419984bf0f6629c4199415f91ce05cc3eb815f10a2190c41a82c114ee1e520afc173032a0bbc0af432f98a6023a177c68910d61f6c18882e705460d2c1bf8749152a05cc04480ab0f5e0bbc478869d12b6175410f42ef86661f6c33186770d6225a447341958d1221ac3ed8311054620e4344834b10d505ce3ed868910d60a8c07f832702e621440e1832f081a20d40ca88ed05de1d62206c7db17a62842197c7db03860c9c4988409021e1c34430419586661f6c0e1886b064e0a8c05888d910c2065c036846f04720824197418b8fb60c9c33284090b6e169453141738fb61a24435832712ba1ecc3ed868910d603fc0c58835142202fc5e9819502e6254401c80e8832b1f6c344886b032a284407f83a917a5062e344886b081a062c1b9883083170ccc48d87db0d1221ac19382a31072))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ba2b9c42f1209114e2438690882f23d420b84398c82237a215c2d7037b2f840c28732826b04d40de441b896a02ea20bc0030f7110261d083e788b613da1e8c8a7103900b601687c885eb0ac41be42bd85ce0f1c3e88612855b0b9c15882ad085e0dfa156c42f0fa1017e073805f01d1098635e8a9e845f1af43a8422d85ce0724504411388aa0eba086c2a900ca090a010c3110e6a0c4408988a7045e0434010822d01ee0af403386728043070c038876d0056114c0108243040a106c05b808e845f044c0e186610812043c130876d034a23ea089c1130846223c116411382260c4445382ac82270d2c0898311061208bc17a411381ee044c11642f58622229c33282f48227070c089876c85eb070c08e802b0ed90ab60e18b4d04850a064c58a5b011d08de21987e2826b2e645f640bb82d619ac51e866f1312195420880c70d8902565de884f10661e2c4428135046e237c14088e5055a1fdc1468369165a0d8c4cd8339030605ec04a81470db102565de8833055a1fdc022823711be153c46d899b02f6060c146836306720b04596877106d21e2c44282f50bee025455886e3172e19645a980bb0e021cf431842f591b62ef4419878b110a1a8c640862301762ac437f86ee855b1ec40e9823711be2ef44198885055a0cd446d8ab116a6259c13987ae855b2ef4419878b110a091c32c83a6848f0b0417a836306ca266c495861f048e05943928019123d0a06427883307ce0cec32f88db008a1fe211bcbbd10661e2c442828108562ef4419878b110a1ec427988150b6608dc5758572846f08dc2aa88da85030a0447281150d3216cc3c883d1066a118455c878d102a15cc30c4115822a1fda140cb8711c619645de883306be011421c833b0fee19ec2e185e111b507f6230808e826b04d42fa8bbd1066213c160878b110a07f414082d1165a266c499817b11b62ac432c89671236104c36083ed09361674313875f0e0607fa140c135109e1fdc46d8bbd10660a7c14087b1082e20542d882ad0aa110ae1db88e4882f2ef4419878b110a13ca140c29f115215243d88bbd10660b0416888a90ad617d43c5888509e6205414085b10a260f8430a8395087a105c1e68aa501ca176c24088e483fb213c5de8833186224aa09ac3a7177a20cc42782c111be0b44022899b00321e2c44286590302259c48d812708260f3c19b8135051a0a4434f86a909321bd42154135909e1e2c46f8bbd10660b0402288851236259c20983cf066e04d432c812716a60b444cd801906d21ec45b581470d861b6424c81fc809b01341b147fd82ae023a3fcc67b0b8617823f9cb6b0f611fbe33584a700ed1f6e2c088868faf235c1c2415b92da235c0ad83868fa3262c0ad84a085db0bb4309c8d706fd08de2d982370c26023a20ac339115d04d609a8143066e10523a1c48b09f1179e2938a1e898f056c0474281892a0d7c140833b098e0e9a140c49511be239446d82ad09ae236c1608885166630e430f8ab10cb219ac48d841316060a02156c81505821e2c44282d101822ac4599899b1236179c15644c78ca621a44ca866b0826194c324878b110a0d941b1809b0cf62c442bd824d0d910ec626386bb0e8500be1898159070500260358429076200bc0048c668f670d3c3d745738b6e169455245518ae615423d7c4d50d0d0ab610a858d02ee17d43c582ad109e1ec40a5892706d20cdc19c8c030e150ab615687d507b21ec2360c01902f61c342bf862705ea04b405c86c08f1b25bc14f881515721fda2e3c3110da60dfc0ad89548a7f171c2e585c3145a26542c685950b2e236c40a863511c214fc2f087f68a7f01140bb86530f1622140c1817b0a46125c33e853f0f1a1ec229fc4b10faa12ac253815900ee257c29f4523808a1a9c598888b058f0fbc3998523058d14fe188849509622a9429f87d48f5b02ac04744838386120c0924795882615ec362443990d210e43ca88da8f1b21a43c588850f191e563ca8ab1110a11623cac78b110a2f7c3668ce70ed51e365ef8ce70d991e1e191815911251e0e32188408a3310bc28c47818192328a094c71f0d4d01361b481290b2e180c026825702851dc649588328ed7190c41947598b2e2a1202fc0950dad0126024805e831701240c540c78092031a2ebc0490bad027e024809e8e9f01244d846ff80921bfa120c04904811d16024877087f301241fc44f3809213ca026c0490099179e02485e6862f012418b442180921082147c049051d06f602481bc892301242484435809210d20a1c049028510560248414879f01241e7473380922472397c04919a91c960248ba08cbb012432e470f809231ca385c0490e151c360248c468df7012452646f180921bc21a2c0490689053e024814e876f01241db46ef80921bba310c0490c411b760248bb48db301245d3428180920a022eec0490bb91b5e0248b0e8d9b012456f46c98092251a362c04917ed1b0e024872e87df01241f746bb80921aea35ec0490d851ade02487448d6b012439946b180921b22357c0490db91ab602486d8810f012404346a980921b5a353c04913c91a8e02486c48d3f01244c0469b8092281a34bc049136d1a4e618879b01a21f52132c26511c11a2609880ea83a305bc0e845e183921d4a282c3c70bc110760ad898a881730c43ea8a910f350f9e000884f0fee) (ReplayFast.packedGroup 6 0x3740378cb08f1b0b3c495874502fa06144654779882e21c2063c0c70ee3022c048476d840a024211cc23901211d7e32485cb0cf1196e32d8bd0846b10bc27482350cf91d2622d85690c391cd62d485bb16f11b065de883285db021c5fc415b881a056a0c8c3150321056e0ad82ec8a33112c3d244ed851213b21c3c45b0aba146216dc38305b60e1a2eac99707fa17540478065195d120625c86c0864b111c192433d8ca6312c19e845882030404240433f932a329c2ca858f067a0cfc0a18af1145a125c36145b18b620242054c0a901210a060b5866b0cde28f453e86550822006c14044ef89de209a332c465114e163433280b08e57070c219846f0edd0aae1558311070506ee26681ba856b0ad430b470f821621b20c9c19301210e4e006800b07251c0645484b5116912360cc809084d30fcc1fe84e0837709a424681ba84d32e2c21882688a3b165c30141f98a3a07e22cec64b0b3909762f081c904b91bfe2a68a328da3116c22384f88bf312ac2fc85b88d3312e45e5422f83ba08bc59b46718a3e06cc61446099506024223ec6950ab611f22fbc4ef106517ae15580908b7f09c414183830b070c4404844ef80061e8222bc35b06090d36188834c814f103c053433386661942194c32901210f2e61c885283230b9c1a581af05c207142f584ef08ae023c157837d01f6064405283fd032e19c2094c3110652216a04ec38902520e6a021c043013a0f2a2bec4870f6113ae27589f2829b04ec0a686ac895312a4239446988e611a4233873284af095c3684331896a08a40bb8c2f06623242210c4210cd21ba43148185059d044e22d81128af70a244cc45658b321802277c2e70e1e0d2c36f44ed888a182217cc44705f112de00187b4883f04e4276428182520e6212fc6550cae1a9a11ac96114d1029e0ac8386812320343bc825f0bee029c17382e30fca201c3cf80d101222b4441081dd046a163436d83fb0d4e163c40e842f045232440bb8a8b072a0a042a0852487f712f45a142818ef220342fb80a704be0b9c3f282e3100e1e7c5688821046a1b6c2c68091008a03442c786550afa15ec40e842f0d3a2b3464884b510460e54277867b0a4a1a8c3688554846b17dc12f80a705c6201c3cf80d115a220840488c2f096a10344ca88228123024440c40b5891613da048c25f014e17dc17188070f3e0344140863b104224ac404834b03ba0b9c3f2880d0ef2024405a8a6d193211e40c1817b1902104450e86a70e36163c5e1881d026219b205ac0910bee029c12f82e3100e1e7c0688ab30f8624ac404834b03ba20343bc84b5097a00bc1688b990d02258416187330b1e2072048c2350bee029c12f82e3100e01143cf80d115661f0c140892b1012193c173872b06960774236841f0fca20343bc8c2f096a12f40ac802f04e2258412d881d011e153c3018091016a170c285858309d2208c50f816d07f50aee2a98b50814f097c053835310460d2c40483350aca2fd440340a797ea201c053828184be17dc14082d10582202418a831310421afc3e14281850217da053cbf5014d036e06d837e814f097c40385f7014e1f0c06a82bb06fe0e0425b892b101112de2df871c857717dc3e180d504be2acc41083c7017b12dc50c40a784be201c2fb846d101a1de437f8809035e1c7407787010e1e0df413888d704b61f9456889610576208420f881d014e1a6409280bf03ba1d3c20688230ca62f3417081b10566077c5ab857902f61a9c399888b08d202f2387c71d1262098c504470186fe0e0412d89308dff201c16085f705a20a06068879e811307cc04482808acb0b04022880d0ef214e64cd8539125507c60e4856503e1154621785508d8b194c022891b0ed11af630f8abc8c4703f431141e798a6079a311cbbf0c462d4c35341e791ae079a34cc25f046a153c2a1822d0fc917de2fb881484bf1e7c40c880b0006097a339cbdf0db1093612b824d06c5198630f81b905862f922fbc6411031149e125804705160b9434b44e3888e1eba20fc807102a0d7c08c8ad110410cc61ca8a5c84bf190440a4235903e18d440c400998d600220f3c40d03cd07ce21781e7898e0e120e0c2e70501002640085270cc217dc12f8009125d066e1be837f09fa131a059c4870909002641e81c50f762bd44858009120a02cc263819b156a1f7c193881f03022bba0cdc2e706fa19cc3e840b39216275441e40ab907a27543dd400995ea242c41e846d03820714173869906a62a2434e8931011e1f7c07080b30156002466c40ab82ee079c61d82d480130b9c544869d011e02ac05280b3098e24c427183530336014c0f980310ad60eb41fa83f7083e03ec004823506611a6657a890b0d3210bc25a8a2d12191a664868af51216071460782e7098e0e144c5869911ed19c6338824284bf200433085f70a4e325442688e104be1eec41e834b10b20d4c19a82e70d7a23dc2b581eb02ee264a35ec90d15b62412339c34b10b210bc33989048d3310bc2b584610c3618742c282208ce70cd41a98adb1219198640088d70bef21cc08d87ba8a4f1eec293811b10e507c6173898b11ae07c2293c80111ee0b9c0e487490ab2262c54381ee80d70fdc20f806b10351206160833b0cbe149c1db867d04a21c3a080c4810bee0404495462585861a0435c45f78cbe0cec5ad459d8c4a)) (q (ReplayFast.packedGroup 6 0x299c4e1814e80d301a41e1433382f60b0c167419d833a1f62034c06904db0d1c3e2421f82721b22034cbb30fc21f2c3ba813500d20ccc3ef8bb30fc21dc43cd80d109fd01a63cd8bb30fc201a432983330fbe1f042a5835f0f961dd406881dd043e1f742e586c50b1e2f3436d86a6843f034419987df17661f8427f851680d329643e3834b0b061f8c38e81af043e01a413681e8878720043e443338c6a1f62174c1690d710a6e33589890cde195438682ce804323ec0108b27121e2fcc42089d5005d008647d8021005d08de1a582aa80432c9c487802101962fcc55988408043000c43b842f046e008409887170fc6000c43b83bd05362104068892b01da2174402834b03e50b5627a850a8537000c43b842f0f0d08de010823710ee0a6c3c14237800604fc11b88e485372c9c487835f023200be32088e4804300845f98840804300bc593890f0bea008404c828b99362392135cbe10dd20a6a010c02f0bea32b4472899d11421e646108bcf004221dc1b4892704f20a2c673818903ee1a8c39c84b9025e149c58040218c3e30843f188a10f3203b406681ed10ba0084110c42117c21ba403e86dc83db0b0448d865912ce12044cd40ed85ae24ac076402f9936239400180d110ee00bc4028b27121e2acc4de8aaf0fc603b60bf802110b900be47d8c9b11ca000c43b82b101a20ba4199885d0ad6326c472800310ee0ac421780d1116e116c2a8861b0b1a16b42d0890f078608842ba802f04d61f8c16a817703da03b21e1c8b71936239400187b710ed0cce64d8aaf11c9068e22a81a283e70ac42b582e7053a07ca174c2d702ee275c076880500720b9c1e142a18eda08ea0c4cbcf0582044632c899b1256259c240891a814f10e40cd8c8707bd029605380a50c9e0ba40c488be814f14dc0888c37014e18cc45f86ab0c6e18d446384b51156259c15040a7990618cc45f86ab0666159c2b880a7197629444de40a78ace18e432880a7194a29dc3ec4111814a0442053c633117e17ac0f180a68ca318cc45f86ab0c9e18e42f5848316da3292319c0a50e550a863ec82a1165d156e0d2888688fb000c5af430d8b5218720e8c7bd0006238a052c6350c6e029439a41078f56000c45440a599760ba4083869503a20b2c31980a483a31a543ff41078d2a156c23e8650814b041c1748961151230b44b185e30c16023c49880a506a60ba4343806905c21cdc0e8830d18bd041e1a982e9020d1ffe1748b9e8b7b003c3ff45bb833616ec3f285bd06092006001879a8e6b236c25b886c834306843b7472b8c9e0622048c735012117562ea80908ccb199404845c78e560242155c2ab0121158e2b18090825304a4048406b80d60242010c02101210ade15b80908907171c048421589060242086c10d0121017610a805c86070c0c04841f583ea02423fcc99f01210f4e1e98090874708541d145f38be6024228bc517012111be23780908da71b4c048434d869a0242268c4d101210f861f08090857f0afc0484297852e0242289c51301211f9664680908447085411147d1995e02420e1c1c301211f0e508809087bb0f7404841ad835a02423d9c9850121089e11380908567085415947af93f202423cfc9f701211e4e45380908b832b4c04845bd91020242212c425012116ee4518090816302c404845b7944602422d5c215137116a64b780908b4b2a54048443995320242215c9cb0121105e4be8090880725a4048432f88060242193c9510121019e033809080cb0194048423384660242101c203012108ae115809085330a64048420984120242190c5ab01210c762d48090863708542e0423184620242036c06d0121081e103809085470a8c04841ab842a06aa0d3c215034d01d610a80748423085410843119252024211ec23d012108fe11f809080e301c404842bb8b760242154c5bd012106a610a81a8847708ec048424384860242153c5a501210a962db809084530c740484197832e02420d0c1a1012106960d2809084330a940484205854e0242100c2a90121078e193809083370c6c0484199864202420adc34b14120c3c06d40c78432246c100408b808e0aec0f1821b0cd1003e00787b880fb166c374825e801f003c47a403f881a1eca007c643018e241c01f87dd1076105c0ad8091129e003c55a88de801f066403e88bb1076105c4388311120e00fc3ee8c2105e6003c11d820505ce0d2c045819a82b7056c41d41e7858610aa0adc0c7120e1e4c44a81350871031e03e8417032221c203ec7b9007e1f7403e883b0192056a03ec64511be00fc3ee807d0c8618ec41d86bf120d01f642b87790f7200fc3ee807d0116242432f8c39107618fc49c890681170b9c1a981e680fb1ee401f87dd01962594483863f079620ea01fc779195600fc483863b11e900fe66388bb120a01f433187b90f3e22543c980d11256215c01f84fd02b2022c09a809080fb1e7c3dc832f0452237c001887100fa20ec06880c7007e056e4958856818f22ec4828677112a1e4c595840d120e12d44fe80c680fb1e7c3dc822911be000c438832300fa056a114c779045228e442b42298c7a241c23682290f7222543c987af10761e36160878c84530d7c197879f0122253c193835306f902660688229096a282c00a8098865f105c43881550f3e0cba3d7c64511bd1e7e17387788f23) (ReplayFast.packedGroup 6 0x42c1af86630c9e19dc04f85f50d6602543298335026e0cfc2f0828d033610e4053859f01e904de509814b007e0da40cd80a704e203d615d842a813f04dc3c58885074e112c3b582b90fee042c32986630c9e19dc1af8779013e249c509851101ea0cd401f83e9012904de442833d074d027e44283a7013e04dc123865302161924196866a848f0d7c08587790f1622141d3844b0ed60ae43fb809f026e081424685b1048e0cd418c828c826f1e2c442844b0ed604dc19dc0170d9904de3c5888508961dac080c36513c604dc080409f86be1de4225814706ca1e2c44283a708961dac15c87f7066a0cec427809f007e0f8c1f4c5b1091a081418c43e391a6112a04fc44b0f16221404f876a8633029c0cd842a85730cf45ef8ce70e4a1b341b2428d813e00fa123c6630c9e0d7c2b0884f0cbe19ac33b86b30bea0cec324888506590786223802081cb03942eb41bf808a19641608b0a806b0c940104033806600d40f0404b8cae000c5e78bbf007e091c33584a70cd2165c15c80bf037e0a3402582450ffa19044278215833608520dfc0030cae0114123866b057211240668499037e0fa41b1836504fa04dc39286d91752222c5eb42b987d22f3c32b824d0cd2165c30f82d105ae2b8416186b9002a03a2025c28d07d22f3c32b8045048e093433485970cd6125c24c81bf07da0f8c001804b05ae2b840b686970cf2190429f404b8c3e01140df8003019a0c6431682c30cc2168c365871b0736112436c86c7026e0b943938369009617f42fd85ff0572293a2d1ca1d089319043c54319808a18c41678169030e1ae437a807f0e221cc45788348851b0fa45e78657049a19a42cb866b09360fb4160899b12560bec19b80cd02ca061c0ff87030de909360df81d3051a153c5c189dd16c6339c39c8725049a094c676844884df204c3fb4247848e09bc42987fb0cae19a42c68597177e00fc0e1819b0b461dba137c24710a60d7c39a828d164618141b48131027e00fc0cd85c6848f091c4cd826f066e0fb41608659008a1e3c446866b0936126418c863105f605a435e43398e121cf2002c247133603fc32c878f111a09bc18c800484df1e3c446878c800b001435c80c11255001619b8339058200140b282fb01e61bac37386af0e5e09ba123c6590f1e223412340698f1e223403480208b471fe43f2457f96e218f42f84533984e1ed2282c35f0ca61f4c282450d897a166c33345058cca00fa27ac735085a0f1460788da885b1cd446d83230859133e643803e824b049401f44cb869a023a252c9c510b10f6e4c5836b08c218721e2c2e3085e14ca0ecc3c51812241a02ac87103a6016c22d8517094a0ee424581d907b60e7c1d28055158613d428644a58bb221c2218c793016110b6455803e856b117c15a41bb837600fa1fac05b11690f9e267803e875b073c29d420b83a221d20d4c61f05ae0334374417989aa00820acc46102ae13da07cc0a50bea10bc1f38c9c80eb223c01f405b82b205e41fa84cb08621704216846100ea18ec31e8505075a18fc07080f9062a1c740c8808f041606a402d803107f903e60bc84cb09ea12940ac80f8885b10b40bc84cb0c7a0b540988159007e2d7c31f8571896e039a282c179099610b422d84db89ea1d0a25bc0cb019220ca0acc42d02f2132c218832b02b219d416a84610c1e262c1c144318c7610c20bcc63b02f210c631e873485b712dc46d41798a0a2d7c0bc8315086200fc31f863b079620da0bcc961085a168c33a82db098e136c0bc4431885a10c41958c8e8a0b15fc21685710a0a31a431d8315007e2d7c1e5863b151d15fe2fa8b768aef032c50b45718c7628ba2b3c7eb00061fda083c10710c51586470809510d114de3de825b8f4e1dcc09a421184b6084228bc8270ac221d20ddc0ff0375120641f8a9b100502be03780ae88ab066c03687d088a721cc210c02d0fd50fbe0cb829687cf042c43940df81be00fa1e1c95506110afe229802085170fbc38341e38afe2af20e5c0dd057d05d60f1803e80432c9c47d8bf31082243c3df861f004222843cc864111ca04d45488625137900be219803e804300843df802f11f503b60e5820302e9008601088770f7e00fc5f9884101da034414543878506165c57b402191f615dc5f9884111421e64311802082131304084402f800600ba1a3c3a1070e0f9a198c159007d008648480210f7d08863c9838282fb10bc26382aa81e3266c4b38745175e06140be86c301e21b1a049c61f0126088201fc03f0fb10cb64ca86530cf6179c24b8794860f266c0c1817b165a2ccc339426d8b4a105c3d983070baa03ea0cec543050e0132039c27f00e5040637780e5802e1a8a039c33300e500fe01f86410fa901ce0bf8ca3126627d40f28013058a039437140698202197c19d8246807f09b43cd819d176601cc01f87e30bea0cb43e4806901a224ac11687c6833b2ecc3f080730f961dd405487c0807f2ecc3f0879b13aa1e6c068892b0f8e000c01f87c882bf19542c7846481532e640b581d716a6057c353407380e60f0a04cc099026202c2039c0730f821f7415880690abe08b40e482e70f8e1e6c0f58177132606743e2407384da1f745d987e100d21f642aa834702ee05fc30485b10f36000c06887c912560cc42f587c7085e160c054807304850d1e4de879a829f))) (q (q (ReplayFast.packedGroup 6 0xa1c446878f0006001c31e88f9009a292c62780af004101a6446878f09e60016062803f000601a4069878f111a23e4002861f012a214c32c82c1166624ac183899b12ce246c06686b90826059417d849b098603cc376874a812b000c00384330336070c06d876e800b01a4069878f0cee031401f8003000e052c4938369066a09c400288530336070c0fa876f012a065c3fd8b230a4e0cbc44180a711ea22b422f8226812b01b40cd82390486161c51782a5012a1e42002c0d311f21e3c446814b06d2249c1258bcf018a00fc20a8307000a300c07240db88de091c3fe40698042031401f878f111a01a40a583b706d2214c138819b01a6070c47c82b9132a1fec2c687e50edd01a6446878f0042031401f8003000e10cc06988f905721fec03488530336070c3b7806d08de0fbc3fe40af800e22343c780af01ea067447a40d3800618f400340c5827e032407340af89aa0be422386d109a613241ef40ad826e008204bc47d000d0256036823903961db43d6408181a60314399407385c6036c1e0401d8582011429c4015800e005400e4051800e0054028405d8a3e085a028c47d03a1007600187bc802b001c25a8bc7154e00043358bcf15fe28f432a8411002a1adc38985f70502007403f80810691007625a8bc7083615344f3844106c20c040a64015896a000c5e78aff147a0e241b283630ee604ec001869f08361e82003c8c7000e005446d8095004222143c5835f003a1fdc028805d05e60d643218833012e00fc136822900e6238a04bc64306b2066c178875c80e72f3c5d586f9097605144f58b59053619bc13c8109025a1a5a02ec8c7003a1fdc00388db110a1e2c1af884f0ac22e1c471850f142a17d40c4876a80a300743fb800704fe1fca00ec051110e1ec400e81d311b605841d38643109e22143c5883305820b4406680c10d72266a028c01d11b6190c46d819f000e1ec40a588c711c20d7c2b0884f002a22143c58833058213cc1b482d1017e102c036841506ca0cdc02e88a9074a014202ec1d30a9201742fa856b0c121c2c1ca80970885017631d850e803b1ec41af801d0ef2074c00388db110a18ec47186c116a60a4a00ec8db003a0cfc102401d80e6236c04a802106b2001c00e85af0f6218ec471805d07b212342dd803e80e70254010835911b616842ed858b15260824347832c803b236c04a802106b2001c00a8aa5003a1a3c47180730d1a178c19680ac80bb025402e8020815b0d6405685d503ea252c01f80878f6230844194073812a13ec010401d812a00841ac8506800f236c04a8021003a01cc1ac80070ad6111c5498687053e135c0d18aa4800f0d7c3bc800711c6231c470878b0d820054442819d11b6007403980ad010e0aec246809500420d643fc87b1063200fc6188af2815b123410383a8810f231c47086c1000e238c00a8b530f1622140ce8087007e03f45df86a7015a004444340ad910a1e2c445840b05a1021e04a8021003a0d640534007812a0084003801c80e7231c47080150fee1b04165809500420074442878b06be0d6400388e305e21d742718779033a188c025c19b007d001e1ac8006803b005446388e1012a0084442878b06be213c2b08447084e1de447186c10cb2150c32582c112560674334858f0b2a0f3c093899b12ce0cdc00c81430d86012c24c849b0c620bec28f81ff0e0a1c1c37b8087030e0a444ee86e5086a181c2948944802b236c04a8021110a18ec32188e3106600542ab801d015e2d4c08a8073109e0b0432c899b12ce02b448d4073822a236c31d88e3118e23843218833015e2d4c00e803f002a01cc04a8021110a066c12387b10ffa012c12687f702e6129c36182150b2a02fc38a866882e712340e1866f0b1a1f6a08ac8db0c76238c3218833015e2d4c04a8885086e2f3c3d88b23124e2dac139827d03ed02be00a809500420d7c3a38778815b05dc2c685950a4a1b0c1cf849509362a940b982fa803b0d7c00e8779002a236c31d88e30c8620cc442878b0c4609ba00ec33d002b236c31d88e3012a00841af88a9002a1de42d98325003a28540a2893518fa213a00ec8db11520d7c00a877900e600fc00e884f03861154443401d91b6190c419863b11c622a404a802106be00543bc8325179e22143c5892b03da045200ac07311b6190c41980450c76238c46388850f160d7c2fa8b53002a213c2b082c10cb2266c09389671236143c2ca83cf066e050c3618499093618c417d8169067207fa00ac8db0c8620cc03980950042005416b80bf0d26070c2ad80ac802b025401088c711c2153446d863b11c6190c4198b5300e622143c580af05a218a416182c50cd2165400a81830a46012c3d84015910a1e2c3fb86b90ec2005400e83b3079102be0bb80bf059a102c056c3590386066c0fa8439065e2a9444382bb015e02b4215407380e60e9c3fb4073851a22a446d8643106618ec47188c711c2025401088850f160d7c2a9860504fe1de419289eb00e50e9e46d833f8c760cb2146c8db0c760254010833f051a1fda19fc8db0c8620cc31d88e3012a00843028cc0867b02543a38020865b0254010828d80ba1ec2123c76d08ad04de1ac85a481eb0ee4348409f86b2008204ac8db074e027c07a8c4f012903d604f8885074e194c56b8458812b1e2c44283a708961dac15c87f7091a) (ReplayFast.packedGroup 6 0x11b412683310c92042450f865b03421fec0c687c303920c2c05f832702562ba20d0c077094e139454280b70b1a17ec01c8b93048505be06f80d310da093401383310f3d0586036876e81bf18e447b80d310da0934013833100e610bc47a81f701be0df413881010ec60f040e68c6303560b62080c5430b96147206fc0d310da0d2c0c088528077034c4368073004e2a140fb402780e6198c31c816f004e034c436803b02020b6201dc0d310da06241e081b100e6056447a863911ee1e3c05f81a102c2273c0e687fb0a86271c073814101d2037c01d88db0f9e28120d0c0bf13b6318a013c0d310da009c01581a103122d743b741a180e618e4331816f8472191427a402782de01cc0d0866301a621b417f824d0c8a236c55388530e3a28240d782b304c603dc1fb83ff011e13840138155024905be069886d02de191446d8aa71412214a17fc0d310da12ec3e98a4102b223d20d5c1ab0eb2009c17f4313946e19a2187c64511b50a662a5834708f501ce14c80730c8a10b214cc29902f2034c166886c8533034c436807302030c3c429865914260932039c0d310da0404039834b10a501ce080807306260a64069886d13161f4c48d815508fe28da080c31301a621b41bf81010632214a080c0d3020221b2039c0d300e621b218cc91b12c228da039c18900e50c4e14c80d310da04044298a15060f0f4c0aa87930a350c160aa808e8533034c436830505320c1c1e9430b85b2191405f88db179a0532183c0d3083a21b214cc37f07020a64263430581a621b41e28a370202246c42942e1833a0b82169c1c305a50c0602580f7145e1dbc104806d047d0bfe253812485f312fc19842ef85d60b6a16fc179042d04b6023812c8047019421184190046090a086c1a50576043216dc15b02b20852169c76d06090afe41f81d1984e1ef2091c54d116a150c2a082ef0a9e200c2a181c8815f02bc033806d12aa1ecc41540d38c8a0b6a003c05b0bea001c06981d911f1034e069858d094e2a12006c5a102460e4c006839107a9001e13784c901a61634253805b000e2a1418087bd0aee20fa003ca8511c5000e001800681a7016c06984c9057e0bfc0e842bf83c20b4c069849f0992016c17c82cd0a2d034e16982f90c1a161430580d308b60784211805b1716291c56283a1154a0f7c08c40d383c2108c16f85a101a60afc0bc81ff03120f9215fc0d3093e089a069c2df00b617d417c815b07760c1c06985a108460c2c15f8aa48617078424f84c9059a029a183c1d9060e20fa069c15b05f2170c16f85b101a621e43c2830a81a7034c32585a10b62108c2c6854915020c4c091800d158a1c6409a431388da09bc35f8817096e1e8216fc42300b60b7c47c88db05a6161417c8a2f106e1afc137430b826a20b216fc4c908460b7c1538393057d0b7e02d842305be0c6a069c0a511ee02942d880d3093e132413788e1061632d417c8301044d0c2e06a8ca300110c1e25384c904de286447143018c861634253805b150a23e217fc58d094e19ba17cc05b05f2108c2c2864306350be617c819907890be62d8858508460f94264873485d7067c047422783c2089a174c55f039207aa16fc1e10b0a0a02169c1e1050108be4c5835106d61184117861a859b062410b42cb83120852163c79d0f4227143d142b99256214a152c0f7035d0a7e2ae8476853721c402d88748147019c090401b81460b4a009c01b002604b204fc09f042907a604f829103d20c12149c04b040e0c0c07b830a8523027c010428d90ea0bac3d2428580960a12143c0f7023d035e16b82cf01ae0b0c3994285813e1d72140c179044d09fe274821684fb05e404f821684f301c4121427584e62b0a0aec1870429047658582c681ff03fc0ae40fb81fe03ea070c0ff01c100fe08e803e8243048401f411f823e00fa0abc157007d09ce247803e84df133401f406780ce00fa036c06d007d037606e803e82ab055401f426d862600fa135c32b007d0936191803e80e301c401f406f80de00fa125c4dd007d091e26f803e81ef03dc01f410f821e00fa11cc67709f908be33b8574845319dc2f740218d1a0082113c6830041085e3438020842b1a1401041ff8d1600820fbc40d004107d620080208397177c01041c386b600820cfc355004106761ae8020833717940104197869e00820c4c3530041061e2f1802082e7176c010415b8b6600820acc69d0041053e0a786d6829b2cd4117414b8c5618820a3cbc708d1017e570805e828b0d9c2ee40c7818e07fa0a1c38f05d104fe324867882770db41ed41378c96085a096c54d1401049e32686708237119c25441158bd60f42084c6530cf503b60c980ec82030b8c0ad40f585621542079c5830da5039610283e081b715a446740d3814a2ada048c5b1012103160cf8580815f0ca416f40018002001a053c00710d1025630386030882165c45a40698ffa00fa002c11b0006001c3208004809b259c424401789ae0082002c0050006001c3c7888d002e052c1b483650c3e277c066826b1341005e0018007090e031401f8003000e10cc0348853009a17d404a80a7000a005c142888d0f1e0cea053c005002e09d4142888d0f1e040200bc363009a01a4429888d0f1e0014062803f002e17d4001800708661e3c1b481470d9a02560108bd902b20bfa026c00511ea)) (q (ReplayFast.packedGroup 6 0x9c41b802b11f222343c781a1026a014c156826d007e214a029c02b11f202340298030805f02340188027106e00ac47c888d0f1e00bc052c3f90f6900be0188027106e29443fd802b11f222343c781a10662029447b860511ea10bc3da813511b600bc2048299115a2714023885304da0d2c5b981e4814b0234018802b11f20294029408d806200ac47c8027106e22343c7808d0342062417387b50f1a214c1ab826d017f023c0aa82af06f902360468027106e00ac47c8031111a1e3c3fd8a510f6a139c25c81a917c20122046c027106e02340a480a383ee0cc40c482e70fad0236018802b11f2009c41b87fb034207dc0c4860511ea2714429805f84da037a029ca37132900fe48d859b0b2603c2018c027106e00c401588f902c2194c051886d011a009c41b8045111a1e3c01f805f10a60b0405f837906f605543da808f048a18dc47b8239059e17d433582d1179e05dc00c80c103da246c3fd866102861e541748053095e14ba05fc027106e017c42982c1046200ac47c808d10da058402f885302ca02fc25584a7007e08e42fa8027106e0b040ba888d0f1e0494033898b048e04443fd40bf8056259c47c405f807e0584051886d02ea0234015802700be0dcc1bd8155011e1db418480f7021e02fc0d686370471017e01f81610146023401581650472017c06e8cb880bf028c436817500be06ac1f38286835717ac0ba8a2f04120a9c181823f0602019c1e141658c6e028a01fc16110da05d40468027106e00ac47c888d0f1e1ed401f885305820b3c1688a2d179e030406684b9060e0b9c3fd80f382f603be0f68b530e6500fe436803f02aa132a05fc3ef0b6e1dba01fc02b11f20584329886d02ea009c41b8045111a1e3c01f885305821ed41678a2d05a2129c05f80c1019a09444ca811f01de078c17d403f82c2028c4368175005623e4079803f03e225541b784a707ce092c51780670412140411f416190da06ac0ac88f502ea02340138837005623e4446878f02c205543da808f05a6214c16086591256266c34c8bcf0c3e2d4c06687330d6a05943768be882c3009c41b82070572028c4368175032e1ecc0fa8160840f21b40d5815911ea05d40468027106e00ac47c888d0f1e02fc0b08853058219643da82cf018203343358bcf094e12e408f80ef16a60bec0b2873282c321b40ba80a300be065c3d9816107ce169451741ab90da081c0aa808f0f2600ac47c8027106e06ac42982c102ea0b3c0bb891b0b1a08ec13382ca840f00ac47c8027106e06ac4298659058221b40ba888d0f1e1ed4167866b05a2006425380bf0182047c077891b05ee0bec12781e382ca078a0d5c86d02ea065c01f815503170b4c047403f90da05d4110402380ce049401f80f709c21094011820704d1028e01588f9011a236c013883713aa1ed2046c027106e00c40c58027106e21b40ba833103ee10bc0d588db005e028c42982c10f6a08cc1a0822b0119091e1518838811b009c41b802b11f20b0447a8653111a1e3c1688995018203342c782fb011a0b3a119c027106e00ac47c82c10a2a08ae0778231023d028e05181ab11b600bc436833102ea1ecc0b0c16103eb03743b740a38356236c017802b11f2062c43681f70ca60cc40ba8027106e0cd40f888530582262c11580a283e305d40fa8954835721b419881ab005623e40138431106d062e01388370062062a0b0c04b02c204920c5c86d02ea0cc411081ab10da0cc40f888530316236c0178027106e0b040ba898b00ce0494118c0bf05a1062e436802b11f2009c41b888d0f1e1dc40c587fa845703bc17b41f190da0cc40ba81ab03e2236c01781f512aa08820fac0670146049407b80dd06061dba0f8c86d01e605d401588f9004e20dc110836f016106ae47b81ab03ea103c38741ab91ee009c41b814902ea0cc43d741a190da06460138031106d00ae0138837005605264368031800a1ed2015c02b004e00c40a483c68057009c41b802b0322214c2bf892a805700c435088f7004e20dc1e386a500561ed447a888d0f1e1fec5288a75126e14d43c4819981a23134536801b05860b1425989ae80571e240158b6e829f11b45c7402b84d61c7420b82a50526082404787930ede28bc0338155048e053c0158124829f0aa413c412181ee028c090895504660c22018c027106e053c299803104d60b9c25081551316184a0a7c027106e053c135831510a630e43da414f857a00c2070c197042900c60138837006229443da89bd0f1100c63fd814f0cc6009c41b832906420aa4517863d11b61ed455788530332236c013883701a21c7420b82a5046208cc103808f01c227a44a9876f115a0e54027803083332e3c1a6871d0696131c1158382829f18f401388370be206640a786748333129c46d8027106e17c450b418d832e09fa0b7c1790599053e18a82b8829314cc41b412b802e0b32069c9e70292053a013c0270c7e23e2013c7b501a621b4171802681bf0cc43364073811e05541c1405f849601c4092403b9642017a013c0d310da01cc013842f11ea037c32288db097e032c01d859703320bf4429834b09fe1e7a06fc30f01a621b4039802703ee194c21788f50c7223dc0b7833515ae037c53a8a4b03e21fea06fc63911ee01cc01380df01a621b40b78371131607dc21788f50ca60cd456b80670696) (ReplayFast.packedGroup 6 0x238c41980e1062610bc33640e180ea09b41a580f70b4a2a9418781fb089e0382077c32101dd06860e48299053a0b9c0f7808e81df03bc13f80ef0c9206440d088e30596194c111c2e704b903be0d08223045a03bc607883f06571ef445a832990060c7606889c681df0684136822d069603bc3248191044622143c588e3106622a43d887f705c2154c2d28aa5080a08cc087831d04f208e446f85bf0bf204b437f8b3d0b1e027218ec19104ce0a4c44340ef834201d4077827f981e096641f807b80f61ef20f7c25903dd03be0d08075092a0644442878b11c620cc42787b101de1e340e482e7055e0a8c13f42238322088c0438c0f057d088e0c8872d063a088c1658c0f029d0c9e14389750e821f32192c247034a08c2165c8e3179e03ba111c1a1050e0d2c1368193181e0b2c33f822305010b2e14382d90b4a2e2c0fd8267059608c2191c28712ea19fc14087410f9a091c11881a50447088c38e4193850e0644442878b11c620cc17085a5154a07ec11982670462064c443431d83420c74190c7d3057d021e04388e2863b12540c8872d00ea03bc0a78191092a1cb403a8c0f01df22143c588e310661fdc42787b105820b3c1688a2d003205ec06084b901dd0c6e0c8803506310aa62c682a884a308ac1284319910a1e2c3fb862311bd0c56263822086271fdc30288de861f09bc13981bb02322a92125c26f04e62b1207bc233049603dc552430b885e116c2f5822b0c390c260c880a706071fe4058430182f20e7217fc91b10490bee24586e081ef09b413780f682b7056c13c853a822b12d451d846481230d7c08c8857022a02c408780f701210ae60c8878b110a213c32c82b885ef056c13c8159045617ac30a42ef896a2f1c09a41c78336071a175c59715fd0ba60ba8583142a213a0d0c191014e005443a885f0efe209c0d08653026a11942c682a9072a32440688518835f22143c582e110650486253811912ce213a07bc0f7024205544aa81ae85c70a340ba42e1826a024c3d8428d8fa60742128c2510052090a0e3c1c705190b66119824b171506fe0df8844844307dc0cb858304410af61c4838b057a21e2169c0c9138d0b2e0c9882a85931f9c3d0882d025a20ea15ec553008e0f2210ac215001d024e5e7809285771eec002887285731a645a983330dba148c0098b30821b05fc49b4027821a009a006c00d004d036e06d802680ab015401341d983b2009a159c2c9004d068e0d1802683e707cc01340ed81da009a0d2c1a5004d0abe2468026852b0a5401342a98be6009a153c749004d024604880268327064c013425d84ba009a152c563004d0a7e2f0802685331564013428d8ea6009a145c761004d0a1e2ab8026850317a4013427f8bda009a0c7c18f004d09e62aa802684e3134401340c5818a009a072c0e5004d09ae289802684d31f44013426787ba009a131cc09004d09662b7802684a31824013424f8806009a126c5a1004d092e18e8026849315a40134247874a009a122c5af004d08ce15d802684631494013422b8b62009a10ac56b004d08263218026840f18ec01341fb873e009a0fac56d004d07c631a8026825707dc09541918c82009a08fc1970321043e0ba81550f262554047876d021e08fa036c125023e01b407b8303101d031e14580c68077192432e803a83db023442741e98b860ada0dcc62905860b1456b8253037107963bf885f16821da4301827b0df5078e32483410ba604220e5c40f0ae5070e1fa88b08217042c39d41bd866a091a0dbc48509d204fa0d9c305048d06be047876d061106b64de80a483570d2c138816481f7160c11681af03d2128c07d418d96720634412410f821e0c220cfc175120a05760c481590bd60e0c0aa815d011d06760aa80fe81c301c4214405d836601742fd81de80e709b40cb80e1033a170c28e827100e5014e0ad896100a502fe136819705ce0d5c05f402b92c205640cb826d005601ca0aec19f02b906a612b85cd036e07ec1248258834322fc1468452833b066c10a419183ee235c0b2418b83ee1364110416f854605820b2c33104da0e0a0b0c33102ea0e0a0a4c1cb0429044619881f702ea0624110406382f207dc245806305d6085a07fc04b031503c60e282e081bf159c3ce4081977e020206ec5c3013d00f60f0803c8113061c044403d82f2121c269803d07ca1324284864701fd02965af87bc811306740ff403d82e60a02017c2930f9900ae0e1815c804f00ac47c802f007a009c41b8c210f69014e0ac829f05dd00f601588f900a6194c01e81a105ce02941a5808d06260ac404440a58f6a009c41b83cb005d0236173834b0b06091c1ab84c6807b009c41b802f0ff61ed43c0803d004e20dc01588f9005e014c3fd87b51156236c1d0888d0f1e188c47a845b034210bc329804514be13e42748995183612c43ca8678807b014c01588f9004e20dc017888d0f1e22b4046819110da1ed40648a2d0ba20b4426084b105820b0c42982d7037a0d2c0e985830d72091c098803c811b00bc01388370ff602343c087b4811b1e3c4468027106e00ac47c802f00a61fec378886d0f6a032431182d111ea0b042178853069600bc01388370192223401588f90f1e188c47a88ad0796275c09882aa80a70684018c1f702dd00be0188027106e00ac47c888d0f1e0234052802f0062)))) (q (q (q (ReplayFast.packedGroup 6 0x9b403e850501c101f6136834b0b4a01d423682a500aa2b1200cc2090322238c3d8878b110a20cc049807d109e266c495896712362f3c30f80190972163406080f30fed03060fa82a305ce03140c7888680fb064447187b110661e2c442809302ea01b61a580750b4a2a94119805480a3139c513866f0cd61fb43bb879d0182033403e401f83e2082400f4023857632d200fc207003e32d4011801f001205fc0c888e1137a1eea011c01f196a0aec00f87bb0322238465a802306960faa011c01f0322238465a826512162acc00f819111c21eec65a802307d600d6198817500ea169414a8a9d04e601c43c9827f00d9008e00f890b0322238425a8035116632d43dd82bb00a221641a585830b4a034c17b890513ce2ad4098807500462a72069c01f196a0aec485805110b20d2c2c185a5032223844558075013f0a5454e8055821e008e2c184170046023a01ac01f121600d41de86fd0772122c0e781cd101e023c123804f07ad014e1a5826d0cd900d600f80351969014600f80438f76064455788e0806b1eec0c8843a803f081c104801e804f0c4c25a84e70cde165c2de401f8322009c053820b09de1afc0c88027014e13bc105801f0086041c02880350ef20e3402980df00aa1dcc0544055814e0c7427740538322029c277820b020e00d43bc838d0a9a074c14581c7076601a402985370ee6075c5a98b9902d61a0406b86a70e66059c36782d1089a11c41ca82a90cdd014e0c880a7000603445708135061101460c880270086041c05384ef0416007c02884b508a6217c3bf81c9026a056c18181170ef1010e00f80430601002e133800a8087009c0c880510e5a114a013c01f0322009c471883f0f7a014c02181a1116a200c4f48c3903ee216c04f878103360c52021c2870e5a010c4018c3910b61e04613831480a7009c3de883f003e0624029812b006a07dc05189070292200c5c58055116a02b6086811080a71ef441f80530342200c0c888e301a2271c45a40538322238c3de889d0f2e0ef4029872d120e200c09180ad017b14d40bf8198815b0a1c0218305031205d414082dd0f3d010e0cd83ac804f007c0c88027008602b406981a10179034e39680bd8d7e0c6a056c0bd010d010e0c4804303ee0b7a02ac28703a9010e3d08141032215c2013c01f008600c402a8191071a009c17081af13aa1dca013c19100aa0e340d082f7004e01ce25a89670121009e17b80550322068445487f711be009c5e782b8804f05d403a80ad01fe2a940aa80238402009c071802280ab06840c487a1105a1f9c02a812b006a07dc0a4807280ab062402a838705b632aa02ac553032220cc25a80470ef60d7c17b883b13ce04e4069827b167d00be0ba8075015a03fc5628027005d010e00f818900a6010c02a803080e70cc40fb81910fce20ec562854f04e601dc039822080ab1cb40298191096a01541c6896701220b842738776812305d404880e10f461fa43be80d10e9d03861af819d086101563968053050e0ef441487a10fce20ec03f8055104a1964232858d050e0bea02ac07500a901fe2a784b50b2e14d42d38667087e097c5a4811480ab0a94192802e80871cb41af819110661fdc46f831302ea010c198804581c2048403b4043832220cc39687f7008a1ec43c58043109e0b0432c892b179e0ccc1f88b53019a0472021c0750325007e0c88001003e010c05388ab10e9010e00f81910086068403f883f014a22d402a880280ff22ac03f40d5896e271a03fc1a1032220cc45487b10fee015661889c68087007c07781910086238c41f80d500aa24ac42d4055869602943968803050e1e0418585830b4a0a040e782290cfd010e3968191008630c4455828703220c643fb8ca30615010e0c888ab1065007e07781910002010c0538875104e146442f877f01a204d4495884300aa218c00f89c70fd5007e02581c9053e0a6418182af00d21ca400f829680ab06440008827014e1464068864912560774329877f10be0a1c39687eb00aa153c5e68b1500fe05b40f280c38db6163c353407f8c9204242e7803a808703bc0c8833103de010c061807f11c6029445a80d1034205464e3880280ff06440a8811900fe1dc20a8c6530c92064451684a700ee088c3fb40c380860cc43248191107e194c111825c8137192464589ad01362c4436b4043832208b407b804306560cc40c8800102a1010e0c8822d01ee0bcc000864910521dec41f87a10fce20b43298553008e0494045850d138e03ac06180cf1622010c13c883b0b2e0a0c3ac876909da2e6c2e44043962206c429e853b0766170c021867b04a61b5a092c07504da0d2c19882a50b4a2b14139812481ef09b41a583310002238c41988a90f621fdc07b831302fe10bc5b98c8a81ef20cc03a826d06960cc407b85a5154a0c3c092c0710f26049413fcaad048507be07783310e5a07bc13f832303222e3c08cc001023201dc3ce8aaf0fd10c8e198872d03de064441f825d84ba1f9a17dc325064d09fe0c888e30fee097652f807683df064400081ef04ba20fc05280d1113a1974143864905f509761988191000209740a8c43100ff313c32986490322265451684130b2612b41c681350d6e054403f8b2484bb01d4136834b050e09746428ac503ab07ec22781d484bb09b419141ef84da0d2c39683310322) (ReplayFast.packedGroup 6 0x17d42e5854304722a04031804d009e0bac04a89830f7a086c4de404d803e019402b85f5047219342e585431502018c171804d05ce0c841834063803e150c2e5864d000e1dec41f882d0f42018c3298bcd18ca057c0ed844105ce2b3c303827b0fcd015e032800700fe015c0278c0f0f7a03440a8828d00de01f403d405780fe01942368025064205d4026c04d00ae0ca43de405788da12d4282896702321e8c3f4813101a2275a026c46d000e22d438085050099009600382e7001e085415882af04d601b412781eb004a160c02b806b075d01fe0328c0f107d01b6003800f056200d2032c20700ca064447188330fa622143c582e105960ba40364065800e019400781910562238c3c5888510661ec404982e90069019600f800703a60024173864d0bea172c2a18239150213ac031832100ca013c04a8441130609dc14480370b2e16642c88acf076230aa032c2e3060d018e00f8007107e20b43d08441130631542cb8175060d013e45a87ab10f21e140494035855e003c10a8250800f081c0034011880e1592006c5bd0f721e0441d400783e2082401a8031003e004400687bd107e0324485889d006a0ef40c888e3000e241c2e585431872216c03188030f020d2c09485a5009e2e2c2028065003e03243148a030b3a31340818ccc80cb007c2a1864b15ae2bc40b68b1901062cda027c34b0f261ecc20b83fd098e023c22e804f00ca02da031c01f0022003448585431872172c325889d03a6018c1128a9103722ff2031c85b006a0232003c00d0f7a20fc01a807f000e16d44014007806a10bc22d80f5000e136c131405d898e0dd4150400d84120032022c01f097e194c56b875f150a04bc2c785950196053201dc34d06290036006803a808317440f382d0807700d4031400d945a064401a8011094e12fc3d88833096e003446f8319132a0b442cb82c103d900361248035085e116c01d84f712c22b2c26d81a3001900ee2458035806a082415f8010806b08240c88011010e00d46188964806b1e8400bc141124100460f882090022005c485803500762414627806280770cc407c845b016a001c4b082a6806b32d40c8826500370c7c00cc34b0069005e00f8011077a005c3cb889d0f7a20fc00c88030a960104483803b02fe06540688c4d0c5e0b0c162801b0a6a2cec4d7403b802e00440208907107e044400f87bd0c96064447180d1113a0d7c2e5865d0cf60cd4022885b161200ea022c17500ea02bc2d282d903762e2c22781fb0851010641f80191006064403f88e302fe06b200cc01f0f7a227432583310032241c0c888e301a2028c17385cb0cba24ac33d885b066a09b436f401988b610bc07a800705aa098a00bc011002e074c02080450c0a05fc00c87b9137a0644189401982fe00644de825a803310bc0c8833100a60062022c011002e01041988045107606442178053104a19643f74045803e152c14185970202147417f81f701b9010619883bd032201fc020804500ab0d7c218404583220cc41af8044808305d419888290ef61e84419883b024a01dc41284a7049619642bc8bcd008206240fb818b042d010600f8c990a961d7c56b8127025e053406786c7017a051a00bc0110082015400b805d0eee1fb409a405d8662028c02e8c4f0b79005e02a80170ec90156198835f00aa027e0c884310fed01fe124830a802f0cc400b85bd0b2e2654334811f0cb206444274017832203d422d842f0b1a001c12682450a162a944ca80168083007c008833106be20a43bd87e70082064441980a30ca601742de859702021d7c56b8a85051209dc0978345095a12f40fc86c880bb007c17381f501ea0ab421782b1049a08bc1c2404180aa1f9a00cc833138a213a008c2090022006412c801900820174037c9d50ee60bba02ec01900222a9c41240418022006402087bb07d632d2020c0110032053c02a83bd096a2f1c0208a1b12ce1e8c3f4877d01a229b46178c9107f6060c0bd89ae8083007c32584b500aa05d41de835f0ef61e843f388250a961964232858d00ba32ac4a485eb00de05dc020809f03c60d0c03f82ed0d6232441fd8b3d017b1c841cc409f8312056430a8383030e0c1203fc01f096a152c3258041178e078c1a182ed0d5a2ca40ef405d803e192c32c84650a9612d464c8bc703b62f3403f811b15da107c06783990e361aa450e805d02d206a203fc01f0a96057c25a8bc70d761adc38d872300fe0e645e28c1f0272124203fc01f0a9612d43258bc7192211cc06783b50c5627ec0a5406f82ea17ac124823b04860c94033808f04061f3202ac17503ea0a8c15782e703d631b40e2898b0365004600c80110156242a008c05504da00641de807500fa01fc3cb889d0f7a20fc40180d102fe313431782c3058a27fc00d8b3b15da129c1ca8011013e241c0ec80db0ece1c740378171034d027e00f854b0179004644e879700ea0d2c1368b8b0af2083c3998011105501fe03a826d077a014441487a10fce01fc6558949013e02fc1d1824508a21c740b885ab0422185a05fc34b04da083c1068c850e3a023c2d582b4813f01d41a5826d01b62b141078c850f9a091c118407d869609b405f82e706ae0c1425082f50471014625a805080ab09b400c846d00aa0d2c03a85a5013d0156136801908da0d2c03a85a500fa0b6402a8b8a80fb)) (q (ReplayFast.packedGroup 6 0xde1af83310162331a013c01f000e0084329864b077610bc2f58027006e05844558bbf132a00fc51687950afa26d201fc6530192275c098802e806f08ac2178335131619ec23081e8804f17ac115842f0696160c24182ab02fa03b402e8131034a26b43d44021857a1e9a00ec01f0026003c2a5864b001a001c3d58879116210bc2f5801d066a05840648c1b09622654168816d16fa1e543168144803b007c003878510f2194c32583bb0cfa0074274884901660d2c0b28ab51151004e00f800f0a96194c00680070ef620b43d0883b008e10bc009808b145a06d401082e5004e1a24017c1910fdd009e19a842f06be0bcc1a2821d00bd008600f84a7000e20b4329864b077619ec33e852b09d20e5c059843d10660be42854013803e003441d842f0f42001c416800f077617ac009833502c2009c0108824804f007c41486530c9622ac4b3891b177e20cc3ca893f0165008621784890555004e00f85eb045610bc003882d0ca6192c1dd867b0cfa170c2748619016611844c580d502c1004600f86530b96192c0848af1177e2d4c07e8026801f007c00785430b96004c325800d0042004462780a501920b44314862d15ae04dc12b8a8105ae06143304011840e064400f85430b96192c5408c4f0f7a238c068865d002228a409f8ad7092e04bc27884c50e7e1d32010c00f0bea004c1038021005e200c3ce8ab503220c62017c021001a081c0098191006e00bc3de4039827a2ec201bc6530cd612fc3d88c3903d900be61c808d10b500860068207001e004c1af83310042027c4014021803e05d41988207032200bc44e87bd11c6034432e8020805f007c0ba83310ca60082007c00f001a16f402d8013006e00bc40187770fda1e7460d80c909621304020402f801a0854217800703e600bc1564037803e003c00685bd085e016c009864b066200dc40187770fda194c09a8a2d0fee00fc25384870fd214241368234806f0cc42178007042a12840f9802f803e08bc126813a804f04bc130400f8026007c007800d0b7a016c00383bb004e152401788030fda194c35f8a2d132a2efc3fb8795090e06da017c42f04d603941ca843d079a00e4173824e804f10bc00387f101ca11840e0400f8b7a17ac006842f001e05843bb87ed066a0d2c00e87e8804b1dec013883e8027003401280130057007c0068207107e194c00383bb0f421d7c02284e9016620ca012c0130ef6081c41f8025004f007c2cb865302022b5c3af8a8504ee0a2409784970d622c7a012c207107e194c198801f02ea1f9c010c1bd15ad004e3f385bd042a016c41f8653002619ac25f806e802710bc198805b107e001c25081f3132a163409d400f885e0394230898b02dd0036103800f0f76003400388b3196a01344858009021a007c00387bb001230842fa81d306ee00bc0218858801f081c00f802b001a001c1d5800f0026015c03680270f7a1dcc3114013907e20b462b87a0801f007c003800d075600ac2fa8377009a003c012801300421ef4302879c8043007c2a18441006e043404988028027007c0128441000e0eac2fa802f00a2004c3de80210f3a266c1f88b53179e0ccc2a380c680272abc009804f0329004e00f8543088200dc40186591256266c1f88b53179e187c0248013028611aa028c01f000e0eac2fa87e90f46216c048804f803e04b42a18441006e0fc4028402f82ea06240038075082e16943d980ff00160c143c9806700b20fcc23180b6804b007c00383ab116a1eac3c287f1009e0094424892b07e22d4c5e7861f06660334399402582ea062400380750b4a1ecc005875a801f007c0068007005617d402683bb0ef620fc41687a10fce0b2400784410a8e00bc41286590d32018c012846d096a124c49d8502804b011c1cd87210e3e1b5403080a1004a1a8a031c013138d014600f84410a8e2d4c5e7806500260272015c00d0bea01340158051057e151407d8a1518490146015800d000e013403e805100c6007c2208543006e0eac035818105821ef4548819480d71e8c049885a80c70b9c0c482a302ea0df4078830480a301f400388b51092259c0c887008057003400382e7009a062441f882d0f42110462a807d104a0604151817506fa04c44b5806e804f276402b40218f7a19644958b53154e1b74313801301720362007c01f0f42001c41684410ef620a42a18597010a0bfc300857b0b72065c2e185c5004213a45548503027212e4364400d840e003400388b3196a1eec00489d9001a00244828cb5009a003c01584a4804b04e4075400f801a01340cf400d809a0094007800d00d607440ac84bb09ce19bc02b858d059a0acc2748c40801f01340c4802500e6003c48381590056018c42d89c51005003e028800f0322009a028c04d031205640158063037e0b1c0c880510f16024a039c04d107e20ec0158825154e01be0c8883280cb275c566821e80c7001c173821505620e1414e8304804b001c026806308da0094032806b00ae1afc03689d90f7901962368025031201941c6806f00e6241a037c17502b9018e0318191010d01b645a8c210f5501ae41f883b0f42056450a818c80c7013466381750312018a032c1751076018e0ac822b0bd60e0c0988305030e18640ff843d14c1015e4018c210f390136103804d121602ac032404d803e0194326800700ae) (ReplayFast.packedGroup 5 0x224034800d002207f42854011800e09bc13a400d82e6089a005c007000a081c43a80070f4a08240054005800e004443887a50002001405380170536078417e827d10850016003801110e2000401e8007000a2b8c00387a5117e21cc104800c8023001c10388bf10e60014210400983c208ac124845b0619001600387a50322029c438826b04120e544c788268003001c28c80010322000a000c209000e146400280070a32042c413800910e2000442f8c210021000610480070002002428c80070ef2313c0024001800e06440008079000e007c0c880a70012081c105810b0ef214643298bcd0a86172c000877f10be193406881dd1256004c06f80c30ed1004e00f8007055e0644053851901a200243bc85cb00021934084892b066a210c02585a5099e09c41f280710ff2090a007c20710e90026104800702160644053800109de146400485f5053622ac3bf885f026a03444958843009616a420b8069016100260048005840e0012004c007021617d433188ab001600340168008801b001c331882718421082005c00710be1dfc04988268013081404c4005800e20fc0028874800f08240f8800d0026002c65a87bb001e002400380c90f0200ec18f40078012001c05688b2801f002c3dd8cb5001a241402d800f1215004e0058757001632d43dd800d0026313c0c888e104ca2ad400d401380161eec65a800f801e03240c88ab311c1003e00587bb001232d40c888e10b6a002c482800d039608ac2f58175001e00641a8898b08c2019c15b823f0b120c42007c5eb02c1002e0068031003e003c0e9800d000e004c052801d0bea0ddc0058207107e043445a400b800e0294103883f116a0b4c0ba82070042197c42d807505260d2c2d2800b1055008600f835f014a001c10388b5008e1e5c2a585cb0c9619ec3af82e50322238c0688a0b166e1d443aa828f0de6181c2228152803b0034052801d00421e0441f805b1075008600f800d003a029400381c3008e074c2a58207107e241c4e2842f10b606ac240401d800e070c0e98207120e10bc2f5801d066205d40b0898b08c2019c05b826900b10076103883f014a10bc0648c3913ae216c09882368027001c0078021001a004c00e8011189e064419886530cc6074c003805501ee1fba00ec01f001e152c329801315e213a46538007024e0084331800d07760d7c3bd882d0f42009401580b3066220cc092882500ee0d04253849d1932148404d4013803e001c00780210a960034009801d02fe1fd4167803305ae164c2cd82c3026a02046638653066200bc198842f00a50076009800f001a0074013803f0f2600da01fc2d30f71))) (q (q (ReplayFast.packedGroup 3 0x8a005c7a3050a007a002c209000e209c0028191014e1afc00740058412001c413800b0fd600143bf885f040e21d40c880a9014d002e10480070efe217c4138191014e002c09a800e8017001c3d280010016209c0c880a701a224ac42180ff000e081c43a88bf10e6055c10c80b08017001c3d28191014e01e40688207000e259443a4005800e007c43888bf10e6192c3d2877f10be00140c880a700160a6c00680cb097e00440838549102e00e423c81dd08ea166c2c9862b0d6e03a407383bf026614b429882550d59004600380a70f4a032c00081e108b605e424580e702620412006c00710e2000400581e102f2) (ReplayFast.packedGroup 2 0x222c0bc816305a214bc2e182910f46259c32c86108013001c002800d03e2064404b80150006029405384ef0a6e1dcc3d380010ef2002405d84bd0d02003c3ce82f106660c5c32a86690482002a007c1e104560abc1358205042a039401480350c2a044c11e804b02e6061c109400980020022006c00703e2)) (q (ReplayFast.packedGroup 1 0x644053800309de029435f8007003e00140068191012e005400180a5014e13bc3b987a70c9600040048543173205ac5a981d70d4e035c340869b062e) (ReplayFast.packedGroup 0 0x1048007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457980 : (runProg 6 (evenMask 217) (s2457980,get4 s2457980 0) p2457980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h64 h75 h91 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457980 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3996,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1049 u5 5),(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z312 7),Z4083,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1194,(R u107 (R u75 Z2205 75) 107),(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z653,Z4160,Z653,Z653⟩,Z1487,Z2450,Z3506⟩,⟨Z876,Z1655,(R u37 Z2716 37),Z3911⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1938 101),(R u57 Z2921 57)⟩,⟨⟨(R Z360 u136 136),Z4101,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1217,(R u101 Z2311 101),Z3303⟩,⟨Z702,Z1537,(R u57 Z2506 57),Z3641⟩,⟨Z907,Z1751,Z2780,(R Z3942 u76 76)⟩⟩,⟨⟨⟨Z158,Z4033,Z158,Z158⟩,Z1127,Z2028,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z443,(R Z4120 u50 50),Z443,Z443⟩,(R u57 Z1242 57),Z2349,Z3322⟩,⟨Z771,Z1568,Z2647,Z3706⟩,⟨(R u91 Z945 91),Z1828,Z2804,Z3960⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4066,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u71 Z1165 71),Z2057,(R u57 Z3123 57)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4137,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2376,Z3390⟩,⟨Z811,Z1614,Z2681,Z3811⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 Z1874 37),Z2839,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1058,(R u37 Z1907 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1198,(R u107 Z2251 107),(R Z3261 u125 125)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4164,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R Z1497 u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩,⟨(R Z889 u50 50),(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101),Z3918⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1105,Z1957,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z364 71),Z4105,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1222,Z2330,Z3307⟩,⟨(R u7 Z713 7),Z1541,Z2607,Z3661⟩,⟨Z912,Z1757,Z2786,(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z162,Z4053,Z162,Z162⟩,(R u7 Z1135 7),Z2033,(R u57 Z3000 57)⟩,⟨⟨Z452,Z4124,Z452,Z452⟩,(R u57 Z1254 57),Z2356,Z3328⟩,⟨Z776,(R Z1579 u27 27),Z2655,Z3746⟩,⟨(R u91 Z952 91),(R (R Z1842 u44 44) u164 164),Z2810,Z3965⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),Z4148,(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140)⟩,(R u91 Z1427 91),Z2382,Z3445⟩,⟨(R u1 Z821 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2685,Z3823⟩,⟨Z1017,(R u37 Z1882 37),Z2850,Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4006,Z35,Z35⟩,(R Z1072 u69 69),(R u37 Z1911 37),Z2903⟩,⟨⟨Z334,Z4093,Z334,Z334⟩,Z1202,Z2266,Z3293⟩,⟨Z681,Z1528,Z2482,Z3606⟩,⟨Z895,(R u101 (R u65 Z1692 65) 101),Z2757,Z3929⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,Z1109,(R u37 (R u7 Z1973 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z368 71),Z4110,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1226,Z2339,Z3311⟩,⟨Z758,Z1551,(R Z2618 u179 179),Z3668⟩,⟨Z917,Z1762,Z2792,(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,(R u7 Z1145 7),Z2049,(R Z3103 u123 123)⟩,⟨⟨Z456,Z4128,Z456,Z456⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2365,Z3359⟩,⟨Z780,(R u91 Z1584 91),Z2666,Z3754⟩,⟨(R Z966 u67 67),Z1851,Z2821,Z3969⟩⟩,⟨⟨⟨Z293,Z4075,Z293,Z293⟩,Z1182,Z2135,(R u122 Z3195 122)⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R Z1446 u76 76),(R Z2404 u43 43),Z3470⟩,⟨(R u65 Z843 65),Z1641,Z2691,Z3868⟩,⟨Z1021,(R u101 Z1889 101),Z2857,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4011 u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1083,(R u101 Z1933 101),Z2909⟩,⟨⟨(R u7 Z341 7),Z4097,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,(R u37 Z2281 37),Z3297⟩,⟨Z687,Z1532,Z2486,Z3613⟩,⟨Z903,(R Z1735 u50 50),Z2769,Z3937⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,Z1123,(R u101 (R u71 Z1999 71) 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u1 Z392 1),Z4114,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1230,Z2343,Z3317⟩,⟨Z765,Z1556,(R (R Z2641 u113 113) u123 123),Z3691⟩,⟨(R Z938 u27 27),(R u107 Z1799 107),Z2796,(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4062,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R Z1151 u151 151),Z2053,(R u57 Z3112 57)⟩,⟨⟨Z462,Z4133,Z462,Z462⟩,(R Z1335 u89 89),Z2370,Z3384⟩,⟨Z800,(R u91 Z1592 91),Z2677,Z3769⟩,⟨Z982,Z1868,Z2833,(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4079,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z4156 u50 50),(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,(R (R Z1471 u30 30) u157 157),(R u107 Z2414 107),Z3495⟩,⟨Z865,Z1651,Z2700,Z3901⟩,⟨Z1032,(R u101 Z1895 101),Z2862,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3997,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1050,(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),Z4084,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1195,(R u107 (R u75 Z2214 75) 107),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z665,Z4161,Z665,Z665⟩,(R Z1494 u89 89),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨Z878,Z1656,(R Z2722 u181 181),Z3912⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1939 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z361 71),Z4102,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1219,(R u101 Z2317 101),Z3304⟩,⟨Z703,Z1538,(R Z2511 u50 50),Z3644⟩,⟨Z908,Z1753,Z2781,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z159,Z4050,Z159,Z159⟩,Z1128,Z2029,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z444,(R Z4121 u50 50),Z444,Z444⟩,(R u57 Z1244 57),Z2351,Z3324⟩,⟨Z772,Z1569,Z2652,Z3742⟩,⟨Z947,Z1831,Z2806,Z3961⟩⟩,⟨⟨⟨Z284,Z4067,Z284,Z284⟩,(R u71 Z1167 71),Z2058,Z3158⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4138,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R u91 Z1421 91),Z2378,Z3412⟩,⟨(R u1 Z814 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2682,Z3813⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 Z1875 37),Z2841,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1060,(R u37 Z1908 37),Z2886⟩,⟨⟨(R u71 Z322 71),Z4090,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1199,(R u107 Z2254 107),(R Z3262 u123 123)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4165,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R (R Z1498 u89 89) u125 125),Z2465,Z3545⟩,⟨Z891,(R u37 (R u1 Z1672 1) 37),(R (R Z2748 u113 113) u125 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1106,Z1958,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1223,Z2332,Z3308⟩,⟨(R u7 Z714 7),Z1542,Z2613,Z3663⟩,⟨Z913,Z1758,Z2788,(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z164,Z4054,Z164,Z164⟩,(R u7 Z1137 7),Z2034,(R u57 Z3001 57)⟩,⟨⟨Z453,Z4125,Z453,Z453⟩,Z1288,Z2358,Z3351⟩,⟨Z777,(R u91 Z1580 91),Z2656,Z3749⟩,⟨(R u91 Z954 91),(R (R Z1843 u44 44) u164 164),Z2811,Z3966⟩⟩,⟨⟨⟨Z289,Z4072,Z289,Z289⟩,(R u71 Z1174 71),(R Z2086 u43 43),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),Z4149,(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140)⟩,(R u91 Z1429 91),Z2385,Z3446⟩,⟨(R u1 Z825 1),Z1634,Z2686,Z3824⟩,⟨Z1018,(R u37 Z1883 37),Z2853,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1075 u69 69),(R u37 Z1913 37),Z2906⟩,⟨⟨(R u7 Z336 7),Z4094,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1205,(R Z2275 u76 76),Z3294⟩,⟨Z682,Z1529,Z2483,Z3608⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2762,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4025,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,(R u37 (R u7 Z1974 7) 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z369 71),Z4111,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1227,Z2340,Z3312⟩,⟨Z759,Z1552,(R Z2619 u179 179),Z3670⟩,⟨Z921,Z1765,Z2793,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z186,(R Z4059 u50 50),Z186,Z186⟩,(R u7 Z1146 7),Z2050,(R u57 Z3106 57)⟩,⟨⟨Z457,Z4129,Z457,Z457⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2366,Z3372⟩,⟨Z782,(R u91 Z1586 91),Z2667,Z3756⟩,⟨Z970,Z1861,Z2824,Z3970⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4076,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1183,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u122 Z3201 122)⟩,⟨⟨(R Z621 u5 5),(R Z4153 u50 50),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1447,(R Z2408 u43 43),Z3475⟩,⟨(R u65 Z849 65),Z1642,Z2692,(R Z3895 u76 76)⟩,⟨Z1022,(R u101 Z1890 101),Z2858,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1089,(R u101 Z1934 101),Z2910⟩,⟨⟨(R u7 Z342 7),Z4098,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1212,(R u37 Z2285 37),Z3298⟩,⟨Z688,Z1534,Z2487,Z3632⟩,⟨Z904,(R Z1737 u50 50),Z2773,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z155,Z4030,Z155,Z155⟩,Z1124,(R u101 (R u71 Z2000 71) 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z396 1),Z4115,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1231,Z2345,Z3318⟩,⟨Z768,Z1557,(R (R Z2642 u113 113) u123 123),Z3696⟩,⟨(R Z942 u27 27),(R Z1814 u67 67),Z2798,(R Z3957 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z4063,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,(R u71 Z1158 71),Z2054,(R u57 Z3116 57)⟩,⟨⟨Z483,(R Z4134 u50 50),Z483,Z483⟩,(R u91 (R u75 Z1373 75) 91),Z2371,Z3385⟩,⟨Z804,Z1594,Z2678,Z3773⟩,⟨Z983,Z1869,Z2834,Z3975⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4080,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1189,(R Z2165 u105 105),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R Z4157 u50 50),(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,(R (R Z1472 u30 30) u157 157),(R u107 Z2420 107),Z3500⟩,⟨Z866,Z1652,(R u37 Z2703 37),Z3903⟩,⟨Z1034,(R u101 Z1896 101),Z2863,(R Z3993 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1051,Z1905,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z4085,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1196,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4162,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R (R Z1495 u89 89) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩,⟨Z881,Z1657,(R u101 Z2729 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z362 71),Z4103,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3305⟩,⟨Z704,Z1539,(R Z2590 u113 113),Z3645⟩,⟨Z909,Z1754,Z2783,(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z160,Z4051,Z160,Z160⟩,Z1129,Z2030,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z446,Z4122,Z446,Z446⟩,(R u57 Z1245 57),Z2353,Z3325⟩,⟨Z774,(R Z1574 u27 27),Z2653,Z3743⟩,⟨(R u91 Z948 91),Z1834,Z2807,Z3962⟩⟩,⟨⟨⟨Z285,Z4068,Z285,Z285⟩,(R u71 Z1169 71),Z2059,Z3166⟩,⟨⟨Z557,Z4139,Z557,Z557⟩,(R u91 Z1422 91),Z2380,Z3415⟩,⟨(R u1 Z817 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2683,Z3816⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 Z1879 37),Z2843,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4003,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1064,(R u37 Z1909 37),Z2889⟩,⟨⟨(R u71 Z332 71),(R Z4091 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1200,(R u107 Z2255 107),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z679,Z4166,Z679,Z679⟩,(R (R Z1499 u89 89) u125 125),Z2475,Z3547⟩,⟨Z892,(R u37 (R u1 Z1677 1) 37),Z2753,Z3925⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1107,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z366 71),(R Z4108 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1224,Z2335,Z3309⟩,⟨(R u7 Z719 7),Z1543,(R Z2615 u179 179),Z3665⟩,⟨Z914,Z1759,Z2790,(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,(R u7 Z1139 7),Z2035,(R u57 Z3010 57)⟩,⟨⟨Z454,Z4126,Z454,Z454⟩,Z1296,Z2359,Z3352⟩,⟨Z778,Z1581,Z2664,Z3752⟩,⟨(R u91 Z958 91),(R (R Z1844 u44 44) u164 164),Z2813,Z3967⟩⟩,⟨⟨⟨Z290,(R Z4073 u50 50),Z290,Z290⟩,(R u71 Z1175 71),Z2117,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4150,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1431,Z2386,Z3449⟩,⟨(R Z833 u145 145),Z1636,Z2689,Z3854⟩,⟨Z1019,(R u37 Z1885 37),Z2855,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u37 Z1915 37),Z2907⟩,⟨⟨(R u7 Z339 7),Z4095,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1206,Z2276,Z3295⟩,⟨Z683,Z1530,Z2484,Z3610⟩,⟨Z901,Z1712,Z2767,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4027,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1114,(R u101 (R u71 Z1988 71) 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z370 71),Z4112,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1228,Z2341,Z3313⟩,⟨Z761,Z1553,(R Z2620 u179 179),Z3689⟩,⟨Z924,(R Z1787 u43 43),Z2794,(R (R Z3954 u50 50) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4060,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u7 Z1148 7),Z2051,(R u57 Z3110 57)⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2368,Z3380⟩,⟨Z798,Z1588,Z2674,Z3757⟩,⟨Z973,Z1865,Z2829,Z3971⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4077,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1184,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3208 u125 125)⟩,⟨⟨(R Z625 u5 5),(R Z4154 u50 50),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1469 u30 30) u157 157),(R u107 Z2409 107),Z3488⟩,⟨(R (R Z859 u89 89) u113 113),Z1649,Z2698,Z3897⟩,⟨Z1023,(R u101 Z1891 101),Z2859,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1936 101),Z2911⟩,⟨⟨(R u7 Z343 7),Z4099,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1213,(R u37 Z2291 37),Z3299⟩,⟨Z699,Z1535,(R u57 Z2499 57),Z3633⟩,⟨Z905,Z1749,(R Z2776 u50 50),(R Z3940 u76 76)⟩⟩,⟨⟨⟨Z156,Z4031,Z156,Z156⟩,Z1125,Z2011,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R (R Z410 u11 11) u137 137),Z4118,(R (R Z410 u11 11) u137 137),(R (R Z410 u11 11) u137 137)⟩,Z1233,Z2346,Z3319⟩,⟨Z769,Z1562,(R (R Z2644 u113 113) u123 123),Z3697⟩,⟨(R Z943 u27 27),Z1818,Z2799,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z261,Z4064,Z261,Z261⟩,(R u71 Z1161 71),Z2055,(R u57 Z3117 57)⟩,⟨⟨Z484,Z4135,Z484,Z484⟩,(R u91 (R u75 Z1375 75) 91),Z2373,Z3386⟩,⟨(R (R Z805 u76 76) u79 79),(R u91 Z1597 91),Z2679,Z3774⟩,⟨(R (R Z991 u28 28) u148 148),Z1870,Z2836,Z3976⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4081,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1191,(R u107 Z2201 107),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4158,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,(R Z1473 u157 157),Z2435,Z3501⟩,⟨Z869,Z1653,(R u37 Z2706 37),Z3907⟩,⟨Z1041,(R u101 Z1898 101),Z2872,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,(R u37 Z1906 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4086,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1197,(R u107 Z2250 107),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4163,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R (R Z1496 u89 89) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩,⟨(R Z887 u50 50),Z1658,(R u101 Z2736 101),Z3917⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1103,(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z363 71),Z4104,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1221,Z2329,Z3306⟩,⟨(R u7 Z707 7),Z1540,Z2594,Z3651⟩,⟨Z911,Z1756,Z2784,(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z161,Z4052,Z161,Z161⟩,(R u7 Z1132 7),Z2031,(R u122 Z2998 122)⟩,⟨⟨Z450,Z4123,Z450,Z450⟩,(R u57 Z1253 57),Z2354,Z3327⟩,⟨Z775,(R Z1578 u27 27),Z2654,Z3745⟩,⟨Z950,(R (R Z1839 u44 44) u164 164),Z2808,Z3964⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R Z4147 u50 50),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,(R u91 Z1425 91),Z2381,Z3443⟩,⟨(R u1 Z819 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2684,Z3820⟩,⟨Z1000,(R u37 Z1880 37),Z2847,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4004,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1067,(R u37 Z1910 37),Z2901⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z4092 u50 50),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1201,Z2260,Z3292⟩,⟨⟨Z680,Z4167,Z680,Z680⟩,Z1527,Z2476,Z3550⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2755,(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1108,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z367 71),Z4109,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1225,Z2336,Z3310⟩,⟨(R u7 Z725 7),Z1546,(R Z2616 u179 179),Z3666⟩,⟨Z916,Z1760,Z2791,(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z180,Z4056,Z180,Z180⟩,(R u7 Z1143 7),Z2048,Z3052⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2362,Z3353⟩,⟨Z779,Z1583,Z2665,Z3753⟩,⟨(R u91 Z961 91),Z1850,Z2815,Z3968⟩⟩,⟨⟨⟨Z291,Z4074,Z291,Z291⟩,Z1177,Z2124,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,Z1438,Z2392,Z3469⟩,⟨(R u65 Z840 65),Z1637,Z2690,Z3866⟩,⟨Z1020,(R u37 (R Z1888 u5 5) 37),Z2856,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1080,(R u101 Z1932 101),Z2908⟩,⟨⟨(R u7 Z340 7),Z4096,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,(R u37 Z2278 37),Z3296⟩,⟨Z685,Z1531,Z2485,Z3611⟩,⟨Z902,Z1727,Z2768,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4028 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1115,(R u101 (R u71 Z1997 71) 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z386,Z4113,Z386,Z386⟩,Z1229,Z2342,Z3316⟩,⟨Z764,Z1555,Z2626,Z3690⟩,⟨Z930,(R Z1791 u43 43),Z2795,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4061,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u7 Z1149 7),Z2052,(R u57 Z3111 57)⟩,⟨⟨Z460,Z4131,Z460,Z460⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2369,Z3382⟩,⟨Z799,(R u91 Z1590 91),Z2676,Z3765⟩,⟨Z976,Z1866,Z2830,Z3973⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4078,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1186,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211⟩,⟨⟨Z635,(R Z4155 u50 50),Z635,Z635⟩,(R (R Z1470 u30 30) u157 157),Z2411,Z3491⟩,⟨Z864,Z1650,Z2699,Z3899⟩,⟨Z1028,(R u101 Z1892 101),Z2860,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z344 7),Z4100,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1215,(R u101 Z2304 101),Z3300⟩,⟨Z701,Z1536,(R u57 Z2503 57),Z3635⟩,⟨Z906,Z1750,(R Z2778 u50 50),(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z157,Z4032,Z157,Z157⟩,Z1126,Z2025,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z440,Z4119,Z440,Z440⟩,Z1234,Z2348,Z3321⟩,⟨Z770,Z1563,(R (R Z2646 u113 113) u123 123),Z3701⟩,⟨Z944,Z1822,Z2800,(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4065,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1163 71),Z2056,(R u57 Z3118 57)⟩,⟨⟨Z485,Z4136,Z485,Z485⟩,(R u91 (R u75 Z1384 75) 91),Z2375,Z3388⟩,⟨(R (R Z806 u76 76) u79 79),Z1606,Z2680,Z3810⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z1873 37),Z2837,Z3977⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4082,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1193,(R u107 (R u75 Z2203 75) 107),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z652,Z4159,Z652,Z652⟩,Z1476,Z2439,Z3505⟩,⟨Z875,Z1654,(R u37 Z2710 37),Z3909⟩,⟨(R Z1046 u5 5),(R u101 Z1899 101),Z2875,Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457980 ok2457980)
