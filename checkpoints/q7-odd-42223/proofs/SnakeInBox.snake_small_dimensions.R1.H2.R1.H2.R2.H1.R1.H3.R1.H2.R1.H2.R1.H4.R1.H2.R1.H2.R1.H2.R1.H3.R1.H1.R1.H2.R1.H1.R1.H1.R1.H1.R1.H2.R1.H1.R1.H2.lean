import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2295837 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047126142) (lf 155653) (lf 155653)) (lf 7449485359) (lf 990910679573102740) (lf 8389615725)) (node (node (lf 11879456905) (lf 16913129596) (lf 11879456905) (lf 11879456905)) (lf 16711688377) (lf 68725718556701) (lf 3178765)) (node (lf 7969822190145161560200) (lf 17114325167) (lf 57181383196708) (lf 3260747)) (node (lf 87046200935750735069642768) (lf 1695949) (lf 69826572574827) (lf 92369446043676))) (node (node (node (lf 40133852274697) (lf 109964048269376) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 119311441764553) (lf 572024230268092478)) (node (node (lf 46730922074131) (lf 138552827412566) (lf 46730922074131) (lf 46730922074131)) (lf 4228341811) (lf 139103053717709) (lf 3277083)) (node (lf 88521223397525) (lf 581699) (lf 66527500754985) (lf 3342687)) (node (lf 123708011454617) (lf 14832738501) (lf 62129856716849) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 819267) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 123709622395033) (lf 141304358904001)) (node (node (lf 47830433718291) (lf 17046683750) (lf 47830433718291) (lf 47830433718291)) (lf 4362444829) (lf 123710025195735) (lf 3244331)) (node (lf 6375612447) (lf 56630687899719) (lf 136355549880520) (lf 11543085063)) (node (lf 26940786663433) (lf 53331750395977) (lf 9445818464106941382832) (lf 136350717116456))) (node (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 12349513876) (lf 14967070875) (lf 9482770504547611443392)) (node (lf 13745371906056) (lf 11732696719620923834398) (lf 53332622934048) (lf 3277119)) (node (lf 18144022470681) (lf 114912455614601) (lf 68727060930605) (lf 12080840728)) (node (lf 1342130966160048171) (lf 5839167571) (lf 140754200363224) (lf 138550008840236)))) (node (node (node (node (lf 4630585349) (lf 12482895930) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 1761367) (lf 141304224653533)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115288703145) (lf 123709890978005) (lf 3244303)) (node (lf 10404368998033204142098) (lf 4362592289) (lf 531485236149411910) (lf 3211601)) (node (lf 123705863954589) (lf 1679437) (lf 69826572574767) (lf 105563585773596))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672337) (lf 136904298930391) (lf 140754603065534)) (node (node (lf 46730922074117) (lf 131956428636256) (lf 46730922074117) (lf 46730922074117)) (lf 3959840811) (lf 8265136760400524181660) (lf 3326241)) (node (lf 88521223348365) (lf 55531042054213) (lf 62129454227497) (lf 3309933)) (node (lf 24741763391493) (lf 14832738445) (lf 508967238012370992) (lf 102265856147496))) (node (node (node (lf 112161729937549) (lf 16912449603) (lf 112161729937549) (lf 112161729937549)) (lf 132503030833321) (lf 8265118743802991411352) (lf 141304224751809)) (node (node (lf 10256777031044682629126) (lf 138555109113976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1423172670513840156) (lf 140202833862815) (lf 3178801)) (node (lf 6375596055) (lf 13826064583) (lf 7449976939) (lf 1695751)) (node (lf 468400752277372964) (lf 53331750363153) (lf 974899) (lf 102266124582956))) (node (node (node (lf 113261375897744) (lf 14362992726) (lf 113261375897744) (lf 113261375897744)) (lf 12752191638) (lf 68725987057755) (lf 3195139)) (node (lf 101715094462613) (lf 106115691405471) (lf 141302345490649) (lf 3195205)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 110016382146554406048989228) (lf 109961363914776)) (node (lf 7315267629) (lf 5839151123) (lf 1153058409375531192) (lf 1474627)))) (node (node (node (node (lf 73735) (lf 123157785346106) (lf 73735) (lf 73735)) (lf 16040583343) (lf 531472590289027094) (lf 140754468831452)) (node (node (lf 5570207763) (lf 136353669906516) (lf 5570207763) (lf 5570207763)) (lf 136901614280873) (lf 121510733455517) (lf 3195157)) (node (lf 120409073885339) (lf 141300197744801) (lf 62129454243941) (lf 3277139)) (node (lf 88521223381137) (lf 5436448781) (lf 110620845065368920025317422) (lf 13892812828))) (node (node (node (lf 110512261243017) (lf 131954281152576) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446929) (lf 136903762043033) (lf 141304359002361)) (node (node (lf 99516339658901) (lf 835684) (lf 99516339658901) (lf 99516339658901)) (lf 12752216218) (lf 53332690034719) (lf 3326245)) (node (lf 8117288054694580748428) (lf 46734412128261) (lf 66528037642313) (lf 3309935)) (node (lf 1315075283132653572) (lf 647239) (lf 132507192107185) (lf 11274936360))) (node (node (node (lf 385041) (lf 116561655005256) (lf 385041) (lf 385041)) (lf 106114751733905) (lf 6376104027) (lf 141303956250849)) (node (lf 117658348617879) (lf 35738356244527) (lf 9371954918370892693662) (lf 3178813)) (node (lf 14966595743) (lf 40136939708425) (lf 62129722712165) (lf 819207)) (node (lf 101166882300040) (lf 101553901283135817486237712) (lf 8523817079) (lf 13892943916))) (node (node (node (lf 5435957257) (lf 1695844) (lf 5435957257) (lf 5435957257)) (lf 12752191638) (lf 53332555767885) (lf 3285391)) (node (lf 119307280490633) (lf 17114341567) (lf 9445746397716005191840) (lf 3162439)) (node (lf 35736342732817) (lf 647245) (lf 139104396091565) (lf 117657945423896)) (node (lf 15839133869) (lf 46734814781461) (lf 8389615707) (lf 14228553812)))) (node (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 122060287959190) (lf 69826438225983)) (node (node (lf 5570256915) (lf 14362116182) (lf 5570256915) (lf 5570256915)) (lf 136902151184537) (lf 123709890928797) (lf 3277079)) (node (lf 2214830101) (lf 1153027620231119008) (lf 66528037642343) (lf 3211615)) (node (lf 123705863938193) (lf 3984911095072614285324) (lf 131957436039342) (lf 10469802012))) (node (node (node (lf 24740957888517) (lf 1695811) (lf 24740957888517) (lf 24740957888517)) (lf 97318524526761) (lf 136903762026697) (lf 141304358969585)) (node (node (lf 116558702772373) (lf 17046683748) (lf 116558702772373) (lf 116558702772373)) (lf 4362559517) (lf 69825364451415) (lf 3260711)) (node (lf 1302559) (lf 117111747322053) (lf 136905372803273) (lf 3219847)) (node (lf 1324114368627269638) (lf 1695943) (lf 9445818464107210014928) (lf 123156577386536))) (node (node (node (lf 647199) (lf 13422608456) (lf 647199) (lf 647199)) (lf 3959840787) (lf 6376087579) (lf 9482770506747171700960)) (node (lf 18143619751945) (lf 69823350956063) (lf 53332690051105) (lf 3309885)) (node (lf 12819095703) (lf 468418346611163144) (lf 68727060930661) (lf 17046683655)) (node (lf 1044936280432255112) (lf 132505178546321) (lf 8523800663) (lf 11543543852))) (node (node (node (lf 2951695242168969035784) (lf 16107823216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12416622745) (lf 53332555702301) (lf 3178761)) (node (lf 7969714099905612644488) (lf 12819325087) (lf 59930162274341) (lf 3342663)) (node (lf 53328528744465) (lf 876623) (lf 131957301805228) (lf 131951596797976)) (node (lf 129754184654988) (lf 46734747664404) (lf 8523833403) (lf 1474662))))) (node (node (node (node (node (lf 1161964988953313284) (lf 105565599039546) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 4228243499) (lf 120960776315028) (lf 8389615709)) (node (node (lf 14026940553) (lf 17046683727) (lf 14026940553) (lf 14026940553)) (lf 12416524441) (lf 105180088500219139439820828) (lf 3195149)) (node (lf 1269787) (lf 17114325151) (lf 59380406452260) (lf 3293515)) (node (lf 87046201075363972919820304) (lf 1794253) (lf 62129856929839) (lf 94568469331996))) (node (node (node (lf 40134926016521) (lf 12885549120) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 136903762043093) (lf 572022031244836926)) (node (node (lf 46731190509587) (lf 139652339056726) (lf 46731190509587) (lf 46731190509587)) (lf 4228341803) (lf 121510330736797) (lf 3326235)) (node (lf 88521223397517) (lf 680003) (lf 57731273269289) (lf 3178861)) (node (lf 123708011454609) (lf 15906480325) (lf 508967238281003088) (lf 139648446742556))) (node (node (node (lf 112710479126669) (lf 835651) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 136904298930329) (lf 141304358772929)) (node (node (lf 47830836387863) (lf 136355548954736) (lf 47830836387863) (lf 47830836387863)) (lf 8389140525) (lf 140202833862875) (lf 3260715)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 136355549880488) (lf 1474567)) (node (lf 26940786647049) (lf 62128917192781) (lf 9445818463007429755056) (lf 138549740404776))) (node (node (node (lf 1695889) (lf 14227767375) (lf 1695889) (lf 1695889)) (lf 12349513876) (lf 122060556427418) (lf 9482761497348356702400)) (node (lf 17593863946248) (lf 11732696719070832476190) (lf 436900847076114464) (lf 3309887)) (node (lf 35736342749213) (lf 128106595147913) (lf 68726792429645) (lf 102264782405656)) (node (lf 1417261) (lf 6107603027) (lf 140754200363192) (lf 139649520484396)))) (node (node (node (node (lf 4630683653) (lf 13893058618) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 47834326425623) (lf 140754468831452)) (node (node (lf 1543675923) (lf 14227898452) (lf 1543675923) (lf 1543675923)) (lf 106115288703129) (lf 139103322218715) (lf 3260687)) (node (lf 10404369013426501148690) (lf 4362477601) (lf 531485236149411878) (lf 3244369)) (node (lf 106113677910169) (lf 5436448837) (lf 69826438324327) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 123709622509721) (lf 140754602934462)) (node (node (lf 46731190509573) (lf 136354475212896) (lf 46731190509573) (lf 46731190509573)) (lf 4501284809600976371738) (lf 1826911) (lf 3178789)) (node (lf 121506840682645) (lf 46734143692805) (lf 66527500738633) (lf 3211631)) (node (lf 55528357437477) (lf 15906480269) (lf 508966138500743216) (lf 105564391079976))) (node (node (node (lf 112161730035853) (lf 17046683715) (lf 112161730035853) (lf 112161730035853)) (lf 106114751766673) (lf 9150593986187843240088) (lf 141304224686305)) (node (node (lf 10671562903) (lf 139654620758136) (lf 10671562903) (lf 10671562903)) (lf 1423205655862673436) (lf 140202699612375) (lf 3309873)) (node (lf 6375858207) (lf 14362984647) (lf 7449960491) (lf 14227767303)) (node (lf 468396903785332744) (lf 62127843385361) (lf 1007699) (lf 105564659515436))) (node (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 1556664) (lf 53332555816989) (lf 3227907)) (node (lf 119307280507029) (lf 140200686117051) (lf 141302345490593) (lf 3227973)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 110016824881924623630434348) (lf 10201194520)) (node (lf 3020201997) (lf 102157552558725185994768402) (lf 1153058409375531192) (lf 13423247432)))) (node (node (node (node (lf 188423) (lf 12483067962) (lf 188423) (lf 188423)) (lf 1450033) (lf 531476438915268630) (lf 16980476124)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 136901614280857) (lf 139103053766813) (lf 3277077)) (node (lf 119857371906203) (lf 141300197695665) (lf 66527500755045) (lf 3178845)) (node (lf 106113677893785) (lf 6241755205) (lf 110621361578709332567638062) (lf 116558702215196))) (node (node (node (lf 92369178460297) (lf 136352327729216) (lf 92369178460297) (lf 92369178460297)) (lf 91880723694654925561987088) (lf 123709622493385) (lf 141304359002353)) (node (node (lf 117108525703317) (lf 16107044964) (lf 117108525703317) (lf 117108525703317)) (lf 1532058) (lf 69825498701911) (lf 3162407)) (node (lf 990879889489084564) (lf 55531042021381) (lf 66528037642281) (lf 3342703)) (node (lf 1315106069726666756) (lf 778319) (lf 132507192074417) (lf 13892911144))) (node (node (node (lf 647185) (lf 117661166649416) (lf 647185) (lf 647185)) (lf 132504104607913) (lf 8255152219) (lf 141303956250817)) (node (lf 1253401) (lf 35738356244511) (lf 9371950412022486253726) (lf 3195197)) (node (lf 10671579287) (lf 44535120437257) (lf 68727060930667) (lf 16107044871)) (node (lf 127555698294953) (lf 132506252353741) (lf 8121147495) (lf 116559775957036))) (node (node (node (lf 3288604689) (lf 835663) (lf 3288604689) (lf 3288604689)) (lf 1556630) (lf 68725987057749) (lf 3293443)) (node (lf 119309428007061) (lf 140200686117039) (lf 9445746397716005126304) (lf 3211591)) (node (lf 53328528777233) (lf 630851) (lf 132507057627309) (lf 123155503644696)) (node (lf 129754184654988) (lf 51132995510293) (lf 8389615675) (lf 14362771542)))) (node (node (node (node (lf 22541666164741) (lf 138550948364346) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 118761685827734) (lf 572024230805094494)) (node (node (lf 3025491222364862709779) (lf 14362132566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 136901614182553) (lf 139103322218701) (lf 3326231)) (node (lf 6241394717) (lf 1153027620231053472) (lf 62129454243913) (lf 3244383)) (node (lf 123708011454621) (lf 14832771277) (lf 1974385) (lf 10469818396))) (node (node (node (lf 42334217805837) (lf 14227767363) (lf 42334217805837) (lf 42334217805837)) (lf 106114751783085) (lf 119311307448473) (lf 141304358969569)) (node (node (lf 116560313385109) (lf 16107044966) (lf 116560313385109) (lf 116560313385109)) (lf 8389140539) (lf 69825364418591) (lf 3309863)) (node (lf 2214846491) (lf 13691846853) (lf 136905372803241) (lf 10200743943)) (node (lf 1384489) (lf 1827023) (lf 9445818464107210014896) (lf 11275108392))) (node (node (node (lf 647215) (lf 131954818023496) (lf 647215) (lf 647215)) (lf 168229171781650) (lf 4501428942933745877018) (lf 9482770506747171700928)) (node (lf 144128933447761928) (lf 69823216705583) (lf 53332689952801) (lf 3326269)) (node (lf 14966579351) (lf 468418346611146760) (lf 62129722662989) (lf 85772107743256)) (node (lf 32438747504683) (lf 132506252353681) (lf 7986798679) (lf 11543560236))) (node (node (node (lf 10805715085) (lf 16643981391) (lf 10805715085) (lf 10805715085)) (lf 16711622837) (lf 68725987057693) (lf 3211529)) (node (lf 7969822190145161576596) (lf 17114325179) (lf 59380608049220) (lf 3162443)) (node (lf 53330676293657) (lf 876611) (lf 138554371571884) (lf 136349643374616)) (node (lf 1433647) (lf 50583239688212) (lf 8255266875) (lf 16107602032))))) (node (node (node (node (node (lf 1409359877) (lf 12482797626) (lf 1409359877) (lf 1409359877)) (lf 7449468971) (lf 118761551593620) (lf 8389501021)) (node (node (lf 11879587985) (lf 17047347326) (lf 11879587985) (lf 11879587985)) (lf 16711622825) (lf 105181121531399715726917660) (lf 3162383)) (node (lf 50031738724379) (lf 1581121) (lf 486445941139210276) (lf 3342667)) (node (lf 88521357631641) (lf 1794255) (lf 69826572574823) (lf 12080873500))) (node (node (node (lf 40134926082057) (lf 13893107776) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605713) (lf 119311441764505) (lf 141304358756543)) (node (node (lf 15944596496389) (lf 15033204832) (lf 15944596496389) (lf 15944596496389)) (lf 4228341787) (lf 139103053717661) (lf 3178785)) (node (lf 86322065875085) (lf 1613893) (lf 66528037642341) (lf 3195245)) (node (lf 7084274890716363292816) (lf 13758931085) (lf 508967238281003056) (lf 94569274638376))) (node (node (node (lf 112711552966797) (lf 16107044931) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 136903761928345) (lf 141304224751857)) (node (node (lf 10256524826167014998022) (lf 138554572243056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8389140509) (lf 140202833862871) (lf 3309867)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 131957033337000) (lf 12482723847)) (node (lf 57727649128457) (lf 62127843418129) (lf 1007735) (lf 139649252048936))) (node (node (node (lf 1433759) (lf 14228774996) (lf 1433759) (lf 1433759)) (lf 1482900) (lf 1810525) (lf 3162371)) (node (lf 17593863929864) (lf 12953575611) (lf 53332622835744) (lf 3350935)) (node (lf 35736342749209) (lf 128107668971721) (lf 68726792429613) (lf 105563317338136)) (node (lf 3020251173) (lf 5704933395) (lf 140754200232120) (lf 12483723322)))) (node (node (node (node (lf 4630814725) (lf 116560715481146) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 531476438915366982) (lf 17181941996)) (node (node (lf 1812111379) (lf 14227914836) (lf 1812111379) (lf 1812111379)) (lf 136902151184565) (lf 123709890977949) (lf 3293455)) (node (lf 102815008792731) (lf 35738289045536) (lf 531481937547149350) (lf 3293521)) (node (lf 123705863954585) (lf 6241787981) (lf 69826438324271) (lf 109961632350236))) (node (node (node (lf 110511187435657) (lf 12885721152) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 136903762043081) (lf 1153061708313116862)) (node (node (lf 10182728842672787832836) (lf 138553498501216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1556667) (lf 53332690034775) (lf 3227941)) (node (lf 121506572181645) (lf 55530236715013) (lf 66527500738601) (lf 3244399)) (node (lf 55528088969221) (lf 1695823) (lf 132507192107241) (lf 11274838056))) (node (node (node (lf 139271) (lf 13422420040) (lf 139271) (lf 139271)) (lf 132504104607917) (lf 9150562459341049888920) (lf 141304224686273)) (node (node (lf 14429659287) (lf 139654889193596) (lf 14429659287) (lf 14429659287)) (lf 1423205656265326620) (lf 122610245099679) (lf 3227955)) (node (lf 10805829783) (lf 1646665) (lf 549499634927362090) (lf 14362001415)) (node (lf 468400752277372936) (lf 62128917192721) (lf 679987) (lf 11543273516))) (node (node (node (lf 2214731785) (lf 15034081376) (lf 2214731785) (lf 2214731785)) (lf 12752191638) (lf 68725718605909) (lf 3252619)) (node (lf 88520954929289) (lf 12953575599) (lf 9445746397716005191888) (lf 3293509)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 110016824868412175078228012) (lf 13892780056)) (node (lf 7315234853) (lf 1744981) (lf 8523849851) (lf 1474639)))) (node (node (node (node (lf 319495) (lf 12483084346) (lf 319495) (lf 319495)) (lf 26941189365801) (lf 122060287959238) (lf 2089087)) (node (node (lf 3422740499) (lf 139652204838996) (lf 3422740499) (lf 3422740499)) (lf 106115288604825) (lf 123709890928845) (lf 3211543)) (node (lf 119859250970779) (lf 869299194036617376) (lf 57731273498697) (lf 3195229)) (node (lf 123705863938201) (lf 7315497029) (lf 110621361574202983892762670) (lf 117658213859356))) (node (node (node (lf 109961364504713) (lf 138551351017536) (lf 109961364504713) (lf 109961364504713)) (lf 91882494582086001678942224) (lf 136904298930389) (lf 141304359002337)) (node (node (lf 117110136316053) (lf 16643981412) (lf 117110136316053) (lf 117110136316053)) (lf 12752216218) (lf 53332690001951) (lf 3211559)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 62129453998121) (lf 3252619)) (node (lf 56628003282983) (lf 909391) (lf 141303419347177) (lf 116559507521576))) (node (node (node (lf 253959) (lf 123158724870216) (lf 253959) (lf 253959)) (lf 132503030800529) (lf 6241869851) (lf 141303956119745)) (node (lf 18143619768341) (lf 69823350956091) (lf 1843297) (lf 3244349)) (node (lf 12819095707) (lf 468418346611163204) (lf 68726792478821) (lf 16643981319)) (node (lf 127555698237576) (lf 132506252353737) (lf 8121147479) (lf 117659287601196))) (node (node (node (lf 5436088337) (lf 1695846) (lf 5436088337) (lf 5436088337)) (lf 12953526453) (lf 53332555767837) (lf 3326211)) (node (lf 119309428072601) (lf 140200686117023) (lf 9445746397715736690848) (lf 3227975)) (node (lf 53330676293661) (lf 745549) (lf 139104127393965) (lf 10201366552)) (node (lf 129754184654988) (lf 50583239802948) (lf 8523833451) (lf 15033860192)))) (node (node (node (node (lf 40133852209157) (lf 139650460008506) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446959) (lf 122060220711062) (lf 572024230805094462)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 9150449853405299277976) (lf 123709890863261) (lf 3195163)) (node (lf 6241361941) (lf 1153027619828400288) (lf 62129454243881) (lf 3277151)) (node (lf 106113677861009) (lf 15906513101) (lf 62129856946257) (lf 131951865233436))) (node (node (node (lf 9887797121270329483268) (lf 14362001475) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849709) (lf 136903762026649) (lf 141304358969537)) (node (node (lf 1237015) (lf 16643981414) (lf 1237015) (lf 1237015)) (lf 8389091373) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 2214846487) (lf 14228750533) (lf 132506789159081) (lf 10469212167)) (node (lf 26940786663461) (lf 1958095) (lf 8892402629997261095088) (lf 11275124776))) (node (node (node (lf 9961593105864873607174) (lf 136352864600136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12349513876) (lf 14967087323) (lf 9482770506747171569856)) (node (lf 144128933447761928) (lf 69823216705567) (lf 53332555735073) (lf 3162431)) (node (lf 14966841503) (lf 114912455614661) (lf 62129722662957) (lf 92369177608216)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 2039929) (lf 131952938975276))) (node (node (node (lf 14026940557) (lf 16644694136) (lf 14026940557) (lf 14026940557)) (lf 12953526441) (lf 68725718556749) (lf 3227913)) (node (lf 7969822186296669536392) (lf 140200551866543) (lf 59380608049188) (lf 3195211)) (node (lf 53330676293649) (lf 876635) (lf 1957999) (lf 138548666662936)) (node (lf 3288719399) (lf 119311307415701) (lf 8255135803) (lf 16644472952))))) (node (node (node (node (node (lf 2483101701) (lf 109963645616186) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 120960574849172) (lf 68727664902236)) (node (node (lf 14027071633) (lf 117661971955796) (lf 14027071633) (lf 14027071633)) (lf 16711622809) (lf 105181121517887267174711324) (lf 3211535)) (node (lf 50031738707987) (lf 4362592305) (lf 61029808136231) (lf 3178833)) (node (lf 106113677910173) (lf 14631420108) (lf 62129856897071) (lf 102265050841116))) (node (node (node (lf 79791760533807327459983364) (lf 116561118134336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446957) (lf 123709622509769) (lf 140754603065566)) (node (node (lf 46731190542357) (lf 15033221216) (lf 46731190542357) (lf 46731190542357)) (lf 8254906427) (lf 139103053652125) (lf 3211553)) (node (lf 121506572230805) (lf 55530505183301) (lf 62129454227529) (lf 3260781)) (node (lf 8265006124671624741008) (lf 15906611405) (lf 4169459615997977296944) (lf 12080971816))) (node (node (node (lf 112160656195725) (lf 16643981379) (lf 112160656195725) (lf 112160656195725)) (lf 97318390276241) (lf 9150593986187843240136) (lf 141304224751841)) (node (node (lf 10256777031044749778950) (lf 139654083887216) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 8388976669) (lf 123710025162911) (lf 3326251)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 136355079848104) (lf 12885426183)) (node (lf 216195324652584968) (lf 62128917192777) (lf 974931) (lf 12081004588))) (node (node (node (lf 1695903) (lf 14362001487) (lf 1695903) (lf 1695903)) (lf 12819308695) (lf 53332555817045) (lf 3187075)) (node (lf 88520954929301) (lf 106115691405487) (lf 53332488618016) (lf 3178821)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 59930162339885) (lf 10201096216)) (node (lf 3288703013) (lf 6107619411) (lf 136904768684216) (lf 12886376512)))) (node (node (node (node (lf 2508919334607006007301) (lf 117660227125306) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 16040468655) (lf 531476438915366934) (lf 17181941980)) (node (node (lf 3422724115) (lf 131955623329876) (lf 3422724115) (lf 3422724115)) (lf 101716973658265) (lf 139103053766869) (lf 3326223)) (node (lf 120407194837147) (lf 141300197744817) (lf 1908841) (lf 3342673)) (node (lf 123708011454623) (lf 7315529805) (lf 69826438291503) (lf 10469629980))) (node (node (node (lf 110512261177481) (lf 12885737536) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 119311441666201) (lf 140203706269886)) (node (node (lf 10182981046450943836164) (lf 139653010145376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12752216218) (lf 69825498701915) (lf 3309861)) (node (lf 720662262378037388) (lf 55531042086981) (lf 57731139051561) (lf 3285391)) (node (lf 55528357404677) (lf 663631) (lf 141303419363565) (lf 109962437656616))) (node (node (node (lf 253969) (lf 13893173320) (lf 253969) (lf 253969)) (lf 132503030833297) (lf 1794139) (lf 141304224555201)) (node (lf 14429708439) (lf 1564735) (lf 9371954918371161129118) (lf 3277107)) (node (lf 12819112095) (lf 44535120453701) (lf 1941613) (lf 15033171975)) (node (lf 468400752277356552) (lf 101553310987325458780586000) (lf 67078128812082) (lf 109962706092076))) (node (node (node (lf 3288473609) (lf 819279) (lf 3288473609) (lf 3288473609)) (lf 1507478) (lf 51133398294557) (lf 3260675)) (node (lf 119307280507017) (lf 12953575583) (lf 8302034753247350751392) (lf 3342661)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 139104396091597) (lf 116558433779736)) (node (lf 11812577420) (lf 51132995625029) (lf 8389615723) (lf 1695924)))) (node (node (node (node (lf 581639) (lf 131953878499386) (lf 581639) (lf 581639)) (lf 35737416622125) (lf 999917878962077846) (lf 69827243663455)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 136902151184553) (lf 139103322218709) (lf 3227927)) (node (lf 1286173) (lf 1153027620231119024) (lf 57731273498665) (lf 3277149)) (node (lf 106113677893777) (lf 7315628109) (lf 140203907735727) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (lf 91882494649641645491191824) (lf 123709622493337) (lf 141304359002305)) (node (node (lf 117110136348821) (lf 16912449636) (lf 117110136348821) (lf 117110136348821)) (lf 4362559533) (lf 69825498701855) (lf 3227943)) (node (lf 990879889489035404) (lf 97926681079912863791333380) (lf 66527500509225) (lf 3187075)) (node (lf 1324083581899038726) (lf 1712335) (lf 141303419314353) (lf 117659019165736))) (node (node (node (lf 385055) (lf 13422592072) (lf 385055) (lf 385055)) (lf 132504104607889) (lf 8255168603) (lf 141303419248833)) (node (lf 18143619768329) (lf 69823350956079) (lf 53332690051153) (lf 3277117)) (node (lf 14966579355) (lf 468414498119122952) (lf 59930565189677) (lf 16912449543)) (node (lf 1044936280432255112) (lf 123709085524113) (lf 8523800679) (lf 123156845821996))) (node (node (node (lf 5436219409) (lf 16107044943) (lf 5436219409) (lf 5436219409)) (lf 12416622761) (lf 68725987057741) (lf 3350935)) (node (lf 6789122479188201341064) (lf 12819325103) (lf 9445746396616225063072) (lf 3260743)) (node (lf 35736342700049) (lf 745551) (lf 138554573168844) (lf 10201382936)) (node (lf 15839109260) (lf 50583239802900) (lf 8523833435) (lf 1474660)))) (node (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 123709622509781) (lf 572024230804963390)) (node (node (lf 15944596496403) (lf 136353804124246) (lf 15944596496403) (lf 15944596496403)) (lf 1531963) (lf 139103322218653) (lf 3244315)) (node (lf 3394345040695296950284) (lf 565315) (lf 66527500755017) (lf 3318163)) (node (lf 123705863905425) (lf 14027432077) (lf 62129856946225) (lf 136349911810076))) (node (node (node (lf 9887797121271134789636) (lf 15033172035) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783081) (lf 136904298930377) (lf 141304358904033)) (node (node (lf 17044108140563) (lf 16912449638) (lf 17044108140563) (lf 17044108140563)) (lf 8389091357) (lf 105785658223678075989245982) (lf 3195179)) (node (lf 4228128799) (lf 1630279) (lf 136904835670185) (lf 11274616839)) (node (lf 22542605918217) (lf 1712209) (lf 9445818464107209818288) (lf 131952670539816))) (node (node (node (lf 1302673) (lf 138551887888456) (lf 1302673) (lf 1302673)) (lf 1507509) (lf 14832853147) (lf 9482770506746634698944)) (node (lf 17593863946260) (lf 11732417495893935505438) (lf 53332622934096) (lf 3244351)) (node (lf 1318945) (lf 110514274869385) (lf 68727060930637) (lf 94568200896536)) (node (lf 1342104577880981547) (lf 8855446076609906966672) (lf 141303956185305) (lf 136350985551916))) (node (node (node (lf 10805715081) (lf 16912449615) (lf 10805715081) (lf 10805715081)) (lf 12953526425) (lf 51132995575837) (lf 3326217)) (node (lf 7969822190145161576584) (lf 140200551866527) (lf 486445941139210276) (lf 3244363)) (node (lf 87045020344130017658339344) (lf 12175328519692063703106) (lf 62129856929895) (lf 139648178307096)) (node (lf 4228259887) (lf 120960776315076) (lf 2072701) (lf 16912908412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233e29285131175 0x233c45885191165 0x11ac25684e0919f 0xf0c23c84e691a3) (w 0x124c253838691a7 0x235e0cd831a91ab 0x23660cc818900d1 0x236e34287370d91)) (q (w 0x1bfa46ec4970c15 0xc1bf866b0e6a 0x992470c32f11bf 0x144c42b48e3813a) (w 0xc336866a91cb 0x19a439c86868cd7 0x178a336c00300ba 0x9e413148e78a76))) (q (q (w 0x23ae14885e291d3 0xc5a476c27b0bc5 0xac0e848ef8512 0x23ce05a826291e3) (w 0xf6c27948f584f2 0x23e621e85e491ef 0x2c413148fb850e 0x23fe04e826091fb)) (q (w 0x222480c32507f1 0x11ec27049038082 0x17433b868e920b 0x7e2347c6f90cef) (w 0x2dc13249078082 0x242e08682ae9213 0xa434287370cf1 0x67c034490d80ba)))) (q (q (q (w 0x12742468386921f 0x244e2a7860c9223 0x138248ac4a50c25 0x2f413649178966) (w 0x246e167826a9233 0x138248ec0bd04dd 0x179a48fc47502ea 0x12943074921887a)) (q (w 0x249624c84029247 0x342493c3250809 0x24a6135826f02b2 0x1bf2495c27b04c5) (w 0xdfc343892d8e72 0x161c2bf892f80ba 0x24ce21185e49263 0x179249ac1570225))) (q (q (w 0x1cbc35c493784f6 0x24e612985c08d73 0x24ee222842f113d 0x1f9c3ff86490ff9) (w 0xa2c14787aa927b 0x1b0e39786c2927f 0x17aa4a0c6351055 0xa543f345eb888a)) (q (w 0x9140e84943851e 0x1afe39c86be928b 0x251e3e582530fb9 0x251c12282491061) (w 0x1a7639c869c928f 0xfe24a4c47507f5 0x15c4306494b87c2 0x253e29f85e6929b))))) (q (q (q (q (w 0x1a24a8c28f04bd 0xbb41344953847e 0x8340a7806892ab 0x2566174806892af) (w 0x18a24adc80b00d1 0x19242f2495d85e2 0x2586289850092bf 0x179a4b1c28304dd)) (q (w 0xa2412f49658872 0x25a6178827092cf 0x7520a7c14f04d1 0xa3c479496b8506) (w 0x1bde39786f692db 0x179a4b7c5710c15 0xa442f34971850a 0xe8c1d0860a92e7))) (q (q (w 0x76612481d892eb 0x25324bbc4650c15 0xb9413449798c9a 0x25f632485e292f7) (w 0xbce17982f500d1 0xc3417ac2cf04d1 0xf5422084f692ff 0x100a4c0c49f032a)) (q (w 0x14fc4b94983894a 0x261614788fc92e7 0x97a4c3c20d03a1 0x127c30749898522) (w 0x263629c85e09317 0x1a217ec2fd0559 0x12cc30f498f8472 0xb9e17389589323)))) (q (q (q (w 0x260a4acc2f904d9 0x131431549938166 0x7524cbc635132b 0xadc40d49998a7a) (w 0x2676318860e9337 0xe1c4cfc1110565 0x268e2a7860a9343 0x1a44d2c2f70559)) (q (w 0x97a4d3c2b3021a 0x1bf41bf49a984ee 0x26b605c82649357 0x1d824d7c57103e1) (w 0x16142d149b19352 0x43417c82ae9367 0x26de325894c936b 0x22224dcc0b104c9))) (q (q (w 0x18824ddc88f0c96 0xd52310c6230b8a 0x103a311c35700e2 0x118426749bd87c2) (w 0x152427d49bf82ae 0x270e0df81b69383 0x2716037806d0619 0x8c44e3c3cd0b55)) (q (w 0x272e39c86689393 0x27362c284b30c41 0x199e33386fb06fd 0x83e042820f00d1) (w 0x1a237dc56f070d 0x1a2121c2570486 0x1cbc37049cf8482 0x17417186e18d16)))))) (q (q (q (q (q (w 0x274e22f811293a3 0x9ba4eac48f080d 0xf1c1ac49d7819a 0x243e0c6890e93b3) (w 0x4524edc02501c1 0x1140fc49dd82a6 0xdfc338870093bf 0x2302380c7170ce3)) (q (w 0x14f42e149e18ba6 0x3b607681d093c7 0x3924f2c045026d 0x27a60b789e7804a) (w 0x27ae14c84310bc9 0x252a4f6c32907f5 0x157427e49ef8652 0x27ce23a89ec93e3))) (q (q (w 0x106a4fac17b01bd 0x1bfc1bf49f7819a 0x27e61e384e68dff 0x27a24fdc647115d) (w 0xf841fb49fd814e 0x1c1c39b868493ff 0x1140fb4a0180ba 0x28160ab81149407)) (q (w 0x172503c3410a11 0x2dc3d146878d0e 0x282e0b784e69413 0x8cc46dc8db00b9) (w 0x92c11d80688467 0x283e1a0850c941b 0x13ea508c4290bc9 0x172c1fb4a138652)))) (q (q (q (w 0x285e23983f6942b 0x9ca50cc57f11bd 0x123c2314a1b859e 0x53e0a6814e943b) (w 0x9a250fc4210805 0x153c3094a21829a 0x179429c865e9447 0x1c16382837e944b)) (q (w 0x2552513c28904b9 0x15bc305495584fa 0x19f639a867c9453 0xa375c7350dd5) (w 0x187a332c7370cca 0x12b42064a2b8bda 0x12ac20c4a2d87ce 0x20b2518c0bd145f))) (q (q (w 0x14844534a338aca 0xbc41354a358f72 0x28e61e385aa946f 0x1042138c0cb04e1) (w 0x172c1fa4a3b87c2 0xef41db85c0947b 0x29060158088947f 0x1a2521c0cd0831)) (q (w 0x18ac522c3010606 0x254e1288952948f 0x21663d7852110b1 0x216429b851f0f79) (w 0xbbc176806890b3 0xe841cd83669493 0xe862e889e08737 0xe1a4f0c5190eed))))) (q (q (q (q (w 0x1402525c5c3074e 0xf841fa43f187e2 0x1a411d831a949b 0x24443c34a4f85e6) (w 0x2946167831a9223 0xaba481c3d91205 0x65c4814a5388be 0x1cbc3454903849a)) (q (w 0x1b86370805c8d17 0x16a252ac6670dcd 0x29661df8a578afa 0x8ec03482e71215) (w 0x1cdc352490b8496 0x1740bf8a5b8d0a 0x296e52d805c82ff 0x24ba52ec3f107e9))) (q (q (w 0x237a52fc4bb0972 0xab2530c3e507c6 0x1040f74a6385f6 0x299e2ac882c94cb) (w 0x9c2534c53d03a5 0x17b43034a6b84fe 0x29be018810094db 0x105a488c80b1221)) (q (w 0x153c0f84a71819a 0x29d6141826a94e7 0x1dda53bc5190f79 0x11743154a798b0a) (w 0x29f613f826c94f7 0x1a253fc0cf04d9 0x94411f8319030e 0x2a0e25584149503)))) (q (q (q (w 0x290652083a90095 0x164437e87390e55 0x8f403446fd86fe 0x2994034423d849e) (w 0x9aa532c2f705f2 0x130c3154a8585ee 0x255e0428956950f 0x18ba544c4730c0d)) (q (w 0x15f42854a8b8956 0x1604117892e951b 0x22ca547c5a30b56 0x4ca548c52d0a66) (w 0x19a40014a93813a 0xdfc49687188cd3 0xdac427492d897a 0x2a5e17282ac952b))) (q (q (w 0x2a66020854f03f1 0x292402080bb026d 0x1b8637082de8177 0x186c2d2814b045e) (w 0x2a6e30e85a50436 0x16a454ec57d0c5d 0xc4e58694953f 0x1a2e345805c9397)) (q (w 0x152430d4aa18d32 0x2a962c2850a9547 0x29663168a5909e5 0xbce17986430992) (w 0x274a4dfc3bb137d 0xeec2684127824e 0x134e1dd84d289a3 0x1662267c3bb099d))))))) (q (q (q (q (q (q (w 0xedc1ef4599877a 0xf761db83dc87bf 0x18ba107c3bd041d 0x4c0634aa785f6) (w 0x32600980c8818f 0xd0a1e7c3af079d 0x5c1a24343802e 0xd1e00b8346868b)) (q (w 0xa2013c011004d 0xc7c19a40298022 0x12f61d984bc866b 0x165225fc3b3097d) (w 0xed42c84595876a 0xcde18f83368b23 0x164a1e8c3af07a1 0xc8c1f54593876a))) (q (q (w 0x31600980c487d7 0x6e20dbc015036d 0x144c27e41b9802a 0x270e00889c29553) (w 0x1bf2486c0111219 0x28fc52546fd876a 0x19d633a8002947f 0xa337c66f0005)) (q (w 0x1a2402e40038ce6 0x1a16342805c8ce7 0x96a02ec68d00b9 0x1b3412d46898d9e) (w 0xdfe381837e84b7 0x1bc21f5c71107d5 0x1cdc359468d8e6e 0x1b3639b86dc8d67)))) (q (q (q (w 0x1a0a342c7370d09 0x1ce434846838e72 0x1b3e39c86d28d23 0x1c52369c7390dd1) (w 0x1ce439246dd8e72 0x19a639c86688dd3 0x1bd2378c7391355 0x1cd434b46f58e6a)) (q (w 0x1ab639a86ac8d2f 0x96a35bc7350d6d 0x1cbc393425b8e6a 0x19be397866e8e07) (w 0x1bb2386c71f0e19 0x1c7c00146ed8e3e 0x17638f805c8007 0x19fa1bfc71f06fd))) (q (q (w 0x1b9434d467f8dca 0x1a8e37286a28d37 0x1ac2354c6e50d51 0x1b9435e46b18dca) (w 0x1b1e37286c68d7b 0x19d236dc6e50db5 0xc841a146758dca 0xd1619083448687)) (q (w 0xd0a1a3c321068d 0xec41a243438762 0xd1e1d88346868b 0xd2a1a4c3b90691) (w 0x117c159434b8772 0xe9c1d184068dcb 0xb41ec80888e23 0x13bc1ea865a8e2b))))) (q (q (q (q (w 0xbec15a471f89e2 0xc541388a0c856b 0x742392c2e504fe 0xbdc034802b048e) (w 0x1c9e137826b0196 0x1c82397c247131d 0x1eb433647358cee 0x6ac0e747378f62)) (q (w 0xae416087c88e73 0x1e0c15b8786931f 0x89c2d5498f931e 0x27c60d589f09357) (w 0x292e1d8868f068d 0x18aa555c1ab09f9 0x8b41864aad8956 0x2ac608a8134955f))) (q (q (w 0x1fd2559c3c3125d 0x1cc42c84ab584be 0x8142a58ab780ba 0x2ae62fc861d0556) (w 0x2a4a55dc42d0bc1 0x18c441b4a938206 0xf941fb4abd8c92 0x1f4437d87dc957f)) (q (w 0x9429a81ce9583 0x7c0bc80e49587 0x12bc25b892e958b 0x2b261df85aa958f) (w 0x14bc565c3290a01 0x19cc37a8344959b 0x175c2c2861c959f 0x26462ec899095a3)))) (q (q (q (w 0x1bc2569cad10eed 0x9ec12f4ad58b02 0xf241e08ac695af 0x2b6e1df84f295b3) (w 0x1c1256ecad70ec1 0x2b862338adf88e2 0x2b8e111855d1471 0x2ad63fa827b1569)) (q (w 0x2b96323830d02f6 0x16142fc82d50c39 0x20043fc8ae78bae 0x17e45684ae98c62) (w 0x246c1168ae495d7 0x179a572cae904f6 0x17e44c84ae984f6 0x2b965728adc95db))) (q (q (w 0x29c577c47507ed 0x33c267841495e3 0x2b9456b893c95e7 0x2bd656b87e495cb) (w 0x2b5c3fd4ae595ca 0x1e5a572c64515ca 0xd6a57bc17b02da 0x1fbc1c34af98652)) (q (w 0x2bf62a78aaa95f7 0x2bfe2fc82d51321 0x1c3a572cae50c1d 0x199c3834b018cea) (w 0xb643394b0387a2 0xd142064b0585ae 0x2bce579841a960f 0x382584c0c10cd5)))))) (q (q (q (q (q (w 0x19b2585c0130022 0xe1a586c0c30182 0xa042f14b0f904a 0x2c4e05e82729623) (w 0xc7418c82ef1419 0x27d258bc281162b 0xc341678273017a 0x232c31a88ab02f6)) (q (w 0x1dec132809d15ce 0x2c6640c88bd045a 0x184a58dc2b70fbd 0x230c58d8b1d8ae2) (w 0x169258cc8191632 0x2c7e28e8b1b8b0a 0x20cc590c27504bd 0x187a58cc60f1632))) (q (q (w 0x15442d24b2385ba 0x1882593c581164b 0xfda594c5a909b6 0x13f2595c3e308ce) (w 0x16843104b2d8aa2 0x175c30d4b2f89ca 0x2c643fe4b318b0a 0xb3c30e4ae595ca)) (q (w 0x2cce47f83f89633 0x139259acad70ffd 0xbbc1214b3787a2 0x2cee1a083569673) (w 0x2b9459ecb351191 0x2cfe16a861e95cb 0x268e19489a309f5 0x1e9a5a0c55b0dfd)))) (q (q (q (w 0x1ecc1c34b4395ae 0x2d1e5a187c0968b 0x16243364ae595ca 0x2d2e23883369693) (w 0x2d361f283f707f2 0x14145a7c32f0de1 0xf942e74b51965a 0x6b45aac66916a7)) (q (w 0x2cb45a7850096af 0x19a25accb57169f 0x9645adc3f90666 0x18725accb590b9a) (w 0x2d762fc82db0b12 0x16ac2d283c315a9 0x2d7e5ac87f695ab 0x2d8605080a90cd1))) (q (q (w 0x2d8e2fc84b71645 0x2d6434c8b4d0191 0x6c343868b0da6 0x37c0728b2b158a) (w 0x8bc1e68078969b 0x2d9e3368b65803e 0x136437885810c35 0x19a41f283f708e2)) (q (w 0x173a5b4cb2b0d0e 0xecc30d4b6b8646 0x2d543434b6d876a 0x2dc652d818296df) (w 0x2dce09f81410c3d 0xfdc1fc8393066d 0x1a1c373866907ca 0x5245914b758d0a))))) (q (q (q (q (w 0x272c0644b238bf2 0x2dde1f083e51397 0x2cac5628b5f0d0d 0x1fa43a185f916da) (w 0x2d7429987f516c6 0x12bc22d4b5f8ba2 0x19a25bcc3e308ce 0x2d925bdc7e90e86)) (q (w 0x2dec3438b6582f2 0x2a43c28137006e 0x2d7c04e80a70142 0x1fd43fd8b6316ba) (w 0x1d0c3f3864f0c9a 0x2b942e885f916da 0x2dee5958b5896bf 0x12cc0644b7d96c2))) (q (q (w 0x2e0612c8b5296ff 0x1a2c34c8b838192 0x2bfc4fa830d0432 0xb542fc8b6d02f6) (w 0xf8c22883f6970b 0x27fc1c9894a970f 0x2e26378871d097a 0x2d742c086870d16)) (q (w 0x2e143fa864b0ff6 0x1fa43a1861d16da 0x17e416a861f170e 0x52406f4b8b8ba2) (w 0x5dc1864b8d82ca 0x2e345c54b8f8456 0xb545c785f90c3e 0x163c3fc4b8b8ba2)))) (q (q (q (w 0x18745b686871723 0x1fea5c9c7430bf2 0xc343fa822d0c96 0x19a45c98165096e) (w 0x2e3c5c580a10152 0xb5430f87430fd2 0x2b942e885f916be 0x2dcc59180de96bf)) (q (w 0x42455c4b8b8bf2 0x2dac5858b6e9727 0x200431b87e696d7 0x18dc32688c696df) (w 0x20dc3198830972b 0x3240704b95972a 0x45ccc01b172f 0x1a2c3738699066e))) (q (q (w 0x21da5cdcb0b0d0a 0x25fa5cec86b0c96 0x5ec11680df017a 0x18d431987f50ff6) (w 0x2dbc182829d1002 0xb4c5b3497f8bba 0x4dc186803705a2 0x1fd43fd817b045a)) (q (w 0x2dbc3c286350c66 0x1d0c3f487ed1002 0x27405380a10152 0x25fe5728b5f12fe) (w 0xc7c5478aa30de1 0xfe423884dd09b2 0x2a8e5958b6d07ee 0x324070801b16d1)))))))) (q (q (q (q (q (q (q (w 0xf941f0868b0d32 0x14cc3438aa30646 0x2e2c2fc8b6d16ba 0x252a551c5d11616) (w 0x2dec5a689ff1696 0x1a1c29985f90ba2 0x279c58586850dce 0xfe25a5c0e50036)) (q (w 0x2d2a5afc323063e 0x2e2c2fc8b6d1546 0x2a8e2e88b5d16be 0x116a5a5cb870979) (w 0xf8c082846f170e 0x2d9e08d83f6820b 0x14cc0828b591059 0x17e45858b5f16da))) (q (q (w 0x1a1c0c18b210ba2 0x2c2c5ae86850d4a 0x17445c585f916da 0x1a1c5af8b548d4b) (w 0x2da612c866896ab 0x1a94072801b16aa 0x2db45ae86871546 0x2d7c5c58b0b0bf2)) (q (w 0x6c33446a58ba2 0xf841f280c901c2 0x1a643438b5f0b9e 0x17e45b68b0b0d16) (w 0x2c1a551c5d11716 0x1bc45cd861b0b16 0x11c426c832b0666 0x9641fb83f90cd2)))) (q (q (q (w 0x19cc37a8aa30b9a 0x2c2c2fc8b6d0d0e 0x17445958b5f1716 0x19c4198866a9547) (w 0x2ae4084869f0d42 0xfec1fb85cd07ca 0x187426c858f0b1a 0x5bc55182db0c3e)) (q (w 0x2e2c58585f916da 0xcc62e88b2b16be 0x2d4c06483e10b9d 0x2da45b6868b0d32) (w 0x2d7c2fc8b6d0d0e 0x25241c584e68d3f 0x1a74378810908e2 0x2d7c04980c90d2a))) (q (q (w 0x19d456f46a19656 0xaac2e6825907ee 0x2bb4102858d0d42 0x6c34f82db0c3a) (w 0x2cac19880df01ca 0x2e2c58585f916da 0x22a2198c5d116be 0x20c234fc64f0c9a)) (q (w 0x1a7e34f882b0c96 0x6e2198c6a50662 0xe5c2b646a58d6a 0x19a400681a907f6) (w 0x2d4c35286e916ae 0x1ad20d4cb5f0bf2 0xfe40dc800d0cd2 0x16140d485cd04b2))))) (q (q (q (q (w 0x7342d481cf0a92 0x2d7c58585330b56 0x39403a807300a2 0x1a7c0d4c5d1003e) (w 0x2e22198c331158a 0x1984343868b09aa 0x17742cd8b5d0b02 0x17442fc8b6d0c2a)) (q (w 0x2e2c5858b848d3f 0x1212374c2d5171e 0xf844a583f70726 0x1a2c389871d097a) (w 0x1212551cb870d0a 0xe4c56fc6710e2e 0x2d7c1f0894b07ee 0xfdc1c983f8960f))) (q (q (w 0x17341f28b9296ab 0x1c6434e86f116aa 0x163c2c68b07097a 0x2e1c34f86e91546) (w 0x187c30e8b8f0572 0x2d7c198830505aa 0x17e45b68b0b1716 0x9645b543318ba2)) (q (w 0x11c426f469f8002 0x2d7c3344b698786 0x173c1f08b991616 0x73c11182cc96d7) (w 0x2bc4334800d0036 0x1a7c5b585cd07f2 0x1a14368853316be 0x2c2c34586990d0e)))) (q (q (q (w 0x2dae5aa86f08d3f 0x1a1c34f85cb0bf6 0x1a7e5858b2b16be 0x2dbe44186371045) (w 0x73a5c2c2590b9d 0xcda5c4c01b001a 0x16a42d283c70aa2 0x199437f86e70b06)) (q (w 0x2d545c28b890cd6 0x2c2c5958b5f07f2 0x2d7c33a4b938436 0x2e665958b5f0e0a) (w 0x160c5cfca230b49 0x2da400d8b989743 0xf841f284bf172e 0x14cc5858b2b1726))) (q (q (w 0xb325c9c7190d2a 0x8240e48b978356 0xcdc38286db15e2 0xfe4299821b1712) (w 0x2d7c5aa86670dce 0x15741664b999656 0x2bc419b8b990b4a 0x14cc10d83f91712)) (q (w 0x199c37387050db6 0x2e665958b5f16aa 0x7345d1c2090b51 0x2e9610d8025078e) (w 0x2e945c985cb1731 0xe541fd4b938a66 0x1bc41e184710b56 0x1a7c10d8ba11726)))))) (q (q (q (q (q (w 0x2d7c5b78b950a66 0xcdc4a5469f9656 0x1a1c5a686e716f6 0x16ac1da83c30d0a) (w 0xa9c309854f0b4a 0x2d7c299822d061a 0x39400d89e71616 0x2c2425f4b4d82f6)) (q (w 0x2d7c5aa83d109ca 0xf940644b939656 0x1a645c98b9987c2 0x1a2c33987070e3a) (w 0x13925c9c17b0d0a 0x2e4a5d3c3af0766 0x279c4fa8b0b169a 0x5ec5d380e50036))) (q (q (w 0x2ea6168830c969b 0x5ec5a68bab8432 0x2e5c596469f8d3e 0x1b543738337169b) (w 0xfe446f866b0cca 0xc36c4b9796be 0x19d438281dd059a 0x2d7c5cb85cd0556)) (q (w 0x1b642fd88de8db3 0x1b665af8b950a66 0x8b45cbcb0107a1 0x11d423886d9061a) (w 0x50c00d84e509c2 0x3940a38149017e 0x1640b389e701be 0x2cac5af8b0b0d3e)))) (q (q (q (w 0x82427c81c88d3f 0x1b6610d85a90b56 0x82c0e484f90b49 0xb325d6c21b040e) (w 0x1a845d682ab03b6 0xcdc36c84dd01be 0x1a1c36d86e7174a 0x2d7c37887050cce)) (q (w 0x76e2998b0b1656 0x2d3419b802513b1 0x1a1452586d10dce 0x86c5d046a19616) (w 0x76e29981db0d42 0xccc195821b1735 0x2e5429981db1712 0x174c2ea85c50b92))) (q (q (w 0x2d5457883f907ee 0xc320edc69f0b8e 0x8b406f80bd1436 0xf4425f84e48657) (w 0x1a1434587070e3a 0x27660bd89e71756 0x292e3ac86330ea5 0x27625a6c01b01c9)) (q (w 0x76c0bd832b1496 0x171c5aa85d51656 0x5ec5d341db8d3e 0xcda525cb6f0657) (w 0x153c38584fd0dd6 0x714272861307a2 0x279c0728b8d0386 0xb4c5578167061a))))) (q (q (q (q (w 0x18cc45941c582ce 0x2abc0e283331172 0x16920e2c16705a6 0xcdc2a58b2d0386) (w 0x19d42a786ef0e0a 0x279c072801b0c26 0x51c05f81430556 0x7145ca853301be)) (q (w 0x2d540ed805502ce 0x17242e285c707f2 0x292c5af8b2b0d3e 0x153c1e785aa80ab) (w 0x1a140e2c6130e0e 0x8b44f38aaf05a2 0x19c20edc5331616 0x121438b868b0b06))) (q (q (w 0x17439885948d3f 0xdf422a82ab040a 0x184c2a785a50d3e 0x2d540ed816d0612) (w 0x17142e385d307ee 0x2c2c1168b5f0b92 0x1a7c5cf45c98a66 0x288c2d546ef845a)) (q (w 0x1a1c5c286689497 0x2dbe1168b8905a2 0x71419481b31585 0x2e6e5c486850d56) (w 0x96401286650389 0x81410482ab039a 0x184c2a785a51736 0x17f422a8b6f056e)))) (q (q (q (w 0xfdc1fc8b890dde 0x11560b6822d16be 0x71434c8b9913b5 0x14cc58586850d16) (w 0x1a8c08441c5845a 0x160c10287050556 0xb44309854f0b4a 0x172c1f183e5038a)) (q (w 0x76c0b684550b9a 0x14cc585822d16be 0x2a845cc41c58b92 0x2c2c06f8aaf05a2) (w 0xe341c583fa83b7 0x184c2a785ab08ab 0x716299822d038a 0x17261698165155d))) (q (q (w 0x1a8e1d783b50b51 0x14cc11685c9038a 0x18d431988a8838b 0x231c32588ae8ddf) (w 0x250441b4b6f8dde 0x18dc32788ae9283 0x2e640e289409733 0x39202ac05516de)) (q (w 0x2e644a081c582ee 0xcc402a801f158a 0x139a02ac97f15ca 0x12c4270433187a2) (w 0x2e7e13a82609737 0x2e86009801101c5 0x13825d5c0c901c5 0x80430e4bad88ce))))))) (q (q (q (q (q (q (w 0x2ec62a582aa975f 0x2ece0e780d90619 0x1564bf88e300a9 0x26c2ea8699018d) (w 0xb4c1528b530d16 0x137455782d1054e 0x272412c83e507ee 0x31e299822d0b56)) (q (w 0x25fe1698169155d 0x1dac39d8a23018d 0x1a1c2c186fe818f 0x7325dac6690cd6) (w 0x6e2003c1c9000e 0x19cc37886b70afe 0x2ed400382090d0e 0x27242d585a50786))) (q (q (w 0x2cac06386130a9e 0x25fc3b5873b0ece 0x31e3b2822d0a66 0x31c04e82650ec1) (w 0x18d431987730ef2 0x2b7a063c77f0c6e 0x2e1c1fb8adf96aa 0x31c5738776976f)) (q (w 0xadc58e875e818f 0x1a1a063c0c70ef2 0x2b562d58ad5079a 0x139a5dccb210ec9) (w 0x2ee43b04bbb82e6 0x2b9402a80c71773 0x37c0a389d080ab 0x27242d2820b11c6)))) (q (q (q (w 0x20243a286130a9e 0x14cc116817b155e 0x204440b87e50ec6 0x31e40e86350c66) (w 0x945dec1b90399 0x19dc35b870f079e 0x2efe16c822d160a 0x2efa5e0c01f0389)) (q (w 0x16ac2d284550b0a 0x1d1451182d7045a 0x2efe2998bc11012 0x2a8c37885f70c3d) (w 0x11542c085890d0e 0x288c2e885ab0b4a 0x2efc557816502da 0x14cc116866109aa))) (q (q (w 0x20143a285dd0b36 0x2f0430a83051012 0x1f245558812977f 0x205c309854f0ae2) (w 0x2f0c29688129787 0x19ac5824bbf977e 0x31c4718bbe9787 0x37a063c7e50ec6)) (q (w 0x9d418a4bbf828e 0x1f945908802978b 0x1565728055018e 0x31e3e3857515f5) (w 0x279c378810516e1 0x169422a83cf0b02 0x1a1c5af85f90b56 0x2f1e58586770e1e))))) (q (q (q (q (w 0x12f42c083e116d5 0x2db430f861d170e 0x7c0e74b6b96be 0x2f2e21388289793) (w 0x22ca5e6c5d51379 0x14b44584bcf8ae2 0x21c437d4bd18a42 0x21e41c34bd39166)) (q (w 0x7225eac5710aea 0xb6c10a861d0412 0x5ac07242158bf2 0x15bc418416b803e) (w 0x8840e74bd7961e 0x15602a860e97b3 0x121c5edc44f070d 0x1b7431784ab09c2))) (q (q (w 0x169434383c30afa 0x153c2ba89c90b56 0x1f4c16782d10c26 0x25fc15b82b9155e) (w 0x2224447822d02f6 0x18dc31a8633104e 0x25fe43188650e96 0x2641a284110979)) (q (w 0xaac01280d7020e 0x6e40f08259039a 0x1bd42fc81ad0cd6 0x1a1c35f86730d6e) (w 0xf3a04cc68b0e3a 0x26456185050716 0x13540b286850e0e 0x2e3c30f85ab164e)))) (q (q (q (w 0x8b45738661061a 0x17e42ee830505aa 0xe1a04cc5d116ba 0x2c844134bdd90ca) (w 0x78c2b8888f0132 0x153c431883b0e96 0x19ca04cc97f112a 0xf0c1e683350dd6)) (q (w 0x88c2d58ac31712 0x1934444888f16c6 0x209c10a85050c9e 0x2643e982b70356) (w 0x22542e888630e96 0x266445854f12fe 0x184a10ac2cf1789 0x2663f8880d0132))) (q (q (w 0x183c04c852d1115 0x15657280550ede 0x45426481550c5d 0x15dc1c183ab026a) (w 0x198c2a785a50afa 0x2b942ee859b0cb6 0xeae44083868133 0x115434f8abf1769)) (q (w 0x1212282c5a50b56 0x13e433383fb0e26 0x2f04282855b0aa2 0x8b40d68265013a) (w 0x2d441048686890b 0xf3c5d1469f8b4a 0x156c37887090d0e 0x73c00f869f8d3e)))))) (q (q (q (q (q (w 0x2cb4389cac30392 0xf3a242c22d090a 0x16ac104897f9402 0x9643354a018b4a) (w 0x16542e985cf1747 0x82402e86730e62 0x964083809a97bf 0xc345d9866b01ae)) (q (w 0x1c2c383868505a2 0x7c5ef85a9079e 0x2b0c0e481cf0036 0x17f41be8375045a) (w 0x113c501838697bf 0x21243ab8099090a 0x13542e4888110fe 0x17742cd83050cc6))) (q (q (w 0x224c11682b90f42 0x154572877d1036 0xf9405083f88133 0x154427c87050cea) (w 0x81415544858ab6 0x96408382d117c3 0x1c2c383866b0d0a 0xdd4012801f079e)) (q (w 0xf8c5ef41078bfa 0x22da34fc69f17c7 0x25a204cc0550132 0x37c4b4c0bd04ea) (w 0x2f9e13a8a3697cb 0x2fa605080bf01bd 0x177426a8be70cb1 0x2843354beb8b36)))) (q (q (q (w 0x237a5f6c6730a0a 0x6a41e28bef8142 0x2f1c0538bec97e3 0x6b424285ab17e2) (w 0x1c4c59385d116ba 0x2745cf4713964e 0x1c4c5f8cb8b17db 0x22b432188cd0ba2)) (q (w 0x1d5c1d5844f17d6 0x2fce41a887f1092 0x2bc404e89e50f41 0x7224f2c3e31656) (w 0x1aec27c85850372 0x2a8c02e8bc70c36 0x4dc04e81a907f2 0x2d742fc87a1008a))) (q (q (w 0x21fc38983e30ba2 0x4125e3c7571092 0x1d5c3898bc7014e 0x2fc42fc887f1092) (w 0x22b432188cd0ba2 0x20d440d8bf317d6 0x2f1e10981f08e27 0x59c4b48bed01bd)) (q (w 0x166c2bb8bc692d3 0x28457886a08aef 0x19ac2e385d50ba6 0x15440d68b7d09f6) (w 0x27943828b4f0bf6 0x19cc34385770712 0x135432c89690cee 0x21fc42487570bba))))) (q (q (q (q (w 0x8bc10d88350b36 0x284054866a8713 0x19cc3438b590aef 0x8542bb8b6a8d43) (w 0x1a2c33986870e3a 0x23342e885f917e2 0x8bc1c488ad0c86 0x1d5c38982130436)) (q (w 0x20d440d887f1092 0x1df44498099116e 0x169204ccae500aa 0x27c445b43898b06) (w 0x1ffc02a80990fc2 0x190441a409980aa 0x17545aa88cd13b2 0x21fc3ab85c70ba2))) (q (q (w 0x2e4a389cb2b118a 0x39416889698036 0x1ba44fa830d13ce 0x2d5a4eccac502f6) (w 0x93410a49e59746 0x155c2a487e10c3a 0x1404197870509fa 0x2d662fc887f1092)) (q (w 0x1a1c5ac81ad13c9 0x21243ab86770ce6 0x22fa5acc5f910fe 0x2d6416d861d0b1e) (w 0x20d432088cd0bf2 0x2cac562871313b2 0x2766462887f0eae 0x12f42e68b570e31)))) (q (q (q (w 0x163458381c9176e 0x18745c38aa30412 0x17442fc82d50c3e 0x20d446682b91782) (w 0x276445686570c7e 0x231443f88490eae 0x2c1e0bd8ba893b3 0x27625abca1b171d)) (q (w 0x276645b877d11c6 0x1ba44f3896901c9 0x2b140bd89f50432 0x2d6410a8bae8dd3) (w 0x20d432088cd0bf2 0x2cac56287130dd2 0x84c462887f0eae 0x1c4e551861e8dd3))) (q (q (w 0x17442fc82b905aa 0x20d44668bc10432 0x1d5c45686570c7e 0x1ba445b496990fe) (w 0x19b2374c8c512d2 0x20d44b4c22b0432 0x1d5c2e888cd0c82 0x2d66462887f1092)) (q (w 0x1b5433982210599 0x85430e866b0402 0x20d432088cd0bf2 0x21243ab8b5912d2) (w 0x2a410988c510fe 0x276437480a70142 0xc3210ac7ff0efa 0x2e2a110c2d302ca))))))))) (q (q (q (q (q (q (q (q (w 0xe345cb42cd8ba2 0x39427084e50036 0x59c5c68be913ce 0x18fc32088ad106a) (w 0x21243ab82cd119a 0x22fa374c04f118a 0xfcc19849698ba6 0x13ea4ecc32f0652)) (q (w 0x19ac38589d914e6 0x2a405088490eae 0x18fc45687e10426 0x109c38f49d9918a) (w 0x12ec01288a110be 0x2c8c30f80e30956 0x2764466865d0bf2 0x88415b88b712d2))) (q (q (w 0x177418282d302ca 0x1df410a86e9009e 0x23342e88b628dd3 0x20d432b8641115a) (w 0x26446282150dd2 0x2b9402a88931036 0x85629688b68133 0x26657280550132)) (q (w 0xa8615082a70b9d 0x17240bd8aaf03b6 0x27945f141db9782 0x1a1c33981db0d42) (w 0x1c12153cbc10b92 0x172c2fd85fd16aa 0xf8c0d68bde8dd3 0x19dc37486a1054e)))) (q (q (q (w 0xa9e0ed8bc10b92 0x732282c4850a09 0x13e42d28a01020e 0xdd41f183f90db2) (w 0x722083c22d0a0a 0x17240838b2d0d3e 0x41e5e0822d0572 0x276c1948b7707f1)) (q (w 0x73a083c5c9020e 0x41c282c01b035a 0x22dc0ed822d054e 0x21fc424875712d2) (w 0x41e3be881b118a 0x2d7416a81db0e25 0x2f0408385d10bf2 0xae42e4887f0eae))) (q (q (w 0x41e3be881b118a 0x76e5b28b070cd9 0x172443f88490eae 0x109c1ee42a7845a) (w 0x22b426284f309e2 0x1f840228041054e 0x231415c87a113e2 0x22842e888cd006e)) (q (w 0x8b40ed42a78baa 0x29620edc0a90142 0x2d5a34fc4c902aa 0x7c0bb80e3017a) (w 0x1a7c03481fb0cda 0x220443f88490eae 0x1df405480a1045a 0xb545c7866c8d3f))))) (q (q (q (q (w 0x22b434f88cd16ba 0xa9c3f0804103b6 0x4dc01b88b713e2 0x27405080a90266) (w 0x21fc4248757020e 0x231415c87a10b92 0x2c1a01bc77d1036 0x39400d8b930432)) (q (w 0x2f040bd89f513ce 0x228458489bc820f 0xf5427984ab098a 0x1ba44f28acd10be) (w 0x1d5c33b86730d0e 0x2ac20edc87f1092 0x132426180690082 0x217c0128af8854f))) (q (q (w 0x1f822e4c3bf07aa 0xae415b87a1054e 0x252c19981db03f6 0x172427984c51142) (w 0x22b44668bc11102 0x206c2cd8969020e 0xdc45b875710fe 0x154449877d0132)) (q (w 0x2bfc5c1410795ca 0x1a2c551869913ea 0xb5430f82b91782 0xf5442f41db8bf2) (w 0x734456802509e6 0x76c10c8209160e 0xb5430f861d0956 0x1d5c4b481070bf2)))) (q (q (q (w 0xdc3be881b10fe 0x2b9402a88930132 0x1bd41a1850c820f 0x166c1e8870b117e) (w 0x172426284f283b7 0xcbc0ed84e5115a 0x22dc45089e70a02 0x30c0e181c112d2)) (q (w 0xb3406f80e5119a 0x41c5c681650442 0xdc3be881b1782 0x2b9402a88930132) (w 0x41e58980e2806f 0x1ffa0edc1770ce5 0xde02a803711c6 0x1ffc4668be71069))) (q (q (w 0xbce1798a4e8b93 0xbc434fc2750631 0x21245bd88b68d43 0x21fc0d486870bf2) (w 0x1ba62e88b5d0eae 0x2dac34fc2cf0d3d 0x1a1c2fc88350dd2 0x2d740d4868b0e3a)) (q (w 0x6a643f87570ba2 0x1ba604e8b9f1069 0x6a2389c6ab0365 0x217a0d4c7ff0dd2) (w 0x9427888a1084e 0x22b407184ab0976 0x2c8c5b18b730c3e 0x17442fc81a905ba)))))) (q (q (q (q (q (w 0x1df444988c50b92 0xc7459c83188353 0x20d444085c984ea 0x241e4838a488dd3) (w 0xdc0d486e90ffd 0x26457280551036 0x26606180de806f 0x2b9402a8215006d)) (q (w 0x15610e8b06806f 0x3220d4c6690cf5 0x400486e99296 0x25a6339890d0d2e) (w 0x14224ecca231391 0x30439b49f18afe 0x741e384e5097e 0x1ec4345871d12d2))) (q (q (w 0x3944fa8b2b0e7e 0x7ba02ac05502f6 0x132c2318737824a 0x184c1328575168a) (w 0x89c3db87810f4a 0x88404c82b90426 0x1ee40bd89d900aa 0x1563d387c50c6a)) (q (w 0x135455189c50389 0xb3415c86610c3e 0x17442fc8b5d05aa 0x1ec42ee80550c2a) (w 0xc143df87c30e7e 0x1563ae87a711c6 0x1eac04ccb210f4d 0x2c743d2405580aa)))) (q (q (q (w 0x15432687ab056e 0x1f0a02ac7b50f86 0x1ef202ac0550c1e 0x1ea402a87bb0a26) (w 0x24ba02acae5006e 0x71643788410ea2 0x24ba110c09d1201 0x222a4b4cb0b16be)) (q (w 0x160c34249d98ab2 0x1c1c33586f1017e 0x16941e7870b0e12 0x70c27e4a4f8b56) (w 0x6c00f8a4f14b3 0x29ce4f380df01ca 0x2dc435385830de1 0xf9404d4ae58306))) (q (q (w 0x26e385866b04b2 0x4f409d89db079e 0x16ac2d2807515ca 0x29640704af98a0a) (w 0x86c1178b71027a 0x2745398a5995f2 0x20b43a3881f1046 0x181c236847d04ca)) (q (w 0xafc2f9882d0ab2 0xf3c00d809a95f3 0x4f409d89db01c2 0x16ac2d2807515ca) (w 0x198c26a8af88137 0x2b962cd85dd0bfe 0x29ce5d08b5f14e5 0x29cc57cc3f309f5))))) (q (q (q (q (w 0xebc1da85a294e7 0x11b423e8a73160f 0x17cc2ac860708e6 0x7c4bf8a8e94e7) (w 0x2e844f380e5059a 0x2fb4584c5d116ba 0x11f445286431172 0x17cc303847308da)) (q (w 0x2c76539884110de 0x3941fd801b066d 0x1b9c5f68b3993ce 0x2d5e420886f0cce) (w 0x2d661f18bed07ed 0x157c2a9860516ae 0x296258eca73163a 0x2fb452ccb0b16be))) (q (q (w 0x11cc236847d160e 0xafc2f985590c0e 0x2dc403a8a8e96af 0x22e42e88b5d16e6) (w 0x11b423e88a50c86 0x21bc2f9860708e6 0xcda5b2c7511082 0x2fb41fd4b6b9712)) (q (w 0x71410d8ba516d6 0x199c373816702f2 0x6e25bdc84110de 0x1d40e685a90b0a) (w 0x2dcc5b8801f045e 0x190c45c85d116ba 0x1c1435e8b7b114a 0x2d643a8884110de)))) (q (q (q (w 0x2d942af85530c0a 0xafc2f98b1d16ae 0x168c2e68bb08ea3 0x1c1c19b83cf07f2) (w 0x51c0a186650dce 0x293c10d8b7517d2 0x6c06f89e71742 0xaaa58ec0e5003e)) (q (w 0x16520a1c1470286 0x7042e383430a1a 0x16ac1fc894b0436 0x1b9c1e783370b46) (w 0x199c39886f30e12 0x2c2458e837f0de2 0x39400f801b13ce 0x16ac56183ce9613))) (q (q (w 0x2cac52a8b38963b 0xc7c1fa4a5596be 0x7840a14b578646 0x2b0c10d822f0d0e) (w 0x19a436086ab0366 0x2daa0a1c66b0cca 0x199c10d8ba50dce 0xecc26f46c1925e)) (q (w 0x2cac3604b59875e 0x2d645ab8b0b07f6 0x4fc09d82aa8d83 0x2c1c585809a8277) (w 0x8bc03a85aa8137 0x2dac5c4814296cb 0x50e00f822f01c2 0x11f45bdc55f0c0d))))))) (q (q (q (q (q (q (w 0x1d463a88ae496fb 0x2b1452a81670d81 0x11b452c46c196b2 0x20b42ac8a730c0e) (w 0x29562f98b7d1046 0x2d7c5be8a731611 0x17cc303846d160e 0x29ce27d882c94b3)) (q (w 0x1d42d485850d49 0x7c11780e5039a 0x24c17082aa8d4b 0x17412c80e10dc6) (w 0x1b642a58bb50386 0x59c26e85a30b56 0x2cb40d684fb17ca 0x209c431883b0e96))) (q (q (w 0x16aa170cac50c2a 0x59c26e892f0436 0x11dc23482e117ca 0x135432c8ac50c0e) (w 0x166c2f985dd0bfe 0x209c431883b0e96 0xa8c30e42e18ab2 0xaaa2a5c5810a9a)) (q (w 0x78412c809305ea 0x1a1c35f866904ea 0x39405e801b003e 0x218c41d874b01be) (w 0x1b645b28b708db3 0x209c431874b059a 0x120a36cc5d116ba 0x152c36c44838e02)))) (q (q (q (w 0x222432188950ba2 0x209c2f9855905c2 0x1872170c2bd057e 0xb8444546d98b02) (w 0xaec3a8882717da 0x279427e42e180aa 0x279c072801b16ea 0x1b8e5b886870ce6)) (q (w 0xb6c380c58d0c39 0xb342e886e30ea3 0x1ad42c581b88dc7 0x96415486690a9a) (w 0x141427d83ef0b9e 0x1cc0e6882d0553 0x208c371801f01ca 0x17443a88747103e))) (q (q (w 0x29ce1f98a7293cb 0x6c25e80c111bd 0xb6c06f80e50c3e 0xb342e889690306) (w 0x1bc438c87050d52 0x2b965c0866a8d53 0x2e243744b098a0a 0x2c24374c1b30002)) (q (w 0x3940708073039e 0x1a6c35886a9003e 0xb344f287050dfe 0x20dc2e88a73059b) (w 0x11b423e882b0c7e 0x20c42f9860708e6 0xafc3a3881f1046 0x59c25f46b1857a))))) (q (q (q (q (w 0x1c641e884e709be 0x2b144f686f10e12 0x2c3a4f2cb2b13fe 0x1c241e84b93821e) (w 0x38c37880251747 0x138427381490962 0x2a4050866d02ce 0xf8c1fa4ba593ca)) (q (w 0x19d427c87051753 0x5e42738077039e 0x1a40fd8ba5003e 0x4cc02080451726) (w 0x27405080a9026e 0x135432e861513ca 0x1d1c40f88230bba 0x1cc07249e5904a))) (q (q (w 0xf9419988de9727 0x2e961fb83fb07c6 0x12e44108bcb0e3d 0xfd422d83290956) (w 0x19d4081870507c6 0x27405080a90266 0x20ac31f8837174a 0x20b42aa856313ca)) (q (w 0x1f2c3c486b10c0a 0x17742ff82bd057e 0x207c41188310be6 0x2a433a46b18e8e) (w 0xaec358471f8142 0x73415488a48d63 0x1d4400f80e500e6 0x190445785d10dc6)))) (q (q (q (w 0xdec1bc83051152 0xaa445949e59616 0x7c0728073039a 0x231c2e886e30ea2) (w 0x2c2c4f286570c86 0x2fb41bd8379060a 0x1cc58488a493cb 0x1744354801f01ca)) (q (w 0x22a437f8641115e 0x2d7c585830510d6 0x1cc58488b2974b 0x1744354801f01ca) (w 0x190c43b88c70dfe 0x2c2c5af8ba50cae 0x20fc46f4b09860a 0x237a5d2c74f10d6))) (q (q (w 0x195c3a9884510ee 0x2c2405080a9174a 0x11cc236847d13ca 0x27962f98607057e) (w 0xb3c3ec824d1789 0x190445c85d10c3a 0x17cc2a485551166 0x19d25d2c9e5057a)) (q (w 0x1ca42b48bb18666 0x2d645dac70506fe 0xf8c1f283951612 0x2d5c58583f707f6) (w 0x2de41528a2a9613 0x1ca2152c5f3095e 0x15a62b4872986fe 0x2c225e2c6cb046d)))))) (q (q (q (q (q (w 0xafc3028ba517da 0x1ac42f989e5057a 0x279615d88268d63 0x276c584c0970b9d) (w 0x1414334833504b2 0x1b9c11b888b09f6 0x17434286870d96 0x218c41d874b158a)) (q (w 0x17443a88b63060a 0x292418a4ba597da 0x21444818275178f 0x13640728019004a) (w 0x2b1433b82db0c3e 0x2d8c43188650e96 0x2e943828bed049a 0x11dc23487d30f26))) (q (q (w 0x17cc30382bd057e 0x174444788631076 0x9d40208bc69207 0x1e4c2a7886503f2) (w 0xafc44787d3049a 0x222444a8903057a 0x223c4f286570c82 0xb8602a82e10d62)) (q (w 0x152a358c2bb0fcd 0x190c400854b8ba2 0x154c30384730fea 0x2962481c6b10be6) (w 0x11cc5be86a916ca 0x2e962f9860708da 0x1bfc32188010aee 0x181c239846d0fea)))) (q (q (q (w 0x1ac418285f316fa 0xafc3f687e90e86 0x15643fb49039206 0x1aa2481c903178f) (w 0x17445ae86f10d4a 0x2f2e2aa87f68d4b 0xfdc1fd83e51761 0x15a4382871f0e0a)) (q (w 0x18742c78ab89763 0x4cc081866d05b6 0x28405485cd02f2 0xfec1fa84e7013a) (w 0x2f2c5d88395071e 0x17445b18607054a 0x19043fa880108e6 0x1fa43f687850cae))) (q (q (w 0xafc35887fb0e86 0x1fc448185f3057a 0x1dd2170c05505c2 0xaec3b249038ab2) (w 0x190c2a5877e9573 0x154c30384730ee6 0x17445c0454b8be6 0x240e54bb18be6)) (q (w 0xaac2e683f9001a 0x187c57581450372 0x16920a2cb5d05ba 0x1a1c03b82dd94f2) (w 0x1dac39d8767151e 0x1cec5d88675028a 0x2d740f086bd0de2 0x11b438286c70ba2))))) (q (q (q (q (w 0x1d9c2f98b7d0c0e 0x190c3bf8bed0ed6 0x17cc30384730ee6 0x516481854b057a) (w 0x2ed22a5c5550ee9 0xfec1fb839507ca 0x2fb43b5873b0ece 0x181c15e82a50a96)) (q (w 0x1dcc3bf84730ba2 0x5143bc86570c82 0x6b428041458be6 0x51455c42a58666) (w 0x154170876f0ec2 0xfe409e8b76828b 0xb8619489db13ce 0x59437885830ced))) (q (q (w 0xf3c06f87090e1e 0x16ac5e082e1149e 0xb8611685050b4a 0xfcc33a89c10e09) (w 0x169428282e10142 0x1d14170c813045a 0x200c26a8809100a 0x181c5be846d0ec6)) (q (w 0x17fc2ee859b0cc6 0x2c1c58bee8a97 0x17bc2f883f507ee 0x152c2c1c5cb0c06) (w 0x16ac40488050e8a 0x152e3b18803045a 0x1a1a331c58b1029 0x80c5c681df0d7e)))) (q (q (q (w 0x198c2a6861b0c3a 0x2fa2331c8090e8a 0x163c40a46bf82ca 0x1afc34382d70c3a) (w 0x198c38286f10cea 0x20143a28bc1054a 0x207457c85d11012 0x11f4408863f0cc7)) (q (w 0x200c303847308da 0x152e3b1854b102e 0xfdc005832f17dd 0x1afe2f785f109f6) (w 0x204c2a585cb0c06 0x202440287450586 0x15440688030ec6 0xa94530454b828a))) (q (q (w 0x2024402874507ee 0x19d45ed87048d8f 0x202440287451016 0x203405480a11207) (w 0x1b1c04e8137008a 0x1f2440985550ac6 0xb1416186050f0e 0x200c3b1880d00aa)) (q (w 0x15322a5c54b028a 0x2c9c2c0821b03be 0xb2436b86c30ce2 0x1c2400f8b1c83bf) (w 0x88c0d58b51039e 0x2044321881d03be 0x11cc301846d08fa 0xc1440488050902)))))))) (q (q (q (q (q (q (q (w 0x181c2e586be83bf 0x2024402874503be 0x11cc53641df9026 0x195c3208811103a) (w 0x1afc0ef88168d7f 0x1afe2ac881283bf 0x19c45958a9316f1 0x20143c382c90dae)) (q (w 0x2c0c27346c39012 0x27f40b7816b1656 0x15542b186c3014e 0x180440488050aca) (w 0x204440e88130c0a 0x1afc40b86570c82 0x1542a581df060a 0x5160a28763101a))) (q (q (w 0x29cc23982bf14a9 0x77e2f982bb0c0e 0x132458780451561 0xcfc20e454b8986) (w 0x944ed8359017a 0xefc1ea844d1042 0x17742a584f309e2 0x20dc2e882cc889b)) (q (w 0x29cc0ef8831089a 0x1d1c3e587891056 0x11b423e8823103e 0xaec15e82bf08e6) (w 0x1542f981450c0e 0x1cf43c5892e83bf 0x15430281de859b 0x152e1f2866a889b)))) (q (q (q (w 0x15dc5ab83f7054a 0x1cc0e7457796ae 0x7c1fd80e509f2 0x15de2bb86fe8d87) (w 0x293e3a3882316ae 0x27409b8045161d 0x293c22783e307ee 0x1f2c41685550ac6)) (q (w 0xaec15e82bf0f12 0x77e02a81df089a 0x26c10982750639 0x11cc15f830514b2) (w 0x17cc303847d08da 0x86c1c4409b86f6 0x73c33287128713 0x1c4e00f822f089b))) (q (q (w 0x143204dcbed0135 0x16ac2ca81c10ba6 0x3841a183cf0b46 0x50409e8bcd13b6) (w 0x1c24395818300ae 0x1bc45b286f30d4e 0x2c2c5af8a59174a 0x11f42368473057e)) (q (w 0x293e58385f30c0e 0x26e182809b17da 0xc743f1824d118d 0x73252ac2750d42) (w 0x7c07280730552 0x29542e886e30ea2 0x2c2c1bd8379060a 0xc143718a548553))))) (q (q (q (q (w 0x1b8e585837b06f2 0xcda3a8c5d114a9 0x2ddc35783f90dda 0x162c28446ed8366) (w 0x1bdc35c83430372 0x2e244a580c90d32 0x1ae61bd86ed0002 0x6cc3558b850cc9)) (q (w 0x1ae41ad83ef1712 0x29540e681cf06f6 0x39403a80730ea2 0x144027801f01c2) (w 0x14658582a90dc6 0x1420d9c21314a1 0x21cc4b4405197da 0x29545b686a88553))) (q (q (w 0x1d445af8b0b060a 0x1aa657286fe87df 0xa943a883ef00a6 0x73a355cb5f1616) (w 0x1a5435780730dd2 0x1bc41bf80e101ca 0xfbc029804f003e 0x1bf2027cb5f0d56)) (q (w 0x2fb402743ef8402 0x11b423e809b00a2 0x181c15e82bf08e6 0x78409d404f8be6) (w 0x1b9c59c818300ae 0xdfc33386a70d8a 0x1b9c0a140518de2 0xf94437866700a2)))) (q (q (q (w 0xfec15f85cd07c6 0x2d7c30286c107ee 0x154c18285f31616 0x2fb42af85610ab2) (w 0x136026871280a3 0x15da04dc605009d 0xfdc1f18b5f1616 0x16c28482a88277)) (q (w 0x4ec1d883b500b2 0xfdc36185c707c6 0x13c2b185550136 0x82410081c88277) (w 0x4ee5f6813a8287 0x9d452a8b190631 0xe5443785690a92 0xfec15e85c707c6))) (q (q (w 0x17cc5af809b07ee 0x1445f6813b009e 0x1540a281df009e 0x13c4f28054809f) (w 0x26e13a8b1480a3 0x14443282bd0fa6 0x13e0a28055009e 0x146109824b05e5)) (q (w 0x4ee09e814909c1 0x1db415e809b0ebd 0x1540a2804f1572 0x11cc5e38606809f) (w 0x13cc1098ac88307 0x1fcc17884c511ae 0x77e2e885d51002 0x146178805111ad)))))) (q (q (q (q (q (w 0x6ce2d281b30c39 0x1604527871f0e09 0x181c23681df0366 0x1fb43f48743060a) (w 0x1fd4028880116fa 0xafc3c285f30306 0x6ce15e87c70fde 0x24bc05080a90099)) (q (w 0x77e2e88b5d0d4a 0x9434386d316d5 0x2c050844d009a 0x77c1f183f507ee) (w 0xc141098a0d0272 0xc6a026c5d116ba 0x154c2ac804d120e 0x20040d9854f0c0a))) (q (q (w 0x1f1c0c187f500a2 0x1fb43f48743057a 0x2df415f87850fde 0x2ec18d404d8be6) (w 0x1e1402687fb049a 0x1ac415e87c70fde 0x15415f8145009e 0x13c3b0804f0fe2)) (q (w 0x11cc23682e0809b 0x1d1402a8b7d0c0e 0x20344018809100a 0x16ac2c1804d0ec6) (w 0x20143a2822d0d7e 0x200c3b1880d1012 0x240a027c04d00aa 0x2840548137008a)))) (q (q (q (w 0x1554028c6c7013a 0x139c303838f1026 0x1e1c3b1817b08e6 0x200c16187c9058a) (w 0x34418082728177 0x202c26284c9054e 0x60c47b8a468307 0x1343c381451016)) (q (w 0x181c236847d0cc6 0x20343e488131006 0x60e02680550ec6 0x15542b1860500a1) (w 0x2ec40888130306 0xb143c38763101a 0x15440182c30f92 0x13e026804f102e))) (q (q (w 0x28405488e11025 0x17bc2f883f707ea 0x15402785cb0c06 0x203440488050e8a) (w 0x26a027c04d0ec6 0x1a7c51540519016 0x12ac350881d0ba2 0x11cc1df881109e6)) (q (w 0x158411186070b56 0x26c2e488168137 0x203440580510f92 0x17b4350881c80a3) (w 0x51402a804f00a2 0x13602687e5009a 0x139c1fa838b07a1 0x132027c17b08e6))))) (q (q (q (q (w 0x12409b404d97a2 0x13cc1b284f080a3 0x103c06a84e08137 0xf842ec84b3142e) (w 0xf0c49840bb88e6 0x3562d585a5079a 0x19441ea843f09ed 0x60e21485e0828b)) (q (w 0xc720d9c5651555 0x12cc30d41df849a 0x93418d41e18bb2 0xaa612f87e4854f) (w 0xb8619a86d30cf5 0xbce1f383e911bd 0x2aaa1b2c27904dd 0x294072444d8aae))) (q (q (w 0xcec1ff45698036 0x160e0da892e8aef 0x1792301c68f0685 0x28c427046638502) (w 0x2864284467b81be 0x1a7e33486f28d1f 0x1a3e34786a18686 0x142c28481b50c05)) (q (w 0xd0c37a86fe8c07 0x1a9e1428a108d4b 0x19442f085390691 0x1ae612a89ce8d57) (w 0x143235fc6f30685 0x171c1f083e50d42 0x1b0621184148d43 0x1b0e4018ad70d61)))) (q (q (q (w 0xaa2362c25f0fe1 0xaec3f246c78576 0x1ba64ba833a8dc7 0x1792376c22d1585) (w 0x191c30746f78c62 0x9dc4944713892e 0x60e32381828e3f 0x37a3a8c17b13cd)) (q (w 0x119430748739232 0x23860bd830c91af 0x183a47bc4b309bd 0x15742d24903891e) (w 0xf1c29a85a8920f 0x189c25584e49233 0x103c2e589909263 0x273e29c8aba9297))) (q (q (w 0x186a50bc3cd1565 0x123c2014a198bee 0x291e10981d09463 0x1b3c1654a4f8032) (w 0x17dc4974a518d0e 0x18842fa8ac694ab 0xffa52cc58515a2 0x15445a04a6188ca)) (q (w 0xb5c10e830c94e7 0x2a3e1f0840c94f3 0x188252ac5f514a9 0x137a549c26b059e) (w 0x24bc56a8a17072e 0x5f42c485810bee 0xc34310899102d2 0x285c2fa861c872f))))))) (q (q (q (q (q (w 0xf1c2724ab38b42 0x1ba637483fe9573 0x283418b4ac3892e 0x2b5631e85e49593) (w 0x1b1e371827b0d8d 0x281a572c62504d5 0x27da57cc5d90b0a 0x14445524b198692)) (q (w 0x2ce62c28508963b 0x3125a0c5110bae 0x27433d40c58116 0x2d96216894e96a3) (w 0x24125b5c09d1255 0x146c4d94b8582de 0x16044974b89878e 0x14fc4b24ba58b12))) (q (q (w 0xb5c16c892e9763 0x61c5248ac8976b 0x16cc4ae4ac9832e 0x2f1e21c898c8b67) (w 0x24ba5e5c28511cd 0x23e25edc4b5095a 0xca41aa48f98c7a 0xb3c0af831497bf)) (q (w 0x2f962b9838697c7 0x19aa492c0b71249 0x15642d24beb813e 0x237a5f8c81317df) (w 0x117451f4bf38aaa 0x1fc040814509ea 0x19441ea836f0066 0x11cc270407f887e)))) (q (q (q (w 0x2b525fac17b028b 0x1c7425f428d851a 0x14fc1a44ad58ce2 0x2f964058be497ef) (w 0x19a45fcc6b5036d 0x1c403684e497f7 0x131431f862697fb 0xc5c510820e97ff)) (q (w 0x16aa510c2f10632 0x2052600c06f00e2 0x2bd440c88130a26 0x4bc1d480489807) (w 0x9244ef40498266 0x277e40588d48753 0x3016129828903a5 0x301e253856f0c25))) (q (q (w 0x2372604c42513ed 0x1adc33948dd8ae2 0x303623284069817 0x3f6080814d01f9) (w 0x303e14180cb01fd 0x199633286e70669 0x1382608c0eb04dd 0x181a609c46b095e)) (q (w 0x21f437d4c15942a 0x107c24b85768df7 0xd042ec8508982f 0x1e463c883869833) (w 0x2060e9808103a9 0x2b4260dc48113fd 0xbd430f4c1d9236 0x30860a980d0983f))))) (q (q (w 0xee4611c33d06cd 0x142a612c381076e 0xeec3134c278a22 0x175c58e4c29877a) (w 0x30b628884fc9857 0x42a617c4b70c3d 0x1614549410b88b2 0xbec13544598966)) (w 0x30c62f68ad09527 0xb5c619c58f0c39 0x19145e54c358bae 0x30e62c281e0986f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(3,468400752277372933),(19,9740205143287027277828),(20,9740205152083120300036),(27,544757697216952384430357315625),(36,6346400623618463793296),(38,544757697216952384430357291049),(39,55830111401494811508129553559924711440),(40,66498447125093785481150608),(42,66498742336053757865033852),(46,14942214005766452543494),(63,616566985905053828939137745048),(64,127555698237585),(76,12953387048),(77,77379849651506592546889888),(93,4686035998007800537113),(98,1252017190694215701),(99,1139541012483833900),(100,1252047977422446610),(106,153825576535832925597367927286699615567878),(118,6789194545579070529687),(126,7969822189595405746312),(130,4501415428284425150484),(131,104455752327176),(133,10404391531424638001170),(147,121506639339669),(157,53332488216599),(161,499956736397221924),(162,563003286044188704),(167,12349350047),(181,184663529318678545),(191,1582186419313723367543556622385158),(193,1139547610493493463),(212,1193490186344906756),(217,563007134804320297),(219,161631296618535),(220,161635054764071),(226,32040223973968166032490512),(236,8892375579808234807432),(237,980472087565787576298069237766),(239,9445818439364708245664),(240,572024230268117079),(263,131403519107230),(266,1134975283939319849),(272,108311895253074),(281,1582186420220897410657437207363590),(286,1085480771773636766),(289,1085480772847411358),(301,218256950845458),(312,104465953972377),(326,1148554808674230453),(336,64876689481787),(338,468429892288323589),(339,9445818439365110898848),(340,12483756090),(346,17114292378),(358,3164318368661698062457567396986896),(366,45943867127316769365426200),(368,9777152703221035737092),(371,927847638929727632),(377,262469585527588075255755751428),(378,12349259839),(382,17114292399),(405,53331616079897),(408,831929559901807477600748306448),(410,11953868503918762827780),(411,11953940561512800755716),(417,179226167279687),(418,179227241021511),(419,179227241136199),(420,1638599),(421,1753287),(434,12147957910),(447,14942340130748496445506),(452,4169450608248966471721),(459,1416251145018474405367488515633803459851321350),(461,8560284664479895593158),(464,17046642807),(468,8892393605751616381085),(469,138553096503420),(487,12396644407632368042000),(488,12396716465226405969936),(494,1080978823225868432),(495,1080987069898653840),(501,14757800630218742456338),(503,277332120402588647808542720049),(504,3837377677628765667349),(550,481942341511651369),(554,46734680629268),(556,6788973838407111024727),(577,2150173130585465956269840052797468),(578,153825742628452979832655374342796475416580),(606,12913153249393756520478),(607,12913288357382577635358),(615,1144037465621479582),(616,1144037465621446814),(617,1144036915530088606),(642,3837377657284981891077),(677,14647097646127872262148),(692,184665178854596613),(699,990910679573168328),(705,144296839210533645247139055109818902773766),(712,13503521126143666995246),(713,13503584177088541573166),(714,13503584176538450182190),(716,16108085422),(729,9445881516151058997425),(740,9445818446512137871520),(757,9445854489603344892057),(769,160631556181250637770614892553757922557958),(784,69826371108926),(785,468414498119122961),(817,140754200232129),(818,207996898847158495410928009220),(819,14352044320389790793794),(820,1769950938648330244),(821,1787965337157812228),(822,193138595101778536932424335364),(823,1805979735667294212),(824,14794766178158820032578),(825,14610172612439680614406),(826,1842008532686258180),(827,15089787958356128956422),(829,65289926796041414078832660),(830,3252489),(831,3350793),(833,3219725),(834,14351918195407746891782),(835,14462598659850004201478),(836,219906218287122),(837,14794640053176776130566),(838,3187015),(839,10779834708993706277145617594257600552370561925124),(840,3219733),(843,3252503),(845,3350807),(846,3219739),(847,1472713363241877508),(848,2109625640120602663049708705988612),(849,62129386938416),(850,262470492332633250670297276482),(851,1153058408905760937),(852,166077403320514070565952274164960676855812),(853,1121528813467664583),(854,3252517),(856,105565196886075),(857,3186983),(859,3252519),(860,1085480771773603998),(862,3350823),(863,215510050996295),(864,1121518367436087494),(865,1121501872814792768),(866,14228586580),(867,136901680930881),(870,3187007),(871,3219773),(873,3219781),(876,4686022498755535527998),(877,3350845),(878,3219805),(880,193137991266184144307630505990),(881,102266662002753),(882,14832853179),(884,9445872497405791477960),(885,3252549),(886,4169292959168036372505),(887,1157565308946219104),(888,14499618272979467206722),(890,3252551),(891,1148557009912266936),(893,9335169526511678734456),(894,277332120402588647808542720046),(895,14610298737421724516418),(896,4686022498755132506159),(897,3285357),(898,15053020595190753755202),(902,3318097),(904,130306423758996),(905,139104932864213),(906,72845197015620544632070284),(911,117659892261016),(914,7600927855912366112921),(915,7600900832665334522009),(916,13466600604851732316226),(919,927838841628598430),(922,12949965645805820968966),(923,792728652710371477),(924,3837377657285250457608),(936,3578997148809330630676),(968,119860458913820),(1068,109962438058089),(1081,855785086417838100),(1127,16107118697),(1128,436899197472735261),(1129,508960089374457885),(1130,139103053660317),(1131,17181941853),(1132,1013423177534283933),(1133,11252865191024542220294),(1134,9445872508951267549357),(1135,262470492037476332790507159556),(1136,436884902143983641),(1137,1482773),(1138,900786452974854216),(1139,1153058409979248809),(1140,12147957908),(1141,1153058409375244457),(1142,140754200363189),(1143,9445602264933125718185),(1144,828759099802067089),(1145,117110337872025),(1146,14295670937),(1147,572010485164728400),(1148,9408960991010028454041),(1149,140754200207513),(1150,101167217746073),(1151,12349513749),(1152,108307600261140),(1153,140754468692181),(1154,563003286043754525),(1155,4169459613798752452653),(1156,14295670941),(1157,7600927855912634654877),(1158,193140408490553001469529890820),(1159,1013423177534283929),(1160,1013431424675954716),(1161,17181941869),(1162,139104060350621),(1163,572010485164728352),(1164,4169459609948582707241),(1165,1507391),(1166,1507351),(1167,436900846606229533),(1168,1121523864859771033),(1169,140754468642973),(1170,1013428677709832349),(1171,118761551200325),(1172,14362804376),(1173,16711590036),(1174,2150173131189928875084353894891550),(1175,2150158270771006118235229424582662),(1176,9445881514492663824416),(1177,1153058408234655928),(1178,122610177507483),(1179,140754200232117),(1180,77380144857964063808299177),(1181,977391630326628438),(1182,1157524068603199552),(1183,833265447134036008),(1184,9482765970154007035968),(1185,101716168220736),(1186,869295894763479176),(1187,797230050293841964),(1188,436895897662758932),(1189,38387748641266718491525142),(1190,140754468872365),(1191,1121515067961442473),(1192,12148088985),(1193,927847637990056094),(1194,106114617516182),(1195,113262516904097),(1196,102816686530710),(1197,837765198806908986),(1198,140754603065537),(1199,1139547609419489464),(1200,544992186539212836),(1201,11342651542),(1202,1121523864859910328),(1203,12953493673),(1204,17614096571487847502423012084151386128),(1205,127554691473544),(1206,117110136447129),(1207,1153060609002799277),(1208,136904768684201),(1209,1121515067961417897),(1210,140754468577477),(1211,140754468831325),(1212,139104395731117),(1213,106115422945430),(1214,1139547610493231288),(1215,1947311891813782304172406491709446),(1216,77380587593328782958895257),(1217,1139529467276009620),(1218,99517144998041),(1219,860288695642955912),(1220,16711590057),(1221,140754468741277),(1222,1153058409979510985),(1223,102266125385793),(1224,572024229395619902),(1225,1139529467276009625),(1226,1153061707440644286),(1227,1148557008301646014),(1228,1085478023464296584),(1229,1135009369000779821),(1230,140204713124060),(1231,14698373277),(1232,113263389401245),(1233,77380587498686663619158089),(1234,1532079),(1235,113262248304784),(1236,1482921),(1237,4169450606598088564781),(1238,116560380526744),(1239,139104395591853),(1240,11342643224),(1241,4685981960860727042128),(1242,12550660253),(1243,139104395993261),(1244,12147990681),(1245,9482765981148183789652),(1246,531476438915391510),(1247,139653010940059),(1248,499958389490360388),(1249,1324083581831913481),(1250,35738288791561),(1251,4169450606599229276177),(1252,4169450606599229415441),(1253,25994340227052891329839108),(1254,4685981958111478079550),(1255,1153058409979502793),(1256,311984466277949301900057903110),(1257,121506639347867),(1258,1139531116543770772),(1259,14429913241),(1260,954831848063475796),(1261,328785314464317460),(1262,119859250946199),(1263,1139532214243139642),(1264,684613671397957656),(1265,77380144848943669944123561),(1266,954868682508107835),(1267,328785314934104084),(1268,3578997135614385790996),(1269,1153058408234492057),(1270,454914145604149268),(1271,454911396825079828),(1272,4353940566984199299142),(1273,3726679198787327729684),(1274,436884899660742676),(1275,118761685827737),(1276,508960090381426720),(1277,9482770507296993689696),(1278,3579051196402905620505),(1279,50583374045204),(1280,1260139122981401302580459543984575346085330950),(1281,129756130812061),(1282,122610177753243),(1283,4353927054535982506057),(1284,9371905355680884703260),(1285,436899746758762521),(1286,927847637990088862),(1287,4353900032387388612646),(1288,1153058408905760952),(1289,486445941139349577),(1290,67626139820052),(1291,18777495616067495222860172620810403846),(1292,572022031244836955),(1293,1228863),(1294,1139532766214004890),(1295,990910129817329812),(1296,1153061708379988152),(1297,16980344941),(1298,5152356036371553582015243039015096),(1299,106115020169364),(1300,1153060609002799309),(1301,572025880072405054),(1302,531478088451285062),(1303,118761685434463),(1304,1139531116745236628),(1305,864759855247261741),(1306,1008898683628757088),(1307,17114341560),(1308,4169450606599229481008),(1309,531472590490353686),(1310,67626139820100),(1311,77380144830936419401334960),(1312,4482927558662444386088048768786577),(1313,122060287959193),(1314,140201558532240),(1315,101166412267569),(1316,113262651236496),(1317,9335043355344441573424),(1318,50583374045252),(1319,101166411554825),(1320,2515211927030057334934125892730886),(1321,121510733267131),(1322,2576170576490284032236265043787782),(1323,1076422440328495152),(1324,172882219830605574496700169146098136514566),(1325,10662569380665836568582),(1326,31435797966661147397750805),(1327,21103644603738431038246131263311314950),(1328,118761551593565),(1329,2089147),(1330,7600918848713312805021),(1331,864759855516065856),(1332,1085478023464353961),(1333,106115624067225),(1334,69827377856604),(1335,65289410679062857581273236),(1336,999917878962077849),(1337,119687825596956837415600194),(1338,12752068761),(1339,756671265435885608),(1340,572019279445483552),(1341,1153061707172241598),(1342,106115624018070),(1343,118210252177567),(1344,633887566915123851698885697693),(1345,118761685827679),(1346,12550865071),(1347,1153061707440677054),(1348,563017030879158357),(1349,140203706007647),(1350,1076425189107752998),(1351,531476438915391558),(1352,131949516365865),(1353,17114292408),(1354,70125372315537142977724488),(1355,1581243),(1356,792728652710289517),(1357,1416263397510157109949863478397996593358118918),(1358,140202632265839),(1359,77077212210547395515777072),(1360,10293634499191645536262),(1361,168796006655774282597646573956035632037894),(1362,4686004481607642964006),(1363,140203706269883),(1364,544994935452770340),(1365,486445941139021865),(1366,140754602672223),(1367,508942496181854240),(1368,66498963696978244198965388),(1369,11601985144104503783337610748971165654515808714758),(1370,16711942240),(1371,2271904730338006148787891343589382),(1372,508960090515644448),(1373,1153058409375523017),(1374,1157564209166270528),(1375,50583239294995),(1376,9335119974267030994988),(1377,9445872500154570547400),(1378,436871705521192977),(1379,21103644608692609047026881621257224198),(1380,77378853383190530279874717),(1381,468429892288585764),(1382,454910296507883556),(1383,252563344724350988826827685894),(1384,572024230469492798),(1385,5608382222638172848152),(1386,2555846082063747991168796903096350),(1387,2039989),(1388,21103644608692609157716357112402395142),(1389,9445746397716004733009),(1390,16711352344),(1391,168797668211071234014984479319514989953044),(1392,123314344747336099095494722),(1393,34155991781797499349868585),(1394,141304358756536),(1395,572019281995767867),(1396,136904768684213),(1397,572019281995743291),(1398,572010484828979259),(1399,436895898602283028),(1400,436895898602283033),(1401,9371954915622247915718),(1402,16711630906),(1403,1008892082800304153),(1404,4685981958661636546633),(1405,14631403700),(1406,1067410293069815849),(1407,572010484829003835),(1408,1517749359515582468),(1409,2271892346101135253292025345753104),(1410,119688341966159519812812806),(1411,62129655578703),(1412,549504029080870931),(1413,1677885447),(1414,1764762774112797082905093928435716),(1415,119860459208768),(1416,140754200363201),(1417,1556503),(1418,9445660813377750278304),(1419,9445854475309156769952),(1420,118761685844121),(1421,4685981960860727042096),(1422,4686004481607575838758),(1423,4685981960860659482665),(1424,1581237),(1425,572022027821768727),(1426,4169459615448221655088),(1427,4685981960310971211824),(1428,314470926191642827006385979425),(1429,53332421550100),(1430,508965588745101348),(1431,38387564173825979718180896),(1432,572024230469492830),(1433,828761842943410244),(1434,16913473660),(1435,831929559901816484800003047440),(1436,4686004481607642964038),(1437,3837386685926861209608),(1438,16912449656),(1439,4686022498754260115515),(1440,572019281996062790),(1441,16711483432),(1442,119860459012136),(1443,11275272232),(1444,21103786620217017331048085033018507268),(1445,105784551419031454325391380),(1446,184665178586120197),(1447,7971266780119782930207345771823140),(1448,65289927030231347507757081),(1449,549504031429902355),(1450,46734747738132),(1451,6174711875),(1452,6510313551),(1453,973051399391569989442667167750),(1454,572022031445876783),(1455,5704802324),(1456,14499523684189595672582),(1457,572022030372134943),(1458,1121514518205628585),(1459,382851050518061076),(1460,508960090515742797),(1461,16711589909),(1462,69827176611919),(1463,1157564200911765600),(1464,1947304459941199242945950717706246),(1465,572024230804463647),(1466,136127071398036832515960092965341510025220),(1467,25692736123581175372496900),(1468,4686022487209186861082),(1469,563017031214661709),(1470,563017031214604365),(1471,84025030373112842538901522),(1472,549504031429976083),(1473,688331538433988636730353500183),(1474,563003286043729945),(1475,52232909922324),(1476,4685981960860659884105),(1477,4686004451915929427988),(1478,427877700808679444),(1479,292768063391211537),(1480,98964570234927),(1481,220690126978818056),(1482,1157564200911765568),(1483,2271830444867598520158666381901828),(1484,1157564205408174176),(1485,436899747496984607),(1486,1157564199972110415),(1487,12953493652),(1488,2147688455),(1489,14462751801481875750928),(1490,21103786620220644551435978661649580038),(1491,6510207008),(1492,50583642480708),(1493,84023517447329088113098760),(1494,436900847009046560),(1495,4686022498752112500783),(1496,1121513418694000809),(1497,257511175503540295367609491477),(1498,21103644591356310488466182758950109190),(1499,20605184107797385774398638651963834388),(1500,10201071640),(1501,436899746758762513),(1502,88859885123836129285840904),(1503,283744370790965268),(1504,292756517445337105),(1505,2576059158259565047271822003847172),(1506,122105640140007374858846224),(1507,1153058409979486409),(1508,3837138962656105013265),(1509,140754200436905),(1510,544987237797502998),(1511,1139541009463378020),(1512,8121032745),(1513,1139541012483276900),(1514,1139541012483776624),(1515,9335119974268373172288),(1516,3837125451857222836232),(1517,17614238573116594006839822204813836294),(1518,119860996178004),(1519,3837377677628564643910),(1520,36876332954686169194815514),(1521,869295894963937313),(1522,8892398116498941780026),(1523,17114341557),(1524,382823562593116179),(1525,119988322697587809748828164),(1526,12953493525),(1527,4612194985665400447024),(1528,56219662807065922023931952),(1529,20771398466877200190820725608786477060),(1530,4612122919273994133529),(1531,136904835653801),(1532,215507366379559),(1533,19948973304261589440970756),(1534,53332622319625),(1535,1148550412104376535),(1536,508966138500227081),(1537,12483108922),(1538,1085495066498605225),(1539,139104395829405),(1540,118211795796121),(1541,10883930309550351187974),(1542,117111142907997),(1543,7969754636151153696904),(1544,119309360898197),(1545,572010485097168925),(1546,563009333223923732),(1547,9335065929424987324616),(1548,4685968447862754435145),(1549,562997787881611284),(1550,828732158612742247),(1551,6789077428896397181022),(1552,117658147291287),(1553,70125667485965818562945222),(1554,1044953875034529993),(1555,4353940568633399615526),(1556,17181958351),(1557,572019281996062758),(1558,508966138433806372),(1559,4686022498754461417503),(1560,572025879736934462),(1561,4686022498754864070703),(1562,572024229798092847),(1563,139104932995241),(1564,4686022496006085288023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2295837,get4 s2295837 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2295837 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa61dc91b1861 0x308415a4c3d85ca 0x30fe15f8788856b 0x9aa620c6531795) (w 0x10320acc26f02b2 0x310e25989910b96 0x3116193832d11bd 0x1392507c515141d)) (q (w 0x175c3bb4c478792 0x139a625c77f1893 0x1532626c3c902fa 0x145428641dd83ba) (w 0x27ce05389f2989f 0xc5a628c51b15f1 0x11742bb4a819502 0xd243608af30706))) (q (q (w 0x29fc0344af38846 0x34c4944c539492 0x315e232861298ab 0x1a9625984af0d49) (w 0x1fca4e9c9d30c25 0xe1a62cc7eb18a2 0x14ec2f44c5b910a 0x317e322894c98bb)) (q (w 0x318628e822d0391 0x1a3a631c34313e1 0x2062347c3e307ca 0x21f41c3481995ea) (w 0x319e405838698cb 0x25ba634c7d1070d 0x2f3c3ec4c6b8c9a 0x25065cc8940979f)))) (q (q (q (w 0x2b0214cc29911f1 0xaec59a48f997aa 0x2de62fb8b789583 0x284a361c6c70d85) (w 0x193430746c78a2a 0x1fe29c807e9733 0x2be21d4c5730751 0xa0c3934af98a22)) (q (w 0xde0dd80368e4f 0x2dda166c78f0599 0xc8c179478f8026 0x199618f866485e7) (w 0x1a925bbc27d1879 0xecc56346a58766 0x4162fe8104958f 0x2c3252fc3b314bd))) (q (q (w 0xecc5ed4b0d8026 0x285e1d78a1697b7 0x310a5d2c3b51749 0xecc56c4c438bb2) (w 0x311618f8c4495b3 0x16ca29ac53515c5 0xecc5db45b38b6e 0x35635180d495c7)) (q (w 0x2802551c3b31545 0x2d7c5ba4a018d46 0x2a6e5b68a9a96eb 0xe5a5dbc31f11bd) (w 0xc8c3c743978966 0x1a9619086a48f1f 0x2b8a350c3230d41 0x545004ae396be))))) (q (q (q (q (w 0x2ace1d78ab29403 0x118a636c48f0c15 0x15cc1d54c6f8222 0x31ce297873898e3) (w 0x25920c0ca5b0301 0x9407149658a72 0x1a2c34c80c894b7 0x31de04580c898eb)) (q (w 0x38a63cc05d0e61 0x186a63dc179003e 0xfea63ec61f0416 0x14ac5094c7f88e6) (w 0x320e35285089903 0x183a55fc0a1157d 0x18c4642c60d074e 0x322658680de990f))) (q (q (w 0x322e19c84a307fd 0x323619d83a31405 0xffc647c4a3070d 0x1ef2646c99f191a) (w 0x32463dd87bf0a22 0x324e28b85291175 0x324c458851d1165 0x2b443fc4c919922)) (q (w 0xe1a64ac7fb1927 0x322e4cf8c8d1916 0x184c64bc575070d 0x20ba64cc99f094a) (w 0x20c4410883718a2 0x267c02283869937 0x327e0bd8760993b 0x323e4cf8c8f0269)))) (q (q (q (w 0x322a64fcc9f0619 0x327c3fa4c8b8846 0x242453187f31936 0x242c10982cf1916) (w 0x255c6478155047a 0x29961568a65193a 0x55464e823d03dd 0x1e9a645c2ad0566)) (q (w 0x3232647c7fb045a 0x3232532ca65087a 0xda2532ca65086a 0xbec4004c8d8696) (w 0xb3c3ff87f91862 0x32644848c8b0ff6 0x15645364c8b855a 0x327448581ee9933))) (q (q (w 0x16942c288be9217 0x325c45b88cd0a4a 0x267c64e81f70a9e 0x298c64e81ef0426) (w 0x328664e81f69937 0x328464b8c711189 0xc3264dc99f1936 0xa1c4eb4b299652)) (q (w 0x2cc419f8a829947 0xb3c1564a839682 0x326c64b8b3c994b 0x30f259ec99f1942) (w 0x17643f94c9b8502 0x230436388609943 0x134c5158427112a 0x329e27984f70956)))))) (q (q (q (q (q (w 0x32a63fc8c311001 0x1fea655c5591161 0x30c44184ca99952 0x229a656c82f106e) (w 0xc34544815f194e 0x22c444688bd0742 0x3052657c5ed15a2 0x329c04e88af08e6)) (q (w 0xe84186815f026e 0x32bc45c88951196 0x32be0af830c8743 0x17b454488a9194e) (w 0x223c45d88c70bae 0x196c65683a11166 0x84c2a783a7073a 0x32a40f781f715ae))) (q (q (w 0x17fc645899f1216 0x26d453189a1167a 0x15cc0fa439d993a 0x32941ce41f5847a) (w 0x32744d089b503ea 0x1ef458d87be83eb 0x434024439d8f8a 0x31ba024c1f500d2)) (q (w 0x24243c843a18926 0xe141c082c50fde 0x2a24454c8650ae7 0x1db45e08c889217) (w 0x109c0af819510d2 0xfcc436809b09da 0x181c48581ad08ca 0x219461a8aa909f6)))) (q (q (q (w 0x151c16285730f22 0xedc1dd838110fa 0x21c441c83ad070a 0x26e3d985ed0a1e) (w 0x74a019c0f10065 0x26a43f740f1850a 0x2a9c44245738f66 0xef42f985ed18ce)) (q (w 0x267e1c283bb0702 0x2c424d0cad70fdd 0x2aa443a4c898ca6 0x153c3e881ab193b) (w 0x2f045864ca790e2 0x21a400c876d01c2 0x3094213836b0882 0x219436383f3109e))) (q (q (w 0xc94485890910da 0x2aa461a84fb035a 0x1fbc3c8860710ea 0xedc1c085ed058a) (w 0x153c41c83b9075a 0x31c441288710a5a 0x268443e8ca717aa 0x309643c83850ae6)) (q (w 0x242c436863f1851 0x22144cfc825133e 0x329c5ea8c71184a 0x15cc2a78879070a) (w 0x1fba612c9a110fa 0x30966128c299642 0x21f4438854f1939 0x329e2e98874993b))))) (q (q (q (q (w 0x21d44cf809b1109 0x153c1c28bd518e2 0x21e461285b50376 0x26842b98c29104a) (w 0x1f440d58c9c8137 0x26842b988710136 0x15ce0588b9e8137 0x13822dac56510e1)) (q (w 0x12cc4c8899f97c6 0x3096614882497c7 0x9a64ec0b7173d 0x6b427c81cd06aa) (w 0x82437a867d068e 0x2b1c37f8c350286 0x136c53685630aaa 0x264430e84af09b2))) (q (q (w 0xeb4184817b1456 0x17b42e888390e92 0x15545638144868f 0x242448588650ac6) (w 0x1d241a3830d05ae 0x1e4410985ed1072 0xd1e1c28381058a 0x26e43b688e31589)) (q (w 0x1ecc1628791068e 0xe0416187d10492 0x21f42878871070a 0xef430a865d0b7e) (w 0xc1404d8879076e 0xd1e26a8c250bfe 0x242e15d8aa718cd 0xef455382bb1015)))) (q (q (q (w 0x19da654c8850776 0xd1c6544cad82fa 0x4a42794347984a 0x7c40fb85b7025a) (w 0xb143e8879104ca 0xedc1dd83810586 0x21b4612809b070a 0xd1e3f78879068e)) (q (w 0xc3410f89a90f65 0x1db40bd82ad059e 0xb0463387911372 0xe043e887ef056e) (w 0x32a6612886d070a 0x98447e80b50951 0x23f61c2838104f2 0x21e430685b703e1))) (q (q (w 0xd1c65488810136 0x32a624f86108b6f 0x26c43c864b0c19 0xd1e1a388810b6e) (w 0x16de3f789b90f21 0x192c3f788fd0c25 0x21e41db83bd0b72 0x329418648fd8136)) (q (w 0x23f43b68cb182f6 0x192c43688250426 0xef42de85b90c9a 0xd1c04d8879076e) (w 0x23844dc876c91fb 0xb5415c87910fde 0xe141c088fd1016 0x21b444288250426))))))) (q (q (q (q (q (q (w 0x16e432686330c96 0x21e41db83bd0b7a 0x97a47ec3470136 0xb0c3e84cb384f2) (w 0x32de65987ee996b 0x32e61dc83bb0829 0x29c61dc83bb14e1 0xd041ab832910e1)) (q (w 0x32ee012853710ea 0x20e43a4866f0d11 0x18140df8aa88d13 0x23c04a8abf01c2) (w 0x23c4804cbd8d12 0x73400c868906d6 0x148428285cf197a 0x21c443a83b9076e))) (q (q (w 0x84c1f08cbb109e 0x1ecc31f88850bda 0x209415d8ca70492 0xee420e408f8cae) (w 0x2d8434346898776 0x276c0718b7302ee 0x1054213884f004a 0x21d461a8689017a)) (q (w 0xeb41dd808f10d2 0x17b441c87490772 0x9243d9863f110a 0x195c4128ca70b7a) (w 0xedc04d88790b72 0x220443e88a9077a 0x209465b876d11fa 0xef41a385b90cae)))) (q (q (q (w 0x32d404d8879076e 0xd1c2dc8657104a 0xef41db809b10f2 0x2a52047c8fd1102) (w 0xff4019879113d2 0xe041308c9d013a 0xee41c28063076e 0x2a22019c76d0f66)) (q (w 0x17b401988650b6a 0xc4c32088850fde 0x1f4465a882504a6 0x1972019c86d1102) (w 0xef412688251216 0x22041c283bb0702 0x219405d886880c7 0x1e4412e80b71972))) (q (q (w 0xe041c287d1058e 0xc4c32088850fde 0x18c65a8033104a 0x16e42de808f10da) (w 0xedc04d8879068e 0x1db447e8881077a 0x104a019cad7196e 0xcc3f74063817a)) (q (w 0x23e1a0840c8067 0x206204dc3e10966 0xc4e16782d5055a 0x12cc48f43478bba) (w 0xeec1de8aa68773 0x16d62e58b3087fb 0x319a2dcc11913fd 0x1a2644282d5055a))))) (q (q (q (q (w 0x238416783850702 0xcc116886d0eda 0x1db447082cf0c5e 0x21b411683bb077a) (w 0xef431747d18066 0x1a2616786890776 0x16da43cc3850702 0x1f4443c830d02ea)) (q (w 0x8b41c2838110da 0x242401b45b78066 0x1fbc3c8849f1372 0xe04557815f0572) (w 0x22042db8033070a 0x16e443247d19016 0x119424f84970f22 0xe0453884ef10d2))) (q (q (w 0x57c1c283b70776 0x202e08c8b668b73 0x213c4388af910e9 0x16e4215844110d2) (w 0x22142db8033155e 0x16e61de83bb154e 0x1a1c4de8b611545 0xeb42d28589161a)) (q (w 0x135411688390e92 0x14cc15285d10b6e 0x288c4d0887d0066 0xef41dd8aa7110a) (w 0x1e4424f817702ca 0x1db40198aaf02da 0xe041c287d10b72 0x21b643888810b6e)))) (q (q (q (w 0x1624438cc0b0371 0x16940e688798b0a 0x184c427854f004a 0x14cc3a483ad0866) (w 0x22a64d0887d0066 0xcc3a483ad10f1 0x17dc1c7892c8e93 0x16942d486210bea)) (q (w 0x940e687490c3a 0x21b44348427109e 0x127c27788a910ca 0x5940bb816d0f22) (w 0x16e43b68aaf02be 0x1f4455388850ba2 0xedc1dd8381077a 0x14cc41c83ad070a))) (q (q (w 0x268443e8033045a 0x1a2444085b709aa 0xeb661283850702 0x47608e811909c1) (w 0x23ca1dbc4651445 0x1cdc13243bb8516 0x21d46528ad0877b 0xce1d685ed0066)) (q (w 0xce01983fd1109 0x19bc1fec693015d 0x19c01981148b6f 0x81c0e44033870a) (w 0xaec1598c6680cf 0xe141c08c29104a 0xce3d98033075a 0xe00186af0361)))))) (q (q (q (q (q (w 0x9aa1c0c5591511 0xf345dd438584fa 0x16e62a784fa875b 0xca344c0b30805) (w 0x139a019c7ef1352 0x191c50843b7876e 0x1cde0db850a8d5f 0x129424784a10f21)) (q (w 0x128c24883aa8e93 0x3223b6c8930f42 0xe3427247b38d2e 0x129446447d189c2) (w 0x22f23f7c8910f3e 0x2282412c5d70ba2 0x20e646488ad0852 0x22f21b6c32506d9))) (q (q (w 0x1284632484f8bae 0x124c62d4865891e 0x21b6245879090d3 0x126c43ac48b18b5) (w 0x7d601981f490f3 0x1a243ec03311b1 0xcc17340698066 0x220601989a685cf)) (q (w 0x90a442c033121d 0xcc11e42438066 0x22a60198a44847b 0x292246cc03312ad) (w 0xcc39248fd8066 0xe1e01983868e4b 0x1cba393c0330e4d 0xcc506472f8066)))) (q (q (q (w 0x242e0198b149203 0x1ae22e4c0330b91 0xcc58b46b98066 0x24b60198ac8921f) (w 0x2a024abc03318a5 0xcc64549a18066 0x28360198b3c934f 0x325a508c03314c9)) (q (w 0xcc4a94a458066 0x126019804892a7 0x2302019c03311a9 0x12fa46ac8a30bb6) (w 0x12fa524c4e708a2 0x12841c34a658e42 0x1ba624786e894e3 0x224a540c4a1161d))) (q (q (w 0x22b254ac8950c62 0x2332553c6310c76 0x1b024fdcaa713f6 0x2a9e5d8834915ca) (w 0x2d12564c14701c5 0x124c5ee4ae58926 0x1e8a58bc60f162b 0x1e4a59ec8af093e)) (q (w 0x25725b3c889093e 0x24b44874bb18b5a 0x2576510895c921f 0x38a510c59700d1) (w 0xf4426f4bbb817a 0x30962478c5a9817 0x124c3074c298942 0xfb43a4876c98a7))))) (q (q (q (q (w 0x322e17d82728edb 0xe1a64bc39306a9 0x18cc3074ca78222 0x124c2538c64996b) (w 0x257631b895c996f 0x184a65cc6350c4d 0x226a65dc575094e 0x235646a85d70bb2)) (q (w 0x1d6c3af81f50ec5 0x321443487a2997b 0x15241f74cbf8c1e 0x106c5fb897087df) (w 0xb40344cc1819a 0x33164548a749987 0x1e02663c493070d 0x10944c94ae595ca))) (q (q (w 0x332e65b879e9993 0x1a24bdc0cd12f5 0x18ba0cec19d0316 0x544384ccd8996) (w 0x333e531881490e3 0x2002668c28313ad 0x2dc4c14ca19942 0x334e01981329307)) (q (w 0x252a66ac6450bc5 0x1b8c3ff494b859e 0x33660b484e099af 0x336e1948a5d13d9) (w 0x33763f282b70f8d 0x337e3ff82c30f8d 0x184c670c5710cc1 0x269e4d38cde99c7)))) (q (q (q (w 0x1194671cce30c1d 0x2c1410c830c99cb 0x2bfc3c34ce78ce6 0xb143c24ce98f2a) (w 0x28ec3a64ceb8ffe 0x20f2676c013002e 0x2b3a677c3211886 0x12cc5474acf8762)) (q (w 0x1f4423386f0951f 0x5cc6234cf189c2 0x12cc48e8bcc82e7 0x1f1c1608784988f) (w 0x33d64df841c99e7 0x1e1467bc2b90fc9 0x10744df8cd299f3 0x3d4079842f0692))) (q (q (w 0x33e467a82b281e7 0x9bc217834901e6 0x3d634b8b0481e7 0xe5a669c56f15f5) (w 0x2c0a1cbc22d0a66 0xc343e884e50456 0x2d5434c80c499eb 0x2e44062ca550d16)) (q (w 0xe5c67a816902fa 0x17dc1d88621179a 0x310c25983e10bea 0x33b467787f31322) (w 0xb3c3d387f11723 0x111c1a680d304e6 0x1f9267dc0f30bba 0x5f40624cfd856e)))))))) (q (q (q (q (q (q (q (w 0xd0437e4cff82d2 0xc343e88cf50432 0x329c0994d018762 0x17d42fb8d0102be) (w 0x12cc4c88c430c42 0x301c6528cef0fe6 0x2cc30786610b36 0x12946714ca7894a)) (q (w 0x17746538cdc9a07 0x177467d8d030f4e 0x33fc6804cfb81e6 0x18842fa85f70b1e) (w 0xf8425989cd1322 0x329467fc3b10642 0x2a3c3fc84b3179a 0x340e3f98cf919da))) (q (q (w 0x5c2094d058fe2 0xd043c64d078026 0x34040ba879b1a13 0x17d42fb83b1072e) (w 0x33bc4c88c430c42 0x1f4438243978966 0x5d42c58a2d0cee 0x1e1460c834102e6)) (q (w 0x1fa43f687f90fd6 0x341c1cb82d905ae 0x10ec42c87f30966 0x33ec07980d31a0a) (w 0x602079c8010f4e 0x3cc3fa417380da 0x1fc421d87ea81e7 0x12cc2098bcd0682)))) (q (q (q (w 0x33405e87f90fe6 0x1f9c3fa880101e6 0x20f4259840c81e7 0x138242cc3210646) (w 0x33be5158c198612 0x1ffc37181f519bd 0x3cc67580f319f7 0x7d43ed40f38fce)) (q (w 0x227c21e88869a0b 0x34362398cee9a17 0x1fc2687c3e1011d 0x1fcc3f58d118136) (w 0x10c4222843d1a27 0x3cc3fe88010ff2 0x183c6428cc681e7 0x3ce07987f49a2b))) (q (q (w 0x3ca1b2c0cd06c9 0xb043eb40f39966 0x346647f83f69a2f 0x9e44dc87a308ea) (w 0x347616287a29a37 0x346e45183e11a35 0x111a59fc5f9167d 0x142a68fc3ed19a2)) (q (w 0x162c5634d218c2e 0x3ca691c61d186a 0x258c0794d1f9a3e 0x349e35c81d69a4b) (w 0x2ed2694c0310a7a 0x2da431085f50bee 0x34a444e85851662 0x21646768bcd10ce))))) (q (q (q (q (w 0x2cfc4074d2b80d6 0x34ac0348bcd150a 0x291c5944d2b8506 0x146448d85850506) (w 0xc41418d29113a 0x2f32523cd2b0966 0x2f4523889b0966 0x347c69280cb085e)) (q (w 0x12cc4de442f81e6 0x2f4217893b148f 0x1ffa217cd1f1a4a 0x12cc3f9493b858a) (w 0x34ae21d87f09a3f 0x1fcc696c3410825 0x33468f87f90fd6 0x10bc6958d25017a))) (q (q (w 0x33c45d184e4885f 0x31409d813d08e2 0x256469340c58bea 0x273440188310a7a) (w 0xbd4018828315da 0x10342e58c1e827b 0x20a45e6883292b3 0x10ec696882095db)) (q (w 0x3344148aed104e 0x10bc4178d25017a 0x12cc4eb882895db 0x3cc141842f15da) (w 0x111e4798446885f 0x98a576c28304c5 0xa0c075cd2501d6 0x742217c42f01e6)))) (q (q (q (w 0x10bc3fa4ba38d72 0x3ae079828301d6 0x1e12217cc591139 0x31643fd4c1f8572) (w 0x156430688a098b3 0x226444e86c70a9e 0x177e42985df0a76 0x177c0eb86b9085d)) (q (w 0x10c42ee82831a16 0x10be07780cb088a 0x34322efc0bd148d 0x14ec69348538966) (w 0x177c4288c51111e 0x11140798283085e 0x3bc06580eb087a 0x24aa077c7f91a4a))) (q (q (w 0x3042217c2831822 0x10bc07745df8506 0x28ea077c0eb01e6 0x10f4444842f817a) (w 0x225c22288550682 0x3bc453826f0862 0x3ae079828301d6 0x2002077c72f03a1)) (q (w 0x215607980eb15da 0x2740588aef0f45 0x10ec44a83e110aa 0x22bc1418801088e) (w 0x3ac0798cd11146 0x22542178962888f 0x11144308341087a 0x225e29d8cd490ab)))))) (q (q (q (q (q (w 0x33444518855088d 0x3ae07980eb1182 0x3ce139815d0831 0x335a0aec4af1759) (w 0x236417b8cdd135e 0x111e1df84e685ef 0x15bc304857100a1 0x8442e085bd0cba)) (q (w 0x330c1b08273041a 0x14607c802d06c6 0x64403482f704e5 0xcfc59c87fb00a2) (w 0x1ff43d385210836 0x3ac58c8279019a 0x14607580cd01e6 0x1e14079ca2f123d))) (q (q (w 0x9e407580cd00a2 0x33fa028c2790fe6 0x2f34683820d9436 0xbde0698a8f0966) (w 0x31427280770619 0x188407c858f02be 0xb3c6618991139a 0x1ea413989b5134a)) (q (w 0x3ac06982f70f5e 0x341c204885907c2 0xec457f84b3179a 0x1ff40288a8f0682) (w 0x340c3c040c584f2 0xbde2598409123e 0x9e406980c50ffa 0x2f420740c580a2)))) (q (q (q (w 0x14425983e1018a 0x316517861e80a3 0x14602882790fcd 0x17d42868b550b05) (w 0x5f40628b5f0b96 0x106c186833f02d2 0x14845958273059e 0x1fcc04d8b90818b)) (q (w 0x87c13980c5059e 0x3ac06981f50f8e 0x1fb43a180e9013a 0x3cc3f9409b84f2) (w 0x34c04d82f70f0a 0x9e402880e901d6 0x1fca04dc2790f4e 0xb5457f861f145e))) (q (q (w 0x3ac04d87e50bf2 0x1ff402880e904f2 0x14613c87e704f2 0x17dc680815f01f1) (w 0x310c3108cc30bea 0xbe41cb8991139a 0x1e4a04dc4b3059e 0x26c13940c58e92)) (q (w 0x1fcc42c84b31a0e 0x3ce4d2827901d6 0xaca17bc2670559 0x13921b0c419137e) (w 0x128457d436380ee 0xe5e20c840308ba 0x3ac1cb8ca701e5 0x9e43d380510fe2))))) (q (q (q (q (w 0xe5e0fa878481e7 0x1ffc162858399be 0xbdc13c80f310ab 0x184c67087c681e7) (w 0x119416089af8c1e 0x1fcc25989bf89c2 0x1e1449d817506c2 0x1fc407980e90166)) (q (w 0x3a6028827901d6 0xd7c267815101f1 0x1064201840508ba 0x3ce066841b0692) (w 0x1fc43f28aff0fe6 0x3a4028827901d6 0x1fc40598cf881f3 0x14413c80e901f2))) (q (q (w 0x3a628b88b480a3 0x1f9c02882790ff9 0x9843fe405184f2 0x206415d88c881f3) (w 0xd860fa87a486bf 0x26f454780bd0419 0x33b43f987a70966 0x32cc02889d701a6)) (q (w 0x1f92106c0510d8a 0x9a2362c7f315fe 0xab204dc9d70136 0x269404d80bd1296) (w 0x1fcc2598d0710b2 0x26fa04dc26113ae 0x26a4a5c78502ea 0x3ac4eb820d194e)))) (q (q (q (w 0x9843d3805104c2 0x269c675409b80a2 0x144106809b04c2 0x252a04dc05101f2) (w 0x1444eb87f30966 0x26c10680b50166 0x26c05980b519d6 0x98c362409b841a)) (q (w 0x83402880eb01e6 0x33dc67440f38136 0x3cc05a80b313ae 0x26e04d820d00a2) (w 0x3ce02882610fce 0x27fa028c05113ad 0x1e2441380f988ea 0x1f9c04e80b1016a))) (q (q (w 0x26c07980511052 0x26e65987f480a3 0x1ac440405180a2 0x83602887f881e7) (w 0x215466b426391d2 0x247c259889a8d8b 0x9e43cd888d13ae 0x14410680b1016a)) (q (w 0x51c207420d84c6 0x252e2478a8084c7 0x229c028820d105d 0x11643f9405180a2) (w 0xa1c2f286450ff6 0x1440758ca30ff2 0x328c68987f8841b 0x8341438a2500a2))))))) (q (q (q (q (q (q (w 0xa1c2f380eb00a2 0x2732106c0eb00a2 0x1fec3f982ad059e 0x269e47d86450ff2) (w 0x2c7c2a78915183d 0x323c3fd89a715ea 0x328c47d86450ff2 0x24563d38051041a)) (q (w 0xb143c28a1119ad 0x25943ff82c30f8e 0x83447d89150cbe 0x2d02106c051050e) (w 0x252c3094915867e 0x83610687e6934f 0x832031c06312b1 0x23ca106c05115ae))) (q (q (w 0x8343fa4959850e 0x1fe2028c05115ae 0x12cc031420d98b2 0x1fe43f587f30682) (w 0xa0c075834913ee 0x311c3f849bd80a2 0x264c14187fd0fe6 0x264e02880eb19a2)) (q (w 0x1fea4dfccd100a1 0x11641b789f78a7a 0x12cc0ba84e5077e 0xd2c3fc87f30f0a) (w 0x26f40188993137e 0xdbe028828301d6 0x18a4c9ccb70c1d 0x4f441040638682)))) (q (q (q (w 0x4f614184b300c6 0x172c4decb311061 0x2f4065840f1a52 0x12cc031882112c6) (w 0x20bc66888290506 0x33ec1b7c36f00a2 0x26f24dfc36f19d6 0x18c06588211a52)) (q (w 0x334441484b3027a 0x20bc2f680510506 0x1fd41b789bf106a 0xdbe2da840e827b) (w 0x183c2dac48f070d 0x3c24dec60d0aea 0x2272078c53b0482 0x3c457f889b15ce))) (q (q (w 0x32c0348a8515ea 0x3344141813d12c6 0x2fdc2f340f180a2 0x258c0658d268483) (w 0x253c141820d0a76 0xa0c09e80eb1982 0xac07840eb80a2 0x1f9c3fa805101d6)) (q (w 0x146028828304be 0x9e445789d71a35 0x1f8a075c0511002 0xf8c25f40f183ea) (w 0x8360288800827b 0x14602880eb1129 0x14602888f50419 0x3ae3ec83290f9d))))) (q (q (q (q (w 0xd8a106c3330a01 0x1d40c0436380e6 0x226e1c583f48303 0x19dc52a8ae109be) (w 0x1a4c056494f82fa 0xfd40d683e50cde 0x26fe1948cdb13da 0x28462f68b7d1749)) (q (w 0x32b234fc69f0689 0x317c6474a1b82d2 0x5c41864a2599e6 0x123c53841718456) (w 0x33d40b4894e945f 0x17d42fb858f0b0a 0x253e30f86210b96 0xcbc394c7290ad5))) (q (q (w 0x9a523caa912c2 0x286c2704007800e 0x159c309870508ca 0x16145548a470a9e) (w 0x185c64140278bfe 0x89418646178bea 0x162c5238a7182fa 0x185c30e8ad11a46)) (q (w 0x12bc4b08329065e 0x1b2c11a46178a26 0x291e03b805d1566 0x2bea540c3f30a01) (w 0x301c3078a8f8926 0x321458a4ab38c8a 0x14bc4df4aed8c1e 0x1ffc14985e4937f)))) (q (q (q (w 0x44e0aa811295df 0x2e9257fcb2f0619 0x2c56310861f0bee 0x2c7e5d28a550c39) (w 0x1ca259cc52717bd 0xaec3e44729871e 0x28941864b918fc2 0xaca512c78502ea)) (q (w 0x1882089c2ad0226 0x139a5d6c3b50766 0x2fde0be830d00ee 0x2b8437e8a1b15fd) (w 0x2bfe2388621175a 0xc342738201148d 0x304625b8cd8948f 0x1422623c52b19b5))) (q (q (w 0x2d943f54c598a26 0xf1c4d54c838fe6 0x15da653c5270aba 0x56c2678383091e) (w 0x9045b286c10836 0x12bc60c861e82b7 0x12bc30f42418bee 0x2dfc310441b8bee)) (q (w 0x295457082010d36 0x2a82360c4710bea 0x264430e80c90402 0x293c18646c18d82) (w 0x17d45714a4f81ca 0x291c30e4aa18b96 0x2dfe05f81a895c7 0x184a656cce30fbd)))))) (q (q (q (q (q (w 0x331c3074cb78aea 0x2d92660c645180e 0x12dc5d24b65850a 0x30443c783f699ab) (w 0x2c7c25b8b2e99b3 0x139a597ca79061a 0xfea66dc4710786 0x236c11a4ce1865e)) (q (w 0x12a652984a8846b 0x1e5a46dc53f12e1 0x32142544a5383ea 0xf9408444a98c1e) (w 0x874594410987c6 0x16362c686fe9653 0x38a674c2c50f2d 0x335430f4cf197fa))) (q (q (w 0x124c5874cd58c3a 0x19fc3874cf5894e 0x11541a983d10052 0xfec27380e500e2) (w 0x33ee2be85bc8cff 0x142a67fc575161d 0x1c3c6054d01840e 0x2aea605c677158e)) (q (w 0x2e945944abb8a7e 0xcbc58a84af158e 0x14941f88b2d07ea 0x304439d87670eea) (w 0x2b4a58ac77b17ee 0x2c5658a83f70b96 0x183c642845f070d 0xb543b18b29855e)))) (q (q (q (w 0x235c58a4d03859e 0x1443b986611a06 0x14456e4b158b36 0x185c4a74add962a) (w 0x17fc3ba8acd0eee 0x1dec39d87670ed6 0x1d8a4a7c0510ee6 0x253c16782d5055a)) (q (w 0x288c554494f80a2 0x340e13b8260962b 0x253c685c9a90eb9 0x1da24a7c0510ec2) (w 0xee43b889cf13da 0x27423a86450eea 0x1dcc660875b1256 0x1d8456e8779129e))) (q (q (w 0x2d844fa492b80a2 0x3243f48743129f 0x86467386870d2e 0x1fb43a188e117ee) (w 0x5ec27084b31822 0x330615687e495bb 0x2b74686c2cf05aa 0x87c4d74d13957e)) (q (w 0x26bc686830c935f 0x24ac0bd8d1308ca 0x1ecc67349af8fea 0xee406f8abf1822) (w 0x1d0c053847502d6 0x2382689c17b0fda 0x2aba68dc1bb191e 0xd1c68d4d1f82f6))))) (q (q (q (q (w 0x26bc49587f51566 0x1fcc4e787ea9a4b 0x349e32283b913fa 0x274a68dcd1b0fe9) (w 0x9cc61681530a9e 0x2bd43fb82af0ff2 0x1fec68d82cf05aa 0x1fd469287851a4e)) (q (w 0x32520a9c9af1256 0x1fda4d7c5f905aa 0x152439449d3988e 0x185c0f484e50c42) (w 0x1fe430bc15d1552 0x1d0c2ff830d0fee 0x1ff43fa87ed0fd2 0x24ac0bd8d0d0b36))) (q (q (w 0x2433f4d258fea 0x2cba33fc94901ca 0x2432597c30d0462 0x32407180df000a) (w 0x12cc1e68b050d2e 0x13842738abf13f2 0x1616c817b14f2 0x1fec66d8d0d165d)) (q (w 0x1fb43f487431a4a 0x1fd4495817b02ba 0x29e41138a509a4b 0x320a693c17b061a) (w 0x27e42598c83850a 0x34a63fd817b09c2 0x2cba695ccbb15f5 0x5ec3f687e90e86)))) (q (q (q (w 0x34a423384710ff6 0x54c3d38d25186e 0x320a0a9c7f51256 0x11d40bd83b913f2) (w 0x34941a381528773 0x320e5c08baa82a7 0x86433986970966 0x940bd8ba10456)) (q (w 0x15ac5544d258bf2 0xc322b5c8410b22 0xfea2c8c17b1a4a 0xdcc420c38b16c2) (w 0x1c1c165859107a2 0x1a2c34286870dae 0x17fc60884e109ce 0x2e9c5d0859b022e))) (q (q (w 0xc341158219043e 0x1f34570437382f6 0x164623285f519c6 0xb2a692c6db0c3e) (w 0x17fc692861f0bf2 0x1d441f9835a9a4b 0x2702694c0250a6e 0x22d4563852f0652)) (q (w 0x164430e8d29108e 0x349425b84d70cee 0x87c5d38ba1022e 0x5ec186822b0432) (w 0x3496495837308e2 0x1b3c3428b630595 0x13941e887090e0e 0x34a65d3859b0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x2e040648b6101bd 0x19cc34b86870966 0x34b60bd8ba7096e 0x1c8c696837b0ad5) (w 0x12dc02e87310d0a 0x32b430e817b174e 0x5ec5d0859b0bfe 0x19dc36b85910596)) (q (w 0x349469484b70d16 0x8ac1b9846508e2 0x17fc186821f0432 0x5ec5d38ba1022e) (w 0x87c63943739256 0x1a142fa870086f7 0xf4438487070de2 0x164615b88188ad7))) (q (q (w 0xb2c380c6db0e09 0x1cc62fc85f50bee 0x34966088a470c3a 0x1ea41d08c071689) (w 0xf046928d29856e 0x17fc27084e70956 0x1eb439f87b1022e 0x1bf401387ba9a4b)) (q (w 0x188430f82010bea 0x1f043d6873f0f62 0x338c3d2402788e2 0x119401384ab1a52) (w 0xc342cd8d25004f 0x24ac0bd837302ba 0xe3c28187ba8dfb 0x139c5fb856b0716)))) (q (q (q (w 0x1cfc3d8859b1822 0x8d2692c15d0f5a 0x34925d7c731175e 0xc340ae86fd004e) (w 0x166c495817b06e6 0x1874100866c804f 0x11541fa80a90b96 0x2afc5ab856b0716)) (q (w 0x139c608815d175a 0xdce5fb817b061a 0x1f32336c8e301c9 0x1bf62ff873119c6) (w 0x184c3ec854f0a05 0x392692c3f319c6 0x140c1f98333121a 0x54c4d480268a07))) (q (q (w 0x172c44d8730804f 0x21042b5489b96ae 0x21065d6868716ae 0x21040128c830595) (w 0x339c34386970d9e 0x18742d08a470402 0x5741868bad1136 0x139c6088b5717ee)) (q (w 0x16860bd84e10966 0x311c1d08bd30c19 0x89c15b8373102e 0x17fc27084ab0b42) (w 0x235c0bd830d022e 0x264c330817b1742 0x9e49580270cc2 0x115407283530ad5))))) (q (q (q (q (w 0x139c5fb80a71292 0x2eb45ab85a11822 0x1e0a1d0c17b02ba 0xe84232847519c6) (w 0x5ec5d080270bfe 0x1e622d0c59b1256 0x21062cd8373188e 0x226e2388ac715fd)) (q (w 0x13f425b852b0a05 0x140e44d85f50c3e 0x21042328799162a 0x85c112821f0f16) (w 0x9c2d082c103d2 0x5741868bad1742 0x2cba112c92b02f6 0x2d5c27383a10786))) (q (q (w 0xe860bd815d175a 0x11c43c58b2f0f39 0x16860ae8bad08ea 0xe8416082270f39) (w 0x2e8418682250b42 0x9c495817b0bfe 0x16864d487c0844b 0x211c43d856b13fa)) (q (w 0x30440ae859b0eaa 0x5ec23a84e717ee 0x11d405384e708aa 0x24ac0a9879f02f6) (w 0x1682013c225004e 0x5ec186856b845a 0x9c461892b02a6 0x3244a74027844a)))) (q (q (q (w 0xb6458286870d2e 0x2e9c55f8b5705ae 0x8960bd84e10966 0x32416586cf0d29) (w 0xb54112807101c6 0x12cc2738abf05b2 0x3d23aac17b09c2 0x37c07280c900e2)) (q (w 0x139c2598755014e 0x5ec55f8ba709c2 0x9c2ff80f585b2 0x1d56495817b1742) (w 0x3492420c0950b9d 0x2545a9489b88ca 0x2ff425980c9129f 0x1a5c44d80df01ca))) (q (q (w 0x11c416586fd0daa 0x11d42328ba714a2 0xb6416b8ba10eaa 0x24ac0bd802705aa) (w 0x2d8434a46fd8bfe 0x1c407280e30192 0x138427384b3044a 0x2e8416c8b57157e)) (q (w 0x896495802702f6 0xb3c156880516c1 0xb6416b868705aa 0x279c00d8b748eab) (w 0x226e0728ba7089a 0x226c4c9c9a90f51 0x1d544b482ad1806 0xb5c16c82d5059e)))))) (q (q (q (q (q (w 0x5ec5d3846708e2 0x9dc5e487a88eab 0xb3c1568c0304c2 0xab44c9489b85aa) (w 0x226c04e8ac5148f 0x1d5616a82cf0eaa 0xb3c3aa821f148d 0x2e8437e822505aa)) (q (w 0x9c495817b02a6 0x896118830c804f 0x9e0a98ad7004d 0x2eba1b0c3610f01) (w 0x5645d146fd975a 0x2745c68aa28eab 0x17fc115821904ca 0x187c4d487b90e9e))) (q (q (w 0xcc01b489b8bf2 0x226c186815f148f 0x1e5c49580510bfe 0x294c40889a90f72) (w 0xb5401381530fae 0x9c3eb8a531022 0x14cc2908ab694a3 0x71e0e381cf0412)) (q (w 0x36455bcadf1429 0x172c2fa85f7038e 0x73a0e3c61f0c42 0x2b7e3dc88ab146a) (w 0x2a8c5508c35114d 0x5940e38adf01b2 0x1ee410f830d02ee 0x1d3c41f886b0bfe)))) (q (q (q (w 0xab44084adf9156 0x2b7c15b82cf15ff 0x24ac0a98a511352 0x1cd425e4a51804e) (w 0xc3430f8219171a 0xb643d98b04897b 0x5b406f816b097a 0x1cd64d487b8897b)) (q (w 0x28544ff83e3097a 0x338c2328abf07ee 0x12f6053874f10d6 0x24ac0a98a511a2e) (w 0x54c56b8027804e 0x327c69183ee82a7 0xe3c5578bf70c3a 0x1e9c14e891b09ce))) (q (q (w 0x33bc2f687e90e86 0x1d840bd87ff0482 0x246e6088ae287df 0x170c29e89d30fd5) (w 0x246c00287fb0492 0x139c1df83ef0376 0x337c161854f0482 0x5ec2f684731512)) (q (w 0x1d0c3f487ed0ffa 0x1d7a002c7610ffe 0x1d8c161824183ea 0xfbe16282bb0eb6) (w 0x12bc597492b8efa 0x17b4544861f0abe 0x347c3e187ad0f62 0x1cc22afc17b1742))))) (q (q (q (q (w 0x17b442483a108e2 0x153c22385be93a7 0x139a223c4731512 0x2a242a48ac7071e) (w 0x864115817b1742 0x11cc30f861d11c2 0x2944223884494a3 0x12dc34586d70596)) (q (w 0x274c30e861f0afa 0x84c0bd8ba1175a 0xa7c47082190456 0x212469682ca94a3) (w 0x187c25b868b0dae 0x5ec5d08bad13a6 0xaec223881695bf 0x274c30e857d15be))) (q (q (w 0x111e0bd8ba1175a 0x111a56fc2bb1031 0x84c115821914a2 0x246a223c55f11c2) (w 0x17b4239861f095e 0x157e3e187ad0f62 0x111c23a82c50741 0x111e0bd8ba10abe)) (q (w 0xb0c3e1821f11c1 0x54c32e892b088e 0x9043ad444780a2 0x1d8c16282c30483) (w 0x1a2a528c2d50efa 0x206c16586d701e6 0xb6416a887f0f42 0x3ce0bd8ba105ae)))) (q (q (q (w 0xf422a9c553142d 0x1a5c38780c914b6 0xb5c16c8b050cee 0x296c5898c7a94b7) (w 0x574273838f0aa6 0x2db405d8abf16ae 0xb5c16c82cf1512 0x2ee23985ed02f6)) (q (w 0x181a2a9c5630c0d 0x154c4978a5b8aaa 0x2b8e23985ed02ba 0x5ec5d080bb01e5) (w 0x5ec5d080f48177 0x2ee05d8475058a 0x1c437f87b301c5 0x139c57185630aaa))) (q (q (w 0x1eec4298abf02ba 0x1ec42f684731512 0xb6405d87c30f5a 0x2ee0bd8ba105ae) (w 0xb54079cca51035 0x111c52880bb0586 0x1d6a05dc05102a6 0xaec162876303ea)) (q (w 0x1df4223c75f01eb 0x39404e8d028f67 0x2cbc25b86fd00de 0x119c4e9861f061a) (w 0x21fc1d0847508e2 0x5ec5d081bb1092 0xecc5ab891a80df 0x1e7a1d0c61f095e))))))) (q (q (q (q (q (q (w 0x11cc1d0491b83ea 0x5ec5d0806f0bda 0x1df2037c1bb0f66 0x311c45b47b38586) (w 0x185c281437386e6 0x85c0f48373116e 0x29c4186815d044e 0x2e84424887f1192)) (q (w 0x1bc3d9817b0586 0x9dc135406f8376 0x2ec03782cf06e7 0x1440a9865d000a) (w 0x1be1628396800b 0xe5e16180bb8f8e 0x54c0028ad70d89 0x140e0548b4c800b))) (q (q (w 0x185e3cc81f50fb1 0x185418283ed0009 0x274e0098c74800b 0x2382223c7b3088d) (w 0x246c3ef4a518386 0xc1402884469237 0x274a223c5ff0c2a 0x2b144fa8abf16da)) (q (w 0xb5c23985ed10a6 0x214e132809d05b2 0x1ea2538c27706c1 0xb544298a7104ee) (w 0x111c12f82c3058a 0x27452880e490a7 0x157a528c17b04ca 0x214c1618a5104ee)))) (q (q (q (w 0x97c223817b1742 0x1b8a223c5ff000a 0x111e223855f872e 0x33621b9c3730f85) (w 0x2dd40d582cb08ea 0x27d456286870d9e 0xb6416b82d513ce 0x5ec5d3817b0a06)) (q (w 0x214e13b87c28597 0x9dc3d488e30595 0x97c65287630e8a 0x1854182805105aa) (w 0x1dd2538c447000a 0x2cba571c75f0356 0x187c257817b19b6 0xfdc2a58ce6962b))) (q (q (w 0x11d40b8800d1822 0x1d9c39d894902ea 0x2b8a2a5c09d0ed6 0xcbc2c64ae3941a) (w 0x19a433587750d0e 0xfec1fb800d07ca 0x1dac3b3873b17ee 0x18743af8ce51656)) (q (w 0x2742fc8b63056e 0x1df456b8a7104ca 0x18540288005088e 0x2b8c3b1458d860a) (w 0x9942a5875b0b1a 0x1442238a71000a 0x14468583050c2a 0x29442a5c3050c2a))))) (q (q (q (q (w 0xe822c6c00514e2 0x12dc37e43a1942a 0x11c43988b2f0c3e 0x3944e283a108ea) (w 0x5760bd815d061a 0xe860bd81e70619 0x2eb41d08b5f02b9 0x5ec5d0809d02bb)) (q (w 0x111c538854b0b1a 0x28922a5c265000a 0x1fea2c6c1bb022e 0x1e140bd8ab3155e) (w 0x1443b08d0d0b1a 0x185418284470ffe 0xee43d3458d8a96 0x28405480028773))) (q (q (w 0x30441128d268dfb 0x8c466a49c582f6 0x11c40bd830d0e62 0x1d0c14f89c508ce) (w 0x1fec1dc87ed0fd2 0x34342c687a7186e 0x1443b084470ffe 0xee62a58615060a)) (q (w 0xee457a85f91629 0x1fec3f687e90e86 0x16343d38d0d186e 0x14422387ff0ec2) (w 0xe842a58615060a 0x152c3b080051a1a 0xee6182861500a2 0x28405e8c7b1785)))) (q (q (q (w 0x1d0c00282cb05ea 0xa7428187ed0fd2 0x1d841dc817b0376 0xc14223854b00a2) (w 0x2d8c3f242cb8c2a 0x10456e88810d82 0x39407181f90142 0x70c11587c70ae2)) (q (w 0xc341d08213191e 0x6ec68987850596 0x1d0c22387ff000a 0x1d840bd87ed0fd2) (w 0xc1430a80510a96 0xbd62a58d0c8597 0xbd41d086fd02b9 0x1d843a187e90596))) (q (q (w 0x14400284470a96 0x2c12002c615060a 0x73c2e7801f04b6 0xb543a7886b060e) (w 0x22941f880a10bda 0x22b43b981bb146a 0x14400283ed02a6 0x37a0aec3050c2a)) (q (w 0x27fc55f89d30612 0x24bc2aa84fc84b7 0x1404197825b08da 0x28d4452815d1782) (w 0x6ec41f874f10d6 0x22b43b982d905ae 0x14400283ed02a6 0x22aa0a9c3050c2a)))))) (q (q (q (q (q (w 0x143fa815315ae 0xb1425e88ac82a7 0x204456b877314a6 0x14400287f505aa) (w 0x22920aec3050c2a 0x5743eb825b8356 0x2ad20a9c153000a 0xaec408415d800a)) (q (w 0x1467481f50597 0xc340af804c85eb 0x294c408889b0066 0xbd445684bd0f2e) (w 0x6ec1f687f50fae 0x574455877302a6 0xc1430a8051000a 0x22b412d802682a7))) (q (q (w 0xfb40ae81530586 0x9e1828615000a 0x1fd20a9c1770d0d 0x1401387b91352) (w 0x9e28b8aaa800b 0x5760d5855d1859 0x142212dc6b903a5 0x122c37d42f58642)) (q (w 0xe86325860f0c1a 0x96a1dcc227120d 0x74007425b8a7a 0x2e2007c039035e) (w 0x1fea00ec3ed01a6 0x2b5c3fc8ad71876 0x25fa01ccad70ffe 0x2bd2223c01f004a)))) (q (q (q (w 0x6d4223406f80de 0x14741168c61039e 0x2b040378cde897b 0x36a037c03904f6) (w 0x9ec3ff40db9626 0x1d8201cc03900de 0x2c9c5da406f850e 0x1154223454b845a)) (q (w 0x13ea2c6c01101b2 0x5940ed46c1863e 0x1bf614385e483b7 0xb0c3e381f50dc5) (w 0x1b8e1628ad70f0a 0x1fa3a7cd050f35 0x2bba03fc43f0d56 0xe437184430ca2))) (q (q (w 0x2cec41c46ab800a 0x135413d88bf0bca 0x14bc01286510bba 0x1fc42f88b70652) (w 0x1aac3be87c30ffe 0xe600280390dc6 0x321403fc48b15f5 0x122c1c346518c1e)) (q (w 0x1b8e3078c850d57 0x1fec3dccaf90fe5 0x20fe32386509073 0x21ae24d85750c21) (w 0x21ac440c86d0c1d 0x29143e7489b931e 0xe432386e2914b 0x32142bc4039800a))))) (q (q (q (q (w 0xb0c3c145798c1a 0x262401c497f8f42 0x236e21f88da938b 0x54a512c6b7036d) (w 0x271442a415382ca 0x1d8242ac9c519ae 0x1fca14dc29b0522 0x2dac4f74a359352)) (q (w 0x20e601c8a351072 0x236c41c825f0fd5 0x1a9c0028039050a 0x1a9e00286470072) (w 0xe435386471795 0xc3201cc00510aa 0x27143fc46a782da 0x27143fb40398072))) (q (q (w 0x26e43ce40398072 0x20e63fd8779058a 0x1dd242ac30715a1 0x2fbc3fb48db97de) (w 0x161442a88db1966 0x20e664888390bda 0x11041b383251665 0xcfc1f08af910be)) (q (w 0x275c45048db9682 0x9e42d483bf11b6 0x1df43ff822d0b0a 0x20e43e188b7118a) (w 0x324401c8543000a 0x161411685a49073 0x185c40948db8ab2 0x236c42a839c8c2f)))) (q (q (q (w 0x185c2f686150ab2 0x324416182bb058a 0x154e23e85528c2f 0xaec42ac1f5102d) (w 0xb0c3ee82c50f3a 0xfd230bc61711b7 0x13e424283e308a2 0x2b4459882d9097a)) (q (w 0x2fa425e49c5871e 0x1bc4242866b02a6 0xe3c4e285f70dfe 0x2c9c2d485a5036a) (w 0x8b42c282a5163a 0x212443f88b7118a 0x1426a87c30eae 0x54e41c86171922))) (q (q (w 0xb6422383090cd9 0x16a41c78ad1186a 0x161428e822d0b4a 0x185e01c88bc897b) (w 0x73400880710a95 0x11b438286bd0372 0x156453686c10b56 0x22c459382d7045a)) (q (w 0x119456d454b845a 0x57c6558a6d0b56 0x152c30f830d0956 0xe4182865b000a) (w 0x8b45488b6d0c2a 0x54c30b85ed16fa 0x5ce00881728a97 0x1ef230bc74f1029)))))))) (q (q (q (q (q (q (q (w 0x21522a5c1530a96 0x152c45d474f85aa 0xe2c398454b82a6 0x20e655585ab09f6) (w 0x20e42ad855d0e61 0x152c0a988be8e63 0x2a8c0f681c682a7 0x2ef42c680d90b56)) (q (w 0x5040c0454b8a66 0x142c31085a9036a 0x172c55b41418b0a 0x187c2c48aa28b1b) (w 0x17dc2c648398c3a 0x26a43fe458d8bea 0x97c39387c690ab 0x90612087278506))) (q (q (w 0x335c3b189850f0d 0xb5416282c30482 0x17b4569424182a6 0x25443fc48b18482) (w 0x90445885ed15a2 0xb0c48d424182a6 0x7d43e348b1858a 0x26a44e2c785130b)) (q (w 0x275e0a982c3058a 0xb544eb89a90fc9 0x5dc11249d782a6 0x2e345c38968844b) (w 0x2746818152946b 0x16042c48225146a 0x275c5158b7d0c3a 0x325412085ed16da)))) (q (q (q (w 0x1a2120c5ed13ae 0x90446d42398472 0x1df44a887fe8483 0xdca2c0c1530482) (w 0x2a821b9c1bb059e 0x29c06f48db91fe 0x2f446d89d782da 0x2b44310827704de)) (q (w 0xdcc00284d50b0a 0x54c12088c50b02 0x29520a9c241117e 0x54c3ff437396aa) (w 0x2e3441c41538482 0xdca120c58d0c3e 0x147445e43738b96 0x20e665987fc8b03))) (q (q (w 0x294601c88db8ef6 0x1d8a355c49b0d55 0x32943f282d51966 0x14cc53b4a5385aa) (w 0x73629981cc94e3 0x4400a873f045a 0x1fb40c08a4a94ef 0x127c24d886c8303)) (q (w 0x2a861dc87f690db 0x16242278455163d 0x15d42d285ab070e 0x1d9c39d86130a9e) (w 0x4640b186ab0ed6 0x5c4160830d0ebe 0x1d720b1c005045a 0x58e0b186ab9362))))) (q (q (q (q (w 0xb0455accb30f8d 0xefc26084ee956f 0x153c2ba85ab15f6 0x126c03f4ac18c26) (w 0x27fc3f9842b1582 0xc34442811b0232 0x2adc4d28cb3191e 0x1c9a08cc153000a)) (q (w 0x294c0b181190582 0x14cc3ae411982a6 0x16043e0411b8ef6 0x32cc3d3416394e2) (w 0x46c41c85330e4f 0x221628c87f88237 0x46c4d888391966 0xb7208cc0390232))) (q (q (w 0x127c11686130a9e 0x46e002875b0eba 0xb763cf89b90ff9 0xee45b985890301) (w 0x1fa411385ff0e62 0x89c1868bad0fee 0x32cc3c2849f0f4e 0x28343c2418189aa)) (q (w 0x17fc0c08ab51966 0x1408d82dd14ee 0x4640a98a530072 0x1cc61d2833a8303) (w 0x25ea41cc57118e1 0x176c507497b84fe 0x283e00b8ace941b 0x2b9255ac5db1a1d)))) (q (q (q (w 0x17146904ab7874e 0x2b064918aec8b8b 0x56a026c1bb0099 0x175c552415b8846) (w 0x1ca61d78728954b 0x111a371c64b0dc5 0xcb400740118022 0x111e2f6858c801f)) (q (w 0x1a3a2c6cbad163d 0x2d64605468f8b8e 0x461d78010959f 0x1a3a007c0a5001d) (w 0x26c408d40a587c2 0x27842cd81530232 0x1d8a08dc0390ef6 0x32ba347c11b0572))) (q (q (w 0x1d744f0c055045a 0x1d6c24f85ff1362 0x54c1f6811b0d1e 0x46e002859b14a6) (w 0x464347ccb319ed 0x60208cc59b0236 0x58e2cd803902c6 0x46408d803905b9)) (q (w 0x323c4dc87808303 0x19a2569c59b045a 0x1ad43fb81ad1702 0x2dcc0b981cf177a) (w 0x2eb453b814116ba 0x2b4c0c084d514a6 0x1f942fc87e90236 0x14cc002811902c6)))))) (q (q (q (q (q (w 0x2b4c1868cb30f4e 0x60408c811b14a6 0x58e65989c48283 0x58c3fc85851541) (w 0x46c0a0811912a2 0x50416e8951110a 0x46601c811b0232 0x32cc3f285f91929)) (q (w 0x46408d859b14a6 0xcbc2ad84fa8233 0x11bc23f858c8237 0x58e62481188283) (w 0x185445e8ca311a9 0x58c08c85d10bae 0x175c56b88bc8233 0x1fe42cd81530ba2))) (q (q (w 0x58e2cd81530bae 0x29540b9c8e31781 0x16942d484bd071e 0x1426a858505ea) (w 0x46435182d705b2 0x1d1440a8533045a 0x60616a8ca51032 0x46417ac22d0d4d)) (q (w 0x246c0ae88b4897b 0x2b5c45e8181097a 0x12f45738818897b 0x1bb225ecad7117a) (w 0x1adc2a546ed8356 0x1624421861703b6 0x184c2a785a50b0a 0x13540b185ff053e)))) (q (q (q (w 0x5940b68533000a 0x29dc5d68aaf02ee 0xdc11681190376 0x58c2ff80d307da) (w 0x21b408c8aaf02be 0x2abc0b6800502c6 0x209425e81810232 0x171c578418195ae)) (q (w 0x26a43de44bd8232 0x152e0c080390bae 0x152e2a581810b41 0x2b443108b8d06e5) (w 0x161413982cf044a 0x29e40c087b10f7a 0x29c5af816d1742 0x26a408c89d7017a))) (q (q (w 0x153c113839c86e7 0x29c424f861306c2 0x26a42cd86150f02 0x1744002818106e6) (w 0x27fa1cec1630a96 0x168605380c30282 0x13540b185ff0481 0x17441128bad000a)) (q (w 0x4645858b5f0232 0x264a30bc8e30483 0xb5430b48258572 0xe742a581810f52) (w 0x1fe20c0c9a906e6 0xe7601c83738bae 0xe425e883f0fe9 0x58e0c081630ffa))))) (q (q (q (q (w 0x6041ce81810ff9 0x177414e8872897b 0x34c18282cf02c6 0x4640c080a702da) (w 0x58c55787a682c7 0x58e08c816d0302 0x2eb40a08abf13a5 0x5060538b5f0b42)) (q (w 0x19e40148a130fed 0x2d541fc86670012 0x172c2fa85f70b3e 0x5045c6861f0c42) (w 0x8941868bad110a 0x39406f8b5f194a 0x12f42e88a791742 0x5b405381630376))) (q (q (w 0xee20a0c1810232 0x5943fb85251692 0x1fa41128227061a 0x2a43c289850e86) (w 0x32941208bad0142 0x60408c8141097a 0x60416a87e48233 0x17e464941418232)) (q (w 0x50408c81810fca 0x5062b184fa8233 0x2c620b1c6bd0e65 0x23542188ae90a72) (w 0x46430a88bb1896 0x175c3fc8a510bae 0x29442eb88bd14a2 0x5c00a850c8303)))) (q (q (q (w 0xa7628f88e48483 0x1dea25eca450c25 0x152e12f827b04f2 0x6043f8459f8ec2) (w 0x191c47d41818a96 0xdcc028855f0ffe 0x167c0c08615060a 0x32a20c0c8db0a96)) (q (w 0xe8446143738ae2 0xcec1d181f28b43 0x26243f841f38e62 0xe761ce87f08c2f) (w 0x210e22883e70819 0x20641628ad70b05 0x34c38f486d8576 0x21b64368b3490e7))) (q (q (w 0x602439c8730301 0x101a46ac28518aa 0x22c446448db8e62 0xd7e436835f10da) (w 0x22c632384351585 0x23961578c2104e5 0x108c57986471585 0x46444b87fa930b)) (q (w 0x1aba44bc7f1050a 0xa140ad49c5850a 0x328401c87f082b7 0x2ae201cc61515ae) (w 0x1fcc3fa84b302f6 0x2b5c45887eb0ff6 0x123c57d48b18072 0x19146428a518c1e))))))) (q (q (q (w 0x60401c8ad71162 0x15140c1403986be 0x22220c1c03906be 0x1fec08c822d11c2) (w 0x60c30a8ad7130a 0x60401c834706be 0xe413d86ae8307 0x20fc1af434786be)) (q (w 0xb040624347868e 0x1e12062cac10fa6 0x1fd4357cab313fa 0x191462f860f018a) (w 0x60c1af81810fd6 0xd1c5798ad7068e 0x3165a180390c2a 0x3141af88971312))) (q (q (w 0xe44e2815a8307 0xd7c30a80c50306 0x230c57c88bc8073 0x22d442e889f0742) (w 0x1ff2062c35f0072 0x21743a8809d04ca 0x56e0c080390f82 0x22aa0c1c21f0e71)) (q (w 0x21cc01c80c502b6 0x184a062c0390ffa 0x125c1ff8c170746 0x46444880c5083e) (w 0xe41af83a11186 0x56e4278004818b 0xd1e01c80c51122 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19948899517284195091136516),(2,1008876143438897217),(3,5354813648654648176182131672875017),(7,3726571090403085459461),(8,237708971094752496350132379657),(14,85771906883609),(19,486445391383207977),(20,9740205152083120300036),(25,16980353181),(27,66498742336049359281422377),(28,1121506266901839937),(36,6899865997874002296976),(38,66498742336049359281397801),(39,55830111401494811508129553559924711440),(40,1144037463540572278),(42,66498742336053757865033852),(46,14942214005766452543494),(49,55615273706749051450089545),(51,3837206520499544596516),(52,11678236816),(55,136901614272536),(63,1139534415615590580),(64,127555698237585),(71,4353895523839958990921),(76,12953387048),(77,15033639008),(82,153824911901508053462682431756455202832388),(93,842272094753923116),(98,1013419875844948033),(99,1139541012483833900),(100,1252047977422446610),(106,18777536198221792675459945463086825478),(109,855701523064324104),(116,1116958685332824105),(117,900814489178906668),(118,6789194545579070529687),(119,828757450534666376),(120,1144017120226426924),(121,138546787115066),(122,779206306807947288),(124,436896998315237396),(126,7969822189595405746312),(130,409874299294556180),(131,104455752327176),(132,10404346509172259651611),(133,10404391531424638001170),(137,14631264412),(140,69826572361793),(141,508963939276202061),(142,53332622417941),(147,121506639339669),(157,53332488216599),(158,105785658223675876898922526),(160,563007134804582468),(161,499956736397221924),(162,563003286044188704),(167,12349350047),(169,9298239946887090839617),(172,1507487),(173,9150593936703510716481),(174,508963389520060457),(177,3006759),(181,184663529318678545),(184,292768063391244305),(185,815187269433630737),(191,1582186419313723367543556622385158),(192,69827041959960),(193,3837377666631099293704),(206,106114550341785),(212,1193490186344906756),(217,563007134804320297),(219,161631296618535),(220,161635054764071),(226,32040223973968166032490512),(227,3506505073125386270486995726999507024960335927639321301983198612165885958),(230,4464620998986635198472),(236,8892375579808234807432),(237,119686534126683053747281926),(238,4501501009324950380589),(239,9445818439364708245664),(240,572024230268117079),(249,109964384665773),(250,12550774941),(262,468429892288282629),(263,131403519107230),(266,1134975283939319849),(272,108311895253074),(274,508942496181723153),(281,1582186420220897410657437207363590),(282,2271823009066154195719340926566406),(284,797232253143072912),(286,132503030833310),(288,64878166204423),(289,132504104607902),(301,1085478023464296606),(305,4353854987594686259231),(312,104465953972377),(326,1148554808674230453),(332,1148554808472903833),(333,136901614182424),(334,109959283810407),(336,64876689481787),(338,468429892288323589),(339,9445818439365110898848),(340,12483756090),(346,1148535565274251415),(357,1008908579501768769),(358,386269332112014665571836854288),(366,136349710483484),(368,9777152703221035737092),(371,106115691405456),(377,32039744327098153717252100),(378,4169256928721749909529),(379,12550873239),(382,17114292399),(393,69827041959999),(405,53331616079897),(408,831929559901807477600748306448),(410,11953868503918762827780),(411,11953940561512800755716),(417,179226167279687),(418,179227241021511),(419,954873080689131585),(420,1638599),(421,1753287),(431,16912416833),(432,842265492248133660),(433,53332622581777),(434,14429888665),(438,8560262138234951237701),(439,38387748713329260801744918),(441,9445872508951267221661),(445,3726571101399275610120),(447,14942340130748496445506),(448,4612235519711112863829),(450,12953567401),(451,1786060),(452,4169450608248966471721),(459,102816417816641),(461,8560284664479895593158),(462,1121512867528433729),(464,1139547061341659256),(468,1085480221749354653),(469,138553096503420),(470,508960090381066257),(475,1139470635618664480),(476,4169459613798752591917),(477,117110941851801),(478,815248301188423835),(487,12396644407632368042000),(488,12396716465226405969936),(494,1080978823225868432),(495,1080987069898653840),(501,14757800630218742456338),(503,83571272851480),(504,3837377677628765667349),(510,14757773576730912636932),(525,572022030372397118),(535,680108420758151238),(547,314473947989597450677443067924),(550,481942341511651369),(554,46734680629268),(556,6788973838407111024727),(577,2150173130585465956269840052797468),(578,153825742628452979832655374342796475416580),(596,77380587516760441730064540),(606,139102986649773),(607,12913288357382577635358),(615,1144037465621479582),(616,1144037465621446814),(617,1144036915530088606),(641,382828510462550021),(642,3837377657284981891077),(666,4169419077551936348201),(677,12147687448),(681,563017030409297997),(687,12080619585),(692,184665178854596613),(693,9150400278070773162033),(697,106115020071065),(699,990910679573168328),(700,140754468864172),(704,1116958685869711401),(705,1135009922514690076),(710,172883050800909704340255580229150282219526),(712,102262634979373),(713,13503584177088541573166),(714,13503584176538450182190),(716,16108085422),(719,10201530392),(720,1139547060267057264),(729,1148550411768570033),(730,139103053717708),(731,25389877308237277976117252),(732,130299108040772),(738,4686026994657910317094),(740,1153054008711487648),(751,119308354265237),(757,9445854489603344892057),(769,160631556181250637770614892553757922557958),(779,136903426121812),(784,69826371108926),(785,468414498119122961),(808,140754468741300),(817,140754200232129),(818,25390246441303524050518020),(819,14352044320389790793794),(820,1769950938648330244),(821,1787965337157812228),(822,99507950002184),(823,1805979735667294212),(824,14794766178158820032578),(825,14610172612439680614406),(826,1842008532686258180),(827,15089787958356128956422),(829,65289926796041414078832660),(830,3252489),(831,2271870063785038429046003443376148),(833,3219725),(834,14351918195407746891782),(835,14462598659850004201478),(836,990910679572783257),(837,14794640053176776130566),(838,3187015),(839,102264849571869),(840,3219733),(843,3252503),(845,3350807),(846,3219739),(847,30830265051111516765470724),(848,257522661147534504764930834436),(849,62129386938416),(850,38387305919409498479984711),(851,292768063861006361),(852,166077403320514070565952274164960676855812),(853,10200875032),(854,3252517),(855,5132066196707858633179395552256025),(856,105565196886075),(857,3186983),(859,3252519),(860,132503030800542),(862,3350823),(863,215510050996295),(864,59380608049219),(865,136902084083837),(866,16912908353),(867,486445391383535689),(870,3187007),(871,3219773),(873,3219781),(876,4686022498755535527998),(877,3350845),(878,3219805),(880,193137991266184144307630505990),(881,16980517089),(882,14832853179),(884,9445872496856035664072),(885,3252549),(886,34155880975214673461059609),(887,1157565308946219104),(888,14499618272979467206722),(890,3252551),(891,1148557009912266936),(893,9335169526511678734456),(894,140754200232089),(895,14610298737421724516418),(896,11695713173775615361090),(897,3285357),(898,15053020595190753755202),(902,3318097),(904,130306423758996),(905,139104932864213),(906,72845197015620544632070284),(911,117659892261016),(914,869297544030847129),(915,11275542568),(916,307042983687591156904517713964),(919,97318390276254),(920,13423386765),(922,123157449801768),(923,88860401668729780323074088),(932,139103053717532),(935,72541932457462221989486655),(936,3578997148809330630676),(938,132503500562568),(950,121510330073116),(967,382851600072499204),(968,119860458913820),(985,1134990673343520792),(988,64684172749268478281424969),(1000,53332622811168),(1015,9150580424255361155100),(1029,46734747377693),(1036,12483231802),(1042,837769040855629853),(1052,1085497816955330684),(1056,549504031228354579),(1057,531475889428029510),(1065,1135008823070654504),(1066,16644382840),(1068,963840147165290563),(1074,1139547059999383672),(1076,9372085521659903320190),(1077,1153060607928934573),(1078,138555176190017),(1080,3763487097099068358672),(1082,9372085523860067811454),(1084,1144053408674324606),(1086,123706736386205),(1088,9445872500153764773916),(1090,98964167598185),(1101,77380587521249745423573020),(1106,9335119974268909715500),(1108,17114325136),(1127,16107118697),(1128,436899197472735261),(1129,508960089374457885),(1130,9187442411944870346817),(1131,17181941853),(1132,12819243169),(1133,990909029432852621),(1134,9445872508951267549357),(1135,262470492037476332790507159556),(1136,436884902143983641),(1137,1482773),(1138,117660496388248),(1139,1153058409979248809),(1140,12147957908),(1141,1153058409375244457),(1142,140754200363189),(1143,9445602264933125718185),(1144,828759099802067089),(1145,117110337872025),(1146,14295670937),(1147,572010485164728400),(1148,1139541012483276844),(1149,140754200207513),(1150,12953575568),(1151,12349513749),(1152,106114751766686),(1153,140754468692181),(1154,563003286043754525),(1155,4169459613798752452653),(1156,14295670941),(1157,1153027619828375712),(1158,193140408490553001469529890820),(1159,9445854468161727209629),(1160,1013431424675954716),(1161,17181941869),(1162,896286152419237989),(1163,572010485164728352),(1164,4169459609948582707241),(1165,1116995519978504220),(1166,1507351),(1167,436900846606229533),(1168,1121523864859771033),(1169,140754468642973),(1170,1013428677709832349),(1171,118761551200325),(1172,14362804376),(1173,138548666179608),(1174,9445602261634053841053),(1175,2150158270771006118235229424582662),(1176,9445881514492663824416),(1177,1153058408234655928),(1178,122610177507483),(1179,140754200232117),(1180,77380144857964063808299177),(1181,138550545227805),(1182,1157524068603199552),(1183,833265447134036008),(1184,1157564200911634496),(1185,101716168220736),(1186,869295894763479176),(1187,797230050293841964),(1188,436895897662758932),(1189,1139532216055365696),(1190,140754468872365),(1191,549504031429681171),(1192,12148088985),(1193,106114751733918),(1194,106114617516182),(1195,968380035106193552),(1196,136903493329049),(1197,837765198806908986),(1198,140204712665272),(1199,1139547609419489464),(1200,544992186539212836),(1201,11342651542),(1202,1121528812662235320),(1203,12953493673),(1204,17614096571487847502423012084151386128),(1205,127554691473544),(1206,117110136447129),(1207,1153060609002799277),(1208,136904768684201),(1209,1121515067961417897),(1210,140754468577477),(1211,140754468831325),(1212,139104395731117),(1213,118210453528729),(1214,1139547610493231288),(1215,1135001674566869020),(1216,77380587593328782958895257),(1217,1139529467276206237),(1219,860288695642955912),(1220,16711590057),(1221,140754468741277),(1222,1153058409979510985),(1223,102266125385793),(1224,572024229395619902),(1225,102266728562728),(1226,1153061707440644286),(1227,1148557008301646014),(1228,1085478023464296584),(1229,1135009369000779821),(1230,140204713124060),(1231,58337459990911849834709055),(1232,9445602264933326987421),(1233,77380587498686663619158089),(1234,1532079),(1235,1139540462392574016),(1236,1482921),(1237,4169450606598088564781),(1238,116560380526744),(1239,1080962875138777147),(1240,11342643224),(1241,4685981960860727042128),(1242,12550660253),(1243,139104395993261),(1244,12147990681),(1245,9482765981148183789652),(1246,140754468642989),(1247,2048751176628414411495002649853958),(1248,499958389490360388),(1249,1324083581831913481),(1251,4169450606599229276177),(1252,4169450606599229415441),(1253,25994340227052891329839108),(1254,4685981958111478079550),(1255,1153058409979502793),(1256,311984466277949301900057903110),(1257,25994783020972103023345680),(1258,1139531116543770772),(1259,382841704400756758),(1260,954831848063475796),(1261,328785314464317460),(1262,119859250946199),(1263,1139532214243139642),(1264,36558070215485635765938554551061168169),(1265,77380144848943669944123561),(1266,954868682508107835),(1267,328785314934104084),(1268,3578997135614385790996),(1269,1153058408234492057),(1270,454914145604149268),(1271,454911396825079828),(1272,4353940566984199299142),(1273,3726679198787327729689),(1274,436884899660742676),(1275,1049449226176897136),(1276,508960090381426720),(1277,1157562001888608352),(1278,3579051196402905620505),(1279,50583374045204),(1280,18777536198219676280431294076728623120),(1281,129756130812061),(1282,122610177753243),(1283,4353927054535982506057),(1284,9371905355680884703260),(1285,436899746758762521),(1286,463926292795432998),(1287,3763460089245669244944),(1288,21104030014093995831937954097104289798),(1289,486445941139349577),(1290,67626139820052),(1291,2292174757820739162940200003551238),(1292,572022031244836955),(1293,123616244075262640916799494),(1294,1139532766214004890),(1295,990910129817329812),(1296,1148550412170936464),(1297,16980344941),(1298,218256145448999),(1299,106115020169364),(1300,1153060609002799309),(1301,572025880072405054),(1302,531478088451285062),(1303,16980353237),(1304,1139531116745236628),(1305,864759855247261741),(1306,17614197983535865760860709009420877840),(1307,17114341560),(1308,4169450606599229481008),(1309,531472590490353686),(1310,67626139820100),(1311,77380144830936419401334960),(1312,4482927558662444386088048768786577),(1313,122060287959193),(1314,139104127500461),(1315,626461739809751452127413108777),(1316,866596112242180292797012377630),(1317,9335043355344441573424),(1318,50583374045252),(1319,55616822994537918652162068),(1320,1153060607123620020),(1322,2576170576490284032236265043787782),(1323,1076422440328495152),(1324,172882219830605574496700169146098136514566),(1325,563017030812082268),(1326,31435797966661147397750805),(1327,2576128491667288936085706539925510),(1328,118761551593565),(1329,2089147),(1330,15053110669932885622814),(1331,864759855516065856),(1332,1085478023464353961),(1333,106115624067225),(1334,69827377856604),(1335,65289410679062857581273236),(1336,92367097831529),(1337,119687825596956837415600194),(1338,12752068761),(1339,756671265435557895),(1340,572019279445483552),(1341,1153061707172241598),(1342,106115624018070),(1343,118210252177567),(1344,3837377682026946396181),(1345,65289926931165901010821221),(1346,12550865071),(1347,1153061707440677054),(1348,563017030879158357),(1349,140203706007647),(1350,1076425189107752998),(1351,1139532215451287709),(1352,131949516365865),(1353,17114292408),(1354,9482747966750614061140),(1355,1581243),(1356,792728652710289517),(1357,172883715516376600335676694132683459338246),(1358,140202632265839),(1359,77077212210547395515777072),(1361,20604981281222445425494349635869868038),(1362,572019282063188006),(1363,77682892871232035357130921),(1364,544994935452770340),(1365,486445941139021865),(1366,140754602672223),(1367,508942496181854240),(1368,66498963696978244198965388),(1370,463922444504834121),(1371,9335119975916029411356),(1372,508960090515644448),(1373,1153058408234557609),(1374,1157564209166270528),(1375,50583239335955),(1376,140754468184148),(1378,436871705521192977),(1379,2576128492272046993798200480104454),(1380,283744370790965256),(1381,468429892288585764),(1382,454910296507883556),(1383,1416249784221313715604778705854924835998793734),(1384,572024230469492798),(1386,2555846082063747991168796903096350),(1387,2039989),(1388,2576128492272047016320048250077190),(1389,9445746397716004733009),(1391,102262970974273),(1392,123314344747336099095494722),(1397,572019281995743291),(1400,436895898602283033),(1403,1008892082800304153),(1404,4685981958111746515017),(1405,14631403700),(1406,1067410293069815849),(1407,123158053781562),(1408,1517749359515582468),(1409,2271892346101135253292025345753104),(1410,119688341966159519812812806),(1411,62129655578703),(1412,549504029080870931),(1413,1677885447),(1414,215425143324316050159313223684),(1415,119860459208768),(1416,140754200363201),(1417,1556503),(1419,9445872493006939201620),(1421,4685981960860727042096),(1424,1581237),(1425,572022027821768727),(1426,4169459615448221655088),(1427,4685981960310971211824),(1428,140754468454587),(1429,53332421550100),(1430,508965588745101348),(1432,572024230469492830),(1435,831929559901816484800003047440),(1436,4169419070955336572998),(1437,3837386685926861209608),(1438,9372085521654668328988),(1439,572022030170857531),(1440,572019281996062790),(1441,16711483432),(1442,119860459012136),(1443,11275272232),(1445,105784551419031454325391380),(1447,7971266780119782930207345771823140),(1448,65289927030231347507757081),(1450,46734747738132),(1451,6174711875),(1452,6510313551),(1453,973051399391569989442667167750),(1454,572022031445876783),(1455,5704802324),(1456,14499523684189595672582),(1457,572022030372134943),(1458,136903627710633),(1459,9335047913369357680668),(1460,508960090515742797),(1461,16711589909),(1462,69827176611919),(1463,1157564200911765600),(1464,1947304459941199242945950717706246),(1465,572024230804463647),(1467,12953542825),(1468,572010485097603098),(1469,563017031214661709),(1471,80093770659312246372483076),(1472,549504031429976083),(1473,688331538433988636730353500183),(1474,563003286043729945),(1476,4685981960860659884105),(1477,4686004451915929427988),(1478,427877700808679444),(1479,292768063391211537),(1480,1135009372222005292),(1481,220690126978818056),(1482,1157564200911765568),(1483,2271830444867598520158666381901828),(1484,139104395952321),(1485,436899747496984607),(1486,1157564199972110415),(1487,12953493652),(1488,2147688455),(1490,2576145827663652890332513010057222),(1491,6510207008),(1492,50583642480708),(1493,84023517447329088113098760),(1496,9445881516151327760577),(1497,257511175503540295367609491477),(1498,21103644591356310488466182758950109190),(1499,262470492037476334439774601220),(1500,10201071640),(1501,83015275585544),(1502,88859885123836129285840904),(1503,283744370790965268),(1504,292756517445337105),(1506,122105640140007374858846224),(1507,1153058409979486409),(1510,544987237797502998),(1511,1139541005369638956),(1512,8121032745),(1514,1139541012483776624),(1515,9335119974268373172288),(1516,3837125451857222836232),(1517,2150175607069896720337866078683142),(1518,119860996178004),(1519,3837377677628564643910),(1520,36876332954686169194815514),(1521,477900472245684997228256264279),(1522,8892398116498941780026),(1523,17114341557),(1524,382823562593116179),(1525,119988322697587809748828164),(1526,12953493525),(1528,56219662807065922023931952),(1529,20771398466877200190820725608786477060),(1530,4612122919273994133529),(1531,436899745752399889),(1532,215507366379559),(1533,19948973304261589440970756),(1534,53332622319625),(1535,1148550412104376535),(1536,508966138500227081),(1537,12483108922),(1538,1085495066498605225),(1539,139104395829405),(1540,118211795796121),(1542,117111142907997),(1543,7969754636151153696904),(1544,572010485164548127),(1545,572010485097168925),(1546,563009333223923732),(1548,436900847075991615),(1549,562997787881611284),(1550,828732158612742247),(1551,98966516015163),(1552,117658147291287),(1553,70125667485965818562945222),(1554,9372085521660507684990),(1555,4353940568633399615526),(1556,1144053408405823614),(1557,572019281996062758),(1559,4686022498754461417503),(1560,572025879736934462),(1561,4686022498754864070703),(1562,572024229798092847),(1564,4686022496006085288023),(1565,828732158814068839),(1566,12953542840),(1567,864776898751234107),(1568,136905372475561),(1569,572010484829044798),(1570,262473817026211141840734928902),(1574,436899746289295377),(1575,4353895527687310065702),(1576,572019281995948105),(1577,140754468692125),(1579,16980475997),(1580,4464643551073793777734),(1581,139652608131198),(1582,9445854494552153850025),(1583,139104932995245),(1585,807172573095192673794887696456),(1586,136354073247864),(1587,119860459159610),(1588,119860459044908),(1589,1139543211641413805),(1590,1153060608667246805),(1591,999920078253678749),(1593,3726571092053426774024),(1595,1252047977422446613),(1596,13540261456164526620678),(1597,436871705521209361),(1598,572024230804963375),(1599,563003285440069652),(1600,544994935318421577),(1602,17181941965),(1603,140204713124045),(1604,136905372795073),(1605,17114292374),(1606,7969957324525483360392),(1607,1080962877890240561),(1610,1080962875139244094),(1611,3837341646082565283910),(1612,572025879736918108),(1613,16711688379),(1614,117110941851805),(1615,6641512467009475428400),(1616,139652339499127),(1618,1531967),(1619,4169419077551936512045),(1622,628950013665657792779688804396),(1623,88515048620080),(1624,842226460994699289),(1625,1482905),(1626,140204713058524),(1627,139102986543277),(1628,1148557009174143198),(1629,139101979648157),(1630,684579032150540312),(1631,1153061159563149340),(1632,12752158778),(1633,905319193217540233),(1634,140199075192976),(1635,139103053643933),(1636,1139528917520195737),(1637,1139547059998621724),(1638,1148548761561784510),(1639,17113595962),(1640,14429790361),(1641,1139543212782469300),(1643,138550948823105),(1645,508960089911697440),(1646,102266662387777),(1648,454914145604182036),(1649,76776124715046117282676909),(1652,1008892086827352129),(1653,138550545973313),(1654,117655663714311),(1656,3579091706258489786385),(1657,98967590502465),(1658,1139532214645792832),(1659,102266661511197),(1660,102266662256705),(1661,8892393620597372223599),(1662,102266661511213),(1663,9335119974268373672000),(1664,4353927054535982309423),(1665,12148088980),(1667,64877494984711),(1668,7379400247656378327068),(1672,524940983004888370979705380937),(1674,17181941917),(1676,828761843413196882),(1677,72543814128906443577171993),(1678,1144000075715813441),(1679,4169401045560502591513),(1685,1139530564573175965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2295837 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce63ef886519c5 0x2174012852f0306 0xe406283470f82 0xc1430a818106be) (w 0x3164d48039116a 0x1ff20c1c09301bd 0x2f1a01cc039018a 0x16141dc40c58c8a)) (q (w 0xce619c8386868f 0x24dc1ce435f87fe 0xe421f86470e26 0x19144e7471390da) (w 0xe7656b839c907f 0xb3c16a88e51031 0x602427c18101a6 0x1e9c3fa87fb1a3e))) (q (q (w 0xe740628ad7109e 0xe76389803910da 0x20fc1898ad71a35 0x1c4c01c886d073a) (w 0x23541cecb430302 0x213e517860e8e27 0xe41ce8b650e25 0xb0c48d8ade873b)) (q (w 0x23241ce8713858a 0x24943cf485d873a 0x230c1d0815a90cb 0x21741ce88910232) (w 0xc4c353818082b7 0xe743fe839d0ad6 0x6061ce885d0b42 0x185418282c10e71)))) (q (q (q (w 0xc4e1ce885d02b6 0xe8627287d107a1 0x21940c0c1810625 0xe41ce815b0866) (w 0x1342189c39d0ffa 0x1bec5188c6f0842 0x248c4da86130cc2 0x18541828591016e)) (q (w 0x56c1f687ef0072 0x1e7c189885d0bfe 0xe743fe839d0302 0x6043f78313195a) (w 0x17fc1ce8615060a 0xe642e815b07da 0x1ffa0adc511068d 0xc40ec40bb8176))) (q (q (w 0x144002876e8303 0xe42e88615060a 0x123424e838683b3 0xe762b783868627) (w 0x319a2b5c6e30ef1 0x25bc3e3456f8916 0x1644435807e8b23 0x260203fc64b0f8e)) (q (w 0xaec3b145918c96 0x1a9e15f87e48b43 0x1b163628cb31255 0x1b140ec81190ad5) (w 0x15ac65987fa8ad7 0x32cc03f46e38232 0x321444047398582 0x1fac29589a28fdf))))) (q (q (q (q (w 0x32cc3c2849f0b22 0x1b8c32580390e72 0x7662b586c503b2 0x15ac0ec8cb30fed) (w 0x15ae2368ba883b3 0x1646197856709f5 0xdcc3c046c594aa 0x1b8e3df864b0f4a)) (q (w 0x192c3c283730f8d 0x1ce665987f086e7 0x21b60ec88658ede 0x186a0c0c53d0301) (w 0xb0c4cd487399f6 0x27fc5a548979722 0x1a2c51a871d08fa 0x1426a8bc1171a))) (q (q (w 0xe42e885ed16da 0x18745158c350b16 0x227e01c85d10bda 0x1fea458c23d03dd) (w 0x192c328437386e6 0x174400281190ff6 0x25ba2c1c5830072 0x78c1b948b58c96)) (q (w 0x4642c18cd719ba 0x160e01c85d1000a 0xb0449d807f0ff5 0x174400281190b06) (w 0x2d7c586407f8072 0xc2406f89d30b07 0x14b415282d905ae 0x13ea46ac0391782)))) (q (q (q (w 0x26b2492c56b17e6 0x7d403f83ed01a6 0x17b442088d49257 0x1f6a420c0390ba2) (w 0x1814509489f913e 0x3ac3e783fb0a56 0x12341d540eb8fb2 0x26161618c689303)) (q (w 0x261402189a50091 0x21f2024c1110246 0xe42e88005134a 0x124634849d026e) (w 0xe42e88111000a 0xf9442040498586 0x2db418488d501be 0x227c01c85d10bda))) (q (q (w 0x1d0616187d90e82 0x1e943ecc27704b5 0x12404e80eb0e82 0x43403f80390586) (w 0x19ac4a780de8093 0x2c1401c85d116c2 0x1b1416c82d70d0e 0xa9416c82d70612)) (q (w 0x14b40d581cf003e 0x2a8a075c039043e 0x5940e3861d0286 0x3ac5d9830d088e) (w 0x87c0d581cf003e 0x174400284d50a5a 0x26a43e140eb8072 0x22dc3f080eb038f)))))) (q (q (q (q (q (w 0x12443f88490eae 0x17440a9807f0566 0x24ac4bf892b0072 0x1b164d487be8093) (w 0x1d4c0fa87dd01d6 0x192c5ce88b3108a 0x1426a81191316 0x1242ff80390ba2)) (q (w 0x192c3f740eb80fe 0x46402480eb0f3a 0x12601c85d1000a 0x1340c481291161) (w 0x34c3d482651222 0x14f401a40eb87da 0x10413b81d103a6 0x9240698035826a))) (q (q (w 0x174403f889702a6 0x4a40f747418072 0x92448882650e82 0x54c03f800501d6) (w 0x12415d85d1112e 0x244400240eb8072 0xe42e880490576 0x62409188b08e83)) (q (w 0x34c3d48741009a 0x17440a9800507da 0xaec02488970072 0x9241de412381d6) (w 0x54c03f80eb0246 0x12444b80390ba2 0x7bc094826481d7 0xc4c0268189047a)))) (q (q (q (w 0x141f680d30f86 0x3ac44b815300fe 0x48e01c85d10092 0x34c1d5848d0069) (w 0xea412480eb000a 0x17440a9807f0246 0xd602488970072 0x293a189c1bb10a5)) (q (w 0xc4c1d4c25d013a 0x1fc091803502be 0x124075881b05aa 0x123424e83aa806b) (w 0x9241de807e81d7 0xe42e881530246 0xd601a8049112e 0x2a8a091c49f1169))) (q (q (w 0x2c8c30f830d0432 0x21dc40b874f088e 0x78c3718bc10246 0x2d7c5d084d50232) (w 0x34c02a815f01be 0x127c2ff804907da 0xe42e88005006a 0x127c325860e8247)) (q (w 0x1f744d4812282a7 0xd40a98817056e 0x1744002807f0092 0x1fc47181190072) (w 0x1e84325889a806b 0xd43ce87870576 0x174400281190092 0x45c00e40358072))))) (q (q (q (q (w 0x7603f8265006a 0xd641e874d125d 0x2ac2024c4611269 0x2b7a021c49d0086) (w 0x1324510407f994a 0x48e31f862b0c52 0x18140718abf0191 0x15f42d485a500e2)) (q (w 0x54e20484c50c5e 0xc4e2558b131799 0x39452680a9066d 0x1c41e586050ab2) (w 0x15f42d485a5078a 0x54c40783130c5e 0x48c40b82311806 0x5dc36f86eb0d2e))) (q (q (w 0x1fc4e882e300d6 0x20243a282cf003a 0x300c5f84153994a 0x18bc40b857d060e) (w 0x203c4ca84c50c7e 0xb3c0a3814b179a 0x7e2118c07f194a 0x2a1c020824f17ca)) (q (w 0x205a171c63f0246 0x225c3c382e317e2 0x82c0ff82c51806 0x32942ff823102a6) (w 0x1c40714153859e 0x81c13989d1017a 0x15f440a85d30a16 0x2fd4255814b0c5e)))) (q (q (q (w 0x5ec2398c0309ce 0x1d1440481531022 0x1fc65282cf003a 0xaec40e40718576) (w 0x1c66528071003a 0x2f3201ac8670069 0x2efa03fc1470296 0x30846454147827e)) (q (w 0x321c57d4153855e 0xb8e05e80de8463 0x99404e833784e6 0x1e8424e88ac877b) (w 0x14a40d581c8878b 0x32d453d83868797 0xfda223c633180e 0x18d44c546df87c6))) (q (q (w 0x34606882728dc7 0x1d0630782ad13bd 0x183c53d8c85070d 0x1bdc29f84488e9b) (w 0xc2416783bc8893 0x1d3e03887ff077b 0xede1e683b71391 0x2cda3eec0330c25)) (q (w 0x1d323f0c4bf16aa 0xb3c66047ef8c62 0x2c943fb483d877a 0x113c666892f0afa) (w 0x336c44283b71a56 0x1d0c3f684470ff6 0x1fcc4cb87f50fd2 0x2a2a223c29f19ba))))))) (q (q (q (q (q (q (w 0xb4c22348418afa 0xc24183883d05a2 0xb3c3a787ef0ffa 0x307c6604447877a) (w 0xef61de82cf088e 0x8c63188c530461 0x183c30684930df5 0xf3427344478c66)) (q (w 0x140c58689f4907b 0x21ec132809d076e 0x16044d487c1108e 0x206416889a90f82) (w 0x22ac22388c3194a 0xb3c3f783bd0612 0x20422c0c74f0dc6 0xf8416782ad0542))) (q (q (w 0x205a423c5d50dc6 0xb3c3a08633055a 0x1d062ea83e10542 0x16942a789df0c25) (w 0x300c1db89d10416 0x2e9c676807f060e 0x102415685d50612 0x17541f082a1059e)) (q (w 0x742c08741108e 0x1e4203fc74f077a 0x119424589ff014e 0x2bfc31a860f190a) (w 0x1e5c31a889a860f 0xc1e183829f0572 0x1e7c15c81531031 0x1e1a0a9c40901a6)))) (q (q (q (w 0xc1c1f08af1055a 0x54c2ea82a1059e 0xf8416787ef00fe 0x3e203fc74f077a) (w 0xa843f240f9814e 0x1fbc3fe85d5194a 0xef41f0874f059e 0x17ec2e7407f80fe)) (q (w 0xa86319896e82a7 0x322a183c5190a15 0x321443a42b5856a 0x321462d43b78c1e) (w 0xef615784a90222 0x7403883b71199 0xae465f43b780fe 0xedc1de881d0953))) (q (q (w 0x1c446683ed059e 0x20721dbc01d00fe 0x2cf430943bd855a 0x184c43c88ae8b03) (w 0x37c56289d28e83 0x1e8c60388688e9f 0xedc26a83050cc2 0x7403f8071119a)) (q (w 0x1fbc05383368fdf 0x23343a086130612 0x74167807f00e2 0x1fc00e880115ae) (w 0x118c0908264866f 0x338c2ba84eb18b6 0x207402a82b70fc6 0xc1406989a9194a))))) (q (q (q (q (w 0xedc19b860907da 0x74038807f119a 0x1e8c15c83bc80e3 0x7403f82cf00e2) (w 0x1fc00e880115ae 0x1fe253886880e3 0xcde309846513fd 0x2d6a021c3830085)) (q (w 0xbc1b543b796c2 0x18d4643888086d7 0x11945118a12877b 0x18260bd89f90a4e) (w 0x169a3a0c9a90f75 0xc042be887d15b6 0x127c2618a871972 0x1fbe2538a8e8b4f))) (q (q (w 0x1d32423c47119c1 0x22a4091474d85f6 0x21d60538c1a8247 0x1c4a43cc4651829) (w 0x2b5c464471395ae 0x298c66b47138e26 0x18cc4a647138e26 0x21544c4823090fb)) (q (w 0x27cc3fb42318e26 0x1fd43f587851103 0x18c455d89890ca2 0xad606982b48ca3) (w 0xa44475889b0891 0xad440c8c1f0572 0xfb406982310ca2 0x8c638988550c62)))) (q (q (q (w 0x230a148c6310e99 0x1b8c22388ab1a3e 0x8c43e0871300e2 0x21f417a88c2856b) (w 0xad43cf82c10fbe 0x8c438980710f82 0xad43188d14856b 0xa4415a42f58e26)) (q (w 0x2bdc55742918e26 0x317c1de87810f3a 0x1c440c898f0572 0xbd438982b50462) (w 0xca402742318522 0x1c413b83a88523 0x256c0cc804c856b 0x26542cb83031222))) (q (q (w 0xbd631f811717fe 0x2e3c404858301bd 0x1c418682190a06 0x2a3431343a98576) (w 0x70401284ab068a 0x1bcc0718bcd1476 0x17542818669161a 0xbd440783a90142)) (q (w 0x2e3c10c88170c7e 0xc3415a87a9155e 0x335c03883ed01a6 0x300c40488050e8a) (w 0xad61188a630576 0x2f4077801901c1 0x97404e826f02b2 0x244402642f584ee)))))) (q (q (q (q (q (w 0xfb406982b502be 0x225c17a87a9022e 0xaec531823119ae 0xea45c689d2856b) (w 0x5ec5c7880913ea 0x8642398abf17ea 0xd1615d807111c2 0x13a1d4c13b13a5)) (q (w 0x70c01283f11602 0x2afc038817b155e 0x1c1c148404f88e6 0xea434283e1149a) (w 0x204c02780e30276 0x140c55f8219068a 0x5ec23988e1155e 0x1ea415a8b8f1022))) (q (q (w 0x20144048c0305ea 0x225c03882bb0e8a 0x335a027ca6319ae 0x2602148ca631352) (w 0x17c0cc80370086 0xda021c8c50246 0x10c557815f01d6 0xfb406982910f86)) (q (w 0x10e531804f00e2 0x97404e82e304dd 0x1c1c3f040eb84ee 0x1a2c34283e50e3a) (w 0x48e59589e70e9e 0x2e342388b9709c9 0x740918be90276 0x8642818b8f155e)))) (q (q (q (w 0x37c4f38071061a 0x2e3c06f8b0d02f6 0x1c418682190a06 0x2a640d3412382f6) (w 0xfcc09c805509f6 0xfb41d489d308ca 0xfd41c58b968273 0x941f88a8109ce)) (q (w 0x4e2137c0a10386 0x22dc13780e3161a 0x84c10c81230142 0x8541868b8f0a06) (w 0x5ec07587c3155e 0xc140698043115a 0x335c44b823100e2 0x13c3ab884910fe))) (q (q (w 0xaec3c3404394c6 0xae43d0404f858a 0x10c531804f1036 0x3ae3778d148087) (w 0x277a09cc9a90f01 0x183424988f9056e 0xc3210ac633196a 0x45c1b9426f844e)) (q (w 0x48a148ccdd03c6 0x21dc3a986c511c6 0x298c0758215108a 0x26a43d240eb8086) (w 0xa45bf890c8247 0x153c10ac4fb0012 0x124c3dd86130c12 0x32ec06f80e5070e))))) (q (q (q (q (w 0x238c39f87ad0f62 0x29c41868225043a 0x9bc39a81231352 0x8c403880eb155e) (w 0x1cd2075c0430dc6 0x3ac0af817b148e 0x17fc1f680d30dc6 0x25ba075ca630086)) (q (w 0x33743fd86330fde 0x9be0218a6301d6 0x85606f821501c9 0x284054800309f9) (w 0x1d0c0f1854f042a 0x184a10ac7e90fda 0x32ec3048215151e 0xc3410e8225155e))) (q (q (w 0x1fd43fb8071110a 0x10c118826f0dc6 0x85653180eb19ba 0x153c44285a715f5) (w 0x127c43582910c22 0x1fd41858cdd0c6a 0x8c4075821502f6 0x15ba075ca630086)) (q (w 0x21ac44d860f0572 0x264a10ac98f0c6a 0x8760388817155e 0xae43ce8aaf0271) (w 0x85457b8071043a 0x3ac4c7804310fa 0x298c0758cf914c6 0x3ae16180f08087)))) (q (q (q (w 0x10c10acad71195 0x10c075421d803a 0x28041e540eb803a 0x115445c821f0dda) (w 0x2abc0bb8165013a 0x16042a785ab00e2 0x2dbc299821f022e 0x26a43e2821d09aa)) (q (w 0x10c07588cd1316 0x22ba075c265003a 0x1c410f80eb11c2 0x7402189a90f8a) (w 0x3ae021801d01e2 0x231c55789a90f89 0x1f8c0b68071136e 0x1e8c16288cd0582))) (q (q (w 0x3c600e804301d6 0x220c55f83a913ad 0xcdc23a801d0086 0x5c410c88c70ae2) (w 0xc344d487c5155e 0x23343f180f1115e 0x5b416280a70582 0x1c400e80eb0f46)) (q (w 0x27843e240eb8086 0x135424f8b6f1352 0x1e8c03883ed01a6 0xaec46684a90572) (w 0x7402180eb103a 0x1e8c65d886880e3 0x1f8c2ee8ce30572 0xaec4668305056e)))))))) (q (q (q (q (q (q (q (w 0x10c03880eb103a 0x10c400821d003a 0x21543e0401d803a 0xf1c52b89308087) (w 0x3ae2478b4480e3 0x3c6040823903a5 0x1ed4021801d0c2d 0x2a9c4994165803a)) (q (w 0x34c1428929050a 0x5965a3804302ca 0x20620b8ccbb162d 0x123c5ea41778572) (w 0x2d120e9c60d0c1e 0xc8c208421d8942 0x31e42c942258642 0xe4c27d4231876a))) (q (q (w 0x4fe09f8ac88473 0x200a137c27504d5 0x225c41a87cb057a 0x1f2c0d587aa8523) (w 0xb3c15742b5905a 0xbd611183ca85c7 0x1dfa185c43d0ded 0xc8601c8895003a)) (q (w 0x104a19bc9090eb5 0x5ec03843458966 0xa4e149825e80e3 0x296a1b9c6eb0e15) (w 0x86c49743a98bde 0x2b5c3f343bd845e 0xfc629d89708797 0x38a1f9ccf50f11)))) (q (q (q (w 0x2082223c02102f2 0x17641b744498652 0x115667f87ca86df 0x29f2254c5d50fe5) (w 0x17aa2b7c0cb05de 0xe9419e45818a72 0xe962308a04867b 0x1f9a2c1c3cb1065)) (q (w 0xca449245a79212 0x1dc0e745eb8aa6 0x18260bc801f09ce 0x2b3c56381670289) (w 0x7fc033414588e6 0x18240a281430c3a 0x15642f5892509f2 0x14b415285530752))) (q (q (w 0x1443b28abf105a 0x207c41b85d10bda 0x11cc26a87471046 0x14641a85a7104e) (w 0x2cac38580d90661 0x2afc0e788df0cd6 0x27fc56a40678c12 0x137c27380d91656)) (q (w 0x7f40e58b97028b 0x182455f805700ce 0x59c198405788e6 0x1b2436586850e1a) (w 0x139c0b3814480cf 0x1a1406c8b9a828b 0xf4458187071656 0x19c11b81cf028a))))) (q (q (q (q (w 0x249427c860900ae 0x20b4239852d157e 0x1d1c411881f0eca 0x78c2d38827106a) (w 0x1f9c4dc80510c2a 0x169c152882680a3 0x158c02840578a5a 0x20d4416855500ae)) (q (w 0x26fa028c83514ce 0x15e239811701a6 0xa943008abf0bd5 0x14dc41680570eca) (w 0x1d1c411881f00a2 0x20d42d3882708e6 0x14451987ca80a3 0x1c041644051906a))) (q (q (w 0x17c41fa81b3065e 0x2a2429685cb0bde 0x45c411881f053e 0x169c413847300a2) (w 0x17cc5444057906a 0x169c41380571006 0x1464168051106a 0x103c20680c10d3d)) (q (w 0x19e32588dc80af 0x51629c86390bc1 0x2c4446801d0eed 0x23c46624237816e) (w 0x9aa206c2830663 0x103412385379152 0x32cc3bb42478506 0x169e417840d803a)))) (q (q (q (w 0x333a0d9c52d0365 0x2234484879b0572 0x1e6a2d3c82f0b4e 0x180616285eb9212) (w 0x44a2d3c5a71181 0x1f6c40a8ce3091e 0x223408b82c10572 0x20bc26a8615000a)) (q (w 0x2b5c45e85a70ba2 0x1744002888d0bd6 0x169c26a8ad7117a 0x180445f45eb905e) (w 0x1744002888d0bd6 0x2b5c45e84d50b4e 0xc9427f4005905e 0x2abc45d45a78a9e))) (q (q (w 0x1f6c1568067059e 0x22fc15c82c1102a 0x229c3de816d058a 0x1ddc11b879b000a) (w 0x26a44178265016a 0x19e00e81d8800b 0x3ba0ecc7110675 0x103444642378056)) (q (w 0x16590882f000a 0xc7418c82ef12a5 0x17ae2408c98881b 0x181a300c42d0bc9) (w 0x182a304c5f108d2 0x109420146178c66 0x194629c8c88884b 0xb9a34fc281121d)))))) (q (q (q (q (q (w 0x92e18e83190496 0x14de141802b0a6d 0xab2362c8fd04d5 0x8bc2d546c985ce) (w 0x26940ce46cb879a 0x58c2ca46e38e4a 0x1600287f882c7 0x1bb6554800d09f5)) (q (w 0x16a2377c17919e1 0xe7c1ee47018a4a 0xf7623686de873f 0x284a385c5d10071) (w 0xdaa386c5270ab2 0xb8a1b5c53d07b2 0x2dcc27041038206 0x4c4e542e3896e))) (q (q (w 0xf664ec888e8027 0xa941ee8abf11bd 0xe8c1d383fe8e23 0x44e0fa81128747) (w 0x12389c0c101c1 0x32c03447359506 0xc3c13889528e8b 0x24b44854271852a)) (q (w 0xc7412b88fc861f 0x67212bc27f0632 0x1d3612b831705da 0xa540ce80ed12a9) (w 0xa56289800481db 0x123a7c2e7055d 0x193451447539552 0xd7e517835e8eef)))) (q (q (q (w 0x123cdc42107fd 0xb043cb47bd8ba6 0x1dcc00e88888fb7 0x1f6c3fa89b91212) (w 0x1f86405830c8fb7 0x222400e809b0ee5 0xbec2478ce28137 0xc142ee82ad0226)) (q (w 0x26c45687db0fae 0x2dc15c87968ee7 0x26c3fa82650fea 0x1fd23b9c7731022) (w 0x1f6e41587979642 0x62c12147738ee6 0x123c04d418b8e9a 0x22bc4ce8c87070e))) (q (q (w 0x1e5c4158039115a 0x59204dc7731156 0x2c84415474d8376 0x1fd404d87d70586) (w 0xcd41b983ce8ee7 0x9c00243738716 0x1f5e29e8c048f2f 0xc523b9c1f50ee5)) (q (w 0x30ac00247ef84fa 0x91447747f5836e 0x1bfc1048a24900b 0x146c4f88c4f0a12) (w 0x1c461d487108a37 0x33a2404c28b04bd 0x26c165809b0ee6 0x1864270409b8fb6))))) (q (q (q (q (w 0x1dce0a38c2e8597 0x183a3edcc510009 0x139a405cc85184a 0x1422408c3c108ee) (w 0x144c40ac3b1076a 0x20be00e88629057 0xec41d7851517bd 0x220c01c882290ab)) (q (w 0x21a643d863b0caa 0x21bc435c5590b45 0xebc287853b10ee 0x11cc5ac4885876a) (w 0x1774434c8690136 0x10fe21f809a9113 0x218a417c82f0ed5 0x10cc04d488d80ce))) (q (q (w 0x193e327809a8867 0x26a31dc63b0135 0x66c04d46478c8e 0x10d621a809a8337) (w 0x26a214c4290135 0x195404d46438c86 0x18d631a809a8cab 0x26a325c64b0135)) (q (w 0x125c04d44438886 0x10de21b809a892f 0x26a32bc6570135 0x127c04d44e989d2) (w 0x6660cc809a893f 0x26a0cac1950135 0x18fc04d44998932 0x126e24d809a8c7f)))) (q (q (q (w 0x26a24ec49d0135 0xf4c04d4495892a 0x1316262809a87a7 0x26a261c4c30135) (w 0x13ac04d44c98992 0x131e263809a89d7 0x26a1eac3d50135 0xf6c04d43d787ae)) (q (w 0x1106220809a87b7 0x26a213c4270135 0x107c04d442b8856 0x6860d0809a883f) (w 0x26a244c4890135 0x123404d448b8916 0x1306260809a891b 0x26a0c7c18f0135))) (q (q (w 0x62404d418d831a 0x68e0d1809a8313 0x26a0cfc19f0135 0x13b404d44f789ee) (w 0x13c6278809a89db 0x26a279c4f30135 0x13d404d44ef89de 0x134626a84d08137)) (q (w 0xf7a267c4d5099d 0x135433043df89aa 0x69e26a81a689eb 0x1972225c4d50895) (w 0x135432c465d89aa 0x135626a865e8cb3 0x103232fc49716cd 0x17641a2440d84fa))))))) (q (q (q (q (q (q (w 0x17662ed808e868b 0x62a1afc43306bd 0x545fd418b84fe 0x18e2eb8062802b) (w 0x198624d848b070d 0x183a44bc4970c1d 0x23f418b489b8cc2 0x63c0d18243113f)) (q (w 0xebc5ef48a78b92 0x131401a48ab8762 0x22be2ed8814915b 0x205400248b190ce) (w 0x22ee1ea85c2916b 0x215643188550389 0x71245ec64f112d 0x16c02c80530a26))) (q (q (w 0x141bc837706e2 0x22fe4338005115e 0x16402985110389 0xde41bb837100b6) (w 0x19144764511800a 0x1fb4287851110ee 0x1fb245fc8bf10f6 0x22fc45848c191da)) (q (w 0x20fc43b48b1800a 0x148c28e887b109a 0x20fe45880050a42 0x218c194891309f5) (w 0x273c426893310de 0x1fb413d88b10c8a 0x9ec3f6464590f6 0xebc11685a8917f)))) (q (q (q (w 0x20fc3228877076a 0x25f4300854491ab 0x22fc46a88230c92 0x20fc458887b0c8a) (w 0x20fc40a46018f62 0x1ec430080050ba6 0xcac4a8876a8c03 0x208a195c6010fda)) (q (w 0x1fb4300832b12ce 0xcac327889a8657 0x8b44d487b08c03 0x180441187ed0d46) (w 0x1982322c0050a32 0x107c41746498656 0x208c19588b10856 0x14c42a46a38c02))) (q (q (w 0xddc1b8805b00b2 0xf54426800506f2 0x21dc5ce86a309da 0x69240ac32b0c8a) (w 0x20544c18403016a 0xf541a48417029a 0x1fb427884ed010e 0x21dc35186011162)) (q (w 0x5361958645173a 0x147c1d883af06a9 0xffc192835f109a 0x53426086a3000a) (w 0x220c446832b1162 0x208c458814d098a 0x536324832b0c02 0x53443d8647126d))))) (q (q (q (q (w 0x5363f6832b0d46 0x21aa0d2c489070d 0x53443f83b5075e 0x15642888b068657) (w 0x21bc0a6887f10ee 0x1429588ae86bf 0x21ec433884d10de 0x105e21a841f0866)) (q (w 0xf4e1e9849509d9 0x15dc1af8417034a 0x13c620b835f07a6 0x13c41ea81a509d9) (w 0x6961af841707a6 0x220a1afc9370fd9 0x14c2e885d5115a 0xddc1b8805b00b2))) (q (q (w 0x217444143d386f2 0xf4c45a44179046 0x6964378295034a 0x69443d843506bd) (w 0x195431d8416834b 0xb321afc14d10f6 0x208c3f68909058a 0xdc402d805900a6)) (q (w 0x53443f837906ee 0x105e2e8861a87a7 0xf4c32188830bda 0xecc1da81a506be) (w 0x101a0d2c14d10fe 0x20ac002435f816e 0x21da1dac7bd10de 0x145c195827b12ca)))) (q (q (q (w 0x25cc3d8800510de 0xed443d84390fda 0xb34162882287a7 0x220c2118909051a) (w 0x14c2ed85d7006a 0xddc1b8805b00b2 0x1fb40a6887f06f2 0xd600283b510f6)) (q (w 0x21341d883af06b1 0x14bc0e2428d87a6 0x14c012828d059b 0xddc1b8805b00b2) (w 0xa361e9884d06f2 0xa343d8888512e1 0x108c0a6887f0ed6 0x2d62146c3b510f6))) (q (q (w 0xa3405a842508ca 0x1fb2146c7ed034a 0xed61da887b12b2 0xebc1ac80d7174d) (w 0x219c1da876b0826 0x6941e9884d051a 0xd61d983b1006a 0x1ec206bc71f0fd9)) (q (w 0xed401a80d7059a 0x16c02c8053051a 0x21341bc837706e2 0x22ac431403587a6) (w 0xcac43740d7806a 0x2304287853910ee 0x218c0a6887f1112 0x21a446041a5806a)))))) (q (q (q (q (q (w 0x53443f803510c6 0x35c0e240358bba 0xdc402d805900a6 0x694426837906ee) (w 0x20aa01ac0350a1e 0x1401a887b0ba6 0x16c02c8053038a 0xd61bc837706e2)) (q (w 0x1c6437a8c630de1 0x14e25f80350e36 0x1f2a02cc8ff1829 0x7da02dc75f003a) (w 0x7d42d040d7825a 0x1df40a6c01d0162 0x69600e80b10fba 0xc3416980d50009))) (q (q (w 0x1d7402a822d02be 0x113c3b1873b0ece 0x1de43bd85251362 0x29144ce86350eea) (w 0x1df4019860f0542 0x7d40d2854f029a 0xfb400e886d0efe 0x20d20a6c0b100b6)) (q (w 0x6962a787dd14ce 0x49409684cd08c5 0x7160f881f7047a 0x714146ca03070d) (w 0x6962a781a51062 0x1aa20e2c54f0519 0x20cc2ea83f90666 0x17cc2aa85630796)))) (q (q (q (w 0xd41f0881f0e8e 0xa343098834851b 0x71422780d7105a 0x2742a781a51052) (w 0x1a1a06bc1f51006 0x237c0728389003e 0x3040618333076e 0x27fc06f83f90726)) (q (w 0x69601a852907c2 0x20c20e2cad71065 0x1542b8815f034a 0xfb42ff80330c26) (w 0x2c43b28747013a 0x35c3d581f5103e 0x7ec58641a5889e 0x37c0728069003e))) (q (q (w 0x1340af81890332 0x1441fc848d0666 0x20b40d28ad71066 0x7d440f809d07da) (w 0x2c43b283e10f56 0x17fc02a41a5806a 0xf2c0268832851b 0x1eac0fa80b1091a)) (q (w 0x7d4019828c8543 0xcc02881c48067 0x1eac05883ed0542 0x69c04281ee851b) (w 0x4a4095846302a2 0x130423140858242 0xa340958121010a 0x21605881a51052))))) (q (q (q (q (w 0x5464188b1b106d 0x54431784eb0c51 0x83c4188529000a 0x20b4109823d11b2) (w 0x35c3d5818903de 0x12f402841298252 0x4ac09483cb1066 0x132042c0850f56)) (q (w 0x20d40e283ed10f2 0xfb406b80850066 0x1eac0fa80b1013a 0x2c402d814d1352) (w 0x2161f087e08067 0x95a06bc3d706d1 0x68c47e41298316 0x54601a89d08257))) (q (q (w 0x1bfa0c5c0350ce5 0xd434241a5806a 0x17601a805c834f 0x1a2a0e2c0350d0d) (w 0xd433b420f806a 0xa3601a870484af 0x19c2150c0350de1 0xd433342cd806a)) (q (w 0xdc601a837e8657 0x2d3a1bbc03512d1 0xd42414379806a 0xebe01a8bb686ff) (w 0x2c121d8c035125d 0xd45b843b3806a 0xede01a8484876b 0x2c321e9c0350c05)))) (q (q (q (w 0xd41794425806a 0x120e01a8a5885e7 0x3112242c03515c1 0xd411944cd806a) (w 0x29601a80a48467 0x1b820bfc03502fd 0xd450d44eb806a 0x144601a8a5489e3)) (q (w 0x8d2300c03513a5 0xd40ed4235806a 0x180e01a8bb483b7 0x2492322c03511bd) (w 0xd45814647806a 0xef601a83bc8c93 0x21c2333c03514e5 0xd428d4671806a))) (q (q (w 0xd601a87108a37 0x62a036c06d0769 0x1b4c19a43b58cd6 0xa617080288ce7) (w 0xb8619a86eb0349 0x22e233bc4350cc5 0x1a16306854f0f2e 0x2e54342894d0fc5)) (q (w 0x2252342c8c7003a 0x1a1e40086851212 0x1f8c2b88c290c25 0x1a8e59088368d17) (w 0x2f722e4c19b0b91 0x7d43c946a98916 0x1b8632f860e8da7 0x22ea369c2c50da5))))))))) (q (q (q (q (q (q (q (q (w 0x2b043c946f18a7a 0x1c162b28aa88dff 0x1aa63078c850d51 0x18d437047118c6a) (w 0x1aa64dd86a88dc3 0x1c6e4498c8517b9 0x1d9e0c781a300d1 0x28aa3b5c23d0b7d)) (q (w 0x1b94307470b8e16 0x1b4e36988930e36 0x92c18b814f1201 0x1b4c41382e504ea) (w 0x279413a830e829f 0xafc0a7880d0f26 0x2032125c14f101a 0x3074002430f8576))) (q (q (w 0x2c8415c88268da7 0x92c44981710f26 0x7c20a7c14f101a 0x131420a4171849a) (w 0x1b9612489e28497 0xdca38dc9a90f69 0x16ac600800906a6 0x6ac11181cf09fe)) (q (w 0x22523d8c5250aba 0x68c20647118e22 0x2bac00241a391fa 0xd342a080808f7b) (w 0x13ec2d581af06e6 0x14942ee855d1552 0x82c0a8408180d6 0x57400243738b4a)))) (q (q (q (w 0x14fc21f85e88fbb 0x6bc19685008bd3 0x1fb625980628fc3 0x159444982c10dfd) (w 0x1c6c5908827004e 0x14445814f0fa6 0x205632484e6829f 0x208e25583bf09d9)) (q (w 0x281a415c14f0fe1 0x125c305451f8a3e 0xf940558644905f 0x2ae1fa83fb07c6) (w 0x8c241fc0a50009 0x52410489c10b3a 0x1424363862306aa 0xca455a8a3b141a))) (q (q (w 0x195c0ef43558682 0x1a1c4dc877e83bf 0x166c40089a90f8a 0x1a1e5b587508b3b) (w 0x1912426c9090f45 0xea427d82a5065e 0x1a5434880ae90ab 0x1dfa057c08b0192)) (q (w 0x32640089590d0e 0x200406482930641 0x2ce2064cabd0bba 0x26a440042938682) (w 0x324343c7c50643 0x382064c8cd13f6 0x68a036c0df00da 0x195c18b40e18cae))))) (q (q (q (q (w 0x38613e825301c2 0x68c0c78953062d 0x68e13e864f081a 0x1a56270807509bd) (w 0x24fc3b282890eb9 0x8fe11f819c90bb 0x1dba431c2530629 0x1443c44867866e)) (q (w 0x21a6479886c80a3 0x1104537486b81a6 0x169e2d3860a90df 0x21c60cf818d00d1) (w 0x184a125c41f0495 0x23f453a4877892e 0xa0c13881d10056 0x103411f80ec84e3))) (q (q (w 0x145456540ed84e2 0x9c652084f6847f 0x218243cc3db0a81 0x34c0158cc510d2) (w 0x21a607688210506 0x1fac43482830ea9 0xa0c47987ea8eab 0x3b4410811910a2)) (q (w 0x752434c75510b6 0x1d542ee82830a82 0x75643488610a6e 0x21b229bc2831509) (w 0x20a445180d312da 0x1bf23aac7f301da 0x3ba434c4430c76 0x21ee015805f0506)))) (q (q (q (w 0x1f52123c2470ea9 0x2a4c123880f056e 0x1d5407688290506 0x3314400424799a2) (w 0x33723aac0d310da 0xa0c43fc0ef1526 0x258c43688010196 0x1d563aa802b01a6)) (q (w 0xc943c280b30809 0x1ffc2ac84fb058a 0x143c40087fb0616 0x248401c83f10fee) (w 0x1d5414185dd087a 0x32c14182368617 0x258c65387c7198a 0xcc211bc7eb0fee))) (q (q (w 0xa0c11b87fb0d72 0x21fa11bc9630196 0x32c14182370062 0x1fb4002423792c6) (w 0xa0c4b580310fd6 0x27dc3f54331848e 0x78400287ed0b0a 0xa0c198840f0b96)) (q (w 0x1ff42ea8963017a 0x8dc40084b30616 0x3bc6794237848e 0xa0c07e8101032a) (w 0x277207ec237086e 0xcec09885370706 0x126407d84010e62 0xc421b8283032a)))))) (q (q (q (q (q (w 0x1cbc0f984048263 0x10dc0988cf300ca 0x4c607e8031046e 0x1a4065818d01f5) (w 0xa0c07e802b0262 0xa3207ec237086e 0x162c19381b70d7a 0x313c28483570b1e)) (q (w 0x14541a080630972 0x33140028ca11002 0x64018802b0fd6 0x91c20482830376) (w 0x29d200cc7f70fd2 0x258c0658069130e 0x1fea098c0190506 0x75c10982550102))) (q (q (w 0x1f1c1f687f7046e 0xa0c4b180cb01de 0x20600281310032 0x1ff4400863b11f5) (w 0xf5c43c418d8072 0xe0c31284d283af 0x2904138804b09de 0xc9427d404b8112)) (q (w 0x1fec2a0855d06d2 0x1f1c21b804b04aa 0x75c3fb85130696 0x634040826b0bba) (w 0x39c0778131000a 0x2cc00c89630196 0x91c204828301fa 0xf5c6464019846e)))) (q (q (q (w 0xc9419487eb0882 0x102427d804b8056 0x14946628559048e 0x18d43fe87fb0ffe) (w 0x1fdc11b863b0c7e 0x6443688010fe2 0x157427d408181a6 0x1fac04e89ee81cf)) (q (w 0x3f622185e90202 0x3f43fe852501cd 0x67c01580810506 0x643f881310096) (w 0x91c20482370fee 0x4b427b404b8f8e 0xac044810104e2 0x2f420840e7833e))) (q (q (w 0xd0407385df01ee 0x22419e836b0fd6 0x1ae41ed834b0bb6 0xa0c02587fb000a) (w 0x91c3f883e10812 0xac02f80810032 0x21ec11b8131033e 0xcfc21740198262)) (q (w 0x330c0cf80d701fe 0x9f4494404b80d2 0x20624783fe80bf 0x12ac313857d0a11) (w 0x5d44fc40d7956a 0x246442084de81cf 0x6f42d240f7878e 0x3fe14b8c5c81fb))))) (q (q (q (q (w 0x23f2096c5ed1871 0x1614002413180d6 0x1f7c56b87c6831b 0x1f1c659805a833f) (w 0x75e47a87c680b7 0xb5c61a85c50c41 0x15a20f9c58f036a 0x24243c1423782da)) (q (w 0x109447180de84ab 0x1f340b981f3046e 0x1d7c3e5816d0f8e 0x5ce3d2819f0a42) (w 0x37c05e8c8b131d 0x5b408b8265013a 0x8de2198402833f 0x5cc3f1819f0ebd))) (q (q (w 0x1f2c0eb89a904aa 0x143e3805b0fa6 0x99c20c41738faa 0x1f2415982ad0092) (w 0x5cc21081170572 0x1f4c3e3825504be 0x1d7a024c7cb00b6 0x9943e3417391ea)) (q (w 0x5b44f38122833f 0x67c04e80b70f06 0x1f4c3e580490f9e 0x1f4c0b987c700b6) (w 0x6da024c7c700b6 0x16e284850d0412 0x8ca091c41f07fd 0x195c378407780ee)))) (q (q (q (w 0x1f1c590804882e7 0x63e0c782428093 0xb402582210201 0xb61f0844100c2) (w 0x195c18c818f062d 0xf54220809a8097 0x169403b85a280c3 0xf940a0864680ef)) (q (w 0x181c2b1828c8283 0x193c308418f8752 0x75e045866a833f 0xcd4005800901c9) (w 0x1e00381cc8443 0x3520e6c17d1079 0x11ec50540d58a32 0x95659586448487))) (q (q (w 0x1e9a133c9670fe1 0xc2e3fb8271804e 0xcc62c285f903c1 0x271a19ec4a506bd) (w 0x2d5c05542298452 0x2ae2b385570652 0x8c439584b10541 0x14241048ac70b26)) (q (w 0x6da19fc241189e 0x82c68041b7840e 0xf941f1864486bf 0x18cc491436987ea) (w 0x1df43b7877f0eb6 0x33243da436b8ef2 0x1f0c3db875d0f02 0xfc623383f487c3))))))) (q (q (q (q (q (q (w 0x14040f6c1ed09f5 0x3134301440f8a56 0x10440a4808e885f 0x5435d83e900ba) (w 0x1424104824100b6 0x2aa200ac5d30682 0x310a0f3c1e903ce 0x13c42c984870596)) (q (w 0xb34146872b0e2e 0x8245fc41e98542 0x121c62680148597 0x283419682cb0dba) (w 0xc9c1a08509145a 0x14ac207831f0652 0x329c0f4844d0ba6 0xc9c194831f0482))) (q (q (w 0x14241048a2d081e 0x174c2958a0d0682 0x2ff403c41e98586 0xd3c02d42cb8792) (w 0x1adc25f84df0823 0x2992252c18b0e42 0x1384186814b04ae 0x5a427884a48963)) (q (w 0x1b742438c4d0962 0x712252c58b0482 0x1392258c16902fa 0x13de0a584118822) (w 0x13dc0e284bf0595 0x1ad438c84b1061a 0x162c55481eb094a 0xb0c0f382410aae)))) (q (q (q (w 0x7a42e9852b064e 0x10ba0f5c40f0652 0x1c5c2c9830d090e 0xa84166872b0962) (w 0xca412081e703d6 0x103c18f83270586 0x7ae65385d30a56 0xf24165c45109c9)) (q (w 0xecc2c9442f989a 0x14ac27b44518e5a 0x186420844a58ba6 0x114435b84a50462) (w 0x14ac217837d0482 0x79c18644118ba6 0x10462078ca70822 0x10be2fb83090c3d))) (q (q (w 0x5a40be8231095e 0x9040f5837d0822 0x7ae65385d30a56 0x5a4118842f0761) (w 0x8c1a9833f09ca 0x87c0e48c730a0e 0x329c0f581ab089a 0xc7c29585d30482)) (q (w 0x2862011c40f064e 0x114c26f41eb895e 0x13c4532423188ae 0x121c27384df02d2) (w 0x8c415085ef0bea 0xdec39b42318dba 0x103c011850906a2 0x2aa219fc5d30a56))))) (q (q (q (q (w 0x7962ab854d03ca 0x62a165c2cb09cd 0xa34165816902fa 0xcfc35b86bd03ca) (w 0xca418f82410462 0x14241a781e9064e 0x174c295840f0046 0x142c1a8837b17f2)) (q (w 0x14ac2e980230a12 0xcf43ad4023881e 0x91c3be876f0ec2 0xc340bd82c307c2) (w 0x7a4011821706be 0x14ac20783250652 0x6d40e4417d8ba6 0x8c10b817d0356))) (q (q (w 0x1ad40db40238a56 0xb04011417d8542 0x6de29587e08047 0x7263b7841f0ee1) (w 0x9041f6806706a9 0xf9c06183b083cb 0x30e1a085d90826 0x89402e81490bb1)) (q (w 0x16c00a86bb0646 0x174c28482090482 0x283429581ab0682 0x25841a0852b0c46) (w 0x1d40714015836e 0xc8203ac02106b2 0x183a0a4c27d12ba 0x10d42f241b78e92)))) (q (q (q (w 0xca419780a483d3 0x8260db8792814b 0x1ffc31e8c3b1001 0x1fe4331828112be) (w 0x182442a42178ff6 0x2b3a112c473157e 0x2632118c69518fa 0x85e3f582170ca6)) (q (w 0x14fc3a6829b0bcd 0x12841ff429b8bba 0x2672190c9750597 0x189c1908afb08ba) (w 0x1d8400e87f11002 0x85c3f380390dfa 0x132c06843218bba 0xce41658afa81a3))) (q (q (w 0x194108862b01a2 0x20040a283210b32 0x1d8400e87f10fd6 0x85c3f380390dfa) (w 0xbec36140658bba 0x1f9c2ee80391002 0x18a42be85a481a3 0x3442ac87a70a3a)) (q (w 0x323c3fb80650ffe 0x20040a287fb0536 0x1fac2ee87e70072 0x1b0c3ff4065842e) (w 0xe440080650c62 0xe5c2ee82170fce 0x200403286310ffe 0x177410b87e70072)))))) (q (q (q (q (q (w 0x1fec5c48065800a 0x24f401c80c881a3 0x3263ff85dd0c62 0x5163f380391001) (w 0x85e2ee86530c72 0xa6e32a863b0289 0x177432a88690289 0x3460688004828b)) (q (w 0x1fec0a285591002 0x19437e80c9042e 0x1f9c00c8544828b 0x179c10b81450c7a) (w 0x1941a682870dfa 0x323c51c41458fee 0x177418284d50e9a 0x1fec2ac85270bfe))) (q (q (w 0x342143c0c9042e 0x200410b87fb0ab2 0x1d8414387e70c7a 0x1943fb80c9028a) (w 0x1f9a068c5dd0536 0xa6e2ee80390cc6 0x119441142cb81a2 0x17b430385a30c36)) (q (w 0xc8e24d8afa8643 0x200219cc4430289 0xcfe2ee8039190e 0x14bc3fd8c8f00e1) (w 0xcfc52840718f4e 0x2c4219fc0c90ffe 0x1dda1a7cc6d1762 0xd3c57d83538942)))) (q (q (q (w 0x1ffc064833f0fce 0xcfe3a687e68193 0x1fc21a7c5dd1882 0xd3c3d380c90d5e) (w 0x176c06b40c98ffe 0x1fcc002852f0682 0x10f421887eb0fe2 0x35e3fb8145088a)) (q (w 0xd3e00e82810fcd 0x1fac03284390fe2 0x1ba466940c98192 0x1fc421a80c5105e) (w 0x3163ff80c9069e 0x1d82064c24d0091 0xd3e3f8824d803a 0x13921acc4230862))) (q (q (w 0x1ac1e488a9155a 0x6d4196842486fb 0xe5e0718a0d06ae 0x148c0bd87f706fa) (w 0x143f480250682 0x18e43f385dd02ca 0xdf60bd837c82cb 0x10d421c81650fd5)) (q (w 0xd643f9801d0fe2 0x1be03782810fce 0xe5a06bc63901ad 0x941a085170fd2) (w 0x1fc421a837d02f6 0x1fcc06b8761003a 0x35e31c87f706b2 0x59621c8581069d))))) (q (q (q (q (w 0x1fac06b88e70f4d 0x1431c806f02ca 0x35c17887e681af 0x178c2d9831682cb) (w 0x35c3f3863902ca 0x31437b406f80de 0x5143b086390ffe 0x7d467540c580de)) (q (w 0x1f9c2ff86b11032 0xa043f3837b0092 0x1d843d380250bba 0x51406287f700ca) (w 0x1bc31c85e500de 0x31407f833e818b 0x18e403781450ec2 0x15142f0406f8bba))) (q (q (w 0xd342ee87e70e9a 0x316068806f00ca 0x1fac21a82870fed 0x743f880c50872) (w 0x1c43fb40d78fce 0x10d421c87eb01ae 0x743a687f1018a 0x1c603785dd0fce)) (q (w 0x28da062c5591471 0x12038c0710502 0x1fac3f983c70526 0x51419c84450862) (w 0x1fc403787fb0fee 0x35e03887610532 0x19207fc70d0fed 0x1fda0b2c7eb088a)))) (q (q (q (w 0x1fcc1e387f10526 0x1f9c1ac843d0886 0x1c43b0816501ae 0x1d840a2806f0ff6) (w 0x502037c00500e2 0x19443fd4071854a 0x1f9c2f68a890ab2 0x177403788010072)) (q (w 0x1fac21c87f1087e 0x11643fd40d780ca 0xa0458887f90a72 0x10b43f9843f0fce) (w 0x35c49e80650fd6 0x177403788010072 0xa6c40040658fee 0x108c068842300de))) (q (q (w 0x1fcc3ed806481a3 0x346037880101a2 0x200401c8c9b0fcd 0x19206bc5dd00de) (w 0x59606887f11102 0x35e2ee80d71031 0x14d4143c69f0091 0x1e142ee80390fce)) (q (w 0x194037880102ca 0x200401c893d0fee 0x19407f85dd00de 0x192149c0d10fe2) (w 0x34606887f101fe 0x144d082cf15d5 0x1e9c14b80d1127a 0x5943c280d70526)))))))) (q (q (q (q (q (q (q (w 0x20042ee80390fce 0x235c26f40d780de 0x24f44f587f30966 0x1d8403283c70ffe) (w 0x200401c87e701ae 0x34606885dd00de 0x1ee206bc90b0091 0x20043fb82cb0852)) (q (w 0x14068806500de 0xe458887e681a3 0x85c2ee806f1002 0x1fca07fc0d10ff6) (w 0x27ac0a2843d1a22 0x177401c87e70672 0x20042eb821700ca 0x51606887fb00de))) (q (q (w 0xd04140891d0689 0x20042ee80390fce 0x1220b2c06500de 0x6ac2a7817182e2) (w 0x24cc3f88acd0d8e 0x85c2ee80390fce 0x1fdc032806f1002 0x1fec07f853b0f4e)) (q (w 0xa040b287f301a2 0x20042ee80390fce 0x10a4331416580de 0x1f9c1ab83410fe6) (w 0x177403788010072 0x1e9c0128515042e 0x3443fd80ff0a76 0xca40a2876102ca)))) (q (q (q (w 0x1fc2032c0650fee 0x1f9c0b280650cee 0x177403788010072 0x1406887fb042e) (w 0x31f434a81c480cb 0xc6c4d2876680df 0x10541ae84ec81a3 0x125c1ff84c50c6a)) (q (w 0x51620f8a8281ff 0x26a0b2c47716f5 0x12d4131421790e2 0xa062b085a484c7) (w 0xa4e1d5849f0f21 0xa4e149849b0789 0xa5e3b8801d110d 0xa4a14cc01d0ee9))) (q (q (w 0x12dc1e9429b891a 0x16141e383cd0966 0x98c35f42cb8a3a 0x17d428885090542) (w 0x188430d81b50b96 0xf0c0f582cb154a 0x14742c283c7079a 0x85e1ea82168597)) (q (w 0x168a19cc5d318b1 0x32f2100c5ab0402 0xc94040433f858a 0x153c1c3834589f6) (w 0x125c43b8cb7069f 0xd66089804886af 0x125c325896f0091 0xdf60d5896086bb))))) (q (q (q (q (w 0x21b41cbc64b112d 0x72457c87688757 0xee402483570866 0x144c1d587790b0a) (w 0x1401c886d07da 0xeae3d981c98eea 0x1240e480f50ef9 0x15c427a40f58756)) (q (w 0x44c247860f0c26 0x17744368615060a 0xfbc3be80f50072 0xcdc3b041138092) (w 0x21b408987630572 0xb0443387608227 0x44e43683ed0226 0x7261978a3d0aa5))) (q (q (w 0x226a0fac1f50091 0x3d43b243378c96 0x226c31a864f0efe 0xeae4a6804881eb) (w 0xc1415b814d04c9 0x5363ad89090ede 0x5341e2ca630ec5 0x5420a6c1130efe)) (q (w 0xf143bf4151840e 0x1d840a682b90226 0x81e03586c4829b 0x1d82077c0ef0091) (w 0x5345dc43c59642 0x88e1118906829b 0x1d921f0c3790389 0x2ac27d43ef8226)))) (q (q (q (w 0x1c3a055c52b0652 0x11bc1bb440f84ae 0x29c0b583f716aa 0x17602e8bc48823) (w 0x1e52209c17f19b5 0x292427244239a12 0x77e0ef80488853 0x1834307848b19fd)) (q (w 0x10be2fa86d8885b 0x62c005808d0cd5 0xb8c59583f10d2a 0x174430d858916f2) (w 0xfc61f184af0bee 0xf342d4807309c5 0x7be0f7804880e7 0x10c6024894703e1))) (q (q (w 0x1fec12f82770ff5 0x7c60f88048886b 0x10e600e8b211061 0x223a21ec01f17b1) (w 0x1a3c3ce44398872 0x19c46389b914c6 0x1de44478b211062 0x297463f44398872)) (q (w 0x924024443f88e6 0x110e2b880488493 0x1220fcc1f90091 0x11402444458aea) (w 0x7de0fb8048808b 0x15ea122c2450091 0x8ec024445183c6 0x93e12780488477)))))) (q (q (q (q (q (w 0x122020c0410091 0x8f40244453928a 0x115e3928048847b 0x12222ccc6b0091) (w 0x20e402444879202 0x12d665d8048894b 0x122078c0f10091 0x21f402441d383a6)) (q (w 0xad60f182b489ab 0x122148c1e30521 0x1b8c02444bd897a 0x13c6402804889c7) (w 0x12227bc9790091 0x26f402445078e5e 0x145e37280488a2b 0x12228eccb70091))) (q (q (w 0x60402445238ed6 0x78e0f185788303 0x122153c2a70091 0x10b4024435786ae) (w 0x10b61f684388093 0x1e22297c2bb187d 0x20b2019c2bf0066 0xccc05242998532)) (q (w 0xa6614c888a814b 0x28e1f280a307ed 0xfaa29ac4350f7d 0x59c0c545378122) (w 0x7442845398cd6 0x74449453b8ed2 0x2b5c032453f8efa 0x15162a781f08a83)))) (q (q (q (w 0x148445c832f0069 0x29c24083fb000a 0x1a14466884b0eb2 0x1f142a088cb0b36) (w 0x1e8a01ac8011352 0x20dc32b80350b92 0xd64008895003a 0x20dc68e88011212)) (q (w 0x23322a9c8011642 0xd7601a855306ba 0x22e201ac3970069 0xd4466835d0366) (w 0x26a43e285411196 0x2e7c41b40359002 0x279c1bd835d813a 0xdee4d487c5004a))) (q (q (w 0x20044d487970f89 0x30404f80de872f 0x258425680568aa7 0x154c17986650c8a) (w 0x30a41ff40578baa 0x10840028961064a 0x1d6443080571146 0x155c2b381ab1096)) (q (w 0x15a42cd8685112a 0x23342ce87a3006a 0x26a43e283970aca 0xdec2a088cb1002) (w 0x218202bc8b91002 0x238c4f3867b0842 0x11ac46888a306f7 0x167434287a3112a))))) (q (q (q (q (w 0x20044d487c50b36 0xdec3e24397806a 0xd741ee437b9352 0x228c1bd8895003a) (w 0x233423484e1095a 0xd7601a8801072e 0x37c32480bf0851 0x27c2a98ac513ce)) (q (w 0x16743d185690c8a 0x26a43e28759119a 0xd41ae82cd0e3a 0xdee425859b1002) (w 0xdec35182c51099 0x19121bdc801112a 0x140c4668473157e 0x1d641ae837b0d0a))) (q (q (w 0xd44d487c51096 0x22e21aec59b1002 0x1a1446684730752 0x200401a89a90f8a) (w 0x2824203437b8b36 0xea4192846508f6 0x22e4296855509f6 0x232c01a89a90f8a)) (q (w 0x20041bd88950a82 0xdec44a868b119a 0x14b427d437b80ae 0x139c1c7838b1172) (w 0xd44d487c508ee 0xd742a088cb1002 0xe2c27d439786f6 0x22e429684e70e52)))) (q (q (q (w 0x23342ce87a308f2 0xdec1ae8375072e 0x26a43e2803500ae 0x1504465859b1002) (w 0x250444b40579096 0x16743d1816f02da 0x5bc070435d80ae 0x16743d1816d106e)) (q (w 0x225434287c500ae 0x1c4a1aec59b06ba 0xb94153437b813e 0x10a664e8894872f) (w 0x63a235cc9d106d 0x11cc1528abf0cea 0x20742f9846b112a 0x11ae425875903ea))) (q (q (w 0x11ac2b282250851 0x2004296884b0eb2 0x32743d14429906e 0x11ae0bd883702de) (w 0x2d840e781fd0389 0x15ac06c84f90396 0x1824235889507ba 0x14b442587590852)) (q (w 0x5ec0b787a31002 0xd402b816702f2 0x1504465835d119a 0x17201ac8b90d0e) (w 0x4fc1d8405786c6 0x7042a8855b0906 0x6d438089b3045e 0x161461582cb03d6))))))) (q (q (q (q (w 0xc5a02ec5130ba6 0x35c0ce82ed0476 0x2c843c240d984fe 0xb2436d828c833b) (w 0x72e53187a28383 0x1e12016c02d00d1 0xb2e3ad81cf9966 0x6760ce8789003a)) (q (w 0xa4e2ff848b0525 0x16fc176c3db11f9 0x17445ae435d8afa 0x8260ce82088853) (w 0x210c1bf838d192d 0xd6e1e3835a86ff 0x2d0420f84330845 0x144c3d184f506ae))) (q (q (w 0x15043cf8799000a 0x1b843ce819d0f26 0x2c22104c19d0412 0x30d42128013012a) (w 0x6c0e585ed0ee6 0x3944d487811782 0x174c3c5809d01be 0x1e7c0278785000a)) (q (w 0x9943c4817b0a82 0x2b1a04ac2cb0f0a 0x9943c242cb83e6 0x2abc0a380d486af) (w 0x110c554879d0386 0x12f4309844f0a9e 0x1e64002878b0e7a 0x5ec07280950f42)))) (q (w 0xd5c05a875b013a 0x15043cf819d0f26 0x4e43b687890f0a 0x6743c98785012a) (w 0x67432f8612812b 0x139812a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,19948899517284195091136516),(2,102),(3,43866978312270149264300195031229333520),(7,3726571090403085459461),(8,237708971094752496350132379657),(9,3173137234747667398660),(10,36573806527533112722227245),(12,98967389151297),(14,5704785945),(17,36573806527538610280341549),(19,486445391383207977),(20,207996898847158481117142654980),(22,33400585788314579748023322428498960469),(25,475423684476616318183826481196),(26,139654150995993),(27,66498742336049359281422377),(28,8523808833),(32,86321394720812),(33,16643981352),(34,112710479093804),(36,9445872482004574404652),(37,1085473625820561504),(38,66498742336049359281397801),(39,102265051390017),(40,76169410730434827995389980),(41,1405107579562071006976584844287388504132435998),(42,66498742336053757865033852),(43,2271870064388726616142316463964166),(44,6789217039384394301525),(45,10847216997278763499560),(46,21103948884453163779499441867626586118),(47,117660697567384),(48,77380144785889424118587488),(49,6788973832908948824137),(50,2039988),(51,116556756066369),(52,11678236816),(54,1947269792179342745701316231856134),(55,7951019038278024659525579240095750),(56,2535558722513143427688659610312710),(57,34156213156237184156270609),(58,3837251568588969656337),(59,18777576772944821306855459870476582918),(63,1144053408405364862),(64,1139531116745236676),(66,3210116310532077518877),(71,4353895523839958990921),(74,864776896872022044),(76,12953387048),(77,9445732883617782431840),(81,50583239368723),(82,2292169807874376597234411681366022),(85,299612018278591051578327932934),(87,25995004309842293988433924),(93,1135009922514690092),(97,1315888263552598450917190089326914755518136326),(98,37783101295547713162125360),(99,1139541012483833900),(100,132504104607788),(104,9445602264933528371296),(106,20106865615958247120998914458816593926),(107,1153027619828269100),(108,140750441619500),(109,855701523064324104),(112,132504104542304),(115,4169401060404647960605),(116,1116958685332824105),(117,9335047913926361940008),(118,12953395353),(119,828755250773033004),(120,1044936279962402860),(121,138546787115066),(122,139098422247448),(123,631406848181376695488999718953),(124,436896998315237401),(126,34156213174255427399245861),(127,77078356025829638228484192),(129,12549873691),(130,409874299294556180),(131,104455752327176),(132,10404346509172259651611),(133,10404391531424638001170),(137,83571407069208),(140,69826572361793),(141,508963939276202061),(142,53332622417941),(145,990910129817288800),(147,121506639339669),(148,140753663172761),(149,106115691192416),(150,4686036006804967399511),(152,12953575441),(156,9335115456372678164508),(157,53332488216599),(158,105785658223675876898922526),(159,34636696854536),(160,2535558722513143427688659610025988),(161,499956736397221924),(162,532378596878630493216261840992),(163,34636696854548),(164,139101174308990),(166,1245208),(167,140751716917332),(168,38083487868844327284375558),(169,531483585405214770),(172,1507487),(173,4685981958111746334765),(174,508963389520060457),(177,10884146518071693852718),(178,563017031214702669),(181,184663529318678545),(184,132506990420012),(185,72846488400313838470504544),(187,102262634979357),(190,32039854976030800641064999),(191,158470228893074475671022075910),(192,8892235968219517755436),(193,144130033160716307),(196,88521357631584),(197,1783450743219552262),(198,8523751535),(199,123315045836205289259089986),(202,88521223381088),(204,88521223315552),(205,106113677893728),(206,10469679132),(207,1139540462862344288),(208,106113677860960),(209,139101174308960),(210,1783483732595408962),(211,1751925545827958790),(212,1193490186344906756),(217,563016480653156393),(219,140754468642844),(220,161635054764071),(224,262470491963644319402568286236),(226,1765436344710070278),(227,138550612820008),(228,563005484933226573),(229,102814807212060),(230,508960090381361169),(231,10470236188),(233,1153060607122866220),(234,900812844475293768),(235,14647012044746583490564),(236,1067470223098552468),(237,14610114065644726198278),(238,4501501009324950380589),(239,8892199939421894344748),(240,572024230268117079),(241,140754468864045),(242,292185285143143915815728390209),(243,544992186539057197),(244,1153058408100200544),(245,572022031244861531),(246,468429891147505701),(247,11812306988),(248,15839133740),(249,4685941425712683933737),(250,12550643756),(251,15838838828),(252,129754184384556),(256,508966138500743215),(259,12953518097),(260,76473413392557572689854492),(262,468429892288282629),(263,1805968741356404742),(266,139650124464248),(267,633898146086073738915277381728),(270,9335047916675744989224),(272,97926090784102505085403161),(273,4169459613798752428073),(274,20771378191898562021883330740313333766),(276,4169450606599229251601),(280,11602029752403040810052932383283328903455107694598),(281,158471136067117589551607054342),(282,277313379838514095941922979846),(283,990909029499961440),(284,486445941139415117),(285,106114751782956),(286,132503030710316),(287,463926292661215268),(288,64878166204423),(289,563003285104205849),(290,106114751733804),(291,11342651478),(292,132503030800428),(293,1148536116775272544),(294,98966247743553),(295,132503030603820),(298,2150175604047176297870384611508228),(299,1841997538375368710),(301,1085478023464296606),(305,4353868498393568370719),(307,116561185939540),(311,12953567413),(312,6641584530653377765421),(320,4612194985665400012845),(323,1153058406757802028),(326,1837526928123854914),(328,138551351525421),(329,139103052759068),(330,8121032805),(331,963886878691082305),(332,116561118691428),(333,995381837633945628),(334,109959283810407),(336,1769972933713297474),(338,468429892288323589),(339,9445818439365110792236),(340,12483756090),(346,864783491727204389),(357,1416241617112322320978191464731873665345519622),(358,1806001730732261442),(366,136349710483484),(368,262470492258837264976979705860),(369,4686022498754461663263),(371,106115691405456),(374,1085482422114967648),(377,3911101602428839051268),(378,508962286250303526),(379,12550873239),(382,17114292399),(387,4464643552723530997798),(389,810740299152023597),(391,954865383973224513),(393,1004407178629144661),(400,42539677180066249958023514155071111264),(401,1139532216390811744),(405,1751958535203815490),(408,4685981958111478079547),(410,11953868503918762827780),(411,16980516960),(412,544996034964398150),(414,1139527816867913885),(415,5608373184099145580568),(417,179226167279687),(418,76472638737424204832768101),(419,38387564205356127529476141),(420,1638599),(421,1753287),(423,76473302820210864819077221),(425,1139543211171750081),(426,2555875795345253617333169390428166),(428,14631264300),(429,4169432588350818648072),(430,633898146602478984690291040352),(431,531481937547092015),(432,842265492248133660),(433,53332622581777),(434,14429888665),(436,262471096758640558239761088516),(437,45943830283370415528312856),(438,8560262138234951237701),(439,4685981958111276752918),(440,1824016129241743426),(441,20937633113324120518495975431647395846),(443,2150158272886626212480041504374800),(444,973055026870090689722576289828),(445,391829112177713160),(446,4464575992129231626281),(447,160630891567235416268080725106097421565980),(448,4612235519711112863829),(450,12953567401),(451,1786060),(452,4169450608248966471721),(459,9445818439364909465644),(461,8560284664479895593158),(462,139104396091610),(463,1080978822956974221),(464,101553901355202207348424720),(465,130306625151181),(466,14966800539),(468,68726658211932),(469,140754468872236),(470,508960090381066257),(471,32039854976032446888329220),(472,262470491963644309505084358662),(473,14610393299268996825094),(474,19948973259214048160956420),(475,18777556473199826639674380111577137156),(476,4169459613798752591917),(477,117110941851801),(478,2292174755704602402217194485432326),(482,12953255960),(485,16711680064),(487,12396644407632368042000),(488,12396716465226405969936),(489,19608344260406571993456224610258386950),(490,132505178546272),(491,114912455172192),(492,1080980467190964308),(493,132505178087520),(494,68725584338964),(495,1080978823225409633),(496,153824911860955614259791997533072803364870),(501,14757800630218742456338),(503,105563317854232),(504,2576165635309002692712599541792774),(505,1139532214645030940),(510,14757773576730912636932),(518,140750441750688),(519,1517738365204692998),(520,262468981027640645361804222489),(521,153823748461908556011356565229847623892998),(523,572024231006421086),(525,572022030372397118),(527,119311441764448),(530,26296571754015242508697604),(531,119311441666144),(532,572023680713318447),(533,119311441272928),(534,131953542955093),(535,572022031446270014),(536,1062942428308701228),(537,119311307448416),(538,16107511920),(539,119311307055200),(540,131955623895152),(542,3837125451857222901777),(543,37782769240641387679481892),(544,119310501748832),(545,139104396091436),(546,139104127393836),(547,436889297707253777),(548,7379562376143317803072),(549,9150562459341049495649),(550,481942341511651369),(552,138554371571757),(553,869295894494773292),(554,9335119974268372779052),(555,869297543158374444),(556,1139543211641413676),(578,15053020599040051159106),(579,106114751643692),(580,121510733455456),(581,139103053766752),(582,121510732996704),(586,121510330736736),(587,139103053717600),(588,121510330343520),(589,139103053652064),(590,121509793472608),(591,139103053258848),(594,1085497816954929196),(596,117659824758903),(600,14462684238689358585862),(602,139101979516972),(606,139102986649644),(607,12913288357382577635358),(608,122610245099616),(609,140202699612256),(610,140202699579488),(611,122609976205408),(612,140202699120736),(614,32040260867454665727557638),(615,1144036915529629793),(616,1144036915261194337),(617,1144036915530088606),(618,140204713058348),(625,106115422691372),(628,141302211223648),(629,19345137664821423367127046),(630,9445732885817342951520),(631,8191345279406278180960),(632,9445602264933125660716),(633,9445732885816805687392),(634,9482770504547611181153),(635,139104395730988),(642,3837377657284981891077),(643,97318121750572),(648,314473947251642101741538902022),(650,140754468642860),(651,77380144848943669944066092),(653,19608405105158898554578913170683346984),(654,139102986543148),(655,4464643551073793663049),(657,77380144857966262831267884),(663,105563586273339),(666,16107044904),(667,14757800630218742456341),(668,1967557153543262224596157761372164),(669,954873082366459969),(671,1135023664531472449),(672,249),(674,11812053036),(677,12147687448),(681,391830761713639443),(687,12080619585),(692,184665178854596613),(695,12953313433),(697,106115020071065),(699,990910679573168328),(705,12885884992),(710,172883050800909704340255580229150282219526),(712,468429892288618541),(714,13503584176538450182190),(719,10201530392),(720,837753101963763736),(723,77380587498737791111307300),(730,139103053717708),(731,25389877308237277976117252),(732,130299108040772),(748,463922444504809545),(757,4686036006804833083421),(768,3173047162755119988752),(769,2576128490155725788161253572739078),(772,68726725288027),(779,1148557009375559900),(785,468414498119122961),(794,141304359002208),(797,141304358969440),(799,141304358903904),(801,141304358510688),(802,32039854976030797620887556),(804,277330608654923735874344075280),(805,141304224686176),(807,141304224292960),(810,141303955857504),(811,141303418986592),(812,9482770506747171700833),(814,9482770506747171307617),(815,1139532208202743836),(816,16980353120),(818,25390246441303524050518020),(819,14610330273066020192322),(820,1769950938648330244),(821,1787965337157812228),(822,99507950002184),(823,1805979735667294212),(824,459392453376720912),(825,14499519186090680950788),(826,1842008532686258180),(827,1153058408100274272),(829,65289926796041414078832660),(830,3252489),(831,2271870063785038429046003443376148),(833,3219725),(834,76776124165545381031387161),(836,990910679572783257),(838,3187015),(840,3219733),(842,53332622934033),(843,3252503),(845,3350807),(846,3219739),(848,257522661147534504764930834436),(849,139650124464192),(850,38387305919409498479984711),(851,102266662002717),(852,1139527261474259028),(853,10200875032),(854,3252517),(856,105565196886075),(857,3186983),(859,3252519),(864,59380608049219),(867,486445391383535689),(868,12953542800),(869,4169450606599229218833),(870,3187007),(871,3219773),(873,101163593580657),(879,50583642480660),(885,3252549),(886,4464598511778985189381),(887,436900842579345425),(888,77380144848939819975647328),(890,3252551),(893,9335169526511678734456),(895,1153060607055527964),(897,3285357),(898,4612231010613926928420),(901,572025878461554750),(904,1139527262413783124),(906,72845197015620544632070284),(909,116560379936808),(911,117659892261016),(915,11275542568),(920,13423386765),(922,7969961783589587525733),(924,14228332628),(928,12147523624),(930,95667780509840),(932,139103053717532),(935,106115422699664),(936,3578997148809330630676),(937,66527702065188),(947,106114550341728),(950,121510330073116),(967,382851600072499204),(971,59380406263849),(973,990910129817329860),(984,36574175462419535453593641),(990,69826572173371),(1000,53332622811168),(1003,1085478024068374697),(1004,1085478023262970014),(1006,62129185333289),(1014,6788973832909150150729),(1015,869299193499689120),(1018,10847257534623077744680),(1028,12953493657),(1029,1153061159563862142),(1032,563003284903239712),(1034,18611342116594985533689393480256978960),(1036,12483231802),(1042,837769040855629853),(1045,17181605972),(1055,2292169802433546285643482689224708),(1059,454916894383251476),(1063,17181941973),(1065,1135008823070654504),(1068,963840147165290563),(1070,833265441161150488),(1073,8892199942722040438944),(1074,14227767320),(1077,828761847507181633),(1078,116556755902488),(1079,60755311598650549368684640),(1080,95668317397088),(1081,4888645092303967447547556846813278),(1082,562997787881611289),(1083,139104060350560),(1099,140754468642912),(1101,17181941856),(1103,1153027619828400272),(1106,9335119974268909715500),(1107,9445818439364708311136),(1118,139102516682848),(1127,16107118697),(1129,508960089374457885),(1132,12819243169),(1133,990909029432852621),(1136,436884902143983641),(1138,117660496388248),(1140,12147957908),(1145,117110337872025),(1146,14295670937),(1147,572010485164728400),(1148,1139541012483276844),(1150,12953575568),(1151,12349513749),(1153,140754468692181),(1154,563003286043754525),(1156,14295670941),(1162,896286152419237989),(1163,572010485164728352),(1165,1116995519978504220),(1167,436900846606229533),(1171,118761551200325),(1180,77380144857964063808299177),(1181,138550545227805),(1183,833265447134036008),(1185,101716168220736),(1187,797230050293841964),(1188,436895897662758932),(1189,1139532216055365696),(1192,12148088985),(1195,968380035106193552),(1200,544992186539212836),(1203,12953493673),(1206,117110136447129),(1211,140754468831325),(1213,118210453528729),(1224,572024229395619902),(1225,102266728562728),(1228,1085478023464296584),(1231,58337459990911849834709055),(1234,1532079),(1235,1139540462392574016),(1236,1482921),(1237,4169450606598088564781),(1239,1080962875138777147),(1241,4685981960860727042128),(1244,12147990681),(1245,9482765981148183789652),(1249,1324083581831913481),(1252,4169450606599229415441),(1254,4685981958111478079550),(1258,1139531116543770772),(1261,328785314464317460),(1267,328785314934104084),(1268,3578997135614385790996),(1270,454914145604149268),(1276,508960090381426720),(1278,3579051196402905620505),(1279,50583374045204),(1287,3763460089245669244944),(1288,21104030014093995831937954097104289798),(1290,67626139820052),(1291,2292174757820739162940200003551238),(1294,1139532766214004890),(1295,990910129817329812),(1297,16980344941),(1298,218256145448999),(1299,106115020169364),(1301,572025880072405054),(1302,531478088451285062),(1303,16980353237),(1304,1139531116745236628),(1308,4169450606599229481008),(1311,77380144830936419401334960),(1313,122060287959193),(1317,9335043355344441573424),(1318,50583374045252),(1327,2576128491667288936085706539925510),(1328,118761551593565),(1329,2089147),(1332,1085478023464353961),(1333,106115624067225),(1334,69827377856604),(1339,756671265435557895),(1340,572019279445483552),(1343,118210252177567),(1346,12550865071),(1348,563017030879158357),(1352,131949516365865),(1354,9482747966750614061140),(1355,1581243),(1357,172883715516376600335676694132683459338246),(1358,140202632265839),(1359,77077212210547395515777072),(1364,544994935452770340),(1365,486445941139021865),(1367,508942496181854240),(1370,463922444504834121),(1371,9335119975916029411356),(1372,508960090515644448),(1375,50583239335955),(1378,436871705521192977),(1379,2576128492272046993798200480104454),(1383,1416249784221313715604778705854924835998793734),(1384,572024230469492798),(1387,2039989),(1388,2576128492272047016320048250077190),(1397,572019281995743291),(1400,436895898602283033),(1404,4685981958111746515017),(1405,14631403700),(1406,1067410293069815849),(1413,1677885447),(1415,119860459208768),(1424,1581237),(1427,4685981960310971211824),(1428,140754468454587),(1429,53332421550100),(1430,508965588745101348),(1432,572024230469492830),(1437,3837386685926861209608),(1439,572022030170857531),(1440,572019281996062790),(1441,16711483432),(1442,119860459012136),(1448,65289927030231347507757081),(1451,6174711875),(1454,572022031445876783),(1455,5704802324),(1457,572022030372134943),(1460,508960090515742797),(1465,572024230804463647),(1467,12953542825),(1472,549504031429976083),(1473,688331538433988636730353500183),(1474,563003286043729945),(1476,4685981960860659884105),(1477,4686004451915929427988),(1479,292768063391211537),(1481,220690126978818056),(1482,1157564200911765568),(1484,139104395952321),(1488,2147688455),(1490,2576145827663652890332513010057222),(1493,84023517447329088113098760),(1501,83015275585544),(1502,88859885123836129285840904),(1504,292756517445337105),(1511,1139541005369638956),(1512,8121032745),(1515,9335119974268373172288),(1517,2150175607069896720337866078683142),(1518,119860996178004),(1520,36876332954686169194815514),(1521,477900472245684997228256264279),(1523,17114341557),(1524,382823562593116179),(1525,119988322697587809748828164),(1526,12953493525),(1531,436899745752399889),(1536,508966138500227081),(1540,118211795796121),(1542,117111142907997),(1543,7969754636151153696904),(1544,572010485164548127),(1545,572010485097168925),(1546,563009333223923732),(1548,436900847075991615),(1553,70125667485965818562945222),(1555,4353940568633399615526),(1557,572019281996062758),(1560,572025879736934462),(1561,4686022498754864070703),(1562,572024229798092847),(1566,12953542840),(1574,436899746289295377),(1579,16980475997),(1581,139652608131198),(1586,136354073247864),(1590,1153060608667246805),(1593,3726571092053426774024),(1595,1252047977422446613),(1597,436871705521209361),(1598,572024230804963375),(1600,544994935318421577),(1602,17181941965),(1607,1080962877890240561),(1610,1080962875139244094),(1612,572025879736918108),(1614,117110941851805),(1615,6641512467009475428400),(1618,1531967),(1623,88515048620080),(1624,842226460994699289),(1625,1482905),(1635,139103053643933),(1637,1139547059998621724),(1640,14429790361),(1641,1139543212782469300),(1643,138550948823105),(1654,117655663714311),(1659,102266661511197),(1662,102266661511213),(1665,12148088980),(1667,64877494984711),(1676,828761843413196882)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2295837 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25409c84430411 0xcd437581da8273 0x2f0421289db01be 0x48c3ca89a90f02) (w 0x30d430384650726 0x2543c5873d0bda 0x144c27d83250dda 0x99404e81cf0eb6)) (q (w 0x4e43d08799000a 0x1e243c285410f3e 0x1e1c0e5819d0f26 0x1e2409c87a10576) (w 0x1e24531804e8397 0x13e3d181390f42 0x76e09c852f0f41 0x1e5420f82f70831))) (q (q (w 0x2e3c30f84ab14be 0x2542e9878b0e7a 0x72c2b1855504be 0x142f68c350f32) (w 0x4e43d0875b009e 0x1e042a0879f0f12 0x76c3c381cf1352 0x32940ce87930f0a)) (q (w 0x1992027c1db0f0e 0x25627e84fb035e 0x153c2b286170f41 0xd2209cc04f0f32) (w 0x3fe125841f01fe 0x1e642ae81390f39 0x23d438f4139809e 0x9c3c287810397)))) (q (q (q (w 0x1e8432f80ff0272 0x1e240ce87930586 0x3fe0278799000a 0x1e040ce81cb0f25) (w 0x1e640028785004e 0x8c3c6879b009e 0xc940ce8793009e 0x144c3c480ff09f6)) (q (w 0x15043cf8799000a 0x1e2402782c30eda 0x4e207fc19d0f26 0x1e4c16180ff0eda) (w 0x3fe0278789033a 0x159c11086eb0765 0x87c1be88e1087a 0x8c28981ab1556))) (q (q (w 0x26a43c2413982f6 0x73c3ad81390f02 0x1e6402780ff0f46 0x1e7c0ce8789000a) (w 0x1e4a09cc73d0a82 0x1e74325819d112e 0x4e40028513068e 0x15043cf82c30f42)) (q (w 0x1e6407f87a3009e 0x13e3c28b210f12 0x3fe32b8767054d 0xc6a09cc05d0009) (w 0x58c0dc419d890e 0x6ac17a8143089a 0x6ac2ae875282c7 0x72e2b9804e8373))))) (q (q (q (q (w 0x14742a7834518b5 0x13d421984970c26 0xc1429685dd1016 0x1dfc01a89a90f8a) (w 0x13a0e7c2151966 0x82616281db9212 0x231c0dc81cf119a 0x854659877f006a)) (q (w 0x14720dcc9a90f8a 0x32cc3bf41cf8936 0x6e444a801d0497 0x66c02741b99172) (w 0x6e60dc86a28337 0x10fc1fa81ad0281 0x82444a414188e6 0x23345908837003a))) (q (q (w 0x5b4027425f8496 0xbd604e80b713ce 0x7444a82f784ca 0x26a43e28cb30efe) (w 0x27e21a2c1b910c2 0x27a40b7809d181a 0xd1c19e804e868f 0x202c327835b064a)) (q (w 0xd1441b88b90a5a 0x2184012821504be 0x231c4d487c50372 0xd644a824b006a) (w 0x122a125c35b0c9d 0x1fc62d804f13fa 0x94125860f190a 0xca4404877f0d0a)))) (q (q (q (w 0x97c1a28837006a 0x22e429681b910c2 0xd610a89a90f8a 0x40407d802b0e89) (w 0x1264027402b90e2 0x3ee0fa804e80ff 0x11040188c0f0059 0xd601a8800805b)) (q (w 0x4060bc8c0101c9 0x13a059c0b3009d 0x52c03b41b98d12 0x654027421586be) (w 0x92e143804e832b 0x1212fc4451689 0x13a00ac329002a 0x8c00242879372))) (q (q (w 0xcf65f380348047 0x7416281db0f69 0x1f0c3ae82750f56 0x2de05b804e868b) (w 0x1eaa1a3c0391065 0xa6a028c83300a2 0x10e43fd429b822e 0x19603287fc86af)) (q (w 0xdf63d5801d0f69 0x13f2082c0a70209 0xccc1d743938aae 0x14843dd43af865e) (w 0xd9441443b38a26 0x964007866a8847 0xa7614e8004801f 0x1264212c53f1069)))))) (q (q (q (q (q (w 0xb14027443f893e 0x11ae248804e888b 0x782241c4990889 0xa6c02744918bda) (w 0x124e249804e8537 0x13ba24cc64d0251 0x3274027449b8982 0x3a60748004893f)) (q (w 0x12b613a8657114d 0x26e21384c10135 0x3a65e8854101d1 0xf420eec55703b9) (w 0x4dc0274503881e 0xfc623383f0826f 0x12262c4c50069 0x18fc01a45218482))) (q (q (w 0x224c0fa84448a5f 0x331a222c357066e 0x110c30984b5896a 0x13c15b889306ae) (w 0x1522b0c80d0572 0x8b427a843f195e 0xae402785610b36 0x18542ee83051056)) (q (w 0x6ec069880d05aa 0x10fe4d487f080ab 0xa7c3f880550e35 0x13fa02ac86d0072) (w 0x180227fc38b071e 0x944f380e30116 0x15ae0e1866c8ac3 0x15ac27f856107a1)))) (q (q (q (w 0x304427381a70e0e 0x5ec3098465122e 0x8ac1ab89bb0886 0x1d2c116821f0432) (w 0x53c074886d1116 0x140a10cc7f11126 0x99404e87511782 0x2034658886c89ff)) (q (w 0x47a281c21900aa 0x13c0b6830d0206 0xe44132809d03ea 0x40e2ad85ab071a) (w 0xb3c16c801101b5 0x13c0b6830d14f2 0x40c132809d03ea 0x86428186a90f62))) (q (q (w 0x3a4445886d0fe2 0x224c02a880d0072 0x153c33086128023 0x140c35480110b56) (w 0x4644980e90432 0x4402ac43f0f69 0x1974222830e8023 0x1854415865b0b36)) (q (w 0x442ff80390bba 0xb0c00840db860a 0xbec01a401181b6 0xc3c156801101b7) (w 0x1b9c11084fa8207 0xb441e18219834e 0x23842d58a3905a6 0x14944e4817b045a))))) (q (q (q (q (w 0x20343a5805505f7 0x4401a882b0c6a 0xae425a804e861f 0xc3c2a7880d0c26) (w 0x2abc38d430f9126 0x51a1c6c7f102f6 0xe3208ec14b023a 0xc3e1ab830f194a)) (q (w 0x224c18780110e21 0xd4081889309aa 0x2242081c88b0022 0x12081c1030a82) (w 0x40c432430f8afe 0x6ac55481628207 0x1494008838d8772 0x154081888b0aba))) (q (q (w 0xe462ea824680ab 0xb0c44986331055 0xd5c0818011006a 0xb0c54a405580aa) (w 0x40c02a88911056 0x298c01a40118022 0x4400e886d00ab 0xbf617e80348207)) (q (w 0x293221fc10319f9 0xf0c25f85ab072a 0xdd4116853316d2 0x234056437588e2) (w 0x2cac1fa845b0016 0x2a7a222c3e30bfa 0x15443fb447189b6 0xd0c19c87f8896b)))) (q (q (q (w 0x169425a856d17b6 0x1fa431780f70afa 0x1c8c37a84ab0e86 0x7343a181a70316) (w 0x2aba07bc119006a 0x11c625582d108e2 0x5a60b482d30619 0x3dc107871d06e9)) (q (w 0x7340b4874308e2 0x2f8207bc119006a 0x83c2e685cb0212 0x1c6438e83f50d3a) (w 0x73408c8375072a 0xf8c27c83f48213 0xb4e38182cd0ada 0x4f6526813d07e9))) (q (q (w 0x1c7409e84f90fed 0x15243f4814305a6 0x2b42e98b808287 0x2cac09e85950016) (w 0x1c7434987330bfa 0x50c10782570762 0x16a42d585490212 0x3dc1678aaf09b6)) (q (w 0x1fa400e8119039a 0xd2056c1690e86 0xd5c07bc4d500ce 0x442af87ff015a) (w 0x1f9415c87a7087e 0x3dc64740ad8206 0x3a421f8011015a 0x2b62af87ff0f4e))))))) (q (q (q (q (q (q (w 0x2abc2d482cf1539 0xd426a8357191e 0x2b426c84d710da 0x10fc008801d0956) (w 0x157c3ff87a701d2 0x3543388006815b 0x69c2a8867901ab 0x139455c83cd142e)) (q (w 0x292a07bc2d10612 0x1fdc07b8aaf09ba 0x1fa400e846508ce 0x5a43d380e90e86) (w 0x1a4c046866e81ef 0x11141fa845b0016 0x2e1f185fd1656 0x19f400281b5000d))) (q (q (w 0x1d0c3f4800b0cce 0x1a44222400b81d2 0x12d400584b10762 0x5a43a187e9003a) (w 0xf1c34a84e116d2 0x111406a400b89be 0x12c40d386910cf2 0x1a542708169003a)) (q (w 0x1206ac4df078e 0x2c2d280d50b0e 0x1fdc07487430fd2 0x1ffc3d382b901ee) (w 0x3562e88b3e8017 0x13541ab8c8f0015 0x1ffc05680d5006a 0x40c3f280110abe)))) (q (q (q (w 0x743b08019087e 0x7d466b400b8022 0x193c30740ad809e 0x3a631a803481ab) (w 0x7407a800b0ef5 0x2be400240f78022 0x426250851c8207 0x2d040024119870e)) (q (w 0x131c20c4017802e 0x130c01a40cf819e 0x50e19b8356827b 0x420b4c011104d) (w 0x1f41cf406780ce 0x7d62a086fa80fb 0x7c2107c48b01a9 0x94c0b942d191b2))) (q (q (w 0x23e2ea808e82e7 0xa2169c5ed0c39 0x11d407340098012 0x39e22082168053) (w 0x31210bc5290445 0xc7c17040c58a4e 0xae141802a8447 0x772170c53106b5)) (q (w 0x174c18341dd8bf6 0xd6e2ed851e860f 0xd520e4c47d0391 0x176c0f243558bb6) (w 0xdd612083d283cb 0xda2036cb0b00d9 0x14cc003436996ae 0x1be171806e800f))))) (q (q (q (q (w 0x1062061cd070185 0x18f401a43958842 0xf4e3188034873f 0xd21f1c6370069) (w 0x190401a43f58c66 0x10fe2cb80348833 0xd2222c6250069 0xbac01a42f185e2)) (q (w 0x116e265803485d7 0xd2181c3030069 0xbfc01a43018602 0x119e31d803485ff) (w 0xd2238c6430069 0x18b401a44a18992 0x12d631480348963 0xd225fc62b0069))) (q (q (w 0x185426940358c4e 0x131e30a84d08987 0x196a264c615099d 0x185432e44cb8c2a) (w 0x134630a8658899f 0x13a269c61509e9 0x43c027410d821a 0x496092804e821f)) (q (w 0x13a088c111009d 0x128c02744a7894e 0x116022804e8947 0x13a058c0b1009d) (w 0x64402741938326 0x65e0cb804e8323 0x13a090c121009d 0x61c02740418082)))) (q (q (q (w 0x6160c2804e830f 0x13a246c48d009d 0x664027449d893a 0x6260c4804e8333) (w 0x13a099c133009d 0x4bc0274135826a 0x11e08b8046809f 0x22205cc1170171)) (q (w 0x66401783d70082 0x226180826a805f 0x131a08bc57d0961 0xe8c2bb412f85f2) (w 0xe8e23084c885f3 0x7ba130c0b704c1 0x36c13543d78082 0xac608682b088c3))) (q (q (w 0x100a258c46b0805 0x2e2c1f0440380fe 0x2d74053810502d6 0xf860208134820b) (w 0x32c60788d904d1 0x10ec01880ef03a2 0x3be05a87e68197 0x74641883371069)) (q (w 0x76a263c9a90fcd 0x4600e80110572 0x2aa1dcc5250771 0x169c4ea40ab88ea) (w 0xc9c1cc44c9891e 0xee2b384790076 0x183c2478cd30c19 0x1f442fa86488733)))))) (q (q (q (q (q (w 0xbc425a447989ca 0x29b44ff88a089ab 0x13d6058825c89af 0x12fa27cc3a7070d) (w 0x14bc01a450385e2 0xf5432b89388a3f 0x66c18e45278a7a 0x14c63b381de8a53)) (q (w 0x20ca299ca6d1069 0x15262a0859f003a 0x200a2adc2c50a7d 0x12fc06d855f857e) (w 0x12342ad883514da 0x11941c3845d0912 0xcdc2d783a70a9e 0x122402c814e8ac3))) (q (q (w 0x119419b8835161e 0x15b62d783a70a9e 0x15c6162848d070d 0x117407386c710bd) (w 0x142b888b7094a 0x153c0a78067087e 0x158419b85af074e 0x12b42b088f50ada)) (q (w 0x158619b83a708a2 0x15b61f7801d0a65 0xb1415f82b31005 0x117c244848d084a) (w 0x9e41d38337070e 0x117e2b082750ac2 0x3222b0c48909f1 0x192228c5c108a2)))) (q (q (q (w 0x117c0324571895a 0xd1a2b9c45d0a3e 0x31942a085730ae2 0xd22b8c3a70a82) (w 0x32044494573898a 0x20aa2bac85f116e 0x158429785b90652 0x15e422f87ea8af3)) (q (w 0xd622e80348af3 0x14bc1d38579070e 0x147a14ec571053a 0x22640028ab50956) (w 0x222c42b852f0ae6 0x1fda28fc29d0ac2 0xa7614e851f08be 0x13e2180c3010969))) (q (q (w 0x28fa01ac52f006a 0x16b414e83d50a5e 0x1f9a27cc0350b62 0x13e422e845f0a06) (w 0x39c2ad852f006a 0x13e422e8489091a 0x14bc14e8035087e 0x117c3ff4035866e)) (q (w 0x153c2328a6d066e 0x6fc35040e7806a 0xa940af80e507ee 0x22dc26b8aa90136) (w 0xf541a6850f000a 0x29b419b87c30eae 0x29c073852708a2 0xe9c2a78465066e))))) (q (q (q (q (w 0xf5424680350ae2 0x26c25687608137 0x153c23283370ada 0x26e244882b006a) (w 0xcdc04d8a6d0ae9 0x15c401a854f08ca 0xcdc2ba409b8912 0x29b424485710a9e)) (q (w 0x39e01a854f08ca 0xd42a7846514d9 0x39c0d08060837f 0x19c22e8337106a) (w 0x6fc04d80350912 0x18432b853280c3 0x119419b848900ce 0xe9c1c380350a9e))) (q (q (w 0x26e1cd8c2280c3 0x39e01c8295116d 0x4da0dfc1bb038d 0x9e4435429d8e62) (w 0xe6c17b877c8737 0xbde03381bf0f86 0x14202832512c1 0x11e44c843a78842)) (q (w 0xe42e8841b0966 0xc94530867a880b 0x15ac1d38961013a 0x10144508421000a) (w 0x21245c788e1155e 0xe9e0bd803910be 0xdd438386190741 0xb5c01c85d1034e)))) (q (q (q (w 0x141400941a785b2 0x2f0463d822b0116 0x21243ab8005034e 0x1d5c09c82d902f6) (w 0x180a0d3c0391092 0xf345938a0f145a 0xe42e8805d045a 0x1f4427f82d905ae)) (q (w 0xb640d384b309ca 0x1d5c0bd83a705ae 0x102447241a79092 0x8ae16782d51036) (w 0x13f216bc0b70805 0x5b4109856b0a8a 0x1f0c10f843305ae 0x55c26142d98efa))) (q (q (w 0x1fc25884ef0266 0xc340af816d016e 0x23141ea822b05b2 0x217c3e181a70866) (w 0xc32099c77d0812 0xb5c0b682b901e6 0x287a079c433045a 0xd620abc0b700fe)) (q (w 0x1ec13281270936 0x1a411e81ef0566 0xb0440d89a5019e 0xf5445081570572) (w 0x10cc07988c50266 0x22dc033877d034e 0x217c07381bf0f86 0x169203dc39b05ee)))))))) (q (q (q (q (q (q (q (w 0x22cc2a7822d031a 0xe419b88771522 0x204a073c7bb00ce 0x134c16782d51652) (w 0x1774182859b155e 0x329440940f38072 0x87c5e781f0824f 0x3cc09388e10426)) (q (w 0x443dd811302f6 0x461cd811301ce 0x184c073c44309a5 0x4ce23280f38c1e) (w 0xe42ee83050cf6 0x2dc160811302f6 0x55e2108265013a 0xd64221848f0c25))) (q (q (w 0x99405b81a78582 0x1edc407805d113a 0x5ec5d085d110b2 0x19c0ab81130072) (w 0x55e00280110736 0xae43a482b701e5 0x19c2ee830502ae 0xb040ed41578072)) (q (w 0x184c2698443037f 0x55c48b84650c1e 0x19c2ee830502f6 0xe403d839b0226) (w 0x141d984fa82af 0xe400883ff064a 0x21dc2a784970866 0x4603d815700ce)))) (q (q (q (w 0x420abc15b0009 0xbd408940119352 0x8ae132815b816a 0xb5403388070f52) (w 0x444d482cf055a 0x110c0ad885a847b 0x123c0b68613155e 0x99447a83590226)) (q (w 0x4403d823d00ce 0x69c033415b8582 0x2be43db41a780f6 0x26a400287af0f76) (w 0x145426984970246 0x42419d81a70a6a 0x1774182815b0582 0x4403d80670072))) (q (q (w 0x8ac15c88068247 0x440338123104a 0x101c0ec86128247 0x56e03380b70e92) (w 0x69e307839d09a5 0x1ec008812302b5 0xae43a481b88023 0x4403387e50876)) (q (w 0x12c40d3861280f7 0xe8a091c7490166 0xe5413982b302aa 0x4ca066c067019a) (w 0x1fcc25984e10582 0x1ec0918175019a 0x442ee83050876 0x145203dc0670072))))) (q (q (q (q (w 0xaba066c61301ce 0xe740888a1d025e 0xb04309860f09a6 0x1fcc48b8465019a) (w 0x5ec01c85dd060a 0x144c0f6896081cf 0x10841ff8325000a 0x88a091c039145e)) (q (w 0x16d4066412f8716 0x39c09180cd8212 0x39e01c85dd060a 0x33f464a84430c25) (w 0xb542fc82b90e92 0x44c3fb80e70fca 0x1ee033801100f6 0x39e0598a310979))) (q (q (w 0x55c3098109069d 0x125c21987f70a4a 0xe419b87fb00ce 0x1fca03dc01100f6) (w 0x4242bb841f0206 0xb0428a84d3092e 0x1fac3fb80670bba 0x48e01c83050ff6)) (q (w 0x4442bb84e91439 0x1d240db81090232 0x107c17c411980ce 0x134c0ab81188267) (w 0x1fec3fb85dd036e 0x19c0918039060a 0x4644d787e48233 0xe401183368233)))) (q (q (q (w 0xc1406640238fd6 0x8c01c83370bba 0x19c03d87f70232 0x4600887ff0022) (w 0x85a011c0410d91 0x94639407b82c6 0x46601282e0819b 0xea091c3430671)) (q (w 0x5bc48b403b8782 0x55e0b784e082ab 0x56e1df84db10e5 0x63a0b1c2e30461) (w 0x297c12b85630472 0x13ca0d3c4bb0972 0xb3c51584ab05da 0xeaa0dcc0650ba2))) (q (q (w 0x124c1c341d987ea 0xa620f6c60f190a 0x85e13280b1016e 0xae4093422b860a) (w 0x1d043ba816d155e 0x440ec88b3016a 0x2d6132822b116e 0xc1405a8cb30531)) (q (w 0x49e17f82b0816b 0xc1410b82c50169 0x9dc0ac80f0816b 0x33e06787d881e3) (w 0x2d605a82c10455 0x2d605a8b211059 0xc5c18c823b0ecd 0x5b60cb806882b3)))))) (q (q (q (q (q (w 0x61c0cb8487113d 0x434034421781ae 0x1614140422b8e9e 0x2a143b342318a32) (w 0x1b45b980de8473 0x128c022813680db 0x101c219829c8477 0x8f605b82d700fe)) (q (w 0x35e06b812b02b1 0x4ae08883e10e9d 0x23f403584130b19 0x1ef20acc305059e) (w 0xf4c0f64281859e 0xa4c074860e8533 0xace12287ee853b 0x6440c282fd00d1))) (q (q (w 0x65c1288314830b 0x1fda0c8ca850456 0xbc41c240b5816a 0x5ce2a781728457) (w 0x9f417282390565 0x94620c81288473 0xcbc2f885f30381 0x70627d86070752)) (q (w 0x1a215bc2870fcd 0x2b2093c2fd024e 0xa1c15b80ad8bfe 0xb6624e838685ab) (w 0xb52170c2870f4d 0x1ffa15bc2b70586 0xade15b829d050e 0x5a216ac0e9112d)))) (q (q (q (w 0x1942a482ed83b6 0x3ec02642f5856e 0x174c0de8c2685ef 0x14b42be80050b4a) (w 0xce0198264837b 0x66403482fd1006 0x70423282f70312 0x156440f852d07da)) (q (w 0x20c43f382ed0fce 0x70615b80b505ea 0xb6217cc0551005 0x1c41fc42d9891a) (w 0x207c3a38265013a 0x4d2038c3290a5a 0x3ec1d28387008a 0xbfe29784f3027a))) (q (q (w 0x664034843f0601 0x20841ea82ff0312 0xbb429782d900e2 0x2d441a81c10fce) (w 0x1682038c29d05ea 0x6240cc806905fa 0x3d421282d905ee 0x1f920c4c3ed003a)) (q (w 0x76c056419981f6 0xbd4038818902d2 0x3d43be41c1856e 0x5a40ed87fe85b3) (w 0x6240b482d50382 0x1c615b82f500e2 0x1920c4c5830586 0x232423381e904f6))))) (q (q (q (q (w 0x160c14e81890a7e 0x6cc0384189856e 0x20d20e0c0b50312 0x23120e0c1c1053a) (w 0x740b482d50f62 0x1c40c482c305b2 0x6260e082b7016a 0x2dc066823710bd)) (q (w 0x1fc0c483370ffe 0xb0c16c801d02d2 0x2d403881c1043e 0x76c3d34071856e) (w 0xadc038875d06fa 0x3362ac8c1480e3 0x1c40c4c2bf05f1 0x3a43ee80488383))) (q (q (w 0x70441a83371062 0x156402c4049816a 0x23cc0b441c18902 0x153c191861083d3) (w 0x12fc2be813d0b4a 0x323c04282cf096a 0x1ffc3f983370286 0x1c416280650a5a)) (q (w 0x2160248169016a 0x21421584c51485 0x214074893a810b 0x1c2042c04900e2) (w 0x8de024821f858a 0x2292042ccb30109 0x217c306860f0916 0x129409e84ec84f7)))) (q (q (q (w 0xb1416c4035806a 0x1c214ec01d027b 0x5a400e8085027a 0xae440d40858092) (w 0x12444b813d80aa 0x21611b808500e2 0x1c404280e90279 0x2d12024c2370092)) (q (w 0x87c3d540858916 0x214307421f8092 0x3a444d4085839e 0x1f0c0748084839f) (w 0x1c2042c049043e 0x21402487ab0582 0x2c449f825c8093 0x216263804880e3))) (q (q (w 0x29fa074c5651901 0xa3c27a421f8606 0x7960f28004846f 0x11041ea80350de1) (w 0x150402140358492 0x6217ac1bb056f 0xbf616282f9846e 0x21c412382830059)) (q (w 0xb40f2827a805b 0x175414185250112 0x79213dc24705ea 0x10d401a885f0a56) (w 0x91c17a82fd04f6 0x118440c403582d2 0x6ec02182850576 0x12fa13dc01d05b2))))))) (q (q (q (q (q (q (w 0xaec3b180db0626 0xb6414b827b003a 0xd60b4801d006a 0xa0c00c81c1046d) (w 0xb40f2885e8383 0x175429281c10112 0x6ec14182470086 0x49c283802e8383)) (q (w 0x1d8c06d82c50562 0x156464082bb0a76 0x10d40e082d90ef6 0x7401a84670a5e) (w 0x214668802f82d2 0xf5a01ac0b50092 0x2242838069053a 0xbc1268277043e))) (q (q (w 0x2140b480b50092 0xbd4024402f806a 0x175401681d4806b 0x3a41418089048e) (w 0x3a601a8049016a 0x22400a802d10bd 0x3a41c888a10506 0x5605a8049006a)) (q (w 0xb60ca80b110dd 0x5a40248cd10029 0xb0c16c4015805e 0x540b4802f003a) (w 0x32cc00c4015810a 0x2140b4801d01ea 0x2b200ac049002a 0x214024802f9352)))) (q (q (q (w 0xd41618084806b 0xd41628084806b 0x2164d487fe806b 0x6201ac049006a) (w 0xb5401a404992da 0x9fc10b4015802a 0x22612588c8806b 0x2c600a833d00c9)) (q (w 0x45a074c2cf04dd 0x84c24385a50942 0x45e0cd831a81eb 0x121a093c43f09a9) (w 0x29c06641958ade 0x11c407a40cd8902 0xafc06887e481eb 0xbc419e80f5022e))) (q (q (w 0x14b400a84710ab2 0x1352068c0b1016a 0x12840ce40f588e2 0x3d20cec47105e2) (w 0x6743b387fb087e 0x140c00a80d1067a 0x52068c01508e2 0x2d2068c0d10132)) (q (w 0x2c605880d10366 0x54058833d0f4d 0x5419e87fe8163 0xe941f040b18162) (w 0x5411580b081a3 0x6240284015839e 0x5441a80b18796 0x6262a5806481eb))))) (q (q (q (q (w 0x2c13c82c509e9 0x6760d982bb067e 0x2c0ce8cb30849 0x3d400a80b50312) (w 0x10c659800a833b 0x540ce875d1686 0x32cc3f340f581ea 0x2bea0e0c765033b)) (q (w 0x614157823b0222 0xb1466b80b301b6 0x1d8405a80650366 0x3d410481c101ea) (w 0x23d43ff40db8382 0x36e06d877d01ea 0x1e9a088c111055d 0x36c3ae88f501b6))) (q (q (w 0x5ac32440db81ea 0x27f406681c907ba 0x5bc27383a9014e 0x2c400a40cd88f6) (w 0xea409784fa8163 0x335a07ac60909ce 0x740b481db00aa 0x2c416280db0162)) (q (w 0x34c0ed84248163 0x36e05880db0ffe 0x20d2083c025020d 0x2c606d80b1027a) (w 0x1834307849311f1 0xf4c1fa88c281b7 0x540058064825f 0x53209ec3ed0382)))) (q (q (q (w 0x1a0c2c13d050e 0xae40a581510352 0x2abc0e682a516ae 0x11d448f80a30052) (w 0x8b453b818502ea 0x152c0ec852d06ae 0x5405a83ed027a 0x1ff2003c1c10162)) (q (w 0x10ec258402987a6 0x2cc51c8afb0fd6 0xa43fd822d0a5a 0x183c30983f50a9e) (w 0x5405a87490212 0xab467b40298ec2 0x8b40ba830d059e 0xfd40e9413d802a))) (q (q (w 0xa409e814b8ff6 0x2c400381690382 0xa447a814c8053 0x1ea003c00702d2) (w 0x14b40d5855d1552 0x334c05984c88053 0x1fec1fa860b0ec2 0x14b400587490052)) (q (w 0x704058801500ca 0xb0405a80070356 0x78a03dc1c1000e 0xb743bd413d8b36) (w 0x2c4003813d07a6 0x7d42168168827b 0x183c30684930e92 0x2c403d813d025e)))))) (q (q (q (q (q (w 0x14b42ae838c825f 0xd5c1fa81ec827b 0x2dc474836a82a3 0x4bc09e815107da) (w 0x2d400381c10bfe 0x1c16080b100f6 0x1540bb40078382 0x19400e816903b6)) (q (w 0xf7a03dc0070b06 0xbdc28e8c23010e 0xdb2043c0150b36 0x26c52683df0106) (w 0x20840438465094e 0x142a183550696 0x166c2ee844b1052 0x5a406987470a5a))) (q (q (w 0x2c4003807b002a 0x4841324087816a 0x184c22a845b08c6 0x1f9c04383f305ee) (w 0x2c4003807b01a6 0x4ec0298004810f 0x2cac06f81570b8e 0x27f407c847515e2)) (q (w 0x21c0b788d3014e 0x5405a852d02d2 0x14e40f807b000e 0x279a043c1db0fcd) (w 0x13ec3328265013a 0x154c4a586130a9e 0x234c2b483ed0e8e 0x99204dc16f0a5a)))) (q (q (q (w 0x27e4410842116a2 0x279c41040f982de 0x994040809d0842 0x153c22a84fb064a) (w 0x20a407c84650c26 0x21c0b787e70136 0x2d429680b100a6 0x14e03d8007002a)) (q (w 0xbec57d81110fc9 0x76c3a486130a9e 0x42455782cf14ee 0x1ec00a80b502f6) (w 0x1c029801d02d2 0x27241b940818162 0xae42da86130a9e 0x5a40848081023a))) (q (q (w 0x5ec557822d14ee 0x14b40588053003a 0x1c00a807b016a 0x2060ec883080a7) (w 0x76c15c8055102d 0x740b4814b03b2 0x1c05880530102 0x2cac1c9881480a7)) (q (w 0x11d44fe816f02d6 0x6ac0538501065e 0x153c3cb40818a5a 0x2f5a04dcb950c1a) (w 0x184a07cc60d1206 0xb040b4874915fa 0x14c014809b003a 0x2d4003807b0a5a))))) (q (q (q (q (w 0x2adc30740078162 0x1c9c3ae40298c1a 0x174c28d4053800e 0x394002800906a2) (w 0x113c27d8265013a 0x1eb42a7825f1392 0x76429a817b003a 0x1eac3d38ad70f82)) (q (w 0x1ec075861280f7 0x42429a88cf11a6 0x5ec05a81d903b6 0x2b5c3e0837d0162) (w 0x1eac00a80530f4e 0x6fc1be407b800e 0x14c03d87ab0f4e 0x14e2638007800e))) (q (q (w 0x1660b4847300b1 0x14c00382c5005d 0xd0a017c007010a 0x7ba03dc05b0182) (w 0x21608781250a0e 0x287204dc1d90869 0x2f40428273088a 0xc944ea809d01be)) (q (w 0x5ec2a7838709f6 0x4243b086130c1e 0xbe44d480f70e92 0x2d414c80430a4a) (w 0x5401780070376 0x15467b408580a6 0x14c00380851352 0xbe003802f0136)))) (q (q (q (w 0x1f9c148827708c1 0x21610f825a80ab 0x1560038055005d 0x97204dc00705f2) (w 0x14fc3ff80b710a6 0x6ec02a809b0586 0x1a02ac02f000e 0x64003409b85ea)) (q (w 0x25443f3800712a2 0xfd40db40b1800e 0x2427d40eb8016 0xee41058219027e) (w 0xf1c1e683c3061a 0x1d843a1817b1356 0x14d4467855d044e 0x6ec00583ed01d6))) (q (q (w 0x2d402a802f000e 0x26a404d80150162 0xba005c053000e 0x5a2029c00b0582) (w 0x14c3f3405592da 0xc44cc84348137 0x1c0dd809b127e 0x214003403180a6)) (q (w 0x1c21a82770e3e 0xc602980310fce 0x11d427d80a51a31 0x250c02a85250aba) (w 0x160c3f3881f0e8e 0x2160528af080ab 0x37434686b300f5 0xcd4004809f0dce))))))))) (q (q (q (q (q (q (q (q (w 0x234c1148085012a 0x5bc55481af09f6 0x262e985250aba 0x6ec00480550ec9) (w 0x160c1a6881f0e8e 0x5405a8031000a 0x14c005802f000e 0x5405580b48013)) (q (w 0x160c3a3800b005e 0xc602980091042 0xfd401880f902d1 0x20d4003843500a6) (w 0x14c005802f058e 0x14ac0f385aa800f 0xf1c2c180b50aba 0x2400380051042))) (q (q (w 0x1e00a802f00a6 0x9443fd400981da 0x1574138400b800e 0x2600480b50016) (w 0x24005c33d000d 0x18342498cd28013 0x5243d3402f8c1e 0x14e11587a68063)) (q (w 0xba018c031000d 0x28c12a402f87c6 0x2bea02ac475014e 0x1543f8835318da) (w 0x155c017816f0ad2 0x1fec185854f0ace 0x1d0c3f4876102ba 0x541f180310376)))) (q (q (q (w 0x2605a8009000e 0x1e9c175827d0321 0xb1c15e81ab0fca 0x19400487ff0e0a) (w 0x260058007016a 0x289a017c9670f85 0x240024031816e 0x1ee13f80068013)) (q (w 0x2322042c18702d9 0x183a04ac39f07c6 0x24003824b1996 0x2400380950112) (w 0xf8c00480d88113 0x124c5ee4095800e 0xf8c0a480288137 0xf8c06d4029800e))) (q (q (w 0x1cc29c84e0814b 0x6f45544073957e 0x6d403989770a9e 0x140c2be84ab060e) (w 0x1d8415280a509aa 0x2400a87430fd2 0x2d4296800707c6 0xa400383e30dfe)) (q (w 0x2243ff8005012a 0x140c25581568053 0x1c1f18475029a 0x1fc40148095002a) (w 0xf8c28a40298ffe 0xa43ff8009000e 0xa5405a40298016 0x1ee03d876080e7))))) (q (q (q (q (w 0x22618a8a6b090d 0x1f9204ac19305e2 0x25415f80a5952e 0x24003807b0ec2) (w 0x49c034407b8052 0x32418d8187032e 0x1a63fd82f10832 0x2562ac852509f9)) (q (w 0x13ea029c053000d 0x804058c1c50ce6 0x60a05bc17909ba 0x82c12c82ab011a) (w 0xe242d28645040a 0x6b405b80b10436 0x1b2c3048225012a 0x15642f9860702ca))) (q (q (w 0x1084254408d8a4a 0x27404884010b9e 0x199412c80bf01be 0x13f40d684fb064a) (w 0x181c232808d02ce 0x149411285f302ca 0x1fc43f581990ab2 0x1d0c3f48559044a)) (q (w 0x23603280690a4a 0x1fa43a1830f0779 0x2440b381068123 0xf1c06283270b46) (w 0x1824178808d0232 0x1a4292855900a6 0x1ec05a8009000e 0x2600a802900ca)))) (q (q (q (w 0x3d2034c4190a05 0x1a43fd855913f2 0x15a40668b850956 0x11ec0b780530a5a) (w 0x1ec03287e90012 0x2d40148007002a 0x261948140800f 0x42a003c00b000d)) (q (w 0x1a7401e811f0126 0x158c1e887090d06 0x2b1406f813b01ea 0x11ec15f856913d2) (w 0x14b4121816f120a 0x5632a86768017 0xa6542808510c5 0xce201ec0e10f85))) (q (q (w 0xefc2be84df0d4a 0x25dc29e85c30b76 0xe4c2a785670fd6 0xcdc3268aa9047e) (w 0x1c05a80050a26 0x25dc1b4405384a6 0xca4363854f0aae 0x61c12d4069835e)) (q (w 0x1a43f5840d04fa 0x1fc42c8874300a6 0x19400285130732 0x1fec3ff864d016a) (w 0x14e00380110fce 0x1912034c4990fcd 0x163c1ba407b8bee 0xb8c0b18acf0966)))))) (q (q (q (q (q (w 0x2afc21e807b80f6 0x153c4bb80690ec2 0x113455582a5047e 0x164402987a70356) (w 0x141cc85130fe2 0x1ffc3f383370c9a 0x1942e880b50022 0x1fec3f48743000e)) (q (w 0x1a616187e680a7 0x1e2042c58b0a99 0x1e60bc80210792 0x1e9c172827d0051) (w 0x1a415e87e50ff6 0x2d42b2879700a6 0x12643ff402980a6 0x1c00887e70ff6))) (q (q (w 0x94c53487ea80a7 0x1c00887e704fa 0x14dc04b80de80d3 0xb3400785cf07d6) (w 0x162c0ee400f834a 0x2ac01d87ed001e 0x2ddc3f285f900d2 0x304c3f4874304fa)) (q (w 0x1f9c00285d102de 0x3e05a80070022 0x944f481d701c5 0x159c4b081a50446) (w 0x6ac040844d0ad2 0x304c00787a70616 0xa4029876102de 0x1428987e90e86)))) (q (q (q (w 0x19405a80070ff6 0x1ffa007c029058e 0x3c3fd8337058e 0xa6590800f8052) (w 0xee00380390b06 0xfba029c49f0871 0x1a6003800f050e 0x7b2046c00f0396)) (q (w 0x1a4046877d0c9a 0x153c62b8abe80d3 0xe4c1068aa90c8a 0x2362898747103e) (w 0x232048c9a90569 0x2aa42b3809d1656 0x119455f807a811b 0x340c3d5843d0c26))) (q (q (w 0x155c106823f011a 0x144c554854f0ace 0xec00385d1016a 0x3c0488747103e) (w 0x4441a8069000a 0xa400782ed000e 0x2d42b28a8880d3 0x1a600380690bda)) (q (w 0x1a403dc2ed001d 0x27412a40698052 0x11344748747103e 0x14b42c880a3054a) (w 0x11d41f789510f56 0x19c05a803b00d2 0x236007800707da 0x19fa049c9a9001d))))) (q (q (q (q (w 0x256053816f08ea 0x23404980810f55 0x207c034803b016a 0x23600383ed00ce) (w 0x58c34a85f70c91 0xd9445084b311ee 0x2ac2968591089a 0x12643ab88490f86)) (q (w 0x174405a800f01da 0x1a423a803b000e 0x1a4163814d011a 0x2d5c0408094811b) (w 0x1a423a803b016a 0x23d41f74081811a 0x3c040800702d2 0x12641dd8892811b))) (q (q (w 0x213a04ac00f0102 0x2543b7877d0c9a 0x27a2046c081011a 0x159c0d2822317d6) (w 0x14b4226802712c2 0x15a46098005004f 0x207c3a382b50f56 0x1c0088081016a)) (q (w 0x1a4046816f0076 0x193444940958126 0x8745cc4097829e 0x2ae3e18b99091e) (w 0x15a44b0831f004d 0x174428982411826 0x2d40d5816f000e 0x25c0558027800a)))) (q (q (q (w 0x3c0468093012a 0xb1c04080690076 0xeec21c406980d2 0x1c0088831001e) (w 0x9c029408180d2 0x4441880810ef2 0x10e41f68535000e 0x9e007803b00d2)) (q (w 0x9c16180291061 0x12b4007402780d2 0x744029c0270053 0x1a601380070022) (w 0x1a421c88bd1189 0x3c003801103a2 0xb1c0164069804e 0x3c1478069004e))) (q (q (w 0x19c3638820805b 0x7a405a800707da 0x1594007828f005a 0x2aa2016c0b500d2) (w 0x159401682c3056a 0x1c2a08347016a 0x1c1f7800500d2 0x244554402d80a6)) (q (w 0xd1c0348565001e 0x1c05a801d0a82 0xb1c03d8005005a 0x94c294400f80d2) (w 0x3a00ec6570512 0xea007c0270052 0x1a400785350366 0x12dc598400f816a))))))) (q (q (q (q (q (q (w 0x1be415082570bea 0x57405a40278de6 0x192014c005001e 0xee2c1802d9642) (w 0x1a600380538072 0x1ee00380110fcd 0x8a40c586b70fe9 0x2ddc3f28b6316ba)) (q (w 0x2d42ae87430f4e 0x1a42cd88cf0ba2 0x1f7403d800f000e 0x1ffc0d1800f016a) (w 0x1e9c00380110fce 0x1ee00780b50fba 0x44040c9a90f55 0x1ec590807b000e))) (q (q (w 0x25443d540298052 0x23600c87e680f7 0x2d400781e70461 0x14003802900d2) (w 0xa66598064801f 0x2d2034c4a70135 0x3c27b40919902 0x217c3eb87fe8127)) (q (w 0x25629a84c70126 0x251c04a85450121 0x13dc3d54091801e 0x19c00780910f86) (w 0x24629a82b7000e 0x24444984f702d1 0x2a22048c535001e 0x151402c40958a8a)))) (q (q (q (w 0x1c033894704ee 0x19c3d587e7001e 0x25202cc091000e 0x32404880070bda) (w 0x16629a800f00b2 0x1c008803d03a1 0x14d201ec535066e 0x335c3f3409581c2)) (q (w 0xe1c02281ee812f 0x26a400787e71276 0xd2420f84150982 0x39419683fc808b) (w 0xf9c0108623059a 0x1764061830907d2 0x17442898c351456 0xd6c2c583410bda))) (q (q (w 0x133204dc007016a 0x69c03a86230182 0x29b42b1809b0972 0xd6c2c5893b06fe) (w 0x1fa43f58c350682 0x174412085ed0fce 0x1fcc05a8513000e 0xfb402289a900eb)) (q (w 0xcdc002800707de 0xf400785350492 0x1c04a8541068e 0x26e2be8122808b) (w 0xcdc3f380bb012d 0x25e21980cf001e 0x142c30d84b902f9 0x158c2de857d05a6))))) (q (q (q (q (w 0xc9427d854f0aaa 0x2d4289834b06ce 0x1400385d10bda 0x25c07887f30fd2) (w 0xd1c0078249007a 0xf5400380950a82 0x14d4022853d0866 0x69c4938622808b)) (q (w 0xd0403185090b16 0x207c21b85d10bda 0x1c05a852b0e8e 0x3bc01581fb000a) (w 0x91c14184371042 0x2541a3803d0032 0x1144b68541000e 0x3c29a82830302))) (q (q (w 0xae04c8019808a 0x1ea400782c506c1 0xf401587ab0576 0x5143f940198032) (w 0x2d400385ed15f2 0x845c9402b8fd6 0x4dc04e8b8b0466 0x3c1df807d0b56)) (q (w 0x149453684650b36 0x2d415f84290ab2 0xaca010c0070ba2 0x13bc2558a2b059e) (w 0x3c15f819b0042 0x17442ac8a6d08ca 0x1fac3f380b5000e 0x8e43f240218e86)))) (q (q (q (w 0x643f3800f0042 0x8420f805e8043 0x114a010c7610fce 0x2cc201ec4ef0106) (w 0x3c2c28c31042a 0x174429285590bda 0x11600280b5000e 0x34402f841f0079)) (q (w 0xafc0cd82b311fa 0x8e453687e508ca 0x1c2ac800f0fce 0x26a4010403d816a) (w 0x160c00a80428043 0x31c30840158042 0x1ffc32784971206 0x10e00789670043))) (q (q (w 0x184c09981031051 0x208400380b50032 0x540218835092e 0x26a40158004802b) (w 0x6400380150022 0x232015c0ed002b 0x5600a802b12da 0x10c590827d0079)) (q (w 0x131a015c3050032 0xf6003802b0022 0x1744219818d0641 0x132c05a85590a4a) (w 0x1774003859b0bfe 0x17e162855e8087 0x17c16b86b10fc9 0x64021803c80c7)))))) (q (q (q (q (q (w 0x160a00cc02b002a 0xac00c80398072 0xa0c0654019800e 0x5600a8019001e) (w 0x26200cc00f01f5 0x8243d3402b802a 0x5401587ab0022 0x269407f4015800e)) (q (w 0x66c11e402b85ca 0x3c5908020807b 0x2aa407e8c2a8043 0x2d429680070b0a) (w 0x156403ec0050087 0x8400a80b50107 0x1a9c007802a811b 0x2340108b210ff6))) (q (q (w 0x195c0dc831a8057 0x66c01e87fb0192 0xac007800700fe 0x860168021011a) (w 0xa9a015c38306b1 0x153c021403d85ce 0x543098043800a 0x4441a849703a2)) (q (w 0x20c03fc021000e 0x11a046c0b5002a 0x153c0f881f7049e 0xac1ff832509f6) (w 0xb4a015c00f016a 0x11e2e882db0b1e 0x14b4418802b00bd 0x8403f80b5011a)))) (q (q (q (w 0xae03f82c5002a 0x122424a8483161d 0xae03f80210056 0xc9c17984b9011d) (w 0x2cec2c5832d099a 0x2d4296800706b6 0x941bd8005004a 0x107c41484331042)) (q (w 0xac21b83ef0e8e 0xb1400a80070042 0xae0ed801580fe 0x18a02fc0210fce) (w 0x8400a807f0032 0xac03a80048033 0xfbc00c841f0866 0x1c2ff802107da))) (q (q (w 0x2b402f401980fe 0x5400c88f500fe 0x1c0108039001e 0x2afc36f8644802b) (w 0x29b42aa8563054a 0x1d1c40f80b50a5a 0x120400380a700ce 0x10c200cc01502d2)) (q (w 0x2d42b6854f0ab2 0x1eac0b484810bfe 0x5403383ef0032 0x104200cc00f000e) (w 0x37c0e1878f164e 0x4145ae8b8b01ca 0x174401b880302be 0xa940338747103e))))) (q (q (q (q (w 0x5a405a80a70a4a 0x1442010c00707de 0x2e9454d85a50436 0x1912015c747103e) (w 0x5840a38be9085e 0xac02fc0a70ba2 0x115427d844f065e 0x8414f86130a9e)) (q (w 0x1d1c40f85d1001e 0x5ac29282a5106a 0x19c00c81d1014e 0xfbc00a8169016a) (w 0xd3441f4021800e 0x46c2248747103e 0x8423283f707f6 0x74429280a7054a))) (q (q (w 0x5a405a80670032 0x20400383ef002a 0x1f9c00a800700ce 0x6600a800700ce) (w 0x2d2010c3dd0c89 0x62015c0070bd6 0x5403387e71966 0x1ec3f34019800e)) (q (w 0x1ffc32780d880c7 0x1ffa03ac019001e 0x15f4291407b8286 0xb3c17483db05a6) (w 0x1f9432b82a7007a 0x29b42a782bf0ff6 0x642e8800f0056 0x68403a8481000e)))) (q (q (q (w 0x202400c403d8032 0x35442f403d807a 0x67c3ff40758032 0x1d4640807f8a9e) (w 0x1e9a03ac019016a 0x23600c87ff0346 0x16941e7821b081d 0x1fc02f8ba50b46)) (q (w 0x5ac58582a50032 0x1c046852d16be 0xf416c80a7016a 0x1d41a6847f08de) (w 0x17e00a807b08ca 0x1fac3f984270e69 0xfec1948a1513fe 0xb6400380a700be))) (q (q (w 0x5403d80b5007a 0x1d605389ec80bf 0x120405a87610fd6 0x29b40b987a680f7) (w 0x14d4240800700f6 0x6401e805f0056 0x28c053802080f7 0xa943f487430ec2)) (q (w 0xf453685550ac6 0x14b402f8481000e 0xc72010c0b500f6 0x91414484f105a2) (w 0x1ee0e3802080bf 0x83c0cf896704bd 0x14c4108852680ff 0x1fa025c5350096)))))))) (q (q (q (q (q (q (w 0x3c010807b0cc2 0x12b429a407b8032 0x1d7403a87ae811b 0x156429a865700be) (w 0x3c05a8a6d0a9e 0x12040108019000e 0x26a02fc03d00f6 0xa842df80050de6)) (q (w 0xf74064865707aa 0x158c29a8b5710ea 0x29b42a785590aaa 0x6405a800f014e) (w 0xd3403d8481000e 0xac025407580be 0x19c03a875d10ba 0x8401e8007002a))) (q (q (w 0x17c03d8019001e 0xb9418880368097 0x6400780d704d6 0x119401e804b002a) (w 0x12e00c802104ea 0x285413a86d3000d 0x29c00c80210096 0x10e201ec03d05b2)) (q (w 0x5401e804b895a 0x13201ec0210032 0xf202fc2e50622 0x54010804b0056) (w 0x68c3da40218032 0xae00c80150042 0x1ed415f82391019 0xac4498019001e)))) (q (q (q (w 0x9aa015c021002a 0x1f4015403d80be 0x224c32b83d9111e 0x5400c814f0c9e) (w 0x8400a87f10042 0xbc149807e8033 0x6c2010c00f0032 0xb3459684fb001a)) (q (w 0x3c36a86d70d5a 0x9b2015c0b50d82 0x1dc05e8a110262 0x3c5858b8b00da) (w 0x17b400c801500ce 0x17445ae85590d82 0xbe00380b50a4a 0x23fc017873b0089))) (q (q (w 0x11f401582c904ea 0x14942ac8a6d08da 0x8405a800f0032 0x1c4003801500ce) (w 0x64003801500ce 0x540338081011a 0x4ac0634021800e 0xae0cd87ff033e)) (q (w 0xacc11c82810fc9 0x640cd800f0042 0xbe01087a7000e 0xbc29a80e10f4d) (w 0x843f3402f8042 0xbc003801500ce 0x5414d80368043 0xbe01080190336))))) (q (q (q (q (w 0x8c243810d0269 0xa6c0158275062a 0x3c017819b05ca 0x20243ff402b8032) (w 0xbc3278034805f 0xae0158019001e 0xaa017c6570069 0xde05a80210106)) (q (w 0x45c167835d05a5 0xd5c03080c90cae 0x3c2e88015009a 0x1c01080190336) (w 0x10e2015c0370056 0x1fea025c28b03be 0xdc015804b005e 0x3c00a80190336))) (q (q (w 0x3c32b83968057 0x541ab80190336 0x1ffa015c02b006e 0xa4c309402f89ea) (w 0x74441a80430032 0x1c00a80670042 0xcc3f340218056 0x19c0108803001e)) (q (w 0x3ec0158007002a 0x5a2010c019001e 0xae00a80210346 0x19c00e8045111d) (w 0x5a400c874b000e 0x843da802b1126 0x5401087f1002a 0x66c149804c803b)))) (q (q (q (w 0x195c1ec402b82d2 0x134232882b14da 0x66c003802b1126 0x6400a802102d2) (w 0x6400780fb003a 0x5a40e587f0803b 0x7400c80150042 0x9d405c825c8033)) (q (w 0x1c00a80670b06 0x7600c80650032 0x2baa010c6550495 0x2064002800701d2) (w 0x642c184ad1186 0x194003801500ce 0x74007891b0032 0x3c00e80210032))) (q (q (w 0x5403380190b06 0x5600c8029000e 0x1f9200cc04103f1 0x134200ec7f312f6) (w 0x153c2ff800f02e2 0x1c00a847314da 0x8409483568043 0x17b405a83ed0702)) (q (w 0x162010c015000e 0xfb400a80b50702 0x108a014c0070bda 0x158c00481630966) (w 0xe042968a6d0aaa 0x1d1c2c187e70ba2 0x19c05a8021103e 0x11cc00385ed07da)))))) (q (q (q (q (w 0x1ba004c029002a 0xfb41ab4021895e 0x1c2f680b50702 0x1514536402b802a) (w 0x11cc007802b0192 0xfba015c015000e 0xac028881f019a 0x19c00a80b50012)) (q (w 0x6ec2ff800707da 0x652004c5410052 0x5640444029801e 0xfb4033803a8057) (w 0x162c1ba4033800e 0x2cb41d78500806f 0x10e27a87e48077 0x2d8c5ae83f10055))) (q (q (w 0x9fc0c984570086 0xcc2e88015001e 0x72c3a187e9000e 0x6741f7402b878a) (w 0xfb4033802b0087 0x28c1da402b800e 0xa9423a83ad16ae 0x542928b6316ba)) (q (w 0x1c01985d1016a 0x33b41b28742808b 0x9fc27182a9008a 0x1c01985d1001e) (w 0xfb4033819d0056 0x1c9a015c14d000e 0x19c031802b01da 0x1aac015800707da)))) (q (q (q (w 0x8bc5de402b8056 0x7e35a81c5003e 0x1b2c0a9884706ed 0xedc1f280a104b2) (w 0x2d8c00f83790cd2 0x1741f882a516ba 0x2d400a85250056 0x7e00380330ba2)) (q (w 0x7e00f8b210149 0x1d0a022cb210fd1 0x11400f8b0b17da 0x1d1c09c401f8056) (w 0xfb4033801f103e 0x1c01980b5002a 0x259c1b0401f8056 0xea025c0a51326))) (q (q (w 0xcc05a852507e2 0xac0508007002a 0xac05480a10006 0xec2001c01f001e) (w 0x19c0078233164e 0x2d741f8801f07da 0x2d400a852516c6 0xee00380330ba2)) (q (w 0x199c25986971705 0x5e408084e501be 0xc423803b079a 0x2d8c2fc83f10056) (w 0x1494007801f0096 0xcc2e880b5002a 0x3800e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,7120952165943453384710),(2,102),(3,126),(4,1024085),(5,170161290305785447400738084935358843396116),(7,45),(8,8523841601),(9,3173137234747667398660),(10,96),(11,69826572492807),(12,1062946278813827100),(14,869293694397366330),(15,7583997993),(16,970583378696047932070859333638),(17,869297541882413084),(19,445110439719187925930079762598387242893318),(20,12953460889),(21,7583997976),(22,1581176),(23,1135008271435792412),(24,959372835650084892),(25,983125),(26,1153027617746944028),(27,21103888022369374658255950381848969232),(28,12885942392),(29,34155290692915664332652550),(30,636367678935053049048962375721),(32,79724055724060),(33,105561639616536),(34,1581123),(35,4686036011203013599279),(36,117109331009601),(39,720660612707876892),(41,1040504),(42,2150175604047176297875332883595268),(43,2271870064388726616142316463964166),(45,10847216997278763499560),(46,21103948884453163779499441867626586118),(51,14228119617),(52,1139532215987372060),(55,970583378696047932070993559558),(57,991337),(59,18777576772944821306855459870476582918),(60,3578997139462407987212),(64,105565263495208),(66,4686022493257574703146),(67,117110873784348),(72,116556554960936),(73,16980517057),(81,50583239368723),(87,25995004309842293988433924),(89,117108257234972),(90,100),(100,132504104607788),(115,76472675630912355271278620),(121,76473708666583334899163180),(125,12549718044),(137,83571407069208),(148,140753663172761),(150,4686036006804967399511),(155,990879888884989980),(159,34636696854536),(166,1245208),(170,4685909894469454635033),(173,40047780596144428115949229233591164961),(177,1416263397510136817633414597568765735285047302),(180,14228652116),(191,158470228893074475671022075910),(196,983064),(199,123315045836205289259089986),(201,106113677860892),(204,98959939174428),(226,1765436344710070278),(237,14295670812),(240,572024230268117079),(245,572022031244861531),(247,11812306988),(249,4685941425712683933737),(259,12953518097),(272,97926090784102505085403161),(273,32039855012065095822385156),(282,277313379838514095941922979846),(288,64878166204423),(289,563003285104205849),(290,106114751733804),(304,117110337871900),(305,4353868498393568370719),(307,116561185939540),(326,1837526928123854914),(338,468429892288323589),(340,12483756090),(345,869299193029853228),(357,1416241617112322320978191464731873665345519622),(358,1806001730732261442),(361,572025880072536126),(368,92369244717084),(369,4686022498754461663263),(387,544997684701618214),(405,1751958535203815490),(408,4685981958111478079547),(410,11953868503918762827780),(412,544996034964398150),(417,179226167279687),(418,9297992278597755404328),(420,1638599),(427,16107864176),(431,531481937547092015),(433,53332622581777),(439,4685981958111276752918),(440,1824016129241743426),(458,999917329072070806),(460,1153060609002741940),(468,68726658211932),(470,508960090381066257),(472,262470491963644309505084358662),(482,12953255960),(503,105563317854232),(504,314473344153930992212609875974),(523,572024231006421086),(525,572022030372397118),(532,572023680713318447),(534,131953542955093),(545,139104396091436),(547,436889297707253777),(554,9335119974268372779052),(555,869297543158374444),(556,1139543211641413676),(565,121510733455388),(578,15053020599040051159106),(584,572025879535558743),(588,139104395731097),(591,117110941851676),(611,12886286400),(615,9482761497345134682209),(616,9482761497348355907681),(617,9482743478548578689121),(625,106115422691372),(629,19345137664821423367127046),(635,139104395730988),(642,3837377657284981891077),(651,77380144848943669944066092),(656,7919697927),(666,16107044904),(672,249),(674,11812053036),(692,184665178854596613),(731,25389877308237277976117252),(769,2576128490155725788161253572739078),(802,32039854976030797620887556),(819,14610330273066020192322),(820,1769950938648330244),(826,1842008532686258180),(838,3187015),(845,3350807),(850,38387305919409498479984711),(870,3187007),(871,3219773),(885,3252549),(886,4464598511778985189381),(887,436900842579345425),(901,572025878461554750),(906,72845197015620544632070284),(924,14228332628),(932,139103053717532),(936,3578997148809330630676),(1014,6788973832909150150729),(1028,12953493657),(1032,563003284903239712),(1045,17181605972),(1059,454916894383251476),(1127,16107118697),(1129,508960089374457885),(1133,990909029432852621),(1140,12147957908),(1146,14295670937),(1150,12953575568),(1153,140754468692181),(1162,896286152419237989),(1188,436895897662758932),(1195,968380035106193552),(1200,544992186539212836),(1224,572024229395619902),(1231,58337459990911849834709055),(1235,1139540462392574016),(1236,1482921),(1241,4685981960860727042128),(1249,1324083581831913481),(1254,4685981958111478079550),(1261,328785314464317460),(1267,328785314934104084),(1290,67626139820052),(1291,2292174757820739162940200003551238),(1297,16980344941),(1298,218256145448999),(1301,572025880072405054),(1334,69827377856604),(1378,436871705521192977),(1379,2576128492272046993798200480104454),(1383,1416249784221313715604778705854924835998793734),(1384,572024230469492798),(1388,2576128492272047016320048250077190),(1424,1581237),(1427,4685981960310971211824),(1429,53332421550100),(1451,6174711875),(1457,572022030372134943),(1467,12953542825),(1472,549504031429976083),(1476,4685981960860659884105),(1488,2147688455),(1490,2576145827663652890332513010057222),(1493,84023517447329088113098760),(1501,83015275585544),(1521,477900472245684997228256264279),(1526,12953493525),(1531,436899745752399889),(1540,118211795796121),(1544,572010485164548127),(1545,572010485097168925),(1548,436900847075991615),(1557,572019281996062758),(1561,4686022498754864070703),(1562,572024229798092847),(1566,12953542840),(1574,436899746289295377),(1595,1252047977422446613),(1597,436871705521209361),(1598,572024230804963375),(1612,572025879736918108),(1615,6641512467009475428400),(1625,1482905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2295837 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x13ac0ff8b2700a9 0xb8c01d8ba50c3a 0xeb450a88d30666 0x11d40b780a71292) (w 0xfb403383f10006 0x174405a80150a4a 0x5c01580070066 0x1fa2001c007016a)) (q (w 0x1eaa00bc7ad1352 0x7c00b8003098e 0xe00383ed00ce 0xc00784f70859) (w 0x2413f802e802f 0xae2c58484803f 0x1c00a81e117c6 0x276c01b828c805f))) (q (q (w 0x4c4238b2b158a 0x2e0433a802f17da 0x206c2fc8b63000a 0xa943ff8275187a) (w 0x2314064801f0efa 0x2400180910a5a 0x174405a801507da 0x7e00780070066)) (q (w 0xc00f809306ad 0x244296852107da 0x2d41f680090006 0x7e00380330ba2) (w 0x243ff88090ef9 0x37c25b8012805f 0x5bc053815509c2 0x11d4051802f006f)))) (q (q (q (w 0x244296801f054a 0x541f680090006 0xbe05a80070066 0x193409480370ec1) (w 0xa941ab802f002e 0x14b400f84750146 0xfb400480030122 0x1c01980b5002a)) (q (w 0x2d5c2328458802f 0x3c00b8849108a 0x10c00bc0090006 0x7e00383ed00ce) (w 0x12cc0f0802b00dd 0xa945c086690cea 0x17e42968747000a 0x24400780fb1006))) (q (q (w 0x2d400a80090006 0x5c40f80330ba2 0xae00383ed00ce 0x31ec0e282db1865) (w 0x2e04334802b0026 0x200c2fc8b63000a 0x14b400f82a501f6 0x174405a80150122)) (q (w 0x1c0338747103e 0xfb400180170012 0xfba009c00f0066 0xa943f38cb3006e) (w 0x207c00984750146 0xc048852d002e 0xfb403380090066 0xe00a8007016a))))) (q (q (q (q (w 0x1b5c36780210599 0x29b41d482c90ac6 0x542e8800f016a 0x2d2004c0070bda) (w 0x39a009c0071932 0x4dc46d87490876 0x1d2400781930166 0x13c2358114802f)) (q (w 0x23f41778041026e 0x7e26880c9062a 0x5fc2c58811158d 0x11c5b182d31456) (w 0x1ac020871510a2 0x32418a82cf11fa 0x20340c485dd09a2 0xc00a874b1126))) (q (q (w 0x1c00285d7060a 0x64c22b803504fe 0x2cc00f4021801e 0x9fc22b80210a82) (w 0x5400380350326 0xc5200fc3c5001e 0x17e456882cf0052 0x126400b888f101a)) (q (w 0xc0c9827f09c6 0x7c0a68007001e 0x8c0f74017800a 0x3419a401f848a) (w 0x1b5437584fb09fa 0x1d0a006c003016a 0x16a010c73f0062 0x2f422386ef0d4a)))) (q (q (q (w 0x1ac35d88fd04d2 0x5413e83b106e2 0x8e00385d1002e 0x162c04282a305a5) (w 0x1c2f685d10aaa 0x11dc0114029816a 0xa40238b6308d2 0x1cc007801f0fca)) (q (w 0x1c2e880150f4e 0xb3c0af82b28047 0x1c257841b09c2 0xec2015c015001e) (w 0x29b42b1802b040e 0x2d8c02380290046 0x9f4002801f0fca 0x174405a80210f4e))) (q (q (w 0x3c5908007002a 0x400d8baa803f 0x9409f82de8003 0xb24368800d0d9a) (w 0x3605a852d001e 0x25840da89c31775 0x1fac19a850d072a 0x174429680030d4a)) (q (w 0x12cc3f984ab016a 0x38a010c007002a 0x8401289e7015e 0x1a6437386bb0002) (w 0xc166832b06e2 0x1c00a84b70966 0xb4c101800c8003 0x15542c58029010a)))))) (q (q (q (q (q (w 0x2d400385d10bda 0x2006c01508ee 0x15a010c01509b2 0x3c00d8505027e) (w 0x6e05a80150a5a 0x14b4007854509f5 0xd8c03c4023816a 0x88c012813f0762)) (q (w 0x31f400d803f0046 0xcac34080211456 0xc2348477001a 0x1743fd80c90bda) (w 0x2d43a18305000a 0x5c00a80070ba2 0x2006c00f093e 0x1c2578ac702f2))) (q (q (w 0x56a000c743002a 0x138426f834d0a8e 0x158c023800102c6 0x181c1d480090a9e) (w 0x1743fd80c9001a 0x17741828743000a 0x2d400a81bb0bda 0x127c00385d1002e)) (q (w 0x99c000c01f001e 0x119401e40098006 0x9d4415801701a6 0x255a006c0030fe2) (w 0x6600781fb0032 0x1a6c63d8c771589 0xb8c1d4818f0762 0x542f686070ac6)))) (q (q (q (w 0x6e05a80070ba2 0x6c257899f0835 0x2f8c2a788870032 0x1344064800d0c0e) (w 0x3c3f8882b04ea 0x1ed42ee874b0bda 0x5400080030012 0x600385d1002e)) (q (w 0x4449849f0ffd 0x1162000c02d0006 0x3c04885350e92 0x7f401340098bfe) (w 0x16941a183c3079a 0x184c2a78b891366 0x2d412083070672 0x7ac0078459119e))) (q (q (w 0x1c2e880150b0a 0xd7c5118076801b 0x27341b7840b04c6 0xce4120800d0966) (w 0x233c18280050b0a 0x174405a874908b2 0x3c00a80010012 0x1743fd400d800e)) (q (w 0x343a18019800a 0x3c3a4849f08b2 0x5400380b50002 0x2894333400d802e) (w 0x30ac2c281eb00ee 0x20345b18429000a 0x243da852516ee 0x2d40008305001e))))) (q (q (q (q (w 0x1d2c00a80070ba2 0x1162004c003001a 0x1402e888f00d2 0x2d4006874b0012) (w 0xc00a800f000e 0x60168001002e 0x441d849f0fd1 0x4441a40018006)) (q (w 0x21c0b44009800e 0x111a006c0010006 0xd141304017817a 0x7e02482e08037) (w 0x863d385170fd5 0x2b6401089a90035 0x181427084e7077e 0x44c0bd8241186a))) (q (q (w 0x17440018169001e 0x17b42ee8015099e 0x342aa854f000e 0x156429a80050a26) (w 0x7c0008009016a 0x34000800302d2 0x2fdc30c8338803f 0x90456781630d4a)) (q (w 0x304405a85130ba2 0x1c2a010c015000e 0x8462682cb1832 0x158c2aa85590bda) (w 0x144c120860503e6 0x5400385d1016a 0x240068005003e 0x6c3d3401f8002)))) (q (q (q (w 0x6e001800102d2 0xce4248868d0685 0x88c110858b0dce 0x2d400380150006) (w 0x107400b82348043 0x1c2c3f984ab096e 0x540078991193e 0x1c08980090bda)) (q (w 0x10741a88bba802f 0x12cc30c87f30672 0x2d400380150956 0x180a011c34d0692) (w 0x105c272858b0792 0x6c4d480170046 0x17b461a85d10482 0x841a683491712))) (q (q (w 0x2d428986ed09f6 0x7c536846908ee 0x34089801502f6 0x140008009000e) (w 0x38c04585b6802f 0x8400b80250ea2 0x11dc12086ed09f6 0x44c0bd8a6d08d2)) (q (w 0x5400385d10006 0x3400f80010012 0x5e05a80050a26 0x2cc15d88e90331) (w 0x5a4007800d002e 0x2600080090006 0x1774004874901e5 0x5a400a800f000e))))))) (q (q (q (q (w 0x1fa2004c0030002 0x24001816903b6 0x600380010072 0x2e84609809f0c89) (w 0x3c0b7800b0ad2 0x423d80130006 0x2605a8015000e 0x1f92005c64d0731)) (q (w 0x1e9c15f827d187a 0x360008b210ffe 0x29b41d4838f0011 0x54000847b0486) (w 0x1ffa004c0b5000e 0x2400640139642 0x139a006c3c50026 0x15443098a1708ca))) (q (q (w 0x142c280770a9e 0x14d43f28b630852 0x1e9c0058b77119e 0x2e8400685d11642) (w 0x5bc00380b51826 0x5400783c50002 0x2e840058018802f 0x2d4003800102de)) (q (w 0xf1400b8b21002a 0x24040400d801a 0x269a004c00707de 0x3c41a88310886) (w 0x240c22a40178012 0x5c2cd84d30c1a 0x343f38009106a 0x177400a800f000e)))) (q (q (q (w 0x5a459087f08013 0x72004c0030012 0x23d40008409057e 0x15542b18162801b) (w 0x12cc3f68a6d025a 0x11ec002800d0fe6 0x1c2e880010bda 0x1d0c05a827f002a)) (q (w 0x2454604400d91ea 0x1fca00bc007016a 0x1fec00280170662 0x4c271800b0552) (w 0x9fc00a8007001a 0x16004800f11ea 0x2400288f50fcd 0x140018738800b))) (q (w 0xb1400840038012 0x207a000c0070002 0x14c0008003008a 0xe) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h64 h81 h91 h105 h122 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2295837 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4033 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1139 7),(R Z2165 u105 105),(R u30 Z3167 30)⟩,⟨⟨(R u71 Z366 71),Z4129,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u91 Z1427 91),Z2348,Z3372⟩,⟨Z598,(R u91 Z1597 91),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3666⟩,⟨Z780,(R u101 Z1889 101),Z2808,Z3960⟩⟩,⟨⟨⟨Z159,Z4067,Z159,Z159⟩,Z1194,Z2251,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z444,Z4145,Z444,Z444⟩,(R u30 Z1448 30),Z2372,Z3446⟩,⟨Z679,(R u37 (R u1 Z1672 1) 37),Z2656,Z3757⟩,⟨Z803,(R u101 Z1936 101),Z2869,Z3978⟩⟩,⟨⟨⟨Z287,(R Z4091 u114 114),Z287,Z287⟩,Z1215,Z2267,Z3299⟩,⟨⟨Z497,(R Z4161 u115 115),Z497,Z497⟩,(R u30 Z1514 30),Z2409,Z3521⟩,⟨(R u7 Z714 7),Z1773,(R (R Z2694 u114 114) u115 115),Z3901⟩,⟨Z976,Z2022,Z2910,Z3996⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4113,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),(R u101 Z2317 101),Z3315⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1578 u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨Z759,Z1851,Z2768,(R Z3942 u26 26)⟩,⟨(R (R Z1046 u5 5) u17 17),(R u57 Z2067 57),(R (R Z3099 u122 122) u123 123),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1148 7),Z2170,Z3198⟩,⟨⟨Z386,Z4133,Z386,Z386⟩,Z1431,Z2356,Z3385⟩,⟨(R Z621 u5 5),(R u30 Z1609 30),(R (R Z2615 u49 49) u179 179),Z3690⟩,⟨Z788,Z1905,Z2815,Z3965⟩⟩,⟨⟨⟨Z164,Z4071,Z164,Z164⟩,Z1198,Z2255,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R u30 Z1452 30),Z2377,Z3475⟩,⟨Z689,Z1726,Z2660,Z3816⟩,⟨Z876,(R u101 Z1940 101),(R (R Z2884 u64 64) u184 184),Z3983⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4099,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1221,Z2271,Z3303⟩,⟨⟨(R Z519 u27 27),Z4165,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u30 (R Z1521 u26 26) 30),Z2418,Z3545⟩,⟨(R u7 Z723 7),(R (R (R Z1814 u67 67) u97 97) u115 115),(R u37 Z2703 37),Z3918⟩,⟨(R (R Z992 u28 28) u148 148),Z2029,(R u57 Z2922 57),Z4001⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4117,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2332,Z3319⟩,⟨Z575,Z1582,Z2467,Z3633⟩,⟨Z768,Z1866,Z2776,Z3948⟩,⟨(R u30 Z1091 30),(R u57 Z2080 57),(R Z3103 u123 123),(R Z4020 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1175 71),(R (R Z2194 u44 44) u171 171),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u1 Z396 1),Z4137,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1435,Z2362,Z3413⟩,⟨Z635,Z1642,Z2648,Z3703⟩,⟨Z795,(R u37 Z1909 37),Z2829,Z3970⟩⟩,⟨⟨⟨Z187,Z4075,Z187,Z187⟩,Z1202,Z2259,Z3291⟩,⟨⟨Z478,(R (R Z4153 u114 114) u115 115),Z478,Z478⟩,(R (R (R Z1497 u85 85) u94 94) u125 125),Z2386,Z3496⟩,⟨Z700,Z1730,Z2664,Z3824⟩,⟨(R (R Z885 u17 17) u26 26),(R u37 (R u7 Z1971 7) 37),Z2889,Z3988⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4105,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1225,(R u37 Z2278 37),Z3307⟩,⟨(R (R Z541 u67 67) u73 73),Z1555,Z2433,Z3598⟩,⟨(R u71 Z740 71),Z1822,Z2754,(R Z3927 u114 114)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2034,(R u57 Z3000 57),Z4007⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4121 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2340,Z3324⟩,⟨Z587,(R u91 Z1586 91),Z2484,Z3642⟩,⟨Z772,(R u37 Z1873 37),Z2794,Z3952⟩,⟨(R (R (R Z1124 u82 82) u85 85) u94 94),Z2126,(R u57 Z3111 57),(R Z4025 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4062,Z141,Z141⟩,Z1187,(R (R Z2219 u105 105) u123 123),Z3231⟩,⟨⟨(R u1 Z405 1),(R Z4141 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1439,Z2368,Z3427⟩,⟨(R u30 Z664 30),(R Z1655 u94 94),Z2652,Z3752⟩,⟨Z799,(R Z1931 u166 166),(R (R Z2855 u115 115) u117 117),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z264,Z4082,Z264,Z264⟩,Z1209,Z2263,Z3295⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4157 u114 114),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u30 Z1503 30),Z2394,Z3503⟩,⟨Z705,Z1749,Z2690,Z3868⟩,⟨(R (R Z943 u17 17) u27 27),(R u101 (R u71 Z1997 71) 101),Z2906,Z3992⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4109 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1254 57),(R u37 Z2291 37),Z3311⟩,⟨Z557,Z1563,Z2439,Z3603⟩,⟨(R u71 Z748 71),(R (R Z1843 u44 44) u164 164),Z2764,Z3937⟩,⟨(R Z1022 u82 82),Z2056,(R u57 Z3011 57),(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4125,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u91 Z1423 91),Z2344,Z3351⟩,⟨Z594,(R u91 Z1591 91),Z2560,Z3651⟩,⟨Z776,(R u37 Z1880 37),(R (R Z2802 u114 114) u117 117),Z3956⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57),(R (R Z4029 u26 26) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4050,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1143 7),(R (R Z2166 u105 105) u122 122),(R u30 Z3168 30)⟩,⟨⟨(R u71 Z367 71),Z4130,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 Z1428 91),Z2351,Z3373⟩,⟨Z599,(R u91 Z1598 91),(R (R (R Z2566 u49 49) u58 58) u178 178),Z3668⟩,⟨Z782,(R u101 Z1891 101),Z2810,Z3961⟩⟩,⟨⟨⟨Z160,Z4068,Z160,Z160⟩,Z1195,Z2252,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z447,Z4146,Z447,Z447⟩,(R u30 Z1449 30),Z2373,Z3449⟩,⟨Z680,(R u37 (R u1 Z1677 1) 37),Z2657,Z3810⟩,⟨Z804,(R u101 Z1937 101),(R (R Z2880 u64 64) u184 184),Z3979⟩⟩,⟨⟨⟨Z288,(R Z4093 u115 115),Z288,Z288⟩,Z1217,Z2268,Z3300⟩,⟨⟨Z500,Z4162,Z500,Z500⟩,(R u30 Z1515 30),Z2411,Z3522⟩,⟨(R u7 Z716 7),Z1787,(R (R Z2695 u114 114) u115 115),(R Z3903 u26 26)⟩,⟨Z982,Z2025,Z2911,Z3997⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4114,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3316⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1579 u27 27),(R (R Z2459 u64 64) u176 176),Z3611⟩,⟨Z761,Z1854,Z2770,Z3944⟩,⟨Z1076,(R u57 Z2070 57),(R (R Z3100 u122 122) u123 123),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1149 7),Z2185,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z389 1),(R Z4134 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1432,Z2358,Z3386⟩,⟨(R Z625 u5 5),(R u30 Z1620 30),(R (R Z2616 u49 49) u179 179),Z3691⟩,⟨Z790,(R u37 Z1906 37),Z2817,Z3966⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,Z1199,Z2256,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z458,Z4150,Z458,Z458⟩,(R Z1473 u157 157),Z2382,Z3488⟩,⟨Z691,Z1727,Z2661,Z3820⟩,⟨Z877,(R u101 Z1941 101),(R (R Z2885 u64 64) u184 184),Z3984⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4101,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1222,Z2272,Z3304⟩,⟨⟨(R u91 Z525 91),Z4166,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u30 (R Z1525 u26 26) 30),Z2420,Z3550⟩,⟨(R u7 Z725 7),(R (R (R Z1817 u67 67) u97 97) u115 115),(R u37 Z2716 37),Z3921⟩,⟨(R (R Z994 u28 28) u148 148),Z2030,(R u57 Z2924 57),Z4002⟩⟩,⟨⟨⟨Z334,Z4118,Z334,Z334⟩,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2333,Z3321⟩,⟨Z576,Z1583,Z2471,Z3635⟩,⟨Z769,Z1867,Z2777,Z3949⟩,⟨(R u30 Z1093 30),Z2086,(R Z3104 u122 122),(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4059 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1182,(R (R Z2195 u44 44) u171 171),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4138,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1436,Z2365,Z3417⟩,⟨(R (R Z647 u69 69) u73 73),Z1650,Z2649,Z3742⟩,⟨Z796,(R u37 Z1910 37),Z2830,Z3971⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4076,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1203,Z2260,Z3292⟩,⟨⟨Z479,(R Z4154 u114 114),Z479,Z479⟩,(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),Z2388,Z3498⟩,⟨(R Z701 u94 94),Z1732,Z2665,Z3825⟩,⟨(R (R Z889 u17 17) u26 26),(R u37 (R u7 Z1973 7) 37),Z2892,Z3989⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4106,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1226,(R u37 Z2284 37),Z3308⟩,⟨Z546,Z1556,Z2434,Z3599⟩,⟨(R u71 Z742 71),Z1831,Z2755,Z3931⟩,⟨(R (R Z1018 u82 82) u83 83),Z2051,(R u57 Z3001 57),Z4008⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4122 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2341,Z3325⟩,⟨Z588,Z1588,Z2485,Z3644⟩,⟨Z773,(R u37 Z1874 37),Z2795,Z3953⟩,⟨(R (R Z1125 u82 82) u85 85),Z2135,(R u57 Z3112 57),(R Z4026 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z155,Z4063,Z155,Z155⟩,Z1189,(R (R Z2220 u105 105) u123 123),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R Z410 u137 137),(R Z4142 u115 115),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1440,Z2369,Z3430⟩,⟨(R u30 Z668 30),(R Z1656 u94 94),Z2653,Z3753⟩,⟨Z800,(R u101 Z1933 101),Z2859,(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z267,Z4085,Z267,Z267⟩,Z1210,Z2264,Z3296⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4158 u115 115),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u30 Z1504 30),Z2401,Z3505⟩,⟨(R u7 Z707 7),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2691,Z3895⟩,⟨Z970,(R u101 (R u71 Z1999 71) 101),Z2907,(R Z3993 u114 114)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4110,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1256 u17 17) u26 26) u27 27),(R Z2299 u173 173),Z3312⟩,⟨(R (R Z567 u28 28) u140 140),Z1568,Z2444,Z3604⟩,⟨(R u71 Z749 71),(R (R Z1844 u44 44) u164 164),Z2765,Z3939⟩,⟨Z1025,Z2057,(R u57 Z3013 57),(R Z4012 u115 115)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4126,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1424 91),Z2345,Z3352⟩,⟨Z595,(R u91 Z1592 91),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3661⟩,⟨Z777,(R u37 Z1883 37),(R (R Z2804 u114 114) u117 117),Z3957⟩,⟨Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3123 57),(R Z4030 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4051,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1145 7),(R (R Z2167 u105 105) u122 122),(R u30 Z3178 30)⟩,⟨⟨(R u71 Z368 71),Z4131,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u91 Z1429 91),Z2353,Z3382⟩,⟨Z609,Z1606,(R (R Z2567 u58 58) u178 178),Z3670⟩,⟨Z785,(R u101 Z1895 101),Z2811,(R Z3962 u26 26)⟩⟩,⟨⟨⟨Z161,Z4069,Z161,Z161⟩,Z1196,Z2253,Z3247⟩,⟨⟨Z451,(R Z4147 u114 114),Z451,Z451⟩,(R u30 Z1450 30),Z2374,Z3469⟩,⟨Z683,Z1712,Z2658,Z3811⟩,⟨Z805,(R u101 Z1938 101),(R (R Z2881 u64 64) u184 184),Z3980⟩⟩,⟨⟨⟨Z293,Z4095,Z293,Z293⟩,Z1219,Z2269,Z3301⟩,⟨⟨(R Z514 u27 27),Z4163,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u30 Z1516 30),Z2414,Z3524⟩,⟨(R u7 Z720 7),Z1788,(R (R Z2696 u114 114) u115 115),Z3907⟩,⟨Z989,Z2027,(R u57 Z2919 57),Z3998⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4115,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122),Z2329,Z3317⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u91 Z1580 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨Z764,Z1861,Z2771,Z3945⟩,⟨(R u30 Z1081 30),(R u57 Z2074 57),(R (R Z3101 u122 122) u123 123),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1163 71),(R (R Z2191 u44 44) u171 171),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z4135 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1433,Z2359,Z3388⟩,⟨Z628,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2618 u49 49) u179 179),Z3694⟩,⟨Z791,(R u37 Z1907 37),Z2821,Z3968⟩⟩,⟨⟨⟨Z185,(R Z4073 u114 114),Z185,Z185⟩,Z1200,Z2257,(R Z3262 u123 123)⟩,⟨⟨(R Z461 u26 26),Z4151,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z2383,Z3491⟩,⟨Z696,Z1728,Z2662,Z3821⟩,⟨Z880,Z1958,Z2886,Z3985⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4103,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1223,Z2273,Z3305⟩,⟨⟨(R u91 Z529 91),Z4167,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u30 (R Z1526 u26 26) 30),Z2421,Z3557⟩,⟨(R u71 Z736 71),Z1818,(R (R Z2722 u49 49) u181 181),Z3923⟩,⟨(R (R Z995 u28 28) u148 148),Z2031,(R u57 Z2928 57),Z4003⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4119,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2335,Z3322⟩,⟨Z577,(R u91 Z1584 91),Z2482,Z3639⟩,⟨Z770,Z1868,Z2778,Z3950⟩,⟨(R u30 Z1094 30),Z2117,(R u57 Z3106 57),(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1183,(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨⟨(R u1 Z401 1),Z4139,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1437,Z2366,Z3424⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1653 u94 94),Z2650,Z3743⟩,⟨Z797,(R u37 Z1911 37),Z2832,Z3972⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4077,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1205,Z2261,Z3293⟩,⟨⟨Z482,(R Z4155 u114 114),Z482,Z482⟩,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2389,Z3500⟩,⟨(R Z702 u94 94),Z1734,Z2666,Z3854⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),Z2896,Z3990⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4107,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1227,(R u37 Z2285 37),Z3309⟩,⟨Z547,Z1557,Z2435,Z3601⟩,⟨(R u71 Z745 71),(R (R Z1839 u44 44) u164 164),Z2758,Z3933⟩,⟨(R (R Z1020 u82 82) u83 83),Z2054,(R u57 Z3002 57),Z4009⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4123 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1421 91),Z2342,Z3327⟩,⟨Z591,Z1589,Z2486,Z3645⟩,⟨Z774,(R u37 Z1875 37),Z2799,(R Z3954 u114 114)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3116 57),(R Z4027 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z156,Z4064,Z156,Z156⟩,Z1191,(R (R Z2222 u105 105) u123 123),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,Z1446,Z2370,Z3443⟩,⟨(R u30 Z671 30),(R Z1658 u94 94),Z2654,Z3754⟩,⟨Z801,(R u101 Z1934 101),Z2862,Z3976⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4087,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1212,Z2265,Z3297⟩,⟨⟨Z493,(R Z4159 u115 115),Z493,Z493⟩,(R u30 Z1509 30),Z2404,Z3506⟩,⟨(R u7 Z710 7),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2692,Z3897⟩,⟨Z971,(R u101 (R u71 Z2000 71) 101),Z2908,(R Z3994 u115 115)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4111,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1335 u82 82) u89 89) u94 94),(R u101 Z2304 101),Z3313⟩,⟨(R (R Z568 u44 44) u140 140),Z1569,Z2450,Z3606⟩,⟨(R u71 Z751 71),Z1845,Z2766,Z3940⟩,⟨Z1032,Z2060,Z3052,Z4013⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4127,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z1425 91),Z2346,Z3353⟩,⟨Z596,Z1594,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3663⟩,⟨Z778,(R u37 Z1885 37),Z2806,Z3958⟩,⟨(R u7 Z1135 7),Z2158,(R u57 Z3124 57),(R Z4031 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1146 7),(R (R Z2168 u105 105) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z369 71),Z4132,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u91 Z1430 91),Z2354,Z3384⟩,⟨Z618,(R u30 Z1608 30),Z2613,Z3689⟩,⟨Z787,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2813,Z3964⟩⟩,⟨⟨⟨Z163,Z4070,Z163,Z163⟩,Z1197,Z2254,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z453,(R Z4148 u115 115),Z453,Z453⟩,(R u30 Z1451 30),Z2375,Z3470⟩,⟨Z685,Z1724,Z2659,Z3814⟩,⟨Z809,(R u101 Z1939 101),(R Z2882 u184 184),(R Z3981 u26 26)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4097,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1220,Z2270,Z3302⟩,⟨⟨(R Z518 u27 27),Z4164,(R Z518 u27 27),(R Z518 u27 27)⟩,(R u30 Z1520 30),Z2415,Z3525⟩,⟨(R u7 Z722 7),Z1791,(R (R Z2697 u114 114) u115 115),Z3909⟩,⟨(R (R Z991 u28 28) u148 148),Z2028,(R u57 Z2921 57),(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4116,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u91 Z1373 91),Z2330,Z3318⟩,⟨Z573,Z1581,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨Z765,Z1865,Z2772,Z3946⟩,⟨(R u30 Z1087 30),(R u57 Z2076 57),(R (R Z3102 u122 122) u123 123),(R Z4019 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4057,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u71 Z1165 71),(R (R Z2193 u44 44) u171 171),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z395 1),Z4136,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1434,Z2361,Z3390⟩,⟨Z629,Z1641,Z2647,Z3696⟩,⟨Z794,(R u37 Z1908 37),Z2824,Z3969⟩⟩,⟨⟨⟨Z186,(R Z4074 u115 115),Z186,Z186⟩,Z1201,Z2258,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z465 u26 26),Z4152,(R Z465 u26 26),(R Z465 u26 26)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2385,Z3495⟩,⟨(R Z699 u94 94),Z1729,Z2663,Z3823⟩,⟨Z883,(R u37 (R u7 Z1962 7) 37),Z2887,Z3987⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1224,Z2276,Z3306⟩,⟨(R u91 Z538 91),Z1553,Z2432,Z3559⟩,⟨(R u71 Z739 71),Z1819,Z2753,Z3925⟩,⟨(R (R Z996 u28 28) u148 148),Z2033,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4005⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4120 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2336,Z3323⟩,⟨Z581,(R u91 Z1585 91),Z2483,Z3641⟩,⟨Z771,Z1869,Z2793,Z3951⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),Z2122,(R u57 Z3110 57),(R Z4024 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4061,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1184,(R Z2218 u105 105),Z3225⟩,⟨⟨(R u1 Z402 1),Z4140,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1438,Z2367,Z3425⟩,⟨Z652,(R Z1654 u94 94),Z2651,Z3746⟩,⟨Z798,(R u37 Z1913 37),Z2841,Z3973⟩⟩,⟨⟨⟨Z247,Z4078,Z247,Z247⟩,Z1206,Z2262,Z3294⟩,⟨⟨Z485,(R Z4156 u114 114),Z485,Z485⟩,(R u30 Z1502 30),Z2392,Z3501⟩,⟨(R Z704 u94 94),Z1735,Z2667,Z3866⟩,⟨(R (R Z938 u17 17) u27 27),(R u101 (R u71 Z1988 71) 101),Z2903,Z3991⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4108 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1228,(R u37 Z2290 37),Z3310⟩,⟨Z551,Z1562,Z2437,Z3602⟩,⟨(R u71 Z746 71),(R (R Z1842 u44 44) u164 164),Z2760,Z3935⟩,⟨(R Z1021 u83 83),Z2055,(R u57 Z3010 57),Z4010⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4124,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1422 91),Z2343,Z3328⟩,⟨Z593,(R u91 Z1590 91),Z2487,Z3647⟩,⟨Z775,(R u37 Z1879 37),(R (R Z2800 u114 114) u117 117),(R Z3955 u115 115)⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3117 57),(R (R Z4028 u26 26) u114 114)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4065,Z158,Z158⟩,Z1193,Z2250,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨Z441,Z4144,Z441,Z441⟩,Z1447,Z2371,Z3445⟩,⟨(R Z674 u142 142),(R u37 (R u1 Z1666 1) 37),Z2655,Z3756⟩,⟨Z802,(R u101 Z1935 101),Z2863,Z3977⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4089,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1213,Z2266,Z3298⟩,⟨⟨Z494,(R Z4160 u115 115),Z494,Z494⟩,(R u30 Z1510 30),Z2408,Z3519⟩,⟨(R u7 Z713 7),Z1765,Z2693,Z3899⟩,⟨Z973,Z2011,Z2909,Z3995⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4112,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),(R u101 Z2311 101),Z3314⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1574 u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3609⟩,⟨Z758,Z1848,Z2767,Z3941⟩,⟨(R (R Z1044 u5 5) u17 17),Z2061,Z3095,Z4014⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4128,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 Z1426 91),Z2347,Z3359⟩,⟨Z597,Z1595,(R (R Z2564 u49 49) u178 178),Z3665⟩,⟨Z779,(R u37 (R Z1888 u5 5) 37),Z2807,Z3959⟩,⟨(R u7 Z1137 7),(R (R Z2164 u105 105) u122 122),Z3158,(R Z4032 u26 26)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
