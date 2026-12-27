import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2295216 : Store4 := (node (node (node (node (node (lf 548883) (lf 4362559517) (lf 66527500755017) (lf 3490145)) (node (lf 46730922074117) (lf 110514274869385) (lf 8892402629997261095088) (lf 14227767303)) (node (lf 10671579287) (lf 120960776315028) (lf 141304358969585) (lf 116559775957036)) (node (lf 15839109260) (lf 139103322218701) (lf 3375413) (lf 1695844))) (node (node (lf 40134926016521) (lf 11658900736126495326236) (lf 136904835670185) (lf 3391851)) (node (lf 14429659287) (lf 14631420108) (lf 2039929) (lf 116558433779736)) (node (lf 53328528744465) (lf 136903762043093) (lf 3293443) (lf 123157785346106)) (node (lf 62126769446959) (lf 69825364418591) (lf 3473729) (lf 136353669906516))) (node (node (lf 9961593105864873607174) (lf 4362477601) (lf 139104396091565) (lf 3424627)) (node (lf 6789122479188201341064) (lf 778319) (lf 8389615723) (lf 13892812828)) (node (lf 24741763391493) (lf 136904298930329) (lf 3260687) (lf 16107044928)) (node (lf 132503030833297) (lf 12986944728738600452128) (lf 3244363) (lf 835684))) (node (node (lf 11879456905) (lf 1630279) (lf 110621361574202983892762670) (lf 3539325)) (node (lf 6241361941) (lf 132505178546321) (lf 69826975096895) (lf 13892911144)) (node (lf 10920940892388331929636) (lf 51133398294557) (lf 3244321) (lf 116561655005256)) (node (lf 1556630) (lf 13134568226422339960868) (lf 3424599) (lf 1556630)))) (node (node (node (lf 4630585349) (lf 1024059) (lf 62129454227529) (lf 3391845)) (node (lf 117108525703317) (lf 7969930299079227113608) (lf 974931) (lf 16643981319)) (node (lf 14966579351) (lf 12618104422856248672326) (lf 141304224686305) (lf 11543560236)) (node (lf 4228259887) (lf 121510330736797) (lf 3506485) (lf 16107823216))) (node (node (lf 79791760605864921497911300) (lf 69823350956063) (lf 8255299691) (lf 3285391)) (node (lf 13745439023113) (lf 6241755205) (lf 206716307161192) (lf 10201382936)) (node (lf 87046200935750735069642768) (lf 123709622509721) (lf 3449251) (lf 136351925076026)) (node (lf 62125695672337) (lf 140202833862871) (lf 3178821) (lf 14362116182))) (node (node (lf 113261375897744) (lf 680003) (lf 138554371571884) (lf 3424633)) (node (lf 7969822190145161576584) (lf 1827023) (lf 8255266875) (lf 10469802012)) (node (lf 55528088969221) (lf 6376104027) (lf 3211543) (lf 13422362691)) (node (lf 417811) (lf 123710025113761) (lf 3211601) (lf 17046683748))) (node (node (lf 1543675923) (lf 98531217821735768159698950) (lf 62129856913457) (lf 3441023)) (node (lf 990879889489084564) (lf 6107619411) (lf 14093884496544902398014) (lf 11275108392)) (node (lf 101166882300040) (lf 68725987057741) (lf 3326247) (lf 13422608456)) (node (lf 136901614182553) (lf 61029808136231) (lf 3359067) (lf 136901614182553)))) (node (node (node (lf 188423) (lf 1024065) (lf 57731139051561) (lf 3539301)) (node (lf 1237015) (lf 647245) (lf 679987) (lf 92369177608216)) (node (lf 53328528793625) (lf 122610110881943) (lf 1157564759124345056) (lf 139649520484396)) (node (lf 7449468967) (lf 1826911) (lf 3309885) (lf 16913129596))) (node (node (lf 92369178460297) (lf 12819325103) (lf 68726792478821) (lf 3408241)) (node (lf 1261025489527685128) (lf 15906513101) (lf 141303956054201) (lf 139648178307096)) (node (lf 123705863954585) (lf 123709622493385) (lf 3178761) (lf 13422362688)) (node (lf 62126769446929) (lf 9371954918371161129118) (lf 3342663) (lf 138552827412566))) (node (node (lf 5435957257) (lf 55531042054213) (lf 62129856929839) (lf 3539321)) (node (lf 102815008792731) (lf 62128917192781) (lf 141304224653533) (lf 138548935098396)) (node (lf 1324083581899038726) (lf 14832853147) (lf 3375385) (lf 15033172035)) (node (lf 3422855189) (lf 9445746397716005126304) (lf 3375445) (lf 17046683750))) (node (node (lf 1220629) (lf 44535120453701) (lf 13577312605488510992464) (lf 10200743943)) (node (lf 4228128799) (lf 46734814781461) (lf 140754603065566) (lf 138549740404776)) (node (lf 1044936280432255112) (lf 123709890978005) (lf 3457321) (lf 139651399532616)) (node (lf 8254873627) (lf 1908841) (lf 3211615) (lf 8254873627)))) (node (node (node (lf 22541666164741) (lf 368669) (lf 66527500509225) (lf 3457383)) (node (lf 47830836371475) (lf 12175328519692063703106) (lf 8121147479) (lf 10201096216)) (node (lf 53328528777241) (lf 118761685827734) (lf 3195139) (lf 12482895930)) (node (lf 1450033) (lf 69825498701911) (lf 3350935) (lf 123159530176596))) (node (node (lf 253969) (lf 17114325151) (lf 62129722662957) (lf 3506545)) (node (lf 119307280507029) (lf 15906480269) (lf 136904768684216) (lf 10469507100)) (node (lf 123705863905425) (lf 119311307448473) (lf 3326217) (lf 14362001472)) (node (lf 132503030849709) (lf 53332690051105) (lf 3457353) (lf 131956428636256))) (node (node (lf 9731940489) (lf 97926681079912863791333380) (lf 69826438324271) (lf 3416479)) (node (lf 119859250970779) (lf 101553310987325458780586000) (lf 140754468831452) (lf 11274813480)) (node (lf 22542605918217) (lf 53332555817045) (lf 3490073) (lf 16643981379)) (node (lf 12752191638) (lf 57731139018789) (lf 3490133) (lf 138555109113976))) (node (node (lf 5704425491) (lf 12101532530700077023300) (lf 13577312604388730732592) (lf 12482723847)) (node (lf 6375858207) (lf 1531270608053633044) (lf 140203706269886) (lf 11543273516)) (node (lf 1417261) (lf 121510733455517) (lf 3178801) (lf 14362992726)) (node (lf 1532058) (lf 57731273498665) (lf 3375457) (lf 1532058))))) (node (node (node (node (lf 1161964988953313284) (lf 8389140539) (lf 66527500754985) (lf 3514795)) (node (lf 5704458261) (lf 114912455614601) (lf 9445818464106941382832) (lf 14362001415)) (node (lf 12819095707) (lf 118761551593620) (lf 141304358969569) (lf 117659287601196)) (node (lf 129754184654988) (lf 123709890863261) (lf 3391797) (lf 835663))) (node (node (lf 40134926082057) (lf 1564735) (lf 136355549880520) (lf 3178861)) (node (lf 14429708439) (lf 5436448837) (lf 206716307161192) (lf 117657945423896)) (node (lf 53330676293657) (lf 119311441764505) (lf 3326211) (lf 12483067962)) (node (lf 35737416605737) (lf 105784551419033653416149022) (lf 3506497) (lf 138552693194836))) (node (node (lf 1433745) (lf 1441187619047604256) (lf 132507057627309) (lf 3252619)) (node (lf 7969714099905612644488) (lf 909391) (lf 8523833451) (lf 116558702215196)) (node (lf 55528357437477) (lf 136903761928345) (lf 3293455) (lf 16643981376)) (node (lf 132503030800529) (lf 1585320401457250336) (lf 3260747) (lf 16107044964))) (node (node (lf 11879587985) (lf 56630687899719) (lf 131957436039342) (lf 3359103)) (node (lf 86322065875085) (lf 5839167571) (lf 69826438225983) (lf 116559507521576)) (node (lf 10920940888539839889416) (lf 53332555767885) (lf 3326241) (lf 117661166649416)) (node (lf 12416524441) (lf 1603338648727093284) (lf 3473751) (lf 12416524441)))) (node (node (node (lf 4630683653) (lf 8389091357) (lf 62129454227497) (lf 3424613)) (node (lf 10470228117) (lf 8560262138234951729288) (lf 974899) (lf 16912449543)) (node (lf 14966841503) (lf 12618104422856248672278) (lf 141303956250849) (lf 131952938975276)) (node (lf 7449485359) (lf 139103053717661) (lf 3522869) (lf 16643981391))) (node (node (lf 92919001391241) (lf 69823216705583) (lf 13355992209000642732074) (lf 3309935)) (node (lf 10330320810210796666888) (lf 7315497029) (lf 25233924200) (lf 131951596797976)) (node (lf 87046201075363972919820304) (lf 136903762043081) (lf 3482023) (lf 138550948364346)) (node (lf 35737416572945) (lf 140202699612375) (lf 3227973) (lf 14362132566))) (node (node (lf 1187857) (lf 1613893) (lf 1957999) (lf 3449251)) (node (lf 7969822190145161560200) (lf 1958095) (lf 8255135803) (lf 10469818396)) (node (lf 6778363941) (lf 8255168603) (lf 3227927) (lf 1695811)) (node (lf 3959840787) (lf 141302345441441) (lf 3244369) (lf 16107044966))) (node (node (lf 1812111379) (lf 13826064583) (lf 62129856716849) (lf 3473791)) (node (lf 990879889489084556) (lf 5839151123) (lf 14093884496544365527102) (lf 11275124776)) (node (lf 127555698294953) (lf 53332555702301) (lf 3375401) (lf 131954818023496)) (node (lf 136351858360472) (lf 13208400242012188368966) (lf 3473755) (lf 136351858360472)))) (node (node (node (lf 319495) (lf 4362444829) (lf 66528037642313) (lf 3359079)) (node (lf 17044108140563) (lf 630851) (lf 1666398940255895602) (lf 94568200896536)) (node (lf 53330676293663) (lf 122060287959238) (lf 1157564758855909600) (lf 12482773050)) (node (lf 7449600047) (lf 53332690034775) (lf 3326269) (lf 17046683727))) (node (node (lf 109961364504713) (lf 12819325087) (lf 59930565189677) (lf 3441009)) (node (lf 1261025489527668744) (lf 14832738501) (lf 140754200363224) (lf 92369446043676)) (node (lf 88521223381137) (lf 136904298930389) (lf 3211529) (lf 647232)) (node (lf 91880723694654925561987088) (lf 9371954918370892693662) (lf 3375433) (lf 139652339056726))) (node (node (lf 3288604689) (lf 55531042086981) (lf 69826572574823) (lf 3187075)) (node (lf 120407194837147) (lf 62128917192777) (lf 140754468831452) (lf 139648446742556)) (node (lf 1324114368627269638) (lf 14967070875) (lf 3408153) (lf 819267)) (node (lf 303125) (lf 9445746397715736690848) (lf 3391829) (lf 136355548954736))) (node (node (lf 1677893651) (lf 40136939708425) (lf 13577312605488510992432) (lf 10469212167)) (node (lf 6375612447) (lf 51132995510293) (lf 140754603065534) (lf 139649252048936)) (node (lf 1044936280432255112) (lf 139103322218715) (lf 3522857) (lf 14227767375)) (node (lf 1556667) (lf 62129454243941) (lf 3244383) (lf 1556667)))) (node (node (node (lf 40133852209157) (lf 1024045) (lf 136905372803273) (lf 3506535)) (node (lf 10256524826167014998022) (lf 1695949) (lf 8523800679) (lf 109961363914776)) (node (lf 53328528777233) (lf 122060220711062) (lf 3227907) (lf 13893058618)) (node (lf 62125695688749) (lf 53332690001951) (lf 3375425) (lf 14227898452))) (node (node (lf 253959) (lf 1144019321196232862) (lf 110016824881924623630434348) (lf 3539313)) (node (lf 119307280507017) (lf 1695823) (lf 1153058409375531192) (lf 10469531676)) (node (lf 1008894837821505680) (lf 136903762026649) (lf 3162383) (lf 15033172032)) (node (lf 132503030849705) (lf 53332689952801) (lf 3490121) (lf 136354475212896))) (node (node (lf 10805715085) (lf 117111747322053) (lf 69826438291503) (lf 3441021)) (node (lf 1286173) (lf 101553901283135817486237712) (lf 16980476124) (lf 11274838056)) (node (lf 26940786647049) (lf 68725987057755) (lf 3522841) (lf 16912449603)) (node (lf 1556664) (lf 59930162274341) (lf 3539285) (lf 139654620758136))) (node (node (lf 1946361877) (lf 12101532526851584983048) (lf 132507192107241) (lf 524295)) (node (lf 10805829783) (lf 1531274456545656852) (lf 141304359002361) (lf 109962706092076)) (node (lf 11812577420) (lf 139103053766813) (lf 3211569) (lf 15033172047)) (node (lf 12752216218) (lf 66528037642343) (lf 3408225) (lf 12752216218))))) (node (node (node (node (lf 1409359877) (lf 483373) (lf 57731273269289) (lf 3539297)) (node (lf 5704491029) (lf 128106595147913) (lf 9445818463007429755056) (lf 15033171975)) (node (lf 14966579355) (lf 120960574849172) (lf 141304224751857) (lf 123156845821996)) (node (lf 1433647) (lf 139103322218653) (lf 3424565) (lf 1695846))) (node (node (lf 79790579942186610048679940) (lf 69823350956091) (lf 131957033337000) (lf 3162479)) (node (lf 117658348617879) (lf 6241787981) (lf 206716307161192) (lf 123155503644696)) (node (lf 53330676293649) (lf 123709622509769) (lf 3350935) (lf 12483084346)) (node (lf 62125695672361) (lf 105785658223678075989245982) (lf 3522881) (lf 139652204838996))) (node (node (lf 1695889) (lf 565315) (lf 139104127393965) (lf 3375481)) (node (lf 7969822190145161576596) (lf 1712335) (lf 8523833435) (lf 117658213859356)) (node (lf 2751766533) (lf 9150593986187843240136) (lf 3326223) (lf 16912449600)) (node (lf 1080961229026328720) (lf 1585320401323032608) (lf 3342667) (lf 16643981412))) (node (node (lf 14027202705) (lf 98530627489893313900199942) (lf 1974385) (lf 3383707)) (node (lf 121506572230805) (lf 6107603027) (lf 14093884496544902529118) (lf 117659019165736)) (node (lf 10920940892388331929608) (lf 68725987057749) (lf 3211559) (lf 123158724870216)) (node (lf 16711622825) (lf 1603340847750348836) (lf 3490135) (lf 16711622825)))) (node (node (node (lf 4630814725) (lf 532525) (lf 66527500738633) (lf 3457381)) (node (lf 14228324501) (lf 8560262142083443769480) (lf 1007699) (lf 17046683655)) (node (lf 1318945) (lf 12618104419007622332438) (lf 1157564759124410608) (lf 136350985551916)) (node (lf 4228243499) (lf 139103053652125) (lf 3244349) (lf 16644694136))) (node (node (lf 110511187435657) (lf 69823216705567) (lf 1941613) (lf 3342703)) (node (lf 1261025489527685140) (lf 7315628109) (lf 141303956185305) (lf 136349643374616)) (node (lf 88521357631641) (lf 119311441666201) (lf 3514795) (lf 139650460008506)) (node (lf 62126769446953) (lf 140202699612319) (lf 3211591) (lf 131955757547606))) (node (node (lf 2214731785) (lf 46734412161093) (lf 62129856929895) (lf 3473785)) (node (lf 50029859676187) (lf 1712209) (lf 2072701) (lf 131951865233436)) (node (lf 6778298373) (lf 104576584825608357357961242) (lf 3277079) (lf 14227767363)) (node (lf 417829) (lf 9445746397716005191888) (lf 3260753) (lf 16643981414))) (node (node (lf 1812127763) (lf 14362984647) (lf 62129722499121) (lf 3506559)) (node (lf 990879889489035404) (lf 1744981) (lf 14093884494345342271550) (lf 131952670539816)) (node (lf 127555161366664) (lf 105181121531399715726917660) (lf 3408169) (lf 136352864600136)) (node (lf 1531963) (lf 13208400242012188368934) (lf 3178845) (lf 1531963)))) (node (node (node (lf 581639) (lf 8389140525) (lf 66528037642281) (lf 3408231)) (node (lf 47830433718291) (lf 876621) (lf 8523817079) (lf 102264782405656)) (node (lf 18143888220177) (lf 999917878962077846) (lf 3162371) (lf 12482797626)) (node (lf 12819243183) (lf 69825498701915) (lf 3277119) (lf 17047347326))) (node (node (lf 95118293082253) (lf 17114325179) (lf 68727060930661) (lf 3457393)) (node (lf 84122774184073) (lf 15906480325) (lf 140754200363192) (lf 94568469331996)) (node (lf 123705863938201) (lf 123709622493337) (lf 3227913) (lf 1695808)) (node (lf 91882494582086001678942224) (lf 1843297) (lf 3408201) (lf 15033204832))) (node (node (lf 5436088337) (lf 55531042021381) (lf 69826572574767) (lf 3219847)) (node (lf 120409073885339) (lf 53331750363153) (lf 17181941996) (lf 94569274638376)) (node (lf 1384489) (lf 122060556427418) (lf 3424537) (lf 835651)) (node (lf 169328146415636) (lf 9445746396616225063072) (lf 3424597) (lf 138554572243056))) (node (node (lf 46730922074131) (lf 44535120453641) (lf 13577312605488510795824) (lf 11274616839)) (node (lf 4228112407) (lf 1531274456545771588) (lf 140754602934462) (lf 102266124582956)) (node (lf 58827831894059) (lf 123709890977949) (lf 3244331) (lf 14228774996)) (node (lf 12752216218) (lf 66527500755045) (lf 3277151) (lf 12752216218)))) (node (node (node (lf 22541666230281) (lf 1024029) (lf 136905372803241) (lf 3539303)) (node (lf 10256777031044682629126) (lf 1794253) (lf 8523800663) (lf 10201194520)) (node (lf 53330676293661) (lf 123709622509781) (lf 3252619) (lf 116560715481146)) (node (lf 35737416622121) (lf 69825498701855) (lf 3408193) (lf 14227914836))) (node (node (lf 385031) (lf 4362592305) (lf 110016824868412175078228012) (lf 3359091)) (node (lf 119309428007061) (lf 663631) (lf 1153058409375531192) (lf 109961632350236)) (node (lf 1008894837821472912) (lf 136904298930377) (lf 3211535) (lf 819264)) (node (lf 97318390276241) (lf 1585320401457348688) (lf 3162443) (lf 138553498501216))) (node (node (lf 11879456909) (lf 13691846853) (lf 110620845065368920025317422) (lf 3473789)) (node (lf 2214830101) (lf 132506252353737) (lf 2089087) (lf 109962437656616)) (node (lf 57727112224777) (lf 53332555816989) (lf 3195163) (lf 13422420040)) (node (lf 12752191638) (lf 1603340847951945796) (lf 3359063) (lf 139654889193596))) (node (node (lf 46731190542357) (lf 12101532530700077023240) (lf 141303419347177) (lf 13422362631)) (node (lf 12819112095) (lf 120960776315076) (lf 141304359002353) (lf 11543371820)) (node (lf 15839133869) (lf 139103322218709) (lf 3244337) (lf 15034081376)) (node (lf 532539) (lf 62129454243913) (lf 3440993) (lf 532539))))) (node (node (node (node (lf 2483101701) (lf 483357) (lf 66528037642341) (lf 3375461)) (node (lf 5704425477) (lf 8560262142083443769540) (lf 1007735) (lf 835591)) (node (lf 12819095703) (lf 1761367) (lf 141304224751841) (lf 11543543852)) (node (lf 3288719399) (lf 139103053717709) (lf 3473717) (lf 16107044943))) (node (node (lf 79791760533807327459983364) (lf 69823350956079) (lf 7449976939) (lf 3211631)) (node (lf 1253401) (lf 7315529805) (lf 25233924214) (lf 10201366552)) (node (lf 87045020344130017658339344) (lf 136904298930391) (lf 3416479) (lf 131953878499386)) (node (lf 62126769446957) (lf 140202833862875) (lf 3547567) (lf 123159664394326))) (node (node (lf 1695903) (lf 581699) (lf 131957301805228) (lf 3408249)) (node (lf 7969822186296669536392) (lf 1695943) (lf 8523833403) (lf 123155772080156)) (node (lf 6778331173) (lf 1794139) (lf 3358995) (lf 17046683712)) (node (lf 483379) (lf 141302345490649) (lf 3178833) (lf 16912449636))) (node (node (lf 7674638256168252833928) (lf 98531217785703672605851654) (lf 62129856946257) (lf 3408255)) (node (lf 121506572230797) (lf 5704933395) (lf 14093884496544902529086) (lf 123156577386536)) (node (lf 10920940892388331913224) (lf 53332555767837) (lf 3227943) (lf 13422592072)) (node (lf 16711622809) (lf 13134568226422339960868) (lf 3539287) (lf 16711622809)))) (node (node (node (lf 73735) (lf 532509) (lf 66527500738601) (lf 3506533)) (node (lf 14228357269) (lf 8560262142083443753096) (lf 1007667) (lf 85772107743256)) (node (lf 35736342749209) (lf 12618104422856248573974) (lf 1157564759124410592) (lf 138550008840236)) (node (lf 4228243495) (lf 9298167940976811344076) (lf 3277117) (lf 16912449615))) (node (node (lf 110512261243017) (lf 11732417495893935505438) (lf 62129722712165) (lf 3375473)) (node (lf 1261021641035644936) (lf 14027432133) (lf 141303956185273) (lf 138548666662936)) (node (lf 123705863954589) (lf 136903762043033) (lf 3547567) (lf 548928)) (node (lf 62125695639569) (lf 8265145767599913156766) (lf 3227975) (lf 136353804124246))) (node (node (lf 3288473609) (lf 55530505183301) (lf 69826572574827) (lf 3506553)) (node (lf 10404224882845128286226) (lf 53331750395977) (lf 1711436586065690716) (lf 136349911810076)) (node (lf 56628003282983) (lf 14967087323) (lf 3326231) (lf 14362001475)) (node (lf 417813) (lf 8302034753247350751392) (lf 3342673) (lf 16912449638))) (node (node (lf 82814444134824463330082835) (lf 1646665) (lf 62129454063665) (lf 3539327)) (node (lf 2214846487) (lf 51132995625029) (lf 141304358756543) (lf 136350717116456)) (node (lf 127555698237576) (lf 105181121517887267174711324) (lf 3424553) (lf 138551887888456)) (node (lf 4228341803) (lf 13208400238713586106406) (lf 3277149) (lf 4228341803)))) (node (node (node (lf 1122313) (lf 8389140509) (lf 62129453998121) (lf 3424615)) (node (lf 47830836387863) (lf 876635) (lf 8121147495) (lf 10201071640)) (node (lf 35736342732825) (lf 122060287959190) (lf 3187075) (lf 109963645616186)) (node (lf 16040583343) (lf 53332690034719) (lf 3326271) (lf 117661971955796))) (node (node (lf 112711552966797) (lf 17114325167) (lf 62129722662989) (lf 3482023)) (node (lf 101715094462613) (lf 15906611405) (lf 140754200232120) (lf 102265050841116)) (node (lf 123705863938193) (lf 136903762026697) (lf 3260681) (lf 14227767360)) (node (lf 97318524526761) (lf 53332690051153) (lf 3424585) (lf 15033221216))) (node (node (lf 5436219409) (lf 97926090784102505085681668) (lf 69826438324327) (lf 3375485)) (node (lf 119857371906203) (lf 62128917192721) (lf 17181941980) (lf 102265856147496)) (node (lf 26940786663461) (lf 1810525) (lf 3473689) (lf 16107044931)) (node (lf 12819308695) (lf 59930430971973) (lf 3473749) (lf 139654083887216))) (node (node (lf 46731190509587) (lf 44535120437257) (lf 13577312605488242360368) (lf 11543085063)) (node (lf 6375596055) (lf 1531274456545771540) (lf 1153061708313116862) (lf 11543248940)) (node (lf 1342104577880981547) (lf 139103053766869) (lf 3309867) (lf 14362001487)) (node (lf 12752216218) (lf 57731273498697) (lf 3318163) (lf 12752216218)))) (node (node (node (lf 40133852274697) (lf 8388976669) (lf 132506789159081) (lf 3359083)) (node (lf 10671562903) (lf 1794255) (lf 7986798679) (lf 13892780056)) (node (lf 35736342700049) (lf 119311441764553) (lf 3285391) (lf 117660227125306)) (node (lf 62125695688745) (lf 69825364451415) (lf 3440961) (lf 131955623329876))) (node (node (lf 385055) (lf 4362592289) (lf 139104396091597) (lf 3391859)) (node (lf 119309428072601) (lf 647239) (lf 8523849851) (lf 10469629980)) (node (lf 3020234789) (lf 123709622395033) (lf 3244303) (lf 835648)) (node (lf 132503030833321) (lf 1585320401457348640) (lf 3195211) (lf 139653010145376))) (node (node (lf 10805715081) (lf 14228750533) (lf 110621361578709332567638062) (lf 3506557)) (node (lf 6241394717) (lf 123709085524113) (lf 69827243532351) (lf 11274936360)) (node (lf 57727649128457) (lf 68725718605909) (lf 3178785) (lf 13893173320)) (node (lf 1507478) (lf 1603340847951945764) (lf 3408215) (lf 1507478))) (node (node (lf 1677893637) (lf 12101532530700077006856) (lf 141303419347121) (lf 1695751)) (node (lf 14966595743) (lf 990910679573102740) (lf 141304359002337) (lf 13892943916)) (node (lf 129754184654988) (lf 123709890928797) (lf 3309873) (lf 819279)) (node (lf 4362559533) (lf 62129454243881) (lf 3473761) (lf 4362559533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7e20383f50f95 0x1f7c3e083fb0f85 0xb441b583c48fbf 0xdec1c682a086d7) (w 0x1c7412882f48fc3 0x15e23f1c7170e46 0x160a2bcc53b0ca6 0x196432347e58cb2)) (q (w 0x161629485848fcf 0xa6428d86430b81 0xe0415047e98006 0x19642e947eb86e6) (w 0x169629785a48fdb 0x146a3f7c6370c19 0x14f228dc0030a3a 0xc02085190caa))) (q (q (w 0x1fc6325859e8a3b 0x107425a47f38c92 0x1fde33286128feb 0x12da3fcc02b02d1) (w 0x1ff60f387fb8676 0xbe2296c52d0bb1 0xd403345d98496 0x104292854480cf)) (q (w 0x60a3ffc5b10a8b 0x194c2984801806a 0x200e02080290a76 0x162231ec63d0925) (w 0x19642a948058a5a 0x162a404c583100f 0xdd4150458b8a5e 0x10b426a43758706)))) (q (q (q (w 0x178632585e09017 0x203e185880d8cd2 0x11ca408c38b09b5 0x1fdc322481388a6) (w 0x205e3258648902b 0x76a40cc09103b9 0x2440ef481b8446 0x207e3328662903b)) (q (w 0x20861b3811d077d 0x18ba30bc64b0c2d 0x19642fd4823903e 0x209e19d84b8904b) (w 0x168c300c6030c01 0x20ae1c584d69053 0x76c0ef81070149 0x20be32a85be905b))) (q (q (w 0x20c602082990a7a 0x12da419c6650c5d 0x41406b48358642 0x20e640f85f8906f) (w 0x20ee1a1832d0f5d 0x1292305c64b0c15 0xce43d0483d87f6 0x141c25e483f8686)) (q (w 0x210e1fa84a49083 0x191a25ec3430979 0x6fc3a048458fda 0x20942e948478dee) (w 0x1572424c3c5104b 0xd9c17d455d8caa 0x1fce3f982429097 0xbe2426c407094a))))) (q (q (q (q (w 0x14a42fe484f85c6 0xabc12f4529878a 0x1352145c28d0516 0x108425c42af8882) (w 0x1822429c34310a3 0x215e31888558cb2 0xa323f3c7e70c11 0x12242cc2c5058e)) (q (w 0x175a07ec19501fa 0xf8a42dc60d0c6e 0x6dc0b4485d87ea 0x21862c581d490bf) (w 0x12e2431c1e303bd 0x18dc32e4865866e 0x21a6295864c90cf 0x134a435c60d094a))) (q (q (w 0xd04420486d8882 0x21be0f284b89083 0xacc2694871866e 0x21d612f8873856a) (w 0x121243bc1bf02e5 0x134a0dfc1bf0882 0x21ee216887986ae 0x1c3a43ec20d0e19)) (q (w 0x77243fc20d0422 0x8443574881846a 0x221627d84b29107 0x184a443c80505f1) (w 0xd941e248339066 0x8340fe86f49113 0x223611181d89117 0xcfc1ea488f8486)))) (q (q (q (w 0x22461c2813505ba 0x135a449c38b0601 0x106c2594895870a 0x7a421084bc912f) (w 0x226611881d8897b 0x122047c2ed011d 0xe64274489b836e 0x149629285c4913b)) (q (w 0x224a44fc23303b9 0x174c17c48a18112 0x13ec26b48a38a4e 0x229e06a81f8914b) (w 0x10b426948a98542 0x22b611881f29157 0x22be0fc80d10092 0x11e2458c5bf0531))) (q (q (w 0x11040be48b390ae 0x22d6229847082fb 0x22de068823303e9 0x192c2ea48b98092) (w 0x22ee0a387c48bab 0x129c20684950f91 0x123c27448bd8956 0x121c27548bf8916)) (q (w 0x14413c448789da 0xb8c18544eb84f6 0x4141a983b089db 0x13c02682429183) (w 0x7d41a984f89187 0x6c416b8478918b 0x232632a8518918f 0x232e2298399090d)))))) (q (q (q (q (q (w 0x145e28b85bd0531 0x9642de86530b51 0x233624a84a48b7b 0x1b2a467c43f0541) (w 0x1b22468c4a5092e 0x234646886cb07ea 0x129a469c1bb0091 0x18a42ca48d5892a)) (q (w 0xd4406b48d78a82 0x177633285dc91b3 0x77a46dc3770609 0x180c2ac48dd8142) (w 0x12ac056864f0ab3 0x238601b818291bf 0x147e14c851f0b85 0x1f420a0c14102cd))) (q (q (w 0xae407645c3892e 0x239604182f891c7 0x464473c0230165 0x23ae19784b691d3) (w 0xbea476c0a103b9 0x94442748ef84a2 0x23ce21c83de91e3 0x21447ac36711dd)) (q (w 0x23e609180ac91ef 0x23ee128840907cd 0x174a47ec0a10631 0x18dc2ab4807900e) (w 0x23ba47fc0b30ae2 0x18241f148499092 0x17062e082988c13 0x12241f1885b05f1)))) (q (q (q (w 0x182429386470952 0x182616983c48a4f 0x9fc12187f10b6d 0x15ba480c2d30246) (w 0x1fc60b382430fe2 0xbda2b7c64b0add 0x126417184a9108a 0x240e3f383de908b)) (q (w 0x14ac2b849058946 0x15c643485708a57 0x1fea434c0370301 0x98c1f547fb83d2) (w 0x14f629e8040920f 0x1552297c52f0ab5 0x219c30645558c96 0x15e4020455b87ba))) (q (q (w 0xc9c25b45798366 0x75424882f68c1b 0x160e2c185d310cf 0xbda484c25107b9) (w 0xcf425d490b891a 0xd9417b490d8836 0x244622687e8921f 0x94417c885b07b9)) (q (w 0x20c059491385c6 0x12ac2948648922b 0x88c0f0452985a6 0x246616a827c922f) (w 0x136a48dc37706a9 0x102c0b3491d885a 0x106c288491f828e 0x171414c4921896e))))) (q (q (q (q (w 0x248e10887468b8b 0xbda492c38b0609 0xbc1474805900a 0x14d2493c3430842) (w 0x101c25145358c86 0x16aa495c4991253 0x145400145ab8c86 0x4cc07645158ca6)) (q (w 0x12fc274492d806a 0xba41c98308925f 0x24ce1c883169263 0x105425249358122) (w 0x24e6171830c926f 0x1cf40a5840707bd 0xb2c16284829277 0x24f62ee86448907))) (q (q (w 0x8e611b82390091 0x24fe36e84030ed1 0x24fc20c84010dd5 0x52c09f86e8927f) (w 0x170e24a85c29283 0x121624282b70541 0x1cf24a1c2e305ed 0xbc41f1494587ea)) (q (w 0x19e170806685e3 0x1c8439683990e3d 0xa6c14f838e85c3 0xd461a881f4928f) (w 0x15024a4c1470e0d 0x235c02045418c52 0x252e28b85a891af 0x1c922dec5bd0531)))) (q (q (q (w 0x194c2af494d88a6 0x104093855f8a76 0x157e2af8040929f 0x149614c85250ac5) (w 0x20c22b1c2f105e9 0x12a21cfc3a1073e 0x8d40f94951881a 0x2556104871292a7)) (q (w 0x2004024495792a6 0xe3a4acc2310466 0x251c4ac835111c2 0x133c21684cd05da) (w 0x129c324864b0cb6 0x255c3a384bf092a 0x6e445c435186ae 0xbb44a383510382))) (q (q (w 0x5ea1a8c741099a 0xd444aa438f806a 0x133c21a873c86a3 0x129c324864b0cb6) (w 0x125425f835106ae 0x20f21a8c9530e8e 0xd444aa48b9892e 0x122440281d486a3)) (q (w 0x196432384a70916 0x1c8a2c1c0830b06 0x51c3534805828e 0x1cd41ba48e18d22) (w 0x1054466435186a2 0x251e050831486eb 0x184e332861307d5 0x7824abc1e303b5))))))) (q (q (q (q (q (q (w 0x87435c49598142 0x1baa1a8c35112b7 0xd3c27a495d87f6 0x25861c8831292bf) (w 0xd4610d83510ded 0x189a4b1c81f0c89 0xa6422e85bf0caa 0x19e01680668b7f)) (q (w 0x1220fbc0d503ed 0x18f20dcc1c10372 0x10b40c0463d8cca 0xd94487848d099e) (w 0xe3c02445d38ba6 0x7cc1c7c2310466 0x76a487c95b0e6a 0x18f42c049658462))) (q (q (w 0x243e487895492cf 0xe441e885d30e75 0x1964331865b125e 0x192432386650c96) (w 0x1b6403889370c8a 0x1740de806501da 0x12424a87410a1a 0x8d411987470372)) (q (w 0x1cd41a884a1099a 0x255448781950446 0x1764aa81f312b6 0x1cd410488af0e25) (w 0x176487805d00c6 0x256a032c06301f9 0xe4427c405d80ba 0xd4628c800281fb)))) (q (q (q (w 0xe8c14c882f0be1 0x146646b822e8533 0x139423980f9035e 0x174e2738473033e) (w 0x15222f8c1450a35 0x102324c0031192 0x51c36445418a82 0x20be22983ec8cc7)) (q (w 0x2362460c2c91181 0xb241d940e581ca 0xebe16483ae8767 0x118a1d8c2c90761) (w 0x142c48644638596 0x235e11a84f89193 0xb6204ec0110139 0x5413242d9857a))) (q (q (w 0x99e00a826684cb 0x92134c01504d1 0x3c0134025801e 0xa60078028804f) (w 0xe8a12bc24504ad 0xb041d243a38582 0x11861618460874b 0x96222ec2c308b9)) (q (w 0xaf416d4259848a 0x117e161845e85b7 0x54204dc0110135 0x4c0a941518026) (w 0x24361fa83de82a7 0x129a421c4971085 0x3c401490f8932 0x14a620985289007))))) (q (q (q (q (w 0x12122dfc2c30b7d 0x148c00144838906 0xe2908002890b 0x102290c53f0081) (w 0x150c02045238a76 0x1be2a3806e8083 0xd3229dc5e90699 0x1884215434d8bd6)) (q (w 0x10ae30f842a8a7f 0x124a2a1c63f0925 0x199403744938c82 0x14ee332853a80df) (w 0x16e2215c6650855 0x18dc30c45478c6e 0x17a631b86348b73 0x17922ddc6030b75))) (q (q (w 0x196429f45e58c06 0x150e32c85428a7f 0x124a2dbc64b0b6d 0x169c2b944938c96) (w 0x169e32986248ae7 0xd42291c6530a45 0x195445843518caa 0x16be32185ae8bd7)) (q (w 0x159a2a5c6430a95 0x18a429b45678c86 0x173631485cc8a6f 0x102001c5f70005) (w 0x166429c40418bee 0x153e2cc854e8a73 0x164a2b4c5990ad1 0x16642cb45938b32)))) (q (q (q (w 0x12162cc84848b2f 0x99a132c24704c9 0x91c1344267848e 0x99615f826484d3) (w 0x9a2133c2bf04cd 0xb1c1354269857e 0x9b6163826c84d7 0xc122ccc6630d65)) (q (w 0x146a2fbc2b7056a 0x6f40b446038392 0x27c11880490056 0x226a30cc1df03b6) (w 0x50c479461f837a 0xafc3ff82688c43 0x18a60a183de8c4b 0x18d613f82f30789))) (q (q (w 0x8c20b82d311ce 0x18da31fc1230c6f 0x20c231bc5b70c02 0x105c480464185a2) (w 0x12ca321c023035a 0xd8c1e2464b8656 0x195619587308ca7 0xbda32cc4fb0e8d)) (q (w 0x233c385466385ce 0x105c0b346658dfe 0x484059489b8046 0xe7441848b1803a) (w 0x16dc33448f3872a 0x104412883e29203 0x126c22984e6925f 0x227624e889c926f)))))) (q (q (q (q (q (w 0x13b24adc44f0bd5 0x19b42f28969903a 0xd641b185c492d7 0x1394406830892db) (w 0x22ae45583de92df 0x167c2db85550c7d 0x24da31fc5a30c02 0x131c44e4971898e)) (q (w 0x1f41b382f692e7 0x25de300863892eb 0x28e05183b10625 0x18da4bcc85708e5) (w 0x18ec31986390a5e 0x154231bc2d308ee 0xb8c47c830b0bba 0x48c31f824292f7))) (q (q (w 0x45c363463f835a 0x10b4314497d8246 0x131c112889c92ff 0x260e42a85b49303) (w 0x171a4c2c85507c5 0xf7a4c3c2db0a2e 0x23fc48f498987f2 0x89c114852091ff)) (q (w 0x26361ce809c9317 0x7541f585b90b0d 0x263e2d7860304ca 0x2ba051c0a30631) (w 0x25224c8c011001e 0x25428e4949827e 0x7f4393451d812e 0x265639a82a09327)))) (q (q (q (w 0x23924cbc09103c1 0x162c29681d50922 0x26661f186110c1e 0x1c724a5c94b04ad) (w 0x1fbc455499b83fa 0x208c23948ab8b0e 0x267e24e87ae933b 0x18a24d0c44109b5)) (q (w 0x6440a949a38816 0x269e11684e8934b 0x26a6227842f08e5 0x26ae23b83bb090d) (w 0x26b6172835905ed 0x121a4d7c42f07bd 0x26ce1e189b188d6 0x26d6229849b09c9))) (q (q (w 0x21224dbc1fd0e89 0x88c273484985a6 0x25dc23b49b983b6 0x24be0a3892e92ef) (w 0x13a24ddc22512e1 0x10dc2e049bd844a 0x27062498668937f 0x270e33585b907d5)) (q (w 0x17aa4e2c6e10541 0xb9c31e49c784a6 0x271c1f149c986a2 0x115427349c7935e) (w 0x256a4e5c4c70456 0x256e23c847305a2 0x20603a808106a1 0x2736263839d134d))))) (q (q (q (q (w 0x273e16182c109c9 0x4aa4e4c9c90a79 0x3cc274412b8abe 0xaa412c455f81e2) (w 0xd4417382f705f2 0x2746291853d0b52 0x269e26380f7134d 0xb9c4e9c6490139)) (q (w 0xe5429d49d585c6 0x27229dc2e506b2 0xd2417b49d78732 0x3dc056434985ca) (w 0x269c05649d9821e 0x1d024d3c4c70abe 0xbe24edc74709fa 0xbda4eec249048a))) (q (q (w 0xaa41b649df81be 0xe8c171884f05ee 0x148c2a085ed0bea 0x17bc1b645ed8692) (w 0xaa417c49e18a3e 0xd8c1de42a985ee 0x96442749e385a2 0xaf416083c293cb)) (q (w 0xe001859093cf 0x64c0b083db08e5 0x12aa2c8c19f031e 0x1fce20a81ad0fe6) (w 0x172c1ef85ab04b1 0xa9415182fa93d3 0x27b616d83c493d7 0x27be008800f0161)))) (q (q (q (w 0x17024f8c359077d 0xd4428d853d08a2 0x278615489e093e7 0x150a1a4c34905ee) (w 0x14f20e5c1cb05ce 0x256e23c895b05ae 0x2ca4fac11b0789 0xf7a4fbc01d023e)) (q (w 0x6b437b49f9828e 0x51c0ea49fb834a 0x13b24fec73d038e 0x11043e149ff8932) (w 0x11143c482a09403 0x4540594a038882 0x10fc3a04115803a 0x1dd41504a05932a))) (q (q (w 0x28263c882a0940f 0x1214173807505f1 0x10dc21783db0b8a 0x1d404988de9417) (w 0x11462288472941b 0x59a507c19102c9 0x502508c0190292 0xd4429941418032)) (q (w 0x285622683ea9427 0xbd22ecc0710bb1 0xef250bc249048a 0x139a50cc2bd0582) (w 0x172416d4a1b889e 0x9540a483e28b93 0x99250ec8550293 0x17042d788310742)))))))) (q (q (q (q (q (q (q (w 0x11460cf84508743 0x287e0c8818b02c1 0x288607780f7077d 0xbe2511c96309d1) (w 0x175417d4a2585ce 0x4844444a278cb6 0x289c267488985ae 0x20c17b4a2786ca)) (q (w 0x208e41184769453 0x142c16e833d07a9 0x28ae19384b287ab 0x28b624e839909c9) (w 0x11e2517c44b07d5 0xbac3f44a318bd2 0x10cc3144a3385d2 0x28de12e82fc946b))) (q (q (w 0xefa51cc7ff04c9 0x156430080ad126a 0x244648883ea926b 0x99451dc3510b59) (w 0x10bc3f449119222 0x53c51c4a3d886e 0x266251cc3ed07d6 0x16bc2e04999828e)) (q (w 0x83c3a24a3f84ca 0x221e44381d49483 0x290e12185b90b41 0x9e2522c24b0511) (w 0x1fdc2a383eb08ce 0x244c42785d10bae 0x213e128849f04c6 0x142c259841b04d5)))) (q (q (q (w 0x70e0e188d29227 0x221e0038009110d 0x2392469c14d03a9 0x1f943f681d5001a) (w 0x1fc44380b30aa6 0x291e1908312910f 0x13c2524c5e90b41 0x21cc12e4a2f945e)) (q (w 0xc04159825c90e7 0x29362a385fe9497 0x135a527c4fb096d 0x294e1be8a518a0e) (w 0x114c39684fb09e5 0x18fc31b82230896 0x18de1ff81ad0246 0xca31fc1190159))) (q (q (w 0x5ac0b7833700c2 0x141c5154a558972 0x90c27183c294af 0x17a42cf85fd08ee) (w 0x105c05985570aaa 0x48c0d6802305a6 0x296e0f286d694b3 0x1faa4ccc0831331)) (q (w 0xbd23f5ca510e36 0x29461ee885b90b6 0x12ca52ec19708c5 0xdec1504a5f8666) (w 0x298e19d869494c3 0xc1104a658e3a 0x299e0a383e28007 0x19a4184848d1459))))) (q (q (q (q (w 0xfac30d86170bca 0x9ec0ac83ee8c37 0x21542a385b907c6 0x2b20acc5df0bc6) (w 0xd5c26b4a699032 0xfaa536c94314d7 0x48c12148339066 0x29c63f682f694df)) (q (w 0x2982539c40b0e45 0x29d638d84d7088a 0x11da53bc43908e5 0x90a53cc2d3082e) (w 0x29d426a48299052 0x1c4c107888b0d6e 0x29ee405890894eb 0x22720acc3f702b1))) (q (q (w 0x262253ec30b091a 0x1ec4744989828e 0x29fe20d864a91d3 0x1902540c6130c0d) (w 0x9841f5464185ae 0x1392541c72507e2 0xddc1804a85898a 0x232c13189c2950f)) (q (w 0x1cb422987210e3e 0x2a260cc81689387 0x9fc23b8a8b802e 0x19b433585bb0bd2) (w 0x2a3e30181d4951b 0x247c1f180171489 0x1c9424d8a83028e 0x11dc53c82cd0e2e)))) (q (q (q (w 0x21542dc85e9129a 0x19bc333866b0ae6 0x28e2522c1ad07e2 0x6b416b83bb1486) (w 0x28e409282429487 0x18bc31d87f70b4a 0x1c9424d8a4308ee 0xfc433c871904de)) (q (w 0x2a0e1ce8399035a 0x324130801704f9 0x1a5408680a1062a 0x16942db8a6f0486) (w 0xb4c53c863b0c66 0xe441708a830e2e 0xfc43968721090e 0x1314418427d835a))) (q (q (w 0x29144a6827c862b 0x1fac25c872d0e42 0x29d4282872709f6 0x1f8a13ec7230e26) (w 0x12341c883b9148e 0x1fb449b84870486 0x18ec318881f0b4a 0xb4c22984770c5e)) (q (w 0x215c1ee47e38e2e 0xb4c21b824f116a 0x121c26188f2948b 0xbf253cc453126e) (w 0x9441de871d06ae 0x10bc54688f30496 0x19ac30085e908e2 0x6845228a790cda)))))) (q (q (q (q (q (w 0xb4c4e187e30362 0x1c5c39184530936 0x1b5c210872504d6 0x19e438a871904fa) (w 0xfc439687270e42 0x1fac38985050972 0xf0a13eca7509f6 0xb5c09281b112ee)) (q (w 0x9f640d827c8fc7 0x2ca4bbc42f137d 0x14bc2db86010c6a 0x18d631d86330c72) (w 0x18d431dc94d08ed 0xb4c09181b1003e 0xf1452682788c6b 0x18944798363049a))) (q (q (w 0xe642298455089e 0x90a312c2d3073a 0x16ca4dfc2270342 0x270e13c83eb0fee) (w 0x18cc23b819902d5 0x6640b94a458b6e 0x1fdc3178477149b 0x9fc00b815107da)) (q (w 0x26fc2908567148a 0x48c33c87190b42 0x291636b849b05a6 0x9fc23b80171499) (w 0x1b5c52285470bd2 0xb4c1ce87250c6e 0x48c25686350c4a 0x1c74389832f0d2a)))) (q (q (q (w 0xb8419587170642 0x1c9c27d872d04fa 0x1fac3908a750a0a 0x189638c87150cf2) (w 0x189431ac2510e45 0xcac19087170e3a 0x9f43f584fb05c2 0x1314516462594ea)) (q (w 0xc84217871f1062 0xaac31a871d0e46 0x19e438a871904fe 0x245438e463788e2) (w 0x1c5c1a183370d2a 0x1b5c0b880170c6e 0x11dc1148199035a 0x17e440f87e3090e))) (q (q (w 0x17a42fe85b70a5e 0x18142d289bf0bfe 0xb8c18445b78786 0x1c7c38e849d0c6f) (w 0x16da3f1c32b066e 0x115424345b7929a 0x16c42d785451316 0xc5626183148a8b)) (q (w 0x114c4658a2d044e 0x13b404b854504ce 0x1c642ee881f0fc6 0xb4416b86790e2a) (w 0xcdc38e83430d2a 0x1c5c195871f093a 0x130c4184a4585a6 0x114c4658a2d0452))))) (q (q (q (q (w 0x19e438a871912d6 0x25c3ff496b893a 0x1c643f184ed04ce 0x1c741a186950cf2) (w 0xcac38f849d066e 0x113c4b747ff8e2e 0x151441882670986 0x26c41214545893a)) (q (w 0x178433485450452 0xefc1ac896b0ffe 0x29142cd85f9137e 0xcdc38f871d05c6) (w 0xb5c16887170656 0x1c5438c85b705a6 0x1401245458cf2 0x18d40d6827f05f2))) (q (q (w 0x1fb42dd85e908ee 0x28b4333866d0cd6 0xb8c16984c3089e 0x13b403680ce800b) (w 0xef42fc85dd0a76 0x1b624e84c506b2 0x9344f1882505e9 0x208c24340cf86c6)) (q (w 0x93611384550342 0x1574002806d0bd5 0x934290853d0a6a 0x1c7416982e3019e) (w 0xcbc19d87170e3e 0x47409286950686 0x18942a281130246 0x1c8433c87150e32)))) (q (q (q (w 0x141427d872d0e4e 0x9f425687eb0e26 0x292423a400594ea 0x1024391406d8486) (w 0x29d428287270a8b 0xb5c290455d800a 0x18042d789bf0786 0x19bc33682670b4a)) (q (w 0x130c2278a2d12de 0x19041e145b7893a 0x17742d285f9137e 0x16bc13387e30bce) (w 0x1c5438c85b70b82 0xd0c34a81230cf2 0x1c74195871f05c6 0x26fa2dbc717066e))) (q (q (w 0x1c6452286410b36 0x10f22f3c6790e2a 0x14f40d88475041a 0x17fc2d285e9137e) (w 0x188c2f383c30c0a 0x1c5438c85170bd6 0x10f622981230cf2 0xf0c048846f111d)) (q (w 0x16942f2860109da 0x130c516866f0cda 0x16dc22983f3087a 0xb8438e8123093a) (w 0xcac19b86950e3e 0x13342ae87170686 0x13ec39687270e42 0x1fac3898a750a0a))))))) (q (q (q (q (q (q (w 0x27c221ec00504fa 0xcdc34a871d0246 0x291438b85f90686 0x28b223ac39505a6) (w 0x1576262881f129a 0xef4091835914c9 0x151438b45b78786 0x1c7c2f3c32b0a8b)) (q (w 0x11d42db85f90aba 0x1cb43938721072a 0x1fac389850509f6 0x11d60028a7504fa) (w 0x1c5c1a180830d29 0x1c7c17180cf0552 0x141439387210bce 0x1453a827d0fd6))) (q (q (w 0x1512067c5fb0fda 0x1c9c067871d066e 0x1453a827d0a0a 0x1c740918a62819f) (w 0x1c4c06789e30786 0x141439382d104fa 0x33e3f5872114ea 0x1c9c06785e705c1)) (q (w 0x9f43f5850509f6 0x90a067c00514ea 0x207c2d2848708d2 0x90a234c5f90c0a) (w 0xf0c2378a450b36 0x8a41ce811308d2 0x1423a80cf087a 0x1c4c3f5872104fa)))) (q (q (q (w 0x13ec39685050e4e 0x203c243400594ea 0x76c0ef82230122 0x9f648f8722819f) (w 0x155405981d302cd 0x17a431d443d8ade 0xa3416683c30bfe 0x1c8a234c7270e42)) (q (w 0x164076807111fe 0xefc1ab803100be 0x11a400b843d0bfa 0x79436b820f0d6e) (w 0x1c8434a81230e4e 0x10f40d68a5a887b 0xab41de443d8e4e 0x1314418895b0c82))) (q (q (w 0x44c0928455089e 0x19a41218487113a 0xab62cf85fd0c66 0x141438981e70879) (w 0xb8400284b1095e 0x29d427d872d0fd6 0x11a61c5891c887b 0x10f638b826d0879)) (q (w 0x11ac32084c309cd 0x11d652d800488df 0x121c23b839d1485 0x17a439284530936) (w 0x29bc2cd85a1103e 0x19e438c81e70d2a 0x13ec39687eb0e42 0x11d40d68307000a))))) (q (q (q (q (w 0x29d42828727087a 0xb5c51c45458e26 0x9f22aec49b08a6 0x19e438c8a39003a) (w 0x1a5411481ad060e 0x114c30b800503ce 0x1c9424d85050e4e 0x11d438985450ade)) (q (w 0x29d427d872d087a 0x146c039898e84fb 0x15cc40281670032 0xb5c2ae85210c3a) (w 0x1c64229849b08ee 0x8a418386790e2a 0x1a5413e8633044e 0x13ec396854503ce))) (q (q (w 0x6b400287eb0e42 0x1414393843d08ea 0x9f6392871314ea 0x29d42828a730e4d) (w 0x9f60028a5b04fa 0x1ec38e88930d6d 0x1a5452c80710106 0x1c840f281e70dae)) (q (w 0x1413e84b10e5a 0x29d427d85050e4e 0xf0a002c7eb0e26 0x21cc17e427d85a6) (w 0x92c1ee443d86fa 0x10a6214863c88eb 0x1439582110e25 0x151627781da800b)))) (q (q (q (w 0x241a2aec41b0971 0x23f22dbc49d08a6 0x9ac18c45e784d6 0x18761f9882e8bff) (w 0x126c312c45307d5 0x1a404d463587e6 0x1fae19588508fc7 0x20c23ffca710bf5)) (q (w 0xff445a480f859e 0x113c418482385a6 0x1084432482588aa 0x21ce1258304905f) (w 0x223e11382291061 0x58247fc1c906a1 0x2662483c40b028e 0x10d44fc494d84a2))) (q (q (w 0x25be19b889692d7 0x28ba3fac1e50fe9 0xe4c418498f8722 0x43406043938736) (w 0x28be3f682f49363 0x260c13c4a438c2a 0x140425a498387ba 0x24dc229899c948b)) (q (w 0x293642a83dc933b 0x20e41df4a5b8cce 0xd3c241483989d2 0x17c03083d507a6) (w 0x142c16e828d0062 0x98c187428d867a 0xf5620e8a4487a7 0x9aa241c3f31339)))))) (q (q (q (q (q (w 0xc841804a458842 0x299619084b894c7 0x2432538c2d31005 0x15940a84a7390d6) (w 0x34c1aa4a7586a2 0x125c20184a49507 0x14402683c2951b 0x13c02884789523)) (q (w 0x2a4e2038722809f 0x1ca439183f50e49 0x2a4c3944a95800a 0x1c6c3f04a97800a) (w 0x2a6e24b87249533 0x2a761c6843f09b5 0x12a21f3c14707cd 0x2a6e00287291536))) (q (q (w 0xfb20dfc509037d 0x148254fc18b030e 0xaac12b4aa18ace 0x31a551c3e307be) (w 0x32207dc0cb01f6 0x149a552c1e3013e 0xe541de4aa784a2 0x10e40a583de9553)) (q (w 0x2e605c81de9557 0x1c4a556c2d30779 0xd5c1e24aaf841e 0xd741ca83be9563) (w 0x2ad624589049567 0xf6c50582e505f1 0x72403981d4956f 0x2144224ab9828e)))) (q (q (q (w 0x233e3c688ce9577 0x2af618e837d146d 0x98c24e83990c35 0x2afe36082a08c37) (w 0x5ba520c21d1481 0x2532560c16b00c2 0x2234274494d8822 0x1fc00d80b29587)) (q (w 0x22419c82fe8037 0x40608080a4958b 0x10aa473c12311cd 0xa1a563c64108d6) (w 0xa6c16282c704be 0x2b261f983ec850f 0x2b2e16582c909e1 0xefa30ec49b0c39))) (q (q (w 0xfcc1ef47ff8ffe 0x2b3e1ce84e8959b 0x12d2568c4351599 0x14143a24ad389f6) (w 0x69c3834ad58e82 0x69c3844ad78e7a 0x69c3804ad98e7e 0x114c0674adb8e6e)) (q (w 0x1c4256ec49f0732 0x2b7256fc70f09f6 0x69c3814ae185c6 0x14143cf4ae38e72) (w 0x13ec3eb4ae58f46 0x8d40ed4ae78faa 0x12fc21a848295d3 0x4741b387fe8907))))) (q (q (q (q (w 0x89c22d84e68fff 0x2b040e24aeb8936 0x292c18141c582d6 0x20ce41984709497) (w 0x77a576c07d109d 0xcc0b843118622 0x77c08381da95df 0xce019816e820f)) (q (w 0xe6444e848d0611 0x2bce16a83c295e3 0x1ac457ac49b0d51 0xb5409283c495ef) (w 0xce560803285ab 0x23d2560c3f707dd 0x114c30d48f580fa 0xd3c51b4af987fa))) (q (q (w 0x9ac52380a3053a 0x10e45664afb8642 0x29c4164afd8296 0x2c0642b88b495ff) (w 0x23ba581c43915fa 0x11b45634b0586ae 0x1d9c57c87a8958f 0x2c263ca82a0960f)) (q (w 0x2c2e16983fd04f1 0x16d2586c65909ad 0x1c40634a2f945e 0x9ec17c8091002e) (w 0x17742dd852d061a 0x9441f186070c1e 0xc3613182e307ee 0xbd2587c505055d)))) (q (q (q (w 0xb9c4884b1186ae 0x14394491185ca 0x2c4e3c682a08e53 0xa8258ac71b0541) (w 0x28043834b178dfe 0x199650186649403 0x255229dc4c50a75 0xfdc4844b198422)) (q (w 0xa3620d828c9637 0x18622dbc3f30b6d 0x444ea461983c6 0x213e1fe884e93ab) (w 0x25aa519c2491465 0xfcc576496b87fe 0x23ce16088f295db 0x14721cfc2c1073d))) (q (q (w 0xb041c9451d8022 0x190615e86408727 0x2bc2412c2c31049 0x127c1864af1893a) (w 0x16462058590861b 0xe824f9c2c313e5 0xb041a443a18582 0x33e24e80ce8693)) (q (w 0x2b1a2f6c2c10bd9 0x27744e84ac7857a 0x174e4e785d293a3 0xab24e7c2450fd1) (w 0x9244ea42ad8732 0xe8612383a093ab 0x11ba1a4c9dd0691 0x3541aa446f857a))))))))) (q (q (q (q (q (q (q (q (w 0x2c7e2218a08963b 0x5b22ffc8970bfd 0x22fc3ee405f80be 0x7543de823f0752) (w 0xe4401188e70156 0x2ae33585870aae 0xc04159834f1411 0x5b618980710606)) (q (w 0xd3c50483890115 0xf8c125830305fa 0x51c0b680ab0fde 0x1abc4a687a30626) (w 0xfc42ff80910f8e 0x1bc420d826b0ede 0x79c3a284b3083a 0x1abc4a687a3106a))) (q (q (w 0x106c3b785ff0142 0x12cc3e3841d0de2 0x139c22783488157 0xace4a687c682db) (w 0x21921a4c86b0c51 0xf5c0b345578836 0x13b417a80a907b6 0x219a054c2e31286)) (q (w 0x17fe2c583d78fda 0x18aa432c6510c8e 0x64c272462b8082 0x354075489789d2) (w 0x218643086509643 0x25e2591c40d1211 0x15c444d4b2588a6 0xef22b8c4150956)))) (q (q (q (w 0x13141ca84e508ce 0x6bc0cf88f288cf 0x1d603a8662833f 0x20c4698ab703a9) (w 0x2ade55a81d4835f 0x2c9e3768af90de5 0x1cea010c0211231 0x135a48cc7470a06)) (q (w 0x13ec594c4d5056e 0x96c1c482fc9657 0x1f0c208876a965b 0x102c20b87668823) (w 0xad443444118822 0xe24150441784ba 0x229c20b82fd10d3 0x1bb41f986ea882f))) (q (q (w 0x102c3e54b2f8dd2 0xffc3e14b3187f2 0x2cbe5978b310f82 0x229c20b8b2d0541) (w 0x1b9459386ea9663 0xa82593c6e70dba 0xe2c26d8b33888a 0x2be439f4b35914e)) (q (w 0x1d043988747166f 0x84439c4b398e76 0x40c0244b3b8f62 0x229c01b82a0967b) (w 0x2cfe0918882806f 0x21a6453886901d5 0x119420884090dd1 0x2cfe59f82429683))))) (q (q (q (q (w 0x1ef25a1c3211661 0x12fc44e4b458422 0x1dbc47386ae968f 0x167c2aa82110de2) (w 0xa825a4cb45167e 0x2ce45a480710bee 0x2cd445389531676 0x6f40cc82231686)) (q (w 0x40c0dc81950092 0xe3c01b806510d2 0x1f5c5a387d4871f 0xdc1c781808bef) (w 0x1b9c0d687b8871f 0xe3e1c781f29677 0x40c01b81b902f5 0x105a5a1c1f303f2))) (q (q (w 0x105a1c7c38f0676 0xa221c7c38f0666 0x120c375441784da 0x2d2637486ed0de6) (w 0x2cc21bfc37f079d 0x1b62598c38f066e 0x1cf25a5c6f10422 0x199c0d6885515a2)) (q (w 0x267625f8937133a 0x1f6c3e687d30fb2 0x26764ce892295a3 0x26745a6c2110e7d) (w 0x1f0c53987ca969f 0x2b325a7c5c3169e 0x1f543e387cf10d6 0x2d2c56885c3169e)))) (q (q (q (w 0x170e1118235165e 0x51c3e382110e79 0x2cf4434486b9696 0x5ec0de8065032a) (w 0x21ac2e14869806e 0x2cc45a18181085a 0x170e4348037166a 0x7ca434c61f02f5)) (q (w 0x22dc43445c38b86 0x19243f1486b8de2 0x2b4601b81808c93 0x2cc60c08b33163d) (w 0x167c31989ab0485 0x285c03c83509357 0x2cf60f388dc966b 0x18d44da826112c1))) (q (q (w 0x7ca4b0c7f7103e 0x204c3ee4b438446 0x182c31987cf12a6 0x1f54205814707be) (w 0x10b443581990f8e 0x229c01b8ad11666 0x102c59289889027 0xdc409817a90d7)) (q (w 0x204e01b88a71662 0x196c2c585d510cd 0x20c1b284cf0cc2 0x2cc64d7851e95a3) (w 0x1cf2599c1470f81 0x6e45a44b4f828e 0x26743a04b498332 0x13345a582110e7e)))))) (q (q (q (q (q (w 0x8445a7499d965e 0x1d025a4c17b1692 0x1cf439f87470906 0x10b40bf81990422) (w 0x254c4098b49133a 0x120e01b88b710d2 0x5fe0dc844302fd 0x22dc0bf8b430905)) (q (w 0x2b3201bc0371152 0x3d4056417f964a 0x18cc16984708373 0x110e47d84090c16) (w 0x120e08389650091 0x25e2434c2d114f1 0x114c4bccafd07e6 0x10e40d382350fba))) (q (q (w 0x1f3c3e381f30e8a 0x26763c880370e1e 0x76a4bcc43912f1 0xb4c3df4b2583ca) (w 0x2ca43b8850708f2 0x11940e28b090842 0x182c31981f901aa 0x1c440d38afd0872)) (q (w 0x7944b281db046a 0x13525a4c99d07e6 0x1f4427d8b2b088e 0x2d264ce84651692) (w 0xb243ca84fb09e1 0x298426b4b4b8596 0x29865a584fb1656 0x2d2c01b8b490f92)))) (q (q (q (w 0x2c1c3da4b49933a 0x2be437d4b078f82 0x2b8e0d38ae316a3 0x2b8c4bc8b510e05) (w 0x69c4bc4ae388a6 0x114c571870516a3 0x102416988b295c7 0x1edc3b4814b11f6)) (q (w 0x22ce3848ad90f3a 0x25e43808b1b0df5 0xfcc239863110aa 0x1c1416988b491f7) (w 0x1bec58d860b0c66 0x114c47d81a715b6 0x17a459c8b307e6 0x234076813d00ca))) (q (q (w 0x1c1a02fc421124e 0x17c459808d841a 0x12b419d8a5480bf 0x34402f82fd0962) (w 0xad415881f303f2 0x141c26d842d0572 0x22a401b8b29071a 0x346283889480bf)) (q (w 0x2cf43f584ad0065 0x1dd2019c1e50626 0x2be4570875f105e 0xb240f280330ef2) (w 0x3443be84d7058e 0x2c6c1698b008067 0x1e041f884210ebe 0x13443ba81e5096a))))) (q (q (q (q (w 0x1e143be80330716 0xce068842d00be 0x1d7c09180831091 0x1de459e87eb0d3e) (w 0x1dd43c081e515c2 0xe3445487850efa 0xcc26d83570716 0x26745a4803381a2)) (q (w 0x66c40f886880bf 0x2bf44bc8b030c0e 0x12c111873d07e6 0x114c0f2848303b6) (w 0x1bdc39f80d10e76 0x1cbc399867b006e 0x4f45308746827b 0x17e4ce805f0e6a))) (q (q (w 0x4f62398ac708e1 0x29ca0b5c1e502d5 0xbc42c42b187ea 0x2126565879489a3) (w 0x1e52434c2110e69 0x21a458f48a991ae 0x2162459c29f1406 0x216602283370062)) (q (w 0x1cd23c4c8b30f11 0x1e2437fc6ff041a 0x22ce1be83cc8f13 0x1e12158c4970561) (w 0x61c0b148fb892e 0x267647d84a8924f 0xc4a52ac4d50f21 0xc4e16382c9063a)))) (q (q (q (w 0x14d601385350a41 0x7e2530c38509b1 0x2afc26d818101ce 0xa7c14d86ff041e) (w 0x1c6a073c7890e6a 0x1cd4073818183fa 0x1bfe434879081cf 0xb244a340e781ce)) (q (w 0x2441874789858e 0x2926524847694e7 0x135421689890f01 0x2b660f987289597) (w 0x2b6e2508223044a 0x181c305881f1355 0x2afc0688acb0efa 0x2b6c1088791041e))) (q (q (w 0xa6c3c283ff08a6 0x212407381ad053e 0x2b2e57c87849093 0x212439a4b018ebe) (w 0x2b2e56580e69093 0x2c7e16482cb11ad 0xa6c14f820f157d 0x251a5a9c7351693)) (q (w 0x251e16382c9065e 0x1dd25aac4530f09 0x1e14570886b08d2 0x39c39a81ad16a6) (w 0x2124283877d0f02 0x11a60f388690f22 0x13ec46b8b190f21 0x11a45acc79516af))))))) (q (q (q (q (q (q (w 0x11a642482c90596 0x10b421a84db0f21 0xb2c5ab4b5b81ce 0x2d764248b578592) (w 0x2a45ad838b0ee9 0x17ec2ee85730fda 0xe641df85f90c0a 0x1e540d68123093a)) (q (w 0x141c27d877d0e6a 0x39c3c084350f22 0x11a434f8b531092 0x6b443587848153) (w 0x2d743ca80a90e6a 0x1bfa054c78101ce 0x212437fc77d0a0e 0x121c4fb882496a7))) (q (q (w 0x166c2cf881f0aaa 0x25c0ee822314de 0x1cd40d6897b0122 0x1dd4041835906c6) (w 0x2a4073874b0cfe 0xe6424e84690d3e 0x2164580409796a6 0x39c25884ad012e)) (q (w 0x2d4c234884902aa 0x2a65658b52812f 0x26d2143c859050d 0x2b7440f8859891a) (w 0x39c12583e30c0e 0xc420b497b8732 0x51c257878512f6 0x1d7c3c082870816)))) (q (q (q (w 0x11416280970152 0x2d4c424815501ce 0xb2c5ac877908d2 0x28a018c8490592) (w 0xa7c52c875f0656 0x2d5c3ca808301ce 0x291c3ba83b51092 0x251c34f82c70592)) (q (w 0x212437f87350062 0x25e06e88448063 0x1e5411281f31629 0xb2416584f88153) (w 0x2a611180a9050f 0x26aa20bc29f0536 0xb2c46b879516aa 0x207c40b877d0592))) (q (q (w 0x105425584170c8a 0xc43c680e7035a 0x25c3ba44178302 0xd5c1c2837d157e) (w 0xa6c3c483cf0ef2 0x105414f82c50592 0x43407380310f1a 0x37606e89de812f)) (q (w 0x1e04234c5b70f09 0xca419f87790ebe 0x1fcc32287f7012e 0x105c07384150956) (w 0xb2c16488d70f2a 0x17b204bc0310f1a 0x147429e84ed0102 0x19fc15d847308aa))))) (q (q (q (q (w 0x105c1da81ad0e96 0x1fb432285dd092a 0x191c50e864d0bd2 0x1e3407384150956) (w 0x235c3ca891d0062 0x47c08782cb0592 0x1fcc08b8abf070a 0x60404b869f01ce)) (q (w 0x1e4420b829b053e 0x2063c080310f1a 0x114c22a8aa102a5 0x8c23981650653) (w 0xcc426d875f085a 0x19442b9867f0576 0x1054255864d0bd2 0x13e6018878d01ce))) (q (q (w 0x39c33f82bb0651 0x131415382988653 0x11cc23b84870986 0x8c0b2832909ce) (w 0x2043bc83250ebe 0xe141e784f90eea 0x207c2b985e9157e 0x434087811f022e)) (q (w 0x1fcc32286510c9a 0x125404b869f0956 0xb2c0c088d70f2a 0xa7c16282c90536) (w 0x6b420a874b0576 0xed4018878d01ce 0xa6c0548791082e 0x51c55b4081853e)))) (q (q (q (w 0x2a61cc84ec812f 0x2472040c0810e69 0x2d0c49b411786ae 0x2674322881f0f0a) (w 0x39c018878d082a 0x1e52018c081097e 0x11c06c8031163e 0x7e458a4031853e)) (q (w 0xa7c14d87350406 0x1e12018c0310102 0x98c1844047926e 0x36601886e08103) (w 0x8820c0c4070f01 0x232c3c242998b26 0xb5c4fa429b8efa 0x105e0fe87348653))) (q (q (w 0x13e620b8b430e35 0xdb4465826715e1 0x17ac28f85ad0bde 0x1d2c15d84c3098a) (w 0x207c2ee886901ce 0x13a444e816c86db 0x191440f886906da 0xb8c15482f701ce)) (q (w 0x94445486470fda 0xb2c17c820f0f02 0x1cd432387ed0592 0x5b617184170e36) (w 0xbc144833f0535 0x1e543c082510ebe 0xb1416482cb11ae 0x207c06c80e7058e)))))) (q (q (q (q (q (w 0x1a7c20b871b0c8a 0xa6e0b6824b0106 0x1e0420381d307c5 0x215427c816d0536) (w 0x5b63ba80e70c8e 0x39c20389850c8d 0xcb401782888537 0xa6c12582510ebe)) (q (w 0xb1404181d30d3e 0xa6e3bc80d9058e 0x123c46b80470f29 0x207c16482cb03aa) (w 0x39c328858b0c8a 0xaec4888784808f 0x1fdc073874b0cfe 0x131451f863486db))) (q (q (w 0x1e1446b87950986 0x11c0e6836d0c7a 0xb2c128825304aa 0x1fdc3a582bb0592) (w 0x101c20b871b0c8a 0x1dd40b6829b01ce 0x234c51e83dc808f 0xbe424882e505ce)) (q (w 0xaec203829b008e 0x162c073874b0cfe 0x191c42a87ed0ca2 0x2d0c3c0816d0eea) (w 0x1d7a023c4170e36 0x19143fb80e708d2 0xb2446b87950f02 0x5b618987790596)))) (q (q (q (w 0x11c41ee82a30741 0x18d426184c5090e 0x6c43c2893708a6 0xdfc086884d137e) (w 0x144c0b6826f0662 0xb2416588d70f2a 0x1fdc232867f058a 0x191c42a8645103e)) (q (w 0x20ac250864d0bd2 0x1e0420384db085a 0x1b041c581fd0e36 0x169439a8047041e) (w 0x39c43487910ca2 0x8940b6871a8537 0xa1e143851282db 0x98c58543139056))) (q (q (w 0x1284232831286db 0x1e4414d822301ce 0x13da189c04710d2 0xc4c0b6879509fe) (w 0x21a43c882c90596 0xa6c11180470e6a 0xb2e107873482db 0x5b6165816d0d81)) (q (w 0x5440d885671315 0x1e142298ac908e6 0x13fc2038795044e 0xb2419883cd0f02) (w 0xc433f82bb058a 0x19143fb88690f22 0x1cd4073864d0bd2 0xc60b6829b008e))))) (q (q (q (q (w 0x1e44232828709ad 0x88c07384a110d2 0xc621680310536 0x136a0b6c18101cd) (w 0xc643487910062 0x11c018838b1691 0xc639a88690f22 0x11e07389bb0f09)) (q (w 0x6064348b4b0f21 0x604322881f008d 0x11e39a80310f1a 0x1df447a80330d81) (w 0x1de4523860d0eea 0x108431a875f04c6 0xb1c16484b50f02 0x1fb432287f701b2))) (q (q (w 0x60443487910c8e 0x11c38d873501ce 0x23ca023c0310f1a 0x6c40d0842f086e) (w 0xb4c13e847708e2 0xfc421087810ebe 0x39c06c874b0cfe 0xf12143c1230302)) (q (w 0xff41698471022e 0x45e434879101ce 0x130c26280f50c81 0x28b446584ed0786) (w 0x1de43ba89bf0732 0x45c3af832b105e 0x1df409182870972 0x19fc34f80470a0e)))) (q (q (q (w 0x207c2ee80d90e96 0x180432885a50c8a 0x1e4432685e90c9e 0x39c39a845310d2) (w 0x11e018878d0302 0x1df457c88530ebd 0x45e0c080e701b2 0xd04143c507096d)) (q (w 0x251c3bc81170537 0x1e44018878d008e 0x1e3406c81e510d2 0x2bf2018c7850062) (w 0x21a452a404790aa 0xaee0f280d8822f 0x2bba165ca490485 0xa7c02280a3095a))) (q (q (w 0x1fac283818109ba 0xb1c06c88690f22 0x180455884da808b 0x1140cc84770c72) (w 0x1d7c169869f0246 0x141c3be80d90fd6 0xff407388690f22 0x1fac3af878508a6)) (q (w 0x604073873501b2 0x3640f28779022e 0x215458d8780808b 0x10b416984710c62) (w 0x28e07383fd08a6 0x1df408bc5070c19 0x1e143f5875f0146 0x1e4406c804503ca)))))))) (q (q (q (q (q (q (q (w 0x291c3ba818110d2 0x11616382c90ef2 0x28e58d885708e1 0x1163bc89470089) (w 0x364210834309a1 0x3640f28ae0853f 0xb1e0738181008a 0x108416388710ee9)) (q (w 0x3640738af90ebe 0xb1e3c280450302 0x18d412882e31485 0xdf413187810eea) (w 0xf343af878506ae 0xb141648341053e 0x1e44283818101ce 0x2254360429f90d2))) (q (q (w 0x10843c0875f15da 0x1e4428380d901ce 0x36614f869f10d2 0x21a43c885070969) (w 0x114163877d01b2 0x22ca022c2bb0f0a 0x141c02287750666 0xb1416482c70efa)) (q (w 0x128a022c8690f22 0x1143c6803102da 0x1e12022c8fb0063 0x1143c681810936) (w 0x10743e540318062 0x94447240458f9a 0x1f043b4879d01b3 0x1eac0f28421106a)))) (q (q (q (w 0x20ac36740e78f9a 0x5b6108820f0fb2 0xdba0c0c29306a1 0xb6c1e283c3072a) (w 0x27405880230302 0x14f42a585ef0b8e 0x127429085410a46 0x2c64f3852f13de)) (q (w 0x1e8a149ca0109b5 0x1f4a14fc7b114c6 0xaee3ec870d1342 0x2b942828a630f59) (w 0xa7e15d829f09ae 0xe2c1bb8387157d 0x1c04157879e858b 0x2822163c2c515ca))) (q (q (w 0x1e8c368838906f2 0xb1416387a08593 0x20c163c29f0592 0xb2624a849d00e2) (w 0xb6c22e85a70b8d 0x272189c3c3090e 0x23cc29080010a96 0x64f38313073a)) (q (w 0x17bc2e3836f13d9 0xc4e4f385410a46 0xdbc16d85cd0bdd 0xc4c1ce8a210786) (w 0xb6c21389e88627 0x1f3a1bfc3c3090e 0x9641ef842d09b6 0xdfc1ce85210b56))))) (q (q (q (q (w 0xc4c4728a2906ae 0x279c0af8001052e 0x27bc47380ad0166 0x156429686010fde) (w 0x16042c48587103e 0x83c11e82c903aa 0x126c244848b0422 0x6740d18123093a)) (q (w 0xf0a000c1ab035a 0x1f0a14bc3bf054a 0x1f3c50084d50a0a 0x189a152c49b1546) (w 0x27bc22e80730302 0x162c297848703aa 0xa5c2fc8605103e 0xa5614a849b0916))) (q (q (w 0x14bc4f781810a79 0xa7c1ab83c50c0a 0x1274038808300e6 0xaea0c0c4950522) (w 0x57c1ab85ab054a 0x2cc15483c50a42 0x18043f789ef11ce 0x16242c385590a5a)) (q (w 0x1224245818103aa 0xa541ce84950522 0x6ac0008211047a 0x48c0d1819d035a) (w 0x60614987ce82bf 0x2b94282838b0d99 0xa463e78a0109aa 0xaa41f281810f9a)))) (q (q (q (w 0x16242c3852d0fde 0x1254244848b03aa 0xe2c3ec41818936 0x2c2149c7a10d9e) (w 0xf94308860f0c02 0x1cc14f82930522 0xa8c0c080710106 0xa541ce815f054e)) (q (w 0x4108820f047a 0x48c24e849b092a 0x6ac0d6819d0346 0x2cc40481d48003) (w 0x1ce245801900fe 0xc8418b88c103e9 0x77203fc7a90f36 0x241c4e8807f03d6))) (q (q (w 0x159c2e382db02a6 0x262c29182970786 0x88c113822909c2 0x22c44f382430122) (w 0x167c4f788e7015a 0x156429686010a56 0x1ca42c485870b0a 0x29c24581fd03aa)) (q (w 0x127424d849509ba 0x1cc00083b502aa 0x298c3ce40018246 0x144c0b640738f56) (w 0x125426e80730f42 0x11941da849d0936 0xefc270824280ff 0x1e741c586ca8163)))))) (q (q (q (q (q (w 0x1c424d807f0f9e 0x844000807b0106 0x1ec108820d058e 0x125400080710106) (w 0x17f40584001893a 0x28a42ed85d50b4a 0x2cca03fc1230912 0x1f32000c0010936)) (q (w 0x1eda058c49b092a 0x1b2a0afc0010936 0x25343cf4181841e 0xe1424d81808347) (w 0x2ae28580aa8523 0x126c0af82910f9d 0x1c4041807282bf 0x51c45581d480e7))) (q (q (w 0x141c51583f10916 0x1cc00087b70f56 0x2c43e0849b093a 0x126c3e7815f0936) (w 0x10e44d140018422 0x2c620583de80e7 0x57e3e181a30ed5 0x6000849b0e7d)) (q (w 0x68e2f583571551 0x20ba148c49b0f99 0xa56375876903ca 0x1eac14a826f15f5) (w 0x137424d8001093a 0x141c10887ce852b 0x1bac39f81e5106a 0x127400087ab052a)))) (q (q (q (w 0x6c453842958936 0x221c05983c51442 0x48c4df88f900fe 0x169404180010916) (w 0x17542fe85db0a5e 0x1cfa03fc4891452 0x176c048852f11f2 0x1da413580d90632)) (q (w 0x12743d584890fd6 0x437581e50f82 0x1edc14a879d0106 0x2d343e742958936) (w 0xa9624d8b4c853f 0x79414a82870f9e 0xa56000849b0dd6 0x1c241b380370d95))) (q (q (w 0x7f4106807f0e52 0x12d439f85050f96 0x1bac0f28783092a 0x1edc190879d0002) (w 0xa5424e87ab064e 0x136203fc0310936 0x10dc21785ad0346 0x9e41ee8269085a)) (q (w 0x9442a387ef0bfa 0xb4c3e085d70baa 0xfc4256804501ce 0x1bac24a848900fe) (w 0x1e743aa87830002 0x1da419387b70642 0xa5424e87ab0656 0x126c15287cf0936))))) (q (q (q (q (w 0xddc1c38b128003 0x39e04188f880ff 0x125424d80010f99 0x12840fe8ad88003) (w 0xc401b86d28347 0xa561bd8b0884d3 0x83c0d1823504d1 0x425081fd0e52)) (q (w 0xb1e4a98710854b 0x8340fe8729054a 0x1ca2152c4a10002 0xdec11a86b9040e) (w 0x2cac26b899512be 0xb2625087470cb2 0x344189c373157d 0xb22068c4d71652))) (q (q (w 0x1f72152c001054a 0x84435c437f9246 0x1dba1c4ca410da2 0x254c1bf42b38566) (w 0x26da000c2a50002 0xf9625087291632 0x21fc3a2821b0ded 0xa9400083e4882f)) (q (w 0xde01880368003 0x22ba024c0310091 0xc411c42a58062 0x19601880648473) (w 0x1862150c0310541 0xc430f445d8062 0x70e01881c288d3 0x204a245c0310b85)))) (q (q (q (w 0xc41c744d18062 0x120e0188482871f 0x972018c0310fc1 0x1f42270c2fd088a) (w 0x1ca227bc7b3093e 0x252436a44f9806e 0x127c3e745859282 0x1c0c24f87088b27)) (q (w 0x164e2c987b08b4f 0x1cfa2e1c49f0f59 0x26522e6c739093e 0x9a43944619870e) (w 0x9ac2a28a4684d3 0xdc37b4545905e 0x19941a784f08c3f 0x119426a84d708f6))) (q (q (w 0x1ca411a81a288f7 0x281a31cc4a103fa 0x1a7e26b867f86f6 0x1b063cc83850d85) (w 0x1f62370c1fd0dad 0xc7c59646ff8422 0x1c6e06a82a0863f 0x1cd61bd838d1625)) (q (w 0x1d2e38684d10e51 0x83c10681fd0d9e 0x43bac2110ebf 0x1ae2000c0010e86) (w 0x1cda3bcc713040e 0x8443d1477d9336 0x1caa3c2c7370f03 0x1344392478983fa))))))) (q (q (q (q (q (q (w 0x8340fe86cb0e12 0x1e3639f8211041e 0x60008791892e 0x1e5610781fd0d6d) (w 0x1dd43a147798ef2 0x2c643c487448fbb 0x11141c684da8f13 0x40f38af68fc3)) (q (w 0x126c24e87aa9013 0x24b415244f789ee 0x224424c38b1027 0x7f43628703000a) (w 0x215e39c820f041a 0x14434c1330549 0x1cfc10781fd0d96 0x1b4c434872c90e3))) (q (q (w 0x126c3a3820f03fa 0x3240008af710e2 0x12e418c8425050a 0x2bdc27b832f0142) (w 0x21a640480010a0a 0x9aa438c8830d2d 0xcbc05083190aba 0x21a42888af709ee)) (q (w 0x1a522aec0011012 0x7f43478693006e 0x2bda434c20f041a 0xcbc27b48838002) (w 0x157440484b71106 0x1ac424e86a28abb 0x202430682870682 0x15762ae80010a0e)))) (q (q (q (w 0xe24306c037082d 0x1d7a2aec55d07ca 0xa443ed475f899a 0x21ba2aec55d1013) (w 0x22a60508319148a 0x13dc44188ab865e 0x21c22aec55d1012 0x4cc06548098002)) (q (w 0x22be01680489107 0x1aa2441c02d1105 0x11ea459c6a3093e 0x12d41a18425041a) (w 0x22cc0f384fb149e 0x8442c9447b8002 0x293a23dc5cd08f6 0x443481e7065e))) (q (q (w 0xcbc47e459388f6 0x164c59e88089167 0x2cf434b459388f6 0x1574000847b0b26) (w 0x164e434869688f7 0x1732473c23912ad 0x13ec40445cd8c72 0x164a31cc5cd1156)) (q (w 0x291425d40018002 0x18e4000832f1166 0x157423d81e50b9a 0x11ee29281288003) (w 0x12ee36784f90e19 0x19e0e0813300cd 0x122000c0010fb9 0x4cc06145258266))))) (q (q (q (q (w 0x173604287fe8abb 0x2372000c7910001 0x267c3ed463983c6 0x1f7601880e88f23) (w 0x136c1d98b1d119d 0xe2c4158513116e 0x202617185cc8fff 0x1fc15d48ab8f42)) (q (w 0x23d628284b48577 0x202247dc44f12d9 0x1b8c35988098732 0x202436449238dca) (w 0x202435e492d8f52 0x17f430448098ec6 0x88c53e46098baa 0x25cc40684ec9283))) (q (q (w 0x44c1df480d8732 0x1fb42b188ee928f 0x1bc22b1c25110aa 0x2154533497b8422) (w 0x1104289498584a2 0x35448d499b89b6 0x136c289843f138a 0xc8c1c5882b0766)) (q (w 0x260437a499d8dc6 0x122c43f499f8e06 0x1ec44c0872a8917 0xc5413a8a0e9343) (w 0x8fc44e8af1090e 0xefc16782410226 0x207c2ee82d5077a 0x180432885730c8a)))) (q (q (q (w 0x135a13ac3990c9e 0xb561ab82cf9336 0xc8c20c86c504ea 0x1aec33986bf0d6a) (w 0x83436186bd0d66 0x90a13ac4a1041e 0x1066290898b033a 0x26b415484c30b81)) (q (w 0x44c11f87e3113a 0x72404d49a385c6 0x130c44e82290c7a 0xefc14b83590bd6) (w 0x16c42d7854f1346 0x27fc18482670b5a 0x1be437e839905c6 0x83440f85dd0e06))) (q (q (w 0x5449c8682936f 0x2bc43a746838022 0x277e40f85dd048e 0xf7a4f4c3990c6d) (w 0x1664516840f084e 0xd642f584c3125a 0x153c4d183bf052e 0x99c2d685b10b5e)) (q (w 0x1b141cc89e913fe 0x1b4c35986bb0d7e 0x17aa4d1c20f0d86 0x27b61df829706b2) (w 0x27fa08dc11b15e5 0x27d62ee881d903a 0x27de1b380851285 0x207c4d08215133d)))))) (q (q (q (q (q (w 0x2a43d14a018c8a 0xe644ff40a98f62 0x28ae20784a2941f 0x83451ec20f0d69) (w 0x2926460831a947f 0x9ac18d88c10fb9 0x2fe05f80bd065a 0x2fc3ca8a4903f1)) (q (w 0x2fe0ef832d04d6 0x1f8c092854b1315 0xe6442289ff077e 0x286411486450bba) (w 0x1c0218dc64f0c02 0x105415647dd841a 0x8343814a49835a 0xf0c0d5898694ab))) (q (q (w 0x1f8a0d5c243052e 0xc542a082a90a9a 0x261c22d89b6930f 0x29240d58113024a) (w 0x131415f848713fe 0x2bc41cc82e30986 0x207c4ef8a55113a 0x1fb430085dd0d06)) (q (w 0x191c32788170b4a 0x129c3ee86450ca2 0x296610686d4936f 0xdc0f08223136e) (w 0x12841a2826f014e 0x7f438f4a63817e 0x44c092898694cf 0x116c4ff81ab14e3)))) (q (q (q (w 0x123426184c508a6 0x1c9438c86790e3a 0xe644c0889d090e 0x207c2ee89df14ce) (w 0x1fb432885a50c8a 0x129c32786010c8e 0x9bc05389171543 0x2352551c4a1068a)) (q (w 0x1b5c372898112c6 0x2fc5318aa31553 0x67413185be94c7 0x169412182970356) (w 0xafc32786010ca2 0x43438d80e88357 0x121c26184c50356 0x29541cc889d15e2))) (q (q (w 0x191440f85dd13be 0x11942208a9d1686 0x22426d84d70a26 0xe2c16740e98716) (w 0x1284074888a8b7f 0x12ac2df8a590e37 0x12845318339127e 0x83c3624a63817e)) (q (w 0x2a8e10786c2953b 0x131422d8a710355 0x232c44e84870986 0x191c3f68645103e) (w 0xafc12382e30732 0xe644ff8b4314e3 0x27a44d186450bba 0x1fb440f85dd0d06))))) (w 0x193c300864710aa 0x2a7425386450f2a 0xd141378aa31347 0xab18942))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,119),(1,2515182218282945937086140922249220),(2,16711630906),(13,1261048029985841157),(16,99135754568056224639950865),(18,9740061028098951421956),(19,9740205143287027277828),(20,9740205152083120300036),(24,16980353181),(25,626472922410516907989666766913),(27,12550774941),(32,14942214005766452543494),(34,1049431629963853926),(35,1878063173933506605),(36,11678236816),(39,13577312604388730216457),(46,779191463132700736),(47,9187320814756944642161),(50,12819243169),(51,8892235962171398496401),(54,279807698323392388059248328736),(55,124824616366432827151122451),(57,1603343596529229865),(58,1531274456545304595),(63,1139547059999383672),(64,103367511472574634396368969),(70,11543543873),(71,10470203477),(75,93091752708838225302855700),(77,1252017190694215698),(78,1252047977422446610),(81,2292184664666116057855129167724617),(84,6937208070914024457543753111707670),(85,76171514199761565114884220),(88,13134590746619499847716),(92,119309360898197),(95,628950012780182549292842664001),(103,6788973836757239521362),(104,1153060609539711004),(108,12544240880419607224345),(110,1531270608053346333),(114,121506639339669),(115,10330613577174810304534),(116,282128096204034697912008788058776923062656939531444265),(125,7969822189595405746312),(126,140203706007647),(128,117658147291287),(131,1507487),(138,10330361344806667583505),(139,1139547610023649464),(141,12986944728737324965905),(149,1947304459941199242945950717706246),(158,309076906121601301258089040357806652697007622562496518),(160,89464347790447414392070149),(164,13134550210373489074181),(168,161631296618535),(169,161635054764071),(172,849262534061933683024857694249),(175,8855392028460266627097),(181,136904768356521),(182,1153057858343862337),(190,139104395591853),(191,314470926117855854012699901988),(192,10469818433),(207,21103786607843360405955800021114101766),(209,16711663681),(213,282115123793457175564595767458149706191250542370824224),(215,462835196582496216241012476563968424615942),(220,10330460425648139870228),(223,76473450466227645872185513),(225,132503030800542),(226,8855482091660882837673),(229,15385134061505196023827),(251,120409275457693),(284,17114325136),(294,38387564205351178317865007),(299,11953868503918762827780),(300,11953940561512800755716),(306,179226167279687),(307,179227241021511),(308,9371725181457273405468),(309,1638599),(310,1753287),(314,282128096204002029641425816496059068446289454971912257),(318,12987016787982039982112),(323,1139547610023657656),(325,8560262144282467025032),(326,75264524615074624495222936),(328,136347965653111),(329,9150580424255361155100),(330,9372085521659903320190),(331,1585320401457225760),(332,15089995133836471926812),(333,1139547610023395481),(335,2064486),(336,1786060),(338,12550643856),(340,1531270608053706772),(342,4683329373911281747709321345976836822466428934),(343,140754468872365),(344,544994935452770340),(345,9298059801250513625113),(349,76473708635020753642586156),(354,139103053717532),(355,102815880953900),(356,139104932053056),(357,279807698175818435469571915808),(359,9372085536504652988589),(362,9372085536504652603485),(364,12396644407632368042000),(365,12396716465226405969936),(368,9371954913421210411066),(376,107598235323379625314517013),(390,4381456082568430915963916080717860),(392,122610110881976),(393,9335065932722917834780),(394,2576170576490284032236265043787782),(397,4203863353472101345952730765420184116595458054),(399,968391031631978653),(404,12987016787981905403921),(420,36574359961389869128065065),(422,128150638308093626264731674),(424,1769950938648330244),(437,12987016787980898795549),(438,99136086636484344456749124),(442,1693423287000768553),(447,17047715966),(452,2064540),(455,9187437925391700172957),(457,2150175607069896720337866078683142),(463,2576128491667288936085706539925510),(464,21103644603739337658805854290623725574),(465,12913153249393756520478),(466,12913288357382577635358),(471,1008928926708973726),(472,1144037465621479582),(473,1144037465621446814),(489,103367511472574634396295190),(490,1148554810351878313),(491,15385971716742235586580),(498,16913473722),(499,13134568226422339960873),(520,131954817966121),(523,2064556),(524,65803276476886850673504582458736246790),(532,15237542090670196015154),(533,15237560104519016996906),(542,9445872500154570547400),(545,279807698323486981245152862244),(552,111225344855154133039439913),(558,102815948415129),(559,13503584177088541573166),(560,13503584176538450182190),(561,16108085422),(563,7748752016770343722993938512707675),(564,97318390276254),(567,34894767849227468366422464835095647484215759716358),(570,1603389776487841893),(573,144295676136037333445750228244896202031120),(577,12550865040),(578,1842008532686258180),(579,1720444884026638398),(581,1135024216636366913),(585,1896082521251790898),(605,1116958682178224156),(606,1153058407294771353),(616,102815948316796),(624,76473302838226913200767149),(629,12101532526851584983057),(630,12618104422856248696854),(635,17047404663),(636,95118292877370),(650,1751936540138848260),(651,14352044320389790793794),(652,193137991266184144307630505990),(653,1787965337157812228),(654,215425143324316050159313223684),(655,14794766178158820032578),(656,14610172612439680614406),(657,14351918195407746891782),(658,783714856452989081),(659,36573843421020160293896212),(660,4464621025928092917792),(661,3481897),(662,3514709),(663,3547417),(666,1582206226354241226135316910358532),(667,3285257),(668,3350793),(669,15237582615369187237914),(670,14462598659850004201478),(671,15385134057108693409834),(672,14794640053176776130566),(673,1878068122742308914),(674,77682892871232035357130921),(675,3481929),(677,3252503),(679,3350807),(682,3449113),(683,1121528812662235320),(684,3514649),(685,1715930838636208196),(686,65287787225962336526409864),(687,14093884496544901898271),(689,126034354072506568654004260),(691,3252519),(692,3350823),(695,3449129),(696,36574175336292354722398233),(697,3547433),(700,1582186420220897410657437207363590),(705,544986138151256089),(706,11544100901),(709,3547445),(712,911213333594110427042786172969),(713,1245208),(715,3350847),(716,92369446019100),(722,3547457),(723,117659287871532),(725,3252549),(727,3252551),(731,108203546837467422882717769),(732,3481959),(733,3514697),(734,2150183033198643116711202311913476),(735,76776124715046116812759197),(736,14610298737421724516418),(737,1080981566299963495),(738,15053020595190753755202),(740,14462751801481875750928),(742,3579091735399373479965),(745,34897455101275552323147618288940118525485949198342),(746,3449173),(748,1531332185201221714),(750,3383639),(752,3449175),(754,3514711),(755,118761685844121),(756,3481969),(757,14499618272979467206722),(758,462804623993757532755614960456840637448198),(760,14647012054643261980678),(763,945862966101815997614869110846),(767,15976758419460324622356),(768,3514721),(769,1787965339372404740),(772,12581188418360295628832),(773,3449189),(774,16912965789),(777,15237542090120239046726),(779,3449191),(780,1139532216391082048),(781,38387453524891685003911241),(782,13208440776058035019814),(783,102814873813036),(784,13134590744420476624937),(786,108203546859990918779166790),(788,13134568226422339772457),(789,13540261456164526620678),(794,13208440776058035019846),(795,12618104422856248696902),(796,14429790361),(797,911180088650633921242472071216),(798,1860053724232826930),(799,10330613546385800347668),(800,2292174757820739162940200003551238),(801,279803768023152512159233417241),(804,163417153014864615881062793220),(805,1153058409375523017),(809,12986944723789992796192),(810,1121515618655862848),(812,1157564209166270528),(817,1531274456545263635),(818,1139541012483276844),(831,9335047913376606036052),(833,1540348728224423943),(847,9445872493006939201620),(864,9335047913369357680668),(880,102265856204840),(895,138555109081153),(909,282128096204002029143228999305385633560818978120015913),(916,12483231802),(922,1139547059998924920),(933,9150292193879209230380),(943,139104864895041),(954,16643981377),(956,1523868),(958,14228602964),(960,138552692867137),(962,16913170516),(964,2064570),(966,102),(968,1144050659156230263),(970,12483526721),(1006,116559775957057),(1007,16107118697),(1008,139101979648157),(1009,1252017190694215701),(1010,3416373),(1011,3088741),(1012,262470492037476332790507159556),(1013,1121514518205628585),(1014,3416405),(1015,3481957),(1016,257511175503540295367609548808),(1017,4464621008333893345312),(1018,140754200436905),(1019,3383655),(1020,828759099802067089),(1021,1153058408100077721),(1022,140754200207513),(1023,5152358511949068611441162290700408),(1024,1062946280693801105),(1025,193140408490553001469529890820),(1026,102258474033189),(1027,2793753),(1028,529898788861079650597635424321),(1029,17181941869),(1030,314472436869225431585671045142),(1031,144295842289544234805191366354358583296006),(1032,139104060350621),(1033,8117409660680814141588),(1034,3088743),(1035,3449209),(1036,12752191511),(1037,1507391),(1038,12618401675275531903061),(1039,3383679),(1040,12986944728738130567197),(1041,111225861386506744732852297),(1042,2576145827663652890332513010057222),(1043,1121523864859771033),(1044,1589806406750830624),(1045,140754468642973),(1046,14362804376),(1047,1121513418694000809),(1048,2150158270771006118235229424582662),(1049,292188005484524000307753648198),(1050,1153058408234655928),(1051,122610177507483),(1052,314473646569853338256736239648),(1053,977391630326628438),(1054,1693419988264558695),(1055,977391630326628436),(1056,9335174025162698195097),(1057,206716307038309),(1058,4464580490782332067860),(1059,797230050293841964),(1060,76472417245868944180584596),(1061,12544222866020157857812),(1062,299617156988159718045254025248),(1063,34155954888303855178162196),(1064,1121515067961442473),(1065,1121506820483260569),(1066,3416421),(1067,9335174015266287984726),(1068,14093884491596093440083),(1069,1607835650211070020),(1070,13134626772667739963428),(1071,828758550314819720),(1072,207261297573908),(1073,11342651542),(1074,1697907642758103060),(1075,12545173129390964637716),(1076,10201079832),(1077,38387564223370526038818857),(1078,1153060609002799277),(1079,136904768684201),(1080,16912678936),(1081,120960574455877),(1082,140754468634821),(1083,8892375579808234807432),(1084,140754468831325),(1085,140754467790941),(1086,136350985551937),(1087,16912842817),(1088,140200283406486),(1089,65289410679056260041703569),(1090,1148557009912398040),(1091,3136315815190006538245),(1092,106390084321065884673318929),(1093,12483657793),(1094,12349259839),(1095,21103644591356310488466182758950109190),(1096,77380587593328782958895257),(1097,1139529467276009620),(1098,140754468741277),(1099,14093884496544902397999),(1100,102816686661782),(1101,89464679944432381115793433),(1102,14093884496543493054526),(1103,102816686530710),(1104,1139529467276009625),(1105,1878047779361161236),(1106,140204713124060),(1107,14698373277),(1108,1121515068900843673),(1109,614082336981643670233257877533),(1110,1532079),(1111,905319193217540233),(1112,10330613552982870097937),(1113,136903627686041),(1114,111225861386506744800010320),(1115,12550660253),(1116,206716307120231),(1117,136347495243813),(1118,206725232664649),(1119,1720444882952634419),(1120,139653010940059),(1121,1441187619047350281),(1122,1148548761561579707),(1123,111225344855152483302383633),(1124,1121528813467541688),(1125,115457101755155197662519358),(1126,206716709838952),(1127,9335169526511678734456),(1128,206718655995932),(1129,1387164213922922501),(1130,25233973369),(1131,140203706269883),(1132,121506639347867),(1133,1139531116543770772),(1134,14429913241),(1135,4464580457792821968916),(1136,92369177583640),(1137,8744747595567029526676),(1138,1531270608053633049),(1139,140199075192976),(1140,10330613570576129957913),(1141,1153058408234418329),(1142,118210252177561),(1143,12544240884268099248148),(1144,12544240881519320178708),(1145,2576128492272046993798200480104454),(1146,1139547611097530552),(1147,12544240887016878317597),(1148,10330613566177009647636),(1149,8275537589216110037758237458677826),(1150,118761685827737),(1151,1769950940862922756),(1152,3137865),(1153,1697916440126726180),(1154,4464643549974349258788),(1155,10920981453922506186790),(1156,13134568226422340100169),(1157,1531291499445788692),(1158,13134626775416653520932),(1159,25233924183),(1160,267898183950914175001258628602374615798462124728041476),(1161,1121528813467664583),(1162,1261054627055607816),(1163,1228863),(1164,1157562001888378944),(1165,1139532766214004890),(1166,16980344941),(1167,10920981453922506186760),(1168,628949711471136911867095097528),(1169,529902416081390973136862191656),(1170,1139527816867717268),(1171,89464347794952113531158536),(1172,1693419988264558693),(1173,1693419987928916055),(1174,64683287305545792994582593),(1175,1603336998385950761),(1176,12618104424505784590406),(1177,118761685434463),(1178,1062217843633652317277527416852),(1179,14093884496544566927422),(1180,12618104419007823659030),(1181,13134626778165767831597),(1182,3088727),(1183,109962438058089),(1184,7748727277312703193127234963169302),(1185,1531274456680013844),(1186,66527500755008),(1187,12986944728738600329247),(1188,11543060517),(1189,2150158272584468679683760567369732),(1190,454910296507883545),(1191,1582186419313723367543556622385158),(1192,1693419988264460361),(1193,2089147),(1194,12483272768),(1195,12752068761),(1196,14429962393),(1197,33615953909756450349072306871418365109981552033798),(1198,756671265435885608),(1199,1153061707172241598),(1200,1022603762376655272967687430245),(1201,3137913),(1202,12550865071),(1203,1391679362986295346),(1204,12618401673626264461397),(1205,13134644792563942072361),(1206,123314344747336099095494722),(1207,1153058409979486409),(1208,14093884491596093177915),(1209,14093884482798926413883),(1210,12544222866021097381913),(1211,119687825596956837415600194),(1212,4169459613248996638765),(1213,138549739921448),(1214,1008892082800304153),(1215,13135149190774270566441),(1216,14093884482798926438459),(1217,32644834507269867032854596),(1218,15385052987366054633513),(1219,31058326058034842942305455062999990448995669508102),(1220,1603340847884836905),(1221,119688341966159519812812806),(1222,84025030373112846296997906),(1223,886442448789158572624372817990),(1224,153933305774087),(1225,131953878499393),(1226,14631403584),(1227,1556503),(1228,3837377677627759075353),(1229,77682855995776429127860397),(1230,2832539047179324795106171720661732963270688808),(1231,945850874408343397065137070124),(1232,945862360236710454566627057729),(1233,190084914880116250250422786502637960622455998701183000),(1234,161635659202599),(1235,945870819507408005981089767444),(1236,111225861386506195044180016),(1237,69792217973647604457194645521296769072),(1238,1531277205727518740),(1239,13134590746069945851940),(1240,6789090952341407989793),(1241,7748752016770159183487358692892704),(1242,14093884496544566927454),(1243,2386468324270903706973850224149473214878523416),(1244,14094141204472710217838),(1245,14093884491596093202491),(1246,115457101795695840444555323),(1247,11806488226453558517792),(1248,1724945735411712050),(1249,292187098568775829257068265540),(1250,119860459012136),(1251,65305546110558776927524043133746167844),(1252,4605269960899468232479710716852056722574983172),(1253,14093884494345543311407),(1254,14093884494344469569567),(1255,262470492037476334439774601220),(1256,462800636086621578477483257690950329221124),(1257,25994340227052891329839108),(1258,382851600072499204),(1259,84025030373112842538901522),(1260,10330604558978157584404),(1261,1157564200911765568),(1262,186922681524244),(1263,15237974445029845393470),(1264,3791295481418417005295087090829540971006623764),(1265,12987016787982040080461),(1266,6896821480613380477242509499727876),(1267,193520556695584),(1268,103367843581523604846321734),(1269,1531270607986597908),(1270,7971858516062876695847870973624352),(1271,153933775577095),(1272,12986944728738533384224),(1273,18777597010780121137229795922674761732),(1274,15237839333742288232533),(1275,1531277205459083293),(1276,1603340847951945769),(1277,94565583691817),(1278,1387143873561960468),(1279,12618117933655130808342),(1280,933482959843856676556848767041),(1281,1139541012483776624),(1282,1139541012483276864),(1283,119860996178004),(1284,138553096503420),(1285,3791280509492834387040904761724564252492087300),(1286,36573843348933426714714131),(1287,103367843595034403728433174),(1288,89464348029139843910148101),(1289,1193490186344906756),(1290,108203214796076295335501894),(1291,186923151433795),(1292,193520556802127),(1293,115457101795695841719967806),(1294,15385052987366054371333),(1295,10920972448372451778596),(1296,1585320401322631191),(1297,13909417055807806881854),(1298,1531270607113715731),(1299,37783433354953238614933524),(1300,1531274456545771545),(1301,1693419988264460329),(1302,14093884496544365551703),(1303,1481734860644696132),(1304,15680241428791619616816),(1305,32039744327098153717252100),(1306,13134563722822712401961),(1307,990910679573168328),(1308,3991994022093162792972664185696610467493052422),(1309,1472713363241877508),(1310,94568469504044),(1311,11544002625),(1312,2064413),(1313,1616842849465811012),(1314,136904835653801),(1315,1121518367436087494),(1316,4683329375240692285180670083914459408008290310),(1317,118761551626388),(1318,1878060425221546052),(1319,1148557009912266936),(1320,32644834507276464908025924),(1321,139104932864213),(1322,117659287601217),(1323,1139547610493493463),(1324,94569274810408),(1325,1724938037890949188),(1326,16108085439),(1327,1153058409375604949),(1328,1153060608667295901),(1329,23204159841824757428691002926732083114959245680705),(1330,1121523864994226360),(1331,117660227125313),(1332,10331032466363766743060),(1333,17181941853),(1334,12544939030721162027028),(1335,11806353092076257017881),(1336,34438048567141960530399457226062524409205244485638),(1337,12618253054838561235014),(1338,19948973304261589440970756),(1339,111225344864159682825420845),(1340,4259615215139179625607818890244983145778774022),(1341,107603843818135622947348553),(1342,7748727257969557943322599483752470),(1343,1153058409979502793),(1344,13171506753864769265734),(1345,999920078253449373),(1346,14093884494345342271579),(1347,1139531116745236628),(1348,101166412267569),(1349,101166411554825),(1350,206716307038249),(1351,119997251088358718631362564),(1352,1585320401456734217),(1353,837736058728554554),(1354,12483108922),(1355,102262165545018),(1356,1139532214243139642),(1357,206720669122618),(1358,117658213859393),(1359,13208400238713585934383),(1360,2386468326597052699597453001731135570369126424),(1361,116558702215233),(1362,7969754636151153696904),(1363,36573843421020160629440532),(1364,529894558063432870359497973800),(1365,1603343596731015213),(1366,12987016787982040137801),(1367,12482723869),(1368,190085828374454066322014310283459512385863120278855704),(1369,12987079838376621506589),(1370,4464598511778850562084),(1371,93091752708838225302814740),(1372,1387164213318983699),(1373,4464580490782332067869),(1374,9335065929424987324616),(1375,119860458913820),(1376,108203214751036998446268454),(1377,115459204850625982581620830),(1378,8117526769666905841817),(1379,4605269960068944153744477121314276089325142022),(1380,108203214796077944535818278),(1382,13134590746619634556964),(1383,115457101795695840645857311),(1384,37783433354953238614671385),(1385,1148557009912398008),(1386,1157562001754292288),(1387,94565584109617),(1388,12751667258),(1389,136897721016383),(1391,9482747944760381505580),(1392,55615273684231053514563669),(1393,4543789650007425550433937930362945),(1395,9482747982143776850032),(1396,17114292408),(1397,14093884496543895527471),(1400,115465033918153988346789950),(1402,83571407511576),(1404,4685981958111478079561),(1405,9372067508911399936200),(1406,1603343596663906349),(1407,14362804249),(1409,38387564205356127529599021),(1410,12544781321171186032660),(1411,8265105225301822939236),(1412,139652608131198),(1413,99136086636484343517200452),(1414,1139547609687375936),(1415,139104932995245),(1416,1531345375045763140),(1417,136354073247864),(1418,119860459159610),(1419,119860459044908),(1420,1523837),(1421,13134568225872584286281),(1422,999920078253678749),(1424,8117553783565672751244),(1425,13134626775416519172169),(1426,16711663785),(1427,76775644991608310876930088),(1428,17181941965),(1429,140204713124045),(1431,16107503721),(1432,66634774106343692800427846345601597476),(1433,6845440037),(1434,118789505977485335281582084),(1435,4685981954812271992896),(1436,9372026976513745936448),(1437,8855446054062535483441),(1438,16711868569),(1439,96723363412783957627355184),(1440,900812292034994249),(1441,1531967),(1442,138553498271809),(1443,14093884498192760496190),(1447,4295303205),(1448,4169459613248996778029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2295216,get4 s2295216 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2295216 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b2e0088015061d 0x1b2c56ec2630d79 0x29240d5811d15cb 0x121c26184c5057e) (w 0x205c4ef889d15e2 0xe64322881f0bba 0x24fc13a84aa93bf 0x2ac413ac2ed0672)) (q (w 0x2fe53180bf014e 0x2fc524c20f0d65 0xb5418d40bf94c6 0x19e438e87250806) (w 0x207c112899f0e3e 0x83413786451542 0x298e2508345094e 0xe2c445899b1055))) (q (q (w 0x266e25080a714c6 0x1e943b889850f91 0x1f442018323065a 0x2fc25386470de6) (w 0x240a7853494c7 0x51c48f890710ba 0x6b43f987c90226 0x29c02580670fae)) (q (w 0x19e13787930d1a 0xa9429ac1fd0e59 0x1c44323885500ce 0x129c3288573041a) (w 0x3b41c68b0880cf 0x4cc01a80d5017a 0x14d415281f503b2 0x16fc1a280670446)))) (q (q (q (w 0x1f4410687110942 0x19e05f8a630de6 0x19c05ec20f0da5 0x8343824067817e) (w 0x1c842dfc037017f 0x83c363468d83fa 0x19e033868d8d1a 0x267a379cb43136d)) (q (w 0xd1413786f3041a 0x207c25080a70e36 0x1c7238dc8d50c8a 0x89438f82e113fe) (w 0xd1413780371542 0x19142ee84a1014e 0x1284074899a933f 0x1c6c4cf80670142))) (q (q (w 0x235403380a10122 0x19142ee89fe8e37 0x2aa41cc88d5133a 0x244250871b0dca) (w 0x1c6e033809f0142 0x1c444cdc0370a69 0x2a8a38dc71b041a 0x177454e839913fe)) (q (w 0x24413a88d50c8a 0x2f403380a10e36 0x1cf2033c68d0e36 0x1cdc3988275930a) (w 0x1c6e36c8323065a 0x1542a58561024d 0xefc1de8a210fc6 0xbcc5474127908a))))) (q (q (q (q (w 0x28d442e85c104aa 0x1cbc399813f0e7a 0xd641b184030cf6 0x71c31e499d8e76) (w 0xdc389899f898e 0x27fc093899d0dee 0x177439f840305c6 0x2154328858b0c8a)) (q (w 0x129c32786010c8e 0x1d1c1cc80db0db2 0x203c13c41278e76 0xc1444e824b01ea) (w 0x8422b845b091a 0x186c18789310612 0x2241c5873104c6 0xe6409387370672))) (q (q (w 0x1ccc053871b0e72 0x1cfc201867b0e5e 0x191440f85dd0c8e 0x1b64253864f0b76) (w 0x86033873b0e8e 0x1cdc39888f70e79 0x191c3f68323065a 0x1c6e35c873b094e)) (q (w 0x26a407c3671575 0x227407a85410a9a 0xc2422d848d05d6 0x98c30d811b061e) (w 0x203c39b83390e62 0x1ae438d87390732 0x177440f86010042 0x100c25386450c9e)))) (q (q (q (w 0x1d1c36c873b0e7e 0x29c03387330cf6 0x1dbc4c287c68043 0x24fc2538647065a) (w 0x19e0108211065a 0x1e1208dc0370e01 0x19e010832300ce 0x834175c0370e1d)) (q (w 0x207c10889a10c37 0x1c6e1bf84a70c8a 0x9243a783990611 0x19c38d4931848e) (w 0x19e010897b0042 0x21fa38dc23f077d 0x19c1c4493f806e 0x19e0108b450042))) (q (q (w 0xef42af8055129d 0x1ae24a7c897077e 0x1e2420b89a1806e 0x1d14531c21d136f) (w 0x860108067151f 0x1c0a033c32f0ebd 0x26143834aa1806e 0x1bec13189e90bbe)) (q (w 0x2a8401b86fb080a 0x1ca4106875f0686 0x1c22033c06703fa 0x8340338aa1806e) (w 0x46a033c1fd0e52 0x1ca43af80670676 0x1e5a033c1fd041a 0xd1208dc7af0676)))))) (q (q (q (q (q (w 0x8403347ff8ffe 0x2be458786cc80cf 0xcbc1a186c51012 0x83436786cb0d6a) (w 0xcec3614ab1841e 0x7f43944aed8d9e 0x2bb61078aec95df 0x19e01080671562)) (q (w 0x1ba442a880b1635 0x98c28283090bbe 0x1b74371839905c6 0xd0c19d86e5164e) (w 0x19c37786eb065e 0x2ca414a40678042 0x834388429589ae 0x2bbc05e803715e7))) (q (q (w 0x1ec2033c02100ce 0x24fc1c44af78422 0x2c26108876e9603 0xf9637f8b0107c9) (w 0x562033c02100ce 0x1344382415984a2 0x1334107820d0d8e 0x840338b4515de)) (q (w 0xc2413a85de80cf 0xe641718263080a 0xcec39c87310e6e 0x1cec39f832f0686) (w 0x19c3a187470db2 0x98c4f440218042 0x9d626389bc80cf 0x131c1128a23094d)))) (q (q (q (w 0xd124dec7cd0e4a 0x288e01082ed0c72 0x5c2580c8630041 0x2cb620f8b1f8386) (w 0x13144474b45805e 0x278c243888f8986 0x2d143d68453136a 0x24c434189ff0eee)) (q (w 0x193c2ee881f0c02 0x1c7a341c04b0c8a 0x1244ff896504ea 0x207c2ee81e30d06) (w 0x2a244d542758c8a 0xfec40d845303c6 0xbc0f18b450f5a 0x205c40f82750732))) (q (q (w 0x129a13ac4a70c8a 0xe64341c9ff127a 0xcb404882750f56 0x845118b01013e) (w 0x26d44f1888e865b 0x12c5a287d31196 0xe6434487590f16 0x223e45680488eb3)) (q (w 0x19a44c087290eb2 0x13b42ee85e10bf2 0xcb43e6883b0732 0x288c5808091013e) (w 0x1492196c02103c6 0x8443684525825a 0x30241dc20f0eb3 0x122511c02b0266))))) (q (q (q (q (w 0x1ad2544c899113e 0x83c26d86cd0882 0x2d262438453041a 0x78c0448a231511) (w 0x11fc23e81729513 0xe2c41584db0a26 0x131c185871e88fb 0xf4c38f447f891a)) (q (w 0x11fc27482250e2e 0x129c32285dd103e 0x7f417043d3937a 0x83c57242e187a6) (w 0x177454e830f07a7 0x2a7223fc4a70c8a 0xd1423e847f0732 0x26d4596879e88fb))) (q (q (w 0x177440f830b091a 0x1e741cc84a70c8a 0x2ec23e83390f2e 0x2c0404880a1013e) (w 0x11f6196802103c6 0x1e12572c2330091 0x98c5844b4b8672 0x19142ee8af7061e)) (q (w 0xc3a584c29f094e 0x100413184a3127a 0x2c241cc8af6927b 0x2d2c58080910142) (w 0x2bba23ec32d08fa 0x28b2584c0211512 0x2c245764b4b88ae 0x143c0b64aed8f42)))) (q (q (q (w 0x83c36787ff0a1f 0x178433489810e52 0xe645768091061e 0xc8c3b6811b04c6) (w 0x11f43e687a1107e 0x4b4024432d865a 0x27b42e483c288fb 0x261c51080ef06c6)) (q (w 0x227c58f40ef8986 0x232c3898741083e 0x172601781e312e6 0x17223ffc9450945) (w 0x1ffc322881f111a 0xc242468ac28b93 0x19143ff483f8bba 0x1ce43a189ff0bba))) (q (q (w 0xce449e87308fff 0x28439c87ff0e6e 0x1d0c39f8b010122 0x237439c47ff865a) (w 0x78c19687ff0732 0x207c41f432d8042 0x11f6511847c8fff 0x5a205fc45d017d)) (q (w 0x2fc39d483f8386 0x22360fe8720817f 0x8405fc73b017e 0x2b8c3d6432d865a) (w 0x2c1c3e1489f8f52 0x19b42f289e8927b 0x1e6a4a2c98104c6 0x2ac4361492d925a))))))) (q (q (q (q (q (q (w 0x23da4b9c20f0712 0x1e7a304c3670c12 0x1ec247bc76115f2 0x28c216843509aa) (w 0x1ea43d682d308a6 0x1d8c1f884ad083a 0x1240de889e9447 0x76c0b881950386)) (q (w 0x12840f1811b1446 0x2ec04f8343065e 0x17dc53d876a8237 0xfc4256841d127a) (w 0x6f4106870a8bef 0x232c2fb81710386 0x2ec1a1832f0446 0x259402485df10aa))) (q (q (w 0x178433489810e52 0x1284048839909da 0x78c0ed809f03c6 0x17de20e8b1e8bbf) (w 0x177c3b08af90f3e 0xd0c01081e30236 0x2ec04f832d0676 0xd5c556411b9602)) (q (w 0x1284256804509ae 0x23d401987ca808b 0x19a44c08729008a 0xc2c2ee85e10bf2) (w 0x1eac171829f0732 0x78c08d879d0ed2 0xd0c19784a10042 0x2c04048832d0676)))) (q (q (q (w 0x173457c86cc8067 0x23dc1cc82e31012 0x12844b94045883a 0xce19680330676) (w 0xcc39c85f71671 0x78c580809f0176 0xcb41a1832f0042 0x1ed42db87b88067)) (q (w 0xff4312411b883a 0x5c40e187b90bbf 0x24e42f185b90236 0x78c048809f0176) (w 0x1d94131833b0f32 0x5c619787a70686 0x1ed430a82511145 0x77a197c2e30236))) (q (q (w 0xcb401987b702e2 0x14d2019c02103c6 0x78c060847d1132 0x5a40db823a82e3) (w 0x76c57981e308ba 0xbc0b8809f03c6 0x11a40b441718e8e 0x1b4c05c8170836f)) (q (w 0x78c176820f068a 0xcc3a380210c72 0x1e9454485348173 0x70c2114171817a) (w 0x27c05d816902de 0x5c43d2833903c6 0xcc3a380210172 0x1f5c1288b0a8173))))) (q (q (q (q (w 0x151c0b7841d0f92 0x24405d89390bc6 0xcec3d281e310c6 0x2e41a1877104c6) (w 0x1efc3e886390f66 0x184a010c0210066 0x5f4393403388a6 0x7f444587890066)) (q (w 0x2bbc1f884a70c8a 0x1240f080650462 0x4b4099831904c2 0x2e601080a10186) (w 0x179c05c828511f9 0x98447e40b98042 0x1c9c22084808177 0x100c10680330dea))) (q (q (w 0x19140fe86d70e56 0x8c457784a70422 0xa0c0f08195032e 0x2840108319115e) (w 0x60e220818282e3 0x205c0fe84a70e51 0xa3c16683c30bfa 0xe441d8829d04be)) (q (w 0x1240f08231062e 0x30c086812d0266 0x842f380a105da 0x65601085e702e2) (w 0xc5a0cbc23303c1 0x2ec0ca81e10216 0x2e601080a10172 0x83c106817b0d69)))) (q (q (q (w 0x42e10786ce8177 0x4ec031805b0175 0xc6413582850186 0x23f205dc0210142) (w 0x3fc18b41958042 0x65413582850186 0x2ee05080210176 0x65610784030d65)) (q (w 0xc64135826102e1 0x1ad20b8c0a10042 0x834031805b0306 0x1b340b880c30276) (w 0x65432286d10066 0x9842538211041e 0x2ec05080210632 0x2e40858795032e))) (q (q (w 0xe544f840638142 0x1d8c4c287a88173 0x1c0c01b871e8177 0x1bca09dc20d03fa) (w 0x299c053826f006e 0x129c32380bb153a 0x18c37287af0806 0x245c538406385da)) (q (w 0x27a41cc89ff1596 0x29c25386450bba 0xf0c02b82428177 0x30c22d810d01de) (w 0x22bc44e88cb090e 0x78445b88ad0446 0x29c05d86dd0dae 0x19442d282e30042)))))) (q (q (q (q (q (w 0xc1c49886470fda 0x26041cc89ff1596 0xafc3278601103e 0x19142ee89e904c6) (w 0x279205dc063094e 0x17042a785ab0fc6 0xfa427284c312da 0x59c0b28147028a)) (q (w 0x100c13182bf0732 0x20c2077c35906c6 0x3bc54889871696 0xc6c11e836306b2) (w 0x29c42018229044e 0x19442b9881f05c6 0x193c30086470fda 0x27fc56583071262))) (q (q (w 0x17744f482bf0732 0x21f2077c4a70c8a 0x30c02c806102f6 0x8cc11880490266) (w 0x2ec0fe872903c2 0x268c35940598042 0x18044f4882104c6 0x129c322864f0bba)) (q (w 0x1861cc830705da 0x16403088ab0d9d 0x18c1cc82ed014e 0x129c4c08ad880b3) (w 0x17742f086450cd2 0x16404881d70616 0x166031839905c6 0x8c402488af0ab9)))) (q (q (q (w 0x24cc27440618466 0x1cc4033873880c7 0x18601080610bce 0xbdc39c848d00c5) (w 0x1ae40428367101e 0x1774010822300c2 0x191c3f68645103e 0x78436c8403094a)) (q (w 0x1cf2030c0590e86 0x188c21d80679312 0x115c1b183590a2e 0x1ccc4da84e5129e) (w 0x133406d867b0e5e 0x49c39c881f1266 0x1d0c36c8021014e 0x131c10287890ef2))) (q (q (w 0x215432280610e26 0x129432786010c8e 0x1643a186d90806 0x284507873880c3) (w 0x19142ee80610122 0x1b643a18403094a 0x16140ea405980b2 0xdc0318061891e)) (q (w 0x191440f81e10446 0x2ee25386510b16 0x2ec0b8c03714a9 0x16405b80710042) (w 0x16404780a701de 0x2ee01b8a58811f 0x23e047820f0d66 0x656247880503a9))))) (q (q (q (q (w 0x299c48b81fd00c6 0x1c40fe86d701de 0x19442c58645103e 0x84053808f094e) (w 0x21f2031c059016e 0x18c085808f806e 0x219a031c06315de 0xdc37b813f133a)) (q (w 0x2d3c433419780e2 0x1c40cb86b906ce 0x21543f686510b16 0x1b6420184a50c8e) (w 0x27f4389423b8e86 0x1294328858b0476 0x18c36c87430806 0x1f7202cc05900e2))) (q (q (w 0x844508063806e 0x1b3211dc059127e 0x19402d820f0306 0xcc02488af0186) (w 0x8cc18c826104d6 0x16e51e88ad03c2 0x13140d5810d0185 0x2bc424388af0986)) (q (w 0x8cc4ef889d1196 0x191440f85dd0446 0xb1436140658732 0x2b2c03281e08307) (w 0x8454e89310732 0x16c45686450bba 0x100c546820d0c8a 0x8ec1c4823b0042)))) (q (q (q (w 0x16c0eb81f280b7 0x18e044806280b7 0x6ae18b88c103f1 0x88c11980e51691) (w 0x2a741cc81f303f2 0x2a340318645103e 0x18c1c481ab0477 0x164010805b016e)) (q (w 0xdc10a86d480b7 0xa0e02b83c284bf 0x84449825f0de1 0x292402c805b0dc6) (w 0x224524425f80b6 0x16402d86e304be 0xec407f80c280b7 0xc04181834f0502))) (q (q (w 0x30e18c826b062e 0x843be88a10ef1 0x97e02d805901ff 0x1e22061c0a10185) (w 0x1d7c02dc05b04be 0x16402d87a10a1e 0x136c216806680b7 0xaac4a540678716)) (q (w 0x262442e81d50016 0xc24131873d028e 0x123c24684c3098a 0x97e3a1872f0e66) (w 0x177412f89171139 0x19442c58645103e 0x8406187390732 0x1d0c546864710aa)))))))) (q (q (q (q (q (q (q (w 0x16c36c80590e6e 0x7d446c83008503 0x19c140809f03ae 0x215402c87370042) (w 0x1b643a18a8d0c8e 0x98c16d406780b6 0x157c07a83c3061e 0x171c2ca822f0072)) (q (w 0xda41ad85170a3e 0x225c4da894f08ae 0x1ce41cc8b47145a 0x1ccc01080a70186) (w 0x12fc0f6867b0e5e 0x1cdc0338a410e8a 0x191440f85dd00b2 0x1d0c546864f0c02))) (q (q (w 0x1de2033c05b0db2 0x26d43a084411022 0x8406187390732 0x1bdc322881f098e) (w 0x1e245468713040a 0x16439b80670187 0x19e02d86d90e86 0x232c26d84410e81)) (q (w 0x7e4111823301ca 0x1ce410c86f703e6 0x2a34322881f0356 0x1ae43bc838901cb) (w 0x1cdc03380b70112 0x16402d86d90e86 0x4ec54e40598042 0x16e46e80a701de)))) (q (q (q (w 0x1b740638899115d 0x27a44ff82630122 0x1acc37288b70732 0x235432285dd00b6) (w 0x8402c875f11ba 0x1b0c26887dc80b7 0x16e10784cd00b6 0x237455480ef14cd)) (q (w 0x19e577877d014e 0x1bc202dc05900b6 0x1e141088af701de 0x29c05bc8dd0dfe) (w 0x2a7202dc05900b6 0x31e05380ef02e2 0x237406380bb1245 0x18c36140bb80b2))) (q (q (w 0x1d7c02d80bb041e 0x16e02c80a7016e 0x16e02d805900cd 0x12ac46e806503b1) (w 0x25040f940638806 0x22b403180658122 0xe645658931103e 0x19142ee88dd153a)) (q (w 0x12ac07484030956 0x8446e840300b6 0x224c524406380b2 0x18e010805b00c6) (w 0x16c031848b0711 0x18c37f875f00c7 0x2374176823a80c7 0x2924031805b00b2))))) (q (q (q (q (w 0xe2402d80630112 0x42c02d80630112 0x18e02d80630112 0x18c02d82ed01fd) (w 0x191202dc0630f12 0x237439c84a313ea 0x97c5a184e880c7 0x207c2ee839900c6)) (q (w 0x2154328858b0c8a 0x237439c84ab0c8e 0x1d0c36c840300b2 0x27b42a4406380b6) (w 0x72c062809b021a 0x27fc516809108ae 0x177440f8601139a 0x128c32286470c9e))) (q (q (w 0x19e1cc84c7014e 0x1ce403380c30e6d 0x84031871311ba 0x100c397873300b2) (w 0x18e02d87430db2 0x1ae202cc05911b9 0x19e2018197101e 0x1ae41c4806501c9)) (q (w 0x215403387370112 0x177440f858b0fda 0x12ac32286510c8e 0x1961cc84030042) (w 0x1ae404481270e6d 0x1ce40328713040e 0x1b643a1806300b2 0x1b1a02cc0a700b6)))) (q (q (q (w 0x16439d820f0b7e 0x16602c873b111a 0x1b2c02c820d1541 0x1c9202dc20f00b2) (w 0x16e02d805903fa 0xc2a031c93f0eb1 0xddc30c406581ea 0x16402d873e80cf)) (q (w 0x1bec57c870a80b3 0x2b84380405b8e06 0x83401b87030e16 0x26e0f384b70a0a) (w 0x1b3205bc1fd0009 0xe6417185cd15c2 0x26c2828a9d1546 0x26e0f384b7016e))) (q (q (w 0x88c15685e112d1 0x6b41cc800503e6 0x1e743e587ab03fa 0x26c34387550f06) (w 0xfc425b8505167a 0x16401081e70972 0x2cf457086e48137 0x141437686e30dd6)) (q (w 0x8404d81e7096e 0x51c186409b80b2 0x8443e3876f0177 0x2a8a061caf7053e) (w 0x1e8c10a8701006e 0x2cf43c481e70186 0x248401080590136 0x8402c809b03ce)))))) (q (q (q (q (q (w 0x8402c81e70972 0x209a04dc09b12f6 0x1ff428281e7084a 0x22dc441888e8187) (w 0x28cc06740c78112 0x215448f83e30012 0x199c21784370ae6 0x114c465886b0cde)) (q (w 0x1b342cc8223035a 0x1b2433986bf0d96 0x79c1cc820f03e6 0x14141f88857018e) (w 0x79c41380c30ffa 0x206c46540c3816e 0x2cf406140cf903e 0x30e01080590136))) (q (q (w 0x2cf459380c71491 0x79c3fe85050042 0x26c06186e100b2 0xe241c7887e8187) (w 0x30c28885570f12 0x1640f3809b0ffa 0x237457087388137 0x12dc2668ad50e7e)) (q (w 0x164010873703ce 0x23f439c40c38136 0x136a063c26b1672 0x3a621680e580ce) (w 0x51c0678607159a 0x2b5439e873f0db2 0x1ce40f384b7099a 0x8402c80c3167a)))) (q (q (q (w 0x16604d8a8f0136 0x26e2ee8a730ffd 0x164061c68d0e75 0x16e02d870880b3) (w 0x1db43d089450e51 0x3fe04d864481df 0x1d9c1cc88bd04c6 0x23f43d487c50f82)) (q (w 0x1640f1802104d6 0x4ee0488274824f 0x4cc04480c90f36 0x259445b80491106) (w 0x1f0431c81fd0e46 0x84093802f0f8a 0x2bc2093c05903c6 0x177440f822307a6))) (q (q (w 0x243c048864503ba 0x78c085839908fe 0x65e10786c882e3 0x52c2934127824e) (w 0x1e5c381840104a2 0x29f20d5c7630f56 0x76c11181ab0732 0x3240388091006e)) (q (w 0x12401581330196 0x6ae0f18965116e 0x26f438b82630135 0x6ac53383991302) (w 0x235432285dd103e 0x1104400409b83c6 0x22dc0e1870d0092 0xc344b287d30296))))) (q (q (q (q (w 0x1ebc3d080ef15f2 0x78c04d87cd0eda 0x3be07f84a28137 0x9ac47e88a10135) (w 0x26e02c81270042 0x23f404d81711539 0x26e02c802104d6 0x124099813b0191)) (q (w 0x1e5c5338965116e 0x3fe0f1802f0f56 0x1e7c3ce8afd0e01 0xdc048841f13fe) (w 0x12409980c90516 0x78c0178965116e 0x4ec40e871c8277 0x215407f83991302))) (q (q (w 0x191432385dd103e 0x3fe13681e311aa 0x2b8445b8b450fa5 0x27044c0413b83c6) (w 0x4ec39484c7038e 0x1f343d787a105c6 0x8431c88a101fe 0x3fe02c809b024e)) (q (w 0x16209dc8150945 0x27c59641718c72 0x83c06781df0d9a 0x191401781e3153a) (w 0x5c408581811086 0x164093809b01fe 0xc3c13187608137 0x3fe2298b50819f)))) (q (q (q (w 0x3be200826301dd 0xe6407785c90e61 0x26d43a0412783c6 0x27c1858b45091a) (w 0x177440f88630122 0x1cf41fa84a30c8a 0x78c1cc80ef0e62 0x16439f86390e72)) (q (w 0x2a204dc09b0e86 0x177443180910422 0x2802054c8d50c8a 0x2d143ef84a3036e) (w 0x4cc024896505c2 0x24404481e30196 0xb820d5c863013e 0xac017804912ca))) (q (q (w 0x218c048809f0356 0x1640f180210152 0x26c41d809b02e2 0x26d2054c09b0dfe) (w 0x1f7c3a084a312c6 0x3bc04f8731168a 0x18e439c8399024e 0x1cfc25f805903c6)) (q (w 0x26c05487430e8a 0xc2a04dc059017e 0xddc15040a990b2 0x2fe26a844509ae) (w 0x7f402489650e41 0x78c07d80cb0266 0x179427680ce81df 0x2604406866d0f3a))))))) (q (q (q (q (q (q (w 0x83402d40cf8732 0x27c0f181b70bee 0x16404d863910c6 0x1640f1809b10a2) (w 0x6ec0b5405b8042 0x240413f4127883a 0x1eb412882d31376 0x33c3d587970ec6)) (q (w 0x49c25c893d07e2 0x1244b28005044a 0x26c4318091013e 0x8402c863903c6) (w 0xbc0448a4a819f 0x5c015802f019e 0x33e02c802100b6 0x18220b5ca450971))) (q (q (w 0x1e5c3b187ad023a 0x83c366411d8d8a 0x114406879c82e3 0x88c00284b9023a) (w 0x1240ed8965024e 0x24b44318091013e 0x23f401580cf03c6 0x16402d802f04d6)) (q (w 0x292a022c0210136 0xbc02281df016a 0x1640f1802100b6 0x218c04f8b1e808b) (w 0x33e20e887680b7 0x1c407780850d8d 0x78c3db84b9065e 0x1d92077c8a90f4e)))) (q (q (q (w 0x78c3cc80ef10a2 0x26ec22e872081df 0x46c57186170cd2 0x20bc20e87650f72) (w 0x1ed43db80ef104e 0x11445487a703c6 0x3be01080590136 0xbe407b80690c91)) (q (w 0x17743f689390612 0x9ec0a685b30b6a 0x29c1718251061a 0x1c82034c26307ee) (w 0x185c33489bb0906 0x209c20e811b0f72 0xbc3b280690f32 0x1e9c07780170056))) (q (q (w 0x1a143da87b71152 0x26c0f180450ea2 0x1bda022c02100b2 0x1cc4186814b019e) (w 0x78c39e873f018e 0x214445487390e6e 0x107406340cf83c6 0x31e0f18827105e)) (q (w 0x1cc447e80690e71 0x33c00b802f04d6 0x19ec39e80c70e6e 0x26c022873f0e5e) (w 0x8602c81e30042 0x1c44107899b0da5 0x1663a38045841a 0x14cc01340218042))))) (q (q (q (q (w 0x26e128885c80d3 0x31e38382510df5 0xf9a029c0530505 0x135c216835710b6) (w 0x28ec13340cf89aa 0x3de50b874c81df 0x46e0d6882904f9 0x104237857f0369)) (q (w 0xbcc1f1411d80ae 0x13541bd8664824f 0x6ae385850509ae 0x6d626b8b290cfd) (w 0x198a06bc10301ad 0x26cc121410380f2 0x13a426288248377 0xc5427341c3890e))) (q (q (w 0x28bc13c41d7904a 0x28120ecc40904a2 0x1ae2119c4d506f6 0x7e211dc37b0432) (w 0x2cd206bc1f301ae 0xb0424341f9810e 0x1e4512425f8586 0x9d604388d284db)) (q (w 0x90c1e2818b0239 0x9ee1ce89468317 0xa0635e87eb0d89 0xa0e39c87eb0e61) (w 0xa1614e8377146d 0x291c18c81090762 0x27520b5c16b0fd6 0x160c0738a29028a)))) (q (q (q (w 0xa3e353879b0517 0x10ea14fc40f13f1 0x6741138a1f1356 0x67628b88310c46) (w 0x67426184271371 0x133414f82a50096 0x840aa81eb041a 0x15cc322881f102e)) (q (w 0x9ec32388550ca2 0x51c253864f0c02 0x48c1e2419d881e 0xf8c12982a30d42) (w 0xa3c0a3840f033a 0x1fb442a860104f6 0x1944323864f0a5e 0x13a20cec021094e))) (q (q (w 0xa3e26283950e36 0x4434080e70ce1 0x1a54145877c8557 0x191c3f686510a5e) (w 0xa2e327860104f6 0xa2c50c80f70339 0x1fb4300828f0556 0x191c327881f0a5e)) (q (w 0x8425386450ca2 0x27407340f783fa 0x6762c5852f1572 0x2742c4855901cd) (w 0x6742ed807510ce 0xefc20c83990a96 0x676041812304f6 0x67430285ff0bf5)))))) (q (q (q (q (q (w 0xa9402587c51176 0x1a243d087290106 0x8407b86ad0f16 0x109c27340f783fa) (w 0x121430185c51316 0x2ae4458829f143a 0xd6403081d5081e 0x1614383808306c6)) (q (w 0x83434987010df2 0x162c322881f02aa 0x14bc155864710aa 0x18601084a70ca2) (w 0x1a620cec4cd09a1 0x924122874d11ca 0x83437e80608493 0x13141ca84e880c3))) (q (q (w 0x1860ce80608517 0x180c40d8acf0831 0x64391814703aa 0x20c48a81951162) (w 0x1a543be87190246 0x1fb4155824900c2 0x191c40f858b0a5e 0x7f425386450ca2)) (q (w 0x1d2c010815503d6 0x7f410684cd01ee 0x160c2f8841880c3 0x19442d2806081ef) (w 0x1d407b4061894e 0x170207bc12304f6 0x3da0cac4e7084e 0x48c48a801d05aa)))) (q (q (q (w 0x1a3c36186bf0d6a 0x193c30085a500c2 0x924328852f0556 0x8425386470fda) (w 0x2752030c20d041e 0xa3e51480f7800e 0x48c48a80e70b06 0x14bc010819d0d26)) (q (w 0x83432387ed0ca2 0x129c327860104f6 0xb3c1c6867e833b 0x676106819d0e02) (w 0x9dc2a685370051 0x1c02882fb013a 0x1d42c18845078a 0x48c48a80e70106))) (q (q (w 0x67434a871d152a 0x191c3f686510a5e 0x180413d806103fa 0x27601084a70c9e) (w 0x133401084d10d25 0x275c548419d841a 0x15240148039055b 0x239412a83510a66)) (q (w 0xb8624881c901b2 0x14cc31e84c30bd5 0x275206cc0d90052 0x230c06c848d159e) (w 0x1fb42d28645103e 0x14bc07389150c8e 0x193c300812313ce 0x129c328858b04ea))))) (q (q (q (q (w 0x2a4426f863c85e7 0xbcc11489d501b2 0x162c32282e104ea 0x39c48a86470fda) (w 0x48c4f386510a5e 0x366253864f0c02 0x9cc1e189e91319 0x15242d4825904ee)) (q (w 0x239400483510a2a 0x1c1a073c4910392 0x13340ce80d909a2 0x6761ac8363041a) (w 0x67434a80d90e45 0x7f4010836306b2 0xe7422c8540833b 0x147c26184e909ce))) (q (q (w 0x966145836f0bde 0x6743be84d10e01 0x14bc15584cd013a 0x191c3f682490ca2) (w 0x1841068021094e 0x200c5758180813b 0x1c246805104ee 0x160c51483c505f6)) (q (w 0x1fb4322881f04f6 0x1afc32786010c8e 0x1b0c0418123122a 0x60625386510a5e) (w 0x6041b180d9032d 0x1a3c36181230172 0x18041078061013a 0x194429782ab0c9e)))) (q (q (q (w 0x129c32387ed0492 0x27641d140618042 0x146c2f9898b09d2 0x8435282a50096) (w 0x1b1c34287510ef6 0x1234172800d041e 0x160c514894305f6 0x191440f808300ea)) (q (w 0x1c8432387ed0a5e 0x1a94253865103fa 0x2a2c121409d8042 0xb5404e41818166) (w 0x1843cc820d0e0a 0x2760c584e680c3 0x1b3c3868735059d 0x186030820f041a))) (q (q (w 0x62e01480931425 0x207c2cf85fd0375 0x1c320cbc5510aaa 0x262c0ca419d859e) (w 0xa7c00e80190c06 0xd8c24780e705c2 0x207c2ee858303aa 0x180442a858b0c8a)) (q (w 0x14bc05988f90c9e 0x1fb44d681230ca2 0x39e04184a70c8e 0x28a413d848d0139) (w 0x27604189ad0246 0xd8c06cc0d90f8d 0x83459f815b013a 0x207c3c7868b0eb6))))))))) (q (q (q (q (q (q (q (q (w 0x193c30085a50c8a 0x48c328852f0166 0x129c32387ed135a 0x274204ec2110106) (w 0x20c0a3801d0046 0xa3c1b180d9000e 0x23e404e8229044e 0x39c32387ed135a)) (q (w 0x8443ad868b0f1e 0x129c328852f0166 0x1ef43ec81230106 0x18401088710422) (w 0xf5a030c0610f0a 0x111426d409d8fca 0x1a4c268800481b3 0x83c10681fd0d1e))) (q (q (w 0x39e03084cd0042 0x17a0adc48511f5 0x7943f54195899a 0x9ce1ce88248377) (w 0x123c45f836309ce 0xa2e4d681d510ce 0x9ee13d89d505ed 0x155445889490515)) (q (w 0x167c40f87e50fda 0x6b4537859b0b3a 0x83433b86f90106 0x75c08e8652851f) (w 0x90c05c89b3073a 0x16742fd8667137e 0x47637e86770df2 0xbdc24689370e11)))) (q (q (q (w 0x75c1ce89b28557 0x1b216ac9bf0486 0x121c036c1a1076e 0x136c216845314f2) (w 0x48c155835706c6 0xaae37e86770df2 0x19bc2d2852f0301 0x4743f687090556)) (q (w 0x22dc4b280490096 0x7f4002808303ca 0x70a08ec6d50246 0x1b641281d700da) (w 0x6ac106828f0239 0x24c0ad411d841a 0x136c216806d08e6 0x9ec0ae835706c6))) (q (q (w 0x17a430088f90166 0x167c2d085a30aaa 0x48c0d6814514de 0x1b604189ad04be) (w 0xb541b182d10789 0x1401b811c8127 0x47603080e703fa 0xbea0a2cb1d1405)) (q (w 0x684165415b84a6 0xaa441882d307fa 0x12342618281073a 0x114c49b88cb090e) (w 0x1b435981e50d96 0x1afc33981230516 0x26b43f286cd0d76 0xa02036c0830fda))))) (q (q (q (q (w 0x7c359839903ca 0x180405988b10786 0x90c2cf85a30aaa 0x20c03681b105ae) (w 0x1ad458786cd0246 0x2e40d88092803f 0x7c2ce85fb0486 0x1b3435d86bf0ce6)) (q (w 0x7e09186b5161e 0x6b435981e50301 0x19bc2d2852f0486 0x1ad458786cd003e) (w 0x20c107820d023a 0x7e03080e70246 0x14fa036c2230345 0x1b400f4093889e))) (q (q (w 0x24c2e0401f80c2 0x7f401b800480db 0x834382820f0d8e 0x21ba00fc061003e) (w 0x7c3ee40938842 0xf7c21b894a8173 0xefa073c4c507c6 0x166c40f829704b2)) (q (w 0x2e208ec5a30c02 0x2a8c03080b7006e 0x201c47240b7803e 0x180c00c82550166) (w 0x1205cc0830922 0xe2403081fd0c1a 0x7044004061816e 0x244e940b7854a)))) (q (q (q (w 0xe741dc8915015a 0x72445f889d11ca 0x1fb40ea848f0922 0x191c40f858b0a5e) (w 0x129c2c186450ca2 0x20c33d872f0e86 0x6416889f282bb 0xe7405983c509ce)) (q (w 0x154c2fd8667072a 0x123c041809d1072 0x2e42c640198392 0x641b382210e7a) (w 0x7b4266867b0e5e 0x6408c89a08033 0x452025c6f70096 0xd9c00c809d0aa6))) (q (q (w 0x12c15286b90232 0x102c59840198106 0xd8c110873d0b1e 0x1334397873306ce) (w 0x2e649b873e8097 0x12c08ac2f7091a 0x207c29687ef135a 0x7542c085890b0e)) (q (w 0x6604181ed0032 0x207c025c9710e7d 0x1c4c0e381d50b02 0x1a5c39d80830032) (w 0x199c05c40198042 0x2c439e4181891e 0x2741ab84db085a 0x1a5c041818110aa)))))) (q (q (q (q (q (w 0x60603087370042 0x130c05885bd11c9 0x9cc27441a3891a 0xee40e141ab89ce) (w 0x12340d188870222 0xd8c26d842d0356 0x26b444d811506ae 0x14b429587ef1162)) (q (w 0x16242c3881f0ab2 0x6940c081d50b02 0x19ec39787330032 0x1a5c39d87370106) (w 0x27200cc0610042 0x60645f866714d6 0x7542c4852d14d9 0x192c39c83990302))) (q (q (w 0x1cf44a687310836 0x20c00c874115aa 0x1cec39b815d099a 0x6603080210d2e) (w 0x1cf40c0c2550c05 0x19ec39782210b1a 0x1ae20d1c1c7099a 0x199c3f6897500be)) (q (w 0x12440e387130172 0x133404181d5091e 0x8434b873b02ba 0x17c38941c18db2) (w 0x207c26680b9098e 0x14b408a83670d72 0x7042c08589103e 0x1a5c39d815d0106)))) (q (q (q (w 0x1fd20e0c6d90042 0x7043a081d795aa 0x57426680190db2 0x8434b873b0e6e) (w 0x1fd436c401980c2 0x1bdc11d8a0482bb 0x1d0426b8b0f09aa 0x191440f81148383)) (q (w 0x8ee04186470fda 0xbbc28f84c30a85 0x101c11083dd0b1e 0x1ccc0f6873d0296) (w 0x1fb44d688550e5e 0x20c3a184a70c8e 0xd9c1b180210d2e 0x1c4a12cc1cd0e76))) (q (q (w 0x136421682590096 0x207c2328513099a 0x129c11d83570c8a 0x8434b80190e86) (w 0x2652025c0610e6e 0x88211dc38d06f6 0x52c00142218b1a 0x19ec39780db0e7a)) (q (w 0x9660f68003899a 0xf1449a82d30ca9 0x180412c86b90232 0x3439c81150cda) (w 0x20c17d80751286 0x9ce01086970e76 0xa426185170a61 0x1c16b82d30356))))) (q (q (q (q (w 0x2acc05983c506d6 0x17f40ca86b90232 0x176c2ea881f0a5e 0x1cbc39982730ba2) (w 0x2d3c36c80830cf6 0x6ae01086970e76 0x24d40ba81210365 0xcac227853f1352)) (q (w 0x146c39885c50afa 0x282c12983d9090a 0x19ac2f4873d11de 0x3439c86670cda) (w 0xbec03a8943022a 0x19ec3978733135a 0x2e208ac4c70106 0x81408a85d1103e))) (q (q (w 0x2d3c0d58713098e 0x45639d80210d2e 0x4541b381950d71 0x6ec39841758e76) (w 0xbbc39c83dd0812 0x1ccc505854305c6 0x21541ac867b0e5e 0x131c0a680b90cce)) (q (w 0x2e433387ed0db2 0x5d438984c70e7a 0x73408a8b4f0db2 0x8400c87370d2e) (w 0x12e02580610e76 0xe0f6800d0005 0xb6c01485390b9d 0x2cc02889eb04ee)))) (q (q (q (w 0x5f205cc2fb078a 0x1c4c10286f7108e 0x46435c8003022b 0x345a786d90172) (w 0x14bc3a082fb00ea 0x1fb432786010ca2 0x20c3a184a70c8e 0xe01086970e76)) (q (w 0x52c37b8441016d 0x1cec1b386b90e7a 0x1d045a786d9022a 0x1cdc00c804b0006) (w 0x2d3c0ae400380c2 0x2de2668ad50e82 0x18400c804b0006 0x24d4088853c8007))) (q (q (w 0x1ce43f7832b138e 0x219c4a185890b0e 0x19ec3978733135a 0x662c187430106) (w 0x180c05884670b81 0x162c3f781d5135e 0x164400c85db0bae 0x2664398825504a6)) (q (w 0x1cbc399840b129a 0x18c42fd856d0cf6 0x2742a988b10cce 0x1a5c39d873d0106) (w 0x6543a140198e6e 0xa0a025c6970b06 0x14b408ac94311de 0x71c0ea858903ca))))))) (q (q (q (q (q (q (w 0x20c39e804b0e26 0x12e34b85830e86 0xe6439881bb0e71 0x5761e283bf05a6) (w 0x1b6402586b90232 0x20c04e85fb0032 0x1cdc34b85830e86 0x18400180210e76)) (q (w 0x1cf42038ab68033 0x19442c584d9085a 0x20c3a18513094e 0xd5c23280210d2e) (w 0x71c4b381d48097 0xbbc5a18713098e 0x20c39e840b1332 0x6400180210d2e))) (q (q (w 0x1b620bac0610e6e 0xc1118175164a 0x18439b80190096 0x68c21985c08033) (w 0x103c29381490a36 0x1cf40ea8ab9053e 0xd8c1ac858b10aa 0x129c2c186510c8e)) (q (w 0x19ec39787330e86 0x1cec39b86970106 0x12e06d802100c2 0x12c56a823309ad) (w 0x12e00c84cd00c2 0x7020bac4a70e85 0x274323817515aa 0x5f6266808306ce)))) (q (q (q (w 0x1a5c0be804b0d71 0x64010873b0e6e 0x7cc389404b80c2 0x19442c581d5038e) (w 0x8434b808302ea 0x1d0402586d903ae 0x133403087370032 0x2b2200cc0030446)) (q (w 0x200c39e873f031e 0xefc07a82d709c6 0x2b405983c50a52 0x3412c86b90232) (w 0x1d0c39982fb00ea 0x194429786450fee 0x191c3f6864f0c02 0x1a5c39d808302ea))) (q (q (w 0x11144ca404b8042 0x144c535804a82fb 0x138c09e404b88ca 0x282c4ad857900a6) (w 0x81439e814d080e 0x131c115822d03de 0x26b45a7804b0e26 0x19343f686010bd2)) (q (w 0x5d432286470c9e 0x19ec39787330e86 0x8439b86970106 0x18439d80190006) (w 0x14e02f86d88097 0x5da02fc4cd169e 0x1704227853f031a 0x1234129851b0aea))))) (q (q (q (q (w 0xbdc17d8075035e 0x63604187ed135a 0x57636c85fb02b9 0x5743f281cd0319) (w 0x2d3c39e814d0296 0x17c35c811906ce 0x19ec397873303da 0x17e39d86970e6e)) (q (w 0x1fb40ae81211391 0x1cbc39981150ba2 0x71c26380830cf6 0x1b640f2822d0456) (w 0x146c0364115829a 0x1b60a684c70396 0x4841dc882509c9 0x1cbc2a9866714d2))) (q (q (w 0xd641b180830cf6 0x5740f7806c82bb 0xd8c1ac84db085a 0x1ccc39e811506ae) (w 0x1a5c39b867b0e5e 0x1b640f284c70446 0x17c389822d169e 0x84030873b0096)) (q (w 0xfb2025c0190006 0x2d0c001405f831e 0x2cc15680ac80db 0xd442a4853d0242) (w 0x8b439e814d0396 0x1b438984c70456 0x191c327852f0c02 0x1cbc39981750ca2)))) (q (q (q (w 0x1cdc34b80830cf6 0xc01080610e76 0x6402580b70032 0x18343c4400380c2) (w 0xe00180198712 0x212c05980090171 0x186083883e8097 0x1a4a036c9e11215)) (q (w 0x1a3c34a8215006e 0x1ca205bc2170406 0xdc34740b98406 0x45610182170d2a) (w 0x1aba0aec0370d9d 0x5743864175842a 0x1374176800282bb 0x50c21c817e831b))) (q (q (w 0x68e13185de832b 0xfaa0d5c2e30101 0x107c02d41cb848e 0xdcc467405b805e) (w 0x73628484d709aa 0xe220d3c1a714ed 0x3fc38781d7806e 0x1f1c0fe800503db)) (q (w 0x8ce10887d50f9e 0xf720cac3ff0329 0xdc3664247848a 0x9ce0f384b684b3) (w 0xa3213dcaa10d95 0x2322140c33d1226 0x2ec3e7428383ce 0x2ac3d881e70f8e)))))) (q (q (q (q (q (w 0x844378876f0682 0x8cc141818d0466 0xacc37840ab831a 0xa0410880ab0d5e) (w 0x2ae0c682330156 0x2ee283820f01a1 0x135c59483730541 0xe0422284d881a3)) (q (w 0x2ac28380d08467 0x147418540ab831a 0xa0e2b381508503 0xa2e10881ed0f9d) (w 0x1e2414582110f8d 0xa2c10887d48517 0x94420483dc8517 0x2ac28587f4851b))) (q (q (w 0x632055c28b031a 0x2102055c0ab0176 0x1234036428b83d2 0x4a428d856080db) (w 0xa3e30d872a8253 0x139c27484550bd9 0x130c262806c853f 0xaae4ab86a88553)) (q (w 0x24da156c0911271 0x6c412142b394b6 0x78c0b942d5823e 0x137c40c80a882e7) (w 0x13443c442db8446 0xb86108887f0712 0xaa427489d9053d 0xbbe1ff87cc853f)))) (q (q (q (w 0xdc38680ff0f89 0x1ca43e6820f0d9e 0x2572179c2250156 0x10540b24303882a) (w 0x3c0098675035a 0xc3e54984a482cb 0xc5648e886b02a5 0xc4e1c283810625)) (q (w 0x89c4c585670629 0x6b448386790e32 0x14431d4315844a 0x6b4391891f062a) (w 0x17a411286d7082a 0x194432683850ae6 0x6345a1830f0d6e 0x83c179822505c2))) (q (q (w 0xe4419f83ce862b 0x68c16689b50e2e 0x1c7c229847705b6 0x78c11188ed0e4a) (w 0x63409a8385047a 0x191440f87f70bba 0x1adc187864d0bd2 0x2d0c54982250d2a)) (q (w 0xbcc11282e1062a 0xbbc3774135841e 0x8c40e241a38606 0x7160f181790556) (w 0x133436784d110f9 0x157c0a481288463 0x1a2155c48f0392 0x13141f189c704a2))))) (q (q (q (q (w 0x9d403c81290abe 0x247c46182ab03aa 0x97c0c683b5028e 0x1c1c034c1ad0486) (w 0x8342c586d50df2 0x191c42a857302ca 0x19442d28645103e 0x4d41078231094a)) (q (w 0xf8a094c0ab05c2 0x1a60a38069048a 0xaae26684d10d91 0xaac03484d10d65) (w 0x15cc42a81650252 0x191c40f85a50b16 0x8c425286450ca2 0xb8409a84cd0156))) (q (q (w 0x9bc5a04129841e 0x6ae24f81aa85b7 0x6d2177c49d13d1 0xfcc58141b59056) (w 0x5ae190816a85e7 0x342019c49b0065 0x541d040d18a12 0xc561fc83488607)) (q (w 0x5fa051c3fd0145 0x12fc154417f87e6 0xc5e24489108553 0x65218ac4970629) (w 0xb8c18b4195834a 0x26c21b8302862f 0x131403681d307be 0x24dc01984870986)))) (q (q (q (w 0x1fb4322881f08a6 0xce466864710aa 0x4a2036c1fd0d29 0x2bbc04dc0ab0346) (w 0x215403487228253 0x191c40f858b0ae6 0xc3c20a86450ca2 0x4d40fe86e10cf2)) (q (w 0x1a6094809b041e 0x23344dd84150dd5 0x167c40f8817061e 0x26c09480690b36) (w 0x154079847a80d3 0x121c26184c5054e 0x24dc23b84730396 0x9ec04dc25f08a6))) (q (q (w 0x19343fb881f0bd2 0x3ce1da84a50c8a 0x101c094c2ab0e0d 0x68c07982428347) (w 0x2ac09a8231041a 0x3ce0c682e1041e 0x114c0e580330251 0x97c3fb84cd076a)) (q (w 0x4a62528645103e 0x684094845d0e11 0x8340d180f30362 0x21a410780690462) (w 0x63405582e1026a 0xfec0e281a281e7 0x167c40b88cd07e2 0xb84055823101e6)))))))) (q (q (q (q (q (w 0x21a4034820f08ca 0xed404d872480d3 0x207c3fb818d041e 0xc3c32685e90c8a) (w 0x90c03481fd0e52 0xcc391409b826a 0x1c543948719099a 0x26c0d881a10e4a)) (q (w 0xed409a81fd152e 0x1a410782e1031a 0x7f418787288067 0x1a4019859f102e) (w 0x13da034caf50067 0x126c26e87cd167a 0xce0348033092a 0xed417084cd053d))) (q (q (w 0x191c3f6852f031a 0xb54322881f04be 0x125425386510b4a 0x14bc4c889dd0066) (w 0x129c32387ed0ca2 0xf8a034c4950066 0x26e1228753080e 0x1b3a079c0010155)) (q (w 0x410780ab011e 0x11dc02885ec811f 0x1a2028c453136a 0x83c0478b430106) (w 0x144392408f8066 0x1fb42f489150552 0x191c326881f0a5e 0x8fc54a86450ca2)))) (q (q (q (w 0x129c10783b5047a 0x1c640008083003e 0x89439487150cf2 0x13741768229044e) (w 0x23c17084cd0066 0x1460478aee803f 0x20c028820f00d1 0x18b200fc033003e)) (q (w 0x4c1f740338ad2 0x2be434d4051802a 0x1a619083370d46 0x5ac3548af90d45) (w 0x1aa2047c6ab0d4a 0x1a8419986a500d2 0x1a3a034c0010156 0x14140da8129841e))) (q (q (w 0x1a435582110d5e 0x5fa034c0010156 0x238435581ad123a 0x135a09ac6a702aa) (w 0x4a209ac1350a0a 0x1a8435481350716 0x84435780010156 0x1a6c20e808e826b)) (q (w 0x24c43781e5050e 0x1a410886af09ba 0x2ac35081350d22 0xa6c3c240698002) (w 0x2ac0f384dd0042 0x1ff2047c0690002 0x7b439541358a0e 0x141c28587d503fa))))) (q (q (w 0x426e80210ffa 0x68e1088069011e 0x843fe85070f9d 0x8440d1800109ba) (w 0x1f1a0d1c069011e 0x13740108211026a 0x68c034808f0002 0x110453040698eea)) (w 0x83c38686cf011f 0x9ac509041a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,119),(1,1144037464882536566),(2,16711630906),(12,252),(13,1261048029985841157),(15,69826572361793),(16,139653010366582),(18,9740061028098951421956),(19,9740205143287027277828),(20,9740205152083120300036),(24,16980353181),(25,3006759),(27,12550774941),(32,14942214005766452543494),(34,17046683713),(35,1878063173933506605),(36,11678236816),(37,3925393985485653871756437195514511943075569684),(39,13577312604388730216457),(40,1612353544764841991),(41,75262532060427552299679784),(44,2080894),(45,1085478023464296601),(46,779191463132700736),(47,108203214782563847118512175),(48,132503500562568),(49,138551014989852),(50,103367511432038389123637279),(51,139103053717568),(52,69827041959960),(54,102264782463000),(55,124824616366432827151122451),(57,1603343596529229865),(58,1531274456545304595),(63,1139547059999383672),(64,103367511472574634396368969),(70,11543543873),(71,9445872508951267221661),(73,136903694819497),(75,93091752708838225302855700),(77,1603347995381227556),(78,1878051627852922900),(81,279807698323495990643430916169),(84,7748727257969558015385141793972246),(85,1121466134123159617),(88,13134590746619499847716),(91,83571272851480),(92,102262970974273),(93,139104932864065),(94,139648446742593),(95,140754468642989),(97,1835104),(99,900814489178906668),(103,633901768509583003672350588969),(104,16980517089),(107,14631264412),(108,139102986543277),(110,1531270608053346333),(114,139104060350528),(115,32519827695370398645336601050457457119171851878404),(116,139102515994688),(119,30830265051111516765470724),(121,136897721180225),(123,3136320311642674094089),(125,7969822189595405746312),(126,140203706007647),(127,4685981958111746334765),(128,117658147291287),(129,186923151433747),(131,1507487),(133,136349911810113),(138,779206306807947288),(139,1139547610023649464),(141,279803768797938281253171437600),(142,240212319150661702159406772497266782716208152337055750),(147,107598235323384023495245845),(148,85772108046360),(149,1947304459941199242945950717706246),(154,9335169526510872625217),(157,197370458325096),(158,309076906121601301258089040357806652697007622562496518),(160,89464347790447414392070149),(162,626469296924559849338568941680),(164,13134550210373489074181),(168,161631296618535),(169,161635054764071),(172,849262534061933689622128803881),(173,12544240884268099280916),(174,1116995519978504220),(175,8855392028460266627097),(178,10921229162901490114567),(181,628950013702551278179738648745),(182,1153057858343862337),(184,131951865233473),(185,1044931881915850888),(186,1134990673343520792),(190,1139541012483776576),(191,38387564223370526038818852),(192,119989614221898740826267654),(193,1139532212229275676),(197,11964390700142657106755474702746042372),(198,123153826103381),(202,4685981958111746170921),(203,695760689642557540473227427872),(206,76776124715046117282086956),(207,21103786607843360405955800021114101766),(211,111225344864159682825560109),(213,12618036868861838139465),(215,462835196582496216241012476563968424615942),(218,140754468184148),(219,828757450534666376),(220,10330460425648139870228),(221,136903627710633),(223,76473450466227645872185513),(224,1153060609538785344),(225,519972560543231193803855317375378369150982),(229,13208400242012188368963),(230,1139547061341659256),(235,16912965805),(236,279804977650024972130093441094),(251,120409275457693),(252,14500672116392252841990),(272,14610379787920023584796),(281,1153060607928934573),(284,17114325136),(285,139103053258816),(291,1603340847951945795),(292,186931205046339),(294,38387564205351178317865007),(299,11953868503918762827780),(300,1080966726516867100),(303,210015244378174),(306,179226167279687),(307,179227241021511),(308,9371725181457273405468),(309,1638599),(310,186922681532435),(313,140754200232089),(314,1387164216271978501),(318,12987016787982039982112),(320,465525885967543574622971761577934740127748),(321,218256145448999),(322,1139531116745236680),(325,9335174025162698072217),(326,13134590746619500208201),(327,1134993426082177082),(328,136347965653111),(329,9150580424255361155100),(330,1153061159563403390),(331,1585320401457225760),(332,15089995133836471926812),(336,1786060),(338,12550643856),(340,6896333739189557541592742880313364),(342,12618253054838091456582),(343,140754468872365),(344,544994935452770340),(345,2576168111189487145892564622147646),(349,76473708635020753642586156),(354,139103053717532),(355,102815880953900),(356,139104932053056),(357,279807698175818435469571915808),(359,9372085536504652988589),(362,11806425149670294757393),(364,12396644407632368042000),(365,92366560895049),(368,2064449),(373,1135009920971669548),(375,12618144956902162473030),(376,107598235323379625314517013),(377,4685981958111746457645),(385,2576128491667399616553449010085904),(390,4381456082568430915963916080717860),(392,122610110881976),(393,139103322218524),(394,4464598511229094699049),(395,3991987215448883050388356253235813164773326852),(399,968391031631978653),(404,12987016787981905403921),(422,128150638308093626264731674),(424,1769950938648330244),(437,12987016787980898795549),(438,99136086636484344456749124),(442,1693423287000768553),(447,17047715966),(452,2064540),(457,2150175607069896720337866078683142),(463,2576128491667288936085706539925510),(466,12913288357382577635358),(471,1008928926708973726),(472,1144037465621479582),(473,1144037465621446814),(490,1148554810351878313),(498,16912416833),(499,13134568226422339960873),(520,131954817966121),(523,2064556),(532,15237542090670196015154),(533,15237560104519016996906),(542,9445872500154570547400),(545,279807698323486981245152862244),(552,111225344855154133039439913),(558,102815948415129),(559,13503584177088541573166),(560,13503584176538450182190),(561,16108085422),(564,97318390276254),(570,1603389776487841893),(578,1842008532686258180),(585,1896082521251790898),(605,1116958682178224156),(606,1153058407294771353),(624,76473302838226913200767149),(629,12101532526851584983057),(630,12618104422856248696854),(636,95118292877370),(650,1751936540138848260),(652,193137991266184144307630505990),(653,1787965337157812228),(654,215425143324316050159313223684),(655,14794766178158820032578),(656,14610172612439680614406),(657,14351918195407746891782),(658,95668317429913),(659,36573843421020160293896212),(662,3514709),(663,3547417),(668,3350793),(669,15237582615369187237914),(670,14462598659850004201478),(672,14794640053176776130566),(673,1878068122742308914),(674,77682892871232035357130921),(675,3481929),(682,3449113),(685,1715930838636208196),(687,14093884496544901898271),(689,126034354072506568654004260),(692,3350823),(695,3449129),(696,36574175336292354722398233),(697,3547433),(700,1582186420220897410657437207363590),(705,544986138151256089),(709,3547445),(713,1245208),(715,3350847),(722,3547457),(723,117659287871532),(725,3252549),(727,3252551),(731,108203546837467422882717769),(732,3481959),(733,3514697),(736,14610298737421724516418),(737,1080981566299963495),(738,15053020595190753755202),(745,34897455101275552323147618288940118525485949198342),(746,3449173),(748,1531332185201221714),(750,3383639),(756,3481969),(757,14499618272979467206722),(768,3514721),(769,1787965339372404740),(773,3449189),(782,13208440776058035019814),(783,102814873813036),(784,13134590744420476624937),(788,13134568226422339772457),(789,13540261456164526620678),(794,13208440776058035019846),(795,12618104422856248696902),(796,14429790361),(798,1860053724232826930),(799,10330613546385800347668),(800,2292174757820739162940200003551238),(801,279803768023152512159233417241),(812,1157564209166270528),(818,1139541012483276844),(833,4464643542276626882582),(847,9445872493006939201620),(864,9335047913369357680668),(880,102265856204840),(895,138555109081153),(916,12483231802),(954,16643981377),(956,1523868),(958,14228602964),(960,138552692867137),(964,2064570),(966,102),(968,1144050659156230263),(970,12483526721),(1007,16107118697),(1008,139101979648157),(1011,3088741),(1012,262470492037476332790507159556),(1014,3416405),(1015,3481957),(1016,257511175503540295367609548808),(1017,4464621008333893345312),(1019,3383655),(1020,828759099802067089),(1021,1153058408100077721),(1022,140754200207513),(1025,193140408490553001469529890820),(1029,17181941869),(1032,139104060350621),(1033,8117409660680814141588),(1035,3449209),(1039,3383679),(1041,111225861386506744732852297),(1042,2576145827663652890332513010057222),(1045,140754468642973),(1046,14362804376),(1047,1121513418694000809),(1048,2150158270771006118235229424582662),(1049,292188005484524000307753648198),(1050,1153058408234655928),(1051,122610177507483),(1054,1693419988264558695),(1059,797230050293841964),(1060,76472417245868944180584596),(1061,12544222866020157857812),(1062,299617156988159718045254025248),(1063,34155954888303855178162196),(1065,1121506820483260569),(1066,3416421),(1070,13134626772667739963428),(1071,828758550314819720),(1072,207261297573908),(1074,1697907642758103060),(1075,12545173129390964637716),(1077,38387564223370526038818857),(1078,1153060609002799277),(1079,136904768684201),(1081,120960574455877),(1082,140754468634821),(1084,140754468831325),(1085,140754467790941),(1086,136350985551937),(1087,16912842817),(1088,140200283406486),(1090,1148557009912398040),(1092,106390084321065884673318929),(1093,12483657793),(1094,123157785346113),(1096,77380587593328782958895257),(1098,140754468741277),(1101,89464679944432381115793433),(1102,14093884496543493054526),(1106,140204713124060),(1107,14698373277),(1110,1532079),(1111,905319193217540233),(1113,136903627686041),(1114,111225861386506744800010320),(1115,12550660253),(1116,206716307120231),(1122,1148548761561579707),(1123,111225344855152483302383633),(1125,115457101755155197662519358),(1126,206716709838952),(1128,206718655995932),(1130,25233973369),(1131,140203706269883),(1133,1139531116543770772),(1135,4464580457792821968916),(1137,8744747595567029526676),(1138,1531270608053633049),(1139,140199075192976),(1140,10330613570576129957913),(1141,1153058408234418329),(1144,12544240881519320178708),(1145,2576128492272046993798200480104454),(1151,1769950940862922756),(1153,1697916440126726180),(1154,4464643549974349258788),(1155,10920981453922506186790),(1156,13134568226422340100169),(1157,1531291499445788692),(1158,13134626775416653520932),(1162,1261054627055607816),(1164,1157562001888378944),(1165,1139532766214004890),(1166,16980344941),(1167,10920981453922506186760),(1170,1139527816867717268),(1171,89464347794952113531158536),(1172,1693419988264558693),(1173,1693419987928916055),(1175,1603336998385950761),(1176,12618536786564498595907),(1179,14093884496544566927422),(1180,12618104419007823659030),(1181,13134626778165767831597),(1190,454910296507883545),(1192,1693419988264460361),(1193,2089147),(1194,12483272768),(1195,12752068761),(1196,14429962393),(1199,1153061707172241598),(1200,1022603762376655272967687430245),(1201,3137913),(1202,12550865071),(1205,13134644792563942072361),(1206,123314344747336099095494722),(1207,1153058409979486409),(1211,119687825596956837415600194),(1212,4169459613248996638765),(1213,138549739921448),(1214,1008892082800304153),(1215,13135149190774270566441),(1217,32644834507269867032854596),(1220,1603340847884836905),(1223,886442448789158572624372817990),(1224,153933305774087),(1225,131953878499393),(1226,14631403584),(1227,1556503),(1228,3837377677627759075353),(1231,1860056473011896379),(1234,161635659202599),(1235,945870819507408005981089767444),(1236,111225861386506195044180016),(1238,1531277205727518740),(1239,13134590746069945851940),(1240,6789090952341407989793),(1242,14093884496544566927454),(1243,16911958044),(1249,292187098568775829257068265540),(1250,119860459012136),(1251,65305546110558776927524043133746167844),(1253,14093884494345543311407),(1254,14093884494344469569567),(1255,262470492037476334439774601220),(1257,25994340227052891329839108),(1258,382851600072499204),(1261,1157564200911765568),(1262,186922681524244),(1265,12987016787982040080461),(1267,193520556695584),(1271,153933775577095),(1275,1531277205459083293),(1277,94565583691817),(1279,12618117933655130808342),(1282,1139541012483276864),(1283,119860996178004),(1284,138553096503420),(1286,36573843348933426714714131),(1288,89464348029139843910148101),(1290,108203214796076295335501894),(1291,186923151433795),(1293,115457101795695841719967806),(1294,15385052987366054371333),(1295,10920972448372451778596),(1296,1585320401322631191),(1299,37783433354953238614933524),(1300,1531274456545771545),(1301,1693419988264460329),(1302,14093884496544365551703),(1304,15680241428791619616816),(1306,13134563722822712401961),(1307,990910679573168328),(1308,3991994022093162792972664185696610467493052422),(1311,11544002625),(1312,2064413),(1313,1616842849465811012),(1314,136904835653801),(1315,1121518367436087494),(1317,118761551626388),(1318,1878060425221546052),(1319,1148557009912266936),(1320,32644834507276464908025924),(1321,139104932864213),(1323,1139547610493493463),(1326,16108085439),(1327,1153058409375604949),(1329,16912457792),(1330,1121523864994226360),(1335,11806353092076257017881),(1338,19948973304261589440970756),(1340,4259615215139179625607818890244983145778774022),(1343,1153058409979502793),(1344,13171506753864769265734),(1345,999920078253449373),(1346,14093884494345342271579),(1347,1139531116745236628),(1352,1585320401456734217),(1354,12483108922),(1356,1139532214243139642),(1357,206720669122618),(1359,13208400238713585934383),(1361,116558702215233),(1362,7969754636151153696904),(1363,36573843421020160629440532),(1365,1603343596731015213),(1367,12482723869),(1370,4464598511778850562084),(1371,93091752708838225302814740),(1372,1387164213318983699),(1373,4464580490782332067869),(1374,9335065929424987324616),(1375,119860458913820),(1376,108203214751036998446268454),(1378,8117526769666905841817),(1379,4605269960068944153744477121314276089325142022),(1381,1540295950055694343),(1382,13134590746619634556964),(1384,37783433354953238614671385),(1385,1148557009912398008),(1386,1157562001754292288),(1387,94565584109617),(1389,136897721016383),(1390,7379400247656378327068),(1391,9482747944760381505580),(1394,105015911235728),(1395,9482747982143776850032),(1396,17114292408),(1399,12483231809),(1404,4685981958111478079561),(1405,9372067508911399936200),(1406,1603343596663906349),(1407,14362804249),(1410,12544781321171186032660),(1414,1139547609687375936),(1415,139104932995245),(1416,1531345375045763140),(1417,136354073247864),(1418,119860459159610),(1419,119860459044908),(1420,1523837),(1421,13134568225872584286281),(1422,999920078253678749),(1424,8117553783565672751244),(1425,13134626775416519172169),(1426,16711663785),(1428,17181941965),(1429,140204713124045),(1431,16107503721),(1433,6845440037),(1435,4685981954812271992896),(1437,8855446054062535483441),(1441,1531967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2295216 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e202dc1e300b5 0x4d43e941a383fa 0x71607f87cc826b 0x1c2a0dfc41f037d) (w 0x2bfc03441ed84b2 0x4001422783ca 0x141c199843c8453 0x7d408081e08463)) (q (w 0xc44a8aa28203 0x141c21e423d89ba 0x9ee2828170848b 0x916190824515f5) (w 0x5aa08bc1e5022d 0x141c11e416b83ca 0x137400080ab0006 0x15540e980b2847b))) (q (q (w 0xa1e12187f10b3e 0x8c0d682db12fa 0x8c0d682868537 0x11541cf81c2850f) (w 0xf9c4d78473049e 0x15bc40f88550c66 0x51c48f856b0ada 0x1e9c3da86850ea2)) (q (w 0xa1c087811f0246 0xa6c1c584db085a 0xb6c00081ad0046 0xb542468280821f) (w 0x177440f85a5113a 0x93400d85f90c0a 0x48c169819704fa 0x1b6c37286e70732)))) (q (q (q (w 0x416d810f0dbe 0x136c1d981448037 0x8341c588b70e16 0x43e26e801b04f6) (w 0x83c3f8801d0239 0x51c1cc812314de 0x1dac3b28411035a 0x1d2433e87670ec6)) (q (w 0x133408786dd0eba 0x8f4118800105da 0x6e00d8170821f 0x20ac00d820f0d79) (w 0x6e11e8231021e 0x141426b820f0589 0x1a4577823d0036 0x1daa00dcadb07ca))) (q (q (w 0x295a087c761003e 0x47600d83e5084a 0xe741ca88c71049 0xb2c12783db0bd2) (w 0x190c2d087f10236 0x1e64537812305a6 0x6b43cd86810e9a 0x43c0af8023003e)) (q (w 0x47426e82450822 0x1a400d8adb07ca 0x2ee05d83e48047 0x6d438082130305) (w 0x141458784d701e6 0x2ec57d802307ca 0x1b8a011c01b09ba 0xc9c00080ab087a))))) (q (q (q (q (w 0x2bec00140bb8a0e 0x137401180bb0002 0xf9200dc01b07ca 0x89c00d4023847a) (w 0x2ec08b816a8177 0xf9426e801b0046 0xf9400f81348037 0x35408540bb8036)) (q (w 0x11141e38b131236 0x135c0e2870d09c2 0x7343e9837d09b6 0x1f141f280bb0f42) (w 0xaea05dcaef0036 0x13343e68af9041a 0x1eec26e87910006 0x6c3b687af0176))) (q (q (w 0xad426d400387ca 0xc741be82fd157a 0x43e148818c8217 0x2ee00d80bb0f42) (w 0x834386807f059d 0x6c00184dd0216 0xaca001c3e50176 0x14144b7401b87e6)) (q (w 0x42e12d82a08177 0x3cc10786c109ad 0xf941da850714a6 0x45e2828a7e81e7) (w 0x88c11281010e51 0x1b1a080c069014e 0x21ac216820f1022 0x1ee459d87b70f6a)))) (q (q (q (w 0x28444d480e68237 0x1eac3d48937028e 0x39a08ec25f0e9e 0x2ccc3e084c31422) (w 0x474465889d1262 0x21542b785e904be 0x167c2d085dd103e 0x6b4537859b0b3a)) (q (w 0x4001826f00d2 0x1c2c107825881cf 0x39c0fe820d0e52 0x39e59782ed0236) (w 0x83c35980370dc1 0x1bac37680ff0daa 0x2ec08080e70dd2 0x3cc00183e50046))) (q (q (w 0x22c54380d68177 0x136c01b844681cf 0x2bbc073838b063e 0x45c0118337014e) (w 0x1a400183e50176 0x8c0dd82270047 0x57405c40038006 0x1f640018217042a)) (q (w 0x73408740238006 0xc3d0801f0fa6 0x22c54340698046 0x7340e287d28117) (w 0x2e601180030f8a 0x1b3c05c81a30e19 0x67205cc003041e 0x83c14980b9041a)))))) (q (q (q (q (q (w 0xbb4266800309ba 0x1da2001c02300d2 0x1a82011c3f5081a 0x125426e8021031a) (w 0x34435540698006 0x2ee28488908173 0x8e375805b0045 0xb84034801f0171)) (q (w 0x103c01187de8173 0x1c9a011c4a507ea 0x7f4107820d03da 0x23c37d40d1803e) (w 0x1362047c5090d7a 0x1ad4073c4410626 0x83c497808f0176 0xbc2079c509041a))) (q (q (w 0xd5c17d82f503a6 0x944591842d09b2 0x3fe2848003081a 0x2ec35981bf0d69) (w 0x3fc106808f05ba 0x215406880f3041e 0x1a401186470fda 0x2e41708003092a)) (q (w 0xe14436808c8047 0x1f0c284820f0d92 0x1a41708023003e 0x1c0401b877c8047) (w 0x23610786c3041a 0x1424073408f8046 0x2e444a86b48173 0x18c10681ed0a12)))) (q (q (q (w 0xc24a818d003e 0x1c9c284886c80c7 0x2e6445838503fa 0x7c03187890ef2) (w 0x83c0018495031a 0x2ee24c868280c7 0x20da068c44b11ad 0x1dda073c1fb06a6)) (q (w 0x6e2079c2bf0c6e 0x123456340ff81e2 0x9f4401800905f2 0x2cc4ee83a50786) (w 0x5dc2a085f5135a 0x1ef2004c0410aee 0x582020c6d10706 0xbda059c40b0286))) (q (q (w 0x13fc44a410185ca 0x29605281e0821f 0x135c4af8b290541 0x46e47184da822f) (w 0x3f208ec2cd1461 0x3f623b83c30896 0x136a08fc2d70789 0x7cc3c441359532)) (q (w 0x265c05641458446 0x57e264863c82bb 0x129c328852f02b9 0x83c10681fd0976) (w 0x8fc04180010446 0x58627e886c82bb 0x45a0b5c3fb07d9 0x5140ae84fb0446))))) (q (q (q (q (w 0x12a43f38908828b 0x7cc396415d881a 0x514031822303fa 0x5c61ff8620828b) (w 0x45a0adc36302b5 0x254c3c44117846a 0x63627d81168307 0x1ca20cbc23512bd)) (q (w 0x60c3ba81fd031a 0x85c10186b6831b 0x23c40038028833b 0x14f40048531138e) (w 0x264d689ef0a46 0x28a451080f71229 0x14bc3f686010b06 0x1944323864f06ae))) (q (q (w 0x2a6c27e886d11be 0x2a5439087270106 0x254c05c888b031a 0x62a014c1fd0306) (w 0xa3455b8009000e 0x2a6426d842d0e46 0x19e43f9817900c6 0x191446f87190e2a)) (q (w 0x245416a88550b16 0x20c32387ed0a5e 0x90c0d0864f0c02 0x2a5454d86510b4a) (w 0x1e4458721028a 0x1a004c3ad1505 0x634014810f03fa 0xf42003c9530306)))) (q (q (q (w 0x2a6c1d3864d023a 0x9040868a95162a 0x2e426c842d03fa 0x222c27f83850466) (w 0x60c0038123111a 0x1e4a9879512a6 0x112014c14d0a35 0x12ca003c063000e)) (q (w 0x222a022c501083a 0x21f443f84fb022e 0x1c0b687a08173 0x43e2228b1281ef) (w 0x136c08784631189 0x2bbc11a88ad00fe 0x2e427e80070f42 0x1e0203fc0f70dfe))) (q (q (w 0x151441a40f7800e 0x29c0f2882d03ca 0x3de4bd807f01ee 0x281a087c7e10d3d) (w 0x13ec59584d7032e 0x804394411d800e 0x1c08786c3023a 0x45c3bc410f89f6)) (q (w 0x2e4087882b023b 0x1fe03f80f709f6 0x2e6161862b08bd 0x78207bc14702cd) (w 0x49c2b1410f8472 0x12a4293864710aa 0x5160008251081a 0x7d20b3c0030ded))))))) (q (q (q (q (q (q (w 0x147c26184e90446 0xefc14b836f0bde 0xd1c06a8b1d0722 0x180437a84db0cca) (w 0x191432781fd103e 0x125437e86f911aa 0xe2c06d8123099a 0x694059416d8e02)) (q (w 0x60e21c817e8167 0x1ca0c5c29d0891 0x449440738c16 0x65e57c8738831b) (w 0x1ae20d1c33b149d 0x20c03d87370716 0x1e9400386b08373 0x16ac2e541bb8006))) (q (q (w 0x130421884ce837f 0x7162ad84ce8387 0x7363a08505082d 0x2b5428281d71631) (w 0x23aa0e6c1cd0e82 0x8a43a341d783ce 0x7340e0841683db 0x7043c48389006e)) (q (w 0x2a044c441c1839a 0x1ae20e6c00107f2 0xc9c0f641f38476 0x13ec0f641fb8642) (w 0x2cdc39c42018a0e 0xcdc39881c103f6 0x7ee1da84dd03da 0x12742ee881f0151)))) (q (q (q (w 0x80e0be86f68153 0x1d0a10ac001133d 0x103420482258382 0x86c30f8788844f) (w 0xc2404a80ee8463 0x7ec18040ef8616 0x20c45287370e8e 0x105c0ea80710372)) (q (w 0x4fc34b858b02f2 0x191c49487430c22 0x10e4205862910aa 0x26942e9413f8002) (w 0x6e621c840b032a 0x105c3a38659022d 0x123c1a885650372 0x24a43898743027e))) (q (q (w 0x2ae410280b30282 0x162c2b986330c8e 0x18443058855103e 0x19ec39786290c0e) (w 0x69434b800102f2 0x2ba209fc4390816 0x409f802103ce 0x820a0c1c1076a)) (q (w 0x239a0dcc507114a 0x76a119c1e30ff2 0x78c11981bd0472 0x8e00380228473) (w 0x256211dc8750511 0x13f408b423d846a 0x8fe1918300822f 0x26ba122c1b909ad))))) (q (q (q (q (w 0x11d446d424d8052 0x1484126883084b3 0x96e43983dc849b 0x8212fc1e7149d) (w 0x242a13dc001110a 0x183c05842818a5a 0xa360a58ab6850f 0xa4632388551555)) (q (w 0x2412019c03308c1 0x104c2514293881e 0xac400683dc852f 0xa6e2038476801b) (w 0x2942080c35f0201 0xa14ec25106ca 0x12340e2429f892a 0x10241288435053a))) (q (q (w 0x1ec31f41c586ca 0xe742af83be853b 0xaee00889d28557 0xade15a82b705f9) (w 0xc6206bc03701ad 0xb2e1908a65148a 0x1aac001807f0fad 0x55425081e90e82)) (q (w 0xb764b0878c85b7 0x97a023c0470c29 0x27c02442f98686 0xc264b1883c85f7) (w 0x27632388790139 0x1e32187c90d0f19 0x52c18743138562 0xc6603888da861f)))) (q (q (q (w 0xb6218dc15500fd 0x6fe1518257037e 0xa0a12bc3150f19 0x2b041f585c10322) (w 0xe22141c3fd142a 0x133411842a3899a 0x1a4a118c2110546 0x12841c5820d059e)) (q (w 0x1ac403482310d5e 0x8409480010042 0x144c41540698002 0x1c250816d08ca) (w 0xb3c06180690452 0x834114838b0942 0x83416787108253 0x128409487a50716))) (q (q (w 0x1caa034c069000e 0x8c403481fd05d6 0xb141674069841a 0x8a41c48a3f041e) (w 0x1a405e80690942 0x1bdc216830e80d3 0x191c42a82cf09b6 0x1d1439e874711aa)) (q (w 0x19c03484a10462 0x8c4034874503da 0x39607281ec80d3 0x3940be81fb0115) (w 0x1d1c00080210186 0x1bdc0f680690e86 0x136c453817c8117 0x80c40840e58716)))))) (q (q (q (q (q (w 0x18cc09e412983da 0x8b411586070c16 0xfcc15983dd03de 0x92c263878d08a6) (w 0x1cf40fd842d05fa 0x1ca409483471022 0x1bdc045838b01ca 0x7040f6872f0cf6)) (q (w 0x30c3a380690e86 0x1cf40a080528117 0x81410c87290d72 0x1d0c0e080c30116) (w 0x1cc2029c4cd00d2 0x1e3441a808b832e 0x1b640e081e5105e 0x119428880c303da))) (q (q (w 0x1a43a181c10e8e 0x18cc2e940e580a6 0x114c303860b103e 0x102c104878d12d6) (w 0x433d843501ca 0x12fc03487430382 0x1cf43a380530e8a 0x1b4c415837e80a7)) (q (w 0x401081bb041e 0x8603480530006 0x7f4107826915bd 0x1f6c0108211041a) (w 0x8603480530006 0x14e15f82c307d5 0x43bf83f50276 0x39627d802080d3)))) (q (q (q (w 0x39441580df0d7d 0x279c034878b076a 0x1e3c16082bd077a 0x4ee26e80208253) (w 0xfc4029413d876a 0x1fc39941418966 0xcdc34e875d11d2 0x4f43c981410676)) (q (w 0x394000838b0d7e 0x1a43c5878f076a 0x181429785f90fee 0x22943c9407f8252) (w 0x1fc09d80690f16 0x1cca03fc78f076a 0x1143c340e58006 0x1dfc0e688330dbe))) (q (q (w 0x297c26983f1085a 0x141c1be80e50f26 0x403f80c30666 0x1e3c16182bf057a) (w 0x1a72022c0690f16 0x1e2c39980071166 0x1a7203fc26b00d2 0x2ac003879304be)) (q (w 0x403f832b0e66 0x1a7203fc0690f16 0x2ac003879305f2 0x4034878b0e66) (w 0x1d7420280528157 0x3cc2f185b90156 0x14e160800100fe 0xaf41fb82511385))))) (q (q (q (q (w 0x1d743bf82c3057e 0x1fe02287730002 0x10841a1828b04f5 0x1a7400387328157) (w 0x14c36f807f0156 0x1e2c3c780450ee6 0x844399404580d2 0x82022c78d008a)) (q (w 0x14e56984b50a0e 0x82034c33d0185 0x30a010c4fd0a12 0x140c061407f8662) (w 0x39628380c28157 0x30a079c3330185 0x13fc0614129864e 0x4f628480c28277))) (q (q (w 0x30a0a0c3410185 0xcd4061416d86fa 0x6ee1c280c2832f 0x30a09bc1370185) (w 0xea406141cd8702 0x7be16f80c283db 0x30a0fdc3c90185 0xc940614229867e)) (q (w 0x8b61e580c28457 0x30a12fc31d0185 0xdcc061426986e2 0x4c609880c284f7) (w 0x30a097c12f0185 0xf3406141398272 0xa2e1da83ae8187 0x144a151c3b50761)))) (q (q (q (w 0xed41a242b3876a 0xafe1da8510857b 0x202160c16d0d81 0x4c53a4081893e) (w 0xa1e21a82868587 0xb3e0e6827b0541 0x135a16cc16d09ad 0x6b42b842cf859e)) (q (w 0xbae09484b685bf 0xbe63fb864512a1 0xc3e34980070ded 0x7520f7c1ef0511) (w 0x21842514315838e 0x114401431d8106 0xc9602285208647 0x14f2193c0450b81))) (q (q (w 0x1142e2432b808a 0xcbe02285ea865b 0x273a198c045138d 0x1144184333808a) (w 0x4ae022812a866b 0x147219ec0451471 0x11453c433f808a 0xd16022896c8683)) (q (w 0x6ba1a3c0450af1 0x11418b41af808a 0xd260228518862f 0x1fa2154c0450551) (w 0x1144bb434f808a 0x936022824c86b7 0x12da022c0450505 0x13409542838282)))))))) (q (q (q (q (q (q (q (w 0x4ae28d8324809b 0x135a18cc24b0631 0xc2449b42c18582 0x4ec1604309897e) (w 0xd7e4b184e48583 0x30a1b4c1370091 0x11e2061c391059a 0x17a43f783e1037e)) (q (w 0x10341288a4c86df 0x107c017817286e3 0xdce01082b282e7 0x2b4214ac0210529) (w 0x51c21a82870502 0xd3a140c3650106 0x240c515428784a6 0x125c1ff81430872))) (q (q (w 0xb8c13181d886fb 0x12b425880528703 0x11612780448707 0x136056804d015d) (w 0xef2057c021055d 0xcb202ac3bf00aa 0x8d40fb424f8532 0xa841c6811a83ef)) (q (w 0x8144a987268237 0x264a14cc0630fae 0x1b3414c870b006e 0x4c40244299841e) (w 0x7dc15941318272 0x1c9c408882b0cca 0x83c10681fd0d9a 0x1f5414c879f0942)))) (q (q (q (w 0x5b426d41f78422 0x4dc01a8b20870b 0x1c9c26d82a50cca 0x1c2c10781fd0d9a) (w 0x8443ea81f702da 0x83409bc2990f3e 0xbc11480c883ef 0xa96211816e8533)) (q (w 0x1c7a1c6c20f0e71 0x7f438187b11092 0x23c044820d0422 0x1b143d98739014e) (w 0x2ac139438d871a 0x8e41c6438f8282 0x1c7c0ff87028473 0x1ce40f18ae90472))) (q (q (w 0xefa0ffc639071a 0x2644ff42399362 0x98415640998736 0x22bc09c81ef0192) (w 0x4ec26b40c98092 0x62e46d818a8273 0x7640f7c87b1305 0x98c17182d30e1e)) (q (w 0x1c2c3818141038a 0x7a41ea88eb096e 0xfdc3fd8701018e 0x1e3438384bd0df6) (w 0xab643f86f683b3 0x59c38881d909f6 0x59c56f41d98e1a 0x133415641678e1a))))) (q (q (q (q (w 0xbf21c6c167055b 0xe343fe42fd86ee 0x9ca1c6c6930e1a 0x1c34349839f8282) (w 0xbbc0ac87068743 0x1bec38182630b4e 0xfac1db8a4285df 0xe44278844b1386)) (q (w 0x1c1c06381590356 0x169c13182ef0e22 0xd0c37d84b507e2 0x23ac38182e304e6) (w 0x1b541d0878d03ce 0x1c04349870d03b2 0x133443f40c7871a 0x11ca063c0c702ce))) (q (q (w 0x31c37b415782ae 0x5661bb8b16818f 0x1c04107882b0d69 0x13340b380a7061e) (w 0x1e32063c0c70dee 0x31c20b416788a6 0x135c5948158818f 0x119406384a10566)) (q (w 0x76644586f682b3 0x23c04488a70235 0x259457485250e22 0x105c51f81e3014e) (w 0x46e36a81d90dee 0xfac1f7819102a1 0x340df847082a3 0xacc3c6845307ba)))) (q (q (q (w 0x191c42a84a109ba 0x9bc2168b4305aa 0x19342f48811080e 0x425386510b4a) (w 0x28fc41580210e16 0x1bdc3498707018e 0x46c187870103b2 0x76416382ad0e1e)) (q (w 0xe440688470801b 0xb04091827d05a6 0xf74138847081a3 0x1c443c684530c6a) (w 0x10b4010870b01a2 0x28fc06d88111056 0x1034187870103b2 0x191c42a86450fee))) (q (q (w 0x19342f4864f0c02 0x1bdc00686fb12a2 0x1a4c0008707018e 0xdba006c4170236) (w 0x2ba44088159085a 0x2844107801d0d6a 0x27ec16f887f01ee 0x1bd42b9864d028e)) (q (w 0x103c252865103fa 0x55405381eb0002 0x1c0406384a1001a 0x6d2068c6f7000e) (w 0x105c51f80db8042 0x1c068870b0237 0x23c16340d18dee 0x7f437a82ed02b3)))))) (q (q (q (q (q (w 0x1c2c08d80d10dee 0x2b1437d411b8dee 0xf9c23c824b04ee 0x103c408838b085a) (w 0x215451f8159018e 0x1a4c32685e90c8e 0x1bd443f80f701a2 0x15cc08d89fb03fa)) (q (w 0x420784a50ca2 0x1c1c00686f7018e 0x31e02b8346801b 0x34623984710312) (w 0x1764065411b8ba6 0x8a4021802d0192 0x31c238402d85c6 0x37c46f404388e6))) (q (q (w 0x6ec09c40c781c2 0x37e092811e8193 0x3861a981050515 0x572082c9ad069d) (w 0x2c1426c411f835e 0xbfc11680ec824b 0x2042076c2b50572 0x20ac09e8139888e)) (q (w 0x1cf4038828c82b3 0x19442c5815901da 0x10b41c5800d094a 0x3243a384951022) (w 0x1d0407287430826 0xf82076c82b027a 0x17a423c8ad70296 0x12a4323864d10aa)))) (q (q (q (w 0x1d043a182d30826 0x20ac21680210706 0x249412583011022 0x4076838b001a) (w 0xb4c179878c82b3 0x1cf41c581c1161a 0x20442168ab6836b 0x1d0c25486510b16)) (q (w 0x1cf4113814b036a 0x34000815900e2 0x1fbc05840ed81da 0x3b6076873682b3) (w 0x12bc09f886f0db1 0x70400081b901ca 0xe2c39e8731066e 0x1b6209fc00d1056))) (q (q (w 0x1d1c39e81950126 0x7043c68337149e 0x3b4006813f0e62 0x28b209fc7430e6e) (w 0x114c26384ab12c6 0x10b449d41b587f6 0x1d04323881110aa 0x12644158021094e)) (q (w 0x1cdc006831f0e72 0x8439b8139027e 0x3b439887371056 0x96027802481db) (w 0x12d2097c12f06d1 0xcba09cc6ed05b6 0x117c05c8627072e 0x2b041f5819111e6))))) (q (q (q (q (w 0x64c02f40b980a2 0x4fe1ac82f480bf 0x1a8a0dcc3951509 0x2020dfc6a104be) (w 0x1774174863d0696 0x7661038aae8103 0x12da113c2c509ad 0x94c18b40f381e6)) (q (w 0x89c361422d84a2 0x9440f7838084e3 0xc920f7c26307e6 0xd5c06142778b5e) (w 0x19a4267847109ca 0x30e25f865b0c66 0x6aa145c84f0f19 0x98c2ee87f7131e))) (q (q (w 0xd94267428d893e 0xcb42cb822e855b 0x6e402f80f5098e 0x114c46580a9136a) (w 0x2a61cc881f0fee 0x2afa032c39b00c9 0x1020dcca090376 0x2992020c1b9039a)) (q (w 0xc39e41b9948a 0xc0e041bb8f92 0xcf215ac7d7045f 0xb4c16b8399073a) (w 0x128a15cc3ff08a6 0x92c17e42c786be 0x10b415082d587ba 0xb7e0b6838501b2)))) (q (q (q (w 0x32174c0d70019 0x4f416c42ef90da 0x16dc34d42d9811e 0x3416f807f037e) (w 0xb643558453034e 0x19343fb88550bd2 0xfd425186450c8e 0xc04782ed053e)) (q (w 0x5d40d3c6a70f1a 0x69c08a86ae82eb 0xaca08ac175001a 0xddc26b84db0882) (w 0x128404784dd01ae 0x2dc35781150006 0x1b6106806d001a 0x181a01bc0370019))) (q (q (w 0xb3a05bcb1b051a 0x45434b40d7827a 0x456167813b0d62 0x3209ec2af0019) (w 0x249c48f4175836e 0x69e29980270656 0x1a5a051c80b0145 0x2b7436241bf80da)) (q (w 0x135c13d817c853f 0x130c50d417d89aa 0x2c035851a855f 0x26b409f8055064a) (w 0x14ec3f686010556 0x1914323864f103e 0x125416384a308aa 0x2e1728395098a))))))) (q (q (q (q (q (q (w 0x3202ac1ff0db1 0xc39c406b82f6 0x11c30e417b8f66 0x134c2e88b10808f) (w 0x2dc128842d051a 0x1dac3d687c305c6 0x12f447583f10f3e 0x2b9c09c81a30f1a)) (q (w 0xc16d81550faa 0x128415a831b0d56 0xa342e840b78e82 0xb8c128836505ea) (w 0x1eb43e183f10282 0x23ac25a84b70ed6 0x1aac16d878d097a 0x1d0425082b50636))) (q (q (w 0xa9c05c4139816e 0x13ac13c8b1b0386 0x151c3f7865b0356 0x175c2ea85dd0fee) (w 0x9441fb82f50ba2 0x1f0c13182e306ca 0x170c05b87570ed6 0xad409c80ab0f5a)) (q (w 0x214c13588b30942 0xb6c3a0831b0d56 0x2e63c684a1056a 0x2e43cf833b1495) (w 0xad418d86ab10a6 0x2e63a082db0942 0x2d40db821b0019 0xb6c05c81df020e)))) (q (q (q (w 0x128415a831b0d56 0x1d0205bc0b70e82 0x2dc3e980b983ee 0x41e00b8914816f) (w 0x3209cc255069d 0x11040064141837a 0x6de222800c8357 0x3201ac0350019)) (q (w 0x1174006405d80ba 0x70e409800c837b 0x21fa0fbc179082d 0x1f84006426b82f2) (w 0x5860b0800c84f3 0x32146c4690019 0x2bc00640bf817e 0x36606c800c815f))) (q (q (w 0x3b2153c85f0019 0x5e40c540ed82f2 0x62e16f800c82f3 0x8b2006c17d0019) (w 0x504119417d84aa 0x1dc17b414191ce 0x2dc376407785ce 0x11940fe81c08467)) (q (w 0xad408b8004856b 0x9ac01b80e6822f 0x704280823509ea 0x1ca2073c11708ca) (w 0x39e25080e7056a 0xa54250800306fd 0x70407384a10006 0x70400180bd08ca))))) (q (q (q (q (w 0x2f607384a108ca 0x1ae2055c0ab0505 0x39e25086d30006 0x39c1c484fb0239) (w 0x45e4a986d281cf 0x1ae40ce82ed0046 0x17740168048823b 0xb632387ed0c8a)) (q (w 0x1de4366801f022d 0x834057401f8d72 0x1ae408e86d1003e 0x133413d8040803f) (w 0x132c14383e28083 0x47600f8270822f 0xa7a0cec2d304fd 0x62c31a825f00fe))) (q (q (w 0x1e341fa86d30566 0x1fdc07386cf0d92 0x1b0c32388550c8a 0x1b42135c6cd003e) (w 0x3ec0ba4271815e 0xdca07dc339005e 0x39c3bc811d12a6 0xb04135427f8da2)) (q (w 0x9c413f801f023a 0x39c36788d10da2 0x1ae410686b90422 0x28d40198152803f) (w 0x15cc42a80b3143e 0xce0a186510c8e 0xbea059c1cd01b1 0x4c406580c50056)))) (q (q (q (w 0x31601b801e8057 0x8a40178aa50059 0x32e072839e805b 0x7a029c1e500a5) (w 0x39e106821901da 0x3b6090804f1229 0x7a027c04f0645 0x6e4523411d8112)) (q (w 0x87410d80c48243 0x50e25082090e52 0x54e02f80f90085 0x16425080030e6d) (w 0x1d1403382448373 0xc0a181b90002 0x6ea0a1c0590942 0x23fc2d641b98942))) (q (q (w 0x18d411682650c7a 0x6ee1f9849b0fee 0x5340dd862f01a1 0x2bf4566824707ba) (w 0x34622983f31636 0x22d413282d704ed 0x18cc31a805f1046 0x126c303860b0fee)) (q (w 0x2624068405f87e6 0xe742738a2d00be 0x202c229849b09ca 0x128400182ed0402) (w 0x17e25080030cf6 0x804068c1d70e71 0x74417b41bb85da 0x135c4058357159a)))))) (q (q (q (q (q (w 0x21540dd82e30926 0x17c33386690fda 0xbb425080030402 0x13b4132405f8936) (w 0x19041a085ad01ea 0x18d40e58303065e 0xb442ee87f7103e 0x181c009819b0352)) (q (w 0x11c4bc82f30886 0xfcc24d814b15fa 0x3c41df404788a6 0xb5c168839d0682) (w 0x72c54f88b50c82 0x207c300863300a2 0x181c307860b0fee 0xfcc24d8acd02fe))) (q (q (w 0x2a42e840f188a6 0x2944129834f0206 0x72c02880f1029a 0x5ec24d83f308a6) (w 0x9141ab848d03ae 0x1314100880b0936 0xbb400c805f0986 0x16425080030286)) (q (w 0x40c1a740518372 0xcbc2bd81b3007a 0x22d4239825305ae 0x2154317824707ba) (w 0x14430a87f70fda 0xd5c0788147029a 0x8044058047048a 0xc02f84c3098a)))) (q (q (q (w 0x640a182ed0942 0x114c0dc83f30936 0x1e3400c80cb00b2 0xf4250822e807b) (w 0x714398403d80b2 0x161a023c211044a 0xc74073405182b2 0x52c24c805f956a)) (q (w 0x128c041809c8153 0x94c12a8332813b 0x1cf4011879a8197 0x8c0ae873081cf) (w 0xc02073c0e7092a 0xde400f40f184d2 0x3c60cb80f081eb 0x162005c3590015))) (q (q (w 0x4ec415414383da 0x3c009816282b3 0x101c148818c801f 0x57611a80588027) (w 0x7fa0b1c95300b1 0x18c02c417b9272 0x5fe01b872280c7 0x1c5403883570385)) (q (w 0x3f20cdc9dd142e 0x6b43f980fd8446 0x3f607e82428353 0x10bc0e4842908e1) (w 0x6840d88393049a 0x7fc171839b01fa 0x101c4a981a90dae 0xd8c1dc83b702fe))))) (q (q (q (q (w 0x19442d2864506b2 0x17a4327860110aa 0x1c2c9819b0c9a 0x129c32387ed00c6) (w 0x234107801f0002 0x241c0a086e081fb 0x73c31e41918322 0xcd417289ad0696)) (q (w 0x109c21b88d70322 0x90414d84790896 0x15cc32283c50226 0xe4432685e90ca2) (w 0x37c107801f0336 0x191c3f6864f0c02 0x6462038001094e 0x1fcc372823d0dc1))) (q (q (w 0x164c1cd80f903fe 0x3e6046800700c6 0x11cc21680370269 0x4ac0d082430326) (w 0x162c2d2827501f2 0x66c32685e90ca2 0x40c327860101be 0x425386470fda)) (q (w 0x3f40c883bb080e 0x1c2c9820f003e 0x37e04681fd00c6 0x37c24881cf05ed) (w 0x425386470fda 0x5fc0fe80fd011a 0x37e107801f03fa 0x4400a817b02c9)))) (q (q (q (w 0x4410680de8023 0x19442b986450bba 0x1c2c98001094e 0x83417740df811a) (w 0x8427a82351532 0x7c03180df0172 0x7f41c8808d041e 0x3e6106803681bf)) (q (w 0x8440fe80df051d 0x1b5a06fc20f003e 0x11b456640fd806e 0x18dc0328267109a) (w 0x215432285dd05c6 0x180413e83c30c8e 0x40e08984a70c9e 0x6b407b8a1d004d))) (q (q (w 0x14cc08181ff01fa 0x5fc20383310b5a 0x19442b981fd0136 0x1c2c9864710aa) (w 0x2e413e83590072 0x7c1df835702c2 0x18041068063041e 0x23400084a70c9e)) (q (w 0x51c07e40398226 0x5ac133410382fe 0xb0c42685ad08d6 0x18dc04c806506a2) (w 0x51c0a681ff05c6 0x7f40cd817f0206 0x58405c827d0072 0x44c1df83c306ae))))))))) (q (q (q (q (q (q (q (q (w 0x83c00f803b007e 0x1fb432287f70bba 0x129c32786010c8e 0x1c03185930002) (w 0x164a01cc20d011a 0x23400380630282 0x7f4081403b841a 0x83c00f820d0076)) (q (w 0xd140fc89ac8077 0x9c0d385390662 0x6b407b8a91143a 0x21544d787ed000e) (w 0xf8c0c08326804f 0x8e201fc9ad03aa 0xbc01f8071024e 0x2ec04888810e2e))) (q (q (w 0x9c07e81e303fe 0x278c00889af028a 0x5840bf80b9080e 0x21542b986450bba) (w 0x66c01c864f0c02 0x164c328858b03fa 0x1fb41068063000e 0x7c00084a70c8e)) (q (w 0xec018808d041e 0xb8406f820f003e 0x83c07c801e8023 0xc609d8058804f) (w 0x9e421682591629 0x32400880891022 0x101c252864710aa 0x40b087270e46)))) (q (q (q (w 0x9c10687291532 0xb840fe820f003e 0x20440db8b148073 0x135c044837301e2) (w 0x2a6401c8059011e 0x7f41068027000a 0x29c170820f003e 0x1ab427d84d4800b)) (q (w 0x23400381150022 0x4435640279022 0xe60468007022a 0xee00f88a70d29) (w 0xa34087803500d5 0x2b404b80910dc2 0x48c004842d00e2 0x1944297858b0e46))) (q (q (w 0xdc54a8001094e 0x229401c81590076 0x9c0db82a106f6 0xb84106800503fa) (w 0x2a5412d820f003e 0x4253864710aa 0xe401b8723085a 0x6dc150837b114a)) (q (w 0x7c00281fd004e 0x1ca4170820d041e 0x7c0fe820d006e 0x16dc3c64009841e) (w 0x97c03f871f0e2e 0xe2c26b83730316 0x215432287f7080e 0x7f4391818d0c8e))))) (q (q (q (q (w 0x1b400380db026e 0x128401c820f003e 0x16400182e1000a 0x7c01b820d0012) (w 0x362002c20d041e 0x18d43c64009870e 0x7a00ac015004f 0x7a40554037825e)) (q (w 0xee05487388073 0x18e24a82f90b6d 0x232032c08d0e6d 0x68c01e40238046) (w 0x2261c7803c80db 0x24a201cc0390079 0xb9409f403d892a 0xae0f1802a811b))) (q (q (w 0x202047c4130339 0x126c15c4081893e 0x276000809c8133 0x3ba026c9910099) (w 0x408f40a99596 0x2b627e80588157 0x16205dc4ef00b1 0x8dc02c40c98756)) (q (w 0x36e1d6805881b3 0x16206fc4f300b1 0x13c402c40ef89ea 0x3c626e82a280b3) (w 0xafa07bc4dd0a19 0x137415940f989ba 0x34e069801e81fb 0x7a071c0e3003d)))) (q (q (q (w 0x4cc00f40d581aa 0xd601a801e8207 0x7a087c12d003d 0x574389401f81d6) (w 0x44e48c82ea81d7 0x16602c8a5d01dd 0xba208fc0690125 0x46c27340d581aa)) (q (w 0x56c0fb83d9104a 0xaac4d68889144e 0x1804041820910ce 0x207c2c585d50bd2) (w 0x196c32e865f0d2e 0x133c25e86570cc2 0xd9421a84bf01f2 0x2f4397867b099a))) (q (q (w 0x47c0e0873d0002 0x3e4029874481f3 0x108402940f98842 0x46e0b1878880a7) (w 0x44a029c0f900a6 0x2f402c40f983ca 0x12dc18882ed0402 0x3e40e287450402)) (q (w 0x1cc439e82ed0382 0x1e3205ec1e500a6 0x1d1421a84bf0036 0xb4c051401b84a2) (w 0x1e3425b84530252 0x2c94111801b0402 0x1cf417681c1017a 0x6e0f280530e62)))))) (q (q (q (q (q (w 0x20c00d828b0e71 0x1cf402987310382 0x28e0e280388037 0xe43c682d303dd) (w 0x15405187450402 0xbb40e0801b0d2e 0x14c398873d02aa 0x50c0ae80ee8037)) (q (w 0xe6034878d12c2 0x1a401c82dd1231 0x162c0ea848f0f12 0x70420589988073) (w 0x1842029c01b0db2 0x1cc404186070072 0x51c14084cd129a 0x2c400d86d90382))) (q (q (w 0x6c36c81c1028e 0x1460a380508073 0x24640ae839101dd 0x10ac226844f0152) (w 0x4041a7845102ee 0x182c2ee852d0c66 0x2c42ba86070c1e 0x123c30181f70f12)) (q (w 0x14455c81d50412 0x94c01c873905c6 0x1cbc33d805304aa 0x20c0a3840b0002) (w 0x70414084cd129a 0x219a01cc01b0db2 0x162c29684d706ae 0x2c404186110c1e)))) (q (q (q (w 0xbb401c87450402 0x6c36c81470382 0xbb4100880a8073 0xe40e084350e8a) (w 0xe404486968073 0x14e25f816280a3 0x80406782e301a1 0x1cc402382510e8a)) (q (w 0x70420582ed0942 0xe434b801b0db2 0x14c58c404780a2 0x9ca029c435055a) (w 0x196c02987450402 0x1440e082ed0c16 0xe434b80470686 0x1d1410084d48073))) (q (q (w 0xe44c4896b085a 0x1b6417681c10f1a 0xb8c17a401b8036 0x6e00d873c8073) (w 0x135a023c1e700d9 0x174c32c805180ce 0x162c10381d5091e 0xfcc33d89890c22)) (q (w 0x18c433381470002 0x11c34b807b0382 0x1352029c01b00ca 0x67c1e040678cb2) (w 0x136c07283570232 0x19ec23680671016 0x10bc21685fb0e5e 0x1a5c0e08053086e))))) (q (q (q (q (w 0x19e00d8065008e 0x3341cb835d0699 0xe142478491064a 0x2ae40ea851b069e) (w 0xf8c30887ef0b16 0x1cc419b82890496 0x226c1668017003a 0x19c23b891f1422)) (q (w 0x10bc21b869700f6 0x53c0298047085a 0x19ec1f583ed04c2 0xfcc00d80650e5e) (w 0x18540a380010382 0x76200bc6310ada 0x114c32c80df02ba 0x5e0e080170896))) (q (q (w 0x6c03282c51239 0xb140ca8b0c803b 0x11e0e0801b00ca 0x2640ea848f09c9) (w 0x2a1c22988b500e2 0x80c1c180e50cb2 0x19ec26d804709ae 0x19416281470002)) (q (w 0x181c40f87f70036 0x182c31986110b16 0x7041f9801d1312 0x2417e8994803b) (w 0xf8c405824b0706 0x5c42a80b115fa 0x51c0e083f3003a 0x3c2004c01b00ca)))) (q (q (q (w 0x4841658109050a 0x24c3988af90e72 0x6c03281c103ca 0x5e00486d90cb2) (w 0x1b6400b81e5096d 0xadc51b40178012 0x3940f280f2803b 0x1e3439e80090db2)) (q (w 0x1cf2004c01b00ca 0x5e004878d002e 0x5c19b83210115 0x704164878d0012) (w 0x3ba004c01b00ca 0x2400c401781c2 0x6607a83008013 0x7a00dc11d047d))) (q (q (w 0x2d40ba401f806a 0x60c0754035813e 0x1e3439e82050296 0x2d403082a4808f) (w 0x2413781e303be 0x1d0402381da80a7 0x5bc0b4841f0332 0x78c0298731005e)) (q (w 0x1d0406b8744808f 0xd601a81de80a7 0x1c4a023c1e3008e 0x6ac07e4061818a) (w 0x72033c4d709b6 0x4254401d84be 0x1b6056813c80d3 0x237a038c15d03b9))))))) (q (q (q (q (q (q (w 0x1cf2026c04d0abe 0xc426b407b800a 0x3644ab40898082 0x243a1402b8056) (w 0x32045c0050013 0x1c4a049c7450062 0x1d14104809982c6 0x28e2168312813f)) (q (w 0x1aba044c089013d 0x14044409f822a 0x2c600286d88153 0x266054820b0131) (w 0x3421c82570011 0x1d1406b87410062 0x36002807b0132 0x271205ac2170151))) (q (q (w 0x2d436c40bd84f6 0x2f426b40b5801a 0x2d437880310166 0x84c05440b3801a) (w 0x36059800d0db2 0x152054c20900c1 0x152059c0090932 0x87405440b582aa)) (q (w 0xdc432340938126 0x7ec11d40a9852e 0xc2c13080910532 0xbc11483910c6e) (w 0x86c3a240bd85c6 0x162066c0930062 0x1cc432285dd017a 0x10e420380a90952)))) (q (q (q (w 0x2643a280d7016e 0x2406681e303fe 0x554059809300f6 0xaa02cc065001a) (w 0x3402c8197008e 0x10e401d86968057 0x1d1406b80b7080e 0x24c0158089043e)) (q (w 0x36004807b001a 0x3bc0ae82070e25 0x36044800d0286 0x34018821d0e89) (w 0x78c016400d8112 0xbc153813103fe 0x36002800c8057 0x1e439781170c79))) (q (q (w 0x162c0ea82f102be 0x432281c70ca2 0x1a43238855143a 0x19ec0a38009081e) (w 0x21541f3402d80c2 0x24ac46d86470496 0x1ce4216820313b6 0x47411f84db09ae)) (q (w 0x1a5c0168065058a 0x46c03d8009081e 0x276c0508016805b 0x7d43c6817103c2) (w 0x2154102871302ba 0x103c34b80690c8e 0x3403d802d0012 0x219403440178236))))) (q (q (q (q (w 0x22016c08506ce 0x3a40a380010526 0x340a3802d00ca 0x46c03d8009081e) (w 0xfa00bc005002e 0x160c04189af06c6 0x1fb4328858b028e 0x103c255864710aa)) (q (w 0x22c33d872f00ca 0xc603d800d002e 0x103c1f38319012d 0x191c42a86510b16) (w 0xb1426d842d0406 0xa7404880708077 0x14bc25081eb03b2 0x103c05384ab0ca2))) (q (q (w 0x12ac08d80310076 0x5c006807b081e 0x1d02018c0050116 0x46c018800500da) (w 0x18cc01984728063 0x1cc1be84390956 0x95a019c40f034a 0xee4ed84d5085a)) (q (w 0x191c26d885512fd 0x84c03284ab058a 0xc4019803b000e 0x1ec00b808b081e) (w 0x312003c0b10236 0x143a28789043a 0xd6c2988024802f 0x23404780290a2a)))) (q (q (q (w 0x101c128814504da 0x45c0e9815a804b 0x21c0124029869e 0x132c014402591e2) (w 0x40c08780488053 0x1bc04880c1054e 0x7c401481e300f2 0x21543f6872f0cf6)) (q (w 0x554059854302be 0xa60e3807b04ea 0xa2018c1e30069 0x191c32286510b16) (w 0x55405984070946 0xa6018807b0012 0xc612a814d10b9 0xbc06280290e25))) (q (q (w 0xb8c4fb80250e62 0x1fb42dd85e900aa 0x128c323864f0c9a 0x1c0aa86970166) (w 0x1ec203872f0cf6 0x992012c00d0012 0x16b40378151012a 0xcbc1a781f10ad2)) (q (w 0x28a40af8543068a 0x1c4c0e380ab062e 0x101c3c68031018a 0x162c32287f70002) (w 0x56c4d688550ca2 0x20c0c686470fda 0x55433d872f0012 0x288412a82ba8053)))))) (q (q (q (q (q (w 0x27dc14e884b00ea 0x1fb4300802906ce 0x1944323864f0a5e 0x24397818d0106) (w 0x1ec0068007004a 0x1a5c05a8006804b 0xdb413180448053 0x554059872f0102)) (q (w 0x193c2dd86450fee 0xbe03d80091256 0x71c01780fb0e61 0x11c0f181630e26) (w 0x3434b80290f1a 0xa60128065000e 0x34c071828d00d5 0x36c06480a4805f))) (q (q (w 0x236c01783550176 0x10b410183dd0496 0x1c162805109b6 0x5c0128065080e) (w 0x22e43238855014e 0x1ec00480290f1a 0xa60b181d8804b 0x7cc26c4025804a)) (q (w 0x9403680b6805f 0x5e0028017000e 0x47419c80190215 0x10fc182801984ba) (w 0xb1408e80ad09a6 0x22c08d800d0022 0xce0098232804b 0x1c0aa807b004a)))) (q (q (q (w 0x1a012c08b002e 0xc343c6403580b6 0xc1c01a8731057a 0x554006805503c6) (w 0x52c04584a1000e 0x19403d8017004a 0x1f7c21c8904806b 0x2cc04580350e82)) (q (w 0x940a5800702aa 0x5e201ac07b002e 0x134c502843f0032 0x5c08e8465015a) (w 0x9408d8035058a 0x10e4481892a8033 0x1ce400c87410fbe 0x52c01a82c50036))) (q (q (w 0x1ec045811b002e 0x2b41134019804a 0x1c0aa80330022 0x3403d811b002e) (w 0x10b404e40078116 0x52c3c683f50562 0x134a006c0ad0d2e 0x3403282c50146)) (q (w 0x17a006c14b015a 0x343a087df0872 0x5c03d80010296 0x6400386970236) (w 0x412000c0290116 0x1e1b3807d00ee 0x9540e386030441 0x460a3802c801b))))) (q (q (q (q (w 0x5e00080030449 0x1d1415880211015 0x143a0807b000a 0x5c3c6807b0296) (w 0x180402540178436 0x191c327852f0fda 0x4641b388d50ca2 0xc004401980fa)) (q (w 0x22c00980168007 0x2ad418e401380f6 0x6e1328026802f 0x9600080230011) (w 0x1cc2013c37100f5 0x64017402982e6 0x1d140df81ab0042 0xa400982330002))) (q (q (w 0x8c42380250466 0xe200cc0130002 0x1d1402a802110f2 0x9441198027085a) (w 0x12544a886470fda 0x492013c07b0002 0x6fc0d580210106 0x4c000807b0e8a)) (q (w 0x254432387ed004e 0x125403d80230032 0x1b6401282330002 0x6603280010046) (w 0x9e011801300b9 0xa6118800500a5 0x114c18481531369 0x101c21a84bf0026)))) (q (q (q (w 0x17a4322881f0fee 0x424a89290c9a 0xa433d878d00f6 0x18c3c6402d8012) (w 0xa426d801d0e72 0x5b4398800100f6 0x14004802d0e8a 0x10b416a8202803b)) (q (w 0x634323885509b6 0x1ec203807f0026 0x143a2816d0052 0x59c061402d803a) (w 0x125403f88cd102e 0x3dc03d8435080e 0x12840008465099a 0xc00e8029005a))) (q (q (w 0x55c30e401d8002 0x103c00084530562 0xa63c6842d00f6 0x19343fb85e909b6) (w 0x14c00e83750c8a 0x4002874502da 0x7600080030462 0x3fc50682af069d)) (q (w 0x160c1b0834e805b 0x51c55c8437085e 0x101c03e8a1d012e 0x24dc0c782c28067) (w 0xa2201ac48f0392 0x92c16680dd020e 0x6bc1ee847102fa 0x18d40188261006a)))))))) (q (q (q (q (q (q (w 0x1fdc20384530c3a 0x1fb42978645103e 0xcc32685e910aa 0xf432386510b16) (w 0x4e2018c07b0002 0x72451488e506c2 0x10dc21781af0922 0x1ce419f80c68067)) (q (w 0x8ac5148057030e 0xc40be847108e6 0x39c3fb84530c3a 0x2adc0a6885507ba) (w 0x17a43f6803300fa 0x162c20386450c9a 0x14c01e86470ca2 0x1cbc33d81bf043a))) (q (q (w 0x7403280010046 0x6a018c78d00f6 0xd6c2d883611576 0x5241ef851b090a) (w 0x162c42a81d50392 0x191432886470fee 0x51c553805306ea 0x1ec2078085043a)) (q (w 0x8c33d872f00ca 0x1cc200dc001003a 0x1540f188f10056 0x1b6403284950026) (w 0x191c3f6801d0046 0x403d8407119a 0x6c042821d00a6 0x400e802300ca)))) (q (q (q (w 0x2ac027401b8062 0x71c4d38275035e 0x24540c288ad0e26 0x1cbc24a810d006e) (w 0x191440f801b0cf6 0x1fb4328852f0b16 0x233432685e90c8e 0x20c029807b080e)) (q (w 0xae000801d0046 0x9d402689d50c79 0x12540e389cb134e 0x14bc2c58645103e) (w 0x6c39782a90ca2 0x101c46686470fda 0x74011808300f6 0x3447240318002))) (q (q (w 0x162c00981af0922 0x233432387ed0ca2 0x36000807b080e 0x35400f8ae503e9) (w 0xac0188713115a 0x6c3a2804100a6 0x400e80230026 0xb8c10a8712803f)) (q (w 0x7c04f81ff018a 0x101c36c88cd0c8a 0x74011807b00a6 0x7e009801b0002) (w 0x400f801d004d 0x6c02084da803f 0x1fdc02987450052 0x12a432685e90c8a))))) (q (q (q (q (w 0x1ec00f840f092a 0x2554000801d0046 0x314000801d0046 0x74032801b0026) (w 0x400e80230012 0xbb40118a628013 0x9200dc001099a 0x94c127401d85da)) (q (w 0xbb4011801307c6 0x26c00589af0036 0x101c251864710aa 0x74000849500f6) (w 0x32c1f1401f8012 0x215403c81d3135e 0x2c24a84a30c8e 0x7403d84070002))) (q (q (w 0x3c00f83150012 0x15cc2c581470136 0x128c32388550ca2 0x7424a807b080e) (w 0x6d43c6400f8002 0x6fc02a81bd0e26 0x8c009800f0db2 0x400e800905da)) (q (w 0x1ec0088008803f 0x1540df4011803a 0xbb401189f70022 0x128c00f86470fda) (w 0x125403d8009080e 0x3a00fc001003a 0x7403d84070022 0x11cc54f878c801f)))) (q (q (q (w 0xbb401188250086 0x19342f486450fee 0x101c251800f0016 0x4c00e8001092a) (w 0xb2012c07b0012 0x14bc322881f0222 0x56c005801f0ca2 0x101c25186470fda)) (q (w 0x400e84950012 0x5c0a6802500f6 0x20c006815b01da 0x14bc00d82ed0046) (w 0x17a432387ed0ca2 0x7c24a84a30c9a 0x7403d84070002 0x26a419a400d8012))) (q (q (w 0xbb40118013068e 0x2c007864d0bd2 0x191440f89cd1396 0x1ec00484070946) (w 0x3e000801d092a 0xd240c489a9000d 0xaac007882509ce 0xca4485836b04aa)) (q (w 0xd9c08c807d1096 0xbb4011800b001a 0x191c3f68645103e 0x19342f4864f0c02) (w 0x1ec00484070946 0x7c000801d092a 0x128c32287f7002a 0x7424a807b080e)))))) (q (q (q (w 0xbb405382490002 0x128c32387ed003e 0x400e8495080e 0x84017400780f6) (w 0x7400380b90356 0x417680230e8a 0x103c00880130036 0x6c00e80070032)) (q (w 0x1e004807b05da 0x19a002c005136d 0x42508005058a 0x1c03280090026) (w 0x2fa002c0010006 0x452080af01fa 0x128400280090026 0x4001800700ca))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h64 h81 h91 h96 h105 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2295216 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u30 Z1503 30),Z2655,Z3762⟩,⟨Z455,Z1848,Z2908,Z3921⟩,⟨(R u71 Z742 71),(R (R Z2166 u105 105) u122 122),Z3295,Z4008⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),Z2369,Z3563,(R Z4121 u114 114)⟩⟩,⟨⟨Z160,(R u30 Z1524 30),Z2693,Z3803⟩,⟨(R u91 Z529 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3052,Z3951⟩,⟨Z776,Z2252,Z3325,Z4058⟩,⟨Z1191,Z2401,Z3617,Z4137⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1620 30),Z2794,Z3837⟩,⟨Z593,(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57),Z3970⟩,⟨Z876,Z2268,Z3386,(R Z4075 u96 96)⟩,⟨Z1224,(R Z2459 u64 64),Z3665,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z366 71),Z1765,Z2832,Z3879⟩,⟨(R u30 Z671 30),Z2056,Z3230,Z3989⟩,⟨(R Z992 u28 28),Z2336,Z3471,Z4105⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R Z2564 u49 49),Z3719,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u30 (R u26 Z1507 26) 30),Z2659,Z3776⟩,⟨Z479,Z1866,(R u57 Z2921 57),Z3933⟩,⟨(R u71 Z749 71),(R Z2191 u44 44),Z3304,(R Z4012 u115 115)⟩,⟨(R u7 Z1137 7),Z2373,Z3569,Z4125⟩⟩,⟨⟨Z164,Z1563,(R u37 Z2714 37),Z3823⟩,⟨Z548,(R u37 Z1910 37),(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z3955 u115 115)⟩,⟨Z780,Z2256,Z3333,Z4062⟩,⟨Z1198,Z2414,Z3632,(R Z4141 u114 114)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2804 u114 114) u117 117),Z3860⟩,⟨Z597,(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57),(R Z3974 u114 114)⟩,⟨Z880,(R u37 Z2278 37),Z3424,Z4079⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2470,Z3690,(R Z4157 u114 114)⟩⟩,⟨⟨(R u1 Z389 1),Z1791,Z2866,Z3883⟩,⟨(R Z701 u94 94),(R u57 Z2076 57),(R Z3234 u64 64),(R Z3993 u114 114)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2343,Z3506,(R Z4109 u115 115)⟩,⟨Z1440,Z2613,Z3733,Z1440⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u30 (R u26 Z1513 26) 30),Z2663,Z3783⟩,⟨Z493,(R u37 Z1873 37),(R u57 Z2928 57),Z3940⟩,⟨Z765,Z2203,(R Z3314 u96 96),Z4016⟩,⟨(R u7 Z1148 7),Z2382,Z3603,Z4129⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u91 Z1590 91),Z2758,Z3827⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1934 101),Z3097,Z3959⟩,⟨Z791,Z2260,Z3351,(R Z4067 u96 96)⟩,⟨Z1202,Z2432,Z3651,Z4145⟩⟩,⟨⟨(R u7 Z341 7),Z1726,Z2810,Z3864⟩,⟨Z628,Z2025,Z3198,Z3978⟩,⟨(R (R Z938 u17 17) u27 27),(R u101 Z2311 101),Z3432,Z4089⟩,⟨(R u26 Z1296 26),Z2485,Z3707,(R Z4161 u115 115)⟩⟩,⟨⟨Z440,Z1819,(R Z2880 u64 64),Z3895⟩,⟨(R u7 Z713 7),Z2126,(R (R Z3258 u123 123) u125 125),Z3997⟩,⟨(R Z1021 u83 83),Z2356,Z3512,Z4113⟩,⟨(R u30 Z1457 30),Z2647,Z3752,(R u30 Z1457 30)⟩⟩⟩,⟨⟨⟨Z155,(R u30 (R u26 Z1517 26) 30),Z2667,Z3789⟩,⟨Z506,(R u37 (R Z1888 u5 5) 37),(R u57 Z3002 57),Z3946⟩,⟨Z771,(R (R Z2220 u105 105) u123 123),Z3319,Z4054⟩,⟨Z1182,Z2388,Z3613,Z4133⟩⟩,⟨⟨(R u7 Z304 7),(R u91 Z1598 91),Z2766,Z3831⟩,⟨Z576,(R u101 Z1941 101),(R (R Z3102 u122 122) u123 123),(R Z3965 u96 96)⟩,⟨Z802,Z2264,Z3359,(R Z4071 u96 96)⟩,⟨Z1212,Z2439,Z3656,Z4149⟩⟩,⟨⟨(R u71 Z361 71),Z1735,Z2821,Z3875⟩,⟨(R (R Z651 u69 69) u73 73),Z2033,(R (R Z3208 u94 94) u125 125),(R Z3984 u96 96)⟩,⟨Z973,Z2330,Z3437,Z4097⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2557,Z3713,Z4165⟩⟩,⟨⟨(R u26 Z450 26),(R Z1839 u44 44),(R Z2885 u64 64),Z3907⟩,⟨(R u7 Z725 7),(R (R Z2141 u44 44) u58 58),(R (R Z3263 u123 123) u125 125),Z4003⟩,⟨Z1076,Z2362,Z3545,Z4117⟩,⟨(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),Z2651,Z3758,(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u30 Z1504 30),Z2656,Z3763⟩,⟨(R u26 Z456 26),Z1851,Z2910,Z3923⟩,⟨(R u71 Z745 71),(R (R Z2167 u105 105) u122 122),Z3296,Z4009⟩,⟨(R (R Z1128 u82 82) u94 94),Z2370,Z3564,(R Z4122 u115 115)⟩⟩,⟨⟨Z161,Z1553,(R (R Z2694 u114 114) u115 115),Z3810⟩,⟨(R u91 Z538 91),(R u37 Z1906 37),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3952⟩,⟨Z777,Z2253,Z3327,(R Z4059 u114 114)⟩,⟨Z1193,Z2404,Z3618,Z4138⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1631 u28 28) u64 64),Z2795,Z3854⟩,⟨Z594,(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),Z3971⟩,⟨Z877,Z2269,Z3388,(R Z4076 u96 96)⟩,⟨Z1227,(R (R Z2460 u44 44) u64 64),Z3666,(R Z4154 u114 114)⟩⟩,⟨⟨(R u71 Z368 71),Z1773,(R (R Z2855 u115 115) u117 117),Z3880⟩,⟨Z683,(R u57 Z2067 57),Z3231,Z3990⟩,⟨(R Z994 u28 28),Z2340,Z3475,Z4106⟩,⟨(R u91 Z1428 91),(R (R Z2565 u49 49) u58 58),Z3721,(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u30 Z1510 30),Z2660,Z3778⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z1868,(R u57 Z2922 57),Z3935⟩,⟨(R u71 Z751 71),(R Z2193 u44 44),Z3307,Z4013⟩,⟨(R u7 Z1139 7),Z2374,Z3570,Z4126⟩⟩,⟨⟨Z184,Z1568,(R Z2722 u49 49),Z3824⟩,⟨(R Z567 u28 28),(R u37 Z1911 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3956⟩,⟨Z782,Z2257,Z3335,Z4063⟩,⟨Z1199,Z2420,Z3635,(R Z4142 u115 115)⟩⟩,⟨⟨Z334,Z1712,Z2806,Z3861⟩,⟨Z598,(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57),(R Z3975 u115 115)⟩,⟨(R u26 Z882 26),(R u37 Z2290 37),Z3425,Z4082⟩,⟨(R u57 Z1254 57),Z2480,Z3691,(R Z4158 u115 115)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2869,Z3884⟩,⟨(R Z702 u94 94),(R u57 Z2080 57),(R Z3235 u64 64),(R Z3994 u115 115)⟩,⟨(R (R Z1018 u82 82) u83 83),Z2344,Z3508,Z4110⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z2615 u49 49),Z3738,(R (R Z1446 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u30 Z1514 30),Z2664,Z3784⟩,⟨Z494,(R u37 Z1874 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3941⟩,⟨Z768,(R (R Z2217 u105 105) u123 123),(R Z3315 u96 96),(R Z4050 u96 96)⟩,⟨(R u7 Z1149 7),Z2383,Z3604,Z4130⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u91 Z1591 91),Z2760,Z3828⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1936 101),(R (R Z3099 u122 122) u123 123),Z3960⟩,⟨Z795,Z2261,Z3352,(R Z4068 u96 96)⟩,⟨Z1203,Z2433,Z3652,Z4146⟩⟩,⟨⟨(R u7 Z342 7),Z1729,Z2811,Z3866⟩,⟨Z629,Z2028,(R (R Z3205 u122 122) u125 125),Z3979⟩,⟨(R (R Z943 u17 17) u27 27),(R u101 Z2317 101),Z3433,(R Z4091 u114 114)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z2486,Z3708,Z4162⟩⟩,⟨⟨(R u26 Z443 26),Z1822,(R Z2881 u64 64),Z3897⟩,⟨(R u7 Z714 7),Z2135,(R (R Z3259 u123 123) u125 125),Z3998⟩,⟨(R Z1022 u82 82),Z2358,Z3515,Z4114⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z2648,Z3753,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z156,(R u30 (R u26 Z1518 26) 30),Z2690,Z3791⟩,⟨(R Z514 u27 27),(R u101 Z1889 101),(R u57 Z3010 57),Z3948⟩,⟨Z773,(R (R Z2222 u105 105) u123 123),Z3321,Z4055⟩,⟨Z1186,Z2389,Z3614,(R Z4134 u114 114)⟩⟩,⟨⟨(R u7 Z311 7),(R Z1603 u96 96),Z2777,Z3832⟩,⟨Z581,Z1958,(R Z3103 u123 123),Z3966⟩,⟨(R Z808 u96 96),Z2265,Z3382,(R Z4072 u96 96)⟩,⟨Z1215,Z2444,Z3658,Z4150⟩⟩,⟨⟨(R u71 Z362 71),Z1749,Z2824,Z3876⟩,⟨Z652,Z2034,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3985⟩,⟨Z982,Z2332,Z3439,Z4099⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2560,Z3715,Z4166⟩⟩,⟨⟨(R u26 Z452 26),(R Z1842 u44 44),Z2886,(R Z3909 u96 96)⟩,⟨(R u71 Z736 71),(R (R Z2143 u44 44) u58 58),Z3291,Z4005⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),Z2365,Z3546,Z4118⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),Z2652,Z3759,(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u30 (R u26 Z1505 26) 30),Z2657,Z3764⟩,⟨(R u26 Z459 26),Z1854,Z2911,Z3925⟩,⟨(R u71 Z746 71),(R (R Z2168 u105 105) u122 122),Z3301,Z4010⟩,⟨Z1129,Z2371,Z3566,(R Z4123 u115 115)⟩⟩,⟨⟨Z162,Z1557,(R (R Z2696 u114 114) u115 115),Z3818⟩,⟨(R (R Z541 u67 67) u73 73),(R u37 Z1907 37),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3953⟩,⟨Z778,Z2254,Z3328,(R Z4060 u115 115)⟩,⟨Z1195,Z2408,Z3619,Z4139⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u1 Z1666 1) 37),Z2799,Z3858⟩,⟨Z595,(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z3972⟩,⟨(R u26 Z878 26),Z2270,Z3390,(R Z4077 u96 96)⟩,⟨(R Z1232 u96 96),(R (R Z2461 u44 44) u64 64),Z3670,(R Z4155 u114 114)⟩⟩,⟨⟨(R u71 Z370 71),Z1787,Z2859,Z3881⟩,⟨Z685,(R u57 Z2070 57),(R Z3232 u64 64),Z3991⟩,⟨(R Z995 u28 28),Z2341,Z3500,Z4107⟩,⟨(R u91 Z1429 91),(R (R Z2566 u49 49) u58 58),Z3722,(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 (R u26 Z1511 26) 30),Z2661,Z3780⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1869,(R u57 Z2924 57),Z3937⟩,⟨Z758,(R Z2194 u44 44),(R Z3312 u96 96),Z4014⟩,⟨(R u7 Z1143 7),Z2375,Z3601,Z4127⟩⟩,⟨⟨Z185,Z1569,Z2753,Z3825⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 Z1913 37),Z3095,Z3957⟩,⟨Z785,Z2258,Z3337,Z4064⟩,⟨Z1200,Z2424,Z3644,Z4143⟩⟩,⟨⟨(R u7 Z339 7),Z1723,Z2807,Z3862⟩,⟨Z603,Z2011,Z3158,Z3976⟩,⟨(R u26 Z884 26),Z2299,Z3427,Z4085⟩,⟨(R u30 (R u26 Z1293 26) 30),Z2482,Z3692,(R Z4159 u115 115)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1817 u67 67) u97 97) u115 115),Z2875,Z3885⟩,⟨(R Z704 u94 94),Z2117,(R Z3236 u64 64),Z3995⟩,⟨(R (R Z1019 u82 82) u83 83),Z2353,Z3509,Z4111⟩,⟨Z1447,(R Z2616 u49 49),Z3742,Z1447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u30 Z1515 30),Z2665,Z3786⟩,⟨Z497,(R u37 Z1876 37),(R u57 Z3000 57),Z3944⟩,⟨Z769,(R Z2218 u105 105),Z3317,Z4051⟩,⟨(R u71 Z1163 71),Z2385,Z3610,Z4131⟩⟩,⟨⟨Z287,(R u91 Z1592 91),Z2764,Z3829⟩,⟨Z574,(R u101 Z1937 101),(R (R Z3100 u122 122) u123 123),Z3961⟩,⟨Z797,Z2262,Z3353,(R Z4069 u96 96)⟩,⟨Z1205,Z2435,Z3653,(R Z4147 u114 114)⟩⟩,⟨⟨(R u7 Z343 7),Z1732,Z2815,Z3868⟩,⟨Z635,Z2029,(R (R (R Z3206 u94 94) u122 122) u125 125),Z3980⟩,⟨Z970,(R (R Z2325 u105 105) u125 125),Z3434,(R Z4093 u115 115)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2487,Z3710,Z4163⟩⟩,⟨⟨Z444,Z1825,(R Z2883 u64 64),Z3899⟩,⟨(R u7 Z722 7),(R (R Z2138 u44 44) u58 58),(R (R Z3260 u123 123) u125 125),Z4001⟩,⟨Z1038,Z2359,Z3521,Z4115⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z2649,Z3754,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z158,(R u30 (R u26 Z1519 26) 30),Z2691,Z3792⟩,⟨(R Z519 u27 27),(R u101 Z1891 101),(R u57 Z3011 57),Z3949⟩,⟨Z774,Z2250,Z3322,Z4056⟩,⟨Z1187,Z2392,Z3615,(R Z4135 u115 115)⟩⟩,⟨⟨(R u7 Z312 7),(R u30 Z1608 30),Z2778,Z3833⟩,⟨Z588,(R u37 (R u7 Z1962 7) 37),(R Z3104 u122 122),Z3968⟩,⟨(R Z809 u96 96),Z2266,Z3384,(R (R Z4073 u96 96) u114 114)⟩,⟨Z1220,(R (R Z2456 u44 44) u64 64),Z3661,Z4151⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2829,Z3877⟩,⟨(R u30 Z664 30),Z2054,Z3211,Z3987⟩,⟨Z986,Z2333,Z3443,Z4103⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z2562 u49 49) u58 58),Z3716,Z4167⟩⟩,⟨⟨Z453,(R Z1843 u44 44),Z2896,Z3915⟩,⟨(R u71 Z739 71),(R (R Z2164 u105 105) u122 122),Z3292,Z4006⟩,⟨(R (R (R Z1124 u82 82) u85 85) u94 94),Z2367,Z3547,Z4119⟩,⟨(R u30 (R u26 Z1501 26) 30),Z2653,Z3760,(R u30 (R u26 Z1501 26) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u30 (R u26 Z1506 26) 30),Z2658,Z3775⟩,⟨(R u26 Z460 26),Z1865,(R u57 Z2919 57),(R Z3929 u115 115)⟩,⟨(R u71 Z748 71),Z2170,Z3302,(R Z4011 u114 114)⟩,⟨(R u7 Z1135 7),Z2372,Z3568,Z4124⟩⟩,⟨⟨Z163,Z1562,(R u37 Z2703 37),Z3820⟩,⟨Z546,(R u37 Z1908 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3954 u114 114)⟩,⟨Z779,Z2255,Z3331,Z4061⟩,⟨Z1197,Z2411,Z3620,Z4140⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2802 u114 114) u117 117),Z3859⟩,⟨Z596,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),Z3973⟩,⟨(R u26 Z879 26),Z2276,Z3401,(R Z4078 u96 96)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2467,Z3689,(R Z4156 u114 114)⟩⟩,⟨⟨Z386,Z1788,Z2862,Z3882⟩,⟨Z687,(R u57 Z2074 57),(R Z3233 u64 64),Z3992⟩,⟨(R Z996 u28 28),Z2342,Z3501,(R Z4108 u114 114)⟩,⟨(R u91 Z1430 91),(R Z2567 u58 58),Z3724,(R u91 Z1430 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u30 (R u26 Z1512 26) 30),Z2662,Z3782⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1870,(R u57 Z2925 57),Z3939⟩,⟨Z764,(R Z2195 u44 44),(R Z3313 u96 96),Z4015⟩,⟨(R u7 Z1146 7),Z2376,Z3602,Z4128⟩⟩,⟨⟨Z187,(R Z1574 u27 27),Z2754,Z3826⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1932 101),Z3096,Z3958⟩,⟨Z788,Z2259,Z3339,(R Z4065 u96 96)⟩,⟨Z1201,Z2430,Z3645,Z4144⟩⟩,⟨⟨(R u7 Z340 7),Z1724,Z2808,Z3863⟩,⟨(R Z620 u5 5),Z2022,(R (R Z3179 u58 58) u64 64),Z3977⟩,⟨Z924,(R u101 Z2304 101),Z3430,Z4087⟩,⟨(R u30 (R u26 Z1294 26) 30),Z2483,Z3696,(R Z4160 u115 115)⟩⟩,⟨⟨Z410,Z1818,Z2878,Z3886⟩,⟨(R u7 Z710 7),Z2122,Z3247,Z3996⟩,⟨(R (R Z1020 u82 82) u83 83),Z2354,Z3510,Z4112⟩,⟨(R u30 Z1449 30),(R Z2618 u49 49),Z3746,(R u30 Z1449 30)⟩⟩⟩,⟨⟨⟨Z141,(R u30 Z1516 30),Z2666,Z3787⟩,⟨Z500,(R u37 Z1885 37),(R u57 Z3001 57),(R Z3945 u96 96)⟩,⟨Z770,(R (R Z2219 u105 105) u123 123),Z3318,Z4053⟩,⟨(R u71 Z1175 71),Z2386,Z3612,Z4132⟩⟩,⟨⟨Z293,(R u91 Z1597 91),Z2765,Z3830⟩,⟨Z575,(R u101 Z1939 101),(R (R Z3101 u122 122) u123 123),Z3964⟩,⟨Z799,Z2263,Z3355,(R Z4070 u96 96)⟩,⟨Z1209,Z2437,Z3654,(R Z4148 u115 115)⟩⟩,⟨⟨(R u7 Z344 7),Z1734,Z2817,Z3873⟩,⟨(R (R Z647 u69 69) u73 73),Z2031,(R (R (R Z3207 u94 94) u122 122) u125 125),Z3983⟩,⟨Z971,Z2329,Z3436,Z4095⟩,⟨(R u91 Z1373 91),Z2553,Z3712,Z4164⟩⟩,⟨⟨Z447,Z1831,(R Z2884 u64 64),Z3901⟩,⟨(R u7 Z723 7),(R (R Z2140 u44 44) u58 58),(R Z3262 u123 123),(R Z4002 u96 96)⟩,⟨(R (R Z1044 u5 5) u17 17),Z2361,Z3524,Z4116⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z2650,Z3756,(R (R (R Z1497 u85 85) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z159,(R u30 Z1520 30),Z2692,Z3801⟩,⟨(R u91 Z525 91),(R u101 Z1895 101),(R u57 Z3013 57),Z3950⟩,⟨Z775,Z2251,Z3324,Z4057⟩,⟨Z1189,Z2394,Z3616,Z4136⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1609 30),Z2793,Z3835⟩,⟨Z591,(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57),Z3969⟩,⟨(R u26 Z875 26),Z2267,Z3385,(R (R Z4074 u96 96) u115 115)⟩,⟨Z1221,(R (R Z2458 u44 44) u64 64),Z3663,Z4152⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2830,Z3878⟩,⟨(R u30 Z668 30),Z2055,Z3227,Z3988⟩,⟨Z989,Z2335,Z3469,Z4104⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R Z2563 u49 49) u58 58),Z3718,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u26 Z454 26),(R Z1844 u44 44),Z2900,Z3918⟩,⟨(R u71 Z740 71),(R Z2165 u105 105),Z3293,Z4007⟩,⟨(R (R Z1126 u85 85) u94 94),Z2368,Z3550,(R Z4120 u114 114)⟩,⟨(R u30 Z1502 30),Z2654,Z3761,(R u30 Z1502 30)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
