import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2446910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (lf 88255274378863047984037892) (lf 15369543813) (lf 9372022478413690945710)) (node (node (lf 24740957888517) (lf 126455917625396) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 1958095) (lf 140203706269886)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 93091568025196665124454420) (lf 1135030266232406172) (lf 3440941)) (node (lf 4228128799) (lf 103916399665325) (lf 7047274569) (lf 3359083))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 99135754527527676485877768) (lf 974899)) (node (node (lf 647215) (lf 12482895930) (lf 647215) (lf 647215)) (lf 1053944579064430763) (lf 1777813) (lf 3350935)) (node (lf 18143619751945) (lf 11437512780695877238806) (lf 123710025212065) (lf 3359035)) (node (lf 14966841503) (lf 1564735) (lf 15638012073) (lf 3449251))) (node (node (node (lf 581639) (lf 11274838056) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 876635) (lf 8523800631)) (node (node (lf 3288604689) (lf 13422420040) (lf 3288604689) (lf 3288604689)) (lf 1062952877763674252) (lf 48934106505241) (lf 3326223)) (node (lf 32437673631771) (lf 101716973658265) (lf 107598678076773038304280644) (lf 3457353)) (node (lf 10805813393) (lf 105015911309487) (lf 59930162339885) (lf 10469212167))) (node (node (node (lf 79790579942186610048679940) (lf 13892943916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786647049) (lf 15906513101) (lf 8389500989)) (node (node (lf 15944596496389) (lf 16912449615) (lf 15944596496389) (lf 15944596496389)) (lf 26941055115281) (lf 53332555816989) (lf 3490079)) (node (lf 85837127663781805736280084) (lf 104466155389082) (lf 108203214782563847118798918) (lf 3277149)) (node (lf 24741763391523) (lf 12617973920) (lf 139104127590573) (lf 1695879)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130211) (lf 98530627489893313900199942) (lf 15906709713)) (node (node (lf 112711552868493) (lf 12214362166) (lf 112711552868493) (lf 112711552868493)) (lf 10994736874783114616866) (lf 12396576851988690042896) (lf 1024097)) (node (lf 47832446984211) (lf 103366442524836) (lf 53332690001951) (lf 3375413)) (node (lf 4228112407) (lf 139100906021037) (lf 7047258153) (lf 3244399))) (node (node (node (lf 11074084997) (lf 10469629980) (lf 11074084997) (lf 11074084997)) (lf 8412490009117514285188) (lf 8560262142083443769540) (lf 13651140118578578866226)) (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 14832672917) (lf 3514795)) (node (lf 10330573015638421438472) (lf 104465954168998) (lf 123709890896033) (lf 3211583)) (node (lf 53328528793629) (lf 69823216672815) (lf 7449960547) (lf 3187075))) (node (node (node (lf 1630343) (lf 11274993704) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 1925327) (lf 958553)) (node (node (lf 14026940557) (lf 125357748158536) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 6510288921) (lf 3375385)) (node (lf 10404368998033204142098) (lf 34638576050203) (lf 107598678076771388835266596) (lf 3244363)) (node (lf 15100813465) (lf 140200551833775) (lf 16980484331) (lf 11543085063))) (node (node (node (lf 92919001325701) (lf 126455380754476) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331913224) (lf 15906611405) (lf 16980345020)) (node (node (lf 10182728842672787832836) (lf 15033172054) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3557187619) (lf 68725718491165) (lf 3178789)) (node (lf 88521223397525) (lf 68723570860085) (lf 108203214782563297027211302) (lf 3490145)) (node (lf 55528357404707) (lf 1613893) (lf 1957999) (lf 15033491552)))) (node (node (node (node (lf 10872733828) (lf 123155503644696) (lf 10872733828) (lf 10872733828)) (lf 99517413531813) (lf 1035941177416278150) (lf 15973810384)) (node (node (lf 918820095555379332) (lf 12214517814) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204361732267) (lf 15101206733) (lf 3195139)) (node (lf 100615985504407) (lf 1499191) (lf 105785658228184424664121374) (lf 3506485)) (node (lf 10805829783) (lf 16980091061) (lf 128108608659657) (lf 3359091))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 8560262142083443769480) (lf 8389566565)) (node (node (lf 1433759) (lf 13422362691) (lf 1433759) (lf 1433759)) (lf 90671650296583557193433100) (lf 12618104422856315822102) (lf 3178761)) (node (lf 119307817394313) (lf 12416639157) (lf 1013431976446263456) (lf 3195205)) (node (lf 10625756950164884652048) (lf 12819325103) (lf 16040960235) (lf 3416479))) (node (node (node (lf 40133315338245) (lf 138549740404776) (lf 40133315338245) (lf 40133315338245)) (lf 127005875298467) (lf 6241787981) (lf 8389615707)) (node (node (lf 936836693155217544) (lf 704591) (lf 936836693155217544) (lf 936836693155217544)) (lf 11745452199) (lf 14564270233) (lf 3522841)) (node (lf 12483543195) (lf 94905178124558541550665754) (lf 130307497435301) (lf 3391821)) (node (lf 2617548835) (lf 12819341473) (lf 139104127639725) (lf 12214255623))) (node (node (node (lf 110511187435657) (lf 102266661453876) (lf 110511187435657) (lf 110511187435657)) (lf 128105521160357) (lf 1695823) (lf 2089087)) (node (node (lf 10268876933) (lf 17046683734) (lf 10268876933) (lf 10268876933)) (lf 3959840803) (lf 15101304989) (lf 3375401)) (node (lf 121508719730837) (lf 33538661785629) (lf 1071984270166769830) (lf 3424613)) (node (lf 55528357437477) (lf 11953832472922519257092) (lf 16040943847) (lf 15436144742)))) (node (node (node (node (lf 2483101701) (lf 139648178307096) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 40136939708425) (lf 958563)) (node (node (lf 253969) (lf 138550679928886) (lf 253969) (lf 253969)) (lf 102816082649251) (lf 14027399313) (lf 3260675)) (node (lf 18143619768341) (lf 65424633159703) (lf 1843297) (lf 3424567)) (node (lf 12819095707) (lf 103915996946589) (lf 128108608430249) (lf 3252619))) (node (node (node (lf 1105927) (lf 94569274638376) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 876621) (lf 974951)) (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 130304812884109) (lf 53332287348809) (lf 3211535)) (node (lf 7969822186296669536392) (lf 12416639129) (lf 6778806307) (lf 3227975)) (node (lf 123705863954585) (lf 12819292319) (lf 68726792478821) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 102266124582956) (lf 22541666230281) (lf 22541666230281)) (lf 8486322021408760414342) (lf 7315628109) (lf 8255135803)) (node (node (lf 1220629) (lf 15301640271) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 6241869851) (lf 3440925)) (node (lf 18143888187405) (lf 104466222637226) (lf 129757741613220) (lf 3359063)) (node (lf 11476967587) (lf 12752224440) (lf 16980484301) (lf 13422362631))) (node (node (node (lf 7379382255801213173892) (lf 13893009460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044928033423917192) (lf 909391) (lf 140203773386943)) (node (node (lf 12147925125) (lf 139653010145376) (lf 12147925125) (lf 12147925125)) (lf 11363464594523139899412) (lf 16980353229) (lf 3195179)) (node (lf 8117414157133615939724) (lf 12685107381) (lf 1908841) (lf 3408231)) (node (lf 29140078338053) (lf 15369576645) (lf 16040911023) (lf 17046757502))))) (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 88255274414894044026257412) (lf 1026932878649892996) (lf 16040960233)) (node (node (lf 42334217805837) (lf 138550545711156) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 1712209) (lf 1040509)) (node (node (lf 30238650343447) (lf 139653412798566) (lf 30238650343447) (lf 30238650343447)) (lf 11363716799950764670996) (lf 1826911) (lf 3457325)) (node (lf 6375612447) (lf 103916399665309) (lf 7047274537) (lf 3178861))) (node (node (node (lf 78582687194285503361908741) (lf 102265050841116) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229436549) (lf 99135754527527676485861384) (lf 1007715)) (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 1810629) (lf 3416479)) (node (lf 10330573015638421454868) (lf 11437512784544503480342) (lf 123710025179297) (lf 3391803)) (node (lf 8191210140627843104918) (lf 34638576148527) (lf 1049465172316979368) (lf 3473785))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 96218610196643) (lf 12175328519692063703106) (lf 7986798679)) (node (node (lf 5436219409) (lf 13893173320) (lf 5436219409) (lf 5436219409)) (lf 1062952877763625100) (lf 5973401625) (lf 3178773)) (node (lf 32437539397651) (lf 12416524441) (lf 107598678076773038304280612) (lf 3490121)) (node (lf 15100813469) (lf 140200551866551) (lf 68726792233005) (lf 10470088732))) (node (node (node (lf 79791760533807327459983364) (lf 11543429164) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940892388331929636) (lf 14027432077) (lf 114852565098911132447113276)) (node (node (lf 29139004497941) (lf 16913129596) (lf 29139004497941) (lf 29139004497941)) (lf 1369121227842879504) (lf 68725718605853) (lf 3178785)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 108203214782563847118798886) (lf 3211615)) (node (lf 29139809902627) (lf 565315) (lf 130307497500845) (lf 704519)))) (node (node (node (node (lf 1106053) (lf 10201194520) (lf 1106053) (lf 1106053)) (lf 99517413499043) (lf 98531217785703672605851654) (lf 130857723298000)) (node (node (lf 95118293049477) (lf 109963377180726) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318601250) (lf 12396644407632502292496) (lf 211114689265760)) (node (lf 47832447049751) (lf 103366442524820) (lf 69825498701855) (lf 3391797)) (node (lf 6375596055) (lf 139100906021021) (lf 57731139051561) (lf 3285391))) (node (node (node (lf 13221568645) (lf 13892812828) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 7969930299079227113608) (lf 1024117)) (node (node (lf 1695889) (lf 126456320278586) (lf 1695889) (lf 1695889)) (lf 24741897609229) (lf 120960776175764) (lf 3522821)) (node (lf 88520954929301) (lf 104465954168982) (lf 1013431976714764496) (lf 3277119)) (node (lf 18143888220177) (lf 69823216672799) (lf 8255299691) (lf 3219847))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 15705161932) (lf 1693418338862825560)) (node (node (lf 10805715081) (lf 126457259802696) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 5973286937) (lf 3408153)) (node (lf 10404369013426501148690) (lf 67623924883483) (lf 107598678076773038304034852) (lf 3260747)) (node (lf 15100813457) (lf 140200551833759) (lf 15906726061) (lf 11543830572))) (node (node (node (lf 110511187370117) (lf 138550008840236) (lf 110511187370117) (lf 110511187370117)) (lf 101716168335525) (lf 14832738445) (lf 139104060407996)) (node (node (lf 86321931657349) (lf 15301640278) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 12839366271999406604316) (lf 3211559)) (node (lf 88521223397517) (lf 33539064438813) (lf 131407143297191) (lf 3514795)) (node (lf 55528894275619) (lf 55530505183301) (lf 69826438324327) (lf 15301640199)))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 126457663250566) (lf 15839592656)) (node (node (lf 918828891648401540) (lf 123157516910646) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 14027432081) (lf 3219847)) (node (lf 86871620378758) (lf 34638307680279) (lf 140202833862815) (lf 3522869)) (node (lf 12819112095) (lf 12684992669) (lf 128108608659625) (lf 3391859))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 56627600613411) (lf 8560262142083443753096) (lf 8389566517)) (node (node (lf 1695903) (lf 1695811) (lf 1695903) (lf 1695903)) (lf 90673421238059478307602444) (lf 12618104419557713690646) (lf 3211529)) (node (lf 6789122479188201341064) (lf 101717107974313) (lf 1013430876934635680) (lf 3227973)) (node (lf 10625756950164884619280) (lf 12819325087) (lf 15906726059) (lf 3441021))) (node (node (node (lf 22541666164741) (lf 139649252048936) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 7315529805) (lf 8389615675)) (node (node (lf 1543675923) (lf 1695830) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 123709622395033) (lf 3195163)) (node (lf 1286173) (lf 94905178124558541550600218) (lf 129757943210180) (lf 3457357)) (node (lf 2886000675) (lf 12819308705) (lf 16980484325) (lf 12214919222))) (node (node (node (lf 110512261177481) (lf 12080144436) (lf 110512261177481) (lf 110512261177481)) (lf 128105521160329) (lf 663631) (lf 8523735135)) (node (node (lf 12147957909) (lf 125359358771296) (lf 12147957909) (lf 12147957909)) (lf 1482805) (lf 139103322218701) (lf 3408169)) (node (lf 6936696433977169445004) (lf 68723570810925) (lf 127558852591782) (lf 3457381)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 17114718443) (lf 16912449543)))) (node (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 48933166964745) (lf 958515)) (node (node (lf 385041) (lf 139650191573046) (lf 385041) (lf 385041)) (lf 129205167055019) (lf 15101206673) (lf 3285391)) (node (lf 13745439023113) (lf 11437260579116744491030) (lf 106389051217826615441096736) (lf 3473719)) (node (lf 14966579355) (lf 139100905971885) (lf 15638241481) (lf 3375481))) (node (node (node (lf 73735) (lf 98967321215016) (lf 73735) (lf 73735)) (lf 56628540137507) (lf 745551) (lf 974935)) (node (node (lf 2214731785) (lf 15435874371) (lf 2214731785) (lf 2214731785)) (lf 846771849111306380) (lf 6510288983) (lf 3244303)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 7181492323) (lf 3342663)) (node (lf 15100813471) (lf 17114325175) (lf 59930565189677) (lf 3342721))) (node (node (node (lf 40133852274697) (lf 11543273516) (lf 40133852274697) (lf 40133852274697)) (lf 8486322024707295297670) (lf 100344827939109294114897932) (lf 2072701)) (node (node (lf 15944596496403) (lf 15302516836) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 8255168603) (lf 3473693)) (node (lf 33537319477269) (lf 104466222637210) (lf 1062977070777794724) (lf 3473751)) (node (lf 11476983971) (lf 104466222612640) (lf 16980484269) (lf 13422878792))) (node (node (node (lf 7379454313395251101828) (lf 12080300084) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 1712335) (lf 17114710238)) (node (node (lf 810733705035423876) (lf 126459138850916) (lf 810733705035423876) (lf 810733705035423876)) (lf 11363716799950764785700) (lf 14832738461) (lf 3244331)) (node (lf 8117414155484147122316) (lf 12685107373) (lf 7047274597) (lf 3457383)) (node (lf 55528894341157) (lf 13490495621) (lf 17114718383) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 102264782405656) (lf 286725) (lf 286725)) (lf 95119098552483) (lf 1630279) (lf 16040960209)) (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 53331750395977) (lf 8523849825)) (node (node (lf 47830836387863) (lf 139654889193596) (lf 47830836387863) (lf 47830836387863)) (lf 103915996881045) (lf 53332690034775) (lf 3244337)) (node (lf 2080595991) (lf 139100906021045) (lf 57731273269289) (lf 3162479))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 119310502125705) (lf 1007667)) (node (node (lf 1187975) (lf 12482953274) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 1810581) (lf 3449251)) (node (lf 10330573011789929414664) (lf 105015642742935) (lf 123710025113761) (lf 3440955)) (node (lf 1318945) (lf 34638576148511) (lf 1925227) (lf 3506553))) (node (node (node (lf 1237127) (lf 11274936360) (lf 1237127) (lf 1237127)) (lf 100616656707747) (lf 1695949) (lf 7986798647)) (node (node (lf 9731940489) (lf 13422477384) (lf 9731940489) (lf 9731940489)) (lf 3288719399) (lf 6510288969) (lf 3211543)) (node (lf 50031738724379) (lf 833265998702641304) (lf 107598382910851810972958756) (lf 3162443)) (node (lf 10805780625) (lf 140200551866543) (lf 13429788191944845590604) (lf 11274616839))) (node (node (node (lf 84122371432581) (lf 123156845821996) (lf 84122371432581) (lf 84122371432581)) (lf 10920940888539839889416) (lf 15906480325) (lf 16980476124)) (node (node (lf 29138736029701) (lf 17046683727) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 53332555702301) (lf 3277089)) (node (lf 85837127663780156267462668) (lf 33539064504365) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 55528088969251) (lf 581699) (lf 139104127393965) (lf 1106006)))) (node (node (node (node (lf 1335429) (lf 13892780056) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 98531217821735768159698950) (lf 15973843176)) (node (node (lf 112710479093893) (lf 12214460470) (lf 112710479093893) (lf 112710479093893)) (lf 96218878664867) (lf 123709085556937) (lf 3162371)) (node (lf 84022336846697872777953286) (lf 101167217803412) (lf 69825364451415) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 12685058221) (lf 7047028777) (lf 3309935))) (node (node (node (lf 10000375941) (lf 10469687324) (lf 10000375941) (lf 10000375941)) (lf 8412526040113757855876) (lf 8560226109437932765320) (lf 958565)) (node (node (lf 1302663) (lf 138550948364346) (lf 1302663) (lf 1302663)) (lf 59926403964965) (lf 48934106488855) (lf 3547567)) (node (lf 88520954929289) (lf 101167352037526) (lf 1013431976714764448) (lf 3547567)) (node (lf 53328528777241) (lf 11732696719070832476190) (lf 7449960491) (lf 3375485))) (node (node (node (lf 13745036271621) (lf 125355600674856) (lf 13745036271621) (lf 13745036271621)) (lf 127005875314855) (lf 1679437) (lf 8523849851)) (node (node (lf 14026940553) (lf 138551887888456) (lf 14026940553) (lf 14026940553)) (lf 7449468967) (lf 15101272265) (lf 3473689)) (node (lf 102815008792731) (lf 94902964506261946789871642) (lf 130307766132933) (lf 3293515)) (node (lf 8264866511433774596240) (lf 9371806279240076607646) (lf 139104127639781) (lf 12080021511))) (node (node (node (lf 110512261111941) (lf 139649520484396) (lf 110512261111941) (lf 110512261111941)) (lf 128104447402149) (lf 15906480269) (lf 139104060407996)) (node (node (lf 10537345173) (lf 15435874390) (lf 10537345173) (lf 10537345173)) (lf 3959873587) (lf 15101305037) (lf 3227943)) (node (lf 88521223348365) (lf 68723570860077) (lf 130857454854342) (lf 3375461)) (node (lf 29140078370853) (lf 55530236715013) (lf 69826438291503) (lf 15301927012)))) (node (node (node (node (lf 872488965) (lf 126454038577176) (lf 872488965) (lf 872488965)) (lf 125905692598437) (lf 1646665) (lf 974965)) (node (node (lf 918828892453732493) (lf 125356540198966) (lf 918828892453732493) (lf 918828892453732493)) (lf 129204227498147) (lf 15101206729) (lf 3227907)) (node (lf 100066162565254) (lf 30239992635415) (lf 123160269275294) (lf 3359031)) (node (lf 14966595743) (lf 16980091053) (lf 15638257865) (lf 3506547))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 647245) (lf 7852564533)) (node (node (lf 1695919) (lf 704579) (lf 1695919) (lf 1695919)) (lf 130303739125925) (lf 103367511432038939215052822) (lf 3227913)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 6913040483) (lf 3342661)) (node (lf 10805829789) (lf 17114325179) (lf 130857723322538) (lf 3473789))) (node (node (node (lf 40133852209157) (lf 98967589650476) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 6241755205) (lf 8523833403)) (node (node (lf 1812111379) (lf 15033172047) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 123159866572952) (lf 3244315)) (node (lf 18143888236565) (lf 94905178115550791936065562) (lf 129757943210148) (lf 3178833)) (node (lf 87650737709102135901454371) (lf 12685090977) (lf 15906676941) (lf 12482723847))) (node (node (node (lf 110512261243017) (lf 109963242962996) (lf 110512261243017) (lf 110512261243017)) (lf 828755251310133384) (lf 647239) (lf 8523735103)) (node (node (lf 10537312389) (lf 126458870415456) (lf 10537312389) (lf 10537312389)) (lf 33538661834773) (lf 123709890863261) (lf 3457321)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 1071984270166769830) (lf 3539301)) (node (lf 55528894308389) (lf 13758963909) (lf 16040943791) (lf 16912539772)))) (node (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 99135754527527676485877828) (lf 1007735)) (node (node (lf 647185) (lf 12482797626) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 8265082710607389065360) (lf 3318163)) (node (lf 48929945346069) (lf 11437512784544503578662) (lf 123710025212121) (lf 3506487)) (node (lf 12819095703) (lf 139100905906333) (lf 15638241449) (lf 3408249))) (node (node (node (lf 188423) (lf 100066832859176) (lf 188423) (lf 188423)) (lf 56628540203047) (lf 876623) (lf 974903)) (node (node (lf 3288473609) (lf 16912449603) (lf 3288473609) (lf 3288473609)) (lf 1062952877763674276) (lf 53332287348761) (lf 3260687)) (node (lf 7969822190145161560200) (lf 12416622761) (lf 6913024035) (lf 3375433)) (node (lf 10805813401) (lf 17114325167) (lf 68726792478765) (lf 10200743943))) (node (node (node (lf 40134926016521) (lf 109962706092076) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 14027432133) (lf 8389615725)) (node (node (lf 29138736029715) (lf 15435874383) (lf 29138736029715) (lf 29138736029715)) (lf 1071961176664260774) (lf 6376087579) (lf 3490077)) (node (lf 51129505521685) (lf 855787295844155546) (lf 1892455) (lf 3490135)) (node (lf 93469629776035) (lf 12752224416) (lf 15906480301) (lf 1695751))) (node (node (node (lf 7379454317793297612932) (lf 123157382692916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1044936279962468488) (lf 1695943) (lf 17114710206)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 11363716799950764785684) (lf 16980353181) (lf 3260715)) (node (lf 8117414157133615890572) (lf 12685107357) (lf 57731273498697) (lf 3506535)) (node (lf 55528357404677) (lf 15369609413) (lf 140203773485287) (lf 92369177608216))))) (node (node (node (node (node (lf 548869) (lf 10201096216) (lf 548869) (lf 548869)) (lf 99517145063587) (lf 56630687899719) (lf 16040927441)) (node (node (lf 112710479126669) (lf 102266795671606) (lf 112710479126669) (lf 112710479126669)) (lf 58827831877675) (lf 53331750363153) (lf 1040481)) (node (lf 47832447000599) (lf 846777897163456660) (lf 69825498701915) (lf 3309873)) (node (lf 4228112411) (lf 103916399599773) (lf 7047258185) (lf 3211631))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (lf 8412526040113757855906) (lf 114912455598217) (lf 811059)) (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (lf 26941055131685) (lf 14832836757) (lf 3482023)) (node (lf 10330573015638421454856) (lf 855785096552431766) (lf 123709890961617) (lf 3473723)) (node (lf 18144022470681) (lf 69823216705591) (lf 7315742763) (lf 3539321))) (node (node (node (lf 1368199) (lf 13892911144) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 1925325) (lf 7986667575)) (node (node (lf 10805715085) (lf 123158724870216) (lf 10805715085) (lf 10805715085)) (lf 4228259887) (lf 53332287234073) (lf 3277079)) (node (lf 32437673615379) (lf 1531963) (lf 107598678058756990325784612) (lf 3195211)) (node (lf 123705863905425) (lf 140200551866527) (lf 15906726117) (lf 11275395112))) (node (node (node (lf 92918464454789) (lf 125355869110316) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929608) (lf 13758931085) (lf 16980476092)) (node (node (lf 29139004465157) (lf 17047347326) (lf 29139004465157) (lf 29139004465157)) (lf 3959857203) (lf 68725987057693) (lf 3359011)) (node (lf 85837127663781805736230924) (lf 33539064504349) (lf 108203214782563847118569510) (lf 3342687)) (node (lf 29140078338083) (lf 811075) (lf 9298226494919463764140) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 10201251864) (lf 1335431) (lf 1335431)) (lf 125906229436579) (lf 113263121064070) (lf 15973843152)) (node (node (lf 112711552966797) (lf 13893025846) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 14027432137) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 103366241058964) (lf 69825364418591) (lf 3473717)) (node (lf 10805829787) (lf 12685058205) (lf 15638257893) (lf 3482023))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 8560262138234951729288) (lf 958517)) (node (node (lf 1433735) (lf 139650460008506) (lf 1433735) (lf 1433735)) (lf 59927477755949) (lf 12618104422856315822150) (lf 3383707)) (node (lf 88520954912905) (lf 104465886920854) (lf 1013431976714698912) (lf 3178821)) (node (lf 53328528744465) (lf 12819325111) (lf 109412288176133265261609002) (lf 3391869))) (node (node (node (lf 22541129293829) (lf 126455112319016) (lf 22541129293829) (lf 22541129293829)) (lf 100617059360931) (lf 5436448837) (lf 8389615723)) (node (node (lf 14027071633) (lf 139651399532616) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 15101272217) (lf 3490073)) (node (lf 10604478619) (lf 94905178124558541550665770) (lf 130307766132901) (lf 3342667)) (node (lf 1335331) (lf 12819341497) (lf 130307900350637) (lf 12080701492))) (node (node (node (lf 92919001391241) (lf 100067638165556) (lf 92919001391241) (lf 92919001391241)) (lf 128105521160359) (lf 8707854109071898083468) (lf 139104060407996)) (node (node (lf 99516071190661) (lf 16912449622) (lf 99516071190661) (lf 99516071190661)) (lf 3691405331) (lf 16980386013) (lf 3260711)) (node (lf 121506572181645) (lf 68723570860061) (lf 130857454854310) (lf 3391845)) (node (lf 24741763391493) (lf 55530505150469) (lf 13503584176538449985582) (lf 15435874311)))) (node (node (node (node (lf 1409359877) (lf 138548666662936) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 48933166964805) (lf 1007733)) (node (node (lf 918828892453707908) (lf 126456051843126) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167038635) (lf 123709085524113) (lf 3252619)) (node (lf 1253401) (lf 34638307581975) (lf 139652943691934) (lf 3408183)) (node (lf 10671579287) (lf 16980091037) (lf 15638257833) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 139648446742556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 745549) (lf 1040503)) (node (node (lf 927837191354318982) (lf 15033172035) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304812884139) (lf 1777753) (lf 3162383)) (node (lf 7969822190145161576596) (lf 12416639145) (lf 7181475939) (lf 3211591)) (node (lf 10805829785) (lf 12819292335) (lf 1941613) (lf 3539325))) (node (node (node (lf 40134925950981) (lf 100067101294636) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 7315497029) (lf 8255266875)) (node (node (lf 1812127763) (lf 15034081376) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 6376104027) (lf 3277083)) (node (lf 51129237069845) (lf 105015911211163) (lf 127558718357668) (lf 3211601)) (node (lf 11208532131) (lf 104466222612640) (lf 15906676909) (lf 12483354682))) (node (node (node (lf 6198790635083801870468) (lf 12080242740) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044936279962468516) (lf 778319) (lf 69826438225983)) (node (node (lf 12147990677) (lf 138553498501216) (lf 12147990677) (lf 12147990677)) (lf 33538661720085) (lf 139103322218653) (lf 3522857)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 130857387475110) (lf 3359079)) (node (lf 55528088969221) (lf 125907840344261) (lf 17114718439) (lf 17046683655)))) (node (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 99135754527523827993837576) (lf 974947)) (node (node (lf 647199) (lf 109963645616186) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 1810649) (lf 3326211)) (node (lf 48929945346057) (lf 11437512784544503578646) (lf 123710025212113) (lf 3522871)) (node (lf 14966579351) (lf 9298010295745849426076) (lf 128108474212521) (lf 3424633))) (node (node (node (lf 319495) (lf 102265856147496) (lf 319495) (lf 319495)) (lf 88858040197222780681601030) (lf 876611) (lf 8523800679)) (node (node (lf 5435957257) (lf 17046683715) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 5973401673) (lf 3293455)) (node (lf 1269787) (lf 12416622745) (lf 1876069) (lf 3408201)) (node (lf 123705863938201) (lf 17114325151) (lf 68726792429613) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 11543371820) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 14832771277) (lf 8389501021)) (node (node (lf 29139004465171) (lf 15436734566) (lf 29139004465171) (lf 29139004465171)) (lf 26941189365801) (lf 1810525) (lf 3522845)) (node (lf 85835946946058649289785356) (lf 103366643761306) (lf 57731273252903) (lf 3539287)) (node (lf 1351717) (lf 12752191648) (lf 139104127590605) (lf 1105999))) (node (node (node (lf 24740957921293) (lf 125356405981236) (lf 24740957921293) (lf 24740957921293)) (lf 1044936279962452104) (lf 1827023) (lf 17114579134)) (node (node (lf 30238247673875) (lf 139653278580836) (lf 30238247673875) (lf 30238247673875)) (lf 11363716796102272647188) (lf 139103053652125) (lf 3309867)) (node (lf 2214846487) (lf 16980091067) (lf 57731273498665) (lf 3539303)) (node (lf 55528894275589) (lf 13758931077) (lf 140203773452463) (lf 94568200896536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e25d84c9101d 0x242647484bf118d 0x242425d84c51189 0x242e10b80109213) (w 0x9f2486c3410612 0x242a487c597049a 0x70c1ee490b840e 0xb02489c3931223)) (q (w 0x1c2a1abc38706ae 0x245e3ce89158f62 0x1ebc48cc7b10f39 0x24350869e9237) (w 0x2476352870c8d3f 0x9f413f81d704b5 0x24861c88666923f 0x1d22491c4ef0cc9))) (q (q (w 0x2422186950f32 0x249e279844a924b 0x112a494c5f30895 0xb9417e492b89f2) (w 0x24be4958664925b 0x1dca498c5d90895 0x24d638789338f1e 0x2434ac6970d29)) (q (w 0x1a443d586b88d2f 0x50449bc0090146 0x59c0b080810286 0x9fc06686129273) (w 0x1ee438a493b8b3a 0x24fe3dc8776927b 0x150c2b189418eda 0x191429a81f10472)))) (q (q (q (w 0x251619e83d89287 0x9d24a3c93d0f35 0x82c00849499216 0x253624d852e9297) (w 0x112a3d7c7b10f5d 0x764151494f89da 0xbf20ecc2c30582 0x24743d9495185ce)) (q (w 0x25560fa82fa92a7 0x18a24abc06f04f9 0x247a3c9c6a30f26 0xd0c1df80b700de) (w 0x192c35687a6923f 0x72c05b49598e26 0x2da4aec1bb12b7 0x76c12d495f831e))) (q (q (w 0x258e0fd82fa92c3 0x1b024b2c1ed05f5 0x1cec350c0a30d42 0x259e14980108d83) (w 0x19142b186270641 0xe0e1c1830e92d3 0xf7a4b5c0f7061d 0x1e44314496d836e)) (q (w 0xeec48f496f8d5e 0x25c6079830c923f 0x424b9c4650895 0x1ec436549758412) (w 0x130c46246cb8e16 0x1c4e356871292ef 0x25e610782230021 0x199a4bdc2390ac5))))) (q (q (q (q (w 0x18544bd497d8b6e 0x177c225497f8c32 0x1c663d087189303 0x1e6a4c0c5cd1301) (w 0x17342254983927e 0x1e7e3d0879e930b 0x1c7a4c3c90b0611 0xe44185471f8d5a)) (q (w 0x1dac3b4498981e6 0x262e27e86688ed3 0xca4196819d0225 0x1ae43d58746931b) (w 0x53a4c7c0a30886 0x1e2c37749918336 0x4086823f0d8e 0x110a377c0050006))) (q (q (w 0xacc22c84d90b4e 0x1a9436c870102ce 0x264e1b882f90e1a 0xc0a582870885) (w 0x1b4c04e8099000e 0x51414546d38e8e 0x86413d49958882 0x1ff4400833d132f)) (q (w 0x134409c49999026 0x265c464499b81e6 0x265e19f899b1086 0x20ec4cec34304f9) (w 0x26860e4884a933f 0x265e4cc8997133d 0x23224ccc33f1335 0x21fa4d1c8430b3a)))) (q (q (q (w 0x166c40949a58b36 0x265c4d189a51332 0x4ea4d2c5c1132f 0x3cc25549a78392) (w 0x231c20184cf1353 0x267a4d5c33f1336 0x267e43a883b0b42 0x168413e49ab9356)) (q (w 0x26be400833d135b 0x26ac4d8c8090ffa 0x26ce1c886689357 0x13944cb853f1355) (w 0x1a9c36d816709be 0x11344d282b30e06 0x59c22c82b2932f 0x1c3435286d90e02))) (q (q (w 0x1bf24cbc99705f2 0x52c14586d70f16 0x10dc21c899706d6 0x12c00980050006) (w 0x26400c8017002a 0x13c028804d0136 0x23ca21cc0bd0176 0x167c2a946fd8392)) (q (w 0xe444c3499787f2 0x2684269813a934b 0x1f5c00849ab9096 0x1dc63d08770936b) (w 0xacc2a489b78e02 0x1f6c4a488429373 0x25264cf833f1332 0x13c028804b1362)))))) (q (q (q (q (q (w 0x267e07e822f009a 0x13444d8c4950a65 0x26f632f85c49377 0x18a24dfc3f90aa5) (w 0xd2c4de86350a6a 0x9044ca85a70296 0x1b5c37f81670566 0x1b6438087830dd6)) (q (w 0x1a4c34d869d0f22 0x1d3435786a50d1e 0x1c343a287470e96 0x267c17c89930e12) (w 0x5c00a8007000a 0x2f405d809d0032 0x400184390632 0x13402786ef062a))) (q (q (w 0x3f411780990136 0x21d410c88c88633 0x10e624a84308697 0x1b4a3c8c35f107d) (w 0x26c00286f9132a 0x14402589488da7 0x261a4cfc22f009e 0x1efc4008987867a)) (q (w 0xdac3c8899f137b 0x3f418c836306e2 0xa04026804f027e 0x1e461c683088633) (w 0xd044cd499f867e 0x270e1fc85569383 0x8542ab49c58b3e 0x27261a18274938f)))) (q (q (q (w 0x1b144e5c7ab0df1 0x273e1028010939b 0x424e8c8670fda 0x85410489d38f96) (w 0x27564e489d193a2 0xc64117804b0026 0x8542cf827893af 0x20243ff881313b3)) (q (w 0x8bc028804b13ae 0x7724ebc04d0632 0x21343e38011041a 0x8bc00989d71072) (w 0x77618c8281009e 0x90414489cb0dd5 0x1400085350a6e 0x217410882749397))) (q (q (w 0x266c42a49d790ea 0x27763e7801093b7 0x276c13a8211040a 0x275e1a189d70686) (w 0x1dcc2a385791339 0x18d417f870f0d4e 0x6c025801313ae 0x8bc0288019002e)) (q (w 0x267604d804f1396 0x26724edc9db10b9 0x134377831501fa 0x13c18c81dd0132) (w 0xcf413a499d8136 0x9024f0c21113bf 0x1be4349857b0dd6 0x151c2a485a70512))))) (q (q (q (q (w 0xbfc38786a70ee6 0x278440085498c6a 0x6c02580050002 0x272c1178019002e) (w 0x1343ff809b009e 0x1343778315133a 0x13c18c81dd0132 0x252c4cf499d8136)) (q (w 0x152441d494b8f8e 0x4c00280011296 0xc5400c80170036 0x26c4e580990dde) (w 0x13c02687fd1072 0x77618c81dd133a 0x4ea13dc90b04f5 0x2dc0db831989a2))) (q (q (w 0x1e863d087008a93 0x25264a489af1011 0xbe415887a10e19 0x25264a487a186e2) (w 0x275c3ff89e11001 0x7744a489d49297 0x1bbc00980bd062a 0x3f411780990136)) (q (w 0x640268051009e 0x26760258015002e 0x232a4cfc3431359 0x15e42a385350b2e) (w 0x1dcc4cf834304fa 0x18d417f870f0d4e 0x7744a4894b133a 0x1bbc00980bd062a)))) (q (q (q (w 0x3f411780990136 0x640268051009e 0x12c00a801b002e 0x151c29a8814933b) (w 0x20624cfc5790b32 0x20544d7c60d0bee 0x151c2db85350d0e 0x176c4d749cb8a96)) (q (w 0x205434488170d0e 0x6400d89cb0af6 0x16c422549af809a 0x10cc30983f51397) (w 0x204426684950c22 0x144404804b135e 0x199a4d7c04d101a 0x267c4d749d5872a))) (q (q (w 0xbfc38786a70ee6 0x1ffc4ec88130c6a 0x25244a5899d1012 0x26c377831503ba) (w 0x2f407e822f0132 0x640268051009e 0x12c00a801b002e 0x125430949498026)) (q (w 0x1e844cc883a9297 0x267e2eb894a933b 0x424d7c1c90269 0x4c1fc8557041a) (w 0x13c02888430f8e 0x27662f089d493af 0x144421859b13ad 0x139c0b349d7809e))))))) (q (q (q (q (q (q (w 0x176c33349e386ea 0x21444f3c39513cb 0x12a429949e993c6 0x27ae09a84950866) (w 0x27a442589a109a6 0x165442749e99076 0x27a42bc85470a6a 0x1a9435386d90ee6)) (q (w 0x18d417f870d0e1e 0x266441d89d7109a 0x54025899d1072 0x2ec00c80170036) (w 0x1bbc18a80fd017a 0x14442180990136 0x1bbe027804d0ffa 0x112a4cec59b1385))) (q (q (w 0x252437749d78b96 0xe4418441dd83ba 0xbb41a4831c8ddf 0xacc4db854a9293) (w 0xdac45649b78b7e 0xd6a4f6c37713d3 0x81c18449ef876a 0x24361a0890d13e3)) (q (w 0x9fc13e81d70455 0xc741a4814a93e7 0x1b5c37f810d132a 0x1a6c34e87150d8a) (w 0x1d2c3a686af0d26 0xbe44c987090e8e 0x430a861b0f42 0x5400380050006)))) (q (q (q (w 0x26c04c8019002e 0x2f405d804d013a 0x25221a4c37103ba 0x434087814b0c8e) (w 0x1a4c34d86c50dae 0x169c22186d30e96 0xacc15884d908b2 0x1c5436c870102ce)) (q (w 0x1c2438686af0d4a 0x41b883490606 0x5c00a80070006 0x13404e80990032) (w 0x1e0ee80bd0176 0x167c3e7897504fd 0x59e3d8876e8297 0xd0c0a585a113e5))) (q (q (w 0x12c00989c1000e 0xbcc4ed414b81fa 0xd0c4f943498686 0x14fc4e889c28c2b) (w 0x24643b746158c2a 0xd242d086148d3b 0x14402580130296 0xe44486414b81fa)) (q (w 0x6dc12580b68693 0x3cc29a81331196 0x1f6c46185bf1372 0x25c230ac3770686) (w 0x9ec31586150696 0x21d41a488cd0686 0x26dc4d1427b8fb6 0xddc13d85790c56))))) (q (q (q (q (w 0x1c43a8349119a 0x12c0a587db10ba 0x2e400c801b002a 0x3f405e804f00a2) (w 0x9ee3c787028297 0x10c21a4c6ad0dbd 0x1c3a1a5c47b08fa 0x92413e46158d4e)) (q (w 0x1b7e1db83268da7 0x1d360088245064d 0x4236fc2490dbd 0x9fc13e8205008e) (w 0xecc05b490d8686 0xaf423680909233 0xeec33e49498576 0x4c2d0890c92e3))) (q (q (w 0x42486c14b0096 0x8441c6894903b6 0x273c13f497593c2 0x14d42bd85469327) (w 0x26de17282fe932b 0x264e3ed83431325 0xe5446389e31199 0x12dc09d83d90392)) (q (w 0x1b6418e864b0742 0x1a8c35287150f3a 0x1c24385870d0d5e 0x18bc31e82e505fe) (w 0x81412282748e17 0x15e4385888b0022 0x1f6c4ba88751326 0x12c0098343121a)))) (q (q (q (w 0x2e400c8017002a 0x54c07e80bb00a2 0x9d20a5c14b03ba 0x18bc4db470b8486) (w 0x8141218278921b 0x264e108827e92eb 0x9fa3dac78f0f69 0x168419e87bf1216)) (q (w 0x1ffa4dcc8091002 0x1440a589b9000e 0x424e0c04b009a 0x1efc13e827f03ae) (w 0x52c009804b139f 0x270c40449d1809a 0x276e026814b00a2 0x20444f189e5102d))) (q (q (w 0x20624f2c3dd0376 0x278c1d388110a26 0xf5440b88050346 0x27941d0839506f6) (w 0x205412581a3816e 0x9e44ed8813132a 0x18bc4e0880d0f7e 0x1dcc38686a50db2)) (q (w 0xc741d0870f0d4e 0x243438486af0e2a 0x3f409f89b905ca 0x6405c80510176) (w 0x12c00a801b002e 0xcdc401863d03ba 0x276e026814b13a2 0x17e430682b505b9)))))) (q (q (q (q (q (w 0x204c4ca88150346 0xe844ed821504d6 0x1c5436c8773063a 0x1c3c35786a50d4e) (w 0xb9448687090e1a 0xcdc401862f0c7a 0x26e440687bf13a2 0x2ec07e813f03ba)) (q (w 0x5c00c80b900a2 0x270402580150036 0xcaa0d1c04d0296 0x16840d1426b8776) (w 0x144026814b1012 0x68e485830c8297 0x1e8a38ac34101e6 0x12c4cd49b98d4e))) (q (q (w 0x19f24cdc34101fa 0x17ec05b49c18bee 0x276e2ed861293a3 0x19ba4f2c4df0cc9) (w 0x27d61cd866f8bb6 0x112a4fbc20b061d 0xe5433449f98b92 0x27aa4fec4ef13f7)) (q (w 0x1b644f1884b1342 0xdd4181870d0d4a 0x1c41c89e710a2 0x1ff441d862f09a2) (w 0x52c0288843009a 0x6402780bb01fa 0x26640258015002e 0x14442180fd0096)))) (q (q (q (w 0x13c026814b0ffa 0x192c2568848800f 0x1a8c3bb879d0aca 0x26543b6876f0d5e) (w 0x213c31686390a6a 0x6c2cd8595109a 0x14442181dd0032 0x1c2bc804f0296)) (q (w 0x52e16980b6800f 0xaf20eec21504fd 0x3b409c46a38526 0x92405b476f89a2) (w 0x278e1d7832a8eef 0x27ae13e81d704fd 0x27fe1de83bf016d 0x27e2500c5a113d5))) (q (q (w 0x12ec43d4a038bb2 0x6f40768132940b 0x42503c8270686 0x1dbc3e18a019402) (w 0x4c503876f8686 0x1c07e80510096 0x13f41cb86689413 0x204434488171417)) (q (w 0x133427889b0941b 0x1444048a0d0386 0x282402680070ff6 0x1c563ed87149413) (w 0xac415985a70515 0x134407681348517 0x3f402585a7837a 0x1c40d80511086))))) (q (q (q (q (w 0x13c0268a090ffa 0x282648e86d8800f 0xc9a506c15f05f2 0x2dc507c2490782) (w 0x13f41c586689423 0xd7c0c9814a9427 0x814385414b86b6 0x52c0c780b70022)) (q (w 0x63c0a541938276 0x28564b383588e17 0x228c44386df0a91 0x64e1bd8192942f) (w 0xf44158828106c1 0x6dc05b42b190ae 0x52e0a582b1141e 0x52c42b818f1421))) (q (q (w 0x52c26881928297 0x63e2d0834a8297 0xa2c268813b0296 0x1b1434986f9142e) (w 0x2434180810d05ce 0x1a94353870d0e06 0x40af86d90db6 0x26c04c80050006)) (q (w 0x2f407e8007009a 0x5c00c80b90176 0x18bc009804b002a 0x64e4ba80108297) (w 0x228c42c85490b42 0xd6414c80108563 0xd2e0db80b70762 0xc622a4c3b11231)))) (q (q (q (w 0x13440c743198696 0xd9c1b882b10632 0x2e407e814b06c6 0x57a0a5c0130096) (w 0xb9c1b383011412 0x52c02389ac831f 0x1f3c500414b8096 0xd62158c0130096)) (q (w 0x52c158434b8532 0x4c3b7414b8686 0x52e0a580fd0096 0x222a158c4bb1149) (w 0x1a94386890d0e9a 0x15241a1815f0db2 0x230c317818f113e 0xa3c4af46938fb6))) (q (q (w 0x21741ac835b07ae 0x1524349836306e2 0x1f6c461818f113e 0x21d450383430c5e) (w 0x5402580130296 0x14405c8019002e 0x52e00380fd0176 0x52c02887151336)) (q (w 0x1a4e35486dc8297 0x2da354c5b70cc9 0xd620c9c14d0326 0x1d1c22146dd8782) (w 0x1a9438683028df3 0x18bc38ac15f0db2 0x4414c80b68e8f 0x15241ac835b029a)))))))) (q (q (q (q (q (q (q (w 0xacc2db866c8533 0x1c0427e89e70ffe 0xb9c180870d0d4a 0x20343df8299100a) (w 0x20043a387fb0c5e 0x2e405d8007017a 0x4c00a80170032 0x28523a3c14b009a)) (q (w 0xdc440287ff0a92 0x1d3640687bf06ce 0x20141b289e70ffd 0x20343a687fb0532) (w 0x2e440087470f7e 0xa66026814b0026 0xe5c402818f0ff5 0x2004317829906fe))) (q (q (w 0x5c00c80bb000e 0xa66026814b002a 0x1efc14c833d1349 0x1c5214cc04d0296) (w 0x1c564de862b06ea 0x1d1e4ca89c11029 0x271a3a6c5d70ab5 0x20643a3881307f2)) (q (w 0x194c1a883a1074e 0x64c1ad47478c56 0x1d1c0c9c8050a92 0x204a3a3c80d0f7e) (w 0xacc2db85bf137e 0x1c543fd87470ffe 0x1c4048299102e 0x2e402880bb017a)))) (q (q (q (w 0x5400d80170032 0x1340a580130096 0xda40c987fe8e8f 0x1c043b9874706e6) (w 0x1abc35286a70e42 0x2434384870d0e1e 0x273c19b880305ca 0x1c543fd880d0f7e)) (q (w 0x2ec0038299102e 0x5400b80190172 0x52c40080130096 0x14440485a1009a) (w 0x264a0c9c04d0296 0xb5c13e4715867a 0x1efc4c381928e8f 0x4320c9c04d0296))) (q (q (w 0x1ffc486828b139a 0x1a9c1bd870d0e06 0x1b6436d88050d4a 0xc000815f031e) (w 0x1c04d8099000a 0x2f414c88170c56 0x5400b80190176 0x64c1b1804d0296)) (q (w 0xe2d089ce8003 0xe9c24789291031 0xcdc40186130c1a 0xd4415985b70006) (w 0x1abc35287210e02 0x194c18087090e1a 0xdf43ff880505ce 0x200400087fb0726))))) (q (q (q (q (w 0x1684315880d000e 0x5400b8299102e 0x14440480130096 0x6402680bd0296) (w 0x9fa000c19306c6 0xacc2df88130432 0x57c36d86a70e06 0x1c541c787ff0ff6)) (q (w 0x64c1b18001067a 0x202414c88170b42 0x5c00a804b0296 0x2ec028804d0032) (w 0xc62000c007017a 0x211c0c7883f06fe 0x1b72001c62f0f8e 0x169c40d4005851e))) (q (q (w 0x20e2001c0030133 0xb9414087a112ce 0x15241bf883d06b2 0x211c0c7883f0672) (w 0xc04c862f0f8e 0x5c00a804b0026 0x2f405d80b90032 0x144421800701fa)) (q (w 0x13c41d804d0ffa 0x1a244d540038002 0xce4172883c8137 0x26c04c8375141a) (w 0x12c41d800310a2 0x2ec00c8017002a 0x144421800701fa 0x13c02680010ffa)))) (q (q (q (w 0x3f402589988007 0x43fe80511086 0x6001804f009a 0xf82001c4bb1091) (w 0xe9c18f40078392 0x17ec30840158c82 0x13e49a82fa809b 0x1072028c655069d)) (q (w 0x150a04cc41f017e 0x2fe316809b8a6a 0x110a086c63b1059 0x2da0a5c68f0e8a) (w 0xc4215415f8932 0x3442ca80970826 0x20ac3e180710c22 0x64e1de867c831f))) (q (q (w 0x1f0c2e5818f016e 0x253c2f9860f1056 0x12540e4853309da 0x1fec25b85131056) (w 0x20bc25f88270986 0x63e325882d0976 0x63c24a81c90a61 0x12fc41787fb104e)) (q (w 0x12dc41684bb0986 0x12fc416418f8c96 0x72427785328517 0xa2c4138495096e) (w 0x1fec261882c8517 0x1a0c41788350516 0x192c0c788370d0e 0xeec4e0410d821a)))))) (q (q (q (q (q (w 0x20c42c38826831f 0x183430885d30932 0x1f0c1de83bf016e 0xa2e33e85791056) (w 0x15ec41885d3125d 0xa2c2fb85f31066 0x1a1c41b428b9056 0x20d2145c10d0516)) (q (w 0x10ba145c28b0d12 0x154a035c06b07f6 0x171c22542998b8e 0x44405b43198baa) (w 0x1a3e2f8856c8b4f 0x184a357c10d0af2 0x20cc2bd88310b8e 0x125408685790d5e))) (q (q (w 0x256a357c28b105e 0x249c2958533032a 0x17dc41b8683106a 0x1b6641587c30bf2) (w 0x10a436c89730c15 0x20bc2bc882b092a 0x1b6e357810d0516 0x125421483f70895)) (q (w 0x1b6c419857b1062 0x20bc2bc882b0d5e 0x2742357c10d0516 0x104a36dc1bb0396) (w 0x184430985b10db2 0x12542bc882b0f86 0x1abc086828b105e 0xed410a829c8d5f)))) (q (q (q (w 0x16d42aa82470496 0x17f42e6856f0cfa 0x20bc26686ae8db3 0x174c33246af8516) (w 0x1c0e2fb86108dbb 0x174c38ac6831069 0x15e43818613106e 0x160441985871062)) (q (w 0x1d1608686af104e 0x1dbe2fb840f0ad9 0x174c30685f10895 0x1dbc41b8683106a) (w 0x161c41887450922 0x1abc41385811066 0x4342bc828b105e 0x155a086c7c31056))) (q (q (w 0x270a145c21b0802 0x20ac4c046af8b22 0x18b4418862b106a 0x18b44188559021a) (w 0x199441a4745821a 0xc3a3b7c10d0c56 0x18ac41a84a90722 0x4343a2862f103e)) (q (w 0x1e844c2876e8f43 0x20d4415874507fa 0x43431688310c56 0x18b440f883112f2) (w 0x4363e1810d0c5e 0x3a434687a90d85 0x1e2c39540e98012 0xde418446c38d7a))))) (q (q (q (q (w 0x7141a183de8e57 0x18cc1b982fa8e8b 0x89c006822c8edf 0x8b61d7835a844f) (w 0xbea3acc7b90eb1 0x161413247a1922e 0x8e4131490d8472 0xfc19049198afe)) (q (w 0x13143254927807a 0x41c47849298c7a 0x191411c831c925f 0xd94173896492b7) (w 0x198c311854292bf 0x1a9c3d9877312cf 0x1a96386870f0d4a 0xa8a367c76b0d9d))) (q (q (w 0xc72151c2d103b6 0xb0a386c2350746 0x1a6c3a54973811e 0x9a234dc7610886) (w 0x914194474b83de 0x26062d086128ec3 0x192a096c12d04e9 0x5440bb49858b02)) (q (w 0x264e31c8902930f 0x6b44ccc05f0251 0x2696281851a9337 0x226a3a4c7490885) (w 0x163c2aa49ab8c7a 0x26f62338558935b 0x192a4e6c24d0651 0x1a9c37a49cf928e)))) (q (q (q (w 0x26e64dc86f48d4f 0xc2a500c19b02a1 0x1e843254a0781ee 0xe841ef47a18c5e) (w 0x2836079830a9413 0x4a2507c5350ac1 0x1ae40514a118d96 0x1ab635686d08d73)) (q (w 0x1dca368c4c71335 0x101c2b247738f6a 0x41c323831e8f6b 0x2636122898c9337) (w 0x254230ac6150de9 0x7d44db46f586d2 0x40c07f893692a3 0x2856172876e936f))) (q (q (w 0x189c33187730a85 0xca250bc6310c4a 0x121c2104a198492 0x287631d88f09437) (w 0x26fa497c92f024d 0x12ec4784a1f8ba6 0x288e26188f09443 0xb941904a259032)) (q (w 0x4a436582fc944f 0x28ae2ee844a9453 0x110a516c381061d 0xcf418344438e9e) (w 0x28be26a84aa8e9f 0x32c013812f00f1 0x1b7e19b86de825f 0x15b2518c5d90cc9))))))) (q (q (q (q (q (q (w 0x1e6435a4a338bee 0x28d603a827c8d6b 0x1cca51bc3a10639 0x1a3400447338f32) (w 0x14142574a398f52 0xb9c1b483009477 0x28fe039827c947b 0x154a520c7d7016d)) (q (w 0x12c1324a438b36 0x291e1da83de948b 0x2926240847b0c21 0x1e6a525c06f01a1) (w 0xf2c05b4a4d8eb2 0x14841ef43c98792 0x210c2c188ca949f 0x16342c0884e94a3))) (q (q (w 0xb944b24a5194a2 0x295628f860e94a7 0x295e0fd81ed1099 0x296650b86a505f5) (w 0x237c34083a112b5 0x120423f888f108e 0x29761be882094b7 0x297e1dc83b7016d)) (q (w 0x272a4c9c6371325 0x272e308861308d2 0xcac19481110eed 0x120423e85748eef) (w 0x28de1178a368aeb 0xbfc30ac61504c5 0x298e07e832094c3 0x1e82532c9ff07b9)))) (q (q (q (w 0xb9431e858903ea 0x29a61a183e094cf 0x25744ff85fb0d01 0x183a535c5210396) (w 0xf72536c5f30b96 0x16543814a6f834a 0x29ce1da83dc94e3 0x17743074a7586f6)) (q (w 0x18ec31e889094ef 0x29ee172895a94f3 0x26aa53ec1f510cd 0x1e2c35e49ab8c6e) (w 0xeb436180a28d7b 0x29fe117831c8d87 0x2a0623f847b0a61 0xf32541c5fd0cf9))) (q (q (w 0x1b8a542c0a9014e 0x1b8e05186b70f52 0x9f2543c5f70c19 0x16dc3074a89845e) (w 0x143c286898e9517 0x2a361a283e08a1f 0x198a547c3b50d01 0x2a46325891b9236)) (q (w 0x2a4e1ba83691045 0x192a54ac37d14e5 0x126c3074a978b0e 0x2a6e2d8867c9533) (w 0x2a7622f84690c1d 0xd6254fc5f30cf9 0x1d409e4aa1852e 0x29064518a409547))))) (q (q (q (q (w 0x2a960228047064d 0xcba553c5fb0c1d 0xb02554c045008e 0x25a555c46908d6) (w 0x4f42358aad805a 0x1b52235c06f1496 0x1a560a480090d2a 0x192a36ac29306b1)) (q (w 0x1ea43744aaf8b1a 0x80600482010d1a 0x1c82346c6270a85 0x2ac638487218f72) (w 0x17a42b14ab386a2 0x2ade14a82bc956b 0x5da55cc23904c9 0x1a440044abb81b2))) (q (q (w 0x2af608383208d23 0x12c235ec6bd0145 0xeec1ef4abf820e 0x22ac2c0889e9583) (w 0x2b1629a85629587 0x4ba563c497016d 0x10c03e412f8086 0x966023825880fb)) (q (w 0x1452300c4810c01 0x11fc28b451588fe 0x96e023825a8a2f 0x95a12ac04704a9) (w 0xb444b04257808e 0x456022811492c3 0x1272089c0450225 0x10c03c449d88f6)))) (q (q (q (w 0x1de021807680f3 0x43a03dc04300f5 0x11cc245410f807a 0x102602084088917) (w 0x1032205c0410815 0xec030440d8082 0xee01d806280c3 0xfca031c3e307e1)) (q (w 0x11dc28843f187c6 0x1226239848887e7 0x902288c4790bdd 0xfc11f4241807e) (w 0x17be3168994847f 0x1b4a4cac59b133d 0x16740ee46d3866e 0x56176801483bb))) (q (q (w 0x1aa05fc57b017d 0x18cc37a406b89a2 0x267e0e489ba8deb 0x28f2564c5a1147d) (w 0xd0c4b64a3d8c66 0x24a6317892892db 0x1c2a4a1c57f1285 0x18c4352470b8166)) (q (w 0x26de01e89b68d4b 0x1dda4e5ca491395 0xdac49c47778676 0x2634c80089273) (w 0x28a011c6ab0045 0x1adc05146998d76 0x28e35f80a28d57 0x7520c6c6e10319)))))) (q (q (q (q (q (w 0x1d4422d41d58dce 0x116e3a9845a8d6f 0x18a22d7c7810b5d 0x1e5431446bb8f2e) (w 0x7563dc81d48c53 0x1d022d7c7b90b5d 0x1e3c3bd46bf8f1e 0x116e3c7845a8dc3)) (q (w 0x1d72373c76b0e85 0x1dac0c647418ed6 0x1c8e3d88722831b 0x1bda35bc7b10d6d) (w 0x1cb401146f78e5a 0x1cb63d487848047 0x1cc2355c7a90d55 0x1eac34847318f56))) (q (q (w 0x1be63d586f88d23 0x1bb239cc7990e71 0x1e2c00446ed8f32 0x28e3b280a28013) (w 0x102a204c3e50811 0xf94206440b87ca 0x102623a8408881b 0x1032205c4750815)) (q (w 0x1f84008440d88ea 0x104623e84108e87 0x104a207c47d081d 0x11c4b0441388fa) (w 0x1d4e02480108ea3 0x112a3aec7df0021 0x1f6c00847658fc2 0x1dee3e380108ed7)))) (q (q (q (w 0x423c0c7f90021 0x1f0c00847858fda 0x1e3e3f880108f17 0x423cac7e50021) (w 0x1efc00847978fa6 0x1ea63fa80108f33 0x1c2a3d5c7e90021 0x164c36c470b815a)) (q (w 0x1ec61de891e8db3 0x2423dcc9d70581 0xb9418e47c38062 0x247e172831e8fc3) (w 0x3424b0c1150265 0xbac34b49d780ce 0x13b42374acb85d2 0x342566c3f5091a))) (q (q (w 0xd82567c0710932 0x13144044ad18786 0x132c4634ad38992 0x203a56acad31022) (w 0x202256bc4bf0996 0x233a4bbcad712ee 0x200a56bc8190996 0x1c5a56cc88b0996)) (q (w 0x247c17e8adb922a 0x130c4084add85ca 0x1e6256fc90711d2 0x1e52570c7ab0992) (w 0x235a571c7990986 0xf5a572c8c3098a 0x2b9e1d7837b0672 0x14ca574c49b0c25))))) (q (q (q (q (w 0x65c08a4aeb8936 0x23cc2c4884a95db 0xc7430e834e95df 0x187617682350506) (w 0x9a2578c6410639 0x1b042064af383e2 0x784132440d88ea 0xb7c13346c18462)) (q (w 0x26da57ac9b7046a 0xa0c49b4af78462 0x18761d1861c95f3 0x5e257bc23515ed) (w 0x82c1844afb82a2 0x2aee09f8aba95fb 0xaca57fc8611261 0x992159c2e100fe))) (q (q (w 0x14f40ea4b0180a6 0x1644db4b03850a 0x4a2582c1290246 0x263a0d7c059035e) (w 0x1592283c5070a16 0x8e42bf850b8a6a 0x1ce42054b078c8a 0x7c44314b098d32)) (q (w 0x223c2254b0b91d6 0xcb40ce8112961b 0x3f40924b0f8652 0xcb4589c0d91623) (w 0x99c0ef822f061a 0x7c42a14b1584d2 0x2c6643c844a962f 0x2c5637b86ad1629)))) (q (q (q (w 0x1cfa58dc7750a8d 0x15fc2a1473f82ce 0x1b843874b1d8a6a 0x29f60f68a7c963f) (w 0xcba590c57711bd 0x154a591c22f01fa 0x290a2c8c3f70b22 0x82c3d443f787ee)) (q (w 0xf82592c86b043a 0x8741834b27872a 0x2cae2f0866c9653 0x25ba596c8470895) (w 0x1b8c0d84b2f87ce 0x1b8e198830a8363 0x2cc659782ed1111 0x99a599c05f04c9))) (q (q (w 0xc2200cc2630032 0x7942a14b358662 0x17942e88b18966f 0x174c41845e590aa) (w 0x2cee2e988669673 0x24c259ec5d310fd 0x6ac0944b3f91b6 0x12442974b4180b2)) (q (w 0x2d1617082689687 0x112a59fc5d3167d 0xcc41354b4791c6 0xcc41dd83289693) (w 0x2d361d2831e9697 0x9a25a7c2ed06a1 0xc7a5a8c05303ee 0x1d2a5a9c31d15ee))))))))) (q (q (q (q (q (q (q (q (w 0xcc41f0474b80a6 0x2d5e3ac84b296ab 0x1f4259bc539166d 0x1a6c2754b59924e) (w 0x1f9c45b898e89d7 0x2d6e06081288d37 0x1e42383c70705c5 0x9442b7421f843e)) (q (w 0xc5c13347918b2a 0x1d2429c869696bb 0x2d862f9867a96bf 0x2d3617681031699) (w 0x1502386c2ed0e19 0xb241314b638a6e 0x17d43074b65859a 0x2da629b8b1696cf))) (q (q (w 0x1a6234dc8d50d35 0x25ba5b5c3a50746 0xe341f04b6d8b52 0x2dc628184ae96df) (w 0x26da5b9c5bf162d 0xc8413381ef05c2 0x191411c890d0d82 0xf725bac05f0b0a)) (q (w 0xfa42a94b778726 0x2dee1c983e096f3 0x12c2249c49314ed 0x130c191871d0e82) (w 0x40449b471d820e 0x16ec5b44105820a 0xcac12985a694ef 0x169e19c8a5f0652)))) (q (q (q (w 0x38c1b3862f05f9 0x14c070812896d3 0x14cc2898ac696fb 0x12442994ac78a5a) (w 0x76c14f4b7f89da 0x18d40ff82fe9703 0x2e061688b809707 0x10225c2c48f08dd)) (q (w 0x19f25c3c6910e6e 0x43a5c4c2d705b2 0xc7400481890d8e 0xdf40a740098642) (w 0x22621b0c36106b2 0x19a2363c8870ca6 0x174c3334b8b89de 0x22b45c7c391171b))) (q (q (w 0x21c431688a90c56 0x13bc36e4b918c5e 0x2e560d681229727 0x199a495c8a31255) (w 0x24aa501c8a31406 0x2e5e33386690ba2 0x1c225ccc5d30aa5 0x101c5ab4b9b92de)) (q (w 0x2e7e11c8abc973b 0x21625d0c3971719 0x7041f04ba3972e 0x25561728954974b) (w 0x14525d3c69f0e69 0x2ea633d867d0342 0x12ba5d5c4070ac1 0x17cc4954bad8eb2))))) (q (q (q (q (w 0x7d458e4baf8cca 0x199445485b7163b 0x1b425d8cb910dba 0x24fc2b04bb381c6) (w 0x2ede0258420976b 0xf625dcc93f0e79 0x17dc2bb4bbb8776 0x2efe1c68b34977b)) (q (w 0x1cf62108b570e79 0xf625e0c71305f5 0xcaa5e1c1c114be 0x1a3417d4bc58322) (w 0x2b2c06e82fc8d1b 0x2f1e35c86990d22 0x4525b2cb650a21 0x10642b24bc9833e))) (q (q (w 0x2f2e3228239121a 0x1cfe2a0873f0839 0x25aa5e6c0ed0955 0x36c34b4bcf8732) (w 0x1bdc5ae812697a3 0x3640944b5d8d5a 0xc84313856497a7 0x1d7c3ad871f0dc2)) (q (w 0x130420384b30c8a 0x184a3adc645020e 0x8c449b475f893a 0x6044cd4937846a) (w 0x41c356871f024e 0x1d8e3b183f28303 0x12c25eac4070969 0x6941ef4bd78306)))) (q (q (q (w 0xb9417d4bd98742 0xf7c36d868097b7 0x253426f86628db7 0x228c5368a2a97bb) (w 0x2f7e4c185669457 0x1ebc2b086230cc5 0x2f863cd879d127e 0x25c41d0895b110d)) (q (w 0x285c3b6893d0cfa 0x14d441f81f116e6 0x22a442c85790b42 0x29542e38a2b1396) (w 0x29ac22585310be6 0x22bc5c884df09da 0x13343eb88a30d06 0x2f8e34488a7092a))) (q (q (w 0x2fc5f2c69d0c95 0x21645f4c1f117cf 0x166c515883f1152 0x184430785790b42) (w 0x20144ae84c30bf6 0x12545f1899f0a66 0x229431c8b91099a 0x1a244538683115e)) (q (w 0x18425f1c7d71146 0x159412f84210906 0x14fc29a80bf0b46 0x1574561889f0c72) (w 0x1e740b3879b127e 0x97e12e87a50dce 0xc6630788a30631 0xc6424d89ff0cf9)))))) (q (q (q (q (q (w 0x101c25f825f1152 0x1a0c45788a5113e 0x1f5c4518689114e 0x3f41dd832e84bf) (w 0x8bc11c84b3110e 0x18e412f85e90ace 0x227c20384bf1586 0x1a0c457855d114a)) (q (w 0x97e3cd893f0eb2 0x120c3028b790839 0x22a4281859d0a5e 0x257429a84df095e) (w 0x17a42fd856117c2 0x12fc56186391722 0x1574452889f080e 0x1a244538683115e))) (q (q (w 0x24fc3ac87d71146 0x20fc3d286e70f36 0x266a12fcbe304be 0x133c33188050c4a) (w 0x126c4a6853109be 0xef44ff888712ba 0x1f5c34083a10776 0x1a244538b911146)) (q (w 0x97c5b88683115e 0x1e7449e87590f5e 0x18e45c8864b0f36 0x227c20384bf1586) (w 0x97e2ae88a517c6 0x189c1f689370639 0x150c2a581090216 0x24f43ac81670962)))) (q (q (q (w 0x12fc325879b0f3a 0x22744508503114a 0x19ec31e8b910faa 0x227c41f885903e2) (w 0x15e42cb88a91456 0x1c0c18c860f14e2 0x27fc44380b90936 0x17dc4e083a10776)) (q (w 0x228c3eb825f1156 0x1a0c4578689114e 0xc66451894e84bf 0x256c11c86270ac5) (w 0x19e418c894c8fab 0x257424d860f0be6 0x228c3eb83bd13fe 0x149455343198b6e))) (q (q (w 0x1b6e1ef86db12ba 0x17ec30785250d01 0x101c257489d92ba 0x18ec2fb88ab1457) (w 0x1e6c3ac867d097e 0x18ec5c884bf0c96 0x21640448acc954f 0x17ec2df844b016e)) (q (w 0x166c30788a90be6 0x15e4553889f092a 0x2a9e3eb88a30b6e 0x2a9c57489d10c19) (w 0x19fc2818513114a 0xc642db88a30fae 0x229c34188af04be 0x68433e425f8d12))))) (q (q (q (q (w 0x229218cc5f70cf6 0x163c51949d18c76 0x2b0e5cb88ac954f 0x57a566c1bd14d1) (w 0x15520afca710632 0x18425b8c5d7042a 0x6d405b4b79892a 0x2f8e19e827697c3)) (q (w 0x19b25f0c1c117c1 0x152a5f5c4ff0bb2 0x163c2a94bed83ea 0x2fc60fd87a097df) (w 0x2fce17d86270a8d 0x22925fac0df05f9 0x165c5194bf7897e 0xb24162856297f3))) (q (q (w 0x2e445fb864a97f7 0x2fdc44f4bfd8c72 0x300612f88ac97ff 0x4ea601c5f70add) (w 0x26ea602c33b0222 0x97c45681c909de 0x301e2db89229377 0x21620c9c5ff0325)) (q (w 0xd8c1b883751586 0xdc45d145ff9376 0x1a742a149bb86c6 0x28e439780629587) (w 0x27041de815e9747 0x30262f9897082bf 0x2ec4533892b110e 0x192c3ce81671376)))) (q (q (q (w 0x57c45586390562 0x1a1c34488af115a 0x228c3eb85ff114e 0x25c22ffc5891722) (w 0x101c44385610bd2 0x59c2f788a51796 0x1e9c3ce893f0dee 0x7d42c48bfd0f36)) (q (w 0x17fc29a8639113e 0x248c5bf89f89257 0x229c45681c9099e 0x24ac45786870d06) (w 0x221a495c83f1146 0x229425f8a670b4e 0x13bc4dd85330936 0x229c45681c9099e))) (q (q (w 0x228c3eb86870d06 0x192a4fcc5ff113e 0xf7a5d8c2631372 0x228c3eb85a7038a) (w 0x97a2d3c3bb0672 0x2fdc5334bcb86ea 0x221c5e588ad1376 0x22ac4fc88af0b4e)) (q (w 0x20fc2ff889f1256 0x1c4c4dd83028b4f 0x24ae5c885ff8f4e 0x20144fcc4c31149) (w 0x17fc3254bf78b4e 0x2f2c45689d117ee 0x7d42d3880501c6 0x169e5c8883f0b12))))))) (q (q (q (q (q (q (w 0x7ec42c8395172d 0x24ae071892b0bff 0x1e1a18395000d 0xbec3138c070a85) (w 0x1c42c837103f6 0x1e9c38985a71722 0x2012003c79d02ce 0x24c2003c0071256)) (q (w 0x22ac5bc894b0be2 0x15e42c3857b113e 0x1e45180071257 0x1c498cbcb1159) (w 0x24c4451892a800f 0x12dc5638bfe9257 0x2b1e3eb88a312ba 0x2e4449589f90c95))) (q (q (w 0x2b1a4fcc9d1000e 0x14b40d08517077a 0x7241ef84b709de 0x169c4fc88050686) (w 0x1c5c8892b0c96 0x229a003c93113a2 0x2d7a495c0070d12 0x103c51945378a6e)) (q (w 0xb941b88bf09263 0x221c42c89d18c7a 0x227c4b885db0b0e 0x165c0af85f7150e) (w 0x24ac45688a30fae 0x1c4538687115e 0x17fc17d45a78b4e 0xb9449588ad1722)))) (q (q (q (w 0x16dc5d789708bff 0x59c2ff80bf110e 0x26ec34388af122a 0x280c1ca885903f6) (w 0x24ac4568007114e 0x18e42bd864b0f3a 0xac45c885a71156 0x192a003c007114e)) (q (w 0xac631086271586 0x7d417580dd05fd 0x17fe2e58ab68b4f 0x27fa3ebc4cd1361) (w 0x2c014802f01a2 0xb9431e87a09257 0x26ee0f6883c9363 0xc224fcc36b06a1))) (q (q (w 0x11b44de4a33841e 0x194c559876e937b 0xd40084ab785ce 0x20ae415844a9587) (w 0xbf2212c425081d 0x1d4c2b94ac781c6 0x4ea2b9c21b0412 0x4ea3a9c137004e)) (q (w 0x17c42bb4b5f80f6 0x65e0cb81129723 0x263c0a4865706a1 0x9fa5cbc6bd0dae) (w 0x1d413f4baf80e6 0x2fc62d886009797 0x2fde240847f0cf5 0x2ff61de85fb0cf9))))) (q (q (q (q (w 0x1b8a5ffc3af07b1 0x85c3c04c07871e 0x8644e14c0b840e 0x303e2328612981b) (w 0x1b4608c21b04fd 0xda41b6885480db 0x30561b2886a9827 0x9fa609cc131106)) (q (w 0x3e40084c178426 0x114023832c9833 0x307628a867a9837 0x1ea260fc407101d) (w 0x18a2610c207042e 0x308e25986298e82 0x18424a0c9410ac1 0x33c24e4c2597e2))) (q (q (w 0x309e306861108c2 0x30a61f583ed1249 0x1ed2615c4870845 0x16ba3dac57d0a6a) (w 0x15f428545af850e 0x30b6123856e8a17 0xf62033c06704fd 0x13fc3354c2f872a)) (q (w 0x3d44ee44ff872e 0x30c61c5866c93bb 0xf0612483c10651 0x1b4a619c3af0651) (w 0x103a61ac0a900f2 0xa413b440f8092 0x30d63698249186a 0x297a61bc5cd0ccd)))) (q (q (q (w 0xc0a61cc3d9174a 0x19aa17cc2f90c36 0x150a181c39d0ba2 0x112a61dc5350afa) (w 0x16143ad4c3d91ce 0xfb40ff8546987f 0x45409d4c418c6a 0x30fa621c0a700de)) (q (w 0x1dcc3314c3f8472 0x41c25e8b948ee7 0x31162e88666897b 0x1aea623c2170619) (w 0x76c12b4c498e3e 0x5f404587809897 0x1242084c4d870e 0x104e02484128823))) (q (q (w 0x10923e1c4670f85 0x228c22544258092 0x3146430844a989f 0x2fba59dc5db1675) (w 0x29c3854bef8ba6 0x2bfe2ed8afe8e17 0xfda206c0410819 0x167c03643f78baa)) (q (w 0x2c0e1788b0280db 0x2dca5b4c2e716d1 0x18d44aa4b738c62 0x25ce2ee897292ab) (w 0x30321e5c3cb1789 0xcdc61a4bc58b3e 0x2636007898c981b 0x2e8a2b9c5930ae5)))))) (q (q (q (q (q (w 0xcdc61c4ba387c6 0xac630d82b0986b 0x141a61cc64316ad 0x11dc287450788ee) (w 0x41601e81048a1f 0x1f5238ec6470e39 0xfc49b47d58c8a 0x314e32384b0926f)) (q (w 0x30a25e1c3931785 0x1242b84c2987c6 0x18d44a84c55808e 0x169e31a85a692a3) (w 0x4ca58ec6351639 0x16d262bc34300de 0x316614b85cb0be2 0x316e2ee85cb168d))) (q (q (w 0x1dd262ec5fb0c19 0x162c5794c5f8e3e 0x2bce19c832a8b17 0x2d1a5f4c62d17d1) (w 0x1a5a630c5d50b8e 0x49a631c1f303c6 0x17245864c6580be 0x2fae3338beb18cf)) (q (w 0x542633c5d918cd 0x172c5864c698332 0x16cc1ac4c6b8bba 0x31be14782ba98db) (w 0x18cc51e89530cc5 0x12a42a949538ca6 0x31c627d8b0c947b 0x1552639c4fd1131)))) (q (q (q (w 0x7ec4a94c758b8e 0x15624a9c3730b7e 0x15e43064c778b8e 0x1a145fe889a98f3) (w 0x152414d835898f7 0x226c2f98c1c8537 0x13c444980a70d0a 0x2a7a60ecc7318e2)) (q (w 0x1f4c447889b13fe 0x31c44498c1d0d0a 0x1e32342cc7309e2 0x164093478d8146) (w 0x31c62f98680983b 0x226a639c5c90cd5 0x6641ee4c7d8d06 0x3206342817718ff))) (q (q (w 0x1a140bb829b02a1 0x2c3444787d3016e 0xb6c307429b9902 0x5dc63f81509903) (w 0xd2c3cb4c7f8d0a 0x31fc2a4814d016e 0x2340bb87d3111e 0x23614d868502fa)) (q (w 0xf7214dcc670cd5 0xd2e3e9888f0a92 0x320430085970689 0x11b4231860f0c26) (w 0x4fc0bc8093088e 0x1bd4384872106a2 0x3b407a886f05ce 0x23406c868501ee))))) (q (q (q (q (w 0x226c32a83e10742 0x223c3e983dd13fe 0xd2c443885706da 0x23414d8898811b) (w 0x26c44b408d8d0a 0x183c30985f70af2 0x29c4614888a8137 0x14d44c78897028e)) (q (w 0x15e42a5854308aa 0x26c2f385b10c22 0x14fc2df895309b2 0x215c44687d11112) (w 0x1c0a04dc8990c66 0x17cc30741478b1e 0xd2e586829b8b8e 0xd2c44a81fb0135))) (q (q (w 0x4fc0bc80870192 0xd441438283050a 0x1c3c3908933069e 0xe8417386f50e12) (w 0x2a541ee88870d8e 0x36404680b90d0a 0x2fac44c885706e6 0x2fac44c886f18fa)) (q (w 0x31cc586409b81ee 0x5f404386831132 0xd2e04686850136 0x542381c933017d) (w 0x5dc1a5889b152a 0x1a1404680a70136 0x26e0428afa811b 0x26c1a5ca6518f9)))) (q (q (q (w 0x22643e9888f0332 0x26e046868513f6 0x5da4a9cb770119 0x1a144a9809b01ee) (w 0xd441d08b768137 0x1c243908179027e 0xd2e042834a92a7 0x223c06c86f512a6)) (q (w 0xda417386c70fa6 0x27ec44c809b10de 0x26e4438685011a 0x223c04d834b02f9) (w 0x2344fd88990fa6 0x31ac1ab409b8d0a 0x223c2a4808502f2 0x26c04686850fa6))) (q (q (w 0x28ba046c08d16ee 0x31ec44c409b9486 0x1844230860c8697 0x81c10b879686af) (w 0x2996344889892a7 0x1a1444986690695 0x70c44787d317c2 0xec41ae408d811a)) (q (w 0x1a161da83588697 0x2bee31782b105fd 0x2b2a5f5c07b0269 0xe9c5784c6781ce) (w 0x17602e8a1a95e3 0x286e33384690cd1 0x2f3a635c5e30895 0x17743dc4bcf8416)))))))) (q (q (q (q (q (q (q (w 0x2142a447b98582 0x41c6324c7b801e 0xa4c1c387b898cb 0xb944cd47b998f6) (w 0x31ae2e78c6a98f7 0x1ee61c387b90da9 0xaec2db81df0a85 0x28e43584c7d8582)) (q (w 0x189c30f831c8d63 0x1b2e365812298ff 0xc6e19186210635 0xc8e47d81f51101) (w 0xdf45d2854907b1 0x11fc33d88e6974b 0xcf44f84c818902 0x70c27b852e9907))) (q (q (w 0x7d40278b1c990b 0x16840978b6e990f 0x2f8c19e874f13c2 0x238c3418c809913) (w 0xbbc07f83209917 0x11fc2408a8e991b 0x159420388d2991f 0x1e6a648c76d127e)) (q (w 0x16745244c9392de 0x15d62cb8574992b 0xc6c2b284ad11a5 0xe84447823917d2) (w 0x32140a7835b045a 0x1db446b893d127e 0x239c31f80bf0d0e 0x11ec23f8481151e)))) (q (q (q (w 0x15fc29a81f10166 0x11f42408b2106fe 0x8b45ed888e9643 0x1c4c415814f06e2) (w 0x2fc46b8775190a 0x21e447381fb0d0e 0x11142408c83151e 0x2cc224847b08fe)) (q (w 0x15d446f837f0c5a 0xa7c5c08b21108e 0x176c57f8b3f0542 0x16dc05a84491916) (w 0xa8610b87428167 0x239c3438b8b11ad 0xdfc23f8481151e 0xcf415083088e87))) (q (q (w 0x1a1c46b42a19906 0x2c860278542951f 0x14d417381fb06ca 0xa8443c4b818c5a) (w 0x2c82150c8a31702 0xe4443c82e703f6 0x15e431682a106c6 0x16dc23d84810c22)) (q (w 0x228c2ba88df0a6a 0x1c0e381870e8543 0x112459f87430541 0x167410c8be28543) (w 0x111464a85e68e87 0xa8643082a10892 0x2fa137c26f1491 0x1bbc43c81fb1922))))) (q (q (q (q (w 0x237c46185350c72 0x15e42cb85a104da 0x325430888db0bce 0x11ec222848104de) (w 0x8bc43085b70892 0x93444742a18542 0x2cfc47146ef91be 0x2e06224862b0c5a)) (q (w 0xc82150c2a1108d 0x18f43774b8b81a6 0x5b44a446ef8c72 0xe343a78b6f0576) (w 0x2d4055825b001a 0x1844136859704de 0x2eea05ac48108f6 0x2d434188e7071a))) (q (q (w 0x105c32540b584de 0x1b843cd85410a16 0x1c5c38d893d02ce 0xdec1ec416d8a6a) (w 0x239c5788c4f082f 0x5b43f083a10d02 0x11fc222888f05ca 0x1bbc11786310892)) (q (w 0x165c46f857904de 0x11ec30885a11186 0xeec340416d8902 0x120434188e704df) (w 0x21e40b6850b88fe 0x211c05985b7016a 0x175c46d85db18b6 0x84464440b58542)))) (q (q (q (w 0x323c451836910f2 0x2d41b1868311ce 0x211c15085db18b6 0x70c278852e82db) (w 0x1a2446b847b08fe 0x2f6e4ac8b688ddf 0x9d41a1880d0996 0x1bbc4158949004a)) (q (w 0x168464788c31146 0x1204341861111ce 0x2ac224847b088a 0xaec2ba88df0c72) (w 0x15ec3188c8910f2 0x175c46d857511be 0x12dc5484025908e 0x194c297853109be))) (q (q (w 0xdec34088a307a2 0x1a0c34488e711ae 0x18c423d847f0902 0x2f02055c57b0c72) (w 0x2fc43c877505ca 0x2ac01281df0422 0x237c285888f02da 0x2cc2db80b50aea)) (q (w 0x176c62d8631108e 0x9615085d711b6 0x25ba055c1f504c9 0xc32059c65505ce) (w 0x72454040b58942 0xa86277852a82db 0x9be23f848104dd 0x323c52d82ed1145)))))) (q (q (q (q (q (w 0x319440644a1911e 0x133c25b81a511a6 0x11ec23f852b0a5e 0x1e94325457589de) (w 0x15d446986cf097e 0x47c40645758c7a 0x1bdc0b6831b04ca 0x1dd433a84b7127a)) (q (w 0x2fc4a18be90eda 0x230c2ca88df0472 0x2fdc4738a8f0aea 0x7c42bc888f0c7a) (w 0xa8446b416d91b6 0x11fc5f48687096e 0x9bc473863708f6 0x141c25788d28543))) (q (q (w 0x99416f82e10832 0xfac2bb822f04c6 0x1bdc0b38a770a96 0x1e6c3d3879d0eb2) (w 0x120446b8ae50c96 0x18dc45987dd08fa 0x41223ec1f11186 0x2df459b82df05c2)) (q (w 0x1bdc0b3858b024e 0x1e9c3ce805f0d5a 0x133c0d2864b101a 0x234c295852f097e) (w 0x11f464284ef1056 0xa8446f85951186 0x5b413788e70c6e 0x11fc2228c8b15fe)))) (q (q (q (w 0x22cc238844908f6 0x15e45c080250b6e 0x3202082c8db1492 0x12dc295416d8c6e) (w 0x1e6c331864b09be 0x24f4329836d0f5e 0x323c25088a30e2e 0x1a2428588e711ae)) (q (w 0x5b423d847f0d06 0x174c2c7886111c6 0x29242bc81050bae 0x16dc012825d1702) (w 0x41607b8c06804b 0x1e4a0b6c37f0ccd 0xbb4578426f8a6a 0x11ec240860e8543))) (q (q (w 0x8443a74025804a 0x112611c831a888b 0xe0e0ef80f70705 0xee01d86b50d31) (w 0x30c2238c0e305f1 0x7b417c447b89ee 0x11fe0ed825488fb 0x752240c1130655)) (q (w 0x75c58744a18a72 0x141e63382f889ef 0x2832285c1f515f5 0x13bc4d94575867e) (w 0x1f7649b83208ddf 0x203618682070021 0x24b2423c69f0e75 0x1ce4204486186e2))))) (q (q (q (q (w 0x13040838c388e73 0x13e441544c1880e 0x13ec5a3487989fa 0x21e643c888f906a) (w 0x228e47585e110c5 0x22ce4808c5910d5 0x230e59d85d710d5 0x19a2469c0fd13c5)) (q (w 0x33413e48d786c6 0x164c2b9827691b7 0x164e01584028ae7 0x5f2225c0250895) (w 0x23c15d8aab0066 0x238e0a8817291bf 0x239e43683731209 0x286c33385d11879))) (q (q (w 0x2de01280b693c7 0x15223d8c0250f61 0x944ae4549804a 0x1dde012877692bb) (w 0x27fa506c02514d5 0x941e449ff804a 0x29260128a5e8793 0x2f820afc02502bd)) (q (w 0x9444e4a5b804a 0x297e0128bc2913b 0x30d236dc0250db5 0x944954a6b804a) (w 0x1ee601287b89257 0x31aa4a7c025129d 0x945d24a81804a 0x2a3e1fe844a804b)))) (q (q (q (w 0x20e2548c3e90aad 0x262a555ca5714fa 0x13e42254ae5873a 0x95257dc66515e3) (w 0x172457f4b8183ae 0x14525d2c66715ff 0x17ec05b4bc1836a 0x2f861fd84aa9787)) (q (w 0x156a5fbc4991395 0x23c22adc3fd0bc6 0x2fba603c63b0c6e 0x38c40e4bef87f2) (w 0x13e42ef86649863 0x313e0c78a78986b 0x232262cc5f30895 0x20d2632c58d0b12))) (q (q (w 0xdf40a84c6786ce 0x30f2635c17d02ea 0x165c6014c8189f2 0x321654785569907) (w 0x23b2644c4550839 0x1562645c6390c76 0xe5c5354c8f8b9a 0x23bc1b488a49923)) (q (w 0x325e2fe8576992b 0x32662cb85f70ae1 0x2da64dc9ff0d01 0x19409e4c9d80e2) (w 0x306c1e4877680cb 0x17862f08558993f 0x327a5e6c4fd1799 0x133c09e4c9f8676))))))) (q (q (q (q (q (q (w 0x328e50d844a9943 0x1832652c3890ccd 0x6dc05b4ca78b2e 0x8842ac4ca9838a) (w 0x313c6034cab8802 0x21ac1c98834980f 0x32b63448816989f 0x1a244774caf9022)) (q (w 0x107c04c80609963 0x327e3a28c9e9967 0x301c6454cb58776 0xa401a842c980f) (w 0x17242ec8b18806b 0x141e28382fa9917 0x2c2265bc6831105 0x318c2834b0988ea))) (q (q (w 0x32e600388a88a0f 0x32ee105821d0f55 0xcbc1ac82d104ad 0xcbc0ed8358997b) (w 0x32760218c9c997f 0x112a660ca4d0961 0x101c4134cc38b92 0x32f665f8cbc998b)) (q (w 0xb0a625c2d11895 0x83c3d54cbf8bae 0x2eb43cd4cc78446 0x332e2ec8cc29993) (w 0x3336315862f1105 0x333e315862d11f9 0x1eaa668c0d90619 0x12ca669c207042e)))) (q (q (q (w 0x1e1c2884cd581a6 0x335e22b8ba28f0f 0x290a66cc59b137d 0x10a266dc3f90ba6) (w 0x2dca66ec3f90b36 0x23aa66fc5350afe 0xbac5fa4ce199b6 0x13a434d45078a0e)) (q (w 0x2fd62e3844a8d37 0x23ca1fbccd907ee 0xe2442a4ce3998e 0x101c25c84ae99cb) (w 0x18943118b208973 0x167c2174b218c6a 0x242a2cfc07507f2 0x3cc09c830d008a))) (q (q (w 0x1afe35f87a299cf 0x3cc4064ce9883e 0x203667380690086 0x30f2673c1fb05f1) (w 0x83c3bd4ceb8b8e 0x11b40494ced8446 0x33c62e48b2c99df 0x100a205c8470815)) (q (w 0xfc18d44038062 0x8e43da4847807a 0x83c111878e99e7 0x33de053809299eb) (w 0xa82351c20b0d45 0x8e45624cf98472 0x199c2e48b1899f7 0x2ca60778b2899fb))))) (q (q (q (q (w 0x19ba67fc199029d 0x33fc1af466f873a 0x18d45f6435f86b2 0x151430c854a97db) (w 0x152e0ef8a448a8b 0x1e2a30cc57b141d 0xd044064a0f8426 0x291625d88ee901b)) (q (w 0x30f267fc55d0825 0x340e2ec8d018b92 0xc1a682c9790d5d 0x1512683c0ef0446) (w 0x199a22cc45508b2 0xb540ec4d099986 0x17c2c6826883b3 0x34362eb86129a17))) (q (q (w 0x155265fc221197d 0x172c2254d0f841e 0x874105877a9a23 0x85c4e94d139072) (w 0x8466898211040e 0x344e29a857f162d 0x1582676c21919d9 0x10e268ac3e507ce)) (q (w 0x16745cc44398b42 0x345e037813c9733 0x2da279c4f30cc9 0x9da5d7c5a1175e) (w 0x2ebe2d08baf0492 0x7f402a80231635 0x17c13340238102 0xf8c1f3854080ab)))) (q (q (q (w 0x2c6e08388628103 0x28b268cc0a70229 0x30fc43d4d1b843a 0x347e50d8cc29a3b) (w 0x173c58c4d218cce 0x2c8c09345e38bc6 0x3be07787a89647 0x3392691c2eb05f9)) (q (w 0xb4423f4ce5870a 0x100e233840285a3 0x316a233c5d318c1 0xe34222447f8bb6) (w 0x230e29f88c2888b 0x1f8262dc25d14a1 0x301c48f47e1980e 0x315e0e28c56923f))) (q (q (w 0x1a8a5b8c58f16e1 0x190c3da46a38702 0x2c260208b088f6b 0x33ea630c64719e5) (w 0x301c3d04cf38afe 0x2b766038adc8f43 0x313255bc36d156d 0x18d46434c4d8f72)) (q (w 0xf9e1f38536990f 0x12e229bc57f17d1 0xfb401144b98c86 0x117c230866a8047) (w 0x178610685e097d3 0x14da679c64519e5 0x38401145378c72 0xe2c1c4881c8047)))))) (q (q (q (q (q (w 0x2aee55d83508713 0x10e2215cc9d0855 0x232221cc07509a6 0x154a67dc5810af6) (w 0x33d41864d25951e 0x349e2ff844a99eb 0x312629a8c4912b5 0x1920c8c1910225)) (q (w 0x2b6c53d406581e2 0x172459f4d2992aa 0x2f860788be0967f 0x3212695c24f064d) (w 0x107a642c59d18ea 0x135c2574d2d87da 0x34be07c87a889af 0x5f2698c0f50f55))) (q (q (w 0x41c4774d3381ea 0x2b760718adc9a6b 0x1eaa5abc10716ad 0x17542a94d3781f2) (w 0x34ee14587aa9a73 0x122a69ec23304c9 0x110a245c6ab0eaa 0xa22355c5c30b7a)) (q (w 0x284417c46fb8df6 0x284666589228eab 0x1d5267eca1b19f9 0x30fc4194d3f81c6) (w 0x266a6a0c82d1042 0x77c4e14d4385da 0x1dc01489c29a8b 0xfe42178429019a)))) (q (q (q (w 0x8f411d89b680ef 0x1e6a6a3c31d063e 0x2c3cc4bb5976a 0x22ce4598b468f33) (w 0x1a5c56581e70edd 0x352e3dc88569a93 0x35361738b9b0de9 0x16dc59d85890a15)) (q (w 0x354603980d09a9f 0x354e178828500a1 0x263a6aac3e70a8d 0x2f0a6abc8b50fc6) (w 0x2f0e33f867d0a26 0x355a365c1070d95 0x66c28a4d5791a2 0x8cc581419b95a2))) (q (q (w 0x16c422541e183c2 0x19f450d866715a3 0x356e15887a09ab3 0x302c1844d5d83f6) (w 0x13d627a8b429abf 0x2d0e60d83330f8d 0x35862ea859b0c15 0x167413f80cd0c21)) (q (w 0xf0c1944d638432 0x35363298d4c9acb 0x2d5a6b3c0730859 0xb9c4434b578c8e) (w 0x104c2144d6985ca 0x13ce2ec84f29ad7 0x192a1e4c3c91785 0x12644c04d6d8af2))))) (q (q (q (q (w 0x260e4c1864a9303 0x5ee0bd80c702ed 0x266a540ca810ab1 0x24b26b7c64b128e) (w 0xa1461446cb8d96 0x7ec61d4d71850e 0x2d5e2038b569877 0x19926b9c65b1185)) (q (w 0x19e44a64d7595fe 0x35e627d844a9aef 0x6326bdc4bd11dd 0x9da0c6c5090282) (w 0x93464c4d7d8412 0x34e65478d389933 0x35fe07e85030969 0x23f26c0c0e31259))) (q (q (w 0x184a6c1c6330c6a 0x1e342884d858baa 0x260c3da478d88f2 0x361e25f86390c5a) (w 0xca26c4c1f504d1 0x16042b24d8b8662 0xca26c6c63b080e 0x72c1e44d8f83ae)) (q (w 0x167413f4d919582 0x32826cac2191b27 0x2d0c0d14ca181e6 0x14da5a1c25d0666) (w 0x1ea43bd89d30b7e 0x1e123bdc78f0f0a 0x311a6cbc78f0af6 0x17542ac4c478666)))) (q (q (q (w 0x5440178cf69b33 0x364267bc17702fa 0x45462b4d9b9836 0x2934325402d805a) (w 0x16746864d9d896a 0x367e26587a09a1b 0x12fc3254da18b0e 0x369637b89189b47)) (q (w 0x2a5a6d3c91705f1 0x13243254a978996 0x36ae02f87549b53 0x112a60ac3691829) (w 0x177c2ac4dad87ea 0xd2a6d7cc8f0896 0xd2e1c38a5b051e 0x31b26d8c2970581))) (q (q (w 0xd9417d4db38a92 0x1e826dac2e703f6 0x1ffc40082e703da 0x1ff41b183950722) (w 0xe3c07b817c9b6f 0x8e430a876e9b73 0x112a30ac1ed05ca 0x18426ddc5c70baa)) (q (w 0x346403d4dbd8932 0x7b46d54d198052 0x15fc4a08b1c9b57 0x6c24a0cc070a6a) (w 0x1c7c1904dbf8176 0x161402a46bb8d76 0xbb45a687dc80ab 0x1d5c244851a8fbb)))))))))) (q (q (q (q (q (w 0x1d5e2c4864a8913 0x18f42c4895912a1 0x370666b854692b3 0x258a6e1c1df04fd) (w 0x140c5ea49638c6a 0x3716329896e97ab 0x1aea6e3c2d30b69 0x20c235dc5350472)) (q (w 0x68428b4dc99416 0x18bc316887e9b97 0x2b760838adc9b9b 0x373e441836f103d) (w 0x319e6e78a9318cd 0x1a121aec14f06b9 0x35a417d4dcf851e 0x374e08388ea9ba3))) (q (q (w 0x1e326eac93d0642 0x35dc54c4dd7817a 0x6240874dd993fe 0x1dca087c321063a) (w 0x7141f047738b7e 0x1d4e3a98b5e9bb7 0x1440a0814315f1 0x152257cc65506a2)) (q (w 0x2d7e1f083d9038a 0x1dce318877319bd 0x377620082230ab1 0x121434880570841) (w 0x15e02e898f0d72 0x2ca033c21b00cd 0x37469140b3980e 0xb3c08480569a47)))) (q (q (q (w 0x14f429d8c7f0642 0x28ec2b385090c4e 0x8e420384b91b1a 0x183202bc58d0c76) (w 0x259a25cc5950be2 0x102a284c1670f5e 0x102e25884af0202 0x2bd24b3c4c311d9)) (q (w 0x12ec4764af58d82 0xfd42478d6a9bbf 0x37864b3864a9ad7 0x22c6994de38b12) (w 0x13c43dc878f1a67 0x21a441988ab0386 0xd8c1b9837506d2 0x13dc3c74de59202))) (q (q (w 0xc24185803301e6 0x15e44e18a508613 0x379e665866489ef 0x23d26f4ca1111e9) (w 0x1a0c34489031b36 0xe441844deb8662 0xc266f583311202 0x7526f5c0f9060d)) (q (w 0x75629c8231050a 0x240a142c62d152d 0x194c32688ab076a 0xef44ae83e08c9b) (w 0x23d43f886831206 0x24026f6c3d90d12 0x199c2e48ded1946 0x20ca651cded1202))))) (q (w 0xb142064ded9316 0x37be6908900881b 0xf9c1aa8d710a81 0x198c27484e302ae) (w 0x1e7439081670f5e 0x194c2c38a970f36 0x38406d85bf0c56 0x1ae3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,92365487022120),(2,846779546565206189),(3,837725059920863261),(4,3456776133339972999802994985281808532812906500),(10,1396185707433091094),(12,10920940892388331929605),(17,2353017036080757964170407656497157),(18,102816686514310),(22,55012360503615404773580933),(26,8560226109437932511365),(29,1582206226354241226135316910358532),(38,140203303501999),(39,13171497719174300844068),(40,94905362591999278646181930),(42,89464311009550906924777497),(43,267918647371447309154721435133505508640005546861469702),(46,812120101421584147896101838865),(48,9740061028098951421956),(49,1459208065542299652),(50,7969822190145161535621),(51,8560320675682312134789),(53,1044945627757355141),(54,1031434827935850629),(59,70126147119322284827148440),(60,900803498022609028),(61,900812294115631236),(62,900812294652502148),(64,13134604257418583777347),(70,103366308110390),(76,99135754527523827993837585),(77,71335072974976156246933652),(81,14942214005766452543494),(85,89464348029142592689324040),(89,15237582625815017250869),(90,119309361127588),(91,95668115996806),(95,1603340847884836900),(116,163418362088262686699541282820),(119,9297974253752878801020),(130,12282405021),(134,25234210844),(135,6288235307460345269194200354848786),(137,10604445847),(138,12215107735),(150,55616823449457564767690903),(151,109961968525449),(163,140203236565200),(165,14352044320389790793794),(175,140203236335750),(179,3416421),(182,16980476091),(189,8117414155484147122321),(192,1072082673599152034199323746312),(198,8701393906630612214259998047576086),(199,17114652855),(200,10805772439),(201,17114652847),(203,10403119255),(205,9408848406516499669162),(209,828761848581095558),(215,84628386437713650757304337),(216,237708063293524588113074192390),(234,8376885248029760738274355913719843),(236,591806674035692040015297470604),(238,1031425481348817032),(240,15237474508084322050083),(256,2028404381750012634529708617285636),(264,99516875636776),(271,125906430894253),(275,1026919682631073957),(278,103366643867802),(287,10846928735012546469922),(288,10847144907794660253730),(298,819750800968704162),(299,1035923583082487970),(300,1035927981128999074),(301,1035927981531652258),(303,102262970482746),(309,140200082071702),(311,126035018231867611210883122),(317,3481901),(322,1693418337855938585),(325,127558718136453),(332,129208187396292),(333,140203505000656),(336,1396185707433091110),(337,128655344099495),(344,3984965149813752881188),(345,742796666782169733297973993489),(360,100067035119783),(380,1387141674136010772),(385,1139539913106366621),(388,126456119599206),(396,17114652831),(397,1396149973036613654),(401,8486529193584326156325),(420,3547421),(421,6899861494824130789510),(427,15973810381),(430,7010609527555322265756),(431,103366643761308),(432,104466155389086),(449,102816485187621),(452,1139514622123278364),(480,842274297670394025),(484,1148541612319703174),(485,1148519072331473055),(499,250093812170447533423001124868),(504,1459221259950268420),(505,12913288357932669026334),(507,1876169),(513,125357748953229),(516,179226167279687),(517,3813588059175486950821526881412918122066788356),(518,30830781559936236193562640),(519,1638599),(520,15436677319),(521,1884359),(523,104466155503789),(530,14564253833),(533,534852968530387177594783252633),(540,1013420430365892761),(545,15053020595190753755202),(546,99517413531796),(548,11437445230550092947478),(549,1917132),(556,13134550210374026240036),(557,128452353245149422426816524),(563,15906676860),(565,36724304899071363026640867611106287761),(568,11363464594522200317977),(573,1139540463197839517),(574,11363464594522804396052),(575,15906218108),(576,855785096552366232),(580,65139311441830143932997760618265313296),(581,237708971168674583382570696710),(585,130855642439825),(590,1008921229187940496),(592,124825317342716425280978979),(604,129758144553161),(606,84628386433217747979804692),(608,15237474523479364001817),(619,103367511427536988922372166),(629,262472305979671133941301526556),(633,16980385997),(634,1013431975707672733),(635,1035953819652227177),(639,139104060285085),(643,8052879218775196961843489800429574),(644,8458074324795401645828788655194148),(645,762603709034301523601597472788),(647,2576128491667288936085706539925510),(648,1648386740300103726),(650,15034212510),(651,17047478430),(667,3984960646214125461545),(674,13134568226422339960868),(676,105015910989958),(677,10921215660898096848934),(685,1044961021390069924),(697,1040457420353380518),(698,12617949337),(709,89464237222574612355031048),(712,1062976521022054601),(713,1026932878649893001),(719,8449581673792694198425),(723,11363649242107258019859),(727,1022575348745992497062811754541),(752,1139536612960870563),(753,1067479017849200692),(754,1139541009932648492),(759,1603338098971279396),(767,1058449278136254627),(768,1144045712696983726),(778,309516445692932055387276156969),(780,13208400242012121243718),(782,777520038636113977860575043625),(788,12655015938598263078962),(806,1035932926045282406),(823,139102986281117),(834,140200350539946),(838,7221300425027028199148617258672164),(839,129208187412678),(840,14499438098204019703812),(841,3514653),(842,1825580282690812405835944039596036),(843,14647012050793696116740),(844,14610172612439680614406),(845,37220919445650406879780707440288571408),(846,3088741),(847,15089733908562725355524),(848,15089787958356128956422),(849,1062952328544755875),(850,765084727195193116863389728804),(851,3481897),(852,16980344941),(853,123315045777652445849600045),(854,3547417),(855,127008962584740),(856,9777071615334374490116),(858,3252489),(859,126034501605920164077404172),(860,14462598659850004201478),(861,2474746160557424394463673374285846),(862,14794640053176776130566),(863,3088713),(864,89464347821972611783745544),(865,311984466277949301900057903110),(867,1135009372893569078),(869,2352977417766858429740411802296340),(871,3514649),(872,84628386370159656615223316),(873,1044935730609332360),(874,855787295844180131),(876,9408979017505716347049),(877,9408902450811741077638),(878,16980418780),(879,100617059377302),(880,3481959),(881,103366375415956),(883,3514697),(886,3252519),(887,16980385973),(890,1387177408666705940),(891,3547433),(892,14499618272979467206722),(893,14610298713230186733602),(894,1026909235994984544),(897,1391671665398423588),(899,1819481190579929104),(901,103366643687583),(902,11437512782895236112425),(905,3547445),(906,138548935122972),(908,3449143),(910,3468379733113528696857),(911,3547447),(912,3383611),(913,3416379),(917,102816686710948),(918,3187055),(920,3219781),(921,3252549),(924,218258830065735),(926,2393581851358646594441729036959752),(927,19275996696640531701773554442528407620),(928,3514711),(929,125906229469350),(930,104464947290257),(931,8560149538896874905736),(932,14610298737421724516418),(933,89464347790447414392070149),(934,1044961020786090148),(935,846776247090708628),(936,126456052408487),(937,534850550051423522048869318800),(938,217895582757038166813528195080),(939,13872483031964065660969),(940,3383639),(941,31435871731112846156939289),(942,10872717391),(943,8707908161063452475536),(944,855785096552456355),(945,14462814860124271362078),(946,15705145479),(948,3514721),(949,109962035494984),(951,11363757328498919055396),(952,3449189),(953,309521885859327508242703425577),(955,7010586999660439797894),(957,623991301446949508844016926808),(960,139648849444990),(962,125355198283876),(963,1765480330611736622),(965,89070911914012),(966,38085258972452033805811718),(967,126454709911654),(968,1071983718397567139),(969,15385134061507276718130),(970,10872717398),(971,100066430844982),(972,89070643503128),(975,3449209),(976,3837319117087701352484),(980,138549337817212),(981,123156175028320),(983,3416445),(984,77077581325615740117786758),(986,13208332683068834390054),(988,102815948365981),(993,108312365498509),(1002,886458763938104537795170590761),(1003,123709823721632),(1006,3456776132010745013923110694575492904293367812),(1008,1396149973036736550),(1030,118759403888793),(1045,128656551936028),(1059,170428463505415),(1072,93091568002678666652000276),(1084,128657692524572),(1095,1135035763789889564),(1102,9408902450811740889222),(1105,1139541004564217900),(1113,9298077850286257127468),(1121,130307496837164),(1129,102816686727191),(1131,16980344893),(1133,8560230603689764896913),(1135,61964385010237664757260421),(1137,56826376431345803499569292),(1139,9372080991117005791285),(1155,10201342041),(1156,15034024025),(1157,99517145063558),(1158,89464311009554755215458312),(1159,1040432681274646664),(1160,123707810349213),(1161,123707810226333),(1162,3416373),(1163,3088693),(1164,89464311135655545251635236),(1165,113945870734200160566083644),(1166,3449141),(1167,1396149973036736534),(1168,16980476085),(1169,16980476129),(1170,2150158270771006118228631549427716),(1171,1396180759362289671),(1172,13872419971122042691637),(1173,9408776331328799113349),(1174,11363716799950899027988),(1175,693323193438334336476836470792),(1176,1148545463832084614),(1177,3481957),(1178,2924853),(1179,1582191373794258791636246970105860),(1180,25942680003081725013854013281011702741382419578886),(1181,8707894628271988703377),(1182,3383607),(1183,3383655),(1184,33249445000048515221987369),(1185,287235338559208272290812108841),(1186,104466222588073),(1187,3088695),(1188,56825896861039181792673924),(1189,129757943177417),(1190,1013431976714305681),(1191,15705317597),(1192,11363649243207575085076),(1193,819754649326493750),(1194,11363649245956488470569),(1195,8560118005452541993105),(1196,35062575407474142731378708),(1197,11437445230550093021225),(1198,123706736386182),(1199,11363716799401008930857),(1200,55617303037778584380014728),(1201,11363649245956354228269),(1202,93091568025196665124528169),(1203,126450683027481),(1204,886458763938104537794700689430),(1205,103366241058973),(1206,104464947339417),(1207,15237560108917600305202),(1208,17114710199),(1209,923341289315139741),(1210,8560077475255120322696),(1211,13423018073),(1212,125906229436550),(1213,886400735498763035597200613417),(1214,16980082797),(1215,108203177889075699699343401),(1216,129755862343825),(1217,1616857145197527128),(1218,13872483031964199878729),(1219,66497856892333821625868436),(1220,139100570427545),(1221,16980082845),(1222,828762948092846232),(1223,2150158270771006118235229424582662),(1224,14966554779),(1225,17047535735),(1226,125909182521517),(1227,129757741654185),(1228,84628054328766330044620820),(1229,11437373172956055093273),(1230,15369576612),(1231,123709823721625),(1232,756693258352721960),(1233,1049448671051579432),(1234,106393699810843989130215456),(1235,8302007711854148894856),(1236,990910678432129177),(1237,17047142519),(1238,129757876101284),(1239,8302007694811517321352),(1240,3837319117087835594788),(1241,16980345013),(1242,102265454100538),(1243,1582191373794443236556237485244420),(1244,3088681),(1245,6715371477258046119973),(1246,125907840041101),(1247,129757943210185),(1248,17114652862),(1249,127558718398628),(1250,125907571646628),(1251,1044961020786090153),(1252,761199607497826440),(1253,15571067088),(1254,1040435979876753577),(1255,1400684363083743320),(1256,31435797948630255207292957),(1257,94568872706092),(1258,16980476077),(1259,7674606730970861240453),(1260,16980418733),(1261,139103791874221),(1262,810737003905851444),(1263,815244452428021896),(1264,815246651652620424),(1265,1144053406190903422),(1266,16980475997),(1267,2072749),(1268,9297996750854119858205),(1269,1044936279962443912),(1270,1135009364772757533),(1271,140200350539930),(1272,846777897163497635),(1273,574473093789347043043536076932),(1274,139102986346669),(1275,846776247359135892),(1276,777463219196379063835288641562),(1277,16980345005),(1278,16980385965),(1279,140200551514246),(1280,14966800539),(1281,139100838903866),(1282,98962556788788),(1283,103366442524829),(1284,12349341759),(1285,2072733),(1286,1148541614869979270),(1287,6383334648561112678428),(1288,2072801),(1289,16980074653),(1290,11363757329598632009764),(1291,309517654655852345188011106340),(1292,855785096552505513),(1293,16980222140),(1294,17046683767),(1295,139103792046281),(1296,139646433239129),(1297,139646433173529),(1298,139648178307161),(1299,11437512780696078565398),(1300,2352977409606350870395089460559880),(1301,103367511472574634463518793),(1302,842272647731773588),(1303,8265132246904217993364),(1304,16980345037),(1305,1031427681110368419),(1306,8560194574892745932953),(1307,11437841605045889982514),(1308,14351864145614343290884),(1309,103367511445551387431854150),(1310,1062977070777999509),(1311,8560194574892745932945),(1312,837765198806908986),(1313,129757741654212),(1314,138546787393625),(1315,140200283406496),(1316,105015642554502),(1317,7674606730971398152332),(1318,3088727),(1319,1013432526537474232),(1320,126457260343401),(1321,93091568025197764837482537),(1322,1071986468787577053),(1323,1026913077574344741),(1324,2535588435190407518493646237638692),(1325,95668317429894),(1326,851283146124476444),(1327,6789226072975485411462),(1328,2353017021571877128771592339619860),(1329,11437661434118532382758),(1330,138550679707702),(1331,3726638652645578285097),(1332,103365435719833),(1333,846777346602279046),(1334,140203504828589),(1335,12752224289),(1336,140203236393161),(1337,140200350539936),(1338,140200283316384),(1339,107598678072269438676475945),(1340,1491063),(1341,11437445230550093045801),(1342,1026915276597567525),(1343,11437733491713040113714),(1344,125907236135076),(1345,140203505017022),(1346,1144019321196298385),(1347,140203572134119),(1348,1044936279962222631),(1349,15973613677),(1350,6936795525814294937752),(1351,15705350341),(1352,127558718095429),(1353,837755300986986549),(1354,140200283209885),(1355,13872483031964065538073),(1356,130857723240593),(1357,140203639267518),(1358,15973720269),(1359,17114685630),(1360,1058450378654703789),(1361,65289410679062857581273236),(1362,104465954168967),(1363,140203236565190),(1364,12752183431),(1365,1026915284315185189),(1366,918828892453773453),(1367,13872483031963193122857),(1368,2580789),(1369,93394020850040255082283034),(1370,108207678930658481849253926),(1371,37781219524963819787157530),(1372,89464348038150891455676424),(1373,427431210436071989050428427702855988035605),(1374,93696104843578564000661529),(1375,103367511432038939214929945),(1376,140200082071712),(1377,108312969625734),(1378,108203214782563847118823462),(1379,93091568025196665124397081),(1380,905324691513983121),(1381,14647012061241271173124),(1382,103365435695257),(1383,905311496300535948),(1384,16040960204),(1385,109961364119641),(1386,123158725328985),(1387,1144024266716463193),(1388,900819991233503286),(1389,2548021),(1390,287228385538451353318900080665),(1391,15033630809),(1392,1008895387174469721),(1393,89070643478617),(1394,16979959965),(1395,842273747243368601),(1396,129757943177361),(1397,1013430876934242449),(1398,12215083159),(1399,1026943871617933408),(1400,16980459741),(1401,104465886814358),(1402,3300651859808483069471864088856859972223434756),(1403,1582191373794258791633498526580740),(1404,234974296769479821985978733210093401540263387787739140),(1405,16980476138),(1406,846777897163530403),(1407,16980484140),(1408,89464347758918368374235141),(1409,124825391170226766032961571),(1410,3122224120148755144278218918196238449356472324),(1411,13208332683067693391913),(1412,3763460089245669244944),(1413,1026915278812160037),(1414,128656552149046),(1415,101167352037528),(1416,10330856773201271357448),(1417,10330856806740603904008),(1418,71948197688366405637382416504971272200),(1419,881448370804924729788666847273),(1420,128656552132660),(1421,774649375430483991),(1422,13134568225872584024105),(1423,2941237),(1424,37178453918299658996064292),(1425,693303852728149318016837033992),(1426,1135006622973657132),(1427,139100570362016),(1428,6936804533563640979589),(1429,1139536614571606189),(1430,128656552034344),(1431,15237560108917600051250),(1432,124828306039557326075617339),(1433,89464347903035205851840537),(1434,103366375415972),(1435,107598678076773038303813667),(1436,1139541008322428956),(1437,139104126533676),(1438,1139541009933041716),(1439,16980484196),(1440,84628054184644544429195281),(1441,100617462030484),(1442,89464347776934416151093256),(1443,138554170245244),(1444,140200014946454),(1445,140200014946470),(1446,11437512782895235981337),(1447,94905178124558541550706714),(1448,89464348029139843910148101),(1449,421969742677092898114105378711087295365124),(1450,103366375415968),(1451,124825391300854247319855129),(1452,1396215947962236935),(1453,84628054220671142089334792),(1454,71946574860353840919886549875855400968),(1455,846779546632134790),(1456,17114685662),(1457,107598678076774687773073476),(1458,906261573916629308199628251172),(1459,129758144364719),(1460,1387141124380139545),(1461,119686534117683002794442758),(1462,124826092412252982573097010),(1463,101167217877152),(1464,127008962355369),(1465,107599010100150317097525289),(1466,3457018417210073632517848702781493931560738841),(1467,104465215783069),(1468,130857454805193),(1469,101166680899741),(1470,84628054184646193965113349),(1471,123709555318944),(1472,819750800968704165),(1473,11363649242107861958661),(1474,8707854107422362206348),(1475,212947450041573385342862540804),(1476,17114194087),(1477,93696104699460626340290579),(1478,16980418748),(1479,16980418741),(1480,129208120033446),(1481,16980418785),(1482,84628386437707053687554068),(1483,1924881752448672614255098183005977527084704378400391954438),(1484,139103590449321),(1485,11400637341586013569074),(1486,124825944770731003712446486),(1487,767558491469035524589785260057),(1488,16980418717),(1489,22972247214591635689095172),(1490,16980082732),(1491,11990680904179520684036),(1492,17114710240),(1493,886400735498763035597200875593),(1494,15237542081323072151622),(1495,60755311661705892692476038),(1496,292188911957437679612085977124),(1497,84628386370166254490329113),(1498,113945612425733335698653254),(1499,99136972084698533870510150),(1500,2941257),(1501,140200350515383),(1502,140203236311206),(1503,100617462063268),(1504,123160268906653),(1505,1148541612789465222),(1506,125907571744937),(1507,28135200068020461778936980025138510693258976346116),(1508,14966767767),(1509,8560194574892745916569),(1510,1139529466135158937),(1511,99517413482653),(1512,982944339723124794798035222532),(1513,10330847766002486419464),(1514,846818388839539144148914872342),(1515,103367511405016788070817814),(1516,12348547105),(1517,292188911957437685660205162521),(1518,63142893891638065414388449124241211452),(1519,113945612425733335698423846),(1520,990910678767444101),(1521,1044934630695026852),(1522,1607849945942786136),(1523,292188912105083720036397023268),(1524,139102248345788),(1525,4381495701185263034733794614706308),(1526,107598382910851808959569961),(1527,139103724937417),(1528,1144045712898310318),(1529,7221300425026880611667086758289444),(1530,15906676940),(1531,127558181527697),(1532,140203236311209),(1533,108203214755541699262816303),(1534,2089135),(1535,103366643876023),(1536,138550947840058),(1537,140203303690406),(1538,65288746528717261757423752),(1539,119),(1540,17114685623),(1541,1144013822497169534),(1542,8560190070743765426328),(1543,127557309145285),(1544,8560320675682312061061),(1545,1135006073687089211),(1546,1135001668191477813),(1547,8560118007651766435973),(1548,99516675170438),(1549,12349530247),(1550,84628054184646193696653329),(1551,684603773108674584),(1552,1135006623242428540),(1553,2474746160557239868493734651248662),(1554,9372013470114924593326),(1555,1071984269697024161),(1556,2150185509078721673959301611405318),(1557,812120101421584147895967424520),(1558,1071984270166532259),(1559,139100973105325),(1560,6346382552037966684181),(1561,102816686727334),(1562,16980418765),(1563,139103993372860),(1564,15237474524030059462678),(1565,881448370804920226187361820717),(1566,139653681873022),(1567,3800421132487614603289),(1568,107598235323386771469148165),(1569,65288783480757152201777297),(1570,139103993036973),(1571,824258248953725061),(1572,2474746160557424394467522000601129),(1573,126455314186407),(1574,628940037776913478527738871934),(1575,1135011018268049436),(1576,128656552067116),(1577,12617996333166656675862),(1578,130857454854279),(1579,761192459732680849),(1580,17114718412),(1581,126457259827241),(1582,140203572134063),(1583,2924855),(1584,108202661339699891323461673),(1585,119988322805682997972582406),(1586,125357748199465),(1587,9297996781646820909115),(1588,12819316891),(1589,8117288055244537888908),(1590,1067482317055295675),(1591,6936818041063988297868),(1592,140203504943294),(1593,139103993299132),(1594,129208187396260),(1595,129207985799332),(1596,15973843049),(1597,11437373172956055117849),(1598,7221003336647080195794083068551266),(1599,1396170314471628838),(1600,1144053409278304382),(1601,140203236073638),(1602,15369314468),(1603,32644797613770723155132457),(1604,812120101274010199155186147398),(1605,139104127189044),(1606,11437512780695071825939),(1607,1139539913710534820),(1608,1139511322381361286),(1609,13909394535610512588850),(1610,1135009366450610229),(1611,1148547113099509926),(1612,1148544911861538985),(1613,1148548761762529414),(1614,905319193217540233),(1615,1148522370866421913),(1616,8301863595017275383944),(1617,126456455168102),(1618,139104060137645),(1619,130857723289769),(1620,95668317397126),(1621,129757741424773),(1622,138548666441752),(1623,138553498730520),(1624,16912228438),(1625,54503702640835042062978554688285376516),(1626,140200014848153),(1627,138550545735732),(1628,1026922973514604573),(1629,1008905833944490080),(1630,69520245237368733740368022),(1631,1031427680371835013),(1632,13909376508015984435222),(1633,16980484300),(1634,7379400247656378327068),(1635,1031447472118210656),(1636,13909376508015984435270),(1637,2072813),(1638,16912908405),(1639,16913301621),(1640,101167217803285),(1641,1008905833676054624),(1642,103367511405016790553763859),(1643,32945885226412326380421124),(1644,15839568073),(1645,16980418761),(1646,1031443075883933894),(1647,13134644787066249257001),(1648,139101710614614),(1649,1008905833407086688),(1650,1139514622123343916),(1651,11363649245956354187284),(1652,113945095817803035383988232),(1653,1144044612849598590),(1654,125906229436456),(1655,1067447679351627908),(1656,1139541011544211496),(1657,13208364209366676987945),(1658,8486533699388279259238),(1659,4462635249165772413813401645719700),(1660,11437553339481406758953),(1661,125357748199527),(1662,139100838854708),(1663,1630311),(1664,1144053409479491710),(1665,139654957211774),(1666,1040457421494329478),(1667,8449455563656138006661),(1668,16980213948),(1669,10920801280799883427865),(1670,125908041441449),(1671,1062977070777671843),(1672,15906472109),(1673,107598678076772488548032553),(1674,13208400242012188368963),(1675,65288783422205408773832849),(1676,7379517376986053009545),(1677,842272647731642501),(1678,54405462240730509887217689),(1679,16980484284),(1680,2072764),(1681,11363716799950764580883),(1682,129758077452517),(1683,918837689687769251),(1684,31133566376635756515336233),(1685,7010591510958125113494),(1686,812120101569158100485777981445),(1687,1135006622772535420),(1688,1008895387510153312),(1689,8117414164280642871429),(1690,1134975279509479447),(1691,1008905833206161504),(1692,128658431582413),(1693,8560320697672544829536),(1694,89464348038143194538729480),(1695,217895582757038166813796671496),(1696,69519949945285684618297369),(1697,11437373172956323569689),(1698,127558718398501),(1699,421969743184182849975524084990973204103172),(1700,8052879221495280024446808461721604),(1701,6899902028320287932460),(1702,37783285817029993968345108),(1703,762647537502037911478708019220),(1704,7674750851107746095244),(1705,94905362591999278646140963),(1706,3969690553638714926067063953873865666218475524),(1707,32039855021072293331976208),(1708,140204712640700),(1709,32644834507274264206811172),(1710,32644834507274264206811181),(1711,9371792767341615718526),(1712,1071982619355881673),(1713,8781681604567632257169),(1714,1148520721666203814),(1715,70125372288515545213771921),(1716,102266795630643),(1717,1044961571884343497),(1718,1693481560915738712),(1719,2393611566755329647034139805106201),(1720,11419297423101430045014152236725103847879265656838),(1721,139104127590444),(1722,16980344876),(1723,77077839557530718309712017),(1724,15705284765),(1725,693322588901678085263855919124),(1726,8560320675682312306851),(1727,103371385505016089722675270),(1728,93091568025197764837351449),(1729,138553766879285),(1730,127558718456013),(1731,3837386693624382169126),(1732,89464348029142593159110664),(1733,104465887043750),(1734,13208332681419566948390),(1735,855785096552423587),(1736,1148541612387131526),(1737,1031425481080340616),(1738,1031425481885687944),(1739,1035953269493497961),(1740,125907840303268),(1741,140202833543351),(1742,292188911957464723203170025494),(1743,31434764804860238193000473),(1744,30528070440149266311970841),(1745,13872483031964266979401),(1746,130870020457456594485321764),(1747,1697890048424574996),(1748,13872483031964267061273),(1749,1785032802502925514603269586100244),(1750,15705120965),(1751,139103590449316),(1752,8707921652069984215180),(1753,8744815140217403080838),(1754,11363716822491155832877),(1755,626454787822169823417742090264),(1756,990891434562527372),(1757,1941733),(1758,130857454608529),(1759,237708063293524588113074135046),(1760,3969690554469543297902172675108387237037916164),(1761,1044936279962222629),(1762,124826203092717423957598258),(1763,1071986469458403503),(1764,139103522553884),(1765,17047478463),(1766,15302295669),(1767,1148521271623278765),(1768,93094151118840774288384036),(1769,1026875694313054231),(1770,1022607385575324132527751610393),(1771,311994441502340580533124276230),(1772,77077728877066276052402310),(1773,103366442295441),(1774,129757741490309),(1775,126450683093081),(1776,113647513077537583500410905),(1777,931000427131187882935787528217),(1778,9298194964765812957237),(1779,2072796),(1780,139103656788064),(1781,846777897163456645),(1782,1139537162179231772),(1783,126456454676582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446910,get4 s2446910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25740dd8bfd0a2d 0x125426687d70a56 0x14c41d08a4e9be3 0x240c49e8a0d1336) (w 0x137c33186830f5a 0x232c26684951be2 0x23743f887ef1ae2 0x16fc315863d05da)) (q (w 0x10c2506c65311da 0x494325804b0af2 0x1edc3d986ad0f3e 0x2de43d28d6c8f6f) (w 0x257409185fb0d9e 0x1a0c3eb8903034a 0x12543db866309be 0x18ac1b187f1099a))) (q (q (w 0x293e5ec81228f6f 0x1e9c49e86ad1336 0x1edc4658a970f36 0x23b408384c3141a) (w 0xe3c41983630826 0xde4455865305da 0x18ac18488970c7a 0x21a41c889010b7e)) (q (w 0x37623dbcca3071a 0x28363f883d11b76 0x1fc45068dbb0db5 0x12a463b894e8db7) (w 0x328c67a83050db6 0x126c4ff83de8db7 0x1b6c47d494f8a62 0x240a3dbc8f50f6e)))) (q (q (q (w 0xe4448087b70d06 0xe4448086891946 0x1a2448047b79946 0x31de651839117b3) (w 0xe4467ac6831201 0x2ab409e4d6d9946 0x19e464e8acf153a 0x144c1ef83bd13fe)) (q (w 0x724269899f129e 0x184436d85a2955b 0x19e424d8aeb08d6 0x7244a783df13fe) (w 0x205463b88f5155a 0x328c1c7838d0f6e 0x35b448184cf0fe2 0x31dc47a87b7102a))) (q (q (w 0xcfc4b388148db7 0x6ac60e47b78db6 0xdb433c8bdc929f 0x23ec2db899510d2) (w 0x16245288ae90c22 0x1ebc3cd864b0af2 0xbb44cd8717127a 0xed44ff88ab0936)) (q (w 0xf4c32686831206 0x18f442787f10742 0x133466e464d8c56 0x294447d8967892a) (w 0x1e6c32589958b12 0x18f4427899b127a 0x2442556c2ed0c56 0x1edc476864d071e))))) (q (q (q (q (w 0x1b6c19e833f102a 0x213a488c309112e 0x1b6c209833d132a 0x2c2658484b2932b) (w 0x213c4a789111065 0x20543db88ed020e 0x225c36d833d067e 0x3843ee49118612)) (q (w 0x49c09281b101b6 0x1ab44888b0900be 0x1e6c3d3893d0eb2 0xe8c1d289950c96) (w 0x237445d87ef155a 0x146431e833d109e 0x41c20987b70c56 0x1b6c19f881511da))) (q (q (w 0xf723eec309112e 0x23b432687f112ba 0xcf419f88150f6e 0xde418488970db6) (w 0x240c5fe87dd1156 0x1bbc48043098d06 0x16246d443098612 0xe44690464d8c5a)) (q (w 0x2a405881cc8db7 0x1ede54f844a8ddf 0xc2447a86db17b1 0x1f7636e88fa8613) (w 0x161c42784391195 0x177468844398b12 0x131c02f8d3e8fdf 0x24042e9816c9177)))) (q (q (q (w 0x220417386891156 0x27645ec48dd8612 0x1c4c46e896510d2 0x18bc262864b0f4e) (w 0xc244408c0718b6 0x117c22548dd882a 0x184c48186dd0be6 0x1a2448085d30c1a)) (q (w 0x1a1c46e884f0b3a 0x244636588ec91bb 0x2f624cac0e3035a 0x2374465859b143e) (w 0x282c48048dd91f6 0xb9c1aa4a9f8d12 0xa3c0b582c0955b 0x1e3a584ca5b0696))) (q (q (w 0x175c3dc82c30442 0x2f74045878e97bb 0x20cc43488ab0f72 0x22041ba837306d2) (w 0x22aa3c7c3630612 0x2e840b6883306ce 0x22043c789010ba6 0x9146be478f8612)) (q (w 0x30460348c1097bb 0x1e3e47d878f11b9 0x2ffa46ec1bd07bd 0x1a1c4814c1d86fe) (w 0x316a63bcc9f18b7 0x260262dcc770776 0x2a42d0861117e2 0x104c01a4bf18932)))))) (q (q (q (q (q (w 0x30bc0e6822b0932 0x2ebc5ec85a1072e 0xeec1e587610fe2 0x1a1c4818ac11776) (w 0x1e3c29f833718b6 0x368201ac3090a32 0xd8c5d7c2e703f6 0x297c53588ab10d2)) (q (w 0xc2444087f1004a 0x297e4658815066e 0x1c4c5b48c1d1155 0x1a2432589010f4e) (w 0x1e3c31a8c070af2 0x131c19b83091102 0x316c40a80351196 0x161c1588da0985f))) (q (q (w 0x18045dd83630563 0x370c30985b70b62 0xc2444080cb019e 0x1bbc4658815066e) (w 0x1d7a5ddcc2714be 0xf2c30084470b62 0x30bc6138bbb016e 0x1fc452f88330dde)) (q (w 0x131c19b878f0a32 0x316c40a80351196 0x3346e18da0898f 0x205419b86130ebf) (w 0xb9c3f88a491196 0xc2444083af1156 0x232c3af881494bf 0x22ac17387f11492)))) (q (q (q (w 0xd8c1848881075e 0xcdc26383df07c2 0x30943c78c5b006a 0xd462d878f14be) (w 0xd8c1ef83b71582 0x1d7e19b84c707c2 0x20cc0fd839310d1 0xb9c3af8c2f1b42)) (q (w 0xf841d783631156 0xc2444084c707be 0x316c40a83370f1e 0x2b3201ac0351196) (w 0x1ac4f944c7872e 0x17ec613841300ea 0x1fc43d883df1952 0xc243c7853f0a32))) (q (q (w 0x1d7e1a186871206 0x15e42d089291195 0x36d448a879d0ebe 0xdfc1ca88ab10d2) (w 0xc24440878f0c6a 0x1a244808035112e 0xf840e289fe8ebf 0x1fc41a1875f07b2)) (q (w 0x24423afc6871206 0x2054184888101c6 0x1e3c31a8ded034a 0xd444b83091102) (w 0x205426486891202 0x176404b49118ebe 0x26046a8892b13b6 0x15e446582790932))))) (q (q (q (q (w 0x1f846d48a97045e 0x2454025893d0f3a 0x6b45b48a290e12 0x22ac4c5883301c6) (w 0xf741d083b513fe 0x18d460387f11222 0xc2444082e50f1e 0x1a244808035112e)) (q (w 0x205426486871206 0x265441945d98ebe 0x205426485d9072e 0x18d434489010ebe) (w 0x220401a88970f1e 0xdc457f40358612 0x284c41985d98cce 0x1d7e1b183091102))) (q (q (w 0x2402488c34316bd 0x1d7e01a86890ebe 0x20cc4808ae510d1 0x22ac1b3836906ca) (w 0xd418488810ebe 0x1d7e3448dee806b 0x24ae50b86a512c9 0x1d7e3af837f17b1)) (q (w 0x26561ee83af0689 0xd9c2c48ddf0f41 0x22ac1738a9f1066 0xd442781f50ebe) (w 0xd618488810f1e 0x1d7e173836905f5 0x19a23c7c3af06b1 0x19a448049db86fe)))) (q (q (q (w 0x5a60b4834a942f 0x28a603a834304fd 0x167a52fc3951655 0xa3c1b0459f89a2) (w 0x2cae1098c6e953f 0xd125ddc3951889 0xed454d478f8f1e 0x2f6601a8de89537)) (q (w 0x27f601a89fd11e9 0x1b2a5bdc1c316f5 0x364444b88ed0986 0x2404365c6831206) (w 0x25741d883d906fe 0x18bc01a88f5034a 0x1fc4012883301c6 0x30961848881102a))) (q (q (w 0x291e3418a471205 0x291c48084ef13b5 0x291e01a88f5184a 0x1f5c4658a970fb9) (w 0x20cc5b489150f3a 0x301c2778669072e 0x18bc40a803511ea 0x291c45583091102)) (q (w 0x21a46da88fa8fbb 0x13c41c98915141a 0x2b744cd88330e2e 0xf7c44b88ed0742) (w 0x1a0c4818d9107c2 0x23d43f887dd1202 0xb9c3178815006a 0xc244408a471156))))))) (q (q (q (q (q (q (w 0x18bc3f886ca8fbb 0x70c41980e3034a 0x205401a88f50fba 0x252a365c3091102) (w 0x16846b58b7915a2 0x7ec6d088cb099a 0x27ec43482e711f6 0x23d4365890109de)) (q (w 0x20541848881006a 0x13bc36e8a471156 0xd447a86cb1202 0x379427788d68d97) (w 0x23d418488810d96 0x7b423846cb806a 0x27f450588691066 0x235c40a83091102))) (q (q (w 0x11c601a88f509de 0x1f7601a8b9311e9 0x1e743ee8de311f5 0x20546038471122a) (w 0x213c18488810c5e 0x20546038de088e3 0x235e18488810c5e 0x38c45580251065)) (q (w 0x1e9c38982f90ebe 0x23ec191858911ae 0x213c31788150fe2 0x1b2c2388de51202) (w 0xc24440803511ea 0x257c5bd88688647 0x18bc3f880251156 0x1b2c42783091102)))) (q (q (q (w 0x105a012c03511ea 0x7b444b8869075e 0x2da417c892d1156 0x2054012883301c6) (w 0x11c46f2884f0c5e 0x220401a88f50d96 0x963d387130612 0x235c528841312cd)) (q (w 0x1b2c01a88f5004a 0xdf445540258646 0xcdc42743239066 0x2f0a20bc89703da) (w 0x1fc4325857915d2 0x18bc01a88f5180e 0x112a365c3091102 0x23d4638852f0922))) (q (q (w 0x9cc03e48d7806a 0xffe23780d107fe 0x38c496841705f1 0x21c044883310d2) (w 0x183c2fd80b707fe 0x20543f884910c26 0x9418488810c5e 0x1edc01a88f50fae)) (q (w 0xf741b188d70a26 0x1b2a1ffc03511ea 0x25dc1ff89150f3a 0xffe01a88f50fae) (w 0x23ec43481fb0561 0x22042ea85dd082f 0x1b2e2db88150612 0x112c2e385cb082d))))) (q (q (q (q (w 0xd8c1ff85b70d96 0x1f5c1ee88cb12ee 0x23d440a83091102 0x15e46ae43ff806a) (w 0x172c30888fb10d2 0x295426185b70b8e 0x17cc63888ed0a3e 0x13bc2768de50896)) (q (w 0x23d440a83091102 0xf2444b4417806a 0x1e9c3568123020e 0x184426185790c96) (w 0x1a04071852511da 0x72c0e185fb1066 0x105c1ff81a512ba 0x18bc40a8c070fe2))) (q (q (w 0xd447a83091102 0x13c46bb86108793 0x2da432588330af2 0x1c5c49e89150f36) (w 0x225c47684c31336 0xeec4558d690936 0xe841e983b513fe 0x205460387f10792)) (q (w 0x9418488810c5e 0x18021e4c03511ea 0x2e8448043ff85b6 0x2a5c419868311f6) (w 0x24f448a879b16d2 0x35a444b899b0e2e 0xf246e544179156 0x29242a484168d97)))) (q (q (q (w 0x1fc447686cb129a 0xc24440862f180e 0x1f5c46583c91206 0xe8440a803511ea) (w 0x240c2388cf4882f 0x38c19144718792 0x1c4c38f892d002a 0xc24440862f102a)) (q (w 0x1b74480432386c6 0x1e9c54b868311f6 0x225c1ee81070646 0x105c4768471066e) (w 0x205460387d71196 0x9418488810c5e 0xf24481803511ea 0x23d42778cf48647))) (q (q (w 0x105e1e48903006a 0xc8c1ea8683142d 0x941e48903082e 0xc8e2098438804b) (w 0xf2633f899106b5 0x104e2df86331255 0x9401a832311e9 0x105e289852c8647)) (q (w 0x248c2a6854f1b5d 0x225a21cc03511ea 0x17cc0f689711362 0x2dfc2ce844b109e) (w 0x24046f286831206 0xc2444085790872 0xd447a84cf0392 0x17cc3064439804a)))))) (q (q (q (q (q (w 0x240c5bf844b0b8e 0x23d426781c90d06 0x232a238c025006a 0x11c421c859b097e) (w 0x10e647687dd1202 0x12fc26f899f1195 0x225c50a89b10d4a 0x2dfc22585f312e2)) (q (w 0x16fc34189030646 0x7ec0e489011bca 0x23d426783091102 0x23ec5ec8025006a) (w 0x2da184c43911da 0x133c20b8aeb17fa 0x23d401281c90fe2 0x963418903006a))) (q (q (w 0x172c52a8a991935 0x94276844b0be6 0x23d43f886831206 0x961848869006a) (w 0x21a401289fd1201 0x8e438e40258612 0x24f44cd87e4806b 0x192c26587da8613)) (q (w 0xbf448a879d0b42 0x15e4317837501c6 0x11c1d7832e8647 0x2b40528a41008a) (w 0x306a20bc7d3015e 0x1fa221cc7d30662 0x12dc25d813b0392 0x2aa2238c043008a)))) (q (q (q (w 0x1fd434187810776 0x15363e9800f0016 0x199427985c90ec9 0x2f6a279c54d09de) (w 0x1f1c3cc8ae10b06 0x301c31783370672 0x1f3c552878b004a 0x10e41dd8a0b031e)) (q (w 0x13cc3d586870f02 0x105c3e9800f0016 0x13e43b244178a9a 0x9d42a7822a8873) (w 0x11c457144f384fa 0x3c0058ae288e3 0x153e25f87e48a9b 0x9e2365c0e51705))) (q (q (w 0x1ede02380430b42 0x342c486840d04c9 0x17c55c440d80be 0x1f5e19f830a8fa7) (w 0x1f760be808f0ec9 0x20565d880bd04c9 0x12402184950859 0x1e645cf87c6885b)) (q (w 0x105c007833f067a 0x72419f8ca09067 0x21a62768764909f 0x38c3df84cf135d) (w 0x220606c8043008a 0xe40918dbf0249 0xe1c3ee40398fbe 0x1f7e1be86848fbb))))) (q (q (q (q (w 0x11ec3fc86830fe9 0x5f4049846d0fbe 0xa7c052800b06fa 0x26c223dc0af001e) (w 0x184a3efc1ed0b06 0x1f7c3e388978b3a 0x105c0248aa7004a 0x15e45438d969157)) (q (w 0x22ac3f681fb1362 0x12dc1c7846d0f9e 0x544299817702ea 0xdb420b80ad0922) (w 0x2c3418781136a 0x10c4e448ab801e 0x22ac3b248cb808e 0x238a455c47b0f96))) (q (q (w 0x1fd41cb866b19de 0x2b4052800b1156 0xe4c4c3447b88f6 0x11ee056847b0fba) (w 0xf740bb83b502a1 0x31aa3eec0ad0726 0x1a0c3c087dd0126 0x2b4052800f0016)) (q (w 0x5423eec47b088e 0x24c0be81750716 0x111c3ee87f50606 0x2b4052800b08f6) (w 0x11ee0e180ed0717 0x2b8c1d181070071 0x1e645a683090fca 0x1c4449e86cf08f6)))) (q (q (q (w 0xe3c3e7892d0e12 0xbb41cb87f50c56 0x18f4007800b136a 0x36428c8153082e) (w 0xdf41b181c30716 0x1a0c53987808073 0xe40e1800f0016 0xc2450987f48613)) (q (w 0x11ee01c898a8613 0x1f760e1803907b9 0x11b43ee86790c1d 0x54424884f502f2) (w 0xe40e180ad0eca 0x2c34187810612 0x11ee23d87f5001e 0x11ec0bc84470125))) (q (q (w 0x294005830902a2 0x24e01c81c3015a 0x1c4c41986f50f9d 0x192c3cd87a7127a) (w 0x1f6c3f282ed097e 0xf8424a8c79136a 0x29b42f98025076a 0x1e0464b83dd0b96)) (q (w 0xc0c3fa862b0d06 0x124023800f0016 0xe2c06c84170c7a 0x11ec04980390386) (w 0x24e2e3860a8073 0x315201cc4f10071 0x1fd2181cd970bee 0xe43d586891416)))))))) (q (q (q (q (q (q (q (w 0x1fc201cc00f0016 0x1240238c87177a 0xdc4354841705ca 0x2c00780390f16) (w 0x1b743f689fb0f96 0x1e62184c9b30f9e 0x1edc46587db152e 0x24543ce83090f8e)) (q (w 0x8ac172837112c6 0x26cc4fd87cf0f96 0xe43c584170c7a 0x1fb4316800b001e) (w 0x9e43e343098dba 0x2c29f85890456 0x15e40238043001e 0x12fc4cf87da8457))) (q (q (w 0x3c00587e515c6 0x1fe4343838b8fd2 0x174c692447b8612 0x192c2bc822b0fda) (w 0x24b448a879d08f6 0x1f3c44083710c5e 0x1fa44fd87cb1366 0x18f418487f90d0e)) (q (w 0x3c01c878b082e 0x15e4181422b8016 0x8aa181c00f0016 0xa742da422b8872) (w 0x17242f98bbb02da 0x3c00586870f02 0x1fa2184c22b015e 0x1992184c30909de)))) (q (q (q (w 0xc2411584398b92 0x258c0fd87028457 0x11c4325430985ca 0x59c49e879d1066) (w 0x18f4007800b0eda 0x8ac3fa862b082e 0x277c3e344718fca 0x10c05f8d1303be)) (q (w 0xc243e7862b008e 0x1e2c11587f506ee 0x105c005800f0072 0x29041da836088f7) (w 0x2bc05680a505da 0x1fd43418781082e 0x296007800b0456 0xc243e7847b08e2))) (q (q (w 0x16cc01287ed0606 0x1240238c970b8e 0x16dc3418781082e 0x1e2c11587f506ee) (w 0x2b6005800f0072 0x165c0128471017d 0x1fb4181827d014a 0x11c02187c719da)) (q (w 0x1fd400586830f02 0x2b414f85b70456 0x77c057800f0f96 0x1aa62ea876489eb) (w 0x2c27a825d0452 0x8a63e580ad001e 0x17543f6847119bd 0x8ac3fa85830eca))))) (q (q (q (q (w 0x2ef2238c7cb015a 0x1a0c3c08049008e 0x8ac3fa800f0016 0x94052847089eb) (w 0x1f2c056829f09ea 0x1f1a052c0af001e 0x10c11480a504ea 0x1aa43bd40a5808e)) (q (w 0xcf419f84f50a9a 0x8ac007800b014a 0x1f7a052c7cb015a 0x267c01287db0a9e) (w 0xc443e3834509ea 0x1fd41bb86890fd2 0x3c01c878b0456 0x2be20b87cf0016))) (q (q (w 0x9421685810fb5 0x9e41818aa70aa2 0x1e642a683230c96 0x11c02180af0686) (w 0x1a0c3c0863d0092 0x24b448a879d05ca 0xddc34487e91102 0x3c01c878b0f96)) (q (w 0x8ac3fa862b0016 0x2be05287cf082e 0x10c007800b09e5 0x269c2a64229808e) (w 0x13d401287df096e 0x1f3c05782290f8e 0x1143e58377014a 0xe43c584170086)))) (q (q (q (w 0x1a243f4800b001e 0x1d92022c22b0fea 0x11602285cb0bba 0x16fc325869d08f5) (w 0x105c31e87ed0606 0x2c34187810c56 0x29611587f5001e 0x15e42c0894b0fb5)) (q (w 0x8ac3fa86890fd2 0x8a60ef89b0815f 0x1d0c2ce82790f9e 0xa7e20b80470086) (w 0x10c61f884f0f7d 0x8ac3fa86890fd2 0x259c3ed4303882e 0x1f7c3e787e50606))) (q (q (w 0x124052829f0f8e 0xddc34487e9082e 0xe43c5822b0fea 0x94057800b001e) (w 0x1a241c540a5808a 0x29214fc22b0fea 0x1fc2052c29f09ea 0x1e042bc80af150e)) (q (w 0x3c00580450d06 0xbf2057c22b0fea 0x105c17283751102 0x2c00780390f16) (w 0x1fd434487e90c56 0xe841ec40398456 0xe344ad88330607 0x27843e387e5004a)))))) (q (q (q (q (q (w 0x1e9c38980390f9e 0x3c00580a513a6 0x1e6c49e8043008e 0x105c31e80af0c96) (w 0x8ac3fa862b053e 0x1f6c24a860e8647 0x189c2b18d8d0bd2 0x9411c87e50646)) (q (w 0x24fc02286890fd2 0x1f3c4f087c70f36 0x192c3d387130072 0xa7c20b863d015e) (w 0x274c11587f50c56 0x11c007800b014a 0x12443b240398086 0xe464b85f70c1e))) (q (q (w 0x1e040248047008a 0x1fa4007800b0d06 0xe611587f50d12 0x1f2a021c37913dd) (w 0x2d82022c5cb015a 0x17cc022860f0a3e 0x3c00586830f02 0x8ac3fa86890fd2)) (q (w 0x1fa401c88690072 0x2e11587f50d12 0x92007c4f90cc9 0x243c01240398b1e) (w 0x11e2ae8410808b 0x1802024c55d04b1 0x17dc01240a58aba 0x2be2b68024815b)))) (q (q (q (w 0x92115c56f0049 0x15dc01242598ae2 0x96e2ae825a853f 0x1d4212bc55d04ad) (w 0x165401243238aba 0x10462ae85a28717 0x9220bc5990049 0x15743d8442d8b2e)) (q (w 0x936126802488e3 0x9223dc5f10049 0x17e401244f38bfa 0x946128802489eb) (w 0x92123c2470049 0x92c012454d8ad6 0x94e12980248497 0x922a7c6d90049))) (q (q (w 0x29c401245518d5e 0x15b62ae8a508ad7 0x922b7c7910049 0x16440124571950e) (w 0x163e55380248aef 0x920afc15f0049 0x270401243198632 0x16564d680248b23)) (q (w 0x922cbc9310049 0x2e4401241938326 0x51e0a380248b33 0x312a2b9c5730049) (w 0x2fbc01245a38aba 0x63e0c780248be3 0x264a2fbca830049 0x2dc401245f98aba))))) (q (q (q (q (w 0x180665380248bfb 0x32f234ec9cd0049 0x341401246a98aba 0x1b6661680248d5f) (w 0x3502347c68f0049 0x326401247038aba 0x1d9660180248ea3 0x923bdcc830049)) (q (w 0x2fe40124791977a 0x9625c80248f33 0x2fc225cc55d09ed 0x15741ff44f78aba) (w 0x17ec1de868087ff 0x4600580108abb 0x1ec607183751259 0x1ede2d084991acd))) (q (q (w 0x20823dfc0e31729 0x352c410408d811a 0x16346cf47c7910e 0xd9417381ed0f97) (w 0x1f6e1b28bae8f9f 0x2d0402f8af50249 0x11f23eec6f70d5a 0xdac57c447d86e2)) (q (w 0x1fa625f89848fcb 0x11c205bc00b016d 0x2c2a444718016 0x1dde00587768a93) (w 0x29223f6c00b13fd 0x2c0af47f18016 0x1fd60058a5a82bf 0x29aa3fcc00b1139)))) (q (q (q (w 0x2c2cb48338016 0x213e005890a8b2f 0x32a2434c00b1831 0x2c0d148818016) (w 0x1abe00586ae8347 0x2b0a44ec00b16bd 0x2c1a548ab8016 0x232e00589788697)) (q (w 0x2c2246bc00b1b65 0x2c48848e38016 0x5a6005816891db 0x2622005c00b1921) (w 0x1ee41af48f5867e 0x2f401d435f8526 0x62448c80ab058e 0xb94603832114f6))) (q (q (w 0x18d461d403b8472 0x2406080812491f7 0x240e1da837f0791 0xf82485c1070029) (w 0x16dc0b6490f8672 0x248e19c8ac09223 0xf7a495c37119cd 0x1bc3f849318fe2)) (q (w 0xedc440494b8d3a 0x2576487894d87b2 0xcdc1738c1d114d 0x15e42bd857092f3) (w 0xcb40258b10930f 0x20ba196c24d008a 0x1ee469849899426 0x2da448b8a969323))))))) (q (q (q (q (q (q (w 0x84c10287aa9327 0x1e7456f864a933f 0x2ea24d6c915134f 0x26d647c89af815a) (w 0x2706173836705f5 0x4a409281ab136d 0x277e4f388f6939b 0x258c0ef8c8f11e5)) (q (w 0x1e9c38982e51362 0x2786603862f0c96 0x22040e283b70eed 0x1bc3f8877693f7) (w 0x12944fd813d0eef 0x4ea4fec343093e 0x354c3f249ff80de 0x285e23d860c941b))) (q (q (w 0x291e2bc8a418b92 0x231c4798b3f132d 0x291c2c08a498af6 0x17d405b4a4795e2) (w 0x16843068bf712da 0xc244794a5195e2 0x242252ac5b70b9a 0x291c4f08a5514a2)) (q (w 0x20bc1b889fd1126 0x2902523caf109fa 0x2bc45238a41885a 0x29465208af0948f) (w 0x15ec463899711e5 0x16845444a5b8b02 0x258c384893d0fc2 0xd0c03a899711e6)))) (q (q (q (w 0x296c4f0890905ca 0x291c1d08a5114aa 0x20bc1b889fd1126 0x21946f38af109fa) (w 0x2784251843893c3 0x17bc49a89c08873 0x5b4216882f114e 0x23cc0fd861309fe)) (q (w 0x112c547846508ba 0x18bc4f083e90872 0xdc44c4443990ca 0x11964af8965114e) (w 0x1bce31786f3122a 0x229c6798b3f02d9 0x1eec34582a10cea 0x256c19081890d42))) (q (q (w 0x1194384893d127e 0x1bcc13182e105be 0x1f9c46a85830472 0x7b447b862f180e) (w 0x1a2e17289df10ca 0x1bce1bf8d1f02d9 0x9a23ddc47b0b69 0x417085c50b12)) (q (w 0x52c4c787830566 0x13fc4178145124a 0x6143dd844b089a 0xd44140828701ae) (w 0xe9c32a823100a2 0x23544da82a1002a 0xb940f687e7116e 0x1c3c13d86a70e42))))) (q (q (q (q (w 0x1c344ef886506ca 0x23dc34586f3114e 0x66038709127a 0x277c21c884b1996) (w 0x224c172846511ee 0x23dc21c884b0c5e 0x2bc20a5c9df10ca 0xebc0b6866918da)) (q (w 0x9a64af88a706fe 0x160c57785f1118d 0x9ee425864b155e 0x212c2c185f115dd) (w 0x171644083de89ff 0xca2127c339049e 0x71404a45f18672 0x2f841ef803709f2))) (q (q (w 0x9943d5804b01e2 0x2f342f8822f049e 0x15bc3d540378672 0x36b41fd85ef08f6) (w 0x23cc113803707d2 0x212c48484ff19b6 0x279449c4037896e 0x1b9422681b31986)) (q (w 0x51407386bd131e 0xa1c4178a0d0282 0xd3c6a983970506 0xb9c1b2890f06a2) (w 0x229c44080b90caa 0xebc1db87f111f2 0x9ec01b83a10776 0x1a4c35389330f3a)))) (q (q (q (w 0x1c4438789150e42 0x7b40a582690e12 0x235408b84391096 0x301c17987e7116e) (w 0x277c43288f70c5e 0x1e7456f827a806f 0x18bc6038269122a 0x25e417e409584ba)) (q (w 0x38c43283710c5e 0xcdc60e414b9022 0xcb43f48a488367 0x2454367879d0c96) (w 0x20bc071814b0e22 0xcdc4748adf0016 0x18bc60380951096 0x11ea005c81110ca))) (q (q (w 0x1b743068af114b6 0x112a04ac5790ba6 0x29040a5caf11462 0x25604a88f30af6) (w 0xdc407189ad1259 0x301c04a8a0b105e 0x25644988110c5e 0x18bc661800108c9)) (q (w 0x212c0a5844705ca 0xdc0058893012a 0x647b89df10ca 0x2e3d58cd31bd5) (w 0x21f201bc42d04b1 0x647b80010db6 0xd8c1bb8a07105d 0x2bf469b40958002)))))) (q (q (q (q (q (w 0xbb430e8b74844f 0x9660888752849f 0xbf400e80d31a91 0x34e1b986331ba2) (w 0xa1c06b869b0291 0x1c24390834f06a2 0x1af434c86d701a6 0xdcc46a88b70fce)) (q (w 0x35e00088a70ca6 0x5262b883570bcd 0x8d411e877b1095 0x13645594269845e) (w 0x1f9c34c80d701a6 0x194c1b988d5116e 0x2722069c001114e 0x77c0f6884b00de))) (q (q (w 0x40c0c28caf156e 0x1f84117826901a6 0xc446038865063e 0x1a0c47c865b05ca) (w 0x34e05c88a70002 0x5d41e780c504fd 0x167441781c102f6 0x212c06c8157027e)) (q (w 0xbf41a881df11e6 0x1c8c6e8896312ca 0x137c0698717122a 0x21941b986330742) (w 0x194c3f682e50622 0x1a0c47c83b5114e 0x31d422540c58002 0x1364221844d0b3a)))) (q (q (q (w 0xa1c06a86630d3e 0x194c1a78351055a 0x1c8c46a88b70fce 0x77c4b188f30f5e) (w 0x212c3b781e703f2 0x1c5c48a82fd12ca 0x21941b982e50c66 0x24244c240d38002)) (q (w 0x18cc60389c3118e 0x164447c40d58002 0x309c16c888081af 0x9fc037854907be) (w 0x55e1a18a2904ee 0x2a3c2ea84fb0135 0x20bc2ce8c750896 0x55c06c881101c6))) (q (q (w 0x258c47982fd0b3a 0x2594425876f03be 0x21941b98717122a 0x229c17280010c66) (w 0x31ec474409b81a6 0xe43b240d39022 0x1a94062867c82af 0x55c4798aef0b7e)) (q (w 0x256c34188f9015a 0x18cc42581ed14a6 0xb94000886506e6 0x31604d87e1045e) (w 0x1dec0abc68311f1 0x28d20bdc22f0002 0x242456f82698686 0x16fc184427b8b3a))))) (q (q (q (q (w 0x9a4069432d86e6 0x9ec3258581118e 0x285448a879d0b3a 0xcb4479822f0c66) (w 0x26c3f080c502f6 0x9ee0008865180e 0x167413b834301a5 0x5ec19688f3045e)) (q (w 0x9ec0ef80010fc2 0x26e432809b018a 0x1a0c47c832d0b21 0x166c48440c58002) (w 0x15e432580c511e6 0x294c48a879d180e 0x34e00083730c66 0x24241fc8cff085d))) (q (q (w 0x1f7c132804b096e 0x1a9c0f685830472 0xdcc3198a530e1e 0x1a0c06b417b8002) (w 0xe84069800102f6 0x23ca069c8650136 0x26c1d080d3018a 0x17dc0a440c590ca)) (q (w 0x10b434188f9015a 0x432d88f3065a 0x212c432809b0742 0x1a0c000409b818a) (w 0x2b436c8d3a81a7 0x26c2ce80d311f2 0x167a06bc0c51096 0x212c56f814999fe)))) (q (q (q (w 0x242404d80d7018a 0x9ee1a188dc82f7 0x32ca217c2cf0a21 0x335434886b31522) (w 0x77c0fc81e705fa 0x26c43ac87130dce 0x101c3cd87a70f4a 0x167c46387e90b02)) (q (w 0x1f9c08b88e919fe 0xdcc3198c07116e 0x212c2ce82e50002 0x231c6a28a148873) (w 0x1e6c3d38b570e26 0x352221c8110002 0x3560008a1503be 0xc84232c55f0965))) (q (q (w 0x354384893d0eb2 0x18cc60384430c96 0x212c2ce82e50002 0x5ec21c8811020e) (w 0x2194062809b01ae 0x1b43d5409b91d2 0x1b619b859d17ba 0x303405b80670f55)) (q (w 0x2b045ee83cb00da 0x167404d8893066e 0x154c10488aa80cf 0x1b62ce85c718ea) (w 0x19e000806702ad 0xcdc56487f10d39 0x231c2bd80c5849a 0x16fc0fd82b11ab6))))))))) (q (q (q (q (q (q (q (q (w 0x21941b9806711e6 0x204404d88930002 0x3563fa8a9480cf 0x229c0718bfd105e) (w 0xdcc319895f05f2 0x63a06bc1ed0002 0x24543ce864b0b06 0x212c34188f901ae)) (q (w 0x18cc603886500ce 0x204404d88930002 0x8bc6b2406795be 0x5ee65a884a81af) (w 0x189c45380d70ac9 0x1e6c49f87a10ebe 0x18cc32587a70e26 0x5ea06bcc070002))) (q (q (w 0x242420380d703da 0x1604000837311d2 0x224c0338865118e 0x101c47440d78136) (w 0x224c19c80d682f7 0x66a06bc0670136 0x66e6b2867f0b46 0x16dc2df8cd911e5)) (q (w 0x1ac11243cb8002 0x23cc2cd89c31b1e 0x229c17383cb190e 0xeec65a884b0336) (w 0x21941b982f30672 0x26c44980670002 0x224a033ccff01ae 0x19e033809b031e)))) (q (q (q (w 0x55a035cc390f35 0x2202033c00100ce 0x23e4560809b97fa 0x21f419a80010d06) (w 0x1bc13f40d780ce 0x89631d88e88337 0x68a1e5c1570001 0x110e19f843981e6)) (q (w 0x21f4432833f0129 0x36ec2b8409580ce 0xcfc663830c89ff 0x17122afc06710fa) (w 0xbb4453459f8aba 0x17c61d083b512b6 0x298a27fc03909fd 0x12c453813905da))) (q (q (w 0x1bdc1ec826506f2 0x14dc2f88775096e 0xf2c31e823919be 0x2bbc19f80d71126) (w 0x42df806710fa 0x212c2af88f303e2 0xe2c207413990ca 0xf2c09c85908c3b)) (q (w 0x4cc21287908d17 0xc7c11780fd026e 0x229c0e282ed063a 0x1a2c1d083b50fda) (w 0x224c1e5863d0272 0x19c43e833f01ae 0xfa425b84aa8273 0x1e6c2a284df0c96))))) (q (q (q (q (w 0x1c5c49e81670a12 0x2bbc2df81f10272 0x2194425855f11e6 0x224c31e80010c56) (w 0x68a04ac09501ae 0x19c43e80950682 0xf640e287ec812b 0x71468b40d787c2)) (q (w 0xd061768dc48273 0x19c43e80f30129 0x10961c7896a812b 0x2b7a2afcd370619) (w 0xcf40d1468b812a 0x93c4ce88c68d37 0x22dc1878379114e 0x254408886511aa))) (q (q (w 0x1c8449e806710fa 0x93e3d386f70f36 0x1a760338cc710f9 0x224c42584ff049e) (w 0x86419e855e849f 0x157a352c06710fa 0x34dc1278331198e 0x157e352806710fa)) (q (w 0x157c325858309fd 0x18ac11286a51096 0x14dc0c744ff8002 0x68c47988651096) (w 0x19c43e8d370662 0x15ec0af88c68abf 0x224c31e864b152e 0x254408862b0abe)))) (q (q (q (w 0x23cc000868311f2 0x21f469b869a8abf 0x4c3d5469b80ce 0x28bc399841500c6) (w 0x13a427183e90e92 0x14242a28a7709be 0x1a6c4258aef03e2 0x23cc2af879d02ce)) (q (w 0x18ac46a88b709fe 0x34dc4328377012a 0x19c43e868311f2 0x13fe04a8adf0002) (w 0x157e18683cf061d 0x1a6e103833d0619 0x21944258537135d 0x1dea35ec8f30d16))) (q (q (w 0x251c6a346d7848e 0x224c1d082ed0c96 0x8c05c8ac107be 0x16844638079025e) (w 0x235445b827517c6 0x2044000862b10ca 0x15ec31c833d012a 0x1b9629a806710fa)) (q (w 0x224c1768c930c95 0x15ec29a86e5048a 0x229c32986d70c72 0x81c19e869b0e56) (w 0x21f4315868b0d7a 0x13fc006800100ce 0x10b45f1468b91e6 0xf2a34dc207048e)))))) (q (q (q (q (q (w 0x163c0ab468b8d16 0x1e94373841f080a 0xfa402f858d155e 0x155c4638ad51096) (w 0x18ac01c85510d36 0x83c04a88110002 0x1546112806710fa 0x243406c81ef0fb9)) (q (w 0x235445b8893049e 0x154425c868311f2 0x1bdc02f886506ee 0x20444638aaf0f4e) (w 0x13fc107899d15aa 0x1a2c112884b012a 0x19c43e80010c56 0x9ac589830c849f))) (q (q (w 0x1e9c356824f0662 0x1a0c47c805f155e 0x894408862b1096 0x267456a88c70002) (w 0x21f434584ff041e 0x83c642809500ce 0x19c43e84ff0d16 0x167468786a4849f)) (q (w 0x23cc2db806710fa 0x12e600088650b7e 0x443285bf19c5 0x13fe033887d049e) (w 0x1e94373817b083d 0x231c56a805f155e 0x13fc2ac899d07d2 0x8942db862b0b06)))) (q (q (q (w 0x443285bf11e6 0x204412784b91096 0x120c30944ff812a 0x2abc3d286e70846) (w 0x2b541f4858d00be 0xe466c8553118e 0x89425c884b09fe 0x93c2db85bf11e6)) (q (w 0x2044000862b10ca 0x1a744b54225812a 0x20bc1c7806710fa 0x93e033887d044a) (w 0x77c05f8167134d 0xe3c046863d0c56 0x254112882f020a 0x15ec00088650b7e))) (q (q (w 0x19c43e824f11e6 0x894417838f12d6 0x55c4d7806710fa 0xcc418640678002) (w 0x2ff406a83c8812b 0x896199830c81ab 0x96a127c5a11795 0xe4c56644b985b2)) (q (w 0x266c47444ff80ce 0xda41a787250e32 0x1fd41f0833d10fa 0x13fc408828105a6) (w 0x224c17680010ca6 0xe8403383931066 0x2143f6815689ff 0x13fc03383930576))))) (q (q (q (q (w 0x13fe033899f0002 0x167415e82d50c19 0xb7216ac2150bae 0xc741a7822f0502) (w 0x1546390893d05da 0xf743fa8bc10ab9 0x23e4033839309fe 0x1fbc47140d381a6)) (q (w 0x35e227fc0670726 0x22c69982bb052e 0x1ee41c987ab0426 0x2cac3d5468b80ce) (w 0xe4c3fa834b02d6 0x229c34580670f72 0x29d40ab40d381a6 0x9e20abc0670002))) (q (q (w 0x31f44c085a1056a 0x15ec54b8535118e 0x33c0638d0d11e6 0x732065c0670196) (w 0x164412d80cb0e16 0x1e7434188f9076a 0x24b438789151266 0xdec40886ef01c6)) (q (w 0xdd43198c0700ce 0x55c00080d3105e 0x19c1bd88ed1126 0xdec19b8bfe8197) (w 0x2a065c0cb00ce 0xdec065887d067a 0x1a141e5400b80ce 0x19c1bd800b0526)))) (q (q (q (w 0xafc15182788017 0x3162065c0c9019a 0x1d34686860d08ba 0x19c10a85d70b3a) (w 0x1c4c5b440cf8796 0xe343d3887d02af 0x118c46382c3152e 0x25b42258811091e)) (q (w 0x17cc06587ed016e 0x317430686130c72 0x34c41780670ae2 0x4315800b114e) (w 0x32e06788f30796 0x20444b68bfd016d 0xb0c1c6887d1326 0x229c069882f00ce))) (q (q (w 0x23cc000862b0016 0x16844638639019e 0xf2c3f680cb085a 0x736231849c82d7) (w 0x5aa151c38d1289 0x2dc2fd860f039a 0x21f44c9881112da 0x20bc03387ed0546)) (q (w 0x18ac00588a701a6 0x33c47983cb0002 0x1684463842d0c72 0x2ad4307416b8196) (w 0xafc38d80c90dc2 0x9d411783230fc2 0x1d1403788930742 0x264c4088343196a))))))) (q (q (q (q (q (q (w 0x2c45380d3105e 0xf2c4c380010c56 0x10b429a863900ce 0x168446380cf11e6) (w 0x2dba005c16b0196 0xe3419e82c3018e 0x19c0b5800b10fa 0x19c4cf80670fde)) (q (w 0x1164a580448017 0x2204124812d0dbd 0x3260378930818f 0x35a065c38d0615) (w 0x33e033838d067e 0xf843fa83b107b1 0x2a7c3fa40d386f6 0x346a096cd33036a))) (q (q (w 0x8343d5416b81f2 0x1a0447c41cd8442 0x17a425885030cee 0x24fc22489690742) (w 0x192c3cd893d0eb2 0x18c44748adf020e 0x8e431c857f0002 0x886408800b1096)) (q (w 0x2aa151c8f31126 0x33cc025877f0dee 0x3f433e85e9026a 0x8e42bf85f10642) (w 0x2204172800b1096 0x229c3af8adb17fa 0x18c45fe888114ea 0x2c42581f50002)))) (q (q (q (w 0x434188f900ce 0x1f5a055c4d10c72 0xa8c055887d071a 0x2ae47980671126) (w 0xc32151c09b1245 0xf2a15ac3351976 0x4fc4f742a38546 0x1a0c32f88f902c2)) (q (w 0x1c3c3498933163a 0x7d407182f90e22 0x69427f887d105e 0xdec1ec83dd0662) (w 0x2c4258001075e 0x2b7c3d0433580ce 0x212c2bf81f505ce 0x204419a88a70016))) (q (q (w 0xcc406542a38546 0x13fc1d78b768197 0xdd41b4882f114e 0x2ac065887d0546) (w 0x2ae47980670002 0xda44178991114d 0xa8e033800106ea 0xa8c19a8d4d114d)) (q (w 0x14d4000863110fa 0x2ac06c88f30c72 0xe3411343359022 0x2bca113c0670662) (w 0xf2c49183bb0256 0x4ae0558227066a 0x33cc13281891bad 0x24f449f86a70642))))) (q (q (q (q (w 0x1c3c34185b9058e 0x321c5308d290e12 0x7d417282a312a2 0x15fc00086310fce) (w 0x212c11c80d90c72 0x3cc11043358016 0x4ac449833510fa 0x192a055c0ab11e6)) (q (w 0x15fc00086311212 0x1e74095c00b1096 0x7d415182f9122a 0x23cc005884b180e) (w 0x2732110c0d90156 0x8e40fb805517f6 0x1ab437b88930fa6 0x1e6c3d38227127e))) (q (q (w 0x73c31c805f152e 0x34dc417881115aa 0x88443e80f701e6 0x18c446a88b701b2) (w 0x2c425857f0002 0x2ac46388f30a6a 0x12742f88a848443 0x1844516838d07ba)) (q (w 0x17a40ef8c2706ae 0x19c4498cf3121a 0x24fc49e822111e6 0x17c3d386f70f36) (w 0x2ac463800b1096 0x88403388110196 0x32e055800b0822 0x88611082b500cd)))) (q (q (q (w 0x8844498c6111d1 0x212c3cd893f0196 0x2ac46388f30016 0x204406788f88197) (w 0x18c40658a970d06 0x2ac46388f30002 0x18e409540cb8c72 0x243420c8b06819f)) (q (w 0x17a40bd85608257 0x59c58e85b70c1a 0x33c3cd879d127e 0x18e420880cb10fa) (w 0x14d4005884b0afe 0x2ae05588c711e6 0x32e03385d719b1 0x183a067c3e90ab1))) (q (q (w 0x15641f4841d0906 0x19c2eb85670bd2 0x1e6c49f84071212 0x231c3f487a50dce) (w 0x2c42585830196 0x190c000862b0156 0x1d9c34183f282f7 0x62c24586a1086e)) (q (w 0x1d642038c391456 0x190c31587e90f36 0x242400088d50fce 0x8dc05580cb118e) (w 0x19a110c00b1096 0x882113c0ab1502 0x89c1f4841d0132 0x1b9c203890902f6)))))) (q (q (q (q (q (w 0x32c46387e90f4a 0x2ac005884b0b06 0x73432180010c56 0x2e47480ab00ce) (w 0x19e060870505c5 0x227204cc6831369 0x26400040ab86f6 0x11e42b040018016)) (q (w 0x12bc468400b88ea 0x32e66c88c08133 0x20bdc4bf1455 0x12fc06541cd9726) (w 0x301c317864b11a2 0x72449140cb8b06 0x285400088e5111a 0x217c344868303da))) (q (q (w 0x32c2e985d711c2 0x202c26188d08197 0x1c4c3cd864b0196 0x160c005877f127e) (w 0x259a065c62f180e 0x132c4c2422199fe 0x8de19b8d9a844f 0x18bc11382211181)) (q (w 0x2da441442a3980e 0x199c0b683971142 0x434488e10ba6 0x6b441442b58546) (w 0x199c26f83970a36 0x1a2447086dd0ba6 0x11dc23982e38992 0xcd41518000866b)))) (q (q (q (w 0xa8e15a87110ed2 0x52446087e911a1 0xa8c405862f180e 0xa8e2ce82688293) (w 0x415182e31015 0x1da4110847708e6 0x2382151c1490f4a 0xa8c46042b58d06)) (q (w 0x2c2b48581045e 0x301c0a4879b127e 0x32c422847908ea 0x5261b889628197) (w 0x284400084bb11a1 0x24fc3cd862f0c96 0x32c46c857b0016 0x1fb41ef42a3980e))) (q (q (w 0xd0c0e4813905c7 0x36407188451016 0xcd61ba892d12aa 0x13c44898aeb0fd9) (w 0x1fe453a434b8386 0x25043af85b71142 0xeec11b884503ea 0xd2c4148335111a)) (q (w 0x150a11bc47908ea 0x8dc42f85bf03f6 0xa8c47086890002 0x59c3bf871311ca) (w 0x18bc32584b70ef2 0x301c005893f0f36 0x2e06588d90af6 0x2e00582a30569))))) (q (q (q (q (w 0x1fa2065ca110001 0x18211bc17b149a 0x8dc46842a38d66 0x11dc60383359182) (w 0x14d446c82210c5e 0x1a2447042218016 0x14d446c8cd90ba6 0xcd411080010016)) (q (w 0x2e23b8c070c5e 0x1d6423b84750131 0x255458f8cf28443 0xd2e5d383f0866b) (w 0x10841e5c6bf0c95 0xfce2c684cb00be 0x1e6a21bc4bf11a1 0x18bc603864b0442))) (q (q (w 0x2a3a110c58d086e 0x238446c8b991482 0x118e32586830b0e 0x118c3cd87590131) (w 0x2c23b8475180e 0x10dc11088450c5e 0x2642cb88e48133 0x211420a800b085a)) (q (w 0xdfc47640998442 0x1a1c0af88e48443 0x2ff43fa415f8196 0x13340004437952a) (w 0x70e0e1800088c7 0x2245c4ef0001 0x147400044cd899e 0x6fe0df8000899f)))) (q (q (q (w 0x2277c4f10001 0x13b4000448d891a 0x1246248800089db 0x2278c5130001) (w 0x148400044ff8a3e 0x125624a80008a27 0x224bc4970001 0x126c000451b8a4a)) (q (w 0x147629380008937 0x228fc5290001 0x148c00044d389a6 0x7260e480008a43) (w 0x20ddc1bb0001 0x72c00041b98372 0x71e0e380008397 0x2291c5330001))) (q (q (w 0x14b400045258a56 0x14a629780008a4f 0x1452000c5310001 0x146424e45158a32) (w 0x135628c84d4893b 0x3332280c5190a01 0x13445f045198cb6 0x14b62ce89c68a57)) (q (w 0x3582297c34718cd 0x18d46da448f891e 0x14ce19b83e08a63 0x292a2b4c6330ebd) (w 0xd0c09c45f1838a 0x197e2d082688273 0x1fa2345c57d1b0d 0x190c51546938c86)))))))) (q (q (q (q (q (q (w 0x1a9619c895c8d3b 0x11206ac3b501a9 0xd0c06340458686 0x14263188508818f) (w 0x1f4a0eac1e903a9 0x190c11b46bd8b0a 0x1afe31a8bf2846f 0x15c2209c1ed0825)) (q (w 0x191462446d78072 0x1aee32286ba8dcb 0x1842377c6451a8d 0x72c379c0b709ea) (w 0x1c162928523032a 0xe44385c48b0cd1 0x1d3631d8d568e57 0x230404c839110ed))) (q (q (w 0x21da0afcd2102be 0x1d6434e475f8db6 0x1dee24a86128ecf 0x190c23b84751759) (w 0x57c005875e8f07 0x1d7e34188e482bf 0x1eae0af88e10b1e 0x1eac3c1879b0d25)) (q (w 0x1eae0af88e10c56 0x18ac3c1879b152d 0x1eee31d815f11c2 0x57c470862b152d) (w 0x1d4442247d38c76 0x41c472805f111a 0x1b9c25a82b50842 0x1f4c3cd87a50eb2)))) (q (q (q (w 0x1eac46c85870f76 0x202c460840f0c76 0x12dc266846311a2 0x57c23b847508e6) (w 0x11dc23a8cc88f57 0x126c3f647d3897e 0x124427685248faf 0x1e0e3c1879a8fbb)) (q (w 0x57c4708b610ebd 0x1d7e3d587dd0896 0x159c1f48bb90839 0x132c2ab86390b02) (w 0x202c3ae822f048e 0xc3407c80f304ee 0x86423c847508e6 0x21da10cc09910ee))) (q (q (w 0x167410c8099067a 0x27c04e874c8433 0x10f421d84350142 0x11d423983f2813b) (w 0x27e0af88e10c56 0x192a050c15f0569 0x103c25f858f0f06 0x18ac05088e511a2)) (q (w 0x105404e815f11c2 0x230410c88450b1a 0x272c291421987ee 0x125421ac1c9083b) (w 0x23945a4888c8877 0x12d415a80fd020e 0x57c23b84750eb2 0x1e6c325443d8986))))) (q (q (q (q (w 0x10ec40584c3087a 0x86446c86310716 0x10f604e815f11c2 0x1fb2239c4c30c95) (w 0x4f41ef855780e2 0x3cc19f81c90e9b 0xad447284731016 0x14d42b0893f0f36)) (q (w 0x18c423c8475087a 0x57c470821911b2 0x72409b443d813a 0x12fc3e9864a88e7) (w 0x2364318843d1182 0x2740af88e10432 0x1d44446443d91a2 0x18c4325447991ca))) (q (q (w 0x11e23a8c15f11c2 0x1d6425a82b5020e 0x27c42287510f36 0x103c40588c10f76) (w 0x10f425b84cd08c6 0x57c23b847511a2 0x27604e821911b2 0x112c04fc4ed0a45)) (q (w 0x1d7c03980b7032a 0x36b421942b588c6 0x125423184f5056a 0x184215ac4950c22) (w 0x230424a82b508f6 0x16242c3857b108a 0x86446c809d0af2 0x2842b588e4813b)))) (q (q (q (w 0x26446084950016 0x2384344809d10ee 0x11ec36c400b82be 0x2661fd80111b5a) (w 0x27624b81cb0001 0x1592050c1bb016d 0x1fc20afc627062a 0x75c12b42198396)) (q (w 0xad6005893884af 0x2c1218ac00b136d 0x2c34c443d8016 0x11de005874888eb) (w 0x28a23cc00b15ed 0x2c35c40a38016 0x1a8600586a08d33 0x13aa35cc00b0df1))) (q (q (w 0x2c4c744eb8016 0x1be60058b528db3 0x2daa0d8c00b0361 0x2c36147498016) (w 0x1d460058bc68d87 0x2e5a3aec00b126d 0x2c614475f8016 0xf9e00583e68f07)) (q (w 0x3552377c00b0ddd 0x2c49247ab8016 0x1aae00586aa8f77 0x15a3e9c00b0fc9) (w 0x2c01d40578016 0x2e00589cc8077 0x11d205dc0bb0361 0x173461e47e58d2e)))))) (q (q (q (w 0x13b458645df8bbe 0x1fa607989f68fcf 0x1fe6031873308ed 0xf72405c20f0021) (w 0x33ac4df48118396 0x11ec049482989da 0x21b465288ae8127 0x38c23e8b691a9e)) (q (w 0x162450f88fe905f 0x2abc32588cf0af2 0x301c41789150f3a 0x16243d0482f8c5e) (w 0x1b740f682e711fe 0x13f443688af06c6 0x20dc5728a131316 0x582417ca23105e))) (w 0x19920b0c14301b6 0x3202419c48b1a06 0xe4444248458b92 0x20be2e9882f0cce)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,999917878492004448),(1,92365487022120),(2,846779546565206189),(3,837725059920863261),(4,3456776133339972999802994985281808532812906500),(5,381130873798179934302814576795383159128068),(7,16980476109),(8,1327236),(10,1396185707433091094),(12,10920940892388331929605),(17,2353017036080757964170407656497157),(18,129758144307302),(22,55012360503615404773580933),(26,31133308234809814777405465),(27,1071965574308085862),(28,15638241382),(29,28319894875150207070679122471971175489453024133124),(33,140200283381914),(34,100616656592998),(35,13423403111),(36,819747502366670951),(38,140203303501999),(39,13171497719174300844068),(40,94905362591999278646181930),(42,89464311009550906924777497),(43,32704913009209876605800956437195474138309761245190),(46,812120101421584147896101838865),(48,9740061028098951421956),(49,1459208065542299652),(50,7969822190145161535621),(51,1783452393560965153),(53,13909308950722971746326),(54,15772459177),(59,70126147119322284827148440),(60,900803498022609028),(61,900812294115631236),(62,900812294652502148),(64,13134604257418583777347),(70,103366307266588),(73,1058473471150522470),(74,100617461989524),(76,1044945627690377318),(77,17114079385),(78,999917878022119520),(79,972891882479943776),(80,95668317323360),(81,1823983139865886726),(82,1144045712696524903),(85,102816686645401),(86,17114718310),(87,130857454583910),(89,15237582625815017250869),(90,119309361127588),(91,11678236816),(93,29015916919841163728461830),(95,1603340847884836900),(98,110513200898150),(99,824251651548520601),(100,6789226070776395014281),(101,2072672),(103,129757741350981),(105,102816686645405),(106,17114300603),(107,140200350515353),(116,163418362088262686699541282820),(119,9297974253752878801020),(130,12282405021),(134,25234210844),(135,6288235307460345269194200354848786),(137,10604445847),(138,12215107735),(149,7261835529744121383076156460572708),(150,66497930688332160132423813),(151,109961968525449),(156,972870438513442961),(163,140203102175334),(164,11363649242107862163485),(165,2072810),(171,1950091077801451545),(175,886400735277397584968231051287),(176,703177749821822151431014260755),(179,3416421),(180,842268248879898773),(181,102816485318789),(182,16980476091),(189,12618104427804520800329),(192,1072082673599152034199323746312),(198,8701393906630612214259998047576086),(199,17114259558),(200,10805772439),(201,17114194022),(203,10403119255),(205,8560118005452407775377),(209,101167217844372),(215,84628386437713650757304337),(216,29015916919841163728519174),(217,139100771770537),(220,88521357598816),(221,10805829728),(223,88521223381088),(225,10805813344),(227,88520954880096),(228,10805780576),(229,10805715040),(230,16980418656),(234,1022569000003632902621381337123),(236,591806674035692040015297470604),(238,1031425481348817032),(240,15237474508084322050083),(256,2028404381750012634529708617285636),(264,99516875636776),(268,105015642693728),(271,125906430894253),(272,139100771655833),(274,824258248953856148),(275,13872483031964199755801),(276,6087893967067937169461),(277,130857454321766),(278,103366643867802),(283,522474187932753993),(287,10846928735012546469922),(288,10847144907794660253730),(291,92919941062758),(293,96218610196582),(294,100616656707686),(295,905324691513966745),(296,100616522457190),(297,100617059360870),(298,819750800968704162),(299,783718705347731559),(300,4381495706021814930979194659872912),(301,819750800901554279),(303,102262970482746),(308,1044945625811304601),(309,140200082071702),(311,126035018231867611210883122),(317,104464947323033),(322,1693418337855938585),(325,127558718136453),(332,129208187396292),(333,140203505000656),(335,130855172620390),(336,1396185707433091110),(337,14462427510968596635652),(344,267425577109543161499457191961),(345,742796666782169733297973993489),(346,3166831053069703132748883200831401373210902534),(360,100067035119783),(362,1031427680506323113),(369,140200081883280),(380,1387141674136010772),(385,12617973823),(388,32644797613770723289374765),(394,163424709612943488351884935172),(396,17114062950),(397,1396149973036613654),(401,100067035111527),(406,4612149944718035689517),(410,33249260523578037876727849),(416,124826203092717423957598263),(420,3547421),(421,247610979993596671374374518788),(427,15973810381),(430,7010609527555322265756),(431,103366643785891),(432,104466155389086),(449,102816485187621),(452,1139514622123278364),(453,15638012006),(480,842274297670394025),(484,1148522371202113692),(485,1481749156376412248),(499,30529029805961730265759748),(504,1459221259950268420),(505,35667591683584768331816985),(507,1876169),(511,1144045712696664167),(513,125357748953229),(516,179226167279687),(517,3813588059175486950821526881412918122066788356),(518,402911604142804331267225231345749936250896),(519,1638599),(520,1049464070926041191),(521,309516445619311716127276900393),(523,128106594902118),(526,1044953874765709408),(530,12148048029),(533,534852968530387177594783252633),(534,15637749862),(535,1648386740300103743),(538,1044953874765652064),(539,17114292381),(540,101167217844377),(541,1044953874295890016),(542,381130873798179934303072853734261856043012),(545,12148088985),(546,99517413531796),(548,11437445230550092947478),(549,1917132),(556,13134550210374026240036),(557,128452353245149422426816524),(561,14564270176),(562,846786654057158914216630214678),(563,15906676860),(565,36724304899071363026640867611106287761),(568,9408884417720124383335),(569,7969822186296669536352),(570,1783450743219552262),(571,1783483732595408962),(572,163424709428498565612926271492),(573,16040943718),(574,11363433064927097757716),(575,15906218108),(576,855785096552366232),(580,65139311441830143932997760618265313296),(581,16980353120),(582,114912724066400),(583,130857253314761),(584,14027432032),(585,130855642439825),(586,14027399264),(587,114912455172192),(589,14026940512),(590,941364485729419361),(592,124825317342716425280978979),(604,1076460377708183655),(606,84628386433217747979804692),(608,15237474523479364001817),(611,139099563597977),(614,14563876960),(615,122610379333728),(617,119310501748832),(618,119310434631777),(619,103367511427536988922372166),(629,32040076413534073833144348),(630,14832738400),(631,14832345184),(632,140202699120736),(633,140203773485158),(634,16040452198),(635,1144024817613283431),(639,122610379268192),(640,1135028615823720545),(643,8052879218775196961843489800429574),(644,1032479775680835256241600561188),(645,762603709034301523601597472788),(647,2576128491667288936085706539925510),(648,1648386740300103726),(649,122610378874976),(650,14966571105),(651,17047478430),(652,12080619637),(653,122609573568608),(654,121510599204960),(655,121510061940832),(656,122610110439520),(657,990910679237263456),(658,999920078052524128),(659,999920078052130912),(660,999920077515260000),(661,120959769190533),(662,125907236135081),(663,1135006072613347387),(664,1387164214527172653),(665,103366375317664),(667,3984960646214125461545),(674,13134568226422339960868),(676,12819325072),(677,10921215660898096848934),(678,131404995551334),(679,9408979017505581637734),(680,68626222966352060970809596250887249975),(683,1148528418717114505),(685,1044961021390069924),(686,17114579119),(687,105015508500628),(692,1387177408666705956),(693,140201692831846),(694,109962437927015),(695,1071967224515027046),(696,140203572133990),(697,1031425481080356966),(698,12617949337),(699,1062975419899781222),(709,89464237222574612355031048),(711,140203102093414),(712,17114316902),(713,1026932878649893001),(714,129757741351014),(715,140203303436390),(716,129205905178726),(719,1148539963522351257),(721,94019519832167),(723,11363649242107258019859),(727,1022575348745992497062811754541),(738,104465954095257),(748,1139514063911821341),(751,1144053409479696510),(752,1139536612960870563),(753,1067479017849200692),(754,1139541009932648492),(759,1603338098971279396),(760,936841641494454412),(763,140203504681062),(764,17046626407),(766,125905692598374),(767,1058449278136254627),(768,130857722781798),(778,309516445692932055387276156969),(780,13208400242012121243718),(782,15637995622),(788,12655015938598263078962),(806,13872483023717459632153),(815,110512261349529),(823,139102986281117),(834,140200350539946),(837,463926292795432998),(838,7221300425027028199148617258672164),(839,129208187142246),(840,14499438098204019703812),(841,1693417238478643273),(842,1825580282690812405835944039596036),(843,14647012050793696116740),(844,1765436344710070278),(845,99517145047142),(846,12618036868861905264713),(847,15089733908562725355524),(848,1841997538375368710),(849,1062952328544755875),(850,12617965721),(851,3481897),(852,57430913249740347497693287),(853,15053106174029839482925),(854,3547417),(855,125907571744870),(856,9777071615334374490116),(858,3252489),(859,126034501605920164077404172),(860,1769972933713297474),(861,302092432234885784307910385686),(862,89464311009554755215458329),(863,881506399096678750456002289700),(864,89464347821972611783745544),(865,38083487868848175575072774),(867,1135009372893569078),(869,11363649242107861999621),(871,3514649),(872,84628386370159656615223316),(873,1044935730609332360),(874,855787295844180131),(875,140203572109414),(876,262470491963644309505084358662),(877,2072757),(878,16980418780),(879,100617059377302),(880,3481959),(881,103366375415956),(882,302092432234885788156536700969),(883,3514697),(886,3252519),(887,6287802012729674287392267459231748),(889,1044949473363624038),(890,1387177408666705940),(891,3547433),(892,51509978324425546537373823031492870148),(893,14610298713230186733602),(894,1026909235994984544),(897,55011880640527521374502937),(898,8560280160880468738144),(899,1819481190579929104),(901,16980082784),(902,11437512782895236112425),(905,3547445),(906,138548935122972),(908,3449143),(910,3468379733113528696857),(911,3547447),(912,3383611),(913,3416379),(917,16980025440),(918,3187055),(920,3219781),(921,3252549),(924,218258830065735),(926,2393581851358646594441729036959752),(927,19275996696640531701773554442528407620),(928,3514711),(929,125906229469350),(930,104464947290257),(931,8560149538896874905736),(932,14610105065593773359110),(933,89464347790447414392070149),(934,77076990899197143323713684),(935,846776247090708628),(936,3434472662559315320280870737177137215617155076),(937,534850550051423522048869318800),(938,217895582757038166813528195080),(939,13872483031964065660969),(940,3383639),(941,31435871731112846156939289),(942,163424709428498568361369796612),(943,234970917024642749074449764047382063738605271225860102),(944,855785096552456355),(945,14462814860124271362078),(946,140203303157862),(947,15237474527328661594185),(948,3514721),(949,109962035494984),(951,11363757328498919055396),(952,3449189),(953,309521885859327508242703425577),(955,100616656593033),(957,129757942980704),(960,139648849444990),(961,262473817026188621641226010630),(962,125355198283876),(963,1765480330611736622),(965,89070911914012),(966,38085258972452033805811718),(967,56826413437436037103419544),(968,140201021456486),(969,15385134061507276718130),(970,10872717398),(971,100066430844982),(972,140201021481062),(975,3449209),(976,3837319117087701352484),(980,138549337817212),(981,484581366410975943123347069784183116185604),(983,3416445),(984,93091900318792670742028313),(986,13208332683068834390054),(987,905332389907341457),(988,102815948365981),(989,262470491963644302907209203716),(991,84628386437720248095547414),(993,108312365498509),(995,6715348961458999623708),(997,22065110055974098377670681),(999,2693490376279687766041),(1001,3501389870579092290673567386909221339546042372),(1002,886458763938104537795170590761),(1003,140201759858784),(1005,3726571098101277630489),(1006,122060287877216),(1007,31133086752279891898900521),(1008,1396149973036736550),(1010,163421989087109479419942584324),(1011,1053963821054165046),(1012,846776247359135897),(1014,17114325136),(1015,1941677),(1016,12819292304),(1018,11678261405),(1020,32039854976034099578814468),(1029,125906229436548),(1030,118759403888793),(1032,104466222293088),(1034,6003885431592851883164149974597649),(1044,76775349866224978018418784),(1045,128656551936028),(1047,9372085526052714389529),(1049,139654956302432),(1058,1144053409479630974),(1059,170428463505415),(1063,12148088997),(1072,93091568002678666652000276),(1076,12148031637),(1084,128657692524572),(1088,11678261401),(1095,1135035763789889564),(1099,129757741711529),(1102,103366643875993),(1105,1139541004564217900),(1113,9298077850286257127468),(1117,1967574488935790530401647559155737),(1121,130307496837164),(1125,15369412773),(1129,102816686727191),(1131,1067482316921069712),(1133,8560230603689764896913),(1135,61964385010237664757260421),(1139,9372080991117005791285),(1146,16980025497),(1149,107598382906348209667743789),(1152,84628054391807927929430024),(1153,140204712616092),(1155,10201342041),(1157,11437553330685313736729),(1160,16980074605),(1162,3416373),(1163,3088693),(1164,89464311135655545251635236),(1165,113945870734200160566083644),(1166,3449141),(1167,1396149973036736534),(1168,16980476085),(1169,140200014774425),(1171,1396180759362289671),(1172,13872419971122042691637),(1173,11363649242107526488084),(1174,11363716799950899027988),(1175,693323193438334336476836470792),(1177,3481957),(1181,8707894628271988703377),(1182,3383607),(1183,3383655),(1185,287235338559208272290812108841),(1186,104466222588073),(1187,3088695),(1188,56825896861039181792673924),(1190,846777897297649817),(1191,84628054184644544429211665),(1192,11363649243207575085076),(1193,819754649326493750),(1194,11363649245956488470569),(1195,8560118005452541993105),(1196,35062575407474142731378708),(1197,11437445230550093021225),(1199,11363716799401008930857),(1200,55617303037778584380014728),(1201,11363649245956354228269),(1202,93091568025196665124528169),(1204,886458763938104537794700689430),(1205,103366241058973),(1206,104464947339417),(1207,15237560108917600305202),(1208,17114710199),(1209,923341289315139741),(1210,8560077475255120322696),(1211,13423018073),(1213,886400735498763035597200613417),(1214,16980082797),(1215,108203177889075699699343401),(1217,1616857145197527128),(1222,828762948092846232),(1226,56826413437436036969136280),(1227,129757741654185),(1228,84628054328766330044620820),(1229,11437373172956055093273),(1230,15369576612),(1232,756693258352721960),(1233,1049448671051579432),(1234,106393699810843989130215456),(1236,990910678432129177),(1237,17047142519),(1240,3837319117087835594788),(1241,16980345013),(1244,3088681),(1245,6715371477258046119973),(1246,125907840041101),(1248,11363716799401008857117),(1250,125907571646628),(1253,15571067088),(1255,1400684363083743320),(1256,31435797948630255207292957),(1257,94568872706092),(1258,16980476077),(1259,7674606730970861240453),(1260,16980418733),(1261,16980345019),(1262,810737003905851444),(1265,1144053406190903422),(1267,2072749),(1268,9297996750854119858205),(1269,1044936279962443912),(1270,1135009364772757533),(1272,846777897163497635),(1273,574473093789347043043536076932),(1274,139102986346669),(1275,846776247359135892),(1276,777463219196379063835288641562),(1277,100616656658585),(1279,65288783422205408773849233),(1280,14966800539),(1281,139100838903866),(1282,98962556788788),(1284,12349341759),(1285,2072733),(1287,6383334648561112678428),(1289,16980074653),(1290,11363757329598632009764),(1291,129758144561254),(1292,855785096552505513),(1293,16980222140),(1294,17046683767),(1296,139646433239129),(1297,139646433173529),(1298,139648178307161),(1299,11437512780696078565398),(1302,842272647731773588),(1304,16980345037),(1305,1031427681110368419),(1307,11437841605045889982514),(1308,14351864145614343290884),(1309,103367511445551387431854150),(1310,1062977070777999509),(1311,8560194574892745932945),(1312,139103992881254),(1313,129757741654212),(1314,138546787393625),(1317,7674606730971398152332),(1319,84631596171194570847207444),(1321,93091568025197764837482537),(1323,1026913077574344741),(1324,2535588435190407518493646237638692),(1326,851283146124476444),(1327,139103590645933),(1330,138550679707702),(1331,3726638652645578285097),(1332,103365435719833),(1334,140203504828589),(1335,12752224289),(1338,140200283316384),(1339,107598678072269438676475945),(1340,1491063),(1341,11437445230550093045801),(1342,1026915276597567525),(1343,11437733491713040113714),(1349,15973613677),(1350,6936795525814294937752),(1351,15705350341),(1353,837755300986986549),(1355,13872483031964065538073),(1357,140203639267515),(1358,15973720269),(1360,1058450378654703789),(1361,65289410679062857581273236),(1365,1026915284315185189),(1366,94905178115550792137392154),(1367,13872483031963193122857),(1368,2580789),(1373,427431210436071989050428427702855988035605),(1374,93696104843578564000661529),(1375,103367511432038939214929945),(1376,140200082071712),(1378,108203214782563847118823462),(1379,93091568025196665124397081),(1381,14647012061241271173124),(1383,905311496300535948),(1385,109961364119641),(1387,1144024266716463193),(1388,900819991233503286),(1390,287228385538451353318900080665),(1393,89070643478617),(1395,842273747243368601),(1398,12215083159),(1400,16980459741),(1405,16980476138),(1407,16980484140),(1408,89464347758918368374235141),(1409,124825391170226766032961571),(1411,13208332683067693391913),(1413,1026915278812160037),(1414,128656552149046),(1415,101167352037528),(1418,71948197688366405637382416504971272200),(1419,881448370804924729788666847273),(1420,128656552132660),(1421,774649375430483991),(1422,13134568225872584024105),(1424,37178453918299658996064292),(1425,693303852728149318016837033992),(1426,1135006622973657132),(1427,139100570362016),(1428,6936804533563640979589),(1430,128656552034344),(1431,15237560108917600051250),(1432,124828306039557326075617339),(1433,89464347903035205851840537),(1434,103366375415972),(1435,107598678076773038303813667),(1436,1139541008322428956),(1437,139104126533676),(1438,1139541009933041716),(1439,16980484196),(1441,100617462030484),(1442,89464347776934416151093256),(1443,138554170245244),(1445,140200014946470),(1446,11437512782895235981337),(1447,94905178124558541550706714),(1448,89464348029139843910148101),(1450,103366375415968),(1451,124825391300854247319855129),(1452,1396215947962236935),(1453,84628054220671142089334792),(1454,71946574860353840919886549875855400968),(1457,107598678076774687773073476),(1458,906261573916629308199628251172),(1459,129758144364719),(1460,1387141124380139545),(1462,124826092412252982573097010),(1463,101167217877152),(1465,107599010100150317097525289),(1467,104465215783069),(1470,84628054184646193965113349),(1472,819750800968704165),(1474,8707854107422362206348),(1475,212947450041573385342862540804),(1476,17114194087),(1477,93696104699460626340290579),(1478,16980418748),(1479,16980418741),(1485,11400637341586013569074),(1486,124825944770731003712446486),(1489,22972247214591635689095172),(1490,16980082732),(1493,886400735498763035597200875593),(1496,292188911957437679612085977124),(1497,84628386370166254490329113),(1498,113945612425733335698653254),(1499,99136972084698533870510150),(1501,16980467885),(1503,100617462063268),(1506,125907571744937),(1508,14966767767),(1511,99517413482653),(1512,982944339723124794798035222532),(1513,10330847766002486419464),(1514,846818388839539144148914872342),(1515,103367511405016788070817814),(1519,113945612425733335698423846),(1522,1607849945942786136),(1523,292188912105083720036397023268),(1524,139102248345788),(1525,4381495701185263034733794614706308),(1526,107598382910851808959569961),(1530,15906676940),(1531,127558181527697),(1534,2089135),(1535,103366643876023),(1536,138550947840058),(1538,65288746528717261757423752),(1539,119),(1540,17114685623),(1541,1144013822497169534),(1542,8560190070743765426328),(1543,127557309145285),(1544,8560320675682312200325),(1545,1135006073687089211),(1546,1135001668191477813),(1547,8560118007651766435973),(1551,684603773108674584),(1552,1135006623242428540),(1553,2474746160557239868493734651248662),(1557,812120101421584147895967424520),(1560,6346382552037966684181),(1561,102816686727334),(1562,16980418765),(1563,139103993372860),(1564,15237474524030059462678),(1566,139653681873022),(1567,3800421132487614603289),(1568,107598235323386771469148165),(1569,65288783480757152201777297),(1571,824258248953725061),(1574,628940037776913478527738871934),(1575,1135011018268049436),(1576,128656552067116),(1577,12617996333166656675862),(1579,761192459732680849),(1583,2924855),(1585,119988322805682997972582406),(1586,125357748199465),(1588,12819316891),(1590,1067482317055295675),(1592,140203504943294),(1593,139103993299132),(1594,129208187396260),(1599,1396170314471628838),(1600,1144053409278304382),(1603,32644797613770723155132457),(1604,812120101274010199155186147398),(1605,139104127189044),(1606,11437512780695071825939),(1607,1139539913710534820),(1610,1135009366450610229),(1621,129757741424773),(1622,138548666441752),(1624,16912228438),(1625,54503702640835042062978554688285376516),(1626,140200014848153),(1627,138550545735732),(1628,1026922973514604573),(1631,1031427680371835013),(1632,13909376508015984435222),(1634,7379400247656378327068),(1637,2072813),(1638,16912908405),(1639,16913301621),(1640,101167217803285),(1643,32945885226412326380421124),(1644,15839568073),(1645,16980418761),(1646,1031443075883933894),(1647,13134644787066249257001),(1648,139101710614614),(1650,1139514622123343916),(1652,113945095817803035383988232),(1653,1144044612849598590),(1656,1139541011544211496),(1657,13208364209366676987945),(1659,4462635249165772413813401645719700),(1660,11437553339481406758953),(1661,125357748199527),(1662,139100838854708),(1663,1630311),(1664,1144053409479491710),(1667,8449455563656138006661),(1668,16980213948),(1669,10920801280799883427865),(1670,125908041441449),(1673,107598678076772488548032553),(1674,13208400242012188368963),(1676,7379517376986053009545),(1678,54405462240730509887217689),(1681,11363716799950764580883),(1683,918837689687769251),(1684,31133566376635756515336233),(1685,7010591510958125113494),(1686,812120101569158100485777981445),(1687,1135006622772535420),(1689,8117414164280642871429),(1690,1134975279509479447),(1692,128658431582413),(1694,89464348038143194538729480),(1697,11437373172956323569689),(1705,94905362591999278646140963),(1708,140204712640700),(1709,32644834507274264206811172),(1711,9371792767341615718526),(1713,8781681604567632257169),(1716,102266795630643),(1719,2393611566755329647034139805106201),(1721,139104127590444),(1722,16980344876),(1725,693322588901678085263855919124),(1727,103371385505016089722675270),(1728,93091568025197764837351449),(1729,138553766879285),(1730,127558718456013),(1732,89464348029142593159110664),(1733,104465887043750),(1734,13208332681419566948390),(1737,1031425481080340616),(1738,1031425481885687944),(1740,125907840303268),(1742,292188911957464723203170025494),(1743,31434764804860238193000473),(1744,30528070440149266311970841),(1745,13872483031964266979401),(1746,130870020457456594485321764),(1747,1697890048424574996),(1748,13872483031964267061273),(1749,1785032802502925514603269586100244),(1750,15705120965),(1752,8707921652069984215180),(1755,626454787822169823417742090264),(1756,990891434562527372),(1757,1941733),(1758,130857454608529),(1760,3969690554469543297902172675108387237037916164),(1763,1071986469458403503),(1764,139103522553884),(1766,15302295669),(1767,1148521271623278765),(1768,93094151118840774288384036),(1769,1026875694313054231),(1770,1022607385575324132527751610393),(1773,103366442295441),(1774,129757741490309),(1779,2072796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e62c185f90c95 0x212e261868311e1 0x2214457837911ad 0xddc3b984130ca6) (w 0x17d430785cb10da 0x6ec41b8c3d016e 0x1f7400084df09de 0x1f7624a809d0a4a)) (q (w 0x1bca42fc4ed1879 0x1254379c1cb0376 0x192c5578579119e 0x148a432cc070bf2) (w 0x23fc23184951052 0x2abc2bc8589119e 0x18ac4328a1d0c96 0x212e344884b0d06))) (q (q (w 0x1254291838b1051 0x134c1c584349053 0x1a244258819092a 0x219625f88f0886b) (w 0x18ac21a88cf155e 0x1a4c47844359356 0x10d43158877919e 0x223667f8cdc90fb)) (q (w 0x12dc43e8893892a 0x1a2421a862b0bf2 0x2286329877290fb 0x321c17d865d1735) (w 0x14d417281f506ea 0x3cc19f81368cbb 0x67c32e8885114f 0x427788370a2e)))) (q (q (q (w 0x12dc31584950a46 0x23fc43b88190392 0x26ac21a85f910fa 0x1a24425862b1136) (w 0x17e643288ce886b 0xf7c2918bf70fe1 0xce40e484950716 0x10d4344884b1032)) (q (w 0x145a43bc5f9096e 0xee428b487d8222 0xce40e487dd07be 0x1a24425881910ee) (w 0x16242fc84b7086a 0x287432545f991fe 0x18ac47f85890bf2 0x134c44988288bf3))) (q (q (w 0x29c12c47dd8392 0x126c28b800084b3 0x20a612c83df0fe2 0x1f7426681c90672) (w 0x1a24425881904ba 0xc322fcc5f9086a 0x15223eec0f31196 0x21de1f083d90396)) (q (w 0x16843bd489386f6 0x1b9c5db82748ef7 0x1a4c34587a5045e 0x22ae31684bf080e) (w 0xdf445bc1c307b9 0xb7c17083149183 0x1af402a86c103de 0x2463c23900be))))) (q (q (q (q (w 0x125421848d18936 0x23560fd8a148863 0x235e0dd81cb016d 0xb0246cc12f07c1) (w 0x2b430741d983b2 0xe843f6895b0936 0x23762fd80b68583 0x23860a181450f75)) (q (w 0x14ce3f881cb0a65 0x1bba471c2390d15 0x16844e548e58172 0x1362d0804c91d3) (w 0x17da06ac37901a9 0x18442f3849b0fda 0x15c62b880ad06ae 0x23b60da83b307b9))) (q (q (w 0x2ffa0cdc19b016d 0x2ed2479c33106f2 0x23de2c08693080e 0x199247cc1fb1361) (w 0x3ac3c049098916 0x8400f82f881d7 0x243627788368043 0x358a487c4431449)) (q (w 0x90c63a8079014a 0x1d0c2ce8d95178a 0xc7a121c69b067a 0x41c49e86ad149e) (w 0x192c478879b0f4e 0xbb412188ff0af6 0x3641bc88af0c56 0x243c19e8d5f060a)))) (q (q (q (w 0x26ac44d84431032 0x68c07c87810d36 0xe4448241a3867a 0x68e19e8d5f0346) (w 0x89407c898d0f01 0x302c0d183330886 0x118c42f85228347 0x1a6e6038a268487)) (q (w 0x226a0fbc1f71601 0x30f225ec8f1097a 0x4b43c0490f89f6 0xdec62687f50762) (w 0x2da096c90f0f72 0xb0c147846101a2 0x1e0401988df004e 0x1ee40478179029a))) (q (q (w 0x243c0968169187a 0x172c6d8412d86f6 0x4b43c0808b06f6 0x173c15e412d8f72) (w 0x4f20b4c29706f6 0x1d7413242979102 0x58c0708121034e 0x69c3ae412182ca)) (q (w 0x2c23c80db024e 0x4b441b400b8462 0xda41ba88e7115e 0x93461942318cb6) (w 0x16fc15845cf866e 0x182433247f583f6 0x48c05d812491bf 0xcdc29983d88177)))))) (q (q (q (q (q (w 0x239e0e483de8a67 0x207c6668a531039 0xd8c1bc837b06fe 0x12e64f584b8921f) (w 0x33c2489c60d00ea 0x131c41149259436 0x12c2263c83f100a 0xcf43fe43138626)) (q (w 0x2cf43334931867e 0x24de234844a926b 0xd0c216824b04ed 0x12c608484b09273) (w 0x1c542458b390cc9 0x208a4a0c53f0d0e 0x297c4ed881d12be 0x257624a860a9297))) (q (q (w 0xd8c4b3c70b0e29 0x1e9c389883112aa 0x25063438941021a 0x25e6269849519b9) (w 0x1a0c41a848b1295 0x4343d387130c5e 0x9dc2ce88309297 0xbec40e81df0a62)) (q (w 0xa841b18395045e 0x8841a184c707c2 0x18bc08b86870392 0x1c4c3cd893d05ca) (w 0x250440d810d0f4e 0x134c55144c78e2a 0xcfc0e483e09283 0x207c38a86870722)))) (q (q (q (w 0xe1438544c7898e 0x24f400a88230d0e 0x1fec083810d0f36 0x6c40934385898e) (w 0x342c02f82df05c2 0xe161c287149303 0x20744c2c37b07b9 0x33144e2883112c6)) (q (w 0x5441181a51872 0x206c0ef83a105ca 0x37434886eb0482 0x39417b882503a2) (w 0xeac1d487c10176 0x1a6c3d387130d5a 0x4343cd893d123e 0x41c2618385103e))) (q (q (w 0x261e34384c70ff6 0x258c40e837b12cd 0x16c41389c51062 0x208c40d8987024e) (w 0x1d440ef82e5002a 0x1ab405d80e505ee 0xea431786870986 0xeac3d38713104a)) (q (w 0x1a6c0e887c1123e 0x1e6c49e8385103e 0x131c3fd8107021a 0x299c4a588308ea3) (w 0xea405d82f70ea2 0x1e6c49e891f0756 0x130c08687a70d5a 0x1fec34387c1020e))))) (q (q (q (q (w 0x1d461c2881f098e 0x16409381a507b5 0xc4412e875d068a 0xe8434d86ad104a) (w 0xd8c3cd893d123e 0x1e9c389862f05f6 0x207c17287fb021a 0xd8c1d08a6e87b7)) (q (w 0xb94389862f05f6 0x207c48f87a70ea2 0xe14086879b127a 0x252e26387fb020e) (w 0x259e13c8975141d 0x259c30182710579 0xdcc40e828f05ba 0x6ec05b870b106a))) (q (q (w 0x12c1ee881107b2 0xf6c40d894b024e 0x3943a882fb06c6 0xea411780bb01ba) (w 0x247c34d83a10756 0xe1440f862f05ca 0x1c4c35680151046 0x4343cd87a7127a)) (q (w 0x131c3fd81070986 0x14a200ac6870f82 0x152405dc49b0a2e 0x13bc0e183dd11da) (w 0x149c500817684e3 0xe1627784cd01da 0x22b21d4cc6902ed 0x1a1c1388a030d06)))) (q (q (q (w 0x10921d5c3630ce2 0x124429443db805e 0x5dc4b58a0119ee 0x109627781c301ee) (w 0xf6c2128bcf0021 0xf6e27781c31b72 0x70c5bb84ef0751 0x27741b487a88753)) (q (w 0x20041b48816884b 0x10941028d26898f 0x19bc1f083451a66 0x9c41c283db09de) (w 0xd8c0e183110ce2 0x25ca3a8c3ab0d0e 0xea42128751040a 0x19bc69983e1068a))) (q (q (w 0x70c1c283ab09de 0xc44338827107b6 0x304a1c2c68706c6 0x13bc1ed83850cd2) (w 0x1a1c1b182710756 0x125429143858ce2 0x35d21d5c4630753 0x16343d044258916)) (q (w 0x125c291466f83da 0x125e24b80b68ea3 0x6e60e381b9016d 0x322336c48b0cd9) (w 0x204619d8275018e 0x3c4476c6870f01 0x1e5607887949297 0x2da476ccb511d9))))))) (q (q (q (q (q (q (w 0x259e08883250e8a 0x252c47680690266 0x32d419d8249048a 0x9244b34245818e) (w 0x91440842499022 0x1d4269813a848b 0x31c19d80c89023 0x1f4e6a987d28193)) (q (w 0x32409d82450999 0x31e06382490676 0xcec36f88810265 0x4ce34384cc8193) (w 0xca43f883d100ca 0xcec65a88cf0d4a 0x916063806584da 0xc04059c0b30e11))) (q (q (w 0xd94099813901b2 0x8143b0885d0fe2 0x227c17382450ed6 0x9b40ef833b1866) (w 0x232429a862f018e 0x21d40228cb5119e 0x4ce0638209040e 0x31c09980650ed5)) (q (w 0x724266813c80cb 0x91632c8c228267 0x9261f585c10e7d 0x11dc35a80610e79) (w 0x24cc3934061880e 0xa1c2dd834f11f6 0x91412480610cae 0x275c457848305ce)))) (q (q (q (w 0xe843f883af0172 0x97435283df06c6 0x15e431c833b022e 0x85c6e6802f0026) (w 0x101c109886d117e 0x31c10d88ff0a6a 0x23c44fd8045196a 0x131407e8cb50d0e)) (q (w 0x4c34388848027 0xcc0648cb50266 0x194063833b042e 0x11623585228027) (w 0x72447388d10fe1 0x7242668c050a2e 0x186338833b0d0e 0x30ca109ccb511e1))) (q (q (w 0x85e063826d0676 0x22bc10dc2e70f41 0x22143528363042e 0x31c0ef8207196a) (w 0x84e10984bf0af2 0x19fc1ef85150391 0xc9c08883bb0676 0x18410987810776)) (q (w 0x31c136833b0026 0x27aa009c5a100ca 0xc943a240618676 0x32408880b704fa) (w 0x31c19d80110066 0x4e00980610da6 0x1fc4030c49b0a45 0x4e3bb801280cb))))) (q (q (q (q (w 0x802063c069182d 0x3266c687b50a7a 0x342088c0cb11dd 0x71c09d42138936) (w 0x18941a9413b80de 0x50436c4217869a 0x134c2184245828a 0x1ae43b1424980ea)) (q (w 0x1140b7852284db 0x71c03780d1027a 0x8741058010808b 0x71e207829e82df) (w 0xc963b280ad0716 0x922193ca6d0895 0x28fc3f842498b42 0x16c46d6433b866e))) (q (q (w 0x12543bd86110852 0x70c1cf434d8b42 0xffa1a9c3df07b2 0x126c30886130b62) (w 0x72c1ef43ff8b3a 0x10c405083de8863 0x10c60c8832a8143 0x2b02235c4f70fe1)) (q (w 0x115433144f78862 0x1ad617687d288ab 0x23421a6c4630699 0x235c05087ed0cf2) (w 0x13bc29346d38bf6 0x11ca36cc1bf099a 0x14542454473899a 0x17dc279867b0342)))) (q (q (q (w 0x1c9e0d085148bef 0x274a39eca0b1039 0x8e434d473f81f2 0x1d9617688588ec7) (w 0x13bc3b5c68910d5 0x284c43544fd89fa 0x35443647778d06 0x223435740d58eee)) (q (w 0x21a2357c49508c6 0x213c18680f3131a 0x8466b43338666 0x1afc34682e905d6) (w 0x30d462842eb85f6 0x154c0368a8e8d7f 0xb3411f406d8b3a 0x1a442b085650dd6))) (q (q (w 0x8bc562824c8acb 0x33642ea8c508eef 0x3c62847d38532 0x25c42f9800f95fe) (w 0x218c47b885c911b 0x164446b84ed0756 0x217411b886291a3 0x16442ea862f19b2)) (q (w 0x219c1dd867f0a06 0x14d42f488d091db 0x301c2c88bfd12e2 0x14a2468c3bb0c5e) (w 0x23b247dc55d11ae 0x3024628868911a2 0x3562446c88d10d6 0x1a0c43648d186fe)))))) (q (q (q (q (q (w 0x70c27783aa91db 0x259e44688ec9297 0x25c643586870849 0x2236446886d12ce) (w 0xf7a4b3c1c90755 0x105c19d49738862 0xe445aa433b849a 0x1a1c34188d710d6)) (q (w 0x21541dd886d076e 0x44c36f4417911a 0x25ca36fc0a10162 0x105c44688550662) (w 0x75c39f4973822e 0x223442a86e3166a 0x4cc01489d292eb 0x3cc04a81d70d12))) (q (q (w 0x21ac19889730ffe 0x223442a89750722 0x223442a84171b16 0x22361c886e2882f) (w 0x25ea4b9c58d1665 0x260c4bac63d0b06 0x18324bdc63d0b06 0x11c43a2896d11ba)) (q (w 0x237621b885888e3 0x1254247809318a1 0x160c433885d015a 0x24e2bc85890b1a) (w 0x992177c2ef1715 0x315a00bc017003a 0xe843f6891f01fa 0x9ee20b885704f6)))) (q (q (q (w 0x2372247c4f505b9 0xe841ee44f59826 0x13bc0bb813f06a2 0x12c443148dd8386) (w 0x45c36c80e90a06 0x215c31e885b0f92 0xd4a4c1c153082e 0x1e8400e8983068a)) (q (w 0xbcc32d88390126 0x1a2420b885705ca 0x902049c759086e 0x266c260869b0596) (w 0x218c49e82e5020e 0x39406e86910dd6 0x24c12e827b0ffe 0x105c42b885b0f92))) (q (q (w 0x1a244a5885d01b2 0x41c3ff4093927a 0x247c07e847310c6 0x105c42b83a1079e) (w 0x14f46c6886281bb 0x37404985910476 0x24f4390893f11ba 0x36420b885705ca)) (q (w 0x194c344894b10ba 0x51a049c43710b2 0x160443385910fae 0x24c3cd864b0b0e) (w 0x18f4344894b10ba 0x24e20b88570c56 0x1ffa06ec3a10b21 0x215c26688630982))))) (q (q (q (q (w 0x10b42cb4241882e 0xb2e25f886284f7 0xbcc1ba84f51039 0x71406843538cb6) (w 0x149c281869c89eb 0xb2c34484cd0392 0x1a4c3cd875910c6 0x23b22cbc62b10c6)) (q (w 0x105420785970b1e 0x1a24266459790d6 0x1f5e28182368dd7 0x2e240dc8061016d) (w 0x20e44718319064a 0x105c42b84cd101a 0x219c435868910c6 0x21ac47688550b2e))) (q (q (w 0x20741c2886c80c3 0x105c42b837506a6 0x1ac465941b990d6 0x1e6440e840701be) (w 0x133425583e90126 0x1054207811710b6 0x299c41c87a50dce 0x7ac496801d01b2)) (q (w 0x1c4c17d868310da 0x18ac32581b90f4e 0x18417282cb0b0e 0x218c435859710ce) (w 0x1f2420b88570c7a 0x766ba886b0d12 0x19f2030caff0cd5 0x1b7443541b98e4e)))) (q (q (q (w 0x18bc6c043198d06 0xe161b18ce50712 0x3662138c37d04e1 0xe265478c511196) (w 0x89c2cbc4c10f35 0x18bc431840f0b1e 0x105431e838910aa 0x105c42b801d0ffe)) (q (w 0xe2418c886c8713 0x1c4c5b4873c8633 0x219c3168a970f4e 0x215c00e87ff0c7a) (w 0x26cc42a4389882e 0x19a21c4c3190712 0x1c4c1c48859070a 0x219c3168a970f4e))) (q (q (w 0x743ff863d0632 0x2a1c2c41710ae 0x1c3419081b101c2 0x1e6c49e82ed169a) (w 0x1e9c3568127024a 0x27c439f830a8017 0x21621c4c839067a 0xb94176885501aa)) (q (w 0x1ac640e841710ae 0x299a393c4bb10c5 0x1a244a5473d86c6 0x7442e8a0b10d6) (w 0x35467b44fd89fa 0x13bc25583f5061e 0x21540e1846301ee 0x15ec5f285ee81ab)))))))) (q (q (q (q (q (q (q (w 0x1cfe24a800087eb 0x18c00f801b0251 0x16ae2d58b6c803f 0x125437988e90755) (w 0x161c2c4885d1072 0x25c2406c5790af6 0x153c35f48cb8d06 0x16342c088671072)) (q (w 0x31422a7c86d0b0e 0x22aa2fbc4f90bee 0xd0c10087bb090a 0x101c41c81d11476) (w 0x216c3e480570192 0x77c20b88570c7a 0x31442d285f710c6 0x1ffc00e848b09f2))) (q (q (w 0x24b407180e701be 0x1d6449f87130dce 0x1e6c3d387a5127a 0x20742a7864b0f42) (w 0xb94317863d1416 0x232c436841710ae 0x1dac073c85d0596 0x18bc3eb867a8403)) (q (w 0x13b462885f310c6 0x232c436885d0402 0x24c61887fe8403 0x232c4368201003a) (w 0x1c4c49680e710d6 0xb2c2c0864b0f4e 0x215c317863d10ba 0x13542554093882e)))) (q (q (q (w 0x2aac3d0420187d2 0x184420787990af2 0x16443f6849b028e 0x105c42b82e50d12) (w 0x24c056885d0596 0x232c43680e710d6 0xfe42cd87d28127 0x18bc31e865c81cf)) (q (w 0x51c1a68838828f 0x219c20b885719fe 0x1a244a5881d01ce 0x15c20a3c09310d6) (w 0x21ac34481470716 0x232c436809301ce 0x18321a6caff028f 0x1c9c533454f8b42))) (q (q (w 0x3c2f9854f1072 0x105c42b8425069a 0x51c04980e710ce 0x125a007c8cb10da) (w 0x235c293852309e2 0x3cc03882968127 0x1d944cd40e7867e 0x105c42b83a1076a)) (q (w 0xa5e3448462828f 0x21ac1a6c3911749 0x3c42a8297092f 0x21541a6876a852f) (w 0x2df421e45f7801e 0xc4e1898320887b 0x197638e893d0eb2 0x20e432582390f36))))) (q (q (q (q (w 0x18f4026856b101a 0x215c08384c3092a 0x140c28b862d082e 0xeac29281bb11ae) (w 0x1abc4338863092a 0x112428183128ad7 0x51c2c886810472 0x1e6c2f9893d0eb2)) (q (w 0x20e4341864b10da 0x23a4435880d18a2 0x18b42b5848b09da 0x1abc261810710ce) (w 0x105c42b863d10c6 0x125414b800f10aa 0x1aec43343138bee 0xbb4329859b0716))) (q (q (w 0x18ac42c88390876 0x21ac1bc894101fa 0x23d42ba81c908e6 0xc4c3ff833f01e6) (w 0x105c42b82970bee 0x214bc00f10aa 0x13340e484731792 0xc4e20b833f01e6)) (q (w 0x1a0c628829b10d9 0x21545c7886b09da 0x171c5b3443b801e 0x10ec291831911ae) (w 0x64a21dc29710ba 0x1e6c43185170982 0x219c316885d152e 0x235c20b88570c7a)))) (q (q (q (w 0x64e18987ff0376 0x13040a3c1470b21 0x21ac341886d10c6 0x24f40c985230916) (w 0x219c3168a970f36 0x1ffc42e863d0876 0x3c42a82970626 0x314a0c9c41710ae)) (q (w 0xb2c20b88570eb2 0x2a5a21dc8630a06 0xc641c28867199e 0xc6620b88570c7a) (w 0x2a5c436858f10cd 0x18f431586830d26 0x31ca1c2c41710ae 0xc641c2886b0722))) (q (q (w 0x218c083843b0f36 0x21740c984cf081e 0x215414b83130ffe 0x64e20b8857001e) (w 0x1a0c4368241028d 0x21ac1c2879b127a 0x1ffc20788630e56 0x217400788550626)) (q (w 0x15744764147852e 0x64c0a3800111ae 0x3c42a872b10d6 0x21b43f68c70828f) (w 0x1cac43584ff0d06 0x51c24d800f10aa 0x16442cb83848327 0x215c3f68863081e)))))) (q (q (q (q (q (w 0x1ffc476885d082e 0x1cac4358193003a 0x3c42a829710ba 0x124462881470936) (w 0x215424b8689028e 0x35440e400f801e 0x3c1b1836f06d2 0x51e19e830a803b)) (q (w 0xd9c6288a9b10b1 0x199c5058a1b103a 0xd8c385868710da 0x64e1a68855001e) (w 0xf220dcc1b90cf5 0x3c1b182f301aa 0x21ac00e8859076a 0x230440e40d58326))) (q (q (w 0xed406a885506ea 0x21ac00e8859001e 0x64c43588ed0326 0x974108874e803b) (w 0x21ac344801c81ab 0x11e44b9401d8326 0x56c187812703be 0x17c1b180d901c2)) (q (w 0x84458d81248423 0x1e9c37b86ad00be 0x1ffc315863d155e 0xb2c1ba88550aea) (w 0x3c1b1801d10ba 0x84642d841710ae 0x1ab41088b1b129d 0x215c31e8aaf0f4e)))) (q (q (q (w 0x7442e82cb082e 0xd8c2ba87ff0c56 0xe24007837510aa 0x3c1b1837510aa) (w 0x8440c9886a8423 0xe0c4b94211903a 0x18f4386823510b2 0x7442e841710ae)) (q (w 0x35441c84fd0ffe 0x3c1b1821101ee 0x49c06081b0846b 0x342c43181070302) (w 0x8d4344896b03be 0x24f435686f70d62 0x2abc02f879b0f4e 0x215407b80d51072))) (q (q (w 0x105c42b863d0f92 0x18ac0a9800f06c6 0x217427e87ff0596 0x9c200ec211003a) (w 0x7460a885906a6 0x1a24108886b001e 0x1a52007c19310d6 0x195c556834f030e)) (q (w 0x761738441050e 0x20ea06ac5030a51 0x64469541818a6e 0x6463438818830f) (w 0x64e128856f038d 0x8462dd85c10d71 0x1a7211ac63902f5 0x9063ac896f09b6))))) (q (q (q (q (w 0x22b2128cdc911f9 0x24aa14bc37b072a 0x2da465c42cb81c6 0x5600a882c8617) (w 0x35a189c395001d 0x250c00743198686 0xdee1bd800e86a7 0x24221c1c4f91461)) (q (w 0x347443743859916 0x93612685728713 0x21ea1e4cb27001d 0xe9c02844178986) (w 0x5fc629405185da 0xd0c473417f8306 0x10ee4f5825a8307 0x127446d80a9019a))) (q (q (w 0xd5e30883570883 0x76210ac215001d 0x3a0ecc0d107aa 0xe14441420d841a) (w 0x112631c8618870b 0x37346668c351631 0x22445338848892f 0x3a267c8eb10f6)) (q (w 0x101c02e44db8bae 0x13f61fc897680bb 0x13f627e8a4312ed 0x15ae24589f5001d) (w 0x203a2b7c3ab12ed 0x124c00745738c76 0x19f42f488f68927 0x203a2fbc3bb0a6a)))) (q (q (q (w 0x19fc0c78503046e 0x52a0c7c62b0776 0x52e0c788171812 0x1bca0c7c46b0675) (w 0xf6219dc4950716 0xeec27b446b8fe2 0x1ddc19444f7866e 0x186634380ca8653)) (q (w 0x1aa227bc4f71032 0x52c0c84197832e 0x20620a5c8090196 0x2bc406586871812) (w 0x241c6db41918cd2 0x32c0c8837f100a 0x64627b87fd0b12 0x52c0c88cdb1025))) (q (q (w 0x6461cd800e8297 0x20121cdc629095d 0x2ff446b44f785da 0x29d427b82c08c53) (w 0xe343f7862907ba 0x1a0c00786891032 0x1de438f816719be 0x1b6c40b8cf30efe)) (q (w 0x204c357897689ef 0x12b4407469589ee 0x1a5648386948d3b 0x22354c6db1959) (w 0x166c03b400985de 0x2022358c46300ef 0x1aa435886b9983e 0x1e6c49f8567080a))))))) (q (q (q (q (q (q (w 0x13dc40986950c96 0x18f436d88170c56 0x13de11c858304ba 0x18bc2c189070c95) (w 0x3a34ac63d0196 0x1ac64af86a993b2 0x9741a2837f07b1 0xb944ad83a10622)) (q (w 0x33cc40986b1100a 0x1e9c389879b127e 0x13dc400862f0d2a 0x12dc03b88088d2b) (w 0x192c4948813080a 0x1b843cd8cf30ace 0x32c34a871b127a 0x8e42c1825d0c7a))) (q (q (w 0x1a5627b88010c5e 0x5c074c2ef01d1 0x3c06987fa8d63 0x131c1b98375100a) (w 0x2004188825d068a 0x267435c40d3902e 0x159c34e87a103be 0x18f449e893f0642)) (q (w 0x200417282390b06 0x131e34a84f701a6 0x192c00785d709f9 0x131c384879b12ca) (w 0x18bc17285830c7a 0x13dc34a80d31002 0x204c0698334898f 0x13dc4008695098e)))) (q (q (q (w 0x24f4181895a81a7 0x43421b88a88607 0x1db43cd8b1d1096 0xda41ba86610606) (w 0x23aa181c2e506c6 0x133a21bc64b0986 0xc844968107023a 0x1e6c3d3893d0e26)) (q (w 0x97431e8311086e 0xbcc31582390b06 0xd14181833505ca 0x34c12e831105e6) (w 0x2d741638314823b 0x1bdc08d8119002e 0x15400c8b868607 0xc566e989688033))) (q (q (w 0x131e49e893f19e6 0x14d421b8dd50f35 0x8e42c1863d0c4e 0x13de08f8264899f) (w 0xb1c1d686530f25 0x1ca4081862b12b6 0x18f411c8c8d0d22 0x6ec0a743ad807a)) (q (w 0x97c1da89850086 0x7941d682ed12d6 0x47c133826503be 0x7dc42586890d06) (w 0x3c1c685830472 0x235a021c16719be 0xbb41ee825f1b9e 0x10c18d83210742))))) (q (q (q (q (w 0x212c34482390c7a 0x59c66f800f071a 0x1bdc3cd8437116a 0x1dfc3bc893f0e3e) (w 0x25ec4ba84c3082e 0x18ac2c1863d099e 0x229414986848087 0x3dc086836f15c6)) (q (w 0x2fc0ef830f01f2 0x337c425800f0cc2 0x130c20b81670f36 0x33cc4bd8779127e) (w 0xd8c31580d30a6a 0x18ac2c18436823f 0x24fc11c8314829f 0x53c3cd893d0b06))) (q (q (w 0x474021811f0c7a 0x186c325404381a6 0x18f408384c30642 0x24fc3cd877f0e3e) (w 0x94208fc8eb023b 0x1f5435683030da2 0x8e449e896919e6 0x5c0d7414f927e)) (q (w 0x1cdc39d86910d42 0xe545f4849c835f 0x3c59d80b90c26 0x1054463814f0822) (w 0x6416381af0812 0x41c081853d11fa 0x25d46798567007a 0x32343ea89691a2a)))) (q (q (q (w 0x24f449f86ad0dee 0x97431e879b0f4e 0x53e26482390b06 0x37340f2cb3f1241) (w 0x36a43268ccf03ef 0x53e2c1863d029e 0x192c316811f12fd 0x47e11c85830c7a)) (q (w 0x34c11c8583098d 0x16dc2ed835284a3 0x23ac31688ef1212 0x34c0a7811f0986) (w 0x10e128879b0086 0x24fc3d1897f0c95 0x160c31e86f10d4e 0x23bc0e68042823f))) (q (q (w 0x9460518706829f 0xbdc1f8845708a9 0x28e439a86e90406 0x266421180170d3e) (w 0x17c31580c10186 0x160c35e88c704a2 0xf437b86ad0472 0x2d6a060c2c70206)) (q (w 0x1a443508053002e 0x30420487370e76 0x6416381030d5a 0x160c11c86f7007a) (w 0x12dc03b89768183 0x14f420280c100ef 0x25d42b387d50c46 0x1b9c64689691a2a)))))) (q (q (q (q (q (w 0x1e9449e893f0f5e 0x18f43cd87a70f3a 0x14fc11c858304ba 0x30e069814f0086) (w 0x30c3258cff00ed 0x97431e814f0c56 0x273a03bc0430b06 0x130c08e896912fe)) (q (w 0x8e42c1863d020e 0x10c29f80c08187 0x1e94373879d0f5e 0x25d429e87d50c46) (w 0x13242b387a7191a 0x18f468a80c300ee 0x160c49e896901a6 0x3063cd893f0472))) (q (q (w 0xb1c081803d04a1 0x33e0678c2a823b 0x77c06088c3023a 0x102402f86bd118e) (w 0x14f400c82c7035e 0x159c3ea803d0206 0x32344b48d1512ea 0x24f449f86ad0dce)) (q (w 0x18f43cd87a70f4a 0x47c02182390b06 0x34c06180770992 0x230c06782508033) (w 0xf8c20f40c180be 0x77c06088c707ca 0x17c02a86bd058e 0x3362060c1030472)))) (q (q (q (w 0x14fc5c78875167a 0xc8406088ef0c5e 0x1c7c3738b5912b6 0x186c4bf877f0efa) (w 0x47c00c8da90d12 0x10c06180770992 0x160c31e831101a6 0x119c66c40198472)) (q (w 0x167c281817b119a 0x3334482833f11de 0x21d40bd887a8087 0x2cf46388cd90a06) (w 0x10c5c78885092e 0x10e316862f0c7a 0xe8402181f711f9 0x1df438f874112b6))) (q (q (w 0x18b44bf86870efe 0x18f4344864b0c36 0xf62021c0190b06 0xe8400c8391067e) (w 0x24f42c1893f0faa 0x23fa03bc0430f36 0x1e6c49f8cf30d0e 0x259400740c18086)) (q (w 0xf72061c363072a 0x1c4c00c80c30136 0x25d4313897f0f4e 0x24f42c187d50742) (w 0x24fc679807710fe 0x1de06080430f36 0x1dc04dc68911f9 0x10c3cd893f19e6))))) (q (q (q (q (w 0x33cc49a888280ef 0x306021879b127e 0x28cc5c68d070f51 0x1dc00c80c1067e) (w 0x21ea067c6890183 0x336443a40d380ae 0x1d641c88b3d01a6 0x33cc68a87a50dce)) (q (w 0x8e44b4803d0c7a 0x1e6c49f893d0b06 0x1da069c0770086 0x3364466411d88ce) (w 0x4744778057029f 0x1e94373875901a6 0x25a401e863d1a2a 0x24fc49e85830472))) (q (q (w 0x1a2403b80430f36 0x27640a740d3819e 0x43c02b86891186 0x5c00786910d8a) (w 0x34c496896505de 0x1d6408f8019022e 0x1e9437387a70e26 0xf44bf863d1a2a)) (q (w 0x8e42c1893d12d2 0x24fc4ba853d0c4e 0x15e03b80430f36 0x2204297828f1159) (w 0xbcc15e83dd037a 0x1f541d080190182 0x1e6c49e8583127e 0x175c02b83630086)))) (q (q (q (w 0x34e007868900ee 0x205408ec2c704a1 0x2e34069414f84c6 0x47c31e814f03be) (w 0x25a40c4803d12fe 0x24f42c187d50472 0x1dc021879b127e 0x33a03bc05706c6)) (q (w 0x15c03b836303da 0xdb44af80c0819f 0xf43d387130d86 0x1dc1b189690312) (w 0x25fc31e881500ae 0x47c0678263058e 0x160c49f87d50472 0x1a1c021879b127a))) (q (q (w 0x15e19f87dc8087 0x7d400bc0170075 0xcfc1c880d68077 0x16dc4a188ea80ef) (w 0x3063338b8d174a 0x3041b1833519c1 0x23bc478807710f6 0x1a243248687118a)) (q (w 0x6402184c50976 0x1a4a03bc0cb0087 0x21d4060c40717be 0x47c13240cf90f6) (w 0x23340ef804b097e 0x3cc357830d0266 0xcfc47782390b06 0x4ca069c0430032))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc13280f30096 0x23f467981f10efe 0xcfc5b7800f01a6 0x6411c85830392) (w 0x5c4a840d38086 0x1dfc389871f0dee 0x5e11c8cf303ea 0x125400b8cdd11f9)) (q (w 0x220c06088cd09a6 0x1fcc47780d3199a 0x8e42c1863d00ee 0x33fc0218019022e) (w 0x1a6c256856680ef 0x1c24069c93d127e 0x13b419340d792ca 0x10d40bdc49512ce))) (q (q (w 0x64188879b0d06 0x33e445441af8086 0x1bf40bd898511fe 0x33cc1d080430032) (w 0x6bc49e893f14f6 0x64269849519ba 0x2e45f5417b8086 0x227c496874901b2)) (q (w 0x261465587131526 0x1e9c0a78c6316ee 0x3f40c481090742 0x1a6c53d811f0c96) (w 0x133412e893d01a6 0x23242eb88b1054a 0x72408b87d9002e 0x160c11c862b0182)))) (q (q (q (w 0x34e00c80430c7a 0x2a3a08fccab00f5 0x13c408a414f94da 0x53c3038681035f) (w 0x47c09a85590aaa 0x209c28387490172 0x97418883a116ee 0x23242eb88b1099a)) (q (w 0x160c08b87d9002e 0x10c0e48a75113e 0x126c048411f8032 0xaf41fe814f0726) (w 0xa046558559057e 0x29ec38b8723069e 0x1bd40ef80d9023e 0x227c329856906d2))) (q (q (w 0x1e6c341843514ea 0x175c0e480d30e12 0x5ec3ec80171192 0x30417281170622) (w 0x18f42c182390c56 0x1f7a069c0190086 0x34c007837301ae 0x18ac11c85830c7a)) (q (w 0x106c39c40d385ca 0x1a0c0c486c30e92 0x1a6c53d856704ca 0x1c3c49e893f0d4e) (w 0x259416f82e10e12 0xdcc30a81ed0fbe 0x18ac11c85830c7a 0x166c30940d785ca))))) (q (q (q (q (w 0xa54225411f892a 0x1f0c09a82bf0f2a 0x156405c83fd00f6 0x99c65581df04a2) (w 0x47c462841b04ca 0x2ddc53a88a50e1a 0x1a0c21a84b70392 0x2454353879d0c96)) (q (w 0x97431e83110e1e 0x3c2eb87e30c56 0x24b40f9800882f7 0x2dda004c2e505f6) (w 0x241ba882d0392 0xe8429e88eb02f6 0x33cc2b380fd0312 0x24fc34d8a7b12ea))) (q (q (w 0x8e42c1863d127a 0x18ac0218019022e 0x1f8c06b800f116a 0x5ee03b8cff01a6) (w 0x1ec34081af0269 0x53c24d86070fda 0x47c65585590aaa 0x77c06c88eb0bae)) (q (w 0x32546e886f5066a 0x12dc0e48a75114a 0x1e6c3258683086a 0x35c007817b0e12) (w 0x18f418880d30fc6 0x10c00c858304ba 0x1dc315865b19fe 0x183c14d893681a7)))) (q (q (q (w 0x1b4c3f6849b0a46 0x12dc0e4833f07be 0x1e6c3258683086a 0x35e315863d0622) (w 0x53e0e4833f07bd 0x24f449f87d50742 0x160c00c804301ae 0x5ee5b7800e81af)) (q (w 0x337c0d7c1c9067e 0x23ac679877902ce 0x10c00c887b01ae 0x4ca06bc0d300ee) (w 0x23241ef80f30aae 0x1e6c66f8683086a 0xc443bc893f02ce 0x160c11c862b0182))) (q (q (w 0xcfc5b7800f0c7a 0x7de02180190392 0xd8c3698a8b0cc5 0x23fa101c49507c2) (w 0x80e31582030d06 0x1e7c4b484ad0c95 0x80c3d687b3127a 0x2324269896709be)) (q (w 0x25d467985670c46 0x35c060833f03ee 0x160c11c80770c56 0x10c00c81c90c7a) (w 0x3c5368b188183 0x59c4428cdf09da 0x259c67987790d06 0x304067887f092a)))))) (q (q (q (q (q (w 0x18ac11c85830c7a 0x6402180d300ee 0x30402b80188183 0x35c4bc80ce81af) (w 0x8e42c1863d0182 0x18ac67f80430032 0x2752021c0d300ee 0x1de00788ef1146)) (q (w 0xb9400481e305f5 0xab415482628013 0x1ebc353834f0cc6 0x256c38b871b0e46) (w 0xdb432982ed0472 0x1fec083882c8183 0x33c1c988b6819f 0x35e170878c81a7))) (q (q (w 0x15a40f981e301d1 0x2d643d387130dea 0xbb4188879b127a 0x334015807a81d3) (w 0x148c2558135084e 0xae26684ef01da 0x133401588a7103d 0x3f412e80e90392)) (q (w 0xbb43cd893d0642 0x30c4f1407b822e 0x1fa43d440c3920a 0x3a619f838d1652) (w 0x23ba0f9c4171001 0xaec00741f7897e 0xa5625d88908407 0x1c4c11c803b12a1)))) (q (q (q (w 0x24f449387a70dee 0xee1728c070f36 0xa6e16682cf0fc1 0x2312147c28f001d) (w 0x165c34942a98976 0xe8447285488577 0xb3e351800e858f 0xbbe384893d0d35)) (q (w 0x2d12055c0ab001d 0x17a4021405980b2 0xc0e1c6800e85ef 0x3a18ac399001d) (w 0xe4c0074327870e 0x87610e800e866b 0x3a105c20b001d 0xe040074205840a))) (q (q (w 0xe062ee800e86a7 0xe7a1c3c5cb001d 0xb0c007438d854a 0xaf615e800e8587) (w 0x3a044c089001d 0xafc007408f811e 0xa76152829c857f 0x3a1c9c39d001d)) (q (w 0x22c00742938526 0xe5615285e68117 0x3a1ccc5d1001d 0xae400742b7856e) (w 0x25e15280968573 0x3a146c28d001d 0x21400742918522 0xe7615289f2810b))))) (q (q (q (q (w 0x3a1cfc949001d 0x1400741dd83ba 0xeb6516800e800b 0x3a1f8caa1001d) (w 0xa9453e43fd95ce 0x10261528b0a880b 0x3a10fc21f001d 0x2efc007441796ee)) (q (w 0x11562ff800e8837 0x3a24bc6d5001d 0x1114007447f88fe 0x12b63dc800e888b) (w 0x3a263c5fd001d 0x178400744cf8ab6 0x14be65f800e89fb 0x3a296c52d001d))) (q (q (w 0x27dc007453d93ce 0x156e686800e8aaf 0x3a2b3cd33001d 0xb5400745979776) (w 0xd7e1af800e85ab 0x15c20b5c16b001d 0x1fa40074571854a 0x172e4f1800e8b3f)) (q (w 0x3a2e8ccab001d 0x224c007416982d2 0x176e1528c128baf 0x3a096c12d001d) (w 0xa940224297852e 0xa962f1800e808b 0x3a063c0c7001d 0x764007416f82de)))) (q (q (q (w 0x17764c2800e83b3 0x3a069c0d3001d 0x3a400740c38186 0x5ac1af8010801f) (w 0xc3c10e801081d3 0x124c22545e18aae 0x5bc43483ac8bc7 0x3a61a980e882df)) (q (w 0xd4e41387030ff5 0x87607c821d061d 0x35ba1d6c8690bc1 0x167463a45e78c7a) (w 0x10ee21d827c8bfb 0x1754309845d0aa5 0x16d414880b68bff 0x1926276844a8c0f))) (q (q (w 0x27a148c2910b69 0x1986225809f8922 0x5a34ac5851755 0x72441440178afe) (w 0x1a761c08b2c8aff 0x1a8e1d386550dc9 0x22ea35cc3791139 0x1aee0f681ad06e2)) (q (w 0x1aaa35fc1cb07c1 0x297404646a18d42 0x2412361c2e51ad2 0xbbc3b746d19416) (w 0x175c19b885285df 0xc2c495889b03ea 0x23fc317892d05f2 0x33fc2ea85768da7))))))) (q (q (q (q (q (q (w 0xfe466e8299187a 0xa6623184950b36 0x3ec3aa81fb011d 0x12ac23780d9004e) (w 0xbcc08b885f187a 0x11ec30540fb8096 0xa6447f8a2301f6 0x3ee23184950866)) (q (w 0x364071890d0955 0xe041c38c3c88df 0x3ec237875503f6 0x125451184330096) (w 0x3ee14c88ff08c6 0x11be23d81930021 0x226c533809910a5 0x3ec1fd8dad08de))) (q (q (w 0x26614c88ff1446 0x7ec42983870ef5 0xfa46d683f503ea 0x18bc6038cff0852) (w 0x23fc23184951446 0xbaa04cc0990532 0x1e740fa871302ce 0x168432588530f4e)) (q (w 0x18bc60387f70af2 0xa6447f8099082a 0xdf429940999446 0x1b4c44d88af106e) (w 0x3ee317892d0dea 0xfee0e1833502f9 0x24141bf85b70cd9 0x7ec3fa88af1ab6)))) (q (q (q (w 0x1b4a214c5870fb6 0x2aec37a446f81c6 0x22bc1d082e70ca6 0x70c19a812d082e) (w 0x2414237883709de 0x1c8438984290a7a 0x14fc54b879b0f4e 0x233c511862f180e)) (q (w 0xb541a2446f8132 0x2140cc87f1016e 0xf8420b83fb02ee 0x16520ccc1c3066a) (w 0x2454106879d044e 0x66406c86f50f02 0xcd40968567115e 0xbcc08b84ef0386))) (q (q (w 0x241426d862f180e 0x131c42941998d52 0x1b3c3ce8999044e 0x18bc6038711122a) (w 0xdec14782bc85ab 0x77c1d785dd11ae 0x24b417c88af1136 0x20dc07182d50dea)) (q (w 0x18bc35489050332 0x136c04c88cf1446 0x214a16ac46f11fe 0x364a036cdbb00da) (w 0x4a4429804b066e 0x89c2e743fb9332 0x7b436788530f4a 0xbe444d81df07f6))))) (q (q (q (q (w 0x288c3178c07125a 0xcdc60680a087f7 0x175467544178b3a 0x159e23784c791fe) (w 0x89c2a9847b151d 0x18341fd89150f3a 0x301c6d588530b3a 0x2644678a230c5e)) (q (w 0x159c16a846f11fe 0x38c138883687f7 0x12446c243fb87f6 0x29e05380ba8acf) (w 0x233c45787cf00d9 0x11bc47f82d507f6 0x4b4457406d8132 0x26617c86f503da))) (q (q (w 0x23fc0fa8da70c99 0x282c41b80e3105e 0x1b46038689120a 0x233c06284bc85ab) (w 0x18bc6038a970af6 0xfee505883701c6 0x265c5208227119d 0x23fc36e85d31902)) (q (w 0x1b3c3ce864b07f6 0x18bc6038711122a 0x22bc0d9889a87f7 0x38c3178b69125a) (w 0x214c0368a2307f6 0x6ce505883705aa 0x1b40d986891209 0x282c2ec883680db)))) (q (q (q (w 0x1b41b18231120a 0x17c4a588ce80db 0x23c42618107024e 0x241442587a70d5a) (w 0x22140d188531416 0x41444d41b380da 0x6ce03688850366 0x5be036816f1109)) (q (w 0x90c2b78999119d 0xe1c0e5849b10be 0xb3c10580d9073e 0x5ac0b785570526) (w 0x1e9c35681b3022e 0xc0c0d188531096 0x10f20b7c06d110a 0x73c2ab80d91446))) (q (q (w 0x1ab40d98837117e 0x22bc38683030f4e 0x212c3cd893d02de 0x1b444281a310a6) (w 0x17c497416f8c7a 0xc0c1d64293919e 0x5be036888502de 0x106c07c820b0f01)) (q (w 0xc0c0b7889b0dc6 0x24120b7c06d110a 0x1b4442816f0ad6 0xf9c06d899882df) (w 0x23c42618b7d003e 0x2c5c2a284770e66 0x1fdc2c481f114ee 0x138c26382d5917e)))))) (q (q (q (q (q (w 0x18ac2db866309d2 0x1ab40d9883706ee 0x1e9c3ce87af02ce 0x20cc482816f1096) (w 0x1b444281a310a6 0x2546ee880a873f 0x36447881071136 0xf9e02f8999024e)) (q (w 0x45c14c88cf15ae 0x214c42587a70d5a 0xe7c03688850346 0xfee41989050ca6) (w 0x198c27484e305a9 0x194c1fd88ff0b7e 0x6cc41b83770c56 0x59c3d386ad02de))) (q (q (w 0x2414425879d0f5e 0x22140d188531066 0xf9c46743fb80da 0x13a416a88ff0532) (w 0x20dc1bb862b0cc6 0x1ebc0b386ad0366 0x5bc3d38a230f3a 0x214c41989051096)) (q (w 0xe7c03688850346 0x1b0406d87ba85ab 0x233c2c6805f1332 0x16f41cfc8ff0532) (w 0x1fdc16a85bf0b86 0x288c5be86f7117e 0xfec45788f31136 0x212c3d386ad02de)))) (q (q (q (w 0x6cc41b8833120a 0x1b444281a310a6 0xa4e14c829285ab 0x138c33185bf11fe) (w 0x20dc1bb862b05aa 0x1e743d786ad0366 0x22bc479889b1446 0x212c0b787a707f6)) (q (w 0x68c4298833120a 0xe7a16ac06d110a 0x22fc3fb85bf0b86 0x226c5118b7d0dee) (w 0x5bc1fd88af11e6 0x20dc42587a70d5a 0x22140d188530366 0xb54327865100da))) (q (q (w 0xa4a0d9c833120a 0x23cc44d8a230d5a 0x212c3d383fb115e 0x68c4298833120a) (w 0x2c5a149c06d110a 0x6cc14988ff0b12 0x1e740b382d50c46 0x20cc482862b1096)) (q (w 0x22140d1885302de 0x223444d416f80da 0x25cc09380d908f2 0x16445f805f1332) (w 0x68c42981f10b12 0x30f42e489208367 0x102c28287f9089a 0x132445f87f711e2))))) (q (q (q (q (w 0x6cc036888502de 0x1d6435686f716fa 0x187c325879b0f4e 0x29dc58b8545166e) (w 0x14dc0f885890c5a 0x241450588370992 0x68c429816f0d12 0x1932149c06d110a)) (q (w 0x59c3ce82d5943a 0x68c429816f0526 0x26aa149c06d110a 0x68c429864d111a) (w 0x13842828488873f 0x7e00f87f90e62 0x4041f3c0db0245 0x14e4282840a8203))) (q (q (w 0x7c2f785470f56 0x23c408086f700b2 0x1d640b38769143a 0x1e6c3d3879d0f4a) (w 0x18b445f87f7073e 0x13245be81f10b12 0x102a00fc1a310a6 0x1e6c1fa85050eb2)) (q (w 0x4043258ba30f76 0x23c431684c90c76 0x7c07c8781039e 0x7c42c488bf0fee) (w 0x13245be85bb0b82 0x2414505883702de 0x68c42982930b7e 0xe7a00fc06d110a)))) (q (q (q (w 0x6cc06c86a70f46 0x214c5be801f1332 0x132403688850346 0x2414505883702de) (w 0xb5200fc2930b7e 0x214c00f86cf0f4a 0x5bc03688850346 0x68c4178852803f)) (q (w 0x1b4442801f11fe 0x2414344816e803f 0x83c3c0401f803e 0x24140c885ca8367) (w 0x5bc03688850d12 0x10a4442401f803e 0x26cc47f88cf06c6 0x7341d5870b0ade))) (q (q (w 0x69408b848b0a7a 0x7c5058837035a 0x17f423e885280db 0xbe445781df02d2) (w 0x1b4482823116d2 0x285a0b4c83701c6 0x1e7432582270af2 0x2b5c2e38169122a)) (q (w 0xa64277885f119e 0x1b4482862b022e 0xe450b4169980e 0x3443f8416f8b8e) (w 0x6ce11181b28323 0x226c30785e90031 0x12a421180950906 0x171c0d9855907d2)))))))) (q (q (q (q (q (q (w 0x2b5c0b7858d00be 0x217c14c88cf022e 0x241442587a50dce 0x22140d1885300da) (w 0xcc458a401982d2 0x214c133875d1136 0x5a645f86f70346 0x22bc42983af082d)) (q (w 0x24b437a80991136 0x9e204cc2310c56 0x1e43c08209048e 0x29c2ce828b0532) (w 0x6400f81a5022e 0x77c2fe8c3c814f 0x8c405385811362 0x68c2ce88850ace))) (q (q (w 0x2b5c467806d120a 0x30f2053c1170532 0x30fc01c816f1a72 0x233c053885311e2) (w 0x2f5c4c040a78532 0x66404c81ed0232 0x1fdc0a98105110a 0x1e6c3ac80a71136)) (q (w 0x1e9c37b86ad0e26 0x241442588f10c76 0x233c08b8ad700da 0x1fc204cc01f0532) (w 0xcc41ef83b90176 0xb7c23a8507110a 0x18ac0d288bf0fee 0x240205dc3771136)))) (q (q (q (w 0x1d2c0b440db81b6 0x226c198817b0176 0x69c37b8713014e 0x26441b80db0356) (w 0x69400c858d11e2 0x212c3d386ad003e 0x233c02f806d120a 0x6608b829915ae)) (q (w 0x22bc0ccc3af0bb9 0x221407186f508fa 0x1c4c04c88370032 0x7c0d2884b0f4e) (w 0x29c44d806d120a 0x1fc41ff824c8033 0x644298337082e 0x45c14c80a71136))) (q (q (w 0x1e9c0ab88368033 0x22bc3fa8a97066a 0x63c1d788cf15ae 0x45c299833707be) (w 0x23fc315801f034a 0x22141188c070032 0x26603689050346 0x1e9c41b8157115d)) (q (w 0x1fd454b833506f6 0x18ac08b88cf15ae 0x90a053c231180e 0x1dec2d086110b62) (w 0x7c0d28157892a 0xc7c08c80fa839b 0x1e6c3d3893d0e26 0xe840e688cf152e))))) (q (q (q (q (w 0x6447f862b003e 0x226c1728231180e 0x24140d188850132 0x55c053409980da) (w 0x7c0d2809907ba 0x68c442801911fe 0xf6a04cc06d120a 0xc6a053c38f04e2)) (q (w 0x1d740b481f1023a 0x5640aa80e10242 0x1fdc083812502b6 0x69c37b8349117e) (w 0x36e35680db0356 0xcc40bd80bb0b15 0x49205dc1a51136 0x2ec08380db02ba))) (q (q (w 0x233c56b805f11e2 0x20dc0d381ab0756 0x16240d28117014e 0x1c4c3cd893d11fe) (w 0x212c3d386f70d5a 0x241400c809910a6 0x142200fc01f00da 0x29e0f885bf06ee)) (q (w 0xc0c1d6820b08a9 0x217c2778837014e 0x212c3ce88ff0b12 0x241400c809910a6) (w 0x7e00f84df00da 0x38c457812d106d 0x1a3417c85690b7e 0x7c442823103ea)))) (q (q (q (w 0x1e9c3ce871302ce 0x26442985891096 0x2414315801911fe 0x1b4482868900da) (w 0x10458387ea8033 0xa3c1d8835c803f 0xdcc1b18881036e 0x5411840419526)) (q (w 0xd8c02083dc802b 0x2341da801480db 0x2a4c1b9804107fa 0x56036837506c6) (w 0x1061c383811055 0xce4189894d0791 0xebc53d882080db 0x4343cd893d0742))) (q (q (w 0x10bc2d48d8c8133 0x8e453d87890012 0x2ee31c8c630086 0xf7a06dc5d51055) (w 0x62c13640e18c52 0x466246852281f7 0x4760f182e90f41 0x1652090c1c907f9)) (q (w 0x1744008412d89b6 0x55e0ef85fc82ab 0x135c27584511911 0x3ee07d84b282d3) (w 0x62e49682390d61 0x15040fe81e91745 0x2a407341a78a86 0x24f406787628153)))))) (q (w 0x14a2073c10d0f36 0x141a241ab89da 0x2642ee81c911ae 0x26643b881b103e) (w 0x2640b582cf0f15 0x9989b6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,999917878492004448),(1,92365487022120),(2,846779546565206060),(3,837725059920863261),(4,28320028698679370493232678304507892700293030412294),(5,34437948204259165061318805912681984205672243331078),(7,1135006622168350764),(8,1327236),(9,12282306713),(10,702645662898430005),(11,2231320102577810059113947012988934),(12,17046683673),(14,3501362647989698050778189707964489325845987332),(15,13208895634119619584007),(16,1387146622408237061),(17,2353017036080757964170407656497157),(18,129758144307302),(21,6198826671028720287840),(22,55012360503615404773580933),(26,31133308234809814777405465),(27,1071965574308085862),(28,15638241382),(29,7646725943238417530594296628322328),(32,130302597234716),(33,60480052191273),(34,534852967903067251058018091053),(35,13423403111),(36,819747502366670951),(38,1148532267679080617),(39,13171497719174300844068),(40,11585127268431583174698),(42,89464311009550906924777497),(43,15369412761),(44,89464347776934416151158801),(46,6652887872659338177943479205044241),(48,139102986403884),(49,1459208065542299652),(50,8117540274967357423712),(51,1783452393560965153),(53,13909308950722971746326),(54,139100503089196),(59,68176432513068),(60,900803498022609028),(61,513171233337787972741223252766864118693916),(62,900812294652502148),(64,13134604257418583777347),(66,86321394720812),(68,112709673787436),(69,86321126219820),(70,103366307266588),(71,112710479093804),(73,9408830388270638940256),(74,100617461989524),(75,918820095353978925),(76,4645137321214484705678136103501852),(77,138553766740065),(78,999917878022119520),(79,118761014427744),(80,104465954095200),(81,1823983139865886726),(82,1144045712696524903),(83,1032479775533247787902085439517),(84,972888032578576529),(85,102816686481452),(86,17114718310),(87,130857454583910),(89,11400659858483430514741),(90,119309361127588),(91,11678236816),(93,17979519895102600229321542688401378393835761477858910328209414),(95,1603340847884836900),(96,20771540451175995513585502257034928169),(97,6247611069550410096593198312161321),(98,110513200898150),(99,8560118005451669413932),(100,3991973601328988202465252016508808760349736964),(101,2072672),(103,702645108444725271),(105,57429584674269097252585495),(106,990906277969002591),(107,2555858464787174035735602555764742),(109,1067481769916465180),(110,17113595967),(112,140200484733024),(115,47153715239069947263262748),(116,12550840364),(117,9371675658906017898622),(119,9297974253752878801020),(125,3813598950869927821146892419640266068788297794),(128,84628054391811776824156179),(130,12282405021),(134,25234210844),(135,6288235307460345269194200354848786),(136,8322285654),(137,10604445847),(138,12215107735),(140,8117540282665146777696),(142,3837319117087701278755),(143,129757741654112),(144,842273745900666924),(149,7261835529744121383076156460572708),(150,125905088069676),(151,109961968525449),(153,828746454008922208),(156,972870438513442961),(157,65288783422201560281784416),(163,103366241099924),(164,11363649242107862163485),(165,139100503080984),(167,104465752596576),(170,129757741334572),(171,129207985578021),(175,886400735277397584968231051287),(176,703177749821822151431014260755),(179,3416421),(180,31243254980791500466034391425224895981476261675036),(182,16980476091),(183,15772459110),(189,101167217770540),(191,12617969311016988975135),(192,445709193012121359603147898925),(193,104464947290208),(195,57430765657768960929833112),(197,15569100559769591078319365816283543780242163910700420221304838),(198,8701393906630612214259998047576086),(199,1144024819089989801),(200,7674705822808053743752),(201,130854165962854),(203,470474041341872926701439352935),(204,102816619429932),(205,70124486723186872150114457),(209,139650124816510),(211,484581366492113012503547160489685007089670),(213,999913480244166752),(215,99516070756396),(216,29015916919841163728519174),(217,1144040211581542526),(220,17114710113),(221,10805829728),(223,88521223381088),(225,10805813344),(227,130855306838118),(228,10805780576),(229,10805715040),(234,1022569000003632902621381337123),(236,39715473602159632888421257922059763756),(238,1031425481080111148),(240,15237474508084322050083),(242,16980025444),(249,98966247776308),(251,138546787328073),(256,8117468195930493427781),(257,846770199441014828),(258,92919806844972),(261,99516876611628),(262,125905155678252),(264,14499631789826468495405),(265,720655664368648288),(266,125905424130092),(267,11584834534455803985946),(268,105015642693728),(269,3837319117088104030244),(270,103366240804908),(271,125906430894124),(272,139100771655833),(274,824258248953856148),(275,13872483031964199755801),(276,6087893967067937169461),(277,130857454321766),(278,103366643867802),(280,1143983582973763637),(282,1540287703718486089),(283,522474187932753993),(287,10846928735012546469922),(288,68623788893962735405804080137983565874),(290,2150123604822501389363800002658310),(292,905332388095271008),(293,96218610196582),(295,905324691513966745),(296,1807988108997664309254),(297,100617059360870),(298,819750800968704162),(299,783718705347731559),(300,534850550051491080441796223129),(301,819750800901554279),(303,102262970482746),(308,1044945625811304601),(309,140200082071702),(311,126035018231867611210883122),(317,140201155698790),(322,1693418337855938585),(326,96218744381484),(327,102816082649132),(328,1071986469458272300),(330,100062068416566),(331,103912170799148),(333,1396176911071617071),(334,837765199679471661),(335,130855172620390),(336,1396185707433091110),(337,14462427510968596635652),(338,1067479017848209452),(340,109957673066568),(344,267425577109543161499457191961),(345,742796666782169733297973993489),(346,3166831053069703132748883200831401373210902534),(347,130304812867628),(348,130304812621868),(349,4280108543695890341913),(350,1062952877562298412),(351,1062942981554798636),(352,767599902085659646147330195497),(353,1062952877159448620),(355,6288019926748107240219572781129732),(357,11363649242107526488089),(360,100067035119783),(369,140200081883280),(373,59156893081820205970794789122416607238),(375,309501634506944846412076318742),(379,131398552182825),(380,1387141674136010772),(385,12685058092),(388,32644797613770723289374765),(389,11364221272378262659097),(393,16980090924),(394,103915996815404),(396,140200350392473),(401,100067035111527),(402,17114120294),(403,103916399468588),(404,7261573110939566428054712954454117),(406,4612149944718035689517),(409,12282405033),(410,12684861484),(413,110511723954272),(416,124826203092717423957598263),(420,3547421),(421,247610979993596671374374518788),(422,16980025388),(425,60453006298219400678154268),(427,589329583776905051226273276001),(431,103366643703852),(432,104466155389086),(445,12685107244),(448,15906480172),(449,2072781),(450,98964368785460),(451,15906725932),(452,55012766084243060171284505),(453,15638012006),(454,9298010295745849294893),(457,139100905775148),(458,9298226494919463764013),(460,139104127639596),(461,2474746160557239895515883312300082),(462,574473093789347041392054009901),(468,990910678767501408),(469,120959769247840),(470,103366241042476),(480,842274297670394025),(485,1481749156376412248),(499,84628054144112147782877203),(504,1058450378654703660),(505,35667591683584768331816985),(506,35667591787182954132308004),(507,1876169),(513,125357748953229),(514,1026849855118843941),(516,1026867997060702245),(518,402911604142804331267225231345749936250896),(519,1638599),(520,1049464070926041191),(521,309516445619311716127276900393),(523,69218382726351549929554016),(526,1044953874765709408),(530,16979329068),(533,534852968530387177594783252633),(534,15637749862),(536,855785096552390808),(538,13873095557798949789737),(539,113647439290561288662188057),(540,101167217844377),(541,70124486759218418283511911),(542,381130873798179934303072853734262124519444),(544,4706036548646205154048640199483489),(545,12148088985),(546,99517144924204),(548,1612349146651205702),(549,1917132),(556,13134550210374026240036),(557,128452353245149422426816524),(561,14564270176),(562,846786654057158914216630214678),(563,15906676860),(565,103366442541200),(568,9408902454658622234727),(569,828746454143238240),(573,16040943718),(574,11363433064927097757716),(575,15905816620),(576,855785096552366232),(581,16980353120),(583,855780147877691494),(584,14027432032),(585,130855642210348),(586,14027399264),(587,855787295844098092),(589,14026940512),(590,941364485729419361),(592,124825317342716425280978979),(598,102815277228076),(600,103367511432038939214929939),(604,591805463265170987071151603815),(608,15237474523479364001817),(614,14563876960),(615,1044961021389996076),(617,119310501748832),(618,119310434631777),(621,15906676780),(630,14832738400),(631,14832345184),(632,140202699120736),(633,140203773485158),(634,936832844864520328),(635,732891938611960216696983330839),(638,1139536612960788524),(639,122610379268192),(640,1135028615823720545),(643,8052879218775196961843489800429574),(644,1032479775680835256241600561188),(645,762603709034301523601597472788),(647,2576128491667288936085706539925510),(648,1648386740300103726),(649,122610378874976),(650,14966571105),(651,17047478430),(652,12080619637),(653,122609573568608),(654,121510599204960),(655,121510061940832),(656,122610110439520),(657,990910679237263456),(658,999920078052524128),(659,999920078052130912),(660,999920077515260000),(661,120959769190533),(662,125907236102188),(663,1031427678157185068),(664,1387164214527172653),(665,103366375317600),(667,3984960646214125461545),(670,2072620),(674,13134568226422339960868),(676,12819325072),(677,10921215660898096848934),(678,131404995551334),(679,130857723044009),(680,68626222966352060970809596250887249975),(685,125908041408556),(686,17114579119),(687,105015508500628),(690,32702415020820246538978403044664498974983547043844),(691,127558718431328),(692,1387177408666705956),(694,109962437927015),(695,990879889153065049),(696,77078319204406224222945325),(697,10201522200),(698,12617949337),(703,628938829330758762056035541088),(709,89464237222574612355031048),(711,140203102093414),(712,17114316902),(713,1026932878649893001),(715,16980467756),(716,129205905178726),(719,846776246687965228),(721,94019519832167),(723,11363649242107258019859),(725,15237542093419243724850),(727,1022575348745992497062811754541),(738,104465954095257),(741,1144053406190518316),(743,102816619503718),(747,102816686014508),(749,1135006066237988909),(750,104466155307052),(751,1144053409479696510),(752,103366240927788),(753,130857588367404),(754,1139541009932648492),(755,287233524432537008364153356313),(759,1603338098971279396),(760,936841641494454412),(763,631404732745745385067152859209),(764,1693493106324774953),(766,129207985578148),(767,15571132621),(768,130857722781798),(771,8781713157801026650156),(778,309516445692932055387276156969),(780,2072703),(782,15637995622),(788,17114079328),(804,15705284704),(806,13872483023717459632153),(814,8376927348570415014579256162459670),(815,110512261349529),(816,128657357275232),(822,139104060145760),(823,26599061526401721494249513),(834,140200350539946),(837,463926292795432998),(838,7221300425027028199148617258672164),(839,129208187142246),(840,14499438098204019703812),(841,1693417238478643273),(842,886400735498758529248056123433),(843,14647012050793696116740),(844,1765436344710070278),(845,1396146124611698710),(846,1067481765821906984),(847,15089733908562725355524),(848,2535571098588289134630544395599878),(849,314471832627739589256260501545),(850,12617965721),(851,3481897),(852,16980418604),(853,15053106174029839482925),(854,3547417),(855,125907571744864),(858,3501389870579092293152167917558535875079487492),(859,126034501605920164077404172),(860,102816686710937),(861,29319144589005041095122969),(862,89464311009554755215458329),(863,103366442229856),(865,100059115315228),(867,1135009372893569078),(869,11363649242107861999621),(871,3514649),(872,139648513851516),(875,140203572109414),(876,122056328028256),(877,2072757),(878,16980418780),(879,7010591510957722370144),(880,3481959),(883,3514697),(885,14563876989),(886,3252519),(887,6287802012729674287392267459231748),(890,1387177408666705940),(891,3547433),(892,51509978324425546537373823031492870148),(893,14610298713230186733602),(894,1026909235994984544),(898,8560280160880468738144),(901,16980082784),(902,11437512782895236112425),(905,3547445),(906,138548935122972),(908,3449143),(910,3468379733113528696857),(911,3547447),(912,3383611),(913,3416379),(917,16980025440),(918,3187055),(926,6973324171806777974825),(927,999917878022242400),(929,125906229469350),(930,104464947290257),(931,8560149538896874905736),(932,14610105065593773359110),(934,77076990899197143323713684),(936,8117540280463371935840),(937,534850550051423522048869318800),(939,13872483031964065660969),(940,3383639),(941,31435871731112846156939289),(942,163424709428498568361369796612),(943,234970917024642749074449764047382063738605271225860102),(944,855785096552456355),(945,11437445226701668032534),(947,15237474527328661594185),(948,3514721),(951,11363757328498919055396),(952,3449189),(953,309521885859327508242703425577),(957,129755862343776),(961,262473817026188621641226010630),(962,125355198283876),(963,1765480330611736622),(967,56826413437436037103419544),(968,140201021456486),(971,100066430844982),(976,3837319117087701352484),(980,138549337817212),(983,3416445),(984,93091900318792670742028313),(986,13208332683068834390054),(987,905332389907341457),(989,262470491963644302907209203716),(991,84628386437720248095547414),(995,6715348961458999623708),(997,22065110055974098377670681),(999,2693490376279687766041),(1003,1004366495490957385),(1005,3726571098101277630489),(1007,31133086752279891898900521),(1008,1396149973036736550),(1010,163421989087109479419942584324),(1011,1053963821054165046),(1014,17114325136),(1016,12819292304),(1032,60755311598650549368701024),(1045,128656551936028),(1058,1144053409479630974),(1059,170428463505415),(1063,12148088997),(1072,93091568002678666652000276),(1074,139646433173577),(1076,12148031637),(1083,103366643875936),(1084,128657692524572),(1086,1144036913180778647),(1088,11678261401),(1095,1135035763789889564),(1099,129757741711529),(1104,309516143387856812470385877033),(1107,972877036053012630),(1113,9298077850286257127468),(1123,49183545469678380495379195807093956631),(1128,140204712640699),(1129,102816686727191),(1130,11363757354887533731885),(1131,11678261344),(1132,900823291916361865),(1135,139103859081425),(1136,2150123604822501335320604474130436),(1137,3800484190580187258921),(1138,6287906010875685696251216376569860),(1139,104465953923168),(1140,121509995159721),(1145,12550856885),(1146,16980025497),(1147,35667591818709251706773577),(1148,31435797948633004120645677),(1149,1148539965535813728),(1153,140204712616092),(1156,16980476000),(1157,11437553330685313736729),(1159,93094261821845204579459100),(1160,16980074605),(1161,4787223131395334293701397763530855),(1162,3416373),(1163,3088693),(1164,89464311135655545251635236),(1165,113945870734200160566083644),(1166,3449141),(1167,1396149973036736534),(1168,16980476085),(1169,140200014774425),(1170,1139541010470469672),(1172,13872419971122042691637),(1173,11363649242107526488084),(1174,11363716799950899027988),(1176,101716972601368),(1177,3481957),(1179,15906717917),(1180,788222854529491046),(1181,8707894628271988703377),(1182,3383607),(1183,3383655),(1186,104466222588073),(1187,3088695),(1191,84628054184644544429211665),(1193,819754649326493750),(1194,11363649245956488470569),(1195,8560118005452541993105),(1196,35062575407474142731378708),(1197,11437445230550093021225),(1198,1071986469257158752),(1199,11363716799401008930857),(1200,55617303037778584380014728),(1201,11363649245956354228269),(1202,93091568025196665124528169),(1203,120959769190496),(1205,103366241058973),(1206,104464947339417),(1209,10920801276951391404057),(1211,13423018073),(1214,16980082797),(1226,56826413437436036969136280),(1228,84628054328766330044620820),(1229,11437373172956055093273),(1232,756693258352721960),(1233,1049448671051579432),(1234,106393699810843989130215456),(1236,990910678432129177),(1240,3837319117087835594788),(1241,16980345013),(1244,3088681),(1245,6715371477258046119973),(1246,125907840041101),(1248,11363716799401008857117),(1253,15571067088),(1256,31435797948630255207292957),(1268,9297996750854119858205),(1269,1044936279962443912),(1270,1135009364772757533),(1272,846777897163497635),(1276,777463219196379063835288641562),(1279,65288783422205408773849233),(1280,14966800539),(1282,98962556788788),(1284,12349341759),(1285,2072733),(1290,11363757329598632009764),(1292,855785096552505513),(1296,139646433239129),(1305,1031427681110368419),(1307,11437841605045889982514),(1310,1062977070777999509),(1312,139103992881254),(1314,138546787393625),(1317,7674606730971398152332),(1321,93091568025197764837482537),(1323,1026913077574344741),(1324,2535588435190407518493646237638692),(1330,138550679707702),(1331,3726638652645578285097),(1332,103365435719833),(1335,12752224289),(1339,107598678072269438676475945),(1340,1491063),(1341,11437445230550093045801),(1343,11437733491713040113714),(1350,6936795525814294937752),(1358,15973720269),(1367,13872483031963193122857),(1368,2580789),(1374,93696104843578564000661529),(1375,103367511432038939214929945),(1376,140200082071712),(1379,93091568025196665124397081),(1381,14647012061241271173124),(1383,905311496300535948),(1385,109961364119641),(1388,900819991233503286),(1390,287228385538451353318900080665),(1398,12215083159),(1405,16980476138),(1409,124825391170226766032961571),(1414,128656552149046),(1415,101167352037528),(1419,881448370804924729788666847273),(1420,128656552132660),(1424,37178453918299658996064292),(1425,693303852728149318016837033992),(1426,1135006622973657132),(1430,128656552034344),(1431,15237560108917600051250),(1432,124828306039557326075617339),(1436,1139541008322428956),(1439,16980484196),(1441,100617462030484),(1443,138554170245244),(1445,140200014946470),(1446,11437512782895235981337),(1447,94905178124558541550706714),(1448,89464348029139843910148101),(1450,103366375415968),(1451,124825391300854247319855129),(1457,107598678076774687773073476),(1458,906261573916629308199628251172),(1459,129758144364719),(1460,1387141124380139545),(1465,107599010100150317097525289),(1470,84628054184646193965113349),(1472,819750800968704165),(1474,8707854107422362206348),(1478,16980418748),(1479,16980418741),(1486,124825944770731003712446486),(1489,22972247214591635689095172),(1496,292188911957437679612085977124),(1497,84628386370166254490329113),(1512,982944339723124794798035222532),(1513,10330847766002486419464),(1514,846818388839539144148914872342),(1523,292188912105083720036397023268),(1526,107598382910851808959569961),(1530,15906676940),(1531,127558181527697),(1534,2089135),(1536,138550947840058),(1539,119),(1540,17114685623),(1542,8560190070743765426328),(1543,127557309145285),(1544,8560320675682312200325),(1552,1135006623242428540),(1557,812120101421584147895967424520),(1563,139103993372860),(1564,15237474524030059462678),(1567,3800421132487614603289),(1568,107598235323386771469148165),(1569,65288783480757152201777297),(1571,824258248953725061),(1575,1135011018268049436),(1577,12617996333166656675862),(1583,2924855),(1585,119988322805682997972582406),(1586,125357748199465),(1590,1067482317055295675),(1599,1396170314471628838),(1600,1144053409278304382),(1603,32644797613770723155132457),(1605,139104127189044),(1607,1139539913710534820),(1622,138548666441752),(1624,16912228438),(1625,54503702640835042062978554688285376516),(1627,138550545735732),(1632,13909376508015984435222),(1634,7379400247656378327068),(1637,2072813),(1638,16912908405),(1639,16913301621),(1640,101167217803285),(1644,15839568073),(1645,16980418761),(1647,13134644787066249257001),(1652,113945095817803035383988232),(1660,11437553339481406758953),(1661,125357748199527),(1662,139100838854708),(1663,1630311),(1664,1144053409479491710),(1668,16980213948),(1669,10920801280799883427865),(1673,107598678076772488548032553),(1676,7379517376986053009545),(1681,11363716799950764580883),(1684,31133566376635756515336233),(1686,812120101569158100485777981445),(1687,1135006622772535420),(1690,1134975279509479447),(1694,89464348038143194538729480),(1697,11437373172956323569689),(1709,32644834507274264206811172),(1716,102266795630643),(1721,139104127590444),(1722,16980344876),(1725,693322588901678085263855919124),(1727,103371385505016089722675270),(1728,93091568025197764837351449),(1729,138553766879285),(1732,89464348029142593159110664),(1733,104465887043750),(1734,13208332681419566948390),(1738,1031425481885687944),(1742,292188911957464723203170025494),(1743,31434764804860238193000473),(1744,30528070440149266311970841),(1745,13872483031964266979401),(1746,130870020457456594485321764),(1748,13872483031964267061273),(1758,130857454608529),(1760,3969690554469543297902172675108387237037916164),(1763,1071986469458403503),(1766,15302295669),(1768,93094151118840774288384036),(1773,103366442295441),(1779,2072796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea0b5c62f12bd 0x5ac173881b02ae 0x207c1b188230c5e 0x2e3c0b6866710f2) (w 0x196c3548b390dba 0x14fc08687a70e26 0x8e403d882282af 0x18342ce881b121e)) (q (w 0x4343d38713104a 0xaec3fd8a790be6 0x3364413840f0b1e 0x1a24416862b0b8e) (w 0x1a0c41b8c091042 0x62a0e6c157106a 0x206c40f8015023a 0x1fec0e6831900ae))) (q (q (w 0x12fc2c785810576 0x29e4416840f104e 0x171c6048cd91042 0x1e6c49e88250f82) (w 0x4343d386f70e26 0x20d434188370c56 0x544b241cd82ae 0x208c40f80990d86)) (q (w 0x1c4c412807b00ae 0x1a24315810d0f4e 0xc4412e8157106a 0xd4a00ac2390c7a) (w 0x54073881f0d5e 0x20dc34483110dae 0x560ab88350d06 0x20841dd862907b9)))) (q (q (q (w 0x1a0c41b8689002a 0x36a00ac157106a 0x13044164099839a 0x1b5c41387fb1042) (w 0x206c3bd83190a66 0x1a24086879b002a 0x55c41a8683106e 0xaec41040158132)) (q (w 0x1fec3f6882d082e 0x1b5c23888270936 0x18ac2ce877b112e 0x20d434188370d12) (w 0xd4a06dc09902ae 0x243c411807b023e 0x208436b863d0472 0x4343d38713104a))) (q (q (w 0x20d434188370d12 0x206c00a809902ae 0x841a540e781b6 0x348c08e841f089e) (w 0x101c40f805f07e6 0xcc43fd8977105a 0x248c31c8583104e 0x1f0436b811f01c2)) (q (w 0x1b9c3d38713104a 0x18ac29f810d0f4a 0x36c40d801506c6 0x1a2407386290776) (w 0x55c41a8683106e 0x17dc2c840158132 0x18b446b83ab104e 0x13b41dd80151062))))) (q (q (q (q (w 0x20b431d8c091056 0x374440f402197fa 0x1c2c0f883630722 0x1e9c389853d1206) (w 0x54418862d021a 0x28dc19240998042 0x1e6c49e8cdf0b22 0x18f4086879d02ce)) (q (w 0x5441880211042 0xb0206dc099106a 0x4343cd893d0082 0x10606d80211042) (w 0x8e403d80d30641 0xbb406d80410b22 0x4343cd893d104a 0x20d401088210c7a))) (q (q (w 0xa3c34240418132 0x16441ee8cdf11ae 0x1e9c38983b5121e 0x20c4086879d02ce) (w 0x20d40108821002a 0x104411407b8132 0x118c39f404180f6 0x2b4224882d198a)) (q (w 0x157434088d70bd2 0x20c4086879b127e 0x23a4049407b802a 0x1362318495009a) (w 0x12d40268cc504f5 0x140c41680cf0986 0x1d640c187fb00f6 0x208431e810d0f36)))) (q (q (q (w 0x136020881b0042 0x33c266834313fd 0x235c176831f01fa 0xed41de87ed1046) (w 0x10440d804d0742 0x24f401088210c7a 0x1a24010c10d0f36 0x14c4490881e8083)) (q (w 0x1e9c38985970b92 0x13600a8831021a 0x26cc6ba8531103d 0x13641a804d10f2) (w 0x20c408687a70e26 0x1ee4118689002a 0xed446880411069 0x20da010c02100f6))) (q (q (w 0x21e2020c0210d06 0x20d433386690b92 0x1c4c020804c80f7 0x54418810d0f4e) (w 0x20dc1bf8714802b 0x5600a88230042 0x20dc00a868300f5 0x235c2ee40158042)) (q (w 0xd0c19f883a8043 0x1c0fa89c08083 0x20fc19e8870809b 0x350c456407b800e) (w 0x2062049c81711de 0xeb42cf80998032 0x70c00a40cf8606 0x642ba881881a7)))))) (q (q (q (q (q (w 0x36a070c38f01b7 0xcec1d440db8722 0x337c26f80e788c6 0x1e740b385090d12) (w 0x24142df85f906ee 0x7c4070801501b6 0x214c47f8589019e 0x346418640cf8346)) (q (w 0x13342bf84730266 0x206434480f3067e 0x33e0d180cf0032 0x2412070c0d90bc1) (w 0x3202067c0db019e 0x3dc00a40db986e 0xc340d980ce81ef 0x33e04c80f3067e))) (q (q (w 0x163447f8cdb119d 0x36c334410d8b12 0x476071801481b7 0x22bc1738a210f41) (w 0x1a24482810d06fe 0x2064352837103da 0x43606788850032 0x97424589670afd)) (q (w 0xf7a0abc4cd0672 0x33c0ab838d075e 0x4340e486a50672 0x4360a980191032) (w 0x974015887d0db1 0x26408680150386 0xac34486d08057 0x2062015c10d002a)))) (q (q (q (w 0x1a2400c890500da 0x43618985ca80db 0x262036c02b00d9 0x486036802b0242) (w 0x1b400c84cd1031 0x4f4038857e82af 0x1bd447380d90fe2 0x206438983390392)) (q (w 0x24142fc80190f4e 0x1b4015825d084a 0x660ab80cf110a 0x226c00c8121115d) (w 0x226c00980988033 0x5200cc01910a6 0x282c00a402b89de 0x19a2038c37100db))) (q (q (w 0x2742090c667108a 0x241450580151442 0x33c44280190d12 0x1d4295839c82af) (w 0x161c52088cf1902 0x24140ab85790af6 0x33c1a1853f0d12 0x1a2448281210626)) (q (w 0x77c2fe8c808243 0x6431782e505f6 0x22145c683630dba 0x22045044157819e) (w 0x60e11782d90fc2 0xd0c4ab82690939 0x225c306845f0306 0x1c5c2ce85d30686))))) (q (q (q (q (w 0x23fc36e8157122a 0x221434489050242 0x122c090c019019e 0x192a0abc5df0cca) (w 0x12b400a418390ca 0x161c43289d08347 0x247c07e8811119e 0xe844b18709127a)) (q (w 0xf841ef83630626 0x282c00a81c90686 0x2214172815711fe 0x55e0908019019e) (w 0x301c48a879d0305 0x161c06788850c5e 0x9bc49c4183919e 0x67448f83cd0e2e))) (q (q (w 0x22bc09b865301fa 0x24b405581df01b2 0x301c0c188d505f6 0x6431782e50622) (w 0x22140ab89050462 0xd0c1ef83a1019e 0x6742a483cc8307 0x9dc09b813905ae)) (q (w 0xbec49681df01b2 0x6431782e50622 0x22140ab89050462 0xe320d9c343019e) (w 0x152410a820901d6 0x8bc09d813704ee 0x24f448f87e101fa 0x23fc2ce81b30e12)))) (q (q (q (w 0xf841ef83a10306 0x6406788850686 0x23e2075c1570242 0x1334075413b8b0e) (w 0x125420e40eb8242 0x48407585a109a6 0x2ea075c1210392 0x1634096818b01be)) (q (w 0x1a2426d811f119e 0x24b447f81df03c6 0x1bdc4aa8a5305f6 0x1e9c49e893f0e26) (w 0x1fdc21a82310f36 0xb941888c07117e 0x6406788850c5e 0x2ee0758853022e))) (q (q (w 0x221431782e50185 0x3ac4298019019e 0x1e7449440c38176 0x16340618909122a) (w 0x214c00c80cf110a 0x2ec4828d7301d6 0xfe427e81548187 0x24146b980c3119e)) (q (w 0x177c66c40c38176 0x19ba08fc0bb120a 0x30c08f88cf10ca 0x64067888505ca) (w 0x36a061c0eb10a6 0x2ec48280c306c6 0x2ec08689048187 0x148c2308d0081b7))))))) (q (q (q (q (q (q (w 0x12dc24589090392 0x241406d807114ce 0x214c06188ff0176 0x33c442801901d6) (w 0x36c0388a671442 0x33c44280c311fe 0x241407588530032 0x5204cc0990176)) (q (w 0x3b400a40bb866a 0x33e0df80148187 0x36e31a8c070ead 0x262075c9171255) (w 0x1a0c42840ed8b22 0x47e1c58432821b 0x161c2b6858f1099 0x1a0c04c41219086))) (q (q (w 0x55624d82e2825b 0xa0c0a281410d41 0x1ecc1a783510cc6 0x4820a2c6530e4a) (w 0xe3c00a4121881e 0x60e344885082af 0x94c050418b8722 0x641dd8b4b0367)) (q (w 0xc441c888510d06 0x23ea00cc18b0662 0x44c04a84f1094e 0x2d2c46b825702aa) (w 0x2b020dfc33104d6 0xcc40df855d0a42 0x21443758019025a 0x179a00cc18b0722)))) (q (q (q (w 0x26409082bb01ba 0x6441e82ed0d06 0x62c23188491086 0x20fc25b86eb0ffa) (w 0xe44428862b06f2 0x26840aa85228033 0x8bc55e87fd1262 0x16fc33184df0f22)) (q (w 0xc0c1b1858f109a 0x1a2400c86530c56 0xe4442886830132 0x1e743d7879b127a) (w 0xde441f82ed081e 0x5546bf800081bb 0x24c407989a108e6 0x37420384c10ffa))) (q (q (w 0x1a0c04c86890032 0x1d6420a839110a2 0x6ca06ec4bf0f36 0x2d2c13580fd173a) (w 0x37441e83310776 0x1a0c04c8689097e 0x192c3cd839110a2 0x18ac20a8121097e)) (q (w 0x1a0c04c88490c76 0x15c206ec39110a2 0x1d32090c5790af6 0x1ff449880f31342) (w 0x40429a81a6825b 0x13a41d581a50676 0x59c3d7866309be 0x192c3d3879d0d5a))))) (q (q (q (q (w 0x130c2df863b0c56 0x1abc4268121025a 0x26442480dd1086 0xd8c3e286830d12) (w 0x2144329830302ae 0x641bc883f0722 0x3764b580148033 0x15ec31c862d17cd)) (q (w 0xe5c08e892c8203 0x25dc325411d86c6 0x10602088e68243 0x4b62028d690f41) (w 0xd3c4fc82830489 0x62e0e48a6882ab 0x69e46b851f16cd 0x21320d9c5f51b8d))) (q (q (w 0x9f20dfc57b0b06 0x92403a86110a9a 0x6020e1c42d092a 0x368a0c0c87f03e6) (w 0xe9c2a841cd8b0e 0x82646b83dc839f 0x45c4bb4231851e 0x9161b98a528487)) (q (w 0x2332123c37910ed 0xcfc18642498196 0xde4636424d81e6 0x416082801484af) (w 0xcc45aa821907b1 0x1fc424d86128433 0x9ae2dd85ae84d3 0x52136c33f0d71)))) (q (q (q (w 0x2bb409a417d82fa 0x26405681b8826b 0x9be25d88ea8373 0x1b2138c0e308f9) (w 0x1314337427b81c6 0x194c1738b2e84fb 0x1512141c633180e 0xc3a145c44f08a6)) (q (w 0x9860ef826117a6 0xafa149c3270029 0x1a6c3e842998646 0x303a15dc03d007e) (w 0xcc41ec42c18922 0xb5626188ee859f 0x301c389871f0011 0xb8e26689a88013))) (q (q (w 0x197217dc5cd0b69 0x313a18cc4c3020e 0x3e4623431b8626 0xc9e0098c0c864b) (w 0x12c219ac3791289 0x18d44ac434b8c8e 0x75617881d486a7 0x89a178c62f12c9)) (q (w 0x132c4cc42278c72 0x57e310815e86bb 0x1320c7c3bb031d 0x190c34a404d8c6a) (w 0x9ae32b826a871f 0xac2016c0130059 0xdcc20942b18996 0xe7e32188f6873b)))))) (q (q (q (q (q (w 0x35a1d4c62d07e9 0x4c20b40d78592 0xec626185e6875b 0x9021e4c6350d19) (w 0xbb435142418c86 0xc66323831887b7 0x10321fac585118d 0x18d417543f98b1a)) (q (w 0x7621f801c85d7 0x5121fdc36b0d69 0xdac0aa414586da 0xf0e1e1809882ab) (w 0x2621fec6790131 0x17cc04c40ad815a 0x10162fd809887ff 0x2621ddc3bb0131))) (q (q (w 0xef404c43b5876a 0xefe1df8098877b 0x2621e3c3c70131 0x13cc04c43c5878a) (w 0x103627880988817 0x262209c6810131 0x19fc04c44178cfa 0x26633d80988837)) (q (w 0x29220ec6710a2d 0x19c41e640a58ce2 0x5360a68014879b 0x5220fc4fb0029) (w 0x21c00a408f811e 0xe5e1cb8014810f 0x521bec37d0029 0x70400a41bd837a)))) (q (q (q (w 0x5c60b880148383 0x5207ac0f50029 0x21400a408b8116 0x6d60da8014810b) (w 0x521c9c3930029 0x5dc00a4315862a 0x5d60ba801482ef 0x520bcc1790029)) (q (w 0x54c048401582e6 0x25e0a980968123 0x14020b9c1530719 0x2b4305415382a6) (w 0x10a620280b6871b 0x17a40568535073d 0x10ce1ff860e885f 0x183a21ac405082d))) (q (q (w 0xb043db443f870e 0x113605b8cff0b42 0x77c13b824b0335 0x92e20581c68337) (w 0x113e061802b0955 0x2fb21e1c3c3082d 0x1a3a027c1f5009e 0x59c1754451881e)) (q (w 0xbae3d3879d0e26 0x5e2229c38b12b9 0xe2c6de4179810a 0x118628a80ca88ab) (w 0xf8200ac1510029 0x11be1a18151837a 0x139404183eb08b5 0x5ac40240838b82))))) (q (q (q (q (w 0x26222dc7fd1002 0x2b420b83bf08c2 0x12942af44618c32 0x105c1de8b8108e3) (w 0x55c06e4473815a 0x125420740dd82a6 0x11840eb80af01ba 0x1a1c28f40af8c22)) (q (w 0x112a06ec61107ba 0x55c0a9849508a2 0x2bc12a82d701ba 0x2be308847308c2) (w 0x47a06ec6831131 0xeec20b411f892a 0x11461dd841a84ab 0xedc24d80a50c21))) (q (q (w 0x55c1f044758fe2 0x11e620e800088ef 0x1fc41dc849b099a 0x126c23c447d8776) (w 0x7241dd87f10772 0x40cf88a688f3 0x4543a9419f8392 0x122600c83e0822b)) (q (w 0x1014209448d8392 0xf7c05085130953 0x11a45fa44ad8776 0x12f60b9802a8963) (w 0x10b404c84ff0c21 0x9d401989608983 0x1254308403380d2 0x2da263c5a100d3)))) (q (q (q (w 0x11da265c3bf077a 0xae42f8447781a6 0xed426581730936 0x132a26bc18b0196) (w 0xb6c052843b00de 0x13862d8893689b7 0x139642880431131 0x182446b81910141)) (q (w 0x103c587868f04a6 0xa4017811f0266 0x127c0c9830d0022 0x138419884a50946) (w 0x19540e74029926e 0x25dc32588ad0f36 0xbe3208ccf0d06 0xd84017868313d1))) (q (q (w 0xbe058802b0196 0x372058cccf0241 0x53c27080cb005e 0xc64477402f85ae) (w 0x2c4341879b102e 0x406e85030c82 0x2e04238849f029e 0x8bc239802f11ae)) (q (w 0x15e4304838b085a 0x171c065868f0b32 0xa449b85b3070e 0x2ba08fc61d005f) (w 0x47c115840f098e 0xa42708469005e 0x11fc12185368053 0x1a0c40b846711fa)))))))) (q (q (q (q (q (q (q (w 0xaac10b402f8b6e 0x1b7c06c83a102ca 0x27b40ef84df044a 0x2be065833d048e) (w 0x2bc06e83a7169d 0x150432a83eb11c2 0xd240b388ad13da 0x1e9c3ce82470e42)) (q (w 0x169419e81e90f36 0x14d408082850046 0x11fc1218ccf19f6 0x23f44668b4710a2) (w 0x205c3f988bd08ce 0xbc31f84690b6e 0x1a0c06580290056 0x23340fb8536805f))) (q (q (w 0x32c341846711fa 0x12340d780290b6e 0xbe017833f0886 0x134c000819f0839) (w 0x33e2057c4950392 0xb5429b40dd98be 0x1a0c08fc81711fa 0x32c1ec84130032)) (q (w 0x226406e8d128243 0x333c47e8851115a 0x48426587f10d06 0x37612385b70196) (w 0x374090c3870895 0x11a428981c90396 0xfdc27084c70052 0x226401a88ee81bb)))) (q (q (q (w 0x1c744524035902e 0x30611c80c1100a 0x30444a86c70ee5 0x2a466780350183) (w 0x68420e84ad0996 0x27b428180190742 0x5ec00083e107be 0x137c065857901ba)) (q (w 0x138426384950052 0x91c23183f70056 0x226466783da806b 0xde434188fd115a) (w 0x10340d083dd0032 0x47a06ec3310196 0x4844f68ccf0182 0x11a42db84df0196))) (q (q (w 0xbb41d840c18056 0x212441f862b02cb 0x3043fe8851107a 0x107420b83a1076a) (w 0x32c000850301ba 0x118c1fb84c7092a 0xd419f83310af2 0x306270802900d2)) (q (w 0x1240eb84a5061d 0xf4c22585b305ba 0x11a406088d707aa 0x1a401a8331098e) (w 0x235a01ac4e10052 0x95a024c5130952 0x13044244069876a 0x1a5c084823e8183))))) (q (q (q (q (w 0x1d643c484b30dda 0x1e6c166851103fa 0x101c1cf810103a2 0x23bc25f868b0d26) (w 0x214426085350c72 0x32c3f988bd119a 0x3ec11b40dd8b6e 0x18ec25f840707d6)) (q (w 0x426034887481f7 0x194c3288c0101f6 0x1504040866303f6 0x1d640b387af0a12) (w 0x16942db879b0f3a 0x135c1ef40818a6a 0x210c22181c90686 0x33ec04086930162))) (q (q (w 0x11a41ca8ccf09be 0x20631d83770196 0xeec41d813b1079 0x210c20b84bf0052) (w 0x3741bb80810982 0x11a41ca85a50b62 0x20601580cb199e 0x246a07dc1fb14b1)) (q (w 0x110c45280b10ca6 0x212407d887b00d2 0x204060863919f6 0x16dc26f80dd06ee) (w 0x16c42d2802b199e 0x2060658469072a 0x300428183b50825 0x1ebc3318653046e)))) (q (q (q (w 0x130447586930f3a 0x23f442688c906ee 0x137c1ca85b10102 0x32c66784690b6e) (w 0x20623481210056 0x3002060c4690241 0x14dc32984bf0212 0x3762db839d0ee6)) (q (w 0x19bc600806910fd 0x1ebc33186250ca6 0x232425f86930f3a 0x319466785b701ba) (w 0xed4096887e81bb 0x232425f80290776 0xddc06e841718ca 0x16c426f80810056))) (q (q (w 0x32c23480c1072a 0x12fc01488748213 0xe74053879d0c96 0x137c31d80dd0212) (w 0xddc0408c65199e 0x11a406083950056 0xa443d40dd8196 0x137c20488eb14b2)) (q (w 0xa60658ccf0b6e 0x21ec32980691801 0x10244758a590ee6 0xe541bb80dd0052) (w 0x11a42db84df0182 0x319401580cb199e 0x106425740298102 0x59c28182650a8a)))))) (q (q (q (q (q (w 0x26411787590dee 0x92c3cd87a70f3a 0x18ec25f85370c96 0x23f42d881f111de) (w 0xa44668b4708fe 0x11a42db808118ca 0x104a014c0cb199e 0x4302849b0996)) (q (w 0x12c401440698392 0xf82040c0350053 0xeec1da8345097a 0xef402440c1882e) (w 0x25c015404991ae 0xef4567842b0062 0x134c02484950996 0x1a420684170063))) (q (q (w 0x20402480c109a6 0x24dc1c380cb08d2 0xa41c58cff0b42 0x12601484950c22) (w 0x180c01484951395 0x126c2f840498092 0x1a60b980970a92 0xf22040c6830091)) (q (w 0x192a060c91d0ee2 0x333c31b80dd83ee 0x119c47e88cd0b0e 0xbc44141098196) (w 0x59c58b86270292 0x4243d3879d0e26 0x333c23f804910a2 0xac47e88cd0b0e)))) (q (q (q (w 0x32c2db808108ce 0x152424d80448213 0xd0c0c588e702e6 0x356c15884b7102e) (w 0xbc441837103f6 0x23342c3802b0212 0x23f423f80490b6e 0xbe065808108ce)) (q (w 0x22645fb83090715 0x2262084c3af0a92 0x239c1c583390612 0x119c47e85b71396) (w 0xd44418371092a 0x20423f80cb005e 0x119c47e85b70212 0x11fc01a888306e2))) (q (q (w 0x42601780cb0102 0xe9c1fd83ef02a9 0xb9c352804f1132 0x22f40848c0102e6) (w 0x1fcc3928b210b4a 0x1c041598049199e 0x23f40f885890182 0xd4441837108ce)) (q (w 0x131c42885b708fe 0x11a45a385b1005e 0x205a027c0810196 0xdc46ad804f05aa) (w 0x16242db80351106 0xbc263885103e2 0x23f42348b470b62 0x20423f80cb08ce))))) (q (q (q (q (w 0xce4473402f8056 0x220c13688ac809f 0x239a060ca530542 0x2264084c3390fe2) (w 0x180442840c18182 0x4940ad81268243 0x17c3d381070d5a 0x25dc058889911de)) (q (w 0x220c2ba88f3102e 0x23341b1837113da 0x25cc11781c68293 0x7c414287a70dee) (w 0xbc23d8453119a 0x32c2768b470c6e 0xa7c11780c082b7 0x1c7c307849b081e))) (q (q (w 0x161c0a4862d0e26 0x18dc23d8453119a 0x372060c0cb0a7e 0x56c40b80c10f4e) (w 0x161c31b802b0c5a 0x2d1c23d8453119a 0x484065802f09da 0x13b45a3847b005e)) (q (w 0xf0c14e40c18196 0x16d40d982d103b6 0x130422984170496 0x13b45a3847b0182) (w 0xf7a060c02f0196 0x139420e83310772 0x220c2f483ff0002 0x1c4c138860f034e)))) (q (q (q (w 0xbc261864b0f4e 0x12542bd86390c5a 0x13b45a384630056 0x30406588ef10a2) (w 0xcfc01888e68243 0xc624a80af033e 0x226427286751a51 0x10740d0804f10a2)) (q (w 0xc444183710866 0x48440b81c90002 0x1254060802f19fe 0x13b45a384630056) (w 0x205a018c0cb119a 0x1af2057c0cb0242 0x23341218aaf1372 0x7c43168899015e))) (q (q (w 0x205c060863910a2 0x9a41ef40af8196 0x9c44418331034e 0xac0578713168e) (w 0x90c55787a709da 0x14fc01788cd0822 0x30431c88510c5a 0x205c09080cb102e)) (q (w 0x105401840af8196 0x48647188ee8063 0x32c46688511132 0xce413488e68293) (w 0x30401884110292 0xc6057853f005e 0x4dc0b8843902e5 0x32c0c583b3033a))))))) (q (q (q (q (q (q (w 0x724018834307be 0x4ec21c8882815f 0x23f446684bf06c6 0x220c11482be82b7) (w 0x56c18d81af0122 0xf841b1859d0066 0xc4446688ef097e 0x32c16982d70922)) (q (w 0x2dc16d860d0af2 0xbc0e483df0936 0xc440e4849b022a 0x183c20e83fc822b) (w 0x2262000c02f0002 0x32c000811508f2 0x220a08ac1c907be 0x6bc17680d905fa))) (q (q (w 0x67405788ad026e 0xbc3bd81150766 0xd8c0e4834307be 0x333c00988990316) (w 0x2be26680cb11fa 0x4c44c863d01b9 0x1dec4668587199e 0x32c47e879d005e)) (q (w 0x37448a80ae81bb 0x67451e8136815f 0x132c2a482db079a 0x167424d851d0c1a) (w 0xd0c1ef80af112e 0x2be0e4802f0026 0x5f206ec3331131 0xc542f041378806)))) (q (q (q (w 0x125c3d4415b81ee 0x17c591897282e3 0x64e1cc866c8323 0x226209bc137089d) (w 0xb9c17288ad0b9e 0x22c2a48170833b 0x34ba045c31b010a 0x234c456417193e2)) (q (w 0xcdc40b8b690f7e 0xa3c1ac419f8026 0x6ce603864a834f 0xc1a0e3c3bb07bd) (w 0x5f20e7c303164a 0x68c3d480f510f2 0x68e04283bb07e2 0x17c14289b90b15))) (q (q (w 0x75e1ff844a83a3 0x1d220edc3ff082d 0x16421e86f917a2 0x24f40f8870d03aa) (w 0x1e9c37b86ad0f36 0x1d245e882b480b3 0x19644fc42178746 0x20a112c7bb11c2)) (q (w 0x34b43ae4083890a 0x40c083826507f2 0x1ea207fc05f01fe 0x3b2081c3250ec2) (w 0x86c40042298996 0x185c557421b900a 0x24f4391879b069e 0x105c1d0831d0e2e))))) (q (q (q (q (w 0x131420882fb0502 0xd8c31c88750c1a 0x21c4176825d0cce 0x21bc11c85c902da) (w 0x54c23083ff04aa 0x1264307422b888e 0x8ac11fc4170996 0x111c0a985c907fe)) (q (w 0x103420d41538d0e 0x92e0658cb68457 0x15e41d842538d0e 0x133443d86111002) (w 0x14a429182ed07fa 0xeec24d887110de 0x95e1d084cb076a 0x21bc40081071b39))) (q (q (w 0xa3e1ff8b188503 0x536149814d06b5 0x5320d3c3c5034d 0x2b4308414d878e) (w 0x15e463281bf092a 0xec4475429d84ba 0x1a0c35f84ca8543 0x70405b42ab87b2)) (q (w 0xf840e0846a8563 0xad61dd82ce8567 0x44a155c6890555 0x45c089c451081a) (w 0x1a0c1dd832b0d12 0x21a425542cd912a 0xbc22582c108c6 0x131c2d0877b0b62)))) (q (q (q (w 0xb3e5ab88ea8583 0x232412182270f36 0x29426542d18c56 0x1cc13b82d90142) (w 0xb042d889eb040e 0xb4426385a10ef6 0x8a2039c2cd0d12 0x81e05686110936)) (q (w 0x1a24039842d0d06 0xbc1c64073909a 0xcec1c586830756 0x251c19042c1892a) (w 0x18f426181070c96 0x6fc11c88eb05a3 0x974176862b0582 0x41c4a7800a8583))) (q (q (w 0x2abc3d386ad11d6 0xb04464824300be 0x18f431588b90fd6 0x1a2416680731152) (w 0x2e155837902ae 0x1ce20f808f02f9 0x2b2047c0d307b9 0x105c155c5e90086)) (q (w 0xf7428d860e8583 0x213434182c0859b 0x2c1988895067a 0x183c17b838a85b7) (w 0xbb415042f78c26 0x225431583b51152 0x2c16d83a10662 0x14a4040860e8543)))))) (q (q (q (q (q (w 0xa8634182a085b7 0xa8442686830539 0x2e344800b067a 0x183c04084cd0a45) (w 0x72447384cb0936 0x204c19f82ab0d12 0x1a2447342a18016 0x204c19f83bb05f7)) (q (w 0xcfc17d430f8016 0x11217dc00b1026 0x5ec344849b099a 0x213417d84cb038a) (w 0xcfc18788950542 0x14a2005c00b1026 0x55c0a8404587fa 0x1a0c0054151867e))) (q (q (w 0x2a626880a88017 0x23f2000c0010a45 0x1832005c00b03ca 0x244c32f417b87fe) (w 0x6fc67d80130686 0xa8c21041c58af2 0x37c20380b90d22 0x120c49688c9093a)) (q (w 0x183c38986e7049e 0x1e940ef81f903ce 0x192c3d083ff0f4e 0x22e43f584bb0d0e) (w 0x3734223887f180e 0x23ac08b825d0016 0xd0c44a8461038a 0x165c03889090026)))) (q (q (q (w 0xb9c57d8667072e 0x2c43f816d1152 0x18342bc8da8838b 0x1a1c48a83ff0f3a) (w 0x301c0e288130616 0x199c1cb89091b9a 0x2c43f816d15f6 0x7960df8460838b)) (q (w 0x1e740f2826f0c95 0x714426816b122a 0x24240b685971152 0x21fc6038afb1b9a) (w 0xed420d41c58016 0x71659f81c483cb 0x1e1211dc23b1605 0x9be0be80f506be))) (q (q (w 0x5d62018a0102e9 0xf72137c08504dd 0x2ec015826f0a92 0x2ac417e426f81a6) (w 0x5f409f80d906a2 0x360c265808502f2 0xda432982e70176 0x71447e800b10fe)) (q (w 0x30c09b413f8742 0x4fa09bc02b099a 0xac0e288fd0d06 0xf74069826f1152) (w 0xf5a09fc0bb01a6 0x69c05b426f866e 0x23f4344813e834f 0x71404d413f838a))))) (q (q (q (q (w 0xa8626584168137 0x1174225849b07fe 0x1334015844f0a46 0xbee04d82a3837a) (w 0x295c3e583ab1191 0x71447e8373109a 0xc3e005887f05ca 0xc562bc8cfb040d)) (q (w 0xb3c18dc42d040d 0x90c18a864b0f36 0xac18783ab1192 0x4fc6c18c0701a6) (w 0x2c43f8813038a 0xb3e44a82fb0136 0xbee0e2868311f9 0xdf404742cf859e))) (q (q (w 0x23243e788a9011f 0xa8c01588130756 0x21fc42680d30776 0x4fe167813f0016) (w 0x34c1dd833707bd 0x4fe04d82cf027e 0x113c293837d02e9 0x4fe17d813e82eb)) (q (w 0xbc30784ff0131 0x148c24d82a08133 0x1bf426682ab0132 0x2aba04cc895109a) (w 0x1ec412189150f3a 0x26440942a1980e 0x4fc6c188c90542 0x71447e800b10fe)))) (q (q (q (w 0x112a04cc895109a 0x183c150c3870702 0x13b4219844a8547 0xb3e24a8967005e) (w 0xe2c22980810e09 0x13dc3b1430f892a 0xc3c3ef85830472 0x24f435382cf1026)) (q (w 0x295c12287090e1e 0x118c15584950546 0xdd46c188950132 0x23f4005887f027e) (w 0x177204cc84d038a 0x1ab4185835d034a 0x90c55787a70e26 0x7146c18c071192))) (q (q (w 0x4fc005887f01c6 0xffc46b8660859f 0x118c24a82a3080a 0xeec0278813059e) (w 0x10da151c84d0132 0x204c13889150f3a 0xeec14e82a3009e 0x360c603884d0132)) (q (w 0x4fc005887f038a 0xf7c09c84ca8133 0x204c1a186fd099a 0x2c43f80d901c6) (w 0x23aa09cc099027e 0x24543ce88c90d26 0x4fc1ba8139125a 0x21fc0e28d8311fa))))))))) (q (q (q (q (q (q (q (q (w 0x2e04c831b0016 0x26400582a10ef5 0x113420685288273 0x16c4202839511ae) (w 0x1dec26384950102 0x225409c800b0636 0x2e04c81c511fa 0xeec19b8a1911ad)) (q (w 0x2c040c337038e 0x235a005c2fb0132 0xebc1bd826f0782 0x11541144099866e) (w 0x2e04d800a8273 0x214204dc3c50869 0x32c40b413f8196 0xffc27f843e838b))) (q (q (w 0x9be316842e8453 0x144214ec43f0bc5 0x126c14e42a38b5a 0xb3e1d888ee853b) (w 0x2b430042fb85da 0x104c5ea8036862b 0xb4408383a1045e 0xde60382e51336)) (q (w 0x69a192c5b916c5 0x222a0a6c293029a 0x18b40e641a78026 0xa4e19c82b2839b) (w 0x148c0bb84270269 0x13340618137089e 0x56c546802b01a6 0xc3a09ac0d30176)))) (q (q (q (w 0xcfc23b4177815a 0x117421385928667 0xce422785230266 0xac06984cd0186) (w 0x2f605e82508677 0xad20e3c339038d 0xeec027435b8606 0xd86188813486bf)) (q (w 0x126c249843f1631 0x126c00043698556 0xa2400d8324870f 0x1d7412886ff1b12) (w 0x50c0c281d30146 0x211c3f0891f0e1a 0x1a9c4998351069e 0x194c141893d0e42))) (q (q (w 0x13400387090e1e 0x2e41b4837505ca 0x18b41d083b50996 0x2f200dc5890c7a) (w 0x1f841318265074a 0xb02051c3110576 0x6e00583610036 0x7241df83870995)) (q (w 0x27c0ed8b2c817b 0x72426680bd030b 0x6e00d87fd03a7 0xf740edc29d0995) (w 0x104c15082cc84c7 0x98c46b83bd0507 0xc0c0d787fd0556 0x12dc05e401b8036))))) (q (q (q (q (w 0xd9c14eca670513 0x6bc44183b5115a 0x102c20b42cd838a 0x2d1c2768118864b) (w 0x46647784bf119a 0x46419282390145 0x1c3c49e86a70e1a 0xa5c53389550e12)) (q (w 0x7d42c4863d06c6 0x4661928b468147 0xb3426680a307b9 0x7240d7888306c2) (w 0x2c00d8851038a 0x28e26680bc8037 0x116408584d90ebd 0x1c3418f83510696))) (q (q (w 0x1c843ac81670a12 0x192c3cd879d127a 0x140c4078001096e 0x194c155849b05b6) (w 0x1ef440282ed06da 0x132c05c80a3100e 0x18b41d083b5077e 0x7c42c485bf0c7a)) (q (w 0x6c16080d30016 0x15142718782817b 0x29c404834b14ee 0x4e43ac81d502ce) (w 0x192c29b879b0f3a 0x140c291880f096e 0x126c30782db005e 0x28c3de88050556)))) (q (q (q (w 0x18b41da84cb0396 0x7c42c485bf0c7a 0x29e05e800b0036 0xb0205ec4df0add) (w 0x4ec42140a7814e 0x21220eac4b709a6 0x7541878843039a 0xdcc48a879d015a)) (q (w 0x20ec19681fb142a 0xcfc24441cd8c7a 0x29c3fe81c9039a 0xa72053c01b0016) (w 0x220c1da88ad0bb6 0xf7425f873c839b 0xc44b388cd11de 0x2c1998883039a))) (q (q (w 0x5520e6c1c910a2 0x28c0e24155850e 0x12fc4e841d5814e 0x233419f888311de) (w 0x754018896711ce 0x21440e28589039a 0x6e005801b014e 0x4d2053c3bb0119)) (q (w 0x2ec05383d90672 0x7d414487a0814f 0x221c437836705ce 0x4d62c483b50776) (w 0x2c3444582290755 0x1e84448809f097e 0xf7c1bd83391ad2 0x73626681c907ba)))))) (q (q (q (q (q (w 0x11440eac3ff0fcd 0x13340e684130a4e 0x7242c481f506ea 0x734027886e839b) (w 0x2c0d780a7026a 0x34c05d83dc814f 0x27c114844a826b 0x2c40d7c4950a46)) (q (w 0x24543ce8451096e 0x16242ee804d0436 0x7d409a83750ae6 0x2c1ad88010776) (w 0x73620282548163 0x200c058821b91ae 0x1ff2053c01b014e 0x2262058c83d06be))) (q (q (w 0x29c143c1c506be 0x21ba053c01b0162 0x12fc44540b18666 0xcec144c89112ce) (w 0xdcc52c8d5b09be 0x7c42c485bf0c5a 0x13c058429d8016 0x28c053801b053a)) (q (w 0x356c26f82888163 0x16fc316835f14b2 0xa261bb81f10b12 0xa241af814f10dd) (w 0x6c00580a30162 0xd7c41e40b1814e 0x15ba058c01b0162 0x356c0a7c4df0436)))) (q (q (q (w 0x16fc316837314b2 0xa263fe81f10b12 0x2004198821b07bd 0x2c440183bb0512) (w 0xa1c053801b0016 0x41c629401b8036 0x29e28188a50986 0x27625b809d0485)) (q (w 0x2002c0050411 0x2c625b8243092a 0x9445a88b310df1 0xbb43298b4d0e1a) (w 0x1d6437b8847014e 0x192c3cd87a7127a 0xe842c4862d0162 0x126c16d40a78c7a))) (q (q (w 0xefc1da80a70556 0x29e26581cb0172 0xff4249843f1619 0x75429442518936) (w 0x29c24d825105b6 0x29e00584cb0396 0xf7c1ee83030689 0x10fc1c08b0c84a3)) (q (w 0x146c16084050c1e 0x106c08b825111ae 0x6bc12140a7814e 0x118c04f41af896e) (w 0xffc1378b1910ea 0x1c4c026887b04aa 0xdec0d7864b0f4e 0x301c2c4862d07ba))))) (q (q (q (q (w 0x86c1dd813506b6 0x114400d80a70016 0x2122026c01b014e 0x10fc59640a78762) (w 0x132c1fe849b0926 0x183c21f869c835f 0x86e46b851b080a 0x61414284631085)) (q (w 0x20ec5b489150f3a 0xf7c2ee835b00f6 0x6bc09a821b04a2 0x45c00588490c76) (w 0x2b40df80a6835f 0x72c24d82ed05b6 0xeec265883f107a 0x2c31683a1076a))) (q (q (w 0x235c2288250814f 0x6bc0538413080a 0x13600d8117009a 0x8bc4b98c7f1115) (w 0x2dcc09c840f053e 0x1e7449e86f702ce 0x14dc325879b0f4e 0x16242df862d0162)) (q (w 0x72c1df83a103e2 0xeec53c83fd0996 0x126c05682da835f 0x72c0d7809d0a6e) (w 0x192a04ec5bf0996 0x130c08381af9982 0x2c04e82c0837f 0x94629b80ec8437)))) (q (q (q (w 0x16fc10d88910986 0x3ea10dc00b013a 0x14dc1b980bd817a 0x26c076818111ae) (w 0x16242df862d11e6 0x53c3b940fb8016 0x22941b6865302ee 0x3ec25b84c30486)) (q (w 0x134005809d0436 0x16fc128801b022e 0x6c026800b013a 0x15e42bd8206813b) (w 0x41c0a7c1af01f7 0x18b428188490986 0x641ee41778c7a 0x2b446b832d1076))) (q (q (w 0x5dc0538413080a 0x6415a40a78016 0x3ec2618d5a82ef 0x20ec0fd83731092) (w 0x274053883d02ee 0x6c005804d0b7e 0x140c0df88ee809b 0x22b204ec8990c7a)) (q (w 0x18b41d083b505f6 0x274053c41b0b12 0x2c2c4862d1132 0x27600d804d10a2) (w 0x2da418582970009 0x130c32587a70e26 0x162431688ef026a 0xeec00d88510016))))))) (q (q (q (q (q (q (w 0x2741ad8883180e 0x18ec0df409d809a 0x2e120c0c5890c5a 0x9c404385b707d2) (w 0x47c1d48b47119a 0xffc1378883016e 0xf0c479809b01da 0x1c4c20681f1022e)) (q (w 0x1624261864b0f4e 0x22641dd862d0c76 0x140c47780310302 0x2c04e801b10a2) (w 0xcc42404087809a 0x21c456816b1106 0x1c4c0c088990776 0x130c31d864b0f4e))) (q (q (w 0x18b4281840d11de 0x21440058589022e 0x21e04e801b009a 0x114442880a71131) (w 0x2c00d804d010e 0x1361a18c428037 0xd62043c1cb099a 0x131a04ec37b0462)) (q (w 0xdf41ee40a7880a 0x6be203839a823f 0x5141a784e902a9 0x194c38b87190e46) (w 0xc6c1968262828b 0x132c0e588031002 0xd0c19e83bb07fa 0x28040bc4155879e)))) (q (q (q (w 0xbc12b41798056 0xc6c24d860f065a 0xed43188179011a 0xeec1fe84cb0396) (w 0x2c00d83cf067a 0x1c4c6b48ac682f3 0x192c02487a704ae 0x2c407d849b0c1e)) (q (w 0x5540bc807b06de 0x2c318825d067a 0x72c00d83bf076a 0xeec53c83fd0996) (w 0x95c19688028163 0x183c0008049099a 0x2c318831b0936 0x11dc1fe81cb0776))) (q (q (w 0x2c435f80bb077e 0x4020aac4cb0036 0x18c418d825703f6 0x5e62df84cb0396) (w 0x5e425b87510485 0x11dc05d81550056 0x2c435f81cb0016 0x76a0aac4cb0036)) (q (w 0x11b404b417987fa 0x6ba016ca4b005a 0x203c404865305da 0x14d43188803100a) (w 0x8c0a286ee835f 0x1f8c45288c505da 0x14d43188891116a 0x5944a980b4828b))))) (q (q (q (q (w 0xb40d7814504be 0x131c3078001096e 0x5cc18d80fb0936 0x1afc1b1815502f2) (w 0x140c1fe8a790162 0xed41d0800b0c62 0x2e400d83bf0776 0x21c2000c4cb0396)) (q (w 0xffc324402d800e 0x72c24d82db0a52 0x7ca000c0010996 0x2c62df8631017a) (w 0x1d642818abf10f5 0x18c431c864b0f36 0x4040fd880110de 0x3ec20d80b58b7e))) (q (q (w 0xcd41a1809d0636 0x235c0538ad8817b 0x2f40f980b1065a 0xc6c1a1809d06ee) (w 0x2c6047833501f6 0x29c20989770169 0x28447380b5880a 0xc6c19a80b10bae)) (q (w 0x1dec4bb40b181f6 0x2f61a1856f005e 0x9cc0ec80890895 0xbc114860f0c26) (w 0x342044c49b0a46 0x183c30882b904e6 0x203c1378808828b 0x21d4137887a82ab)))) (q (q (q (w 0x55600581550616 0x126c044814508c6 0x10341a1833d016e 0x1ed418b84b48113) (w 0x200c4048551080e 0x51649f8759101e 0x21d443d84070501 0x101405381450616)) (q (w 0x4d403d85030112 0xcf41a183dd04ba 0x192c3d387130f36 0xc6c31c800b01f6) (w 0x125402485288113 0x22420981550ef6 0x1c4c09a8343067a 0x2c07d864b0f4e))) (q (q (w 0x18c405e831b0c72 0x97403d836f0ca6 0x12609a800b0162 0x235c1ea84050505) (w 0xd0443740498092 0x4043cd81fb10e2 0x3ec31880bd0c96 0x2c418d85350c72)) (q (w 0x235a03dc5bf067a 0xd0c024807b016a 0x3ec18d8001067a 0x282024c00b0036) (w 0x2040008049086a 0x3ec16740018036 0xd0c40b800b0c5a 0x6c19e888305ca)))))) (q (q (q (q (q (w 0x23e2024c3a10002 0x34c1ee836301f6 0x1ee16a8883026a 0x1e7407d82d50c95) (w 0x18b404e830b122a 0x12403d88830c7a 0x226419e8343102e 0x226005801b0002)) (q (w 0xb544e8857b0635 0x205c024807b0112 0x6c19e83431106 0x12600088990016) (w 0x2b7403dc0870389 0x1ea043c89911de 0xe8431688ef0762 0x22641da88ad05da))) (q (q (w 0x6c00084cb01f6 0x140c0a7407b8016 0x235a044c4c30c5a 0x22420983df080a) (w 0x205c477863d020e 0x2264024807b11ce 0x6c040800b0002 0x3fc09340018196)) (q (w 0x2c6200dc58900be 0x10ea024c4f902a6 0x13e40eb407b8e8e 0xbac32540898c1a) (w 0x168403d83de813b 0x2c61cb846e814f 0x104a05ac09b02e5 0x10ec0db84050a2a)))) (q (q (q (w 0x4c2d080a700f6 0x1ee00080750686 0x402053c6891105 0x2f60fd839712fa) (w 0x1c4424897d190d 0x2c36180bd0976 0x33f405ec3970002 0x369444c40fb872e)) (q (w 0x16fc3d382af10a2 0x18b4080864b0f42 0x5160fd86390af6 0x12ec14a832d11dd) (w 0x3ec05386c3028a 0x6f40e380010016 0x62406b40fb80f6 0x1a9c2dd87631232))) (q (q (w 0x1c243878c87127a 0xb944aa80171a52 0xeec2e2401783f6 0x53e0e681458672) (w 0x441e800313a1 0x53c41d800b0af6 0x7a001c07b01f6 0x255400b8709127e)) (q (w 0x1f4404e40178016 0x41b88017052a 0x7c431c857b0c5a 0x281408040178016) (w 0x7c2db823e803f 0x21bc00fc2ab03e2 0x2c20a8001002e 0x51405a86a4813b))))) (q (q (q (q (w 0xc0a7809c816b 0x132a001c0fb022e 0x139c450409d9bb6 0x249449040fb86d6) (w 0x60c03d80030032 0x132a03dc07b0002 0xe4419f83d90152 0x40425d8cb08153)) (q (w 0x42c0c6414583e2 0x1e9406b81a9074a 0x23bc25d864b1762 0x16fc2dd87f3115a) (w 0x18b40218239028a 0x42e0f886390af6 0x3ee44c80fb110d 0x2a4136810b029e))) (q (q (w 0x4005815100f6 0x1c43d040038006 0x20ec36184c503f6 0xe5c05886a51086) (w 0x69c15489d080f7 0x2a62bd884310ea 0x25b43a28429082d 0xf4403789608163)) (q (w 0x342405883bf0996 0x42e1c183430026 0x1dd4389830101b2 0x7ec31685350a86) (w 0xc2bd807b06e2 0x8846b4800b0002 0x129408541458026 0x5160a285b70cca)))) (q (q (q (w 0x27440a2814f1079 0x15ec03d80a9098a 0x2a6000800b0006 0x13d421d84a711bd) (w 0xef41e8806f009a 0x25c05880130996 0x33f4085838301e2 0x1ec054883b0686)) (q (w 0x2c2bd80030002 0x97435280bc809b 0x2444096407b872e 0xdc400b84c50a6e) (w 0x5e000800b0af6 0x1ee08b807b029e 0x14dc15585b70c19 0x21d4262814f10de))) (q (q (w 0x13412e841100f6 0x13600180010016 0x1ee466832d034d 0x11bc1b1813b14c9) (w 0x2992054c4c50026 0x1ec26280a913a2 0x60c05380130af6 0x2d41be86a480f7)) (q (w 0x4ac0b58899115a 0x1e9c49f87130dee 0x131406d83a90f36 0x7c431c8689119a) (w 0x2c02680a700f6 0xf62026c0030002 0x23d4026407b813a 0x2a6221804c813b)))))))) (q (q (q (q (q (q (w 0x1124108823d0f0d 0x14d449f82411b1a 0x2c62dd84070c5a 0x27400080a90305) (w 0x2d634488cc8153 0x9b40a7812101f5 0x2a405a868902a2 0x4001804d013a)) (q (w 0x65415840038016 0xdf404d83dd0836 0x25f4184404d876a 0xe5c0a5808d00e2) (w 0x1c4c13d82f8813b 0x36a4038c7a700e2 0x15ec31681fb013a 0xe5c67e409d8c72))) (q (q (w 0x112a04ec09d0153 0x20241c185a102f6 0x274418484c50b6e 0x15ec3fe814b1006) (w 0x3ac32540f186e2 0x18b407884c901c6 0x1832075c6390af6 0x168464580f1851e)) (q (w 0x58c03f82168217 0x16940b088e1044a 0x1f343328b1909be 0xd243cd872110e6) (w 0x1fe176836b0f4e 0x42c43a80831916 0xe0c3d1883b035a 0x2fc0f481fd10de)))) (q (q (q (w 0x15ec6d4879d02ce 0x3ac31688010c72 0x2c0008003013a 0x21c41bf8cfc8217) (w 0x274075810b025b 0x42e00580010006 0x8c03f81e90475 0xe0c07885a110ea)) (q (w 0x1e6c41d81ad0a6a 0x18e42bd862d1b52 0x42c09685c10b6e 0x274075880110de) (w 0x8e00080030016 0xcdc12a85e90651 0x1e6c49f80230776 0x18e42bd862d1b52))) (q (q (w 0x274075883b1002 0x8e00580010006 0x974001814b0179 0x18e4038864c80ff) (w 0x5c03f407183e2 0x400580710296 0x7c43a40178006 0x2c6200fc1f10256)) (q (w 0x9541ff80718706 0x24fc37b801f10de 0x19341d4879b0f4e 0x7c400b81f31002) (w 0x2c00180010046 0xb2c02640178c72 0x1e9c3898531115a 0x18b434488171b52))))) (q (q (q (q (w 0x5c05386390af6 0x5e00180010016 0x704265401f8db6 0x55c011c3d907c2) (w 0x106418b812680ff 0x9ac2b18561044a 0x1c8417686450a6a 0x1bba04ec57d127e)) (q (w 0x104a05ec2ed0e92 0xed419a40eb934a 0x1fe19e807e8217 0x60a081c3bb0205) (w 0x3344094407f80fe 0x4a62d0827f0096 0x2e424384cb01d5 0x27434b85e9017a))) (q (q (w 0x24f41b581ad02c2 0x12ac06c8d7a813b 0x20c04e84df09aa 0x7f41f48129119a) (w 0x4042a081df03d2 0x22f43f981ad0a6a 0x1e6c3d1833d0d12 0x59c3d383490d5a)) (q (w 0x192c3d287690f3a 0x18b426486390af6 0x27661081288107 0x27446680b111dd) (w 0x1e6c3d386ad0106 0x6b431682ed0c96 0x1a24428833d117a 0x18e42bd8cad0992)))) (q (q (q (w 0x1a24081407f80fe 0x42c4564083867a 0x2144041889900fe 0xc00b801f0d12) (w 0x22b203fc0010016 0x24f406b804d169a 0x14dc5d8879b0b76 0x1fcc40b84c90c9a)) (q (w 0x7c431c857b0c5a 0x23434482390086 0x162041c157056a 0xf9c5d1405985da) (w 0xcc4195819101fa 0x78402c80fb0776 0x7c41d4857b068e 0x1bdc29b85c10f36))) (q (q (w 0x19343d386ad16fa 0x1660d684c90c72 0xed447982c11131 0x205c45e8059115a) (w 0x1fc34480830fe6 0x2c0018017003e 0xed407640038002 0x7e1df80ec802f)) (q (w 0xd8c1b9846f10a1 0x2b409c88cc80b3 0x161c26287a080ff 0x20e428807f033a) (w 0xac204eca450f41 0x6e400040ad836a 0x642ba40038006 0x132c04280148033)))))) (q (w 0xc05d83b5077e 0x2c605d846e802b 0x132a05cc0bb0525 0x3702075c3a111ca) (w 0x2df45d9862705d2 0x59c2d3850b05fe 0x1e9c3ce87130d5a 0x1db)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15301853280),(1,15301853229),(2,7010609527556194172972),(3,837725059920863261),(4,589388335057454952133867926710815362842630),(5,1867876),(7,1135006622168350764),(8,1327236),(9,12282306713),(10,8412575573111246667804),(11,12550389862),(12,99517077856296),(13,29964084456705926595331154315251137732526836228112),(14,427412432494233002523461965661257422913540),(15,10671341670),(16,855786745215320108),(17,103366442074140),(18,129758144307302),(20,1067474621144481888),(21,14831845404),(22,837768493515882525),(23,15906611296),(24,8154217553493519761453),(25,455616946817559589213833470085),(26,1067474621212041312),(27,255943101951471921175421044247331725094935138885083161),(28,15638241382),(29,7646725943238417530594296628322328),(32,855768048282796072),(33,60480052191273),(34,72241435226220261983371360),(35,13423403111),(36,76472712362207137652613149),(38,12550389788),(39,104465886814304),(40,11585127268431583174698),(42,89464311009550906924777497),(43,15369412761),(44,76167971614156910477246492),(46,6652887872659338177943479205044241),(48,139102986403884),(49,1459208065542299652),(50,8117540274967357423712),(51,1783452393560965153),(52,343038525044606716566057147367640258682909),(53,13909308950722971746326),(54,2072604),(56,139103925862452),(57,7564011834921724510236),(59,68176432513068),(60,900803498022609028),(61,103366442295422),(62,900812294652502148),(63,1134976383652249672),(64,100616656371808),(65,41873237757874871184797006013521002532),(66,79724055724060),(67,343034869221296341116695712886908095209501),(68,1139540463667880062),(69,9298001263803823915036),(70,103366307266588),(71,104466154782748),(72,918813498284212253),(73,93701049016900012550373431),(74,100617461989524),(75,918811848412078109),(76,842273746974408748),(77,12550791294),(78,623959260337599361537922187300),(79,118761014427744),(80,104465954095200),(81,105013629141088),(82,1076488965479981159),(83,138550545489972),(84,139100300935196),(85,102816686481452),(86,11678261276),(87,995388436650098784),(88,92919000563740),(89,11400659858483430514741),(90,138551887667272),(91,11678236816),(92,100615581958172),(93,12683935772),(94,65803073593366065272345363564579569668),(95,1603340847884836900),(96,8154019383015287554093),(97,10268876828),(98,110513200898150),(99,8560118005451669413932),(100,3991973601328988202465252016508808760349736964),(101,2072672),(103,88520954478620),(105,10805313564),(106,990906277969002591),(107,311994441502340579984106831878),(109,1693408991134523433),(110,1135006623242092598),(112,103366240075797),(115,120959768772704),(116,12550840364),(117,6288019908311988491096477866860548),(118,282115489090807094448007932535624848324107953475059718),(119,9297974253752878801020),(120,8707908150066724978740),(122,10000310300),(123,12147925020),(127,29964084217147140282990476037035414100561545584656),(128,486445391383560228),(129,76169115861799012075028604),(130,12282404892),(132,100615582777440),(134,138549740429352),(135,6288235307460345269194200354848786),(136,8322285654),(137,824242304826982496),(138,547234786737923650167791124576),(140,9298077851935658967142),(142,93096623014071848424349721),(143,104466155307036),(144,76166901892178209831051305),(149,7261835529744121383076156460572708),(151,109961968525449),(153,828746454008922208),(154,104460047450140),(155,68916151262428047923216412),(157,30528623901022121380716589),(159,92367299018792),(163,103366241099924),(164,60453006352247203044302944),(165,139100503080984),(166,842252303611559964),(167,12282175614),(171,12685058076),(173,12147064860),(175,108202698242185890940477463),(179,3416421),(180,31243254980791500466034391425224895981476261675036),(181,1387141124380270633),(182,16980476091),(183,15772459110),(184,76169263440255201379000444),(185,9298010295745848385565),(186,37887460544833455981106699753591930908),(187,824258248886435880),(190,8117414157133011845148),(191,12617969311016988975135),(192,3726665689086749384729),(193,138549740183592),(194,65289004778630691848716328),(195,57430765657768960929833112),(197,103365435662432),(199,110513737883817),(200,49187115389203436296807182495226527769),(201,1139539910958252076),(203,470474041341872926701439352935),(204,102816619429932),(205,70124486700662825960652837),(206,9297920189663206088755),(207,51180957536385377966152301484897116189),(209,41874495423275225463100411389667541020),(213,999913480244166752),(216,29015916919841163728519174),(217,206715971502168),(218,10805829660),(221,10805829728),(222,10805780508),(224,10805714972),(225,7416419872881676959840),(226,83571205996568),(228,10805780576),(229,10805715040),(230,12282355838),(231,9297987774996785627180),(232,35667038249723614080606233),(233,756688858494271528),(234,8818539062814829183030),(238,1031425481080111148),(240,15237474508084322050083),(242,14899699838),(249,98966247776308),(251,138546787328073),(256,8117468195930493427781),(257,846770199441014828),(258,92919806844972),(260,104466222530656),(261,99516876611628),(262,125905155678252),(264,14499631789826468495405),(265,720655664368648288),(266,125905424130092),(268,103366375415904),(270,103366240804908),(271,125906430894124),(275,1693417238478528537),(277,104464275980384),(278,103366643867802),(280,7010609527555388866604),(282,1540287703718486089),(283,522474187932753993),(289,13422501913),(290,93091900318792670742159401),(291,102816686710880),(292,109959485063240),(293,98964570112052),(294,12148048025),(295,905324691513966745),(297,12080635956),(298,15973408894),(300,534850550051491080441796223129),(301,819750800901554279),(304,5679540209184379206906459680145433),(308,1062977068227551328),(312,11363433064927097757721),(318,29319144620534637137338409),(322,1693418337855938585),(325,13134550210373220933668),(326,96218744381484),(328,1071986469458272300),(331,103912170799148),(332,71333338724297258704887852),(333,1396176911071617071),(336,1941548),(337,1648386740299612203),(338,1067479017848209452),(340,109957673066568),(341,131400095686697),(345,103366442541084),(346,103366375415934),(347,130304812867628),(349,170436516552711),(350,1062952877562298412),(351,1062942981554798636),(352,104462060806185),(353,1062952877159448620),(355,6288019926748107240219572781129732),(357,11363649242107526488089),(359,623959260780352745603988865049),(360,35062686083434985159966745),(362,138546787328025),(369,990899682308989024),(373,933438225419053302683888025606),(375,309501634506944846412076318742),(376,11363464594523139973161),(379,1062963874758058025),(380,1387141674136010772),(385,12685058092),(389,11364221272378262659097),(393,16980090924),(394,129753714507878),(396,15237433991081509568537),(401,100067035111527),(402,129205367980134),(403,1044945076995088553),(422,16980025388),(425,3726638649896664899604),(427,589329583776905051226273276001),(429,100617461678124),(430,10330505466592283009044),(431,100615582629984),(445,12685107244),(446,12685107228),(448,15906480172),(449,2072781),(450,98964368785460),(452,55012766084243060171284505),(455,108202919603130170765549609),(457,139100904849436),(459,16980090908),(463,4280140077691052941385),(468,4353895527688316682276),(469,120959769247840),(470,8449509610150335684704),(472,35062686083438833786306585),(474,12819325054),(477,12819292286),(481,130854434562174),(485,1481749156376412248),(505,35667591683584768331816985),(506,6003848280394318659732448968122391),(507,1876169),(511,16040943742),(514,16040452222),(518,122606217838688),(520,1049464070926041191),(521,130856783429758),(526,14966571135),(530,16979329068),(534,15637749862),(536,855785096552390808),(540,101167217844377),(544,4706036548646205154048640199483489),(545,12148088985),(546,99517144924204),(549,1917132),(552,14899667070),(557,93094151109862168509915160),(561,14564270176),(562,846786654057158914216630214678),(567,103365435662364),(570,70730720596994150617636960),(572,972882535154655328),(574,860288144880377952),(575,15905816620),(581,16980353120),(583,855780147877691494),(584,14027432032),(586,14027399264),(589,14026940512),(590,941364485729419361),(592,124825317342716425280978979),(604,591805463265170987071151603815),(613,12818972798),(614,14563876960),(615,1044961021389996076),(621,4848075321335879811939093366120551),(626,9297978760649094578279),(643,8052879218775196961843489800429574),(647,2576128491667288936085706539925510),(648,1648386740300103726),(652,12080619637),(657,990910679237263456),(658,999920078052524128),(659,999920078052130912),(660,999920077515260000),(662,125907236102188),(663,1031427678157185068),(665,103366375317600),(670,2072620),(676,12819325072),(677,10921215660898096848934),(679,130857723044009),(685,125908041408556),(690,32702415020820246538978403044664498974983547043844),(691,127558718431328),(692,1387177408666705956),(694,109962437927015),(698,12617949337),(713,1026932878649893001),(721,94019519832167),(723,11363649242107258019859),(725,15237542093419243724850),(747,102816686014508),(750,104466155307052),(754,1139541009932648492),(759,1603338098971279396),(766,129207985578148),(767,15571132621),(771,8781713157801026650156),(778,309516445692932055387276156969),(806,13872483023717459632153),(815,110512261349529),(823,26599061526401721494249513),(840,14499438098204019703812),(841,1693417238478643273),(843,14647012050793696116740),(844,1765436344710070278),(845,1396146124611698710),(847,15089733908562725355524),(850,12617965721),(851,3481897),(853,15053106174029839482925),(854,3547417),(859,126034501605920164077404172),(861,29319144589005041095122969),(862,89464311009554755215458329),(865,100059115315228),(869,11363649242107861999621),(871,3514649),(877,2072757),(880,3481959),(883,3514697),(890,1387177408666705940),(891,3547433),(893,14610298713230186733602),(901,16980082784),(905,3547445),(912,3383611),(913,3416379),(917,16980025440),(918,3187055),(929,125906229469350),(932,14610105065593773359110),(940,3383639),(941,31435871731112846156939289),(947,15237474527328661594185),(951,11363757328498919055396),(957,129755862343776),(967,56826413437436037103419544),(971,100066430844982),(976,3837319117087701352484),(980,138549337817212),(983,3416445),(984,93091900318792670742028313),(995,6715348961458999623708),(999,2693490376279687766041),(1003,1004366495490957385),(1005,3726571098101277630489),(1007,31133086752279891898900521),(1010,163421989087109479419942584324),(1016,12819292304),(1063,12148088997),(1072,93091568002678666652000276),(1083,103366643875936),(1088,11678261401),(1095,1135035763789889564),(1099,129757741711529),(1113,9298077850286257127468),(1131,11678261344),(1132,900823291916361865),(1139,104465953923168),(1145,12550856885),(1157,11437553330685313736729),(1162,3416373),(1163,3088693),(1172,13872419971122042691637),(1174,11363716799950899027988),(1177,3481957),(1181,8707894628271988703377),(1182,3383607),(1183,3383655),(1197,11437445230550093021225),(1199,11363716799401008930857),(1201,11363649245956354228269),(1203,120959769190496),(1209,10920801276951391404057),(1211,13423018073),(1226,56826413437436036969136280),(1229,11437373172956055093273),(1233,1049448671051579432),(1240,3837319117087835594788),(1245,6715371477258046119973),(1246,125907840041101),(1248,11363716799401008857117),(1290,11363757329598632009764),(1305,1031427681110368419),(1314,138546787393625),(1331,3726638652645578285097),(1335,12752224289),(1339,107598678072269438676475945),(1341,11437445230550093045801),(1343,11437733491713040113714),(1350,6936795525814294937752),(1358,15973720269),(1367,13872483031963193122857),(1381,14647012061241271173124),(1383,905311496300535948),(1385,109961364119641),(1388,900819991233503286),(1414,128656552149046),(1415,101167352037528),(1420,128656552132660),(1430,128656552034344),(1441,100617462030484),(1443,138554170245244),(1451,124825391300854247319855129),(1458,906261573916629308199628251172),(1460,1387141124380139545),(1489,22972247214591635689095172),(1496,292188911957437679612085977124),(1497,84628386370166254490329113),(1536,138550947840058),(1539,119),(1544,8560320675682312200325),(1557,812120101421584147895967424520),(1564,15237474524030059462678),(1567,3800421132487614603289),(1568,107598235323386771469148165),(1585,119988322805682997972582406),(1607,1139539913710534820),(1622,138548666441752),(1625,54503702640835042062978554688285376516),(1637,2072813),(1638,16912908405),(1652,113945095817803035383988232),(1660,11437553339481406758953),(1662,139100838854708),(1669,10920801280799883427865),(1681,11363716799950764580883),(1690,1134975279509479447),(1694,89464348038143194538729480),(1716,102266795630643),(1725,693322588901678085263855919124),(1728,93091568025197764837351449),(1733,104465887043750),(1734,13208332681419566948390),(1738,1031425481885687944),(1743,31434764804860238193000473),(1744,30528070440149266311970841),(1748,13872483031964267061273),(1768,93094151118840774288384036),(1779,2072796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2446910 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3ee38986ad033d 0x17ba085c0030a79 0x1a9c37088cd0256 0x1c5c38d8acf02ce) (w 0xe842658a7b010a 0x7d40de80bb07ba 0x462094c0b91132 0x30c05d81bd00e6)) (q (w 0x21440de8129002a 0x220c00180c30162 0x153a00ac00b0216 0xdc477411988fe) (w 0x101408c88cd008e 0x6d405b87590992 0x1b2c07583dd0382 0x24f445e87a70e26))) (q (q (w 0xcdc44c82e50f36 0x205c6038da90046 0x220c31a80bb0af6 0x214423f8314806f) (w 0x54000800b006e 0xde001810b10a2 0x11e0d28073168d 0xd14011c0bb0045)) (q (w 0x1e3a075c25d0622 0xb9c19788ad0b46 0x46c69e41199106 0x46436582ff1746) (w 0x97431a87f301fa 0x220c40b85a703ea 0xba40298ba28233 0xa8a029c2ff024a)))) (q (q (q (w 0x2ec42b184a10592 0x2e8c39782330e5a 0x14c07282f500c6 0x18d43f982eb0232) (w 0x1ab43cd893f0b12 0x1e9c38985a70dee 0x301c1d484570a6a 0x220c0fa88170202)) (q (w 0xf740d2819080a7 0x1ab405d82b300a6 0x7d41dd87a70dee 0x68a029c883102e) (w 0xb9c456814d0382 0x132402940638176 0x301c32680eb1132 0x11c0c84053902e))) (q (q (w 0x132405d832500fe 0x19343d386f70d5a 0x14c06c88990776 0x3ac44c806305fe) (w 0x7d432687a70e26 0x400a8817006e 0x220c31a8c070006 0x12e200ac00b0216)) (q (w 0x1d432f854f0b42 0x2fc49485b7119a 0x24cc3ce80830af6 0xd9c4e0870f122a) (w 0xd0c31a80ab115a 0x442880131132 0x220c00a800b0006 0x2a7425540378216))))) (q (q (q (q (w 0xadc307849d08ba 0x2204098840505ba 0x9d403784cb07be 0x43a023c34300f6) (w 0x1b14023822f0192 0x24b406c80df0d22 0x1e9c49e893f0e26 0x93c46689290f36)) (q (w 0x301c45e87f30af6 0x4c44c82e50c6a 0xd9c0f581ff03be 0x205c1a180ab115a) (w 0x66a023c88310a2 0x11c1a1842d003e 0x205c01b8851102e 0x42c00a800b0002))) (q (q (w 0x15ec03f401f8006 0x301c0008da9050a 0x2c08588830c6a 0x35ec44c4037803e) (w 0x38c42883d9066e 0x1ab418583b506f6 0x7c01b87a70e26 0x5444180030002)) (q (w 0x291406d401f8216 0xde09085890076 0x1e841b380170059 0xb9401b807f098a) (w 0x5e44181f50b12 0x22b417383670139 0x5c44c83390156 0x205c44181f50b12)))) (q (q (q (w 0x38c076864c802f 0x7d400b84c9035a 0x18d400a801f0b12 0x42c44187f3180e) (w 0x5600180010016 0x111200bc0030699 0x214400fc33d02e2 0xc00a80170606)) (q (w 0x5c0078816805b 0x48a007c003002a 0x1e9c35684c91a6a 0x38401bc63d0c9a) (w 0xcc444c815b035a 0x3dc0e7403b8606 0x3640e740478076 0xec02381ad006e))) (q (q (w 0xdc1ad8898806f 0x5400b802d001e 0xe00180010016 0xb02007c4050c19) (w 0x73405b4015876a 0xeec1ee81b50382 0xb61818574802f 0x600086890005)) (q (w 0x232001c3af011d 0xf8201bc899072e 0x4c19c8851072e 0x1a1c000403b837a) (w 0x258c05988ac808f 0x2144237805906fa 0xec36180470196 0x4005862d0a6a)))))) (q (q (q (q (q (w 0x23340fb813a80a7 0xd0c01b80590386 0x11c06588510076 0xb1a01dc00b00a6) (w 0x1e6c1f683dd127a 0xa141d48363115a 0x23341218d9f0fb6 0x7ec172802b0756)) (q (w 0x34c06588bd0af6 0x63c3ed88cc80a7 0xcdc1be83df115a 0x34c02980370a66) (w 0x11c06581c510a2 0xec00086370016 0xe844cd88ee80a7 0xd8c3cd83dd127a))) (q (q (w 0x23342c38d9f050a 0x34c0fd863701ce 0x3040658001033a 0x368446640598016) (w 0x226429980c506c6 0x714428819d00b2 0xec02980470196 0x4da01dc00b03f6)) (q (w 0x259c26680c302ea 0x33c12e800b0062 0x1661cb870a80a7 0x14e01d804700a5) (w 0x22b41be899510ed 0xc41d588cd0f9e 0x714069825d0196 0x2c01d804700a6)))) (q (q (q (w 0x220a01dc0010d06 0x4341803b0152 0xe8404385488077 0xd0c065817311ce) (w 0x14e1b880130316 0x233444c81f714cd 0x32c428837112ce 0x126c084800b0062)) (q (w 0x2c01884cd0a46 0x2c31680530392 0x434180470076 0xbc05f80e680a7) (w 0x18e005877b0b6e 0x18c42882d501b5 0x24cc0fd80cb119a 0x24543ce82850e1e))) (q (q (w 0x2c00086370596 0x14c01d8047038a 0x11c12580010d06 0x1a0c000403b8002) (w 0x259c2c982e280a7 0x27c09e84390062 0x72419f84cd01e6 0x11c01d800b038a)) (q (w 0x14940dd841c80c7 0x1dec01a84630756 0x11c01d8001092a 0xbb41d382ce806b) (w 0x91c45680630c5a 0xd44668587067a 0x11c000800b0196 0x32c01d80dd0076))))) (q (q (q (q (w 0x6044774035808e 0x1be281800b0196 0x226419883b70861 0xeac29288d700de) (w 0x2c018849508c6 0x45c01a80cb10a2 0x1be01d804700c6 0x18342f4839f11dd)) (q (w 0x233420881010b6e 0x18b429a806f0486 0xd442881f100c6 0x1be023800b0196) (w 0x8441f5828b0d6d 0x1434287815902ba 0x5fc0c086990362 0x6c07f812511de))) (q (q (w 0x17c0f888bd0fe6 0x1d640e882e105be 0x1e9c37b86ad0f36 0x59c53b87a50dce) (w 0x431b864b0f3a 0x6e00585890c5a 0x6c44c8331161d 0x1e9c37b8265045e)) (q (w 0x90c466864b00be 0x7c42c4806f01ce 0x45c01a803110a2 0x11c01d80cb00c6) (w 0x431b800b0c5a 0x34c01583aa8037 0x6e029801a8063 0x22b449e83a70125)))) (q (q (q (w 0x662218018806b 0x1dea00fc303003d 0xa14466803b88fe 0x2ec18589150f3a) (w 0x18dc00585330132 0x6c00f88830002 0x6c01d40538196 0xd8c6c080ba8077)) (q (w 0xec433b84b480c7 0x23bc0838407073e 0x161c12182e50a6a 0x2334142879b0eb2) (w 0x205c44c80010c6e 0x2c065862d1106 0x84118848e80df 0x242c1d0822f115a))) (q (q (w 0x1bc47783b105a2 0x1e9c49e871300c6 0x23342c382850f36 0x14c44c82e50076) (w 0x18dc005862d102e 0x6c00f88830002 0x182415f401f8196 0x2443d4820504ee)) (q (w 0x2dc16b82d30066 0xf7c29181a10936 0x2bc058809f0a4e 0x13340e483430026) (w 0x32c00d8851003e 0xce5ab887a803f 0x7e0008683003d 0x3a201dc0cf026d))))))) (q (q (q (q (q (q (w 0x2ec01d40538036 0x11e4473403b8036 0xaf41c0809080c7 0x72c105828d0406) (w 0xc41d5801111ae 0x19aa037c303043a 0x220c189848b0bca 0xd601a889880eb)) (q (w 0x112a03dc08b02f9 0x6c1c9819300e6 0x1e5c17387c680e7 0x36407a835305fe) (w 0x2c0fa862d0036 0xc2c14b887680ff 0x1c4c0fa801b1382 0x18b42c481b30f4e))) (q (q (w 0x242c45640838016 0x1fc039807b11de 0xac05d803701a6 0x6c00083450106) (w 0x1e6c49e825d05e6 0x90c0d987a70e26 0x18b400f8589038a 0x2b2c03340378016)) (q (w 0x25cc1ae8c41058a 0x1bdc356801b1a16 0x189c2a383e30f4e 0x1e740b381f50c5a) (w 0x18b417f800b0b12 0x1bdc4b9803f0e26 0xfe00581f50f4e 0x5f404287f10269)))) (q (q (q (w 0x38c01580bb01a6 0xdc124803f01b2 0x18b400d82430366 0x714005801f0b12) (w 0xd1416a8082806f 0x109400f825d05e6 0x1201fc1c50036 0x1e82002c37b075e)) (q (w 0x1c173836705aa 0x7d42c4803f000a 0x10940e2800b003e 0x1a0c01b80310036) (w 0xc0c10c40058002 0x2abc3cd80350063 0x2c316801f0492 0x14c00086370486))) (q (q (w 0x71400d800500ea 0xde2458060806b 0x1bc24a802f05ed 0xc401b8899006a) (w 0x7c00d80750606 0x160008683000a 0x22ca016c02d00e9 0x7c12e800b0292)) (q (w 0x724266809f0196 0x26c2018c01b000a 0xc4003836703ee 0x2c0fa85891132) (w 0x32c00f8005005a 0x192003c2490036 0xce412c804f022a 0x133400f825d000e))))) (q (q (q (q (w 0x18a003c0050392 0x942f484e50672 0x12540178b470c1e 0x32c04f800712ce) (w 0x724266801f04ba 0x60008683000a 0xea003c5490bb9 0x14000802b12ce)) (q (w 0x1629f8001808e 0xc62005c21f0001 0x15c000401b8a06 0x9649d8000803f) (w 0x2016c59d0001 0x154c000402f8aaa 0xd620080008063 0x201bc5d50001))) (q (q (w 0x88c000403b841e 0x11e2e38000807f 0x2029c0051345 0x28cc000405783ba) (w 0x18e4de800080c3 0x2032c7430001 0x14bc0004067991e 0x1ce296800080df)) (q (w 0x203ac55b0001 0xe4000407b9b2a 0x1fe60880008073 0x2041c16f0001) (w 0xa94000408787ee 0x23610680008117 0x1da047c4cf0001 0x8540004005800a)))) (q (q (q (w 0x24e1d6800080ef 0x204cc5670001 0x225c000409d8bfa 0x62ff80008153) (w 0xee04a803b0021 0x42055c0e310c1 0x17c6744011811a 0x112a046caaf0b1a)) (q (w 0x601c80010106 0xf9445882430119 0xfc3d4403987c6 0x1fc0344083860e) (w 0xd0c04c818b11ce 0x184077808280d3 0x257c4564061867e 0x20e1d7811e80ff))) (q (q (w 0x41be81970459 0x3e00780b6811b 0x2be48a879d0365 0xc2052c2d90149) (w 0x2da445240319996 0x9c441f40b3901e 0x1e413c40bf90e2 0xd415e80850646)) (q (w 0xa8403980770586 0xd600080870176 0x2a2017c077005d 0xb466583830882) (w 0x3061a18001010e 0xc2061c68311dd 0xc60168de70946 0x33f41cb80491bcd)))))) (q (q (q (q (q (w 0x2fe5b480be8093 0x2d2062c7670001 0xb401a40c9810e 0x1a1c067c023068a) (w 0xa84016802e81b7 0x3765d98cac805f 0x36c053802f0306 0x160432587a70d5a)) (q (w 0x2b4c66686390192 0x5a017c001010e 0x5e343802f0176 0x1d4012808f0939) (w 0x21c19b802d00ee 0x1ab406e40258542 0x15b40c1864b0f4e 0x2d46668639004a))) (q (q (w 0x5c569802f014e 0x30aa00bc001010e 0x2f4447805b0402 0x79c06c8697013a) (w 0x24b469181df03f2 0x13445683651362 0x1e9c389879b127a 0x160432587a50dce)) (q (w 0x22f40438ad30c72 0x1af2012c001102e 0x2264012885103da 0x1bdc3438689102e) (w 0x1e6c49e82bb0f4e 0x5c05a85810c96 0x21c5698639199a 0x2262012c001014e)))) (q (q (q (w 0x1c4c34488170156 0x2d42c0864b0f4e 0x333431c8025014e 0x400b808715a6) (w 0xf7c19380ac804b 0xbe0438337005a 0xbc45687cf10a1 0x2d43448817009a)) (q (w 0xeec00b8087014e 0x1e9a017c687004a 0x1aec113818301f6 0x29c05a8689102e) (w 0x2b4c00b8025005e 0x5e0008ccd010e 0xf7c1ab83ff09b5 0x40438343005a))) (q (q (w 0xb0c0378010804b 0xa841ee84cb010a 0x2142008c0bb037a 0x1e9c389868900fe) (w 0xbe00086390c96 0x13401784c50169 0x6f404380250ada 0x466680a70022)) (q (w 0xd5c20288808023 0x21c1a1802d004a 0xa6c28840258002 0x463180430f12) (w 0x2402e8748805f 0x1b9c1b3895b0a0e 0x1e94456893d0e26 0x8e400a879b0f4e))))) (q (q (q (q (w 0x2144262892905ca 0x1fcc45e88cd1132 0x21c012856d0d12 0x29c0088117199a) (w 0x53c0008687002e 0x3c2004c687002e 0x332c01680a908be 0x460048de70d0e)) (q (w 0x4400ac0491075 0xb404440118012 0x47200bcccb1bce 0x26ec3d387fd0e26) (w 0x15b43d0864b03da 0x443178d69002e 0x5b40438ad30c72 0x14f4665866706c6))) (q (q (w 0x4600080090d0e 0x36a43d38713017d 0x1c431780310ada 0x440a5825507fe) (w 0x14f40438ccb02da 0x18e4004868700da 0x30400a40118002 0x1f7a00ac0090022)) (q (w 0x5e00088430552 0x1acc65984071091 0x37c033869107d2 0x1b9c1c18861165a) (w 0x77c0fc81e70e26 0x1e9c3d287c51082 0x1314494827d0f42 0x15b408b853d002e)))) (q (q (q (w 0x18bc3338363010e 0x4665816d1ad2 0x222c13e883c802f 0xd8c00a8d69002e) (w 0x21c665816d0cce 0x44060806d0a7a 0x1a1c008814f0012 0x461dd808c8013)) (q (w 0x2c409a87f10069 0x5603a849b005a 0x96c15f800d0121 0x9e419b832305b2) (w 0x126c211804b00ae 0x183404c83e90906 0xb4039807500ee 0x16041e580010542))) (q (q (w 0x18e404388cd10a2 0x3600080cb0c5e 0x423a804704d1 0x30a00bc0870126) (w 0x1a2012c0090196 0x227a018c0cb005a 0x1a4a01ac80916d2 0x2264083840700d6)) (q (w 0x5c34181c50492 0x33340438977005a 0x43400080090196 0x5e01280090196) (w 0x126c13b80910531 0xd0c03b80c70132 0xb403a80150026 0x109408680010542)))))))) (q (q (q (q (q (q (q (w 0x24f453f8276802b 0x1a4c3d0879b03be 0xd8c44c86c30742 0x4c1a1803111ce) (w 0x160425f802d0316 0x94c341824910a2 0x18e404380cb199a 0x9400b8001002a)) (q (w 0xe440340138012 0x1b0a00ac0010c72 0x2a3200bc80304e2 0xa5c45681a50332) (w 0x9740718b6906ba 0x6cc3d386ad0e26 0x21c0e28243199a 0x42c184251106))) (q (q (w 0x344037807c804b 0x2a343f8849b010a 0x9406980bb026a 0x96043824904ba) (w 0xdf443b80030689 0x16444187cf115a 0x714043824904ba 0x9c2001c009004a)) (q (w 0xc1c2862f015e 0x7141218583004a 0xe00080870012 0x12012c0130d06) (w 0x29ec49e879b0d26 0x2e409a88990742 0x1600084250c5e 0x78c28386fb00a1)))) (q (q (q (w 0x1c8c45689c106ce 0x126c38b8007122a 0x17ac33a860f14f6 0x139444c85e90bda) (w 0x22f43f9862f04ba 0x13a003c001084a 0x11fc002800708fa 0x1604382490392)) (q (w 0x24f43cd869311dd 0x139444c867514f6 0x1e000862f04ba 0x189c1c786730469) (w 0x1e6c3378759127e 0x23bc1b18693097e 0x18bc06580070d4a 0x9241c280050002))) (q (q (w 0x4c0128683010e 0xcc43a40058012 0x20ec040886f010e 0x2004113879b0002) (w 0x14043887503e6 0x1e00085190012 0x126c265822b001d 0x3e150802d00ea)) (q (w 0x20f411389170f61 0x210c0038519019e 0x1400787fd010e 0x82009c0010012) (w 0x2da441f80218136 0xeec3d381350e26 0x210c3fe8013044e 0x240028087001e))))) (q (q (q (q (w 0x3e00080070a32 0x4e0ef809d0895 0x1e9c3898025942a 0x119434d40318132) (w 0x4462893d0eb2 0xcc38480248067 0x90c31c88c5020e 0xa402240258002)) (q (w 0x132c24d80a90c22 0xc4012864a8053 0x21c12180990c72 0x21c404888b0002) (w 0x1dba012c0090a32 0x2643d387130026 0xa2018c6c3005a 0xc43254029810e))) (q (q (w 0x21c4bb86390b02 0x4c4d840318002 0x4e000858106e6 0x189c17481f90ac9) (w 0x38c20382fd05f2 0x200c44488911a46 0x1c4c49f83730026 0x1e6c49e82bb0f4e)) (q (w 0x431c85810c96 0x21c4bb80250062 0x26400780070a32 0x240408009005a) (w 0x2d5c4244013800a 0x1e6c421883d004b 0x25dc31c856d0c96 0x4c28c87fd010e)))) (q (q (q (w 0x13741aa40318002 0x198c35582ad046a 0x79c34f801d02d2 0x194c37a856901ca) (w 0x1f14008883f05ce 0x1e6c3ac87211082 0x1e94373879d0f5e 0x1c4c42484071a46)) (q (w 0x18e42b6864b0f4e 0x210c1b987fd12ee 0xe7a008c001010e 0x20fc31383c30bd2) (w 0x440718b6905fa 0x1e9c38980311092 0x15b442187fd0c96 0x1c00783730026))) (q (q (w 0x2400289770c72 0x1e0008519010e 0x443a83891001 0x14ec6c680b2801f) (w 0x2024401802f0472 0x374417e80e301be 0x8c1ba85d71ad2 0x1e9c389893f002a)) (q (w 0x192c3cd893d0576 0x21c4bb86390b06 0x5c17840118002 0x3c0088373048a) (w 0x192c3d38713068a 0x18e4003825d0b06 0x21c004800512ee 0x6aa007c0010a32)))))) (q (q (q (q (q (w 0x31458c88d70a06 0x120c30783ff080a 0x22c43d840707e6 0x18e42c1864b0f36) (w 0x46000808710ea 0x14a4009c5030189 0x34c04388750056 0x101c1f9848310f6)) (q (w 0x160c325879b10f6 0x21d400489770c72 0x5e0008801010e 0x79420281730411) (w 0x21d400983bb0826 0x4400b887b010e 0x192c3cd865b1002 0x25dc31c80070b06))) (q (q (w 0x240078519010e 0x3002008c001000a 0x4d41b9816b0106 0x192c3d387130cb6) (w 0x21c4bb86390b06 0x1c00080d30776 0x1400785190012 0xeec01040178022)) (q (w 0x2cc0098450803b 0x1c4c3cd801d006a 0x25dc31c864b0f4e 0x4e0008583010e) (w 0xf0c2f4839f101d 0xbc4404845b0c4e 0x1e9c389825d04e2 0x25dc31c85830c96)))) (q (q (q (w 0x5c1ba80130002 0x14003800f0022 0x1e28c80870012 0x22644bb8b5711dd) (w 0x21c46682270f36 0x1c0e28059199a 0x2182007c0010012 0x32c3d388990e26)) (q (w 0x18bc071800d0c96 0x9241c280030b02 0x71404389770c72 0x40078009000e) (w 0x32c0408850801b 0x1c00280090006 0xa40204003801a 0x1e0e4825d005a))) (q (q (w 0xc741d087d70825 0x30e449e893f02be 0x1a4c20384bf0f36 0x3600085810c72) (w 0x20ec11c82ab10f6 0x21bc0438875000e 0xa41ef40078002 0x3e0e4802d0686)) (q (w 0xa44225401183a6 0x183c24d8491016e 0x17a4209840d0542 0x2c32009c0010086) (w 0x103424d84910c0e 0x5e15084130c1e 0x7626681d50a4d 0x7428182371121))))) (q (q (q (q (w 0x44009888b002e 0x28c00080870392 0x6242d580d68023 0xbbc49e803d14f6) (w 0x8e402181ed0e12 0xb9431c82450c2a 0x13340c240178002 0x21c2b680170392)) (q (w 0x3c00880a30002 0x16945b24017800e 0x141c586839f0f12 0x1bdc266809f0c4e) (w 0x12fc3d3866f0e26 0x22243e883730d26 0x1b0c337401d8002 0x26ec44884bf003a))) (q (q (w 0xdcc00b888b107a 0x21c007856d0022 0x146400080070392 0x1e0048003000a) (w 0x10c2f4800d0221 0x2262008c0010472 0x18bc09f80110196 0x21c1248385001e)) (q (w 0x240028003000e 0x24002800306be 0x112a002c0190007 0x2003c09d0132) (w 0x1d6c4774009814a 0x205c2c08065045e 0x21c36d88cd10a2 0x46000800f8006)))) (q (q (q (w 0xc04386db1199 0x71461f8110802f 0x1a0c00b80110d0e 0x1b6c44c40118002) (w 0x4400ec0030033 0x1b6c03040118d06 0x152c09940218006 0x1c6c35380f3049a)) (q (w 0x8e419f868719f2 0xe441bc88ad0b0a 0x1401080010006 0x1a0c00b801d0022) (w 0x21c46c8146800b 0x1a008c003067a 0xc4218053109e 0xf440144007810e))) (q (q (w 0xc19e807b0022 0xf7c097830c8023 0xcf4016807b0022 0x460018087109e) (w 0x89c00080250f35 0x25dc00380110ffa 0x18ac00280870d12 0x6c46240078002)) (q (w 0x6e04383b50826 0x227c17682d11189 0x17a411c88090036 0x25dc325879b0086) (w 0x431c8583010e 0xed453782608037 0x154452800306f2 0x203c00082390d7a))))))) (q (q (q (q (w 0x76043800512ee 0xe8400983f5101d 0x74176895b0642 0x1ab437b801b001a) (w 0x192c3cd87a7127a 0x17a400a868912ee 0x1c02185830472 0x18ac31c8005010e)) (q (w 0x1a2400840078002 0x360038005107a 0x75406288d701a9 0x21c448888b080a) (w 0x11c5864005800a 0x120c002860f006e 0x1a24448840707e6 0x2b64557879b1006))) (q (q (w 0x1c44586390c56 0x16000800d010e 0x23ba003c001001e 0x5c61f80030db6) (w 0xc36d88170002 0x1400c8005000e 0x7c00140058006 0x1e2002c005000f)) (q (w 0x240138611019a 0x194016807b1686 0xcc4043884f013a 0x25a004c003000a) (w 0x55c15a400d80c6 0x1f92007c0050006 0x186c1aa81430282 0xa9c16f82e10c2e)))) (q (q (q (w 0x25cc1338aaf03de 0x1c840f086a70f4a 0x49c36486cd0d9e 0x42c0863900be) (w 0x408181768003 0x1fcc45e88ad035a 0xd8c1c88817119a 0x21c56988f3056a)) (q (w 0x3f46c5822f0016 0xc19883bb0656 0x1a1c344800f000a 0x60028687029e) (w 0x8643f883d10425 0x3e0008003000a 0x46050818707bd 0x14198800d0015))) (q (q (w 0x3e404a400b8006 0xec002400d807e 0x44c19540138006 0x1400183310776) (w 0x1c34180158002 0x141988010802f 0x2c00780010006 0x1f400983050f52)) (w 0x240028219020a 0x5c00080030e56 0x340014001810e 0x1c00a8001000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h60 h64 h73 h88 h96 h105 h107 h109 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2446910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3942,(R u1 Z3 1),(R u1 Z3 1)⟩,Z887,(R u106 Z1758 106),Z2858⟩,⟨⟨Z264,Z4029,Z264,Z264⟩,Z1023,(R u101 (R u71 Z2000 71) 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,Z1313,(R Z2379 u109 109),Z3530⟩,⟨(R u7 Z713 7),Z1531,(R u60 Z2655 60),Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1843,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1073 u69 69),(R u106 (R u105 Z2147 105) 106),Z3328⟩,⟨Z557,(R Z1365 u28 28),Z2465,Z3589⟩,⟨(R u71 Z751 71),Z1553,(R u120 Z2692 120),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,(R u37 Z1885 37),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z342 7),Z4103,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1126 u88 88),Z2232,Z3390⟩,⟨Z602,Z1434,Z2562,Z3656⟩,⟨(R u96 Z798 96),Z1590,Z2772,Z3897⟩⟩,⟨⟨⟨Z162,Z4007,Z162,Z162⟩,Z982,(R u101 Z1934 101),(R u64 Z3173 64)⟩,⟨⟨Z451,Z4128,Z451,Z451⟩,Z1194,Z2333,Z3465⟩,⟨Z675,(R (R Z1499 u89 89) u125 125),Z2615,Z3746⟩,⟨Z865,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z2797,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z894,Z1787,(R u120 Z2897 120)⟩,⟨⟨Z289,Z4036,Z289,Z289⟩,(R Z1046 u5 5),(R Z2034 u56 56),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z509,(R (R Z1336 u89 89) u122 122),Z2389,Z3563⟩,⟨(R u7 Z722 7),Z1535,(R u60 Z2662 60),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z913,Z1865,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨(R u71 Z321 71),Z4059,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,(R u106 Z2161 106),Z3337⟩,⟨(R Z572 u28 28),(R (R Z1389 u89 89) u123 123),Z2476,Z3608⟩,⟨Z762,Z1571,(R u37 Z2712 37),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3991 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,(R u101 Z1896 101),(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨(R u71 Z364 71),Z4108,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),(R u60 Z2242 60),Z3432⟩,⟨(R Z621 u5 5),Z1461,Z2566,Z3665⟩,⟨(R u96 Z803 96),Z1597,(R u120 Z2781 120),Z3901⟩⟩,⟨⟨⟨Z181,Z4012,Z181,Z181⟩,(R Z996 u28 28),(R u101 Z1939 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z462 u42 42),(R Z4140 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u57 Z1244 57),Z2349,Z3488⟩,⟨Z679,Z1507,Z2620,Z3762⟩,⟨Z871,Z1712,Z2806,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3953,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z901,(R Z1814 u97 97),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨⟨(R Z295 u69 69),(R Z4042 u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1053,(R u120 Z2051 120),Z3319⟩,⟨Z525,Z1341,Z2406,Z3569⟩,⟨(R u71 Z736 71),(R u96 Z1539 96),Z2676,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,Z1869,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z330 71),Z4079,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1097,(R Z2193 u41 41),Z3351⟩,⟨Z590,(R u96 Z1421 96),(R Z2486 u128 128),Z3633⟩,⟨(R Z782 u32 32),(R u96 Z1581 96),(R u101 Z2729 101),Z3875⟩⟩,⟨⟨⟨Z154,Z3997,Z154,Z154⟩,Z958,(R u37 Z1907 37),(R u57 Z3111 57)⟩,⟨⟨(R Z386 u88 88),(R Z4116 u107 107),(R Z386 u88 88),(R Z386 u88 88)⟩,(R u71 Z1167 71),(R u106 Z2264 106),Z3439⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1470,Z2586,Z3672⟩,⟨(R u1 Z814 1),(R u96 Z1635 96),Z2788,Z3905⟩⟩,⟨⟨⟨Z185,Z4018,Z185,Z185⟩,Z1011,Z1958,Z3211⟩,⟨⟨(R u106 Z481 106),(R Z4146 u107 107),(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1253 57),(R u106 Z2368 106),Z3508⟩,⟨Z697,Z1517,(R Z2643 u113 113),Z3778⟩,⟨Z877,(R Z1734 u42 42),(R u120 Z2833 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,Z905,Z1822,(R u57 Z2916 57)⟩,⟨⟨(R u7 Z304 7),Z4048,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1060,(R u120 Z2056 120),Z3323⟩,⟨Z547,Z1361,Z2435,Z3575⟩,⟨(R u71 Z745 71),Z1543,Z2683,Z3854⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,Z926,(R u37 Z1876 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z334,Z4091,Z334,Z334⟩,Z1122,Z2228,Z3384⟩,⟨Z596,(R u96 Z1426 96),(R u57 Z2497 57),Z3645⟩,⟨Z791,(R u96 Z1585 96),Z2758,Z3881⟩⟩,⟨⟨⟨Z158,Z4001,Z158,Z158⟩,Z967,(R u37 Z1913 37),(R u57 Z3124 57)⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,(R u71 Z1174 71),(R u37 Z2285 37),Z3454⟩,⟨Z663,(R (R Z1495 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z3716⟩,⟨(R u65 Z843 65),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R u120 Z2793 120),Z3915⟩⟩,⟨⟨⟨Z189,Z4024,Z189,Z189⟩,(R Z1019 u88 88),(R u37 (R u7 Z1974 7) 37),Z3257⟩,⟨⟨(R u106 Z486 106),Z4152,(R u106 Z486 106),(R u106 Z486 106)⟩,(R Z1309 u28 28),(R u106 Z2372 106),Z3519⟩,⟨Z702,(R u96 Z1527 96),Z2647,Z3786⟩,⟨Z881,(R u106 Z1752 106),(R u120 Z2839 120),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3943,(R u1 Z5 1),(R u1 Z5 1)⟩,Z889,(R Z1761 u97 97),(R u120 Z2886 120)⟩,⟨⟨Z267,Z4032,Z267,Z267⟩,Z1025,Z2011,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z499,Z4161,Z499,Z499⟩,(R Z1314 u28 28),Z2382,Z3531⟩,⟨(R u7 Z714 7),Z1532,(R u60 Z2656 60),Z3810⟩⟩,⟨⟨⟨Z61,Z3964,Z61,Z61⟩,Z910,Z1844,(R u57 Z2923 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),(R u106 (R u105 Z2148 105) 106),Z3331⟩,⟨(R Z569 u28 28),(R Z1366 u28 28),Z2468,Z3591⟩,⟨Z754,Z1564,(R Z2697 u124 124),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3987,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R u57 Z3013 57)⟩,⟨⟨(R u7 Z344 7),Z4104,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1128 u88 88),(R u60 Z2233 60),Z3412⟩,⟨Z605,(R u96 Z1437 96),Z2563,Z3658⟩,⟨(R u96 Z800 96),Z1592,Z2773,Z3898⟩⟩,⟨⟨⟨Z163,(R Z4009 u107 107),Z163,Z163⟩,(R Z992 u28 28),(R u101 Z1935 101),Z3183⟩,⟨⟨Z452,Z4129,Z452,Z452⟩,(R (R Z1206 u32 32) u56 56),Z2339,Z3469⟩,⟨Z676,Z1500,Z2616,Z3752⟩,⟨Z866,(R u37 (R u1 Z1666 1) 37),Z2798,(R Z3923 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3949,(R u65 Z19 65),(R u65 Z19 65)⟩,Z895,Z1788,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z290,Z4038,Z290,Z290⟩,(R Z1049 u5 5),(R Z2035 u56 56),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨Z512,(R (R Z1337 u89 89) u122 122),Z2392,Z3564⟩,⟨(R u7 Z723 7),Z1536,Z2663,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,Z915,Z1866,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u71 Z322 71),Z4060,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1082,(R (R u106 Z2169 106) u122 122),Z3338⟩,⟨Z573,(R (R Z1390 u89 89) u123 123),(R Z2482 u128 128),Z3610⟩,⟨Z769,Z1572,(R u37 Z2714 37),Z3868⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,Z950,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R u71 Z365 71),Z4109,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),(R u60 Z2243 60),Z3433⟩,⟨(R Z625 u5 5),Z1467,Z2567,Z3666⟩,⟨(R u96 Z804 96),Z1598,(R u120 Z2783 120),Z3902⟩⟩,⟨⟨⟨Z182,Z4015,Z182,Z182⟩,Z998,(R u101 Z1940 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z477,(R Z4141 u107 107),Z477,Z477⟩,(R u57 Z1245 57),(R Z2351 u42 42),Z3500⟩,⟨Z680,Z1508,Z2639,Z3763⟩,⟨Z873,Z1724,Z2817,Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,Z902,(R (R Z1817 u97 97) u107 107),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨⟨(R Z296 u69 69),Z4043,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,(R u120 Z2053 120),Z3320⟩,⟨(R (R Z541 u73 73) u107 107),Z1353,Z2418,Z3570⟩,⟨(R u71 Z739 71),(R u96 Z1540 96),Z2677,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1870,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z331 71),Z4082,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1102,(R Z2194 u41 41),Z3352⟩,⟨Z593,Z1422,(R Z2487 u128 128),Z3635⟩,⟨(R Z783 u32 32),(R u96 Z1582 96),(R u101 Z2736 101),Z3876⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,Z961,(R u37 Z1908 37),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z389 1),(R Z4117 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1169 71),Z2267,Z3443⟩,⟨Z652,Z1471,(R (R Z2588 u113 113) u122 122),Z3675⟩,⟨(R u1 Z823 1),(R u96 Z1638 96),(R u120 Z2790 120),Z3906⟩⟩,⟨⟨⟨Z186,Z4020,Z186,Z186⟩,Z1016,(R u37 (R u7 Z1962 7) 37),(R u64 Z3219 64)⟩,⟨⟨(R u106 Z482 106),Z4147,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1288,Z2369,Z3509⟩,⟨Z699,Z1518,(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨Z878,(R Z1737 u42 42),(R u120 Z2834 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,Z906,Z1827,(R u57 Z2918 57)⟩,⟨⟨(R u7 Z305 7),Z4049,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1064,(R u120 Z2057 120),Z3324⟩,⟨Z548,(R Z1362 u28 28),Z2457,Z3577⟩,⟨(R u71 Z746 71),Z1544,(R u120 Z2685 120),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3981,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z932,(R u37 Z1879 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z339 7),Z4093,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1123 u88 88),(R u60 Z2229 60),Z3385⟩,⟨Z597,Z1428,(R u57 Z2499 57),Z3651⟩,⟨(R u96 Z794 96),(R u96 Z1586 96),Z2760,Z3892⟩⟩,⟨⟨⟨Z159,Z4003,Z159,Z159⟩,Z969,Z1931,Z3158⟩,⟨⟨Z441,Z4121,Z441,Z441⟩,(R u71 Z1175 71),(R u37 Z2290 37),Z3455⟩,⟨Z664,(R (R Z1496 u89 89) u125 125),(R Z2593 u122 122),Z3721⟩,⟨(R u65 Z849 65),(R (R u96 Z1655 96) u128 128),(R u120 Z2794 120),Z3916⟩⟩,⟨⟨⟨Z190,(R Z4026 u107 107),Z190,Z190⟩,Z1020,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z487 u73 73),Z4153,(R Z487 u73 73),(R Z487 u73 73)⟩,(R Z1310 u28 28),(R u106 Z2373 106),Z3521⟩,⟨Z703,(R u96 Z1528 96),(R u60 Z2649 60),Z3789⟩,⟨Z882,(R u106 Z1753 106),(R u120 Z2841 120),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3944,(R u1 Z6 1),(R u1 Z6 1)⟩,Z891,Z1765,(R u120 Z2888 120)⟩,⟨⟨Z287,Z4033,Z287,Z287⟩,Z1028,Z2022,(R u64 Z3267 64)⟩,⟨⟨Z500,Z4167,Z500,Z500⟩,Z1331,Z2383,Z3547⟩,⟨(R u7 Z716 7),Z1533,Z2657,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R u65 Z62 65),(R u65 Z62 65)⟩,Z911,Z1853,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z319 71),(R Z4057 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,(R u106 (R u105 Z2150 105) 106),Z3333⟩,⟨(R Z570 u28 28),Z1384,Z2470,Z3593⟩,⟨Z758,Z1565,Z2700,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3988,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,(R u101 Z1889 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z361 71),(R Z4106 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1135 7),(R u60 Z2240 60),Z3424⟩,⟨Z609,(R Z1444 u124 124),Z2564,Z3661⟩,⟨(R u96 Z801 96),Z1594,(R Z2774 u56 56),Z3899⟩⟩,⟨⟨⟨Z178,Z4010,Z178,Z178⟩,(R Z994 u28 28),(R u101 Z1937 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z454,Z4130,Z454,Z454⟩,(R u57 Z1239 57),Z2344,Z3472⟩,⟨Z677,Z1505,Z2618,Z3756⟩,⟨Z868,(R u37 (R u1 Z1672 1) 37),Z2799,(R Z3924 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3950,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,Z1791,(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨⟨Z291,Z4039,Z291,Z291⟩,Z1050,Z2048,Z3317⟩,⟨Z514,(R (R Z1338 u89 89) u122 122),Z2394,Z3566⟩,⟨Z728,(R u96 Z1537 96),(R u60 Z2667 60),Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3972 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,Z916,Z1867,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u71 Z327 71),Z4063,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1083,Z2179,Z3339⟩,⟨Z577,(R (R Z1391 u89 89) u123 123),(R Z2484 u128 128),Z3620⟩,⟨Z771,(R Z1577 u32 32),(R u37 Z2716 37),Z3873⟩⟩,⟨⟨⟨Z152,Z3993,Z152,Z152⟩,Z952,Z1905,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z367 71),Z4112,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1148 7),(R u106 Z2260 106),Z3436⟩,⟨Z628,Z1468,Z2579,Z3668⟩,⟨Z806,Z1605,Z2784,Z3903⟩⟩,⟨⟨⟨Z183,Z4016,Z183,Z183⟩,Z1000,(R u101 Z1941 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u106 Z479 106),(R Z4142 u107 107),(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1248 57),(R u106 Z2366 106),Z3501⟩,⟨Z689,Z1509,(R (R Z2641 u113 113) u123 123),Z3775⟩,⟨Z875,Z1728,Z2824,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3955,(R u1 Z36 1),(R u1 Z36 1)⟩,Z903,Z1818,(R u57 Z2914 57)⟩,⟨⟨(R Z297 u69 69),Z4044,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1056,(R u120 Z2054 120),Z3321⟩,⟨(R (R Z545 u73 73) u107 107),Z1355,(R (R Z2430 u107 107) u109 109),Z3572⟩,⟨(R u71 Z740 71),(R u96 Z1541 96),(R u120 Z2679 120),Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R u37 Z1873 37),(R u57 Z2955 57)⟩,⟨⟨(R u71 Z332 71),(R Z4087 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1109,Z2195,Z3353⟩,⟨Z594,Z1423,(R u57 Z2490 57),Z3641⟩,⟨(R u96 Z787 96),(R u96 Z1583 96),(R (R Z2748 u113 113) u125 125),Z3877⟩⟩,⟨⟨⟨Z156,Z3999,Z156,Z156⟩,Z964,(R u37 Z1910 37),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z392 1),Z4118,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R (R Z2274 u107 107) u124 124),Z3445⟩,⟨Z653,Z1472,(R (R Z2589 u113 113) u122 122),Z3689⟩,⟨Z833,(R u96 Z1644 96),(R u120 Z2791 120),Z3907⟩⟩,⟨⟨⟨Z187,Z4022,Z187,Z187⟩,(R Z1017 u88 88),(R u37 (R u7 Z1971 7) 37),(R u64 Z3220 64)⟩,⟨⟨(R u106 Z484 106),Z4148,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1294,Z2370,Z3512⟩,⟨Z700,Z1519,(R Z2645 u123 123),Z3783⟩,⟨Z879,(R u106 Z1749 106),(R u120 Z2836 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,Z1839,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z306 7),Z4051,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1070 u69 69),Z2059,Z3326⟩,⟨Z550,(R Z1363 u28 28),Z2462,Z3578⟩,⟨(R u71 Z748 71),Z1546,(R u120 Z2686 120),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3982,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,(R u37 Z1880 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z340 7),Z4099,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1124 u88 88),Z2230,Z3386⟩,⟨Z598,(R u96 Z1431 96),(R u57 Z2503 57),Z3652⟩,⟨(R u96 Z796 96),(R u96 Z1588 96),Z2762,Z3895⟩⟩,⟨⟨⟨Z160,Z4005,Z160,Z160⟩,Z970,(R u101 Z1932 101),(R u64 Z3160 64)⟩,⟨⟨Z443,Z4122,Z443,Z443⟩,(R Z1177 u88 88),(R u37 Z2291 37),Z3456⟩,⟨Z665,(R Z1497 u125 125),Z2594,Z3722⟩,⟨(R (R Z859 u89 89) u113 113),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R u120 Z2795 120),Z3918⟩⟩,⟨⟨⟨Z191,Z4027,Z191,Z191⟩,(R Z1021 u88 88),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,(R Z1311 u28 28),(R u106 Z2374 106),Z3522⟩,⟨Z704,(R u96 Z1529 96),Z2650,Z3791⟩,⟨Z883,(R u106 Z1755 106),Z2843,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3946,(R u1 Z7 1),(R u1 Z7 1)⟩,Z892,Z1773,(R u120 Z2891 120)⟩,⟨⟨Z288,Z4034,Z288,Z288⟩,Z1032,Z2029,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z503,(R Z1335 u89 89),Z2385,Z3550⟩,⟨(R u7 Z719 7),Z1534,(R u60 Z2661 60),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,Z912,Z1857,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z320 71),Z4058,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1077,(R u106 Z2156 106),Z3335⟩,⟨(R Z571 u28 28),(R Z1388 u89 89),Z2472,Z3594⟩,⟨Z759,Z1566,(R u37 Z2710 37),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R u101 Z1892 101),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z362 71),Z4107,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1137 7),Z2241,Z3427⟩,⟨Z611,Z1447,Z2565,Z3663⟩,⟨Z802,Z1595,(R u120 Z2780 120),Z3900⟩⟩,⟨⟨⟨Z179,Z4011,Z179,Z179⟩,(R Z995 u28 28),(R u101 Z1938 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z457,Z4131,Z457,Z457⟩,(R u57 Z1242 57),Z2345,Z3477⟩,⟨Z678,Z1506,Z2619,Z3757⟩,⟨Z869,(R u37 (R u1 Z1678 1) 37),Z2804,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3952 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,(R (R Z1813 u97 97) u107 107),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨⟨Z293,Z4040,Z293,Z293⟩,Z1051,(R u120 Z2049 120),Z3318⟩,⟨Z515,(R (R Z1339 u89 89) u122 122),Z2401,Z3568⟩,⟨(R u71 Z733 71),(R u96 Z1538 96),(R u120 Z2674 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,Z1868,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u71 Z328 71),Z4064,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1091,(R Z2191 u41 41),Z3341⟩,⟨Z583,(R (R Z1393 u89 89) u123 123),(R Z2485 u128 128),Z3632⟩,⟨Z776,(R u96 Z1580 96),Z2722,Z3874⟩⟩,⟨⟨⟨Z153,Z3994,Z153,Z153⟩,Z954,(R u37 Z1906 37),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z369 71),Z4113,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),(R u106 Z2262 106),Z3437⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1469,Z2580,Z3670⟩,⟨Z811,(R u96 Z1633 96),Z2786,Z3904⟩⟩,⟨⟨⟨Z184,Z4017,Z184,Z184⟩,Z1005,Z1957,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z480,(R Z4145 u107 107),Z480,Z480⟩,(R u57 Z1251 57),(R u106 Z2367 106),Z3503⟩,⟨Z696,Z1510,(R (R Z2642 u113 113) u123 123),Z3776⟩,⟨Z876,Z1731,(R Z2830 u56 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3958,(R u1 Z37 1),(R u1 Z37 1)⟩,Z904,Z1820,(R u57 Z2915 57)⟩,⟨⟨(R Z298 u69 69),Z4045,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1058,Z2055,Z3322⟩,⟨Z546,Z1358,(R (R Z2434 u107 107) u109 109),Z3574⟩,⟨(R u71 Z742 71),(R u96 Z1542 96),(R u120 Z2680 120),Z3841⟩⟩,⟨⟨⟨Z87,Z3979,Z87,Z87⟩,Z924,(R u37 Z1875 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4089,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1111,Z2223,Z3382⟩,⟨Z595,(R u96 Z1425 96),(R u57 Z2493 57),Z3644⟩,⟨(R u96 Z790 96),(R u96 Z1584 96),Z2753,Z3879⟩⟩,⟨⟨⟨Z157,Z4000,Z157,Z157⟩,Z966,(R u37 Z1911 37),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z398 1),Z4119,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3446⟩,⟨Z659,Z1487,(R (R Z2591 u113 113) u122 122),Z3690⟩,⟨(R u65 Z840 65),(R u96 (R Z1653 u88 88) 96),(R u120 Z2792 120),Z3908⟩⟩,⟨⟨⟨Z188,Z4023,Z188,Z188⟩,(R Z1018 u88 88),(R u37 (R u7 Z1973 7) 37),Z3231⟩,⟨⟨(R u106 Z485 106),Z4151,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1305,Z2371,Z3515⟩,⟨Z701,Z1520,(R (R Z2646 u113 113) u123 123),Z3784⟩,⟨Z880,Z1750,(R u120 Z2837 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3962,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,Z1842,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z315 7),Z4053,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1072 u69 69),(R u106 (R u105 Z2144 105) 106),Z3327⟩,⟨Z555,(R Z1364 u28 28),Z2463,Z3579⟩,⟨(R u71 Z749 71),Z1551,Z2689,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3983,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z938,(R u37 Z1883 37),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z341 7),Z4101,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1125 u88 88),(R u60 Z2231 60),Z3388⟩,⟨Z599,(R u96 Z1432 96),Z2541,Z3653⟩,⟨Z797,(R u96 Z1589 96),Z2771,Z3896⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,Z973,(R u101 Z1933 101),(R u64 Z3172 64)⟩,⟨⟨Z446,Z4123,Z446,Z446⟩,Z1183,Z2329,Z3458⟩,⟨Z673,(R (R Z1498 u89 89) u125 125),Z2604,Z3724⟩,⟨Z864,(R (R u96 (R Z1657 u88 88) 96) u128 128),Z2796,Z3919⟩⟩,⟨⟨⟨Z261,Z4028,Z261,Z261⟩,(R Z1022 u88 88),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z496,Z4157,Z496,Z496⟩,(R Z1312 u28 28),Z2375,Z3524⟩,⟨(R u7 Z710 7),(R u96 Z1530 96),Z2651,Z3792⟩,⟨Z884,(R u106 Z1756 106),Z2850,Z3941⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
