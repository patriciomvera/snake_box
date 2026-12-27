import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2483618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265050841116) (lf 57349) (lf 57349)) (lf 56627600613411) (lf 1695943) (lf 16040943787)) (node (node (lf 42334217805837) (lf 1695936) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 1777753) (lf 1859763)) (node (lf 7822122132367603810436) (lf 2072769) (lf 139103053766869) (lf 141304358985919)) (node (lf 12819112095) (lf 8412670172895966150788) (lf 486445941139456036) (lf 3293511))) (node (node (node (lf 2483101701) (lf 12886278184) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 941365585509941392) (lf 139104127639781)) (node (node (lf 1302663) (lf 16913031292) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 53332287234073) (lf 7986798679)) (node (lf 118209782210711) (lf 106115691372719) (lf 69825498701855) (lf 8658083937)) (node (lf 106113677910169) (lf 110514274869385) (lf 9003074085041038983332) (lf 3211631))) (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (lf 32438747504683) (lf 46734814781461) (lf 140203773485231)) (node (node (lf 11879587985) (lf 15301640271) (lf 11879587985) (lf 11879587985)) (lf 1499191) (lf 8255152219) (lf 8523833403)) (node (lf 972865490711117960) (lf 141300197744817) (lf 4722803383716721393744) (lf 3227907)) (node (lf 3615787041520735256611) (lf 1679555) (lf 7047274597) (lf 1572871))) (node (node (node (lf 79791760605864921497911300) (lf 12482797626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218155) (lf 9003002018649834291348) (lf 811091)) (node (node (lf 46731190509587) (lf 125359358771296) (lf 46731190509587) (lf 46731190509587)) (lf 549473243359494186) (lf 53332555816989) (lf 70377133785180)) (node (lf 144131132739452940) (lf 55531042054213) (lf 9445746396616225063072) (lf 3211543)) (node (lf 11342749859) (lf 3984911095072614285324) (lf 7047028777) (lf 94568200896536)))) (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 53331750395977) (lf 7315742821)) (node (node (lf 774704907479523460) (lf 15302393956) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288719405) (lf 53332287348809) (lf 16980549845)) (node (lf 47832447000599) (lf 2072733) (lf 139103322218701) (lf 9445881521099734106334)) (node (lf 14966579355) (lf 98531217785703672605851654) (lf 128108474425541) (lf 3244363))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 3837138962656239321096) (lf 6107603027) (lf 130307497500845)) (node (node (lf 927837191354318982) (lf 13893173320) (lf 927837191354318982) (lf 927837191354318982)) (lf 1532083) (lf 119311441764553) (lf 17114783959)) (node (lf 1253401) (lf 140200686117023) (lf 105785658228184424664121374) (lf 1056865)) (node (lf 106113677893785) (lf 128107668971721) (lf 4353900032388126785574) (lf 3342703))) (node (node (node (lf 1237127) (lf 126455380754476) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 414377900465750036) (lf 7449976913)) (node (node (lf 1204243) (lf 16913129596) (lf 1204243) (lf 1204243)) (lf 105015642742935) (lf 4501428942933745877018) (lf 16980599019)) (node (lf 32437539397651) (lf 1153027620231053472) (lf 123710025212121) (lf 3326211)) (node (lf 15235063971) (lf 1925327) (lf 7047274569) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 13893058618) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 4353854988144777773078) (lf 2056437)) (node (node (lf 86321931657363) (lf 138553766936676) (lf 86321931657363) (lf 86321931657363)) (lf 12819325099) (lf 53332555767885) (lf 17249050869)) (node (lf 10537361549) (lf 55531042021381) (lf 6778806307) (lf 3227943)) (node (lf 15369281699) (lf 14832738501) (lf 128108474212521) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 6510223433) (lf 8389501029)) (node (node (lf 385041) (lf 13423370312) (lf 385041) (lf 385041)) (lf 11215841098488869093392) (lf 5973401625) (lf 2007253)) (node (lf 84023517438318590189256710) (lf 69823216705591) (lf 9298167940976811278492) (lf 9445881518900173848766)) (node (lf 1318945) (lf 8486466157489704943750) (lf 130307766132933) (lf 3244369))) (node (node (node (lf 13221568645) (lf 100067101294636) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 14430150867) (lf 7449960551)) (node (node (lf 5435957257) (lf 126457259802696) (lf 5435957257) (lf 5435957257)) (lf 12282388643) (lf 119311441666201) (lf 16577650871)) (node (lf 119307280507029) (lf 140200551866543) (lf 123710025162911) (lf 141304224555201)) (node (lf 106113677861009) (lf 8560262138234951729288) (lf 9076870068535266394310) (lf 10201653272))) (node (node (node (lf 13745036271621) (lf 12886392886) (lf 13745036271621) (lf 13745036271621)) (lf 1417261) (lf 121510599237829) (lf 576521232422928432)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 1107989974220161174) (lf 16846151899) (lf 17114816731)) (node (lf 87421711769747) (lf 811075) (lf 123710025113761) (lf 3227913)) (node (lf 1351717) (lf 1053962173398220994) (lf 860261) (lf 15033491552))) (node (node (node (lf 110512261177481) (lf 125356808634426) (lf 110512261177481) (lf 110512261177481)) (lf 7449600047) (lf 119311441649815) (lf 2056439)) (node (lf 86321931657349) (lf 12953542829) (lf 53332555702301) (lf 9445872513900345131228)) (node (lf 2214846487) (lf 125907840344261) (lf 15772459235) (lf 3277119)) (node (lf 11342749829) (lf 14832738445) (lf 7449976939) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 101553310987325458780586000) (lf 8389500973)) (node (node (lf 9961593105864873607174) (lf 14362894422) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390276241) (lf 5973385289) (lf 974903)) (node (lf 118208171548823) (lf 69823216672799) (lf 69825498701915) (lf 8658083965)) (node (lf 53328528777241) (lf 3837319124235667931144) (lf 9003074085041039229092) (lf 3244383))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 14430134419) (lf 8523735087)) (node (node (lf 11879456909) (lf 14228774996) (lf 11879456909) (lf 11879456909)) (lf 1466533) (lf 123709622395033) (lf 8389615707)) (node (lf 720660063086346376) (lf 9371810785588751483038) (lf 9371954918371161129118) (lf 3162371)) (node (lf 7084274890716363292816) (lf 745551) (lf 9076870068535266164902) (lf 11543085063))) (node (node (node (lf 40134925950981) (lf 13893025846) (lf 40134925950981) (lf 40134925950981)) (lf 3984712917445207425036) (lf 8117540287063797563540) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 450601) (lf 9224371956933029675162) (lf 9372081034554964132026)) (node (lf 981886983952621714) (lf 1859779) (lf 8302034753247350751392) (lf 3244303)) (node (lf 24741763391493) (lf 6241755205) (lf 7047258153) (lf 17046683655))) (node (node (node (lf 7379454313395251101828) (lf 1572931) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 9076798002144061571222) (lf 2056419)) (node (lf 117108257235077) (lf 2072763) (lf 68725718556701) (lf 4722938507100450308158)) (node (lf 4228112407) (lf 125908377247941) (lf 15772442787) (lf 3227973)) (node (lf 15369347237) (lf 647239) (lf 16846266603) (lf 126454038577176))))) (node (node (node (node (node (lf 155653) (lf 12886179868) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 1827023) (lf 16846250155)) (node (node (lf 9887797112474236461060) (lf 14228652116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 48934106603593) (lf 1728691)) (node (lf 1237015) (lf 12953428125) (lf 123709890928845) (lf 141304358887615)) (node (lf 14966595743) (lf 1630279) (lf 468429893160960036) (lf 3342663))) (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 8486322024707362447494) (lf 1008921229322190992) (lf 130307900350637)) (node (node (lf 1433735) (lf 17046683715) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 6510288921) (lf 7986798647)) (node (lf 6715326495144419672198) (lf 106115691372703) (lf 69825364451415) (lf 1056893)) (node (lf 123705863954585) (lf 119311039013061) (lf 1892455) (lf 3244399))) (node (node (node (lf 319495) (lf 117659287601196) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 414379549934633028) (lf 140203773452463)) (node (node (lf 14027071633) (lf 15302516836) (lf 14027071633) (lf 14027071633)) (lf 3691307031) (lf 6241869851) (lf 8255266875)) (node (lf 1269787) (lf 12953460897) (lf 4722803383716721393696) (lf 3252619)) (node (lf 11208532131) (lf 1794253) (lf 57731273498697) (lf 1572999))) (node (node (node (lf 84122371432581) (lf 13087752250) (lf 84122371432581) (lf 84122371432581)) (lf 15906250925) (lf 1761367) (lf 811059)) (node (node (lf 15944596496389) (lf 138553498501216) (lf 15944596496389) (lf 15944596496389)) (lf 549473243359494170) (lf 68725718605909) (lf 70377133670492)) (node (lf 414348759850500116) (lf 46734143692805) (lf 1859683) (lf 3277079)) (node (lf 125905424130211) (lf 14027432133) (lf 128108608659657) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 10469629980) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 5436448841) (lf 8389501035)) (node (node (lf 918828891648401540) (lf 15436611686) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 6510288983) (lf 2072821)) (node (lf 47832446984211) (lf 1135012671697289372) (lf 139103053717709) (lf 9445881521099734106302)) (node (lf 12819095703) (lf 127008023060679) (lf 130307497681093) (lf 3260747))) (node (node (node (lf 2508919334607006007301) (lf 123156577386536) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 97318121824421) (lf 5704933395) (lf 1067481769849749676)) (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 1466531) (lf 119311441764505) (lf 17114783927)) (node (lf 3246771085906328846344) (lf 105015911309487) (lf 105785658223678075989245982) (lf 141304359002337)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 4353927054535982366758) (lf 3252619))) (node (node (node (lf 1368199) (lf 138550008840236) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 414379549934518292) (lf 576521232691560528)) (node (node (lf 1543675923) (lf 17046683727) (lf 1543675923) (lf 1543675923)) (lf 135801968320663) (lf 14967087323) (lf 16980599003)) (node (lf 50031738724379) (lf 565315) (lf 123710025212113) (lf 3350935)) (node (lf 11476983971) (lf 1794243) (lf 7047274537) (lf 14228185172))) (node (node (node (lf 110512261111941) (lf 116560715481146) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 4353827965996922093590) (lf 2007267)) (node (node (lf 10268876947) (lf 139653278580836) (lf 10268876947) (lf 10268876947)) (lf 16845889723) (lf 68725987057749) (lf 17249050861)) (node (lf 14832378013) (lf 97926090784102505085681668) (lf 7181492323) (lf 3309863)) (node (lf 11611218085) (lf 15906480325) (lf 128108541542600) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 53331750363153) (lf 7315693645)) (node (node (lf 647185) (lf 1695939) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 53332287332425) (lf 1040503)) (node (lf 100615582834835) (lf 69823216705583) (lf 9298154428528259072156) (lf 9408965512754617893054)) (node (lf 18144022470681) (lf 1646665) (lf 130307766132901) (lf 3293521))) (node (node (node (lf 11074117765) (lf 102266124582956) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 14698586323) (lf 8523735147)) (node (node (lf 5436088337) (lf 138551887888456) (lf 5436088337) (lf 5436088337)) (lf 12282388627) (lf 123709622493385) (lf 2056315)) (node (lf 88520954929289) (lf 140200551833775) (lf 140202833862815) (lf 141304291885280)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 9076870068535266394278) (lf 10469212167))) (node (node (node (lf 22541129293829) (lf 13087719478) (lf 22541129293829) (lf 22541129293829)) (lf 26941055131685) (lf 119311307415701) (lf 576520132911300656)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 1107986125593821334) (lf 14967070875) (lf 17114816699)) (node (lf 837756402579759250) (lf 1614019) (lf 123709890896033) (lf 3178765)) (node (lf 24741763391523) (lf 5436448837) (lf 7047258185) (lf 15301927012))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 122609976533143) (lf 2023651)) (node (lf 10537345173) (lf 12953542813) (lf 68725987057693) (lf 2089087)) (node (lf 4228128799) (lf 125908377215173) (lf 15369789603) (lf 3350935)) (node (lf 15369314469) (lf 15906480269) (lf 4501501009324950700074) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 94569274638376) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 123709085556937) (lf 7315497005)) (node (node (lf 1187975) (lf 15033983072) (lf 1187975) (lf 1187975)) (lf 106114751733905) (lf 48933972287513) (lf 8523800679)) (node (lf 118209782161559) (lf 11732412989545260630046) (lf 53332690034719) (lf 70927023841377)) (node (lf 53328528777233) (lf 3837319128084159971336) (lf 8707908163813707907236) (lf 3277151))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (lf 1044928033423917192) (lf 14698569875) (lf 69826438291503)) (node (node (lf 10805715081) (lf 14362001487) (lf 10805715081) (lf 10805715081)) (lf 1466517) (lf 1008925627905638600) (lf 8389615675)) (node (lf 972865490711134356) (lf 12953575601) (lf 9371954918370892693662) (lf 3187075)) (node (lf 8265006124671624773776) (lf 876623) (lf 9076870067985174806694) (lf 11543830572))) (node (node (node (lf 40134926016521) (lf 116560447045686) (lf 40134926016521) (lf 40134926016521)) (lf 486413501586505740) (lf 9003002018649834406036) (lf 1007715)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (lf 450585) (lf 1810525) (lf 2072701)) (node (lf 1286173) (lf 1613893) (lf 9445746397716005191840) (lf 3260687)) (node (lf 55528357437477) (lf 7315497029) (lf 860233) (lf 17046757502))) (node (node (node (lf 7379454317793767399558) (lf 1597632) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11745452199) (lf 9076770979996205891734) (lf 2056403)) (node (lf 14295441557) (lf 12550774941) (lf 68725718491165) (lf 4722938507100450177086)) (node (lf 6375596055) (lf 125908377182341) (lf 8634112179769926238370) (lf 3162439)) (node (lf 15369281669) (lf 778319) (lf 15906726059) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 1958095) (lf 9224444023324234498218)) (node (node (lf 86321394720901) (lf 14362869846) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 5973401685) (lf 9224480056518695862450)) (node (lf 47830433718291) (lf 1417373) (lf 139103322218709) (lf 141304358756543)) (node (lf 10671579287) (lf 56630687899719) (lf 486445941139210276) (lf 3162443))) (node (node (node (lf 2483200005) (lf 109962437656616) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 1728595) (lf 139104127590605)) (node (node (lf 1433759) (lf 17047249022) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 5973286937) (lf 7986667575)) (node (lf 7895918115861830975622) (lf 140200686117047) (lf 69825364418591) (lf 8658067553)) (node (lf 123708011454623) (lf 128107668906181) (lf 4353927054535982596166) (lf 3285391))) (node (node (node (lf 581639) (lf 123156845821996) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 414379549934632980) (lf 1076488969238724782)) (node (node (lf 14027202705) (lf 15436734566) (lf 14027202705) (lf 14027202705)) (lf 34638307581975) (lf 8255168603) (lf 8255135803)) (node (lf 17044376608787) (lf 17248559281) (lf 4722803383716452892704) (lf 3285391)) (node (lf 11476967587) (lf 1925325) (lf 57731273498665) (lf 1597575))) (node (node (node (lf 92918464454789) (lf 109963645616186) (lf 92918464454789) (lf 92918464454789)) (lf 3288719403) (lf 52232641372183) (lf 549504032302579762)) (node (node (lf 46731190542357) (lf 139653010145376) (lf 46731190542357) (lf 46731190542357)) (lf 549473243359428634) (lf 51133398294557) (lf 17249050875)) (node (lf 414348759850450956) (lf 55530236715013) (lf 6913040483) (lf 3195163)) (node (lf 11611185315) (lf 14832771277) (lf 128108608659625) (lf 102264782405656)))) (node (node (node (node (lf 1597573) (lf 13892812828) (lf 1597573) (lf 1597573)) (lf 96218610196643) (lf 6510223437) (lf 7315742765)) (node (node (lf 918828892453707908) (lf 16913006716) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703017) (lf 5973401673) (lf 16443547861)) (node (lf 47832447049751) (lf 1564735) (lf 139103053717661) (lf 9445881521099733975230)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 125909316706469) (lf 3293515))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 6107619411) (lf 1135037413930401964)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 1466515) (lf 123709622509769) (lf 16577781975)) (node (lf 88520954929301) (lf 105015911309471) (lf 140202833862875) (lf 141304359002305)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 131407277777063) (lf 3187075))) (node (node (node (lf 1630343) (lf 139649520484396) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 119311307530437) (lf 576521232691560496)) (node (node (lf 1812111379) (lf 17047347326) (lf 1812111379) (lf 1812111379)) (lf 855784546461073558) (lf 14832853203) (lf 16980598971)) (node (lf 10404224882845128286226) (lf 581699) (lf 123710025212065) (lf 3178761)) (node (lf 12013854883) (lf 1925315) (lf 7047274569) (lf 14362001415))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 7449468971) (lf 4353854988144777674774) (lf 2007251)) (node (node (lf 117108257235091) (lf 138553901154406) (lf 117108257235091) (lf 117108257235091)) (lf 9224227823600260169882) (lf 53332555767837) (lf 17249050845)) (node (lf 8117288054694580748428) (lf 97926681079912863791333380) (lf 6913024035) (lf 3309867)) (node (lf 95119098552453) (lf 13758931085) (lf 128108541313192) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 5436416017) (lf 7315693613)) (node (node (lf 647199) (lf 14228676692) (lf 647199) (lf 647199)) (lf 106114751783081) (lf 6510288981) (lf 974951)) (node (lf 118207768879251) (lf 69823216705567) (lf 1826911) (lf 2105473)) (node (lf 53328528793629) (lf 44535120453701) (lf 128108474179749) (lf 3342673))) (node (node (node (lf 13221601413) (lf 12886310956) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 14295916691) (lf 8523735143)) (node (node (lf 5436219409) (lf 139651399532616) (lf 5436219409) (lf 5436219409)) (lf 12550824099) (lf 123709622493337) (lf 8523849851)) (node (lf 119307817394327) (lf 140200551833759) (lf 140202699612375) (lf 141304291655872)) (node (lf 123708011454617) (lf 647245) (lf 8781695141208057757862) (lf 10470088732))) (node (node (node (lf 40133315338245) (lf 109963377180726) (lf 40133315338245) (lf 40133315338245)) (lf 26941055082509) (lf 121510330671253) (lf 1007735)) (node (node (lf 12013723795) (lf 138552693194836) (lf 12013723795) (lf 12013723795)) (lf 1107989974220062870) (lf 14698569883) (lf 16846250171)) (node (lf 981871590655615122) (lf 1630403) (lf 141302345474209) (lf 3162383)) (node (lf 55528088969251) (lf 6241787981) (lf 7047258153) (lf 16912449543))) (node (node (node (lf 6198790635083801870468) (lf 138550948364346) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 9076798002144061571270) (lf 2023635)) (node (lf 117108525703317) (lf 1532077) (lf 68725718556749) (lf 69826438225983)) (node (lf 6375612447) (lf 117111478853765) (lf 15772475619) (lf 3178821)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 16040960235) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 100066832859176) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 123709085556881) (lf 68726792429613)) (node (node (lf 1302673) (lf 15302418532) (lf 1302673) (lf 1302673)) (lf 797232803100295312) (lf 5973385241) (lf 8523800663)) (node (lf 100615985488019) (lf 106115691405495) (lf 69825498701911) (lf 1056895)) (node (lf 88521357631641) (lf 3837319128084159954952) (lf 9003056068993060733092) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 11543371820) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915957384) (lf 8043744303020015894674) (lf 110621361574202983892762670)) (node (node (lf 11879456905) (lf 14362992726) (lf 11879456905) (lf 11879456905)) (lf 1351829) (lf 1008925627905540248) (lf 8523833451)) (node (lf 972861642219094152) (lf 12953575585) (lf 9371950412022486253726) (lf 3195139)) (node (lf 8265006124671624741008) (lf 12175328519692063703106) (lf 1908841) (lf 12214919222))) (node (node (node (lf 79790579942186610048679940) (lf 138550679928886) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 486415151055273996) (lf 9002984002601856041108) (lf 1007699)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 335897) (lf 53332555817045) (lf 576529479968325724)) (node (lf 18143888236565) (lf 46734412161093) (lf 9445746397716005126304) (lf 3293455)) (node (lf 55528357404677) (lf 5167947789) (lf 860201) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 13423345736) (lf 24740957921293) (lf 24740957921293)) (lf 12819226795) (lf 9076798002144061472918) (lf 2056371)) (node (lf 14295474325) (lf 1581229) (lf 123709890978005) (lf 4722938507099913306174)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 1876069) (lf 3211591)) (node (lf 8412490009117514285188) (lf 909391) (lf 16040943843) (lf 92369446043676))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 1712209) (lf 1941613)) (node (node (lf 112710479126669) (lf 15033958496) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 48934106603545) (lf 16980549861)) (node (lf 47830836387863) (lf 2072749) (lf 123709890928797) (lf 140204310257855)) (node (lf 12819095707) (lf 98530627489893313900199942) (lf 130307766132963) (lf 3195211))) (node (node (node (lf 4630683653) (lf 13892911144) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 5839167571) (lf 139104127590573)) (node (node (lf 1695903) (lf 13422420040) (lf 1695903) (lf 1695903)) (lf 1499315) (lf 123709622509781) (lf 17114783975)) (node (lf 7896026205551422750854) (lf 140200686117039) (lf 105784551419033653416149022) (lf 8658067553)) (node (lf 88521223381137) (lf 119310502109321) (lf 4353927054535982596134) (lf 3309935))) (node (node (node (lf 1122439) (lf 125355869110316) (lf 1122439) (lf 1122439)) (lf 10994736881380318601250) (lf 396363501956268052) (lf 1144045712696787118)) (node (node (lf 7674638256168252833928) (lf 16912449615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4353710854812276670486) (lf 6107586587) (lf 17114833147)) (node (lf 32437673631771) (lf 17248559265) (lf 4722803382616941264928) (lf 3293443)) (node (lf 12013838499) (lf 1794255) (lf 860263) (lf 13422878792))) (node (node (node (lf 92919001325701) (lf 12482895930) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 4353854988144777773126) (lf 2023669)) (node (node (lf 46731190509573) (lf 126459138850916) (lf 46731190509573) (lf 46731190509573)) (lf 549471593488007194) (lf 68725718605853) (lf 16980599021)) (node (lf 10805813403) (lf 55531042086981) (lf 7181475939) (lf 3162407)) (node (lf 125905692565667) (lf 15906513101) (lf 128108608430249) (lf 12886147096)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 53331750395921) (lf 59930565189677)) (node (node (lf 253969) (lf 17047224446) (lf 253969) (lf 253969)) (lf 3288702993) (lf 48934106505241) (lf 2007269)) (node (lf 84022336846697872777953286) (lf 34638576148527) (lf 8265136760400524181660) (lf 9445881521099197104318)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 134706081112293) (lf 3342667))) (node (node (node (lf 11074084997) (lf 138549740404776) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 5839151123) (lf 1957999)) (node (node (lf 3288473609) (lf 125357748158536) (lf 3288473609) (lf 3288473609)) (lf 12550856883) (lf 123709622509721) (lf 16577781943)) (node (lf 84122774184073) (lf 140200551866551) (lf 140202833862871) (lf 141304358772929)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 117112149942421) (lf 495455339618631728)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 1107989974220161190) (lf 16846135515) (lf 17114816747)) (node (lf 10404368998033204142098) (lf 680003) (lf 123710025179297) (lf 3211529)) (node (lf 8338730055520019054755) (lf 1925339) (lf 7047274537) (lf 14362402902))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 122610110881943) (lf 2007219)) (node (node (lf 14295408787) (lf 139654889193596) (lf 14295408787) (lf 14295408787)) (lf 1581243) (lf 68725987057741) (lf 16980484317)) (node (lf 1302559) (lf 117111747322053) (lf 15504023779) (lf 3178801)) (node (lf 125905692598437) (lf 15906611405) (lf 128108407095464) (lf 13892780056)))) (node (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 6510223377) (lf 8389501005)) (node (node (lf 647215) (lf 14362001475) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 53332287332377) (lf 974935)) (node (lf 100615985504407) (lf 69823216672815) (lf 53332690034775) (lf 8658083965)) (node (lf 18143888220177) (lf 3837319128084159971396) (lf 9003074085041039229124) (lf 3211615))) (node (node (node (lf 11074183301) (lf 11543273516) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 14698602707) (lf 7449927727)) (node (node (lf 9731940489) (lf 14227767375) (lf 9731940489) (lf 9731940489)) (lf 12550824083) (lf 119311307448473) (lf 8389615723)) (node (lf 119307280507017) (lf 7084410014100092207262) (lf 8265145767599913156766) (lf 141304157438144)) (node (lf 123708011454609) (lf 745549) (lf 9076843046387410583718) (lf 11275395112))) (node (node (node (lf 40133852209157) (lf 12214460470) (lf 40133852209157) (lf 40133852209157)) (lf 486415151055323172) (lf 9003002018649834406084) (lf 974931)) (node (node (lf 14161207443) (lf 139652204838996) (lf 14161207443) (lf 14161207443)) (lf 9076653868811560468630) (lf 16846119067) (lf 16846119099)) (node (lf 981886983952629915) (lf 1728707) (lf 9445746397716005191888) (lf 3211535)) (node (lf 55528357404707) (lf 7315529805) (lf 7047258185) (lf 16912539772))) (node (node (node (lf 7379382255801213173892) (lf 139650460008506) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 8191327264458147414166) (lf 2023603)) (node (lf 10268876933) (lf 1532061) (lf 51132995575837) (lf 4722938507100450308190)) (node (lf 6375596059) (lf 125907571875973) (lf 15504007331) (lf 3195205)) (node (lf 11611185285) (lf 663631) (lf 15906726115) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 102265856147496) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 123709085524113) (lf 59930162339885)) (node (node (lf 1433745) (lf 16912449603) (lf 1433745) (lf 1433745)) (lf 864788446912544912) (lf 6510288969) (lf 8523800631)) (node (lf 118209782145171) (lf 140200686117051) (lf 53332690001951) (lf 8658083937)) (node (lf 123705863954589) (lf 128106595147973) (lf 9003074083391570215076) (lf 3342687))) (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 1044931881915941000) (lf 1744981) (lf 140203773485287)) (node (node (lf 14026940553) (lf 15034081376) (lf 14026940553) (lf 14026940553)) (lf 134152365310100) (lf 6376104027) (lf 8523833435)) (node (lf 972865490711134344) (lf 17248559295) (lf 1843297) (lf 3219847)) (node (lf 1335331) (lf 1695949) (lf 7047274597) (lf 12483354682))) (node (node (node (lf 79791760533807327459983364) (lf 12886425658) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686315) (lf 9003002017000365523092) (lf 1007667)) (node (node (lf 46730922074131) (lf 139652339056726) (lf 46730922074131) (lf 46730922074131)) (lf 279255615845777434) (lf 68725987057755) (lf 70377133785196)) (node (lf 18143888187405) (lf 55530505183301) (lf 9445746397715736690848) (lf 3326223)) (node (lf 95119098552483) (lf 7315628109) (lf 7047028777) (lf 92369177608216))) (node (node (node (lf 24740957888517) (lf 1572943) (lf 24740957888517) (lf 24740957888517)) (lf 16040452267) (lf 9076798001593970114710) (lf 1859795)) (node (lf 14295408773) (lf 1581213) (lf 139103322218715) (lf 4722938504900890050622)) (node (lf 10805829783) (lf 8412634141899923931268) (lf 486445941139456068) (lf 3227975)) (node (lf 1368103) (lf 1712335) (lf 16846282987) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p2483618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9cc1274991842e0b3a4bfc5c112fd263e2768444931b109c222498b87da167a4c4c4110a8d261e08f82d28f131e241de49858aca15fa4c1c11b08f526061b085d30b09254e069895292fb13b44be497f8aca18542c0497d89260d84225496d82360b424b5c5e50b31259609982368f17083c1674745877a1d143c54953830a05624a6c3770b3924f632d8580926b20540fa823b0b3216741f5803106f924ae08d82d2925315bc356838b0bc616da493c5e504712496227837c8f0b1a7435a87648ea7160432d86de8107103420b83bd01061e143d68752920f06c414d83488ee31d6c3d28770920b184436f48f983ea08ea468c37908ad20ae2b783730bc6167240ac68d03ea0dec2ce47fd822e02a23fbc5710b2d1f7607c845c8e7701a41ba83b08dff1cec3c283bc8dfb15942c04659882e194a056c3910bce0e32047c6b50dbd01560c484d30a71014e213846880a30e640588396803f1bfc32a86fc803b1b0417040038cb2197c37d400180a6000402887df0206013c047805300a200043ef8055104a040c00f8023009e20ac3fe4001800202b4028801f003a000c3f382ff02c21f723c3c3730b2d1cfe31a864a88471ac416841ab8ae61662010c7870779000e0008103016202bc056805300aa02ac010801f00460074027801b000603cc09c81a9035621f449f8887120e0c24446400380061cfc43e4003924a000c3da87c30f9624e449487d0800724940018161101d000e492892b0006234449c8803120e0c0440b4003924a108c09f813d0fee03ac47c8019000624e440188151209000e211813d01d6006449287f7027e000c44382fd0602068449e88e3015225341068926925714fc0b08002922707cc15f48938d560b423fbc8930fed20561068921046e2054149892b0ffd108e43d89290845241e24a84eb0895204e07a850d0d1210c422d47f792a617a44b647658a3a1bea39fc2fd107624d448344c7865e0b42047c0f3104206a409c4001811e014c02887df0fee1ff402a88250206013c41081a9027e12dc0008828829f19fc22d408f80a2053c00d810302861fdc3ee87b10fd2244c047869101fa25920a7c1430206015400d814f11221f1c489896b000222aa0a7c103009e053c07981390352000449f44c3835206ac443414f809e015408187f710122494000880e811f00043f84003900624a440940018fee0144047801f0046000c000892f02221d8439f8765029e131c261844892f70c9c19480a892f3084c054497783c608ea3fbc10300a60154028801f0046013c3fb882510561f7a4bac1f912e7189c2cc49718d560cd4168496f87d60fa437848d9842e08ea468c481097212c446c88d092db0efc1ff840107020eb24b5c69101f625964b582be92c30e2c356847a929f1ad430e86de91c310d422e47f98d761b823fbc04f003a008c010805100aa02bc47087e70fd625842f385e90ff2253c3fb496192ca25824b5c8f9057a24b24b2c3010ff6186412e49618fc20a5c0f5823e91c3040c02a80ab003e008c027801b11c225844b2887c92d31a341b9859c92cf083c15882d292cb1f0c440887b127e07ac49c8887097204fc09e81a301d602a400c8293041a08da4b1c20f046d258617e88e092bb00644a2c35306aa0ec246cc94511b1238605880af00aa238443e883b126a25724aac21312aa0c844afc67705a924d62de8301126a22ca4aec055107602bc010801d0036241a4adc20f05620b32483c7c71122244c48348e18286040c05780550042007c011801d009e006c470495984ee255e0c080a888470d4c1aa83c11126108c1d6495586420b324a9c3ff08020eca470c8e1127a20d24a8c725128f13cc30e86e2926b1c8c30c8652920f0c04459894d115e24d43478907057d250614a80a8927b24a44228939127923864a3894111c1253e2b285c10b05253630e825c928f17a434781f3128e0d4c1ac859c928f24842f481f300961a3c4a385990c0e0972470c92511c224e4469494b8866116a4a4c3b307620f8c1c049478cfe1a042b9801901d60362498c68d0cfe15cc498845c928b109c223482b924a20ac49c882892871ebc3b249418c2a17442c2493d927a20ea49fc925110524f64928840927712dc076813c927313b424a844a926f07ac4234895912a006249ac1f3115d24ce3e588b9015124c60768018925f109c2428446925b10d406c492b8c2a0972431c8630f7e0062395c72b110d249e4708921105720ac493892c91c32384495892d897204fa495c889036a2382494c4b9036a04fa493c821036a20aa492c0fb096e04f2491c68b0d222352490c5e903e608ea48fc3110df5247604c83bd0eae1ebc3c3491b859e0b4c0c58124923319fc226859c922f10c423d49158ade17942d94913855a0aac00c4911830a034c091490f892222b2486c43108e9242e30386de921303b421a845a920f1a3c3e3889101f603dc07580190ae616742cc83eb06f924160d080a88ebf1e0c3a5c0990e961d7a481c35b088d2406004801303f91d0e00280990e7a1ebc3ab4741800a1d0c3a048ff813a027c19b48fd800a0ef43a087ab0f111dbe35d86de8eab1d543d6876e91f706b40cf80a891f307840f8801891ef0d8422143cd879a0062103c2070c6e169a47ac40d09e2151a479c4e10a2e150a478c37308ad239e2e885c711cd) (ReplayFast.packedGroup 6 0x28fa510c6530c9a10345104a478d820c4c31c86f88c27184c3c44a458c6a1a6c37b477f88321dfc3b54a438c12159c2c04a41885213742224a3f862a1bea51ec3710bc6165a0a1c1430a2a13620ecc00d03b1271e44089c69477076c2c04a398bea191251bc2cf05a6062c51ac0cf024928ce24b80e5131d28c606b8684945f0a041104a2d8d821d92515c1fb129928a63608a04944f0a3430a89ce944b09e43224a238826102450c4a218c66008250fc383072d1d9634e8764940b1a6c5024a1d8e8e1ddc1c44a1b8aca16a20e4c1c90d090d8e006836294331464290891c8383090c2b681c0942f13b42a1428b851601f412e47cb801a1f2a4e3c017002a00343d749818c2a26024d8c2ab0f751f2e00a80170f010d8e00b801510c5076600b87ca80b3039c03f836300b20764015474384821d0a490c59d0b320fac1be490f8c2a194a478c09d05392296353863f0b6122860c280d3024d2276334867b08b5226e31f85750c09053e335814e90ab215425287e29133226448787ea9133123425287f2912b128c24f87ea912311dc23c86ad071d21ee34685710d09214e34688f090730fbc1f5845e9047159c33248078ad219923f4c68d0b3d139e37186df09ce13ec35b87888fa719a433d845c8fa3050409c84ab024d1f3e337868308bd16d62da86730b711f2e00a87b4856b19bc34182b50f8f0d4c22f4461893e118200cc7d100311eee3eb88228f631ec43f447b78f7a201a3d7c7c30f5d1ed63e588948f5b1f3c3d647ab8f6a1eaa3cec7d30f391e4e3ed87928f1b1edc3c647818f761e023b9c7c70ee51f1636589208e7700e439d40ad880202b21e8c7c907a10d560268354872310041c8438d88020e321c7c401071d0e261fc8388870f0fe41c34389869a0e221c3c34d070d0f463e283d0802f005c1e8400d801a0f4200ac01507a1006644d80189047228400c47e98fd20062403c85300311ebe43d80188f5b226400c47ab900e00623cec89d00311e4e45280188f1b208c00c4781907200623b9c89100310f2e1e5801886ab0d5400c435786ae00621e0c3c100310d4e1a9801886b30d6400c47498ee61d221dec79d077902663ce8098800b1e74002477f8f3a1e4a3bdc79d0f011da63d587688eef1eac3bf40218f5e008239ec7af0e791d9e3d787768ebb1eb43b347598f5a1dea1dec78d077902663ae80988e8f1d6404c40058e8e00123a4c7490009020e1fb8082926b003449a4949890a26324a2c723120924c61ac8930924b25144a442078d46081a490c43313611cee1a989248dfb12dc39d42098b821bf2056c3550159043e03989208087010c10440418082043a105c04304150db61a5836c8c7b0ff431e452b87f614aa293c3fb0a4d14a61fd852886d70d2c1b54061807e018202fc03f00bd017601f805c871301141c44387808a0e1a20cc3f70831044602081108ee30cbc3b8482b8d1a20aa1bec35306f901e6023807880eb011c03a4077808e01da03dc04700f510861ff8420824b012409241278092049a091c0490245088e02582228443012c1104645880a191210fc04b043d089602582248a73100c29c443d86ae10f21bfc35306fd191e20286468af70d642bd453d880614f229bc4030a6d14ee201853a87230d541c8438d86aa0e321c7c355071d09fe13f89c680ab100c02a491180922442503c40307fe281a50ac635142715942d34a11933e1b82507c6ad071616c24d1c38b13451d6e3ad8098941b18bc38947718d561b4c389431b8ee20c6a505c6730cce167a39ec73d000928260328236940f156445f4a058c6a1be2501c4eb0db9280629f873292b303044ac49ff89d61b824fec573039d1fe627c87f893f7272c42649f98d62048416849f7823611da3dfc8690f7d27d6039814093e71c8c35a86dc93df1c8c4f749f18a4a148c48e49ef8ff21f924f6c63f0e1511f620183ff0abd11de23b867508f927ae33084448f4b1fe417988328ee31dc404c475b8f4a1d6a3fac495093a1fd21c0c3530701144e0ad851293d31c8c30886e293cf1ad437045838cba1b72220c6610882160a4f2c11508f125e616882cf022e25e24f1c1130271278610982ce93bf1334265847491631a0c23c482d86460c840544825904a17842e6882c904b20942e788b092830a6c4a049dd8d561c3c38684050cfa17fc16782170c89276e19983350151276608d813e93af0e144e949d58e462732388c06d018d1c3e38886710e1d1686370865d0885166e2d0866b0b35274e213846a93a31c944e649cf8822194a47cc7230ff101ae03588f8939b186437149cb8d6a1c5c37047bf8f7e02a24e4c6b10d09271e300824c938b01c411e47398f5a1ce400247798f561de24dfc611137d270e039823c938307fc02782288ea31eac3a849bf89d61b8a4dec47b08fa10dc29c49bb8d7626e627986e08f1f1e3c1de49b7849a0bb24dac67508ad26ce21884a908b526c628084d8935f141c2598458935b104c1cd495785a60b44140895693570b34168822d1353199c15f49a78d220afc4c4c68308b91186394898888b311643368460934b19c416749a380e60ec24d0c4eb0889267e32e8444930b0d844c2499d841e246a3aac3850b510a4614887550131266e0cc8546933312844c447578eae02624cbc5650b4926563638301111d06260c481589327)) (q (ReplayFast.packedGroup 6 0x1a445944449801e112239cc34b0e712a463468ab88fb3232c3ec47b390161eca4abcb4512ad24d60358934933b1c64598495f8bca257a4c2c011133904262418108856f1b1454841c1854a070215ac2b7056907b614c81ec8fef1a343fb45c38b862612593c69f164d2cfe3558b3e93071ac44c14a4b8d7e292a51ec56f147929862428a60930f1ac44c34b5d8d622d7244dc6cf113522962ba88a48f9720fc3e5436390d20d8a056c04d01590e460268390871f01341c74a71885210ac3a487830f1e0e1c5384b7b8cce19cc4904b7981ee2dde0f882be96eb2c0c0934b73817e01d25b8c37308b92dbe39386e296db10442e4839696d702740368127027d11ce239846f07592da62e48385159f2b3c2354b678ce6199c2cc4b23842e1abc5604a0985362c8a0f6c1ed14112ac628e8519156101ae2f4806a96cb1854144864c8fef0dcc2f487f69583179456049038ac61984481859c92372d1448d438d809a0e325b1c82d13f202a258dcb1b00ee08ea5b0c68308e92d7e2e486350e422c5a131c2630bea18b24bec0e512f9286e2e18a1a933b004c4ce4b5d8872047c23f4413882615123aac5c30aca1d525adc35f06ca23f25acc2d303160b3a5abc18f08fd2d5601c837c96a7040c4e94b518c6209142f944a1894210443938b42969f20441818842969b10d45a58683057d2d2e0f081f106ad2d26570845c968f117422d83e906fd2d16024804b05a52d0e0cc84f30a8d2d0611c8b1b053d2cfe1098333059d2cf60e882be96771a8432d85a8967308e4017823c80cb0a6403281ed047d1e2e158878a966f19fc22f4a87950e11aa59ac21705a5061630c808e81a7034c0c24b3383ea08fa598c6b514092cbe1f58380965b18d434e8b2496570c445144b2988b6115c0778352942b1a6c50a4449856620b422441cd839a0ab43d74449889202a2593c2a306220b1a592c5650b7e169a224c11d05a10d3e1a7834b08912c8e038823e830b06140924b2181ea12dc22c4b1f8562086c169402d827600b409f4b1d85620d5258dc239017a08ea58cc6b51371261e159898692bf15bc0fa81e306aa16da166c95f05992c5e1c2869d0a3a169432d86f68b731ab42f3838b0b71268639289a10cba27fa58ac27d0502073a4c5c3f31315267e4cf86dc9627111c330857e9623138428c8542961f07fc11b4b0d88221502402c56710090b5614d8295105a02a408b82d4922f046c35884ab122d2c2e35a8944960f1a9c5834b0989c214642a047fd8d5e1ff239cc7390eea0daa583c643064e1c2a582c117027d2c0e0a0817f02792c061b0892e8b2f1a1c2cb40af815e02c432947878d1a1e1a57fc19106912bf6419861d10e1275e3cb85288d47158c2bf41098d4604244eb4afb8ade15cc1124af98cea117257bc18d024d2bd628f851712392bce08182d295e3196c2bf4aef8e32023a35bc35b08bd182e30586b70dbd2bb631c8633123900de016803704751cfe20885c90e7d2bae381828506712ba60ff85aa8197032c0204ae78b920e141cd47058236260c23b86830e0a0b424cbc5bf0d3618d44cb4a158b7e2852572c4db0dc12b8e07d89a695c30d6c2bf4adf88221512091c0cf02452b76502865b0b4926f623b847b137a1a0c0c789f895b70b3c186801e95b30504067812695af03ec22d4ad18d7a2b42309c42708cd1826304861295ab10c422b4ad38c6a281400f86bd14312b4635f891c959f19842d24acd8aea1a12565c50108b52b2635f86f68fbb0dd43ee4ac78c2a193239fc7210e7d2636276898c958b03bc07f8862933b0aac4ce4ac383e20f3255cc2bf134e0ab41558ab8958315bc2db4abf8d06116a55ec4a908b92aee25b845c95730dec1a94ab7909e1aec42e4ab58efa0e1a559c27b03960932324c649072d2ac61c387770f111d7e2d385a504061d7c1c34aaf88ae2ab622d803906fd035606a81268fa71f4c1f4889c8ffb20b416782d1043a1ff2545c60f15152aae15382d295530ac41598352954f0dac3b3874e954b1a341b9859d154719ac33f845c90030bfc4004aa18c821c2a54fc69d0a3a1bda1aec493089629041ae891c953b187451d4a9b8afe19842214a998c321b7a54bc1fb0f01121e243898c8327051c0c98162952b0c445164a9388760ab43424a918296292a547c4f913952a360728a1189f22842545c567147505c60b8817b0a85201e15288069513159c2bf4a878cc216a2402c7890ad21d023d9c7b3100a2472542c4eb13e52a0e3578577043616ca3ecc7d911462472540c4a51155224e192889294fb29f453fc2ff05fa1ffa53ec835060a200a53dc4f50c2e1b723dbc2ad0f6d29e61a7834b088529de1fb83fd0c9507562b481d494eb15bc2f1859894e7036c4814a718c621692537c5730b3d29b616e87fa94d71a3c4744a698f4218f2533c8c9002e003400a87ba94cb145437d4a638602220a0ecc8b903b1298634b805294bf0a3441a4a5d8602217a0eac1d50b01296e18087e694b3066c2a34a218ca6288420b875691cb0c0418488028e571cac396873111c91cae395888e94af0f541e9844a94ab0d5c1ac868494a71e3c37f87490eea0db6152880706d92946180830710690f6622283d9088d2936214814b09ca29342644a4f8a4e293621484bf0889292e21484dd0a321322524c17302ea1bea51fc6c10a42) (q (ReplayFast.packedGroup 6 0x1c7c2d08885170a087410d8be30d2212dc15f8be1060a044c41a87af03f6253c4444be3910e0c245ecc88d14a6220a5c2c71f054e2e1416745a186122234443888f0e3e1abc1538bd501e6120408d84ab09622aac1688139110621f410e8bd90d1e16844444be181e60a9c1688bd902711006442851d042e1abc5f0865d0d8211a4200885e97c3147410b86af0eca1bdc186862f059e1a0405644138336104a3bdc77b0ed528761fc8a1c963f1abc58f4bdf91b20afc2f3869109752f7604e818102722f6e017807897b303cc17b82bf067200bc04e8078961b1c845864bd5826a2f525ebc0e901e21eb2195c6af043a0cac16b4bd5834e1fba02ac439023e036402a8b5c97a71a4415f81f1168d2b363648acc976b15dc5da4941802625025d4c0ef01fe29525b1c66f0d02085c5d48b6297a300e42ce42fb9006217c17d8834979f1b3c36880169673297c3294ac1842e2ce456089db05a52f3610b82cc85ab085c16a49ed8d9e27b25e5c21705aa08f25e4c1b1034202a205cc0b902d92f1e0188b46978b1b4429a870892e71a1c0f78972978712ac4094bc186e216725dfc13b0282046403680a8977b069c0544bbb8c7a00143d34bb98c8602b25dbc6d112f52ed610d85b697672d1442c880c92ef083c4bb4bb190f625ea5d7c06302812eae0378baa975b01bc0544bab834e050259cc067042e0b341698b39006e21a409c4ba98bca24d2540c49d150102b62dd80ad0b652e9e31f85750b752e86007800700221eba5cbc6210b3d2ce634082170b6e2ce44ed4b898d9e21ea5c1c5e50ade20545b18684935b142c4d64b63842e276c5604b1d842602a2503c4390d09276e1598b1c937b003400a80170f5926b600a800d002e00624bdc37b06f225e61e88959802a005c1a949578ae61a122cdc3790c52166a263c2af098d250610d891a91f70dd422c48f7802e1dca026c049009a11ea466c04900960b32464c56f03de1672462c103118707fc45fc30d059922f628589c68c07180c0e745f3886217ca053c0a7128122e605389ac85ab029c16a4449814e1122454c0a716c5220605389bc8ffb029c3fe400d814e003200ac0a70029005e0538016905b029c4164869814e256242cc0a713b5209e053897a901b029c4bc47ef814e255a054c0a701511f2605388fa8f0713ac47b46d98bca1b62399c4570072116a36cc56f12be24d458d45f38952214a23ec5d50b01101605d807488070dcc22c440182060ffe15782d2814f029c44043c78c6617ca1dfc41714b10bc63a48782858b1c7451440a7814e23220d7c2a7059d029e0538723110206bc05386d9110106be35d82c4814f029c45f87231102203427989bb10d21b8c30c82f0814f06bc45c80a7119a220439783c70fde12d41df43c7814e2334440847d05b621620d7c881035e0bbc4344363824e04ea0d7c6bb0e461fe440686e1014e233444083ff0806136c27588bf0e5e06ba091c4eb16dd029e05383631171029e44086f30db60f1c39980a7036a14fc39184b502450f2639187f8814f220405388b9139613e417f880c86c7272c27c880d0d6a2e82162c3c90dbd048e4138a06814f1f2437986db078e1ccc20080a708061a34461836311522e5c2aa8405118a0b1445e8431171211dc091845a86c70d8c20083ff0bd22e0a5cbc6f30db60f1c39988c30a7e281c485c4db1395230e3e486f30db60f1c39984a7096622f445482c5174d1f2658588c2878f220417f83c7151e20321e3c8b9121622f458583c711851b661798868879318645cb43c78d1a10c437988810db60d8c3e48401078e0f2420181f305de1b645d488590d622d741538685057e15cc07f83589753220417788690d6a1c8c1888a05174f10144624b8789562e1a485c6b5174e231420289451185101635a872306c61004202856f0bca16c45d4890b16cd2ea60f98362974f0b1445486350d6a1c8c1ff8403153e22fc2598557104f136c4f342c58c6a171c34986b50e4612341c28b690b56281408181ff058a0c34166885886c70d8c4134a99870a119a30bc6170dc520fe35d8a9885e30bc441f4ba58e461b7a5d1c72315312e7e39186e086c70b6442c8b9f06c622043918ba289f7185c27d86e297470bf454c883e97431c8c36f8619107e0c0c4404b9f9102232618088c8973b10c407d845c973707a40fd8b99886a0d5a5cbc303107d087e0e5821e972b040c2364b93854e0afa5c8c11305a525b6358896c9713100420184a717112e3e22f845b0b2a00ec1d2837e8b4313ac1b085a0971b13cc4e54b8b895624323b8c3610b0911f6201840517150efe0da847c86c70f1c1e48403077e101435d86b506c61dc44664b8b864a1c3a5c4c6b112192e1e07d8a90970b0c343c24b8386e60eaa0d7c1af0ab92e06137826b045126b63118629002d016e02d89ac96ff0a9c1684259884a1112041c08304b11f3e1bd87ce96fb175c5adc36109322c4a3dbc2ab0f6d09c637d82710ded207616e881c93cb10e44f24b3196b20b3c0e7827d06712b4e36a85fb05d92ac60368138869b0d345584a5389d61c6c4f3435d8696294a1a7c34f06b928863908a20944f1c8456945df8bbe289a594c34b16b5288e1fd8a2295db0ff45764af587f62bd24f8c3fb13e129363628a4c94330fec50c4a038e4a280a567c6a1159d2ac61fd8ab09573) (ReplayFast.packedGroup 6 0x223403288850e361e14188885f05ee230a026c9eb0222010442882f910be0c44280804d081d1406255840f8e3e28b444242b78d1210cc56541ed8bca077a0c1c6911699019634880fb095610c422e845b081e0fa40b5851109961d843b1867705520aac4ba847906160d5408c87dd03760e3c0f685af00c904ce07d8977127e10d43ad404d81f61a24218881308ba116c280840f03061d843b18677055625d423c804d06a604cc0f887dd056e08dc1c785af047d1d8e4bb893e8ec3003c4484183830614e23adc2bf03e62f4a207c0fb028204ec023806712ee04544ed4299955a2b52088c88302220a6215bc141160603040dd411191061c7c50d89eb05f2217c1888a2d05f2217c183883511ca0a8c18886c1056e0b8c00e8241048a052451f888506221b0427684950f8221e443f812914462c9c08887610ec600843ad840f14b1288e37c862f0df61f0443c887f03fe288c43e85b9140a222a511c4ed092a288c2a3819b02ba0d3a532c3fd07f6007a50dc04110a122460758439022a04f40398890942f14742448b0c93d7010417849db85560d4a0cec635033926b62e98361072d263e5768ad10df1263641a83071119260e492803b076125d633b8b6091cf14044d645cf8d16178c2b78974880300d41bf42f19042086616c8850834f0bc41c4406983f607a43c640418082223a02dcb4700761172020c04100b601a40c2c2a712ee236449f4069910e1c7c02d8041110612540348219080101a64438883092a016c020888b00d201cc43e838f034e22143588184834f1c7c2e74069910e0a9c02d804111b201a433386b116f222143d781e1034e0afa034c04100b6236444588871106125438f87c300d20e44442851d016e21f41bb88e692ef01cc033804701f61a4415f81e103e62e645a3493f81f61a4409e82bf16f201240f08b4b06a61172473c2a711ce18d456d81ff033b169c32d8a4480d3046c034818512ce067249dc20f0f1615cc59882e9039d23660758113027922f649d80f906a902de2e68385016d220610b86af0bca257c46c47c780e60dcc2f483b08b9f17341c2851d016d0dde03985e912ee0ecc1d8837712ba2aa4089813f01861fba16bc5710c0902de5ca87c6811702dc04541858236220202dc88700b60104445871f0432221416b888d1632200c0c2832d860a20d216bc32d11061a4415380fb09161c7c35785cf084a0b5a2e7cacd08b60ffe28088bc865b0a6421384950e3e0b5e28e846902062f8a10cc2a70d5e046c4588881163e03ac0cec0f706a905e60bc846880b7221c02d819d110a069e24580db01e603ec401898d1105067602d88210b460104358811b11020e0c1c781a710be1b0408d80410339069e08d86b101b620842e787c30b460abc1ff8ac305a207fc10c832d0152168409f81a7100624fc24a84ed13d616a202dc5a30082016c03488850a3a217c36082d680d31ac408d8881116204f4034838e80b71c7c02d48c39632200a034c06913b522c6358811b0a1704f409d80bb0fdd10be3468b70833b1c7c2e782d70a2a11dc1c1819c85af1c7c522429994a62232149c68313b6260a0efc6870b39067631a86b10b4a16ac32d81ff140a1bdc186851511620b5a020c041111d01560ef823705260a640544041910e010415380550206046c0898131110a147446188830d220afc0c7c1e103e21eba02ac71f0a16222c020848100aa221428e8a1b096e220c213818f01b603cc4c78802831f12dc44180730a3a1c7c24081390322063c50b8802831f01cc09c853b033a10bc186818e94372214153848110fa12ec1c2869101f60afc0f9888908ce286c32e81ff117e1bea02ac71f0a160a9c02084810d6212ac25882d111060e3c43e830d00aa200c27680cb088a110c06d8361111207cc34782be93ff03dc15f4055854e03cc02a48c394c222123e3c4670cba198437d88c30b5118ee1ab87c68a7701b40d3813888db06745de442f919a2c74166418f8c6a007a065c4250cba299423f405582361ac45a282d105a62f5402a820f050204e4033806d06ae2d5c0544041911e142c44588871042120438f80cb110612ac25b888510fa010442f805b85ee0be429d88028083173c38f8b170c7614741c287c110fe0b040948a3f08ce11b402d842f0081032e28588870e3e032c44686b513fd032e240871f0f8221e443f82c102520c2440184ed031e221428e842714c2150c2a08445088605c4065819b02ba0f4c3b08763149600843ad86bd04e1063e34582a709021ac408d84b105f22aac168838f05020ce44a7818f01b6096423f4a2f945e2aaa561c2af07fe28bc16840418eb61d8c02048098a3e11b23e2c385101116860238bac8a171abc1538b450a16085c55582cf0236044c09885a1015a0a1432387c503c22b0a3e2c6af042e2aac09b813102360a9c5ef45a18cd615dc5bb83588a17221c447871f0b42200c285853b96322232285c887111e1c7c2d086af054e2d14240868b170a221428e8be30206044c08b813114c211a429d82bf1106109432e82f9159a1d940a9830d0f8a0b3c4e3821b0a160f0401d845e97c70a9c35782d1061a0be4516885e970b1abc08d84b115562c7c10e8b8517c303ac07b87ae97bb14745304b85854e0b4434582f90672253e5ee82be8b430a9c35780f306122f544478887111a)))) (q (q (ReplayFast.packedGroup 6 0x1a441bd81fb081e1fa239bc6c105c600740a381490e85163615680ef0eb5140633389b488030dd41b7895887bb1b3c55043d18a0217a43e3881503c60d521d3c7c3030620821d1c3a30562073a1d1c67f0af21cca1cdc3d1002e003400a835306ae115a182c61f04ba0f742c242e98c6e080c2d5426d85ee200a116c6d5073508ae15587ae84031de43c841fd8d5a10c434282ab172905de18a82e302ee1bea0e4c1490e8101163188044838b2cdc3f441bd854e244a0d6c89b13da0714174827d0495067e18982e104da1be20b5c3c3079e18aa0b4c485084e2984233810b034d059e37b801f04d22b420acc4f314d5031e30e8752810f2dd409e403b911220d40ed8820806708545dc402f81fa1a4415382ff0d562acc15f8b4505ee0c24182803b08be116433d8431086a10cc0c180b9005e071c0e1885905a6246c09b8b2102b20e3404381d3163a20940b5402f81fa0a9c34882bf0d562d14559803b08be10d405c830506120bdc17f802f135e06f2017c0fd054e1aac559869105ee00ec22c845f08660afc5a284350172060c18281fd005e00cc063815997aa254c09c40c7886a10c435584bd018e056409281ad02d9031e0cf897101a605b205cc1fb173500ee35582a7168a03f434882bf156600ec0f4858d170a10d45c4403b81fa0a9c34882bf00760c1418486ab168a2acc17f822d06de07240fe8b85167e059c0c1811d08b62e3c05484a9096e0e9c25983a30172085c1158201018e05a449682c90e6d02e6169823d01a602e20e4c36f0d560a9c5a280fd0d220afc00981c70386072419a885905a610c42268bab024908b607e82a70d220afc01d830506120bdc3558b4515660bfc200837f07860f8c116816703fa071c19987c903792e2622f8b89176e1a125cdc1e906ad2e6635d894492a7254c0b64ab385ee141c28684db05fe2aca5bbc2a716ed2bf637086e30d762bf2559c88d110e2a7642f86bb14d71c9437041c9979e072244bc82b03d207ec1aa417f82fe0492236c821074b0b743f341bd911a221c41a885f11121c9430e876e82d72234410888b106a22242b28a9c82cf03f417f86ab054e1a4459f8897057e0c240b3816b08da1f240c181f103c2116c22f863b125a047408f81bd097a030405d83a5047a0b2410b82010e6d277636884d88e6f1cdc4ee42018a6e13441e78200845b1aac153816d12a60c1416882d3168a21640e181fd045608b40634159886a10cc0ac498f81f612d40a041c78386071c167404183662f2402044158d2e0e142e685a88817102c20a898e8feb188c3fa497387de18b21d7c68b14d508be15f82d3045e0eba23fc869017608f221bc4370a6a11fa0c0c181066d14a60bd8528912f0a9c5a2457b8b8e169a100c57b0d09074e1e8801512e507060e982010381185e45d86168f9b1a3c4904617912e1f3448e44f58c022aca271c4f50c2d0a9635c84e284870a94121801c8f63003c00387b0972f0a9c4b6497986e61a342f481f30b3a2a9433986790ae62ea2399c73308ae0dbc4bc4b3d8cfe15dc5ca491185ee0bd43ff40038d82051c290800305c51b5e51b8b3c88ff11fc48884d8835b06b43f7439b8dae25ea022c56b0b4900fe022803f07352e563998ab8885b12fc21684668a030dcc2f489690a022a9247dc0f911f52e1601d83528b13115c2c48684970703e45d74b4780e6019c5a34b7181ee07ec15f4a2383e2288a5b4c8dd02361fea59ac6af166925ce006801714a9195e2f2897281c7109c32b405781c6015a49dc1e312752d8e3578bca82671a440994b518d1a2d8a560c6af158129c63068b5094cb1aac5d949418d5e25024d1c5e71345195e32b8a70931f29944c749a1892a268202bc36500ad24ee158893a929f062c4a74b3185622cc23c6c2270f191d6e348875a8197195c06548058e3a28120cec69b0339044634d81108ec31a343b0435186a220125b1c6af17052b062f28ac096c31a445d44b578d422da25a8c6c316a11c16358870480ab004402a42d58d5e0b524a0c2b11281268e25889a2823b0acc08e41ed8ade07b24f5c6a113d528760228a1c8fbb12dc3ee47558d421d5248cc68d1231232633b8b628f0b1794464471b8e361e12558c1b1156124fe358893e8ec714fc3b141ab8d1e06aa473c22710490cae28288e6809b1a1c02642af855e0caa5a6c6a91789131e35584c693db1a9c4f64b1d8d4e2e9a58cc6af176910061f68400843f09ec10f47b7854e1eda4b9c56f12e52c5e303864c95bb03dc07587ba95b72514423492b8d6224aa566c5f70af523de00a800d11ed2b2e1a583510afd2b0e3cf8526955b186441d415192de0e0202bc07f03ba015c015411d823a054406c4aa9823204fa52ccbcd10d204fa516c06d02811e360e8897f0f19288e0f087ba943713dc1b3844293d7109c2418a9889c7138c37046f5816e17341c286f50b55276e30c8aee9323076c4bf406983e601a22e2c5650b8a28ea4bbc6af13211e363c681eb03c207c43c0478d903607dc0f2878c835707a40d5493f8872047c23c48c3855a1e02448c77906d5204e274840d0a8d1fd62b885988ec7128c3fa87f080830104447476186e620ac5cd845c8b5f03ac07b87928a0303e449840418082221a207c681057d044631a8adc80cb0ab407582be809b15c45cb404193d601040888851009a) (q (ReplayFast.packedGroup 6 0x6ce0d98732836f06dc39941a383461cca0d2c1a50e6513fe27f87328aab155439944fd89fa1cca0dac1b50e65153e2a78732894f129c39944af895e1cca256c4ad0e6512e625c87328aa7154c399441d883a1cca2a8c5510e65107e20f87328a9b1534399454b8a961cca298c5310e6514ce29987328a5b14b4399452f8a5e1cca281c5030e65142628487328837106c39945078a0e1cca2a4c5490e6512d625a87328a0b1414399472f8e5e1cca398c7310e6512ce2598732966b1a1c31286ac865719ec36486cb06552be62da838b014524c61b984b7126125963338af8910f28e4109896512a91cce39982fd110d22461598b9089cf0aac0f082be84030f4c1b58201083100a62e887230dbe196c2bf85810dc613ec273802909f22242063c5d10e46031a599c21b039d2c8e35d8ba2945b17a44a6486f8d22060c22d4845836228b2399c7330e46221c39988450c321ccc43786de96430c44402486f8d760bbc43749ab854e25545588a39105a26ac09c47bd8b6201cc3de4b1f8b920e1459d4b1d89b61b8a552c57306b124663468373154a246422f4b1989f21b8a583c7190df1225e44b80ef0ec12bbe0ed898088f70e2c23d4ae9854e2dc2471c4ab11611cce39988868bcb12a42f247338602238a195c68906561cca566c06d027d2b063768348957320b440643d1896e0f42559c5770aea0ac434243c7878e006448b4aa1905a0d22548c8270e190d061a080a71507045c1664a758c6a171c1c28ae90b0529ae10b87c694d3045c0544a59858616aa52ac0fb12d5030606080a885370a6c3884135886216d43424007800e04d2020c007008102e600380b883fb001c0fe4401800e1002524c00717090f4600383d088ff001c23f4979800e25e24a0c007128124ce0038932947b001c5ca4761800e1d820c1c00703050dde00383768c77001c31d42d5800e0b5251cc007179128be0038bbe8f7b001c3de47b7800e1eda512c00716c1285e0038b86814f001c0534a0f800e2d2a4f6c007157122a600388a88d5f001c35749a3800e2a424c7c00714a90ad600382b486a7001c1a94359800e0d621e5c00707952576003895c879b001c1e64357800e0d5a1e0c007078120b6003882c90d3001c4344827800e209a406c007101924c600389308153001c05449778526046c01649618a4229242a148bf895211d2424c28d0c99160e1c285cd0c6a2d5c081871d117e0442007c4eb0e4e18442c1800e8b47168c51248258b462092019c03310910fb61f6884883fb07f442447c78f8e212244bc897109106b60d6884892bf168c51c4941967a2122499ca59109124a62d18acc924f2cd4424491592ee2122473cb231091195e32b88488ec31d8442441ed83da2122466c5a311cd220644088488b9f173c42442af855e2122464cb1f10910b5616a8848914b2504424489b922a2122431c8c9109120ae5e688488ffb27b442447db963a21223ebcb5110911e163c288488f872c6442447bf934621223decb6310911ede5608848815b02b442446d98db221222dcc5b910911ec64af88488f072c1c424477b941e2122357c7fd10911ab651e88488d4f29d4424464595062122321c89b109118fe45288488bdb20ac42445eb924e21222f3c929109117964b08848843b08744244215842a2122108c2111091086e10d884887170e2c42445ad8b5a21222f1c643109116ee31f88488aef15dc4244217842e21222dbc6a7109116d635688488b67179442445b18bce21222bac6af109115be2f188488447168c11142218b460882249c5a30c8908962d18224872316ec424438f8b6a21221c4c5b31091028e2db8848814316c4424409b8aea2122025c56f109101262d18390808f168c2f540198b460e3a008c5a30bd9003e2498782800f001c00783010f85003e39187d6800f012400880470032026c05180a1000e24cc3e1800f05b61ec2007c1b5131d001e0088007001e1f0c177830105fe218c3eb87f90f5500660088007001e00640258ba084170e243bd820a80970044003800f05de0c0417f88630fae26ec3d540498f7e1ef43db86ab0fb61b04357884900960124166830d10091ede3de80070f6e2d123dfc7bd0142026c05187bf0022001c00788cd063a1eba466c8cd0f79278e26d8948937f114422a81408dbb1ca44df441389d61b720b3c4111612285c28e84f10a8a104c0ca8aed02ce19424ecc61109e61b8a26fc4df0c16023c37184ef004229a24b1c1e312c504d65e4813512a92746039823e911713b444549b595da059c32649af8e52267e27589cc933712c44ec497180ce2cca4b5c4310956116a36ec611133d137e35c84df0db9247e360891e92b31aec5d249538d521c2a476c0db0889222e0ca854290e713b44cd4849911621cc445884911d924b627c894890931c8c44582fd107e2122439c2ef10e5246e35d8158922712ac07d88b091db0c0447648bd81ee05441d648b981d6278a42cc5d9018d20961538013022628bc1684003862a000a3e4c60715dd174e45c8a6e818f076c063432d8c22174c2bf41a788d2119c08281a685ef0cb4446872505ee20fc42f47c780e6179c11d43ed8ade25aa1e3c07309561ac408d891712ce22f409e43818d8209141e3418989a6062201ac03507da0e0223dc439022a11ea3c8c325172d1d0e27989d0881f) (ReplayFast.packedGroup 6 0x4bc09b89bd084202a45a3848d00661ed4462853d06c2109c2218bdd16792d6e10b857516a2027c1538915023a07840f8892b064a0f341ac864701592d4615386ae92ef23a4438883f108d246611b888700da2a821edc4a708621aa44bb41f58bd224620e2c68d03ea0dec0e243d787b60f5c1cb4b4b8366068c0544b45886a0d5a59ec4db0ab12cee20f80a895a306cc20f855e93eb10d41ba83568aef15dc1088af8921312d42828908939f2c8c1364801897227d217bc2f710051c6e4008b8d15a21c6c18889ce90031c6c188826d90020bbc13648019002217a594c29514712c3e25b885295a31c6c1888a06945b07d4516479b8f36150a54ac04b0b31297603984b702811c6e38f8a950e36273c503c2f914b9273e44682ef10e91e6e05985408e9b03bc07f83c08e8b1d143cd46ff8dfe1d324d6c38513591c9e39389ce93c30ab4503464f8c7a193a454ca3902811fbe03988b48ec317a44b440138d22002400980ef147a117c259837e8e931ac441689e11151192613a82248a770e142b283610b4a19242e140419336046c02087ee889714ec44740258932175c1b0857f16b6161454486610ad2009407084430e92139427b87608883110c22584290856039c22081d70fd92ae62bf80e701c20d4229dc2ef10ee0c0447782fd1646213208ec0eb022626aa074c11301d214ec08e80a8918b231455c43f98d1e0fe2567c0f101d21e4a553c6890a0a1bc2462c2b105661e4a440c3b307c60ec2088c635159e044446285aa8f6f1edc0898880926f1c8c30c864c81831a3c02585b303e61674018803912e2231c0a08b0304ea0302414c937105129de0d285310abd298e2ad83e50abd289e28486f0816f123438f851d016d23f647e886b05de220a510c30d067a0cec09f814102060af458782c69373298c46a48fd910623f44208301164623520a4c14902961fb2353c68f03f21a9a4cfc18d0ab525de2978474926f0b6442d49358b0208242b1884e923b16d41c589de91fb0bf444148f1834a06dc05448cb8aea2242463c04b03e61a3c2d9810f126a2482460c6a90a5e1c3245dc491119d11de27f8509138d0fde25c811b0bce0e2c23b821d07ed22de08d81b5027e25dc453c06f105a25b243fc0fb0d22016c0a08bc7134d219e269853890af10cc27e8852909f0a9c2ba8684907b0b74410480b8b6a10c459d477986d61de43a34061954e01820fec94103f91b9e4b58909010d1ab61ad8af086e318bc050402f86e21ab40f4802e8d5b07ec1b8402f8d921b2c18089c70dce1b34338867b0cfa1a1c1e0802f0d5a202c410821908da044c18480eb01b20b444a78156901707cc1b8402f86020dc401781f3104100be18086c90d96271c1e083010ce2089c16c8851104a0e92014c02f0051059e017816689bf00bc26f4609805e182239bc02f0e6d1fb601788fc8f6700bc5684351805e0d4218dc02f0635038e01780e2852300bc1484799805e2ca23c7c02f144d0d3e017834e8ebf00bc3af4789805e28823bbc02f12390d76017835c877b00bc1de46ff805e1bfa3a2c02f0e89008601780208ec300bc3c7474b805e1d2a3abc02f0ead026601780988e8f00bc3c44321805e1d1a169c2d305a20c84110c1c3044119564738217130e0e32275c0a511e10dc633e8687057e1a1c18083710cf213ac312859f0072265436686b30ce2208442f83ed100a0c3418888510f162dfc06783c086e319e434384eb0c4a16642cf8371044e00e436386cd0ce219e416e83010fce086407583531662004410d44eb8d961b2433c8687002a005c006835309d5185e0f480ef078113ae373859e89af107c1d644d589aa135c34243fd89d61c9417e82ef173e1aec4cf8832877707cc49b43b98c6e0a2432843b58a5600bc3cc87970eee00841c38044812f0bbc4274095895a01cc0da813f069204640534093883e06dc2af402f90fe29dc463802f116e0bbc43383bb0126025c04a83b507720bfc1e487b287f70a9c2d981f3122a085c19d823887f307cc03243f7896214c405485a1083e0eca017c83d14ee231c1dd83b9076a025c04a80930e4a0fdc32a86930d32232c42b802f13721eca1fbc3f7118229dc463883d0e4a0ff21fbc68d0ec20fdc41e83bb07720ed404b80950126120424584a30c2e2e743f643f794ee231c41e872507f60fe41fb854109b613cc40580fd08be1094218846711751d8641e83f907ee0d6c1b988a7093e0e5c1b9876087fb29dc46383fd07ee18442e8864a912f06d409d429988620a6241ec83d10fd0eae2b783aa907b29dc4638723112e29dc46383fd07ee192c30c82fd1079225e44b85d11181225e2e385bd07561d862ed88a6875712cc44b83730bda1d841d883ab03e607ec07d8b728f0f15bc025878696770e2c45f40c38ab6030c2ab4b378c2a192a54cc6930ded29de180887e936b14bc38446a594ee26d20b4c6a502d11bd634d86f48053184401440b78d3602da48fc69b14e9067e360819e82ef1b040bb48fb8d422a62174c5cb05d111ee258847a853706c414d47358d3e247a195c4b30655010604f80408a7f12dc47d44bb8a7e12ea0ddc53f0375144629f85108a1f14fc28744bd8a7e12f2399c53f0e6914e629f85388a6f14fc29b455f8abe1cca2acc5590e6515762ae87328ab7156c39945578aae1cca2b0c5610e65))) (q (ReplayFast.packedGroup 6 0x12bc258801910fa03a43d7811d04622224007888c81d322c4257811b087203a406c8b5d030e134c43384c702ad08d6003888484631a2c5bc41f18d222e4a08ec0f70d1e2dda019c69116ed001e003811d0065001e0f08006806700cc00381f1044e01a43c6879c816f1a5405b41f183e2001a09bc6c1153d04be25b818481e306d425a8140800f0b2c0ff82a700661a54181800712da0c3405bc5c70681001e0038137025e08d4118813901b604fc165820f115a0ea425c88cf1342021618088dc800f0c0c0198695026e08d4097823102720b2c10781ff01e2001c15383930b9a0ddc1d48341061a0d241688085046602da1d4c0ed01f21eb21bbc0330b9a0c0c16581ff054e25b4186869506810c0e078844a8197032c22242a584861cda09bc231000e04bc01982a701e20b2c11a8139027e120409b82d5096a0c0c19d823f0b7a0c3435081ff054a0d0446b42a5825e08d409b82d50462001c01982a701e20b2c09c813f090212d4181833b047e16f441680ab063a0c3435080db041e07fc1a088b5159e21dc40c8385084e1a8415288fb008a16ac52683d902f618dc3ec43418c6a201432d85a6860707fc1a482d1046602dc18188af123e23aa181c7550de902de3338673016d08c6165812f000e01b41188aa085ab01cc25c813e846b0b2c109800704690b2e0038919014e0cec5414235822e0b2448380a8826f04bc0788007006608d448c834903fe083c41682c9026e2ac211ac12f01e200cc053833b022e256c16681ff046204e409bc5c70e5204dc2d7412f9652221a078c007054e29941928906800f00cc15380070606084c51c82cb00920d0410780f1025e08d446f42cb82362b343a4423581b6224c397872d0e0a044c46e87ad134203e4467412f81e2001c18182130682036c51c820f054e08d416a8113025e1dcc45a80f90e5e1cb445589a1116504be003830304260d041538a3901e208d416a812f022e02a416581130066118c024820f0e2a0ddc1d4872f0e5a122c1fe843f170603d429e879d13b21eaa1fec0db01ee1e743dd84130f690ea6231804909c61e4a16ac8930fde04fa11ac0f100661a54003830304260d0451c820f03fe0a9c1c985cd091a0a940818893027e00b403682350f2620b440680ed11ae2dec29d88ea854b12341c285cd0d2a2a1a078c0330d2a001c1818213068207fc1d482d50206045c09780a7047e16f40788385091a2a1a078c30304260b5400383410596044c1d4820f03fe00cc15280f901e10a9623180490ee60ddc596879c81e3001c181821306820b540978117014e08fc2de8a390152044c01983a908c60124379820f03fe03c445584e30f6903c608981030d2a036c0948485150e014c5ee89490a2a1cc426d8559083e1dcc2c780f105490b563798033000e0c0c10983411472083c0ff82a7027e00b4039806d046a20b440682d50ee603b45bd86f485ab0ea401986950e2a173416a43a98de60ea4003830304260d0451c820f054e00cc1fe813f160a044c08d80a9009222b43d684e380720eb4271841e87fb01cc036874911590ea63798033000e0c0c10983411472083c0ff82a707260ea409f802d00da08d44168749101a1eb4339866701da248404243a9806617341c98695000e0c0c109834101b6083c0ff87150252044c08b811b025e029c3d68bd7047e03e401c8811119e12640238a110c6a163c2d386e90dd6158c2cf434194722114534813a86070a9c1a0823700da20b440682cd025e26a2152c92d0f8902de5e88b7a810b0a9446f40078066001c38a82a7068a0cfc4b680b700e612dc25c89d1075217a411b81ff041e138c53288930d561cb43888103022604c4042858707fa236c36e88dc810b0bcc181808512ee1ed436e87ba87fb1a542c38a610a2a0ff415f88e90cd22834592458791a6203c4ec88d489c70c0450042a5942a236a09bc51d033902de153833f12da00cc34a84810e2a02dc21f84bb0e5e1cc409b88b5116622b42e386b5173e044427c87c5011e0c0c556413792da00cc34a85eb026e023c4f384f9054a18645a742a5923e00ca09bc2a511be228c4f5838509c6182c01089d30f2e14a205bc3450066161c05b8137008e08fa05bc2a7067e25b401980b709761cc43de40b7854e224c19f895b12da00cc25a89ab01f203b405b46f5915e285445a40b78f5a1dcc05b87928b0f0cfc1a282a70066161c11f806d026e20345b386eb0f79161e153833f12da001c01985870dea0b4416687bd141608d4398813908a612ea37ac587054e0cfc4b68345000e120438a80330226045c09b8131046e258c0ff82130596231445584bb119e1cbc58f86f511ad231625a868d105626fc2cf88c5158219e42b88a0109261c4a462c4cb0a6d20ae34681c50c75163e081869516d222cc1c284150cc211aa2c3c2a7067e25b41a280330e2a181c375858f0b0e1ef408b8137026208dc0ff82130596257c41584b51402231433d86b30d9e1b4441c86df14cd23163428713086614da415c8d51156233c58f86de8f7b25b4240871511260b3450081ff096a235c46a88ab119e1ad437ac6f5100917ae47788b3123e237229ec8d501f21eea16ac385091a0442019c7bd0aea085c16a8b5b046e17ac443806700da1abc41686810cde1a0c15982b110561e741e6877307960f0408181170236) (q (ReplayFast.packedGroup 6 0x192a162c28d121d05ee10a823682d31ac42d7405189da01420a1c51702d104b618882c4821b08544e14089895a14bc4608093104d013e31b884b009e0eec420407585460c4436082e302861cd2028c19908c1013e41a830110961c8c02784db0bd61b82027c04f02f620ea027c31d106204b441a831d106203ec02781b510020b6440d404f80a2213441a83011096013c5c687fe80a320d42e6883500ea1cb4425871500a21cba03ac8350c6e212c03a831f10661aec044810c85e703ec03788a8821b18dc425883500ea0c7c41986bb064e1c8c2598ae5056901d631b884b0d2201d433d86d10d9e1f2c200810d0966140c22b410d8d6602260ac842c80eb18dc42587230d2220d403a86a9086212a44a9810d0e1a17f429a87cb08022b5422e84db0e9a0bbc2b98afc80eb18dc425883505e60cb403a808909b6160a124c69106ea03fc22e408989661a4415a83dd0c8219cc33a8605049228f203ac4b30d2220d403a8089078610cc29684fd1296004c2ad89dd01fa06941778152811312cc41a87cb0802140c20d82b508b20fd404f80fd01fe022203ac83503961f2c281841b00e90cb631b884b0e4620d421689bb0b9901d61b9869109660eac22b82b508b20124341809f01f603fc1d6897900e90bce31b860710961c8c41a82ef0825043634886a908621a14086837501fe2af215ac8f10ab615842998b3a843f18442e88af10dbd072e2598856835301143f6418981f611620b6c0fb14b9045603984c6811718041c8404f809e136c0e5404f82da10c40d480f5056a04ec08a8141009e1164045896b10760e8433388bf05e606220e5c16d1786072a0b6c1a901ea0ad409d8141063a228410f808b81ea013c22c816d10760dd41b7808a856b12dc41d804f043f136c28681cb83961e9442541cb8a1a141c392884a82f70c74418804f025b0b6c3f0410d8556230a057c66f157d023e0868808809f18dc425872301f6013c4238611128a1b8c32d86bb065a20cc1ad8459096a13cc488404f8c6e212c18e8831025a176c39180fb0be2210c34680af06b60dec027897b0866252c25a871b082221341cb8385009616dc5c482b5106601464dd842c809f02bc3468637109603ec1c985f1071a210c096831d10620144027808f08b612d438d884d0c7e190c3ed85b3043d023e1bd868d01f60c74418838d108610d4226853d0f020fb4047871b109a190c0e587da811f0c743738079013a06cc1b1404f825a17c442180af06b61a3418e85db01f60e145b68399096a013c373405186b60c7441886990bb61c8c30588370f72181c2c8808f0dc61b7c426865b0cba1ae431f8207070a23ec1cb805108d605ec1ea8776815f1a3431b884b025a176c391860b01f617c442188370f72116422f84b50cfe109421a84110a7a167c3038b6f0e4e192c277826b09be23ec57380af15e90dc630385910b160dc43254637860220d2301c57f1512159431e45f18be21a3452a45f18956211c301884b01f611641ad832d0cb62512096c48d094a210c3f0812d0be2212c301c68914a917c62f8812d893e136c282884b025a27ea2f8c48d108610c425287e1090204b442686b501f6116c3468ada825b0eec420848d108612943f0849f09020e4c29786a9121a0064096872f106904b6297812d0bc616ec5a5855b0a0613f43e5412d88621aa42978479169a1c2436787cb0a061f4c096855a8bd71aec2e6c2ef1065160e17788f9106502d632680b50c9510b653f883488271dbc41943bb8e4620d417782ff077620ca1efc5a113350b2621384b9013e01bc1648a7302810eee3fc87fe863b0c7441a8a7f0602212c17783c910650c7618e8847106a0c04177884b173220ca18ec31d103620d442082ff0ffe0eec29e80ef06020bbc42588330d760b743f0811302b2134a1ddc31d103621043488b9301f60b743f0431d863a21043488835054e001c48a87e106020bbc42588330d760f7c20980a713f224144218847077612440de80ff01de1e04271878b041e20ec35585831099104e1ef883510820c0442582ef10661aec003831d0d22241442383bb037a03fc077878109c61e2c4ad89630d6228d404e807687bf20d4180842c863b104c41a8325109a0c74419882d10820bfc3ff830d0d261b0437d85150df202ac41b87b906020cfc425808f0dc226ec2f884db07be030c2538843148e27c2209c835064a1c744264291842e16c420940b5816a0a422d7c2b112ad16ae0ff8a13042d16a62b28635132e15fc1ca864a8b4f129c56a426f8b4a16a413780428b1f049406980a5136d161e3c58a248af310c421a86750d220a9c50782bf01f62614512457793ea116229ec1e9152d142e2d8857689c715cc3b0442d8e46212a1f1cad505320f8c2b04107891e0e14216846b11f6008408389d689a712d444b42a580fe01f415182a4898f17a411f44238af2180c3424413864620b405389c487fb135426c43c78c4a188400a43a9871a0e421bbc4b512121414524845886830a9c25788b086070e0c02489d30aea2bca164c0a90b4206cc26b813f07062d4a08ec2c9050202a42d0811c85cb0a9c28542df8d0619d440642cb8296051c3bb423585be197c1724187854e249a08ec1b3027d003e007823481d30d6c49c400f8d62046c4b38007054e249c555842317c20f1c10988b11106) (ReplayFast.packedGroup 6 0x7740eb87388b1707ec30b45898d26291a2c1c4310bc915de59182fc809f0a5c027447b8b6201cc285847b12b915ae07b80670281050e0a187ec8ac71b0c411454b8a96200a164c2c90151154e04e82c88a97239440b89cf05f910de1428b4a83cf079c21b420586a61672071c35b06c221f403984b9075a152c2a980db13c6221411380cd0b7e0d9c1b484db0aca21e43e08445084a038c23a82050d522854447455386b60d8443e84b900e620042a983ac878715d41538579156624d451283c2885710ac070844486b30bd417e885e83ef0da41ac41e583ee07945a245458aee116a29ec503138d13be0f28a4884f70fac1f78456833b13bc032404f833a013a128c25104f51486128858e82d709440b541a784a2069a275c25109d514663c2804e8a1b173c02744f584a225ca277c251120100ee128803a89cb1fd402744e384a213d226fc657009d015602a804e898f166c02744c584a22d02260c25114bd09fe128827e897b09444c9425f84be013a046c251011912b6128862c84c30984027448d8c46013a22cc2510c550a5e14b804e853b094414e429f84a20a7a126c2510499092e128824a849f094412744558c52013a185c251061507960f2804e83ef07dc02741eb83d6013a229c6a913691146210855e85eb0bd4027444f830621fa226c1f31345110e142849287cb141c43743b78abe0db62ad83e5084109c605281a1145d072611b823900e6011a0aec5b508f60e2c03985b10a161bf44ae414d86a61172066c851001e2082013c4290a321afc1db86930e421bdc31c8a4b12c209c452081c908861e6c2a183210ece250c013815d019a1d041b6814c8887127c586413f827e033c0a044418d1a19fc3ee8930886f174c027442d8d1a03ec4d380b908b910363038627081a193220cc50314cd105e20c874b0f29104e3948848881b0a3402743ff851a2b1a09bc729026d0e5e148839687eb1a3c0f98bc087bb181c30c868f0b3e07e60fc804e87ab1a4409a434d907e0bf617e804e85d307ec2b7894c84d712cc4294203886210d45a2838d0f62138a0f7c65304d6192a0cec5e903de274200fc5cb0c6a104420b840d0e420b9c174819d003e1bdc101865b0cba1af43d985a5004205e455a42e98b9618d42088417081a1474290875f0ad628641a682e8879b12bc0da843110fd0eee353804e83cf079c02743a7802e003400a835486eb1cbc368852d06e90e9647a8776873315ac538439790c624520bcc51f02f100761518311003909c6138879b0ead0e5632a82170db10dd60498a9084f709fc125827b07110d662b2836106ce038a184c4a7121908ae1158546860f1314260854085cf1464564422b897e15120e4c4dd0885071630f860f0bae0d8453c8440835b10a4272844280eb01d40e481c50dda0c1c0d641c580ea00bc34681c4839301d41b981c90cfe10d405c87e8839301d43468373005e07141ff87f7009a0af422e84b708d9071621f86f1060e069a03ac6ef0c4218944e3843300ea2c3c1cc40758dde01d407d839880eb188431289c7086600bc346845f12960dec2c8858b00ea07140e485b5026a278411541c9910a0e3438d81c90b6e223a0e4c685039a028a03ac689129621f403a81c5896a0e6203ac5db0e521044344894b090210cc22f835b140e07243428075072e223c1c281c4835b00bc3448aa70de20ffc2b882e70b3e165c0f982b9002206b409a888f0e362212173c2e7058207cc17842e7805e1a24378845508a2268a0e2c6a91109069e0d381c5111107d6246891e838b1bac37286ed0d12281c0e280fb01de03fc15e82bb0fce1ebc0d5857314de114c1b9844f10fa162425282db10a2213c35586b1111e247c44241c985560ab431d41c58d12071411381c910a2022c22f837306f607d4339857300960d64412846c83eb1a24113808b054e213c34280110d5606ac5b3873306ee0e92045c2a70cfe19d42188435086602e42cc859f12f60dcc1bd83cd071a004410d808b13f9072616c81c58d1220840de81f3038a21440fa83ed00320724447872b074e116c17384bd07f20afc155882a85cf117c354896b086e2ec44bd82ab055a0f320e4c7151655069e37286ed0e2a0c2440188790f821a240278a0705f20e5430a85d1034e214434c82a305b20e9c22d845f06b61614544857f03ae07742b1865b0aca072418883bb02ee00740cf82e30966094c0a5887d0816194a0e4c68908be1c5443c87c1111e1cac2db868505560ab431d837510fa1044329864b0512094c31e82e703921e8a0d3c5d1009e18542be830910061a2415383c3034e24d433f86750af2208415f899108da0ddc0e184b5038e2d6422c8aeb0c8a0e441cf85ee834f0f0c2e8804f0c2a1c540d3887d082224d42e8804f0c2a15e459c8820834f0f0c2e8804f0c2a21e43e083931366221434b848b0412160449a8585148619842b4857906b6208422c8a5f051612dc12b825d060a1f9c120807f15ea069a1e1c1d117250eee38d888512d60e6616d87e6872b1b9437680fb01de03fc15e82bb0f5e1a242e8804f0c2a1f9c2be82db08da21442bc820f126a2acc0ee85650afe0d6c22b8395111e2cfc3558b41130a12a402343958c2a1c543798635132e1ccc326864b051e0e541004363851e19620f1c1e309c504de31a8136865b17d41c7431d8c36))))) (q (q (q (ReplayFast.packedGroup 6 0x9c3c446ab89fa252a354c43b08851a9e197867089eb17d427a42998b1a0cbc225427b886209ec14c46a18c5e145434e4539831a14e2337c09b0b761a741c883db0719199e320869c8a97109c50e846a88871a742218674820f18542e14045870a0114083430b8cce19bc40683330151059e390816682b7056c18541bb82b606ea287c15b0a1d14460ad85108373056c0dc410182b60402046c15b011905560ad815482af056c0ab40f381e6152a19cc6f3067114e637985388c8f1bcc323444b8e26112a34ec709089519d6386844a8ce31c2c225466d8e1e112a299c533089519ae397844a8b7716ec22546418c82112a198c33108950ca6194844a864f0c9c22543338666112a19ac335089514d629a844a8bc7178c225431f863e112a192c325089519a6383844a8cbf1c0c225432f865e112a32bc72d089516de2db844a8cab1b4422546178d9e112a2eac6a908951696355844a8b1b1b4c22542c996960b22083c6a1020d044634e8110803f1a6c00f430388c60c0a29dc6a10a75047e159811e811719b404545898d42185a209c5dd08250e562298394843f1c8c10f41a7887e069a2bdc48313590b4e00382d28af3060c3ad43ff8d2a15ea1a5c34b0ef10b162ea82c486ef17541ff40618d120dda011c02300c10fde2b783f6802710d400945738d6a2c1a24bc49710e507f634881fc8a6310d42c643818c1a0e0223cc69108f114be38e858883cf1a340f3452d8d1e1692174c04b05d104560f9811489df12e445b44dd89722b42207c0ff081d1366335894089232d144f642d78d920b5a1fac69114a900ce07f803287cb19ec2bc41eb8d1224220dec68f15d104ce34781bc82430a9c48a4089894a022207ec5e907e9015633e86710cf60af407d80fd01de03fc3f387af05d6261410781eb16b20154090813310f90bae16d885083d719c433c820f0f160bac59841338fce152c36384a11119048633886690cfa10c4253812103d61d6c2c6849101fe1ebc1ba8bcf026507ae33e86690656092402a889d0fa60afc1f284fd03d6271c36a830a80ab19f433886690cf20af407787af041e1e2c21181cf162a0bac12780a900e20152248c4a70862048433e86710cd219e43ad858d057a03fc3d7820f0f16108c58a82eb09220ce405485030a5e1c04061413382661f9c16d885112f216340de80ff12761eba099c3d1026513561138219122611b2248c67b0cd2271c2678aae88f31d3441c43a980960eac1d442d78c420b5a0c4c4b50311035609380d51461038e2b280e30afd11d63338677057d110633a866715ad0f4622083d088a7003c4738463071910ee296844a82431ac4090853108f1058e0b1816500fe05220d0c0a703422aa21edc52f0895057625b815c873719f44d2402789ba009a0d9c433096a13f422d406f897201bc0d9814085ff046c46442f38ae607a44b442b585fe152a116c0fb096a268a08fc43b0aea135406c8113023e1fca0f2c4b705e5054e27781e508b903e634884330d96213a018c0f91706050435780310cde2622044c87d0112112c11684db0736054a116c129045a0b6c42a422d845a114c225422d873622cc5408129113210c4240869108ae0ad414c86b107b616bc11688650e2e0d3443e43db95021a441ed4453811221f21edc12911322a04218848114790e6e180887c856b21f454081290902128c44c808908960c04459843106ea1ad415a43758d1a140c4684355843a0e2215ac945115d054e4e588b28113129425184810e5e054c297808915020f6c00c82b506aa13f428188f686ab1cbc061855b104e23c42f1870e856b1b3c2dd84528113128c0a9852f0d520bbc397849d090202241ba86690cf61b1c367847503b2136c1d3850311aa23e443541d98aae106c1cd81d882a704a444c865509461cbc248848102a60c9c32b82b50a0a23720a9c4910caa128c397815309fa140c28289bd0cbe23720a9c6550d2204a444c82ef09461cbc24082b5014a0d541b9836f0d4e1b4429684331296136400980fd02a51a9e1aa812911321954353840086ab124418088dd0902128c397812911320ad432a869108ae19ec1aa87828d4f124418088dd09461cbc32fc7fd06ab19641aa844a8cb3276c17e4355893a128c24088fd0d22195c21886a907b60064044824906ea1b3c20085a708ba140c0778bcf06a9195e248872305de0d3443640898e5e022232ac49d1175190e10881ce838b12640e2463f86562a9a31bcb4b095e28ba27bc4f707c10d761b0836706d20d72307c5670c1e1602316c0e514990b2e17082e304820b2a315c28715fd189e35a862688df019c0a0813908de2bda314c0fd0a95189e30c8a028c4715741f3845885e70a9c17986ae8c2f0e14543460b90420c0441782ef0aee207a2f8c431095210ba0f3c3730396079a020c2a70f221ac402045eb89f227520e2c1c50049179606d80f3129213b42a540698d1e01a415f4041914e0102261c4c30a95174e036813f16d5173e4598b5f11b903d607a854a87a31a341b983d101da10d455d447b896216d423d420391ce16cc10b804b0aea1f5c40a82028a0f141c2a545cd9696050409d806d14d10dc61ad8a1f06e1172e253893e8b4b0aac4ab442d86e61a3425b80fb11c210b22cdc68d1726117421a80b885e7027c1794591896e2b8a2c7c5810afe) (q (ReplayFast.packedGroup 6 0x16ec23b86230de103562db80d50502178c2dd8b4b0152093c036813917c20af415d8642850316dc33880ad05020cda21bc3610d450e8639589950baa0f6c25784370d8e19d42848285030223fc228421f9106002c187821f00de047210fc883043e21f213bc277050208240e881c8827b109c34580730972145430984690706040c16a813d0aa222f21bfc5d507b61b1c33a828503020cdc0c582d485f70bec4c641858d2212d407d8065030a11d40c182bf168e116c33e8087028200541ed86370aaa199a17dc2fb061d07c601981f10b4a26141a2c0ef0f5d0bee39186110bed0bb610983a0838f1a5c34c80cc834b1c8c58c411d898603cc40041178ede0bea005c00b10410056281801481230ccc26b80a88017168418785d900161cac446858700df13e44f4400b843216942d082a708da024434884b501f61aac15f82e5022e044c0aa811d02a6056c4ca850500c206240e3800b12de0ccc037837e82a716942c681a5065e0d14176411d8d22054a048c30f043211b42ec8883012222343458a51033a076c08e84b915de21f208eca510c2a1a2c4ca8883023a22142d285e10d3a19d41428335169602a42ad855f09ba11dc203887d0af616ea2f0c11d087610f449a411d854e0f6c257811c8123168444184f90bc1017e3a787a100be0244058864e8bef1dbc1ac45e193d20c3a08ec92b11622e5c4fb8be1066a086c08e8018886f1cac4ca83db0d8e156c21b86748b43168441045bd8c821b222d0c5a10b47239444645878b0e220a2d0c72314fa2164187450b94b61fea159c5b70c2e19ba0d2c58d0d4d0496192866b000e16940d288f104262554167839b05660d7c1ed812489c7178c5a544738cfa185c2d1891487a717dc2fa877a8687182433a430f91120f4c18088e8858f0fc417e416f854601cc4e887c7014e0d0c0ff816f0272040c4e982c7061e287221cc9cd05f9106605e8bda8813171c31a893685230a4409043f18e860ad21e9c88905de15dc43843d18cda185c14184928763179415f41c781f61a445c98189096a292422081c680df01bc05443af8b4a0cbc16843a186660b3a1a2c4e3059d0c8e44888b9043a1682106c6170ce9063619285a50ce103f6001852f077e1e243ab861b0c1a0082046c68f0d0228ac13f404f91ba12140da8239000e0ab411384b900e60b54081812713a606341c185590ab60ec420387150cd616c431a8b3701f900d625781b500e60b542858119009e029c0e4820d0152107c14d808d006a0fc42398558855b1a5c34c800f10b909fe15689b081031024040427d8a66029a125c3db0ce908a627e841882cf0aac154867d0cee092c13f827d0ce1055e47f867480c7012c2db8a95095a16ec30b80a10d8e0e3200dc007105e2d440d88325051a02ac2ba8129113e0a9c0d78b9705a207fc10d88dd0206044c3dd801b01ee06f403188e90282076c24083450bb21ca430a8229151628ec2c282c50cc20f4c208846900be145c37f411f854e03ec0f288e311660ad446e8007105e178424f8693113e1f540b340d9864a19ac1a44059800e20bc1a28aef11d208e40de83a107a20ebc153812905de0ad443a80590d8216f446e8b97061a0c8c402804b11921eec0758439023e055c06c45bd8d8214bc38e889f0faa07d42ba86af11920b4405587bb061a032437d82430e7a14943ab43d1837a0a9c094839316d2044c08d81f5154a1eec1c685750d5e086c0f4809f07221ab44fe43a18b4a0a9c1928b97035e0b4446e81ff0206044c2c4821b0f750d163498697064a2e5c46e42258b4a1ac42e740fd905e23a41e888d5009e223201bc00b006e19244b8404f800e013c1e885e90d1e04540f9810f04ea029c51c8afb044a03f42ce859909ce0d6c25682b5068a036c1e78513127212e44cf82d4872f0bb404e8154865b20bc45988e9065a043c41788b30ff622341cb8538865b23a441788b304221b4c368423b85b61fea11cc5c70bba20bc11d87fb0d9e08e211dc5db1166177441785d111d2171c08782110da508e62e385d111d216f42ed88b30bba20bc025868f03e603f42ce8a95111a08e411d829707420cb425646d38d1e0fe417487ba8da31fec367c2170a7104360868a38873f12cc07d807303d6021a0fec4a903fa247412f438987220e7c1c446c98b4a0ccc33846c787b6175434e430987b6175418446a78b4a1a9a1abc2a71391053654084990fd5005627e84b501f61a440068017002a0d5c0a646c3905e1afe16c885c8d7b03ec348818300b62b8a304c329064e02a2227c0fb089d160e3fd853985b62172278c2eb0fcd0f86347804b109d0d7e2d283250ce90ac6158881d0fc50ac616c82db0fbd097e2c185391015020630f84f101020d7c1f040b5859e2d6458a833881330b042e886930e3a291c36088790f8218d45148a45142a0c340be8043059e1dac3b486b1013222142918609016a0a3c32640778562083c00580fb057a21f417a8a511636217c44686c1128a22244fe85b303ea097c44286b10562083c00582f5046e0b3c5ac8077013e0ce2356c6010c8d161e44487230c221a442c382eb04321f9c41080fb03061b8c26d89450d5a117a2c3c6911112184439182a7161625143a985a50d661aec0e8885f06b20afc19785870075087e4448361043d1ae638f8693147e176430a828d148e) (ReplayFast.packedGroup 6 0x265404a85b10ba2185434584f1054e061c10b80f5098a07440c780d71269034e4ca80950b6e1744394861500e6031c44184b702ba03ec0b6812f05f20adc58181a7037614dc0ab40c7844e071c039839310f21f042768495153610ac1ad836706d21efc44284271292036c34582f910be02ec0e881d714d60afc42882a10ac6050a05dc0db09da014c2c080c711e60d4204ac729072621e43e0822700461f9c05d89471119008e34a85650ba21ca430a84a3033208240eb81dd0afe23d41b180d30b1e0dac01180dd0eea04ac3ac875d05b60252069c1f7146502ee34585650ba2185443c87c1140e034c44180fb096e02ea069c6950aca174430a84ed092a08240e881d703ba2a6c1cc81f708560d9c22287ed01b61b1415f82a10cc9031e0c8819b02be04e412e825b020609942a540c38e8203840b140bb83062d2204ac26f020a0e1a01dca510075014e0b8851f00a502461b38a9a80ff104456f86a10c9500ee005803b061d017e17a84f3153900ee446872513b218443928116800b208441e809100160c3c04a80bb0076086415380051106135450388850bb221e43e087290c2a0a3449e83050516095c12e8a8b147607542c282c5048201fc330814908222bd41a584e109910016187800b012a02ec01d84ed092a176443c87c10e52185414689910bbe2a2c0ea858506d210ac1bb80050e7a1e9c02f8b810c7902ee5288090812b2394048c00b061e0bdc410888d09e61c9442c86e10d760d62016c11b005a0a4c4b6813d06660f7a014c66b06be09f406c400b80520c04005406d8ba20c3a014c00b0cd602440148325024a036405385330cda11cc1af4029861e002c04880c310ba01b405d823b056a19ac0da89070692029c299809511ba00a40b684b9100223542ad80db13c500a630a85d10faa22cc1db84b500522352036c30f00160244061885d063e182443a82a3018e08ec42e869900da12bc51040c78c120ad4194885d036e0b6c2858013018e22cc46e88d505fa17443ea8615005103162ea824a8187024400580c5024a03640618296818b002c18782ef05fa030c0da89450d762adc16d87e481870c3c2e880c30122002c3358349050e029c299866d0c5e24da061c0c501760c3c30e810700161824192831f012219ac39180d30186129c58c88fc81a7034c18740c3963a030a083c00b0c120244192831f061e0f6c06280bb01a7034c4a282db156d034e30e81a511fa031c068cb230fc9031e0db84b50ba5031615a800a812b06d448384af14ee02541b640bd85ba20ba048c60b05ba0242054c76f103d024600580910176031c285885d0cd60c940da83490b4a13ac15381af172e0b4413a88dd020602a406280bd01a6157c28a80d081a7120425a84b911aa016445940d1828203ec53088d4818f182c05d80c7061d02ee17e800a81230244052c2d9105d0246005830f05b20bbc5cc881e80e308a42ad406f8b6e185c2dd8670802b03ec25a8617002a2272004c00901ee021a014c48306c2109c58081ad14362ae2009c07309722b6416a400b80160c3c17d80290122169407180130e2a1cac446861d1632220c05d85d10c3a251449e81d103e1004e04885a500520bec005806f087e01c44ca85050d122a9c0b5801307b6129c36380a504f5004e282803307ca261423c80130f5d01c603780e30122169417d800b00e202ee1ed85cb00661ebc0ad832f0f1501c6071809100520bec15380d302b501be07180910b4a0bec005830f110601bc446899500e20f6c3638675050a0cd4054868b01a21bc42fa895f08b2085c1f389870aba063c05d8869046d0346048830f0052038c441806f111a1f9c4ca80710d161b1c072849d09b611dc2fe825906ad01c6187800b05f600a404880e3110601bc44689950fce03942d28885054e1a2c07a81510de205ac083887d00e219d434e833512be02a42d88217083e11fc2ae4071854e03d42d289850a2a14cc0548071083e054c02489290d0a10f400480d101ae2cbc1174153830e040c5304107854e041c4c082170dad05464f1888481a7054c06983ae81c72394071413d866a27e207ac5a505d9038e17d80d5939e2232052c5f503b1024627880298016024425a80290b4a03ec2e6809f014a084c199830b0736203416f8b47015e05042a685550ce900a6048800b05f621e418780e30726035423180f5027a1cac014888c827b03d403984b50d2203ec1cf816d0dce056c5a580150a9a0cc4320866c81eb130c07a8a5c81ab024425a88850baa0f6c4f280d481c7024425a800b0a620356048800b031e0612048c00b043e22344ca872b01aa12e403980e30b4a003c231868b054e2364118818f0f5e0544535820f0f1601245ac809081c7035425c830f0016087c44685d105f6185439589951106089c0e3868b05f20dfc44284850346012407186f102d604f42ab855b08362d2c4e385f504ee19b20d1c0d50972087c446872b132a16dc0d1869d0bc616ec5a584770ab5068e441800b043e2234395899501aa0be41bf8885090a089c0e3813c81ab0c3c005821f111a174417d86150e56220c43e80d5001e0a9c11882f90346048410b82b3086e0ccc465824f031e073c3d741a38932174429d40d590fa0c3c005821f111a174417d86150e562654441868b05f20e842e185b7086e03540d185330d3a))) (q (ReplayFast.packedGroup 6 0x27401581e511a900ae24282c8803b0004113846d061e00044c8802305b221442ba82a7111a1a2c43e82270972067400e88830a0a0cac07d894b031214fc26c898f034e2e4c20081c30c7e17d41c4401d800a008c187871d000226443e0887905b221440048885111a076c03686930c2a121423e8a8b0b0a0ddc33183670c722394503828b02ee28744f8861280130a9c1a0892b04362f82000c60b003a000401180091166217414880d7061e159400286350e3a01b430a820903ae28542bf864d0c962d940218367051e1dfa00ec0010046002441788b3003a235408681b502d9007600488b3105e0004011806d061e043421f8615036a047425c80730ad6200409f80db15ba288c01a88dd090a2c4c4a4835b09b6013a004c3010003008c446887d10421a2c00088510012142c00e888300660f9425985050922115c0d381e1041e0dbc31f845902d617ec1d1401d854e0014410888d0d26127400e8121030e16c410b818b0056221418182f9071e0a1419c402b8b622be42dc809b050a191a00ec2a7000a2084446806d0d260c3c30a8635041216ac0eb8099140d00260028851054e2084446830f097201cc0978231140e236444187af019a06fc107809880030b0427882c1111a1a2c410887d004612e403980011106141407d86e6800300144468821140e0c4415186c110fa01cc01184b9023a0b043e088790e3a1a4c187843f019216c401c88850012109c2428925070600742b1880705c6067c15286130216286c0a5814913e20d740ee80e7000200aa01cc5b100e612e41c5847b076608c42b5855112e9008e002830f00462644082803905b20c043ea889f1166217446e8083071623f42ba84a9121a097c26881fc8073008c082830f000a264444688790f8221f444280831106097c36581fc80470c3c01c8057111a20bc459885d0522001c01182b480af0c0401c80050e3a01b4349830f0c2a21e43e0887d1042214402b87e709460d8c4728a070332000c0838a4716220e9202bc615025e220c4728095018d00e602e8117105e22cc11d80050e36237401c82ef00ae21d208bc30100b9037e31c8b6480bb001438d82c10e3a01b4187888d10fa208444284f10c2a239404a815d018e220a029c00500da104418786150e3a192c31982c506c6127c3b8802700a60d845be81d703ba1d1c3f6839d0ea2037c02e40d7800a0c3c036871d0c2a18d42b282090c9a035c325410d85b6142a066c8210b62085c21f80050d26033453584b900e612144c1823d07062d4c4994105861e001438e899103b601b434986150a3a122c49e8a990c721d94082847c81070a3418781db000a1c740368615092a009c02986b903aa2a2c2c283bd08260d8c16283690eda18e45768a19048e222c0414107800a0c3c2b38380820b0d8c330846702f2287202bc12d000900e63df84b108f600e402b40e3860222ca06ec6c105c2091412082e3028e052c2058653051e13dc16540c9800a0c4406440d78afe0774147820081a7001435a830f0e32241200ec69f164e0074121846b0482082a064ca29000902ee3bd83d315f20a0c323409185b2182a03fc1830e3602ec46e405389d2187c048400b8baa195429a8674800b002c17e8004808f0c943c5401b8996110a005c00500160fc4005807f00a6001416c804710ba006c536407f8c16002c394804701a60014029800b00fe1d0c06b858280ff034c0028053061e011c005806d0e8601fa05dc4ab00b62d1c1388141014e05ec51c405780e616c402b814080ff185406b85b70176248c4dc80fb01ba22cc20881ef0c96194c317828700fe0afc032867d04fe019c0bd8a390fa211bc194844a80ff227c3ea81d114461614307858101920d9403f40dd8b62297451c8295021902ee06b885d055a227c3ea861509da12540e28a9b085622cc1ad836906ce0efc3df88dd0bca252417788b300e616c43ea8875017607440b740d7864a048203fc5691775015e58180a70219014e1878991061e011c02980050016034c4a880238e5218542e087d50ff6227c251819900460824208805703ae02041778adf04560d8c325865303de21d4318825302921ddc0be823480a70c3c4c8860b061e1704023800500a6006400586150e52035c208820903a2170c3298287039207fc3aa82b512a2235403f88dc81af002c187804700a622cc4a880d3856a001203fc00b0baa12ac1fa8b8b0a6a1af41f4851080a70c3c30a85c50c160e4c1878565000a002c00382b50c2a16fc023805312fe07444a888d515c21642029c7290d2a16fc30a856509da1254104895103ae07743ea889f10ba2a6c103842b06ce0efc39e877d0eae222c029851b070e06a2023c301000900ee00381b10ba50016005830f000a00ec07180d310fa011c06b8995093e037439487e712fa220c0cc85b70c2a175c0d3807e81bb16dc20887290c2a127c2eb88790f8225444468995004a0d8c32581ef110618bc34480fb0306069c03f869d032a14543a585410f52136c35b8602808f21f42088729061e185424f85d710f21f042b28047041225440e881d7111a0204345857f0b860d8c325865303de220c318828704aa04143f3819904561e643bb80dd028a0582082c0fb039208fc15f80670399038634081670c09034e071803b000a002c18780d301af1d0c44640d381a6) (q (ReplayFast.packedGroup 6 0xf407d816b172606ac0668b4503be163400a815b05ed00f601b803d0fce012c153821b0aea010c02986170b760f540eb405380a6017400b812d0a06169c452405b8aea0672029c04b00ba1954219884e807b00dc3f3804f054e15d402580530086016c01e80d3168a077c05186170a79013e07f8344807b02b402582a70aea016c08f805d0266056c2c6804f065e213c21a808b168a02a401e85bb15a60a642998154807b271c29083f3055e00f4126839700f502b602582a70aea016c3148507014610d405c82a70c52017415f40a380ba077c22f86170259010e08f804305ed014e1538575009606ac53e805302a2016c05181050c2e022c08640a3825a271c064810a806f0a9c02e811f014603ec0b588e317260e340668b4503be00dc056890b08bd028e08f87e705ba028a0a8c043023f01740c5815102a607340cd81ab168a077c23c85f90959028e2ba805d033a182a050c01d054e15d405080a3064a06bc168821b023e05ac08987ba823f058c068ca6d0c15028e0b1860b00ba0b743fd80fb02d62e4c06687bb023e000a050c01d056a0a9c2ba805d0cb20c940d782d10436028407d816b0226263c1e583c10c76144400a40a182c6182c17e82ef05ba034201bc5750096028c050821d0bfe191a000c0370001078e5528000811b023400041e18f9a000201cc0390659077e1f0800080d701ac000406380c600020eec22d0001076e1ba800082d305a400041d985ae00020ebc3a9000107562298000839b0bcc00041cb86e20002034c069000107261018000838f166c00041c58be200020dfc42d000106f60f38000837714b400041b9889a00020dbc40d000106b62868000835707e400041a989be00020d3c3dd0001068e1358000833f10bc000419d872a00020cdc2e9000106561e38000832316bc000418f83c6000208ac1150001062e3c380008117022c000407580ea0002060c0c1000100be01780008313072c000418787ee00020c2c761000105ee1fc800082f30eec00041778f6e00020b8c8c7000105be516800082db25c4000416b837a00020b3cb350001058e1fd800082c3162c000415f8b6600020aec89b0001055e1f680008097012c00041538ade00020a8c5ed0001052e20180008293179c000414793fa00020a2c1ed0001050e2cb80008283103c00040b981720002099c133000104fe5d88000827b29bc000413583560002026c04d000104be0ef8000825b25ec00041298be60002090ca17000104764818000822f262c000410f94160002086c87b0001042e3f48000820f043c0004105891a0002076c6210001037e2ce800081af164c00040d383f60002066c1e90001032622a8000818f189400040ad8b2a0002054c37b0001026e2cc80008133167c00040958ae20002041c1f300010206347800080ff1a1c000407186e60002036c5e9000101763468000803b007403687fb00ba1b0a036c01d00da1f9c02e82f080db000400e804b0d1a19642db806d058e08b400a81fb03d22d1415c868480db0bf430c895900c30bbc3f2405d800203ec025868d0b6620540f983f909ce081200ec01d0a71016e000868d0caa10ec27e843307f9015e00087cf04fd014e00081f90b6e012c34685b3102a146426384e5138e19542198a930a5a0d4a021c19909e6118443e401d85d6010c094801c809f0004025868d0552163409a40438e460ad432c80430cd60bf430c804f05de02a2027c0010756012c34685b303e616741bc806280871d0c17e40398afa000201ac88d12360d62018c7f105b6216a015c4210ab9009641287ae80471a4424880ff0a89007616e82d90fc5000e076811309a500061878003003a00044c6401d80020bf2002ca090e910006069800080072c2c0024001800a1c7418780010726007411381db05ba26442f789811246000c2ef850b060206d416c88d510ba0f3407d84b5071a2e4c02d80310f862d12001c001061e00740ed898112460e4c11385ef13220b7444687e711060b6407d885117260a9c00188e300c20e343e1401d8002001438e806d0d260c3c30a801d0072008c3ea889f105e00ac01a80251246235417788750d8208ec42e82a70242061c10b8575078600cc1f2830d0cf21be437d862f0a2a0e4405685cb08e2288c3dd8423067e0cf40384035800a1a4c38e80010072008c3fd84a5113e1f5400e82ef10ea28fc15a800500da0c3c38e86150822192c3198363006a2c240408776807300740008393061e185401c81b500461f5444f882f004a235425a844e804b009415a4039803a00041c9800500da0c3c30a802b1596008c3ea882f00a6001c4dc892310ba03ec03f4023860200760008393000a1c740368693061e185444688210d16000c00e80231106141401580390242061c10b857507860c340c586790d661b9436688e50df20ce4317809f072202b40dc847107c500e618780011042000c30a888d003a13c201ac0050e3a01b406f830e8057001438e806d061e18542d44023861e000430a888d0f8221e401288e4803b1f0443c839311ca00944418505096a03ec057857880070014036800108220c3c30a871d0d26192c31981ef06c6127c3e08879111a239450380811612000c50c86a48003000400e82dd0a15007600e830f000a00044c880230d260c0445982d910ba01045a888dd013e) (ReplayFast.packedGroup 6 0xb1c00281bf11aa020415a882f00da020c0bd808d13fe078c03480df01b603a202dc5c7001101060048005058e1a5402d80410d85016e258807303420452002c2c70ff602f415a82c70ff6001446e808100da020c04682bf0062036c46a84ed090d00c60418081031e016c33986790d02289415f400580621fec00280bc809717540dd4005800a14e2018c2b50062012c03181590d760182031c76305de03240544005854e01b4041800480970204038843102520714254824901de078c1ab84cf0a221d341f78161027900c603182ef056a13cc4f7804b0061018e25484310492071407781e30562016e0418184809703944d040358012186439185c70069010e5958008806b1ad44ce8635081229ec325831706320a3c20b402b82de1eea00ec6790d0202540e9400d921604a2005c8d5115612843f84009801615d400e804b005601fc017830103be00d4031809902d60be402d872b007a0df402180090e5601fc01781df0aea02e415e80d71196028c37885ad0a921a72004c07f0602002401781df003a2e4c0328be1087a2324098800c80b70a9c02d8575013a02e415e88cb02260874168894f06710276153857500962e4c0568be0812f036c15e8097088d0266005805b013a00aa031c00b0056239400e8301110600bc0ef8425092a13b4476801d001615d4015807f060200bc0ef8425006a2394031804b1726028c05c89e10975018e4418a3314b500d6005802b005e077c21282a700fe0c042ba801d0096054c0cd8063006a010c1ad80990972061c05180eb087a02e44c7800d05f202b610d80b481472e4c17281130171026600e888314b6127407284468087050c0978099017100d6031802b00fe066c0b381ad02a6002c02d802f03be0a9c1808575003a012c01a80a30c1613042ee80ad00860be405d86f101da026412780b91666263a05dc2f900fe066c0b381ad02a60a9c017857500961bac09a8251131e044c54982d103a6197c0ec40ad910621e43e08027140d028e02d809d860211b2031c8e50055016e051805a804f1ca42768495004e03f2015c00b018e00ac031888d013a0074031888302d602b408280bb0e4603740b580810182036c3d780cd1725041600e888302d602040d58b9300ca1c8c06d80c101bb1264242877305fe22b2060c01d1422220a056c01d00c6220c27c89d5015902ee1538113075e056a056c15302d60a9c040804b035605e403280df04c22ccc1a9409d80c6223400e80c100c705ac15380810aea02b403184f901ba0c940d782d10436044c391898f0d661b82031c0ad05fa018c17782a70d5e06c404e809f05fa05ac2ba804b02a60c8c3dd80cd043619140e78601049d00ae005805b01a2031c00e8105110613e4391802b029a1fe44e680bb142100ae00e8723110613e401586e2820b007407cc2fd0bd623f2064c7251519031e15a80f91119016e15380810aea085c02d8133029228da052c52913a5028e0ea807302ed018e459805989320162016c4b10059010e2ba804b0bc60d5201cc66b0caa10ec26e83428057181c30c8178801b1cac2db802f09fe10ec2ad84e30d39002e01c830105e2002c01c8301005e01fc02581a9010603240a280c701da010c2db872b01460be4127806301320d4c0cd800d09fe10ec33a88ff030200aa04cc02f00fe2a4c0ca40638106012c1558642808700e4041814506b6032430381a9003a0c0444186930e3a214443c87c111ca281c1518311008621f42ed8098808700e41808083028a01fc0cd84f10f8e0194021403d805e01fc0638a268073002c01c806310ba029401e888c80c700743918063110603e427c89cd00c603e400e888305ea1c8c3fc885e81f3273c53e4063803a014639188fd056a13e421c403d819202040af804b0106037c1f5866b05fa018c504803d095900e601c86c300a2037632c801d01832a3c44140bb81ca01be17a87e480a300e415a82f080730144446806f10ba227c3ea801d11aa0204041804b02be037c1ad80c90c0e089c34982ef10ea0bf415183110e3a00e411c8099854a0372037c2b5111901463e480c8807b18240374035899a143a005c0510432208401a805109e20be4040803d003a06a40af80830192028c262817b028a031c076821106a6066c00680c102da12ec14f86eb11fe002a01ac01d00a2220c01a89af111900d6028803500a20bda04bc35b013101461808051056a024442e87251376025a028c15f020a0ad4064801d0c0e0bbc07c801d11aa02ec02887fa81f31c943b7812310d502ee1138038814716dc2f180a28153246c435403d817603e4178801d1106125438f804b02be020c064812f10a21c6c44285b5015200f207cc301017702ec00e8bd8817703e405d885d05b220bc0af810581020074025817102f6020c10a821101be28e41a9856b033603dc0b680670976029c08c813881f303e4303801d00622a142c140f9803a0324414860b05b2294c42e40c98102020c0ab40bb94a602b600e88fc8153012c0a980ba80f700bc03d40a3842a0572050c49f10f9022e02e80fb03562e4a03dc0c701da074a00ec07b003a15d4017805d0096022c06380ed054e03e40e9408b80f600bc0e4808b03bd01ee00e830100a701d4428404384220d4a01ec87d0822176c0e5403793b62e3453f401d803a0284446805d006e)))) (q (q (ReplayFast.packedGroup 6 0x1a6c003850b0026000418088b301120b74417801914ea237200cc00700261ac401440078012002c00982a7000200640b58007036a000c32c83250b4a0364167882504ea00440f1822103c1000e005801301f6077425a8003038e03345244019856a006407c403380120f6c1e880c48033196401980090016000400c830900261694153832505a20bf401b80ef146a05fc27580d8806f002400982a70b4a0c94167800b0cd602045c980cd01a608845a2827505060364336854d0a9e116a019c6590026169417782fd0266011c5918ac48017002400982a7000200dc19285a5035e0b440ff81030016001c5cb860b119a0b1c032808509121622005c037058e0ad400985a5054e0c94168800106021fec45982dd0c1604cc02380cf0f761ca42088033092e002a01bc009006e019402080090e3e004c0008019007600dc032849f056a0a9c0408b970d62046c48b830d05a623f45c984ed01b6032a020cb5f010900ee01b803b0602034201dc009056a1c7c009800106021fec45985cf044a1044014849711f900a600982a70e92027c09982ef01060c0417e8081086200cc07787bb041e108c1278146804700241e786a88027008c03480290082004c11380510cd606d40408001002a03ec0ee84b501e206cc06680d3083201e405f8b4505720d242af845d0cd204fa014c2c7004701cc00982270121004e009830110ba0b1c01140138082182c0bd82ef010601a40408001002606d433582fd03ba0c0401180290cf219f430b865516f2299c3dd81e1022e00ec1a48609083a0a6a01dc4bd0466073a014c0090026008c000801900d219ac020860b01060ad418081b503ba018c0bd803b065218240938ab101b60024305808300760ad400080190cd60c040da81dd00c60bf430480ab05de0c3443a806511ba0e6447e84270932227c3ea83d9054600a432d82ca80770024305808303ba19ac0da80010692029c14a85330cda19d44af849308ea043c1e28b5480470104305808303ba0142009c04100d20b1c03083010012182c17e8729056a0bbc2e38695000222cc3ea889f10ea127c20882a3008a23741c28399011e004c4dc84bb09da00ec2a086090a2e008c1df83b90eed004e3058083056a05ec04080fb09ce11d40c182bf0f7619f402b8141002611e42884061858e01043058083056a0bbc03480810002195c45987d5113e0bf443a83470546011446e8061137212ec2b5827f076101860348657067e0d1c04082fd0c1605ec04180fb09ce11d415f87bb0cfa015c0a0846f09ea112a022c0090822127c39480830b8e1a542318121137213b41cc842b077e15042a383b902ea0d3c3a5832101ce1e7c3a0852b0ada10a4183866480830104039804105b60c043fd404180d215dc037806100121c8c03585c70d2a000400c82ef10c20ad417e89cd0c322e9427d84f90cba23f4022804080d70d34035406f8e46000444a807d082201bc4dd82b480df0ad45a1874300dd01f615a891b00d501a632c806900e70c0442e406b80020bbc43240698cb20c0438e82ef008621d2032c00101c5018e1ed85d5095e156c53189df0a250126052861280830c24436403f801a1d1201cc0090c321ad438e8409100a29144f98289051e05f425f874b158500ae00483850b9229645ab402980120e1434a846b05861052011c0090822127c2e3872907ae23d43158652803f002434d863505ce104439f803f0ca20ee430d860d051e1e3c3bb8a1902e62b7a00dc00904ce09a405b400186020002009c009079e006a002c0090c6a0012006ca570639001600f828d0ca100060048005001a1a5401484b9036a00ac33581bf05fa235401188dd090a00042a9860906920a7413c827504e619b428a8a61020604ec56e82bd0576051a000c009005200ac0df802300920204002866b036a12e4003806d010605ec03981151002000400981e311020cec299809b04c619b2015c009000a00a40da84b9001a227c3ea82b5037e0bf446a82ef10ea18d42e3871d0d8200ac41786c3051a13bc46e880515320c4c28a852303820e6432686510c36101c4f887470ab202cc03e84db02ca039c061402b8012003401482ef10ea1b040038b2110b900a600687fb017a00e4040800d0ff600140368083011a282416d885d0b4a049402380f50052112433c802a807300343fd80bd001200343fd803911aa127415a80e5010201b404182ef011a21d415f86350d822014186831110ba04741ff81ff059a01ac067810080730024040800d000a01c42598031105e18d42e3871d0d860bf40e3828d01fe03bc3dd80cd162e04f2006c00d05fa06fc30c82b5034a23f2011c0050cd606d425c82b507b617542ad8a630072144a006c00d00a1005e072849d142100360048005096600340248041002e136c038872300c603fc07781e30045018e39180711546008e0d386e2802f19ac01884b3031201c402e81a30a02052c011867f0d0619ec21a80b901fe04f403180650836005a032c3ad080a1582031c0090bf617d40e7818d0ce20c9c11140418e2e010426d843880830014259802313b606f2006c005001a12cc21881db031219ac18483db0baa024c1d3860904190016004800500820b1c46e8081037e2354177887500c6089c35f816b00ca16941928825035e1eec0e185e51725019609b800880c7) (q (ReplayFast.packedGroup 5 0x52038c087001501be5cb800a80d72014004406991b2002a033c39900110196502800880c7293400a40618002271a02fc3d90029017600087ae80b324bc00a4057820e002a02ac4ed0029014e213801480a3125400a404f890a0052023c6950011010631a8008807f044c005403b80ce002a01cc00110f100de00087c0806b03ac005403381ee002a018c499002900a62228014804f003421e40258002221200fc3850011007627c80148037000442f40118022002200cc00110a1005647e800d8016002400684b500ba03ec0d9801f002a07ac28280190882116c057814f002202e403d809a802b0004004800b003e003402e888d0036005417881dd054e05ac2d280cd104a263a00dc01d13b6006a00fc00b01f6003425a81b8803b002c00080fb001a12d40dc88208037002c000808b0431003600080090016009c43e8411003a0044006801714a2208414688790e52171c00f86530c0e04d400d885102d6169401240278016000400b80fb00ba01c425b819f12ca028c029401d8016000400b80fb0266014a00bc001002e223200dc001002e01d44464019801612dc0a54017802e13cc39289cd0002017c00bc0010db60bda006c0010141002e000800b0fce11b417585a502660a9c0408083001a036c44180170032006c2f5888d005e1cac01e80230026271c0368b550099006e000846d0fce0bac00585a5001a220c00c88e501a900660008a7d14a20d641e4888c802f0004004849d0b8e1a5443c8729134222344728a07033213b431688131332150c4a481930769004e01e802f004601ec00e809a801b0004040813307ca013c02a81908017000423680010012171c38e86350f8221e43f3800b002e0064441849d00260394446800d05d60be442f86c10c5a14bc5148315073229143bb8021051e065c3cb80270ca2149c058811108ca04aa00cc0090002005c4ed888d006221f40178081003204cc1f281f5009e05a444240198002005c4ed80531119005e000846d0002002c3f380191106263438e8016803300041758031026601dc027400b800211b40008a7d0fce002c44185a300270004004871d0d361f0431a86b50c4e102401c8573107e2a6400d828f0a4a0c6c084803480170004314813305d5001e000888c800721f4000c3010002000c47e800700ca004c02c82fc80030024003800b00260a9c2858001064a169433582d1059e0c04032810303fe00cc46e85c9091e1622000c0070a1600640008301000e02f2000c009000e002c00982fd00020c0417782b50266227c45988d510ea036c31a85c909361b0438e880515320c540fa8399149e18b401f40198012) (ReplayFast.packedGroup 4 0x36c02a80288017000403c808100fa04cc007805d08c6083c02b80030112002c017800d0b4a1cac0c88023004d003603b800080170004099800f011e036c03980068013276c00d4001801a002c00e800111ca020c503803900fa006c023801901b600cc03f82bb03c600240128053009e019c02c805f00c60d6c010812f0f2e01b400a801f00050026395803d005e020c04083db0baa002400981bb009a01b439d4019803a002c006872b007a0064000802f010601f400d8081008e11d415f80230d020aac030805d01da0384320816f0c5e022c0018025006200aa006c01d140e006418886c100d5002e00e88e5140e006401780510e520154021800b01b6011403f400b8002007400c87290106281c02182a30102239401b80390db601f400d82bf0d020aac02e803b02de000c005800d00e101160448029004a1094025401d8036001c3918619107e09b400e86e280370bd453e8093011a006a005c045001500560248014812b025c00a402d805a002a000c00105e1024e000898c81230004260408f81e6002a004c443001102361e48014811718dc0054089802a1794005400f801e002a043cb4b001502161a0800a80ff002c0008be080fb05ec005400d801a12ea03dc4b9001501e60b5800a80ef07d40044075801620940044073925a))) (q (ReplayFast.packedGroup 2 0x13c0db809480131c74000806f061a0192001c007000a006c005860b0122016c000807901022e4c04281d1019a281c012805d0d82003401f806b00060c3403d82cd138201a2003c009000d0016005860b006e00e402d800100f20a9c00d808100a21ca400b802f000a169403a898f019a06445c988e5084a) (q (ReplayFast.packedGroup 1 0xbc3958685007a008c00981d3004e00442de80870059000e005860b00821c740038003140e1b040068009004900360008079006a078c02d808100a6) (ReplayFast.packedGroup 0 0x201e415380810016001400185a500ea078c02e80cd003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483618 : (runProg 6 (evenMask 217) (s2483618,get4 s2483618 0) p2483618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h56 h58 h60 h90 h94 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2483618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3964,(R u1 Z3 1),(R u1 Z3 1)⟩,Z921,(R u101 (R u71 Z1997 71) 101),(R u101 Z2742 101)⟩,⟨⟨Z267,(R Z4069 u32 32),Z267,Z267⟩,(R u71 Z1172 71),Z2223,(R u121 Z2943 121)⟩,⟨Z488,(R u94 (R u90 Z1539 90) 94),Z2361,Z3241⟩,⟨(R u71 Z739 71),Z1763,(R (R Z2563 u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,(R Z2060 u120 120),Z2784⟩,⟨⟨(R u71 Z327 71),Z4100,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1235,Z2241,(R u57 Z3013 57)⟩,⟨Z538,Z1584,Z2392,(R u56 Z3272 56)⟩,⟨Z790,Z1848,Z2593,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1025,Z2126,Z2847⟩,⟨⟨(R u71 Z368 71),Z4120,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1341,(R u37 Z2284 37),(R u57 Z3118 57)⟩,⟨(R Z598 u92 92),Z1641,(R Z2456 u176 176),Z3321⟩,⟨(R Z833 u145 145),(R u101 Z1890 101),(R u60 Z2649 60),(R Z3909 u32 32)⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,(R u94 Z1111 94),Z2169,(R u57 Z2926 57)⟩,⟨⟨Z447,Z4147,Z447,Z447⟩,(R (R Z1469 u30 30) u157 157),Z2333,(R (R (R Z3181 u30 30) u58 58) u190 190)⟩,⟨(R (R Z673 u30 30) u142 142),Z1726,Z2487,Z3424⟩,⟨(R u90 Z892 90),(R Z1931 u166 166),(R u60 Z2667 60),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,Z2022,(R u56 Z2754 56)⟩,⟨⟨(R Z294 u69 69),(R Z4073 u32 32),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u56 Z1186 56),Z2228,(R u121 Z2978 121)⟩,⟨Z503,(R u94 (R u90 Z1545 90) 94),Z2369,Z3258⟩,⟨(R u71 Z746 71),Z1788,Z2570,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z993 u148 148),(R u57 Z2070 57),Z2798⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4104,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2251,(R u121 Z3037 121)⟩,⟨Z546,Z1589,Z2406,(R u60 (R u56 Z3281 56) 60)⟩,⟨Z796,Z1861,(R Z2618 u179 179),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1062,(R (R Z2142 u58 58) u170 170),(R u56 Z2862 56)⟩,⟨⟨Z387,Z4129,Z387,Z387⟩,Z1384,(R Z2299 u173 173),(R u121 Z3136 121)⟩,⟨Z605,(R Z1657 u92 92),Z2462,Z3327⟩,⟨(R u65 Z847 65),(R u101 Z1896 101),(R u56 Z2653 56),Z3920⟩⟩,⟨⟨⟨Z182,Z4055,Z182,Z182⟩,(R u7 Z1137 7),(R Z2193 u171 171),(R u121 Z2931 121)⟩,⟨⟨Z467,Z4156,Z467,Z467⟩,(R u94 Z1475 94),Z2340,(R u94 Z3197 94)⟩,⟨(R u94 Z686 94),Z1732,(R u57 Z2497 57),Z3501⟩,⟨(R u90 Z899 90),(R u101 Z1936 101),Z2689,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R u56 Z2028 56),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z305 7),Z4080,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1203 u32 32),(R u60 Z2233 60),(R u121 (R u90 Z2982 90) 121)⟩,⟨Z515,Z1566,Z2379,Z3262⟩,⟨Z758,Z1817,Z2579,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1002,(R u121 Z2093 121),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z341 7),Z4109,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1276 121),Z2258,(R u121 Z3041 121)⟩,⟨Z576,Z1594,Z2415,Z3306⟩,⟨Z801,Z1868,Z2641,Z3896⟩⟩,⟨⟨⟨Z152,(R Z4035 u32 32),Z152,Z152⟩,Z1076,Z2154,(R (R u56 Z2884 56) u184 184)⟩,⟨⟨(R u65 Z422 65),Z4133,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1390 u92 92),(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨Z626,(R u37 (R u1 Z1678 1) 37),Z2470,Z3353⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),(R u60 (R u56 Z2658 56) 60),Z3926⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,(R u7 Z1149 7),Z2205,(R u121 Z2935 121)⟩,⟨Z477,(R u94 Z1528 94),Z2344,Z3205⟩,⟨(R u7 Z710 7),Z1750,(R u121 Z2519 121),Z3610⟩,⟨(R u90 Z904 90),(R u101 Z1940 101),(R u37 Z2703 37),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,Z2033,(R u56 Z2768 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4088,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1220,(R u60 Z2237 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z526,Z1572,Z2385,(R u56 Z3266 56)⟩,⟨Z771,(R Z1842 u164 164),Z2589,Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1018 u92 92),(R u121 Z2106 121),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z363 71),Z4115,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u94 (R u90 Z1319 90) 94),Z2267,(R u57 Z3111 57)⟩,⟨(R Z593 u92 92),Z1603,Z2432,Z3317⟩,⟨Z805,(R u37 Z1879 37),Z2645,Z3901⟩⟩,⟨⟨⟨Z157,Z4040,Z157,Z157⟩,(R Z1099 u150 150),Z2165,(R u57 Z2922 57)⟩,⟨⟨Z436,Z4140,Z436,Z436⟩,(R u60 (R u28 Z1403 28) 60),Z2325,Z3155⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1704 65) 101),Z2483,Z3385⟩,⟨Z876,(R u37 Z1910 37),(R u60 Z2662 60),Z3937⟩⟩,⟨⟨⟨Z190,(R Z4065 u32 32),Z190,Z190⟩,(R u71 Z1165 71),Z2219,(R u121 Z2939 121)⟩,⟨Z481,(R u94 (R u90 Z1533 90) 94),Z2348,(R Z3233 u191 191)⟩,⟨(R u7 Z722 7),Z1755,(R u121 Z2532 121),Z3635⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1971 7) 37),(R u101 Z2734 101),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3965 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,(R u101 (R u71 Z1999 71) 101),(R u101 Z2746 101)⟩,⟨⟨(R Z269 u5 5),(R Z4070 u32 32),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),Z2225,(R u121 Z2944 121)⟩,⟨Z493,(R u94 Z1540 94),Z2366,Z3246⟩,⟨(R u71 Z740 71),Z1765,(R (R Z2565 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3986,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R Z2061 u120 120),Z2786⟩,⟨⟨(R u71 Z328 71),Z4101,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1248 57),(R u60 Z2242 60),(R u57 Z3014 57)⟩,⟨Z540,Z1585,Z2394,(R u60 (R u56 Z3275 56) 60)⟩,⟨Z791,Z1855,Z2594,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1028,(R (R Z2138 u58 58) u170 170),Z2850⟩,⟨⟨(R u71 Z369 71),Z4121,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1349 28),(R u37 Z2285 37),(R u57 Z3123 57)⟩,⟨Z599,(R u94 Z1646 94),(R Z2458 u176 176),Z3322⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),Z2650,(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z178,Z4052,Z178,Z178⟩,(R u94 Z1117 94),Z2170,(R u57 Z2927 57)⟩,⟨⟨Z451,Z4151,Z451,Z451⟩,(R (R Z1470 u30 30) u157 157),Z2335,(R (R (R Z3184 u30 30) u58 58) u190 190)⟩,⟨(R (R Z675 u30 30) u142 142),Z1727,Z2488,Z3427⟩,⟨Z894,(R u101 Z1932 101),Z2676,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,(R u56 Z2023 56),(R u56 Z2755 56)⟩,⟨⟨(R Z296 u69 69),(R Z4074 u32 32),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,(R u60 Z2229 60),(R u121 (R u90 Z2979 90) 121)⟩,⟨Z509,(R u94 Z1550 94),Z2372,Z3259⟩,⟨(R u71 Z748 71),Z1799,Z2573,Z3666⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3992,(R Z61 u130 130),(R Z61 u130 130)⟩,Z997,(R u57 Z2074 57),(R Z2802 u120 120)⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,(R u121 (R u90 Z1270 90) 121),Z2253,(R u121 Z3038 121)⟩,⟨(R Z568 u140 140),Z1590,Z2408,Z3293⟩,⟨Z797,Z1865,(R Z2619 u179 179),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4015,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1070 u69 69),(R (R Z2143 u58 58) u170 170),(R (R u56 Z2880 56) u184 184)⟩,⟨⟨(R u1 Z389 1),Z4130,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1387,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),Z2463,Z3328⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),(R u56 Z2654 56),Z3922⟩⟩,⟨⟨⟨Z183,Z4056,Z183,Z183⟩,(R u7 Z1139 7),(R Z2194 u171 171),(R u121 Z2932 121)⟩,⟨⟨(R u90 Z469 90),Z4157,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u94 Z1477 94),Z2341,(R u94 Z3199 94)⟩,⟨(R u94 Z694 94),Z1734,(R u57 Z2499 57),Z3505⟩,⟨(R u90 Z901 90),(R u101 Z1937 101),(R (R Z2694 u120 120) u124 124),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,Z2029,(R u56 Z2765 56)⟩,⟨⟨(R u7 Z306 7),Z4084,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1209,Z2234,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z522,Z1568,Z2380,Z3263⟩,⟨Z759,Z1818,Z2580,Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1003,(R u121 Z2096 121),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z343 7),Z4112,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1277 121),Z2260,Z3105⟩,⟨Z577,Z1597,Z2418,(R (R Z3311 u120 120) u124 124)⟩,⟨Z802,Z1869,Z2642,Z3897⟩⟩,⟨⟨⟨Z153,Z4037,Z153,Z153⟩,Z1077,Z2158,(R (R u56 Z2885 56) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4134,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1391 u92 92),(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨(R Z646 u69 69),(R u101 (R u65 Z1692 65) 101),Z2476,Z3372⟩,⟨Z865,(R u37 Z1906 37),(R u56 Z2659 56),Z3928⟩⟩,⟨⟨⟨Z187,Z4060,Z187,Z187⟩,(R u71 Z1158 71),Z2214,(R u121 Z2936 121)⟩,⟨(R u90 Z478 90),(R u94 Z1529 94),Z2345,Z3211⟩,⟨(R u7 Z713 7),Z1752,(R u121 Z2523 121),Z3613⟩,⟨(R u90 Z905 90),(R u101 Z1941 101),(R Z2722 u181 181),Z3952⟩⟩⟩,⟨⟨⟨⟨Z35,Z3980,Z35,Z35⟩,Z958,Z2048,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z319 71),Z4090,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1225,Z2238,(R u57 Z3010 57)⟩,⟨Z529,(R Z1574 u32 32),Z2386,Z3267⟩,⟨Z773,(R Z1843 u164 164),Z2590,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4005,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1020 u92 92),(R u121 Z2109 121),Z2824⟩,⟨⟨(R u71 Z365 71),Z4116,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u94 (R u90 Z1320 90) 94),(R Z2270 u124 124),(R u57 Z3112 57)⟩,⟨(R Z595 u92 92),(R u94 Z1634 94),Z2433,Z3318⟩,⟨Z808,(R u37 Z1880 37),Z2646,Z3902⟩⟩,⟨⟨⟨Z160,Z4041,Z160,Z160⟩,(R (R Z1101 u30 30) u150 150),Z2166,(R u57 Z2923 57)⟩,⟨⟨Z440,Z4141,Z440,Z440⟩,(R u60 (R u28 Z1404 28) 60),Z2329,Z3158⟩,⟨Z652,Z1712,Z2484,Z3386⟩,⟨Z877,(R u37 Z1911 37),(R u60 (R u56 Z2664 56) 60),Z3938⟩⟩,⟨⟨⟨Z192,(R Z4066 u32 32),Z192,Z192⟩,(R u71 Z1167 71),Z2220,(R u121 Z2940 121)⟩,⟨(R u90 Z482 90),(R u94 Z1534 94),Z2349,(R Z3234 u191 191)⟩,⟨(R u7 Z723 7),Z1758,Z2537,Z3642⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1973 7) 37),(R u101 Z2736 101),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,(R u101 (R u71 Z2000 71) 101),Z2748⟩,⟨⟨Z284,(R Z4071 u32 32),Z284,Z284⟩,(R u71 Z1175 71),(R u60 Z2226 60),(R u121 Z2945 121)⟩,⟨Z497,(R u94 (R u90 Z1543 90) 94),Z2367,Z3247⟩,⟨(R u71 Z742 71),Z1773,(R (R Z2567 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3987,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,Z2064,Z2796⟩,⟨⟨(R u71 Z330 71),Z4102,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1253 57),(R u60 Z2243 60),(R u57 Z3015 57)⟩,⟨Z541,Z1586,Z2401,(R u60 Z3276 60)⟩,⟨Z794,Z1858,(R Z2615 u179 179),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R (R Z2140 u58 58) u170 170),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z370 71),Z4123,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1358,(R u37 Z2290 37),(R u57 Z3124 57)⟩,⟨Z600,(R u94 Z1647 94),(R Z2460 u176 176),Z3324⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),Z2651,Z3914⟩⟩,⟨⟨⟨Z179,Z4053,Z179,Z179⟩,(R u7 Z1132 7),Z2188,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z453,Z4152,Z453,Z453⟩,(R (R Z1471 u30 30) u157 157),Z2336,(R u94 Z3188 94)⟩,⟨(R (R Z678 u30 30) u142 142),Z1728,(R u57 Z2490 57),Z3443⟩,⟨(R u90 Z895 90),(R u101 Z1933 101),Z2677,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R u56 Z2025 56),(R u56 Z2757 56)⟩,⟨⟨(R Z298 u69 69),(R Z4077 u32 32),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1195 56),(R u60 Z2231 60),(R u121 Z2980 121)⟩,⟨Z512,Z1553,Z2374,Z3260⟩,⟨(R u71 Z749 71),Z1813,Z2577,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,(R u57 Z2076 57),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2254,(R u121 Z3039 121)⟩,⟨Z573,Z1591,Z2411,Z3294⟩,⟨Z799,Z1866,Z2627,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2145,(R (R u56 Z2881 56) u184 184)⟩,⟨⟨(R u1 Z392 1),Z4131,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1388 u92 92),(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨(R Z620 u5 5),(R u37 (R u1 Z1672 1) 37),Z2465,Z3351⟩,⟨(R u65 Z851 65),(R u101 Z1899 101),(R u60 Z2655 60),Z3923⟩⟩,⟨⟨⟨Z184,Z4057,Z184,Z184⟩,(R u7 Z1145 7),(R Z2195 u171 171),(R u121 Z2933 121)⟩,⟨⟨Z470,Z4160,Z470,Z470⟩,Z1499,Z2342,(R u94 Z3200 94)⟩,⟨Z700,Z1735,(R u57 Z2503 57),Z3524⟩,⟨Z902,(R u101 Z1938 101),(R (R Z2698 u120 120) u124 124),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u56 Z2030 56),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z315 7),Z4086,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1213,(R u60 Z2235 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z523,Z1569,Z2382,Z3264⟩,⟨Z762,Z1819,Z2583,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4002 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1006,(R u121 Z2100 121),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z344 7),Z4113,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1279 121),Z2262,(R u57 Z3106 57)⟩,⟨Z579,Z1598,Z2420,(R (R Z3315 u120 120) u124 124)⟩,⟨Z803,(R u37 Z1873 37),Z2643,Z3898⟩⟩,⟨⟨⟨Z154,Z4038,Z154,Z154⟩,Z1088,Z2161,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z427 65),Z4138,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1392 u92 92),(R u101 Z2320 101),(R u121 Z3149 121)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),Z2477,Z3382⟩,⟨Z868,(R u37 Z1907 37),(R u56 Z2660 56),Z3935⟩⟩,⟨⟨⟨Z188,Z4063,Z188,Z188⟩,(R u71 Z1161 71),Z2217,(R u121 Z2937 121)⟩,⟨Z479,(R u94 (R u90 Z1531 90) 94),Z2346,Z3231⟩,⟨(R u7 Z714 7),Z1753,(R u121 Z2525 121),Z3632⟩,⟨Z906,Z1957,(R u101 Z2729 101),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3982,(R u1 Z36 1),(R u1 Z36 1)⟩,Z961,Z2052,Z2771⟩,⟨⟨(R u71 Z320 71),Z4092,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1231 u120 120),(R u60 Z2239 60),(R u57 Z3011 57)⟩,⟨Z531,Z1580,Z2388,(R u60 (R u56 Z3269 56) 60)⟩,⟨Z785,(R Z1844 u164 164),Z2591,Z3756⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,(R Z1021 u92 92),Z2112,Z2832⟩,⟨⟨(R u71 Z366 71),Z4117,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 (R u90 Z1331 90) 94),(R Z2274 u124 124),(R u57 Z3116 57)⟩,⟨(R Z596 u92 92),(R u94 Z1635 94),Z2434,Z3319⟩,⟨Z809,(R u37 (R Z1888 u5 5) 37),Z2647,Z3906⟩⟩,⟨⟨⟨Z162,Z4048,Z162,Z162⟩,(R (R Z1102 u30 30) u150 150),Z2167,(R u57 Z2924 57)⟩,⟨⟨Z441,Z4145,Z441,Z441⟩,(R u60 (R u28 Z1414 28) 60),Z2330,(R (R Z3179 u58 58) u190 190)⟩,⟨Z653,Z1723,Z2485,Z3388⟩,⟨Z883,(R u37 Z1912 37),(R u60 (R u56 Z2665 56) 60),Z3939⟩⟩,⟨⟨⟨Z261,(R Z4067 u32 32),Z261,Z261⟩,(R u71 Z1169 71),Z2221,(R u121 Z2941 121)⟩,⟨(R u90 Z485 90),(R u94 (R u90 Z1537 90) 94),Z2356,(R Z3235 u191 191)⟩,⟨(R u7 Z725 7),Z1760,Z2541,Z3644⟩,⟨Z913,(R u37 (R u7 Z1974 7) 37),(R u101 Z2738 101),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,Z2011,Z2753⟩,⟨⟨Z288,(R Z4072 u32 32),Z288,Z288⟩,Z1182,Z2227,(R u121 Z2977 121)⟩,⟨Z500,(R u94 (R u90 Z1544 90) 94),Z2368,Z3256⟩,⟨(R u71 Z745 71),Z1787,Z2568,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R u57 Z2067 57),Z2797⟩,⟨⟨(R u71 Z331 71),Z4103,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2250,(R u121 Z3036 121)⟩,⟨Z545,Z1588,Z2404,(R u56 Z3278 56)⟩,⟨Z795,Z1859,(R Z2616 u179 179),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4011,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1049 u5 5),(R (R Z2141 u58 58) u170 170),(R Z2856 u120 120)⟩,⟨⟨Z386,Z4128,Z386,Z386⟩,(R Z1367 u155 155),(R u37 Z2294 37),(R u121 Z3132 121)⟩,⟨Z602,(R u94 Z1648 94),(R Z2461 u176 176),Z3325⟩,⟨(R u65 Z845 65),(R u101 Z1895 101),(R u60 (R u56 Z2652 56) 60),Z3916⟩⟩,⟨⟨⟨Z181,Z4054,Z181,Z181⟩,(R u7 Z1135 7),(R Z2191 u171 171),(R u121 Z2930 121)⟩,⟨⟨Z458,Z4153,Z458,Z458⟩,(R (R Z1472 u30 30) u157 157),Z2339,(R u94 Z3193 94)⟩,⟨(R u94 Z681 94),Z1729,(R u57 Z2493 57),Z3498⟩,⟨Z897,(R u101 Z1934 101),Z2683,(R Z3945 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,Z2026,Z2760⟩,⟨⟨(R u7 Z304 7),(R Z4078 u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u56 Z1198 56),Z2232,(R u121 (R u90 Z2981 90) 121)⟩,⟨Z514,Z1564,Z2377,Z3261⟩,⟨(R u71 Z751 71),Z1814,Z2578,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3997,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1000,(R u57 Z2080 57),Z2806⟩,⟨⟨(R u7 Z340 7),Z4108,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1274 121),Z2256,(R u121 Z3040 121)⟩,⟨Z574,Z1592,Z2414,Z3300⟩,⟨Z800,Z1867,Z2630,Z3868⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R Z1073 u69 69),Z2152,(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R u65 Z415 65),Z4132,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1389 u92 92),(R u101 Z2310 101),(R u121 Z3142 121)⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1677 1) 37),Z2468,Z3352⟩,⟨Z859,(R u101 Z1901 101),(R u60 Z2656 60),Z3924⟩⟩,⟨⟨⟨Z185,Z4058,Z185,Z185⟩,(R u7 Z1148 7),Z2203,(R u121 Z2934 121)⟩,⟨⟨(R u90 Z476 90),Z4167,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u94 (R u90 Z1527 90) 94),Z2343,(R u94 Z3204 94)⟩,⟨Z705,Z1749,(R u121 Z2516 121),Z3545⟩,⟨Z903,(R u101 Z1939 101),(R (R Z2699 u120 120) u124 124),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R u56 Z2031 56),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z316 7),Z4087,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1219,Z2236,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z525,Z1571,Z2383,(R u60 Z3265 60)⟩,⟨Z769,(R Z1839 u164 164),Z2588,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1017 u92 92),(R u121 Z2102 121),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z361 71),Z4114,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1280 121),Z2264,(R u57 Z3110 57)⟩,⟨Z581,Z1600,Z2430,(R (R Z3316 u120 120) u124 124)⟩,⟨Z804,(R u37 Z1875 37),Z2644,Z3900⟩⟩,⟨⟨⟨Z156,Z4039,Z156,Z156⟩,(R (R Z1098 u30 30) u150 150),Z2164,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z428 65),Z4139,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1393,(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨(R Z649 u69 69),(R u101 (R u65 Z1703 65) 101),Z2482,Z3384⟩,⟨Z871,(R u37 Z1908 37),(R u60 Z2661 60),Z3936⟩⟩,⟨⟨⟨Z189,Z4064,Z189,Z189⟩,(R u71 Z1163 71),Z2218,(R u121 Z2938 121)⟩,⟨(R u90 Z480 90),(R u94 (R u90 Z1532 90) 94),Z2347,(R Z3232 u191 191)⟩,⟨(R u7 Z720 7),Z1754,(R u121 Z2529 121),Z3633⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1962 7) 37),(R u101 Z2732 101),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,Z964,Z2055,Z2772⟩,⟨⟨(R u71 Z321 71),Z4099,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1232 u120 120),(R u60 Z2240 60),(R u57 Z3012 57)⟩,⟨Z535,Z1583,Z2389,(R u60 Z3270 60)⟩,⟨Z788,Z1847,Z2592,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1022 u92 92),Z2117,Z2843⟩,⟨⟨(R u71 Z367 71),Z4119,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u90 Z1338 90) u92 92),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨(R Z597 u92 92),(R u94 Z1636 94),Z2435,Z3320⟩,⟨Z811,(R u101 Z1889 101),(R u56 Z2648 56),Z3908⟩⟩,⟨⟨⟨Z163,(R Z4050 u32 32),Z163,Z163⟩,(R u94 Z1104 94),Z2168,(R u57 Z2925 57)⟩,⟨⟨Z444,Z4146,Z444,Z444⟩,(R (R Z1468 u30 30) u157 157),Z2332,(R (R (R Z3180 u30 30) u58 58) u190 190)⟩,⟨Z663,Z1724,Z2486,Z3390⟩,⟨Z891,(R u37 Z1913 37),(R u56 Z2666 56),Z3940⟩⟩,⟨⟨⟨Z264,(R Z4068 u32 32),Z264,Z264⟩,(R u71 Z1171 71),Z2222,(R u121 Z2942 121)⟩,⟨(R u90 Z486 90),(R u94 (R u90 Z1538 90) 94),Z2358,(R Z3236 u191 191)⟩,⟨(R u71 Z736 71),Z1761,(R (R Z2562 u58 58) u178 178),Z3645⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),(R u101 Z2740 101),Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483618 ok2483618)
