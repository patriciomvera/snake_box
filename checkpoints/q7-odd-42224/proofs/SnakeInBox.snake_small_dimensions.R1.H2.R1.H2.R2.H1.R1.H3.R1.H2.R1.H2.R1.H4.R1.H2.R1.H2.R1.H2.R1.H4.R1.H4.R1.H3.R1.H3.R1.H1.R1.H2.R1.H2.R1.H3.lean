import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 1925315) (lf 140203773452463)) (node (node (lf 647185) (lf 16107044943) (lf 647185) (lf 647185)) (lf 3288719399) (lf 48934106603545) (lf 1040449)) (node (lf 47832447000599) (lf 31339772813337) (lf 53332690034775) (lf 3252619)) (node (lf 1302559) (lf 1144019321196232862) (lf 7584161893) (lf 116558702215196))) (node (node (node (lf 4630683653) (lf 126456320278586) (lf 4630683653) (lf 4630683653)) (lf 127005875298467) (lf 647239) (lf 1085497268139327664)) (node (node (lf 10805715081) (lf 131955757547606) (lf 10805715081) (lf 10805715081)) (lf 35737416572945) (lf 119311441764505) (lf 3252619)) (node (lf 7896026205551422750854) (lf 4362543129) (lf 123710025179345) (lf 1105987)) (node (lf 1318945) (lf 55531042054213) (lf 128108474212521) (lf 13892911144))) (node (node (node (lf 1122439) (lf 17046683712) (lf 1122439) (lf 1122439)) (lf 97318121824393) (lf 8265082710607389065360) (lf 1745077)) (node (node (lf 29139004465171) (lf 139654083887216) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 53332555817045) (lf 3227927)) (node (lf 7969714099905612644488) (lf 12752216234) (lf 59930162520133) (lf 16912449543)) (node (lf 1008894837821472912) (lf 7822338331541218279556) (lf 68727060930661) (lf 1409103))) (node (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (lf 102815948431523) (lf 14832804037) (lf 563017030879117372)) (node (lf 99516339626131) (lf 2287648496959042666518) (lf 123709890928845) (lf 3162443)) (node (lf 981871590655615122) (lf 1564735) (lf 130857454854342) (lf 125354526933016)) (node (lf 10773132748219717271556) (lf 3837319128084159954952) (lf 130307497500845) (lf 12080242740)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 7315497029) (lf 1974385)) (node (node (lf 1433745) (lf 17046683727) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 5973401625) (lf 1024065)) (node (lf 84023517438318590189256710) (lf 4362543159) (lf 123710025195679) (lf 10469212167)) (node (lf 6375596055) (lf 4362592317) (lf 57731139051561) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 548928) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 1695943) (lf 974899)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (lf 97318524526761) (lf 123709622493385) (lf 3326211)) (node (lf 18143619768329) (lf 101717107875993) (lf 1013431976714764496) (lf 647175)) (node (lf 53328528777241) (lf 46734412128261) (lf 1925227) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 1597519) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 6107603027) (lf 974935)) (node (lf 46731190542357) (lf 1482805) (lf 68725987057749) (lf 3309861)) (node (lf 7969822190145161560200) (lf 104466155389082) (lf 486445941139456036) (lf 85772107743256)) (node (lf 11208532131) (lf 56630687899719) (lf 132507057873125) (lf 15033794656))) (node (node (node (lf 110512261177481) (lf 117661166649416) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064422562) (lf 4353854988144777773078) (lf 69826438225983)) (node (lf 117108525703317) (lf 4353710855362368028694) (lf 123709890863261) (lf 3342667)) (node (lf 51129505521685) (lf 69823350956087) (lf 1071984270166769830) (lf 139648178307096)) (node (lf 99517145063587) (lf 8560226109437932765320) (lf 1957999) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 12482773050) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 14027432077) (lf 132507192107185)) (node (node (lf 927837191354318982) (lf 125358553464916) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 5973385289) (lf 925761)) (node (lf 100615985504407) (lf 35737953542185) (lf 140202699612319) (lf 1409159)) (node (lf 12819112095) (lf 2398355985748246003744) (lf 7047028777) (lf 11544100904))) (node (node (node (lf 13221666949) (lf 1695808) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 123709085556937) (lf 811059)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 1008925627905638600) (lf 3162383)) (node (lf 3246879176145877762056) (lf 101717040758936) (lf 1013431976446263456) (lf 14362001415)) (node (lf 87046201075363972919820304) (lf 97926681115943859833552900) (lf 7449960491) (lf 139649252048936))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123400) (lf 1744981) (lf 7986667575)) (node (lf 29139004465157) (lf 252230719546621972) (lf 68725718556701) (lf 3178801)) (node (lf 87421711769747) (lf 33539064504349) (lf 15369543845) (lf 100065759117336)) (node (lf 1351717) (lf 7896134315035445444742) (lf 139104127639725) (lf 16912842876))) (node (node (node (lf 86321394720901) (lf 131954818023496) (lf 86321394720901) (lf 86321394720901)) (lf 792728653582860428) (lf 122060287959238) (lf 17114579134)) (node (lf 99516339626117) (lf 855785096552431766) (lf 139103053717661) (lf 3244383)) (node (lf 88521223397517) (lf 105015911309487) (lf 7047274597) (lf 100066027552796)) (node (lf 99517413531813) (lf 647245) (lf 132507192090855) (lf 138550545711156)))) (node (node (node (node (lf 1409359877) (lf 116560715481146) (lf 1409359877) (lf 1409359877)) (lf 127004935774371) (lf 15906611405) (lf 1085498367919587536)) (node (node (lf 3288604689) (lf 139652204838996) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 6510288921) (lf 3187075)) (node (lf 118209782145171) (lf 3825639465) (lf 9371950412022486253726) (lf 12214919222)) (node (lf 14966579355) (lf 811075) (lf 132506789404841) (lf 11274813480))) (node (node (node (lf 73735) (lf 15301640256) (lf 73735) (lf 73735)) (lf 3837174995301750308872) (lf 132506252353737) (lf 2072789)) (node (node (lf 84672462880915) (lf 131956831289446) (lf 84672462880915) (lf 84672462880915)) (lf 3691421747) (lf 14832853147) (lf 3293455)) (node (lf 101715094446217) (lf 4501284810151336230954) (lf 6778806307) (lf 15301927012)) (node (lf 88521223381137) (lf 125907571875973) (lf 130857723322538) (lf 1409088))) (node (node (node (lf 79791760533807327459983364) (lf 16107724912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1342130966965370923) (lf 414379549934632980) (lf 8255135803)) (node (lf 83418980732527781374738436) (lf 101167217803412) (lf 123709890977949) (lf 3178821)) (node (lf 120409073885339) (lf 68723839311925) (lf 4353927054535982596134) (lf 10201194520)) (node (lf 29139809902597) (lf 40136939708425) (lf 139104396091597) (lf 12080119860))) (node (node (node (lf 112711552868493) (lf 14228774996) (lf 112711552868493) (lf 112711552868493)) (lf 1062944631225090188) (lf 122060220711062) (lf 8523849841)) (node (lf 30238247673875) (lf 104465886920854) (lf 9298167940976811344028) (lf 3244397)) (node (lf 990879889489084564) (lf 140200551866527) (lf 62129454243881) (lf 13087506460)) (node (lf 125906229469349) (lf 1794253) (lf 132507192058031) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1925339) (lf 8855513644349823500462)) (node (node (lf 9961593105864873607174) (lf 16107823216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 6510288983) (lf 8523751489)) (node (lf 47832446984211) (lf 3825655861) (lf 105785658228184424664121374) (lf 3187075)) (node (lf 2214846487) (lf 1144019320927797406) (lf 62129454227497) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 131953878499386) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 778319) (lf 1007735)) (node (node (lf 11879456905) (lf 138552827412566) (lf 11879456905) (lf 11879456905)) (lf 62126769446953) (lf 123709622509769) (lf 3260675)) (node (lf 1253401) (lf 3825541145) (lf 123709890961617) (lf 1597575)) (node (lf 18144022470681) (lf 46734143692805) (lf 132506789159081) (lf 116559507521576))) (node (node (node (lf 1237127) (lf 13422362691) (lf 1237127) (lf 1237127)) (lf 101716168335497) (lf 8855378520966094717072) (lf 138553767657652)) (node (node (lf 46731190509587) (lf 139654889193596) (lf 46731190509587) (lf 46731190509587)) (lf 3691405347) (lf 68725718605909) (lf 3277079)) (node (lf 7969822190145161576596) (lf 12752216218) (lf 59930162520101) (lf 16912539772)) (node (lf 1335331) (lf 8412634141899923931268) (lf 62129722662989) (lf 1695916))) (node (node (node (lf 110512261111941) (lf 13422420040) (lf 110512261111941) (lf 110512261111941)) (lf 129205167038635) (lf 990910679573102740) (lf 16980484317)) (node (lf 117108525670547) (lf 4353710855362368127014) (lf 139103322218709) (lf 3195211)) (node (lf 981886983952629915) (lf 35738356244535) (lf 130857454854310) (lf 126454038577176)) (node (lf 10773348921001831055364) (lf 128107668906183) (lf 139104127393965) (lf 13893009460)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 7315628109) (lf 62129856946257)) (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 53332287332425) (lf 8389533761)) (node (lf 87421443301523) (lf 31339772715033) (lf 140202833862871) (lf 10470088732)) (node (lf 6375858207) (lf 35738356162593) (lf 7584161865) (lf 131951865233436))) (node (node (node (lf 11074117765) (lf 1597504) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 1827023) (lf 1007715)) (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 132503030849709) (lf 123709622493337) (lf 3350935)) (node (lf 3246879176145877778452) (lf 101716973658265) (lf 8302034753247350751392) (lf 1105999)) (node (lf 35736342700049) (lf 55531042021381) (lf 7449976939) (lf 126455112319016))) (node (node (node (lf 22541666164741) (lf 14228676692) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123428) (lf 5704933395) (lf 974903)) (node (lf 29138736029701) (lf 33538661720085) (lf 53332555767837) (lf 3211559)) (node (lf 1269787) (lf 35738222026805) (lf 468429893160960036) (lf 92369177608216)) (node (lf 11476967587) (lf 98530627489893313900199942) (lf 139104396091627) (lf 15302230116))) (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 97318390292645) (lf 4353827965996922093590) (lf 140203773386943)) (node (lf 99516071190661) (lf 105015777091751) (lf 139103322218653) (lf 3244369)) (node (lf 51131384569877) (lf 69823216672815) (lf 130857387475110) (lf 92369446043676)) (node (lf 125905424130211) (lf 8560262138234951729288) (lf 62129856929895) (lf 125356405981236)))) (node (node (node (node (lf 1597603) (lf 13087752250) (lf 1597603) (lf 1597603)) (lf 88859811084653856798556166) (lf 14832738501) (lf 132507192074417)) (node (node (lf 1187857) (lf 126458065109076) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 48933972287513) (lf 794689)) (node (lf 118208171548823) (lf 35737953542169) (lf 140202699579551) (lf 12080021511)) (node (lf 14966595743) (lf 565315) (lf 132506789404901) (lf 98967321215016))) (node (node (node (lf 13221798021) (lf 14227767360) (lf 13221798021) (lf 13221798021)) (lf 3837174995301750325284) (lf 132506252353741) (lf 679987)) (node (node (lf 3025491222364862709779) (lf 131956697071716) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833297) (lf 977398781112287384) (lf 3211535)) (node (lf 119307280507029) (lf 101716906541208) (lf 1013430876934635680) (lf 14362402902)) (node (lf 88521357631641) (lf 117111747322053) (lf 16040960235) (lf 12081004596))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 8560118009301034107016) (lf 46734814781461) (lf 974937)) (node (lf 46731190509573) (lf 270245118056103956) (lf 105181121531399715726917660) (lf 3309885)) (node (lf 102815008792731) (lf 68723570860085) (lf 1062977070777794724) (lf 10201071640)) (node (lf 29139809902627) (lf 8486430125394151096454) (lf 139104396091621) (lf 17047060606))) (node (node (node (lf 95117487743109) (lf 138551887888456) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693907620) (lf 999917878962077846) (lf 140203706269886)) (node (lf 117108525670533) (lf 104465954168998) (lf 139103053652125) (lf 3318163)) (node (lf 121506840682651) (lf 105015911309471) (lf 57731273498697) (lf 102265050841116)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 140203907735787) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 117660227125306) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 14832738445) (lf 1085498367919587504)) (node (node (lf 5436219409) (lf 123159664394326) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 5973286937) (lf 3195139)) (node (lf 118209782210711) (lf 3825639449) (lf 1843297) (lf 12483354682)) (node (lf 12819095703) (lf 1614019) (lf 128108608430249) (lf 13087604776))) (node (node (node (lf 188423) (lf 15435874368) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 123709085524113) (lf 2072757)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 14967070875) (lf 3326223)) (node (lf 119307280490633) (lf 4501284810151336230938) (lf 7181492323) (lf 15436144742)) (node (lf 123705863938201) (lf 117111747289221) (lf 1941613) (lf 1409091))) (node (node (node (lf 79791760605864921497911300) (lf 16912449603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 96218878664867) (lf 396363501956268052) (lf 2072701)) (node (lf 86321931657363) (lf 1499191) (lf 139103053766869) (lf 3342661)) (node (lf 102815008776339) (lf 68723839311901) (lf 4353900032388126785574) (lf 116558433779736)) (node (lf 55528894308389) (lf 3837319128084159971396) (lf 139104396091565) (lf 12080144436))) (node (node (node (lf 95118293049477) (lf 14362001487) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693858444) (lf 1777753) (lf 8523849793)) (node (lf 47830433718291) (lf 1515577) (lf 9298154428528259072156) (lf 3285391)) (node (lf 990879889489084556) (lf 140200551833775) (lf 7047274569) (lf 109961632350236)) (node (lf 125905424130181) (lf 1925325) (lf 140203907735727) (lf 109963377180726))))) (node (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 1053962173398220994) (lf 9372026984762097385646)) (node (node (lf 1187975) (lf 16912449615) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 5973401673) (lf 1024113)) (node (lf 47832447049751) (lf 35737953558569) (lf 123710025195735) (lf 3219847)) (node (lf 2080595991) (lf 35738356260913) (lf 7047258185) (lf 123155772080156))) (node (node (node (lf 10000343173) (lf 138550948364346) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 909391) (lf 974947)) (node (node (lf 14026940553) (lf 139652339056726) (lf 14026940553) (lf 14026940553)) (lf 62125695639569) (lf 123709622509721) (lf 3285391)) (node (lf 18143619768341) (lf 101717107974313) (lf 123709890961569) (lf 13422362631)) (node (lf 35736342749209) (lf 55530236715013) (lf 1080992019110461640) (lf 117659019165736))) (node (node (node (lf 1368199) (lf 13423370312) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 8855446076609906966672) (lf 1040503)) (node (lf 46732801122323) (lf 3691405331) (lf 51133398294557) (lf 3244321)) (node (lf 7969822186296669536392) (lf 104466155389082) (lf 59930162274341) (lf 17046683655)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 68726792429645) (lf 14228488276))) (node (node (node (lf 92919001391241) (lf 13893173320) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022243) (lf 1761367) (lf 16980476124)) (node (lf 86321931657349) (lf 4353710855362368126998) (lf 123709890928797) (lf 3244363)) (node (lf 981886983952621714) (lf 35738356211759) (lf 1071984270166769830) (lf 131951596797976)) (node (lf 10773348927598900822020) (lf 8560262142083443769540) (lf 9298240007368016167116) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 14832771277) (lf 132507192107241)) (node (node (lf 1433735) (lf 117661971955796) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 6510288981) (lf 8389402689)) (node (lf 100615582834835) (lf 3825655849) (lf 140202833862815) (lf 11275395112)) (node (lf 10805829787) (lf 4362592289) (lf 7584161833) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 13422362688) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 1958095) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 119311307448473) (lf 3211529)) (node (lf 3246879172297385738248) (lf 101717040857256) (lf 1013431976714764448) (lf 1695879)) (node (lf 53328528744465) (lf 97926090784102505085681668) (lf 8255283307) (lf 131952670539816))) (node (node (node (lf 40133852209157) (lf 14362001475) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 6107619411) (lf 7986798679)) (node (lf 46730922074117) (lf 270246767524986916) (lf 68725718556749) (lf 3162411)) (node (lf 32437673631771) (lf 35738222026781) (lf 486445941139210276) (lf 11543969816)) (node (lf 11476983971) (lf 98531217785703672605851654) (lf 132507057873069) (lf 15436447846))) (node (node (node (lf 7379382255801213173892) (lf 125357748158536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130303739125925) (lf 4353854988144777674774) (lf 17114710238)) (node (lf 117108257235077) (lf 105015777091735) (lf 139103053717709) (lf 3277149)) (node (lf 3394471143134332141588) (lf 69823216672799) (lf 1908841) (lf 11544002588)) (node (lf 99517413499043) (lf 8560262142083443769480) (lf 62129856897071) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 109963645616186) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 15906480325) (lf 132507057856721)) (node (node (lf 3288473609) (lf 131955623329876) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 5973385241) (lf 7584096321)) (node (lf 118209782161559) (lf 4362543157) (lf 8265145767599913156766) (lf 12080701492)) (node (lf 10671579287) (lf 581699) (lf 128108608659625) (lf 100066832859176))) (node (node (node (lf 7231862348606289805445) (lf 14362001472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3837174991453258285064) (lf 123709085556881) (lf 549504032302579762)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 6376104027) (lf 3244303)) (node (lf 88520954929289) (lf 1531963) (lf 6913040483) (lf 15033171975)) (node (lf 123705863954589) (lf 125908377215173) (lf 15906726059) (lf 12215222326))) (node (node (node (lf 40134926082057) (lf 15302418532) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 51132995510293) (lf 8389615675)) (node (lf 46732801187861) (lf 270246767524872212) (lf 123709890978005) (lf 3277119)) (node (lf 120407194837147) (lf 68723570860061) (lf 1892455) (lf 13087473688)) (node (lf 55528088969251) (lf 8486466157489704943750) (lf 132507057823949) (lf 100067638165556))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 8707655931444491223180) (lf 122060287959190) (lf 140203706269886)) (node (lf 7822230218758660702340) (lf 104465954168982) (lf 9298167940976811344076) (lf 3342687)) (node (lf 121506572230805) (lf 140200551866551) (lf 57731273498665) (lf 10469507100)) (node (lf 125905692598437) (lf 1695949) (lf 132507192090799) (lf 102266795671606)))) (node (node (node (node (lf 4630585349) (lf 123157785346106) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 8707854109071898083468) (lf 1085498367919390896)) (node (node (lf 10805715085) (lf 125358687682646) (lf 10805715085) (lf 10805715085)) (lf 8781505959783715651750) (lf 123709622509781) (lf 3219847)) (node (lf 6715326495144419672198) (lf 35737953443865) (lf 123710025212121) (lf 524295)) (node (lf 14966841503) (lf 1630403) (lf 132506789388489) (lf 109962437656616))) (node (node (node (lf 319495) (lf 16107044928) (lf 319495) (lf 319495)) (lf 128104447402149) (lf 132505178546321) (lf 1876181)) (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 122060556427418) (lf 3178773)) (node (lf 119309428007061) (lf 4501284809600976371738) (lf 6913024035) (lf 16107044871)) (node (lf 123705863938193) (lf 125908377182341) (lf 62129722712165) (lf 1597612))) (node (node (node (lf 84122371432581) (lf 16913031292) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 414379549934518292) (lf 68727732019293)) (node (lf 99516071190675) (lf 30239992635415) (lf 121510733455517) (lf 3211591)) (node (lf 120407194820755) (lf 68723570810909) (lf 4353927054535982366758) (lf 117657945423896)) (node (lf 55528088969221) (lf 3837319124235667931144) (lf 132507057627309) (lf 13087703092))) (node (node (node (lf 112711552966797) (lf 15033172047) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 48934106603593) (lf 1040497)) (node (lf 30238650343447) (lf 35737953558581) (lf 9298167940976408625308) (lf 3309935)) (node (lf 990878240020267148) (lf 140200551833759) (lf 7047274537) (lf 10469629980)) (node (lf 99517413499013) (lf 1794255) (lf 140203773485287) (lf 12214460470))))) (node (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 1302673) (lf 16913129596) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 48934106505241) (lf 1024097)) (node (lf 84022336846697872777953286) (lf 35737953558553) (lf 140202833862875) (lf 10201653272)) (node (lf 4228112407) (lf 35738356260897) (lf 7047258153) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 139650460008506) (lf 11074084997) (lf 11074084997)) (lf 8486322024707362447494) (lf 1712335) (lf 974931)) (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (lf 11216124835161333678096) (lf 119311441666201) (lf 3293443)) (node (lf 13745439023113) (lf 101717107974297) (lf 123709622460577) (lf 13422878792)) (node (lf 35736342732825) (lf 55531042086981) (lf 1049465172316979368) (lf 123156577386536))) (node (node (node (lf 1630343) (lf 647235) (lf 1630343) (lf 1630343)) (lf 128104447402121) (lf 5839167571) (lf 974951)) (node (lf 29139004497941) (lf 3959840803) (lf 53332555767885) (lf 3178789)) (node (lf 7969822190145161576584) (lf 12550750362) (lf 486445941139456068) (lf 17046757502)) (node (lf 3615787041520735256611) (lf 1630279) (lf 13429788193594314408012) (lf 14362706006))) (node (node (node (lf 110511187435657) (lf 116561655005256) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438178) (lf 4353854988144777773126) (lf 2089087)) (node (lf 99516339658901) (lf 4353683833214512447510) (lf 139103322218701) (lf 3260747)) (node (lf 1286173) (lf 35738356211743) (lf 127558852591782) (lf 138548666662936)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 8855504637150434525356) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 15906513101) (lf 132507192107217)) (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 53332287332377) (lf 925793)) (node (lf 118207768879251) (lf 3825655833) (lf 140202699612375) (lf 1409031)) (node (lf 10805829783) (lf 4362477601) (lf 62129453998121) (lf 139648446742556))) (node (node (node (lf 11074183301) (lf 647232) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 101553901350691461298487312) (lf 811091)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 123709622395033) (lf 3227913)) (node (lf 3246879176145877778440) (lf 101717040857240) (lf 1013431976714698912) (lf 14228185172)) (node (lf 53330676293657) (lf 97926681079912863791333380) (lf 7449960547) (lf 138549740404776))) (node (node (node (lf 40134925950981) (lf 14362894422) (lf 40134925950981) (lf 40134925950981)) (lf 8560118005452542083208) (lf 5839151123) (lf 7986798647)) (node (lf 46732801155093) (lf 270246767524986900) (lf 51132995575837) (lf 3195179)) (node (lf 50031738724379) (lf 68723839311931) (lf 15906676933) (lf 98966247473176)) (node (lf 93469629776035) (lf 127008023060679) (lf 130307900350637) (lf 16107536496))) (node (node (node (lf 7379454313395251101828) (lf 126457259802696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130303739076749) (lf 122610110881991) (lf 17114710206)) (node (lf 117110136316053) (lf 105015642742935) (lf 121510330736797) (lf 3211615)) (node (lf 88521223397525) (lf 96114251522628260181950494) (lf 62129454243941) (lf 98966515908636)) (node (lf 125905692565667) (lf 8560262142083443753096) (lf 110621361578709332567638062) (lf 131953475846196)))) (node (node (node (node (lf 1089541) (lf 13893058618) (lf 1089541) (lf 1089541)) (lf 100616656707747) (lf 13758931085) (lf 132507057660081)) (node (node (lf 5435957257) (lf 138552693194836) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 6510288969) (lf 3162371)) (node (lf 100615985488019) (lf 31339638497305) (lf 9371954918371161129118) (lf 12214255623)) (node (lf 12819095707) (lf 680003) (lf 132506789404873) (lf 102265856147496))) (node (node (node (lf 1105927) (lf 15033172032) (lf 1105927) (lf 1105927)) (lf 3837174995301750325256) (lf 132505178579089) (lf 2072805)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 14967087323) (lf 3260687)) (node (lf 88520954912905) (lf 67624059232299) (lf 7181475939) (lf 15033491552)) (node (lf 123705863954585) (lf 117111478853765) (lf 16040943787) (lf 12483657786))) (node (node (node (lf 79790579942186610048679940) (lf 15436636262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1342130966160039970) (lf 414379549934633028) (lf 8255266875)) (node (lf 46732801122309) (lf 12416622757) (lf 139103322218715) (lf 3350935)) (node (lf 102814874558611) (lf 35738221977629) (lf 4353927054535982596166) (lf 109961363914776)) (node (lf 55528894275619) (lf 1646665) (lf 132507057823917) (lf 102266661453876))) (node (node (node (lf 112710479126669) (lf 14227767375) (lf 112710479126669) (lf 112710479126669)) (lf 1062946280693907596) (lf 118761685827734) (lf 1040509)) (node (lf 1237015) (lf 101167352037526) (lf 8265136760400524181660) (lf 3178861)) (node (lf 720662262378037388) (lf 140200551866543) (lf 7584161895) (lf 10469531676)) (node (lf 99517145063557) (lf 1679555) (lf 140203907735783) (lf 12214337590)))) (node (node (node (node (lf 2483200005) (lf 125356808634426) (lf 2483200005) (lf 2483200005)) (lf 100617059360931) (lf 663631) (lf 1085498367650955440)) (node (node (lf 14026940557) (lf 126458199326806) (lf 14026940557) (lf 14026940557)) (lf 1450033) (lf 119311441764553) (lf 3227907)) (node (lf 7895918115861830975622) (lf 4362543145) (lf 123710025212113) (lf 1105984)) (node (lf 8191210140627843104918) (lf 1613893) (lf 132506789388457) (lf 11274936360))) (node (node (node (lf 581639) (lf 16912449600) (lf 581639) (lf 581639)) (lf 101716705222823) (lf 132506252353681) (lf 1876149)) (node (node (lf 46730922074131) (lf 138554572243056) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 1810525) (lf 3211543)) (node (lf 6789122479188201341064) (lf 105015911211163) (lf 1876069) (lf 16107233392)) (node (lf 123705863905425) (lf 8412670172896167502018) (lf 68726792478821) (lf 13423181896))) (node (node (node (lf 92918464454789) (lf 17046683715) (lf 92918464454789) (lf 92918464454789)) (lf 129204361732267) (lf 14564368581) (lf 68726792364093)) (node (lf 117108257235091) (lf 34638307581975) (lf 139103053766813) (lf 3342663)) (node (lf 120409073868947) (lf 11658900736126696767516) (lf 131407277777095) (lf 123155503644696)) (node (lf 55528894275589) (lf 3837319128084159971336) (lf 139104127590573) (lf 109963242962996))) (node (node (node (lf 918828892453707908) (lf 15301640271) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719403) (lf 5973401685) (lf 1040481)) (node (lf 47830836387863) (lf 31339772813353) (lf 1826911) (lf 3342703)) (node (lf 990879889489035404) (lf 860289795624386718) (lf 57731273269289) (lf 13892812828)) (node (lf 125905692565637) (lf 1794243) (lf 140203773485231) (lf 13893025846))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6c1e24a5986ba27fa52bc5970bee187a52ac44708fe035422c4a5383b625aa528c16709f5293e2f985cd0c3929361ae80d51301292e15c8303119129261e78470948f111c23f8456948b1a1c41b4a4383b60b42229c62f08a6152a520c685107928fe3ba8a3d86ba234251dc1f50aa5250617a82f30222250251cc10d027d28de30f8621083216cc202499b8c8a266a51ac0f708d128ce18183190f2915a602280470ad128c6325880891ef23dc2c8857b0f5528be1cd839d07c923de47b879c945b11fc418882b097e17cc20284e90eea03544de4a2b85de0922514c37b06fa0242513c149028e02ec08a8a25937a20d2511c43b0a61288623d847f106a287e285811508e9287608a8146943710b4213861e89fb111c23544f989fa0fe427c4a198c520b3a50bc043008e11e238dc71b012128562db8266942712444d34a1183ce09841384a0f84c2073a506c15702f1282e15a806904a12826226850108cd281e03a81b902fd281638186970001280e18187f694030e7c22b46af8e021aba09bc5f70ac101b60508025026e01b24ffc0d513bf277c16746e986b221021f9c6e907e527f615d834b059d27ee15c82e693f3031c1a882ce93ef0d64166491d85ee0bd414b891c93eb0c6c067813093e7111c23e89f18742116a4f7c06b07d527b629d853d11ad1326264845893d718b422c49e981fa03e447449e785720b42432c35310c9279618982d493c70e844d649e185a2277e319845893bb080c11b49db8202194417249d98792156a4ebc31310811ace359808293ab14d42ab49d385760c6c16749d183b625b24e7c19902c9273603e8278938b082c4e249cb8bc619924e4c693115d271e2f1898c938b0b041b1864b05c5270e160836305c5270610e82f2937f1a4442049bd888e11624ddc11905ed203e325880e8dcb1b941f949b98d2223024dbc5bb136526d622e89b3897e19924d8c1d1134d26be2238456935b14d42a349ab822a11da4d4c0d5099626924d3c54b0c5e116a4d2c48b13470e8422e49a1822a0bd24cfc493133b0154098499b8c8e22f24ccc11506520bd24cbc07d02fd2656067845a9327033c16849918b4618824c7c315059d1b9e10b82f28d4b0fcc35286e6931b01f413d498b85220734134498980aa126c096498781ee04aa4c2c26304f123e60db88f89307045417b48e38c9e238a4c0c2b906060b3a4bfc03b007a0b9a4bec575041608ca4bdc20b0afe08d24bcc0cf05a91b5625c816086df020c1b786b70df61b524bbc1930d7b029c04840d98002036434b87030d7925d62f989738b961862282c50508e125c6283866c855b0ab404846e1873e246a34cc6990dc20fca4b7c115125125b615d834b059925ae29a854892d31c1434d45af87aa166c1e845ab8b5616bc2a34967888e11a204bc3dd012e0f6a4b2c0cf0926258e167863308b525862fd82ad0c3d257e4ad809112bb054c1b9834292b709744ad46e38dc60fca4adc371068125661bb83790121255e41c85d310792556285867092a7079c124495184c20d1a4a7c36106852536340878e92730d0c1a381911271252e154809092930dd417a494784360dc417849458d261a44455494386961eda4a0c21b012124fe1ac8766927b0d643e8493b856207d412949398526024249bc1eb049d24d61ab82d492670ac42ed8620926307c41588252925f0df417a492d843a093a495c5f70cdd24a61e78476924f085c17b49258a6a15c42a54923802a0e6c1ce83ea9243085c178491f851e24760c88090923711fc48cc44708b5245e1e78566922b1ee4158883c922712b406f81449223132c246845c8d9f1c14367484b90960052487c72f10f20242486c4390a6507de422872703ed204e409871b0029242e3ce886d0b3e21c2484c19902c1241e04183f30d661c14371490582960cea481c195016e0472480c197097923fe105855891fb13a426c840491f7122443448f9837e024247bc57d10dd23d60a9834291e7193c2ac863105cd1aee36f86ab81061aac35d48f180ea02b2114c1cd045123be15887be91db136429748e384160b8a470c39f08b51a7634e88db91a621ca464c1db0599219615d82ce839709ec13b81cb04d11a8621f852e8d3b19b42fd872710ca18e431b863b0ce2219c43687df11c21a743fd837506fa20b440a809105760d2c16682cf03a2238c0ed80d50f3a1efc3bd82b50d3f01d413d469d8ce218ec3ef88e10c6e21b433685f710de191c1b0863910ce1c9c432884507a617cc2fd860905721a7446d88688d3b0ae447085710c8e14d41b0865b10ca2114421872508fe111c17282e30c6a040c082820f041a1a742dd85ad0d3e0b4406a866511921dea34fc1df0a8a000422b869708161a6437b85c68d3b1c9c432886310861c942a4854703be0e9c000869b0d3e1a7435086b30dca020c049809106f2205432b865907e523ae2cf82b504a6029431048e98002020c34d87050d65239e15d82b9102a0dd43fd48e580021a8434f48e38bb61efa470c3151059237e15d82cc91bb0ae416748db88f203dc17248d985720c0c16848d780020fcc34f87010dc9235621f82b50c3d234e344882c91a3035416748cf867e09da466c1bd036a02420fbc1e903ee0052465c599043a0942200c4010029232626f84f30809231e10785ed0ab1231638c83090e3d) (q (ReplayFast.packedGroup 6 0x29ba56ac1d50a912b4e0ed88d895a31a942694acf8466006c11b4acd80aa08d2376c5df11651b4e00086d28d4b1164203845a89a71a9437684d295970e5c1c9845a9593112425a8458958f1ac435986d90d36112c22c845b080e0eba560c2c703aa14e422986348f431e845604ac583fa0b62561c0cf13f92b06004801300221b8a55fc0b501e92af62de85370a912aee22484c108b11ef600487bc9573080c07b82f8953b20c454e4a9580122a5255bc03b007204b254fc5350aea15223f1c7e3153d2ad607b812c956716cc3014ab1835e069c3c247ff8ffe004c00480110e552abe1d0854a955b130426383f2955719b414d86709553193c10585750a6a156a54bc009152d2a9e2ed8664954b16ec33241ad80a206b4098458f80aa163c11c40b3889603e40594aa38f861f3c2ec8a9980122a62550c44b08b12a7e009801100121c8a54ec0130022002439343398cae0ce254dc17f02f603840b24a998022004c36b4a97802600444094a958026004438047bd80261ef2549c77906c213fc3384a2f8bfa158247dc8a70b0e1e9a090c195016e0482430c07504e104e612681390495214645381d710a221f439a88e890bb10fc2994859887e188242bc5fd0b7117961de80330bca09ea42aca7b0021214e42988fb0ead214e242849b0eb90d261ba8348909f0dd41a0484b80be02b2424c5370c69211629c863490571dac0ed87868ff30ae4172415f82be0ffa3eec87904c2098c00487bd80221c2a0f1ca0511ca1b1c37285c503c51e6e13b82710b9a175c009800904011de632889ee802b1cfc00a47558e6e20aa397c7430ff11cb638387548e571c643ee47278e3e1ef2391c7150f351c2e397884a8e0b1ccc3bc47038e761c12380c70b0e051bee39c87008de71d1c37d46e38e1a1bca36bc7110dc516be39386d6885310a42d744058e5a1012366c72b0d990e76023839c8453011411443d588520f521e8c42907a10f4e21483d2879b10841e643cb88420f2a1e6c39507990f2e1ca83ca880b1c8c202401380261012004c009080900460088404802b216400a482b90a600523fcc85d00291d563aa80148fbb1fe400a47bd905600523cdc7dd00291de642780148e0b215c00a47038ef20052380c85500291bee43080148de71e6c00a46e38f7a005236bc84500291b36424801487ff0ffc00a439d873a00521fbc3f700290e6e1cd80148d531b5c35440838de6020a000c6f300011a8e37d86a28d831c0436046b98e0a1b8a34dc7050d351ac638186b08d6b1c0c36640838d72020a358c6b101051a9e35a808280031a9c00046a38d460002354c6a90001250619489409437286c51749e9807627a24f6c39913d92a4623f89bc93130c8c4c449ef890227ba4fac49513e9231e32788c69417168c50549858ba226124b5c57112d516be1ce85ae951f0c544b6493b8b3e24ea10ac03d0429084601e8210820f00ec0834213807a084a2f7c4250bdd0ebe1c983ae8a07108c28143b187260ec21d6c3930759016e01c805a80b300e402c40578072015a1e6c03f07990f2e01f83ca885f107c2174109807604224bbc3750ce9110e215897687830e6c1e0406f808201ba213c427088511062138440888b109c222411f8086047a090c04302410476021811c84530a441144227808a089a112c0450449180e21686028447011411145178856145a1dfc39b077d0f0e1cd83c28c0b10b430245198856146228ac42b0a290f561ce83d487a30e741e84607885a181a1e9c39d07a5285614a8a1480db010403649038086240a546c5350ab12a2e1e7856093df111c080846892d30f3c4f746b78d6e020a35fc00112d21afa468c2b911a129662688a5895130afc15e81d911c92a1e22586348d371a6c0004a8580be0922541c20b04692416482817895030e842a6491f814e247a53ec6310a9129d608c82f48d2f00040f186970e061b1a537c54914d718c41684a3f855e0242516c2b305560242513c2610681042e08580b891e3019c4784a25887614aa1fac3f50f71274e24a8a6e91fb010c02282f889f31a1453543f58cee210452088fd07ea196c22889d309f128862fd861c93a719c43378955096e28b441a43f591fa1dd406a835d0cb611441fa84f9147e2a0440882bb13a61d4c5128a210f320c6451e4a258e3e23e41bd8a749443196c47e871f08a20fd451f8a7d1502022404383810cb6114447e84f9147e288403283290eea035425f8a27094a2892540ca3f06ea29d253fc11508e529e6021804505e11c6e40b871a94d719dc46048fd948a20c441588fd14d61a1453c883c94d729ac53f82b3148129fe38f8831147e29f65148a7494d7290451f8a45106220ac47e8a6b14f129ee131834094f319dc4208a778be619ba535ca41106220ac47e871f14d629d633b884094d729ac5144a73819e0b3a538c5fb0cdd29be06789e094db076c4594a3f947e1ee2535c43f149d29a60678980947f19dc3428a450fee210418182b9147e20f438f8831105623f42f98a6905660aac048850d0cd929a62f98a4f0a3e19b251dc45308ad13ee2eb8a3a87fb0d8417243f587ea0ff427d4a6781ee050a35bc6fb0d6d29962dd827a901f19144074a6383b61f2a530c2b911c5297e324864b100523c621e88f094bb0ae41714a5b80ea05da51bc5dd0c3928be5178a36878b) (ReplayFast.packedGroup 6 0x9dc2ee879a8b0717840094579851e0e0a2b7c56f0b0622c42bc88b28b0715d42c188b88adf1ea43d6856f0f5519a62bf820b0792194424288e30ab61574317866908cd2f260ac89508a8b033c586854505a12a860668af0817f02fc55042158d361b2c10a4bbd977a20325e3c61f081e186a2dec585074212442de4bc582b205ea5e1c5cb0cc91bf603d827a8107020c37e4bc184ba09c25dfc15906852ef634388049777172c3ff45c98baa17244434bb98a1612942964bb783da07f43974a0f83ce283a5dac2ff0572193c10582e6971717ec30d4b878bba17344434b4b82b205f22f8c2630b9a17c42dc4b3d82b212f258cc5db0fa517961dd85e493f30c6c4fc4ac386262b0a059c0bf01652b1e5658ac68bcb00b42f249c5860a2712180c3010ff1081e01e8206960b193c59e4a5380762c121d6c64d16310e4e2bc8a5284d30e4c1d64007800e09a248ecb95123925be253896e952b165454a4b2f88fa2cba542c5dd169527e615d89f881670b1405949e3855e2a122b9c57313c52b7e2d08b8a95b716845c34a9988fe2b7a54bc5d115b51f0e3e18a98902f205c54b4429808e10a21eac04707a90f4e02383d284d7222c004826a976707341124bb1854608ca5d7c25d06812abe29a8573155d2eb61318346975713542708012874b0e940ef854a8deb1bd4281426b9116004c00886f282e71744332402780e60014019802704d609b41a180ad083a05cc0b04b19963211aa5d3c21d174d2a160f98a8487c711e41f184749753087448bc59b122d2e9e2ca85668a8b075c2a243d1808e0f421b8c21b06e20bca5d2c4f30cc92e8e08c84789743055c0be49d98ae614d44ec4b9f85ee066c1794b9d86ea19ba27bc3fb09ed2e6e26c84bc973301c40bb4b978cde19b40ce8514972b010c02282f6972706541a44b9184360dec1794b8f855e017c5c6c1f304a52bee57d846a8cab19543304b8b80c60ee41f44b89843a0bda0cac0b703292e1e0318b8583f6094a5c1c4150c4113de20184f69703285433a49d78a6a15bc2a4442d93ae1fca215c42d085619b25bfc06b04a52df60348252832b065408f4b7b8a0e19c25bcc5f10ad52dde11082f696eb050c012814696e70c4417f87f682db13440b64b2b8b122caa34ac68d0d2a22fa100c005001e0802051c24b0146093a51fc28f147d2dc61ae8357107d2a560fd81eb073a159a3bfc77f15291af60c686bc96df0a4c14b81ce96db0044009839d0e0a142c23c8471094a0472486c4a9121916f622d862f0a8d15162a285bd0892116a5aecb5d10212dae09982f68dcb14dc3724b5f821a244a59bc115094211da509c303166d1b661d08a12875b281436c83ac96bb0c541ab8b5d16be206406a8b67103a1a24348882510462dac21c85a312661eda5b5c79703b60b525b4c98705f12d9e1ab8315091a132c4ff492d865224b25b2c3cf16012d8e1948111028d2d8619488ca831f05240c7814496bb20545ae881916bf1a2431c882496bb0d5c18a80d516b70e842488962850b0a14140855896b31924325881b0fea08745abc32913052d56349881c96a70b34318854a96a3075c4724b4f81aa27ca5a6c3c716392d2640b84df16912d2e158898c969313cc54b4b47834204aa5a2c593026d2d0e285866c968317dc336819d0cdd2cfe0aa84bc967b238c10586310ab12cee1e484669673115c316866092cb0e844b24b3785720b3259ac2b10c3523a615c89da8ddf1bbc2814207840e08144744b338c62156a598c63308d516fe2df81d511ad2cbe327810115ef0f2427e430b86162bdc0974afd89fe2bf2596ca7d0599294e2e08a5296570e842c74b2981520f9a593c58303b608ca592c0bb05a92a2616a8a89059d09a60f9807b04f609c42da8268964702c40834b218742207a209c41307892c7e1e4855c963b111c2334b1b81ee11ca58cc62f0aad2a7e0ed8a9e962f0ae45394b158792155a369c6a90db50d7e369835e94d70a6c301458f819e29aa18ec31d0546163a57ecafd0cd92c4e17382e30d46061c361810896230d641a787d6961f1a6c36e83ca84cf0a441334b0d83be0b42585cb09144e1cba584c1570685099e0e68266855b0ad41564a6b862e076c53581db0a951aee2ac855704121aec1e54b07864e0bda582c0ff01f623a2581c2c3058a1a6a51bc2b3086e28da580c50b08e129de1ba8a7695ff17fc3374afd8bd2155a48cc5470c5e115a264c77101e21caa0d1c481123105b624089bc829b05340d1816c891f123c264433186620b62422c2c710890ebe36d83ae830726240c1899e95f718bc2ad4af98be619b2372c6e50a72239257bc2df046d2bd60a5817895e708842b14af1875607744d34aef84be16e2576c34f06a61f62575c2c111c52b5604c8130956f112422b497f8936219a1cbc05507bd0cf61cb839308ad06160c3818506791c5e4bf8716920f14e456a48e1956e2b2c48346d181762382153c6d1054d2ba631686570cb21a941f94ae78c7e22d2572c239038a08da2e1c1a9025516f62e185bd0a8a0fcc354844b017e116a443c88700260024008872e95c722443f2887983b62a3a3dec8790f792b86219852e95472a8c56dc5db0bc6220e44180130012004400a4ad995b61992376cad90bb61bb256fc64912cd2b7621c852e95b7176c3d94ad98f9e174c3e54ad783b6))) (q (ReplayFast.packedGroup 6 0x22ea50cc6470c9211443d580cf0c96202c4aa8375104625ce1a58a188f5730445f343178b1e3014348864712e62bcc18b88bb117e165c1e78136862f3014251858f0a1615a406786470c5219b418b84390bee14a427582cf06ae1e2218bc2c90ad21a4406787ab062d2bce31b88bb181622fa4b9c6490c8e228c52f889f1142165c2fb843915e625cc3368c0f0a0e176400880090e0915a63448568921b232444845698d22192c3248647180a163c6068569121a22ec45188bf14af17dc5a1490d8c8e2434324863917cd15a632486470ad2225c45d88a309522d922b4c6470ad22436285866d0c72304a2b4c6490c8e223452f889f114212a42718597125610e42fb890d06f6295c2948569088530366068c110a1618dc44b880d117622fc24e85930bee11d433982ef0ac5304e44985f7112930461e8889f168a2282606c63d181a224a607c5f70b2e1862602c629180a303c4478837019e30444568359059d304644780cf0f4e18dc52188a6981f3014313869310661e640678c0f091f123c41f4c0f819e18dc5218838981b223444a8c0b879e2d12604c6890f5d301e2cb8136980b18e460188ad0d1220da601c69318031a1c41f4bfb802616ba5f2c7990d261e9a2c7c6450c521ec44e4858f180222645fd80cf0c6e2f922c7c645108218a46008899019e163c5f2c6e9059d163e3228649114a128c4cd83cf0d2223045f28637073e22dc2c3858e98031914420863917ff1a2446149c98c8a272442040478086011c23b4513945219c4337851317fb17ec0484bfb90ea1ec445b8b2b11312fe644784eb0f012fde45784eb0f1d2fd62fb856297e722ec327880c97e3124c5f04a6394c61e42215ca73112d0e4e215839284df10ac1374b6f88562dba5e5c42b17951e6e215879a975710ac5d549518856254235ec42b0d792db62158b6c855b10ac156400988560022008c42b002121562158854802710ac009491f8856247a514c42b145125662158958928310ac4a04a2d885628b248ec42b123923e621588f8927310ac49c495f8856257a048c42b0121233621588cc97df22ec1ac883a941f283c4064bed8fee193c41d416582ee05fc25c8164927b24f43dc4beb96e21e341ac87748dd31ba44614029873e118a012c1f3049a00a40128462948718a45214be989b22cf218bc3170c520b425f3c869111a2cac44e48b191622cac4374be391662f8c4384be58b2e10e41f24be396562252276c8970f1a13bc26e888689b713c426d84ed0efd2f861d0899497bf03544fe4bdd861e276a364c6a90dbd078608083008003000436481e097b712fc4ff4bd9818a0b3a5ebc539038d2f260e6822294c303dc2364831821a0bda215c42b1061252e275866488571a0421546af818e0b5202cc0590d5e1a9a445c20b05c11bf60f986fc885710ac445467b83b60bfc11a467985fe2982302c0b105cd160e16280f905cd15e625f85288adf0ae417e82cc87272e7c1b8809084df0034130826f12a20e4c2b7834106f215e45eb8bd28adf2dbc130826f12a20e4c33c856f0fb219ec3f9456f83da15bc13c4579945a177413b456f8bba2f4a1c9c951001a2f24130826f0b06004c513834702a62f6413c82770b7207440f6829f145a0a3c4a5856f0c0a213c18285790d160e4a2bcc8b9101625f4459456f97b209841a381530ade15e24a5c261068e054c1378bd904f207b44a58b6f0f252f665eb8bd91792004c2e6883c97b31a244a842e981ce0b62170c2e90c520b825b7c9510d122dbc41e8bd78d0a25425b7c2c916dd2dce1fa88328adf2f241308221039e07b413789510cb615bc2c186428af3098413782771792004c51388570af10c165b987d9060a1f5233cc68b0cf22102536c6310c4a0b8a19ec33d018a1a6a4a8cbc912a229b45eb868f0d222f2c33284eb106d29b645f8a970cca13ac4a2883c92a309bc1308bc912a209e40f68b6e92a32f2c5c346bf81ae031435f8b228adf2f24130826f0c8218e42b7821912a21e6c5368bd097af1a4441f4a6d84c209bc4a88bc90c8215bc10c879b17a92546513800d12a2065c5168a6d17ab1a245204bcd863e0c643ec4a6d801a289c4a88197145a18e45e84a3f8d121f62507c3590fed09be1378a26843308645074a118d121e622b7c56f144d252e0068a11055e252a4f2c68910711eb60ed89e48adf09bc0068951032e15bc51f8a108adf1904137863916de2f2413085830ade1eac3d686850f5d1eb63d686910fb11eb60ed8bcc8f571eb453687ee8adf1904137863916de2f2413085830f5615bc45f8bd38d1220f22b7cbc904c209bc2c1856f179b1a1445a456f801a2f24130826f0b0619044a88b6f0b7609dc0cb828f012202ac2b783610b821ebc41f87f111760c7c29a8a610a9620341cf884f0c0a16e400989d789de10723d5c63917a60dd45e687a90f5a275c3d54bcd979a1a241c9883c979b2f343d74bd389f222fc45a89d711752f363f88a3317992f4641f8bcf8d2222fa295c4e50a550e4e41d87d9072620e25e6c83f117e0a8c5e6458383de160c13c4bcd8f5e203445a897d11752dbe1308341068e065c137800d179228b45e6879a8b07173c2c1426f84c200345e4807d00ea004c4ac8347032e257c1c18b6f053609bc2dc4bcd84c200340f38861068e2dbc0cb80909797178c2e880128f37) (q (ReplayFast.packedGroup 6 0x209c43a87d311e2257a5fcc645108218dc5ff4bef8652087417849bf8c8a26fa0b2c07502c92e260ed842a966b166459a4b6d8a1e19b2595c0110e592c860dc809095eb002400880130df5215e131885695db00245b64abf89b2221a50cc3291431292608a84a5148b142c23a48f1856606e44784a318c3202ac30d4a2f862218a41664a19972a28a44a04937842e24da50bc1fb00e200d24e4c3610bd225fe27f8672927f01740a4462580ce1892487c067012118960dc81488ac70ca45c4452b80c22dd40a2891f005e0922215c6250855123e06d872688570e842c4854a835f24fc3a94063940e257a023c5e31749009618d8024805318e444c40258c5206bc012864708560094323864b1012018c4cd8be30a1600a424e8471008e11d41e9811b091e168c21c82ad0a52135450d448f804a191c31c88bb10761a2c45c442b94e6224a012c1af0c520094215864b14e62002215c0250c961fdc31c81198d122032012c1af0a56243c0128629023217dc247842a8233018c5a181188abf12544bf448f8c520b3c34280cf11290466324855e804b243c2958029043a06bc03186290ac6142c24e847508e2011c08c811b139217dc0128685091d009603180290c520b3c063878d004a1f424e4c029121e087429585631686018a247c2cf0f9e031c247878a8ac7192401488a3085217dc34288a0885315ac2148562938f135450c49b18c92265634488a292a716642fb8564921f14ac322868d97fe2102295c1af0c5214ac346836106fa0dd41bd863914e606bc031851b0c4618a44878819059e02ec0638bf90f020cec0de8af48abf18a42af468d8c92018c0d7862912aa18e42afca73111914ae32281af0c5218e45398898835f06bc2958647146114ae0d7899b17c6018c323883b069614ac41041af835e157c3258a0e8abf06bc40780630052048c3258a490fee142c1ab834b0cda1dc43da87f50bfa13ac4a585e3167a1ffa0d7c0630052191409181af0dd22924146852b86ea2552146c2c9051a2bb41ac8810851b0a3441f448f893a011c285849d08e2087423a81190236009433a837b14520bb446682af13c614ac1ce80a512a5009627286010abe024446682af0a560094052839d03ce09320d7c0630052191409182c9035e2924285863912aa19b41ba85fd0bee189c50b837b06ea123c51446279642179e1ab834b0ee5123e27588cd0cca18dc29784350156027c2f3817f02f6001c55f41af8a361d1c420835706961e3c5fb87d3104e08644af81bd055e01d40bd815902ae1bcc0f9884b130a10d413540638c96191c52289c9005218a403188a9111e033c1678805106e0d5c1ac834b0f0a22b43e4881d06ea2c2410c834314f623f40d7875480c7018c3148a73148a1a4c41940638c96191c4e4802900c620ec4048bef0d1a0d5c1a587890f9a20844a8837514f62c2447e83430e0606be4af815903e60abc4e3800880c7192c0148063141e08740d7428d869620920d7ca4500da033c3258a0f1392189c24780cf093206bc346834b16562092036c83306b2225a031c4990c9629144e4802902460b243138a4900c6265419787f70e3220041ab834b019e1dc43da87f50432256414687fb00da16545f8880680db1fec03a82af171e1cac0ab834704c62f9c31b8ba102f6201c0368585074226c4129428d8e32256415782190b360f3c0348a2f171e094c5f3828d0e552ea61a58812932b29144e4806306ea245c0148123149226545d48028922f20cc1a5881880c7192c522802902460b243138917065e1fdc38c880106ae0d2c3b887b50fea0864584872b0c6e018c4038bf10ff52f9e26f84f30ffd245e4e4812300522924522821d17ce245c4ca4b2190220d443ba49958c4e26544168bf10a0926560678029043a12644e48627035e0d2c31b812b01ee2d944ca8b21102929263248a4910692f9e419835706961e043e28819109e0864584834311fa1c2c0ac895f03e61f7415785e30d3d0a360ab834704da1992031c1f30b36018c5c78253049e0a3447a809097c7191c324889e948b2f8c5f38a4497eb17a45ce4be78d122f8e5f18639107d2f8e323894516d2192c5f1869310092f8e01489c9043a2eae2cc8bf4949319243238a5f113e0874524458b8b1622cc2c2887096d318e445d4b6586ea0be2595c37516d1162e2c5858110d9136e22884db09d929261a5881b06ea29241a14af384360242524c19505f12866270849d17560024008839d08e125ce25185308ca7002400880130e09163e008800900261d522b4c63711590f762c8858710d90d4e008801307350c5e008801300121c0a014c029062e1e8c0678c050b1e19243d2864b0f2a1e644aa837512e61e5a18bc0290f3218e460440298ca630142c7812305920ccc18b80291066033c1ee883f0ad220b432587f70c52262416780f706a6252440845698c9220d4251850b0c8e292441d43dd805220cc32488350a16191c41d866d0bfa0f744168b2b0a0b18dc41c43dd879e128c2828a9d09ce10c429440298c9220d42858647107612742388475078e0f3c07b882d00aa16444c480bb018e1dd4272802907b90c5e3148569062e0d6453948b18872303a3d5c4a314910c5e60285690d22114432486470b1e0c5c3d5850b14322f8c33685f711612866323864908a21eac50c863714ae) (ReplayFast.packedGroup 6 0x30e626783a708ad30de1e98a7f10d10e561ca83990aad11f6223847d167530d618a872298670c7c3a54c31882a00d20d5c1ab0d6530be1c3812a81e303c43c64c2d901a0c943d74c2b86421d9a568c5d70c4103c6078872e83970a540e549eb95a227aa614cb9f055a0922613c5d90cc930962f18a9c9847257c159869e930b09bc39b858f1832261403d8400978b137c5e24ac7874e117200dc01b019e076c028805503a62b1a5f0c633057a0afc5f0869b0d5a016a5ecc2bf17b130860f882d885d30cac0f882e893ab15c44ea4b0d81ae2c3260fc63b0fb12f061548bc098370d0460d8346983b0ee42a94c1b832e0582562c0eb158911ce08984729833055c5d680109637082c2be855d11e60f1c58d4c1784162a3260ac3c70ab530160ee8c04937f036c4df4c13805a0f0a608c31f061a1fda247c0e5091d26fe08789be8d931b241e6438383220e0a606c3a7148e102c2a64c098ba2004400485ae840f0b8c1728103040d30161d5854a97cf1f441a787b69227244c076839c97732ee441c492d843a165454a892c97cb168c5f2492380d60ca42d0893707da0fac1dc8923021a051c054891c97cb10f41f64bc7830e11a21c2c3850471296e0a98a5a94870d3452143b5876a16741f24bbd822a2eee0a2814301422472134c40904d12ee629a85710ab52ece0f3824917630aa4157809097530d341a5876e97131f9c1ab878296df000c03081b3055207cc5b6c21b04912d660728b5884231a6c365821096b3036c3aa41b380c20394590813f03660242590c065037204fa579c1b3164129e653c8af305e12d5e279858e968b0a445d94b2b8cee20fa083c6c3020d2c462658a5494b706cc0bb4a45948a28ba487c3c90ef50106020890e9493002c0ab8a5b0121291617c81cd0681290e31387d694771ecc1ab876c945f0be41a082910449287e06e80eb0e4d27de5ae881e934b0394391499b9336210433f883693371a4c34088ae928700ec01f84fd0e610dbe144836e920b0c5418f879290d71e4c1ac87ae8d17250c3d9464597521c8a312c3a114762692311cb11051a1fc22b3c21d0b32159a214c0db01ca1cba031c0db01ca1c12012c0250c8e192c0318be313361d8c4048429149222a2214c0630c8e05ce349883a80c7192c322886b00c6297c52b880b0c96018c34887f680c7018c10e817316ae1914435817314ae00943b280250d221d4a0b9c0630c8a19242148173114110a610e85f7085105ce324883502e61a2c45141738c92018c41a80250eba18941b0886b0c8a0dd45ac8173062a188c3148639111a0b3c05d80d50f0606ec275890480c721ac03186450c9200943a58a490f4926fe0ab80b890d7192c43589bf1779189601286490c4a1d724dfc0630c8a192c4358a5f0f2a20144df868f101526fe38c85f70b322d041568bc716da2eec30d486b804a21ac031864917f204542b18be490d71d7c34987528c4b192403187a5043a0ca43228bef0dce04343828a1913c61f1a237c00900262caa031c645004a018c312846f094a26fc3a9480f8d221d92237c80f0c4a018c0128753094e20b42508833106e1914347883d0bee19b42378b45171220e2407cc0b0c4a018c31b8693004a1d7c45384a1094e223c5c4886a8c4b018c32286490c8e009441a875d180a12ac257888d10d22e2444e8691182105ce324835906ae0d2c0b988a280c719143258649101e018c3128835143e1fda4d8c4330a511896325880f0c4a018c08c8645143e26c24a8c689179d1896031880f0c8a192c312850b0cda17f43008a450086045447c8bb909ae139c3ff4625901e018c31286490c6e28bc44e46258c8a192c1ab834b02e6142c33685fd0c02287c38c877117ce23e429641738c92297c3c187c7103613ac0b9837512962dec215c5e30ca5018e40783190c8a192c3248629181a018c41a87f7107204540ed842b059a1fdc5f5828d127a0dd45b788fd16123024393442b981a018c41c81db0c7220cc312842b1059189603188370c9220d432283cf180e1a3c41e40639816018c4fb8c0d101e0c6411586450c960b244a888070e320cb40ed8a43017603543b8896d08561fd43fd87b50c4a25641a0834304ba054c048495192a23052517c1db145d254608a86450cb60d2c5d886930f9220741ba895111fa2c24604875497630d5c18c822b0bce1e1c415837516ca161c495820317621e2a031cc0d101e19143258c1300c6305618c86290d262324453406386b20d5c0368a0f17d60a3449e874301d20dd453d84ed00c5304e3498639111d27de606880f06321914324862914be22740ed89f7111a290c05d80d50f060b344b683591036228c3e3837512a229ec47e834316121c14031815909e600224fbc1db0c920c643148c1313ee228a609c1db14be0c6432286490c520b341ab834b0f061f1c40d80e909e20dd447e8062981b303441b8c0f8c6e3002500c4bf1401303631b8c0b8d261a244564c0992be039402e81b9028130163248bf9906a1a4c44d480f804a19243ae87530c8a203c4dfc69114ae1d92478c6890ecd203e01286930ebd13e627c88c28c8b19145fc89bf1182191401287690c922294407811511e2158c3d848f18c8a210445b83150c52076c47886e9059923c632288b703b60c543a380250ed2203c31c8899148603543c78a8f0856)))) (q (q (ReplayFast.packedGroup 6 0x99e2ed8267109d062e402801b06c2202c49588090e321ff45498481004a111c0c58c630d0219bc50a85e9012618dc40385710a6a1564561836e848b0bd417c824506650e1e1f4852107d503e624a838d00362a4c067831305920d8409180f9070e0d2c5c487c7103609bc5848705025603dc428880314f627ac5df842a90a30d84584826f0e0a18dc44e80170006213443d8976870f03e400d8a93019e0c4c164836102460e1c4018bf90d2219bc5bd88a10be6194c2ec843310a12ec640587cf178e291454b8bb1068527ae5e382f516ca291411f86fc92ef0ae41b2831306c2253c1a0815304ba024404989e903ae0b4207cc69301f20d8400d89550e6e2a4c06783130592048c4a286710cde144c28785f30b1e176421b8851825603dc1b3c2f505f20ccc122823f0c4103e61b0801b12aa2a4c067880518ee0d941b389eb01f225dc1ab87850f92236439b83410686098c12e826102b2054c0ab858f01220fdc31b8093002e21424bbc38715251a7e1a18153068209740488bbf170e28b421b869e80371a2424a87431526009416483610246006c4bb878d18f22d9c22388ad12a219c43378b7b142a13fc2f98469110e03dc17a82f90666091462d826706823116561882492ef1a2400d84950e862a4c01282c906c211440918c79088e254460586710cde2dec27f85f308d2221c07b84e912ee30be19982f480372a4c06783130d12203415c801b17d60b3a4fac9551815006e344880d152627ac080801b181527ae24a80cf062630bc1c3c2b918e5006e344880d06c6209454982b906ce0d9424a88850e86033c1898361059e0e1c49e834106862c245138b0b11b227d4131825d02a627ac03d801b188a02443d78435886a0abc4254c77903a0d8c4024c2d86c62032549cc2d0c7631ec63b8c2d0c76192454987d50e2a1204223836102462dec338866f09fe11a407b86910fde28542f987e30bb20bd417c8333048a08fc42c4a93952631da14ac5b7052a180a616cc770d121fc4348848106c230b4324867109fe259a616c6890c7e22d445f8c8105b619241b080f705ea0be461682030b0e19bc2f485f7151a22ea640c689152620323bcc7790ce131fe34888a098fb1e3427488ac98f31a4c1b08689114625544564c7786c21a2463b8c7918f71a4c3f44c798d2618ec4564c7792aa31d6451863b0fcd31ce0678313059d316e21b82b318b508be11785588d3f009c34f4bfd88462ff2631c48108ca250a5e3cc55066625220c5c18b178d30f65df800892ef10cc33785fb0ce214344aa8a15119a01dc42e8977096530c646684e90d412ff62108b1d10f52856338866f0a1a2ff24bbc2ad187924263248b1c8e5712ec48444c9930e25220fec5e912ed070638c88cd099105c61a18c6308ca0654639416f868605c40b7815316122efc1a0872b144e098c12e89eb0e6e1d542c781c10d7a07f40508c310d3d27ae466800312aa1c12395c7c90f8e142c33a8295142a003446644c9900a13244f5872a98e70d043da8b650cde099e2db8266875303341d4477989fe1de212cc25917ad318e3e987c912aa1f1a624c3990a95310e6318822987b01a40564ba1864a30f22dfc4c30732152c2df854681c3002c0708ba118863122638c17d188605e2637c4eb18d20d2c5538822976309bc0a98157002a000c5d886fc98d331a43f74c6b86b631aa636c63b0fdd1c0e137870298d70d5c3f84ab78a8e102c22b44c389862ada49ac0d5126931a63b784eb15b1319e2d1861e98c71dcc2758c6298cb2f0c33285db15462efc3b64c63954e1eda630c3271341083617182e5041e08344f44c4d8f9a09bc60c8702920711e448184bc989701f4625486180ea31344304c5f8a76155a598c10116613176079817e98b717743104b319662276a351c0330735041e351810698b3176c4a5493f81da24fa277c4ef09ba306262bc57b0ae221b201fc03f007a156a2e2c5c50a8d315610e82f8860f0c1c6044c2989460f4a60bc04107cd304e31b8be58c761faa5f0c6270edd0ea61d4845c976703541ab88dc804f0fe40134b1b8c9e2c6a19ec0d70679189624586249503161454049d38636274a2bac64f0ae925a62cd8968972b10342078664807300e45f0401b8072006a103c651040d009e043802696370c3458d46e5972a30a2334c30d0cd10ba61ad82e887330e64372452b800614aa1c9cb95072506ce00181b28aeb15d460b4a17801a2eca02fc05f142d25a6253896883c319440f04301804a0c02511c1bf144511f6326847c979301a45f249d98c9a2762521c16714851fe601287f894bb009452e49a581ce26925c3c5db170d17262e985c8882f105c609429185222f22629c065049130fe15f82ce8237010c08d809096072c0c1724c09834e03240954a2f81ee13f24f5c7ff00f630fa174c34f0c462f9c17487728c5b18b44f549978f1a09bc53d80f1188a13a44cb41ab945e06541a141a5834a06aa5fdc01100122fea5e5c7bf179630224e5c4e71395314602e80ac989f2e8403e8c18989b0cfc0bb40f18f1a03840784c4b919a05ea624c157188205e2623c055046d31165df8886856f097415b4c4380ea24e2620c4d909d2306261fc4e902fd30f62d182ad16fa086c1254117822e054405c4b7d8b460ab45be809098770c243a849a581b62692511c4af1445) (q (ReplayFast.packedGroup 6 0x301c43940ff917618ec3f6401d841218242678649088e069424a805300361a0422881230ae214d40c58bfd12860dec1ba801d0192033408d863b0e2a1f6c3eb876f171213ac4668093070e13fc07f89668237033406481a50c92111c24a85710a6a062c1ba837b00a6250c5fe86890c12006c34084510246216c3a188250f1a2e24049811b07d603fe09280ff050a0e4208dc743119a2be41c38c31157d03fe29a85710c92111c07f8a530d561acc42286ff0cae196435c85ef074e15640e28924803b06942678649088e125410485710a6a062c1ba805312862ff4228812315962a4448d89f3097e0eac00e863b0e2a1f7c3eb8b89012615e40d0838f070e13fc3358967071a04a408d87928af32b2c29a8447003604ac1c880ff050a1aac5298ae91089007632484950ae2246c1d58a91097e27cc56581a5088e14d40c5837506f6014c5fe855507aa1a24349801b08a2048c3a1882510e62e24049801d0f1a18b44668845070e0fac3358a53071a0a143d783910252046a104c6890411133e029868918e90696029801b099e06942bc8691132915e6370801b00a6133c0d2857903c21c6434486a102460b2419780cf14e625e43d689f30fea239c0e8879506ee0de45be46e180a6297c2678689003606942bc81e10e321a8409182c9065e033c337892b142a17a440489f30ae214d43fd85590f5a080c50587948af3014c26781a5162e200a267c6930036133c170c63b18150696029868900b604be4a8863b10b1016e63a844714be125400d812300b618ec19787d502021de40d2812f0fd90696080871513b60b844458b2f0582080c3c987df0fae282c4ac405b888e297c24a880d02021de42bc80cd00b622ec097c5f707d619b202dc1010e86216c4428741092a006c4ed82e111162c0c59782c1041e1ab441281a512b2016c097457982021254228812313de13fc54884bf168e0e1a104cc1315ce1fc20c5c6710cde13fc2f484691572156208dcae5046e08245294053831625140c58053092a21644a8863713d6033c28589550cda17a414d8a9b09461eac23a86e1023610ec2bc89de953729cc3198bf111cd1b8600d8b1901ee010c0cd87f90122202404986e093d71a4445948598d221fba135c37515b9062e135869303161a2445680cf092a277c25f8aa70f910c1e048895914e109ae0c5805318f5062e344805308ca006c2858a57168619c458c85e90bf6066c07b80430122024c18387f904d6062c1ba86e115862082370c0cf004a12542b883950f5a29cc4bc812d03be00e20c5c5fb012212540c58c0913d509ae2858a57163203dc3388af9092a1a841ba8c450c6e302413546a1901a18dc4034307892a1fc4604876f119a13ac35040538c76254431d86890c7e22d40298c0b092a1d0c2858a5716862e2457c88bb0bd217ec21f86470a6a15c42ab83c708f203dc604878d037a30c455f852e84d72d0c2fd850b0f0e1ce4466851304d61a8426c8af480a7014c31d895080a718ec605863f0c76295c5a186e10bd21a244068bf3116a22ec24a85350ae20c1c02946e18a162d0c4aa85fb0d121e341b78743085a30c44ac44cf900a2a6c3f4416d819205b21f4c43d132108be2ed87c88347024451486010cdd007606486890036069c598801d097e068c21f88a308a2048c33683870a52183405084b30dc20fa20d1c50701f72e1c3e8401d887e1a244518649110a1d0424a80c9034e006c228812310b218742b685e90cd62a4425f84c5099e14a41c88c090262068c25980fb003a168c4f6822f0f5d2e265148a1496ab15cc4394b19963211e21f1c47907c60f4a598c29f07210c1e2ac82dd1811014e42d88850a16125406481a700360c1c07b805310e6128c23a40538c9612540294b19985211d2029c053026128962518a2495c323744024add95862d52316c6570cb218b2563cac318852a6e0f0889a9527131c56349eb962e1dc24cac80b03c22282481c29b06fd1fd615c82bb0fe9143e287890292ef1a4c3c249738ca22cc246ac19106fd2146348878a8ffb01a41f445038872142c4b9448189fe11f2216c50b08ca2fa44aa8b4301f30de407c405380a60134106405b8126016a070c15718820382215c1890a050fe61ba82f280ef0fe4274807715350fae27f8468871b168c46a438795ba12cc296436f92aa142c3a1866d053617cc1bf88cd032e09ac5cd888684d713a4570418b919a1a8426c8c3101f317cc576404793ea265200dc01b0d021a2446183610c761fcc07c835706961e3c3e9882714f62efc023826a81f3006c3408689118618ec34980f903150d263488c591181062e00d86810fe6125421686891186199425f89ff17ed03e63488b191181006e1c480f90902111c00d8a9306260094164836102462c5c3498691031619c433784ff08d203dc11f894502c2090e561882282c314345bd846508a22f1c4a48b65048a0f5445c83330486080c10d860307f616dc2d98349129605840028637078a22cc1c389d910e108fe2238025090219c427f846901ee0b240918267047e141c1b7423f82460b242238025090219c427f846901ee099c33785f3047e0dbe561881c847f0b2447e82f505f2091450a8333047e2a8c42c42678ce223f413384bb0685099e4a4833316ca08fc122866f0be6099c1b3836f172a163a1b7c8591429) (ReplayFast.packedGroup 6 0xd2618a89fc86630a9411b43258cde0a4c2dc43078bee2e72180c5d118490b862858af885870404244864b0b0e076c56980bd01960b9c102820b0d361b741e6846b0c5e1524134854a855b15fc623419992b20c1c338819906850a560808973075a2724236428586820a54337426b92e229ac5bd42678bd6317a122c2f3141628a2121c0cf018e20cc2788774847f1c9c0f687b8820711fc2238a9908ce040c364423986360b32104c217142d07e62cf8ad083c30e842458585134e031406b80470c4904a609487b883831a2454e41ab83561e64191875283570c8461941a583f2167c129416f837e266a0b0c649079215ec2ad414b83b608e2041c425010617ba094c6890fa1047e0b8893881f7175431040f989ba2d2a07ac07b006a1794131827081c308744a940b783d6092a03bc1c50d2d014e24e8b00803b1a4c03b400180a61a04000801d0fe61a4c3e983570f1e1ba403bc349115d016e0ef8b5080a700043408689006f18ec4614015864a3082000c321003a0054000805314862f8200dc511167d00063488053002a000400e801b0d2620741a587e880371a2c0b38c6e802b000400e801b06ea0d0c0298037002a2ac405b8a3a806f014c00d801d06ea23f4091805b147601dc3488036816f272c5bd867110aa1caa03bc95b06ea0d0c33884bb03321cac0488855016e091462d405b8d22006c1ba8bbf00a6000447e82db092a048c08d805b14f601dc55387ef1762033c4c34077897e13cc3f1888313a60744611405b977e059c3e78c650cde13cc2f987c28037006c00e801500a625dc1ab8c7a806f1fbc1ab878a80371a44000801d002a014c00d805b06ae00dc3b8405b803a000400a8a3b1396196c3f7805b15b211944aa8b4309ae03e201bc78b18d200dc18040538c76000200ac0010d261a4400a80531156176c55384f309be163c13185f30b71014e4a580e1152d00563e4894b01c2046a000c01d000200540298825069a1e32029c35b069e1dca00ac01d00022fac24a81230d121e340d380c90fa2005403b8691117e014c60540778fe20c94264401598161a440008689101a1e3424a8c090d1222fc07b8101002a228a029c375144e255433785f7035500de07b81010f06005652b803680030074000862317ce00543448743181625445c48087037a0acc21f8077149e221c28388ec808f131c26084551891005660580010d12209440682c100361a4400a8bdd114500561b788be8003302c00082c902460054199801d10d60d643a1893d019e011c1ba895b14f6257c4a48bbf06862c2c466800901ee0654274850b144a26244394047800200741ac87430036283c023895101f6078445140478002006c02340159816007400083590e8624f400a837512b629ec4af8bbf1616233400480750869005600e800106b224f406782c9003611440918a0f065e047c3a1895906f20ddc164812311d229744f388a3040607442858be913c6005402980f4823f000400e8a0f06b2006c08f404783c2011a08fc8e912aa228a000c001031503862838be88003302c0b38001023e03844ad837511fa2334344899681c303841378123047e0cc43448bb6823f146c340812302c204a2000c12304120384000832512920dd44ae89f5023d000610481f1048600041bb8379002a02ce3448742806f142c58c40158122233415788608003082412181f101c209bc115851b0c7e059c24a801b02460d0c1a08bbf0296097413181c1034a000c01b87210e861ce420284e900fa2a140bf8015034205bc2e08581016604045ee812b058629f40668000848709bc11fc1670d1203c2104c12302520c944a4837512ba2c24373811f0a160822094c129034908265c08340834b1a244a8805b01f627d20c5c6890fe105c60be809d02f1058616d837502e104be15682b10253002c001800d0dad046e54b8aa30b961f3a07dc95906ee142c618842c80a7055c6208b0918320ddc625401d86421a0400e80fb0c7618dc3f988b7019e1eb43d889b90d02007407d863b0fe61a4c4578637116e259402940fb8d0200745ff405390ea10e401cc5a312661f4a00ec32100a62514029801d034a00e41ba8ac30d22208a01cc1a5003a009401c805312a20b2424a86710cde1a4412184ff088e048c51a816080a7007434981a501f6014c454826b1255014e07d801d00a600e42238025034a12542b8853504d6062a07dc01d1586069400e805301f60dd416484510a7e190c3048b5d158d03ee00e82c908a2014c29f86430c1200e4349823f0349014e344869300a615a44534053803a0694029863701f60dd4561881e81f706943048039003a1a4c11f40538d1200740d2805306ea3112029c1a50d121d0c5c4843f003a0b2422886430072111c012849502462dec33885c909fe28d41b3403980a631fc0298689114618dc44e801d0d26226c39981a51712024c42680cf059212540918a7312f22b0c3d681df103600e41ba8ab504cd00760978693003a0b843f4401d8412133c3248447034a1254029801b08a2048c344801d01fe17dc336866f09fe0dec08d80c901f61c543f8876f171213ac466885d09662d3460340fb8bee19b428386490c761d0c5c4843f07d6049459880fb0c39046e2fb866d09fe192408d8b1d13e60f1c60387de823717dc33684ff0c9218ec58e89f3078e))) (q (ReplayFast.packedGroup 6 0x2420b2c165106d05c60b8870b02f10a161ba82848bfb0ca42dbc10d129106160c28b228b1f168c5bf4405931609d20b2c1650cb6302a13cc2630b9e09e20b2c8ad02ca18ec3f44387879e043a1adc3d30cd9099626e840482cb059431c88ac845f0e1c0218b3682cb22b4447883700021a0418a875f115e16dc3d3816504ca0d6c11782cf15c20aec194881d07f20dc45ce86e904390d6e45685b70f4e0594132888f106e00043af835706961e1440e87c904de2d641ad4265911e20dc000875f0cca12fc548889b0b1e0d5c1a58785103a09943e4458f911e20dc34088af00021d7c18a82cf05720aec402881d06ea2662132c26f09be13cc4df8265130905962db87a7111e20dc34088af00021d7c45680bb01aa1e142fe87c90cca137c279858f02ca2512132c1f30ea905962f98af904ca19bc2dc819d02ca0a4c1bf466387a613743ca45fd906e1cd4456435b915a17442f1858f0cc60d6a2dbc8ad111e16dc06b80d50f0a1ce440e8637111e20dc2fe8735845e25122fec8a703b608ac47d88370d0222bc000873510fa199426f84f30b1e1f242fe8a7b155e01641ba880484cb06642f981b90cde2e5c2dc89bf067e09945cc87548e7320dc18a863713a2229a2dbc8ad0ef2223c41b8681115e00043af8315115a23644fe8935100a20743c28375109e2e743e48bbf0b6e2d5c39c47958cde19b430d8a31033a1c64147871b06fd1e264d989e08ef3076c31b88a68ec70d843a3c0f70ff11d0e19486a0871b0ca410e838c8e7309bc5ac8a070e721c640a9834104ba024239fc1b305ff04440484165865210d45c88a190e76021c0b2405984160bfc15c802505ce19e40c3897d0cf60a0c04a8058823f003c130826f1835000e001811e8333000c0cc435b80060d6a1a9c00306a51cee0018af2848b000c12246a380061a8a34fc0030d3d068e00181a28e73000c638473780062e82399c00318451c8600189228a27000c28946bd80061af20afc00302bd0e6e001839a87ff000c1ff4401800610021fbc00307ed1c7e001891e8e37000c51447198006256238ac00312811c460018a2c8887000c221470d800623e2385c00312711c1e001895e8123000c04847038776275a2e1c0c70b851556344872f069300041a4443d8b4610f43fe43498c721c2a07fc34901fd0c1e18380fe850b1554142438d871a03fa380cbab01fd1ba62aa8ab287c715541f141a3834603fa070c0e101fd1b865b080fe8d93315407f46a1938203fa316cba701fd18962aa8c368acf159c07f4623925a03fa303c5551489180e5bb80fe8c0315545f145fd90ae03fa2fccb3501fd17de5f780fe8be322c407f45eb94ae03fa2f2c55517d917564b480fe8ac7158c07f45d38aaa2d122e4c5f101fd086610c80fe8b4f25bc07f45a596f203fa2cdca9501fd166654580fe8b2f24ac07f4595968203fa2c9c55511ed04de09b80fe8ad724a407f4221844203fa1e7c3cf01fd15962fc80fe8ac3180407f44f78bfa03fa10ec21d01fd13762cc80fe898f165407f448b8b3603fa236c5550b4d10b62cb80fe8453155411442278aaa089a112c5550449109e2aa8602882315ac07f44058aca03fa1eac56101fd0f4e2fb80fe816715541ea408d8aaa181a022c5550b49010e2aa83d2801b232c07f400b8b2603fa001c08d01660114332800300160034208870100860b6c202873709c61c2c39388c5176618ec38a44058166104428d863909ed02ce0068003001602cc21384d709ce1012059c0b30e7e1a4438f4411801a000c0058411084f1d54349871e88231044275808c88231c4438f86910d121cfc5538742869317dc4b8431786a22342045c411084d021602a8a82808b17443884043801a002c00183170e161c6402280430e4e00043838b07001a002c00183170e161c6404683490e4e000438386f301160cd404287150576191431b8a19186a1ce4464870c86931a0438f43178c720232059caa70e210236059871e81171c64046808b010a011400680030086002c38d8b650e8e1a0439340ff81fe20ea135c0d5098d05ce18c82cc81ff11b407f87ed04d605cc3c48357062d05ce3e6848b02e622a40dd84eb09ba05fc0bc807d00f610b218bc639112609ac3e6831702e622a407f87ed0d0222f41a48691117231642ed878917b619921a4c1731152122c39d849108fe21bc44f89550a16288c4ac426b862e09ac410431781fe0c543f6426b8d0222f40b988a90f9a17241a485d10bc609ac18b434982e622a407f87ed0c72224c1a480d512961e222e4c17311521f3407f87ed18b21e2431c8bdf112515e61558b8a891715e4449848b16d1170605d83488af31d8c000883a8ad3161c4f089b714dd144606b896300460b52278c4a71439137606d80e50e05133e0308b84816f085c05b44c98ba6199207fc2c901fe20ea263c4d1152103fe34480fe8983037451c448f897e26f2245c689107511b634488ba88d70ca410b8c53143110d6194810d16422862216c15918990fae03d8c5c852b0c3c323857b07920a5208fc157023d0ece342883e817b02f461f43ad88fe24221c7c28d127a09bc247826f02fe05e403d81570e4d0e36035859b049d0e1e03584a10652045459b8927122605121b7c5a118390d9e25d89ce821f043c23b435b82b231c21a9c3b707660d4a180c3010f71) (q (ReplayFast.packedGroup 6 0xa431c88990742144c55387d28a2712fc5fb80d508b900a600e87b10d12230c34987d30562176c2838875092200a201cc875087200e200ec68911860c5431b88b703b6007449a8028803b1a24461878f003a1f4a13bc637116d01b62dd88950ef21f9444c880100da225c52587790fca245c33287790fca066441983570f8a1e0415984f309be01d43ee827680db1de43f2865b00da1de43f28a4b10010d260ed817285db206417683490f3d0f8e2b1810d0c450d2634986b90ef21f9418a834b05761e9c3bc87e50b2a1e8c31b890c85db1f143f4868111321a2444b86930f3e0ac42ed87ed05da1874337843f0e350bb644c85db0562141c02188670ef21f9401285e90bf617cc3f08637112214d43fa89330ff22234289875f08420f8c04384e71746045417682ef01421d6c10489e306911fe62bd8b148fdb1e7c34488970bb61fa434982b10a0e219c2bd868111321de43f280250fda17a42fd85f30fc218dc44885350fea1fe42108b1511191fe633888d509cd1fd620f843f0f7a024421184bd032e19c23f6c79f0d12225c2ed87e90d260ac434088990c3a107c336866f084610c43de8aef06fd1fa634488970c6e20643d1877915c51d560de80908beb108c1ad459589ba165c1ad859508461d5409785f48fc3135c1cb87bc8f9b0df421886708f930ac44c847798c761de444b41cb839609da3e0c10111e51eae388861c8f4f1a0444c479f8d2222523cac43907d917d620f843f01221ef42fa85cb0c351e1621f81648cab0d5432a477d8bba17343de47798d1220ca283c5a30a0d1d7e21086708eb301a41264755886219ac3a6c12f0c3d1ca605080908d7b1c7c5d786bc8e1b05640b846d389ae0e5c29446cd8d0220ca275c4bb09d51aee1f884d50ffd1ae6344889680b31a043dc405380a60162269c05309a5011e02980468b7f014c2df46b780a6235a359c05318910836029820c8733014c1cc420780a6081a2a2c0530a891ac60298aac8d5b014c35d46ab80a6238234cc0530d311a9e02986b887e7014c1f9465180a61aaa2f8c0530d6d17ae02986b28aff014c358457980a61a9a0f1c05303c5156e02989ec8a67014c4f44531899627820e4c1c9044914be20f84e08a5b0b3416a82bb103203543b945298d022a72293ca330599149631882dd0ab5148e255851b88760f9a17bc6110a3504b6028812d026203dc04c89dd05ed14863a680010f71147e210851d894a11c228dc4310ce5145e210847080a7014c4428689105d1456191899c8a1b107c1f884e28a17139405484e28a13108457c450788721882243c42114fd014e029863b0fc10a56210866c82071944081420d8c9e08320f0c4870529013e02781e0842319343af40858afe021201ec03d04210bf617e8bb28a07193459d4387894e0e1a174c65b05d113ee2cf84fa8963146c25844f58a3613d2220c51b0881111628d844489d7146c28b44e98a3614520b2c53102c9139e297816489cb14b40b244e38a520592270c53302c906fe0df8164836b06d40b241b7836e059226cc4d902c9135e26b816489ab13540b244af8a4a059224ec49d02c9129625281648947128c0b244ab895e0592254c52102c9125e291816488cf149c0b2443f887e059221dc43b02c910e621c81648867147c0b244318a1a0592212c50902c9108e28381648843142c0b2441f886605921f8c4e102c90f7e2748164872f139c0b242e188620592116c4e502c906ee0dd8164837b06f40b2413789d60592089c51d02c903fe25581648103138c0b2405789520592029c04f10c6014c417805702ca1a043488889110217c407f85cb0bb2004c00880090d99013e417869100ae0594027879f07ae014c44084dd010222242f583d1026d0206040849105c221da040c7a70842107c31b887f0b0a0f6c1d0863910ed015e349882e809f108420f80250b2208b43ac839707be0f6c027805710ee0e845fe887f0f0a18dc02987a7111220bc2f5895080af009418c884707e21ca4211842108a20b84444805702ca12ac089863908ce2214319844f084a076c0e98080884b1f3416640578c72015a1cbc41f084208b43ac847b092e1214248816510ee044c44482e18c721e9a089c05310f6142c23a811510f6142c23a8113072e220407f82e115da271c4d843978d2220ba116c591072d020636983b080a7014c0b286870eaa221202bc6871109014e281853510fe1de444487c91102014c3e085790f29014e281853510fe1de444487c911021c343d5853d0c5e18c442380810e52108c2128421083e009402188630af61d7c43d805310ee1244166855d059e29cc5ec83df003e1a6c11686ad00ad1c363e087e90efa0d7438647e998b222143e6c359105d1f26281853510fe18dc34288848f570c5441747798f4e1d5628185350c6e21fa281c0250a0621fc2b887548a07009428188810aee1d52281c7790f3e00943aa857b0a06218a3d3c6771109140e3c285030f2b1d6431e8877000220ba3c2c1650d0e1c3631b88848a07167c257806b08720fb4059850311121a0441745038872258438685028ef300942be8754872f126c1cb475f890a2cea2bcc5d7087212bc2ce86210af21c44386850d0a611d5621084250aad1ce645a882513a21eba39ac31b062a1d4a1ecc92512f60f64554470b892a277a374c2af0552) (ReplayFast.packedGroup 6 0xca43e3800d0b6e20c450c881b00ca0abc06c80d103a207c415440d9800a0f0c5af83c481a30fec20a80790809003600386a307361f1c14581c508d2001c016839f00be227419482b1001a163c2bb853514ca151a003c28b0652036422688a109ba168c3e381e3000e08f40f988310e09001e14581e30562199c41a83290d12228c63a85db01a203ac0e287050f0607dc399800683c7079c0f1438185160ca441881c514322e7c4f182090e0903661458667106a0ca41de8a19010e01941c087c704120abc5c782530e0a07c406c438185162864032832907010ef61de8469914211363488834870308741c08250877b0a2c1948a19048a10f4059821c80bf017c41a806b07c602cc390869309550aa654787e680bf0a2c194805f042e07145cf8a170f8d017e1e8862d0516199c41a805f0e0a18fc06cc0d10fcd017e02f828b0c7e1f9c0fd806107a218b441a832901d61e0c06c807186521cfa02fc06107a218b4194808900be0aa43c1873b00c62c840a483d10c5a0aa43c1807101121cec0fd806105160ca42588381109612a4515867087030abc3e3405f8c7e1f9c1e8862d051620d42f683bd00be03ac3c140ab95b602ac56f42a98c7e1f9c14580eb10690a2e41a8681114903ae02180eb0d2609f6252848681d715dc13e8357062a263c05d80d5111a0b340e88693038a0ca407f818f01d509f632383290c620aec40d83f904062fd42ac40eb838a03fc07541c580ca2862075c329029206fc04880d983ee1f1a01ec28b0079034618a80dd0aee191c1948123045602bc08680eb14321d1442f844d0552209c4fe896d01a2007c3c7822f114a121422781c50d2e00e406c422f8652260c10d802281a3217c3a2810d015e0ca416d822b01aa034444c822f017222942278203038a0bc401e819704fa0e02227c16113b214f434b444d90be1d1405783150176037c06d88990f1e124422642a9855202e2075c10d01ba0ca403280eb0fa616dc227813f0d2606fa227c0bb05921a2c18a82cf05761eda075c065021a02bc18a8329045603ac3a2885f02de04fc0a380bb01be036c23d88990f1e11361ab8935059e14445ad82bd0d2d03ae1578065021a0ca42db83150d261a440df8155027e051c21f80bb01be036c05a847b015a293c17685e700f2277c00884bf084612f206ec329105a03ac08687bf01ba1f7c34086930d121a4400e887310e228642ed82b1087e0bd430e866b0d390aa60ad89470121037606e801483ef0aa45b640eb905a03ac348887081d720b40fb80eb0b5e20640f1c46b056a2862075c1f7105a03ac3ef86090456202c4858819105a1efc15881e306ae0d643bd88730bb61bf20f1c82d062a0ca403087bf0562092410d86470aee120c3728869040614d42ac85e90456189443380ed03c6051434980fe83c703b443485e90f7e005c29a88430e4a03dc08882ef012201cc01a839f16a6151c2d581d70cea13fc234844f089a18e40f188728c4b086c41683150c4a03dc177897f12cd189641683290c491b964168329045e04544338625836625243bd8bdf1029120e030832908f6120c4348625045e10842468866890711ec23f848310ce03b40c787f5029107de3d886f481d707dc4028329103a03ac2d782170dc9207619482d890331a0443a46f58dea16ba405c32911de1efc40485af042e079c125480980c22e322bbc3290aee15ec2b8887110da201449d87be900b019450c88750d0220b2401c21b01211ff61948217016e2e7c0974045887e01123f6c1f30f6500ae015884a8f63079c3df46f583e61efa2f6c0df01da1c1219dc7ef0b3e1faa0a7c3c90c9a2bec28181610aba062431585ed067619440a786f48f4f01ac25581468ecb12141e4857b0e7b191c57d458b8cfa1f4a27cc67d09f10ade24e851684f306fc0db8090834712943af866d0a161ec42724155804a1cf4340869312a2230415b88b30c72225400082790eca11ec25584a510e2162c45083a1088e00e422d80bb01aa115c3c584bf0f9e1e9c0dd8a0702f2199440581a302aa046a13cc7ed0f160d5c15b868111821a4c18a800101aa1d943d3880b0ffa1e7c450847f0f4e202c34088c112a20c544ef84bf13fa1994411811b06ea09e23fec8b316b621c23fac1bf01211fb634088c112a21a4c31c8137112a1994000876503761394211811a8fd310ec04847dd8cda19c43d8c71b0e320a6c46a479f88421c0c38d875e8e0706fc21d8164856f18dc4a842798d02230434984230f3d02961de807b006a03e413c80090bc21c0c4e6898d014a0ada3d3c2db0d021a4c4a888c10c72225417e878b026e199408d842300362cf434088c10f3e240c336479f8d0219c4460470b81b62c2438c837706f206e452446f38322024235ccaab0121188e27384e5087212ca305c0570b2b10e4270457f87422a044db8a468ac71a043ba451388721862153c57f054d0f0620f83c08197076406589e687b70e9c35b4331804a27ea028c051066109de420863b003a1fca08bc439037612ac270409786c219e2041c0c706ba1344385401d803a26e201cc3c90a6a0e8423e84fd13b2155c2b9809707b6062414585ab0c16020a01bc0370d122102011c10d01b62c8408b80908043008c01082d48053039406d86f2803b1a244618277003a1ec434488c30d2600e434986891186))))) (q (q (q (ReplayFast.packedGroup 6 0x1c23280b30a6a15c403b87bf00d60ca403880fb004a16dc1ba83f914322524373820301ee1b5c02f87c5153213fc0fe855880ef1e44003832900e21ee405589d9040601da055c329015503864ec803d0ff102ae10e807787f2051a038c7910f7203ec01282c90e1e1edc34581290f8a1a0429087d3000e119423f807100ee1efc1e88585007203840b740778a42001c23f80fb0576111c3dc8315161a00943dd870f00d6063c16681d103ae0e345ec85350d5218d432c865707e60e9c55b407182521f143c88521000e11943dc80fb05921a2c34087d306521edc15d83150f9601dc03585a107c624dc059872109562d9c54782cf0eda074405d8435049e1b5c10d80ab00e101de3e581290f8a1e44290800708ca03ec3db82bb05921ee434583150f761c3c3df83d10c5a0b344fe8bd901ae01da0c7c5810ae21f3c50c82b50dc101de03b844e825318e40944181828e1ee20b7c6910f9d058e1ba8606829f10e427141478d021f4a0a2c6810d221f4c12287ce81f71ecc31d812881e31ee418a84bf05921a4c09b876d147627fa076c463073e2492075c1bb01fe08b427240df880e1982068cb93129102e624e8476816f16a435b407f8b4601fa02fc4ad076e2ca449f40458846135c2734037864e12945de4035812201040df851b028e0f1c517402985de0a5c0488041005100c61938bba8047001c3b280dc801b0ca4349800d00621ecc0118035005d008e01887b30d2606fc032800d0046001c3f284470fd60ca423d84ab0fbe00d409f80bb13e100d60328329010e082437481bf021a02e4391821d171e01cc02280ac80470ca401180ed01be1c8c01a805f022200da022c43b0089017e01a802301da037c391869301fe0ca40a381b7006d00d603280319432017a011c69301fe0ca401180650062024408881b7028500c601180610652086c3d9803110621c8a018c21b03ce096c0e740238d2603fc1948145031e043406887ed06521a4c07f818f029206fc04881f70f6500360b1800d000e11fc01a400d8062001c006806107c6193434987db065202dc2b685a10fbe0f2424280eb0fca008c2238683030206dc09f80bb08fa099c06c40eb81fe03b40a24023806202dc2d087df000e1214006806107c60f242b6864d0d261f6c19487e5088e1a0c01187f308fa099c0c480d9017604fc0df871b14f103663528ac90d4e1bba05bc00d000a02dc06c8031010e1a0c50c87f2806300340fd8061000a14fc34983290fde0cec05b80eb022206dc09f803100be154c1be82f6801b1a04006407f80d612ac3ca400d8d261c4c00383290fe603c41018217043a1c8c08685fd125e286417a87d7012601940df802f001a0d843d3847b01fe059c52187df0aee1f94223814f0fde10fc097893b01f601fc056414f87921924599814e81f714fc3f7833b025e03ea078c3290fe6001c4188723124e03c42d087df090a00d40b1c63d0fc903c619481eb0146286205bc329099e02dc39140eb865204bc3fe84cf0e45036637487b281a300dc39140b982220434194806513c60824391403784121eca01ac111021a03dc00384650652008c03585a107c624dc059872303f602ac401824e8047192423283d10fbe2bdc31640158ae22a32003c0150046001c08a8329094a260c10d821d005e247404887a7033a010c53f402f80ca00a60df81468047266400340158d26001c19489a1000e008c1948115124e00543938037094a00bc343883f005220e4194867f0d1e210441e895711d61c6a014c007006e12940118329022a249c00a872701da20cc01487d9006a20b407289a90ee900de0038329022a249c00a8727006a2664295821d008626aa01ac023006200bc0308115065213c4253803510722b6c2d0836f0e3e029c1f78a790c2e103c22281b6806b0ca403084f1004600c42ea84a700521f640178025022a14d44d08061065214ac38f81910406086c12980910ada02a460a83e6802b001c01487d9004a045419489bb14ea080c10e801500d613c4253891d0e3e043c05483c717721684129855107dd005600380290fb2008c06f883301b61dd419489bb043a086c53a80bb002a04544168043135611e423d84a5033a132c0488687107e26a441c84590c660b4c34781d1107a255c47540238652045449380350e4e26ec53a8bbd043608742538043004500d608a832900c204fc01a8089123900d6194811503661dd408a832900c20514250883300521f6406a84a7094a04fc00a89831342247438f816f013a252401b81fb006a0e7c488403790220aec16981d1006a1ee406883be80530ca408a8927143e2ef4252863b1801008e1948bbd094a045401180b91746065c25d84eb1292058a00ac329022a249c0148037143e00543dc40378052045419487d9006e20444cc894906e20dcc420809100ca05bc0a3867f094900de0148329022a249c19a86270f7208bc5b7872680530ca408a892700520cd41a5834d069e00dc5d4868b045e2dbc39140378c761f4407880148053045419480290d0200dc4a4863b05d22092014c329022a249c01487d70d16179c1178b6f102500a61948115129200a41ab805f8d021fca014c329022a26641b98371012201944a4816f027e25341948115124e1a04014400d8ede26945904007800e085c1c087c6800f001c02f828b106a) (q (ReplayFast.packedGroup 6 0x1194238830b07ae010a051c0eb037620cc1fa84e4810b108425281a3028a0fd402182b7106501de21088e306c219c2038c6910aea1a14282883e80330064348807101be20fa038c68500330214092808517a6079404280510096062c255807703ca021405980510872167431e83e5073e1de4105857d061a192c16d847f088e01c422d80190c621c5c0518457098613342ad407780ee28fc04241e5810a1a2441a41ad8e22008a03bc085016601dc398884d0096048c105830d0c9601c429e81ad06b220d20d6c2b9059a23740ec8262824f10e42ce862080ef01dc08d81270317192c2be820b163e234a093c051009612ac21c83b5024b15d44f24077823601c429a80768237055441e40fd8b9e1784441407780ee03f444840778c960c342be820b163e014402580230bae03f443384ab087216741f680770c4103f6325857d061a0ae41058b1f00a2012c51e8689019b0fd43ba81171059021605980510096082c2be830d0c96021445188bf163e21cc25584390aea22d42ce83ed00920c8c11b4085819a15d404288b281bf18dc1e040cd819a0bd42ba863700a218e44488be50cca12fc09b8a550f0d033631b85751139032e3bc87e4813715d445b40998afa0c3458240518d26014203bc04900ed01466078050810b18dc45f40518aea1a4c41c404b844a012c105857d061a1f02025c225019a1a14028853f041615f4186864b0b0623cc1ca80710aba2c1401d862b0a7a012c24d83cb0dba1a6c065863f0315012e186857d041600ec093828301fa02141e586dd0dbe1a6c328804b00322b52042c28301fa00ec105857d061a021404c8125054e0e2c28a409980aa026404d851507c200643548a050db61b1c0f280cf05960ec420480de819b014431e8225019a225c000883e819b18dc02840b987e2221a028c225055a0144105857d061a192c47985750aba03dc08083c7113a0f0400080b91121014624c8051041615f4186822b0c96160c58288f3072a01c42ba855d0076040407e853d0a7622cc45a8127053e0a0c08d83cb07ae033423686ed012618845ca844082371b7436f869b0ca200640d640cd841623cc07e803b0aea091432880cd03cd01462be830d0c960f04151820b02360e540288acf04890f1631c8832855b089433b8687055a01c2185c835107a20b42108509029e1434173c4d515390ab6105830d0c9618c429a88b714da0b9c1b081010ebe2272093c2ad159e2c3a092c127024a006418582830a650f062ba8838844b08943b386890ea5098e0518b12844b15d431b8760839b098c01140d187f22e740688299039a08921dfc0d715e10ef634983a98ea60ea440743b78ba2008a1d4c3730ed21a043a9437387520bdc1b9897508662be21d4c3a917860ea41db866d0c1a19921dbc3a90846309c23743a9897e04dc3a480810eb60dcc284875d0c7629543a7439387de128c059437389ae0dca1c6c3c905f90e062ee802286e70e5c237436f946e008a1b2c42106b50d3e21685988677178c0114323853e0c8a066c0cd0d622aec1d486aa86471884183c5d700450bf632389d484d310e413442f7954e008a169c32105a61d3a17ac5db0045068e21081a285df024421f82e98f56008a169c309120a003600687d4858b136413f42a9896e0592152c1bb051a0e3c13784d907be306439341ef83de008a147c013001200441ce428b80021d82144c75d000222320fac1f5004509fe13f839718f909fe44381370efd09a613c816484cf17442dc829304c60dfa12bc27f04ad062e24a87e50c72062c3ec425994f6008a055c58909260e8455080ab08ad093e32683c915fa11f2122c20b0c9e23fc479853d0a6508f638d8670846b1c443cd422f86ee0d0210bcc5b004505160a2867084270a3c3374209979a0b320fec30303f718ec3b741eb93f227da0f3c8910c7222d20f1c535007e1a0401c41e1893a11c20dac449098a115a0d9c1b50ea9063e21c83c0830f177c0114181893615140b7c0cf0b7902de0eb80b6828f1404081405b964e028c00c82a500b5008e01187b8828b1c0c38c411b918e083c1b28a6c80b70ae41988a5d030e17ac2bc86cf0d36016c12c402380461ed434487d10d021f4c31c87c50a421a443e7869302361db431d82fd0f65046e09b81bb0cca046c21180450c1e19b2094c3030e8e04fa07dc4ff042103c618182b90202276c0f083310512084a055c62f0896007e2e285be8033006400f823481470b143024077853e08da038c64b0afa23fa033c2c5150d017e2c8805e806b111c255808900ce00d4368814880bf0c8c56640238f721a243e880230c721f12011c7b90d221f3c07d8681003a1a243e886930046135c1cb87c315f203c4210847f0f8d008e29087b901f61a243e886910f9e1a4c011822b062a1324531805f0f7e045c49a876c80bf008c3e580fb0456298c3dc86910f9e1a0400e8aaf060e21e43db405984062a3410e40238046148409487c4804701c43c8832900be1f2c0518217004601dc02c87d30b6e286436b82b5099d01de0b787b88047028c101879100e2017c3e58077065216842cf80230f9e03dc4a4858a81471e44194807107f2060203bc329098e087441883930b36028a02fc79106521ee403b87bf00be08740a2405f8f72017c0a34021859a2d4c59682bd057e0084134405f8f22) (ReplayFast.packedGroup 6 0x9fe15e865b05ca00041d484a505c212fc26b839704fe0a9c00980090022295431d872285cb0af416f82e18fba139a16fc4d7072e2a7215ec5f3057a19b2165c3e710590b161768832857b172c2f9843105d210c42e5843f064a024204ac66d084610c414a82bd0ca6176404a42bd8862172c2dc866f05260bba153c4d7072e194a0e3c5d9072e187429782130885045e34082770ade24d402d8117038e059c39c8a7710190a8e1ce847b08fe145c382416782ce0b1214fc7d916e620fa143c3b310790a16159804b00a1096e0388234843f012c15342078d022caa001c29f000507f648286890c761eba0fdc68104ed073e2fa8276838f04dc08b41c58a6a159a0a2c1bb00b5050e074805a81eb03cc07a4109845a016a082c2790292050c03282fe8207087c12d81ce81d715c42c083d30131016e3ba868900b61e0431c878c81b30ca45b5405b80b6101c3c64095883e0ba202dc7750c761dbc0e2805b0ee2036407580010e921a043c783750b2e1e2c31b87430f0e1dac1518b2704060d0c5b2810d0809016e0fd828500b61e3c3408103038a07f42c380eb066a196c3bb87090572292c5698b0d019e03140a2836b06da02540828330812b076c16f81090cf608cc36180950be1051652e8105840a0d7a02dc1030f06036402d878b06ca1a4c3ba410381b2016c3c5828503fa03ac0e287770ac61e3c2cb835b06c21c6427f8093153204140fd82b9161a081a02dc63b0ede03ac0fe828515a6033c3a4858703b62af406282b9161a192c0e2833501b21ddc38482bd0f06158c3c7805b181a15fc3bd8103028e12ac27f814480b7076c15c8539040a29740e3828700b5051e0a386b6857b18ec3b780eb03fa0a1456980cf0e92076c2c38453038a036434782bd0ef612441d08a81136e115a15ec4a50572192c1e783870ad611c407b872b129e0b92142c6370f0d07f63ba876b01b21a043c781fd05ea198a0fec8510ee903ae07581fd0ee103ae075876b063207ea075c1c505f60364075894d0ee907163b980d90c7618dc3b78787004a0aec3ba80010d020c543a4878f10f225b43b581d1038a1dc41b182e304061c0442841c5843a0ca450c81c5024a092213ec6571091093e315865907b6152a0b1cac1040a0cdc5eb40d9880e1e3406c827d0eea058c4284199840608a452e83610681058e203878d0eea1a043c786370f0e058c31d876f01b20bd408d8665033212fc1f4877b09222abc1d082cb08b9058e06c8775080e1e340008749049e1dc413e82850d021e3c17a83750332058c3328343010e043436a4285849e1dc43ba84070f1a036413e878b0d060a143c7427d8c762f82127c76b080e09f433c824f0edd09f63ba838901b31dd434980d9080e1e343ba827d10a20bd41f9427d84fa1e1c2b887750d021e3c00087490c8e1c243bd8043092200e428f878284fb101c31b878c81b3101c3c680d9049e1dbc50986371055093e31d878c83ef0c9c26040d9880e1e340fd87750d2603620e9c1d3057a0b3206cc775062a1a043c7877100021d2432387770e1203643b5857d03ee1dec021849104fa1e0c223890f0422093c27e81890c6214f435f82ce83ef1dd420386810f1e1f34000874909561e7c3c180b308fe111c0fb82e10122010421d851b14021382170c37b15fe19c4211827f0efe0b8427041f784f21a441bd8a710f1503663ba831508a21a043b880010e92191c194800708fe0364255806b03ee09e45b18035806a02420fbc37103ee074429640d98eea00043a48771000e111c23f878f0c8e1ddc384877b121e15dc108824f09fa062429e853b0d7e0362203c6890ee91016395867087f30a6c13c43f38236141a13bc2770d190fb621b84f480db032c0368a9e87d71d9c000889687cf1d5c000886687cb1c7c30e41c98ba607240ff43cb80260f2a1f1c7f7100200043a8428b851622421e5c0110012155439643c18a6a093a145c28b107103f61808664804703f401142a5854a008a133c267004508d611a8022876b202401141f783ee008a1d8c6bd00450e563be802287171c2c01143698f92008a0e5c1cb00450c8e6278022814b0294011430b958a008a08fc11f00450ace37480228433086401142b18b92008a157c5f900450ab61f5802283f307e401142ab8d3e008a07ac0f500450a9e5e08022853f13bc011428389f6008a13dcbad004509d660c802284df09bc0114273970e008a013c027004509c6503802284db256c01142638e0e008a130c931004501ce039802284bf097c011425b84b6008a12ec2b3004509161558022846f09b4011407b80f6008a112c261004507fe13a802280fb01f4011407980f2008a0f9c273004507c613d802283db233c01141e78b9a008a0f2c1ed0045062e0ff8022824b0abc011411b8562008a075c3750d41037e29a87f881470a6c213409b83e2008a04cc83d12a20554636407580ea008a001c0031419021608d87ee80e30974011405184e2008a025c1f3004500763fb80070f3100660288019003a108402584a51635007600e80710d0219dc03bc63b107d01c604d863f003b00743ec801d0096014400c84a501320da43f98421163500760288019061a0ae42ba80710d0201dc00e407180e2012c0288019094a0c3441c8637107e19dc4208421010a028c146877501be234441940df8842))) (q (ReplayFast.packedGroup 6 0x4ac40680f7173a2d942f480eb00b1009e00187ac803711ec24d848902b61a244518951084214240a7850d09aa221a001c003003618e4013404b84de1c3407180f307fd009e15e80010779006e001835700b60d2c164801b00ea06e4013826f178a012c1fd827508021a04072827700a20b72025c1fb00060b241a5835700b6006c01383590096136c07482dc80970d5c02d800300960146349813680970af4164834b06ae016c001801b004e0e2c0dc8075178a09bc16e82f705c202ec07282c50d2605541fb839b073a068c2c0866500c60a8c2dd844708b60e8456b8bcb0dc601ac2914027837201d4043808900962d24138817b01ca036c1b386450d26004c340827709ca19b4338813d0266109c301837e803707ec001834b06ae016c013804b0d262d2414a88170036108c35c404b876e1a4c09b8664804f0d5c02d802702a6024411781fa804f009c1a1400386ae016c1ac828d04de000c214804b00a201f4050805d02e10286137815702a61cbc048807b00e20a1203ec26f085201d40328271037204940bb80ad02b21034443405186b20144025828d06ae016c001826f08520284386888700fa05fc34a81ba81430d641ab804b00b60176349816680a3012c001828d06ae016c1ac82c900a2136c165816680a309bc214870d04e205c4443815300fa096c048404b851a0d5c02d835904de0b241fd8403039a09ec13a81530e5e01ec1428235117e012c40682c309f1012e1ab805b051a09bc1ac83fb080609d4397807b039a000c13d8153050a012c0dc842900ba09641b082db101a0b24196812880970a3412c80278e3207ea001c35700b60a34137835907d6114417680030e5e01ec01384ed039a012c047808702a625741a281770e320e0a025c28d06b20fac2288357004e13b40e6805b045a09bc17680030e5e01ec07c82c9050a08d434a402780960d5c02d828d04de0d641f582ed00061cbc03d81af05920ab40be818d00a2028405480a7004e0a14052402784de0bb4001872f00f603e40e6833f110e0aac01380f4814b0d5c02d828d04de0d641f582ed00061cbc15682c900f605f40c680f905fd014613783eb05da000c397807b02fa0ab40c680f9012201c410f823500a2062c052405184c60a42025c35700b60a341ac83eb035e0b24177826f05da000c397807b02fa0ab407c83b1009609cc0f682aa809709bc17680030e5e01ec0be82ad031a22fc025805101ea01c4394404b8e5e0744351804b08c621ac24f831d10e50bfe11a8bce85df0d641f5835700b61a4c11642ed81e6038c39742ab8556096461e42e5883e2e0a165c2bd00021d9c5b3805b0d0209bc2148277071608bc397873b00f60b2c0bf42dd845e09c416e42e18c6e207c137822f0c6e207c145838b05ba1bec072827082bf021c15982e080e70cfc0af807305090b86039804b03e10b76048871911e90b2e39d807b14b605dc04881ad02b20fb462842c5862a0b4a0ffc22903fd08be038822e85870dd412c42bd8d12225c153869300250a9e3488098852b0cec5d24291864200043a0885b116a1fc43d7880d1146161c0ed82b90a4e0b0c5ee805507090a26210827684ff2efc02d425f82fe016a0bcc17900b508f614885b8842720f40098b2a8413137c02d420180fa016a0e3c16700b5064e009887282b7236c31c855e82030fac41f40df84be16e2068c425120102563648c2e8027004c26b82f6802718dc31d80d10b960254332813707e6004c0e6827b1836056c10081ad03e5004e009827701be1a0431387d881a3004c068827681bf004c13b806d0d0220443ec87990576076c1044095802609dc04a80d18a521b4c6134095802609dc2e5863900da1b34340882d183e12441d0809500b603544da4095826e0bda036c6811071011624a80cf0f11004e02282f50c72004c1cb8637083e14bc06f81c70426064c221863b084217a41e98279012218840598373051604045e48333041a01b4000883509120252036c6670c120b14068806c841b1e6400087a2820315b414582cb0a6a180433381010e3a20cc41a8853007104063fc828880270bd40098664809b0e845a9401385ea08342188433009a0af40808045153a0f2c008801300120e6c1ce820d086210cc17a8213182e2fec31c87bd0842120432942138bf6084c30e420d81be0d6c15e81010c721ef4004801300220e7454e83cb008a19b423885fb054e09a41728bfa81bf011406f4101808a108c26b80df89ca142c3ee404585ea01140898664812b1f6441980cf0e6a1e240ed83690f3101361e982e8808b0af41ad8045083e10fc21c84970c6e08f402684a50d3a1804338866d0bd217ec0488197097a194c06f8af4809b011424b8467012a17a414a804c812b011424b863706b610e4021841f057a025441c8a9d105a179429a87f90a1e20d204ac35b008a10e40218497083e0af41e5850f008a125c233804d8c72188a022c671057a09fc044804505be139c0d081bf03660f1402d837306b618dc41c85710a6a191c414809306c211ec22880c905c20dd41f1830f025604c40808095106a17a42518559105a0b74026820c85c3016c1b9881113f2307a022c27f06b60af41708001075212ac25281bf0d3a139c0228397054e0b962bd83c10c6e2bd2170c2bd05ea18e43f0866484ff1c6413f86390589) (q (ReplayFast.packedGroup 6 0x4242314093844a047c0ac834680d3078c03440538fb21c743fb830505722c34029408383460734208828907a101e60e680a3037501a61048a9c80bb039406d872680b71c5401fc17d012100ce32d86850cee1a1c41e809d010e07240e681bb02e2059c0b186470066010c01f841f087e2a74048819b01a211e414f863f00b900fe04e8033105a19dc342883d039207340b181710bd21a1c32d805b0ea609e40b284e7094a0a7c41a863f079200fa02dc6770d0a20f40e481cd02c600cc021816702e206ec3438069106a11e40cd809100f2016c0e584e703de2a7203cc033105a0274043849109a2032404187d90c7e268c41c4069824600cc41686770d0a20f40e481cd02c617a404e86870cb611941e484b309c60a7c31f803f85fa20e2019c6770d0a20f40e481cd02c6059c0b885e90376027404386870cb60f5c21c80eb0ea60644048809300f22a740e5803f014201a42dd8033016610f41cf854f107215c44d640338b4610e4251847509c60fbc14f854f082600140198737023900fe3a980c909a2125432387990afa00643fb8155102205b41aa814d08b218bc01f41cb80b607b427340798cee1a1c0e481bb0d0a20f40e68163087205c40758753032201e40e5879883230d840bd817f03221fdc40881650582128c5ee88348397168c21c8091025e098c03482e5072501e6342883d0cee07240e6817102c6059c2f481bb00321fdc0aa817b012206b41c0807903950726342883d0d0e19dc02581fd153a107c12d81c9085a058c1c086188393096c3438685107a19dc02581fd153a107c0d381c9036607e41b08799042e06340be88110fee3044575421784862a720e4c5e90d0e1a1441e8677034e012c0fe8a9d04b60a2405981710122098c3cc80190fee056c04e865b042e167430686130c8601e40e482f305ae07c210bc6870d0a20f433b804b03fa085c54e4263825e168c172843c84b71a1c33b809d010e0a2441a844708fe13fc41685030d0e19dc14483d1009607f454e81a70d0a20f40b1841103660a5c121c36f012107f604e80870d0e19dc14481a70d0a20f40b381b303fa20b41e8821f0b4a0a5c048843f02e5087e1448481106907f633b8685107a059c34381a7087205ca0fdc43302e507e60978c6682e7079c174409d8d0a20f43438677013a05cc0fc81a7043e04bc1f88433153a059c0f3861c83f305cc31e8839039a17a40b38163153a14d42868057093a07e441641738c7a20e426a804b0486073402b849d0bd2058c416838d10690276342883d0d0e19dc32d879902e6012c04e8381045d027634386770cb61a1441e879902e607ec04e41738c7a20e432087d903b607340dd85e902c600643fb815510220a3415d8172813b18f402581a7035a07f404e83f108662a740b3861c83fb015c254861d03fa188210fc6870cee0a2441a81a703f618f441c8685107a04bc10f8507013a20b425482e9046b17a41c68162843f1a1c33b8685107a012c10f822d87022a7210fc68503ce20f204ec1a7009608d454e841f0a5e107430e809d02e202420fdc63d0d0a20f4343867708be118411682430096069c10f8235153a0eec0fd4243839a142c0dd84e502e21bca10fc63d045a118422f8685107a1a1c33b804b034e08d41a9821f153908d60b385b903660a4c048843f07ca1382116c46108be1a1441e86870cee1054116804b045f079c54e422d839a183c271421f883e14340d381ad05d20b940fec46d02c507ee41c883d07e6245441683c305ca107c28684dd0c3a0a2429a85e903f303e441a41bd8b1a02142c8882d0afa084c21c81630c31016e0de805a826f04dc02d41ef87be016a0f6c4d900b501d603a805a80f701ec02d417582ea016a072c0e500b506e60dc805a81b7036c02d40e781ce016a0f1c4f300b505660ac805a82a7054c02d415182a2016a0abc15700b50236333808c83a7199c28c41cd8cda09da0ddc67104ed06ce3378276835f19cc13b41a7886209da0d1c4f704ed06662ff8276831b0ddc13b417f86f209da0bec37b04ed05ee1be827682ef158413b41718bf609da0b3c5f304ed058e1e9827682b719ac13b415586ea09da09ec2c702c500d613c803480a7076c029403f807e1ab2099c2db033104a632681e28073193401c4125861a0f62082c2a517d5040e18c8ad6807700ec35f402985d600a207cc64d0ff103d61c78bea81e70ca408240f18632074a075c4ab04d1020e18d808281d318a42924063858a018a071c1ef020503862cf87fc815312ac38140a78036090a052c11b03f1028615a83e880470c1c011407d864201f204fc31f03f9022e04f808a810f0af4419407d861e1fda031c7d9179a0c0c00e405d906a1c7441c882d18ae11fc01c4051802631b2025c42304ed006e00d80010c7a0af200dc0270d261a240fd80510036016c00082bd045a0174412826f00960bb4191872f055a08bc0d9405d8d1207ec028801b00b6000415e831300060aec4a8805d0472076c0ef81d70f5e02f403185f504e6198a031c74110b61a6c365802510e614d402182b7114603c4070405d845a015c21c814f0c1610c421181b3035a09cc510401b8036009a028c0010c720af2013c6890d221a4c45a80131165006e349869102aa004c34082770d12069c0638001057a0c4c00180250036009c3d788dd03d6) (ReplayFast.packedGroup 6 0x1a04068402b80020af200ac0130056026c0b88057096e1354075812f0136015c26a8013002a0a7a02bc09b002a18442d9860d005610e420c8013110e286c3f1805709561ef41e583f48137042c0f3809a816b05f40d9409b802610640e0888680570c1c01584190b7612fc009809b020202d443688910922032c2d9801515ea1fac52c81ec819702d404d889110da03bc44e80cb08fa13fc0e64027804e20e2065c419039e079c57a40b58196315c2c283dd02c602d43ce40cb83ce032c20c813502162fea09ac09b0196219c00984bf0b76040400a87df0d120fd2065c013097e16ec04d81010196124404340cb81960e8404340cb8b7612fc48c8547019618ac330839506ba07b2080c873116a225c2c284910742246204dc4d5013609ca077c2890399026e0f3841909aa0702046c28903c101f61478410802b00542f4801301360c9c195864100fa20fc036808c80fb005404d832b064e16cc2f48419039201f40f687ff00321e8203ec09b002a0cac193860f083216ec0098a51096e19dc0b8827902ca0c1c03e409b8b661064009806509aa0404017c68900650056320814b060e005401780130b761de4340817102c61a2445a8273096e03ac5aa402f802616cc20c85bb097e019425b84d503da04bc41f86770376055432a8810802b0c1c30885b30c1a1064009802f01de026c101806509aa0f8c145864b002a04be34483ea802b17a441f8677002a058a077c02f060e16cc2f484190026019426a877907c60a2c0778799107e00640e440ef8bd20004340874b0aea058a017c6110c1a17a4009802f053215940b8809b0cee01b2017c6110c1a09e401780ef0137026c12540ef860e183c2d985e9083216ec03e8165096e1ffc3d08a9d00320236340816280fb004c2f4847b01fe1294255877914be081c0b18593128601f400c87fb0ae6201a03ec7a90f4a00e43ce406d8f5e0064406402f802600bc113820702c500be13c860f0c1a1064009809b04c20b6407781348057106400982fb029a00ac036860d0b661844307808d0136092c129829900fa00bc13c812f026b039c09d82a914a104be17d814d011a026c16c408d802610640f3808c80db079c01584190026081c036810b896e073206ec2c5140501f603e8c3b0ea502d626e81cd036610cc0ce874c805f135401786ba811b04d416282e680db1ffc017c309153900ae0a682fb005e00ac08d807e80570c1c0a6864700da004c015808d005e0bec06e8571023602d42f4860d00b2092a06ec761064220e205ac677039901b60158419096e01b2046cc2b107d01fe26e821d049500be0158419005e1354036c1e700cb0f2c54e402f829a004c04d8134805700ac20c84d50c820b14117402b805e00ac0a684bf010e001c23f8013040e05f4085402f8056053417d8013022603fc09a809b040e05f40bd8091025e0194129860d039900ae0a6800708ca0bec009808d025e1a84059807f01ba02d401784af092e03fc09a8715010e1a842dd8065034a07dc01582530c1a06bc2b9806c8057074401581e9155e1bea09ac2c5053d00be05a808d005e044613c8785012100be17d814d011a00bc07b86a1000e1194059807f01ba0f2424286490222135427e80868223053410d80b505f60234097811102ca1854307824b046e0a72088c14d04360bec046802f025e10640098145026a294412886410c1a0b1414e85b5153902d617d814d011a1a840038465016601fc06e83c9090a192427f811314c200be0178a78811b053400382fb097e023c0db811105e217dc3d3892101ba12140468109010e02d40cf8113021726f405d80f2816b0bec0ba8151027e018411d872705b20b12046c111036e1064009808d022603fc085819e811b053417d8111124217dc17881b7011e106400980f316c62dd41238241016a02340cf40b5897202d4528872701de0b12046c08f0866069c30f85b30119053604f814b802604b6019883e821712e452840118022057408540fd907a0346009883e817b190404340a382c60992039c49d051211d202fc0fd02fe0634048804b09ae004c2018079097a08640394055885a144a010c31901461d4c05e88390b0e076c02a802112f2021a010c71d08a2008202ac0bd1072076c2c380a30ea60c64414871d0472015452580f10c620afc0a5805f074a0a0410a40bd8c7a08ac051816d0a7e053406882c906661d4c18c88290e3a021c067818701e229a454480bd0fee1b144cf8183025a18dc0d88a59107d061e2b681bc829b16ec0a68839060e061c14340bd817a033c4bc8a7303b218cc354845b0d4a0eba0b6c753092a18f404340d181461d4c0688c0f1071034618c81db12f2021c31c8c008147028c068883f107a05b40cd41c98cee058a0cdc6870cee058c0e681b3033a073c14482e9087210fc20f83d101222a7414b85a48323105c12f416d8b76028c41e814d060e20e20a6c3190b0e076c59640d181a2036e31c808681a320f428280d1097e004c246831906920aec4ef881101aa08240f182b11539034618c84c91072161c0ed8aa51659028e06880bb01b6021c06a868f028a1a1441f81370145047e23d847f09ca0a2441a40a381460c6416682bb102205e412f8157012601ec393411d82aa096206dc6390765034618c82d50766028e0ed8504814305540d9409d8286)))) (q (q (ReplayFast.packedGroup 6 0x31ac0ed8029101a01cc451804100cf004c0b38171046a09e443980b90c15010605088df16b900a6013801314961fc2000c021010e000401480398d1202c2014c021063e00a40438021001201bc348863b013200e407784a5051217a40b8816300da29fc07580428073009c451804110e612ac21c803900ce01c600a82e880cf11fc324817502e220341938034802b0054139804b09c501062c3804108fe111c61c885b0e820e844f98235135e06d406180d302d21acc0ea88e50dd605441c882a1046210bc1f04041869a2094038827900ee21cc21c8039008203ac01b8091035a012c03380ad0836221a03bc3a113e605ac523406f8d120082014c02100520c4416940298042009c0048689010e1a4404c80130fe2076c49a4021804e0024010802900ed015e0b8807a805300a4342814d107900a60138009004201dc0048027004200a43a980570179019e0b381a703f5015e26880c9152220d414488290e3a02ac41684a3092a1a1441e8a91106a20a438e80ab105a10e40b281a1025603dc23a4029804e002401086410012021c26880270052015c41a847f135e0e844168685095620f421c80370072138c033827880af0a2425284e504f229040b880ee8053002404384d1004e00a441a847f135e0e7c1d0882d09561a1441e8057087200e4174817102c602cc60b4039811e0452014c0270012008414484a500721fdc1938983177a318453f8a1f02f608840148042807329040ba80ee80431f645e68021107e00e41d480c701b612540374039804220fc3ec8bcd01b600e40ed858701aa1b64416806f095611fc026883480df076c2b4404d851203bc27283f9037500e60ed84bf01020b7c0438a55106a0a2425280ef037617a40d1819900322abc13c87f7105a05940bd87e880431f640ed8bcd06ba026c01086af0ea500863ec8bcd06ba076c5928039010e03fc3ec835d0d0a20f401081db01d900e63ec835d179a1a1441e802104d6013441a882d051212940a740218cb61f6414f84d507e203fc54e816701de292c3fb8039039a06cc13c81a7086606b406540098012008404f87988073066405a403789561652010c00905f6009c5e6809f0b0e06ac608871d028a0c2c07380370c82008416c863b106a021c23d84ab03ca20fc41687270d0a00e40fb883d02c601bc0e680750226097a004c07d0f3200243a5801b0f261904106407d801201f40418087019b18e432086890fe2006c058c3a90ecd020e2288001075204ba03ec0270b0e00243a9812d026e18ec33286390fb216ec04381db14fa264a03dc17d035d019e025817102e608b417440098012051403387990f5e004c09b8665076e0cec31d87a10f26012c25e815909ca139c3cb84ab0116060a033c009028a009c084810d024a021c09080130fe2019c255843909c205940e381a702b9019e0738013004e051443983a10922019c0e882d9064e20343258175016204d4412813b04be271416082e30402073c101808300f9019e009887309220e84073885b0c12161c0a28123155e269c0b18067104a04d412f817900ea01ec03780cd094a228c1e88649135e2a04205854b0c6218ac29b85390822134c2e38203096a1be437b89c304662a6436086b504ae0612066c149064e033209ac4bf135e03bc45141258c8218e43f84121804e00241538108822f0f3c09a410d804e002408482c90006076c34880850026027444b804d022e21ca026c1db0b0e0132084c145107e04dc33286390c7616ec18080870fb2012c0ed84e5150212ac416409d82120514305809c8163019c018846d087e097430f406782c601c404980a1056200c411181cf06de01f2004c689001100c603881530121007e0a9807102b6097a004c799028a009c00487d901ce19040438685107a007c2558439004213840b287f700ae069c0ba82e8803f039c3cc8145105a0e842488031003e1fdc193803706160b6441a81e5135e1c9c25f81f704be01d4037401f8b7620b424883a10f32161c414871d028a0b6c32580b108ae12fc32e825f02f201d4100807b00de033425283d1021a150c0ee8067003d043616d8799024a04d40e78a9c819b13940a08289024100c6066871d00621fdc19382d903a22a02018c491074205d459c84c3099a00c2066c491074220a438e80cd0fee0c9c01b82d9106a07444d7865f1501033624883a10b0e05d426180b108ae133432f8030816318bc2258c05003d00c632583a10b0e2a042de854703ba18c41cc80b107fa06ca010c32700620c2c16c810d047d00260a28685107a00241eb84ab087203342708109010d002601381450f321a1441e865b105a00840438109028603fc07a846309ca14bc04d83c3034e012c004846d035a059c0f3861a8043076c32d83f5155e03d4010419b848a06b408ac1a701d501ce08a80728323124452c403b831200ea0c3c28914fd027608480ff028602720c1c5c104bd032e06584e082eb17a400c816282db05f4179415d82ce05ca0a9c17f02a501c60c6807082a7054c1a1415b80ea02420a8c3610365018e0318734829712940d38472827f19043f840b989aa02e209dcc2d104904d60d1823d0821042e1ea80ef07a1040603d80e504bd01c6038834081a31fc400d883e813b064404e40cb80ae059430e84b703a6056a04dc0210f31015e00a8677002a) (q (ReplayFast.packedGroup 6 0x6a00ec689003900be091802b803e0134017802b0d2600e2017c02f0c7203443b3405582ce0732026c02102590066005887300da1ebc45185e904160132009c00b041600642f4804d00260a2428e40139146004c45040518132004c3d7404b894a052c08840238016082c00c85e9035e012c14481a700460144438804d11410146174843f083e0244028804d01be194a028c0df17f50136005857b0c8e0f24242873d01d20b8c0b083610c5e03ec0d74033875a10ac27e402980660134014400d81ba0032005c0210015013e00380868017013c103805100162f440058bd480a301545e8805517a9002e005805080ab058c013805480a70e8c06b891a80a3058c085404f8042300a012c025013100060718000809b062c000404983ea0002023c1270001008e0118000808b0384000400b80160002020c0a5000100fe1418000807b1674000403387720002014c5530001009e1838000804b167c00040218c6e000200fc63f0001001e31e8001800e000200ec0510fe10006000867700021a0433e80fc8037064c438400d858a1f62004c14501e9001e33f800180021a4c003800d0002009c01980990c760bd43ec8009004a15c400e87530e6a126400f87f7003607ac2e18155014203dc2f4805905f1006e3a98735093220a438e801b0c7219944088087097e029c03482bb132600f455d8a93017e02da00fc001004e00340038033003a1d4c04c82f5001218ec3ec87350932245416d832f004206a406381eb0262279c02481d10266092200ec0990c761f6411580290fee0074232801f1622036a00fc2f50cca01a4104801e8053026417a80090c761f6448a82db0042036c181848d0996035448889df0f120e841a881d1105a204403585a302660932010c2f50cca01a40b380208037024c0aa8029023a00c41a183010036019201ec3ab03be249201ac1f100ea00c200dc15702be0fda006c01b001a1e6200dc01b024606ac0038001004e00cc349883d0c760bd43ec81db008a036a019c68f0001006e006801a8053055413f4021836607340ce8266803f059c0d981cd02f613a200dc01b000e18ec01380010fb22f340ed80db091a0354298401b800e0004013863b01b61d4c00d801f0042204200fc753003e161c24687d9077e076c0128bcd10521c7432d82bb05a20314229804708ae09f41d385410c6a196434c86f70d1e171a010c093023a01740348014803f161c3ec848d077e1c740ed804f105a0094414896b120e15342a48103074e115429b80c5067a1adc36e83cd1412169c41a401b8b0e1f6438e81db009e1d4c029801b0b0e1f6424683bf0e3a076c3fb8ad3018a011c2298457074e013c029882d1052241c2a485370d1e051c41e883502ea0d3a00dc587091a0efc38e81db0fee2b4c062804708a6115c1d380bb0572292c01288290b76150431a85ad003601a400a8811027a093a00ac015003d006e3fb882d10521c7408b81a30b7220d412a8147040a2f5a00ac1b9006100363498000800f300c000c0330c72008400080350066006c09f4001804223c40108001007e00a4006800300660b14013822b006a216c4068329000e01cc02686910132046c00a806710e60f4405081c516ba01040e881d703be01fc4fe816101f2030401e404d865203fc0a1806e807f19040194029806603fc0108001004e00d43f8803f0d22026400a8029011a03bc0218162805321cc3a0885b0d22026415c80030612192c16d88a307a208d450981d703be0b3c06086a90dfe0134412813b1386080c0518535041e03e42f78029067101360d9818d02fe024421f8070807f0084019809d12a100d63448020806700cc00980990d220082019c033006a0082019c027000200840198689094a0a243488099002a03bc01f817102c60244021814a807f06fc3c24033806600d604180868067021c34488a30d2202640198015823612ac21c80150a0d00ce439858508fe08d409482af039e09ca010c033107e036c019883f0c761f6401080dd0e6a018c0008027006a20b402681bb015205ec01f404d806620fc31d87d900421cd4013800101ba018c01a882d095601dc06a847f034e123c02d81bf0876138201ac63b0fb22d3c03b4021806620fc31c8033107e18ec3ec80270002004c04c88290e3a021c01a8753009a07ac01083e30572017c0c08835105a0a2425181bb0ec611d2026c63b0fb2033c01280130132160409b86650b760c041db816f14de012c25e8079105a07440e681bb02b2065c24581770bd20acc048875900b20dfa01ac033107e18ec3ec8025004e0004115807701aa01343fb801d088e11fc22d83a1105a12ac0358035036e2d8a01ac32900b6022401a404d806620fc31d87d9000201dc0128027002602642c0805f106a0a2425280ef037601342f4829b05be068c29a807b105a02a4048814b078e155a03dc3d7008611c202fc033107e18ec3ec80270002295425f831716ba199402f8301009606ea03bc013026e05143328301076e012c25e8079039a06ec27284e702b2065c0bb84ab01160dfc12f821d01b101be079821b02d90086050826d023a0554213809503760d0c14481948013058c157400180021e6400487af00260a9a004ca110003008400480cd000100a62d885ee8013000432080270042027c037800100121a4404280130fe2) (ReplayFast.packedGroup 4 0x9c024811b027208a40f940018042002c027802f0132003416d864718060004162801503861a0400b80030052010c01886890e82216c00d88a30922111c1e4821109fa2f6401ac053006900a601580270336011a00bcc0300390056005804f005e00041628099001a008c60182db0c8e005400b802900861a04018801d00060144344874110b6006c4518491088e0f24078821109fa2f6401ac189020d00c601584a5030d00b6013803504ba00c200ac0590003001c015800b005e013c04c800d0046300c16d864710520a7c3ec80fd0f322f3401687270386000413c8677023e00dc52c8043105a005410f88110096219441a847d079200ec27e402d8056013c014882d0322051408040238056009408d803f065201141da839a801b0084006802d1806010402d805f023202640138175007a008a02fcc0300a2016e04c80270f321fdc02d8175007b10e401e86188083300c340804f001600ac19687d901fa1e643fb8041149a2ed40a28a668047002c01183610cf20072028c68900a1016e005800d0fb21e643fb8097004500a6013803d00510166344872e809b300c10940418056002c25284ab0fb21e643fb882d106a0ae4334402d800e02640138025023600fc601802d0073063c020402d8056002c0248061005a07fc12640138026))) (q (ReplayFast.packedGroup 3 0x51402e805500ae003427340138022300c026805a80233004000800500120262006c43f083e00440484009800e00e401f40018042002c027800d00121a4c162800101760264323802300261a040018029008600c4344874110b61ebc00d88a30922111c54883c9042212d40198a890de1004e004869300390036005802b00121a4c162800101320034340802900861a2440680130f5d00260038001053e1f6441f8c03002a1e645e6801700562dc40044017809e02ec432881101320b540e88677005200b40c8882c802b00540118098802b300c000804f00561fdc41f87d9017629344c080e502090036012802b0016) (q (ReplayFast.packedGroup 2 0x1a0401480090086007401880030d121d0442d87af0036228c248844707920844078803509f9003600580070d260b14000800501321a0401480430012003400780191019003e3448006801b00ac252810e800f001c000829f0fb220fc0088c030f322f34009800b009e00ac00780990cee00a44168191043e) (ReplayFast.packedGroup 1 0x3e000c3488000800700841d980018042002c027802f001a0b6c0038693000202bc00280990c8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h58 h60 h64 h94 h96 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z914,(R u101 Z1899 101),Z2850⟩,⟨⟨(R u7 Z306 7),Z4124,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2227,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z503,Z1397,Z2383,Z3854⟩,⟨Z705,(R Z1603 u96 96),(R u60 Z2658 60),Z3971⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,Z958,(R u37 (R u7 Z1971 7) 37),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z365 71),Z4143,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1199,Z2253,Z3322⟩,⟨Z545,(R u60 Z1413 60),Z2466,Z3913⟩,⟨Z758,Z1726,Z2689,Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4078 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,Z2059,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z446,Z4164,Z446,Z446⟩,(R u57 Z1248 57),Z2330,Z3425⟩,⟨Z594,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2547,Z3935⟩,⟨(R Z809 u96 96),Z1760,Z2764,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z181,Z4102,Z181,Z181⟩,Z1054,(R u122 Z2160 122),(R (R Z3183 u58 58) u190 190)⟩,⟨Z472,(R Z1362 u155 155),Z2366,Z3661⟩,⟨(R Z647 u69 69),Z1553,(R (R Z2641 u113 113) u123 123),Z3954⟩,⟨(R Z885 u22 22),(R Z1844 u164 164),Z2798,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4045,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u37 Z1911 37),Z2859⟩,⟨⟨(R u71 Z321 71),Z4130,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1146 7),(R u60 Z2233 60),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z515,(R u60 Z1401 60),Z2412,Z3897⟩,⟨(R u7 Z723 7),(R u64 Z1610 64),Z2663,Z3975⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4065 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z369 71),Z4148,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1209,Z2260,Z3327⟩,⟨Z551,Z1428,(R Z2482 u128 128),Z3917⟩,⟨Z771,Z1730,Z2700,Z3993⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,Z1017,(R u57 Z2070 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z453,Z1288,Z2341,Z3495⟩,⟨Z598,(R (R Z1499 u89 89) u125 125),(R (R Z2563 u58 58) u178 178),Z3939⟩,⟨(R u65 Z840 65),Z1773,Z2780,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z186,Z4106,Z186,Z186⟩,(R Z1075 u69 69),(R Z2193 u171 171),Z3231⟩,⟨Z479,(R Z1366 u155 155),Z2370,Z3670⟩,⟨Z665,Z1560,(R Z2645 u123 123),Z3959⟩,⟨Z892,Z1867,Z2806,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4050 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z938,(R u101 Z1935 101),Z2889⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4134,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u60 Z2237 60),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z525,Z1405,Z2424,(R Z3902 u22 22)⟩,⟨(R u71 Z739 71),(R Z1627 u160 160),(R u60 Z2667 60),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4069 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z2048,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),Z4153,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1221,(R Z2270 u124 124),Z3382⟩,⟨(R Z572 u140 140),(R (R Z1445 u96 96) u124 124),(R Z2486 u128 128),Z3923⟩,⟨Z782,Z1737,(R u37 Z2716 37),Z3998⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,Z1021,Z2117,(R u57 Z3015 57)⟩,⟨Z457,(R (R Z1312 u58 58) u154 154),Z2348,Z3545⟩,⟨Z626,Z1506,(R u122 Z2587 122),Z3943⟩,⟨Z864,Z1813,Z2788,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z284,Z4110,Z284,Z284⟩,(R Z1123 u94 94),(R (R Z2217 u105 105) u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z483,(R Z1388 u89 89),Z2374,Z3753⟩,⟨Z680,Z1590,(R u60 Z2649 60),Z3963⟩,⟨Z901,(R u37 Z1873 37),Z2833,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4056,(R u1 Z37 1),(R u1 Z37 1)⟩,Z947,(R u101 Z1939 101),(R Z2906 u128 128)⟩,⟨⟨(R u7 Z342 7),Z4139,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),(R u60 Z2242 60),Z3318⟩,⟨Z535,(R u60 Z1409 60),Z2434,Z3906⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1678 1) 37),Z2680,(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4073 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z996 u148 148),Z2054,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4158,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1239 57),(R u101 Z2311 101),Z3388⟩,⟨Z586,(R Z1469 u157 157),(R u57 Z2497 57),Z3928⟩,⟨Z795,Z1754,(R (R Z2748 u113 113) u125 125),(R (R Z4002 u22 22) u96 96)⟩⟩,⟨⟨⟨Z163,Z4096,Z163,Z163⟩,(R (R Z1047 u5 5) u22 22),(R (R Z2140 u58 58) u170 170),(R u57 Z3124 57)⟩,⟨Z462,(R (R Z1335 u89 89) u94 94),Z2359,Z3632⟩,⟨Z635,Z1513,(R Z2616 u179 179),Z3949⟩,⟨Z878,Z1822,Z2793,(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z289,Z4115,Z289,Z289⟩,(R Z1127 u94 94),(R (R Z2222 u105 105) u123 123),(R u64 Z3266 64)⟩,⟨Z496,(R (R Z1393 u89 89) u123 123),Z2378,Z3813⟩,⟨(R Z701 u94 94),Z1595,Z2654,Z3967⟩,⟨Z905,(R u101 Z1891 101),Z2839,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R u101 Z1901 101),Z2855⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4125,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),(R u60 Z2229 60),(R u64 Z3273 64)⟩,⟨Z509,(R u60 Z1398 60),Z2406,Z3866⟩,⟨(R u7 Z710 7),(R Z1604 u96 96),Z2660,Z3972⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4061,(R u1 Z45 1),(R u1 Z45 1)⟩,Z964,(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z366 71),Z4145,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1200,Z2254,Z3323⟩,⟨Z546,(R u60 Z1414 60),Z2472,Z3914⟩,⟨Z759,Z1727,Z2692,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,Z2060,(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z447,Z4167,Z447,Z447⟩,(R u57 Z1250 57),Z2335,Z3427⟩,⟨Z595,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2548,Z3936⟩,⟨Z811,Z1761,Z2765,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z183,Z4103,Z183,Z183⟩,Z1058,(R Z2165 u105 105),(R u122 Z3201 122)⟩,⟨Z473,(R Z1363 u155 155),Z2367,Z3663⟩,⟨(R Z649 u69 69),Z1554,(R (R Z2642 u113 113) u123 123),Z3955⟩,⟨(R Z887 u22 22),Z1852,Z2799,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u37 Z1913 37),Z2862⟩,⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),Z2234,(R u64 Z3279 64)⟩,⟨Z520,Z1402,Z2414,Z3898⟩,⟨(R u7 Z725 7),Z1614,(R u60 Z2664 60),Z3976⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4066 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z370 71),Z4149,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1212,Z2262,Z3328⟩,⟨(R Z569 u140 140),Z1434,Z2483,Z3919⟩,⟨Z775,Z1732,(R u37 Z2703 37),Z3994⟩⟩,⟨⟨⟨Z155,Z4086,Z155,Z155⟩,Z1018,(R u57 Z2074 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z454,Z1305,Z2342,Z3500⟩,⟨Z599,Z1501,(R (R Z2565 u58 58) u178 178),Z3940⟩,⟨(R u65 Z843 65),Z1787,Z2781,(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z187,Z4107,Z187,Z187⟩,Z1103,(R Z2194 u171 171),Z3257⟩,⟨Z480,Z1372,Z2371,Z3691⟩,⟨Z671,Z1571,(R (R Z2646 u113 113) u123 123),Z3960⟩,⟨Z894,Z1868,Z2807,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4052,(R u65 Z33 65),(R u65 Z33 65)⟩,Z940,(R u101 Z1936 101),Z2892⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,(R u71 Z1169 71),Z2238,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z526,Z1406,Z2427,Z3903⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),Z2674,Z3981⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4070 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z992 u148 148),Z2051,(R u57 Z2928 57)⟩,⟨⟨(R Z410 u137 137),Z4154,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1224,(R Z2273 u124 124),Z3384⟩,⟨Z576,(R (R Z1446 u96 96) u124 124),(R Z2487 u128 128),Z3924⟩,⟨Z785,Z1749,(R u101 Z2729 101),(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z159,Z4090,Z159,Z159⟩,Z1022,Z2126,(R u64 (R u60 Z3058 60) 64)⟩,⟨Z458,(R (R Z1313 u58 58) u154 154),Z2353,Z3603⟩,⟨Z628,Z1507,(R Z2590 u113 113),(R Z3945 u96 96)⟩,⟨Z866,Z1814,Z2790,(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z285,Z4112,Z285,Z285⟩,(R Z1124 u94 94),(R Z2218 u105 105),(R (R Z3262 u123 123) u128 128)⟩,⟨Z484,(R (R Z1389 u89 89) u123 123),Z2375,Z3756⟩,⟨Z682,Z1591,Z2650,Z3964⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),Z2834,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,(R u101 Z1940 101),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z344 7),Z4140,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R u60 Z2243 60),Z3319⟩,⟨Z538,(R u60 Z1410 60),Z2435,Z3908⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),Z2683,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4074 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,Z2055,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z440,Z4160,Z440,Z440⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3390⟩,⟨Z587,(R Z1470 u157 157),(R u57 Z2499 57),Z3930⟩,⟨Z797,Z1756,Z2753,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,Z1050,(R (R Z2141 u58 58) u170 170),Z3158⟩,⟨Z467,Z1341,Z2361,Z3641⟩,⟨Z637,Z1516,(R Z2618 u179 179),Z3951⟩,⟨Z879,(R Z1839 u164 164),Z2794,Z4020⟩⟩,⟨⟨⟨Z290,Z4116,Z290,Z290⟩,(R Z1128 u94 94),Z2223,(R u64 Z3268 64)⟩,⟨Z497,Z1394,Z2380,Z3823⟩,⟨(R Z702 u94 94),Z1597,(R u60 Z2655 60),Z3968⟩,⟨Z906,(R u101 Z1892 101),Z2841,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,(R u101 (R Z1904 u69 69) 101),Z2857⟩,⟨⟨(R u71 Z319 71),Z4128,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),(R u60 Z2231 60),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z512,Z1399,Z2409,Z3868⟩,⟨(R u7 Z716 7),Z1608,(R u60 Z2661 60),Z3973⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,(R u65 Z63 65),(R u65 Z63 65)⟩,Z966,(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z367 71),Z4146,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1201,Z2256,Z3324⟩,⟨Z547,Z1422,Z2474,Z3915⟩,⟨Z764,Z1728,(R Z2694 u124 124),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1005,Z2061,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z450,(R u57 Z1251 57),Z2336,Z3471⟩,⟨Z596,(R (R Z1497 u94 94) u125 125),Z2560,Z3937⟩,⟨(R u1 Z814 1),Z1763,Z2770,(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z184,Z4104,Z184,Z184⟩,Z1067,Z2170,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z477,(R Z1364 u155 155),Z2368,Z3665⟩,⟨(R Z651 u69 69),Z1558,(R Z2643 u113 113),Z3956⟩,⟨(R Z889 u22 22),Z1865,Z2800,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R u101 Z1933 101),Z2886⟩,⟨⟨(R u71 Z328 71),Z4132,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),(R u60 Z2235 60),(R u64 Z3280 64)⟩,⟨Z522,(R u60 Z1403 60),Z2418,Z3900⟩,⟨(R u71 Z733 71),(R u64 Z1616 64),(R u60 Z2665 60),Z3978⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4067 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z973,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,Z1215,Z2264,Z3352⟩,⟨(R Z570 u140 140),(R (R Z1442 u96 96) u124 124),(R Z2484 u128 128),Z3920⟩,⟨Z776,Z1734,(R u37 Z2708 37),Z3995⟩⟩,⟨⟨⟨Z156,Z4087,Z156,Z156⟩,Z1019,(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨Z455,(R (R Z1310 u58 58) u154 154),Z2346,Z3517⟩,⟨Z602,Z1503,(R (R Z2567 u58 58) u178 178),(R Z3941 u22 22)⟩,⟨(R u65 Z849 65),Z1788,Z2783,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z189,Z4108,Z189,Z189⟩,Z1109,(R Z2195 u171 171),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z481,Z1373,Z2372,Z3746⟩,⟨(R Z675 u142 142),Z1572,Z2647,(R Z3961 u22 22)⟩,⟨Z895,Z1869,Z2813,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4053,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z943,(R u101 Z1937 101),Z2897⟩,⟨⟨(R u7 Z340 7),Z4136,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),(R u60 Z2239 60),(R u64 Z3284 64)⟩,⟨Z529,(R u60 Z1407 60),Z2430,Z3904⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2677,Z3982⟩⟩,⟨⟨⟨Z87,(R Z4071 u96 96),Z87,Z87⟩,(R Z994 u148 148),Z2052,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u65 Z418 65),Z4156,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1227,(R u37 Z2278 37),Z3385⟩,⟨Z577,Z1447,(R u57 Z2490 57),Z3925⟩,⟨Z788,Z1752,(R u101 Z2736 101),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z161,Z4092,Z161,Z161⟩,Z1023,Z2135,(R u57 Z3112 57)⟩,⟨Z459,(R (R Z1314 u58 58) u154 154),Z2356,Z3610⟩,⟨Z629,Z1510,Z2594,Z3947⟩,⟨Z868,Z1817,Z2791,Z4017⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,Z1125,(R (R Z2219 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z490,(R (R Z1390 u89 89) u123 123),Z2376,Z3757⟩,⟨Z685,Z1592,Z2651,(R Z3965 u96 96)⟩,⟨Z903,(R u101 Z1889 101),Z2836,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,Z1957,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z362 71),Z4141,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1177,Z2250,Z3320⟩,⟨Z540,Z1411,Z2462,(R Z3909 u96 96)⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1698 65) 101),Z2685,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4075 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1000,Z2056,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z443,Z4161,Z443,Z443⟩,(R u57 Z1244 57),(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨Z588,(R Z1473 u157 157),(R u57 Z2503 57),Z3931⟩,⟨Z799,Z1758,Z2754,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z178,Z4100,Z178,Z178⟩,Z1051,(R (R Z2143 u58 58) u170 170),Z3166⟩,⟨Z469,Z1355,Z2362,Z3644⟩,⟨Z638,Z1519,(R Z2619 u179 179),Z3952⟩,⟨Z880,(R Z1842 u164 164),Z2795,Z4021⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,Z1129,Z2225,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z499,Z1395,Z2381,Z3824⟩,⟨(R Z703 u94 94),Z1598,(R u60 Z2656 60),Z3969⟩,⟨Z907,(R u101 Z1895 101),Z2843,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R u37 Z1910 37),Z2858⟩,⟨⟨(R u71 Z320 71),Z4129,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),Z2232,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z514,Z1400,Z2411,Z3896⟩,⟨(R u7 Z722 7),Z1609,(R u60 Z2662 60),Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z368 71),Z4147,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1206 u22 22),Z2258,Z3325⟩,⟨Z548,Z1423,Z2479,Z3916⟩,⟨Z770,Z1729,(R Z2697 u124 124),Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4081,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1006,(R u57 Z2067 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z452,(R u57 Z1253 57),Z2340,Z3488⟩,⟨Z597,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2562 u58 58) u178 178),Z3938⟩,⟨(R Z833 u145 145),Z1765,(R Z2777 u22 22),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z185,Z4105,Z185,Z185⟩,(R Z1072 u69 69),(R Z2191 u171 171),Z3211⟩,⟨Z478,(R Z1365 u155 155),Z2369,Z3666⟩,⟨Z652,Z1559,(R (R Z2644 u113 113) u123 123),Z3958⟩,⟨Z891,Z1866,Z2802,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u101 Z1934 101),Z2888⟩,⟨⟨(R u71 Z330 71),Z4133,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),Z2236,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z523,(R u60 Z1404 60),Z2420,(R Z3901 u22 22)⟩,⟨(R u71 Z736 71),(R u64 Z1626 64),Z2666,Z3979⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4068 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,Z976,Z2035,(R u57 Z2926 57)⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,Z1220,Z2267,Z3353⟩,⟨(R Z571 u140 140),(R (R Z1443 u96 96) u124 124),(R Z2485 u128 128),Z3922⟩,⟨Z777,Z1735,(R u37 Z2712 37),Z3997⟩⟩,⟨⟨⟨Z157,Z4088,Z157,Z157⟩,Z1020,(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨Z456,(R (R Z1311 u58 58) u154 154),Z2347,Z3519⟩,⟨Z609,Z1504,(R u122 Z2584 122),Z3942⟩,⟨(R (R Z859 u89 89) u113 113),Z1799,Z2786,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z190,Z4109,Z190,Z190⟩,Z1121,Z2201,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z482,Z1384,Z2373,Z3752⟩,⟨Z679,Z1579,Z2648,Z3962⟩,⟨Z897,Z1870,Z2830,Z4030⟩⟩⟩,⟨⟨⟨⟨Z35,Z4055,Z35,Z35⟩,Z945,(R u101 Z1938 101),Z2901⟩,⟨⟨(R u7 Z341 7),Z4138,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),(R u60 Z2240 60),Z3317⟩,⟨Z531,Z1408,Z2432,Z3905⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),Z2679,Z3983⟩⟩,⟨⟨⟨Z88,(R Z4072 u96 96),Z88,Z88⟩,(R Z995 u148 148),Z2053,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u65 Z424 65),Z4157,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1233 u96 96),(R u101 Z2304 101),Z3386⟩,⟨Z583,Z1456,(R u57 Z2493 57),Z3926⟩,⟨Z791,Z1753,(R u101 Z2742 101),(R Z4001 u22 22)⟩⟩,⟨⟨⟨Z162,Z4094,Z162,Z162⟩,(R (R Z1046 u5 5) u22 22),(R (R Z2138 u58 58) u170 170),(R u57 Z3123 57)⟩,⟨Z460,(R u122 Z1329 122),Z2358,Z3613⟩,⟨Z631,Z1512,(R Z2615 u179 179),Z3948⟩,⟨Z873,Z1818,Z2792,Z4018⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,(R Z1126 u94 94),(R (R Z2220 u105 105) u123 123),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z493,(R (R Z1391 u89 89) u123 123),Z2377,Z3810⟩,⟨(R Z699 u94 94),Z1594,(R u60 Z2652 60),Z3966⟩,⟨Z904,(R u101 Z1890 101),Z2837,(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,(R u37 (R u7 Z1962 7) 37),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z364 71),Z4142,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1182,Z2251,Z3321⟩,⟨Z541,(R u60 Z1412 60),Z2463,(R Z3910 u96 96)⟩,⟨Z754,Z1712,Z2686,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4077 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1001,Z2057,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z444,Z4163,Z444,Z444⟩,(R u57 Z1245 57),Z2329,Z3424⟩,⟨Z593,Z1487,Z2541,Z3932⟩,⟨Z802,Z1759,Z2758,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z179,Z4101,Z179,Z179⟩,Z1053,(R u122 Z2157 122),Z3178⟩,⟨Z470,Z1358,Z2365,Z3651⟩,⟨Z644,(R Z1524 u22 22),Z2626,Z3953⟩,⟨Z884,(R Z1843 u164 164),Z2797,Z4022⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4120,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1132 7),(R u60 Z2226 60),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z500,Z1396,Z2382,Z3825⟩,⟨(R Z704 u94 94),(R Z1600 u96 96),Z2657,Z3970⟩,⟨Z909,(R u101 Z1898 101),Z2847,Z4040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
