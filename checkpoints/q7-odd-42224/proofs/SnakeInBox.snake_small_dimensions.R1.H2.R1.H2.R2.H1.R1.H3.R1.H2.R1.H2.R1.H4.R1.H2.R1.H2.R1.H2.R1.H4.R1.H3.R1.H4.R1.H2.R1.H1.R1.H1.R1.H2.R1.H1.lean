import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1717751 : Store4 := (node (node (node (node (node (lf 548899) (lf 1053944579064422562) (lf 6241820693) (lf 3211601)) (node (lf 5435957257) (lf 103366241173652) (lf 53332690001951) (lf 14228185172)) (node (lf 10330428900450345582600) (lf 139101174472877) (lf 1712305) (lf 100067101294636)) (node (lf 106113677893777) (lf 1630403) (lf 3293455) (lf 12885721152))) (node (node (lf 78582687194285503361908741) (lf 8707709976289488437388) (lf 999917328870719638) (lf 3490145)) (node (lf 12013756563) (lf 31339772813353) (lf 15101321437) (lf 105563317338136)) (node (lf 981886983952621714) (lf 34638576148511) (lf 16980599003) (lf 105565196386356)) (node (lf 12013838499) (lf 630851) (lf 3326235) (lf 16912449603))) (node (node (lf 40133852209157) (lf 1450033) (lf 14967070875) (lf 3219847)) (node (lf 99516339658901) (lf 9224227824150620029098) (lf 15906726059) (lf 102265050841116)) (node (lf 1302559) (lf 105015911309487) (lf 70927023726655) (lf 13087719478)) (node (lf 99517413499043) (lf 5436448781) (lf 3391789) (lf 15033172047))) (node (node (lf 918828891648401540) (lf 12282405043) (lf 139103322218701) (lf 11543830572)) (node (lf 84022336846697872777953286) (lf 33538661785629) (lf 139104127393965) (lf 12214255656)) (node (lf 53330676293663) (lf 96718788228421268288241712) (lf 70926889394241) (lf 13893058618)) (node (lf 10920688686960707141640) (lf 1827023) (lf 3375425) (lf 14362132566)))) (node (node (node (lf 1335429) (lf 90673421238059478307602444) (lf 14832804037) (lf 3424597)) (node (lf 11879456909) (lf 1499191) (lf 140202833862871) (lf 819207)) (node (lf 1269787) (lf 139100905971869) (lf 2056371) (lf 13087637548)) (node (lf 123708011454609) (lf 46734412161093) (lf 3211543) (lf 589891))) (node (node (lf 11074183301) (lf 7449468971) (lf 1761433) (lf 3359079)) (node (lf 46730922074131) (lf 31339772715033) (lf 15101304993) (lf 13892780056)) (node (lf 88521223397525) (lf 69823216672815) (lf 17114816699) (lf 12080242740)) (node (lf 15235113123) (lf 1679555) (lf 3522845) (lf 1695816))) (node (node (lf 40134926016521) (lf 35737416605737) (lf 53332555817045) (lf 3383707)) (node (lf 117108525670533) (lf 9224227823600260169882) (lf 9224444023324234498218) (lf 10469572636)) (node (lf 10805829783) (lf 140200551866527) (lf 1720445434923302974) (lf 116560447045686)) (node (lf 1368103) (lf 15906480325) (lf 3359031) (lf 1695846))) (node (node (lf 1433745) (lf 12550856883) (lf 121510330736797) (lf 12214919222)) (node (lf 100615985488019) (lf 106115557187741) (lf 61030076833839) (lf 1597480)) (node (lf 53330676293661) (lf 96718788228420168508112928) (lf 3260675) (lf 12483067962)) (node (lf 1400875) (lf 53331750363153) (lf 3506497) (lf 15033221216)))) (node (node (node (lf 1335443) (lf 130304007577765) (lf 1761367) (lf 3473751)) (node (lf 1204243) (lf 11437260579666835849238) (lf 140202699579551) (lf 16912539772)) (node (lf 50031738707987) (lf 35738356244535) (lf 1024101) (lf 117659287601196)) (node (lf 8265006124671490523280) (lf 112163408068740) (lf 3408153) (lf 14228676692))) (node (node (lf 188423) (lf 12819243183) (lf 123159665344664) (lf 3539303)) (node (lf 46731190542357) (lf 35737953443865) (lf 1603340847750348836) (lf 10201366552)) (node (lf 121506840682645) (lf 106115691405487) (lf 14020102025498287898684) (lf 123157382692916)) (node (lf 55528357404707) (lf 1925327) (lf 3391779) (lf 819272))) (node (node (lf 1155085) (lf 106114751783085) (lf 53332555767837) (lf 3539327)) (node (lf 7822122132367603810436) (lf 35738222026781) (lf 59930162339885) (lf 117658213859356)) (node (lf 12819095707) (lf 9371810785588751483038) (lf 140204578693311) (lf 12214648886)) (node (lf 56628003282983) (lf 15906480269) (lf 3506487) (lf 117661971955796))) (node (node (lf 1433759) (lf 12550824083) (lf 8265136760400524181660) (lf 12886007872)) (node (lf 7895918115861830975622) (lf 139100906021045) (lf 13503584176538449985582) (lf 14227767336)) (node (lf 53330676293649) (lf 106115624304800) (lf 3522821) (lf 12885450816)) (node (lf 58827831894059) (lf 15101206673) (lf 3375433) (lf 16912449636)))) (node (node (node (lf 1089541) (lf 6936768500368374268044) (lf 1540282755446259734) (lf 3318163)) (node (lf 10134659219) (lf 100617260679318) (lf 70925010214945) (lf 94568200896536)) (node (lf 120407060603027) (lf 69823350956087) (lf 827445) (lf 138550008840236)) (node (lf 2886000675) (lf 44535120437257) (lf 3522841) (lf 15033983072))) (node (node (lf 1237127) (lf 16040452267) (lf 14832853203) (lf 3482023)) (node (lf 99516071190675) (lf 1414164371814563866) (lf 1612349146650951718) (lf 10469310492)) (node (lf 8117414157133615939732) (lf 106115691372703) (lf 139104999932092) (lf 139650057355316)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 3457321) (lf 14227767375))) (node (node (lf 112710479126669) (lf 12953460909) (lf 139103053766869) (lf 10470088732)) (node (lf 30238650343447) (lf 35738221977629) (lf 139104127639725) (lf 138548935098396)) (node (lf 14966841503) (lf 70922862583869) (lf 140203706269886) (lf 12482797626)) (node (lf 95668720124038) (lf 778319) (lf 3522875) (lf 138552693194836))) (node (node (lf 1187857) (lf 103915996995733) (lf 1826911) (lf 589831)) (node (lf 10330320810210796666888) (lf 106115557138605) (lf 1958097) (lf 835624)) (node (lf 106113677910169) (lf 1597507) (lf 3162383) (lf 13893107776)) (node (lf 129204227498147) (lf 14295916691) (lf 3195211) (lf 139654889193596))))) (node (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 1531274456545656852) (lf 3342673)) (node (lf 5436219409) (lf 99517749035156) (lf 69825498701855) (lf 14362001415)) (node (lf 88520954929301) (lf 139101174472861) (lf 130857723101360) (lf 102266124582956)) (node (lf 123708011454621) (lf 1728707) (lf 3326223) (lf 12885737536))) (node (node (lf 10000375941) (lf 1433647) (lf 1761493) (lf 3514795)) (node (lf 7748434236364146507923) (lf 31339772813337) (lf 123710025212113) (lf 10201096216)) (node (lf 1286173) (lf 69823216705591) (lf 16980598971) (lf 12080144436)) (node (lf 15235063971) (lf 876611) (lf 3375389) (lf 16913031292))) (node (node (lf 40134925950981) (lf 26941189365801) (lf 14698569883) (lf 3391869)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 16040943843) (lf 105563585773596)) (node (lf 2080595991) (lf 105015911309471) (lf 70927023595583) (lf 12214403126)) (node (lf 99517413499013) (lf 14027432133) (lf 3522861) (lf 15034081376))) (node (node (lf 253969) (lf 12550840499) (lf 123709890863261) (lf 12080021511)) (node (lf 84023517438318590189256710) (lf 95509714816837451367415836) (lf 1135037413930401964) (lf 12482723880)) (node (lf 35736342732825) (lf 96718788228421268288241696) (lf 3195139) (lf 116560715481146)) (node (lf 10920724715757726105608) (lf 1958095) (lf 3408193) (lf 138552827412566)))) (node (node (node (lf 1597573) (lf 97318390292645) (lf 14832803989) (lf 3539285)) (node (lf 11879587985) (lf 1396149973103861798) (lf 140202833862815) (lf 1106020)) (node (lf 32437673631771) (lf 139100905906333) (lf 1859795) (lf 11543314476)) (node (lf 8264866511433774596240) (lf 55530505183301) (lf 3227927) (lf 1597512))) (node (node (lf 13221798021) (lf 7449468967) (lf 1843413) (lf 3408231)) (node (lf 46731190509587) (lf 35737953542185) (lf 1013431976714698912) (lf 116558433779736)) (node (lf 103914654638235) (lf 69823216672799) (lf 16846250171) (lf 13893009460)) (node (lf 8338730055520019054755) (lf 1794253) (lf 3440927) (lf 14227767368))) (node (node (lf 40134926082057) (lf 26941055115281) (lf 53332555816989) (lf 3441023)) (node (lf 117110136348821) (lf 1548349) (lf 1941613) (lf 10469629980)) (node (lf 12819112095) (lf 140200551833775) (lf 14093889002892771967038) (lf 117659958689846)) (node (lf 30239321546787) (lf 13758931085) (lf 3408183) (lf 16912449615))) (node (node (lf 1695889) (lf 12282388643) (lf 139103053717661) (lf 12482723847)) (node (lf 118209782145171) (lf 139101174472891) (lf 69826438324271) (lf 589864)) (node (lf 35736342700049) (lf 106115691421873) (lf 3350935) (lf 12483084346)) (node (lf 32438747504683) (lf 12396576851988690042896) (lf 3522881) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 103915728511117) (lf 188022797295686) (lf 3490135)) (node (lf 1812111379) (lf 1396149973036613654) (lf 8265145767599913156766) (lf 17046757502)) (node (lf 10404368998033204142098) (lf 35738356244527) (lf 1024085) (lf 123156845821996)) (node (lf 1335331) (lf 56630687899719) (lf 3424537) (lf 14362001475))) (node (node (lf 319495) (lf 16040468655) (lf 1794139) (lf 3260783)) (node (lf 46730922074117) (lf 1531963) (lf 196819964190790) (lf 10201382936)) (node (lf 121508719763613) (lf 106115691405471) (lf 139105067180221) (lf 12080414772)) (node (lf 29140078370853) (lf 1794243) (lf 3375401) (lf 835656))) (node (node (lf 24740957921293) (lf 11879702701) (lf 68725987057693) (lf 10200743943)) (node (lf 1237015) (lf 68723839311931) (lf 68726792233005) (lf 123155772080156)) (node (lf 14966579355) (lf 9371810785588483047582) (lf 140204511707358) (lf 138550679928886)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 3522871) (lf 123159530176596))) (node (node (lf 1695903) (lf 6863008549520194945170) (lf 9298167940976811344028) (lf 1597447)) (node (lf 1253401) (lf 103916399599773) (lf 17114718443) (lf 14362001448)) (node (lf 87045020344130017658339344) (lf 869299194305052832) (lf 3547567) (lf 13087801408)) (node (lf 10994736874783114616866) (lf 1008921229322190992) (lf 3424585) (lf 17046683748)))) (node (node (node (lf 4630585349) (lf 8707655931444491223180) (lf 14967038163) (lf 3375457)) (node (lf 10403094675) (lf 104465886920854) (lf 12987084341976450695200) (lf 98966247473176)) (node (lf 120409073885339) (lf 69823350956079) (lf 696373) (lf 139649520484396)) (node (lf 1306066984232058915) (lf 1477224663142154308) (lf 3195163) (lf 819267))) (node (node (lf 1368199) (lf 12819226791) (lf 16846135515) (lf 3252619)) (node (lf 99516339626131) (lf 105016045559963) (lf 7449960491) (lf 94568469331996)) (node (lf 8117414157133615939724) (lf 140200686117047) (lf 1139548160517701820) (lf 102266795671606)) (node (lf 55528088969221) (lf 1679437) (lf 3506473) (lf 14228774996))) (node (node (lf 112711552868493) (lf 11879686289) (lf 121510733455517) (lf 327687)) (node (lf 47830836387863) (lf 35738221912093) (lf 16980484301) (lf 139648446742556)) (node (lf 1318945) (lf 70922862583857) (lf 70927023841377) (lf 13087752250)) (node (lf 26940786647049) (lf 909391) (lf 3277117) (lf 139652204838996))) (node (node (lf 1140957193) (lf 99517816152213) (lf 53332690034775) (lf 1105992)) (node (lf 10330428900450345598996) (lf 106115557138589) (lf 1958065) (lf 16912449576)) (node (lf 123708011454623) (lf 565315) (lf 3211535) (lf 116561118134336)) (node (lf 129205167038635) (lf 14698602707) (lf 3244363) (lf 129205167038635))))) (node (node (node (node (lf 1106053) (lf 26941055082509) (lf 14832804051) (lf 3375445)) (node (lf 82209907429036952849055752) (lf 846776247694688404) (lf 105785658223678075989245982) (lf 14362402902)) (node (lf 10268893333) (lf 103915996946589) (lf 2056419) (lf 105564659515436)) (node (lf 106113677861009) (lf 1859779) (lf 3490065) (lf 138551351017536))) (node (node (lf 11074117765) (lf 3288719399) (lf 1843415) (lf 3539297)) (node (lf 1220629) (lf 35737953558569) (lf 15101321377) (lf 13087473688)) (node (lf 85837127663781805736280084) (lf 69823216705583) (lf 17114816747) (lf 13087703092)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 3391773) (lf 17047249022))) (node (node (lf 22541666230281) (lf 35737416622125) (lf 9224371956933029675162) (lf 3416479)) (node (lf 117110136316053) (lf 9224227824150619963546) (lf 16040943787) (lf 10469531676)) (node (lf 86441664369572614550798358) (lf 140200551866551) (lf 69826438225983) (lf 12214460470)) (node (lf 94569074278532) (lf 14832771277) (lf 3309873) (lf 819279))) (node (node (lf 9961593105864873607174) (lf 12148170915) (lf 139103322218653) (lf 12080701492)) (node (lf 84023517546408279781031942) (lf 106115557187765) (lf 1957999) (lf 12885426216)) (node (lf 53328528777241) (lf 96718788228421268288176160) (lf 3227907) (lf 117660227125306)) (node (lf 10920724719606218145800) (lf 1712209) (lf 3440961) (lf 139652339056726)))) (node (node (node (lf 1204359) (lf 130303739125925) (lf 14295802005) (lf 3359063)) (node (lf 14027071633) (lf 1396149973103861782) (lf 140202699612375) (lf 1106022)) (node (lf 32437539397651) (lf 9298023808194401632412) (lf 1728691) (lf 13892943916)) (node (lf 8265006124671624773784) (lf 55531042054213) (lf 3277079) (lf 1695939))) (node (node (lf 1105927) (lf 11879702699) (lf 1745049) (lf 3457383)) (node (lf 15944596496389) (lf 35737953542169) (lf 15772442787) (lf 117657945423896)) (node (lf 121506572230805) (lf 96114251522628260181950494) (lf 16846119099) (lf 116560312827956)) (node (lf 1351717) (lf 1925325) (lf 3490079) (lf 14362001480))) (node (node (lf 79791760605864921497911300) (lf 35737416572945) (lf 53332555767885) (lf 3473791)) (node (lf 117110136283269) (lf 35738222026805) (lf 59930565189677) (lf 13892812828)) (node (lf 14966595743) (lf 140200551833759) (lf 1720444884026638398) (lf 123157516910646)) (node (lf 56627600613411) (lf 15906611405) (lf 3424567) (lf 16913129596))) (node (node (lf 1302663) (lf 12282388627) (lf 139103053652125) (lf 12483354682)) (node (lf 118209782210711) (lf 103916399665325) (lf 69826438291503) (lf 647208)) (node (lf 53328528744465) (lf 869299194305052832) (lf 3449251) (lf 138550948364346)) (node (lf 32438613270563) (lf 12396644407632502292496) (lf 3547567) (lf 139653010145376)))) (node (node (node (lf 1597603) (lf 103915460010125) (lf 188022797295638) (lf 3539287)) (node (lf 1812127763) (lf 104465887019174) (lf 9371954918371161129118) (lf 85772107743256)) (node (lf 102815008792731) (lf 69823350956091) (lf 1024053) (lf 11543543852)) (node (lf 2617548835) (lf 98530627489893313900199942) (lf 3473689) (lf 14362894422))) (node (node (lf 581639) (lf 11745452199) (lf 6376087579) (lf 3285391)) (node (lf 46732801155093) (lf 1414164371881812010) (lf 196819964190758) (lf 138548666662936)) (node (lf 121506572181645) (lf 140200686117051) (lf 139105000063196) (lf 12080431156)) (node (lf 24741763391493) (lf 1925315) (lf 3408169) (lf 16912449608))) (node (node (lf 24740957888517) (lf 12953460911) (lf 139103322218715) (lf 10201653272)) (node (lf 30238247673875) (lf 33539064438813) (lf 16980484331) (lf 10469802012)) (node (lf 12819095703) (lf 9371806279240076607646) (lf 140204511707326) (lf 139650191573046)) (node (lf 56628540137507) (lf 663631) (lf 3359035) (lf 14227898452))) (node (node (lf 1695919) (lf 1482805) (lf 9298167940976811278492) (lf 1105987)) (node (lf 18143619768341) (lf 139100906021037) (lf 17114718383) (lf 15033172008)) (node (lf 88521357631641) (lf 106115624206496) (lf 3383707) (lf 12885491776)) (node (lf 102816082665643) (lf 14430150867) (lf 3457353) (lf 16912449638)))) (node (node (node (lf 4630618117) (lf 8707709976289488486540) (lf 14430134423) (lf 3408225)) (node (lf 14161191059) (lf 855784546461073558) (lf 12987084341976450596896) (lf 100065759117336)) (node (lf 120409073868947) (lf 69823350956063) (lf 17114833147) (lf 100067638165556)) (node (lf 11208532131) (lf 1477220814650114056) (lf 3244315) (lf 1597540))) (node (node (lf 1630343) (lf 16040452263) (lf 14832853147) (lf 3449251)) (node (lf 117108525670547) (lf 138001528627387) (lf 16040960235) (lf 98966515908636)) (node (lf 8117414155484147122316) (lf 140200686117039) (lf 139104060407996) (lf 105565330604086)) (node (lf 55528894341157) (lf 5436448837) (lf 3522857) (lf 14362001487))) (node (node (lf 95118293049477) (lf 12953460881) (lf 139103053766813) (lf 1105960)) (node (lf 47832447000599) (lf 68723839311917) (lf 16980484269) (lf 11543085096)) (node (lf 53328528793629) (lf 70922862583841) (lf 70927023841345) (lf 12482838586)) (node (lf 89462576903014139050622984) (lf 1712335) (lf 3277119) (lf 123159664394326))) (node (node (lf 2214731785) (lf 103915996881045) (lf 69825498701915) (lf 1695879)) (node (lf 10330428896601853558792) (lf 139101174472885) (lf 1941713) (lf 17046683688)) (node (lf 88521223381137) (lf 581699) (lf 3244303) (lf 117660629778496)) (node (lf 1053937981860438178) (lf 8043744303020015894674) (lf 3342667) (lf 1053937981860438178))))) (node (node (node (node (lf 1204357) (lf 90673421238059478307651620) (lf 14295916693) (lf 3391829)) (node (lf 10805715085) (lf 103366241058964) (lf 140202833862875) (lf 15033491552)) (node (lf 10805780629) (lf 139100905971885) (lf 2056403) (lf 11543273516)) (node (lf 123708011454617) (lf 1613893) (lf 3522835) (lf 139650862661696))) (node (node (lf 13221601413) (lf 7449485359) (lf 15101255833) (lf 3539301)) (node (lf 15944596496403) (lf 35737953558553) (lf 123710025113761) (lf 10201137176)) (node (lf 85837127663781805736230924) (lf 69823216705567) (lf 17114816731) (lf 12080185396)) (node (lf 15235080355) (lf 1695949) (lf 3440925) (lf 647240))) (node (node (lf 40133852274697) (lf 35737416622121) (lf 1810525) (lf 3359103)) (node (lf 99516339626117) (lf 9224218816401005428890) (lf 15772442795) (lf 13087506460)) (node (lf 10805829787) (lf 140200551866543) (lf 1720445434923434046) (lf 13893025846)) (node (lf 98967120789636) (lf 14832738501) (lf 3391797) (lf 1695844))) (node (node (lf 1302673) (lf 12148170899) (lf 139103053717709) (lf 12214255623)) (node (lf 100615582834835) (lf 106115557187757) (lf 69826438324327) (lf 548904)) (node (lf 53328528777233) (lf 96718788228421268019740704) (lf 3252619) (lf 123157785346106)) (node (lf 10920724719606218129416) (lf 53331750395977) (lf 3473729) (lf 15033204832)))) (node (node (node (lf 1335431) (lf 103915728511141) (lf 990909030104334484) (lf 3424599)) (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 140202699612319) (lf 16912449543)) (node (lf 50031738724379) (lf 1564735) (lf 137454121795762) (lf 116559775957036)) (node (lf 8265006124671624741008) (lf 55530236715013) (lf 3375385) (lf 14227767363))) (node (node (lf 73735) (lf 11879702695) (lf 1843353) (lf 3506535)) (node (lf 29139004497941) (lf 31339638497305) (lf 128658095751330) (lf 123155503644696)) (node (lf 103914654638229) (lf 106115691405495) (lf 2072701) (lf 117659824472116)) (node (lf 24741763391523) (lf 1794255) (lf 3178785) (lf 15033172040))) (node (node (lf 83572078723204) (lf 11215841098488869093392) (lf 68725987057749) (lf 3506559)) (node (lf 6641530511650192507012) (lf 35738222026797) (lf 68726792478765) (lf 116558702215196)) (node (lf 10671579287) (lf 7084410014100092207262) (lf 140204578824415) (lf 12214632502)) (node (lf 30239724216359) (lf 14832738445) (lf 3473719) (lf 17047347326))) (node (node (lf 1433735) (lf 12550824099) (lf 9298167940976811344076) (lf 12885426183)) (node (lf 6715326495144419672198) (lf 103916399665309) (lf 13503516619794991923246) (lf 1695784)) (node (lf 53330676293657) (lf 106115624304816) (lf 3482023) (lf 139650460008506)) (node (lf 58827831877675) (lf 14027432081) (lf 3227975) (lf 835684)))) (node (node (node (lf 873787397950718084) (lf 130303739076749) (lf 188022327394326) (lf 3244383)) (node (lf 1234000593027235859) (lf 104465887019158) (lf 1843297) (lf 10200875032)) (node (lf 102814874558611) (lf 35738356211743) (lf 827477) (lf 11543560236)) (node (lf 2885984291) (lf 113263053914246) (lf 3490073) (lf 15033172035))) (node (node (lf 1122439) (lf 12819226795) (lf 14967087323) (lf 3309935)) (node (lf 46731190509573) (lf 1414164371881811994) (lf 196819494158374) (lf 139648178307096)) (node (lf 8117288054694580748428) (lf 106115691372719) (lf 139105000063164) (lf 138550545711156)) (node (lf 55528357437477) (lf 1925339) (lf 3424553) (lf 17046683720))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 123709890977949) (lf 10469212167)) (node (lf 47830433718291) (lf 35738221977645) (lf 15906726061) (lf 10469818396)) (node (lf 14966579351) (lf 1581121) (lf 140204511576254) (lf 105565599039546)) (node (lf 56628540203047) (lf 647239) (lf 3391803) (lf 14227914836))) (node (node (lf 927837191354318982) (lf 11363464596172608667668) (lf 9298167940976408625308) (lf 1597575)) (node (lf 13745439023113) (lf 139100906021021) (lf 1958125) (lf 819240)) (node (lf 106113677910173) (lf 106115489988768) (lf 3326217) (lf 12885549120)) (node (lf 102815948431523) (lf 14698586323) (lf 3490121) (lf 17046683750)))) (node (node (node (lf 2483200005) (lf 8707709974640019669132) (lf 14967038103) (lf 3440993)) (node (lf 10403111059) (lf 35737953558581) (lf 12987084341976316379168) (lf 102264782405656)) (node (lf 981871590655615122) (lf 34638576148527) (lf 16980599019) (lf 102266661453876)) (node (lf 11476967587) (lf 1477224663142154248) (lf 3277083) (lf 1597542))) (node (node (lf 22541666164741) (lf 16040583343) (lf 14967070931) (lf 3187075)) (node (lf 117110136283283) (lf 7010609527555859234970) (lf 15906726115) (lf 100066027552796)) (node (lf 8117414157133615890572) (lf 140200686117023) (lf 2089087) (lf 12214362166)) (node (lf 55528357404677) (lf 6241787981) (lf 3309867) (lf 14362992726))) (node (node (lf 112711552966797) (lf 864788446912544912) (lf 139103322218709) (lf 11543085063)) (node (lf 47832446984211) (lf 68723839311901) (lf 15906480301) (lf 12080021544)) (node (lf 53328528793625) (lf 96716463925156082222497824) (lf 70927023611969) (lf 12482895930)) (node (lf 10920724719606218145828) (lf 1695943) (lf 3350935) (lf 14362116182))) (node (node (lf 3288473609) (lf 103366241173668) (lf 69825498701911) (lf 14227767303)) (node (lf 10330428900450345598984) (lf 106115557073053) (lf 1941681) (lf 98967589650476)) (node (lf 106113677893785) (lf 1614019) (lf 3260687) (lf 123158187999296)) (node (lf 1053944579064430763) (lf 1744981) (lf 3178833) (lf 1053944579064430763))))))
set_option maxRecDepth 524288 in
private def p1717751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d92484c2e706e70cd41b946298c9218a2483c4f309ae140a482c339066e01da0dec1bd03661bda23bc34b069a01da239c477075611ca262c4c503f9240e23d84129203156c2a448ff81a6105a437c49b0c1f21bc30748fd89b614d22fec8230b650e962fe83a491f7098c176828491f303fc45f836891e7111c29c489787d20e7a439c299052e08ec439486d8c3e127a3fec2fb050d16e6153831106be207c2cc45b781b20354408459981ba0a322c9c393096d094612b825100ed15ee31e85928ae715cc2cc456d8a3a15b437e456f8af601922b6c51d0f9e1e9444b84db0a3a23cc35b87fd11ce1f6c3d287cf0a461dbc284886d05961edc3f9804b0a321ce417e83070f0e1c6c12482b1036e079c2db85b90ada15bc2f2859506be03fc187831101a60a5c3aa48f783720abc2e3c2770b8e040247ac7390a321fca479c51d11ce10b43ed47fd8a3a239c3ed87fd085a1ada402c0cb05011ff628e851f0a42148c3d287cf112e239c3ed88050ffa10ac3f647fd82b61f3c3d2816502de1b6c3c387fd06060dc41e8813b02a204fc04d812082a7054c09048f18ade16e2477c19d10c9206e28480110132206c14c823b052d23b640a81e691d718f42db48e98162234a473c51d11cb145c3f948e386ce205640a85b691c303ac14c48df85a2058c1b148dd8202236e2dc86390b2923660b780fa918b027c46248d788a223561c684028ffb1ff4181853c91a70594468c04b0201233e180853c919b138429e48cb836a079a464c2cf06c1231e0e484b6863f073c18f828a918b053c09045978c46165a461c299052a034c18780fb11830d7c45fc8150b2522f60e9828a917700c4019828e9173074c0ef48b783a6078a456c45911591836324860c916b09a419782c29167026c458c43d023d22be17285dd84c609fa196c065065a15fc31a85dc915b0fdc20748ab85fa2162454c2fd0a71182612e825500ed06463208562831b0634033819080fb01fc03e836687370e74040839a868718f4304434186460a320fac1f500ee04541a182c283eb07d41a045f98bf20e921a0c3410581229e4348368914b0d1c1a48076914712242ab48a183ee0b1a43bc33110ed227e23f854891170b0c163814b1115227617b853891370d1414b48998a3a14e244bc51f0a420ee244ac46b060614e2449c33d067e01da448c51b0a2a1f62447c87d0e5a223628b8732911708dc03b4889860e221e0e08284910b070444045a58c8a1692441c34d052d0f1e1e483c70a692206183827e90ff147429a487d8a32146c3ea487b8a520b2243cc33b0aa921de199807690eb08c4439c14b00ed16a62b985a890e3137429b486f8ada187a436c5370a7a147c402459b8b1219042cd45c18c8a1702435c26701720a02434c2771002178a415c82b0b49219e2918263058d1e463c8801690131a043dd807681470fe4051475b8eb619b400b45758aea20243d548558c8e0d92425c31110412126427861a908720742d9482982a6047a2bac4230f5a212c079857510aa19ec3c5841110521d0c06e884901961b2437587b1055214443da80a50856102c3d7853902ca147407d87b71086163a424c57510aa19ec3d4878b050e0a040d085090a1a1ec400b851100561ed4207853709aa2012414c26110ca09fc140819d109115d63c588550cf615d4066801701961b2406286a704f20294165842b0846101c3d787ad02ca209c3da82fd05e21dd43ae88290f6e147428781a710ca1d0c18880dd054e218e14680fb0b931724324858e90530c542af847f0a9219442f58828905b01941d2857b0c8217e22bac575105a1dd242bc3b708e915d616588550cf615d43a18261050610b40d6885710c6108c35386eb0f621c2c158851104921ed4178875d10ca07240ef85b70ada17941af830f062a0a5c3db80f10a3a055c2ab4865852a0a640aa80f08aeb15d4153884a8aeb15d4431c7b10a221ed418486c902c6212e21686a68aeb215c38582cb0dd61ec412485110f6a0bc43ae831106be17842ba842d0b92108c353884b051921861b1881f0519217e21587ae90bb148c42dc46b0a71216628e853690ab20dc42b88550e1520b617e882c90af0c1c4164855817e080c133885390320a0a310c6230c4120de13380bf0501191e41b86468ba715cc2e9485188a205a424d484f8c92191a426c2b106cd212e06e87ac909300a400b484784c20a5a422c5230a1d18a631484b4908711fc420c5750c1a105241fc64b0b9b18f42e6483d8c9620ee31e860e90730fdc28748378c9217822e3c5c70c8a164241ac33b0aad160e06582848ad701942b585829067114c24d483182f6062403b482f814a0a02416c8270f6920a60b7882906c50886110821d033e0802415c6450bc5190e322864290530ac437548278a221ec2412c4f70a69208e324862890430a9412481d306be0a2c40fc5e1103b19242e4481b802e076404c82989033001c00881c4902f068c25748158c7a1792409c127024a0154086810b1023000c03285630c8215ea2b3c0030acb159c2b2480f8e4e203628c87b090170fec21048098a2e1ec22f5c5730bd5201e28d8726900b116423383b88c0f191430345fb80060e942b2863b0bf5200e22f8534900319142e343b5876a005a3ffc0dd082d1ff622e846d0771112e225847b09351fee14f82a70d35) (ReplayFast.packedGroup 6 0x2c408080fb007e01143cb8451093e100c1ea837b0dd11e5e3cb87c10dd11e7629c853d0a3e14842708641802a1902363c6c70f3a1b7c37186e10d721bec43d86a50dc921ee34b80b10f1a0c440b188df0bc2178c2f285e9103a181c2bd86210b32040437984250dd61bd4228849f0732100a3cec6c70f3a1c6437f86990e021c9435287048e4b0aa435d87730e491e76363879d0e3a1d4c34e873b0d7e206c436c6a50e79206e16a80b1056209240b183690bca15ec08087a780961d0a3cec79d0d6a1a7c34d86950f4a1a9435047a58f1a0c4416a824906c2178440e88bd0d651e7e28b86b08f3b1b1c3428052863f073c3cf4053863e014c16a879d0db1014e3d2831f00a61b623d2c31f00a61e7635e86a50d850c7e3ab876d0d4a1c7a029c0b10552014c3da868f0f421f2c025831f0fd610943f180dd0f3a03f43fc858f103a18342cc82c5061e11e42ac84f909550c7e02580b1055211440b287a680a702c418f80528e13012c3ce431f8f4a0aa418f80dd0f3a03f4473858f0a72207430682fd0b320b1438487388f4b0374154877500961e7407e88e70f0e163c40e860d0b320b14384c30f08f2155a029c709084a1e9440d8053063f012c352872680a7059422880b1055204042c785910b2a15ec40e85a50c0e23c430f81270806126c029805506f60f644368663063d21b615482fd0a720dc42b6830f0f221e7434085b69037059422880b1055219bc3b887770eea012c3d3c8d30b1e16442ca881d0b4a23c40938053063f1e4418f88128f4b1dfc35287308e131df4352872e8d0b09243b982a90e4a1b0432b86cb0d8a1b24188804b06c217842f285e9103a1754427857b11d618842cc86810da21094369816f0e1203fc05480b301b2159430bc685090b03642db856707d2185c24f849d089212122b2c2b5056e15240f684350ac91e8e2ce811283d707ac408479f839616da3cec0fd0b920d023ccc5d10b0e105a3cac57b10d91e460e581af03c51e3615282a70d2d1dce3b986bb059e1b023c5c5170ded1dce16882db0e051d060f682b48e4b02c40b187098e120c44381875d0492012c1b488bf02011c261b185e10bca20742bd80fb020200fc02580450f121e9c374c6810b6e072c14546c78ec61cb435586f10fb21d24367870f0d261dec352c2fd0a7a13fc1bb469385aa0aa43dc878f0622237c0b182490bc217942f485b9103a15ec47587d10d0210943d587d30096234c07f80ad010a1a142db408580a60fa40424687836e079a342c1cb035e0772340c1cf051519f617e82808cef1bb437388108ceb07dc48d80148b5f09c42d780128ce709a41a2887a8ce309c413783b28cc30f341e4840e8cb314a4160411d887a14b408e865584de0b1a322c50d081d047629683b3023a09c4163411d823a0eca320c0130c3118fe1bf840e838f087410c84d7002a002c0e3463d802618b231dc00d103507d617981f4802f1a1c00b46398d2218f231ac6550c7518ce33486388c5b19c431a46238cca18ca30cc6810f21184e342862c8bf31a3431145f78cb218622fac68b0c2517ce34985f88bdf19742fb45df8cc217d21efc67b0be50ee633e83b8805b00b42ef4381807a0e021bcc67506f1013e1ef804e872b19f42f7437d87ae0df41ca43b98cee0ee200ac0150771002e00583b88027004c1dc40178f32005a31ec7a3002d18ee35280168c731d0400b46358ee6005a319c725002d18b63ca80168c471e7c00b46198d8e005a309c79d002d17e63d280168bef1ba400b45f58e12005a2f9c78b002d17be3c680168bbf19cc00b43b38766005a1c0c381002d0de61bc801687070e0c00b43a98752005a1bfc37f002d0e161c280168b43177c2d045778bbe15da032c61900c9000e31a80028bdb18d4319458b8c76162a2ebc63b0bdd170e32085f88ac719042b145718c7e15c204bc5ed012d00862f680208b7b17b42de45b18bda170a2d6c63d0be5066e322819a8b5719142eb45798c4615e2042c6230109161e31186128b0b188c2fb45818c7218b22bec6390be9066e2d8819a828b16ac0a245798b5a051204bc587012d02162c2808480cb160403245718af201922b4c57d00c900862b88020800715a4001481385aa204a1b9c88506e5206e009881a8b6f00c42db41f584d207d2425c2cf109522261348296910b0964484487584ca2222070c03101c113c61ed84f087d70f541f544ef87b613ba242c3d909090136017804c872b00d41ca43ed87aa0fb2072c03101c9205e132888487e70f741f940f1807203c2077c03901dd076601d81d8892b0f8424a43fd87060ff21c8c37f072112be1c2881689270e14257439787c2124a027c381072d00de01b804e898b08e4262412d825a22ca2c4c33b06e90b1606e841483230b1403240e381c6000c0c885888c93037414745638ac6000a100c201043117662f685d88bab19242ea425b811621d2129c25b04a601da48dc52b0581159608980030aca167248cc5090aad245e21d84370aad24561e683cf0439244e01c803b0539244613482f30b5d243e13485af8a5607ec160457f878a0f34281437385d20dcc294833505d209543048115057e0b0c13784c50aa905ce03281730af218fc2d7406780d2019c1aa42c58c6a15fa15fc2c50a120afa486c1b90e29242e21d843d05851dbe3b3876f08fe)) (q (ReplayFast.packedGroup 6 0xddc0e287790029024e3cf82b11036230c04982cb060e0c2433d82490e2a1c2c38886bb0e2e0e34025816301620e4c2f6467b9252058c2dfc5170da9024e46182610a7a14e422680930502147c290856d035a0c5449585bf04921a122dfc26105620d842f288eb03ce077c02581c90b7e19ec05d886492570b3c342c4dd0d09230e158842511860b2c1838309110a24a412487130e161aec47480b108a21c5446ac5910c0e2352494c26105620da42f2857b11d623bc02585be91871094130853d0a721134140851f0a42029401488c30ec2136c15c48c38562137426d8685038a0924167819d002a230c0b787c290371cec493830706121c0440d86be924f14f429c84d5124b136c290887a924716f42b988ee90db21b438e409384c219b4104844d01260a02490c315113d13be39584ee8d1f1a3c14148ef84c2079c0f281ad03920a0c14c80a501a603f22dfc2b10d9216fc0b180b11079233e14a829902aa22ce04c80f0910b05bc0b186d290f71d1c00a800b002618ca41ec1df0392230a3e5c8d90f4b10543cec60d0b1d1e5e14c823b0e1306740ec469184760762347c011001203422dfc1ad0e4e1ec413081b711021c2a226c26104fd065e41e84128143112422683a4812700a40e2801111dd022624b843080c70fa41f3822880a7018c04987d90d6a146c3c2873701120be417d80530e3102263c287370142065c3fc86910f9a0ddc1b88893067e095c044871900a604fc09d80c7017618e409082650a4e110c13f81a30a1d028605280b10db20bec050813f004a1ff20cbc76d06460aa43e587a10d1e16fc3f581970b9617442e686070b2e192c0b685490a8e1fc43fa87b509da139c46a844d0451065e15481968b7f0aa421287e30f6a037438442b9801622120f9c065032216fc2cf81f302260ae2114c47d090620b20b6c04502da0402049c063012621f411446a5807e078a21ac4350f391a1638684db0d03002c491463d89ba233a30bc0130be908a611484bb0d4a1bfc39685650606014a2b2c72b0a7a14e426a84db0a4213be00a80130016188a25dc77b090b145c3c043f3802a004c005862c84530844390872b0602233c29c843509b2138429080150026188a108c3070a7a14e4284822906ee084444042298a72148429e84e109b21de421a80150c79024e35086a501261a6a031c87d00c508263b0887a8127146c35540638f1a08243ec86b50eda1cdc04987190d0a1ad418888c90bc220742cc87e30baa0b3c34085e90c421794475857b109e09243e587a10d1e1f6409184250f6a1fac025816f01fe040406a80b30c2e159403186e881270c4435a878d01261b6446f85e1103a065a049c3050f4a0c443c68093032f22f43fa4093860a1ad42e8858701261fac21287e30f6a037420b83930fe904662a382b9045212ec032863709dd024e40e85e10ba2048c18886b50fb2125c0b783670482093412380930232104421841198ff2125c31085970f9a1f2c3d0868f0f6a012c46880ff014a02a40598139027e121402b805f03260fcc31c89070232004a049c5cd0c9617442cb85cf11e2172c2d587cb0f421a3c2a48547090611f403281910c6e167c3da80930096234415c80ff016612ec2db84ef032e22da363c265038209fa050c1390502028413286388bdb1b1c080420984121e5c2f6487b886a22ca3d2c05d018e04fa3cbc30b0d251c9613380bb0501024e089809301aa03ea363c5950afa0e72349c4dd0a7917b610485ed0ec21a4c38f45ed841217b434d86a90d270c1c21a887a8bdb0c44104878d0bda21ec21a83070e5a1af4058816311be17942bd88d10e4d17b61f083dd0f761b342558796886b14e429e851f0a42138400542098bda1a4c10486c70e3d08263c68209086a1bfc363c309018e04fc01282850a1214e221ac78d062223242f0881d117a10d41848734886b0c4446485e1109e175440e8539086a15b2349c6930e061d8c342869e8d271a4c34c87a50d291a4e34987250e1d1a4e34286930d9d17b636385ed074e01ac03983af0e560184184813f027602ec09045ed8bda1c7c18485390a7a147c29084db110917b63c685ed04131a6434d86a30ca60c2418888c90bc2213c2ea881d059e048c29c853d0ada132c4908341041202540a181b50ac917b6188878d0bda0c2437f88c90bc2207445e8734886b0c4434088bd0682151c2a480d501b210d22f6c3110a7214f428f85210ada17b440e85e11192136c491c013002a177a2f6c311117a0d0414580d501b2073c38b88c90bc2175442785470a9210d609182cf12420ad421a81ef0226167c2f684ee84130924167892106c204242f1813b0b820144104492184920b3c1b082b70b56178a48fc81d1179232612488c88d8f0a243634909917a210c0ef46e986460aa4374834090f71e3448f892110f61b643b680b105a2058c18883630bca15ec46887b490f721ec48447978622058c46f85e10bc617942f4881d0c0e15ec310879690f7248c43d86bc92470c44058816311be17942bd88d112460c1c39349238162234429c853d0a3e1484270801500260f7a490c72d0fb20c1c3ce491f8d6a1a6c18385390a7a147c29084e1123b0054009863492131c7c18388b38a7214f428f852109c2221600a80130eb521ee18385390a7a147c29084e10f83005400985f68f2f) (ReplayFast.packedGroup 6 0x26de15689b6938b188c156862c937326e403b49c387c60f842a949c18ea626fe2898748937b0c8c14949bb8e420a8c35049b981d20a5a4dbc7fb0e3923862af889e855705bc15888d0829f053c07842a185421b94156869685430aac15786a0853f0a84372829f0dc10a8615582a10e791f0613688e08d9b1b343e048c7872611fc46341ab846e08ec0d5435580e601d41aa49598a4e2562213c8bd0b321aca077c3b9002600541c183810c261224210842701dd26ce00a89b2936b074c3cc49b38026002c1dc8273126526c619d836e935f0c142c144b5844e089425a49ad88da136c29d49ab830205dc03b49a982de15841b449a7839e072c408479981ba1e624c2c985096d269613282670eb521260b7889f01fe15cc32845498a92212424d447b890211ec41649a38676182427d89a190f2156428481571105267e2ac8527072d24660a4814d123125f60c08177120a25f23cac79502012676427890093370d8c45f80fe93330594419460f8c1e104a48cc919052d0d8616e8360932719ac20c497d84a20dba491c30f06bd237623c855284130824381484d82de2132463c4b30fff18bc2c384128ebb0bf449c47598a3e14da147c28f0b9203f2324c1d30c911b8e26d853c8d3f092445c42b98eb20ae438f85190ed10ae634f82b9017e03343ad469f8d3e1db428887688d3f1b8c15c80a50ed21d7428c85170e3e1d8c06580c50d821a7c02587ff060e0bf43818757036e0ac40b1824911ba079a3ffc761118e136c26a87ff002a148429c48c78a6e14f428f87ff8ec211644c9476f8a3a143a3afc16501f50ae615c87598ec6145c3b4466d872625f2335c5870c5d174e2f2835e8813118429e43c788be14e21cdc04b062f079c46d80fe85731da428c871f0a221db415c850d0cfa1d5c1fa876505060a040d682cb060e0c2438186c10dc609242158767085a05a434f875d0562012c0f385bb11d6165c2f280ff06be034c06e830f108e1cea15cc6e3062e10b434f875d00961da4288876d0ec222b420784670572147c21187650a321c7c336839b0e7609844b5867d0a1e0a043ab81a3060e0ac43b58703038a0e4c12480071246219431888c6873710b434f875d08461d9406e82a913321daa18bc75d070e1da4288876d08561dac18b84230eca0e4c1cd851d0ede104c308842d0afa1a7c1ce804b0dc50e6e3b485110eda1d841e382b909aa102429a43178eba1da41c385110eda10ac3b385190e3e19ac3ac875f075611642908391003200ac216842312d61a7c3b2873b072603743ff86150c2214e445485730ba615f42c083090eae0e6c25b84b30d8205bc153822b03aa03ec2cc80a7062e20424ccc1d30f330e4c3cc4997902a07924cac8ed06d1264e23382b8864f0c9c1668736932308ec11e8554931b13bc1558640846b08d44c6498f84e2045c16142c58b3225c4162498d834a07f24a6c55f1299262e01480d08f2f1e5c423498984c225ac4238299033a0cdc0ec4987829203ba4c2c5810b9d260e01f80ad02012606130829892ff036c06b8810917306dc45c891f0b6525f60e982a512f712dc31885d31179251615481d3096a13944a2828a92f315ec30f49678552259a4bbc26101fe040406980a5053225ac0e481ad03b925d612c82f906ed25ce15880b102c623424b1c2f912c51e663cc828e92e3161c2e849658dae031c4b2496f8d7e031c319496d860a02ec142496b84c20a0a4b4c2a905621cf24b3c323113e20fc2cc49658dae02ec2fc496386e20ddc12b88928643031c05d861881b30364190496189e614942a944eb89d6151a4afc33b052d25761338632917722ec333495b8f8a1e6c344882c92b30fec287492d85fa22a4496853c92af148432049558c1a105a19cc37706720dc2465c9550ace00fc4654955835e072c0ef431f85160c7c146486d90da03fa0cac1e7032a0792436c86d03c90c86190828c92a7098419d829492a31f3400a800b002618e24a7c5210bcd25360b783628bcf1eec2f3491d8a42147c354800b1239252e28f85210c2d252626d83f28c2f1f1c26d80150016185a4a3c51f0a4213ba4a2c30f0aa9250e19583290add2476354851f0a4224724a0c2d102d20d8a49fc0bb018e18d249ec449093524ee018802f01fd24e61308280926f0efc1de8402926b0c1c18486ba92670e0c1c2850e87ab0f541ec849c926322f408c492f8b2e0402486c24706260d82108c4830421014e029890c925b147c29084db0c831bbc320464d8c9a1604259492b8682172446c492983860a1a3e5c0dd08fe1f2a486c78b0de1235613082cb059e0b4422682810dba1ae401480bb102e17ba320c00b002a004c2f7405380a61f641d2c5170fe10ce619c8608864f098416582cf05a2113414087190db2070c0e080bb0c710846193854881270e9406d856a80a7014c04987490422223a2f3c00b0c8110d618a88de84231aac3b184350e1e1eac3ea804b036e179c3bd82fd0421179e21a870f0562092416781e711e2179c1b4836102c60c54367856d11870c2429c44358f760c1c21a40938a36024a436c1c901a60a721f9c77907e5206e28b87148f83002c3e0467b836624322f6c31b063a15a2049c0530126223a242c0b108a223544744093812621b410882fd0909084613082110a7a14e4226828109fe135426d85210052))) (q (q (ReplayFast.packedGroup 6 0x1f0c3e3842b114901ae3e3806b06aa1efa035c7c70a221f34208807507c60f74039806b0ef2125c37787a90f921aa44d287470862012c28182590e1a1f1c1d783b1074e22d43b081c70a6e14f4284846b08161b3433e816505aa1cac05788f6838f0bf447140758f8e10b4452406b86ae1f1c32a87cd00ea1d1c03588e280eb1f243d486ef00ea1f0c21287bf134a282a03ac6ef07c60f7403986550f9a1f240e983e10f52140c12089bf0f9e01d42af83950f7e10a40e386a8872b0e4c4bd425f81a6106203ac357075e0ec41d386ef131a0ac415286a90e8e01ac3dd87cc80d701cc03a806b07ba0f8c281825f060e0e5429b47bb885a1eea4c5c1b304ed22e6188894090cf0bc414043e187c20f8c4334671849226a2299c40f00560e421a9c1d3052107fe06589cc82ff0bf4226898b127101ce3e386ef03fe0ebc03a807307620e9c4da84e309fe26fc0bf88e304c20d4c33882fd0a660d44423829503b200440d3819d0a1e0a0c20e840707f919c61308073089a0a0401481c5033a0a6408288b306ab108c45243538a460bc429c8671058d05fe3e4835311c61c340bf82490ef20bf41b74353937e01d4039835306aa238c17e852304c614e4163812d0cf905fe3a3870d07c20f8c0bf8779054a22e4433c30f0632270a0bfc7470e1a0ebc03982fd06ee0dbc18788b905521aa4435817f023e26fc4338354936b0ebc26e89b48f77144c3dd43958a1211340e181c1050218ec1ca49b58a2226d2505c42f0d51279619d8558938715643e749bf8a3a270a33ac1630b7119c6096828083ff0ebc03a83b10ce2137430b81ff03fa067c33a82f111c7146439548a58a2e1eea33ac5190bba1caa338c7cd0cab14443e344c988da117400a42f388ca14e210bc51303eb14443ea40b58faa02d435841ab8a221bda09dc1f505e607dc0d5813b09be087a09dc13b0382223a0fac2f3001e002433881f70356005432a8115137e003c004867109ae00520e3c16f0096238a0d5c00f001219c4179805f035619d209dc26f135e07dc00780090ce20bcc09d8675057e017c08a8253038d04ee00781ab03ea096c09d815104a504ee0fb800f001219c4179813b0caa11a400a41f5835609bc4d781f7001e002433882f3038d06ae0fb800f001219c4179826f00be015c00a8877114a12b432a852b02a207d41a981ab047e085c264421d89c2136400a41c7843a137c0e349af838226ba4dfc2530439229e0578163114d25be28e83cd8a6e0f3429c40498092225a493c32305152496131828090af0eb442b48a188b2119c43d467185e6046c29686711141196619a86588ffb11944738538889f0a1c13f826512dd008e33487470046056c0c181810e9a286418788930eaa249c49287530ab61ff43a4844f0a9211fc4df874a8ffb249c50580cb13ca1ff24dfc423137d2496505853d143a249450749e5850227944ae4a1f8a52271a50cc0230cd21d1c0bb860906dd008e50580230c7a1d4c50c89750047008c12e8376924f249c50c8752924f282c493406189b621ea011c3770e8e19a450f8a0b0c120dc40a8813b004601841e889ef142d287e5058139143e05441b84a1f8cd21d1c3048376943b135429e495d84ca257231bc0650c6d282e50a8a0a94370ddc1b8825d1125282e50587529433145438e46558a561952505c45d08da282c3ac887a94170f345054a178ea62856288874e9427145c3a7491b8982246a508c45d0a71283e4548a0d8a6e26b4505c45d09aa21ea504c4d50a6d281e0c8858d01c926764a6899d0bc128162298169140711fc2a449d581822752500c19d0c710a362e4828c8ba723ac2e949ff8382070c31c49fd861e0c442ab8529057125ee0e9897a93c703fc2e4829091c7238c0f249b98a321fc24dac4df09ae25424d3c56d08b214d2465c2a911950c7e154831e90ab157c42a497d86f6278a031c3d900c50bfe17f897c90c70a8c431447b87b211ea4bfc033134d24ae018897e91ab0a9c495422987b208a23e5c00d13710c9e15387ca82cf2354193408582ce021233bc65b0ced19d6137867490e727744394919869a246231dc0070c75269615489b492db099c4b649218abe2482193c2d3064d0c860658320927f030449f46818e1a1a02027c263134900f601e804e93f31f3c00589f893f706940ec4811860e21c20fdc1fb058d1d7e06e875e8087010c408495592aa163a4fcc7cf002a004c2f949f78bca0d9a4fac331058e067c0fe42c588fe0b124f9c32f04d20a524f8c05f044122d61978523116921964ee8864916b0bac13488b5013e0a5a4f7c30313db11b429e49eb8c1a104a4f4c3e902e2127a4f3c2f3022e04f24f2c02b0c89278e1c5838f0bf526de14c815505291fee4db87fb0d4107b636a80c713a506c629483450aa9066e0ea81ed036212dc0cd862a93c30ddc1b7833d135526161fe850e8527261414948dd89ca23724efc39301ba264c25949dd807200ec14c4673813e19ca4edc4c30a1d053e0a38370813f027c0a749d9863613b42a340e981d2220a4ebc1690d292756177828090ab0b2c17882b912420c5442a49d38bea02ec36a49d18a46098c17882c2939f111c22888c30d7d273617d893893971454288873293930cbc1b749c7867a13d42aa47fb8ff61a724ddc4510a9126e61368905137126de4db89bb0e79) (ReplayFast.packedGroup 6 0x191e0b4855f08a2145c2a4847f0fbd16360b4894106ce0d8c15c8249059616321eec4290d7e1b4436483190cda1b5a0b9c42d02e50cae013839082e7018c0b9829f8efe1ebc21487dd0e9a1bd418c866d0fd105ce0318173053e191c3bd872101820f74195464780c605cc2148647054a1a0e509874882e710a403181730dca191e370831914a10cae289878482e7018c19584290e7a03cc0b943dd86120a0428488c30a6e11744a441738eea1df43bd866f0ee21ddc091878302e625c2195c4290abe0f7418c86470dde030434188910fb2227c32885eb06561c3c182872505020a1c13281c30c31224651783190d06144c33687f48d071a0c3e846ef8dde224439646ef8a36144c39b464787ba0c642af84290c8e030418482810a12098c15c86ef1286248432885eb119221c440d46ef8dde1f42323c3190c8e1f443d5866d0fad191e18c86470a361c9c336873487bb1d241ee873b8a261d4a1eec74907ba01bc17b851b0e3a030449243dd88521d2c2af81230e76030418487250502113c131895d0572070c49083dd0e011cee39d874890cf098c43349438612250c14085e104c6213c490876292870c243928281050e098c13287630c3223240e1870e8a8311b44a344498a361cc21b0ca4b0e250cae12483608653098c422417386520cac23f81d3072628c4308860d0afa160430d8049097205cc4a1854109ce11224b8c393117a25c45184a518dd61bcc2af86f9072628c441d864b113d283629c83cd0a6e117426a864092a3283429c473b8a361c72323c51b0e5d0f7632388c880df0c6418a873a807700e401d806d00de25441ee8350949f0984423829501a628ee0e4899294731f8c28887de9327164c1c98992945b0bd437f43f388b20fca225c3bf089620b24c5c2d713152766178827e927b0f8c367490188fa24f2470c84f120223843f1463f81860a0a0bec3830c7d05d60ba817c8453157c2a389d909ce08a2031c06313ab10b447287da80c7018c4ddc42d097521be28987ea80c7018c21687938fa6065e28b87e680c7291c03186f9085210b437986eb08fe0e4c209883b0c96248415c8a331459018e2af8a47085210b40318a3b14a61eac3eb847f07261e4c3ec819714aa1b3a0cbc47f04c227540cb82b88f27071c18386cf0e1e05a4124885480c7157c031879308fe26ec28987f50f6a1b641c9816908a221bc51849bb84c2275415c89210a26193c3fa87b50b0e0e4c518479380c610a4341c5130fc5018e2af81c714660ae418a806308fe24843278587146228e40b489ba80c728cc15c8315038e10a42af8a4f0d061e4c3f087ad0da205a4228854914a20c1c388824906ca17842f4884f0c4227642a3849f09ce018a528c42904c20a0413f80b901860414528861294ab05a43078832832f065c4904a5384c20a0413f80b901860314082861914a306744c04a3384c20bc4140827f020a28ca527c26105962936140827f020a1e5a519c981033a28ca525c30b10e2137428f85210a7a11b44d94a4985ea21c2523c42d111d291613483dd0d220a5a521c5130fe9283e2918a0e948310b43674a3f8a4628f643886ba947710b43e845998a3e26d22c6c5230b3103862c680e093f311b44fc4a398dae0e4c3644035806200d420c4a3785b61af251ac02b081d28ce13089dd05e2148c49c80b9018624ca516ca2d0df5112624d83bf0892170a518c47f082517b62b485ed048e0d9a3adc75b0c4505860b0849a940b28143ec4a2f8a261ed2516c5130de128ae4a08647124128a605f80cd1265289e2338a1b8016005450d4a258a4a149c00a45af877216ba4c7c529131d288e0c2817900ed2886293848d0aa5286e009863482fb05f403b4a198016004c00a85f4941f0bd429b40ef801603ba505c51d0aa927d62ea82b48eb70b343ad49e188ba11b443d49cd88ce26ca32ac3ff07c619524e1c2f7058526fe22c89f8936b002c00980150c2526ce009800b002a005a4d5c013002a002c2fc489b84d2226a4d1c529134526a600a83de934709a4287494989aa25224c6c4770aae155424884f500ed254601c895092f70cec2ab841f052e0a6c1358963932207624a8c03b0535243e27b8878920b15b442d48e38fa6119436748b58a6e14e427b84d50d0a10dc2a948a58f6a21c4385480b891a202a449c51d0aa5222e2b0836287e7119c1f944c98a3a0c2c42d406b80d6132209dc06b02750876035821c90ef01ac4f0487380d6286a077c06b01dd217603589b28f9701ac3e542ff80d60bfa418c06b13451f3e03589aa8f9b01ac4b1433980d60ce2005c06b0015004e035801284a301ac128401580d600523e4c06b1209096e035825a88ef01ac23b47c780d6224a1b9c06b06e5094e03582528f8701ac439460980d618223dfc06b10611eee035888a8f5301ac43b407780d601da3bcc06b1216004c00583b9126516be035890f0b5e002c499476185ee21723a3c53709ba1c02395c53709ba1b72386c8f103c51bbe28b87de8b370254089859b01c91aa621287e2877f126c1df849c8cab1f6436c846908b625422ccc8710e1d0f8e235845908ce1b321f0c5230a710ec618a83b087bb09a414c43b1859a0d8a1d7c2eb0a6d071e18481c6874f0e4c2094395818e017409e435593ea0b0a0e3c0c1127101d640e859880e7191c470406b80d6)) (q (ReplayFast.packedGroup 6 0x1fc0b785230abe09241b388f3006717a4310816f0abe058401940e58a960c7a022c16f0abe09241b385e511d6039402281e681ef283435c40e5905605bc059855f04920d9c2f085e50bd2207442788eb0c42152c07b8901063e0e841d1851712b502464a886be8003223c000830f06320c5415c852304c6274416080910136020c3a3409184c6148c49c82850e02083429b4083889a00ec014819f126501fe0b7816d049a01f62bd89f680cb1b1405d80c706f100fe35c86dd027600be05d80c70bdd00064ea887d1482223c00084470a72006e290851f0d0a14f2000c16f0abe000400d802d00fa0e640b8402d8bca17a42bd862107ba040200dc55f02de02c400d8045049a23b41b3401b8d721b7443884dd0a7a148428f846d0c81000603f82b902de157c04184350002197c01786570cce24e440b8725018e00b2000c07f0572157c0b78083086a0d9c2a4847f09060f64000803f0c36189430e881d109e15cc3038547020203ec201822700360dec2b4858b0122019437487470a42147c34280808123034c1448261127211340728299005202440ce85170be900fe0b7855f093e01fc00082b901060d9c2a4848307b2046401f86e100ca089c1128547107e249a01fc55f02de020c21a83670a92120c23e83d9048e06442cf81670a42147c342808111aa0354089803f0abe05bc0ee854882cf120c1ec855f02de0d9c12381910b3e10d423e874711aa035408981cf007f00fc080858f103a175442789308233157c0b78083086a0d9c4a6854908fe120c1ec828902ce091c2f681910b16167c0d185210a3e1a140f980e511b21644303840306f604620f9c939089a00a404880d103e6070428b89d283e70714035853c8233162c23f848308fa0f642af80e5022623642c785910baa213c3038119126e08a20d1c44d127209840f98011033a068c4328299083a143a0f9c02910e20712000c2b90abe05bc04184350a92120c23e83d9014a02cc05481f30c3620742ea884f0002151a0f9c16f0abe127c0528939015202cc15c808306ce090421a854909060f640e785210a3e1a1404081f300ca1ae436e8641044627c20f9c0a90166157c0b78549090611f41ec82470322167c08981dd8c02120c1ec855f0dd2172c2e685ab0c96046411483bb0a2e28620e7c72b03ba157c0b783670e8e10d4241847d07b2091c2f681910b3e044c0e741dd90e21c1a0e7c5d708fe120c1ec855f039e25fc2e585cf0b9a16ac2c0864b023208a41f3837d096d020e2a4848308fa0f642f085e50bd220742ea884f0af618842a3893b0066029405880b30152000649c80010a42147c300868501021ba435c89ed0c81020635f89e10a7900063a389270456073c00083a303e501fe0b7855f010207740b082e30522020c03f8794873325e408042e38a4621c432f42918102077429182b3052205bc2af82e30c36189430e881d109e15cc303810108060dec00d839885c705bc2af83d5093e00cc4a6872b0a5e091c2b581910c06176c1718683090a0fac1d08937077a0f04302860b0aee20740e74291810224e422680290abe20bc30d8625109e17ac2a5894d0a8e0a441138064905f24e4226802903ba148c0b7855f07aa00cc4a6872b05230acc29782470322176c171812301a2004404c8a448067127c48085e10bc6179442786070af60a42017c031005e00cc4f1482b82de05862af84830a910206131816f0abe0d9c2f085e30bca17a442786070af618840b0849f1056020441781009057127c48081dd05210e662a581ce852324ec2a58101080624dc1bd839883bb098c41741cf8e8e0c7c39540f7839e077407b82908c03145c3cd44eb85b60da44158124841314e4291820887330e641f586010bfe170c27585708b8b0924343404d803601322a0c5410b892926068801101321a46423869105311f063e080d0948327543cf4a2b861228ac48e846d0dc528161248698823b148c00685370a720f3410684d9023a004a2bbc03f00410136201849f0202020449b839907d601342bb8602913b148c44e49ad807e0402488c5810b291a061e6891086c30b6416b83610da5046e29189510a4609a42d789c3023626b450486809223242c23845af8a46281409d82691222270c08d85ae943711b422e8a1a945726b429c853708ba135450d4a0588da138429d49d580c6275224ac14d09290586241816082e305c41b38083093d152e1ed83d90a95280e0b482db06c5273632789c18b0e0e9a4b8c7210a321e020a8c2c102a20b1a422c26f1089251e0b482df06c5250e2af8a2a9253144c37d415182a2047a448c0c3125121462918a488fbb0bdc2918539079a14dc22e84d50bcd191e32386ff10e215062a085648ddf0304140468390e21c52323c30906161bfa2e2c9ad0a7214dc22e84d509dd163626a868483f709c408b81fb0025093e0e9892680cb01942e2824e87bb020424f4063885a018a14fc459139901ce0e9859280c7018c14f8073097505ce33584b680e705cc031855f00e61b8437886b9063211440b4842914061bca039c17300c610a403983dd13820c642af858d140a1f422c6c1690abe11442898a030fc50f7652085130db101ce214855f00e60a943a486bf0e961d0c23f88510c36183451883930ea101ce21483dd00e60c6434140738abe191c3e880730b19) (q (ReplayFast.packedGroup 6 0x146c03580f3000205c404083ff00361c9c0f982b9062a072c16582cf0409072e1ff87b1039607e4364846505e614f450e852109b607ea0fcc20501e607cc15c812303f2076c3a142058a5e2294385851f0a4207a40fdc013001626a20fcc16310961eca0edc2611272113421288cf005206740e280d10c7621c20e5c309060e1b243858163016209240db835f0bc2179440e88eb03961d0c45e87b28397098441e401b800205c404083ff111e03cc1ff81f30572076c16882cf0596072c232801b05e5076e1ff80f303e60ae418a851703f2076c28f85210c2e102450c41f986120c1c36a871502c625cc12488c083e7148c1788263034621c429c8537079a115426a8013001600540e280d10509072e165877303d207cc29c81cb0a6d07ce28f85210d9907a623088cc83cb25cc0eec8bf086901be187806f0a46098c4e882c10a7214dc1e6843d098221ea0ccc2cb034628dc0cc41db8a6e14e41e684d508aa28620e5c4d908aa1b320ccc6ff0566148c5078209079a13640cc41a388ca22720ccc45509dd05b64d287f48273070c47d4135934a1d3a07bc0f70bc904661ff888e822f1a9c33686ac8213208c25b40f78af623ac477403f8dba00fc47d40d584c61b5438a813b03da23ec0e180d50be9039636a8305089a24e40e181c113a5038e02581e481ab003408b80e313ce04e402f80570f7614b406a40e388ae118c06ac1fb0a56004a059c1cf05710206050806a80ff118429a406b8f3e10bc00040658726105c33584b8805b1b740e181c10bdd000601686f5005a0d5c29f89d50d5e0ffc43e873105620194000806b0e26092416585130fd60c24369888506be17942bd89730f5d01ae183886e800300b4000806b036e1f9a035c02d0a7e0d5c1ff8001035a01944ea86af05621c4c28987eb1496137443886d3110a03dc507853d0a420ae423882d1079e0d7c10f85e103d227d2032c02d07fe21f439883150ece0194178886e80cb0ffc43e802d0e620c543b3826306321d34187844d108e24e414a80290132067400b402d87fe00b444740538a46013643886fe806704d422e806b043a07e410f402d8f16013415c81a30a26157c0ee80e302de02040198053059625342f285e90af6188449d80b3120200b42af82cb129a178442782110bca23ac2ea881d0f421b643a980e5060a0d0438c82b701aa232c3d14053809a07740718033057202040b781a30a2600040d6855f04fe0a1c284850d04ce0994052844f00ca2354193811901a6042402980c70702184c210847911e6126a029c16f0abe04641ea80a500fe144c00083570a7e27541ff818d01a2014c00c84470dd2066449785d08213042436c40338346144c00081ad0abe0d5c29f89d507fe11344b582cb014a253403f8033088e014c097818c81c7077402682b90346144c00081ad06ae14fc4ea86b503b61a74071830702d9038e35186530abe09fc143826704ca24fc31a869500320b444a089430bc220742ea884f05160d0415b82110396025407141db86ae14fc4ea85130d6a00040d681da83bb144c00081ad06ae14fc4ea82b1054a1ad434e81db84c222040b6c699036e1ac2026c1a30a2600040d683570a7e275413181cf04fe1ad417682ef0e321b640b6804c8347144c000853f06ae27540d141cf84c627620d1c319062a0c3c2af82b904c606b4141827f014a0b2c17882ed05de1ad43a98719110a1b64423845101a605b446c85910af616942f28127040a0da20ccc55f00fe076c019884c83230c1413f82810e4a00a40e08638800314fc1ab83ff000205c628983a482db1ad415886fa82cf00c4503416185de1ae208cc16f0abe186c312881d109e17ac2b9884d016603962af824d01c902ce05989ac8227144c35a4109818e18e2041c2b904c2148c17889d101060b0207bc24110e2137429185210a3e14f42388091922a0f3c2bf8239044100060cb888f1482000417882b901220204050c2b10f15020622880b1062a05bc2af808111bd0246184802d05621ae2016c3090cae1b14365893505e20ae418a82cb02de157c1b185e10bd220742ea884f0c4208442a3890101221afc1a0892701aa0ad415b822b033207bc089859d0b3e16842b38191014202cc016409185e20ae418a82cb06c61794475857b126a0c2435c824912ee012c364404d88a202c40b7855f01210006520888f13aa000415382b10dc2098449c844d005201340918a48809b0a9c15886e11272113401486b901ee02ec290851f0bde01ac022c6e3002900be36e86e10d72205c0178938800329040b7855f111e0004022830f06320c5415c89d102120464058845105b613ac09282490b4e16942bd83430c3a040402684028233148c13189d105820184041c9390136020a022c16f0abe011405884510123280c040c02d006501160b7855f02320ae416783630bc217942f485d5109e15ec3108211113e240402282891272029407d859b056d01160b7855f059e0d8c2f48621120217942bd893b0bc2213c2a382110a96175440e80610682249c15a82b7045607bc02280d50226167c2d08191005a01fc37380a0808b05bc2af82cf06c617842ea8061056a20744938199109e0adc2f48621120217942bd893b042202cc05481130802167402286e70acd018604885210a3e018404041198abe148c43380a501ee) (ReplayFast.packedGroup 6 0x1b441688191060e05ac438846708b2166207bc885056203dc12481a30e261aec114871083470c1c0b5840b127103de15880f706cd0666215805283231f7c037871082d70c1c349411d8da21afc4d286d680a703cc03e80530861046e2af80010fa501f600087aa80a7125c00086f10faa0ac4025807d0e1e0b3c03781630d9e238c0e5830900a501f618381e910e2147c4a7406f8492174c34340538a3e148429e84db0bcd00ee02983ff007610ac148806f0dd61c9c3d887af0d9206e42af807c80df014c01d842b07fe0a44442834100de157c37a87310fce1b4c1b0804b0372020e05785c680df014c01d842b07fe0a44442834100de020c076c5190ded020e1ff82910a46020c29b853910e2135433d807d07c5020e02582cb05ea0d8c33d85e5032223ac36a85c5064d01be291806f079a14dc29c84d508b213ba03ec2d9032101be1658341053a03b201dc05307fe148c079853f06ae0bc413183c7007607740378291079a14dc29c888509aa116410880130016190400a89b50d0a157c1ef804b01ba092403e406f83ba1d3c37087430e9a012c0b7855f00c21d1c16d825e8077113449c803b119e06745144053911e03cc29f835700a6000437887d10e921eac4d287d680a7098c1788523089a24e401d88cf00520674499811d0389006e06a8063062a0ae400d80530002108c3d5405380360c7418d80530abe0d641ad842300021cb43ea86f10fa606e402581a303ce1b3c2da80af100209da029c01b063a0c6c18c830f084600d443e82cb0a461c7413485410aca0664340403590fa148c1ca83a28037014c171855f0002006c42f87aa8037014c171831d06ba157c18d852306320c3c03780350036046c025888f077602bc2e381b9056619ea01ac05305c6157c18e806f06ba150c18d8319037a223c3b080830096171c05786bf04d200d2041c42b0de900d60258083006a171c05786d50d9605ac36b40838a321f7a037c3190e3a1b7c39987290cc61cbc134816b0e69014e18c830f059601bc07980010106014c08d82d9059628fa029c0f301060b2c029408385ae0b6c38e872d04461af2037c319010601ba171c31d05c60ebc29185190e2a0ace17a868284470acc111401b8dea006c36e43bb88561b4a1d7c52307471bfc076887085c70c7418c82e30e9e146438e42e384060c74000830f01e60e8c37587270f56092433d822305c61b221d1c203063a0c6c18780f3111e088c1d18395872a05bc14e43a38a3206f437b86d504920b8a14ec6df0e66012c12f422384d2148c23582f7044614ec160809f123608d414e43958dbe1ccc398804b04be068c0b186bc863b0c6404182f100dd0c6e0ee808306810936131824c84bf06dc1ca424d85de160a0b5c31b063a0c3c1c9804b0562097c2c785b30be20e741cf838b074609340b5886c874715c42ff83ec84bf0c3c1c9860d1046164c25981c90a8a097c14e437f8726183c4cc41dd86ae0a9c11240d581aa07744dc42ad819204fa0eec51501a900d649d879d006906461568163015e21a41b140d586fe108c06a40e593fe1c6206ac0d50df6035403180e50ea61ed40b6c16d0fc501f603e80fe81cb03543f8873706fe018c079826101ca1fac0c882cb050209fc41b80cd1402233a0c8c55f00c605bc13087b500960ac43f181dd0db2032c0c8896b0e3206b41cac2491329077623f855f00c605bc15881dd061e0d8c47085e083bb11fc2af806302de098402582b1108e293c14a80d303ba07241ca80fe81cb10ac1bf40d58a221ccc1bf842306fe1bdc3ef87b100c60ac402583a305960b4c16e82df05721c5406a80e50fce0c7c3a743a38f62018c02582b10fbe157421587e702de11fc18f899d0e9e0c3c42380d301fe23e42bd82490c3e1c5441980e487430ac435f86c90da6012c18f439984c60bbc40241dd80c60ac40d681b703ba1c5a1cac70d0b290e06130880486430a1c13f826506410c7e18c80dd063d0dfe00081f583ea1f620eec06302c611344b582ed014a0ae40ee810081c300ac1bf400380060382031c3570a7e0d0c031437d8a321f52031c06306f71a6c1bcc5190d61045e26d891c80c7018c08b42f386ae0d0a08bc2f300021aac34b86b30d3a0c64211811685e700041bc82f3085a1bc21bcc69705e70bcc031c35700c50bce00083790d561ad417986b286a3033405f863485e710ac357855f0d46194c130853f06ae28ac35384230d2a1ab40b4847f0726231c52789eb09ce13b42f8861b00920bcc0a0835105020c1c502885486a3098406680bf080e233c31a81a7047621141a840638a7e10bc03143798a7e0d5c0b38343885e27520b3c5110d6102560a1809502cd0d0615882ad0dbd0a36153828d03f1020e29f8357061e0c54041432b80160054499432785ee0bd435d431f8abe2122185c51d11690b8e15682e285e70f54225411b85ee046a017c935005d0b8e16c88a680670c2c01942b385ee16ba14fc561128d0a463b087dc84530c544a1422785a219d2112c9690dc1088e29189c2843f0c141ca402385f6008a10ec55b113d084622f829e841b148c1d7420984ca26ba102c3cb065507ee130895c81db0bc45164039807203b403b41f982c602c407d41cb86120bca040c4bf092501ae28987f0800300043c5401b8a460bd450781e909b214e422a86408003))))) (q (q (q (ReplayFast.packedGroup 6 0x179428d857b0e4e25cc36f407b88a202c403d86070a36100c393838d0e6501ee40385910c5610444b986f90dda114405881630dee01ec46b400980fe04641ab806f024603cc0c680010162058c01c83ff04c202544ee80d3083e10740fc89610b2215ec2d285e506be09040cb84510a26049c1d2805111ce1dbc4c68553092613e40048037011d046603f806f0232203c28d86df04461cc208cc07f00de00e4000811911ce204409787b30e861ec4375869f0e1504be09786f90fde12143f4412f82c600e428b874f0dee1c5402581d304920b8a08cca43145e01fc437873b00de02c401c85130df608fc469407b896a01ec305407f823201fc212800100de048c1ff80f3012a144c1d288e7025e076c1a68307116603c40f4c81912d50256130884705320d2c0ec801100120674068896a80ff07a403783570002239c03f8497012a284c01c80dd0519025615d809483d3144c0f442bb80721d2c3f087ad12e608fe2e488bc80ff228c2448893047e258403f80ef069e055401e84210a1a0fec0ca40ef80fe12244b088a308220d24077845507f6111415d853880ff136c03f406f814201ba11ac2f7068a09a413b406f823208d418c8039110a05c435c86d50d92012c037893506150c7626a89b28637135430b431982e20c6413083090002239c4618537079a117426a8194863305c400088e703cb00e40f2431582960d3a0f2c30912a2079444c853708ba1354320800b0c2e004c00a86850d3e17e211ac171000208d42df42f5891e155a171c99706bd07a637d875303d21aa20e5c529068a072a159c6270961024e04981d885570d1414a403f840600fa04ac6f3084a1bd201cc0010072239203dc0b10ae6040405881630ae616a40fc8125024e01ec04a40398a3600e41a0800101e6144c01c82b10df6239c0ee830f07fe072c097429d8ece0c443a641e589b611b443f4039807207940b842778aaa14e448b825f879a14dc25e8195877206520f2c30f0002239c20881e4848b00440d3823b8a1e10fc1fe423586121ff2114c1a7002226120f4c7f501d726943da4039861e00e4075800111ce07961ff80f3025f15542ab843109422092075c03901d604bc187800111ce228c39885570aaa123427984ef09b621fc39386df08da0792097c30f06220c4c097419580260caa097c00111ce072c00088e7114619a43a687450e7e199c0b786e11416155c4e7874309ea13cc2468491009621ec03b896f00f20c2418386bf0e0202c447482490b2216542d288f1032a204a01cc0eb0622144c39b87e30ea604bc2928527061e0ffc079826100720a52097c5130e6e03ac18887530fc60c3c0e540eb861e144c075812f0a26016418781e90572072c2ab85550e6e1cc4393848d09e608d20f2c2230d7904be187851301d601641ff81e9057207942ab8555091a13cc11d8263025e0294058824505e20f34114424584c6155427984f50aae1b6420d82ef131e143c1608285035227fc0fe423b8e6e1cc4393823589de25bc17b86bd0dbe088e2428732825f155427984e50aae1234131812f02de088c178896f045314e400a877884471ed43fa86fb11a2074c314858e83d301643f1872f0eca0bc41318899079a14dc48584d5136907963a9871d05e2155c2aa8899079a123427989e108e104be3f582f10aae15541e6848d09e626ca075c05911461f8c397876505e20f3429b889909aa11544da40598a3a14a43b64039908e03ac20f8559047a076401c8009033a00541f784fb006e11344b580d1025e016404741cb908e107c2ab41a3856219c20b5c441105105860cf84c480fb098c489807d02c20b0c1608925052a026c0d28235076a00a4226407d8a521bf201fc07d0d721bf44c7802d007d00ee295803a8237004c06841178a3e286207bc1170a7903560ce88ce812709844678071047622cc423407d85de0bb435d4063809607a2030c2f110ce102c29c403b89820b1a00dc42310f9000600d803b000200d621186f0803700ec211811b0126006c06a806300fa1e4c0b7855f006a0ae407b82b103ca146c030403580fa1e4c2af82b102d60b2c01a41918a2e1f4a0b5c5230321046e01d84230126006c06a806300fa068c15c811b00fa012c15880010faa1ee43c787d302de072c0f4870f02d621c4223843b0a3e179c23686cf128217842f285e9103a15ec31082ab130627a405286e912721d220f4c2cf00dd072e165830704be1c3a0d1c52305e2064629b84d50a7221c4000804b05621f543e982910e1e24f40b782db00dd024e212803a80a706cc2e3403b80360354031803b0572014c4078053012606442af81a2832306440b781a38e62066628c87e683230d040c883b10bc2213c28c87df12421f9a0c8c3410e5e1cc4114806180c20b3c14e40f786fa1cb2049c0530856223a030c6470d79014e02980610dd61eb4158842b0f5e157c4b382290e861b24130830910090186029819900c21bb432d86e70de61bd40b7855f08fe24842a486510c9e111c2f585870c4205ac24e83bf0dba0fa41678365048a1be41c988c712061064273809280c30ac40258061110a03dc2af87e70da60b440378713060e05ac438851f04210186091846b0612032c42d8a1d0a7a24e429084db00c226cc18f89b481ef012c158888501ee06441d082d10452266c06e874c8323) (ReplayFast.packedGroup 6 0x9543df409984c20044073869080eb01d406287d701321e0c00481530d650266062826100ea09fc140802902a6068409180d1013205120d0c07504c20a0413f868d0dae25940d087c903020ce2062c26100ea09fc1408029106e03142fc819d833a108c432428d88561f5a03ac07504ef07843eb40758d1a087418382fd0f0600043fb851d085a108c03a421d8fea07ae28887ee83c3145c3f7415384c2293202ec05d0559042e0b2808281bf11040a9407386ee0dbc0c287a880db0adc15a810b021a07aa021c42d0faa1eac37885190e5a0a343ed87d7008610bc21487d30fa211fc03687d9139a0872036c7ab0fae10a43e88393051a1f6c3e9847f05fa0ddc08389390e921ffc03940438a321cb4150825d04aa20240bc814100da096438782410de21464396828d0fb61eac19c83710e921ea43b181d3036e19fc3c787b9085e10a43e987d104ee11fc1c98073137a08fc0cd86310c5e037c27685bd0b0a07840248042851b10bc214828d0576097412a84fb0a2220243ec833f14150a360bc818510120cf414642bb86ee0a8617e829f8a221f62146c9c709ea267a13bc47f04bf27042e8423f8c9a153211ac30110e1081629289db0aa9040e0818099130d07c6181846b10b614f40f1c5070a42147c207866100160e420aac50d11fe0a62095c47f01ba012c0b287a501fd03c6057875e813f1e0413b8781013e10ac11a409f8eea25c4372878313761a843be89a50e7a027c4b58145127209843bf80f10342293c14a81d908f211fc11e85590f0d03c64dd878102aa03c440c83070255051613087968243120408584191076051206bc5930bfa078a04fc7750f0208d4090809f0f02097c3bf84230efa08fc052866f0eee1dc4203842d0d420a8410287210dca113413080cb017e012c16588cf0d8618b43c181c9034e05940c983930b26143c318862f0ae617642c2858701f20e74024890301a6035c1c7897d052e24ac18782bd0eae07c415a41218f0208d421181210efa0a34372842d0d42097c3bf80a504c2032c46786c30f06072446989110b250a3613b877d0dca26ec350873d134a1e0a13bc4230469097e21584ba847f1e044b880cd046b145c3bd422384ca221a102c9690dc902762948263033e24cc04e850f098e12ba0fcc26304fe21ac3778529058e05441db8443095e143a0f9c47f0831076e22c8a2682eb093434a413782d20b6c1b4409384c2024c467413380021f6c00486b6813f1e0404f81218a321c8204fc27d0f02032c21581210a22027c3c2412b8a221e12090c1210a220fcc3c2412190ae028e26a8758813f14f429c8521129100ae18888bc804b032c13081f3050600ac20783f507f200940ce842d10c900960658261050607cc015840f07f20a0418281c5004a0fdc1fa82ef085610b40998137013e220c090402b81960984141802b05020c1417789dd03e6108c10283910756076c09581c5014600440d0814901e20d2c0ba41f3880a0e04182846908b60984065885304c207cc292850f095a07e40028423085a001a0fcc26113ba0e120f9c00b002a07144b541e5829203c2099c13307f207fc130886503ca063c0a487c283cb01a40ec413384c2032c1408283060a04cc51a81c4814727740518299033a0ea20edc261026e04fc4628305053206740e241a1833a068414a41a987b618dc2784197802206a40b582c8806b002401a8059032e1bc20eac4590c81065e28e853f09ba21fc40189a708ce19042798961141605642118396809b037402640ed82de222a06cc615082501f628a89b8809b0c44430403580fa013401a81ab0df603b428e865d01e601d6003806f84c20044432819d034e25ac203876e800f0984514896b038a001c4b18864809b01bc35c81970df600d402640618a3a0bc413183c70a7209dc22c8349072e097c2a9404d8dc21bcc37c80090de210ac37a81630dd603741c980750b1e03ec05786df01fe011c05380ad0a3a1e6403081d703aa0ae433b804d01b2042c24085790ba100d60048034832f01bc35c86e100121bc437584230de61be41c980750bc2186c21586f50ac20a7c0cb899880eb037430680750832065e23c89fc80f7037403d80fb13fa163c23c8840807f155401f855681db03b436f412f8dfe046628c871480df016407680090a3a01bc36f407d80121bc2037c8c308d61bc202cc1ab0df5013618789fd0aaa00fe23c84e513bd00be06380bb0be5002603780090596000402682a7056207741a08261005e0b4416f82b90df601641a28276805f00fc15c82d3059e00bc37d403f868a00fc03e40578442015c03b40ef88f22582050c2df05a61b0203fc0dd06a5013600482cb000205c447380a100fe013416c82d7147901fe050800102e2239c00482cb00fd0136050800102e2239c00482cb009a0024165800102e2239c131827701420ffc07980ef086203cc1ff81f302e103be1a2834704c614e44b780ef08e20edc21e8959058e06a443881fc814305c400088e700120b2c29c853708ba028416b858c814305c400088e700120b2c29c845d0a6e028415c82cf0b19028600482cb02e215040b8800111ce08d40f2407f90e21dca026c6bd05b6013203dc0dd10c50026004806f8002239201cc03d08410026050807f01e60ffc2188119051201fc037816300720024224807b06be)) (q (ReplayFast.packedGroup 6 0x33c19e89a5011a021c3e889070442093c185428d85f214643964277842e1f6428e827709ee136c26a855304f2179a13bc51d0a6e21fc13b82b70bce13cc4b08555051a0dac281430b89be135c2f342ff856e179a17ac0a702490ba617d872485cf1474454415d8ace08fa027c15d009d0b8e0ae85fa85bb057449542d982ba20b2168c15d0b850b260ae856e847f05742b4417f82ba16da0a1c15d0659031e0ae881280630c8c0e982a91211000e01881430005030649c863b02fd02ee11f81ea8067027c06082a3018e02ec06080090c6a070400086b70a261ad428e803311850a8e34c80090e09093e27b8a2082bb057421187c50a2e1ee20aec7bd0072093c317858707b20f5c209404f85aa013a090c15d02410186157806080df10b403740638562018a057c335015d03c615180f083470b740d14115829604520c5c4970315063e24b818e858b125c23a42c3892e11c215fc49708dd063624b818c857b125c1cb42bb892e11ca003c4ab000d06260c4800682f705ec00342b788aa001a15ac4a9000d061e0c38006855b129400342ab87e2001a14ec4a7000d0a3625180068513122c0034279890e001a13bc461000d09ce250800684e310bc003426f884a001a12dc42b000d060e0c18006849f0f5c1ed84b284230f3429c84d9137d04e6066813882ef0b9c002817703fa0784198836e8417149c12d411582922222057ca1f015e04520ccc1d905290616116836f030a033a039c2e500e5064613482aa815f07f4057411f8552093a051c5dd066a047c294836f0aaa067c10584c4800f1f9c28887e7000e0644357400781461dfc00087eb0ada066439888110e261f9c3f680f300121f4c13782f10422108c037800684230ae4051877f00020664398842d0d5e1fac0fb88850dea0ac414e80630f5d07de1848904832310b40c840a38f2607dc0cc87310fd60bf4051821083ef066439887eb05fa07da0cec2fd04fe19f40148819038a06740bf423f847e05e403b426f8fd61fb444c8537079a116418e425b819e0bd4036404f8e82013a11fc1eb06de0cdc12b41f78a7a14e4290851f09b626ca0a8c32509da08fa023c047112d04ee42380d312aa03fa073c01103ee04ec0a84005800a039a04ec0050139020e002808281c300140704073800a01ca003c005000d015e002805682fb00140be4257800a288a129c005145109460028876845b00144394227800a0bfa10ec005106107f600287ce83f300143e641f1800a24ca0f5c005067107860028250839f00141d941a1800a0ed20c0c005070505ce00283a882d700143e44153800a096a094c00508ed033e00287c6815f00141b9407b800a094a03bc0050c1101b60028076809f0b540364017860611ac44a894b0a79003e00280cf00121864057863907060e141da80010be600d40278623001e01ec31989a30eb6005c108816f07be012c47b85f480f7001405780090c3218e40278623001e033c00085f30a3a0ea41d983b50512217421187610856184c442807a809f001406780010be600d41c28383015e18e43b7851d001218641da8329009e07ec00b842307c6184c11382491022177a067c2b10bdd02be28885f480a70bc41f04017800a14741c18385002e22a431680090c3205f43b782791131005e00280f30a5e0e0c1c286230ede226413982cb015e18b44e28009006a1864007817d0856033c1ef80170992012c0b780530bbd02be43f851d121d003e00283b5014a02bc32a817c801b13d419e8558800b0034002800f02520f7a095c9a5007104a6006800f000a04ac21186130bde04a401c89a5085a18d2095c00f001a00140958618829f0e4c0b98a30828b145c30c412d809622da094c1290cca1464345412b8a2e1a2a094c669000a07ec4ee403980721fba08ac5290aaa155c08a84c505820afc138816a822b0044137816b058503b628e883481cf0ddc1b882570f510276174808303021f3c3d4811481070dc41bb825d0f5101d60f78206807300e428c873480c3012c041403980ea00e43c1868d00021fdc03087d700121acc52182f110ce073c0fc80c30139018601c878300021fdc03a842300c2087203ac277085a09dc09580750ea200e43c186b3054e1be43b581290fea0b4c13b831101da178440e842701cd04a613b8129025710ac3f4412982521c5c01c878304ee10b437c82490d661dac16780750ea205bc2dc80e6825300e43c180010fee147413b83070a7214dc4b784590251047e1318658807300e417e821c818b156c4b340398fde00e43f48517051900e628887f500721be40628423023d031603a875105521ecc24b80f30fc210c406287f702561b5c06581f0818b22644b780c510b104a626c89aa8077098c43381cf066604b401d8354807300e4359830f03c2010a01cc7ef0072047e28b87d6822b09541b740e788461f8201cc0390fde039c28887f481cf22a429b83cd018b116426a89aa81370334143403986e20dbc04d876b03d61fd408a852100ea15b428e87510a120a0407385070d1a031435980750ea20c8c08187e9092a0b1401c41158d1a0954511403980721f82073c6f90552041c359409b8a120a0413f852b01ce004404d82bf06de082c11681fc81cf14b4284827f050200a434685f9033e0afc0738129022a18241b640e7829e047a062c36f06e2) (ReplayFast.packedGroup 6 0x20dc211825901f2060c113839900460c8412882b9005a070c4ff85f30c6a031430940f988160be441b86c7050e070c0b981cf058a096a023c173039e0afa00cc0390032223412d872c803300643978423111d006639380db0e7211fc1d38a470e4e104406d873900021c8434d86df134a1c7404483ff0726012c39987230cc6185430885a90afa1604023839d0b2612cc1c7838b0392073411584e713e61c7c00c825d00ee095427f816b0f9605044db85110536079416482d90a121cdc05e83710ac614d435e82cb0222111c0b282f48033036c39c80010e421c9c523869b0dbe269438e87330c2216042c983930966139400c804b0afa0e7c1f2839d070e20ec32586150ae610440448503048a03e405285110e6e135426d88ad09dd09160ad849906ea0c3c44f401981a61c8c0e481cd03a20a6414d826d04d605ac311807900320b72038c33b00e2055c0a4c14912bd05362ac82450aa9045619f8559029a0dd2077c24703a2045448640db8e660a84390872713961cdc523851d0d36271c36f80db02fe03bc10e871c85431c9c3998a470d360024396825b1396036a103c38f05b9050e12c811881df09bc393812b0e5d036e36f80db0a2e1cb206dc7370a3a036c39080ef056e119c47e40ef8072147429f89a708461cbc4d2890f0e39036e01c804b0e6e147429f866302de0d0415082b708b2269c21185650996137439782cb023226941c982490b8a06dc2d985b50b7623ac18b80d7104617042c285e501b607442598207008e0d7c0778142856f13bc151c42303510a86000873908ce136c43f429f8f021f543f880170da9078e26684d105a106a627981a912c102f605e80830ef502f605e8303013d02f604f80bd019311ac2b280cb019102f604f80bd019311ac29e81e3112902f604f846b0a7a225428f8521017a136c00a40bd817a032428c85f4852b148c3b4428d8aa6155419f82bc8513154c0d4c55502b20af2097c529025d001e006817f000d05862a7828900ee140a097c55502c20b0208cc11905421c6208cc12f00720a5414f870b02321c1436e804b000203cc151870f056215b438d816f03520984211871100de0e4c129813b05060d2c384881910c906a614a81190dba1c2c07982a30e1e1c044d284230e21046636e870b02321bfc17e8715007206a429b85390b1a116414641a98352046437f82fd052a03cc28485230ada09fc0ce8703035a1c04191809c8353046437f87150352032c14641a982321bfc17e82810a1214dc0d4858c833b09840ce429f84b60a7a150c5110e29087610e8588852b0a5414fc81b0e1d0a562168698851b145c387428b8ce6226a13bc33b10f21564122c527057908be0bf8374845310dc15e418187f206020bac1750d55084617583e1041a242c18d41d589aa0752100c4d503b5026e36388370bee070c04d41fd8e3a008c35f41ef85820b1c19988b083d715b41088536837706ec35241e190d6224436385f28317062c2b685350a6e11ac1818787068604ca0c5c4d5031615b446188f4831711744fc406780ce062a0d4c45d1185058e15283110056207c4644155867608bc11e8589055a156208ac81501c5041617281eb1392045403b40af85ca02ba077c1ef035101d63ea81fd0e1e020c3bd86f1036e09240b1842900721f443d580750e920a940e9817880eb07d413080830ef600043ed81630f5610a43e881fd0e1e1bc412487d50cfe15b451981c70ec61b3c3b98075132207641228229034e154c3b784f7087214d203ac26100720e4c13881b705320a540698105061e04a4090896b00f203bc30a86110b6216042c984b303a206a4266807481df0a6406981550ede105407784ae82f3077c2fe859282c707f438780830ef6000437882490faa06dc35582b10f56012c2e285bb0b2e14443ec856d03c21d2437886ab056200043ed820102f20c24367809502c6034c1cd4201856205bc468839b014a034c04a830912710786041877b000207f438787db0de21aac01c87d505621eac02585c50a221f642b6830a83130bec128410f821a043c171406d89ea01b20bdc17b03120784067836e83fb09d410087db000207f2127c33b123207841b74201840207d4120c30710b1080610b84dd0fb1054e0fc833d02a608020fec0730ef5001619782ed000a0dbc08a81e080f701ec281417f82f6062403641798a6e14e41e684d505fd04b60e9804b025a038c3c881b50486092c0bf4149853609ac0ec408386fa01ce39687d5054201cc3d586f1049e1cb401c808306de0ddc187814b00861aac068874900ce269404e87d1035a09bc190818a81a30cdc0b5844d127207f40c480290e121f04044409d83a60aa409688430515020e03987630faa1bc43968039049e1f6c120825900ee1c3c0db808306e207ac1878749008600c435540838482054c0bc81490d56211c018874880e71eac378872d00720b942ee8263013a020c14081ad00520294039825900ee20640bc80d080e7056c172807313921aac3a482a911a2236c096424f851a093c12b8043061e0dd427d8a0b03e9093e13b86ab011200e437887ab0faa093c387829f009606dc15b8749055222dc185c5b3103a208c4a242b78faa25ec14fc51d053d0a363ea84f5067a282c14f424f8faa1eac3788039051a09640c2837713620dbc3558749066a))) (q (q (ReplayFast.packedGroup 6 0x102c140400f82f6003c0e181c1005a076c011842d106e05f407285f3039e05cc0d08635100a108c2ad86cd0c260594229847f0a920c3c0a1836e801f002c00782630025003e1ff817b0572009c01681db001e0c8441b842d050e026c066835102ca17cc31c81fb0846156c22983230a9211fc309402d8016027a013c00b04ca004e04f800f83b609fa005c0010016003c08887f8801f09ac00081eb0017004c1328267085a003c013826b048222644b784590456002a013c01304ca099c216800f04c60984284803902f6108c013805b08b611a40d4800a804f108c009826504ce10b400781c3019a0984131850900720d5c0bd8645004e00b40b6804d00ba087c18a80df0aad00b6009826104c600e40bd82cb03d2069a009c02d02b2020401c842d00260fd4028805700b2016e026817a80b307a4065818680af0fd41fc8507085a219420389910e120a0a026c119009a031405080ea80a3141c107813901ce0602009c195085a00b4040803902f6143c2948057059607a400980cd017e003c2118a2508161034028804d809a0ae2028c27d014a07a416588cf034a0144109850107a501460bd821b00a2016c094829701a6016402f82b10261017e02f816900d21ad43f187b500960e4c09d406982d2114c09385a70af603ec0b3405f8d921a54368804b072605bc09d401382f60204016805703d2108c165850f0a5200e40d3817b06ae10b402b81e9031a00b42878525032a05644b581c303820804104800f006e03a4009805f078a0f0c207405f80f6023c0364057805a143c29482b90a4a06542168159010200e41ab817b044a088c49c82850232070c062800f0026108c07582d3034e11a402f813f027a051c0c780690116015a112c42d019a02fc150800e832b10b4016815902f608640ca41878446061c1424195832a149451282058026002c00741958a1e06541fa84bd051105662938838810309ac28e8241113225bc22c822b032900b60168159048208f40404159805a142c0bd815903d208144b584af075a0edc1628532840b00e40bd815903d2108c10782cb034f0ae4216804d823203140d3804d0ac203aa026c11d009a22e450a41a78bc220740158a1682b300b4285850502f60a1425783b7040a130c2a9815908460af2016c50504a6069c216803902f60a8421181830596083c46782b9044a15840b3802d142908963a987e30f6a0c44336805881d71d4c07586b482330d5c3c68118823b1b2408e8694801f003c31a417d84ce070c13d817c81d703ac3f14187838606020b6c1870aaa08cc11c816c830f08dc118816c82f709c412d817b00ea145c0a0c1410f0105ee0c381db02f607e20c3c25b056e089404f81db0542061c140828704ce070c2fa418784de1f7c37b87b1030e096c15a4187830e0a2a15bc51700e90ad6123826f056a01d401c89a514250ad60ed82a10125089612d82710265080e35b87550072108c4d287e48233089434e40e18382038202ec05d02310246048811880df080c037402380460462097c203025d05ee0bd8118849f093c08c407b80f60462120c2410231054e0a981188137026c08c41e183c204620f5c1eb023100160028118815f080c057417782ee0462153c891023104e609c811881cf039c08c419d84060672150c6c7023100ee101803a853b080c40c42238446046211ac2350231015e02b81188537214408c429990e2046210fc21f023107e60fc8118851725d408c42598c7a046212ac2030ee509164838118847b21d408c421384260462115c4d9023108a610184e2838b080c0e242218442046210dc21b0231017e02f811880b7016c08c422784060c3210cc4df0231085626e8118841f0bb408c41c1838204620e1c1c30231082610a81188403083c08c41e9860a04620edc2f9023106c62ca828f11e204b2053c5211421025e08680a7012e185420b416d8432046202ec05d019608244b6817c82c31e040b6876881ef05fc4e3800d053a0582076c2fd01ee080429b40c18d62147c3cf86ab03b603dc113409189c20c0412c80910c79025607680950d420dec48e84db13de0bf43ae80f708160302076c0ed08460912076c0950d4208d412386b1011222540ce822680e31474076887912f601c41148824812b091c00086b70ada0de434d82551022055c1a5806f0846025420f855309ee08aa037c261011201bc0ec809303d221920abca0b0aae211c27b841f02ae08a429a4191832206c4145823d13f5035613f828101aa024a135c3070231095628e83090421091e12d824481ef22a417e80f6848b1e7c355422b89e61ac4098887f03b6145c35542278a321a6a108c8991412286a0c1c817023105d6233887e82db1fc43998263042105ae3f980010f01050600486b081af035c37d87b50ea6108c0b640d7840603cc37d80010f0a108c12d87e30f6a012c3f88141036e1b640b2803901ae07244f982b905aa018400c826110ca233c4294141885a1ad43da812b0ea607fc03e8018826f146400c413182ce1ad2084c2490d3a0a941ff80390846074c3568393021216cc2f081df026e06b40ba4111800203e628887f2818b00d434b404d8d6a00b43a940478f4e1b82016c16f054e013451c402392ea008c01682bb056900b617c86c703060ba409882870386011a011c97505f21b1c10183ff085a) (ReplayFast.packedGroup 6 0x1ad42b086a70212002a008c011084600340038005013e077401c80c501d6004c0058263049a0bbc0d1812f0bc20c3c40e8511007a1d0c03f87ac8027001404f800d03ba031401780ea8023108c0068007000a027c00781dd0072031408e80eb0022002c017401183ba068c2f0881d00221d0c32487ac8023158416f84530346178c321853109a6133c0ee85e1103a22ec2f486210bca23ac124816f01c627a441981d303a21cfc23d874a801f04c4006c0110572009c17880db06f2001404f801105720054009800f08460fdc1db802705e2036c165829b0a3a001c0b78341037a00d400f834504d2268c0068556803f0474030880c801f001404f8013005a007c26d800e805b004c28e82a3000d009e002809f0026147444c853712de116426a800e802b147417b829100120842009c00500260adc0194011800a027c00a809500220024010c075111d004600a851d000e108c008800b02ae0d2c0374011802a001404f80950682031406d80070046007c002809f042a092401c880d0366012c0f385bd0a321f7c1c9851d00220c3c0138556803f14fc4d38175001d004610a880d0a32012c3ef839300210056002809f002a108c00f80db0ff600e4010803506f1008628c803d0f61007e29f80150846001c002809f001600e40fb8119018a092408e816910961d0c34e874f0e7e1d2c02581b70b8a0e6c03181790b760c4c0e68597010a260c16e4015800e001404f802d062200e400f800b00ea04641678009018a28ac00a401f800a036c28c8012802b275c4104011859a06cc12481e70b6616d4475860d100217944c5835f01ea105a006c1970925001e003825b111d001e1388005013e091c004825b00e90016002857500a2036a002c0070a4e271c105825d001a154c510827900b20012006c4f700bd0016006805101b6001c29389c70416097400280390022022402b845905cd003602880db0072001c29389c704160974002818900f210cc00580af05721b9c379865b0d2e1ae41c9800d00221b840cd80dd007e025c18781210526075c33b82c9015a0e3c0df804100aa078c01082b2801b014406d80070a4e271c12d817f01060054116400780a2036c01c801f0a3a001c006827104b609bc07b8083045a087400a851301d5003600f851d001a00dc211804c806f00dc00f851d001a00e400881ab00ae00f63ef81350d6100de00f851d001a10b410b400d8fe200f437d8039001a0044075400d88460e940414007803e1474003842300b9001e02880db003e13fc27e84f70016147429282290afe001c0028115057a003401b825700b500de02880db09ee13fc08a84fd0016147429282290afe001c0a680cf061e0f241e880050a0e023c28b80830086103c0668036800f001c2a882ad06e9007e02880db00ce13dc2a9801f051a096c1398083115205c200fc06709fe007a033c05f0aaa0cfc06780770a060aac00f828c80bf13ec02c801f00a2036c00288ab00b6096c02ec1710105016e01c801100ae144437d4059807a001202bc51101d5014628c800504ba033c02884fb0aa9014628e85150fe100f6216801a803f007c00240338a32036a00fc4230037145c041401585fa24a2002c53f0f3600cc358801f0dee006c06d800506de00e417d87b10daa012c00a874f0552074c3cc87df0846020c13780b1036223a200ac36f05f6211c4a9801500220554117401592a60984211801509ea0764384868e80371bdc00f8033007a1fc401c80510f621d3c35889a500361f7a028c51d138e01c4117404d8a26020a01ec2751395007e37b8033003e00e2017c51501b5007e19d874f061e1ac415488bd0b9e23c40e9879b003e036c01785150fe214743d88235009604b4147401f86761d3c18786b1055222f42e885970b9e23c40e980cf00f21a243cd853f000a1ec44d2804b013a038c09687df01fa1e4407f801f048609bc21180830152159c0af823e806710b40c2887d01b60bf410b87f0805f02d435884230fbe00e44d287b080470edc0114015883e2792008c33b002a13d4008802f03ca0872017c33b02910046008826d0331009e23c80d8804714940d440158676268413b400f802a0812005c00f00161ac40138023020e0a2a005c00f02f6002c079802703b60a8401180a503da059401c814305160dbc068802e800b00143f98039004e008c0ed800503f2093c0ad80a5005f1ec437b874f00960aa40a1810106de163c187891e800b00cc0bd80230016009c0ed82a101e600140a1828b007a0dbc0688103005e0944405833d019e0234043824502a608840e18219023500be0a5802f00cd00ce005817b01e60222002c02703b6002c03a817b02ee001405187550dfa1b6c3db82a90909009e04f8001004e09ac2b68298804f002c03a8009004600cc0898001004e09ac0f080230172030c005817b04d6060c4b78899039e0b0a016c73d0e92002434e40238046076c111828703860a0413385f500160512011c00f004600b41358026805b088c43582a70be9009e00787f10016144c3ea4023801e002c009c1410fa9003e15b800b8016003c0ed809e801f003c01680130045003e0078027106e038414340278c8a061c207400f8016027c21180bf019a10b400781f9054217bc12783510c260f7c0958632801f002c04f800f002709ac14c82590a12)) (q (ReplayFast.packedGroup 5 0x9d40088013001609d40038001013e0ffc00a81fd0552035c05e86c8802b000404f81ff0d910046000809f000a146400c800b0072004400a801d05fa007c064819d0239007e0008013013d007607586d903fe022200ac001002a027a008c001013e146400880158846004e28b80728023048c000809f0a3200e400c800b000e001400782b90022067413087a10fc611fc1c98151002625ac4c4829d01a628ec4324013872609840258093119e064c0e48593132618bc2c2839d0092081a008c001013e146401c80190016001407582fd0a2e020c00885090a3e148433e827f019a102c02281c480230f3429b853909aa116445089a51369003e08282e504c622bc49280eb053a00a40298523038a067c0f7400d82ca0b8403040078002027c00280030d6e1fe42b6818b0fe61bf411a86db0f6e012c0db800700320abc170810a800f000c3db818b0ada08d437e87f3000a067428b82030105000600180010dfa001c001835702d614440018001000a04cc3db835702d61adc02582b10ff2096c01c856d0316108c0b782030db61f941c9800d0032002c09d824905b6248a006c0030002062c36d80050d6e0ac40dc80110215001e001835702d6000400287b70d6e179447586fd0562012c2e2800b026d00162168005007210a41388003000e1fcc3d886f70fbe074c0a7400980320bf4005852f06ae0ae414a816100a600ec10640078036000c1a14005948e10b403a800305e6027c28b874f01760bf40354003800a027c0038009001e004c06d800b085200e401180150f621a243cd86f70fbe0e4c035851d0042168c2d985f10c0a0124006874f038e28cc0ab86d505720c3c1a5816904aa11441c98003039207340e88981018e034c05b80ab02420572001c09904c20ffc001801f0e12154c4c084e501a60192001c26101e625ac31f80a503e2100c0928127032600741c4810d0006043c06384e900c9003628e800b0492074c152800d03be00ac0d680b2804318344118413082e11e4069855309ca12e40e481d313021d3a00fc29d095e08ea00ac517001d004e28d800e80230b2c16b8298801f00242168020801b173c2c0839304be237425c4009801a00440fa8005013e002400740118072004406d8015001a108c009801e802300542118011057200340038005013e002c01c8119059e031407582490ac2058c3a1869d0e7e1d2c023816f034603bc1c988f9132a17940d781b50b5a012416e4015802200340028015001600941308423044e035200fc5150d69005606d800d00f900460068011002a01f406d401583960642008c011001a1ad434b802f000a027c003800d0022) (q (ReplayFast.packedGroup 4 0x20a004c827000f000404f800704b6020c28b80070f62000404f80390fe2005c36a86f7000a096c1378083007a0054447400780161bdc005800f0026000404f80170daa001435880830072001c3d88011042a003400c8009002a006c3a74011800a1ac402580170daa083400882b90a3e148450c809105aa006c3a78015003206cc157810a80370aa408f85c911d1005e18180a7063614dc4f781168027002c3f8400f80161fc400586f70002027c00b83ff000a004c12c801b06361b5435887b10a4222a4007401b813e14f429a82fd0182006414f800d0f61004e00586f70002027c1ff800508ce116418d86b1053e1ec450c851f002308d429b82fd001f0064006c1b30019002e003800b001e145c0088001013e020c21186f300721bac1c980130dc2006c205875d026d006e4968136802703740f986150ae6004c23384db13de24b435c80f10031004e009851f12ad004e44a86b901e2006417e88a903aa14da008c00b0df5003e00580050d2d002e000809f000a002c35a85170d5604dc06080ec8017002c21180010036027a005c1370022001c000809f000a002c01c8013024619e43c487b50f5a003c15c801d033a1d0a00ec1b703a60aa432483230062172c2e7824b0b5623c40dd804e802b048c0058005033a0e92009c001013e) (ReplayFast.packedGroup 2 0x50002059c0034001800e144401c80070002003c3ef400180120034000809f0006001c005855b08fe0dfc36a89cb03fe0132006c6f7000e0034007c423042d003600480050079002e000809f0016144c0034003800e000c07c400b84b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717751 : (runProg 6 (evenMask 217) (s1717751,get4 s1717751 0) p1717751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h58 h92 h120 h122 h123 h124 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1717751 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z1075 u69 69),(R u58 Z2136 58),Z3690⟩,⟨(R u7 Z341 7),(R (R Z1337 u92 92) u122 122),Z2389,Z3922⟩,⟨(R Z572 u44 44),Z1541,(R u120 (R u116 Z2904 116) 120),Z4000⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),Z3388,(R Z4073 u114 114)⟩⟩,⟨⟨Z61,Z1128,(R Z2222 u123 123),Z3762⟩,⟨(R u65 Z430 65),Z1396,(R u108 Z2462 108),Z3945⟩,⟨(R Z651 u69 69),Z1565,(R u121 Z3137 121),Z4019⟩,⟨(R u65 Z845 65),(R u37 Z1874 37),Z3449,Z4099⟩⟩,⟨⟨Z156,Z1182,(R u101 Z2317 101),Z3868⟩,⟨Z478,Z1495,(R u101 Z2736 101),Z3964⟩,⟨Z705,Z1590,Z3220,Z4037⟩,⟨Z895,(R u37 Z1909 37),Z3528,Z4118⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1265 121),Z2369,Z3902⟩,⟨Z514,Z1517,Z2799,(R Z3982 u84 84)⟩,⟨Z768,Z1628,Z3280,Z4055⟩,⟨(R Z993 u52 52),(R u101 (R u71 Z1999 71) 101),Z3614,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1102,(R u108 Z2154 108),Z3710⟩,⟨(R u71 Z363 71),Z1341,Z2414,(R Z3927 u114 114)⟩,⟨Z599,Z1545,(R u121 Z2941 121),Z4004⟩,⟨Z804,Z1723,Z3424,(R Z4079 u100 100)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1145 7),(R u124 (R u108 Z2259 108) 124),Z3784⟩,⟨Z444,Z1402,(R u108 Z2474 108),Z3950⟩,⟨Z679,Z1571,(R u121 Z3144 121),Z4023⟩,⟨(R u65 Z856 65),(R u101 Z1890 101),Z3458,(R Z4104 u100 100)⟩⟩,⟨⟨Z160,Z1193,Z2330,Z3881⟩,⟨Z484,Z1499,Z2748,(R Z3968 u100 100)⟩,⟨(R u71 Z736 71),Z1595,(R (R Z3234 u59 59) u61 61),Z4041⟩,⟨Z917,(R u101 Z1937 101),Z3572,(R Z4123 u115 115)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1274 121),Z2373,Z3906⟩,⟨Z531,Z1529,Z2819,(R Z3986 u84 84)⟩,⟨Z774,Z1632,Z3323,(R Z4059 u114 114)⟩,⟨Z1023,Z2029,Z3618,(R Z4148 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1115,Z2170,Z3721⟩,⟨Z387,(R Z1366 u59 59),Z2427,Z3936⟩,⟨Z618,Z1554,(R u58 (R u57 Z2951 57) 58),Z4009⟩,⟨Z810,(R (R Z1761 u100 100) u114 114),Z3433,Z4086⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1163 71),(R u108 (R Z2271 u100 100) 108),Z3792⟩,⟨Z453,Z1411,(R (R Z2564 u49 49) u52 52),(R Z3954 u114 114)⟩,⟨Z691,Z1581,(R Z3182 u61 61),Z4027⟩,⟨Z871,(R u101 Z1896 101),Z3479,(R (R Z4108 u100 100) u114 114)⟩⟩,⟨⟨Z247,Z1210,Z2342,Z3886⟩,⟨Z488,Z1503,Z2772,Z3972⟩,⟨(R u71 Z745 71),Z1603,Z3253,(R Z4045 u115 115)⟩,⟨Z924,(R u101 Z1941 101),Z3578,Z4132⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1280 121),Z2377,Z3910⟩,⟨Z541,Z1533,(R Z2830 u56 56),(R Z3990 u84 84)⟩,⟨Z778,(R (R Z1655 u92 92) u128 128),Z3338,Z4065⟩,⟨Z1038,(R u120 Z2057 120),Z3652,(R Z4156 u114 114)⟩⟩⟩,⟨⟨⟨Z35,Z1123,(R (R Z2195 u44 44) u59 59),Z3756⟩,⟨(R u65 Z415 65),(R (R Z1391 u92 92) u123 123),Z2455,Z3941⟩,⟨Z632,Z1560,(R u58 (R u57 Z2955 57) 58),Z4015⟩,⟨(R u1 Z823 1),Z1831,Z3439,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1171 71),(R u101 Z2307 101),Z3830⟩,⟨Z469,(R (R Z1473 u25 25) u61 61),(R (R Z2619 u52 52) u59 59),(R Z3960 u84 84)⟩,⟨Z701,Z1585,(R (R Z3207 u122 122) u128 128),Z4033⟩,⟨Z879,(R u101 (R Z1904 u69 69) 101),Z3512,Z4114⟩⟩,⟨⟨Z288,(R u120 Z1223 120),Z2361,Z3898⟩,⟨Z499,Z1512,Z2788,Z3978⟩,⟨(R u71 Z751 71),Z1610,(R (R Z3262 u123 123) u128 128),Z4051⟩,⟨(R (R Z966 u84 84) u115 115),(R u37 (R u7 Z1973 7) 37),Z3596,Z4138⟩⟩,⟨⟨Z334,Z1320,Z2382,(R Z3915 u100 100)⟩,⟨(R Z568 u44 44),Z1537,(R u120 (R u116 Z2891 116) 120),(R (R Z3994 u84 84) u115 115)⟩,⟨Z790,Z1659,Z3382,Z4069⟩,⟨Z1056,(R u121 Z2100 121),Z3663,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R (R Z2139 u41 41) u44 44),Z3696⟩,⟨(R u7 Z344 7),(R (R Z1338 u92 92) u122 122),Z2392,Z3923⟩,⟨Z573,Z1542,(R (R u120 Z2909 120) u128 128),Z4001⟩,⟨Z800,(R u101 (R u65 Z1703 65) 101),Z3390,(R Z4074 u115 115)⟩⟩,⟨⟨(R u65 Z66 65),Z1129,(R u124 (R u108 Z2252 108) 124),Z3763⟩,⟨Z436,Z1397,Z2463,Z3946⟩,⟨Z652,Z1566,(R u121 Z3138 121),Z4020⟩,⟨(R u65 Z847 65),(R u37 Z1883 37),Z3451,Z4100⟩⟩,⟨⟨Z157,Z1183,(R u101 Z2320 101),Z3874⟩,⟨Z480,Z1496,(R u101 Z2738 101),Z3965⟩,⟨(R u7 Z716 7),Z1591,Z3221,(R Z4038 u100 100)⟩,⟨Z907,(R u101 Z1932 101),Z3534,Z4119⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1268 121),Z2370,Z3903⟩,⟨Z515,Z1525,(R Z2804 u114 114),(R Z3983 u84 84)⟩,⟨Z770,Z1629,Z3319,Z4056⟩,⟨(R Z994 u52 52),(R u101 (R u71 Z2000 71) 101),Z3615,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1103,(R u108 Z2156 108),Z3715⟩,⟨(R u71 Z368 71),(R (R Z1363 u25 25) u59 59),Z2418,(R Z3928 u114 114)⟩,⟨Z602,Z1546,(R u121 Z2942 121),(R Z4005 u100 100)⟩,⟨Z806,Z1724,Z3425,(R Z4080 u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1148 7),(R u124 (R u108 Z2261 108) 124),Z3786⟩,⟨Z447,Z1405,(R Z2485 u128 128),Z3951⟩,⟨Z681,Z1572,(R u121 Z3149 121),Z4024⟩,⟨Z859,(R u101 Z1891 101),Z3463,(R Z4105 u100 100)⟩⟩,⟨⟨Z161,Z1194,Z2333,Z3883⟩,⟨Z485,Z1500,Z2753,Z3969⟩,⟨(R u71 Z739 71),Z1597,(R Z3236 u59 59),Z4042⟩,⟨Z919,(R u101 Z1938 101),Z3574,Z4128⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1276 121),Z2374,Z3907⟩,⟨Z535,Z1530,Z2821,(R (R Z3987 u84 84) u100 100)⟩,⟨Z775,Z1634,Z3328,(R Z4060 u115 115)⟩,⟨Z1025,(R Z2034 u56 56),Z3619,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1116,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3722⟩,⟨(R u1 Z392 1),(R (R Z1367 u25 25) u59 59),Z2430,Z3938⟩,⟨(R Z621 u5 5),Z1555,(R u58 (R u57 Z2952 57) 58),Z4010⟩,⟨Z811,Z1773,Z3434,Z4087⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1165 71),Z2276,Z3822⟩,⟨Z455,Z1447,(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z3955 u115 115)⟩,⟨Z694,Z1582,Z3193,(R Z4028 u114 114)⟩,⟨Z875,(R u101 Z1898 101),Z3508,(R (R Z4109 u100 100) u115 115)⟩⟩,⟨⟨Z261,(R u120 Z1212 120),Z2345,Z3895⟩,⟨Z493,Z1504,Z2773,Z3973⟩,⟨(R u71 Z746 71),Z1604,(R (R Z3258 u123 123) u128 128),Z4048⟩,⟨Z926,Z1957,Z3579,Z4133⟩⟩,⟨⟨(R u71 Z331 71),Z1282,Z2378,Z3912⟩,⟨Z546,Z1534,(R u120 Z2834 120),(R Z3991 u84 84)⟩,⟨Z779,(R Z1656 u128 128),Z3339,Z4066⟩,⟨(R Z1046 u5 5),(R Z2059 u100 100),Z3654,(R Z4157 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1125,(R u108 Z2197 108),Z3758⟩,⟨(R u65 Z418 65),(R (R Z1392 u92 92) u123 123),(R Z2458 u44 44),Z3942⟩,⟨Z635,Z1562,(R u58 (R u57 Z2956 57) 58),Z4016⟩,⟨(R (R Z833 u25 25) u49 49),(R (R Z1839 u44 44) u52 52),Z3443,(R Z4091 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1172 71),(R u101 Z2310 101),Z3854⟩,⟨Z472,Z1476,(R u37 Z2716 37),Z3961⟩,⟨Z702,Z1586,(R Z3209 u122 122),Z4034⟩,⟨Z880,Z1905,Z3514,Z4115⟩⟩,⟨⟨Z289,(R u120 Z1224 120),Z2362,(R Z3899 u84 84)⟩,⟨Z500,Z1514,(R u120 Z2793 120),Z3979⟩,⟨Z758,Z1615,Z3267,Z4052⟩,⟨Z982,(R u37 (R u7 Z1974 7) 37),Z3602,Z4139⟩⟩,⟨⟨(R u7 Z335 7),Z1322,Z2383,(R Z3916 u100 100)⟩,⟨(R Z569 u44 44),Z1538,(R u120 (R u116 Z2892 116) 120),(R Z3997 u84 84)⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z3384,Z4070⟩,⟨Z1058,(R u121 Z2102 121),Z3665,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1088,(R u108 Z2144 108),Z3707⟩,⟨Z360,(R Z1339 u122 122),Z2408,Z3924⟩,⟨(R u108 Z576 108),Z1543,(R u121 Z2939 121),Z4002⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),Z3397,Z4077⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1135 7),(R u124 (R u108 Z2255 108) 124),Z3764⟩,⟨Z440,Z1399,(R u108 Z2468 108),Z3947⟩,⟨Z675,Z1568,(R u121 Z3142 121),Z4021⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z3452,Z4102⟩⟩,⟨⟨Z158,Z1184,Z2325,Z3875⟩,⟨Z482,Z1497,(R u101 Z2742 101),Z3966⟩,⟨Z728,Z1592,Z3231,Z4039⟩,⟨(R (R Z913 u84 84) u114 114),(R u101 Z1933 101),Z3550,(R Z4120 u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1270 121),Z2371,Z3904⟩,⟨Z519,Z1527,Z2806,(R Z3984 u84 84)⟩,⟨Z771,Z1630,Z3321,Z4057⟩,⟨(R Z995 u52 52),Z2011,Z3616,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1109,(R u108 Z2158 108),Z3716⟩,⟨(R u71 Z369 71),(R (R Z1364 u25 25) u59 59),Z2420,(R Z3930 u115 115)⟩,⟨Z605,Z1550,(R u121 Z2944 121),Z4007⟩,⟨Z807,Z1726,Z3427,Z4084⟩⟩,⟨⟨Z88,(R u71 Z1158 71),(R u124 (R u108 Z2265 108) 124),Z3789⟩,⟨Z451,Z1406,(R u121 Z2532 121),Z3952⟩,⟨Z685,Z1579,(R u121 Z3150 121),Z4025⟩,⟨Z864,(R u101 Z1892 101),Z3465,(R Z4106 u100 100)⟩⟩,⟨⟨Z164,Z1199,Z2340,Z3884⟩,⟨Z486,Z1501,Z2760,Z3970⟩,⟨(R u71 Z740 71),Z1598,(R (R Z3237 u59 59) u61 61),Z4043⟩,⟨Z921,(R u101 Z1939 101),Z3575,Z4129⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1277 121),Z2375,Z3908⟩,⟨Z538,Z1531,Z2824,(R Z3988 u84 84)⟩,⟨Z776,(R Z1653 u92 92),Z3333,Z4063⟩,⟨Z1028,(R Z2035 u56 56),Z3620,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1119,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3724⟩,⟨(R u1 Z398 1),(R (R Z1389 u92 92) u123 123),Z2432,Z3939⟩,⟨Z628,Z1557,(R u58 (R u57 Z2953 57) 58),(R Z4011 u114 114)⟩,⟨(R u1 Z814 1),Z1787,Z3436,Z4088⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1167 71),(R u37 Z2291 37),Z3823⟩,⟨Z456,(R (R Z1469 u25 25) u61 61),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3958⟩,⟨Z696,Z1583,(R (R Z3205 u122 122) u128 128),(R Z4029 u115 115)⟩,⟨Z876,(R u101 Z1899 101),Z3509,(R Z4112 u100 100)⟩⟩,⟨⟨Z264,(R u120 Z1217 120),Z2358,Z3896⟩,⟨Z496,Z1508,(R u120 Z2781 120),(R Z3974 u114 114)⟩,⟨(R u71 Z748 71),Z1605,(R (R Z3259 u123 123) u128 128),Z4049⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),Z3589,(R Z4134 u114 114)⟩⟩,⟨⟨(R u71 Z332 71),Z1288,Z2379,Z3913⟩,⟨Z547,Z1535,(R u120 Z2841 120),(R Z3992 u84 84)⟩,⟨Z785,(R (R Z1657 u92 92) u128 128),Z3341,(R Z4067 u100 100)⟩,⟨Z1051,(R u121 Z2093 121),Z3656,(R Z4160 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1126,(R u108 Z2200 108),Z3759⟩,⟨(R u65 Z422 65),(R Z1393 u123 123),(R Z2460 u44 44),Z3943⟩,⟨Z644,Z1563,(R u121 Z3132 121),Z4017⟩,⟨(R u65 Z840 65),(R (R Z1842 u44 44) u52 52),Z3445,(R Z4092 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1174 71),(R u101 Z2311 101),Z3861⟩,⟨Z473,Z1477,(R u101 Z2729 101),Z3962⟩,⟨Z703,Z1588,(R (R Z3210 u122 122) u128 128),Z4035⟩,⟨Z882,(R u37 Z1906 37),Z3515,Z4116⟩⟩,⟨⟨Z290,(R u120 Z1228 120),Z2365,(R Z3900 u84 84)⟩,⟨Z503,Z1515,(R u120 Z2794 120),(R Z3980 u84 84)⟩,⟨Z762,Z1616,Z3268,(R Z4053 u100 100)⟩,⟨Z991,(R u101 (R u71 Z1988 71) 101),Z3610,Z4140⟩⟩,⟨⟨(R u7 Z339 7),Z1331,Z2385,Z3920⟩,⟨(R Z570 u44 44),Z1539,(R u120 (R u116 Z2897 116) 120),(R Z3998 u84 84)⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z3385,Z4071⟩,⟨(R Z1072 u69 69),Z2112,Z3670,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1098,(R u108 Z2147 108),Z3708⟩,⟨(R u71 Z362 71),(R (R Z1340 u92 92) u122 122),Z2411,Z3926⟩,⟨(R u108 Z585 108),Z1544,(R u121 Z2940 121),Z4003⟩,⟨Z803,Z1712,Z3410,Z4078⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1139 7),(R u108 Z2256 108),Z3783⟩,⟨Z441,Z1400,Z2470,(R Z3948 u100 100)⟩,⟨Z678,Z1569,(R u121 Z3143 121),(R Z4022 u100 100)⟩,⟨(R u65 Z853 65),(R u101 Z1889 101),Z3454,(R Z4103 u100 100)⟩⟩,⟨⟨Z159,Z1187,Z2329,Z3880⟩,⟨Z483,Z1498,(R u101 Z2745 101),Z3967⟩,⟨(R u71 Z733 71),Z1594,(R (R Z3233 u59 59) u61 61),Z4040⟩,⟨(R (R Z914 u84 84) u114 114),(R u101 Z1936 101),Z3564,(R Z4121 u114 114)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1271 121),Z2372,Z3905⟩,⟨Z522,Z1528,Z2817,(R Z3985 u84 84)⟩,⟨Z773,Z1631,Z3322,Z4058⟩,⟨(R Z996 u52 52),Z2022,Z3617,(R Z4147 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1113,(R Z2168 u122 122),Z3719⟩,⟨Z386,(R (R Z1365 u25 25) u59 59),Z2424,Z3935⟩,⟨Z609,Z1553,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4008⟩,⟨Z809,Z1728,Z3432,Z4085⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1161 71),(R u124 (R u108 Z2268 108) 124),Z3791⟩,⟨Z452,Z1408,(R (R Z2537 u114 114) u115 115),Z3953⟩,⟨Z690,Z1580,Z3158,Z4026⟩,⟨Z865,(R u101 Z1895 101),Z3469,(R Z4107 u100 100)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z1205 u56 56),Z2341,Z3885⟩,⟨Z487,Z1502,Z2762,Z3971⟩,⟨(R u71 Z742 71),Z1600,Z3251,(R Z4044 u114 114)⟩,⟨Z922,(R u101 Z1940 101),Z3577,Z4131⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1279 121),Z2376,Z3909⟩,⟨Z540,Z1532,(R Z2829 u56 56),(R Z3989 u84 84)⟩,⟨Z777,(R (R Z1654 u92 92) u128 128),Z3335,Z4064⟩,⟨Z1032,(R u120 Z2053 120),Z3645,(R (R Z4153 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1121,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3753⟩,⟨(R (R Z410 u25 25) u41 41),(R (R Z1390 u92 92) u123 123),Z2435,(R Z3940 u84 84)⟩,⟨Z631,Z1559,(R u58 (R u57 Z2954 57) 58),(R Z4012 u115 115)⟩,⟨(R u1 Z817 1),(R (R Z1814 u100 100) u115 115),Z3437,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1169 71),(R u101 Z2304 101),Z3824⟩,⟨Z458,(R (R Z1470 u25 25) u61 61),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3959⟩,⟨Z700,Z1584,(R (R Z3206 u122 122) u128 128),Z4032⟩,⟨Z877,(R u101 Z1901 101),Z3510,(R Z4113 u100 100)⟩⟩,⟨⟨Z287,Z1222,Z2359,Z3897⟩,⟨Z497,Z1511,(R u120 Z2783 120),(R Z3975 u115 115)⟩,⟨(R u71 Z749 71),Z1606,(R (R Z3260 u123 123) u128 128),Z4050⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),Z3591,(R Z4135 u115 115)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1309 u25 25),Z2381,Z3914⟩,⟨Z548,Z1536,(R u120 (R u116 Z2886 116) 120),(R (R Z3993 u84 84) u114 114)⟩,⟨Z787,(R (R Z1658 u92 92) u128 128),Z3359,Z4068⟩,⟨Z1054,(R u121 Z2096 121),Z3658,(R Z4161 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1127,(R u108 Z2203 108),Z3760⟩,⟨(R u65 Z424 65),Z1395,(R Z2461 u44 44),Z3944⟩,⟨(R Z647 u69 69),Z1564,(R u121 Z3136 121),Z4018⟩,⟨(R u65 Z843 65),(R (R Z1843 u44 44) u52 52),Z3446,(R Z4094 u115 115)⟩⟩,⟨⟨Z155,(R u71 Z1175 71),(R u101 Z2313 101),Z3866⟩,⟨Z476,Z1494,(R u101 Z2732 101),Z3963⟩,⟨Z704,Z1589,Z3211,Z4036⟩,⟨Z883,(R u37 Z1907 37),Z3524,Z4117⟩⟩,⟨⟨Z293,(R Z1229 u84 84),Z2367,Z3901⟩,⟨Z509,Z1516,(R u120 Z2795 120),(R Z3981 u84 84)⟩,⟨Z765,Z1627,Z3274,Z4054⟩,⟨(R Z992 u52 52),(R u101 (R u71 Z1997 71) 101),Z3613,(R Z4141 u114 114)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1336 u92 92) u122 122),Z2388,Z3921⟩,⟨(R Z571 u44 44),Z1540,(R u120 (R u116 Z2898 116) 120),Z3999⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),Z3386,Z4072⟩,⟨(R Z1073 u69 69),Z2117,Z3689,(R Z1073 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717751 ok1717751)
