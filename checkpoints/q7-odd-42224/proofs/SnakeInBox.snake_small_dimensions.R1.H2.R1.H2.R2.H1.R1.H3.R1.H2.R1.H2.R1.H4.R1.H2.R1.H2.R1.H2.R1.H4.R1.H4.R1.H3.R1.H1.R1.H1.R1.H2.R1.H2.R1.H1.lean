import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539285) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 16644636744) (lf 55528357437477) (lf 55528357437477)) (lf 46734412161093) (lf 136904835915945)) (node (node (lf 9961593105864873607174) (lf 11274616839) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044928033423917192) (lf 15906480269) (lf 958563)) (node (node (lf 117110136348821) (lf 116558702215196) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 16711950549) (lf 16980590812)) (node (node (lf 990879889489084564) (lf 13893025846) (lf 990879889489084564) (lf 990879889489084564)) (lf 94905178124558541550665754) (lf 53332690051105) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 16912449615) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 15906726115)) (node (node (lf 82209907429036952849055752) (lf 1105999) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053937981860438178) (lf 101553901350691461298487312) (lf 2023603)) (node (node (lf 84023517438318590189256710) (lf 11274936360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550840499) (lf 14967087323) (lf 8389533761)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 33539064438813) (lf 15504007331) (lf 3326251))) (node (node (node (lf 1630343) (lf 3211631) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 126458870415456) (lf 30239724216359) (lf 30239724216359)) (lf 12101532530700077006856) (lf 68726792429645)) (node (node (lf 10403111059) (lf 16912449543) (lf 10403111059) (lf 10403111059)) (lf 1062946280693907620) (lf 46734814781461) (lf 974935)) (node (node (lf 10330428900450345598984) (lf 11543371820) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12148162724) (lf 51132995575837) (lf 3482023)) (node (node (lf 106113677910173) (lf 12885819456) (lf 106113677910173) (lf 106113677910173)) (lf 4228341807) (lf 1062977070778040484) (lf 3506487))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 1053962173398220994) (lf 62129856929895)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 12618104419007622332438) (lf 1007723)) (node (node (lf 102815008792731) (lf 12080242740) (lf 102815008792731) (lf 102815008792731)) (lf 1107989974220161174) (lf 139103053652125) (lf 3358995)) (node (node (lf 11208532131) (lf 15435874371) (lf 11208532131) (lf 11208532131)) (lf 96716463925156082222497824) (lf 9076870067985174806694) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 14362001487) (lf 29140078338053) (lf 29140078338053)) (lf 55530236715013) (lf 128108474212521)) (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 32438747504683) (lf 778319) (lf 974931)) (node (node (lf 7822230220957885309074) (lf 126454307012636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 797232803100295312) (lf 16711852185) (lf 1007711)) (node (node (lf 4228128799) (lf 125356540198966) (lf 4228128799) (lf 4228128799)) (lf 138001528610971) (lf 15101304993) (lf 3359011))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 125358553464916) (lf 99517413499013) (lf 99517413499013)) (lf 98531217821735768159698950) (lf 9224444023324234498218)) (node (node (lf 10805715081) (lf 14362001415) (lf 10805715081) (lf 10805715081)) (lf 26941055131685) (lf 1728595) (lf 1859795)) (node (node (lf 118209782161559) (lf 123156577386536) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 16846151899) (lf 3187075)) (node (node (lf 1318945) (lf 16644522042) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 59930162520133) (lf 3457325))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (lf 745551) (lf 110016824881924623630434348)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 12544308438262509879316) (lf 7986667575)) (node (node (lf 88520954929289) (lf 123156845821996) (lf 88520954929289) (lf 88520954929289)) (lf 12148048020) (lf 139103322218715) (lf 3178761)) (node (node (lf 106113677893785) (lf 13423370312) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405495) (lf 56631493189671) (lf 3440955))) (node (node (node (lf 24740957888517) (lf 3473789) (lf 24740957888517) (lf 24740957888517)) (lf 89464347790445215167578120) (lf 6241755205) (lf 62129856897071)) (node (node (lf 99516071190675) (lf 16644243480) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 14430036119) (lf 8255135803)) (node (node (lf 981871590655615122) (lf 123157382692916) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558581) (lf 6510338139) (lf 3211543)) (node (node (lf 11476983971) (lf 2031683) (lf 11476983971) (lf 11476983971)) (lf 106115624206496) (lf 57731273498665) (lf 3195211)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 15301640271) (lf 95119098552483) (lf 95119098552483)) (lf 117111747322053) (lf 1117020815994978472)) (node (node (lf 1695903) (lf 12885426183) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 1827023) (lf 1007667)) (node (node (lf 17044108140563) (lf 94569274638376) (lf 17044108140563) (lf 17044108140563)) (lf 3557187619) (lf 16711753881) (lf 14093861976347205419070)) (node (node (lf 6375858207) (lf 138550679928886) (lf 6375858207) (lf 6375858207)) (lf 1126004372998013082) (lf 7181475939) (lf 3375401))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 138552693194836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1646665) (lf 68726792478821)) (node (node (lf 7674638256168252833928) (lf 15301640199) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238057828838834188) (lf 6107619411) (lf 8389566565)) (node (node (lf 7895918115861830975622) (lf 16644374568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 53332555817045) (lf 3260675)) (node (node (lf 18143888220177) (lf 109964048269376) (lf 18143888220177) (lf 18143888220177)) (lf 68723570810925) (lf 107598678076773038304280612) (lf 3391797))) (node (node (node (lf 79791760533807327459983364) (lf 3391859) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 15435956326) (lf 100616656707747) (lf 100616656707747)) (lf 1679555) (lf 139104127590605)) (node (node (lf 46732801122323) (lf 105563317338136) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 14832804051) (lf 16577781975)) (node (node (lf 720660063086346376) (lf 16644407340) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104730989123407855654) (lf 123709890928845) (lf 3162383)) (node (node (lf 123708011454617) (lf 14227767363) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372703) (lf 108203214782563847118569510) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824421) (lf 100344827939109294114897932) (lf 131407344681134)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 16711868629) (lf 16846250171)) (node (node (lf 85835946946058649289785356) (lf 16644472884) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 31339772715033) (lf 52232909938719) (lf 3408153)) (node (node (lf 24741763391523) (lf 13422420040) (lf 24741763391523) (lf 24741763391523)) (lf 581699) (lf 62129454227529) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 917583) (lf 125905692565667) (lf 125905692565667)) (lf 125908377182341) (lf 7449960547)) (node (node (lf 5435957261) (lf 13422362631) (lf 5435957261) (lf 5435957261)) (lf 129204361732267) (lf 62127843418185) (lf 111830139851395718072385586)) (node (node (lf 47830836387863) (lf 105564391079976) (lf 47830836387863) (lf 47830836387863)) (lf 3691405331) (lf 1794139) (lf 925793)) (node (node (lf 12819112095) (lf 12482895930) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 15504023779) (lf 3522857))) (node (node (node (lf 581639) (lf 3441003) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 14362214486) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 44535120437257) (lf 62129722662989)) (node (node (lf 82814444134824463330082835) (lf 917511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130303739125925) (lf 14698602707) (lf 7852564533)) (node (node (lf 31337759301653) (lf 102266124582956) (lf 31337759301653) (lf 31337759301653)) (lf 93091568007182266614972436) (lf 53332555767885) (lf 3350935)) (node (node (lf 53328528744465) (lf 117660629778496) (lf 53328528744465) (lf 53328528744465)) (lf 4362592311) (lf 107598678076773038304034852) (lf 3522869))) (node (node (node (lf 110512261111941) (lf 3539315) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005875364007) (lf 16912449648) (lf 127005875364007) (lf 127005875364007)) (lf 1925327) (lf 1135037413930598572)) (node (node (lf 46730922074117) (lf 10201194520) (lf 46730922074117) (lf 46730922074117)) (lf 7449600047) (lf 990909030104334484) (lf 16712122600)) (node (node (lf 50031738724379) (lf 105565196386356) (lf 50031738724379) (lf 50031738724379)) (lf 93696104730988573316399126) (lf 139103322218653) (lf 3293455)) (node (node (lf 1335331) (lf 15033172035) (lf 1335331) (lf 1335331)) (lf 864796144030826654) (lf 9076870068535266394278) (lf 3293511))) (node (node (node (lf 918828891648401540) (lf 10200743943) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289445) (lf 15906480325) (lf 7583965233)) (node (node (lf 99516071190661) (lf 13087506460) (lf 99516071190661) (lf 99516071190661)) (lf 62125695672361) (lf 15101255833) (lf 114852565098911132447113276)) (node (node (lf 121506572230805) (lf 12214362166) (lf 121506572230805) (lf 121506572230805)) (lf 35737953443865) (lf 1008928926708908190) (lf 3522841)) (node (node (lf 55528357404707) (lf 123158724870216) (lf 55528357404707) (lf 55528357404707)) (lf 1630403) (lf 136904835916005) (lf 3391829))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 29139809902597) (lf 138551887888456) (lf 29139809902597) (lf 29139809902597)) (lf 55530505183301) (lf 128108608430249)) (node (node (lf 1187975) (lf 11275395112) (lf 1187975) (lf 1187975)) (lf 1044931881915957384) (lf 1695823) (lf 958547)) (node (node (lf 117110136283269) (lf 117658213859356) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766697) (lf 15101239449) (lf 139105000063196)) (node (node (lf 990879889489084556) (lf 116560447045686) (lf 990879889489084556) (lf 990879889489084556)) (lf 94905178115550791936065562) (lf 12986944728738600452128) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 16913129596) (lf 99517145063557) (lf 99517145063557)) (lf 56630687899719) (lf 16846266603)) (node (node (lf 9731940489) (lf 1695879) (lf 9731940489) (lf 9731940489)) (lf 1053944579064430763) (lf 123709085556937) (lf 2056419)) (node (node (lf 84023517546408279781031942) (lf 13892911144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170915) (lf 14832853203) (lf 8389402689)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 15772442787) (lf 3375405))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628003282983) (lf 15033303136) (lf 56628003282983) (lf 56628003282983)) (lf 15638012103) (lf 68726792429613)) (node (node (lf 12013723795) (lf 16912539772) (lf 12013723795) (lf 12013723795)) (lf 1062946280693907596) (lf 51132995510293) (lf 974903)) (node (node (lf 10330428900450345582600) (lf 13892943916) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12148162708) (lf 68725718556701) (lf 3514795)) (node (node (lf 106113677910169) (lf 16644571200) (lf 106113677910169) (lf 106113677910169)) (lf 4228341791) (lf 1044961022799544484) (lf 3522871))) (node (node (node (lf 7379454317793297612932) (lf 3375485) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 26940786663461) (lf 1679437) (lf 7584211051)) (node (node (lf 46732801122309) (lf 125354526933016) (lf 46732801122309) (lf 46732801122309)) (lf 16040468655) (lf 12618104422856248573974) (lf 1007707)) (node (node (lf 102814874558611) (lf 13893009460) (lf 102814874558611) (lf 102814874558611)) (lf 1107986125593821334) (lf 8265136760400524181660) (lf 3490067)) (node (node (lf 11476967587) (lf 15436636262) (lf 11476967587) (lf 11476967587)) (lf 106115624206496) (lf 1908841) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 14362992726) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 136904835670185)) (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 909391) (lf 974899)) (node (node (lf 7822230220957683957892) (lf 10469900316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466419) (lf 16711950537) (lf 8255299647)) (node (node (lf 6375596059) (lf 126456051843126) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 1013431976714698912) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 11879456905) (lf 14362402902) (lf 11879456905) (lf 11879456905)) (lf 24741897609229) (lf 5839167571) (lf 1859763)) (node (node (lf 118209782145171) (lf 125355600674856) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 14967070875) (lf 3195139)) (node (node (lf 18144022470681) (lf 138550948364346) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311925) (lf 59930162520101) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 40133852274697) (lf 40133852274697)) (node (lf 88858040197222780681601030) (lf 15301738596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 876623) (lf 139104127639781)) (node (node (lf 15944596496403) (lf 98966247473176) (lf 15944596496403) (lf 15944596496403)) (lf 3288719399) (lf 12544308434414017740820) (lf 16712130791)) (node (node (lf 10268893321) (lf 125355869110316) (lf 10268893321) (lf 10268893321)) (lf 1499191) (lf 123709890977949) (lf 3211529)) (node (node (lf 106113677893777) (lf 647235) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3522875))) (node (node (node (lf 42334217805837) (lf 3539325) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826474012186542088) (lf 7315497029) (lf 7449960551)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 9076798001593970114710) (lf 16980599019)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813353) (lf 6510338135) (lf 3277079)) (node (node (lf 15235113123) (lf 2031811) (lf 15235113123) (lf 15235113123)) (lf 106115624206496) (lf 62129454243913) (lf 3244363)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 15302516836) (lf 99517145063587) (lf 99517145063587)) (lf 125907840344261) (lf 1925227)) (node (node (lf 1695919) (lf 12886007872) (lf 1695919) (lf 1695919)) (lf 10994736881380318601250) (lf 1958095) (lf 811091)) (node (node (lf 30238247673875) (lf 98967321215016) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 1117015867253227720) (lf 1024113)) (node (node (lf 86441664369572614550798358) (lf 105565599039546) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1126002723126591642) (lf 6778806307) (lf 3408169))) (node (node (node (lf 73735) (lf 3539303) (lf 73735) (lf 73735)) (node (lf 8412526040113757855906) (lf 123159664394326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 44535120453701) (lf 59930565189677)) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (lf 90673421238059478307602444) (lf 5839151123) (lf 8389566549)) (node (node (lf 7896026205551422750854) (lf 138549740404776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93089501971846011145191444) (lf 53332555816989) (lf 3285391)) (node (node (lf 35736342732825) (lf 12885549120) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 107598382910851810972958756) (lf 3424565))) (node (node (node (lf 79791760605864921497911300) (lf 3424627) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 16644882534) (lf 100617059377319) (lf 100617059377319)) (lf 1794253) (lf 139104127590573)) (node (node (lf 15944596496389) (lf 10201096216) (lf 15944596496389) (lf 15944596496389)) (lf 4228243499) (lf 14832804037) (lf 16577781943)) (node (node (lf 1269787) (lf 138550008840236) (lf 1269787) (lf 1269787)) (lf 93696104730989123407855638) (lf 139103322218709) (lf 3211535)) (node (node (lf 123708011454609) (lf 14228676692) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309487) (lf 128108608643239) (lf 3211591))) (node (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (lf 92919941079177) (lf 14832771277) (lf 62129856946257)) (node (node (lf 86321931657349) (lf 100066027552796) (lf 86321931657349) (lf 86321931657349)) (lf 26941189365801) (lf 14430150809) (lf 16846119099)) (node (node (lf 85837127663781805736280084) (lf 138550545711156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953542185) (lf 6376054815) (lf 3424537)) (node (node (lf 29139809902627) (lf 13893173320) (lf 29139809902627) (lf 29139809902627)) (lf 680003) (lf 62129454227497) (lf 3440973)))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 1695856) (lf 125906229436579) (lf 125906229436579)) (lf 7822338331541218279556) (lf 8255299691)) (node (node (lf 2214731785) (lf 13422878792) (lf 2214731785) (lf 2214731785)) (lf 102815948431523) (lf 62128917192777) (lf 2056439)) (node (node (lf 47832447000599) (lf 11274838056) (lf 47832447000599) (lf 47832447000599)) (lf 3959840803) (lf 6376104027) (lf 925761)) (node (node (lf 14966595743) (lf 13893058618) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 15772459235) (lf 3195179))) (node (node (node (lf 1122439) (lf 3457387) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 16644751446) (lf 1368103) (lf 1368103)) (lf 12101532530700077023300) (lf 62129722662957)) (node (node (lf 10134659219) (lf 1106032) (lf 10134659219) (lf 10134659219)) (lf 97318390243469) (lf 14430134419) (lf 7852433461)) (node (node (lf 10330320810210796666888) (lf 105564659515436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 93091568025196665124454420) (lf 53332555767837) (lf 3391749)) (node (node (lf 87045020344130017658339344) (lf 123158187999296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576148527) (lf 128108474425509) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 16913465468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1794243) (lf 1067481769849749676)) (node (node (lf 46732801155093) (lf 13892780056) (lf 46732801155093) (lf 46732801155093)) (lf 91277957943850287122169894) (lf 1761367) (lf 2056315)) (node (node (lf 50029859659795) (lf 12080144436) (lf 50029859659795) (lf 50029859659795)) (lf 105015642841239) (lf 139103053717709) (lf 3326223)) (node (node (lf 2617548835) (lf 15033983072) (lf 2617548835) (lf 2617548835)) (lf 860289795624386718) (lf 8781695141208057757862) (lf 3342663))) (node (node (node (lf 647185) (lf 10201653272) (lf 647185) (lf 647185)) (lf 128104447385737) (lf 13758931085) (lf 111225344864161882050265136)) (node (node (lf 117110136316053) (lf 109961632350236) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672337) (lf 16711868617) (lf 139105067180253)) (node (node (lf 121506840682645) (lf 13087719478) (lf 121506840682645) (lf 121506840682645)) (lf 1531963) (lf 1004422578034032798) (lf 3244315)) (node (node (lf 55528894275619) (lf 125357748158536) (lf 55528894275619) (lf 55528894275619)) (lf 1728707) (lf 128108608659657) (lf 3424597))))) (node (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 14227767375) (lf 55528894308389) (lf 55528894308389)) (lf 55531042054213) (lf 136904835899593)) (node (node (lf 1302673) (lf 11543830572) (lf 1302673) (lf 1302673)) (lf 1044931881915941000) (lf 663631) (lf 958515)) (node (node (lf 6641530511650192507012) (lf 123155772080156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766673) (lf 16711852233) (lf 16980476124)) (node (node (lf 990879889489035404) (lf 117659958689846) (lf 990879889489035404) (lf 990879889489035404)) (lf 105015911276715) (lf 123710025212065) (lf 3178785))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (lf 98530627489893313900199942) (lf 15906726059)) (node (node (lf 10805715085) (lf 14227767303) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 123709085556881) (lf 2056403)) (node (node (lf 100615582834835) (lf 116559507521576) (lf 100615582834835) (lf 100615582834835)) (lf 12148170899) (lf 16846135515) (lf 7584096321)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 8634112179769926238370) (lf 3391789))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540153895) (lf 16644833376) (lf 56628540153895) (lf 56628540153895)) (lf 13490495625) (lf 59930162339885)) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (lf 1062944631225090188) (lf 12544308438262509879364) (lf 7986798679)) (node (node (lf 88520954929301) (lf 116559775957036) (lf 88520954929301) (lf 88520954929301)) (lf 99517749035156) (lf 105180088500219139439820828) (lf 3522821)) (node (node (lf 123708011454623) (lf 138551351017536) (lf 123708011454623) (lf 123708011454623)) (lf 4228309039) (lf 1062975421309026468) (lf 3359035))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 5436448837) (lf 62129856929839)) (node (node (lf 83418980732527781374738436) (lf 126454038577176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 14430134471) (lf 1007675)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 1107989974220062870) (lf 1826911) (lf 3522835)) (node (node (lf 12013838499) (lf 917571) (lf 12013838499) (lf 12013838499)) (lf 12953567408) (lf 62129454243941) (lf 3539273)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 15033172047) (lf 55528357404677) (lf 55528357404677)) (lf 55530505150469) (lf 1049465172316979368)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 1712335) (lf 1007715)) (node (node (lf 7822230220957885309060) (lf 16644276252) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691421747) (lf 15101141145) (lf 8255168575)) (node (node (lf 4228112407) (lf 12214730806) (lf 4228112407) (lf 4228112407)) (lf 1126004372998078634) (lf 1859683) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 14227996756) (lf 125905692565637) (lf 125905692565637)) (lf 8486430125394151096454) (lf 62129722712165)) (node (node (lf 11879587985) (lf 15033171975) (lf 11879587985) (lf 11879587985)) (lf 59927477755949) (lf 6107603027) (lf 1728691)) (node (node (lf 118209782210711) (lf 126455112319016) (lf 118209782210711) (lf 118209782210711)) (lf 12550824099) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 53328528793629) (lf 12885450816) (lf 53328528793629) (lf 53328528793629)) (lf 35738221912093) (lf 59930162274341) (lf 3522863))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 16644866148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12175328519692063703106) (lf 130307900350637)) (node (node (lf 29138736029715) (lf 100065759117336) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 102762974726246480931749908) (lf 16712130775)) (node (node (lf 88520954912905) (lf 126455380754476) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680279) (lf 139103053766869) (lf 3227913)) (node (node (lf 123708011454621) (lf 1597519) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3350935))) (node (node (node (lf 9887797112474236461060) (lf 3359103) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826477860678582280) (lf 5167947789) (lf 7449927727)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 15101255893) (lf 16980599003)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 53332690001951) (lf 3326231)) (node (node (lf 8338730055520019054755) (lf 16912449603) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953452704) (lf 62129454243881) (lf 3260747)))) (node (node (node (node (lf 873787397950718084) (lf 3277151) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 15435874383) (lf 125905424130211) (lf 125905424130211)) (lf 117111478853765) (lf 7449976939)) (node (node (lf 927837191354318982) (lf 1105987) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218878664867) (lf 1712209) (lf 811059)) (node (node (lf 47830433718291) (lf 100066832859176) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 1008923978503880856) (lf 1024097)) (node (node (lf 10805829787) (lf 13087752250) (lf 10805829787) (lf 10805829787)) (lf 35738222026805) (lf 7181492323) (lf 3457321))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 40136939708425) (lf 68726792478765)) (node (node (lf 1543675923) (lf 15435874311) (lf 1543675923) (lf 1543675923)) (lf 97318390292645) (lf 6107586579) (lf 8389566517)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (lf 93091568025198314593337380) (lf 68725718605909) (lf 3293443)) (node (node (lf 53328528777241) (lf 13893107776) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 107598678058756990325784612) (lf 3473717))) (node (node (node (lf 92918464454789) (lf 3473779) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875314855) (lf 138553901154406) (lf 127005875314855) (lf 127005875314855)) (lf 1925325) (lf 130307497500845)) (node (node (lf 29139004497941) (lf 13087473688) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 14832803989) (lf 16577650871)) (node (node (lf 32437673631771) (lf 100067638165556) (lf 32437673631771) (lf 32437673631771)) (lf 93696104703966975552176150) (lf 139103322218701) (lf 3244303)) (node (node (lf 8264866511433774596240) (lf 14362001475) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309471) (lf 135805324288167) (lf 3227975))) (node (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402149) (lf 15906513101) (lf 7584194641)) (node (node (lf 99516339658901) (lf 102265050841116) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 15101255881) (lf 2072701)) (node (node (lf 85837127663781805736230924) (lf 102266795671606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953542169) (lf 105784551419033653416149022) (lf 3473689)) (node (node (lf 55528088969251) (lf 116561655005256) (lf 55528088969251) (lf 55528088969251)) (lf 811075) (lf 57731139051561) (lf 3178833)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375461) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517413531813) (lf 2031695) (lf 99517413531813) (lf 99517413531813)) (lf 8412634141899923931268) (lf 109412288176133265261609002)) (node (node (lf 3288473609) (lf 647175) (lf 3288473609) (lf 3288473609)) (lf 129204227498147) (lf 53331750363153) (lf 2023651)) (node (node (lf 30238650327059) (lf 13087604776) (lf 30238650327059) (lf 30238650327059)) (lf 3959840787) (lf 6241869851) (lf 794689)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 15369789603) (lf 3244331))) (node (node (node (lf 1237127) (lf 3539307) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 138552827412566) (lf 30239321546787) (lf 30239321546787)) (lf 12101532526851584983048) (lf 68727060930605)) (node (node (lf 10403094675) (lf 2031623) (lf 10403094675) (lf 10403094675)) (lf 130303739076749) (lf 8043744303020015894674) (lf 2023543)) (node (node (lf 10330428900450345598996) (lf 13087637548) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 93091568025198314593222676) (lf 53332555702301) (lf 3449251)) (node (node (lf 87046201075363972919820304) (lf 125357211287616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638576148511) (lf 130307766132901) (lf 3408183))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 1925315) (lf 1135037413527748780)) (node (node (lf 29139004465157) (lf 116558433779736) (lf 29139004465157) (lf 29139004465157)) (lf 11879702699) (lf 12618104422856248672326) (lf 1024123)) (node (node (lf 50031738707987) (lf 13087703092) (lf 50031738707987) (lf 50031738707987)) (lf 855784546461073558) (lf 121510330736797) (lf 3440913)) (node (node (lf 2886000675) (lf 15301640259) (lf 2886000675) (lf 2886000675)) (lf 1581121) (lf 9076843046387410583718) (lf 3375433))) (node (node (node (lf 647199) (lf 10469212167) (lf 647199) (lf 647199)) (lf 792726454291169416) (lf 15906611405) (lf 974965)) (node (node (lf 99516339626117) (lf 10469629980) (lf 99516339626117) (lf 99516339626117)) (lf 62126769446953) (lf 16711868569) (lf 139105000063196)) (node (node (lf 720662262378037388) (lf 109963377180726) (lf 720662262378037388) (lf 720662262378037388)) (lf 34638576050203) (lf 1843297) (lf 3375389)) (node (node (lf 29140078370853) (lf 126457259802696) (lf 29140078370853) (lf 29140078370853)) (lf 1859779) (lf 128108608659625) (lf 3473749))))) (node (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 55528088969221) (lf 14228774996) (lf 55528088969221) (lf 55528088969221)) (lf 46734143692805) (lf 136904835899561)) (node (node (lf 1433745) (lf 12080021511) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 647239) (lf 974947)) (node (node (lf 7822122132367603810436) (lf 125354795368476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 14295834777) (lf 1007727)) (node (node (lf 2214846487) (lf 123157516910646) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 15101305041) (lf 3277089))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (node (lf 125905424130181) (lf 123159530176596) (lf 125905424130181) (lf 125905424130181)) (lf 98531217785703672605851654) (lf 16846282987)) (node (node (lf 11879456909) (lf 14228185172) (lf 11879456909) (lf 11879456909)) (lf 1417261) (lf 1008921229322191048) (lf 2056371)) (node (node (lf 100615985504407) (lf 117659019165736) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 14832853147) (lf 3162371)) (node (node (lf 14966841503) (lf 12483166266) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 1876069) (lf 3440941))) (node (node (node (lf 40134925950981) (lf 3408241) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540137507) (lf 138553498501216) (lf 56628540137507) (lf 56628540137507)) (lf 647245) (lf 68726792233005)) (node (node (lf 7748434236364146507923) (lf 92369177608216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1062946280693858444) (lf 12544200348022960848916) (lf 7986798647)) (node (node (lf 10268893333) (lf 117659287601196) (lf 10268893333) (lf 10268893333)) (lf 99517749035156) (lf 105181121531399715726917660) (lf 3547567)) (node (node (lf 88521223381137) (lf 13422362691) (lf 88521223381137) (lf 88521223381137)) (lf 4228309023) (lf 1892455) (lf 3391803))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826477860678582308) (lf 5436448781) (lf 7584211047)) (node (node (lf 86321931657363) (lf 10201464856) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 14430134423) (lf 8255266875)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (lf 9076653868811560468630) (lf 53332690034775) (lf 3178773)) (node (node (lf 15235063971) (lf 1597552) (lf 15235063971) (lf 15235063971)) (lf 12953567392) (lf 57731273498697) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 15034081376) (lf 55528894275589) (lf 55528894275589)) (lf 55531042021381) (lf 1117020816129196200)) (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 58827831861283) (lf 1695943) (lf 1007699)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 16711950489) (lf 7449862207)) (node (node (lf 6375596055) (lf 16644489270) (lf 6375596055) (lf 6375596055)) (lf 1126004372998078618) (lf 6913040483) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 16644735060) (lf 125906229436549) (lf 125906229436549)) (lf 8486466157489704943750) (lf 62129722712109)) (node (node (lf 14027202705) (lf 15033491552) (lf 14027202705) (lf 14027202705)) (lf 90673421238059478307651620) (lf 5704933395) (lf 1126035161941164210)) (node (node (lf 6715326495144419672198) (lf 11275206696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824083) (lf 1810525) (lf 3252619)) (node (node (lf 35736342749209) (lf 13087801408) (lf 35736342749209) (lf 35736342749209)) (lf 33538661785629) (lf 107598678076773038304280644) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 138553766936676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1695949) (lf 139104127639725)) (node (node (lf 46730922074131) (lf 102264782405656) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 12544308438262509764628) (lf 16712130743)) (node (node (lf 10805780629) (lf 11543642156) (lf 10805780629) (lf 10805780629)) (lf 93694038668630720082395158) (lf 139103053766813) (lf 3178765)) (node (node (lf 106113677861009) (lf 1695939) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372719) (lf 108203214755541699262988326) (lf 3440961))) (node (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826477860678565896) (lf 7315628109) (lf 110620845065368920025317422)) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 14430150857) (lf 16980598971)) (node (node (lf 51129505521677) (lf 12080513076) (lf 51129505521677) (lf 51129505521677)) (lf 35737953558553) (lf 6376087639) (lf 3375385)) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (lf 565315) (lf 57731273269289) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 15436734566) (lf 99517413499043) (lf 99517413499043)) (lf 125908377247941) (lf 7315742763)) (node (node (lf 1187857) (lf 1597575) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 53331750395977) (lf 679987)) (node (node (lf 30238650343447) (lf 102265856147496) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 1117015867253129368) (lf 1024065)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 6913024035) (lf 3506473))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 126458199326806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 44535120453641) (lf 68727060930661)) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (lf 130304007577771) (lf 14430150867) (lf 7852564565)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (lf 93091568025198314593337364) (lf 51133398294557) (lf 3326211)) (node (node (lf 35736342700049) (lf 116561118134336) (lf 35736342700049) (lf 35736342700049)) (lf 4362592315) (lf 107598678076771388835266596) (lf 3506485))) (node (node (node (lf 92919001325701) (lf 3506547) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875298467) (lf 2031728) (lf 127005875298467) (lf 127005875298467)) (lf 1794255) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 14295802005) (lf 16712130793)) (node (node (lf 32437539397651) (lf 102266661453876) (lf 32437539397651) (lf 32437539397651)) (lf 93696104730989123407757334) (lf 123709890863261) (lf 3260687)) (node (node (lf 8265006124671624741008) (lf 14362894422) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 864796144299262110) (lf 9076870068535266394310) (lf 3260743))) (node (node (node (lf 918820095555379332) (lf 3506559) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104984289447) (lf 14832738501) (lf 62129722499121)) (node (node (lf 117108525703317) (lf 105563585773596) (lf 117108525703317) (lf 117108525703317)) (lf 26941055115281) (lf 16711950551) (lf 68727732019261)) (node (node (lf 88521223397525) (lf 105565330604086) (lf 88521223397525) (lf 88521223397525)) (lf 31339638497305) (lf 123710025195735) (lf 3490073)) (node (node (lf 29140078338083) (lf 117661166649416) (lf 29140078338083) (lf 29140078338083)) (lf 1614019) (lf 62129453998121) (lf 3375445)))) (node (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 2031823) (lf 95119098552453) (lf 95119098552453)) (lf 8412670170696942895236) (lf 16040960235)) (node (node (lf 5435957257) (lf 1695751) (lf 5435957257) (lf 5435957257)) (lf 129205167022243) (lf 62127843385361) (lf 2023635)) (node (node (lf 47832446984211) (lf 109962437656616) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 104576584825608357357961242) (lf 8389533793)) (node (node (lf 12819095707) (lf 117660227125306) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 15772475619) (lf 3309867))) (node (node (node (lf 1368199) (lf 3195245) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 125359358771296) (lf 56627600613411) (lf 56627600613411)) (lf 12101532530700077023240) (lf 62129722466349)) (node (node (lf 14161191059) (lf 2031751) (lf 14161191059) (lf 14161191059)) (lf 792728653582860428) (lf 1744981) (lf 974951)) (node (node (lf 10330428896601853558792) (lf 109962706092076) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 99517816152213) (lf 68725987057693) (lf 3457285)) (node (node (lf 88521357631641) (lf 126456722931776) (lf 88521357631641) (lf 88521357631641)) (lf 4228341815) (lf 1062977070778040516) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707295297670) (lf 1925339) (lf 1957999)) (node (node (lf 46731190509573) (lf 117657945423896) (lf 46731190509573) (lf 46731190509573)) (lf 11879702695) (lf 12618104422856248672278) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107989974220161190) (lf 139103053717661) (lf 3522833)) (node (node (lf 87650737709102135901454371) (lf 15302418532) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362477601) (lf 9076870068535266164902) (lf 3408201))) (node (node (node (lf 647215) (lf 10470088732) (lf 647215) (lf 647215)) (lf 1044931881915957412) (lf 14832738445) (lf 1007733)) (node (node (lf 117108525670533) (lf 13892812828) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783085) (lf 15101239497) (lf 16980590828)) (node (node (lf 8117288054694580748428) (lf 12214460470) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124558541550665770) (lf 6510338141) (lf 3490077)) (node (node (lf 24741763391493) (lf 13422690376) (lf 24741763391493) (lf 24741763391493)) (lf 1613893) (lf 136904835915977) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x223e447809497c3084414d82be97bf0c3c1cf833a8acf12c42b384dc97bb046c09f4bdb821e13823a6c85b0e992f6621d84dd10061f725a3c6a507f61c0437f8523168d2f5e18183e4829b02a4010814d00c12f56414879097a70cdc5e8ca9d09912f3e26c84b70a2d1fc63f8844c979b08142f9826e9797163c2f48b4f16fa16c25e4c1430f620cda5e3c30f072a0cda5b5c6bb16d52f1618683549787127421f4af986c60d841758af897830d741398344977f1aa42f047798d621a4434a86f90ef216c25dec4ab080a132c58085ae977717ac2038bb70b9e172c1238bb98cc229925dbc5950b2e29925dac68f09912ece08b811314e52ec61028baf861a0ce2542c39f15091fe63fc843d10ca1f7a5d6c23b06c52eae1ba833c95b3101456c4ba986722e9e34b84c895e72d2c3cacaf30f291fee35986f90ff613225d2c11b0d920d4a5d1c3cd02c20e2a5d0c6070b8521a621185ce90470c1417f80948ef321a4411477390ba1dca3a3c7470ef11d4e3a98080973f1ec40a14b9d88462e6e2c785ca973329bc19d4b97876a0faa5cac10106852e4e0d0816a8e831d043ca42a385ba0a8a53dc6a70d36003c05d8a7b06c60bac1b04b9188ea11cc3824b8f8d4e2e3611283409717035c5b74b898d361b625c3c52f098d2e1609583628fd71fac2264b8385fa0de4027826f02862e063ca884b0ee92a7e54f87f896ff16e45bec81f0f252b662c785ae909f163c25586c509962b643fb886f109d16062c0813c96f710142f885b88f6703043d94b7981c22dde29d8b7096eb163c31d85b095cf2b9c2da4b73880a2b425b8c405098d2dbe0da8b6d809e050a5b5c0db09952da60e4870516cf12040c24b65829209f2128c25106bd2d8e20b85c496c307fc13747ed90261cce22687330fd92d7e12083bb06a1299e17281e905491ece0ce816a8eef206c3bb459b8d46166c53386fc8e7b1ecc3da873d0e82219c41186f90d1a16c25aec39b061e2a525adcb3f044e0a042e085c308f2009420d4b598bee126c21f4b5782520d8a5aac6c7048a0d425a9c5e30b5e16e42c7820b040a2534300891096a300d401b8354969f17a41228266969b09142f7826a96971aec06d833c900721bc4014239864e0f241c742338466001c11c4b498d6a0ec419a4b4788fa18942304b45817a149c0b44b438c0e2d0611382808ecf066c393c0ad0129039600080e50e4e217c3b34b3f844e10642e14b3d824e02523f3c0ad05c60252394c7290fce113259dc8610e552ce6217860308550ba630f867105de0ba41c6409f887a027c21d4b3781b60cdc34b84ca966b1b941bf4b3394de0cd2598c971040a29323fdc86707ab21743fd43d38d860efc1a94297852e02540b083d5071d0a5e14b83d2965f1a8c381477f8fd211321e9c3d307191d0e3a1877e965b0a6c1c947398e721fc2581c3cb16052c7e0ca838f0726066458f4aa9917e27ac554834296570a0c0f0828496530f241b04b27953a132a592c6bb0d6a28c2591ca9d06752c864b886bb145d2c4658889650d6e25aa58fc2e701292c7638d892e963716642df4b19842e0d1a58bc6530b812c5610b8340962709541404b118d721aec51447d790861f5a587c69d0b812c3634d838e96171a742e14869909621a2584c25106520d8a583c8270f720ce2582ca6f0b692c0e1e680949603208c42587fc95ef094c57b83cf15ff1a841b24afd8a1227d257dc2e115f3066404a4af7879e0d7257ac30104a60a0a579c7410f691e063a387808f53212c3d44af18602025240fc865103d2bbe109834095db0c8c1a04aeb8e36295a574c3b30a861be23d2c8650f492b9657287b295cf1a4c2654ae590ba1e9a571c32501d20d0a570c94f0606270256fc303043a09f256ec6530dfd1e6e430879a95b70c841a049d393a6005256cc4ab0d6e1a6256bc50b11c11436288850d14892b564538a0701292b4e2888507145d2b4625584ca94bf272444d8a5e904321744104995932a223c00a4acf844a0d22566c73d0ff6131a565c60714012b2638d89fe958f1944562c5c508ee1c12561c32506852b0653e8790957f04f43ddc7bb10de1dba55ec081089a1d4c43087e895770d7c1b181a302612ae63778ab78abe1c0255ac6cb156717e436c4ab1864a03c41a1482d90ba20b23e1c7470f8521b6437886c955f040c1a44aad863e0d82555c6ef0d5d2aa6192832300292a9e2af8702954b21cc403c85d100d2a8e340867d048a17323dcc7470f712a8609f87b18f622a7e4328770953b1ffc3db4749909e1a62029c08100a61d4442f8748953704041a34a998d8e173434a8354952f1f6c3adc0810e721d6a54ac1fd06692a4e1d88a9184160cd2547c1e904bd2a360e281d301292a2e102833495130c3c37c8337150f298c43347ff8e861ffa542c30f066d2a0e16382c303c60a92540c6c70b1e080412285b10b9a29fe40e882990de20a253ec86f0f7529ee00a825d14f302ec1b14a77800a003c11a4a7582ea05cc034815702aa29ce00080810e5621843a9472f80021cb6397872c94e316c4537c7b514db212c4114a6b861a0cda534c8650ff1299e2a4855508c12996000844d0e5a216c3f54a638e7a1eca530c8650f61297e1098223002929764cb89a3133a1014262445d88ba0052267c11b09c1131e2638683099d0da61b4836f1195) (q (ReplayFast.packedGroup 6 0x1c0438286eb0dda195c0044c338022004c40b4c3194fa2d52617c7010e0a1bac3768657183d30b65aa8ac104cd30ae1df86c3062a0dc41e98c1b06a130a600980111095309e38087050dd61bb432b8c25802600444ca4c238026004441a4b59809e2d62437c7010e0a1bac37686570e6b004c43741ff81be01a4203804703fe1cd260dc2411835308608d8b74983f004c0088842983b0a245394c1b847a2eca60cc66718271adc31d8a809813101c2634bbb8f82202c2704b75827e1dbc53e83d296732ecc12082f304d92c7e11e81f104d52a5e2438a9708512c3610086b716e927ae4f588ef072e23d2547c5f90b3229ee2e185c113df11e420d49eb87320eb449c49e785162cd24f1c3e713bf0fb417083db13b7021418449d7840209ba4e9c6c306a1273e0ce80c10265273603882be93930a6c3968012935f0c3444b833712f729843de452d8de614b24aec32f065a116a188c31106261cba49ec91d18120b0c23d84d8923b11f423c84d890f71bcc43d838e80ab015405848d585fe0c1446a48f98d422c3246acb03012a05841c545df8a4e1bcc2ef88a7865a0e4a451c6ad09b1225e186835290ff0c341a845df8de6116c43d832f0725176e2ed869d0bbd21ee0b3845a90df004442c4865802220f2430c6c71775217e0058a7a90bb022c58f485b8d92304a00ac8bb0029214e457885290a3230c428484b90f6212a421c8bf108520fe446883e907b224c41e483b911220ea42cc8a713a520e64558838906f22dc41b483590fe20d2417c8b3105d206e441881a902f221440b48119136204242bc48f1671118645184608f9b22843e643f980820fe242ac03f151d10be247842e8857123c215442d891e10b2407c8a3101d10a62438428884f121c2134425890e1092214c3f10851109e1f88426884b0fc42124461912e1182009c01308c10026004846080230044230401593ce0052429c9db002921464f780149097235400a484393d6005241fc97b002920f64d780149077257400a483993ae005241bc9e3002920d647c8014905f277c00a481b923a005240bc93d002920464e48014901f273c00a47cd939a005222dc45b00290fe61fc801487f70fec00a445188a200521fbc3f700290ff61fe80148e6f1f3439b476d8f9a1db2226c8170899020640b80808003205c00047d9902e1f62398c8430e611e3642d878c8fab216c3ea477f90c21dfa395c8610e551f46430883e8e8b217c3a242db8fa20b6a05cc7d1017102863e880a0803b1f4400e47998fa21e623d5c7d10f551e2642e87888f0721943c1475f90ca1d7a3aec8650eb91cd643287348f8f21943e3475590361d52405c81b10151f8e40d87e28ec3212c3b0473b90961cea3f9c84b105d1f8642587e08ecb21bc3b2451f90de147a0efc86f03bd1d6643787588d33215434c47ef90ae1a623d6c8590d311e2642986988f07214434c461d907218723b2c8350c391d8e41e861c8ec320ec30e475f906e187228fc80f0a3d1d76408851e88e31fcc238444d8fde113216dc7ad05b5077e3c481de83271e0c0c940b98eca02e23acc76101711d563b180b881431d7c05047518eba0282040c75901011d163a880808e7f1d54040401d8e8a007239dc73f00391cd639d801c80031cd400047318e62000239bc73700012eee2008bba94eb0e8453a4bf3807a2fca53dc01114f52ece01a8bb2909f1adc4274b838bee2e0a5adc00916b52b9e35b8ae6966f1aec59b4297864e0a5a5fdc30517f51e8624587a0976f0fd45db4bbd8d6e2ef239ec6b10e790ba624982e896a71ae45a94b1f81222c7a540c5e91501014e019805289831a0c2604b7b8d6e2dea2cdc3fd0b352da62b08b6895271ac45494bdf8d6a2f7a542c6b515092ce61fc8b3896330c8c58c43d3862a0f4a127c037049d092e01b824a849b00dc126466f891619ba2bac4890ae901460198050885300e421444278072109a212c0390849128624284a0824700d40914121806a0482556c6cf15591f9e24987e68ecf12443b34b1586462c5220dc3f70835018601d8060894f12342534131807a04c2099c03d026504be01e812e951f0b94547425d807e097212dc03f04b5097e01f825e8af312442bc44bd87f612f220ec3f70839107e1fb841e8ce3124c33845a587fa16922bdc4910af510be1fc842e88570fe4215442d87f210b2031c03b00c5053601d814c968b05e45a24c178cce30562c785cc982712ac08d84de98231dac1c8c39101012cee090876980022cec3b44c0f8236267a395c72b00013036202843c853b0a7416047cb8fa21f2a3e2c86f0f892bee0568afa98171a542d847e982560d823a4c86f0e911dee14d838c8e5b1bc41c6415f82be0004396877a8f43113433787e910c2210239cc44d0e721e82096c6d5025a0d825d3cba7066d302623e847f0585223e4cd888e980f231c10288e2980b08145254c038ae615bc55e4c01898213123c2c0810ea2217c3c24bff810e02141ed47578cce17421c8c8430ead0e2e1c886a707152ff61868b548a4b1494293838e97f7074c1f64bf986721e5413344c18d2613042da4bf7895613225fac25306bd2fce1f383ed03462bc25f8c3d1079e02525f7c7790e7a0cd25f6c20b03fa24aa5f5c30d15292fa61838af097cf12ac2704be58c8618f45254be38b32175a5a0c0591681) (ReplayFast.packedGroup 6 0x2cc5db8bb88cef0c7c1b1823b0ead16b652c8d3701ae178c09a88c3144227b446086b71a7629542ff86cb1406013c2028c9f12e634fc3cb88250b5a20043fe87470fc2347c22089c509ee28f463c837113220c7c6568b7b0cee09a411d8cc714f22aea63cc04f16da04fc0d48caf023631e44c845ad880a1adc06b84c70996315c29b8693040e16b269fc0d70ffe2b4469c4c9f8d6e0ddc1028c9f0d2a1a4c69ecb27067134ee2d382611a6e171c285860c8b5b16bc0fa85ac9a7313dc51e4c9f8d6e081464f4bb98b9e172c11f8bb89a6f34cc5234c6d98da2ab269ac31f1a1e2ab41b181e1079e0972699c71914b1347668e8d31832e04ba099c7f30f7d030e06181329a5f010c0698142967b2fc41af836104b22cf2420c633108134b618f83629a5712c42598a648ae3138427184b30e5e1fac2b8873e9a53046408a8a729797080417c863b17950c5e18b83190e5530c61008b4f17961e443428c308ccb108c02787e5101a20cc21e843f17ce173c2e584070802127c08a8119047e1992693ca9503fa1ed43a08b4c9a4b190c63d4d238d9617742eb82ed85da096a690c4cb153e04fa68fc37901ae06cc5b64d1d8d9a13ac09781a307cd346e36384ab0846046c5dd83549a33202c3e04d1786860d241928323045608bc40b4d159482344e27b8a368b770c7c36785f918c2331c11785bb020e217c3574d01921203f46804d1191e603f441f4d0f863e0d123fcc3f107e60fbc4ad87f916d534361b8837912ed342e19283231085186630c87489a1305540d581729a0f2fc41f34d0587aa20842dc85af03de1a4c1a480c90995340e146806b15791e160ac8784959b2b344334d01921203b441b48418b2231ea337c8410cdd33fe07e80ed10b133f60c3813e96bf0c545af43bd862a045c1de4cfb8d26173a67cc7eb0b261cba67bc7eb0faa2af42b9842499eb1b4c2d082570bb133ce115834099e3207c534840f040e2b9a169c38105a60a423f6c8b913ca2af22a2c7ed0a8933be48280ed01fa214a676c325107d33262c98cc899d728444ee88b1157933a665086ed0ca232ca65dc04b02852d860218b6098370d4460d8352836f06dc39f43bd877a0d4a654cca9197618e43bf45ad8c7218b42d687f10e6e12bc06784ca99cf288c009800900222142672c6ed0e6b281c39a4c298dda1bac46d80091851338e37586ed19c3335c5254cdf85ee09ba66ec10f1759336e02481b10285336632b8cd499af194466aca1b00260024008801499a71bac3768c4499a30bc41f4486590ca24ea667c30f1879333617c82fd1275332e1e383c50ea533260fa85b09853236c37586ed18511996395872f0ea619943f54cc7863e0d0a409c3fb07fa1aba399c4c908d2132a2a3c7331026151a662c72b0f15147e25681590a6e146c28f4cc387e60fbc2654cc18eee050a65fc6530e05146e256851b09911e1625685310ad2147a3b4c4ab095e1da409141bd8f0a06f265ec3f307ea1d2265dcca90b72102c3bf4b2f965e1712659c923196532e643a87f30b9532de1148348996b18e43f54cb38012004c008881a99631b943a44caf85e20fb2656c1ef18c132ae35d83771186288c5ae8c9d12a532a631685910b61329e25685310991329620985fb0b7d328e177867099431bac32587028e6b002439a4c9f8b6a209c41287b90ffe0ce434b8b6a8eab07f41bb8b4b0f6a1ea43db8c4905660abc03580690ea932761f683e707a2208a64dc5ff0b1e2692649ca41192628da3aac0db061e0a2c144828d0fd61fc4397875b095e055c0888754993324dc64bc6cf0db1310e4da8c42992b2d2c3d88b6c992712ac6354c238012308a648c74104dd323e01a8033027d32363ca826e8623199c35f87d50622109419c85cb19171fcc3da4c898b1e17a42d84c8181ae14ec6408b8a990f207c3ef4c858ffa29b42da4c83904e16d2640c77114d22dc263fc66708461b1425587e5101a20cc21f843d09ba13842e58499080e15bc08a8bb698fb19443258c4592c6311263dc2010b6131e618f826f04da07bc11d834506c60324087813e98ef0d7c1b181a318eb02ec0984c739302004c0048011107d31c6401876e98df29a42634c6d86c60bac0f0825c98d7035c29d84c898d328d4100894698cf16642fc85c098cb0974631c00f000e041a630c31f0681317e2eb85dd05da19c2552caa509b931762b284950b15316e08d86c9062a0dc43d787b714fa200c3bb8ba506aa138409f83bd0776091402780490e7e1f542134581823612ac3d787b710061ddc3ff858098b3163c2e7458190b616042644c578bea10145734c258012309262ac5ff0bb1314e3768700983f002460f4c5192f60ce2617ca1f186a30ba627c0490372050a5dfc04f0bee09ba25acbbf09d50df61de83bb0eb61cfc18a82b3055e01ac034837d05160a343f8872f176612d43ac41df8516165c0ef4c4d808609aa625c4af02261d62624c2f700ce0aca39dc4070e7521be5038c3510dd30ce0048c32988f12bc2644c4580260044004883a9887004c0088009107931064b187050e0230d432786570dda004c008883a90cb1c0437687050cae193c4da8c350026219261fc0fd01da210a613c99b184d30f635d80db066d30ee31d8b7a984f30d46134c3990a630de19280ed068530362fa8c0c800300043cf8290986b))) (q (q (ReplayFast.packedGroup 6 0xca412b83629817302c19d437386e60ddc4684dbf8a862fda6dec32907f135e62fa8d789b77291c6dcc71314851c8e3918db78e322702391c7230e4a29626dac27f01560a026d9c0e101aa23725c2c32b170936c62cc8227042a0fe42ee4c2394d2207c5734aff91fe308a1aecaff06b936be50f864b0ca2307a393c1950e4d339e37786f319cd36b617382eb03d936ae048809307b5364e1d0838099f32d545d288e497a700440048104967b1aec5e9478d9b260d521b2c59119f1049e183830117e2025409383648b9b1b4c59e42cf8f1a1cfa165c2cf059617326d4c1fb0e5d369e10285b89b4b072c6d249a9821a26a26d2c1c10129368e0c0817d08fe01e26d0c1c907d9367e5aa82450d2a17326cec2f10505366e0e683ec9b33046c18680db154230f26cbc42309c53656120823d14e5364e132813e9b23101c26541338d8e046c2118d8f09c21a5c34983550266173a6c7c6c7101a20243e187f306aa1a542e74d8d862e1d4a6c5c2eb04b53626363811b08462f9a6c3c0cf01b21caa643c5af190e10ea6c2c6c7048a2d3421a85ce9b07101c2008bb69b0310145ec4d7f8fe61ff2086c9a7021a1c4c4d54bab86ea03540d98b9f175535ae0e581c117e235aa6bec6cf1af7181c36c4d79880a31926bbc02100560a026bac025005e0a026b9c23b0ba12bce57982fc9ae317ac211843e9737179435f86671735305e2f28c16973b1b043338b9c932b0dc44ca4d6f86521b4c12b83669adb32ac2714d6b90460f926b4c41b0ca211dc38186a30b8116762ce85c30b82194420d4abf957e225a6b3c4230ba1359610e8340885f10bc27d842c9a0f319c3a7cd070b7d01b63a7806c9ac713a42ee46e386162eb2370c6e10dc5358625584dc9abf10ec2e58d5d90521f7265ac62d19691b8e3718abc9ab703d41a14d5989ba355e34985ca9aab167c3574d538d2616da6a8c2f507c1325606d8c949a8b03545b74c89840a3222683c02f0835309e3658a8b8c021b624d0c30d151524e66138938922f046c1b88b8104de06a43c8879307ce29f440f83b50b621a545d2410d934e245c4d04109821200140864af19a7a341c5f881c115e20f9269ec1cb19370c1c1f64c5d8dd61bfa594c53b14bb12ac26484dd133f29a4402499581b616045d84917922e1b642858d50922f26546a2893918ba268c27b899f0a0226742858997165234f44d28601122e269c1008c9b104a1c043ff852f14b935164cd8c270aaa15246a286fe9aa31b2c4d28c5d134614044ce84f7133e265c69e8b298c562ca26a7c80b0f6d26564cd86ed0dd630942aa8705134e31744d1862b184e24e43538501133a26545c484f70bc6267c287850b119e265c2028d3d134a180448b820118ca2dec4ab882506861ffc0648ad09a9b0be45df4d3d8bce34f26a5c0db135d352658084c49a8f1e545df4d3d88461b1425589950b1e10145de85af103a209440187e309c210f409b8d3c9937178c4ca8b7b0b62326c4cb4d458c9e309264fc8270f322efa632c0db193d297625584bf132a2972594c99b0dfe1c1437686eb0aaa30924cacb29132a267435986b71356268c62e8c6498f318142df4b2992ae26a435d8c79133926566a28b2901e2040c4ca4d45935231e46a249a18e3226826a2c99d0d761adc4ab89a31a870c8c10d83409a83137c638813c9a7f06d409e4cab901620c2594ccab133a1aec4ab86b713460d0c192832316520d2269ec50f119d34ee1128607068a1a8436c4c5d933634ec37686eb18ba30942aa87049a771c0437f854918b934de2a987009a6b17d40278b8184de2e040a042fd86f20bf45df4d198dd61c02657c6a7068532b62a68c52995726a463cc50118cb268438c89a698bb266c325865118492ee62cc85dc97071bac59bc64b0dfd2ca6117899494f31adc20285f516e22c042dc49ed8d72083c19c401b8032006c69e477b865a1dea3abcba51a32216a0d2c5e301ae34dc52c81a51266182c30086071406295452786731a7119de38d89c4825f068c0974673880a1adc2c786c508462ef456887f70ffa20a43f085cb0ce610ea332c21d15b516b65308a69166d07fe0158106834b098469b84bf0bc605b409a85ad149e17e43028a55140606943bb87e30ffe202c68f89c503fe25cc27b8a3d0d8a108c5f3810f02362644367831f1a6a2ab41b183cf18c907fe02780d706ee1aec5b681a91a721b14255842317ee10fc26e852f18b906962d68a4f0c0a280c02785f914aa296469b80d70bc61edc0d283770e3627140ff8b6d027e06a408784f7147a046c4c886cf195626ac24ac327165107fe35d8a2113da230469c877114d21dbc401874701ae1b14255842317ee2b443998be70a6e101c08a8bb70cc906963cb85ad149e1814501804f0bf2295452c80d70bc625cc0d289c506f206cc17e8b8304da07bc1228c61132106964b985ad149e1814501804f0bf2295452c8d370bc6288446084f7147a06943a38c7e834b28f43cb88310b5a293c3028a03009e035c2f181a518f204fc367811b132106962d68a4f0c0a280c2fc8a55147a108c25586c5009e296469b80d70bc628844f688c106e2264436b831f19e6254c33b810f027613840d48805101207fc3f0843f092a069434086670b95069636284ab021e13844028a6901ae04d45fb87330a5e14dc2c581a50262) (ReplayFast.packedGroup 6 0x155e2a5855718e52f7e5348ba8950f0ec4321820b150d229e37888a6950f1b7c35a8bdf150e1be23b5c0ed042e20fa396c6250e5901be0e5806f03090e462a7870084070e443b5812283e7080c0f9872e9c7b1c6c52c4e2d842e08a442849d78bea275a6c2c36b040a1ae42c7830d0d8e09141aa87bd0f7e207c3a087f31b0a16d2645c5e91915389e3e188269917163c36382451762322c2e74e0d8a7603842558b3c8a5b05942964d6980b60542695c6c51a5531fe2f58c7e99ef0fc467b4d078d96341a693c36b1a4d352e34d8d6899131b14706476986da352a00dc6bb00350fce1f9876898971ae464449a186d626825d8c6b9176119760678c4a82cf002c0b345db891e124c2ed46598cb2115432e437d87420df2695c5eb1a551d561d7875490c30fbc430478d86e21e326fcc6c51c5916ee30385ba99ef122467b4c1b86e2306a67dc6c919f536162f78d849a0b1adc6824d27861a349a654c6b71951010e01980429ad31a847134ba98d762ea220fcd69083d2bce1ba8af2957f0db455f4d95806e36526cfc6c71b3d352e35d8d4a9a5300d4694401b81c6006a601c4891805147e374851e98a30db46284d578d8a355a64ac5e51bf1265635b899497570ddc64a459d800e16725adc3a9175519ce2f586728ed300d43b447ed94321fb24e4c32d13912be66f98af896832d045ad4df78d6a37da6d8c5fd1b61135e6be84d6973b17945ce4d9986da36624d0c6b9134134963588d2497630dac5d847858dd21e120efc31b03bd312e18c8c4a90bf001442f429d8c9a0a72717c3711c5d059e379816695b3179c56c43598d860d6209cc135027132962cc8ca4952f00e454b4e1799b2253a42ec08510b92e1636a8b849b1b1b5470b4ce999d224c267fc10119fd33663278cd899af192c66b4c33928630ca612c99b1849307e50f8c1e99cf1bc4673442f808210ba42bc04110ad10b6020842c853b086414e41e983d20972021c04900863632628c30d0d76036c62883549c772e943e187ac8f2b1e5419a4e398b1e1adc2558423080a173c6bfcd7f099538de34e8a7a97a32f4419d4b4380ae2d0c71ac28505be097a719c0f904460d12695c423103a20944018e250fc61384330843b093234aa6c7c64f0dfd34fe08d8d3e99f70d546c787bf09c21fcc67d4e2f848a38ba539c04d008e29ca718c6b90812083c2da4e2f8bde04ca716c423027a1dbc3b8880314c2138434183369c5728bc25b8a3a9c53163c2f385b09bc7193c382487b87960e4c0f182a0867b15ac3ab433386661a1419e416782ce0cbc007800508be21ec6f183929c4f23e41c983cb054138962f584231aaf200c4148d5709c1388e19588429c4303fc4214e1f880a132a70ec3c9064e0d7a221c44309d538666ee827f0422210a5a0c6091681382e2fe8bb899d30ddc4b84af58e0a33a4380486f90de2512011caf504a60c04705802304fd03061e486ef01812aee6f98aba9a0f16642eb8c5f08aa187c683442b808210aa705c08700c22bd2096cbf1025a02526dacdb500c20a02060c327047203041b04e078ac21c12700c91f06ee257a6ffc6b9041618ec6ea4dfd92e20db44c74df187ca0f9c1808da49a7727bc4aa8371122527be1b6837712290da6495896b06d6262209ccad706d237c470c8c271c0e135c70581390e3237fa09cc5eb0d7e13dc7008b9d084604e42808dfc82731adc202813889af181c6bd82251a761a7470d85c30b82135c4f74e1b800e00846bb802d050a170c16f859904bd2dde06b8b769c3326341b789c098b3179c62c4765851a1d9270bc4bb025613aa70ac02f114521a62f3858f10d1127624e84409c27163c2f384050d6e3624708cdfb0b69383e20286b70b69383621184050d6e179c2c781390b9d37161b181a306bd04e6415883114d2202c568813917cd0da66e2836911a1382e4de836f13113826475836d13211c8639089ba9c0f26fc1b7898a9c0b13843f7c80b0fdd1876330828d0c39380e255854301ae1fea700c9b906de26126ffc98706de26ea6fec98306de26da6f5c4551bd537ee4058824973318ec1058b991ba937e606b86729bef0ec4105833a95b31adc56c4df59956172a6f9c03d007e0d8a6f8c9b106de25f26f6ccab09c1377613f80230505094619482509ba306541f34ad795ae37446ee8ded0e3237326e1c25506c503060608dc29bdb182c64b8dec9bdf25b41ba89be9bdb2b5c6e8850b1bbd2b5e56b8de98e32239a6e8cdd109f6182c36c8c270a0a142c350869b0e3228cc5138a411bd236ea577c32315dd379e07e8de69bd31c041a18b8d0a5e0d0437f80c9147e18ac35b8de916022fda6f5c45f0ac537a60f782251baa28fa6f3c223069137964798c3706820d0c1098d109ba3239c6f2860b0db21a6c350850b0a0a325c27d8a3914b2290c4c68a2d0ad61c041a18b8d10b614bc0648a4b100a1adc6e84de58a161c545214de385ce0a826f0c98306da25926efc96906da261a6eec60b192d376e1e483e49bb31fdc401856b10b5375e38c898c9bab163c2f285b086d30da44664c178d7e305a6e9c9c106ea25ba6e8ca6917ed373e4c2836d12cd371e4b1836d130137166e28dc712ed37161ba8dc49b9b26341b6896e9b971c644dd4dc98e32261a1acc315077e0d626e3c95906da23426e2c36912a9370e0ce81309b83)) (q (ReplayFast.packedGroup 6 0x4ec46a4d1b8bc22eb627d860c827704c44b18c970bc61b3c13084f70a02142c5058a0713e612ac027813a913f04c44b18be3141e13dc5058dbb11b60de44da83711302140450384ab0d9e346c4f9804f143617dc130813b82762cac50986b7080a227c503831f04c2024c044848d0922162c1f6852f05e20c242628c6117fa200466381ef01761e645d68268913f140450384050d6e286c22b8459089e073457f80d715a21ff43f08a6d088231840f784838cea2dea09dc501140e0c7c64b89f309ee282c50d889f0906024c0448a170c1a31fc679874706120fb40d48501140e0c7c36784570126116422781cd15fe035c09d810f06c6350c12e4dbb97c6143c5074d1b97c6142c5074131943604c41bb8d1a8263286c0988d1b91b6344628788d4826304c44c08be3141e13dc2858501141627cc5038e2f1af2285c5958a1297c71c6450d4131943604c4505848f89ee2352098c135091e0ed41308a1b0126024426d8c971a220ca4195813117c60d72688c261026a136c3678a1b012602441b0835f0262003c5f1c25d165617fc50989f31af22576503850111a9123e67889b514361c4c38c8a23141e143c247830f061a26a44c086cf09ee0302247c44f08ae116467889b514361c4c5118491091a1c6450789c915fe143c46d80d5091e260436784f70a020304505850b140e266c25589f30d760e740278b3d179214bc4ae448f889e115c22c8cf1136a286c3898a230922123438c8a0f13922bfc28788db01aa1b0c24787bd14c22ec45098b2b142e2f8c28584f7048a281c4f98d1b1415123e2478ba5141533c638d8a1a965717e45954be389e22f8c5054c5583fa0cca602c0510e9a1cfa4aec1a90b1512d6122807089270c544ae448f891e12442498b5506a20d4c50b823b021e12d25fec2170452203a0ffcc6103fe331a5f5c3c907cd2f8e284850511b638bc4f94be1840a0dac1354b6386d62ff2595c48f09261b2c5f14b0f89fa282a54dc36b17d512d636884b4939b08145998c4a939307342ac858a8cef19dc38d86ef0ef6003449e87211b9524f6377877b11ab1c6450748a7842a084432d477b8ab21c0233bc6770ef6271233bc3dd0ced1dee511800d0e4334f45818df08cab13c4282842a8c9b142c27b842a8abb063409e44799452036c47143579c5e27fa1a7cac1169d01c61ab868b069d018e031871708f201c44e044cf86d6263a23cc29b001a23546cd806307b31bd46dd41658d963152058c7b1027901c6389806380c600340038165053601c4058832d0aba18ac3918a31149e296c23c8be1057e24cc0f081e7042e25cc1ec862913220dac36184cf0d361b2c1c68a55076a1932267c62b1b42133a326cd111895133e4c888eb01b635e45d88a030f5e1ed44018a6d189629542ff84fb0bba28f421084ce8c531b3c70e43d9801a001c0b2855d0e460f6223cc007001a059414d855d0e4611e2267c4ab099d168e37886708abb0e24038829b001a0b0c23cc8d507b338f44e242e385c619c21c4c6ef0dfd0ba606d88e880eb1c4c52b4071801a001c0b2807500e22722162c2c3057e18ac0f785b0852f24bc602896e80c7018c14b42bd949a295c31b8a5a852f2ae40ebca5702c31c4c52d40638a0a140403140b1843202c416240638a120034003816500c627243bd829b07161a940b0829703ad0a7610c865516c50a5e411893d02ee0fa2031c063001a0a6c46a81d795361c82058c64d1c8d028e1868ba480c701c4051832d053600340038165053a273403182c3057e16f40f081e70c1a0af4009855d08f2075c23a8087010a02c46d2829701460cb435284d907b213c463a836283af2c0c14b8389030606640eb42978d5e0ba414b42bd8de2187c35782978bc212dc2154071853600340038165065a01d403880131606168c45386f1033e0a5c1ec8dad05de0af431449cd853600340038165065a08445f089cd00ea004c2d188a71b5a067c04a4a9b801a001c0b286ef0abe1c0c391c6570c9e004a14ec6d901470cb454d829b001a001c0b2869b0d9e0e341c985010a12141436b819f156e33c414e80a30d9a1c8c6e440a3800e2cac5f080a300c12a6e10b8a9a853b086414e8b0f1c8f1954009472397461c8c6dd8a3c8e471b2c367872313f228fc4708969130e290408d8d848e471b2c391871514a91c8e36787231b76280a391c71911ce38bc4c647218e461c82678c2e119e137966f28e45149217b45254e458bd217cc5284de5925624bc2f2892c9b93274c4944dbb8e2a36ea688c30d1c4e2d52678c8d507b12e8e5d185f30bee27ea5d1ca4b0bea27fa390ca470e42290a596c4fd0a2210aa4f1c6ff08fa1c024e9c719125d25761df89d28ed70c841a145578f620cca2a5c6530dda1c0a0b2c1650de6257459643e381b613221e5c0d919e10cfe395878b049d01ce0b6888d130230dc721833f068634440f183e30796375c4c3854b0de21bcc2ab8c730ed60e2c0c1807316051dae1c483e68a972e8c4c68393168a1c043898990879736940bb83cb07150f8e4c683e3039a37221f1c16d186e390c19f83431bca03f43b589e2867f05b461b8e4306420cfc67682290052088c6eb8987039a06140be854b02d6023c042819f06120f8a721c34906820c8c688429f853e229a720cc5318e533b61918cec837306e471fc0490281) (ReplayFast.packedGroup 6 0xa0637586ed183d09de20f89a90d7e14b452985990d82123425f8e2b06ee09dc2f185fb1402013c14e895103fa0e6c140429d86ee1a2c33e8653197e32843768c1f082e0a7426c8b2f019200ac0f78843067203bc3db890d0eee2dba13bc41f13521afc2968a53091a12fc1bb86c104ee013c2fb855109de25440fe828185f20a02277c653197e328458d86ed09dd15461cd8ca112a2194c2a58b1b09df105c60f441f8d7e14b452985990d82123425f8e2b0d86263c51d841f13861af41e483270d5e1bbc37886f314b6307c27785510ced13be20b859906ee1a2c27784d909da28040648a45009e176c48680ff01de210c14e8d6f12a2043c0fe8aa11691176e345867d076606d45e4452d8d7a1afc360848d156613c451b448d8d821afc2ed8761091a1c6468a448d8bb61b042468a250a5a13dc513448d8a5a176c34f85f90d821234683842b09ee1b0c2ed869f0bf2325c4c3448d8862142c246469f8bb61b04361852d0d3e176c360879511b635e427b89f891b71b043ca85db09ee28fa296c7190ec112e625c852c901f2a7461e47618d7e1b0c36087610bb51ec66b183628f2b27dc5128d7914691d86528869f156a0a6e525829b13fd1a7e2ff84fb192e2612268c6870cfa13422edca2f0bb619de2478a448ccb17cc2d845db80ea296c2ed8491892225422edc0db06ee1a2c33e81fd0672176c17c8a568bb707f436083770f6a1d042ed8bbf14ad176e51d84f51401134631d85f318f5124661785550a92307c3758d8e891f1c6452b441f8e2e107a246ca3309f627e220fc71d0d820adc38e86c10d7e2bac20f8d14888b1c6c528441f8e3a1b04222841e88b31c6c52544578d82113e38d8a38883f107c27b84f109f6289c4fc8d79147e16642fc85c31636290c0f7865315e60e9c4a444458e3a0ddc344868b0cfa0ffc22284f709e213ec51389f901b62dac6bc8801147e1ee42cc85f9187a0ce41d381ef162e2522222c6c1083f28cc32685010a1628944fb8d79146a0e1e2fc8d06858b2df42da42b794b634e4523429b9af228b2140c68b0cfa1e541374277947628bc12fc4ef140107ae51a8653128d04ee3d88338826328bc486855f14b5024e2af854d0ab62bfa048c40516d5007e00f8a1f0d7e1b0c50b85db1301007e00f8a1e81130c7c5c6401f943604ec00f80910112282a048ca1b1a22248c5118131184e285c50d848d0922236c0498a130122182c4f98719141e272447f8c950a02281a048c9230122288a0a4c81f1bfd024e09889231446181c048cb890dfd007e00f899b0262286c22c844f01222f5c4a1865b1af635f435086cd13022e3450583bf12c60e6c6dd88db0ed22572048c62b003e04c46138a171436024c04883db192e35f43058a1313e602245058719173a283c4158501103e0a6a044c48f1435007e4918a231436113c67382770dfe26043328963061a007c3de8a61103e022449e865311fe250c1d78719141e143c28088db140e371c61e401f803e07ac4918a2304ee113c67386ff0cca024c22c8281103a107c3668a0b0112194c150838d076a2f8c4c08963061a1112044c0890262286c4918a23184e113c67386ff0cca107c49e82b7000a01dc34f801f04ee097c4b1862b142e1164509865b0bca163c35c8dd506062f5c0f7827f07da09f4162860b029a01841c38149018d0ade0988a1b1246288c613844f19ce1bfc20f893d003e07ac13b825f08ae024422c81690726352c15c82b70dae09fa20fc01f03d6248c511844f19ce1bfc31587010262309c50b84591af61b6450985a50c161abc4f984d105372b64503401f9246288c0988c2704ee097c2278ce70dfe1164350832d065e35ec407865b06062f5c10f827d070a007c15f42819052248c5118a1b053624f4140429b83d620a409882771302248c511844f19ce1bfc3328963061a309c50d800505360e4c1c680c5076a107c36c86cd14161c64507850f11b611166e38ba4883f285c0988a1b08b2181c3058a130b4a27cc3578b9d0d9a282a14dc923144604c4613827704be113c67386ff142e286c049808908b20a8415c82b715ba09fc13e8a130c1627cc0308b9d161d0a060f58923144604c4613827704be113c67386ff142e286c22b80930122022422c880f02d20e4c15082b9056e2b7413f83ed04fa284c305805713e607545ce84f7141507ae4918a230262309c13b825f089e339c38086ff1436115c0488459001e001c33b88a702d20e4c14d81eb0cb6181c2e1828109a6111420f425f9246113c67381311436115c049809104be21540078677065a05a41c942778d9e04c431483c90db209dc1f24665864204c422c844f0cca0d04112865a8cc7198c3b04d95805e1072678c3af14d52ff65c68d650cb51cde39b87da9657088c44f49238e26286a3b4c11b0ed104c60988922936b108c26e45db8262248c12a86010bb504c60988a1e90f736541aa42cf90f60e3a127c2cf049d235607a8cc6913f03e41a4413b8e3626d2098c13119e226d2098c13112c6098422b809301121164227813b11aa227c57f81cd1b3630dc1f3830917fa2b6c6d5489f9b76236c46a84f71416372c503813b1302046c44f80d71c8e013c717813f142e1dc45958a6914262dce35b8b729c8f235428589f29b97140446a413b82762f8e6dd88da91ab2f8c507413b9436)))) (q (q (ReplayFast.packedGroup 6 0x311e35d80d1188d395658a8e550681398e0cf81689cc303e465b4e5f8642356a72ec42b151d396e2578b3c982b091460a4e59848a124a72bc6e51351392e1038e4a9cab08a441b4e53843608bc41b4aa18a9a2a82434c24510d135260708a6a951f1b2c2fc8a8e8e6f1cdc21345dd8d761bfc380862b0a5e35246d342ed8bba175c0f082ec9ca307bc2da4e4f8b7a1bfa555c3211555348e327801100122042547c5991a46177400381e1151d393632983889c97103c2da4e499296101449f4e47845e086c40d4d639ac60d1a6b5cd6b145d38ae117821b1085388e10583329b631c644ff4b1384aa1b4c2fe8db1162538860bc83928837002420d44298d721a4434684289c332f542e84d6d90d2108c6b64e0b8e32242a6f8c719129d37762c785e91a49372e3c487c89abb357421e40b5896602d42704d7f895610146bf8b9c9b93181c51f8b9d14851a663f9869896531aec0708b289b8f1c645164dc18e3225ba6dec719002936ee109822310a536ae07480f910a5092e395878b049536961098223107935de109822310b1071e1098223107106fe02b80f3038e05440df8094838f016c0e381509adf12fc5904d6b8d6e29325d3c6bb14c229a45d342e59476142451241e9864e0e341af82e503d10dd601a803909c505f61ba819f02f9358e10d822f1079355611488529a9714ec0708bf68fb31f643c74d398ad63582688c03500722f9c4544d078af213aa600c6d31b812dc6202881f14d230045b84cbf81d203e4421471d8e3a32fa64ecc9d19cf26ec65fc71b1485327638e8db6992b084c111884296072bbc1a18b03068130d63758d5484af003c12b4bb98012004c5dc424f806e093a587c255161e382c54e8362824f09540934b038056210a33bc63f00d60aca09dcb03027623a43608a3b09f219da141c255024e0a0a5f9c22d0b892fc60e781c301292c0e09d8b0309fa13dc6f488e097d3195c6144bcf8d8228e2581c13b1606143c5e786c117c71c6451c4bd3825212525e7c6c114652f1e113821510852c5e1108b16977300444254b7d80120044009882e939323b44e4891096d717e45dc4689838e054433ec0f301ce210a2d7c6890d0e19f42d78b0109992d2632985c4968f1c6c4c64b318d7e1b0c4c54b2f8d861b044c24b0f80ae09541ae836315e235dc2ed815096071b0446f48578d7e1b0451b47e9942e1fa442145d98bc2215c2ec4afb81de388257cc64f183d2bce51d86c514a52bc635582550bba377454e4ab394de16da550c55b14452a761958dbc951b004c0088014951700240088013107129c617c875494470044004801310a510660048230882f106420b84610022004c1fb4a1f8022004c004883684af095c55d4a1b8026204250bc3291c45284e5278d791461236e46d8760941f2b645808090941728fc56c8a40940f289c2ac890093e7280c56e893e9393153c3278cb284b7078412d499b83fa2bca4b1c4fb0a16258a4aec9830d8e28aa390c72112b926063628a3892c729043628a328e431b1c390495d93161b2451b47218d8a261200fc01f0e41018e00f80629287007c5f44723803e1c8a393c01f0e4d049e00f8126927b007c6f84923803e2f4a096c01f025923fe00f8af091b7007c6b54823803e36922e6c01f0b991d8600f8c9c8013007c0044011803e004234fc01f18691a2e00f88228027007c00945fb803e2fc22edc01f15f5166e00f8bf28aef007c57c4551803e2d1a277c01f0b3512e600f8a8c8923007c5814095803e0252214ca7106690eae39b842886eb05f40c2852702d50a7638089e30dfe1dec2a48aff0c9e23ba13bc39b067504ee3618277131e1afc529813b126209543608a3b026a1a24343868b0d7a19f42488a5b09de13d45008b85053a29341d5855101b6024420288010ffa1ee45368c3d1bee0dd44a889c3060638642f182bd0b5d0eae1d5839f138638744d444918d8609dc4c786bf14a604ec49882550d8228ec09a86890d161af433e855101b613bc27a8a01170a0a74526809110021ee425c89c31c3a26a42bb833b041612422bbc39b092112e6344855104ee1af409d89310d7e294c3608a3b0d86263c27784f5140204d412a8b85053a293404888010f72036c345867d06ea30f45e384b913510a762fe829c89731bbc1d383a912a224342ac87030c9e195c60f85770971154613b86c1147628bc27684ef84ee295c13b84ee8a5b15342ad8c1e84ef1afc13b86c1146e13dc24dca41091b1c64528427782761b0413b84f7184e249a13bc6bd151609da14ec5991b622d046da42778276372212fc7b9187904ee14e8a570e260cc413b829d16621b0451d848d097e0ddc345867d04be13b4522849b0262035409d8b6e89371af435f86c1091a0a7412f8a3b09da291424d826104ee10c4308804f14b629342f98331166212fc7158a5306ee04d4343868b0cfa14b42da85b107fe18ac26c870301921a8c375833918be1edc21087e316b114b6218868b0cfa209c41287b90fc60ce422080c907fe2f3a277c7191489097e12f8a3a853b1234360829d083f13c451c429d8d82123438c84f10a0228ca13bc6c1091a14b451d829d0e2a107c4d486c10a5a28ec24684bf06ee1a2c33e8a5b04ee154c0988a4501aa0e7419b87b70eee2dbc12f42778a5a1b0451d848d14ae09dc14ec4ed1489) (q (ReplayFast.packedGroup 6 0x76069801c85071b4c1414aa1844e2d0a4e4c13b165118be36989c88c3b18bc30e477b8d8e1dea12bc6d304ad2a3636a8bd294371b2471d401d881200724f6c6b716e11ec636a87b0807300e467b49eb8d8a32aa1fac6b713d90d961fa8364939b1b146b649c98bfa2c3a4d7c6b91399266e3628e248c3b1b9c30e4897844e386a43fc13b157d21a609d89ae8ff30c7c74247cf8d6e392a0dfc003037d1dee2f48c148ed31aec6a547178d8234e2384c6c910d1049e369812684af0ca412b470788fa2722371c6a115e1193636487688b5b17bc6c2454b8d8a38e2277c13b18a10f8e35d83e2889f343473f44458d8a3a321efc54f0a950ee60e78d68876f04ec44b4397827621fa1cac55315410de618f8cec853b1a4c266426d8da6294a0dbc6d516ad06be1bc871d0e2e13dc14e850f184609b40d781b71afa2d1a1bcc1af036e1c74648850b09ad06de22c81b7072909b61dc8769089d06de0db826d0e3906de38e8717036e0a741bc84051aea16b44028397168e362427b844e872f06dc20283790e3a1c5c14e8d750b5a201406d86cf09ee113c746870903e506de0db8395835e309c22241b79aea1c7427b871d036e09b638d850b13fd098e31085a4836f06dc0d78379089e179c131826d02363624709880d03de1f0c56d83d3021909b635b898d1c86035c6bf41b78e3a142c56486cf0db2178c2c7844f0846098c0db87090e0e37d47464263884612ac20286b712de0e545ce8d7f026e37b20dbc4ab080a1b3c2c786b703e606dc064881d1ca2343a0f9c4ab0d6e2dcc3fb81b78846200c5ed86e283670c3461e41af963a1c742858ac90e3a1c5c0d98d7506f2013c14e80db0d760cc425f82630c9a06dc1cb810d061e1b9466783b717921ebc3db87b50f8a1ddc3a08381191e04fc38d80b7143229442f787f907be09b40f98243035d0e5e7088e4d072e242c4cd88ee872f013c35d8b5b03fa1c6c4a74263897e1c6c14d41b39aea1c7438b837904c6324425f839703662b221d6c6ef1c310e5e27783ad021a27ac1cb85590ef6328438286ed0ee7194461943ad8dde38441d641b3897e286c08684ef03661dcc2ac877b0e0a1bb43e744ef8ca608ac1f08add09de171437586ed0835286e37786ff0e0215243e7c71b19ad1dce38d890a83670edc0d98d1f0ee61c6c3e78d51129d0e6600880091435098e1318ac885fb24fc3918d2284c72e8c6ba83790e3a0bf422c871d0e2e1014131871b18de04341cc83971216253c2ac877b07c21a7c6f186ed15192bfe37586ed15fd0f862aa86570e09098e20286b7009e1c741bc871b18de0434131890b0ab21dec38286ed0c56385c17a820116fe275a131c3b90366035c68f876f0ee21dcc53e8a69103e1f3c2498c5704c60f82637c6ef1c221c04485852f01ae31bc68f42fd88b2324417e8b468753195c63942fd8d9e013c5d18135063e13dc6638c61019231dc0f7823b05fa09ac51c879314d22dca1cac96f12ce2e742118d5c853b0e5473a83a9074e0a721d6c6ff0e02278c325854915fe0eb46194e199c9e2b6a708c5591ce5324638d896e98471c6c47347f9809e2d2c5d587b507be32420dbc04f13c217bc3fc41af835e06da17ec5f3080a0bf461187929ba7243c0768e8299130dfc0ee824c8c9b19341c34c83809e09b2019c039006600dc70c826c8ebf30dc743834106920c8c3af47e986420d041a18c371a8600ac00a437986f22baa00ec069041a011400e8c8284a31b5412887e886f30f7471a83790e36374a1bcc3dd1c6a0de41b78e7f0e3a325c27b850b0bc638f46138d7d0e360c7c367813514a227fc51c8a4b08461adc202858f191208ec1b18c77021e343c5f381ef1c2138f671a837916391c5e38b8e3c9c6b2bac6bac71b0e3a143c4734c599c6a35d2371c8290b1e316437187489d2729b461d4e9184262142265c68109953a3e10d822f00290fc61f883f50b953a3625589b49d172aac56d876b017e00ac1fd4e398bce38e2655c42317ce32ac2e84c95992a24c2744c8ed044620d2723c2251c8d31ee2c785e918f53a1e743821d0426088c40b4e87922208a410b881a9d0b31843678aad198e0d7c01580bb03c2214a637cc6f0ee1330666087c09d073a0c4874c3f987e2432101c035040539de35b8e769d0703f44284c3995de379c61c47038ac21c0a731cb151cc53a061118213002939fe09c89149cfb03b407e80148ebf03f440d428f851e1d7a73dcaef06920d0c111821d064a205a73cc317183524e638086ef12712ed618f8d648cff19fc5da43ef87ea0fbc2db89dc9cef17d45b84e758dde0432381c6510e0539ce37787009ce312bc3a44e6f8f722eba13fc60104aa09fa72dc5610a9e2ee25efc6570e0511be5308bde86270c4c72d446988d211bc2d94e6d81f239ae1178348869f0d3c5aa4b43800e2d0a6cec23b1b392cae5778b2b15c6214a34cc58f0d312d0e3038b429cd3066c2bc4e659cca25c2593c1db049927b6071840f164e27b272dc0d11cb527b607189ec9ccf2bbc57188591aee227a732caef197e0d241a18325192935561138d549c8723cc7218c370426088c41f4e4391e630dc7214d55842a20fa58ccb1906922ac46aa4e63920a33bc61b85b99aaa0d222d9c5b30d0216e26d3c6b91b4d319e1c68e6307250bb62fc85990d960bb462f864b18cd) (ReplayFast.packedGroup 6 0x2efc08384ff13f914fe4728bad13160efc0568145062a29040ea8e69011e14fc5588a2b056b0cf415a453f842e0c220b9c6a7029e0d0a07ac1a90d4e0d041a1802b019207bc50a89e1116a05cc4728ae301ea07447298217106e38cc4848a41149225340ec8dc3125905ce5d6898b0d361a9c1a083430de602b41788145035200ac06481ef0db61a9450a89e1116e22d4732892d0a7e1a2c04a894d14a20b2431e8e51039a24240b98a2b0a02294a0b9c3a30a861acc37c886b0f021eac0b981751a120abc62481591a0514fe0d481ef175a262c50a89e1116a07040cd81c51212290429f8d6114562ac47298217106e29244a681d914e935866b082b5856a28da732c8b7128629440e28e518e3e2902379c6f3125a374613c86d914a51bce1b8814f11c90ad6275842f14a505de353834306821bc40bb800f017a0e2c1f282a1856a0b7415041778de61a9c1a08343005620dc0f1838b1ba205dc1f34dd19ba205a2725c3cf097138ee1f683e707a2250a680c103106d2eb652989bf1c960c7c1a0834300561b3c36c8e3b175a05b408380bb06c609d45484bad8d9e38ec36c831f06860d0445b89091a0223fc61b8d4303c22eb455d4e4b863e0d041a1802b0d9e2ac407d88371c8707842788aba9c7b14045154e339c66084c41b4e3b8d9e0c7c1a0834315c600ac0a3883715de2a426adc34901f220da5c9c34906820c8c68042178452085c41b4b39986e2c546808cb7106d26fe22b89be964f1a9c6ad4b1f81ee0612585c227000e181c6be8d7b18b22c2a3c7cb1f16711e364e287378e262702331c4df09ba045439b452b836a1fd2101ca97048a080a16ac6e5051a198a0c4c52b1725006608d80db061a04ec3fb880114fa200c3dc874701460d545f38339027e04f40c482d50f1a006404d80530102108c3c78b26996304ec1878cb095cb07f417c833b15ca0aca65cc3ed07ca073c2484aa599721c443498aa4983b1b941c08b3502aa055c60e4e3986d638e269fc71514b134c62848a2c997332e4388412186aa0d440c68120828b051405d8d3092eb25d419a4b5b9bfa046c5ad4c83846607842ec446d8c8a0acc23685b2883b2adc38286a50dda1bac26c891d00121072593c265164d19a633482430ba131b60fe8266878f163c12283c6858b163c20286b70bea0b145a64c6b81aa34fa548c31f18d915b62b6815509c6201c0c9487b8d722a42298c315077a21ea1e5c5f507961adc40f8a691cee315c0678530981303646044a738956046c70d876f0ee229f453483550d0a31aa3e1c5ef19050f1e3d687c306a9047e21185ef048a0c3409d83350f5e1ed453e88290e822d541aa85cf169a0f1c1e2811f0b2e29ca385c70b0e9132166428b729c732ec43da8a6d0e8217d410286b90b1e322c5a684350b69353e6a78d88960b1ae4582833a9ac3358470d41398272343448c4e359c5e28925e9c56b09c519863308bd29c5b0c3c105839b06693896248872c95d70c7c3678aeb18ed386e06b8d3e8e471c1438086ed0e4538666ff8a7f173937d619d88210d2a1992229c45308be196a6f6c7191b7f36fc4dd437d87421e443c98a7d0f4a2d7c1de8c4905661d4c1be80691cf1378e38989c49b8714fc53ac3a10d62190c36f86f910d61e043d58c4914ea0a2417982ae9b7f14044e14da98de2319a580cb0116e52a664148a7d0cce17b41228a989a4b17d4692416b8dde1bb40b54c59804a31626c2c9bd1276080448c41e583c207941af43b7831e0eda6bfc31f06bd35d6102826e9ab320344198d5895f3195c57c4d6d944e13c45194d698c8629ae1058e28816302c45354539841e36a2298c5390a62130c4f3487f823621fa294c5290af534e669c8a369ac31dc45348d5d81ae1acc6df42fd927e195c17e444389d6110c2164d53947e27e46bc89289aa3082c5bd4975861a0c3c4ba4d4b99ae292a69cc96d0c9a262a691c04b008a3242586c5ed16192bae575825c98e30c3c59e4bab841607f451f8d7d1251204e0fe8baa88c3278c37f861f03e311840f8455d895a13220f8c0111025077e0f8823f03bd136e26d8d1118e2323a0c4c1890ab9347e5b9899f0889113e504844e99ef036c0d980b1823602c23cac795124d33b63d7880310b533962438d611411113e4ea88a915790dbe1b7844f131d1fe652287f9130d32ae61c8928899b354c26649e786ca16d218dc31b13cd3286376801098471bc4611474f8e9e170264ec00b0006212a648c35106a609241238bb29913078463b4c758d2a16da637c6cf063e30dc55d4c51802a085c4a74aeb8d9e0c7c63b808f05d631d4556445788ae2baa611c62507251c766a18e7c88af1c7427b8456982b192c39a44578e3a140422b471b920623cc717890888af1c6c22b4b9f8dd6339222bc457035e28b23fac0d50fe32e7c199474592ca14044b44647820603c442146358c8e18d43f844a18e8a1fd42504bdb93f228cc4c38e2f14812f4e2ca85ca96ff2dc449685f713f92dc62f585ed123d113e1ee836f089d2d6e06a886896af38b44a94571900615c25a3c10301e200525a1c34906820c8c67f4b298cce17ac2e5402f805e0fda58ec50f193909b6367826c961f088c7484af189fa28e2369c6d31b85204e004801310252b2618a86e51912124a55fc9311cca23a2069c2550da61a8c3538b570bb1))) (q (q (ReplayFast.packedGroup 6 0x327409d88ab0a16036c44d81f311060ddc24d41f3984e35f401c81f31165126e44d800d0016000c42c86bb008222840188d79009e22cc1c3803918fe1ee45ae8add102d123645f83e10a0222ba1f0c71911750d9e461871311750c9e446800306f237ca01ec88d011a022c041803f001a000c01e800b111e0c9c1f083670792115c41e43e1911a0f3636788be86af198460142a580260a92155c8e7125e28e41ab898c842f12e434583ec828b02f40c44039828a00e20bbccb907ce0c1c24840398072294a0b9c3b30a862e9a01cca51042e26fc2468a411c7a00e4246850b148100e647289fd007225b406d848d14820f341f0892d1af229240b982ab131609b427b80c1146e26942558c710a5e05da155c48d148227f447283e1125a013c24d8d1282e7123452081730555126e472803912da036c35d83cd142a22d400c8d9917ee14bc15543e191ca00e44b680db0d76123452083cd142a22d427b8d1507c2262c00c8bf70a5e39cc15589a5077e34e21f0c48d1a2a290427b88e5007225b406d83cd116e09b447f8d7d0182242452489a516e60c3c1ce880e879b23942468a41007225b445b8def06da0ddc529898b125a2b5c36785011afa27f45158a4914a2036c20286d91a2a2dcc3fe8a6d079a1d847258bd6879b00e44b6894d0c762d4a1c6c3c9064e0e321d6c3bd189e2d7c54b8b58870708845a4430587da0f9c1828490855700e44b687011ce61c141e689a50cae0e6c4a6417782ee1c02154c30f0705098e02787f4807300e44df41d585f22d820bbc7050ca20f320b9c5550a920f3459b8a1e8283055c32e412f836238fa050c117035604f201cc0a11492294401c869b0e261c6452a8a410e021bfc4f1864b0a92287a01cc0a1149229440978039028104be6a18ab11ca6126a01cc57d014205dc52481d5026a00e41da8bad131628ac06b812f125a0dc4529850b1a2a1b644fe811b009e04fc3b7877114fa29a467c8d5d062a29541d689a4825f02845248d43171a0c9441b8b0b14a502860ea8039076a28544f088b50b4e294c097894d091a290468a8a510c76098c36c85010bc628ac28589fd0c1a10140b98d0512121f2406b8b73177a20043fe86950b2629b461d81ef041a2b6c4d283a1166a307415482ab0362012c24f80a084c72944529848d1a2a2904097894d0d420d041a181ef0192098c515850b13fa0ad65808c3a84c71a6c528848d148234dc10bc71314a905ce61b8172825f085c5158a53056a04bc52a854300721b7435b82a703aa0ed45d6898b142a278445b82630afa13dc68a872117f6046c2558d5d09221fdc1ea89a514fa1f144018867062a0e941ac885b0e920dfc37c856f0b26164416882910c821ce2131ca410e3e2942097ca5303aa085c51586b7056a05b458a85a7026a00e45d6898b142a22d41f08a41036a14fc36686d90bc613ec4fe840516ee1fdc40087fd0e8e29b409786a70dde0f341a08d651caa269423181ef125a02cc3c289e706e234ba097c7010dfe278c2b182630a42148c097453f94822eb44c58a371bb2324a097c6cd0db21abc2218325025d0f861f083cd0e021bfc2a4864f143d0f3637686eb143d0b3e190876b15b60f345a28c23059d146e0d88174842f2ac410b8b15093734041a441d591ca0516529850f093503ee36c85110c1903d63158a78807300e452480f511ca2b8c0a240f594a600e40bb80fb1456035c52483e703522eb44c580f514823454285811b07ca27f426b82f114a224b45bf8371009e2e040f78adb16ea269207ac0fb145600e40bb80d7026a05b452483e7035203d45d6898b0afa0f9405681d5011e146c27d8605146e1c8436c811b09561a845c6856b125a0dc46a0451b89ae0c245288add0e3e295201cc3e7116e00e41f2894314a207140a0c719148100e601c894d028223945718b15042e356a0a0ca53007225340a082b5967224220a0c92d175a262c1b88039129a03ec51586b707ce22dc0a084b91482320415a84fb13f9050617f83e4807324b407d8a2b0d6e169c1f381a9175a262c45b8201028223941b8848d148212e40e682c91212035c52984f71a2a0f94390811b09560bc46f28d35170204f46a080490ede1dc44018a69103e2f9c399851b108200e215ac57d146e324c54f8e1a828324b407d8a2b07ce07240e88909148214ec0a089fd0a22294a0a0c20114a6101435b84fd146e12ac26287fd14da30ec52840fb87ce2eb44c58ab1056a24b407d83491ca6085c4a686f30c7a05041b8853e828327f40d4898b10d61e5c3bb81410a7d21ae524892d13ae013c29fc53f11c91bce17883e4828324b44fe804f06e2050408d8a3709e2294a31ec50514a514fe2848a5281f70ad455883e701ea040c08080fb106e2c541f2853f14aa1c4c528437d86e21e4c1be881f09a114fe0568d3703aa023c18442b595622bbc41b8223155d05de5248909172630dc72941739bce2bbc41b41459ca6350c6ad40f587ce2eb44c58177134a0c54353834306821a6c352814507ca1bcc07a8a550dda0efc0b988e50a7e24245ca81c1039a28ac2bc82b5148114fe1f2869b0d4e0d046e8816d07ca05dc4d280f514aa05cc47286eb0dda287c5d68b3113161a6c353834106861bcc178802b019207bc3528a1513c222d4496853f0aaa0f845288705129a18ac328837d14ee) (ReplayFast.packedGroup 6 0x14cc29e87ec8387012c5e1419d89e228e408d8c971319065e2b5841e831b0f246ed812187ce0b7c0cb80ad0129027619885a7052e24bc50c88b90da202746bc819c813b24bc368858f06d60cc42d382970d76286445c809d175e38e43d787b514fa1d0453687cf0595027649786d10662169c14b8a1911720344090809d13421ebc0e187b4824309142c7836b061a1aec09d85ad080a0b142da804d103a209c53e88290f322d8c3848b4f031a0b346088120813b038c49782450da2163c1b5830d0662169c14b86bb0276286445c82d90e8229b43f98b4f17c20b2c62585b509821dec156809d0f7a1854235878300a21bdc3a587d10c910b66071892f0da2163c18683310b4e0a5c35d813b143222e43df8b6305961e443c98829103e1dec260870a859709141b5830d02760d545b1818d169e2f84166809d1809070e4978a7d16c620a43bd82d9048a0dac186813b06aa0634368858f0662169c14b86bb143222e44f2874114da2d3c5f08c4b0b6a130404e846b0dc21d220cec2450b1e0dac18686bb0276036c2778baf19162fe408d81170f5e1ed421288290e821f6c1658be100921d6a0b1c3050ec2070c24840039382000c52140f981f22b8c00a402d805a208a062c5db030501be28488e680c7141c246402d934e2704016888900de12fc22f86230c42189439683b500c6352c70b8895071a03140ce8dcc818b0e344c6819d12de03141d78ab912150316186887b0f5e29f405188a080c701bc39683b518461894311838d131a188422f84bf14b2295c44a819d12de373403186b502c6031448586af01aa0ecc3668869023628e2031c6250c460e3425f806f112a117c52b813514b21d9c00a8c6700c619641ec8d3d09e2010428582aa833b2ac45ca8c6680df0cb41978014805b208c4468623111e00b41c9832112de27041c583b5071a263422f84bf1a96385c35c8a57112a373455c890b075e0354434811b083d00b64e0888f111a117c0028823005a01bc0b48195033e0f9c4e0406f8abe03fc037402d88be208c70b8d4b0c460e344c6861f0c42001431583ff005a009420a8ab908be242c6d4816906161a841908195033a25bc35c820b075e164c41387b9066a0db40a888e68b2727fc2d98e290bc6164c32a8a56914328e425b8a570d9a1aba037c8a300de1d9a44dc47d0a4e335244aca57112734c4473488f8c4a223641188899ce615362ad854d19a9208e52b87fb94b2085e28083d88007000c10b47e7800638ea0bbc00302ed0c1600183048f1f000c46d476780063892017c003005d1d860018cb88e4f000c74541278006049a348c00317e10a0e00182828c5f000c317401f8006007a345c003128519fe00187268bf7000c49e412d800604b22efc00311fd176e00188228b9b000c2e645c780061d82248c0030d150fde00183f687fb000c1fe445b8006116a22ec00308b9114600185de87f7000c22843f9800617ea15dc0030bb507e600187e682fb000c3b340fd8006124204ac003012902361d08c1c81170ebc62a4083809e1e3c09f403f8abe2adc6718704807b03f40768e7d18a22bb201dc6d5025213e4683403980061b941df831507f60ff41fc8a7d10da124c1e98b55174a08ec0878599107213ac32f85650e2100c62a186b301c20ecc018833b0f6e298c3ff88670cfe1be2018c6910d2e1fea006c71510a1002e5a6846f0f25000e0058003001a00c46de8852806322fc01e808d0116020c0068003001613dc280850b0a1e20e456a88111096046c22b84ab107a00c440d81f9009e0dc441784050d6e35e4690883b0192035c41a8349039a08d41a18d9b07ce0c8415d817c806322fc006800b0006143c4258083011a022c2808ad50a16204427b8839095600f44508031117600ec41d836d0d76036c00c8091105e00e46bd86071b1238dc40681ef1cdd00e6459803f007103ee2e380fa910b171c5484883990600e2435c5c715d5217e2e38c588887171c22148578b8e2f6a38dc5c70e35034e06980388da71b4c01c427f84fe00e2176c2ed007121562e38aa083d3171c0f44837962600e240bce5d00710e1e1c38038901f300401c47f5986a00e2093c1270071095e12b80388fb3171c4b147b18b8e2bca3b7c5c714151ce62e3895c8dc71b8c01c47218b8e215a141c283007118be31780388bb3176401c416582ca00e2379c7b100711b462e38e44885f171c21746cb98be00e232ecb1b007118f661380388b9b173401c460f994a00e2306ccf50071180e2e3885e84b3096401c45a18b4200e212ac255007118062e3860c8bf317e401c45d58baa00e22ffc6d1007117f636580388bc317f401c45d78c0200e22e9c603007116962ff80388b3f171c42a425d8b8e09722ccc5e10071164e2eb80388abb174c01c453f8b8e169225cc59f0071126e2cc8038885b171c216448d8b8e183a020cab5007100fe45f8041007e1b2c5b541f9886222fc01e834b008209847178a8f116d00ee22b8893007a046c44d88bf007e00ec44a88a10062309c26b8adf007222cc4428e13080a18ec10681f91a562b621f0c87b14de37fa1e6c5350ab90d9e1ce8d48864f17243a441f3884e1f64126403d911a0f34006800b000600f41f08852807b223401e86a71be500f645d800d0016000c246885906ce00f444686e5117e0c9c287888909ee)) (q (ReplayFast.packedGroup 6 0x2c52243df8dde376c1e4823907ce0c0433f43958636023216ac143027e06c45d942a58b420a92126c49307a609340898cc4854b09b419486ae84ef0c3c1ce833482670ebc711408385f231b2005c133144e04ec0d78133148e289c00589bb0106238413b89f901b628fc35d8331115a283415284fb146612ac1ca89871bbe006416a8bf7125214bc3058b890e010e5627d86cf192e03042d2810d1486163c196ccb1103a37fa16ac3770956036c35d8bb10032316c5fb89a90a5e39ca152ca27001626ec04188e104ee27e451f88e112920a944948377040a289c06d86bb115a283427d8a3309560b544c38bb10032316c5fb852f12710b5627d8a3309561aec3678c970f1e03042d28905021a163c1ce8cb10f5e0cb2152ca2711c2036c30584fb06062f5c64b8a3307da0ed44c381a910fd09de06d8a3f13761aec21884051aa618f42c785e704ee14bc26387fd14da1dbc2da862b03de082c1c4894906062f5c37f82c705821bb4375847f05ce0a9213bc6bb1ce6043418787050e0218ac3758ad9091a209c4a487b9041609da041ca3f010614444fc84fd14661c0437686eb144612344a48a4304160ad406480e116d22412041c2d5147e14bc041894902c6043418784fd146612ac35d8431080a13143fb880119621ee42c7863d12522e8c10285dd0dda1bac5118561120a03840a4c39d0675020e27e8a3309561aec105851113f2101426287fd1d26290a005c9bb144e0e54297800b13521bbc1c48e4d13c6192c52189491446153c2938905047203841d78987061a020c47084fd1466052416ac51113f1052651384ab0d7610c420f8bd08107261c1d780e10d760cc44ec8a0d1bbe35243db87b50eee1ffc3a08bf714661b3427d8d7b13f224a46048cdb0bee020a005ca27072a26ec1ef849711c20f7c20989f9072a14bc521800b0a321bb42a786ff15ba2414315894902922eac4c383bf0829052606d830f0d7622b44ec8a0d06761edc3da87ff0f522fdc2648c471812131c519869308021b3416a8a651af60a2c49482f9055d002e00586ff13c6192c511400b93760f7c20980db13f20c3c1ca852f0d761a8c34d86eb0df635ec511892908c6158423b8377009e24142df85c5179205242fc81ef0352252400585c7130d0f7e1cd839d129224143298add1c0e0f7c3758a22892f289c26084fd146612ac02086e5061e14bc35d813b115a283420989f9092e132419d87f703de107c3a489490b1a194c56e85c50dda1bac23b8a2289830324070890516d2153c5c18a22892f12ac372830f0d7604ec3d787b710061d243ff8445098a311c2b78d82883f01040f781fd175624a46bd860710aa38da1cac3950e01105645689d9141a193451986cd1af629c449444138c0a13ec2888c97146623844c383bf0c990e56739810d0d461a6c37686eb1446123423186511c0e25244828149065f104c63c4149861e1aec1cd8d7b125207f4070833b0f6e1f8c3d78829100604ec45689d913f2052447084fd008228cc2f784231486111433086691806013424f8d70829327e420a80408267291c25f8133072a12344a4832f0a12238420f8d7b1252141424b89f909821a8c3768a23082e194470385bf120a05242fc44c1809e07f455b89051486035417c85f7191a022a20fc133072a1424470848d129239cc086830f066222b44ec8a0d0d361b3c2fe86cd0a0a2adc4c38ddf146627e44828a43077e046c21180d50bd6028c43f8cfb16ea1ef40d88247008a1f1c046432f947e142422b89bb065e24a431e8133072a12344a48e73021a12fc19888e1083e377c56b86cf0bbe27e40a48904883f1ae420f8e2c892f0ddc260432f82660e5424689491ce60434282850913f20cbc470448d8e461a7c382870110a6195c650432f809e0ddc35c8e2d0f6a1d0419789d682671bac6c78ab7129224141d7850513f204cc37e864b147e1234494850911c203541bb804f092d1236375850502661bf43258a3f148627e46c7894909e218f470c8a3282671bac6c78949156e24144fc848d0d3a1b3c2fe86cd0266130628488e0826727e45198423130e0c341d7861302760cc445689d9141a03546ef8857023624a46fc81b1098228fc35c820b0bce163c43d88690266007458287af078a091c20185708983192c30384d30b7d12363758d8f12922adc48283af097e142447080d50292123431e8929009e125c51f864b0bf2134c32e449784160ccc3da87410bea0cbc6ba448d86ee18f4494414981aa0ebc20a8a3f091a0ddc36c89291ada37245218149105512361058333083f1ed45368dff1485105606a8d7b12520ddc0fe808b009e17bc3da874104de0cbe17c8a42865b23845a5837715ae24a216cc34906820c8c67742cd89ee25a2156c4230d8a2f9c6fd8ad8833b1ae45354119821e13c428485050a0228e447389ff1486046408d8115033a26342f186d70c0e175c52589810bbe242c2c78495134e108c50c88b913ca065c16582ad100620a42b389b50b9e172c34b823b0cd60d741b183f9063e025c4b7873f0fda03541ce853908062c12156c42305961b940da858f143222e44f287af0fba20640e1873f055a19ac2e58aa510620ed44058361155a26d4185896f0d0603541ce853906750b2e37283c10cda2a92156c2ad0b06125c3f684b10ace05643ae8804855b) (ReplayFast.packedGroup 6 0x3460d78a1101a2287409d88d906ee248456b8a1913e21c6400585010a0d06be0688a1d035e23641bb836d124235f44bf450f8a1e1c6400545318276144428489f10a0f06ec50244c38e2a0f6221fc50f04ca002a12fc1bb1421034612f8a1d01a20f66287800a81a31c54068425f81a2097c1ec42658e3e286212fc8d901a21ad450e8489090e04ec27b85010a16282450289f108ae036c22285391366297440689210a861ee447e8a85003e26a2068ca1d144212242438533140a0344490825f0c16144446c84571366325c28584fb12fe002c504830d0eae27241da85fb11f9097e5108533140a03444908a1d091204ec4f881bb1422181c0d788d91af6325c34e86cd12fe145458b8ce5061a2504406853104bd06ee2458487090a163c2f384051abd06be50e850f0a7d034635d8a1d139601f403d889d0912122c2438485027606bc5048ce50956203440488030f721f843f988190ace27c42f7853917b210fc2e8850711b2101c11f82650d2a0ce407080d10986143c398800b14321e1c2c187250375159e09d8489035e33944028a69101a1ee450484ab0d76287428888d901b60f8c2978e7313320c3c5ae8339128208143828653142106be0d784fb143906be35d8a1d0916121c242813b13e217bc0d784fd11b2036c027843f0fba1f9441487b90e8e17442838b6d0d2a06a419c824503fa25fc2e38940835f287409d81af136514ce299853f801614f638c8a188a7312242438485009e17bc21f87dd100620a426e86930a0d14ce2808a1c8a630ec41cd83af1442266470888fc8a430ebc43d4507890e122c2e5416b82d60254056818289df1ebc53e849288831de422042538d22094c5b28af6898309b470e44978cbe166212dc2df04b5123618f8af707721a441fc8bc102a1017e2e9805f0505120e35a8d6888ff1ad45744443880a213a220c73d0675104e25586990e110df61b88e5885ab17f436c40c5869207bc48b400b9b72339c522800b12d20df429780c516562b8c24b84fd125228fc51985110a12290c4fc8a27080a12ac35b84c50ffa29b423f812f840230ea062c8e106fa03140058969148a291c2098deb05aa13ec5198441125204bc0208a430c0a17b464b8b890db2261c56e86a102360dc4122894906822a6417c81ef0f22099a097ca47001625a4522837d018a23842098deb05aa110449484fb1466241451380d70a5e27645068a3f0d6e2fdc3fb88010ffa1d1c53684430bc61b5c2d287d90b1e290c3e78b0d12922c5429f8727021a04bc4c3886b198d04be53e811b06e20504097853088870df429780c5120a035c35b8bf70fee20a44018a7d148a325c36c89870bfa046c1b8885b0ef61c3c25a44418c162e2436c86ff13c61a845fe42d5818a24144708413144e035c1be852f001625a45228a4713f2145436686d90bc60b5430385d7147e163c35b8405098e1ff45368ad90b6a10be31581ef0dfe1056353834085ab2914523800b12d2238420985150d9a1b642f189f9144e0df429780c5120a27645068929082a11041a08adb18c21a9c3568325021a261c37f89e3020e18ac2b180170a420b5451f8041085e347422142d586e2013c06b86b7080a131c2d787f710021ff453e874714da2d7c66482d48883238420989f9148a145436686d91252105402785e3018a241451380d706fa14bc0f7802b020e02ec05f848d147e10142638a430ffa1f8453684830881123636686d90082110c2908e690af2107e0d383e6882b0df40628deb001625a4523834306921a9c19183250dfe278c42985bd0452196a209c37d001625a452284bf09aa14146b68cc7082a2c643b5834913f2261c4948949021a07bc521811b05f20dc45df8ac107a50df60628905001625a45228a47115a27645068e730e021c1408686a70d4a1a6c37686eb171218ac1a18341091a16f406481ef1292290c51f8413130e107c47084c1156214146dd89f91252013c17c837d06e2275a260c02b020e29dc05d85d70c1609e428a83ed1cd2110a20fca47001625a452287050e021a9c1a08b890b7a28fc3758a43091a25240f783430192142427e8511144e28cc15a89f88827291c0058969148a1c1438086a706822e242de869b0686104c595814701f6203c20f4413948e002c4b48a450e0a1c043538341171216f4375848d0d36031416c8aef0c1609d46dd8413170a145216cc341068600ac53b82351c8607fa062c00b12d22914523816d195630dc16c8e6303de252426087010e0a1a9c34d86ed0dd62e24593862b06862e5451185bd11c233bc5138a43090228fc0f084ef130e1fe46e283cf02d60312277c6b705f20dc45e585a513f2134e64f8b7a8983002c4b48a4702da398c4a48cab0abe15842a78a2714461bac52186ff0c56192c51f86b70982261c26986671501134e2608987148e157c51385610a9e288c522800b12d21bac37f864b147e1adc315816d1cc625246558a4305f214bc16c81ef0bfa1b642d289f9080a2dec41388250f321ffc26284ab146613f44708371177d130652385610a9e288c522800b12d21bac37f86210abe05b416c8c3718721b3c663831f0d5e33bc25e84e7110a203a23fc949162a11fa24bc00b12d22b8c6a18853083e39aa23fc5b9083f002c6d58968882b002c4b4834306920c946dd44139562214c6dd8aae8017))))) (q (q (q (ReplayFast.packedGroup 6 0x31f45c48e2a84eb041434d86ed0dd6194400480130ca60cc41188d7b1b5d041637686eb0dde1a8c2d389a904ea0c3c20a8417088e106c3288ce10ca600440098009020a32cc61983f703fa0be42e186051022112c2878c2888971aec06d83771a8e0cea20dc063082e1bb437586a30b8a1704382860508ee106a223c0630dda1bac3518ac70e6910fe70583d8882f0a0435186ed1b5e2b1220ac6ed0d361a8c6bd8daf158a0a0213ac69b0d4e09d45c683839af625c213ac0630dda1bac351841512ca31f462289711226381c2e285c10c0a17e447883ff0bc625bc4af871907b20b344658967009e035c2558423087a1f743ef882914d2132c2c241058dda1bac37786a30022004c0048c2507ee0e6c2e28653186503ae53e823b0127124c1aa8c0f119d023e04789da80c71bb437586a70d46105c04980eb0b8a018c1a08c7c81d704142ad848501d5041637586ed01d616f404986a700c6311438284d5068503ae37586ed082e1a6c35185bf0db236ba068c4571885024e04980d10c122b2a068c0930dd61bb420b86a30b7e170c59f8651114e00444088505088d024e37586ed082e1a9435180eb0b7e170c59f86510df6229c112801109b231f4068809281d71bac37684170d4a1a8c07585c50ca21bec0088013001213640688b8f18fa024e082816d012503ae2f086070dd61bb420b86a30706089c10a8275044a03ac29680d081d71bac29681ef00f61bac37684170d4a136406486ef0d361a9c4f48971135223a44218951061e024c05d83a106c637f44c78333077e1ebc53e80a30c2a28ec29584ec81a31bac37684170d4a136428180eb1b79018e04986eb0dda105c19880d100c610fa049c6eb0dda105c351833108960344031844f0dd61bb420b80930662112c06884858b7a1c12225c6eb0dda105c351844b15fe19442df80631219112e37586ed082e1a8c352809309b21a6c22585bf0b8619444538d7b15f5112e37586ed082e1a9404984d90d46018c225844f9b5e1712225c21515f510fe198816d091e140c37586ed082e1a9429f84d912461944382406388960cc430385f90a02018c21f89d2889711243028db10a011126500848f09fd111e3768dae887f0ddc28086ef021a169c027843f088e382c01fc719007d111e0278377073a14ac0fe8df0887f1bbc08686eb0dda105c35186530e0a1714049853f03de0e74295426584ca1bb437586ef0d461cd44ce89250ca20ddc51786051c0e27d4480804f073a1c1423b85550b8a07bc295441986ee0be40fe8d4701150996198806311ba097e51781bb8a1e28b2031c0630a12239c0d7c7190a01018e47486eb0dda105c03180d18dda1bac35185bf0b861944329807f8026106203ec457127501ee50e80d114421c5403d84e313e101ee03d86cd14121b3c4bf85fd0d7a14cc50284890916121c22281af101224843f985ef048a174203dc0d11442112c224844700fe01f403d86d90bc606ec508826513e210fc12f844e84cb0344510826509c510fe0688a210a6628143598487090a141c2028687190e18dc50c41bb8db218142fc843f13e2282436281ba887f0344510825f84ca13da0d7c431035e25842998a050c7a135c12f41bb8a66281421881af12c2112c224844700fe01f403d8529037610fc28545298a66281436c80410bc6141c508443f81a2288429c843f11b1034629e80d109ee2872176c5550e09034650c8719143a282406883d911b1034617686c501a225842258449088e01fc03e807b09c614044f88a050a7206ec285c92109ae33aa20fc50b0e0214a40cd841e8a1715242ac841f0af5141e2448487090a141a176c2ed0c9227c450e85fd0db2178c50c87190912121c242850109ee281450484ab080a1b045ec42ed8c92112c03d807f088e112403e8ceb05da10ac2ff8a1d093717e436c42ed8c92142c4b08d4309360bb46638c6100561f34078838714390bb61768a1c8937126c5c68acf0bc22bbc04486a1064a225c22e86ca8c9328742fe86238b4a1b62310c53f0e01047e1b5811e872b0e841ca40398d8600e230ac6c71a45184e3638c908c1f0efc564401986da00622b6c33116b50f1e36383c6835b06b42b642cb8d8a0b2a131c37704c5080e243820281630db4058424b806e092a2e9c6c914e5173e3628d588b731b144da45af86ee35122d6c36d18d5164e0e48b1e8b171b045e945898c7635422c3c36d19ed161635f8b288b071ae471640a386da028a0d9c36d036515f629f8a068a2715f428945638afa158a28bc57d0a2d14562be8514894f15f425345798afa15e2005c58b0015074e0e9800a838b071400545498a92002a2b8c589001507460e8800a89db13b400544f989f2002a27ac4f50015159e2c3800a894b129400545598b0a002a2aac5550015128e251800a8aa7156400545038a06002a29fc553001513de27b800a8a03140400541cd839a002a27fc4ff001514c6328860e8a1728740d7c0d10bfa06bc36c44e38a16002a0d7c1af124203440208a11040a14c446c83770912121c09d85a5143227c46bc8a050a0213c40058a090e4a2d644d987dd0fca200c3a3879909c635145df811b11fa0be44bf878f128114c606885fd0912121c242813b0db2178c2d285f913e2284428484fd140a2824283c4ab1b0106be31e80d1943a03440d785311421) (q (ReplayFast.packedGroup 6 0xbb45cf86fe834f1b6464b85fd13061c641164199858e0b0405281990435050e13a8a310cae193c39a86ed0e02371c2a4413d86e204f40a1811b009e069a13ac713145902560e281d30129099622b89b6845b138c27b822c834f069c4fa423189c627d2116ce3513e908ae36f8a8884370b9c04a4219887214444fa41a789f628920d0c30507ca074c07e419b89c613dc215418d831a1252068c5490aaa0342084c0d50831041618f826d0d5d01fe3eb881480c7193c1d4404d82761aec18783370f5e29f41de8581174a161c6cc83bb013606f2002c69b088e35ec223845704ea041403186ed0dd61a6c35286a7000a08bc10d822b00fe042448c8cb306860104216804c82130414002821b00fe08ac223845704ea07bc03186a70d4604244e08b1d136233342fb88d1009e066c2fc83870b7e108421583ff087a1f943cc8bbf04d2343411d86f28337111c22b8105000a086c03f810913622c7446889c10bee08ac666822f107a1bbc08681ef0d4e10544bb86030685047e211869b0d4e20a44cd8cdd0ba104260828005043601fc115822f088e09d403186ed0dd61a6c35286a706860104382842d009a004466a80c70ac60f6408340c78e32154a026c3fb05da2b8c05d851509d615e40d3808f03360faa002c44700c600144b2804d04ca17e2026cb89088d00160828005043201fc13a86ed0dd61c140268cb3006624ba03fc44704ea041437686eb0d46181419785bf002200ba026c2750e0a018c351804d0b7e11dc3a7404d809a1aec3778447021a0c3c00282750e0a0414116821903de018c37686eb0db61a9435385e30bf210b403f811f03b2068427e884b1cb621e44698109118a031c466836b046107662aa83d9185106860958e0b0ac2061e38c8cd482571aec187839d01c20cec3db87ff0ed22f8a08fc81113fe00cc008407f885a1aec377810d061e14bc37686eb0d4a1a9c06d837706721ebc3db87b514fa1ddc3ff87411cb22fdc03f881112fa00442aa860313ee031e0958d8d018e06842bc407f809e2db409f826b099230240c3823f07e5013613a870519a625bc019c7190aa900163778447021a04140f786ed0dd61a6c353800500fe0cbc019893512262e244af85e30bf225bc17c804d119637041ec404d8cce1afc09a804f082a25540268719059901364b38abb084608ec2e88bd504d100ce37586ed020a01fc00282750d46013401785bf065e111c2fc85e300c61bbc0868275020a07bc36d869b0d4e381c2ff86bb061e00cc0ec835f073a038419d87af023e17821afc43f1189047e401811f11ce13f41ec800f801e28e208fc30f0d7604ec65e88290736199c38c86bb02760f6427b887911be047c2118d730b5d07664ff850f11ad00ce35d830f01b60ddc19c87af0f6e1ed453e87c50eee1d04019893f11f627fc041823b047e0d7a019c0db0d760c3c1bb83390f6a1d043db87770f5e29f4027826b047608fc01981d88bff17e42f186bb061e04ec488891f125e23b41cd866701c20cec38c87af100620a42ff84f70476359c493404d8d76111c377810d061e1bac376810500fe0cbc002827503de1a6c35381e1009a244448f8e07073623b4070833b0f5e200c2ffc041125e143c463871909ee249c55d8d891229013608281e10d76018c22386ef021a0c3c37586ed00fe0cbc13a81ef0d361a9c0268e0711de0e74070833b0f5e1edc53e877703b20ddc2f0c8c91be20f620ecc8ef01c20e7449f85ff1192013c5b7813f021e0d8c49b8e5909ee205a026c10503c2076435d84470dde043418786eb0dda01fc197800504ea07bc34d86a707361784703804d11f6038419d87af0f6e1ed453e87c50eee1ffc3a086130bfe235c1afc9c71132010436c8e5913fe178c4be82f919b60d7c5b086088bff0c3c2ff461386ee235c27e83d90ed227da026c275088e381c377810d073604140f086bb061e04ec0f786db0d361a9c026837706d616bc27e83d91bae382c29d835f01c20ed41fc833b012e1ebc3db87c5100632f43ff8d11098e101c03d45af91ce233455d849b8e3213da026c275088e381c08281e103b21bbc08681ef0db61a6c353849b00671aec5ae87b50e821edc3bb830f02761ebc65e87c514fa0e6c72c85ff0066242c4c688e70b5e13dc55d40338bde0c3c09d82f9177e199c019826f118a2334026804706be18261da808c8bff13f41ec8e0b1c1a2f8a2f0c44708ae1bbc086830f020a07bc4e08ccd1362112c2e2cb1d11a10cbe22382750d460cba1cac457138501ee03d8394823f01ec08f424f80f6093a00cc07b0031170603d8cb4811b01ec04643cb80f60f2a2a3c07b0a8d16f603d86348ab301ec53244a180f612822a2c07b0c250d9603d8364808701ec021453d80f634a20dec07b037914e603d8c1a8a6701ec665452d80f61d52295c07b157914a603d85448a1701ec654444d80f61132283c07b0e51132e03d877e891701ec3a9408180f60202244c07b0fd5121e03d8c2a890b01ec5db444f80f62182029c07b00a50ba61748a2e84630efc1ce827701c214ec70687af0f6e21a41898a7d0f8a1ddc3ff8493070216bc263823d02aa101c59d400f88461c5a002c005001e08c2223c28104ea123c176441b998612ac3998c02882f074c1fc4415862a0efc1228371185909d637586ed020a16f4328801104ea) (ReplayFast.packedGroup 6 0x292c093c713149d042e0438af70d22042c1ae827107d5042e0858a3b024e140c51784ab010e2bdc348805b02a222f44f480c903de00bc1da83f90792025c4d48a570ce629341128221042a25c459089510d120c3c1cd890d06761ebc3db87c50ffe364403d4127891e042e02d850902160f6202dc08704e6016c1fc835c82172bdc3488151010e00ac3678b090256042c11d81271b8d042e1b18d2d0656042a093c6cf092a26a4584802f0862021c015812b1c160324367812708461c642b580d3139208941c1412b81ce36f2093c087005607bc41c80e90256259a046c31b0119034e4ff8a2d0a96292a043c7e704ce094a02ac39b173100be12a8127005e09fc13e805700b6285c2e6402f824e00bc02d827b0dc61732017c25504da0cbc043802f063e03a41098223036e0cda017c32f010e050c12a826d05ba06dc1b18125005e08442d088830ce2117c31380550506175c02fc48f0a05015625e82a4805f095416e81b704da0d8c092832f039e021c14185d7028607bc093818f00be00bc19b802b0052087c02a80d30ce2115422f84a70f66140c2b3817f14ae29344b88a01147628bc4a8890d069b038415a40d38506175c0a1825504da017c06985d909720d3432d84a70ace1bf414185d703ad0d363548473094a1364289433788ba0ff433885d885bb0cbc0e780850d5a0cac19482dd025205440158a9d08b600ea16ec32906561aac19781cf010e095413685d905ba0d6c338815100561172197c3f905bb0a0c2eb812707d6123c0e842d79b2e28e2150c6ef0afa1c0204dc09b00a50a7657188ed15de20d4744889e84cf0c04348425f9ce60e242928d4a84631a5c1a684de841b1b7437288eb15c624cc5878adb1355081e14682890a5503c6078810307f507e63f38337038a1a2c1f241a7871e0f941c586f1054101ce4aa807311e5063e12a84c081bf037c207829d0f9d02a618286ef06060f7c5eb80fd014a02a415f827d050a15441c2859f0aba1754357417d840e3132072c13b178902d605a80e4825b1b541fc8bf5025905ee0c782d7094103a607481250919053e29f86fc828718bc09288368133099404c817b028623745718e6d10b1050e5168099145e01040fc89250bda053c4c182450286251417c817b0e720dc40d3899d06422b6c1a181ef045e099c42c8791017e02ec05e8a7d1052199c54c85d11b3e046c21083b5144a0f941f3838b11f213ac16e817c834f053c4c181f9124a0dc45168099145e01041228143128a0be40d389f50f861e4453e8e58834f07e44928a2f145a026430281a683f328bc516809909ae065638c84e282f7350c04c414f945e28b42878099029e325c6be81658bf231846638d430b7608bc43584bb020d053e6638d4319fd04f62a485550e6902b62aa86fc813328a40a18a2d145e115c4db8275146202644928195133a02b41da813d06820d0c53b80c9005608d40f081e7029e1b6412f88dd020e05942d289f502f6260c12b880f07f213a427381cb0b321fd417183ec82f7050c4a282f904020c541b88bbf0f221e4c3cb8a7d103e1ddc3f18ba509a228941d684f682cb02640a18457136e09d45188a2f027a0d0453b83430056097c08388dd032a02b40a786d9046a07841da8945145a249417c8a290c76180427d8c6f13060dc4618414f8d361b3c0bd89de827b02b41da8099124a09d45188a2f145a28a40a186ab06161a843538325063e0c8c37f89e31306216432d80170c3e04f446e80fb165a362c2cc413d8db217cc0a1894505f208044e88371069e16944fa8bbf0f221e4c3cb8a7d103e1f8c5d284d1144a14e41a884f7038608ec2108598815b28b422b89b704ea28c41f380ad0d4e1c0438c8570815b09d45188a2f08ae26dc1f281430132023c1f381f9015a0c2416f81a9032a26745148a2d124a17cc4a282f904020d041a18a77019200ac11a81e702f61a6c6bf814f130623740838415027a07342cc81650eea10844fa87e116b105ee38086ff13c605ec32d810708be158c0e8419588ae26dc13a8a3102860c841c486ef06be278c396865a8133115c4db8275013226741af81948133115c4db8e67145e28b4514820d0e32026417883e5076a050c4a282fb065e240431e85e50c7622944e884f7066e28944c18315046220742d984e313ea10245ce807b0f9620ca118c8dd14fa20a45d28b9d15ae27d204cc6e50c7a199c0a18945065e24041d085e50c76026433d8845109a211c43687ab103e0abc159846d051a0a2403383f2813318f42f28143128a18ec04c8827106616cc5cd84330e3208c204cc6e50c7a199c0a18945065e24041d0863b114a27443e587ab055e0acc146828908ce026403483bd10da0fce38c863d0d7e22944e884f7045a28941da8c030e210ef631d881d1baa1a1438c807b07530ed4116420d88ae26dc13a8a31145e0cbc4808a2d145218f42f28143128a18ec45289d103de08341a0830b0d421a9c36c87010dfe278c305865b13ea117c2b184f7045a15c451283b507da108c1788b9b0cce20cc41487cb108a01ec24f867a870f013c48b435f828628c43778389059e1c020cac32107ca0f9c345885d032a1bc41c58adb15de0a8219bc3f903a61f9a197cb43186e35da166c15702b21562116c3e507ce0714345421b8cb6117c2b14143828628b438987191462))) (q (q (ReplayFast.packedGroup 6 0x241a133c62b0dfd086647882190c7a0c3c3728e0b04ce0a8e27b890284cf163c35c813b173a20ac3c184ab046714044804219832a23ea0cecab11d122abc41a40f781aa04ca063c4af095a156205ac3a10dca364c18d82cc808f12b429b84c4807f1ee440f8c0a802700fc0088449016a011c01f8011002614144d840138662157c03e8e7300260954086839b061e14144fd83e113fd004e282819d01fe03bc0098810816b00fc05a803f0abe00444b88a010202031c26c841105021c02063c6a50e01011e01f855f008e02d44b88b951686342c0808e14816b14141198500808f00fc0088047016a09841b9832f0a0a0d1a05ac2df0a0a235c4d8891f06da177c4be40578e3213fa023c03f0a1200445698a00807f28b400889f5032a28ba008c01100fa03dc492803f145e015c03e8a2d05f217dc04c896503fa04ec45289d102da28a4588863b018e2114426884710061ee43cc881f177e2f343328337199223740238695086a13f419c80b51449031e03e8a2d14520264588896504321ed45ae810d018e39ca10cc63b05f217dc0fe84310e8229b40418bbf179a19946ff83370476237410c858d0bfa13f433d842b092d03de01f8a2f136e177c04c801f0c7a28b44c18965133a0c341cd83e11452015e00282550e061bfc2a78c14807f26dc6e3809900ae24940fc8de1007d015e04c896506ee00fe51783d911b90046218803f04ce00441518057033a03dc1a385df1bae0db46f44347956e2e24198819d01de03fc55b86eb0abe0954382865b0c02004c1fd40578862015c19780f703390cbe1988ce911d1015e218826100ae0b7e0a581ed866201e66fe88e880af157c2798593039203dc0178181139e0ee40a8805700f211ec0f684d90d4a2a9a151c43104660042133cded138100fe218832f007e08ce0ce81011b8100fe218803f033907b62af8481123a164c133419d8abe095420e403f86620d1c197855f00fa03bc1ad8e73021a09543828ab70c561bac1af8013007e1ed42c18142807f29b40ce803e8027157c55b87050dd61bb400984810d4e1a8c12a8e730c7a08cc1c182a3011e07b416f816a87070fb41f28dad0bb50d7e07780ff07f6196a1adc48f065d0d46377800513450d3e0a5898e868f36dc1974337841616ca197cdbf002305b40e6862105421a9437586ed065e004c00880090a02210a197c55f0e0a2e4448e8481001603bc0c4818284cf12dc28b417784ce05da196c0050dfd0c6629f8d1885cb186c30c42dd8aa61c0216cc4d9123a36541a34283880e156213fc3191ce109ce0e683ec84ab0014380412182420f92129cb770ffa29b40e3842f15b101f66f8807c844700645fb40c5800a393c630407d92a209cc020828312a214044a284f7128e09fc315825512a601f413982231222094c271893f009e17f409a894b1c9217d435b8d79126a1c040628553126e0a9618f82d885072544280894509ee09fc03e825512a609cc271893f0446244412981350d4e001437586ed0df6252c6198d7908ea24d41a18341083e00ac53b800b039a041a13fc25512a609fc12a86ff12a509ce12a895304e61bfc12a895304e609fe37586ed05da30ca139c95109ee251c271893f084614044a2825512a618ac13980050dda252c70b8ad914fe2e6a139c62b12a213dc4a38501128a12ac271893f04a609fc49b8c990bc609cc4a5858f177a283c0648cc7126909ce12a827312a509fe31589510a022514271893f09ee251c12a895304a6046c156894b04e709cc13dc5490e0109ce325877284e3006404840c5926a12ac1b8811b1a42032406b88ef039a0fb417880c484ab1c4c4a7421b9ce60e2423e821a84a737c44a883d9119109461788b96844718f44a8406780d2019c046c3150119087e4988ab115de32543238348842719ac14687630f962cd2108c39b04162c120e7c1d307d505fe21186670e2221dc43a880b0fe61374349858482970e544988a570e3207e2094c76901c22c8a02ac6b900a90496328864b0021042e0ac81550a5503a618f86d2810f155402dc54900210156187805480771ba42588e04805f00ec094851100b600bc57e405b8296016a017c12909fa04a4288803b005e35f44fd402f8252144401d89f7095603a44af8087005e163c35b817f021620440f082110c5224fc4cb832d13fd042e35b802f0b1e12ac0948511007603a44af86cf024a1254085899701ce32c447d83d90fee1da20bfc02f0252144401d89f701d2257c043821f127e27fc6ff88250bbe1ffc47d81498ed20f62096c713140503a609485110076021c0748a5e825300ec500848f0a19042e57b869102a1017e18781488077021c0f7802f086210b402f84f302521b545468af700b62c244d4869102a213f427c80c9005627a445e8a2f197e19f450b884304a235bc4b8890d025a02fc6c683b507a204ec187839d0a76025c01d856506761b9428c87af0f6e1f1443687ff07021c4426381550cd619b4200852a80bf05fc043802f03de042c08787b1147604945e38a4d039e017c517417f8216049404383d902fe089c10a8dbc82ff042c017872107b21424087808703de05fc0a18dc7039f108c5f38dfb038f163c2f38e0e82ff042c1ec8125010e07bc01782e5146a071c20286b70b1e179c4b385b5104a1ffc5bc85df1205050e38c8a4a8257) (ReplayFast.packedGroup 6 0x1b7c187847f0e9218c432080c6815320043dc845713821aec06a833102de292c14b83af073a24e403e89a90dde0e246c7889b047226346e68bb1175e24bc0f780a8852f115c4e0816f1496295c3fe8a6d10021ee435d80d50366263464b829707be18f430589a913fe017c56c81ef041618ac03e8ae117ae06642e34297866224bc14b8377066505be06a8a57049201f41d7816f10021ee40d9898d1afa24bc1bb808a82df295c124807d075e05bc0da876914721b3427d8d7b13fe204c497416f94ae05bc27189fe82df295c124807d000a1aec06a84f714722b445fb84010a5e1bf4315816f1ce626a20b7c13b06620c3c0b7892f0c7a35f4211898d1b9a0efc18b416f861e14dc1d786bb01aa279445c8377009e07f454a852d17921ed417982f7035605bc3d487ed051a0ac2196cb770ed20b5e4ff828f89f628e2094ca5704161ae4315864314b20e244d4814f121604a43dc805f01c20354449414f9c0e1bfc37586ed19a904a63158a570c8629641c489a90dca0c3c1cd820b0d7204ec19881290d3617f436686cf0b1e28e44c687ad095628b444a814f1b9a0a3a094c62b14ae0b543218a59071226a4187839b041604ec0e3892f0d7204a44ff82d7145a142428088e7036a098a16bc8271002038462b412989c613ec2828a39025228b20e3c827101a18f436c860b13fe071c516850109e2065c08c82d682ef05dc3b0419183220eda15fc2bf00f907ae51e8a3503d60cb21dcc09912c90eb638089e30ac50ae656d821b071239cc1148657057211442b143ab8fde13721cacc8910d50e3e473871903b10e161fc83e487070c543a441d991d2076422b88d084cf1624537858283b307641c288e283b30764133807d0e0a2fa4380426783b2140446e84f711be138c46b88e70e021a9c614826711960d0c1a080c903de0ad2133c8e704160ad406480e1118a381c0e68b6683b3140446e84e311ae101435b84f711be12ac473852f070607642628d8f04ce1ff403e8a6d025e2b6431e88c6870b09545c183838a920e0a108c30f04210e0e2aa8bb886bf2c5403e435d8a922df21aacae31a863a3c07c834886571dac4d4432988ae26f216ac4571381058612285e305aa058452685f314ad0c5e255811b17762e9216fc6450f4109ee2a48555183d058603a8161091e296c002827a82c3091452b85f71402058460f87131706296a0b0c53102c10b6e6a18ae3197e38ac1a4428f8b5a03542ab40eb8bfa0dc409a834b01d61b6406485e30b4a28e44fb842b009e0a3c35186a70dd61bbc1a0810d03de09bc59783710f221e4c3cb8a7d14d2207c3bb87e3075a315c2808a2484df09ac137823b05e2166465183e4851f27dc06485a70e02278c37f852f09aa026428a84050a9215c42638a8b07da200432782f10f3231a413740eb8bfa1b642d289f7009e10ac51c85a706e204d41a583430ed60d24355830b0d4e0c8c19289e30dfe20e4114807d0cb60be44eb861f0f222cbc07585988493001456e423f844201f2118ce7d196e0052101c5950c3907d604b897082bb0c541df8b34812f025c4b7410f880a1b0c2fa87bd0fbe124c5af8c0d093a080a067c04f07a62dd43de87bf01b2033c1e587e103ea0eac6064097812e01041aa8719021d025e38c8355012e043e4b587130461025e38c8745062e143c46583550bd6199c35f871908ae25644ad888709ee259c21184ab0492244c0278e2f12aa1b3c06089570dca043c2dc85cf02fe0b2c40483c30fc21fcc6b8843d0ba216143308465093e101c11f80970d2a14ac245872b1b0e057405c410f86aa143c465871909ee259c12489131c5e2554367845712b203044ab804f084617ac33386bf12b6221c2b7857305be025c2e88833105620c43f18d71087a119424f83ff080e20b416d850f119604544438485021e1b94367866712b60ed41e083610a560a3c355832b06521874315883b17e601f216dc115090a1b9433386750cf20a3c16482db012a0a241abc5c700f90a3e295828f0a79025e087895b047608fc121836306ba0cac19483f91076025c00b853c85bf013c21185eb0cce1afc6ab8be713d61f7440482431ae210f43f98465093e0d5a124c3550e3213dc4b384230a1e232c2f586670d7e10c44ad88871afa181c6bd89550d3a362408d88051012201c4f58a690fc21fcc439823b048e09241af85850cc22d046da89570d021a3410a83bf10761c44059856f05be113c04f43738aa639ca1afc355071239cc2a4855318fa23c44b580d716e50d6e56b8d3a86ab257c6e084e2858b013c1624231846217c42d3897307b213dc28088cb12ce259458884ab080a0d5429785530a92155426288f119a631143fe80d704ce363c53686730b6601f431e820112250d56280896509ee259c25585a716220f64465897306aa387c33987fd0c7a29b4489812f188201f21aac0c901ae23c40e681850e021c142408cd2868f1b1c20943178e2625ca118c45712b106e6315838882fb17a42b5811b048a0d5425a8231101a1d1c3cc81b902fa0c5c29942df8ae6106c6c3848a853b2bbc1128b8d159e1aac192889707ee170a10cc1d107cd00ce10c8033033b1c4c4874033921a0984577819d01320a7438286ff00662bfa14ec261053a231431e89070c561c6427184f703f223ec48188f302360ab210cc90d0432)) (q (ReplayFast.packedGroup 6 0x1f451c82f70ad612ac1d08201077e0c5436186e50d6e14ec1a385f5080a27b426288710fee1ff438887c50f0a29b4172837f0b660a2416f4255804a24bc1b88c81067a0b5a051c16d097e295c16a8025125e0d540208255000a239c1d680d7036a148c05189a704be18142dd89ff131a013c1b88cc106f9097e012892f0db2325c366898d14720dc412285d28147001437f82550436169c190825904bd01f6051807c852f0a9c2294011854e0042009c2a70025018e031807c852b2f7c03e41a1834201f20ccc19900f9023e153808e82c7058c03e42859cc201f2139c2a70549096615382ce84a7363c03e424b860a01f2124c2a714ed08d61538d8484632be403e4229976a01f20b3c2a702cd08865eb807c843b359403e421199e601f20fdc2a7199907a634f807c83b7124403e41c7985e01f20e1cadf00f906fe14c807c835b0a5403e41a785fe01f20cfc64f00f9065e153865a831f0c0c03e417b854e08d20b9c2a706110596541807c82af0b0c03e41498cae01f208cc2c100f9034e163807c819708a403e40b1843a01f2038ca590e2a000a021c71d186e3a3c1a4403d804a24bc1b88a4b0c0213ec51c84ab02360f1a001c2d508ae00f44c68a5707b20c7c64b86cf09ee00946638c61005631dc0f080151cfa21ac05d816504b20d8453b83d1000500f652b82d509ee2f3c51c8a2d0d66009449789e50562239c08d8371016226a41908adb06860324015803d1216318c0838d5d017a1fdc40081a714fa1d1c1da835300e22f740508241008500f656d81ef06420d0c012892f09ee28e43f48273007a292c5f282f109c627fc5d1838681630094497837109ee28e408d834b06f60f4c3de8a691aba242c0e68c3704e60f9c1708bff06122c5411840a395c6398458a80148093012466f409f84b20252029c3c903d100ee56686f8803712ac06b831506960e74058856d1b3206c40d583bb0036014a012c01914ad007e0378e17029d006616a83dd00760064473819f1216003c4b78aef15c603e41804019803225bc00f8a4b0c0e35f414e401f803225bc01d81fb121618f406b84bf1172169c35b858f003e29642a1802509ee138c51c898113fe12ac5fb80d31a3e108c20285e70fee1ff45de880310521f8432084e10b96027c0bd843a804b34fc00fc01912de00ec09a81fb121618f400f87f71002200c3a3802504a627fc30584fb15ae325c51c8e1b1319009601d863d09ee138c0fc8a3913fe36244c6401f803225bc01d81fb121618f406b801f09ee138c51c8b7313fd007e35b80d70a76094c5fb82d6803300ec00f8025149600640518a5901520cb2051c02514961c5400c40258076007c0a4816f1afa200452c898d0f720ecc0d94019803226a401d801f09c627fc06d8405004a29642a183b3098e20043fe87b914da06cc14b898d00fa120c0c7402581b602a45c38e72803300ec00f84e313fe036c25f83dd13ca22e400c807d15c200945258405014629640548b73032d028e35d86df0a86131c40083d50f72219c0b9805e804b35ec30382210d3a0a1471b80251741006600f803b09c627fc06d86bb1172028c52c8543150e13dc5258a39029235f400c898c814700ec00f80db02de18f40658a4a803f00ec06d833107ba22e448580a309c6007c4d48119131a37340ab839b009a065e27b8a3882af0f7457082728233007c4d489ff007635f431e878f149601f4065c58f080a179c10840a38662028c2ef8dcc8147007c4d4830f027600ec38a8a59029e17ec1da806f0bbe352c70b898d0b06082c19e87b914721b340e3406f8dda0e4201dca2d00de00ec4d4801f121628b4065896f01aa028c6e6863d131a0c342788a3902320f74016838914b21c541d9824909c60ed44ff83e7035237e2065cadb15623a02051c03b135228b41ef87fa807728b405184f1131a00bc5e788e7147214144ff811904c218f46be8c970a02108c52585e30b16065c2c789cd05962014404881f0fc21fcc0e185cb0cd600ec1db896e8077163c21186e5131a279445c830f0d7238c4702803b0966092c0ed8e290b6a04a4235807d0a561e3c1e181ad121502e618e8157019612cc05c880d09c1028e0df890b145a0efc0518894849303541b686b510d1028e2788a39076e25bc05187bb04910ede5778ab1168e0c067408348849316b428041bf945a0f7410b8a5900262adc0a786ed19b1067e47381c9112634f42fd8da10b36067c18081be833f07ec4b786bb039204ec69e8da10a220c0c34589ff033e368c06483d90e2a296431e84fd1472108c2b58a5d1a3e14bc12a8a4a83f730dc5778de70029003e007898d0562295c0fd876915e107ee07087f71002200c3dc871514b213f451c856b03f624bc1b58bb10116292c10dc24900f907ee27e8a390a2218f422289fe82e707ec2d5847e801f0ac452b81731496052428887f713fe200c02084fd001d05ce4e0802f125e08142d382b114ae038435d84bf02da05cc40087b900be26a40b1807d043629645f2803085630f6452b417396f20bda0a4ca570292295c15888e71aba28e43668d7b125e0ddc4978a5702e6052652c816f11ce13f40a48a3882e7038415888e71aba28e427d89ff02e61dc45c584f685ef14444ff42b18a86038435d8bf715e10a5e1818715034107ee1ea88670fee07ec10786bb0276) (ReplayFast.packedGroup 6 0xcc00f84c314b1007e0e48025014a169c27e814f003e0f9c1f68a3905c2023c2558173014e14444ff8ba3080a177437d8183030a02f40b540718a1e068c25f80710dea005c1ec420d889a1e7a0ffc12f04ce209c4d487b90a420dcc01940018c2e00020ddc3d903761c641aa8a4a83770f640d18457012e143c00780331a7e01be0a7806f1a9506ce03e81b306ba1c020d1c5090375030e4e783930716068c06141eb831e0fb2009c3a7075e004c0194145828a002a0f4c3b30d6a150c070844083cf0be40fe8676837b073401941b38aaa0a520cdc00513c505f64d4820504ed00ce019890c80e70d5c34883cf034e0f92019c90b0e3208cc1ec84f7033600cc476817d0d9e138c039417d918a05f4487845711ee13dc0cd803311da242c36c84e311f61804039821b018a030417c8097021a07f41cd819d861e112a0cdc041120e066c48086b70bfa1b642d288fb0bc600cc476890b08ae23dc0ce8097001a0be4100863b0e3213dc1ec8903118a09cc027891711e506762fe86d90b4a23ec02089070336240401988ed121635e428788c48337382c280416794da1622019c19b0c7a059c483890b006623d4705819d09c623ec485863b0a02240456c881d10522e74151419d831e06820b3c90b02ce1c64003c60709c618f46bd8c970d3a14045d08a7b000e217a0b3c1670337115c47b4167844a025c11f860710fa0f740b3810d07361b6436786cd11e6240c70583d90a022314026890082fb1c4c4854167842a089c41a823f12160674092c38902ce04920b2c5b10cca05362f8891e828f33b40d94117861a2632089c0631265043e6a781b28207090c0de40918c86101435980db0416040c04886970d262acc6fb41038416190c40087fd0f7229b463a8df6809b036c1b6804c81f715c438040f983fa06d41d7826281d70e7c1d1800d012d036673982590711033e35c84ab04e10296012892e80731c044f18b830a92310a006c039001a026438a80a38e32005a04fc40f01b22b9a043c71713710036006803900fa0d7c5588719002a15340f4400d80720034558871516ad003601c8aed15620d24081800c80c7264403188ea80e723ec38d88c480c728f47178a0280730d7c28084e300721a841a083430056018c4088087014a280a031c0390d420d0405881ef068617f4280809907b2138c04f84f700c601cc46f892706e20b1201cc50107b2066c271809f014613dc03185a70db200e407c80f5019e01cc46f8927147a180407540cf814613dc04f84e303360f6401c80f506be280c03e8087102207a42a485550011021e03e83d90a0230dc04380ce80731b642f1835f06920d0c3b581ef01961aac19289a91d0e1174425881110720dc4717804f00721e4413740f58a0202963898002813f13dc28084e307b2027c4c2897d00e60d0c1a480cb06f1027e05184f7198e08a404f40a388ae028a031c45701460d7c03183431a2e0d2419280cb105d018e27184f701f2029451a892b13f60f642808062814b13dc10d82110d4e140403883d9014a01cc38989f2814b1c4c0f5407388ae028c27b80990192018c03980a501f2027c3af88ed125603d448a8041126636244cf8d5c81f302c4116818f07da02540a682eb04f9029604c80c916e61fdc40180a501ea18f41148d890ce6263207ac07d0ebe033c2a485551965033e0f487050e02041c0a4819f19410296052863d00e202fe3898932814b0264339807080e70764463820d016218f426b834111c60c2c221406380c60764475871300e1018e27b8261013e02640648331009e029435086a706421b644d480d100e6263438981a50e021bfc2a48062814b02640648211068207bc05f85fd0bde029205fc34103de084404c80c90db2178c05f80a59c5e26242c780a4817f1b642f18341005607bc108804f04c20d7c0cd80990192033c12583ed1352096c0688989107e029405f858d0d5e166431382e281a30dc461040cf8db2178c1a081ef0422066c04c8571012a069c1f282eb05de16642c686a30e0201c409380a58d6e1014642409f86be0c7c367835710d6027c63b40a39382378c43280d100fb1bac129401794ae296401282d500fa242c00f80a3002e239c0e48e5f00870f9c01ec3ed17fe0b840b9401794ae0b5403e890b01462634361804314961adc0a7862b003e009449788b913ca0dc400b86cd0bfa28e40be8e2718f5005e012892f14ae0b5403e890b014626341b8801f0086292c10086b7186e279436c85e3014a39f400a83430656005c18586a70dca00f438085a50a5e27fc4f687bd0f26012424340a5897e295c36c82d500fa242c051898d004a24bc00f8043149608040378c3706460d040f081e7014a1a9425e84e508c2346a052ca5706460d040f38025125e0dc452586b7117227943578aab0db6269c18a83bf007a0cf42d289ff009e0f2c0678113022e043a051cc37029e0c7c66388d518c21b3c73e81e503c2079c1fc83cf07a20d8c63781cb09ce0fb435780a70df605aa03ec4bf14ae0b54012892f02da14ec0518a4b057201f44c6831f192e318466386cf03de032407c81ff18c609cc05d80bf06ae0d8c1b082bb0aee0bac052825d0b4a1fd44ff80f502c903e63678cc7004a051c07c80fb101d01f625f8a5702da028c15c89a71496009449789e5062a0efc12a88e709fa)))) (q (q (q (ReplayFast.packedGroup 6 0x72c0ed838480ef120403b418987ca0f9c0d380948257074c64d405b80b604aa0b7c00d0dfe1c14353834309aa040207dc00d0a0201c411683e702021a9c07d405b88b226f400681af0286073403882590e0239cc38286a70dd60d0c5be8475090205bc08083a900b505be0de80ed00160624019405b828611644de82590e02138c4fd81cd0dd62df423186a7068207bc1a180c90e0a18ac5c483510db613dc51a81af013201c44718a4b001a27744588101074218f40fc82790cce05bc4c483ed0ade046c6c481a9012a266c406880705921df43d187cb0406019c02d425988b226f40a181cd0aaa2df437586ff00e2238c0d78099052a035c29784f7146a00344ee88b109c615c44fd83e707da0ed412c89a30742099404783d10c7a26246c4880d100a1f2c3c08a6918120972132c2e1001a0f6c3458235863e04020d7c1af1495055e37f870113c6067c0138b7c8053055c08c802900ed084e52b8a4d0be228020f2c07114b5078635386a505b1042e1df808d081a042a0dcc3bf021506561058bee830706f4668417b84920d120b6c1bd07d904164d4839b03e904061a08343049200ac08340e9877e1b943e2886d02ba0c6c388828d05121cac33740bb850a1c12043c2051666369a01cc03904ca06bc4e04039810e00e44de409f809e33f45b640878b8a03a448c80bb12b235e44d884e301d2246405d8959040a1aec06d837702da270431b89c50372264c18783390f6e1ffc3d78803020a18ec6bc85f3135a22446538c65013e17042d487d5010e0c4406d86bb02022fda043c9b109f6109c043416d8176256407489191af226c41bb80db040a27042f986bb027626b439b89c5020a312c33285b31992138c27d86950d26103c4dc83390f5e1edc40187ff042615fc5fb410586ee036c35d8827104a1ee43ff8339061e264c739852f175103a64e0871909ee041407489b1007226f405d8959112226e406785c4820b25dc2e286cf007226f407489b1017625644e080db020a26e433981398bae1b62082c49b13810406297886481d336dc27140399b6e00e43c640bb830617f42e2800d163a27040b680c902020c7c630829b137a02ec57785a103ca078412b89191b8a13ec2f989b1009e04bc20288250fc61ffc21e8273084212a42cc810505de168c1eb40bb805605ec41e80bb01d104060c1863d001a246414d82351382171409c800d020226f431d84d3032a26c214dc183008105b61a485c5198e04e40c185fd001a27040f7816d1232040414d829d064620f411789bd0c76134c31189b0853b0a6c0b68cc71382358c38c89c10b8a04e40f78919001a04044de863b09a6138c4d8429b82da060c006804104910a66663829918c1060e6db818285330c7c36783948307138c0c1416d86860c946d241378c762b6441287e3080a17ac211867302da04dc21e4183853226c4006818309ae26f20c1c9c10c762b6440e8829173a060a14cc91905321b3c4e08db70e261b644e280390c010a664d885c5138225dc7178183893626e20b6c63b0559041e0b6810680ef05b403b416982da05a2019c183006506060c08032852b154c01941c1838200ca0bcc179006503ce079803281ff03fc01941cb839600ca0e4c1c900650a2e2af803281cf039c01940ef81de00ca076c0ed00650a162b08032840f0e84103410b8742042a109c3750cc502361d0808c823f1b1408f40678742019a0bfc6e70425013622b804c82df1afc0bf40df8d6e037a049c6c30125045635d816e8073001401c40b9822a02e213ec6c9062d08ae1cf822a84671b9c11941e7875e079a0bec6b902f904a631d812884ef12fc15042738d6e387a04ec025013909c601282aa84df1aec6a4426785360292045c3770115096e058825a84c70d6c6fe42558dde18820ccc2bb033100be35983cc804700bc011413986de04e20b8c00d04a904e609c89c281e303c448e405b82e20acc0aa805a82430c7c6bf812106c100de64a8348806b00d401b80e51115097e0388a4c8023035406d80110065022e06a808a84bb0c54033851b00f5096e0c782be84ab0d7c65f8285155106160c2803284a71b2418a87888487133c498421187360842119c6330ec908a602780d701a105be249897b06cd01be2d3806f02de00ca108c36b09de2682103c2b3055e01ac10340cb84c217bc5b889fe804f153c0194021819639ec01080270386063c53382be841b0ec454d41fb86fe0e0414881590419078e512811b130507362a48c5283770a2c1468558833713d451d416b8b2218cc2d8414f81ae147a09ec53f0279042e1bf8d930512042a080c2f503f6270205fc1010065010e498814f014a02fc038804302d60c8c1a18c631a860294006871909ee107c16e8553039a1bac382800b08ea065a02dc2fb0a55010e03888c7014a068c49980430e3205ac492800d00b605ec0dd802b01ae0d0c01986a705b9016e7238af51706066c02d41bb89ee249c0f7816b124a0294006892b056a138c48f4043834624cc0dd80a5001a0d0463086a70e021c642b8804283770034052876b15b600ac0dd881b02f6049405f41bb95b61dac190807102d6318c0f181a3126639cc3778e2083471c4c052416b835e02920a7c457123104ce0388a56817b0384099401f88ae007c4e0407188ae143c4e081a3037601c404b801f801e) (ReplayFast.packedGroup 6 0x1f14414886d011a0e045cd8711095a0554212807f0ae900de517814b03ea002c01b850d00f100de01683af069e10c428688e903360c3400c84ab028e19346cc858707ea15cc1e2809a805b000c389800b09c6115c01c800b037a296c14a81cb0e0239cc14084a3004b1204019401580862bbc01b400b8e32000e00a800b005a049c001400b805a115c4e0801514b2295c052802500e213dc28088e7147228b400580fb0202036418f89a9131a138c11489fe801700b401281cd037a0a540b68701011e1bac2bd800a811b1b941c1406d874206ec0ae402d8e2a04cc473806d036a0064052820108ae005452b8025117227941988a59002e05bc1dc84f10c5600b4046898d198e0a6412b8b46811b0e84052834b06e20c541df81b30f7a1f043d287c70eee3124697808c80db005438a833114b2005c1dc8223017e32ba01bcc3f158600da00fc10b0031005600a801903ea007c52b80a5145a01c4473837701ee140200fc015003207d422b84bf14ae029412f88e706ee099c07b84e2802b005400f806d042e28b2036c01f03ea005400c80a504c222e44f28457138228bc38a81bd09fe27fc5d1850311ce0cbc027806d069602740558695061e34944d4882707921e640ce82f113ad02ae35c83b10c860654027820b010e2a5420484030f5e1ed43a08a6d009209ac4eb8d251082332417986930a52093c19f851d022203343ac409d8762190c6ee89af104e0c3c3cc89a913ae0f240c1406d91ce013c13081f5065e0ec4321820b0d7204ec4f2898d022e083404387af0f6a102453e87410092275c1288538803f07d400a8019014a098435c84bf14ae1c54036807111cd0056052826114b202744c6801f14ae28b42848223192e13c414586a50dd6141438281970c02247412b80ff01de005200fca57097e02744c6845713822964052801903ea22e44f286cf192e178c00f88e706ee099c63284fb0b4a102c20780c10155007e00f8018815700642c781f50d7226a40828b5d061e26bc3d7863303be031c658409d94b2029400c81f50d720dac18680ab013a0a540398a57025228b473984e3020a06344ff40ab861a0dac1a58a5900321ae425f828b0026295c7398a9b00e226a43d788e7077e29f427881b2813b28b41a5845713822964052826103ea006452b809d025202dc37783891ce6070431280ab11ce26541478266815713f406180aa816f07d4186836b0696006410586b9027622e44f289a9020a25d437283bf04221ebc3da8161047a29f43e28a6d010e0f4c1c088410816103c05b85590ad203a2131c19b1401087609a826312f9008600680430162087456d80211a1509961ce820502760dac1cb8b5f02c208f404385b10852102c2c881fa813b28b404e896e81ef239c07c80f713fe1edc28284fb0ffe28b43b48a3884bf003c51641318dea04c4380425d840620b4330425991ae25f406a836d19e108e60fa834f00f20ba45d7422385161c020a6c1490299061637f87070e01027604e898c828b1bfc38080271c2d00ce14a8185028a00ca00dc8bd147607d44c78a2f019e006a0f4c93114ae07d40848a0083931bfc4f1861f032d07061c489e3032d002e14a81cb00162e440cb403b8d62035c2a18405007506ce4c68ba5147106760de83e882d7059400788e682cb08142f9863703d101b61bb801904160ec45a587b514da138c00c86430416099c036869502c902461b884d280db0064321820b15261ed453683ef0e82016c133806d124a35344fa406d84162a4c3da8a6d0c860ec40ca846902d60cdc3a080db012214d4207891f0a0e01240368ae4831b1014043404d8276036c26d804c82f3069c4664173801a05c4474403f901a00fc402416384160d320abc549196505360cf8cb2824f140452b410f83b223aa073c457007101ce00c8ba30be6138c52b40398072270a02dc0191746053405240199496049c194805b149a01cc38c801880b7039c12f88e300e6293431e805b12d6138c27b89fb146a1404514810f03f22622035c54100d61004399849907aa11c20a8c4ab14ba0eac29b85410909050e211813b017212ac3d787b714c632c43ff82030b2e053c5688733050503ce211813b01720c3c2558c3d167a1ebc3db85370a8232c43ff8485080e2b42073ca4d01e601cc00c805b12d604141d78e730e320a52039c143125603cc5268a4b05f2097c471805b12d62fb403980e713121b3c27b850109c6030451489fb033a268a073c92b01e6293452582f904be016c4b58bed00e6140402d896b061a292c49588e31452112c27189fa80e724ac02d896b149a039c1bb836911c6325c36780730a221804082818d0981039e5268a4b1256016c4b580e709fa238c079810500262fb417c8e7301b614bc2378793177e13ec4fd4083848a020a079ca4b038201f40a48b7d0dda1c640d940e78382016c4b588b1146a055c0828013052e0ebc73986ef097e1aec297828516fa18941c680c3131202ac4718479044502ae0e4876107ce0b840b980ab02a203cc0738179053e11720abc1c100b625ac03e814916fa1bb465687010366055c5148b110a4e03841ce87691352200411c87b90e8e26245d78e1b02c6301a0e5c2950e09070662e81c116fa050c17641c182861bb42a486fc81b31bbc06c41af86ae105c0c4405b80b629320d3c3570382)) (q (ReplayFast.packedGroup 6 0x1c4087850106e200dc04c8bcb09a6280c4e389f7004a03ec06b8101076a03641858e570135007e009800b03ea1404009800b003a007c015c02b142600ca015c00b003a004c0018025021200ca00fc00b003a00b45018899138e27d401280e1003d007600187130026002c28080190006004c015804308ae00e4005863d0bca163c038810f09ee18ec01b80990096101456c8137103a209451e88a913aa1f143ff8025008e03ec06b801d03f2036413984c7130a26a4257854100d9012e009802b013200dc00c804308ae00e4005863d0b1e01c408784f7005a000c5018899138e27dc01284ab01f6035c0fc83b501b225f44d486e5062a094c42787c904060232015c0030e26004c015800b0a0100ae001802d002607d400c802b0016012c51889331406162431e881d10520142025c4570072004c01680030032009427b8071009607646d980550c7a24940b1879480ab006410586b908ae00e4001863b1baa015440e89a910521bbc1c481c1173a18941c689848097247c4fa897d0c7a03841ef8055135100ae00c81f50416004c01680030c76002c015804b1462015e46083d9021e033c15b40518032000c5ce82b680970064001863b005a004c105802b061a1ae401283af007e0f8419a85fd02721ed40b38924807f0db4019c071021d009622b8039037a0a540e58e730e021bac012819680570c3435c8a03123e27d4038863d03b237541b680db160d005600c85e50c7a016a009c0030e2600540168a0114b6004c005853f00560c6412a87010e0a065c4d486a70d4a1a6c27681e10a0603c451d80c911d2013c068898f19123182015c4570072005452d800b0056004c130802d03d2140c0874013802a296c25f802d1402000c10984570072006431d834f02961b0c10f81f500161ae41058013061a00ac28188e900f2035419a803f0f6e1ed43bb8a6d0b6616c434984ed1476046c5ee843509c100ae25f81bd039604c413b8281004b2e44012401580061c4c517802d08ae00e452d8051002a0984308803303ea012c4c7826d18c2331c09082490056020430688428097000c17c8019005a280438c820104c2115c01c863b069600f404888e8807b00f406c8218806700b45008003003228bc00a812f104e1ee438c820114b635ac22b80391af2043c01980e1017a058c02f84cf14762a344d4403380061c6422b803903a2012c4c78beb07ce0fb41fc80af014e00ca025c019005a2804001871906d60c340ff401594b600640168a01145e10140018213117a27a422b80390c7624c41a7800b00ae0cc400a8abf025608b407e83b51a0a26a43e486e5062a0e84033837f051a01a40dc81b105f6012c24f875080d3150424c847080af115c01c814b069e24c46b58a2f005a2804001801903ea082c2c4830d103a209c3e287b9047207440bb89a9020a1b941df833b070203240708153052a0602028c019005a280451784050006084c4f48457007218ec333858f15b22074412882110521ffc4248c17173a1c6411d8a3b00a2098417c8c130cf6263c24c86d51c3a26a41198057198e0c7c06481b704e6131c08084ad0a8d015e0168a01003228bc001863b15b2209c3cc82f90b1e207441485850426208442486670cf610dc4eb8261173a28ec38c81f509f20cba028c4570072296c00c80030c7600b45008a2f15b21c6440e8829182e20943ff87c50b1e199c2028d6b042622f44f48931069e091c0288331002a2afc00e822d01ae0ed406c8273098e26a434b868f0a820e8411982cd070101460018019145e18ec0168a0115b220744148c17069e091c0a5893108ae00e441387b910da1f1435f858f0cce35ac45e89e903ea082c186823902ee26a408286e500aa0efc658838104fe03840718711095a062c0af402d805a002c271403780321adc04c8b10805b000c389800300ae115c01c8a5b00a200dc130802d0016073403489a90dde0c84739838903821d9c6118085168a05ec0b4406988ae00e40058051006e28bc016826100d2263c03d8d6b13d210c41bd86e5077e0c5401e88e906e2035c04d819a8103072417786eb0ce100f60e8803d043101ee0018c19003101a618f850d02010146047802d03ea0ebc001803705f200641008a5b117a27a42188457007218ec51780e1013a1e9c1578287003e263c055802d13d222f40708019000618ec10083af05f202743d382b300d20abc62481e70f921ae4187805f05120a3403d87af0f6e0f0c3ff851f0a55007e00c80030c7608041d782f9013a1e9c1598069055e31240f387c90d7217cc1b58a9b061a2fe421480870f5e1ed4120823d14fa1d045368bcd1082007c149879d0f3e1e6c3a6872f010211342998051023a056c0d58191032502ae4d486ef0719027635c8a631be900de01b808f801613fa01bc34f0d8624c452d88bd13d200b42188457007200645178d6b006e0cc455f80d7001608b41da80d913521b9418a83a1011e13d451d84ab023602743fb8bf715a21ccc2978537081e1c043538b0301660d946e5806c813b1b0c53e87c510060d640ae831b09c20a240f9409b895600645d2875704fa286c3de856f084e164453487d30e66132a047c02d07420d3c18a86e501ae22f44f48019000618ec2c7817f09ea28ec2558253109e1f24046c40f081602d203fc0190b1e199c18a86e50d86) (ReplayFast.packedGroup 6 0x9e03786f500e6009c28284e301460262013c07309c601cc04b80730a0a1c64039806f0a2228b400088e6803f001438086ff004e007a039c48f004601be0eb801309c500b601b802d053100de01b802480db0c94076834280630ec45a587b70ffe150c0188d5d062616f43b68122804b123c0eb8023800a073401286fe801b001400680ac803300640114069875e09ba032c005052a1c02007c00f06910176002800d003a07c202dc0050c4101664ff80a501f225ba02bc1fd1a9900060378000800f001c0004055824a0002028c23f0001013610d800080970b6c000404786aa0002020c0c5000100ee5c18000800b001400040399af6000201bc041000100ce3a78000805b0224000402b9aaa0002014cd43000100966d780008047167400040219afa000200fccd7000100763258000803308540004015844e0002007c22f0001003632880008017181c0004003844a000600680011b8e000c000800b001e32b403e818680271c54699400f800605242ad87048017002c0098a58801b002c25f80010006003c00680970026296400a807111ce099c0548769051d005603e81450dda385c05d8cd480271c64000400f891e0002005c7150003000c00a8001001628c4437807d0279002e000801504e9000622b803900060064000800b001a003c009810f003a06bc04b810f06ee029406d836d043a13dc31e86731b9d007600681af1a75004e0d1800f0006002c006809708ae00e4000801906d60ddc0b58178801f01c4005c00108ae00e4001800b00ea006c19781f903d9002e00084570072000c0e8817103ea0d5c0f582428003002c03880008017000c00084570072002c0e8824a8017075c001800b000600040b889a9002607d422b803903a200640be87af0f6a29f43e28a6d001e0d5c4c7400f8026000c000817103ea0c3c4f480190d6e115c1df8265003a003a009c0030002115c01c81d1003d000622b80390006000400981bd0495004e001801508ae00e40008021034e003404b8013135203ac38988e704ce263427d804d1471008603a8012803f07ac4984013821e000c22b8039003600040de8019004207ac0098d79003e0a540e584e30e021bb417e4013802624ca010c0030002296c005c295038d00060018457007200040d081890576092a000c0191352002c000802103ea05940be88e70f6e35e43ff89ff1aba138c0cd89fe804326a400083a50dca0064001800d02e60084701803b04c50086001800d00021bd415e40019352002c37280190d6e000c087801b027608140be839d061e1ebc3db87b50f8a32f43bb87430ffe29b40008073010e16c4664840b081e1a4c2c883e3061e0e7406b8537089a323c3cf82cd05a60aa2000c00308ae00e400d80191af20e7419880d704c218ac010870505da01cc297854901be0004011835700fa31ca011c4570072000c0d481c5012a074c0ba81db005201940d681bf01a6002411b400182760c3c37280190d6e32f43e28a7d073a000c08a8b5102822d7c0ae823d0001008652d801f89c6280a00dc1f5001a296c03e827b038d002e00c86b70016150c00d81f501c208ac31b80a480370e942a186e500321adc22b8039000600340b9804301620d3c0c7801b0df200ec4318a0114fa1f14249815d04760a1c0e1825b0232016402e80768037115c01c80030c56007a005c6e500321adc22b80390006043c06b802102760e741878ccf0f5e1edc3da8a7d0f8a32f43ff8a6d0016006c05280230a5e2fdc015811502ba2d4416881dd003a0094126820f081e133200ec0190c7218b400e402b86ae07ac48a401d861e0e743728003077e04540ae82d10039008e052800308ae00e41ce8ccf0f6a29b409d830f0dca006435b87af197a1f1453e8705005a18ac1df811502ba19345a8802505a20774307824d0f16083c207879b0b6e1644148401b81ae296c2718a0316e60ada005c00308ae00e4010839d199e1ed453687b70e86035c00c86b70352071404a81d303b6008c052800b0a5e15242aa817500ca006c01482bf0c56053411881ef1baa18f200dc4570072000c17381888017006400a84570072000c0108023014a0b2419886b70e0a18ac016834b005617c400584e309ea006a016c705033e05240d78e4080570e7466787b514da04ec18786e500321adc3d78cbd0f8a29f41df811502ba19345a8838103ba0564012860f049a1e2c107850a804b0efc00c86b715b201fa011c93314b6138c0d28a0300ae008c4c8402183ea003452d807d0041007e058818f044206641f6401d83ba07ea00ac1270e26000c2808a5b0a0214fc0e3401380fa0614376814d017632ca005c0151401000e00187130006006400e85f305f2080413080130016007c01581f509ee01c40878501013200b4027812f104e1e64134823b004a2644367831f18ee2aec1248d0e804b004c01581f50016007413085010132000c00c802d025e20943ff8071021e13dc00f802501ae04045b9831f130900b6009800b005a0074130802b03ea1404038801f140625f411a80248057004c00585010026002c00e802b00321ae400f84570072004c0058003003a0be4016863b140622644e389f512fa00943678071071e022c27b87af0f6e03043ff89a9029e14b200fc4570072004c0058003003a0be400c820104c200b431d801f09ee))) (q (q (ReplayFast.packedGroup 5 0x403880248003004c000802f006e013402c80010bd6199c0128013012e04ec1ee8031003e019400883af0212002c280802109ee2494440891b002a249c35d810d084612ac18786e5028602e412e833b00de07dc0a8872f0ade122431f806a801700dc0268059004a025c1ee80130002199c018801f00220194040800b007e27bc6f084f7111625e44c280070d7607bc0158055021a050c02f400b806e02040008059004a025c02680130cce00c400f806502120f74008800b124a2454440891b00d20c343d787b70f6a29f43e2877700e6005408683bf0a8a019c10480450e7500560068e730076055a005c0370102009404b804d0026016400086670062007c03283af07ba00440138039000e1b340f783330f5e29f401a804f0d76002c015898500aa03cc086400b806e009c0008667010200940098059009a00c400f80390d9a025c03283af07ba004400381ef06661ebc02787b70eee01cc09d85eb10520fc453e80350f6a1ea4401800d00161a74019801d0c56005400c830d0142362441c8a8b00aa1464086807d0126081c0308d9c809f078c03c401f806e17ac0128097004e013c130837700ae07f43c887931052298402886cf0a0228c415b801f023e014a028c03706ee09844c8811315462ebc06d84ed1461013e0128097004e24cc003802109ee07bc4c88e090a020adc5928a310236036c03b87af175d01360008013005e00dc012801300a2013c040804d004e00c451881a5126613dc64b806280a30144003404f806e009400981bd03d6069c02680270062012627b811280631c4c000402f8e26043a000c03700b2004c0128097004e0f7405288e7117227940658377009e02140fe807f145a1aec06d800114b20ec469387f116961edc3da87770ffe1d0404f813f005e012413580310205021600981af010700dc012802709ee09c2040c0250026140202cc037004a004c04b813b004e27fc46b89c71132016403f89f50d76036c04086cf192e00842f18e01123e13dc17c81fd0e2627dc50184ab00ca03041d7808b021a1ebc3da8a63061e077c1018c7119621d045fc85370a8217240ea80b90ab1020601b8025012e009c00988d700b201fc4fa86bb13fe25f41b68713140601941d782590f5e1ed43a0808116e2020c48f4081806e200c53e8025012e0db418686bb0276009c01c86cd13ee046c326814709562f9c072870d064d01fe280802480b3009c4ff804d0259007e04b810d020a333a009c71900fe009c473801300b2007a03fc04d002501f61838bff039d01ee0118a5a80f300dc512899b13e901de01b8a03133628f2039c1b1197501be06e820900bd) (ReplayFast.packedGroup 3 0x2400080f500e900260008003091e1c5464b80411a65001e000802900da21446e9800e8007002c00181e50006001c130800102e2004c38c803c800f04d4000833100e22afa001c0130016000c4c880050076278c63987190399000e01b801300160004198800304c2091438c810f00360dc417c80070f861e4453e837d13520c8400a800500ca003431081cd00aa0d0c01d8009020d005601b80270092296a003c027140600340e6803b0731000e00580010086000c00a800700f5005638c80138026011c0004013806e002c000802704e2295c27b801709e228b2005c7130002002c008c0710095002e38a80828003)) (q (ReplayFast.packedGroup 1 0x1c0168022800f002c001800714b6069464b40058016002400186d509ee296c004800100060c7c00286ff039a0172006c00b0012140402d8a5a8017) (ReplayFast.packedGroup 0 0x7380010022002c004810f0006000400680050132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h108 h120 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3715,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z877,(R Z4111 u60 60),Z877,Z877⟩,Z1723,Z2682⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3899,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1020 u92 92),(R u101 Z1941 101),(R u57 Z2916 57)⟩,⟨⟨Z485,Z3971,Z485,Z485⟩,Z1213,(R u108 Z2261 108),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z701 u94 94),Z4040,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1470,Z2439,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z903,Z4128,Z903,Z903⟩,Z1765,(R u101 Z2732 101)⟩,⟨⟨Z360,Z3919,Z360,Z360⟩,(R Z1072 u69 69),Z2035,(R u121 Z2938 121)⟩,⟨⟨Z515,Z3988,Z515,Z515⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R u64 Z3279 64)⟩,⟨⟨(R u71 Z746 71),Z4058,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1508,(R u121 Z2529 121),Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z922,Z4148,Z922,Z922⟩,(R Z1844 u44 44),Z2770⟩,⟨⟨(R u65 Z424 65),Z3935,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1124 u94 94),Z2126,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z571 u44 44),Z4006,(R Z571 u44 44),(R Z571 u44 44)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2347,Z3335⟩,⟨⟨Z787,(R Z4075 u120 120),Z787,Z787⟩,(R u63 Z1568 63),(R Z2589 u122 122),Z3578⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,Z970,(R u101 (R Z1904 u69 69) 101),Z2807⟩,⟨⟨Z459,Z3953,Z459,Z459⟩,(R u71 Z1163 71),(R Z2194 u44 44),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z628,Z4023,Z628,Z628⟩,(R Z1390 u92 92),Z2375,Z3401⟩,⟨⟨(R u65 Z840 65),Z4093,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1627,Z2646,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,Z4116,Z881,Z881⟩,Z1728,Z2689⟩,⟨⟨(R u71 Z322 71),Z3904,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z489,Z3975,Z489,Z489⟩,(R Z1231 u120 120),(R u108 Z2265 108),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R u7 Z713 7),Z4044,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1489,(R u108 Z2474 108),Z3477⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z4134,Z907,Z907⟩,Z1791,Z2748⟩,⟨⟨(R u71 Z365 71),Z3923,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1077,Z2064,(R u121 Z2942 121)⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,(R u121 Z1276 121),(R u101 Z2316 101),Z3318⟩,⟨⟨Z758,(R Z4062 u60 60),Z758,Z758⟩,Z1512,Z2547,Z3531⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,⟨Z935,Z4153,Z935,Z935⟩,(R u37 Z1879 37),Z2777⟩,⟨⟨Z440,Z3941,Z440,Z440⟩,Z1129,(R Z2140 u44 44),(R u57 Z3015 57)⟩,⟨⟨Z577,Z4010,Z577,Z577⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2358,Z3351⟩,⟨⟨Z796,Z4080,Z796,Z796⟩,Z1580,Z2610,Z3593⟩⟩,⟨⟨⟨Z264,Z3877,Z264,Z264⟩,Z993,(R u37 Z1910 37),Z2813⟩,⟨⟨Z469,(R Z3957 u60 60),Z469,Z469⟩,(R u71 Z1171 71),(R u108 Z2205 108),(R u57 Z3124 57)⟩,⟨⟨(R Z647 u69 69),Z4027,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1395,(R u63 Z2385 63),Z3424⟩,⟨⟨(R u65 Z849 65),(R Z4097 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1656 u94 94) u128 128),Z2651,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z891,Z4120,Z891,Z891⟩,Z1749,(R Z2699 u120 120)⟩,⟨⟨(R u71 Z331 71),Z3909,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z494,Z3980,Z494,Z494⟩,(R u57 Z1244 57),(R u108 Z2269 108),(R u63 Z3237 63)⟩,⟨⟨(R u7 Z725 7),Z4048,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1497 u94 94),(R u57 Z2493 57),Z3508⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,⟨Z911,Z4138,Z911,Z911⟩,Z1818,Z2758⟩,⟨⟨Z386,Z3927,Z386,Z386⟩,Z1101,(R u57 Z2076 57),(R u57 Z2951 57)⟩,⟨⟨Z541,(R Z3996 u60 60),Z541,Z541⟩,Z1288,Z2330,Z3323⟩,⟨⟨Z769,Z4067,Z769,Z769⟩,Z1518,Z2563,Z3564⟩⟩,⟨⟨⟨Z163,Z3835,Z163,Z163⟩,⟨Z945,(R Z4158 u120 120),Z945,Z945⟩,(R u101 Z1890 101),Z2796⟩,⟨⟨Z450,Z3945,Z450,Z450⟩,(R u7 Z1141 7),(R u108 Z2144 108),(R u121 Z3039 121)⟩,⟨⟨(R Z593 u92 92),(R Z4014 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1363,Z2366,Z3382⟩,⟨⟨Z803,Z4085,Z803,Z803⟩,Z1585,Z2619,Z3620⟩⟩,⟨⟨⟨Z287,Z3882,Z287,Z287⟩,Z997,Z1931,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z476,Z3962,Z476,Z476⟩,Z1182,(R u108 Z2252 108),(R u121 Z3149 121)⟩,⟨⟨Z673,(R Z4031 u60 60),Z673,Z673⟩,Z1402,Z2395,Z3433⟩,⟨⟨Z865,Z4103,Z865,Z865⟩,(R u37 (R u1 Z1672 1) 37),Z2659,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R Z4124 u120 120),Z897,Z897⟩,Z1758,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z338 7),Z3915,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1053,Z2023,(R u57 Z2929 57)⟩,⟨⟨Z500,Z3984,Z500,Z500⟩,(R u57 Z1251 57),Z2276,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u71 Z739 71),Z4054,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1503,(R u121 Z2516 121),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,(R Z4143 u120 120),Z916,Z916⟩,Z1831,Z2765⟩,⟨⟨Z410,(R Z3931 u120 120),Z410,Z410⟩,Z1109,(R u121 Z2102 121),(R u57 Z2955 57)⟩,⟨⟨Z549,Z4001,Z549,Z549⟩,Z1312,Z2340,Z3328⟩,⟨⟨Z776,Z4071,Z776,Z776⟩,(R u63 Z1560 63),Z2567,Z3570⟩⟩,⟨⟨⟨Z183,Z3841,Z183,Z183⟩,⟨Z961,(R Z4163 u120 120),Z961,Z961⟩,(R u101 Z1896 101),(R Z2801 u120 120)⟩,⟨⟨Z455,Z3949,Z455,Z455⟩,(R u7 Z1149 7),(R Z2168 u122 122),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z609,Z4019,Z609,Z609⟩,Z1367,Z2371,Z3388⟩,⟨⟨Z811,Z4089,Z811,Z811⟩,(R Z1604 u127 127),Z2642,Z3649⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3895,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1009,(R u101 Z1937 101),(R u64 Z2879 64)⟩,⟨⟨Z480,Z3967,Z480,Z480⟩,Z1195,(R u108 Z2256 108),Z3183⟩,⟨⟨Z685,Z4036,Z685,Z685⟩,Z1411,(R Z2432 u127 127),Z3439⟩,⟨⟨Z871,Z4107,Z871,Z871⟩,(R u101 (R u65 Z1698 65) 101),Z2675,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z878,Z4112,Z878,Z878⟩,Z1724,Z2683⟩,⟨⟨(R u71 Z319 71),Z3900,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1021 u92 92),Z1958,(R u57 Z2917 57)⟩,⟨⟨Z486,Z3972,Z486,Z486⟩,Z1219,(R u108 Z2262 108),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z702 u94 94),Z4041,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1472,(R Z2457 u44 44),Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z904,Z4129,Z904,Z904⟩,Z1773,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z361 71),Z3920,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1073 u69 69),Z2048,(R u121 Z2939 121)⟩,⟨⟨Z519,Z3989,Z519,Z519⟩,(R u121 Z1270 121),(R u101 Z2307 101),(R u64 Z3280 64)⟩,⟨⟨(R u71 Z748 71),Z4059,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1509,(R u121 Z2532 121),Z3527⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,⟨Z924,(R Z4149 u120 120),Z924,Z924⟩,(R u108 Z1852 108),Z2771⟩,⟨⟨(R u65 Z427 65),Z3936,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1126 u94 94),Z2135,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z572 u44 44),Z4007,(R Z572 u44 44),(R Z572 u44 44)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2348,Z3337⟩,⟨⟨Z790,(R Z4076 u60 60),Z790,Z790⟩,(R u63 Z1569 63),(R Z2591 u122 122),Z3579⟩⟩,⟨⟨⟨Z191,Z3873,Z191,Z191⟩,Z971,Z1905,(R u63 Z2808 63)⟩,⟨⟨Z460,Z3954,Z460,Z460⟩,(R u71 Z1165 71),(R Z2195 u44 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z631,Z4024,Z631,Z631⟩,(R Z1391 u92 92),Z2377,Z3408⟩,⟨⟨(R u65 Z843 65),Z4094,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1653 u92 92) u94 94),Z2647,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4117,Z882,Z882⟩,Z1729,Z2693⟩,⟨⟨(R u71 Z327 71),Z3905,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z491,(R Z3976 u120 120),Z491,Z491⟩,Z1235,(R u108 Z2266 108),(R u63 Z3226 63)⟩,⟨⟨(R u7 Z720 7),Z4045,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1494 u94 94),(R Z2485 u128 128),Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z4135,Z908,Z908⟩,Z1813,Z2753⟩,⟨⟨(R u71 Z366 71),Z3924,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1082,(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨Z535,Z3993,Z535,Z535⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3319⟩,⟨⟨Z759,Z4063,Z759,Z759⟩,Z1513,Z2548,Z3534⟩⟩,⟨⟨⟨Z159,Z3830,Z159,Z159⟩,⟨Z938,(R Z4154 u120 120),Z938,Z938⟩,(R u37 Z1880 37),Z2784⟩,⟨⟨Z441,Z3942,Z441,Z441⟩,(R u7 Z1135 7),(R Z2141 u44 44),(R u121 Z3027 121)⟩,⟨⟨(R u108 Z581 108),Z4011,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1341,Z2359,Z3352⟩,⟨⟨Z798,Z4081,Z798,Z798⟩,Z1581,Z2615,Z3596⟩⟩,⟨⟨⟨Z267,Z3879,Z267,Z267⟩,Z994,(R u37 Z1911 37),(R u63 Z2817 63)⟩,⟨⟨Z470,Z3958,Z470,Z470⟩,(R u71 Z1172 71),Z2222,(R u121 Z3136 121)⟩,⟨⟨(R Z651 u69 69),Z4028,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1396,(R u63 Z2388 63),Z3427⟩,⟨⟨(R u65 Z856 65),(R Z4098 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1657 u92 92) u128 128),Z2653,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z4121,Z892,Z892⟩,Z1750,Z2700⟩,⟨⟨(R u71 Z332 71),Z3910,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z496,Z3981,Z496,Z496⟩,(R u57 Z1245 57),(R u108 Z2270 108),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z728,Z4050,Z728,Z728⟩,(R Z1498 u94 94),(R u57 Z2497 57),Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z912,Z4140,Z912,Z912⟩,Z1819,Z2760⟩,⟨⟨Z387,Z3928,Z387,Z387⟩,Z1102,(R u57 Z2080 57),(R u57 Z2952 57)⟩,⟨⟨Z545,Z3997,Z545,Z545⟩,Z1309,Z2333,Z3324⟩,⟨⟨Z770,Z4068,Z770,Z770⟩,Z1519,Z2564,Z3566⟩⟩,⟨⟨⟨Z164,Z3837,Z164,Z164⟩,⟨Z948,(R Z4159 u60 60),Z948,Z948⟩,(R u101 Z1891 101),Z2797⟩,⟨⟨Z451,Z3946,Z451,Z451⟩,(R u7 Z1143 7),(R u108 Z2154 108),(R u121 Z3040 121)⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,Z1364,Z2367,Z3384⟩,⟨⟨Z804,Z4086,Z804,Z804⟩,Z1590,Z2624,Z3644⟩⟩,⟨⟨⟨Z288,Z3883,Z288,Z288⟩,Z999,(R u101 Z1933 101),Z2862⟩,⟨⟨Z477,Z3963,Z477,Z477⟩,Z1183,(R u108 Z2253 108),(R u121 Z3150 121)⟩,⟨⟨Z675,Z4032,Z675,Z675⟩,Z1405,(R u63 Z2401 63),Z3434⟩,⟨⟨Z866,Z4104,Z866,Z866⟩,(R u37 (R u1 Z1677 1) 37),Z2660,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R Z4125 u120 120),Z899,Z899⟩,Z1760,(R u37 Z2714 37)⟩,⟨⟨(R u7 Z339 7),Z3916,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1054,Z2028,(R u121 Z2935 121)⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,(R u57 Z1253 57),(R u37 Z2278 37),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R u71 Z740 71),Z4055,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1505,(R u121 Z2519 121),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z4144 u60 60),Z917,Z917⟩,(R Z1839 u44 44),Z2766⟩,⟨⟨(R u65 Z415 65),(R Z3932 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1114,(R u121 Z2106 121),(R u57 Z2956 57)⟩,⟨⟨(R Z568 u44 44),Z4002,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1313,Z2342,Z3330⟩,⟨⟨Z779,Z4072,Z779,Z779⟩,Z1564,Z2571,Z3572⟩⟩,⟨⟨⟨Z184,Z3854,Z184,Z184⟩,⟨Z964,(R Z4165 u60 60),Z964,Z964⟩,(R u101 Z1898 101),(R Z2802 u120 120)⟩,⟨⟨Z456,Z3950,Z456,Z456⟩,Z1151,Z2170,Z3105⟩,⟨⟨Z612,Z4020,Z612,Z612⟩,Z1379,Z2372,Z3390⟩,⟨⟨(R u1 Z814 1),Z4090,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1605 u127 127),Z2643,Z3651⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3896,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1012,(R u101 Z1938 101),Z2882⟩,⟨⟨Z482,Z3968,Z482,Z482⟩,Z1198,(R u108 Z2257 108),Z3192⟩,⟨⟨Z691,Z4037,Z691,Z691⟩,Z1447,(R Z2434 u127 127),Z3445⟩,⟨⟨Z873,Z4108,Z873,Z873⟩,(R u101 (R u65 Z1703 65) 101),Z2676,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,Z4114,Z879,Z879⟩,Z1726,Z2687⟩,⟨⟨(R u71 Z320 71),Z3902,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2918 57)⟩,⟨⟨Z487,Z3973,Z487,Z487⟩,Z1222,(R u108 Z2263 108),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z704 u94 94),Z4042,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1484,Z2465,Z3469⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z905,Z4132,Z905,Z905⟩,Z1787,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z362 71),Z3921,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),Z2052,(R u121 Z2940 121)⟩,⟨⟨Z522,Z3990,Z522,Z522⟩,(R u121 Z1271 121),(R u101 Z2310 101),(R u64 Z3284 64)⟩,⟨⟨(R u71 Z749 71),Z4060,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1510,Z2537,Z3528⟩⟩,⟨⟨⟨Z156,Z3826,Z156,Z156⟩,⟨Z926,(R Z4150 u60 60),Z926,Z926⟩,(R u108 Z1859 108),Z2772⟩,⟨⟨(R u65 Z431 65),Z3939,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1127 u94 94),(R Z2138 u44 44),(R u57 Z3013 57)⟩,⟨⟨Z573,Z4008,Z573,Z573⟩,(R (R Z1338 u92 92) u122 122),Z2351,Z3338⟩,⟨⟨Z794,Z4077,Z794,Z794⟩,(R u63 Z1571 63),(R Z2592 u122 122),Z3589⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,Z973,(R u37 Z1906 37),Z2810⟩,⟨⟨Z462,Z3955,Z462,Z462⟩,(R u71 Z1167 71),(R u108 Z2198 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z635,Z4025,Z635,Z635⟩,(R Z1392 u92 92),Z2382,Z3410⟩,⟨⟨(R u65 Z845 65),(R Z4095 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2648,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4118,Z883,Z883⟩,Z1731,(R Z2696 u120 120)⟩,⟨⟨(R u71 Z328 71),Z3906,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z492,(R Z3977 u60 60),Z492,Z492⟩,(R u57 Z1239 57),(R u108 Z2267 108),(R u63 Z3227 63)⟩,⟨⟨(R u7 Z722 7),(R Z4046 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1495 u94 94),Z2488,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R Z4136 u120 120),Z909,Z909⟩,Z1814,Z2754⟩,⟨⟨(R u71 Z368 71),Z3925,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1091,(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨Z538,Z3994,Z538,Z538⟩,(R u121 Z1279 121),Z2325,Z3321⟩,⟨⟨Z762,Z4065,Z762,Z762⟩,Z1514,Z2560,Z3543⟩⟩,⟨⟨⟨Z160,Z3832,Z160,Z160⟩,⟨Z940,(R Z4155 u60 60),Z940,Z940⟩,(R u37 (R Z1888 u5 5) 37),Z2786⟩,⟨⟨Z443,Z3943,Z443,Z443⟩,(R u7 Z1137 7),Z2142,(R u121 Z3028 121)⟩,⟨⟨Z583,Z4012,Z583,Z583⟩,Z1353,Z2361,Z3353⟩,⟨⟨Z800,Z4083,Z800,Z800⟩,Z1582,Z2616,Z3613⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3880,(R Z269 u5 5),(R Z269 u5 5)⟩,Z995,(R u37 Z1912 37),(R u63 Z2824 63)⟩,⟨⟨Z472,Z3960,Z472,Z472⟩,(R u71 Z1174 71),(R u108 Z2250 108),(R u121 Z3137 121)⟩,⟨⟨Z652,Z4029,Z652,Z652⟩,Z1397,Z2389,Z3430⟩,⟨⟨Z859,Z4099,Z859,Z859⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2654,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4122,Z894,Z894⟩,Z1753,(R u37 Z2703 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3913,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1050,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z497,Z3982,Z497,Z497⟩,(R u57 Z1248 57),(R u108 Z2271 108),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u71 Z733 71),Z4052,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1501,(R u57 Z2499 57),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z4141,Z913,Z913⟩,Z1822,Z2762⟩,⟨⟨(R u1 Z389 1),Z3929,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1103,(R u57 Z2083 57),(R u57 Z2953 57)⟩,⟨⟨Z546,Z3999,Z546,Z546⟩,Z1310,Z2335,Z3325⟩,⟨⟨Z771,Z4069,Z771,Z771⟩,Z1553,Z2565,Z3568⟩⟩,⟨⟨⟨Z179,Z3839,Z179,Z179⟩,⟨Z952,Z4160,Z952,Z952⟩,(R u101 Z1892 101),Z2798⟩,⟨⟨Z452,Z3947,Z452,Z452⟩,(R u7 Z1146 7),(R u108 Z2156 108),(R u121 Z3041 121)⟩,⟨⟨Z602,Z4017,Z602,Z602⟩,Z1365,Z2369,Z3385⟩,⟨⟨Z806,Z4087,Z806,Z806⟩,Z1591,Z2629,Z3645⟩⟩,⟨⟨⟨Z293,Z3884,Z293,Z293⟩,Z1000,(R u101 Z1934 101),(R u64 Z2873 64)⟩,⟨⟨Z478,Z3964,Z478,Z478⟩,Z1193,(R u108 Z2254 108),Z3158⟩,⟨⟨Z678,Z4034,Z678,Z678⟩,Z1406,Z2404,Z3436⟩,⟨⟨Z868,Z4105,Z868,Z868⟩,(R u37 (R u1 Z1678 1) 37),Z2663,Z3689⟩⟩⟩,⟨⟨⟨⟨Z61,Z3775,Z61,Z61⟩,⟨Z901,(R Z4126 u60 60),Z901,Z901⟩,Z1761,Z2722⟩,⟨⟨(R u7 Z340 7),Z3917,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1056,Z2029,(R u121 Z2936 121)⟩,⟨⟨Z505,Z3986,Z505,Z505⟩,(R u57 Z1254 57),(R u37 Z2285 37),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R u71 Z742 71),Z4056,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1506,(R u121 Z2523 121),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3809,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z4145,Z919,Z919⟩,(R Z1842 u44 44),Z2768⟩,⟨⟨(R u65 Z418 65),(R Z3933 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1121,Z2112,Z2999⟩,⟨⟨(R Z569 u44 44),Z4004,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1314,Z2344,Z3333⟩,⟨⟨Z782,Z4073,Z782,Z782⟩,Z1565,Z2580,Z3574⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,Z966,(R u101 Z1899 101),(R Z2805 u120 120)⟩,⟨⟨Z457,Z3951,Z457,Z457⟩,(R u71 Z1158 71),(R Z2191 u44 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z618,Z4021,Z618,Z618⟩,(R Z1388 u92 92),Z2373,Z3394⟩,⟨⟨(R u1 Z823 1),Z4091,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1606,Z2644,Z3652⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3897,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1017 u92 92),(R u101 Z1939 101),(R u57 Z2914 57)⟩,⟨⟨Z483,Z3969,Z483,Z483⟩,Z1200,(R u108 Z2259 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z699 u94 94),Z4038,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1461,Z2435,Z3451⟩,⟨⟨Z875,Z4109,Z875,Z875⟩,(R u101 (R u65 Z1704 65) 101),Z2677,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z4115,Z880,Z880⟩,Z1727,Z2688⟩,⟨⟨(R u71 Z321 71),Z3903,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z488,Z3974,Z488,Z488⟩,Z1225,(R u108 Z2264 108),(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨(R u7 Z710 7),Z4043,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1487,(R u108 Z2472 108),Z3472⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,Z4133,Z906,Z906⟩,Z1788,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z363 71),Z3922,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1076,(R Z2058 u120 120),(R u121 Z2941 121)⟩,⟨⟨Z525,Z3991,Z525,Z525⟩,(R u121 Z1274 121),(R u101 Z2311 101),Z3317⟩,⟨⟨(R u71 Z751 71),(R Z4061 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1511,Z2541,Z3530⟩⟩,⟨⟨⟨Z157,Z3827,Z157,Z157⟩,⟨Z932,Z4151,Z932,Z932⟩,(R u37 Z1873 37),Z2773⟩,⟨⟨Z436,Z3940,Z436,Z436⟩,(R Z1128 u94 94),(R Z2139 u44 44),(R u57 Z3014 57)⟩,⟨⟨(R u108 Z576 108),Z4009,(R u108 Z576 108),(R u108 Z576 108)⟩,(R (R Z1339 u94 94) u122 122),Z2353,Z3339⟩,⟨⟨Z795,Z4079,Z795,Z795⟩,(R u63 Z1572 63),Z2594,Z3591⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,Z992,(R u37 Z1909 37),(R u63 Z2811 63)⟩,⟨⟨Z467,(R Z3956 u120 120),Z467,Z467⟩,(R u71 Z1169 71),(R u108 Z2200 108),(R u57 Z3123 57)⟩,⟨⟨Z644,Z4026,Z644,Z644⟩,Z1393,Z2383,Z3412⟩,⟨⟨(R u65 Z847 65),(R Z4096 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2650,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4119,Z884,Z884⟩,Z1732,(R Z2698 u120 120)⟩,⟨⟨(R u71 Z330 71),Z3908,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1041,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z493,Z3978,Z493,Z493⟩,(R u57 Z1242 57),(R u108 Z2268 108),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z723 7),(R Z4047 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1496 u94 94),(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,(R Z4137 u60 60),Z910,Z910⟩,Z1817,Z2757⟩,⟨⟨(R u71 Z370 71),Z3926,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1098,(R u57 Z2074 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z540,(R Z3995 u120 120),Z540,Z540⟩,(R u121 Z1280 121),Z2329,Z3322⟩,⟨⟨Z764,Z4066,Z764,Z764⟩,Z1517,Z2562,Z3563⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨Z943,Z4156,Z943,Z943⟩,(R u101 Z1889 101),Z2788⟩,⟨⟨Z444,Z3944,Z444,Z444⟩,(R u7 Z1139 7),(R Z2143 u44 44),(R u121 Z3029 121)⟩,⟨⟨(R u108 Z585 108),(R Z4013 u120 120),(R u108 Z585 108),(R u108 Z585 108)⟩,Z1362,Z2365,Z3372⟩,⟨⟨Z801,Z4084,Z801,Z801⟩,Z1584,Z2618,Z3616⟩⟩,⟨⟨⟨Z284,Z3881,Z284,Z284⟩,Z996,(R u37 Z1913 37),Z2829⟩,⟨⟨Z473,Z3961,Z473,Z473⟩,(R u71 Z1175 71),(R u108 Z2251 108),(R u121 Z3138 121)⟩,⟨⟨Z667,(R Z4030 u120 120),Z667,Z667⟩,Z1400,(R u63 Z2394 63),Z3432⟩,⟨⟨Z864,Z4100,Z864,Z864⟩,(R u37 (R u1 Z1666 1) 37),Z2657,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z895,Z4123,Z895,Z895⟩,Z1755,(R u37 Z2710 37)⟩,⟨⟨Z334,Z3914,Z334,Z334⟩,Z1051,Z2022,(R u57 Z2928 57)⟩,⟨⟨Z499,Z3983,Z499,Z499⟩,(R u57 Z1250 57),(R u108 Z2274 108),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u71 Z736 71),Z4053,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1502,(R u57 Z2503 57),Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z914,Z4142,Z914,Z914⟩,Z1825,Z2764⟩,⟨⟨(R u1 Z398 1),Z3930,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1106,(R u121 Z2093 121),(R u57 Z2954 57)⟩,⟨⟨Z548,Z4000,Z548,Z548⟩,Z1311,Z2336,Z3327⟩,⟨⟨Z775,Z4070,Z775,Z775⟩,(R u63 Z1557 63),Z2566,Z3569⟩⟩,⟨⟨⟨Z181,Z3840,Z181,Z181⟩,⟨Z958,(R (R Z4162 u60 60) u120 120),Z958,Z958⟩,(R u101 Z1895 101),Z2799⟩,⟨⟨Z453,Z3948,Z453,Z453⟩,(R u7 Z1148 7),(R u108 Z2158 108),(R u108 Z3086 108)⟩,⟨⟨Z605,Z4018,Z605,Z605⟩,Z1366,Z2370,Z3386⟩,⟨⟨Z809,Z4088,Z809,Z809⟩,(R Z1603 u127 127),Z2641,Z3647⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3885,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1003,(R u101 Z1936 101),Z2875⟩,⟨⟨Z479,Z3965,Z479,Z479⟩,Z1194,(R u108 Z2255 108),Z3167⟩,⟨⟨Z679,Z4035,Z679,Z679⟩,Z1408,Z2409,Z3437⟩,⟨⟨Z869,Z4106,Z869,Z869⟩,(R u101 (R u65 Z1692 65) 101),Z2666,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z902,(R Z4127 u60 60),Z902,Z902⟩,Z1762,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z341 7),Z3918,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1067,Z2030,(R u121 Z2937 121)⟩,⟨⟨Z509,Z3987,Z509,Z509⟩,(R u121 Z1265 121),Z2299,(R u64 Z3278 64)⟩,⟨⟨(R u71 Z745 71),Z4057,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1507,(R u121 Z2525 121),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3811,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z4147,Z921,Z921⟩,(R Z1843 u44 44),Z2769⟩,⟨⟨(R u65 Z422 65),(R Z3934 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1123 u94 94),Z2117,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z570 u44 44),Z4005,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1322,Z2345,Z3334⟩,⟨⟨Z785,Z4074,Z785,Z785⟩,(R u63 Z1566 63),(R Z2588 u122 122),Z3577⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,Z969,(R u101 Z1901 101),Z2806⟩,⟨⟨Z458,Z3952,Z458,Z458⟩,(R u71 Z1161 71),(R Z2193 u44 44),(R u57 Z3112 57)⟩,⟨⟨(R Z621 u5 5),Z4022,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1389 u92 92),Z2374,Z3399⟩,⟨⟨Z833,Z4092,Z833,Z833⟩,(R u64 Z1626 64),Z2645,Z3653⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3898,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1018 u92 92),(R u101 Z1940 101),(R u57 Z2915 57)⟩,⟨⟨Z484,Z3970,Z484,Z484⟩,Z1210,(R u108 Z2260 108),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z700,Z4039,Z700,Z700⟩,Z1469,(R u64 Z2438 64),Z3456⟩,⟨⟨Z876,(R Z4110 u120 120),Z876,Z876⟩,Z1712,Z2681,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
