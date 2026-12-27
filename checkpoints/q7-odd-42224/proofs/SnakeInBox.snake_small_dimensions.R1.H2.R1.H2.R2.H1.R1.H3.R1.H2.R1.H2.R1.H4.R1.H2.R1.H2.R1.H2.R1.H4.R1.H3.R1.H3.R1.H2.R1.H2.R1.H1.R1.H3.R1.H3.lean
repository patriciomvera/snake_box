import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2486094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117660227125306) (lf 155653) (lf 155653)) (lf 8120705079) (lf 123710025195735) (lf 14020102025499227553884)) (node (node (lf 14228357272) (lf 136353804124246) (lf 14228357272) (lf 14228357272)) (lf 1630403) (lf 108203214782563847118798918) (lf 3359011)) (node (lf 123705863954589) (lf 62128917192781) (lf 139104396091565) (lf 3211631)) (node (lf 1417357) (lf 123709622509781) (lf 2056419) (lf 85772107743256))) (node (node (node (lf 10268844169) (lf 131954281152576) (lf 10268844169) (lf 10268844169)) (lf 16980123821) (lf 53332287299617) (lf 115457101795695841518534718)) (node (node (lf 10805780631) (lf 138553901154406) (lf 10805780631) (lf 10805780631)) (lf 15503909063) (lf 66527500755045) (lf 3375425)) (node (lf 1335331) (lf 5704933395) (lf 140203907735727) (lf 3449251)) (node (lf 8781505959783715651750) (lf 16711950553) (lf 958565) (lf 139648178307096))) (node (node (node (lf 1302663) (lf 16912449603) (lf 1302663) (lf 1302663)) (lf 106115691405495) (lf 8302034753247350751392) (lf 70927023743041)) (node (lf 1279072873855819802) (lf 1695949) (lf 16712016101) (lf 3342673)) (node (lf 12282290339) (lf 12544308438262711230532) (lf 111225898279994892218925104) (lf 3441023)) (node (lf 12953460881) (lf 1810525) (lf 7986798647) (lf 102266124582956))) (node (node (node (lf 14027202705) (lf 16912449615) (lf 14027202705) (lf 14027202705)) (lf 7084410014100092207262) (lf 59930430971973) (lf 3350935)) (node (lf 14966595743) (lf 14832771277) (lf 9224444023324234498218) (lf 3408225)) (node (lf 1908913) (lf 999917878962176198) (lf 958515) (lf 14227767303)) (node (lf 1499191) (lf 123709890863261) (lf 8523833451) (lf 12214460470)))) (node (node (node (node (lf 1335443) (lf 131953878499386) (lf 1335443) (lf 1335443)) (lf 991257) (lf 123710025162911) (lf 16980599021)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 55531042086981) (lf 108203214782563297027211302) (lf 3178801)) (node (lf 88521223381137) (lf 12396716465226540220432) (lf 8855504637150434525356) (lf 3408241)) (node (lf 1433647) (lf 15101272279) (lf 1859763) (lf 105563317338136))) (node (node (node (lf 24740957888517) (lf 1597519) (lf 24740957888517) (lf 24740957888517)) (lf 138551351525548) (lf 106390194929471084095471648) (lf 140204511707326)) (node (node (lf 119307280507017) (lf 139654083887216) (lf 119307280507017) (lf 119307280507017)) (lf 14564253833) (lf 136904835916005) (lf 3547567)) (node (lf 1466531) (lf 14698586323) (lf 140203773452463) (lf 3187075)) (node (lf 62126769446957) (lf 9150593986187843240088) (lf 16712114389) (lf 13087506460))) (node (node (node (lf 1695919) (lf 14228774996) (lf 1695919) (lf 1695919)) (lf 106115691372719) (lf 1013430876934635680) (lf 70926889590849)) (node (lf 1319069) (lf 1794255) (lf 16712081641) (lf 3424597)) (node (lf 15503646887) (lf 14832804037) (lf 132507192074417) (lf 10200743943)) (node (lf 8855301943827497320592) (lf 68725987057749) (lf 8658034777) (lf 116559775957036))) (node (node (node (lf 1269907) (lf 117661971955796) (lf 1269907) (lf 1269907)) (lf 4362592305) (lf 13134604257418382426180) (lf 3514795)) (node (lf 12819095703) (lf 13758931085) (lf 62129722662957) (lf 3375461)) (node (lf 32438747504683) (lf 999917328870719638) (lf 974899) (lf 15033171975)) (node (lf 105015642841239) (lf 139103053652125) (lf 8255135803) (lf 123157516910646)))) (node (node (node (node (lf 4630618117) (lf 13087801408) (lf 4630618117) (lf 4630618117)) (lf 9224227823600260169882) (lf 140202699579551) (lf 1139548161054703836)) (node (node (lf 100615985488019) (lf 139653010145376) (lf 100615985488019) (lf 100615985488019)) (lf 14295867589) (lf 131407143297191) (lf 3391797)) (node (lf 123705863938193) (lf 123709085556881) (lf 69826572574823) (lf 3359091)) (node (lf 12819243183) (lf 14564384921) (lf 8389599349) (lf 116558433779736))) (node (node (node (lf 112711552868493) (lf 15033983072) (lf 112711552868493) (lf 112711552868493)) (lf 1564735) (lf 123710025212113) (lf 70927023841401)) (node (lf 32437539397651) (lf 1044953874766020804) (lf 16175145191) (lf 3293511)) (node (lf 15235080355) (lf 14698569875) (lf 9372022478413690945710) (lf 3416479)) (node (lf 132503030849709) (lf 14967087323) (lf 8523817079) (lf 123155772080156))) (node (node (node (lf 5436088337) (lf 15034081376) (lf 5436088337) (lf 5436088337)) (lf 140200686117023) (lf 6778806307) (lf 70926621089889)) (node (lf 4228128799) (lf 1925339) (lf 7449960547) (lf 3408215)) (node (lf 127005875364007) (lf 103367511432038939215151174) (lf 8892402629997261095088) (lf 12214255623)) (node (lf 3959840803) (lf 123709890978005) (lf 16712106216) (lf 131952938975276))) (node (node (node (lf 14161240211) (lf 131955623329876) (lf 14161240211) (lf 14161240211)) (lf 12953575601) (lf 15906709733) (lf 3211535)) (node (lf 1318945) (lf 647239) (lf 139104396091627) (lf 3506533)) (node (lf 58827831894059) (lf 48934106603545) (lf 811091) (lf 15436144742)) (node (lf 104465887019174) (lf 9298154428528259072156) (lf 16980598971) (lf 136351656640566)))) (node (node (node (node (lf 1122439) (lf 117660629778496) (lf 1122439) (lf 1122439)) (lf 12550774941) (lf 9371950412022486253726) (lf 115457138711704186634747966)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1026937276964839618) (lf 1071984270166769830) (lf 3522869)) (node (lf 123708011454617) (lf 132506252353681) (lf 132507192090855) (lf 3252619)) (node (lf 16040452267) (lf 123709622493337) (lf 8389566565) (lf 126454038577176))) (node (node (node (lf 9961593105864873607174) (lf 16107044931) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 69823216705583) (lf 123709890961569) (lf 70927023808625)) (node (lf 102815008776339) (lf 1044953874766020744) (lf 1908967) (lf 3244363)) (node (lf 15302230178) (lf 12544200349672429731908) (lf 111225898279995991999184976) (lf 3539325)) (node (lf 12953460909) (lf 14967070931) (lf 8523800679) (lf 136349911810076))) (node (node (node (lf 11879456905) (lf 16107044943) (lf 11879456905) (lf 11879456905)) (lf 140200551866543) (lf 15772475619) (lf 3195139)) (node (lf 6375858207) (lf 7315497029) (lf 15906726059) (lf 3359067)) (node (lf 1908903) (lf 122610110881943) (lf 974965) (lf 12886007872)) (node (lf 12550824099) (lf 139103053766813) (lf 136905574121688) (lf 102266795671606))) (node (node (node (lf 14295474329) (lf 123159664394326) (lf 14295474329) (lf 14295474329)) (lf 581699) (lf 1892455) (lf 3195163)) (node (lf 53330676293661) (lf 1695943) (lf 139104396091621) (lf 3424615)) (node (lf 1417261) (lf 66526963769429) (lf 2056437) (lf 16644104312)) (node (lf 855784546461073558) (lf 69825498701915) (lf 2072701) (lf 13087752250))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8120623129) (lf 140202833862875) (lf 14020088513050675347548)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 1728707) (lf 108203214782563847118798886) (lf 3162407)) (node (lf 106113677910169) (lf 53331750395921) (lf 132507057627309) (lf 3285391)) (node (lf 1941677) (lf 14564384981) (lf 2056403) (lf 94568200896536))) (node (node (node (lf 10268844169) (lf 136352327729216) (lf 10268844169) (lf 10268844169)) (lf 16980123805) (lf 106390194929471084095537232) (lf 140204578693311)) (node (node (lf 10268893321) (lf 139653412798566) (lf 10268893321) (lf 10268893321)) (lf 8486466157489704943750) (lf 66528037642343) (lf 3408193)) (node (lf 10699552943005631823907) (lf 6107619411) (lf 140203773485287) (lf 3473785)) (node (lf 1450033) (lf 15101272217) (lf 958549) (lf 100066027552796))) (node (node (node (lf 1433735) (lf 16913031292) (lf 1433735) (lf 1433735)) (lf 106115691405487) (lf 1013431976714764448) (lf 70927023611969)) (node (lf 1279072873855819788) (lf 1679555) (lf 16712016101) (lf 3227987)) (node (lf 15503515811) (lf 14832804051) (lf 132507192107241) (lf 3473791)) (node (lf 16174817457) (lf 53332555817045) (lf 7986667575) (lf 105564659515436))) (node (node (node (lf 7674638256168252833928) (lf 16913129596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9371810785588751483038) (lf 107598678076773038304280644) (lf 3416479)) (node (lf 10671579287) (lf 15906513101) (lf 1941613) (lf 3440993)) (node (lf 15637815433) (lf 999917878962176150) (lf 1007735) (lf 14228185172)) (node (lf 4228309031) (lf 139103322218653) (lf 8523833435) (lf 13893025846)))) (node (node (node (node (lf 1597587) (lf 136351925076026) (lf 1597587) (lf 1597587)) (lf 1531963) (lf 140202833862815) (lf 16980549869)) (node (node (lf 100615985504407) (lf 131956428636256) (lf 100615985504407) (lf 100615985504407)) (lf 46734412128261) (lf 131407277777095) (lf 3211569)) (node (lf 106113677893785) (lf 15101206733) (lf 9298226494919463764140) (lf 3441009)) (node (lf 7449468971) (lf 136904298930391) (lf 1728691) (lf 13087473688))) (node (node (node (lf 42334217805837) (lf 1695939) (lf 42334217805837) (lf 42334217805837)) (lf 138551351525532) (lf 106390194929471083827036192) (lf 140204511576254)) (node (node (lf 10805780617) (lf 138555109113976) (lf 10805780617) (lf 10805780617)) (lf 15637995657) (lf 15638257893) (lf 3178821)) (node (lf 1859747) (lf 14295916691) (lf 9372026984762366017742) (lf 3219847)) (node (lf 11215908654132681342992) (lf 1794139) (lf 16980549861) (lf 13892812828))) (node (node (node (lf 927837191354318982) (lf 14362001487) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115691372703) (lf 1859683) (lf 70926889525345)) (node (lf 1286285) (lf 1925327) (lf 1974505) (lf 3490133)) (node (lf 100617059360931) (lf 9003002018649834406084) (lf 132506789224625) (lf 10201653272)) (node (lf 1466419) (lf 53332555767837) (lf 8121032793) (lf 117659287601196))) (node (node (node (lf 1466515) (lf 123159530176596) (lf 1466515) (lf 1466515)) (lf 4362477601) (lf 13134604257418583777348) (lf 3547567)) (node (lf 14966579351) (lf 15906611405) (lf 68727060930605) (lf 3391845)) (node (lf 32438613270563) (lf 1777753) (lf 1007715) (lf 15033491552)) (node (lf 100617327796375) (lf 9298167940976811344076) (lf 17114833147) (lf 125356540198966)))) (node (node (node (node (lf 188423) (lf 12885549120) (lf 188423) (lf 188423)) (lf 12953542829) (lf 9371954918371161194702) (lf 2089087)) (node (node (lf 118209782145171) (lf 126459138850916) (lf 118209782145171) (lf 118209782145171)) (lf 15369609413) (lf 1071984270166999238) (lf 3424565)) (node (lf 123708011454621) (lf 16175079633) (lf 62129856897071) (lf 3391859)) (node (lf 16040468655) (lf 136903762043033) (lf 8121131109) (lf 117657945423896))) (node (node (node (lf 112161730035853) (lf 15302418532) (lf 112161730035853) (lf 112161730035853)) (lf 69823350956091) (lf 123710025212065) (lf 70927023841393)) (node (lf 50031738724379) (lf 972891882010476680) (lf 16175145191) (lf 3342663)) (node (lf 1417379) (lf 8043744303020015894674) (lf 1974385) (lf 3441021)) (node (lf 12953460911) (lf 14832853203) (lf 8121147495) (lf 125354795368476))) (node (node (node (lf 5436219409) (lf 15301640271) (lf 5436219409) (lf 5436219409)) (lf 105015911309487) (lf 6913024035) (lf 70926621089857)) (node (lf 6375612447) (lf 1053962173398220994) (lf 16040960235) (lf 3424599)) (node (lf 8486322024707295297670) (lf 103367511432038939215151126) (lf 1085498367919390896) (lf 12214919222)) (node (lf 12550856883) (lf 139103322218715) (lf 16712106200) (lf 136350985551916))) (node (node (node (lf 10537345171) (lf 136353669906516) (lf 10537345171) (lf 10537345171)) (lf 12953575585) (lf 15906676933) (lf 3244303)) (node (lf 53328528793629) (lf 778319) (lf 132507057873069) (lf 3539301)) (node (lf 58827831861283) (lf 66526963769431) (lf 811059) (lf 16107044871)) (node (lf 104465887019158) (lf 9298167940976408625308) (lf 17114816747) (lf 138550679928886)))) (node (node (node (node (lf 1237127) (lf 123158187999296) (lf 1237127) (lf 1237127)) (lf 16980074669) (lf 1843297) (lf 115457138711704186634616894)) (node (node (lf 7896026205551422750854) (lf 139653278580836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1630279) (lf 1071983720075411622) (lf 3359035)) (node (lf 123708011454609) (lf 1728595) (lf 140203907735787) (lf 3375481)) (node (lf 12819226791) (lf 16711885013) (lf 8389566549) (lf 131951596797976))) (node (node (node (lf 1187975) (lf 16107724912) (lf 1187975) (lf 1187975)) (lf 69823216705567) (lf 123709890896033) (lf 70927023808609)) (node (lf 837756402579759250) (lf 1044953874766004360) (lf 136905372803301) (lf 3342667)) (node (lf 1368103) (lf 12544308438262711230546) (lf 111225898279995991999184944) (lf 3359103)) (node (lf 11879686289) (lf 14967070875) (lf 8523800663) (lf 138548935098396))) (node (node (node (lf 14026940553) (lf 16107823216) (lf 14026940553) (lf 14026940553)) (lf 140200551866527) (lf 15504007331) (lf 3227907)) (node (lf 10805829787) (lf 5167947789) (lf 16040943843) (lf 3318163)) (node (lf 11879637129) (lf 119311441649815) (lf 1007733) (lf 1597575)) (node (lf 12550824083) (lf 123709890928845) (lf 2056315) (lf 105565330604086))) (node (node (node (lf 10470228114) (lf 125358687682646) (lf 10470228114) (lf 10470228114)) (lf 680003) (lf 61029942616163) (lf 3490077)) (node (lf 87045020344130017658339344) (lf 1827023) (lf 132507057823949) (lf 3457383)) (node (lf 59926672416781) (lf 53332287332377) (lf 2007267) (lf 16912449543)) (node (lf 532535) (lf 69825498701911) (lf 114852675792889672658419804) (lf 12482895930))))) (node (node (node (node (node (lf 1204359) (lf 125356808634426) (lf 1204359) (lf 1204359)) (lf 532505) (lf 123710025195679) (lf 14020102025498824900700)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 1859779) (lf 108203214755541699262988326) (lf 3309863)) (node (lf 123705863954585) (lf 62128917192721) (lf 139104127590605) (lf 3342703)) (node (lf 15906218125) (lf 136903762043093) (lf 2056371) (lf 100065759117336))) (node (node (node (lf 1187977) (lf 138551351017536) (lf 1187977) (lf 1187977)) (lf 16979959965) (lf 106389051217826615441096736) (lf 140203773386943)) (node (node (lf 14563877015) (lf 136355548954736) (lf 14563877015) (lf 14563877015)) (lf 15638077639) (lf 66528037642341) (lf 3440961)) (node (lf 1368227) (lf 102157552558725185994768402) (lf 131407411994799) (lf 3506553)) (node (lf 62125695688749) (lf 136904298930329) (lf 16980582645) (lf 102265050841116))) (node (node (node (lf 1433759) (lf 17047249022) (lf 1433759) (lf 1433759)) (lf 106115691405471) (lf 1013431976714698912) (lf 70926889590897)) (node (lf 1286299) (lf 1794253) (lf 1908965) (lf 3375445)) (node (lf 12282355879) (lf 14295916741) (lf 132507192107217) (lf 3506559)) (node (lf 16174686353) (lf 68725718605909) (lf 2039929) (lf 11543371820))) (node (node (node (lf 1204243) (lf 17046683727) (lf 1204243) (lf 1204243)) (lf 9371806279240076607646) (lf 13134604257418583777378) (lf 3449251)) (node (lf 12819095707) (lf 14832738501) (lf 62129722712165) (lf 3490145)) (node (lf 127555161342088) (lf 972895731106496662) (lf 974947) (lf 14362001415)) (node (lf 4228309015) (lf 139103053717709) (lf 8523833403) (lf 116560447045686)))) (node (node (node (node (lf 1597603) (lf 138550948364346) (lf 1597603) (lf 1597603)) (lf 11585104751532957909034) (lf 140202699612375) (lf 16980549853)) (node (node (lf 118208171548823) (lf 136354475212896) (lf 118208171548823) (lf 118208171548823)) (lf 55531042021381) (lf 128108608413863) (lf 3309873)) (node (lf 123705863938201) (lf 16174948557) (lf 1957999) (lf 3457393)) (node (lf 4228243495) (lf 123709622509721) (lf 1126034062429536434) (lf 10201194520))) (node (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 138550948757660) (lf 106390194929469984315408416) (lf 140203706269886)) (node (node (lf 972865490711134344) (lf 139654620758136) (lf 972865490711134344) (lf 972865490711134344)) (lf 15638077637) (lf 15638257893) (lf 3211591)) (node (lf 11476983971) (lf 14698602707) (lf 8855513644349823500462) (lf 3375485)) (node (lf 11216124835161333661712) (lf 6376087579) (lf 16980549845) (lf 116558702215196))) (node (node (node (lf 1187857) (lf 14362992726) (lf 1187857) (lf 1187857)) (lf 140200686117047) (lf 6913040483) (lf 70926889525313)) (node (lf 1810589) (lf 1794243) (lf 2040041) (lf 3539285)) (node (lf 127005338427555) (lf 1761367) (lf 1085498367919587536) (lf 10470088732)) (node (lf 450611) (lf 68725987057693) (lf 113643749955258445950943320) (lf 123156845821996))) (node (node (node (lf 1728659) (lf 125358553464916) (lf 1728659) (lf 1728659)) (lf 8657575985) (lf 15906676963) (lf 3195149)) (node (lf 14966841503) (lf 14832738445) (lf 68726792429613) (lf 3424613)) (node (lf 58827831877675) (lf 53332287348821) (lf 1007699) (lf 15301927012)) (node (lf 105015642742935) (lf 8265136760400524181660) (lf 16980599019) (lf 126456051843126)))) (node (node (node (node (lf 319495) (lf 13893107776) (lf 319495) (lf 319495)) (lf 12953542813) (lf 8265145767599913156766) (lf 69827243663423)) (node (node (lf 118209782210711) (lf 131956697071716) (lf 118209782210711) (lf 118209782210711)) (lf 15369674949) (lf 1071984270166999206) (lf 3473717)) (node (lf 106113677861009) (lf 15101206673) (lf 69826572574767) (lf 3424627)) (node (lf 11745452199) (lf 15101272277) (lf 8121131093) (lf 123155503644696))) (node (node (node (lf 647185) (lf 15435874371) (lf 647185) (lf 647185)) (lf 69823350956087) (lf 123710025179297) (lf 70927023841377)) (node (lf 10404368998033204142098) (lf 1044949476048404616) (lf 16712016103) (lf 3162443)) (node (lf 1876131) (lf 1744981) (lf 62129856946257) (lf 3473789)) (node (lf 16174686383) (lf 16846135515) (lf 8121147479) (lf 126454307012636))) (node (node (node (lf 9731940489) (lf 15302516836) (lf 9731940489) (lf 9731940489)) (lf 105015911309471) (lf 15504023779) (lf 70926084087873)) (node (lf 6375596059) (lf 5436448837) (lf 15906726115) (lf 3490135)) (node (lf 1450151) (lf 103367511405016791359471638) (lf 1085498367650955440) (lf 12483354682)) (node (lf 12282388643) (lf 123709890977949) (lf 136905574121688) (lf 138550008840236))) (node (node (node (lf 14295441555) (lf 138552693194836) (lf 14295441555) (lf 14295441555)) (lf 106115624206496) (lf 16443547845) (lf 3260687)) (node (lf 53328528777241) (lf 909391) (lf 139104127639781) (lf 3359079)) (node (lf 837765199746654370) (lf 53332287348761) (lf 679987) (lf 16107233392)) (node (lf 100617260679318) (lf 1826911) (lf 17114816731) (lf 139650191573046)))) (node (node (node (node (lf 1368199) (lf 125357211287616) (lf 1368199) (lf 1368199)) (lf 16980074653) (lf 53332690018385) (lf 115457138711704186097745982)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 12027664488512300269574) (lf 1908841) (lf 3277119)) (node (lf 8264866511433774596240) (lf 5839167571) (lf 140203907735783) (lf 3408249)) (node (lf 16040452263) (lf 14564368537) (lf 1024117) (lf 136349643374616))) (node (node (node (lf 1302673) (lf 16643981379) (lf 1302673) (lf 1302673)) (lf 69823216672815) (lf 123709622460577) (lf 70927023808577)) (node (lf 981871590655615122) (lf 745549) (lf 16175145189) (lf 3178833)) (node (lf 56628540203047) (lf 12544308436063486623812) (lf 111225898279995991998988336) (lf 3383707)) (node (lf 16174686381) (lf 14698569883) (lf 8523800631) (lf 139648446742556))) (node (node (node (lf 11879587985) (lf 16643981391) (lf 11879587985) (lf 11879587985)) (lf 140200551833775) (lf 15772442787) (lf 3252619)) (node (lf 10805829783) (lf 7315496973) (lf 16846282987) (lf 3342687)) (node (lf 15637815463) (lf 122609976631495) (lf 958563) (lf 1105999)) (node (lf 837769598262853778) (lf 139103322218709) (lf 8523849851) (lf 12214362166))) (node (node (node (lf 14228324498) (lf 126458199326806) (lf 14228324498) (lf 14228324498)) (lf 811075) (lf 61029942616135) (lf 3522845)) (node (lf 88521357631641) (lf 1958095) (lf 132507057823917) (lf 3506535)) (node (lf 1351139265060642858) (lf 66526426865689) (lf 2007251) (lf 16912539772)) (node (lf 450585) (lf 69825498701855) (lf 14020102025499227619436) (lf 13893058618))))) (node (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 991297) (lf 140202833862871) (lf 139105067180253)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 1613893) (lf 108203214782563847118569510) (lf 3522861)) (node (lf 123708011454623) (lf 12396644407632502292496) (lf 139104127393965) (lf 3375473)) (node (lf 15906218125) (lf 119311441764505) (lf 1859795) (lf 102264782405656))) (node (node (node (lf 1253513) (lf 139650862661696) (lf 1253513) (lf 1253513)) (lf 105565599924380) (lf 106390194929471084095537184) (lf 140204511707358)) (node (node (lf 88520954929289) (lf 138554572243056) (lf 88520954929289) (lf 88520954929289)) (lf 14027382921) (lf 132506789404901) (lf 3522881)) (node (lf 1400995) (lf 14430150867) (lf 140203773485231) (lf 3539321)) (node (lf 62126769446959) (lf 16711884953) (lf 16712114405) (lf 105563585773596))) (node (node (node (lf 1695903) (lf 14227767375) (lf 1695903) (lf 1695903)) (lf 140200686117051) (lf 1013431976446263456) (lf 70926889590881)) (node (lf 14832345243) (lf 1925325) (lf 16712081641) (lf 3391829)) (node (lf 15503581351) (lf 14832836821) (lf 132507192107185) (lf 3539327)) (node (lf 132504104607889) (lf 53332555767885) (lf 8121147497) (lf 13892943916))) (node (node (node (lf 1237139) (lf 17047347326) (lf 1237139) (lf 1237139)) (lf 1581121) (lf 13134604255219359170628) (lf 3482023)) (node (lf 14966579355) (lf 15906480325) (lf 68727060930661) (lf 3514795)) (node (lf 1400875) (lf 999917878962077846) (lf 974931) (lf 14362402902)) (node (lf 105015642841255) (lf 139103053717661) (lf 8255266875) (lf 117659958689846)))) (node (node (node (node (lf 106663500726406) (lf 139650460008506) (lf 106663500726406) (lf 106663500726406)) (lf 11585104751532957909018) (lf 122610245099679) (lf 16980484317)) (node (node (lf 118209782161559) (lf 138553498501216) (lf 118209782161559) (lf 118209782161559)) (lf 11953940561512599404548) (lf 131407143526599) (lf 3375413)) (node (lf 106113677893777) (lf 132506252353741) (lf 69826572574827) (lf 3482023)) (node (lf 7449600047) (lf 16711885015) (lf 2007157) (lf 13892780056))) (node (node (node (lf 95118293082253) (lf 14362894422) (lf 95118293082253) (lf 95118293082253)) (lf 138551351410844) (lf 123710025212121) (lf 1148555359906676926)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (lf 14564335753) (lf 136905372803303) (lf 3227975)) (node (lf 12013854883) (lf 14430134419) (lf 9372026984762365821102) (lf 3391869)) (node (lf 11879702701) (lf 104576584825608357357961242) (lf 16443547861) (lf 117658213859356))) (node (node (node (lf 3288473613) (lf 15033172047) (lf 3288473613) (lf 3288473613)) (lf 140200686117039) (lf 7181475939) (lf 70926889394241)) (node (lf 14832345229) (lf 1925315) (lf 1925227) (lf 3359063)) (node (lf 127005875298467) (lf 52232775721031) (lf 1085498367919587504) (lf 11543830572)) (node (lf 483379) (lf 68725718556701) (lf 136905574121688) (lf 126455380754476))) (node (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 11806492703664705503264) (lf 15369789637) (lf 3162383)) (node (lf 8191210140627843104918) (lf 663631) (lf 132507057873125) (lf 3457381)) (node (lf 32438747488291) (lf 66526426882133) (lf 1007667) (lf 15435874311)) (node (lf 855784546461073558) (lf 9298167940976811344028) (lf 16980599003) (lf 131953610063926)))) (node (node (node (node (lf 581639) (lf 116561118134336) (lf 581639) (lf 581639)) (lf 16980123835) (lf 9371954918371161129118) (lf 115457138711704186634747998)) (node (node (lf 6715326495144419672198) (lf 136354743648356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 125908377247941) (lf 1044962122311188646) (lf 3506485)) (node (lf 123705863905425) (lf 16174948497) (lf 110620845065368920025317422) (lf 3539315)) (node (lf 12819226795) (lf 136904298930389) (lf 991349) (lf 125354526933016))) (node (node (node (lf 647215) (lf 15436636262) (lf 647215) (lf 647215)) (lf 69823216705591) (lf 123709890961617) (lf 70927023841345)) (node (lf 10404369013426501148690) (lf 1044953874094915720) (lf 16712016103) (lf 3195211)) (node (lf 1876141) (lf 102762974726248130400632900) (lf 62129856913489) (lf 3506557)) (node (lf 132504104607919) (lf 14832853147) (lf 8121147447) (lf 131951865233436))) (node (node (node (lf 10805715081) (lf 15436734566) (lf 10805715081) (lf 10805715081)) (lf 140200551866551) (lf 15772459235) (lf 3187075)) (node (lf 4228112407) (lf 6241755205) (lf 16846266603) (lf 3539287)) (node (lf 1368201) (lf 103367511432038939215052822) (lf 1085497268139327664) (lf 12885426183)) (node (lf 12282388627) (lf 139103053766869) (lf 16712007896) (lf 139649520484396))) (node (node (node (lf 14295474323) (lf 139652204838996) (lf 14295474323) (lf 14295474323)) (lf 565315) (lf 9003074085041039229124) (lf 3326223)) (node (lf 53328528777233) (lf 1712335) (lf 139104127639725) (lf 3408231)) (node (lf 1053937981860438178) (lf 66526426882073) (lf 111830139851395718072385586) (lf 16643981319)) (node (lf 104465886920854) (lf 53332690034775) (lf 17114816699) (lf 105565599039546)))) (node (node (node (node (lf 1630343) (lf 126456722931776) (lf 1630343) (lf 1630343)) (lf 12953428125) (lf 53332689952801) (lf 115457138711701987074490430)) (node (node (lf 2214797335) (lf 136354877866086) (lf 2214797335) (lf 2214797335)) (lf 12027736546106338197510) (lf 62129454243941) (lf 3350935)) (node (lf 8265006124671624773776) (lf 6107603027) (lf 132507192058031) (lf 3424633)) (node (lf 16040583343) (lf 136903762026649) (lf 7852564565) (lf 138548666662936))) (node (node (node (lf 1433745) (lf 16644595832) (lf 1433745) (lf 1433745)) (lf 96111964126363120197550110) (lf 1013431976714764496) (lf 70927023743073)) (node (lf 1286173) (lf 12175328519692063703106) (lf 16175145189) (lf 3293521)) (node (lf 10846928735012479320070) (lf 12544308438262509879364) (lf 111225898279995991730552880) (lf 3408255)) (node (lf 132504104607917) (lf 9224371956933029675162) (lf 7986798679) (lf 100067101294636))) (node (node (node (lf 14027071633) (lf 16644694136) (lf 14027071633) (lf 14027071633)) (lf 140200551833759) (lf 1876069) (lf 3326211)) (node (lf 12819112095) (lf 14027432133) (lf 16040943787) (lf 3375457)) (node (lf 1450121) (lf 122609976533143) (lf 958547) (lf 1695879)) (node (lf 20670480434) (lf 139103322218701) (lf 8389615675) (lf 13087719478))) (node (node (node (lf 14228357266) (lf 131955757547606) (lf 14228357266) (lf 14228357266)) (lf 1614019) (lf 61029808365639) (lf 3178785)) (node (lf 106113677910173) (lf 1712209) (lf 139104396091597) (lf 3539303)) (node (lf 1450157) (lf 66526963769369) (lf 2007219) (lf 17046757502)) (node (lf 991287) (lf 105784551419033653416149022) (lf 14020102025499227619420) (lf 116560715481146))))))
set_option maxRecDepth 524288 in
private def p2486094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13342e84a43846207c24e3c3a50ba523662d988a28d23023c0f946078bd6181c44285eb10ce1dfc2c281ff0412081c3fa87a1104e023c4bc81f30496012c08a80210cc70e4405646078bd617c4407884510ce271c1b785b50b46073c46c84ff0c0e1414454889b094a077c34886630e3a173432986510412209c4488a490f4123662f5884510ce271c10388271486226c46c849d094a22a41868a478386155a521c5eb108a08243d081ff0fea0c741b785a30efe291c1438a43067923662f585f1101e073c2f6884510ce271c103882704121e841b785b50b4625c42e688d911221944454830d0386292e265855691b32364524c1191489291e2c285810af211dc09a815903ea021c0074a45874627224b8c9710e39237e2f5884510ce271c2f685830af2237a521c5970be217ac4ed880e8d2705040f846678b56160422b88d90c21199634986950cca199c39986ef0c0615ac232496181262582480c105120129060478a3f921e07d251ec08f03e928ee22a82a10956125a51cc5bb0b3617741fd83c90c3626fc2ff4a3788ca15ac2fe498d8b32263251ac58d04220ca407180bc9467169c25d85d0946309d42058a148e071cf4367469d822a070413a46758cea1c0c34e4a2f894a139c2e688c30bf928b614b834a9457146c514c4f10a99289e2008a25865a0d82511c08b0095288608c8448943f1cec39e868e943b06d40254a1b89de286622b8476942f052424b48df91be0a441a54a15838e06dc0254a13862e012a508c319088d283e363872f141b17ec35ac56d0675195e32b86b5057d282e28883fb0c3928262c988d6940f12e41514a058bba17f2501c1cf1403077c47685fc93ff0c741a9461f8276052444f844d0b72120a30ec61f0ac618724fec5e5041927ee2b4856f0c3527e62bc85d493ef06740c9816493eb1ccc4f9c7210d912556043895493e30c6c1b149ef83be27b62b785fe93d7102402549e9833605924f3c29508ed2796288853893c70a841b4467b8d6e0afa334c6690cf527860e781de93bf07fc3f349dd84b2096c02549db839e24124ecc90903bd275e10e882493ab101c31549d3903a1294410424580e62552121c243048927461fd861a939f095c0f949cd828a094c0f749cb899a26a24e4c30b0891271e2f685ef05a5271603c881693870c4c1d184489383186c4dfc91d0e5926f61278251009526ee08580ac937304940b249378c960f2421646f5926e1bd24dbc24103e526d60a081f49367051402549b180e6003a4d7c1b502c926b62d1859d10e926ae03c87b893530e9c2eb4905920a077a0edc1db03b2003a4d3c5a310e526960de85010aad268e12f81f293430b9c1728610933f1484025499d8bd618424cdc5a10b4621b24ccc0090271265e1b785cc932b198c38e85cc932717dc108499185420d924c7c8eb067926362ee84ed0bf9262e2ef85fe93131c3c39a4987828207540fa4985889a1284233498382320e94056498188ce25b64b686ee92ff0934314497d801e25ee13f8281056d0916122804a8bb316942ec4979828a09240fb4977828207540f74975832225ce06f804a92e3198c34881de92df06cc0a2816492db077c333869492d70bdc17c82b88cfb0e9c2ec466b8cd619f24b4c8c10dd5259e0d9804a92cb1c244b1c7310dd5258609a800e92bf0594092813892bb0ae415b82df0531256e1b78959863a0cf24abc3cf0c052556099800e92a70a8424b434187960de41a04951826e1f0a33cc72b0cf1249649286c6929f253c0dc81bd1041253e3e181c30fa1130626085d4905b20b4007494d86260ae24a5c3a7073a21ca4a4c7631092012a4a3c7210dd91fe63fc8755001d25161d181190159250e0e1854e92830e9c1c88880927f070c2aa44a98952173a49ec6171277247436f493981ce02f249bc73d0e0d24d601c82bf0ce21cac35b493381d618aa498c1f103ea03a404c492f89521742496c6e70dc924ae1cf85d49253109c493c72f124b1cc43704923864e0d92490c8e90e11247e48e87068df31c8437c491d8e7a1cea48dc7210e3d246622a84ad0929245e241891591c61c6a037c0e300de025a489c5110a7524461fa8616921f04a40eb800e921b0d4c485c7410da71c8436949098cd61a62483c32706c11c462bb85ff0e221cf4396490591d61a5a481c3cf0bfd240608b804a91ff169c2e848cf849a233a47ec7110aed23ee081804a91f3070c081827491ef1acc330c0390cc219da47ac3cd084d23ce096815291e3041c08d804a919f09440e1804b0042233a477c287067923b6466873291d719a436548e98e621cba473c39f0b52174a472c3190889238e39e86f48cb3000c01c86590e5619c232ec4c90ba1196e001865d0cb5238638786ee8d4f19ac35348df87ae0f9416948dd849a095c11348db8e621b1a46cc3d307be0b4a46bc44d08c9235600182bf0cb61c6435c48d387ba1842468c2d107e1233e0b2812502a5233633286929197177c2fe48c9863207142aa48c78e3a231633186eb08c9230e39788c18e621c7245fc7310d2122f633787290d11157e2f985f505a5144e259814902c90b3e167800e86730ce42af8340827b04f4289848291770dcc1bf8792917321a41b9886a916f1fb425187ee916b0a541a548b39166224c251889491671294250889c91631d4c3ac82010ef1) (q (ReplayFast.packedGroup 6 0x1cf439d86cf063a0dbc2e68aad03fe127425187970f0a1e6422a8149092a125c286829b0c320d54118808303ed2b7e19a8ade95fb0c741b7833a95bf04641d1802715bd2bee00d801912892bc60138945011e2bc257cc4b905420adc1b0828706360cfa57bc24b0492012a57ac431081628542a94aef8b06189a575c27f05020ac256fc0ad085f03341f9c06700fd0f861f9820902f216742fc83e1085e1e2c3c4874b0f1e09345728adf0c552b96219840b04ea259e0e08966885f2b9408c824d0d3a09d40e181b309ba10c42178aea89bb18b431582fd0b0a13740f881490a592b9657285b50b66206440f838d080e023c0a483630b1607d2572cac50eb220540bc83c115ca2bbc219811715e92bbe40888150eb22bbc1e08ae9086e10bc57a81c515c20bb42af86270a360b4c1ea803295eb2bb4316862b0a421614025808b03e52bbe010890f15da2b360f98acd03e12bb612e825f00952ba63ac8815102202b4041808f0116206418e833b0d8a1cf4367835307ea111c18c830f0096157c12e862a95cb1d6440a881102f2208432284eb0c0a1cbc398871d0b9a127425284a3103a207c22a81491586009c1d18ac7092a0594480862503922b6e18a8446958b1d6440a836b06de20640138407011e02b41b181170b1625ca51fc027011e02b2460c759102216d42d98819147e207a1f0c3f304120f8456e8ab1086210dc21d81790bf22b140bc85f915622ba456d803d0042230256dc2f7137a03345774ac595b62b1434e4adb88760bdc56d81b3004e251400d8ae3811a012a1f0c20915ba2b941f981791562046457181c103662bac2178aed07c22bce0ff87e287c305e42fc89bd0c5a2bbc1f083d515e614b426e862a95e718b429182d315e307fc3ef4aef845a17dc3154aed83fe1d4a575c44705f6102c0258ae9803600640564ae38bf22b8a573c8c313152b961f9820902f217e455881c315ba2b8e08c8ada95c300840314adf8bee157c1f0822c95bb07fc3c24adb84ea2b161238ac495b30dac2658aa691a30b1c4684ad785fa0bdc2aa4ad58386091c13a4a038b3a280a2e3c5650b8e1192569c4a508ca15942e64ac18ace0c742e6879309462b043cc4ad1863a0d52567c4ed09d62252543caa30bfd19963328a86959317e419a8acb159207cc0f8801b159b021c092800e95970b0c16683ea95932b2400d890e959307dc00e890e958f051c2948494818f031c07743f38bf20cd406683ef87e60b141f74ac5819a08b2543ca8703bd2b0e0a4890f03e12b060a48a3a947f023c0a48a3e957f070c13a4abd8eaa012a55dc4df02ed2ae60e28ab7804a059250bc57b142d0fde19183f706a12ad62ee86350c352ace2da86470b991b9640d8ab30b1e208432586e509ce2ad441184a5155a1bae38f871d0e421cc439986eb146d1b2e37386cb15012ad62d488170792139c3258ab30b1e181418e87330e421b245404ab386da0dcc40b85a910452ac60ff87da955b16d425285cc955707345524a038bbe280a552c605154723b40ef48c1815a019c04d46e58dca206c410864b0b1e20742d385af1046205c1b985b5118217340ff8209093a128c3ed8789103e283e0a48951804e0592460c31d06e61c743988aa48dcb206c410864b0b1e068c551881d0b4e16bc411881706e616d418e83c9155a2aac372842312a214dc29a85cd1182283a372c5b50af6163c36f86e50e7a1b9c367872506a2173414d849d0946124c40f4aad8a1a068c4a8c81d098a16bc40b83c9063a169c41185b506e6192c2bf857b0b1e254450787310da21c2429d84a303fe207c3ed814903ea125c041829b06a925462758950955715e41fa83fb0c4e209a551c1a310362084325858f09ce2a8c1438aab102e16a441183730b6a12942e6871f0e421c2c2a082ff0b52208c1a68759102a20445568aaf84121e22556c027073a0acc50382ba95570c741b683c909ce192c2c78aa115012aa61d384cd154f009c15d4aa58d8e2a02551c4e70c96163c55188170b52208c1b985b5094a173438e87310dd611aa551c4e70c96163c18e836d07920cdc550c6cb0dce1cdc3024a9f88b6163254ec4ff0c212a6e1b28367065a105a54cc8a30b821fd254bc8850b861fd254ac4c90bad2a4e2ef8a91879a17fa35dc6bb057d27b618e8a808ac315844f64a8f8b4e1302546c90f03e52a2e1eb83be92e707d40f9819b12e52a2607083b10866105a4faca8113ea17fa4d8c027137226c2543c5990ade15cc30186ef8dde1192542c3a7099a2a0e01382b69503166c1e4833a94ff131c53ec3a10bad29ee1508a27092611641694a798aea0cea53bc59b0c0629d64fa833a94e70e2c2e94a7192421502537c141126122f60d588bd007126262fd86ef93121bba1cbc3970ba529b62cc84e70bf9298653085cc94cf08144134a538bd6299c45684cd14a519c6338803894d725b42324a538bd6299c52988ac94d3070c2894a678bd6181c532c2090f41298e226848091bf081c45646078bd6181c43b839d11bd29862cb8a5f839e25c252dc5830af2296a52ec5830af20e6452dc44905be0d2a2e7c4b50b9d29660a481f092d317344b48a0894af024c0fa4a4d8b6e1fd235cc6b9057d181e2f58607149a22b252ac5a30679294e2bc85d094a30f2c482833a949f023c1b2467d899a19f2526c5791493) (ReplayFast.packedGroup 6 0x8ac0c880cd0eb217e419a83f107c2031c2ce894f03761914576804b04aa1fdc4f789db8e722556354869913c108ae06685f912aa08aa460c5f9066a03341f783e1158a008446083c10b3a2ba41c68819063a276c19d4955846203343ac85f9066a0fc41f783e1078216740e9825704a60954413804b0bba18c42d885ff0e5a1cf439d861904121e24480850d0eb220440108b0d1042144440f814912aa07d2586c3190996018c0c2854e9617023c1b34b09803600740f74abd8ffa2af2573c8210c8a2b9c561c6450eb220445648ac2960f20544088631104e157c28d8628960b230c2fd4b0196022bb2581c24d03ed2b262d984a30b992b0e561881e87c3031c1f08ac895e3071c18c855287c30f8419a85f915e219143188ab1043e0fc40ff87530fde1fd446c81bf136609d44de831903022b82580c31912c12bc61e0859d156207fc1098aeb8fb22b8e0e78aa3131519fe28e854e81f700e407d866f0e5219fa56fc5230c512b6617d82f7088d2b4e46185fe9597001403f49ef878216744c589ee87e30b0416483f0805f1bb418a802300c600bc1f9894487c3031c1f08ac983fe1efa1f0c5f9066a0f8455846758cea00e2526c5b114992a261bc837d0f292a1e1bc836f10f129e62da85b70fcd2906401880f07f62002513c5030aa527be2ff85dd101d27ae2ee861a936707fc1048784853309fc14c49b195d60a6415d4997896214742aa4995817e0fc24b0c51b09e6154a230c4610c052366219811b11e226f4290862c87c3087c1f7431b8bba17fa15ec08906c5031e10483e1057a031c558820907c20af406383c10f12209c318859d0bba17fc39987210d921cbc398871d0b620c6c46c85cc86370f041bc881b06262b6418d8287067d23662ce83c107c2082415e80c7104e18c42ee85ff0e661c8436485cb0f120cec18dc027102a0c6c18e88190722023c1b18a8901591c7e2ee85ff0e661c843648a7915451b762ee8a868d9f16740ef46c785fa0be424c43eb8b9a1c7c38e87210e621ccc36383b78d6a17fa1aac9950e5d076e0f981f1011626ca067cae105da00ca063c0c70c8e18c44488867108a1e8408c83a30626111c1d884cb0386265a063c5f9066a076c06780c683b716c42da85b70d82219c422877f0f4222143fa84b107221b74150808f06aa29041b3802302a227aa067c3c10b3a1c7c39387210d521ccc34c89ee818f05e446c87a1018e0c4c2ce83c10bba17fc396873d0e761e3c3a5878b0bf2132c0e18555132e14341ea83b5076e1864118827511e208b40cc81db0421031e2ce83c111b21e842ee85ff0e5e1cc4370872d0e7a1cec367878f0e961e2c2e283350bf20fbc3ca837903fe17343c2849d038626c44b0879907d60ea40638a27019d031e07f80950496031a067c1c307de012c0878025062e033c03149618386144c0a48025121e2bdc0f843eb893a1e541bc878f0e961e843c5833508f212843cb83eb0f260c741fd861708fa0d421f5c3eb12c1289e1248ac912dd0fae170831707d60ecc1b18361012a0a9c4b7804a92c3289c1f583b312c20d8a564c0250096243c53dc14503e1289e0e182c705ca0bac15d855102ae14c4487824903e126c61e083f50762185c21183eb0a1a0bfc1758550932f15542ab82eb09a60b4a46cc5f9066a1bb42ce89970b9a0de44d884cb11b126ee120822c93630fbc565876b0996070c4d849978bf21bb424e88d907de2b2c01381c302ca00744d848d987460c4c22382fb0762070c13a85550aae03b417584d308322bc416946ed821604641f744db94ea17fa15ec3e104120f0419a859d0bf20af4410879b1152177431885ff0e661c8436486ed09b621fc45bc31d0675136e01381ff0fde0e4426d808f13760fba376c37906de222c43f84db83fe1fbc047802712890c1e118850d0c310af61e0859d0c8a13ac30287330e421b2457e83c104120f8418385f9066a0fbc15e84db06f21e5443c84b90db9136e1e082090bf20cd418383e107de0af426d8acb004e12e436e8819109a1d9c4ef814912de05940e0890f1592012c07481f48dbb0e441508aff07d619de1d983b106c1136e2ce864509d6181439787310e3a07fc39987210dda1e4c3c28ad3029228ec3cb42bd8b3a191427586050e5e1cc438e87090e5a1cf439d84db0d820af41bc85cd0cee128c3cc42bd89d619143b4884f112222242ee82bc8cef167432284eb0c0a1cbc398871d0cee173408584a3103d1b062d888d88cef167432284eb0c0a1cbc398871d0b9a07fc25188b710fa023c1c88525804e02b226dc59d0c8a13ac30287330e421b2457e43ff81060d4a183c3c10b3a191427586050e5e1cc438e87090e5a1cf439d83e10412106c1838adf0eae204c41385dd0b620ffc40f84a3132e0af21ffc20907c20c1c56f83c10b3a19142758605004e1d6440a88110e661c8436484b906aa2bf440c435587460a845138aff057229ec1698431062a14945718366860f106c1e0859d0c8a13ac302872f0e621c24396873d0e761e843a4878d0bba0d543c982bd09b61e6215ec5b10a22128c30b86190a7214ec06c8053034a00e433b869f0dba1b041ff82bd060d136e1c4878f0f1612e41508a2715fe29ec16984db092e052456e4aff85ca0b8415849118a1a24421aac59d0c8a13ac302872f0e621c742d885dd0e5a))) (q (q (ReplayFast.packedGroup 6 0x1c3a39ec76310591c363b3870c8df71dc437d46e78e9a1b9a36dc76d0db51b663bf86d88e6317bc4e6472b85f224ba169c75f05a51a7e3ae869e8503007c1404729803a22e2151c2f905451afe3af86be853f0bc414f429d85e20a7214fc279053d0a7613c829c85a71d6c169400d801a0b4a005c00b05a5003e41d800e8e4320c400747199086003a38bc78b001d1c5641f800e8e271f7c007470f9022003a386c82f001d1bee41b800e8dcf1ea400746db9066003a36cc845001d1afe415800e8d3f20a400742cd859a003a140c281001d0a0e141800e85870b0c007427f84fe003a142c285001d000e34f80028d631b6c35f46af8db61ac2192c71906491aa638c86ae8cf71cac33d466d8e5619b201cc72900711a0e39486828d0f1aa434346738e4219ca337c7310cdd1b5637386d48d871c3c38646818e1e1bea1d7c73d075d048e39e81228aef1c5c2bb46738e2a15da337c7130aed0ebe36c83ae864b1b0c19241238d02048a01cc66f0071197e33980388007197c0014a8785f62b92517c2fb15e925ee2cc8a2e857f0bd415f495d92f625722e3c5930b8d29961b98ab294bb0f6c52e4a5b87b6296a51cc5931559199e1428666941718fc50543418b2a0d0209ec5c1027928262658ab8940f04644e149cd86522a2a4c2c59d1315256e2508a08925f0a0450348fd83a62732479c59512b523662c98984827f005409f432584f60c92184c2ef06110a3e13b828e8a2f0bd428b429f802e0a7a14ec017053919d612b86748953169c25440998036026204dc01b0135025e00d809691730654479452d85fa14b20a9c01d02a51a6e54388b8882f0bec20b433385060cca295c2fd0a5514be17e852e88330bec20c441585f61052209c2fb08250a8e14082a28a630bf429841998b4e24ba0c3c199157501be00d806e806300c4017859d0d3623f4104818714721e0446c878694730dac19a8027144f0fcc05647b3862a012a38fc5110d6f11342414187830e0f3c35b89ef0b3a1c7c2ce8ae3101d1ade0ff859d15d5061e10481ff0f4a1e043d181870b3a2b8a0c3c5df0f5616741e487b113de1ef42d881870f6e28bc09b87b2830f27bc13a824b15ee061c18c82d10d6d27be12682749377008457b4975880e110a47ec21300611cbe15084928e030a84541469b843e00c233ac5f70c5d08fe33a823e8abf1cf434d417f80ba25d2018c17f00622aba122c09303e500c65588759102a00bc38082450c8e1914318881b1042209c018811712022bb4290855f061e289a018c631104e1914410864710361d6440a88110e5e157c1878503088a11242a9840b0a42012c47e803100c523f60548a8c8abf18c441386451042191c40d881510222c1c2af82d3080618aa397c72f15d9091638087f70b3a09143d388d9879e2b8a122c759102209123a7c7390d331aa434c873b8b3a2782397c03f007a0c641318b0111ca100c3128a2705a51c065588759102a204401781d30e02191c32286311036208441382570bee18ac314840b0806146c29082d31202012c01883110892018c05481f28e032ac40e98759102a1674380872f022e240412981da8e5f08643d383cf03a6206c1bc872f014207ca397c81b01e208c406f8257023e209c02f85dd0b6217fc396872f0e7a1cc439d86e10e3a186421685cd0a1a14dc24e855510411c0655881d30eb2204410c870110362b343ac8815066a094c12a804b07462b0a380c1d30eb220445668759102a08c412b825304aa209c0258a3900422064331c08f0cc51bb639e88fc8d6f1124222838d08310f8618a8448857f0afc28b86b70e561c02063c91d0e3500be063802f04121e0c1f0802f019a17e411681d3018e0f8401787c30dda23643e187c70e9e07040ed48d98f8e1d3c464c1c115ed1bb606683350bf21bb410487828ddb1bb44dd827484570fd41b0402f87c20334017822a8d930dbc1be879287e302540f9402f82fe17e419a83f107de00bc36488d913de10cc464862d0c56161458488f1033a07c24f7c02f0d9209d21dac3b5076218aa46cc02f0b3a2364309821313de082439c89550f0d236601786c90bf20cd41f788d914ca09d42198ae789ba18ac0a28ac18b0a07c246cc02f0d9217e419a83f107de09d42198a6511b218ac00d858503e51b26364824d119318c453246c98482093411885f9066a0fc41f783c10b3a27bc396872f0e661cf439887210e761c743648a650bba16c430c89eb0a1a0fd457388c915820dac1b7837d0f261e6c012851115f21e62560c5b10b3a1734104879b094a0cec56087969193046c4644ae795ee2b16104874a91930c644648447093a0dac2e6402f8bf20cd4376802f04e92b0e01080ad11a3021c03f402f866a17e456583f115ee17e419a802f07dd230632286311151061e0108249049a0c642898ae10a62061c2a9422b955e23041f080cd04561d6440885f9066a0fc40dd88d0921f14842a948c187c203341158759102217e419a83f107de08243c488c1022e2342460c3e1019a08ac3ac88110bf20cd41f888c111a3243c0ed48c187c217e419a80cd07de08ac1f888d1078216740108ac3158a2ba43fb88c115cd2b160e9875910222b32561c02115d20f0441385dd0c6217fc39787310e3a2b14561882095d30dac1b780ad011e2062562c021007e144c2988b0c8457) (ReplayFast.packedGroup 6 0x1d44bb87f89793022c05648d38b5a234a5e3c02705712f1628082269787129c5e0c455177f16ac23b4bb9821e2ee25dec51908b212525dcc0ff0095284e4cb8bb91425279e2d789e69773147431380ed0c512afe21a880b0c62203c32487f70c8a202432388030ffa1d545dc8bbd0a4223c455f4bbd977218b45dc843510161ff43aa840b142a09d408c8bbb84121e1a5dcc435101609345da4bb78a4218a25dac1ff0fb12ea621a8209101510d621a87d903fa2ea25d9c3850ba92ec60de854e872f16a41cb4ac3893e2b0a5d7c40706c20d9c2c1832f012e03a43154bad86f60f24213493b8c3624ec2134ac3917214445614bab923a2cca5d4c9cb0f0d2e9625b8b9897431c0c5684b998726175a5b5c5a9125512be25785d68a93093450a854912fe18b42c280eb134510d621a87ff169f16a45cc4435886a28c44024a7194e21812518c5a7169d10d621a8809173e0dac5b7880d1696139c1c783a11002200c4f683c90c962a823d2c4b70f4910d65cf8435074e1e1a3d2ca170ba110d65b58ba509922e7c5b7880d16961ff43aa85d1146615e440287a50f8213b45188605140a0f244078435100528c61b58b4b0e721ccc48489f303be15d45d0833a8f4b2e94264809d173e2dbc4068b4b0ffa1d545188ba9049a203c2ee821f0f4a0f3c2ff873313e62c941c78800975306fc13a805f174f060c2ab4a31837e17442bf8af7165e09d40f880dd043e012c08e819d087a155221ac24d0c5610d45184ba5973e0dac5b7880d071e0e84263880110060c7431a864f13da203c3fb86c5049a174459787030af2020c4bf862b0a3a0fd44038ba38b7e0d4a5d0cb6f101a0f2453f8802973f13342eb4b9d928e1ccc50246bb849a25fc0f8850d0d752e6e3198a0491af127c46b4b99899a0e6c2ea45158a2a143c49a49f5863a0f244fa4929925217fa5cbc0f511e92e560cf826296c72d8c3704b93871e13342ea419b86c607d40cd80ed04c5298e24f85b90a22298a38fc49f0e3d2e461e085fe971f15942b58b05960a1732485c08301e202b21abcb3312160d5a155c2ab022a02b25c6c6170e7e23a4502457793b215da5c5c2e505312a6e1b383651536162c07683f097132494213490d83e207d41188083121a18725c3c38f05452e16033809a96fb17845be4b83863a0d425c0c32706952dfe28888b90c3a17844214b7d8bc624d25bdc4590b192de60fa8b7783ae07541404b758bc6185a41bc305106d14fe0d1853e96e7155c2a681930a612dc626389a896df16945244b6d896e17425b5c2050fed2da61d38a8e96cf13a429d4b658736173a5b1c8db06751bd637a848096c315bc0ef4b5f8ada2cca4f2c63f13c9107e20f835696bb0c7419d835116b7236c3684b5984461e925abc5a50ba52d560cf852c96a71bb43474b518b4a17425a7c4c30ba12d3603a87f896972d2c2cb880a96972d2c26185a110092d1e3fe83d7168d2d2e2c785d09693115424b4b4787ca20ba05ec211042a02f25a2c6730e6505de0cd819d0c5104b60ca812d02ed28760e28a1c87170e2c20383610afa29ca5a1c205104926de0e989b6948704ec52148f791ee0a725a0c1fd0fe52cfe1ed830f08911ece221844908161eca59ec3d10806110a511caf703e207cc0a88a22967707540eb827e9673185c48f85388a4f149c3144b37940a248429d4b3591c21cd42fe4b338b760fec30b4b318bfa248429c4b2f8ba215fc0f94b2d88c615c419b493d927a108a595c31d06e2166c1e48a750bf52ca63e6821f0f612c9e049832f132125661b88958964b0dc445b4b2386f62a02069c0b301a5240e2ef89029643146c2f98626963f12c458ec45b029e125258dc2370c312c660d1853a962f09340f9427b84f609dc19b4b1584622bdc30d83f511c92c4e431800d00161c62588c2210f912c362d584f90c2120c65868830961f1404283883e961b13e4282883f90b60034005800e9063225442a84ff001a20fa35dc13b09051aae2da89fe8caf1e3c2f685ef1061114607b842c87870f0c21343af85de0bd429f428f85060a142c640038d76195c00186ab03a21144147433d86020f1c21142d786760b5c19e431f84f609dc19e40d3863e0f0c1fc83ae81a30344069861a960f0bd4179861695c717941fe8ae29603179411c85150c312be6339874095eb27643a34aeb896a0e3c2ea4ae98a2216e430b44e589ca113c2324ae5863e0f0c19d4ae38476186a566c293095611da462c8c50e7d2b0e48f853a9077205441d4abb8bca08cc4bd4ab989a614b2559c06701312ab63f1800d00161c4a546c8db14c92a2e4b2853a94cb0dec1e5833a93e317944bd49d18bca22e24e6c61712160d424c9c1930a5925ee2dd89d0925f0e3c467c4b50bad22e62dc85110c31039607280ed077d22d611187b8908b08843e9484387f20ff449a412382d6114c091483f80161b6a190c321067520ee006800b0e1d20de18089349067247430c4831801a002c38b482f801a002c3fc482d87ea27c232cc00d00161c520b4c1690cb120ae269852e9053148c249481190a20dcc42647df83a6095c4c947a980460c5c031478b8b5e22d23afc44f0dd9114622886ec8ebb093c467475b8c8a25ea3a6c59114c9003e3ba800e8e431dac39047198efa1c6238bc74b0e2d1c563bc87148e271d4c389470f8eb2)) (q (ReplayFast.packedGroup 6 0xe3c3ca89ed0f2509ae12681f104ea05145dc419997f21e845a787910b461e3c3a581a3099a1b4437081990f3629fc32e87950bae15e41e4836b071e1e4c18e826b0f122aac50989970f3216fc3654aab849e2eda4cbcbe9004a2fc450446cb849a18ac59783f507fd09ae2eb838f0f2628cc3cb836b14fe1e540d1826d04d607ec213842d0f0a0fd417f862b0aae265c12b84e30f3210d4302844d0b7e177c0e78b4483332fe43d0878f0e96068c26686cb0f3206643c481fb03521e143c181490266059438b802503ae2bb40f84199969e1e442d1878f0e96068c26685d10bae06642bd857907421e5c563879509ce2fa41e4864b004a05940a48aab0f091b2e5a78791099a17442eb85a706d60e841c787970f2a1e4c5fd831d0d961bc25fdc59909ce235a5fcc4cd0bae0dac1cd83a1071e1e443ca87930b4617442d2879f0bba18d44fa4bf783f61e225b1cb63084d2fc64dc815283cb16ec1fd8703123a27fc0f2897a81231e3c00e85d10afe15e40bb804b17d21e240fd80909757166c4fa4b2b89ce17745f8471f8b721c7a048c7850282268c04887168aa3177459584e30aa227b42868bab0d892d0e2d28b4297eb081440c49038b36240a5ecc1d717b12fce0fe87e697e317ec5afc5b916bd2fbe0fe87e297b32bdc5ec4bed840a20525f5c20517b61f6a5eccbd900952fa602589bd04ea03843154be783fa1fba5f2c5570aaa06745f1c4d30a612d7e288872d11c62f8237ec3fb0a222f8437e86f90daa1d045af835297c3113424f848297bb2f745ef886b06ea21a25efc37b06e221e25eec7910f2a0db43c94bdb83fa1e225ecc09103e505c635c81710cbd2f5e20185f50c552f560ea8bd3829e07d25e5c59d15452eee2c581d503ae0a0452748338bba16e42888a05166e1cb41348832976b0a641584ba98d2e23344758733076d2e461028816969b2244447863311151b9640c86e510492d2e20c84409523073c54848d18f5e27b43d6435b82922db42bf85a903ea23445b6857f096e15ec0a485a7142e07c424a819f0d8e007c0fa80e90096175c00f81f506b60aa44988165001206ec09c4aef89d6280a548c1df0d2e23344758733152621d444188b7879622da52bc5dd152126ee0eb8a56933f115409a8281092d1f06328863911211d5642f84f50a0a196233fc85f09fe13c432c45c785f20bec17e8aef06d1119e006846686630cc403483be88cf002c16981dd051d0f8617e82fb0c4d07be5e687f703de171c406843510160f84401863b14a61944404880f038610d440587fd0eaa07fc10487d90f0e09344f7897f022a267a0f7cbcd0fee10d44058ba90f0e07bc2db89bb0fb107be5e687f717521e1c1f088030f820f2c3ff83c1086a202c5a581ff0fb219fc0f785cd0e4e1c74484896303be15cc2328467050e138c2e3880d0b5a18442c18b15873a0d2a0f7c435101612840f78806960707040d98af7009623ee04581f683df05243fe87550972009c1ce896f02ca070447d81ee94d3023c1c389229483070c0a485131412009c57b827503ee037408e47c1979a1fdc21a880b03fe08243ec878713761f0425084a5100e20240138a68937710d440585b30b6a16c44038801101e05240478b028f832f343fb83e1100610d440581ff0fb208243c3867f1696173438d8727123a24244dd87c1011e25dc5e981f28f8310d44058bcd0fee0f8440181ff0fb208243c3867f1696173438d891d0e4e2424392892d1376171c40687c101e2109c1fa8a4113f717ac31547c1886a202c5e687f707c2200c0ff87d904121e1c33f8b4b0b9a1c6c48e872712121c744dd896313f6070c0dc88090f8213a455fc4650ae6077a4fdcbcd04ea1fda4ddcbcd0fee0f8421a880b03fe1f64104878716961ff43aa823115ee093408a8021101e198c520875d93f6077a33fc43510161ff43aa836b06f20dcc3ff8801004e023c4dd45c787c2200c5e687f7086a202c5a58647079a2afc10487870cfe070c2e3467f886a202c1f0880304121e1c55f83cd0c8e2f343fb8b4b0cfe171e40484e70c0a1ccc4a3891b03fe1f642e38b148cff2f343fb843510160f8440182090f0e2afc2658435101619fc40385b3079a191c3ae873312362c545da475d96961ff43aa86050bfe138c2ee880f0eba153c34e899f91f2267a58ac4351016191c5a587fd0eaa1d342e6880106d60de404787ff004e26ee5e580ad022a2bda33fc3cd086a202c32387fd0eaa12cc33f873312361d340ff820910021f643c3808f0292144c4dd81f6957f10d44058bcd0fee1284252880710122eec0e184351016009c2898bb48cff2d2c30285ff09c6177433f880e87c32f343fb8435101607fc10487d90f0e04641f0880d157e0e8c0f78b15094212944038809004e144a58ac119074607bc4f7880f086a202c5a58b15004e2514033808f10020dbc3ff8b4d02ca1fe425c84cb0266201c40487c1089a139c377c6ef13192c564f7880f0bba10d440585b116961ff43aa875b0b9a202438d871d123a23a413a8b9116290f865e687f7086a202c104878703fe1f6405f83a302321ff43aa81ef04ea2bdc01080ad00ce01fc1ee83e083df1ff43aa81c103662bdc025808b179225dc0ad87f900d607ba5e9c1d70ff12f4627487c0979f14a41278628979b10d4103880a969b05045a64bcb811e) (ReplayFast.packedGroup 6 0x6b6048868b10d606b4339ca31110d06b62668b51111e16e422682051036168c26685d706d60e3c43c831d035a19cc37687330d8a2c941e7898d165106b643c831d040a206c0e78435035a08543d846998b721444273849f0d3214ec118870703e2238c09d8be083cb081440e4091899a024453e87948123000420d86bb01221e8451887970ec61e6c0f28b4f0f221bf42ee85e50f3e10d42d281d317261e4c5ee85510f3208741ad46fd969e1e443cd87970b421aec20d84cd0dfa1e640a48a490af615fc50b8495054214343c98bdd0b760fec18e890c8dfb2d3c3c8841b0b72113424f85110dfa1e7c2d28b930f262f7418e8b330aa21cfc0e5866e8dfb139c1e4853b124217ea0f2c7630f3628c43cb85a101221e8435d8001099a1e142de86fd0af615f42d485a50f221e7c1e485dd09ce17ec3968735123a0794361838f0ed21e6424f89128ed30a84397891106c11bf63c281fb17b607343b1879b14621e5c2d080910f421aec5c987930f0a16f426685d716da0e6c3cc8791089a144418e86fd0cde1cfc59947638ec61e7c2d2865c8ec72d3c3c88a310f2e168404887a10d7613342ee85d706d60e3c4fa87928dfb17742f2879f042e10d22b0c1d70e2d07963c980910f421aec20d84cd169e2d443c88bdd0f3e17740f2409181221e6c5a787910b461aec26685d10b4a169c3cf87970792139c30284cd0bae2d3c3c8838f0f260c741b585a314e90aa626685d702921e94154816481232d3c3c886bb0f1e1d2c32e857f0af216943cf83c90d961e240fd878501220abe0e28a1d15da24cc0f94091899a175c1c787930cba16943cf8b4f0f220c742b08557062e0abc04881648ac313342eb836b0b46138c2b046cb899a175c1c7865d0af228cc5a786ca8d771e3c3a584cd0bae0e6c1c786bb0f4217442bc85a50b4e1e7c327864b0f121e6c365caab03862fa45098025062e0a8c15a82e70aad1aee266863514fd1ac607c83cb16c51a662ee84e7158514d61b683c90b360fec2ee87330dc61d042fd84230a6a2cca346c5bb013d1a2e2668a7c813f0fec04f4237846e27c2336c2d107d919ae2cc84e7166d1586550833a835b0f3c26d41998e66251c234409f863a066404f81ad150106661ba819889b7166c26d42e785ce0a622a8c31d0b7e0fec1e2851102762432230c59d09ce2e745fd444f826e221a212c6990e8d0ffe5b08b32878b14442dd8be10dfa1be4041874103e608c450543ad83aa075c387431f8aea0b762d1826b9752077a0d6cb5b13fd06664f689251759013e0fe87f4800313340cc85d706d60e6c1d0838f14aa000402781ad086a2fac10f8bf304da09ac16bc1fd0fc909b60fe87e884d70c742ef83c90ba2169c0fe87bf0fd613b453b41ad842a2faa0bdc019003a0592027ca550bf213342eb838f07420e6c1b58199034628c42e8857f0af2013c21a802d17ea081440d86e5102e0f244f6831d0d8a27cc38186e302f6209c31a83fb0aa20bfc211417b84ae07c40f9862b0292020c1fa8ba3103d013e0cc820514aa13342e8857f0bae0e6c518899b00020e3c1d0836b0332068c02788490ec621ac436881704d621dc10f86350f9202de2768a02809f28c40e7873b0d1e1a5c475804f079227b45d48bf5109a1d9c31a826b1109013e18f85df0ed62144427876910f2221c40d826b063a2c944ac889105ae0f1414685bb0dda113c2268003111201940a489308003295426685d7071e0e841cd836b03321584518835b1336000443c886b0f620c7410283cf10360cec01686cd0d3210d2000c5d7071e0e6c0d18001009e10d40168bf5063a2e42027c56d0aea17442bc857f0bae0e6c4cd838f06d602dc102804e816f15c42b68567133617e41e4831d17ea21f43d7887b15221cec31a868f0d2e233444288e311d61ccc35d84610671013e2bc85f90f5a205c54883cd03be18d432588cd10ee21c4399824d0c562aac3018b2f01d6252427183170aad00064cd800110d221bc43682050b7e113440b802d086a177c39d81cf16a500b62e8857f048207c40928213027100062e885790bae0dac00088d10f6a1ebc36286cd040a16fc38189090f4e1cec36584350f7a09041fd83ff165d00061e485d706d603d453286cd13e6242433587330dc603040618b61009e0f2453b85ff02f60b74136864b035a1a2c346866d0cf21ac401683090e76000421280d5075a02da2b0ca8d0f4613342eb83a10fd229541cd87e50b3606641c787e7063a29944f987330d9a24241e487e30ea60dac0d18beb0e76077c21a856f0ac229dc31a864b09c61fd43f7854f0bee2aac28e8996951b07f40cc4a558332068c5a2808490832a34368477b839e24145324085899a175c1c783a107360dac2e8858f0b4a169c5a188af11061dec430884110ea223c44c81fd0b760c741fd87f3170e085421a85e5039e077c34786970e061bb447589ff089e295457282d7010a0a340014b878ba2169445783fb063a16ec2bf858f0bae0dac1ad87bb01ea0f2c53286c513e61c0c37189ff084e1094041863f05fe07d45f288a6968b13342eb838f07420e6c0cc81a30ba215fc2bc85a50b4e2d0c1f0877d03fa1fcc126826b03e218ac597827506b6055c075811d170e105402f82c505320ad20ccc4cd033229fe5a8879e8333066446d8b4f0f2213342eb836b0742)))) (q (q (q (ReplayFast.packedGroup 6 0x20a2405c7fd105d196642f86588e57007c39542a3803e0a8a21ac4351015244e1d884188ef7019c05647478c96013a36fc03d0042026c056461f87a20f6c0064357813a1802071c873064e220205ec21101c602f203bc913124a0814104882300ee202c12081d306ae0244215c1f301261c521abc913124a082403b880b040a208c30f88970ef218fc44085bb07f60d5c44f82a30a2210ac39f877b042e22aa215c4c51102090446d8959026a1c5436f81c1004a0ad402f827480ef249410489130c3e225c3bc8205104618fc20d809d0bca2a443a3888106ea13141ab889f05462ba439f874511b624b409a871512b229fc01282b7056a0ea417f842b01ea01dc3dc4a7f841204d438a82050dbe208a4acc287052a21cc4d389588dbf1de442f8af70dbe05145ec46df8dbe07c23a3ca910bca249410489130c3e225c31f841b0c262a3444f8a7f0b721444574813b02821d1c3a189090d02073c42f87150126077c2ae89a709120a6c1c18a9a9523073c49282091226187c44b863f07ea0fec4408a8d113e29fc0a0871503ae024c19781f306c608c41c189d1134e2bd2546c14914ff04d44dd871494fb254c3e94a7582821c52533c89f14ab05240f880910dbd27d612081d303e123de0fa86e583aa1b7a30fc209040a208c372861e8dbf075c38a461f8c7e0d5c44f85b90a22127c47b86df0dd224843e9861f11020dd410f82210f722e5c455461f913e16e4533861f0df21d043bd8221115523de48e86170ef61794455821710150d5e42f8779029212e4339888106ea0d5c57b8025038205921abc5bb03ee07c4041858903a6125c24a880b053614342f283568ce712e40a486728dcb217c3bc885d0eee0fec1fe888114ea1b9453387d311ee227c25c8673854219cc24b81c1036627d247bc63f0a22127c49089ad0dd2251c18288e30e16298c52a88f68dcb168409d8149113e16e42888be10dca1bda53ac4e709d229be42288aa94cf26ec4a9c1330e2919ce0a484b912a616240a484b90ce52996262847694ab13a40d2853a94330a542628a18949312b45a4499f895a267a509cb1110e907ae2c581eb06d127d62c483f0935b13a4490896513c924c618f893087e32bdc1f8804a932f074c0a2825303e124ce22d8284924f07c42c58360924b027400049218b4213a446b4913813a0004488c1fd04121fc2468c4e708c9232611187a282f700240bd484f8b522eca420c1350f7b01dc38b47bb83ea03a40f847af97da1e3a300cbeb0c011e965a0879e8ef7177431a86168ec7155c5f185548dfb020c5d046f5844a1f0a336c2c70cd91b964b188d68d9703ac55946938b42073c302c4e90c091a3600d801d03ed1a2e37a85388c0b25b446b460197ee1e122bbc733128e2fea1e2c3c909b50c7e00d801d03e90b5e493804e855f051412e81f084db139c59a8bfa82f70754537409183aa1a4a027c6050ab61802000c4cd16a2013c0008091099a081413682af14fa206c2eb824d071e05ea157c68b112109b626685d7009e2d3c4d6809100020dac1c7826d14ce21dc44288af13da0f244f98733146215dc44d88a909ce192c302426d871e0dac20d8091040a013c5a784cd0ba215fc2bc83e102f6093412b825f04ba2e443ac86e517ea10d4025831d055e0c5c2ab84e316860f242ef8a7682f713342e885790afe28c45a7809f07c22c240f881f30c5205dc0a480eb00960a8c20a8025058a0b4414c852d062e0ad204fc5d10af218aa027c0910002013c2668beb0ba216a416b85d7071e2fcc18e85a70b4a163c1368bef063e05ec365809e863f0c740e1809f97ce07f43f987eb1646192c1e484e71541000600085dd012213340fe831f169e0f1404f84cd0d162d4444743c596a221d218fc0010bca10d42ee809117d60aa610b87f2813f0244000855b0bba179421a802d0ada158c266809f1686174204fc1d308362f7c1208b5103e6220c041821507f627fc42087ba805b13340d6400181221334016800117d607f404f87e7035b0e3c2eb409f83fa2d3c16b831d013e168c3f98217044610d43bd87a2813f0dd431a868c810b0c7c26d4001969e00b43098091000213342eb8a310ba20dac1c7899b0afe169404f81ad0aee021421a824103e204ec0a483c505521bf204fcb4317ea18d42dd809f1721021626685d10b4a15fc2eb838f06d628c45a7802d0c26024400081ad0aee1d8c0a48a1703e2007c36388c901091d8e3b1887510e221b434c886e8ec71d8c453888311321544450476393360aa21e2c8a7110622641e288a0855327d443f887b0d3221f2042c6130aee02440d684cd0ba215fc2eb838f06d628c45a782a90ce604ec37e84cd0bae0dac048808505bb073c16e46fd90d221c443683c510dd0b761e482dc8ce705ec0f88165004a2bda2bbc4cd0ba215fc0e1817b15ae15dc0f88a0915ed15de0e182a9099a2b5c0bd814517ca0c5c57b804b165e037413a41ad899a17442d286130c7e18d445381c3010900b63098091099a09b45a781ad0bae28c42e883a1071e221c4cd85a510d621e45a68205063a16ec40d81c305522224226802d086a073c2bb402d899a28c401641ad84da2d3c04884cd035a29f433946bb840a207a339c4cd111208141ad881b042a2d4421a888f0ce6222c0e182a88ce719cc2738a0284db02442668a7d04d9) (ReplayFast.packedGroup 6 0x12dc4954047808e217c165c0d716de218a164c0d710c6219c2f58b64808f011c5d541eb83a61a42023c1eb008e219c1268af284cb0c14228404789fa18e40f582310e36247402387e304821ff44e88857009312e43d7404781ae218c30981eb0092011c0f0821704c907ae57984fd01ae218c5ed88670592215c28884a30c721c6c48e88e3059604ec241856b15d22e8406b886317b6219c0f5884d07f621441d1855083d70be417d808f03d607ca165c09103e2075c35f42c985f20bf40a481f10b12126a06bc2c901ae1b1a164cad710ce2e4442f82cb102a0bec17e8b8f0b6616dc42b87e30b8e0b2206bc37701ae0b2c592881486ef1c74474837709fa2e4442f86450b22177c3ad87c70bf9035e38e88e901ae214456b886709fa2e4442f86450b220bec17e87ab15261ff433a8af28d8f0ddc27e8b9110be19142c886499592173442b84a5173a215206bc0d710920b2c40a86490f1e0e642a8464995ae219c1658815105e2fba1bbcad710ce2e4442f82cb102a0be41b588110aa220bc1bb88c681af2e4442f82cb102a035c324881081af2b5c43382cb102a035c5c38733123613f45c8885f0c8a16443638ac910ad1b1e56b886709fa2e4442f86450b220b2c40a80d7170e1ccc48d8b9d10aa12943638b8f0b992e1e2ef84fd1722217c322859112061eac2ff82cb102a0bdc17d83c107922e1c42846c789721b1a592c2150ff929ae17c82f7098a29aa585c1b900612b66322859109ce12945924ad795ae2b644268b9110be0b2c017881504121e3c585803910a12c2e17b82fb0232111256ccb9110be07fc10487e30f1e0e445854ad790922e4442f8af315b2213419384fd15ae2e5c3c7807710a12b665c8885f0b62177427e837715b2215c5ce875b10a92e7625687af0fc62e440ff885e95b30ddc27e8b9110be19142c88ad915910dde1a68b9110be0b2c1bb881495b313f428885dd1722217c322859105ee0bec38d871d123a23a45998851072a2b6421f4b91939600023d7c1490d8d0b2e5c882cb0ffa073c2ef859d09fa1934133820703f61ebc42f87e3175a21342df8ba310aa139c22685fd0e5a1bb418e88e710910b2e27e864d0596219c5ef82350fc6074c5ce8857040e09a45f2885e97bf0b2c43385dd09fa19345ef88b91723215c5c88b9d90162e725efc8670bba167427e864d0e7e23a42fe820709ce2f7c42f4be58d322f7e51888549017052425b86c68f8f13ac42a81370f8d0b2e17d82fd0cea2e42164c24d0c5d0b06585884c81af0b2c16482c110160bec17e80d7048e18ba5eec4eb0bf92b5e17c82fb15ad2c2e17c82fb16152f6e17d82fd0bd618ba145c28b10852f6610a8434976715b45744baf843a10d25d6c2f905f60e4c5854ad987820c6a42dc217086913f656c885b099213f45d6885a9023214417c82fb10212eb617b82fd0a9920461b5881106f2241c4244ba9810e07d256ccb9d15b12e5e17c82fb0702241a56cc4fd10b60bdc17e88150386154a56bc08f06d119261b5837d0c91171e17c82fd0b02126a1f0c2f905f60bf42d885b30b6e16d443388570fc6213431683e10b8e16040f6849a918f2ebc4264831918e1732417c2fb05fa2eb2375c6eb0b990dde1b58377102219263c7855182322b6227ec85b106206f427e885f09922b5a27ec85b10620b24417855117522bcc27e885509c62e5c42b85990c922ecc5e1c5fd176f1ccc4a3895a9753216c41881bd05ee0bf45d44bb38bb617745b2464985f60bf43248631102a219c5d6c24d0c592e3e2d985b7171d2eae103881492d7009c4b54b8f90ae05243f148319062216c17b82fd171e20540e18ba982b215525c7cb9d1062216c264815515ad20c642d82cb058220c42858b8f102a2e8e1038a3110bd2e86104878e94d70a54158483190b60b24165883117462e843fe8b9710ae113427182f705fa24fc24e84c910be164c0e78a6a9747085c5d0c60b102a19745cec20710bd2e5e25986c6972307ec3f14b8f897e070c56b4b87822611125bfc1a915152d9617e82fb0c4e219a545c4e91242127c5454b6383f61fca5adc7bb132e012a59acb3511ad2d4e31b8a04969b1a5446688e10e6628da5a4c02f102d2d160a781f08457238c48e8a6315d20a6c1154b43832614ba5a0c897114a139c4554b378bba25ea59ac51115152cae2c28aaa96531554171854e964b0f241bc8b0496470f245844b1392361732588c61b031e185a587c3a50bad2c2627688ed8bbe167439d88ed0c052aee2788aac857b0cbc15e46bd880e0e3422145518a0613cc5894309874a2a5216ac36d0aa109de3198aba81af17dc2f985f5101500e61e4859b0c6a17742ff872d123a2ccc1b68703063a16ec1fd83510e6627cc19b8737125a25ec0c789ff01ae0bd400984270846014432f86a9053e0b5401c86bd0a220c22001c2770005154631f8550959b18fc5bf490d8b762432419c633106527b61b689ec941b166c506451585ea145241bc2ef106d1ece56c87b2939b16ec4e6484385e6210a335c6330cd509b62cc826c9587166c5d44abb8b322caa550c00517b125ce1b68baa8abb15745c745e9863e25ca230c63308c105ee003817a81a717a4069412383a2048a50cc5af14312a4622a8acc951b190c55d46ab86de1aaa53fc5a916c9256627c8bc2905f13dc587482988b2)) (q (ReplayFast.packedGroup 6 0xb42df8795071e0ddc01687990ac62d5c2e985d70f3e169c3cb84c710ae1e6a155ca5510aa2a641c9808f0ba6175c2bf857d063e07cc52782ab0d21027e32588d0805b12dc4d4892f096a0ddc4c4802d049a2cbc365809e931324bc1bb8b8691a3139c4c488d0931f023c4db465b89662ec2326c4ef0cb1188e2fa840d0c4d05be2f5832705f60d2c15089a11542241a008c16f002215963f8834583f6208a16dc1350e2907a64d5887282df00441bb816f139606663c285c10f3105be25b801102de2e64300417380161c5a0b7c377139600b63c285c30f25004654b8377005a1e744118199011e23dc1bb879d0332023c3bc814502de00420b8c5850b0607cc311836282df05041bb879d03320dac1c3838d10e622341bb879d0ace15a42ac8b9714a21ee2008c16f004202b40088117111900463bc83770f3a06640a2801102df023c5dc804b0b16288a008c3770f3a06640478901086a0ddc3ce808f004e02b408487b9009a03c40a08777107a21742b385630ad215640ef868f0d2e157c33488eb0e2a10ac0328075046221cc107820d079602cc057833f01860b6c00881710cb605bc0b9893483330ddc3ce87790ac615a42ac8af7033222ac1a2808b010e2f7c0108953153e1f4c452864d09d628020ccc199111a0ddc3ce8345014a1de41bb879d15ee0d140458bdf010e045c01f87b307c60f7403f419986ee1e7457b88810ef2158c1a281e90116021c4558bdf0c9e06644b9894a8333052401089530fa615942b185590972282417b88a5133e0aec2758897050e06642fe41e983d2263c1a24a9f8d7e144a4c7c377014a1e721a2caf7029223da0f4c77906ee1e7457b814911ee022c5ef80871102159c2b485590972009c17b82bb050e07a40ef88730d2e0db44c741e98bd616b45ed81e9068a2a7c38a4bdf82922ee402585890a521caa5edc0910e292b6e27e8ada80c31534030854e975701e44394867873a219a016c02d06ee2eac4e585be97730c7c33a81da975b009c4ae4bab973a00025d2c3a516ad047e01f811e8b7f1e4c2df87989743008c0254a9797422a5c45685bd0fe12a5e54c8a9706ee2e945d54a99953216e42de87ec952f2a5c2de85bb0fcd2eae3d085bd0f092e861bb8ba1115a1e742dc85bb113e22040a4808f11ed2e8e0a284fd0a492e861bb8ba117460e4c5cf4ba386ee2e841c78377119e29525d0c855170f2e1c5cec3a7119d2e5e0398714971f01cc3874b878f4216ec3c9485590aa16e42dd887c94ab1e842dc879886ef2494104891106ee22b41028823049a024452a842b15ed2d96206862a88571b942154a55841224944888377115a0814411824d14a929060a48a4096b719243164b278bd6189a395c49b0e56125230fc3d10c3d2c9629184590935232646487f296070f641f4865895ef2bdc2d985b510f92bde44085bf113d2bce1268091044204e2576c58902922ddc24b4a41948207c256bc64b14052a862068658953704dc3e94a7d88aa29042c64a6b87ca273a0fcc25703a607e2520c14916ee2922511c41106c528760a2804a8c3f0f6c1c0861f00160a044834a1587b60e544e449e78016003438649dd87ba0c9c1c0858d16762e024e7c00b001a1c824dec3c111d90a5e14b896b85a6002c006827e92cf002c00686fa91a315942ac88d09257075436c48b5916a22aa480c1d3139d23c60ea81d70e41231e27f830d0a99219e255845513ce1d5419483d70f15218e290804a90bf192c4b948578c9609b242ac8a30b7e2212428c8890b821fa2426c8a10b821fca424c7e50b8221ba417c7f304421efa40ac8930b821faa408c3e510751ff640885c10ff920463f685c310f9202e3f785c111391ff62df87e685970c9c1654047808e2d6a339c0470ce51f8e02389668c3f011c30f47c7808e2c0a233c04708cd1ebe0238aa087e3011c1f847ab808e29023c7c0471535152602385488deb011c5dc46c7808e288a35fc0471439002e023800a801b011c0064691808e2bda0bfc04702fd19d60238aec8ccf011c4ee4649808e26f20edc04703b517a602385e88b8f011c50a4551808e199a27ec0471201114602388f08487011c121404b808e012a1bbc5bd0b6224943f885b9113e16ec44083c50b6224941bb88ab111a114421a86350e9e16ec2d888810b7a1fc42dc889f029226ec455899f112e263453e44518b6224942de87f10b72227c0a489f507c10f160a484b907122c9c15083c5092d0f861028822878b116c38a43778b7616c449288810b7a1fc42dc889f029226ec04e82051046088c03d42fb87ae0f9432c42f98c6a0f1217bc05b00c20592165c3830f150b262f685ef0cb10b0641286f50f4d080e54a88a681af020c024c1d303e9011e023804910be0b242dc85bd10ae202c3f1404987c2011e27e80470596217c06b88490b2a0124428865106f21922024c2cb10be13f4160849d0946215c02487e304061e3c1d1896a85830b2c42f80d71092165402384fd05821e3c1be85cd0c72194c1018867102a20bc3f142c18596217c06b88490b2a011c27e83a30aa2205432982010b9a1f8c1b782c081af035c165885f17420b2c42f82f7109a0be45348af285ef0bdc165885f09fa2144328804706e628e4535885485ef0bdc1ce878e85ef0b2c104885e81af035c43182f705f60f741ca843e85fb) (ReplayFast.packedGroup 6 0x1cbe4c38b8e8d0b1a14103894a8dab01d438a46cb846208cc0f584348d0b029434246c1804e132c35f88d08d63073c57a8a8c8d5f2c4c3a04685866a190c1b5820712820fec25387b90dca07d40a08b968cdf1a3450e81f68b830f2c07c8643127615b42e0464d8282188e10387148b87167c44b45c18b461ac22d3c019174112361fd86aa81af20641fd81490e0624742df856d0bca0d4c06b87f6815312342d3881b104e18ec2cb814906d6170440c80a90fee073c2f285bf0e7e1d143a086d51236173424e839d102e0c742b3866f0536112c24b40a98b4e206c413848d0c76170440c83fb02920dac0e98049063e1eec041808701522a7c410839d102e1aac4cf8703103a1c6c51c45c18292023c4dd8bd50e1d16fe1fd814912f6185c118850d03e2162439545a7840e12322b4c6af0d09159e1fd8b828027004c00b8ad10ec9152603c8548891b0e9c411839d091914d60a484b3092e16240fa87bb01522a7a246c3a7115a2234321836b091a1ee44a083fb094d12361d38535011e123229ac3a710e622343bc8149004e12e40b28535153e022c2464535874e220418e88ad07f6190c0a4836b114a159c14d83510da61d0429a8a8d175e22aa2b3c497093211645a1455980e61c622a4c0730e7912b62ee83cd0b3a24a2253c873134e0c74358448d80e61b945e9871486ef04242f443678bda2dea097c407011e0e341b1858306ce007c59389d5033e2b6c33a4011802217140978af70b6616dc3f683770f32023c360848d049a07cc0eb81d50df51236008812f0b661036103881e85bf023c534807516ee26d437d417782661c4a097c12f002216dc1bb817705be29e21c3c1350e25066610387da82ef06640978177049a1a343394177829206641c3808f02ed0e1e0088377054b081c3c44199825e00442da83770f260a94126819885bf0b7c3c242f990a218aa16fc3910542009c25c870110520ae416f8aad081a28920bbc9bb03ea07540bb870e854b00442da8207103106660168091010e1c320bbc207002105ce1f2816f801a05ca097c0110b620ddc3d085b5110a2934047812e829b0a94534412f829226ec49581f481c705245bc8a48805b05240fb401186ee004401687790f3a038c57b889f0b72170445687f1049a023c0f981f70b0a18ac0bb84110d3a012a071c377005a1e743bc801101c622ac09788ad0332045408581190206027c32487b9111a14a45e7816f0c5a16042c185f50cb210540a688a50b8e12cc594414d87ea0f3407885630ab2192c494836b0542264424d8089029a1c520ccc02d06ee1e74253834d1282129c016812f115a0ddc3ce877900220664452851d05f219241388021096602b44dc80890e290be62d38274833300b417c8897094e04bc45680e3115600442738199048e10d41c3888d137a25d21c3c02d01c622ac17c889709ce158c2b485590c9628020ccc02d0332129c1bb879d05f20a8425c8bac833300b409788ad02de129c0cc865901c622ac17c889709ce0ddc3ce86cb0c96223452e89d485f3129c016812f115a038c45583770f3a00442b38563095a094424688a505f20dac1c3838d10e622341e48548891b1de42e3848c85f300b41bb879d025e22b42538011095a094417c44ad894e00b409788ad0ef2004413a84ad114a14742d3c5c7082218b2256c4a7005a038c45583770f3a12b41b58387071a21cc446864b102912b6016812f115a129c008827506ee1e743bc84ad011a1f8a256c27508aa02b425687e3158e104442a858306c512ae0a487c6894f0044016812f0b4e22b2246c51d094e188c2a78b290c990be622a877909560a843fe872f10520be43128a250cb10be625582a105260ada0ccc5f516c905be2f98ade82bb13ac538412f805a038c45583770f3a159c2b185bb110204bc1b58387071a21cc17c888c825f00b407188ab00220ddc3ce85bd0fe216ec440898f086a023c426877902ba02b4348805900b61b940fa814f0e2a01d4197807310e6293c3dc8491091a155445286330331038e1bb802d0f3a16fc3f885c31282004401683770f3a2a5c3bc85eb179e027c2df87f10b86038c19a8881025e19240b7808903bb088c03f416f86ee00b43ce8021015904be01685bf0fe2170c44080110ef20ddc3ce8a970bd62f3c04f885681c722042f5887301c616b41c3816f0a46116431486270b1a091c497808906be07740978b24925f0e1c4c848d193721c5242bc2750c5610443f1485584ea18ac02c88518822012a2dfc011152e0ddc01685bf0f3921363bc81150d2205720e3c1c70aad21260a487c702c920561e4880b8ace158c26d47fd88aa12ac51d872f0046067402545a79102170c3f8824d06ee169c3ce46cb8ac615a42ac8a008b7f09342d3c15d010e0e2e3728b450e290aae3a78a92854b01d414041998e9e240a0aec6e503e5027e08a8103009500b60088377005a0aac0cc809f074a2c3c08c815d0ffa101c1c582a5088d05761d285d30afe0464587824d13de05740f8409f802206641d3809e8a93192c26d409f83320ddc01682ab11ce2d5c2e985d70afe15e42d38549102a2124428884d079212742b18559098e027c4054549849a0c7c0f9897f03e218ac047808b033a105402582d1022a14b42a4827483330ddc01682ab033216fc12686cb14e615e44ea46cb86ee))) (q (q (ReplayFast.packedGroup 6 0x2a43a2c207040a1e72397c597134d1c161bf8a890f21139627289348da70f3c3d8439f873e2d5a054c9cb01521b2c35187da8d97081c353c1fb0fe11a8e0ff88228d43169433e46438a222a2a28bc1990fe111ae2d0846a8607116c0ec8854857f20dc28b82bf0e0a0c0c33045c38b3a165c45545c18fee08743d343218b460c8216ac3d714d5035e2e18872815302a447380d68153009c05482d501af035c42645bf80e61b62253c5950b2621b2214c37306da21ca19fc6bf038a022c2f48bc885ab233c16a40d78152035c467802701ae2d3c06b80a905ab2a3c19f82a305a90cfe547808f015a13342ea857f0afa17a41b1803d00be105c55482c505310b56266895c81af035c3fe41a7826a1c820a6cbb306a5047e04789870299035e054811f05aa208c412863b0b2e0cfc0d3881906e6035c38d872d0e9a009c3508a570f4d0cfe41285dd0b2e18ec054881f067e1e9c52b83cd0e5a1ccc39b891d123624b421482a310320fec1b980390e9a2ba421188170942208417f8857103910a604780270b8202b440b80f106f2136c4168426867f207c2ee863b0eb202a44ea82a310320fec1b9833f010e022c0138039102e0adc25388b310420b662e680c715d10b5608f80a90c86081c455859d0bba0b540d38881007216fc439873f11d2295c4d542d5915617742ce8643113e0b54151888107f60b643dc80f914ae0f343968737123a24b45748429004e229417f84cb05710b66455803917550b5644f85dd0c86023c4ea86cb0f72009c07c8a57015a1cb439c891d0d4e27ac45c861904de0fd4452850d03460d8c26585550b16288a08fc0a9023e208c3ac863b0b2e0b540d3881907f60dcc06b871b0b9a009c35087a70d46205c2e0808705b11a863ac872f00e60b66045841d153e274a16ac5970c761d64054881f05aa0a8c40c83fb06e6009c16c87a70d46205c15b881d0942173438d8703123a1a840138759015a01d438789770462037c50584a710411a8e1b98597079622dc36289f30e061b8c355890b084d1a86041808701160d4c253856d15d220822e0c98707ff01d438742d98c76165c1fd837305b10cfe31d859707f60dcc0138765015a1c6c08480fd123a19bc118874485b31d64512872f103a020c25085cd0e361c0c35589c485ab207c2cb80a9011e27543d38027015a03c416a857d0b5a16ac1b18817103a0fd41bc83cb0942109c1ff85cc85ab023c0548027015a28ec09d878f0536261c2cb89d7029a207416c8816823f0b54054811f034e0524321820711ee22043dc808707f603e419f80270972219c5ed8165112e08c40d185a104de1a84351891d117e1d7220ec149133d0b56054811f04c6069c0a4820711ee2204041808717560fec0a48643063a0db41a986d30e822a3421a81d3121a1434499872a834f0524047878f137626f208fc0a9023e163c2bf857d0b5a16ac10382d50f72107443983cb01f2227c44b844d063e023c3c783630d9607cc0fa829b07ea03b420b85c102760514013804b058a02b4026805f034e26c216ac5ad10e616ac44b889f0afe2754151888105aa229401384cb12b90dde2bf83770159275603989d4894f009c25349b58a222dfa497c027056f0a5426282b68e0f1de444b84c5056e04d413f46b1826a1bea08fc0a9136a009c50e811f083a0a8c1318207113e22043dc8707010e022c2d0892f0d6207ba497c1d3132e012c42188a5125e1ba448ac95312421f4a421c4cb12551c1e4c386d4894f132c35f89b912f91076321893b07f6081c19fc87306da129a16cc44d09420de424289150b99047e50e808f0152009c05689b508be261c10382d9023e10aa16cc08f130e086c09c41a78eee20f4321849d0996121445286ff0dee238c37c85110d4e236c38387410c321874137856d0bc210740d3833f10860b644f24a3b8092047c0fb4a1d936a02a403989d500f2117c4cd8207113e2204439844d063a087421a85e5039e2be454649b584c602a44da8a1d05462624512c027098a04d415c82b712fa2cec04380ad1447017c2f44a1d815226244ebc027011e02b4500811f13ae01d40984a01811e2eec0f949d7898a009c04780ad03a617c42f4805f057601fc237806d0b1926d613180a9136a26224eac08f0f1e26f64c38280936b009c03984c5026a25f2131c01b003a0104021868d0092098a4c4c207112d24ee1038880925f1444471891d17c2290c505492b862e0ae2468c5a310dd1e3e047878e90230f5c40843bd877a0cca0cdc08f064e2eec0cd81f2826317c42d681d3011e0c9c024831f051e04c442a4857852a12f415848558be216b42c644a7894e1ee21e1c3f9078521462aa88a481530e9c054435586aa17fa054c0a9109b237c4134829915224843eb40a9874e02a240ac0730df5047e06f811f04c502a605487fd90361a16103888c88fb01cc39043ff925a1c92054c68501520fec1c8881881531a14411863b0b2e02a440f83ff0106023c043847d1032208c1b586ab0e061c6c2e684a1103a04d438743ff8d0a02a440f87fd0f4e0e441ff847d873a205a1ffc819104618ec2cb836b07960c745ae833b0d8a1b3446d891d12121c742e6847d07fd1ff634288230c76165c054881f06d60e4440c87650e3624743a2823112ee2e3a3b2c5cd0942207409a8b8e8e8b27c455a89d70fed) (ReplayFast.packedGroup 6 0x141c4ce43bb934214145e0428f85a6002c14740e78fbe039c1dd84148b8718ac314840b10c5137e1dd8938825b137c09644fb87ea27fa0e8cb070bba21820b5c1d102d627f2215c0050e2d0e2e103804686130a444b543038bba29b2037c36900de0efa13ec4fb08ed011e1028046846704ec38f4203817e01ea0f5c59909da1bba023c04706121a9a023c3090f3a080c008861304ce02a40f5839900ea1de401387150262066c4528047026a225a0cdc4cb0d7e26e2023c3090f3a009c10180110c26099c054839900ea1c5409881330fa61de402386410336227c36d8b95071504c60828bc8808f0c243ce82030022184c13380a907ba0e6403a871502821b943bc813102661f4c320889f0606265c3dd8047065213f418a8b4a8297052c0fb41eb86121a9c184879d040620cc184879d004e22ac31b85c30022184c13380a904060e6444b81eb046610d40e789770c9a26345a087d304fa06f4289819b054508ce11983090f3a009c31b80110c26099c054820307321de412a825309fa01d405686c1011e233c45284b90e0d07ae18488ab112e1e7401386370022184c13380a904060e640f58435039e25dc326898d16821f4c265827d037a26e4289842b054525de18485c3154507ae184879d0022184c13381eb015108ce184879d0022184c13380a9046208cc21a81eb83a607ac52c88a508c2227a419c13500ea188a0f5c3a3004e07ac52c883284d309a444f42038612004410188728fab1f5409980750e3123ce48e8b10895313fc55d439b812201d437d43098736239c1cd80110952184c13380a9061219ac4364309973a004425482670c2602a45d2887510de0c24230887089830e9400880a887370e6c2608b570f3d13061cd801109521e442d488f309821e5a479c39b002212a43c885a90baa173c264879908c21e6a1cdc01109520e6c3c84017850e23ca00ac017002a12121dec0bf010101c603883bc851f0034147494d802212a249dc3a70b9d15a62b4829c895b18d425649358b5e29f2023c1d3008d22de1b688b68acf0db42b3470189721c0215fc2f5057d24ce24f8b34922b16b44ee44698b3228da18fc63908d1011e18f8046921b16645a648f7893e26b2320c641136922de2d188b6908718d452b45678b76159a380c3910e011d762ca8afc8e0b009442146cb83aa2d12326c59d16a518f631a8b368b1f106c38242d587ba0b5217ec5a905f9154624e8a0f1165149600d8095009512de0418ad0895f07ec3c243af960e247c1d744a9840a080a131c5550aae13c42984235812210aa101c2350c7a080c13186a6867f0f7c308426982921de437281f50f76028c54f42638406099c3ae82350c7a190431b88ab114a1e7413184f90b56154409b81350dca188c0368073044e17c42c6426384061d7411a863d0c8218dc45588a50ef21e741d1802709960c4c4d286e5067e257a101c2350c8218dc3ae8001074a2d5c101423584c61b2c3ae823504c609a429283a5095212bc5ab84b70baa163c2bd886711ee2d8c01381fb0c99242e17f8aa88c9b1774273875d16a61cb448e86190a1a193424a426984c609a43654833854609f2134c83304c61d7418488f704d207ec3f648f783f61fba134c26310661d741d28a8f0eba0cd44cd886704d22e945b1486783f61faa419c2630a4b099c3004263840e098a016c02d02fe02b21e2c1a916cd098e433875d0c260cd413385250292098c5ce83a30972009c1e288f702ca021c045899f0d7e1b6c4fb852f00960b1c18a89b08db7052425c86da8e0f0524309826704c617742738b530e5a247430c850d0db71cac58e82848a4b219c11a875d066a1b6c013875d0746227c3bc8833011e021c151870704fa229448585e5086a265c2928133136a1f4a485c8b90e7e258c48a48cf804e0e8c44f808f010e0a8c383827d04d22292419c77911ee02b40a284fc8db7184c13382630db60a8c33583a5099a2eb236dc3a5138e023c2bf8ba303e91a6617f82b289530e94254466b874a2a3a234c8b9018e2b2213ec4cb129909a624f826884f309e413e848084d3139c41942358eba099c11a826908d218043f98207174a1fc2234c26910ce08cc5e6823103a607c41188233179a074c234868d0eba05040a284fd0cd6055c05680870c4519ae0e980a503e5149627e83a3004e02b4033862288d31d741d281f316ae021c048871884d308cc5e68269046a1d7413385250c02081c3f88309074a1fbc36d86990b3617e446787eb09ce19ac50287ed0e721ccc39a8909128e1b0c2ea81df0af615cc24a84690a1a0a1c29e82ff154d233e1c3813700e608ba34cc4c30d311b6e11a83a506121fbc36d823102b227e40ab81250c9a1c4c394806904211b6e2bf8a8f0baa1a663f584b70fda19ae288849f0cd519363a98147028613f43bd87128a4b08cc5e6823103a607c4433864d04662f34118875d03d624ec34685248c9b08cc5e681d3046209a43ae81f303e2021c09283a506122a3c0a4800f0d321b6a292c31d0bba051427e864d010e01cc10387b9079e136c1b585248d331a6437d4867840e2156000879c909b26342768bb68ebb184c133875c905b0cbc04983628d6b156c35a475d81521d743c7418d831a120a3fec50710751e3e3c482090002208a192c3250dd91d9614483388ebb1d7405480008ebb)) (q (ReplayFast.packedGroup 6 0x2274449897114711aee35d879904121aec49949bd842a1ed235dc0750df601e435d841b137a07643f649c591ce227a0ecc1d90022050431b89f5015126f63da87cf0f5222740fd81cd103e085c4508bcb0b751aee35d81330df51aee03a879904261aea3d4c7a9136b2e4444f47a98f5226c60ff87ec85f3192417c49ad8426201a4d5c217100d1ea63d489778f32082449948ff862e00fc265855517c61bba3d4c77112ee207c0e188ff08be009c26589b912de027c4d687a9135526b60c0813893571ebc37d49a1838627bc34e809f16562ee247fc893097e23fc44f89a104121e6440ac135102926864bb881f112612fc4d087ed11fe227c0e181350d6222843b889ab100e08243cc898f10fa26c44b7809f0df627bc4d649b183a6008437d8bb9135b228c01c807510dd26ae4bb881f11261ac410589a7826e08b24d0c1ff13411ac635889a19466227a358c77103fe08243f687990d6226660e184f9010e25e404f82750dde1a424c0c217114125de103889f12d72dc400049398bbe2f743e749338002227a479c5ef0bda259a461c5df0bba201c12388a291630f3c3ae47fd930e1bea3efc5f50be6259a3d9c22308191d8e2ee831b11e61cb230fc4070ec6187a234c96311d211a23b2c13711651cfe1b583388d97230c027455d8b221574232463d898e208a174c2e90531173e00881cf0bca1bb2259c4b315da29621b2c32f01120d922ddc3cd0c960eda0b4c5e5041e27f405780b102d1149e2e3827489ef18f439f88e91085137e4ec86fe89b319243b28af088a311443d9448b842610d219fc2870d950cc62f98526819324bc09a828080f703241ee839514a616b4198807b11520cfc469820d09c6085c11082d3101e1f5c26a84f509a6073c44d85a103be1a5447089211146173c45684a508d60a1c1a58b8106561b64092872a867f294c198807b067d08361ee85ad072a26844e4830b06962e04106407b87ba16b41ca88d309ee01ec03c80750b76089c26c82d3134227241858b81022e02ac15982bb003e0a8c24586670c51136626c811701422d5c48087fd1162199a26cc4d90892110c18a84df0fbe1ff4333875303f61d623fec4d30c5116ee1ee83950b5a234c08c8a1505a6134c1ca811907ba112418a8afb0c9218a203dc3dd0b5a0e542dd839700f61ff4169407b84460f742d68395134201ea3fec8d309a625fc283c91113661e7227bc3dd0b5a141c27b82d28e8b1ff43e145bb80ce0e545ab874480f70d2c195807a86630f741ca83290f160b4416280c914a6234c284821b044a088419f8403167a1cc4198807b020a02ea19fc827072e237a064c3dd072a294c2d688d3067e13c406482d385a60034005827f05060d2a064c39507ba294c4698501062610fc2018b0d0efe1124064839507ba0c4c224843f01c2132c35f895f004e07e20a6c5bb0e0624740a64915872628f42c58a4e909f179458d41978c52065c27047fd89ee1ff23b1c40716411c1e46d875c80b3016401f83170ec5131e41084c70bae0e9c3c746db80ce205a365c5a1130112b607a84ac876f13ac027423b8b36236c47483b684730c5c2aa420d887e038438341f9933201ea06ac23b041e035430d415f82be2d545eb417387ae05ca0afc403164d019e1068239026a04940998127025604a403386db02be1e2410483971045057e24e881d0b421f0c00480110eb201e41cc822f044e2d5c2f8882303f2209c0af81ff03be1f6c2b78573122a2064365881f109e23161a78920909f132c410434f92c61c74374891d11c618e45318ae9069e1732365c49d09661b2c3958821046214342748639118a18620afc69511c2057c41089210972207a0afc15f0966207a0fcc5f103f22ac236dc239025204ac0938133024a0024106878f00f208bc1cf86db1045019e11c81290256049c099812500120834427882300ce106c36dc011041207fc3c487db00f202a411385f703f307e412b8a3480cf213c4118239026a20742d0812b026608343ac881b12661bcc48481ff03be1f6c10481cf0f121fdc03c8399045e0f742f889150c221b6c1518129026a009c15c89b9062a2ee40334933903620745578079045e089c1ee85f103fe1f6c308875909c6256c40f86db963a2f5436584d30116237436d484f847204a40928009109e2dac498860084731c3c03a878e841b16a4411820d0e1e01d4557420d8b52208c2d68133045e01e4557418b847208340c5861889fb0b14168850882bf23644ad828709c613b441285ad1271019e0af8827103e16e43ac80a9074624cc0048067027202b40d784fc9267209c40f815f103a068c3ac870f02661f0c49988210d7e209c40f85b9155e02a40ff87db074604c2499c5930c7213a449946db8292009c0478087153e05945a186da92730f7446985830695249e471891d0e3e298c45c8ae902760a6c11883f5124d170e1e6864706a911a6276846888df11bc2c642af838627bc08d84510b861614157492b8c8a2b4c56448cf897a24aa431c117013e02a2419c59d0b422262122c1d704890a5e09b889684fb0a5c13e47658c4a2392383c3b908311bbe18b8a4a80af05fc02b81648d83012c33a85290c51170e33a85c2867f13fc19f46a7878e1d92326c1cd039e1f62130c9cf09e2222a06fc0df04c1190601282b48c6f095c0f8450787be) (ReplayFast.packedGroup 6 0x25d20aec8a10c621914451889d06462cf459f89670a3625fc4d8415b82f204c43d4881f12ee0afc444815d161e227c0ff87ed02c616ac3588223113a056c31c88a282c7058c3b2822c82c725dc3d4881f02620afc444811906ed05760ae84bf113905760bc81310f52207c335889f0c8a18e445088a30b56088c4d8815b92ee1ea440f8131057e222408c877107de23744f78a87076904c64bb82bf111205743038163057e22243d4881f02ba1ecc4bb81190ee207fc3f68223041a1f8c138808b02b604c2106c2750d2200845134163857e22243d987a9103e05744bb811907ba110c1fa844905fe16b40088a0700f6291444e861311e60834308889309c6085c2d08807039e17940ef868f0d2a2474361861b04620e5c13a889f034622cc2a0415d857e22240ae886f02c60e5c44f416382c622744bb82bf11121ea440f811905be1ecc51083190ee2070c2a542df857e22240ae886f07a2058c44e87b313621ea440f82bf111225dc08c81c304ea1dc4157824b05be1a4420c86aa82c7057443788a112ee07fc3f680750df6058c3d4881f0482201c0998aef0f9d058e4bb815d073621ba0aec8a10f52207c0ae889f02c6201c1f9889d0ffa0afc44487a9103e25dc08c87b3005e10bc3da87df11461674275855d14091f7e20584428f6b1ea440f87710fc510be15f888912ee1ea440f81190ee200c43e784eb085e157639989f3137a1ea440f897703fe22c44e287ec885f167415f888912ee1ea440f81190bfa230c13a43f382c6201c3d4889f005e1ecc15f888912ee207c08c877114420c6412183f304e9058e3d4889f005e1ecc15f888912ee207c0b1842f14420c6415f888912ee1ea440f81190ee2152e13a84bb8d2226c2217c9770f52207c15f888902321dc401887cf15de22720b1c163113d056e0ad81f687e71ea40e1881e82c71ecc15f888912ee1ea440f87710fc6009c09889b082bb22840b1815d100e0fcc2ef8977057e22243d4881f161e16742fe89030f6a157410f889d0f9e12ec276889287e705743a7880682bb25dc15f88890f52207c587833502321dc410a82130f6a1f3c1e7815d04ea090c02d83f31305057617f849d0b3a068c2a5815d1139058e4508977057e22243d4881f161e0cd43d981190892111c1e083f5085e1f7c40a816304e920562ce87a9103e004411888c3048e17fc4e088a28fbf0afc44489770f52207c08c87b308920f044508807130a1ce448488070e762282217c2bf111225dc3d4881f02321ecc224842f13051ece4bb82bf074622223d4c20713691dbe4e589768ecb20544bb466b92ee0afc33588888d57045c508420d857e222446984f507ba25dc1cc820d0f160ca44b3415f85a2057a303cba5113d157610a821f1272201a29bc5df17b90f9e0cf8530876b0afc444877103861f8c0d98271113a18e4451899d08162ae4316437793021914318889d15aa228a191c2bf1112296c3ef42bf92ee0afc3f681ff1396227a15fc2bf06ee227c1038323114200bc43782df054621f41d583730f52227432882bf0782224c45984e714721c744b1855c86471dc41bb889f040e207c2ea8027057e1ea420d83231146181c12683ef0c520ed41118415008a040c5e4852d068e19b2191c377113e1dc4103881f0baa21f41b982a30f52227432882bf0782004441a876f07f614dc04186ab10de0f9c1f283d707561ed44b38893099e28e438d87250e06247449683530846109c2b6832301e62c4441b46ab8d561b4446d88b70f661ed229bc77106ee227c103881f0baa21f41fd8373004e1ea444e86510b2e0afc1e08011136e25e4403809f0bca02b41a3886f0eba1b144f988db123a1b8c38e8617084614dc2e645d5804e023c3318979013d0fbe2f5824d0c550dde1d384cd08362d5c15f8b6b07de17545b58a8f004e0ddc04787648ffb084c3e74799839e26aa3b2c2a312b91aee1e4898a881b00442cb86510b9a1c7447488db0792139c50643ab873a24ba15fc7a91722227c15f876500221aec4688b91113e1ea444e865110de0de42e6871d11d20afc1d587b5040e207c4d687a9113a194454982dc8757004435d88d11722227c3d4889d0ca221bc1bc85cd0e3a236c15f83ab10fa0c74540822511410eae5c8889f041207fc3cc87ed011e01cc3fe42dd8442228215fc7cf0d7621bc5c8889f0f52227432882bf100e103410b88a1079213ac027820903fe1ccc3cc87ed13e6263c3ae887c857f1aec4378b91113e0de43d4889d0ca2234400881cf040e207c4fb89d905ba22842d588f30c2213d411189670f6a0eac1e589dd05ba22843d4889d039e0de40ff87ed040e207c10487990ca2004441a87710ede1274013896f013e2ae44e485e50cc621f418e875d07f61b144f9855f123a1bb4371818b01aa2ccc26882bf08450b763d4889d06f2194416e49d99722227c3d4889d0ca2276457788a093b31ea435d88d11722227c44e865110de0de44fb85ab13b127de0e78011116627724eccb91113e1ea444e81cf0d7621bc1bc865111a200444ec89dd92e217324ecc8b30a0a0a4c308858114c9275e0e789d5920a22da4e9c1cd0d9d27164c7887c8d771aec44f80010d762712499c59d09ed1aee35d8807039e1ea444e865104121e6403a86fb03fe1fb416f887d06e604d449949c99146294c4bf49338b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1674421466783822b82256c3fb095917564e5879a800b00142ea42f9800a0be232ec0051341196e00289988c9300144314641800a2c2a02bc00500ad14660028518805b0014016419b800a066a26cc00509b1187e0028a2489570014255409f800a027a258c0050961125e0028496892700142494607800a1f8a301c0050f8d0fc600283f088b7001422d45c7800a1bd22bac00516750fce00283f28abb001435f427f800a09fa142c00505090b3600282cc8a9700144be42cf800a0b3a141c00505050b0e00282c2806300140184549800a1a420bfc00502fd150600286748a6b00143334531800a19220edc00503b514b600285c684870014121404b800a012a295c3fd01a2109a23cc38306c1033e00282050e2e099c16182cd059e184c23c80a9019e16b420d839905aa0b4a294c4cb062e1902293c1c9029204ba291c521049e18b200fc3cf0b36001c0ef8697119a23ac39986b50c05001e2b7857514ed001600f84cd000e001200fc01f0ef111e62d8804687cf11e41f3451f88f223fa259c4791325016623c805880f712cc03d451d88f22ae228cc6c100f50eee1dd807a805b00b403d426388f2098a289c93b00f513de52c807a89b314d403d441d883a01ea1b3c36700f512ae255807a899311e457b44c3923201ea25dca4100f512e6576807a896b196c03d44b1953e01ea24dc93500f51266380807a892f212403d40e381c601ea24ac72b00f50bf617e807a892719cc03d449193c601ea247c76900f511c64cf807a88b71eac03d435b86b601ea22cc47916e51156575807a88a32ef403d442f94fe01ea215c95900f510965b6807a87e71b1c03d43b5952201ea1cdcb1f00f50e5e58e807a870b285c03d4377932201ea0a8c15100f5051e0a3807a868f124403d4143828601ea0a7c14f00f50a86150807a8647147c03d42df8a5201ea16ec52300f50afe28c807a855f123c03d42a388b601ea0a4c14900f5083625c807a83eb12d403d41c9896201ea0b1c4790e51057e23c852c82a711e40a9415d893601ea0adc49900f504c624a807a825f125c03d407d892601ea024c4790a55010e28e807a8083116403d403b88aa01ea00ec4790545006e23c85308033144c03d4007803a006400f877902ca06e40038a310271001600380050e1e07ec00d401f83fe006e3a98007000a010c01d8043003e1d4c02080490ef2006c00e81f703ea16142d68019000e08243a58273015a0d1c308822104e2059423881388093007c02085ad000e00141cb88e70e4210ac32e80770ee901060218041003d010e00380050e1e081c00f8b6f0ef101061118aca80771b64126868c803f1d4c3be801f025e1d6401d8041003a006400d81f7049a1dfc318863502ba1de2020c007085604c400e801b000a24c40fb857f049a17443bf863309921dd201dc77d025e1d6400f87670ea6007400d81f7046209343bf815b0ef21d643a9801b003a07dc126877f046201242ef8043008200ec003800500fa25241cb8721084a25ea03ec0190036001419a897300fa05764c1876a82b71d9c00c801b158a056c4a2876a82b716740038005007213dc2a486e6825f001c097877d0092099c2ef8753008600ec00e8019000e006c00282070ef207d42bf89c70e42193c49d865d00f61dd4136876d0986059409b81c8803f1df43a9801f003a001c002815b0e1e08143a589150c45056e003800502b61cf4024859d00221d4c00f801d003605743a5891503ea07dc3bc858b177608c41268369071a1dfc1fa87210c6227ac4df86ba82bb1d4c00e80070036001410481f503ee1de42bf824d0cba29cc3bf877500ee1c820adc753003e001c00d892314d20e14215813184121de2024c7530086010401d801d0036012455e412f840a10aa067c94d0e7901ee3d4881f00f61f3c16e876f113e01ec3e781310f52207c15f88890ee218c432288a3113a033c017886f07a20f6c4b3851b09e628bc5788b5a819f1ea440f807b0f9e1dbc44f81310c8a22740df863111460afc444897702321dc4067864904e9033e3d4881f00f61f3c3b7889f0262191444e81bf0c62228c15f888912ee04643b8831911ca258420189670a06136413a407b936a04c415f88890f52207c3b8807b114218c432288a3113a07fc15787ec80f71ea440f8977057e22240978a0702b6224c067887d00f621bc2d087a9103e0f043ae86cd12121e640ef412f82f204c415f88890f52207c3b8889d0c72228c09783e303fe1fb41f788dd150d04be15f888912ee0e8c098889d0c72228c3d4881f02321dc4522845102be093c198896680f704c415f8889025e057444e863900f5057615f888907ba25dc3d48a07103d04be4bb82bf11120e6409887a9103e04640ae40cf82620afc44489770f52207c08c838d019e21bc0b18977057e222409887a9103e04641ee86bd114618e44e1889c819f25dc15f8889071a1ea440f8119025e033c1068313088d083615f888912ee1ea440f81190ee2102429340cf841a22840978977057e22241c681790f52207c08c877105be10242e38323063211241f180ce86471ea440f877109750b7e15f888912ee1ea440f87710d5612ea097c20d114225dc15f88890262227431c88a3025e26c2106c131057e22244bb87a9103e0464318802f0d7a228a0b1c8a10c621914451889d0c3e) (q (ReplayFast.packedGroup 6 0x2ee40eb869e806b06bc226885308a615ac008820903fe081c3c687e110260a9443081d10e861a0401a8859038604d434f808712f2027c13a824100e6269a01ac631006e00d417982f505e20bbc2518b39075e121c275813f03561a0c34442a5840e204c0ff87e104121e340d7844d10a615ac2b9844b0b2e004415288590c722bd458342a5897e196c27c813504fe2efa0d7c2f305ea00442278853094206bc37c8741091e216428e820903fe081c3c687e11026197443281d1054a185a28ec45b091e2164008844f10a612840d786f90e820bcc17a820903fe1e343f081c30cba21940e8863b042e01543fd81190bca09d41188620891f00442278853094206bc37b896312421f1428e86450ca6123a28ec011089e214c25081af0dee258c49087c505ea0bc4177868b040e139c247c81304422182227c44f08b7081c409444f84121e34008844f10b2116c244c1ff0fc1116e25181af0df21d0417981350d3e021c0eb8b1710ca18e40e88ae9054b1794152444f85ea0bc400884bf041207fc103878d0fc2204c0e1865d026a219434f865b03a21d0c3408489027625420e8c8610c6207421bbc1c312a10a9610b87fa835f0bc417a8480834f08241524055891e01540d387b0815306ec0d7804a80ab015428e888c80ab02a4336844f06ee123c05f80551116132c32e845a80ab0ddc247852f0152004402a85910cea191427385cd0e3a23a4183821310050dde1bb87e88ceb19d44358685111a08243ca8075015204cc39046858cea2d3c435467586d619d45cf888c8ceb0cd410381ff1512206c35f87e885f32aac17c452f893a12842974673810e24022b1c57f1771126e0ce815288fb075c5d441a7815204cc23e415d8ac615ac41840e78a1a0572054c7cd00aa00441bb87e9091e147444680e7112202a43188673034e221c4c6849b0e71069e0d38377091e147444680e70fd2224400880a900aa18c42ee8009000a01d443c869b10d60c7423e86d309b519ce02a80870aa2176c0d388868bb718c44264551841a14be013849681cf147444683770fd2039c103881b049a12e627b820d0971039e28e848f06ee1fa40738685000a206a073c51d111a19b41bb87e90a3a2234247805501ce191432e888a81cf0ddc3f4848f003a147444680550f9a154439980e709d614ba073c3770fd2093402a859d0bfa0c1c2ed880312fe18ac0e98637025a039a2a8c5510a5f14bc44545519236251c02a859d12422b24443836b0c3d14be103865d103514764e5848e895707d42eb448f8d76123a24dc909136e1cec401448f80022232238c1491412152403d446b85ca0b8415d44638c620c6a22ec027026a01d42a543ab869a00721cbc1f513510dde0ff888d03fa0e5a1a1caab00950c2601d858c860f167446542d58b3a255a130c2a106c9029e1c1837680ab223c183888d014e16b4247881b0d221f3402a85ef07ae0ca40ff82090fd21e541308887061212942748b15050e11ac10b8803039e0b52184c3d70bde16b42cb888b0c221474271830912da256a184c1c90d8e01ea16ac59712d9098624d811f003a0eaa02ac307111a1aec348848f111e029c1838054819317b402082bf09c1015602a830900aa0a1c40d87cd111a165c2f680c902d6222c0ff87e9095605244fa8803039e0984443855109d225b423542618292126c19584708193015444680c90cea1fa2064c287069217b4163881b0b5a165c00882610192138c27a84d3110e25fc10b88911006179423140c98bda16b43084055911a1ac402a80c90d19076627a8a1882d707240e184f1057e153a0b4c16b02d103261a182d50b5a01d4390845d0ce5016e2a481da80ab223440d87cd0d6216b42cb801100b609840ff87e9162a0cac1938879073a03244438721094a024402a81d9049a08344018891124217941a7426184c2184202dc88d10361f3435885ad153a1af42c3832b064e0b0c43c888b058e165c0088135110e12940ff87e9028202444fa824d0492200c448852f0bca231424a40558282024430182490a9226e404f805500b62b8237ac09f01591af62d68b148d6316b42c185ed05aa273c1a580a500ea0b0c4c3868c8d23123c40d8221111d118e252811f089a21e41a784628ce707542c640a7860e2234053866d840e206a053c307111a0824053451d839e19ca053c307111a223c3ca86bd1116029c30381b30cea1fa411184ab0496022c0fb851d11221f0435886908a3b17ac4bf89a302be14742bf866d133919d60ff888c814f223434682171006073c435888d0d7a222c13385970d7e029c13a8231049a224433a86e78bca0c7a053c5970022027c4bc81450106023c053816510f2127418e81df0d1e22fc381871d06a617341fa83ef0f811af60e186bd03fe1fa4373869d11f209d4337804b014e132c4b746e783861524010851f00311b1e0e18549004226e44af865b0e41116e0e1802708b625bc28f809f0d83152413a46bf800a1a6a35ec68d0cbb093432e46bb84121e52358c011060e223438d88e30a22128c2cb813b09061aae2b989708d23165c564869b03fe00143f44675911a19d4478868d83fe1fa233ac81b111a07fc3f483f30042083424b4673842e200a247c3070d090e5e4e58794860f2dbc447414f829e0e5c18381f088ab24741c7822b03ea123c2bd84548cd7) (ReplayFast.packedGroup 6 0x2f62e286c10b661ba44b1891d0e3a181437d408b8aa2001400e839d0566046418a874280b709340fb809101160b34390404980ea0e7426284cb02b2058424e828704fe15d415682910242049c099829900920934048404988c2165c03a80050aa216cc2e281e10d820ba408a809f00b615240c489790342143402482d1017a04fc44d887b100a17941b986af166504fe2d9844d11b21ba44b188e30e3a120424185cd027e0dcc2b442e9873a01e4019843b0e850a6608c8349081104a600284cb098a21a4438886d069e046439483a30252022c2ba82ad05d20a6421d82c505ca2ee420c8436869f11842a884290e3a258c4ad8bfb09d2284a094c55108c2001426584c5003a127408c87290746021c159873d062a04a40998bb9069e21da214c5c50852194451c434f8b2e00742d9886910e221b43e486390a2213a44908947069e1c2c0ae853906d61a62390c24d0cba2b9c13a8415023118161b985cc88c3181423046f592f21bd2302c551004e00142668b4f16d20e9c00e895c88c3118403c84610e420b6c44b85a10aa21134002888110e60c745cb812502660ddc3e988a512421ba4302824d048222b42e784348c0b11840488b9688c31c84230843500fe1c840e782db112e16842a883350dee049409983770fa6181445244618e421c540e9872105b6225c2a8812506ee18dc10b88a5115a11844554721800a2204004807503ae021c3978873162e25e4456809f0e521c8403988ab0f7222dc366890913c2216a0f6c1ed04e91d0e2a487068e8307dc176c15504e9032e2a481c112f2027c1f18ae10302032c176415782ae00842a481f685db00cc17680ec8e77144431c831f0e5717342b589168e53009c1d180ac8ab3088c2ac47078e0e09d2390c0390ded1c1e5e48606829b053438d47018b7e01cc2ee831f001d1bee43f888513a2200237cc3b108291bde36a88728ddb10d44558b4114051b4e2e6871b123a18640ae85e517a11b1e36388ad0c6622aa363c639118222ba360c6c10ca218fc45646c1914a18ec45446a986e6001443f4615822e04140254535803a038a117c179045d037e313862b0a8214d40cf80de8a3b0e541e9883e89a3045c18a805483a30c5420441438546050c0e842438632090a076c2c5061e10cc076841888ff247423f829f16661ab42f0862088ff1854376847f09a20a7c213c6a90a390146028842688ff247438183fb0ae20d442b5847f1665126e5ac87f68847070c1bb854f004e26e424d43c7878e0cf438386e080a3014421146bf823209d235ec14913e91aee189810d0746102216bc3cd05ae23d21f8c54914f60fc235cc4cb06260aea20dc663011e106c2f446b1828e26ba228c1c90292114234fc8db12c62cb234ecac316c225ca34dc5ad05e2184220ec519009616140a881f081c7038c043841c8d2305e411341118222012a346c1c50a3d0cc60c8833085c310c417080548d170e5430846898c7e279448f89d08d0b13340d585d68cbf181c13a40b1816202cc32f468381d610c2340c6310c3119ee083811b0095031e06386168ceb121c586467186260ae21f1c31907c61b02221c4cb088519b617785d68ccf0f4c1ca80ce8cc30ca41e8878a88930c9c224416987320f445564035806a05a2272c03509c9197e01a88d48ca700d45be423f806a08fa07dc03501f5192601a88bc8c8300d45664003806a000a310c0350cf516f601a86608a5f00d4338451d806a1ae224bc0350cbd123e1878408890f121c30485810b560a4c532448983fe1fba243c6090bde17b42c085ab0016003413f8a6480b7161402d447983fe1f92067c83b00160034067445d84121e0222dc31505650fae1bc85950c8e0f241f54453820e012a1dcc315023601521a5c3b107720d2a227c3190a6111261508478888f10c402f840a888b151431344438626155a220c3a3023210221a7c49f069d062e2f2818a81ab179406a443f84ce19020aec55b02b909f6162827c887b0e7422e437789960dda130c39104c110ee08a8666887316f442743038c660c0a20dc03f0c910ea620d83a8823b106c08e43ed88360fb220bc41b082d105620d84148827106c2094055888e015221bc44100a910ce22280548863110c02a440b887e0152204c44900a9045e08b80548237046c02a410182020152082c10500a9041e08380548803100402a43d587aa01521e9c3d300a90f461e88054880f10e402a4119823201521c0c38100a90e361c6805487130e2402a43a387460152202c43b00a9100e21b805487c710f402a43118622015218cc31900a90c5618a805486270c4c02a43df886601521eec43100a90f6e2048054876b102c02a43af880a01521d2c40300a90e862038054861f0c3c02a439987b601521cac3df00a90c2e1858054821b043402a41118222015217ac3e300a90bce1cc805485e30f7402a42ef874a0152089c11300a90a961ca8054835b0afc51440378b5614141da4035806e217422d803710ba06b401a820d006e2174013849709110746150812e835f0834150895c835b08243c64037806a07d401b8b5110c100de01a81f513961e342eb84250b52211c01b81ab8742015201ac1ab006a272c42e41ab806a000442e40378b3a0bcc178801106f60f245ae81ad109500d601a8865041207fc103878d0fc2204c12680910d3a))) (q (q (ReplayFast.packedGroup 6 0x93445284dd04ea0fd407885c70cf61ee41bd83c90c9608ec37088f481030cd40a281a113de171c04041a1915a0604455879d028a06841bd83c90c6a016a0d0c67b04ea0626346854883030cd4111808082e308d444040b182c2114c13a40ab827204a437281f1048210d405580b102e2225c262811e82e322943498844816328242a440ab84821524126811f1412131405588a4805700ac058416d89d60854501843482c3046c13a4159880e09d20abc3750959055613a811304590536007879d07c2181c1258091038206cc09fc7af0e2904e6007812f87c21e72094c00f0f3a04a41f0412b85460a1204ac1490c0e06cc12587bb03ee16240758095092a0fbc415412982920834533811f849615243038ab6815714cc36386ec80af06f45d3400f80ae229413480ab08c2208c02b88a5008e22b4045834d003a003c0138035007a047a01ac4cb0069048626580a2801f12fc2308823008e22b43728bb9007a003a02bc1210dca02ac230805700122e5c113405781561c543e982db112e10d43498461045204ac2308823008e22b40a0808b069a2ee416d84950a1a024416e8625041a04bc14d805705ee261c04182310fa6225c2748435039e168400881a9044e2c0c21981df0caa1a3c34a88cd0e061b0c352853d04de108420f412785a21052090c6e508c2208c02388ad0ce629d431b40ab824211844118047115a022c38a81d70ce62ee421a8021172e1ee403a86f701561cbc4eb41218012254a082c3a507a610ca059c04b0b4e045c22d80ad053612da055c0ab022e0414103804b028a04cc02380b30cde150423e86d8815702ac1038047016602b417788ad023f1b945dc40b3810e04cc38a86d90ac60122055c3a3017a021c09981bb015605240b282cf05860b340fa82070cb102ae05e80870266188c045834d003a0c5426682b8814b13a446b89650789028e01383a30ce1003e29483170aba003a045c08b0722017e045808f130e017c52783650505017e05282070116023c4c38281057a048409380ab065e28f40a4811f0bd2017c09d80b302fe029402389cb0e5e22b448081710c4a10d405188970252127424f8850825311340e780110536137c24241279776022a090ca3f0115032e045808f071a2eec05e85e90e5102f60108117015902ce045808f048a261c0578a0107261c52057c207014b022c0478987000a1c3c04580050022023c0eb89bb065e01d409d8149102e168c01386630722106c2f4836502e2240402f829b0fee272c41180a3103a1284226848512aa1bfa051c4c5057611d4237408b800a206410389cb110102160bc813880930bbc2e940358aba257a007c4730aad001600280a302ad001600280350252181c0b2849d08c201242ca85510b66003c37a8083010e02141bc80a502420b3438685cd0e361c0c246808a814b00d4094860702ca132c09a813308c201240428379001e1bd40438083093a165419a85510b66171403f8091042a08c412680bd024e1b044ad88290b9a04fc38d887f0e061232042c00f0dea021c024833500fe04643838549019a0742007c035010a11f40074085806a0ddc09a813306d600d4094860702ca127423080490b2a15442d985c507460244118824d0482049c05e86c10b9a1c6c48e86fb105227c45058808801f00d4094860702ca118416680a5010a1c8438c86d9044218e409c84bf001d02961b580350252181c0b2849d08c201242ca85510b66173438d891d014a1c342a881f70462093412086d90ff227c44e880cb001d021623086310c8a1b6432e800e806b05540a2809f03da00d404281e7048209342a48145013e02b40aa81590282012419a8461015e257c05985bf0c621562059c4610b8a01fc036822d090e16ac32d858d0d8211b422b8611072a0f4c00540af828a027c0aa84610442060457080af0c8e0f8c46040af915e18ec31c83e3114d00d60428241028a027c056836b08c201242ca85510b6602bc01a81370442226440684a114c100d602483350282051404f80ad010a02bc2ac807f00da152402681e704820934118836b02aa056409d84610b2a15442d9895f045a121c2d5865b0b1a11b422b8611029a00d4059851c829b22a4407812594be2b2201ac5950b6600d440480b389461cea01ac5950b66073c2f281df063e1a3c34b877310721edc3e8855f123a23ac01a89fd0316186c1a0816d051502be120824d04620dac0a2809f028211842ca85510bf210fc11685bf0e02016c1e4814c810b051404f82ec80cb0f3c02dc5dd01090126230804912de027c092805b0e7a01940eb80870b2e02b458b80730f5a1d0443b836b0ec2154423085b304621524120804d0ffe073c4f085e50d1e22fc18f855f123a1c74438820f016602bc0a6863b13e218640c585cd08f60c9424b414d871a032a092c1250c0626e2094c24b11f5048616684610c76022e39086d880b701d44b7809f073a2f242a58607137101262a884610b66171424e816102b2001426584c5003a04a41ce80750b2e012415982ff0dea020c045805b0d820484386800f0db20dcc1fd814d0b99048623085c50d82165c2a88133012208c412080bd0242049c0c484e9027e1f5a0c4c55108c216cc3548a61101104fe2d984e90a221f2c1b986d2824f226c43d8895100a0dcc373412192b6226c44a86891009) (ReplayFast.packedGroup 6 0x11408e41f9894619441fd85e505b105862d68675143605ca07dc2070f1203ec2a4809102c205140b7c7af0e2d05862a480910ac207c207dc2070f12070401280fb029208340b240fb840e1e240b0816f0f36085c3c387a10bca025431d879701f60dac45d89270dd2089c4ad40fb8a22129431d85930022173418f80c70e3608c41fd88e301f61e4c2c58383045505be346847082c3081c579878881cf1ef43c040bb87161e2204ac0010a0e00043ce81a703f21e6c04a85ab0f2e15fc10b82210f0e00a4349811f09ed0256000879d03f21e6c10082ef1366088c10b83110c2202543cb850509ea05bc0b087a10f0e039c171838901750b8e31c85970f260b2456482e302521e42171c71b063a1aac2e742c9823e12ea0b0c3a507dd039e1b580bb0d920b243c840bb88020cb441683bf0862041c05d409585de0c4430884e3040200043ce8221005226cc10b87870b2e00440fc879b08be129427e809506d6172434989e102921a3c34a891d11c211940b0844b0ad60b8c204840b020e046c13983f50a3219bc3d0841906be039c30b41619366052428484d309aa124c24a4095840200043ce8221005207e43cd84a505de0c4430884e31366085c3c3859700221a4c0b880950b9a18e43d083ef049a0ed40b0841c86230804000879d044200a44d982170f0e0bbc2cb801103f21e6c2c2848714a6195c3cb8639094a13a4188836b066305c42e64311844200a434984f704e61524188840885df08041788791078200043ce8597042e1e1c0e782ef0f2624143ae42ef80021e744d981cf03f21e6c17787a10bca0cc425184928663165c0ef86391366165c008868f117e247438e85cd06d6124c57488b907ea08c4416832581221c5a177c3a107dd080600081a70f3907e603087a107161e2410082210cea088c0fc420185de13c403087a107161e24088c1c308850186265811105de13c428d8a2b0a9e01841ee84030662012c31685d904a2097c1974111864a13fc278816f074a0cdc205811103561e72088c32509fe13c40b783a5066e03843c481050bd6140410087850c4e18ac290811111b90cde27f84f102de0e942f58444865f1e743c282010f110c9618983098bd6132c2ab855d076a18ac0bf843285ef15742a942ef87a60e540b742ed89e213fc06742e9854a1e2a145c3130515031e06385cc859f0c4c22042c986521e2a112c22500510b0e006800b0501086610c8028857b08143cb42ad8ef61b7a151cb89116d06860d08028826f04dc01441539372054a14cc6350022166c1e485dd007217fc3c9872d05321e5c5c9838f0afa2a5422a879a85330f24547836b00b50a5e32284eb0a750a462d9855b0e550a2e30a8054850b0fec48e87031666062430e856f0ada11fc1a842838792166c2ff42778792166c2fd426f88d21c22093c15f01d6049a134c48b005106fe0df80288427084c014421b843600a2131c31d06da0cdc2168287121506460c88628846b0db419b42338c7e2cca0c9c5a313a9028e3ed84c70d45016625e85ab090e0e8c189869b0c22155c2a682f507a60e540c9883b0c2a146c0d6845700aa016402580a307b6007202cc4bd007a016420c88cf06ba1634035807e832b087c0144187830e05d40ca8130844f13a40dd41f7872e00020f6c0050001079e0f381ff0f45079e002845c8377088401441a184260884406418f8d3617b42f780cf14a506361c0890683130fe45ba4181831e0632088c101022105c6393871d02db24244b18abe82af0824420414d829a088c40b414d8446019a0a1c00f0fe104fe30389508057051c4a8402980521efc0ff802a827314cc4a784cb0a9d04a615286608247143458c40538a76014c29c40dd82ba1d6a032c48700c902ce18e83a3007e23bc05940c381ba012a014c0290185047e0a4820d023d014e029864881f713dc11981f081c3148c33d843281b704ec35b814881871f0c103802a81830fd41fd82f1054a02de189840a815708340a1408187f2178c1e18b1100a214ac07d40298056082401440658b560c22015c02b013a00043e9402b8f06272c3e94029800a1e0a007c00f027200a40328081007a2acc0154081827202ac0a08145027d0196126823480571b9458b4029801e04a40a68139015601943ce8081005212fc0328873052a00ac2a48025062e14a415d8383003900ae0a0871500ca21cc14a8145046a007429487ae805321cc0a2813b0eee20f444b85a1016e22ac2d682230442085c3dc87d3086a27843478697024619a426581890a3e098c058827500960c3407a80e101b60b24398867f0cb2184426783c101860304014802a816f05140c480b1031222b405b87b902ae22b205bc635042a087c21a80b70fa5055e0ab81708103003c094814d027202ac0a2813b010222ac110813b028a019404088ab114a22b443987d302da01dc3ce416d8b5a051417880b1042e079c21a8693112e121c3088755065211b42c64081914a22b42ce85dd0c66020412082130fa613ac2fe872d123a2ba411a888107f602c2040c59d086a276c45688a50102225c3198537153502065af830280cb04ec3ce81811156020445281a1115a1b1c0328371110205b421a81bb043e2bbc3e941bb91561ee411683cf04ee0a5a0b6c2410469019603287b9043e05b43e941a181020604455879d028a)) (q (ReplayFast.packedGroup 6 0x27bc0ff84a881c3041406f80e1089e27ea082c60f00c30d0c06f80610232065c0828309072a25ac32c80050841018606f834300c203841da852d08850186030834301be064433d8105032e25ac1ca82090cb10d0e06f83190a6217ac4fd83b5068506460db890e81bf17ac4b5843d01be107c1ca830f091e064430a8061040a10da20fc197083e20ec005800d12d6188a0c8c5210322154a20fc43d0bd610fa06fc43d032e17ac27f8445040e107c41d83a501bd111621e85eb12d619fc21fc3a507a6037e218844701bd10f61d18061040a1e3a21bcaaf104510a61048822884307fc556441f87a60e5441d41978bd6146c0cb8626883b25ac28b896b03fe0d1217bc207102d065e278851b076a0bdc1da84f10bd60f7418c899d009615ec0cb42b385520aca140c001034e04ba13fc27f05022a1220dcb49104910561b58436880f1f6c10381fb0cfa1fc2201c04710450fe6286807c87df14b435f43e387921d1a1a4cbc50d350cfe24c87e6843b0cd405f845f00fe03ce004808481470aac1c58821014603cc1b5837906de0c4c40c81610996009c1df81cd05761284226833e81e70e2c2d080bf0eae0cd400881ff0fb605841a6821d0c7622dc1fd89d501561b142b781cf01e603dc48e834912f50876090801d029211f403f40a385560e2c41083e303ce028c1bc83f881470aac1c584030c760874410844d039215c42b5844b05560efc40c80a307f60fbc0a4829b026214344e6421d85560e2c201882107c607fc1c587db10420584013834d043a00740a484b116ee1eea10ec02709960cd422f821d094213644ae421d863a18ec0f3838b0b4200442e6871b0b9e087424d440383ce0e2c41083e307f30bd435d43ef8896113429343e3871620940ff83e302c200e409243e389da0dfc2e5801e867b07fc00287f2821b04340f342ad87f60db4288863f116e02ac07b86c513e603cc48e86e30466282c19e823d0ca5008601082ac87c32f640f343db8b36077a1e2c96b02ed0f0e2d285a910e9036606c8052863f1024489805485570aac1e188ad03fa1e8418f83c3115a0f145b788ae878b0aac0fe87a1078622b41e28b6911350f161e283c9078622b44b582e30b460aac45481cd09ce2a921e2c2ab03fa1e841e188ad099a19b20cac19503cd0f0e0ff82aa877f0e4404643b3804e0982192c4cb04c10aae1558827064a237a10cc21903cd0c961558827040a1e84266832485570aac0f687f4842b08540f3439380f2079a155c8ad0fea099c10482aa80e701cc0f340b38746009c5e480b2871308740f340cb81960d341d185350c3d02a65e480a88447088c0f3437f8b3a0f3c332437b8b2e0de45724375844a079a089c11303cd0dc62d88b00814f0c9c05343658b62177428683230d0208c4058435f825601f21aec5e70ebd0d460de844281671c7446d871b0e0602ca0f3cb910f72079c10387a6816702cc02541e79722079c3dc434f833e18521a4cb11047d02d605a86790a5d0cde276801e864b13042eb431f91ce21da188c1cf0b46004432785df07921c4217cc08b0fcd0bbe07d878485cf054c0b242e58dde0b9c29442e38c9605da16cc7490ea200143ab42bd8412000400742ab904e00143d04187801a061a154c3491715061e00582050e2d05e615e881c80af05e40c3402980ae00a201ac179006905560bc8154815302a401442a3896a00a2096c179025900c6018802885072694014426182f2257a0d8c1b1005100ce0bc8032830b0614014424182f2142a0dcc1b9005105d60bc8174845b05e4116422b89e600a2114c5030051089e28080288307060c01441bd837a00a2110c179045108061c6843082bf067c0af417784021e6c0bb82091149087e1038820840305dc45282071042001424441d9887e00a20bbc9250ba9055e4e588a481570f2c1fd82a28127131421e408d84c2009c10680ab0a9502261b9836b03fe024c04587e7004e022410680ab04c2152a044c36b06f20dcc04981ff040e058404587e70fca01e43d180270b2e055c04680890c0e1c4c0cd89b90fde13143f5813312421bcc4a389090e6616ec3f9821713c21f62099c133005105ce0bb802882af009c03c80ad00ea1e8c04f81030e2606cc0cd89b902661fbc26280290fd6248434989470fb21ccc2dd82a88127081c0ff837f0f1222ec3c281570f0e26dc12080930649055e1bf81ff0f0a22ec01f879f06f21e442e4859702ae0aac3c0415783fe1e1401f879f0bbe081c3c48493043e00a40b981570f2d05ce2cb84ed1785058604587da829b177c1414125805e1aec3d3411d87a220ea07dc03f16de1e7201fc011012a00fc2c787910b2a03ec3cd8651040e1e24092811d0b9a1c9c484821713c21e1a092c2070f12085c3c3809501f61e6c328803f0f2216542c78124823b1294164879681f7081c3c482230f02085c3c381c301f61e5c01f87910b2a02542c78011039e27544f087930d2a22fc470871d08e212844ad85cd09c618ec37787a114a60be207dc2070f1200fc3c885ab090e088c33a809501f60b942ba83ed076611ba07dc4bd09f2085c3c381cf04461e042ca8095177e16244ea879303861bbc1f8403f840e03ec3c48597090e085c3c38335002202541648295098a05843cd81d902e60b2c0a68793117607e43d0897f049a057c2598275007e) (ReplayFast.packedGroup 6 0xde01b83d90c16182427f822303920164030839d178d0186238896b0a0d016615f82c3068e0abc19483770b1a01ac101403792d611c401b834706ee141a01bc47107b2151c305860909fe0c8c15f800d0cea06ec10b81c9008a25ac5da81c50766119c02583a9065a103c075806e801b07243078037001a0f6201bc1b700c1003617f8045006e0f5c05383e503920f040dd821712d600340ba80c9168e0bec4f382c3001617942d8863b01820dcc09583f91279003601b83d707ca05ac00640378392183c06f8223042e01144b58059006e10ac0f3828702a2072c104879108f215d41f941cb808a25ac10b822300b200dc0f3842b050e054439781c90c1e037c10483410d9a24240ef89e1039619341f9878682a31cbc1e08873086a073c4f081930d2e220447582a10e7e19da02cc2230392011402c82a107da0e440a8821d820a21520a8c059008a072411182a107da0e440d88151044608740dd43ed8cee2bfc0f3405992d60164440847113bd01661118217008a25ac02c8873086a073c0c94059844606ec0ff847100b103ae2928490814f029c075844882ff08240bf879687d3085c1f3c9e103dd0f660e48a468473072411c43d59042011441243bb972210a21dac3910039057e100815e875f1434288813d859a095c18f40d98a221cb439a88e3123a1b0c09e8ae901b222e2155c2cd04ae0aaa1adc393035903ae0758354816f0d6c05b4235863a08d21d5c3f506490d660f9835906490e96099870e80c70c54031415f8686057c19240b7816e20ea1d0c0730e1d0e562bf81db0703097402541018862111c080804a845f0bdc18f40bf817e08ba1b8c0bf0d21079e05f83ec80ff02fc03f4033817e00ca080c10103cd0bd617a81e686c70f540f340fd81fa079a07fc0ff03cd033606681e6821f043c0f341098212079a085c10b03cd0d6e1f481e686ab184c20b43498c26104a00dc61300350aae31782aa8687189c15543258c560aaa18fc62905550c5e31682aa861f0ed415542dd85ba0aaa12cc2590555096e12d82aa84a30944155424f849e0aaa12ec25d0555097e12f82aa8613104415542df85be0aaa123c2470555093612682aa85ef148415542ed8a360aaa021c0430555095e12b82aa85cb17d415542e38be60aaa166c5f705550b1e2d084e48007167c001414f83aa053a0e2c1c505c9031e2d880c683f316e40fc40a5893e0292162c59106a90af62c885c281570db405541718b4205c215cc37908190a362c8892a85170e8c14542898b560eea141c1bb0359083e103820e84fb18e41b842538746134211dc1c90d6108b60e286ee819313c4064422592d60b8a0d6c1ad102d083e0ff8160818b03140f34201874a0aaa0e3c0bf045906c61048790832f21cc4928196835b081c4398205032f272c3c8419181d602b20bcc5af02520a9414a8313097a215c50d82c304fa161c05140f987420aaa02fc81d01f205e443683cd112a192c11d86e1126e0bfc05f820703f6225c3f583a7099a017c1ad802707560ae2046c39d0119063e0ff88968317009c0e18324816b062c05a820e82ff07fc00287ea82a305fc0ff81510fd505fe082879682a3001414440d7894e035a0a5c8b7128103b61e4805a81c301dc3c840df862e071a067c2110869030e0ff87f2816f0f640f340a38b5e0e6451640a18b22118a047c40104010186191854e80b306b43f2404580b201141e9819080b30184155896b0806081c02c896b00c20aac558840280b30184155838b00b2089c067405980c20aac4b5804507a619d402c82890806205c29980a3011d016602c896b00c20aac20182f301c101660618058811f0184155896b080601e61c58aae80b30184155896b080601141e986750a660254047822500f20162047c045016e0ebc04a808f00c20aac4b5840307a619d42f7853306260c7c30a80cf044e016403a834904a602840a582cc80b3016415540cf808a0f4c33a82c505ed02de02283d3016d023e0228401065a030c04a808f071a0d8a061c061055625ac104840280bb07241898121004e15541a3816480b30a241c580a3102d011602280590c0203b40cb80610556011417680cf0d3617c403c86150d2206c202cc19701da01740bf80610556011417680cf05e2037c02c81f103e6054406140ed80c20aac02282ed019e0bc40c7830f01be102421982f30702106407680eb03e618020cbc0610556011417680cf031e0c3c02c81c90aad033e022806105560af4022819700c20aac14680cf061e25ac201828900b214cc0e48282851b0184155896b008a100c0cb8059057a0afc299828d0545065e02c804500c20aac33a81970ccd016603082ab12d6011420182c7040e13e403082ab12d6100c02c81a6858f011418482c709e20bde0c7835100c20aac4b584030a660bda184c31300c20aac02280cf09fe132c22c42f785ee0a36155828d05110af61c5881685070a0c146c0a3034d0a261c5881c835b08743f54045808a13c4088400385120a340014197862607240d6404592d6011432c839503230b3c04a810592d60af448840df8afe16143084045820a037c18780610386155c2a981c907ce006c022820907de0252082c20903fe02540028aac81bf037c070c2090129037e0ff8005095101864b580df00c203841da83a50a5a19fc10480950232)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec030812b0236013c18c843300ab0174088404f84760184095811b049a08bc2e2800702ee191425284e70202013c1c68506809f111c170805507820bfc02787350d8614e428680970685040608d85c504b2097428340cd847601840958251049e093411785c50472141c1c680cd0201097608d82f3004109660bb864503b211e211dc0610256094407c824d045e08e608d85c503a2141a117c23b0472018411786850f3a046413a81b904b2071c166832484b304641d180cd086108e6342800f122208e211dc685001e244211cc061025608bc34282530f3908be030830f0c0e08bc04c80e4845f08bc3428910845f0184187822f049a026432f422f80c20c3c11c865f023208ba11cc30f01f204ac08d81d1045f1a143ce422b85c60b7418f4229862a11020f8c3930f39061e0078564809316a402440618502018410381871396003a0e8cb850e51061e4e5856482db0c4c0c38442827b143406d40b38c2a02cc0454125894a139c058411782b6041a030c78f00ce041c0d6812501160dbc18e800703a220940228177094a045c2748a5303ce164c0f8816d00c204f4192869304ae07ba030c08b07460fd4187835301061ca4030825d0c2905b636b816d0da107c6092808b069a009c1d181d1104a01140bb8117000e0bd40868389086210243bd8bc90fee0eb4100830b062a0ccc349883b072a0d9a0f6c1ff020d074600381170bf206b4083812501160dbc19b80270746041c0868bc908360e842048091062a0e02092cab1020d045e36d8125104a041c08e81a714a6045c192825304be0e0208bc125104a041c0d38007023a056c1d1836f0022294c2c9830f04021d140f68611072a045c0e841ed87ea009c1d183c107ba2d7414d82b283cb052423e83a4824b019c0924169828a05a2092c007035a079409241e7820e16d42db816083cb0f3c083815b06de1d7446d871d03ce20844a781e483cf191451c41e58626132c08383510aaa08ac11482f710760804104828b0f1102a6083811d034e04340544125835a041c08e81a7021a02a40928820831f010c15140a9820e191401883a3004e02a209ec343064a094c16f825f009504b6166813d04ae04b4108418d94a603e40538431069e0c920bfc0950f3d041e5c88822800f063c40e80071311017e1668259045d001e40e82050f2e05fc0f38899000e25ac5a7886d00be0db404588668083072411c8b29008103ae07582ce8133093400281070cf605144bc81f11582075c02b80f9013105fe342889704c205fc40e418780ba102a003c18d030e09c411d818d03ce22640f68833103a07941038797112e022c4b58acf169e21b41e4836d000e09aa138c18d04e20e2c0c3881c84e30634124881d04c3081c34288968493044c126824184ea070c303830f064a0c5c2c282e3096613da0c6c18d0fd505ee0e181c902f508ee0f388990c8e089444b41ed8476081c0f6423b832a20720f6c897032a2074102879700e604cc13f41e7831e20741038897031e207410286a10f2d047e11889d1023d072e01383a3038b1dec03f408f87a6046404741b782560c920cfc2470755063e0c687eb030f061c0f68896831b063c0fe89cb0f2d061e10480050f2d061618e836f09b505ee021855516520c64020410f821e012a0b5c25703e505a612e81f0825b04b40f8415b841e069a0acc2e306490556126831e8083010c095804101d1054e187860682a30bb427040e980860c7a072c24d04e9037e104879e805700ac04f40c9839e073440686bd0fe5030619e88aa812f160c17282e300160b0c07c836106d20e3418b80e90192093404b40a781f20d0a037c0f903190176060854709a6150c05382eb008a25ac283806f0d7e067c1bb802702a60172060c96b014e011417580e500de099c0a880c301be03020a8c96b014e141c02282eb01ca01bc0e186bf09c622ac3f886590b3a07341e8836310e605442ee8aa305a9054602282470256071c18c8185087501be037856481cb13bc05380e482570944127804a823b081c55840e592d603cc07580e481e7132c189893e81d70e8c01382a90d7103961ab832e81bf07fc0b440c183fe00bc3f2406f80de081c08e40bd8b2217743188b0481631b2c2e640a7817a070c053824d04ea02c41ef82f7062d029e05e818305d60114053824108e60b2425f81c3008a006c0ac827502aa046c20282b103a60fc400e40a792d6003c02280a7030613bc22882090f3e176c3cb40bd814e25ac00782eb008a02f41e880c909de114411580c1071620942ed881c8193061c41d40c1814e13bc26b84d304560d0c07c817b010902f64b5800f008a01ba053c96b001e0114002806f000a25ac007807d840e019a037c2070835018605e866e80b316c431885dd0589006e2a4824904e20c6400d855480af093419240418b020b9417182c300f900de0068a5300860c7c128852d049e08e4025400d8392085c0dd8037118e00340208059128501060e4839b00820b0c005835e8083010402b80c880b31824278860b08cd003601b81c9001a14b411c8555009607240a3815b054e08ea006c037001a19d40dd81c900c2161c03e805904e21554153826080c317bc00680e500b325ac23888f90a0d00de00680370a8a0c3415f8675044606ec02c80f300fd01662d686110bde002c169839d0405) (ReplayFast.packedGroup 6 0x7c0dd80028087007c0ca80028083010c0df8040810722ac4b588a680f703fc087401f818a001c008801f0b8a020c001804f01d2082404485070f3e0934276864700f6025c05640e9818a001c008801f0106000c02780890192025c0bb84e90ca205743ad833c8193010c0e18040818b007c0418003006e025c00380110b26013c0bb84e90ca2023e0448330804300143f2401f811e008400380830006013c07480c5078a10940fa85d709d215e42d4836b003e0f0c3c88225079a23b407a82d7033e10d200fc36b003e03240c9838f1105031601080c5011d03a64e580c5800e16840418003009e22ac0a181cd018a10d4166824701d205dc55185ba818b0f34584408f9722008408a81e900060f84455804f1646001a010c083012a0454001885b018a073c0418095011e000c439894b0041023e041804f066a064c4408941004e06ba010ca53004e0234010812b02020c9404f81910095020e047804f000e020c07d80df0112042207dc083011e036e10480fb15b9020e0038011011e000c02780fd010604541e2849f12421ba44a388e30e6616ec34984350f4a27d41d780da8107045404183c481fb023c0018007018a087407e8176822b003c283410989da191c06e40fd842e1a4c0f740c58446000a047c007009e023c0bb80c501f9008600281150041033652981c10c0e04ac06640fd800e023c0bb8003000a272c3f885a1124207344b6408f8316000a041c69307c100f60e184cb013609d201ac5930079000e04780830006013c0038035020e2abc07e8107094a19442748109035a023440c83731472041c25284e902e104260f381070b260f2c1bc85cd0e3a236c34f828709321d7440c40fd820e031632884e90112037201ec4ed0c8e0f340584035811e041c5578177011e009c0838083000604740628035007a076c0e98370817f0bfc14380be81bb164c25085b312d103361848324817f0aec1da82b4813727a4173408f840e081442a8003010602fc0fd809a8107020c066808f155d03361c980070006023c0f380830b26013c0d68379019a208404b84e90ca2173438e8723004e258c361892108ca083422581ff0fb605240b2812302610336047808303fe1f6c0478027014a0e82062c00304be00d2052c14103aa1eec0cd408f840e020e0838083040a023c07d84ae811f020c047809b8d42050a041c083040e020c5578083104a026c0bb80a506b502b62c986ea814b079c0278647000e000c276859306f20f2408e80b10942009c258814904be23ea04dc083040e020c003804f0006209400884a50ca213a404480dc8107041c066808f02862d3c0278003011e050c00381070b42004432a81ad0502088404d808b03a6095c1b681f309ee020c49080a50dd2143438184fb0555026e1668003035a0a04003804f0b4206a427486550fe6101c1f183c90afe009c1d387390e661cdc34389f3128e24b40be892102ce03f407880ad0ef603141df809b04b6084207ec263077e1f9a047c1fb020d000e0478003009e001c07e8109040e081417781430b4216941cf85d3035a052c366821b12120f9a07ec1fb011f000c0278007020e03f40d38177044e253c52981ed0fb605841a68375022e06b42d6808e822f041c0c784a1002222dc36288e3004e132c09c813d02c903f607e86da82130dd400140fd8776013c0838379000e129432885930f12079c2e6871d11b607b40b088b702660e8204cc10901fa012a001c099040a000c10380988007000c3cf80e5939622aa001c0990006081c066c3c5002707ec0a140038132081c42a80070026127c04c84e7009e07ec0a182fd035a0f8c39989f3000622dc053c3bf05f1000e10c80030869004e04c8007009e004c0fd8b4f0285004e27381ad06fe06b410c843503f6050c00080038286177c0e784e707c61ccc4f9872d0e060f240088599014e022c1a6836d063a08d4190801306220d74001844d07ee07d4289829b0709029e03981728133013c003810704121e2404c81ad104a041c0668177129e03941e6811d02b60224053834d03ce041c32382c50bbe1fdc12b81d300f6076c00e839d0e090396066894f02ee1e24412810704321fdc0e7811d02b6029c083859312e21d32066c789013206b40f38825020e191c2c980cd079a045c1b98124819b0e4c3c44099904a02644a78177020e079c1f5811d014f128401380188133041c25282b8811f184440882ed063e0d0c12f86f880c31fc44b587ee809f001c030804f14a601140bb82230376085c0f7808f0cf609cc0808693000d023e030804f14a6029c0478099000d029e02b815301c90266111821703de06ec02281770d26244404ac1f516a1023e030804f012a0464529808f019a09d2047c061000e013c1288095042e088c0f7811903760014022817714a6046c04780f9071a029c0c682e10c1a0264233411b823200140e8410185be0c7a04cc69305b9025e00384a502ed013e030804f049a0264120404f809e030c34288aa809f018402780970492026407281b90202071a04bc04f045e018404b81770386171408d4097809e08bc0308007012e068c0e385c50372046a0d1c5c50202046e13a81190a0d040616680cd8c0e0c3c1924097894a191404b81a30372181c18783170a1a09bc14b4097822609d2027c0cd009e018412381c6809f)) (q (ReplayFast.packedGroup 6 0x5dc00081bf07920de4001863b000e076402c849d094200aa028c02d0022000c0bb838b0002253c03c80030c76000401880f1000618ec2658027023a056c0b2814501560262016c001005a0a0c43a402d80a20004001838b129e00441bc81770032020c104802c810701e4001401980020064002882e8033000c31d80070b26000441287db02c2089c01384cb07f604e400c81650a1a128409d8291018d01460ff8010805b0004010c1bb0f3d004600a8021000600b41e280e10022000a016c021022900560418003078a00840288014804302141cb802d000e02141e284e700060e2c08380010c6a17744cd844d093e02343b0802101b22e6a046c00709ce000c31a85dd0aee09da042c02d133621cc0a181cd0792000c31a86dc8107000c02bc38b020e000453740518002000c1c581bb020d00b6000802d00060e2c083839714dd00b6001838b020e00040168051099a29ba02ac9e1143e10e2028c0030716041c00081b91336001c4a8813b0e3e1bfc48489e10341010e0008194805b06ec041400d806a1e42000c003005a003400086390a66025c00384e903d624342b986ce806b07fc010402d808600d40168007001a00040288055000a00fa02ac00307161b6a028c1990fe61f9410b82f1054a1f643498051136500b602180350002000c104817f0716015402b80050002069c1068149066a003400180010c7214cc04b85b1000e164c0b083a3004e0dbc4ae81650b9a0a6c01686fd0e35015e003800d0006000431c84e901ba0df41b780af02fd015600081990fe626cc19a83a30232013e013877b03b9010e0068003000218e429980970b62001c2748593011d00d60ff8000802b01dc3cf401180ee0a62000c035169e00d4342803503ee000c01a8011008e041c02180030b72001c006849f089a144431f892111ee190c37486f1060a0c040d288e3123a23ac00a8a6304f2062402a829d116e00840004043800616e4003800d093e113428889210dd2238c00a8279008500d601a81430006177400680070c6629b439c890913a500d601a800f028622ac0018047020e0034003804f042e0bc421a869303fa0a940bf805182320234394868303a1013e0a181fd107a1ddc0a180430006003431f81cd000e168402381070f3a023444081df0d1e247411b885a8087000c006863f000e23dc3218921060a0c040d286e911c6247438f81e30c8100d600780110006011c08380350a0e04640e54041804e071201ac00d000e00440a181cd01ae21cc0ef869511c2248410680030326220403b80428023000c0068007002217743198035008206ac13684aa8083000c00680110c6617740038a6d0e7224244e98142806b00d4008800d000618cc2ee800704da07da01ac03503e2003403b8002806b001c00684e90006004431985dd10e609dc3998947124200e444082a1022a083401a401180221a1402740118082000c0238107009e0044006863f000e10bc47b8511089a127c321805712410106001800d00ee0102027c003008e22d4083404180a202140208003008e041c028804f010b001c008899b0006003431f8047020e13a447b8511089a235c3218057860a0c0437481a511c62474531801504f2062402a829d046617941f040558c7e1ab435986210b7a17841fe8ae880a30034003849f0082001c006849f0006011c083804f872e22d2021c2a1006a01063ce80950f3d00d61a689411759007e02a82ce801b0104003801f0b8a000c01a800d0bf2176c0d385070d7a071a006c035001a007c01fc20902fd00d60208007001a007c00180350bf218c42ed898d0e5a05dc48e809d038607240e383650d7e090c2aa4035801a007c001838b07aa05dc022833c801b007c001863b008216c400385930b8a003427685db041205dc0ff838b01120b6401a849d0086056c01f84710a0d00fe01f815a808717743358737125a0f34396891d0a5624cc1fd876300a2280c11f403f83860eca006c041003e17141048177001a141c01f80de801b013c0028007000616c42c980890c76013c00685cd0e4e24241f480c2801b07fc00180070942003402187f28083000c00f85b10b8a001c02085dd0c62176c4c6872d123a05dc02b80ad0a0e07240a78084815b07fc04e80a504ce00bc167409d8086107202bc003003e0104003820903fe176c0bb8057013a11c43c2409d80ae07fc04e80a58726008204ec089000618c407640578006082402780ba8083007c0208177034e088c082879e8083007c02081770006013c002800d0185013e001838b03fe1f6c021c027014a0212020c177008200140ff88c88083000c1c5882506b6000c022863b000e128422685b10b260de42e6871b03fe058418e85cf0b81007e1e2800f0a0e000c023863d03162292001c04100ae007c001804f000e010c104809d04d20f34273874f0e8d027604e810502ed010602b801f0006013c0038043079a02b4072804102ed039600886470b32022409240418022191c1e6821303de177c02084a101120b12062c1330da902b642a801f000609a402b804f000e007c00180ad02ee139c56b40ad92d606fc0078027099601040c182e705ee153a048c24d0121015e00180ad018a1e7c104804f000622ac266896b0ba2175c2bf85790f4a09340aa805709ee05a45978359024d031619e80e4815b) (ReplayFast.packedGroup 6 0x141a02ec01f006e0164114844102560c2c1158658803f00dc02c840300ba016445587f1015221cc00f8061086a18cc0e6859b00062a8c29b406180b218cc2ee80a910e6166c201821309d617f439c890900b21fc40e680a907b621ca00fc0590806016445280370fe2007c0fe879c80b3016408e4035810a008401a868a8067088c0dd8085041a01d4030867b042e01cc128812b0c0e00cc012806280e702140108325045608042334059806e016402ec2230a0e046405481ca80b3017402c80c3015200dc283811d03fe05ec3f2800302ee0f3c32283b70e6627cc45880a680bb030c1c58ab10bba0164054805d02ee141c0ff8003077e1f9427587e7079e0c741b78a7680bb00dc0e1844300ba0b3c28340598a0e01cc0ff805880ff044c10683a300db009c3bd803f0a9501960c98880806f00dc03687f103f60194411406d806e1594054803710e622ac03680c9114a141c00180af0e6627cc0548873077e27b4440406d806e141c45580a910e600e41df8880806f047401b8065844602a403f806b00da019201bc0a9006e07fc3f287f30a0e02ec3f3864700ea027c0ec83c9019205dc05980ae81770efc28340b38e6627cc3ae40b189d602c203ac2df00e902be27583e2806f047405780a90e5e141c0ff83bf0fce02243ee87e5006e085c11187d9116e1b1406983fb02ee18ec2d887030ace0f1c142829f0a1e109a057c0c30c7602a40ff808901da1f9203ac14700e902b6080804a815301dc2178115000f069c00385068087010c16940a3805605da04ec03f0e1d02660e3820b047d00060518000812f05e4000409581960002049c2e90001023e33a8000811b0b6c000406580ca0002042c4870001020e094800080f3038c00040778126000203ac4c3000100ee01d800080c30a240004059870e000202bc2b70001014e165800080932864000404789de0002021c4f5000100fe09a8000806b1414000403188ee0002016c457000100ae25f8000805313e400040218b56000200cc2930001005614a800080231314000400d8b5e0002003c2c90001000e09b8001802200640038003015a00040108a12800f001c00c8b4f001d001e00180190022003401580310052000c00c80ad000206ec00383c5093e000c006863f089a0064023803f002200040fe8015005a177433584e701b100c600c800300220034018802b805601dc030403180320084008802903fa025400a40298006006402b8021800e1684001803f001a19ac39c890907ce000c0148019811a00440008019035a284c00c8021007e003400383cd01ca00d200cc021001a000c00385930002010c0f0804900a6128401885f9011e1fdc0b0837303f220844a7801880630034001803f00620f34044805880a70124010804300020792024c09d0041010e01081ff000201d2010c003136601e400082090042003404480030b6200fc00385dd057a12842388096807f000c02180ad008600440d683930086069a018c00307162092016c7770ec2239c3a4402b8fca1fc44738784802b21d43cf88e7115500460068335002200b400a8209000600542d880070b3e00341bc863b094a1734392892d00560f2c132871d11b609ec4b1871b123a238c1c5837b116e1a9c19d86b50ae214ac01881e105b214541638619160206040f786bd02c202ea018c015000e1294015800d000618ec2d8859f06f2173438d891d07961c94496871d11b61ad42958339050e0cec2b886a7116e0dec132827b12c6238c1c580310a2a0b1c30c8181047a0cfc3c2402b80020dd4015403183fe0b62015c011000600041c5819510490056006833500220052014c38b0132041a008c0030bba0cd40068007002200ac2d88ad8801b003402481970d0a00a400681148053000c1c5800d020e0004537800d000e167c001838b020e00a421a8031003e05da018c003000e276c1814029801a0004001838b0426041a006c049000200340148195035900a6006800307160004014803f0c6202a40d3894f021a00c201fc003071600a40068001058100a6021800d8052014c0248209001900a601f808300a60004042802902ed02161e780030c6217742d880070b26171425284e70bf602f4283872d06d61b244938492807f00fc041c053000600040428631010502160298119010a00040ec40858002014c041c00503fe20ba029c083009206b4001838b00a60f542ee863100cf0f3c0c2820e80a7000c31c8083009206b42d880070b260e2c000811d041e0dbc51c8727121202cc09989e10e1e1fdc04388fc8093014c001804900020e2c0424049809200040628119054a009c3bd8005000207fc0b940538006014c03380ad808e041a033c08300a71a1408a800104ce019c00180070b6218e4252803f09ce026405682090e921e1c0e783070e5a1cd42af891d0d8609f406a811f00a6144425c40ad8d0a141a04ec00103fe001403ac07502e502660008212811f000410d408582660ffa033c003010a0e2c033408d8716000a042c17701d60f1408a8177000206f400180850bba001c2cc85b10c620a9408880f302da138c28683f5171902160bb8045078a00043ea804500a3037c45540298626132c0144035805606b401a801080570044016805100560f241bc8003000e08240ff8785007201643c984a1092500ae028802d0022))) (q (q (ReplayFast.packedGroup 5 0x2c2698048803f001c006809702ee1674000801d0032177400f851100360f042ff872d123a22e411880070e6a1b0c04b8177054a005400882b105fe101408a84a30a7e09d200dc0930656080a000c00d012e006400d8000803f18c431988a48037014c1e0801b02ed000615283270002020c03780f907720b0c09581588037001c2ee86330b3a0c6c396891d117208c42838245040500365c8801b11560cf4006401b8036003400c801f1102050c03b81cd032621ca00fc00d000a003403b86470b2200641e6801b03fe1f9c3f280890d39006e00680c100360064006807710e6166c00880270006050c0e681df119a1ccc33585bb003e055a00dc00d000e191c2c885b300320f340028011004e000c00d801f02ee003c1bc8032803f001c00281c3038e017c173401b800e009c00880050c8e16441e683910bba0c6c399873713e624b40198379051a05dc0e189b90a961dec078842d017e0d02006c051000e00641e6800d003a0454323801b03620ea428382090f2600e400f89730122128c2ef81770f0e1c144cb816e8037001c01f80150b3a00641e6800d003a132432388bb0a0e0784001800f02ee14a410487490f261c5c0eb801b02d21eba00dc647079a099c2ee80a112660fec39689290ec6247406880f70131003e0268006801b0144006850700320f3400781b10c8e163c104803f0e2e091402d824c801b141c00c8383002a080c0068245105a092c126834b06a900665c8801900360e8c089801100d9006e08a80df0b2e00641338507032a00dc01780070b66044c12486310bba006c0bb84a309d614445988b9b05fe1cb4399891d1236185c2e683f5082900de1048791007e039a00dc007002204440e18047003609d200cc019006e22ac00281e9021600ec4528215086a00f42ef885e807b009c04689410ef500de00c80050032165c01b819501860014003864707920de42d9803d02ee013625180b0807b042c01dc007004e00f201bc03303c20292019c07708f100c6008813e8033141c00780df000e00641bc8507042a0f2432382090f0e073c0a685df0e5a1ccc39b828d0abe24744f9892d02ee0c840e1803f0e2e075c018800703ae177c3a4864707920de42d9826715c600e4040879307e209140268231016900c6126816900f609d200cc019036221ca011c5810b1200b414740198a0e003c01f820901cd001e0fb8019000e003a00fc37910160faa003c01900f2001a00cc0590fe20d1401b801f006601642b28061006e141c08c801f015200ec10683a300c601744ca801905d611ac170803100460c3c2bc812b0159018e172820104a606da030c03700fe) (ReplayFast.packedGroup 4 0xd22013c0010742002a012c001010a00a41c480b7005a0bb40a8854f036a05d200fc207000e0004005821f003e0094045834d003a0482012c0011561007e00880010016209400c80090c8e006c04381d7011600e40b587f70bbe019c1d04019840e006200dc00102390066000809c8023003400081ac801b2e440008187000201f2005c00b040e00045c8812e801700043c74005800e0b440af4001800a2dbc00040058016001408c83a3001a013c00040058016001400f801b003221cc00087f1039a002c1118065000e009c0088001010a03344a8809b05ce067418f401b800e007c00d863f0fe20064439872f107a1ddc000802511020ab41114025800e002c0138011003614443f88001010a0d3401e808d013e040c0d9803100aa026c0b1806900d6033a00dc01b0015007e00580050016006439780070002007c328821708f20de456481ff0e4e25543ec401b803605da00fc4890037001c01580010052108a00cc077001500360008035010a008404182a505e2010c34d400b822a036c000c00d0d0a0004005807700030004028400b801a04641d18041003100060058000802b0044541400b801a046400c80770395000600c83bd000e000400e800d0032007c00d800d07320a9404180150032004402b82b1004a0f7409583170406)) (q (ReplayFast.packedGroup 3 0x4a000c0010007081c00140018002041a001c001001a0024299800f00420214001801b02b604741a68019000e00d400283710046074c2c680710259001e003800b00220d3400e836f0b2a18e4564871d0746236c00b80148037001c0088001001216541bc865115921c7446d815b116e006601f8026801f002c0008009104a000c00780950239003e00380110c8a16542d983790792003a004c00b0002000c00f821f040e023c00c80090146006c04381d7005200940b583708053002c00080110036022c1a68019010e000c00f821f00520114103808f001218ec116802706e202ac47e80f1009602e412a80ef0762) (ReplayFast.packedGroup 0 0x180011722))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486094 : (runProg 6 (evenMask 217) (s2486094,get4 s2486094 0) p2486094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h26 h28 h74 h82 h84 h94 h100 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4057,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u28 Z1401 28),Z2409,(R Z3182 u30 30)⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4144,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R u101 (R u65 Z1698 65) 101),Z2615,Z3477⟩,⟨Z788,Z2025,Z2794,Z3820⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2250,(R u121 Z2939 121),Z3939⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4075,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u94 Z1541 94),Z2453,Z3237⟩,⟨⟨(R u74 Z573 74),Z4160,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u100 Z1799 100),Z2649,Z3614⟩,⟨Z811,(R u57 Z2074 57),Z2841,Z3861⟩,⟨Z1177,(R u100 Z2266 100),(R u57 (R u26 Z2955 26) 57),Z3959⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4099,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1580,Z2483,Z3273⟩,⟨(R (R Z675 u10 10) u30 30),(R u101 Z1889 101),(R u100 Z2687 100),Z3696⟩,⟨(R u84 Z945 84),(R Z2143 u10 10),Z2885,Z3883⟩,⟨(R u84 Z1225 84),Z2329,(R u57 Z3014 57),Z4001⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4128,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1600,Z2553,Z3328⟩,⟨(R u71 Z740 71),(R u101 Z1933 101),Z2748,Z3759⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z2217 u123 123),(R u57 Z2918 57),Z3921⟩,⟨Z1341,Z2370,(R u57 Z3116 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 (R u26 Z1410 26) 28),Z2415,(R u94 Z3193 94)⟩,⟨⟨Z523,Z4148,Z523,Z523⟩,Z1729,Z2620,Z3545⟩,⟨Z795,(R Z2034 u36 36),Z2802,Z3827⟩,⟨Z1129,(R u100 Z2254 100),(R u121 Z2943 121),Z3945⟩⟩,⟨⟨⟨Z264,Z4083,Z264,Z264⟩,(R u94 (R Z1548 u90 90) 94),Z2459,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z581,Z4164,Z581,Z581⟩,(R u100 Z1853 100),Z2675,Z3620⟩,⟨(R u82 (R u65 Z845 65) 82),(R u121 Z2096 121),Z2850,Z3866⟩,⟨Z1197,Z2272,(R u121 Z2975 121),Z3967⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4115,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1584,(R Z2487 u128 128),Z3277⟩,⟨(R u94 (R u74 Z690 74) 94),(R u101 Z1895 101),(R u84 Z2691 84),Z3710⟩,⟨(R u84 Z952 84),(R u74 Z2161 74),Z2892,Z3895⟩,⟨Z1232,Z2341,(R u28 Z3071 28),Z4008⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z4132,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u28 Z1611 28),(R Z2566 u18 18),Z3337⟩,⟨(R u71 Z748 71),(R u101 Z1938 101),Z2766,Z3775⟩,⟨Z1025,(R Z2222 u123 123),(R u57 Z2922 57),Z3925⟩,⟨Z1379,Z2375,(R u57 Z3124 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4066,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1499,Z2427,(R Z3205 u128 128)⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,(R u100 Z1749 100),Z2639,Z3564⟩,⟨Z799,Z2052,Z2811,Z3833⟩,⟨(R u71 Z1163 71),(R u100 Z2258 100),(R u57 Z2947 57),Z3951⟩⟩,⟨⟨⟨Z289,Z4090,Z289,Z289⟩,Z1553,Z2463,Z3265⟩,⟨Z605,(R u100 Z1865 100),(R u100 Z2679 100),Z3649⟩,⟨(R u65 Z853 65),(R u121 Z2109 121),Z2858,Z3875⟩,⟨Z1212,(R u101 Z2304 101),(R u57 Z3000 57),Z3973⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4119,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1589,(R u57 Z2497 57),Z3281⟩,⟨(R u7 Z713 7),(R u101 Z1901 101),(R u37 Z2712 37),Z3718⟩,⟨Z961,Z2191,Z2908,Z3905⟩,⟨(R u57 Z1253 57),Z2356,(R (R (R Z3100 u92 92) u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4136,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u94 Z1634 94),(R u82 Z2580 82),Z3384⟩,⟨Z758,(R u37 (R u7 Z1971 7) 37),Z2781,Z3782⟩,⟨Z1038,Z2227,(R u57 Z2926 57),Z3930⟩,⟨(R (R Z1389 u92 92) u123 123),Z2380,(R u121 Z3138 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1534 94),Z2434,Z3233⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,(R Z1763 u66 66),(R Z2645 u123 123),Z3570⟩,⟨Z803,Z2057,Z2833,Z3854⟩,⟨(R u71 Z1171 71),Z2262,(R u57 Z2951 57),Z3955⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4095,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1568,Z2474,Z3269⟩,⟨Z637,(R u100 Z1869 100),(R u100 (R u84 Z2683 84) 100),Z3665⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R Z2139 u10 10),Z2880,Z3879⟩,⟨(R u84 Z1219 84),(R u101 Z2313 101),(R u57 Z3010 57),Z3977⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4124,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1594,(R u121 Z2525 121),Z3319⟩,⟨(R u7 Z725 7),(R u37 Z1911 37),(R u101 Z2736 101),Z3733⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2203,(R u57 Z2914 57),Z3910⟩,⟨(R u121 Z1279 121),Z2365,(R (R Z3104 u92 92) u128 128),Z4034⟩⟩,⟨⟨⟨(R u74 Z479 74),Z4140,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3443⟩,⟨Z774,(R u101 (R u71 Z1997 71) 101),Z2790,Z3787⟩,⟨Z1076,Z2235,(R u121 Z2931 121),Z3934⟩,⟨(R Z1393 u123 123),Z2385,Z3158,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1404 28),Z2411,(R Z3183 u30 30)⟩,⟨⟨Z493,Z4145,Z493,Z493⟩,(R u101 (R u65 Z1703 65) 101),Z2616,Z3498⟩,⟨Z790,Z2026,Z2795,Z3823⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u100 Z2251 100),(R u121 Z2940 121),Z3941⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4076,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u94 Z1542 94),Z2456,Z3253⟩,⟨⟨(R u74 Z574 74),Z4161,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1817,Z2652,Z3615⟩,⟨(R Z833 u18 18),(R u57 Z2076 57),Z2843,Z3862⟩,⟨Z1182,(R u100 Z2267 100),(R u57 (R u26 Z2956 26) 57),Z3963⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4100,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1581,(R Z2484 u128 128),Z3274⟩,⟨(R (R Z678 u10 10) u30 30),(R u101 Z1890 101),(R u84 Z2688 84),Z3701⟩,⟨(R u84 Z947 84),(R u74 Z2150 74),Z2886,Z3884⟩,⟨(R u84 Z1226 84),Z2330,(R u57 Z3015 57),Z4002⟩⟩,⟨⟨⟨Z386,Z4129,Z386,Z386⟩,Z1603,Z2562,Z3331⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),Z2753,Z3760⟩,⟨(R u84 Z1015 84),(R Z2219 u123 123),(R u57 Z2919 57),Z3922⟩,⟨(R u28 Z1346 28),Z2371,(R u57 Z3117 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1447,Z2418,(R u94 Z3202 94)⟩,⟨⟨Z525,Z4149,Z525,Z525⟩,Z1730,Z2626,Z3546⟩,⟨Z796,(R u100 Z2048 100),Z2804,Z3828⟩,⟨(R u7 Z1145 7),Z2255,(R u121 Z2944 121),Z3947⟩⟩,⟨⟨⟨Z267,Z4084,Z267,Z267⟩,(R u94 (R Z1549 u90 90) 94),Z2460,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u74 Z583 74),Z4165,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u100 Z1854 100),(R u100 Z2676 100),Z3632⟩,⟨(R u82 (R u65 Z847 65) 82),(R u121 Z2100 121),Z2853,Z3868⟩,⟨(R Z1203 u20 20),Z2276,(R u121 Z2977 121),Z3970⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4116,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1585,Z2488,Z3278⟩,⟨(R u94 (R u74 Z695 74) 94),(R u101 Z1896 101),(R u100 (R u84 Z2692 84) 100),Z3713⟩,⟨Z954,Z2164,Z2904,Z3896⟩,⟨Z1235,Z2342,(R u28 Z3072 28),Z4009⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z4133,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u28 Z1623 28),(R Z2567 u18 18),Z3339⟩,⟨(R u71 Z749 71),(R u101 Z1939 101),Z2768,Z3776⟩,⟨Z1028,Z2223,(R u57 Z2923 57),Z3926⟩,⟨Z1381,Z2376,(R u121 Z3132 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 Z1528 94),Z2429,Z3211⟩,⟨⟨Z535,Z4153,Z535,Z535⟩,(R u100 Z1750 100),(R Z2641 u123 123),Z3566⟩,⟨Z800,(R u100 Z2054 100),Z2813,Z3835⟩,⟨(R u71 Z1165 71),Z2259,(R u57 Z2948 57),Z3952⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4092,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1557,Z2465,Z3266⟩,⟨Z609,(R u100 Z1866 100),(R u84 Z2680 84),Z3651⟩,⟨(R u84 (R u82 Z891 82) 84),Z2112,Z2859,Z3876⟩,⟨(R u84 Z1213 84),(R u101 Z2307 101),(R u57 Z3001 57),Z3974⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4120,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1590,(R u57 Z2503 57),Z3282⟩,⟨(R u7 Z714 7),(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101),Z3719⟩,⟨Z969,Z2193,(R Z2909 u128 128),Z3906⟩,⟨(R u121 Z1274 121),Z2358,(R (R (R Z3101 u92 92) u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R u74 Z467 74),Z4137,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u94 Z1635 94),(R u82 Z2586 82),Z3385⟩,⟨Z762,(R u37 (R u7 Z1973 7) 37),Z2783,Z3783⟩,⟨Z1041,Z2229,(R u57 Z2927 57),Z3931⟩,⟨(R (R Z1390 u92 92) u123 123),Z2381,(R u121 Z3142 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4072,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 Z1535 94),Z2435,Z3234⟩,⟨⟨Z545,Z4157,Z545,Z545⟩,Z1765,(R Z2646 u123 123),Z3589⟩,⟨Z804,Z2064,Z2834,Z3858⟩,⟨(R u71 Z1172 71),(R u100 Z2263 100),(R u57 Z2952 57),Z3956⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4096,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1569,Z2476,Z3270⟩,⟨(R Z646 u69 69),(R u100 Z1870 100),Z2684,Z3670⟩,⟨Z917,(R Z2140 u10 10),Z2881,Z3880⟩,⟨(R u84 Z1220 84),(R u101 Z2317 101),(R u57 Z3011 57),Z3978⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4125,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1595,(R u121 Z2529 121),Z3321⟩,⟨(R u71 Z733 71),(R u37 Z1912 37),(R u101 Z2738 101),Z3756⟩,⟨(R u84 Z1002 84),Z2205,(R u57 Z2915 57),Z3914⟩,⟨(R u121 Z1280 121),Z2366,Z3105,Z4035⟩⟩,⟨⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4141,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R u37 (R u1 Z1677 1) 37),Z2595,Z3456⟩,⟨Z779,(R u101 (R u71 Z1999 71) 101),Z2791,Z3789⟩,⟨Z1092,Z2236,(R u121 Z2932 121),Z3935⟩,⟨(R u28 (R u26 Z1395 26) 28),Z2388,Z3179,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 (R u26 Z1406 26) 28),Z2412,(R Z3184 u30 30)⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R u101 (R u65 Z1704 65) 101),Z2618,Z3505⟩,⟨Z791,Z2031,Z2796,Z3825⟩,⟨(R u82 Z1121 82),Z2252,(R u121 Z2941 121),Z3943⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4077,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u94 Z1546 94),Z2457,Z3257⟩,⟨⟨(R u74 Z576 74),Z4162,(R u74 Z576 74),(R u74 Z576 74)⟩,(R u100 Z1850 100),Z2658,Z3616⟩,⟨(R u82 (R u65 Z840 65) 82),Z2086,Z2845,Z3863⟩,⟨Z1186,Z2268,(R u121 Z2973 121),Z3964⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4102,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1582,(R Z2485 u128 128),Z3275⟩,⟨(R u94 (R u74 Z684 74) 94),(R u101 Z1891 101),(R u100 (R u84 Z2689 84) 100),Z3707⟩,⟨(R u84 Z948 84),(R u74 Z2152 74),Z2888,Z3885⟩,⟨(R u84 Z1227 84),Z2335,Z3052,Z4006⟩⟩,⟨⟨⟨Z387,Z4130,Z387,Z387⟩,Z1605,(R Z2563 u18 18),Z3333⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),Z2754,Z3762⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2220 u123 123),(R u57 Z2920 57),Z3923⟩,⟨(R u28 Z1347 28),Z2372,(R u57 Z3118 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4063,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1469 u30 30),Z2420,(R u94 Z3203 94)⟩,⟨⟨Z526,Z4150,Z526,Z526⟩,Z1732,Z2630,Z3550⟩,⟨Z797,(R u100 Z2049 100),Z2806,Z3829⟩,⟨(R u7 Z1146 7),Z2256,(R (R u121 Z2945 121) u123 123),Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u94 (R Z1551 u90 90) 94),Z2461,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z597 u92 92),Z4166,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u100 Z1856 100),(R u84 Z2677 84),Z3644⟩,⟨(R u65 Z849 65),(R u121 Z2102 121),Z2855,Z3873⟩,⟨(R Z1208 u20 20),(R u37 Z2291 37),(R u121 Z2978 121),Z3971⟩⟩,⟨⟨⟨Z334,Z4117,Z334,Z334⟩,Z1586,(R u57 Z2490 57),Z3279⟩,⟨(R u94 (R u74 Z697 74) 94),(R u101 Z1898 101),(R u100 (R u84 Z2693 84) 100),Z3715⟩,⟨Z956,Z2170,(R Z2906 u128 128),Z3898⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2345,Z3073,Z4010⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z4134,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u28 Z1624 28),(R u82 Z2574 82),Z3373⟩,⟨(R u71 Z751 71),(R u101 Z1940 101),Z2771,Z3778⟩,⟨Z1032,Z2224,(R u57 Z2924 57),Z3928⟩,⟨Z1384,Z2377,(R u121 Z3136 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4069,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 Z1529 94),Z2430,Z3226⟩,⟨⟨Z538,Z4154,Z538,Z538⟩,(R u100 Z1752 100),(R Z2642 u123 123),Z3568⟩,⟨Z801,(R u100 Z2055 100),Z2815,Z3837⟩,⟨(R u71 Z1167 71),(R u100 Z2260 100),(R u57 Z2949 57),Z3953⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4093,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1560,Z2468,Z3267⟩,⟨(R Z621 u5 5),(R u100 Z1867 100),(R u100 Z2681 100),Z3661⟩,⟨(R u84 (R u82 Z894 82) 84),Z2117,Z2862,Z3877⟩,⟨(R u84 Z1215 84),(R u101 Z2310 101),(R u57 Z3002 57),Z3975⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4121,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1591,(R u121 Z2516 121),Z3284⟩,⟨(R u7 Z720 7),(R u37 Z1906 37),(R u101 Z2732 101),Z3722⟩,⟨(R u84 (R u82 Z997 82) 84),Z2194,(R Z2910 u128 128),Z3908⟩,⟨(R u121 Z1276 121),Z2359,(R (R Z3102 u92 92) u123 123),Z4015⟩⟩,⟨⟨⟨(R u74 Z470 74),Z4138,(R u74 Z470 74),(R u74 Z470 74)⟩,(R (R Z1657 u92 92) u128 128),(R u82 Z2587 82),Z3386⟩,⟨Z771,(R u37 (R u7 Z1974 7) 37),Z2784,Z3784⟩,⟨(R Z1070 u69 69),Z2230,(R u57 Z2928 57),Z3932⟩,⟨(R (R Z1391 u92 92) u123 123),Z2382,(R u121 Z3143 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4073,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u94 Z1536 94),Z2440,Z3235⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,(R Z1787 u36 36),Z2647,Z3610⟩,⟨Z806,(R u57 Z2067 57),Z2837,Z3859⟩,⟨(R u71 Z1174 71),(R u100 Z2264 100),(R u57 (R u26 Z2953 26) 57),Z3957⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4097,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1571,Z2479,Z3271⟩,⟨(R Z647 u69 69),(R u37 Z1875 37),(R u100 Z2685 100),Z3689⟩,⟨Z935,(R Z2141 u10 10),Z2883,Z3881⟩,⟨(R u84 Z1221 84),(R u101 Z2320 101),(R u57 Z3012 57),Z3979⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4126,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1597,(R u121 Z2532 121),Z3322⟩,⟨(R u71 Z736 71),(R u37 Z1915 37),(R u101 Z2740 101),Z3757⟩,⟨(R u84 Z1003 84),Z2207,(R u57 Z2916 57),Z3919⟩,⟨(R Z1282 u90 90),Z2367,(R u57 Z3106 57),Z4036⟩⟩,⟨⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z4142,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,(R u37 (R u1 Z1678 1) 37),Z2600,Z3458⟩,⟨Z785,(R u101 (R u71 Z2000 71) 101),Z2792,Z3791⟩,⟨(R (R Z1098 u18 18) u30 30),Z2239,(R u121 Z2933 121),Z3936⟩,⟨(R u28 (R u26 Z1397 26) 28),Z2392,(R Z3180 u30 30),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 (R u26 Z1407 26) 28),Z2414,Z3192⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1712,Z2619,Z3534⟩,⟨Z794,(R Z2033 u36 36),Z2799,Z3826⟩,⟨(R u94 Z1122 94),Z2253,(R u121 Z2942 121),Z3944⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4078,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u94 (R Z1547 u90 90) 94),Z2458,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z577,Z4163,Z577,Z577⟩,(R u100 Z1851 100),Z2674,Z3619⟩,⟨(R u82 (R u65 Z843 65) 82),(R u121 Z2093 121),Z2847,Z3864⟩,⟨Z1191,(R u100 Z2269 100),(R u121 Z2974 121),Z3965⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4114,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1583,(R Z2486 u128 128),Z3276⟩,⟨(R u94 Z688 94),(R u101 Z1892 101),(R u100 Z2690 100),Z3708⟩,⟨(R u84 Z950 84),(R u74 Z2156 74),Z2889,Z3886⟩,⟨Z1228,Z2340,(R u28 Z3061 28),Z4007⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4131,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1606,(R Z2565 u18 18),Z3335⟩,⟨(R u71 Z746 71),(R u101 Z1937 101),Z2764,Z3763⟩,⟨Z1023,(R Z2221 u123 123),(R u57 Z2921 57),Z3924⟩,⟨Z1378,Z2374,(R u57 Z3123 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4064,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R Z1470 u30 30),Z2421,(R u94 Z3204 94)⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,(R Z1735 u36 36),Z2632,Z3563⟩,⟨Z798,Z2051,Z2808,Z3830⟩,⟨(R u7 Z1149 7),(R u100 Z2257 100),Z2946,Z3950⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,(R u94 (R Z1552 u90 90) 94),Z2462,(R Z3263 u123 123)⟩,⟨⟨Z602,Z4167,Z602,Z602⟩,(R u100 Z1862 100),Z2678,Z3645⟩,⟨(R u65 Z851 65),(R u121 Z2106 121),Z2856,Z3874⟩,⟨(R u84 Z1209 84),Z2299,(R u121 Z2980 121),Z3972⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4118,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1588,(R u57 Z2493 57),Z3280⟩,⟨(R u94 Z698 94),(R u101 Z1899 101),Z2700,Z3716⟩,⟨Z958,Z2175,(R Z2907 u128 128),Z3902⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2348,(R (R Z3099 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1630 u30 30),(R u82 Z2577 82),Z3382⟩,⟨Z754,(R u37 (R u7 Z1962 7) 37),Z2780,Z3780⟩,⟨Z1034,Z2226,(R u57 Z2925 57),Z3929⟩,⟨(R Z1388 u92 92),Z2378,(R u121 Z3137 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4070,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 Z1530 94),Z2432,Z3232⟩,⟨⟨Z540,Z4155,Z540,Z540⟩,Z1755,(R Z2644 u123 123),Z3569⟩,⟨Z802,(R u100 Z2056 100),Z2829,Z3841⟩,⟨(R u71 Z1169 71),Z2261,(R u57 (R u26 Z2950 26) 57),Z3954⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4094,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1566,Z2472,Z3268⟩,⟨(R Z625 u5 5),(R u100 Z1868 100),(R u84 Z2682 84),Z3663⟩,⟨(R u84 (R u82 Z903 82) 84),Z2138,Z2865,Z3878⟩,⟨Z1217,(R u101 Z2311 101),(R u57 Z3003 57),Z3976⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4123,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1592,(R u121 Z2519 121),Z3318⟩,⟨(R u7 Z722 7),(R u37 Z1910 37),(R u101 Z2734 101),Z3724⟩,⟨(R u84 (R u82 Z999 82) 84),Z2195,(R Z2911 u128 128),Z3909⟩,⟨(R u121 Z1277 121),Z2361,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨(R u74 Z473 74),Z4139,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2588,Z3390⟩,⟨Z773,(R u101 (R u71 Z1988 71) 101),Z2788,Z3786⟩,⟨(R Z1072 u69 69),Z2233,(R u57 Z2929 57),Z3933⟩,⟨(R (R Z1392 u92 92) u123 123),Z2383,(R u121 Z3144 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4074,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1540 94),Z2444,Z3236⟩,⟨⟨(R u28 Z552 28),Z4159,(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1788 u36 36),Z2648,Z3613⟩,⟨Z808,(R u57 Z2070 57),Z2839,Z3860⟩,⟨(R u71 Z1175 71),Z2265,(R u57 Z2954 57),Z3958⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4098,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1574,(R Z2482 u128 128),Z3272⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),(R u84 Z2686 84),Z3694⟩,⟨(R Z938 u20 20),(R Z2142 u10 10),Z2884,Z3882⟩,⟨Z1223,Z2325,(R u57 Z3013 57),Z4000⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4127,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1598,Z2541,Z3327⟩,⟨(R u71 Z739 71),(R u101 Z1932 101),(R u101 Z2742 101),Z3758⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2214,(R u57 Z2917 57),Z3920⟩,⟨(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30),Z2369,(R u57 Z3112 57),Z4037⟩⟩,⟨⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4143,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R u101 (R u65 Z1692 65) 101),Z2606,Z3469⟩,⟨Z787,Z2011,Z2793,Z3792⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2242,(R u121 Z2934 121),Z3938⟩,⟨(R u28 (R u26 Z1398 26) 28),Z2404,(R Z3181 u30 30),Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486094 ok2486094)
