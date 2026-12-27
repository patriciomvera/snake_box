import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2482640 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 117660227125306) (lf 1204357) (lf 1204357)) (lf 129204227498147) (lf 13758931085) (lf 7986798647)) (node (lf 945853788618670227) (lf 864788446778294416) (lf 14698569883) (lf 3416479)) (node (lf 4228128799) (lf 855786745484361882) (lf 15504007331) (lf 3514795)) (node (lf 125906229436579) (lf 1581121) (lf 9224444023324234498218) (lf 105563585773596))) (node (node (node (lf 92918464454789) (lf 1736788) (lf 92918464454789) (lf 92918464454789)) (lf 95119232770189) (lf 14698586323) (lf 16980599003)) (node (lf 118209782210711) (lf 1387141674136125476) (lf 123709890863261) (lf 3293463)) (node (lf 35736342749213) (lf 35738221977645) (lf 1062977070777794724) (lf 3482023)) (node (lf 56628003282983) (lf 1153027620231119008) (lf 1067481769849749676) (lf 109962437656616))) (node (node (node (lf 95118293082253) (lf 125358553464916) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 1540295950055694358) (lf 140754468946140)) (node (lf 1269787) (lf 105015777091735) (lf 140202833862875) (lf 3522861)) (node (lf 106113677893785) (lf 35738356211759) (lf 9076870068535266164902) (lf 3391869)) (node (lf 819750800968704162) (lf 1026937276696404100) (lf 139654017630382) (lf 123156845821996))) (node (node (node (lf 3288604689) (lf 138553901154406) (lf 3288604689) (lf 3288604689)) (lf 3288703017) (lf 712729) (lf 140204578693311)) (node (lf 51131384602653) (lf 106115288703129) (lf 123710025212113) (lf 3277119)) (node (lf 15235080355) (lf 140200686117047) (lf 7047028777) (lf 102264782405656)) (node (lf 128104984289445) (lf 128107132035209) (lf 2023603) (lf 139650057355316)))) (node (node (node (node (lf 9463472261) (lf 138550948364346) (lf 9463472261) (lf 9463472261)) (lf 129205167055019) (lf 8707854109071898083468) (lf 17114783927)) (node (lf 1243039680132481045) (lf 3959873587) (lf 68725987057693) (lf 3547567)) (node (lf 10805829787) (lf 1126002723126591642) (lf 195720318353509) (lf 3457381)) (node (lf 99517145063557) (lf 1441187619047604256) (lf 8389500973) (lf 117658213859356))) (node (node (node (lf 110512261111941) (lf 1884262) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577765) (lf 14698569875) (lf 17114816699)) (node (lf 1253401) (lf 101167217918116) (lf 139103053717661) (lf 3277089)) (node (lf 53330676293661) (lf 68723839311917) (lf 1612353544764842022) (lf 3252619)) (node (lf 1324114368627277863) (lf 117111747322053) (lf 8523735143) (lf 125355600674856))) (node (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 999917328870719638) (lf 69827243663455)) (node (lf 102814874558611) (lf 9076653869361651925158) (lf 140202699612375) (lf 3473717)) (node (lf 123708011454621) (lf 69823350956063) (lf 7047274597) (lf 3539325)) (node (lf 1384489) (lf 15436677319) (lf 7315726385) (lf 139649520484396))) (node (node (lf 10805715085) (lf 4362477585) (lf 696393) (lf 9445881521099197104318)) (node (lf 88521223397517) (lf 833265998702641304) (lf 123709890896033) (lf 3440961)) (node (lf 1351717) (lf 105015911309471) (lf 128108474212521) (lf 116558433779736)) (node (lf 6789194545579406164104) (lf 1044945627757707400) (lf 1859795) (lf 109963377180726)))) (node (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430763) (lf 123709085556937) (lf 25233899624)) (node (lf 1252047977422454807) (lf 12148170899) (lf 123709890977949) (lf 3260685)) (node (lf 10671579287) (lf 35738222026781) (lf 1603340847951945764) (lf 3457383)) (node (lf 125906229502117) (lf 141300197744825) (lf 130307900350637) (lf 138548935098396))) (node (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907596) (lf 186923151433748) (lf 1711436586065690716)) (node (lf 101715631349911) (lf 12349513892) (lf 9298167940976811344028) (lf 3227943)) (node (lf 87046201075363972919787536) (lf 68723570810909) (lf 128108608413863) (lf 3449251)) (node (lf 127004935774371) (lf 117111478853765) (lf 1648386740300070958) (lf 98967589650476))) (node (node (node (lf 148437157003280) (lf 139652339056726) (lf 148437157003280) (lf 148437157003280)) (lf 16040452263) (lf 9076798001593970114710) (lf 14093884496544902398014)) (node (lf 120409073868947) (lf 9076653868811560468630) (lf 1144036915530088606) (lf 3408183)) (node (lf 123708011454609) (lf 69823216705567) (lf 7047274537) (lf 3441023)) (node (lf 10920940892388331929636) (lf 114912455614661) (lf 1657384043480219696) (lf 1474612))) (node (node (lf 11879587985) (lf 106114751766697) (lf 794649) (lf 141304359002305)) (node (lf 87971467575436) (lf 94905178124558541550665770) (lf 1153045214564941984) (lf 3490121)) (node (lf 55528894341157) (lf 140200551833775) (lf 128108407095464) (lf 126454038577176)) (node (lf 8560118009301034123400) (lf 1925325) (lf 2023543) (lf 125356540198966)))) (node (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 59927477723173) (lf 123159329734856) (lf 8523833403)) (node (lf 100615985504407) (lf 12550824099) (lf 123709890928845) (lf 3260687)) (node (lf 14966579351) (lf 68723570860085) (lf 1062977070778040516) (lf 3375473)) (node (lf 8412490009117514285188) (lf 141300197695649) (lf 130307497500845) (lf 100066832859176))) (node (node (node (lf 147336437301261) (lf 138551887888456) (lf 147336437301261) (lf 147336437301261)) (lf 3154468903) (lf 14295908548) (lf 1711436585126035516)) (node (lf 101165808427158) (lf 11437512784544503578646) (lf 1826911) (lf 3408169)) (node (lf 106113677910169) (lf 35738356244535) (lf 9076870068535266394310) (lf 3187075)) (node (lf 100617059360931) (lf 125907840311429) (lf 140203773452463) (lf 1409068))) (node (node (node (lf 11678236816) (lf 139653010145376) (lf 11678236816) (lf 11678236816)) (lf 3288719405) (lf 6510272585) (lf 141304358953151)) (node (lf 1286173) (lf 106115288719529) (lf 6510338081) (lf 3359035)) (node (lf 12013838499) (lf 106115691405471) (lf 7047258153) (lf 92369177608216)) (node (lf 97318121824421) (lf 114912455614601) (lf 203417839386674) (lf 123157382692916))) (node (node (lf 10403111059) (lf 864788446912544936) (lf 16846135515) (lf 141304291885248)) (node (lf 120957017759884) (lf 105015911211163) (lf 15504023779) (lf 3490133)) (node (lf 99517145063587) (lf 9371810785588751548574) (lf 15906726059) (lf 94568469331996)) (node (lf 96218878664867) (lf 14832771277) (lf 974903) (lf 105565599039546))))) (node (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 15906611405) (lf 7986667575)) (node (lf 29139004497941) (lf 1466419) (lf 9224371956933029675162) (lf 3449251)) (node (lf 6375612447) (lf 1126004372998078634) (lf 15772442787) (lf 3375461)) (node (lf 99517413531813) (lf 35738356260913) (lf 1941613) (lf 1277980))) (node (node (node (lf 110510650499205) (lf 1753174) (lf 110510650499205) (lf 110510650499205)) (lf 130303739125925) (lf 14295916691) (lf 16980598971)) (node (lf 819742003801809042) (lf 1387141674136125460) (lf 139103322218653) (lf 3490077)) (node (lf 53330676293663) (lf 35738221977629) (lf 1892455) (lf 3359091)) (node (lf 56628540153895) (lf 1153027620231053472) (lf 1135037413930401964) (lf 116559507521576))) (node (node (node (lf 112710479126669) (lf 126458065109076) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 122609976631495) (lf 139105000063196)) (node (lf 87421711769747) (lf 101717107859607) (lf 140202833862871) (lf 3375413)) (node (lf 123705863938201) (lf 35738356211743) (lf 9076870067985174806694) (lf 3416479)) (node (lf 1035923583082487970) (lf 1026937276964839556) (lf 7449976937) (lf 125355869110316))) (node (node (node (lf 5436088337) (lf 139653412798566) (lf 5436088337) (lf 5436088337)) (lf 4362477613) (lf 6510256201) (lf 9445881521099734106334)) (node (lf 85837127663781805736280084) (lf 101716973658265) (lf 141302345490653) (lf 3350935)) (node (lf 12013887651) (lf 140200686117039) (lf 128108608659657) (lf 105563317338136)) (node (lf 128105521160357) (lf 1044949476249747652) (lf 2056419) (lf 102266795671606)))) (node (node (node (node (lf 11074084997) (lf 139650460008506) (lf 11074084997) (lf 11074084997)) (lf 129205167022243) (lf 1712209) (lf 16577781975)) (node (lf 1237015) (lf 12282405043) (lf 68725718556701) (lf 3383707)) (node (lf 10805829783) (lf 9224227823600260169882) (lf 1603340847951945764) (lf 3539301)) (node (lf 125906229469349) (lf 1441187618913386528) (lf 68726792429613) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 2064508) (lf 92919001391241) (lf 92919001391241)) (lf 130303739076749) (lf 981902380739747986) (lf 16846250171)) (node (lf 18143619768329) (lf 12349513906) (lf 139103053652125) (lf 3195173)) (node (lf 53330676293657) (lf 68723839311901) (lf 13208400242012188368934) (lf 3375481)) (node (lf 1324114369164197927) (lf 125907840344261) (lf 7449927727) (lf 126455112319016))) (node (node (node (lf 918820095555379332) (lf 125358687682646) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 1108007568553951382) (lf 69826438225983)) (node (lf 120407060603027) (lf 9076653869361651925142) (lf 140202699612319) (lf 3506485)) (node (lf 106113677861009) (lf 34638576148527) (lf 57731273498665) (lf 3359103)) (node (lf 26940786663461) (lf 15436792007) (lf 1657385143260479568) (lf 100067638165556))) (node (node (lf 10805715081) (lf 97318524526761) (lf 5704851481) (lf 9445881518900173848766)) (node (lf 121506840682651) (lf 864792845495894168) (lf 141302345474209) (lf 3473729)) (node (lf 29140078370853) (lf 140200551866551) (lf 128108541542600) (lf 117657945423896)) (node (lf 8560118009301034123428) (lf 1044949476249747592) (lf 1859763) (lf 116560447045686)))) (node (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 1053944578930204834) (lf 114912724066449) (lf 2056315)) (node (lf 87421443301523) (lf 12550856883) (lf 139103053766869) (lf 3162383)) (node (lf 12819095707) (lf 68723839311931) (lf 130307766132933) (lf 3195245)) (node (lf 125905692565637) (lf 141300197744817) (lf 139104127639725) (lf 139648446742556))) (node (node (node (lf 900803498022609028) (lf 123158724870216) (lf 900803498022609028) (lf 900803498022609028)) (lf 1062944631225090188) (lf 121510330785989) (lf 1711436586065690684)) (node (lf 101715094462601) (lf 1499191) (lf 9298167940976811278492) (lf 3309863)) (node (lf 88521357631641) (lf 68723570745373) (lf 131407143526567) (lf 3473785)) (node (lf 100617059377319) (lf 125907571875973) (lf 140203773485287) (lf 100067101294636))) (node (node (node (lf 1302673) (lf 125359358771296) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 6510272597) (lf 14093884496544365527102)) (node (lf 837756402579759250) (lf 106115288719541) (lf 1843297) (lf 3424567)) (node (lf 8265006124671624773776) (lf 96114251522628260181950494) (lf 860261) (lf 3473791)) (node (lf 10920940888539839889416) (lf 128106595147973) (lf 1007735) (lf 109963242962996))) (node (node (lf 14027071633) (lf 97318390276241) (lf 598041) (lf 141304358772929)) (node (lf 120957017759898) (lf 94905178124558541550665754) (lf 9445746397716005126304) (lf 3178833)) (node (lf 1315106069726691365) (lf 140200551833759) (lf 16040960235) (lf 138548666662936)) (node (lf 8560118009301034107016) (lf 1925339) (lf 1040503) (lf 126456051843126)))) (node (node (node (node (lf 40134926082057) (lf 138551351017536) (lf 40134926082057) (lf 40134926082057)) (lf 90671650296583557193433100) (lf 114912656949392) (lf 1702429936701104186)) (node (lf 118208171548823) (lf 12550824083) (lf 139103322218709) (lf 3293455)) (node (lf 14966841503) (lf 33539064438813) (lf 1062977070778040484) (lf 3408241)) (node (lf 8412526040113757855876) (lf 141300197630113) (lf 139104127393965) (lf 102265856147496))) (node (node (node (lf 147337511043085) (lf 139651399532616) (lf 147337511043085) (lf 147337511043085)) (lf 4228243495) (lf 120960574963908) (lf 141304224653533)) (node (lf 101165338640520) (lf 11437512780695877238806) (lf 69825498701911) (lf 3457321)) (node (lf 123705863954585) (lf 35738356244527) (lf 9076870068535266394278) (lf 3195259)) (node (lf 127005338427555) (lf 125908377182341) (lf 139654017663206) (lf 109962706092076))) (node (node (node (lf 1187857) (lf 126459138850916) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 794711) (lf 141304358887647)) (node (lf 18143888236565) (lf 106115288719513) (lf 53332689952801) (lf 3391803)) (node (lf 15235063971) (lf 140200686117051) (lf 860233) (lf 94568200896536)) (node (lf 92919941079177) (lf 128106595147913) (lf 2056439) (lf 125356405981236))) (node (node (lf 12013723795) (lf 797232803100295312) (lf 14832853147) (lf 141304291655872)) (node (lf 1302559) (lf 138001528610971) (lf 15772459235) (lf 3359063)) (node (lf 125905424130211) (lf 9371810785588751483038) (lf 16040943843) (lf 98966515908636)) (node (lf 102816082665643) (lf 15906513101) (lf 8523800679) (lf 1523770))))) (node (node (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 14832738445) (lf 17114783975)) (node (lf 46732801155093) (lf 3691421747) (lf 1810525) (lf 3482023)) (node (lf 6375596055) (lf 1126004372998078618) (lf 1876069) (lf 3391845)) (node (lf 95119098552453) (lf 1441187619047702576) (lf 8389501029) (lf 109961632350236))) (node (node (node (lf 92919001325701) (lf 1835104) (lf 92919001325701) (lf 92919001325701)) (lf 130303739125901) (lf 14698602707) (lf 17114816747)) (node (lf 963857191877664914) (lf 1387137825643986964) (lf 139103053717709) (lf 3522845)) (node (lf 35736342732825) (lf 68723839311925) (lf 1612353545167503463) (lf 3424627)) (node (lf 56628540203047) (lf 9445602264933327044768) (lf 1135037413527748780) (lf 117659019165736))) (node (node (node (lf 95118293049477) (lf 138552693194836) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 122609976533143) (lf 140754468831452)) (node (lf 102815008792731) (lf 105015642742935) (lf 123710025162911) (lf 3391797)) (node (lf 106113677893777) (lf 69823350956087) (lf 1908841) (lf 3441021)) (node (lf 1035927981128999074) (lf 127008023060679) (lf 7449976881) (lf 126455380754476))) (node (node (node (lf 5436219409) (lf 139654889193596) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 794709) (lf 9445881521099734106302)) (node (lf 85837127663781805736280076) (lf 106115288604825) (lf 123710025212065) (lf 3375425)) (node (lf 15235113123) (lf 140200686117023) (lf 128108608659625) (lf 1245208)) (node (lf 128104447385737) (lf 936859236700815496) (lf 2056403) (lf 105565330604086)))) (node (node (node (node (lf 13221568645) (lf 1572928) (lf 13221568645) (lf 13221568645)) (lf 837765199746654370) (lf 6510223433) (lf 16577781943)) (node (lf 47832447000599) (lf 12550840499) (lf 123709890978005) (lf 3227913)) (node (lf 12819112095) (lf 35738222026805) (lf 1603340847951945764) (lf 3359079)) (node (lf 125905424130181) (lf 106115691389105) (lf 1639378441399468076) (lf 125354795368476))) (node (node (node (lf 110511187435657) (lf 2080894) (lf 110511187435657) (lf 110511187435657)) (lf 792728653582860428) (lf 1744981) (lf 16846119099)) (node (lf 2214797321) (lf 101167217918116) (lf 9298167940976811344076) (lf 3309861)) (node (lf 53330676293649) (lf 33538661785629) (lf 131407277777095) (lf 3408249)) (node (lf 96218610196643) (lf 112713432342661) (lf 8523735087) (lf 138549740404776))) (node (node (node (lf 918828891648401540) (lf 126458199326806) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 1108003719927611542) (lf 14093884496544902529118)) (node (lf 120409073885339) (lf 9076626847213796245654) (lf 1008928926708973726) (lf 3522869)) (node (lf 123705863905425) (lf 69823216705591) (lf 860263) (lf 3383707)) (node (lf 57727112241189) (lf 1646665) (lf 1657385143260479536) (lf 102266661453876))) (node (node (lf 11879456905) (lf 106114751783085) (lf 696345) (lf 9408965512754617893054)) (node (lf 121506572230797) (lf 864792845361676440) (lf 1153045214564942032) (lf 3522881)) (node (lf 55528357437477) (lf 140200551866543) (lf 128108541542568) (lf 123155503644696)) (node (lf 8560081976655523119240) (lf 1044949476249731208) (lf 1728691) (lf 117659958689846)))) (node (node (node (node (lf 882795696314450053) (lf 123158187999296) (lf 882795696314450053) (lf 882795696314450053)) (lf 1053944579064422562) (lf 123709085556881) (lf 8523849851)) (node (lf 100615582834835) (lf 12282388643) (lf 121510733455517) (lf 3211535)) (node (lf 14966579355) (lf 33539064504365) (lf 130307766132901) (lf 3285391)) (node (lf 125906229436549) (lf 141300197744801) (lf 139104127590605) (lf 94569274638376))) (node (node (node (lf 900812294115631236) (lf 125357748158536) (lf 900812294115631236) (lf 900812294115631236)) (lf 1062946280693858444) (lf 120960574963908) (lf 1711436586065559612)) (node (lf 828750302635278472) (lf 11437260579116744491030) (lf 9298154428528259072156) (lf 3326247)) (node (lf 106113677910173) (lf 95509714816837451367415836) (lf 127008828350631) (lf 3506553)) (node (lf 127005338443943) (lf 125908377247941) (lf 131407411994799) (lf 102266124582956))) (node (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 712789) (lf 14093884494345342271550)) (node (lf 981871590655615122) (lf 101717107974313) (lf 6510338141) (lf 3473719)) (node (lf 11208532131) (lf 106115691405495) (lf 7047258185) (lf 3539327)) (node (lf 10920940892388331929608) (lf 110514274869385) (lf 974899) (lf 116560312827956))) (node (node (lf 14027202705) (lf 106114751766673) (lf 14967087323) (lf 141304224555201)) (node (lf 990879889489084556) (lf 94905178124557991190806554) (lf 1153045214564843680) (lf 3391829)) (node (lf 1315106070263595045) (lf 7084410014100092207262) (lf 15906726115) (lf 139648178307096)) (node (lf 1400875) (lf 15705260236) (lf 974951) (lf 138550679928886)))) (node (node (node (node (lf 1188989885655154697) (lf 139650862661696) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 97318390292645) (lf 123159329734800) (lf 17114833147)) (node (lf 118209782161559) (lf 1482805) (lf 123709890928797) (lf 3326223)) (node (lf 8191210140627843104918) (lf 68723570860077) (lf 1044961022799544484) (lf 3441009)) (node (lf 1368103) (lf 869299194036617376) (lf 1135037413930598604) (lf 105564391079976))) (node (node (node (lf 86321394720901) (lf 117661971955796) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 14765695172) (lf 1153060609606910172)) (node (lf 828750302635278472) (lf 11437512784544503480342) (lf 1576312652513853470) (lf 3522857)) (node (lf 123708011454623) (lf 35738356244511) (lf 8781695141208057757862) (lf 3219847)) (node (lf 127005875298467) (lf 954875284611965060) (lf 131407344877742) (lf 116559775957036))) (node (node (node (lf 2214731785) (lf 138553766936676) (lf 2214731785) (lf 2214731785)) (lf 4362477615) (lf 6510272537) (lf 141304358887615)) (node (lf 51129237069845) (lf 101717107875993) (lf 6510321745) (lf 3522875)) (node (lf 11476983971) (lf 106115691372719) (lf 860201) (lf 98966247473176)) (node (lf 128104447402149) (lf 128107132035269) (lf 2023651) (lf 126455917625396))) (node (node (lf 12013756563) (lf 864788446912544912) (lf 14967070931) (lf 141304157438144)) (node (lf 2214846491) (lf 102816351084699) (lf 15369789603) (lf 3318163)) (node (lf 99517413499043) (lf 9371810785588483047582) (lf 16846282987) (lf 100066027552796)) (node (lf 129204361732267) (lf 14832738501) (lf 8523800663) (lf 109963645616186))))) (node (node (node (node (node (lf 10872832132) (lf 126456320278586) (lf 10872832132) (lf 10872832132)) (lf 129204361715875) (lf 15906480269) (lf 17114783959)) (node (lf 46732801187861) (lf 3959857203) (lf 68725987057749) (lf 3514795)) (node (lf 6375858207) (lf 1126004372998013082) (lf 59930430971941) (lf 3424613)) (node (lf 125905692598437) (lf 1441187619047702560) (lf 7315693613) (lf 116558702215196))) (node (node (node (lf 110511187370117) (lf 1867876) (lf 110511187370117) (lf 110511187370117)) (lf 97318390243469) (lf 14430134419) (lf 17114816731)) (node (lf 963870386419851410) (lf 1387141674136010772) (lf 121510330736797) (lf 3178785)) (node (lf 35736342732817) (lf 35738221912093) (lf 13208400242012188368934) (lf 3539315)) (node (lf 1324087980348211239) (lf 1153027619828400288) (lf 1957999) (lf 123156577386536))) (node (node (node (lf 112710479093893) (lf 139652204838996) (lf 112710479093893) (lf 112710479093893)) (lf 16040468655) (lf 1108007568553951430) (lf 2089087)) (node (lf 120407194837147) (lf 7010591510958326464662) (lf 140202833862815) (lf 3424565)) (node (lf 123705863938193) (lf 69823350956079) (lf 7047274597) (lf 3473789)) (node (lf 1035927981531660455) (lf 14362935495) (lf 7449944113) (lf 138550008840236))) (node (node (lf 9731940489) (lf 4362477609) (lf 6510256153) (lf 9445881521099733975230)) (node (lf 85837127663781805736230924) (lf 864792845495992488) (lf 141302345474257) (lf 3408193)) (node (lf 8338730055520019054755) (lf 105015911309487) (lf 128108608430249) (lf 109961363914776)) (node (lf 128105521225897) (lf 8560226109437932765320) (lf 2056371) (lf 1490998)))) (node (node (node (node (lf 11074117765) (lf 109964048269376) (lf 11074117765) (lf 11074117765)) (lf 1053937981860438178) (lf 1513262256791027728) (lf 16577650871)) (node (lf 1252030385236410391) (lf 12148170915) (lf 139103322218715) (lf 3178765)) (node (lf 14966595743) (lf 35738222026797) (lf 195720049893412) (lf 3424615)) (node (lf 99517413499013) (lf 106115691389089) (lf 139104127639781) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693907620) (lf 6241820693) (lf 2072701)) (node (lf 88520954929289) (lf 12148162724) (lf 8265136760400524181660) (lf 3211559)) (node (lf 87046200935750735069642768) (lf 68723570810925) (lf 131407277777063) (lf 3424633)) (node (lf 100616656707747) (lf 125908377215173) (lf 69826438291503) (lf 139649252048936))) (node (node (node (lf 918828892453707908) (lf 138552827412566) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 1108007568553853078) (lf 14093884496544902529086)) (node (lf 102815008776339) (lf 9076653869361651826838) (lf 1144037465621479582) (lf 3359031)) (node (lf 123708011454617) (lf 69823216705583) (lf 7047274537) (lf 3408255)) (node (lf 10920688686960707141640) (lf 1477237857751474184) (lf 1657385142991847472) (lf 105565196386356))) (node (node (lf 14026940553) (lf 106114751783081) (lf 794697) (lf 141304359002337)) (node (lf 121506840682637) (lf 1531963) (lf 1013431976714698912) (lf 3547567)) (node (lf 55528894308389) (lf 140200551866527) (lf 128108541313192) (lf 125354526933016)) (node (lf 8560118005452542083208) (lf 1794253) (lf 1126035161941164210) (lf 123157516910646)))) (node (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 123709085524113) (lf 8389615675)) (node (lf 118207768879251) (lf 12282388627) (lf 139103053766813) (lf 3244303)) (node (lf 12819095703) (lf 33539064504349) (lf 130307497435301) (lf 3342703)) (node (lf 8412526040113757855906) (lf 141300197695665) (lf 139104127590573) (lf 98967321215016))) (node (node (node (lf 1155085) (lf 126457259802696) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 14765695186) (lf 14020088513050138345532)) (node (lf 87971199107208) (lf 11437512784544503578662) (lf 9298167940976408625308) (lf 3375401)) (node (lf 123705863954589) (lf 1564735) (lf 131407143297191) (lf 3539321)) (node (lf 127005875314855) (lf 117111747289221) (lf 140203773485231) (lf 105564659515436))) (node (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 5839167513) (lf 141304358985951)) (node (lf 981886983952621714) (lf 101717107974297) (lf 53332690051105) (lf 3522871)) (node (lf 11476967587) (lf 106115691405487) (lf 7047258153) (lf 85772107743256)) (node (lf 10920940892388331913224) (lf 128107132035271) (lf 1007667) (lf 117659824472116))) (node (node (lf 7674638256168252833928) (lf 106114751733905) (lf 14832853203) (lf 141304291885280)) (node (lf 120956816408716) (lf 105015911276699) (lf 1153045214430625952) (lf 3424597)) (node (lf 95119098552483) (lf 9371810785588751548590) (lf 16846266603) (lf 92369446043676)) (node (lf 163831125229611) (lf 14027432133) (lf 974935) (lf 139650191573046)))) (node (node (node (node (lf 84122371432581) (lf 1638472) (lf 84122371432581) (lf 84122371432581)) (lf 97318390292621) (lf 14430150867) (lf 16980599019)) (node (lf 118209782145171) (lf 33538661720085) (lf 139103322218701) (lf 3277077)) (node (lf 1318945) (lf 68723570860061) (lf 1062975421309026468) (lf 3457393)) (node (lf 30239724216359) (lf 1153027620231119024) (lf 1135037413930598572) (lf 1376296))) (node (node (node (lf 95117487743109) (lf 123159530176596) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 1761367) (lf 140754468946156)) (node (lf 101165808427144) (lf 105015777091751) (lf 123710025195735) (lf 3195179)) (node (lf 88521223381137) (lf 69823350956091) (lf 9076843046387410583718) (lf 3375485)) (node (lf 127005875364007) (lf 1026932878649892996) (lf 139654017663150) (lf 117659287601196))) (node (node (node (lf 5435957257) (lf 139653278580836) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 712777) (lf 141304358756543)) (node (lf 33537319477269) (lf 106115288703145) (lf 6510321697) (lf 3277117)) (node (lf 12013854883) (lf 106115691372703) (lf 7047028777) (lf 100065759117336)) (node (lf 101716168335497) (lf 114912455598217) (lf 2023635) (lf 138550545711156))) (node (node (lf 14161240211) (lf 864788446912512144) (lf 14967070875) (lf 3318163)) (node (lf 2214846487) (lf 138001260044443) (lf 15772475619) (lf 3342687)) (node (lf 125905692565667) (lf 9371806279240076607646) (lf 16040943787) (lf 102265050841116)) (node (lf 102815948431523) (lf 15906480325) (lf 8523800631) (lf 116560715481146))))))
set_option maxRecDepth 524288 in
private def p2482640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x283450e855b0f0928c60c683bb0a39289646984f2943b283450e898b8f1628944c58a310f1128d625f8a33884a111a518c60b078a15142a9855d0f1a1ddc27c853f036206d4517878708da1d5c01883eb07d2105c1d98059000e13142138446945f107c47783af086a13841f1498b944a151422a87870aa615743c6877709f20ebc4c5818d0a3928b604c8058945705a41504a29868a0e12513c421086928962a6878e944705ec28d4a2189f6146250eca0d08de1e14232847108b61e1c3ab8789083e28743c785490f1a287e1d78438943b107c2a283c50c16263c04b8a1b000e140429f81b102aa1ddc4b185590f19286e01383b107d1284e4538a16941b284c506878a9427284c3084a19802202dc22283e4942f0ea421a4a158d0a1c242854a1394221e4c2f885f50bee17e43c787890efa130c5098757013a112c227841f078a1e1c2348784942711cc23687850f0e0f144774a118be61842507c071048e0162506ca0d08e21d5a506c6110be217d42fb85f908ca11bc3c787890efa1e1c3c2841f141702741e2844c94130a1c18682a0940f0f2c2b383c6940b18543194a03919a18ca500c7310e8927fe2b985bf04a6093418149fd8bfe27ee2d4854f10fd195608a847f099d194e32a85d30ca527e62ea85d70ca127de2eb89f58a1e22bc15049f38282050c40a46f98c6a10c43a287310ded1a1e36586870df210c24f8c5ff069a0ae24f7c5d70c6927b6262805893d7278c02c89e9818a0da418249e383f6278a4edc1fb13b5279e1d7851893cb16a42e549278ce2249a228c3c508a1278e1b383028d471a1c35149e1861e20224efc36d06de01624eec4c30c0e199a480c2951201276e062805893b305dc0f449d783fe0c224eac4a913a7107c21b49d1828602da4e7c0cd07e92736311862910c925be1ab896e939712ec32849c98f6626dc3db49c7821226b61828309021a26b210dc26b00b107de0fb821a938b17a421b49c38c3e270631083f4931715a44c549bf932225d24dec321061a1ed24ddc36306ca01624dcc1f102aa07ca498c9310e1926de1aa82ca936b06cc02c49b3864a1dca4cdc325133526c619083250f8d26be14d8299000d26b61258058935705ec0f749a58bf226924d4c88d0c21269e27c8518934b18444468976934705f415749a18b2e146a4cfc5f50bee1eac1e287a4933b05f4154499b87162524153499987fe0ff431e4997836e07ba4cac61d0c79264e302866693231c2430886850e65263e1e2860b0899263630a858b0c65262e1d7896302f626260038987884610e24c2c54d13071bb41c549818c2e18d24bfc5370cd925f6390874692f70ebc28e4979835e0a541664977850a0a924bac5490a1d25ce1b086090cc925c6457850e92df0d6402c496d836625964b2835d12d717841674969848a259e086805892cb0d74163489184de06cc0f846a58d0a1b22344c6890d491c16448870492c70ebc4a9851c92c309bc02c495f8e3625763a1870492b705ec003495982f20aa2350c421086d19fe33f86a092af0fac1f483f70785255631f86450c3e229a4a9c5e9087125461e283ea929f181c22548d18aa6184445983888ddb1bb44688610929b0f1429f494b8b2e18fa4a4c88b0dcd1afe39e86be928f179c321494585c60b943e749438a9218424a0c54d0c211c1e3988706927f19bc40a493d829e02f249dc79d029e1e9a49cc2e105c61e7249bc56905c6062c0f749358b1e23e235bc8b50d6d24ce2f082aa92631d3438c492f869a1942496c3f3096524ae2c988a6925312a432049278c3a18fa492c8c30715248e20f844c9243230438d491f8b9a193448ec9170e31246e14882aa91ef23dc3a546d78d121b5a48cc2ab05620a4448249178e9a1d2a387c70f122b1cc43a849138e621cba488c423000d243e27c85650a752436148890b851e001a484c44b0892182c1e44907824a0e2a482c181032a001a481c4b90c99240614b800691ff107c22548fd8952190a47dc7510da71cc436948f98b2a0fd247bc74d0dc923d6250849107e923ce230883091e31a2436648ef883e111a476c423086d23ae245863491d3053402c48e78c662396345873e91c705a428d48e1808208d246fc2e30561237609c814b00b1236e0b582a091b30cbc0b882a091af00ac3b348d5828a0162391c72b0d171a2c39185d891a704f40a8805891a31a2439b48cf82de0a82466c6830e89232e14382a2919312641fa48c791860e1a462c63511871b9c460c7430e8122fe0c7817d000d22f645a872a917710a42f748b98e9a1c3245bc6e5116b1d3436748b38e5e1cc437448b18542142c457c6c9115b1c8438448ab850a0a8a454c6890dd9229e24988a5894a0fd237ac7430de9228e24788a1893e0fd244fc05300aa0dd2340c72d0d021c14284489d893618f244dc3f309691a0e34186c69133185c31948978c66225630888938e8222463a1872c911f123c1fa488d8e5a222e3a186c49113021c15142f985f208c2443c6250c4e0fd2442c147026e0162441c149074522060bc8189000d21fe0d1852690fb125c25583f4834b06942d5852690f321e443dc45b08de20c243cc84908be20ca43bc45b08e21daa43ac83d08b620fa439c54d0fe521c62a6885490df0ebc21a486d8fda116c3f7486b8aa6153442d48698aa61fc2433c2630709) (ReplayFast.packedGroup 6 0xcbc2c486390e821d0c38d873f0e9a1d2c274846d09a6041c2be881d0c2a15ec40c845500c915ee23684e9020e15f4242832f0b1218e43a087430e5a20742f984b70f3a00c42b38a4504b3182c1e28a35165a0fac55b83f509c2105c2da8b27089d041e2698485065e162431c87410e861cb438d873f0e9a1d2c36787750c2a17cc25b875908aa1dac03287710c16159c1e2857b165a022c4818ab680cb17cc2d4854d0c9a193c2e585cd020e019412c84bd80a21a7437186ff097915ee3058567078a28d45968ab707ea15ec29f819d036e2b543af4b2d87fa0fe41f14b1b8c160f1427c85391207113c2d389028afb13a42be8455090a0cbc2c486390e821d0c396814f10a217cc25b893b0f4915f60a7857d127700c417280be8d8b0d7c1ae80588afb053c242857d16360b6c530457d890a0cbc2c486390e821d0c39685f9096e1e7a274c46d090a2c3c26984e90afa2cb458d86c50eb224ec23484550f421e94591c6730c0e130c27a83f9082e221c5914b1b865e2c6c3cc4b3b88aa1fb259cc5f910fd2cde0b8816b0f512cd62fc87f2966712841fa4b3191ea1dda597c40307e92cb62be84e90f3a1f94362c16b0bf225dc36287430cd71cb425b457d89d22c3c19784850afa19ac3ce8b1b8b12157431c87410e921d0c377872d0d9a18442ea88da948b1154409466b8ce6053c16d8361074115f630484e9161e11b419784850ec61d6433983610cd6199c30986290ec21b1c53344e9961e11b42748609163615f43b1836105b2291433385e7059206cc46983a0948b139426383a512c309dc4b0457d85ba2c940a78361148a0e94137857d09c22c7a2bec6090cd2199c2f3857d059206dc2de437386e20dcc02c4b2b882e13d2592c2dd0c1211a422a880f102600c4261809d017a112c0a685ed12cd2c6e33984eb0ec60b742348455101e204c0188951813a02f2274cb0f08da1214274867309ce25443b14b13805602fa274cb1b07f22c3c27084e908da11a422a8b251626204c41882e5082e26ec1d04b1387f2138427486071626203c4438031082e199c331825300b2026c05b4b1389d20b945898b2984ee0e9a589c2e507f213a4589841b04de00c449e8b2781360162592c7630ece1dac44384170c0e2c8e4dd866696372c3c236832f090a2c6c3b1875f0b120a1431c87410e9211543a186ef0ed61cb436684c3054613d4043814914192c6e587848512a2053c58d827704de2c7a590c5b307e9264e4c985bc963f13d4263805892a30cbc3f285890bf218e43a087430e5a184423484550a8a15344078813103200c44a84b1d91262b2a58dc14f16330b941d34b17805601da335c4c308aa1daa334c66b0bb619a258ac4690ecd2c4e17289bb07492c46234880e91370fc444d4b0f88ca2092586c02b00b12c2e20685d0896f157430844b1896e0fbc2584a4180522902584c6c705452c1e045844a8d8f1b1c5008634960b15fc1074b0384060fd2580c17703fe08b257fc1ff02cd2bf606480f295f700bc0f84af98e8a18c257bc6150ca12bd6020813f01f12bce0db803103e12bc639787310e391a36394868c92db0b644b64aef889a113c21284ce95db218c30087f695d7185c574c4890c692b9e16f82b095cb0c9440e4ae3916e0e1a570c28d055d2b7e0b7855703ad2b760ce82d095b7083c1854a4f8a962a4c5274ad98b06190a56bc287061a0a8a56ac28505752b4e2ef843495a312a421b4acf8926120a4b3c2cd0596093c4b34acd86be0162565c31913012b2621c85ed055d2b1e1898898958b0ab4561c5ed08712b062ed82c8957f00c40a080be957b175c31b8abb8e12142a55cc03107d12ad600b8ab4956f0f1451a853909fe0fd24bbc2851491232e0b789768d770c6446546a58d4a1aea55ac19d03a92ace31989210ba1180e046860305712ac61ac80c506012abe0a2896e955b09d4136805895571c24284497d8c621c264be87089553161431946958d2a0142553c5e509ee0fdc21a4aa58c3a20b2551c11501ad1a1634286ba954306dc1644a9f8e0a142a54ec18b05be0aa254dc191055d2a66200851e952f027c1664a958bf21fda549c51112ba1ae2548c09d08992a3e2aa8510951b005c0eb4a6f80f229ba545c5870a152a2604e82ca950f0cdc1644a858bea218a541c5e30ad2146a540c09d05ba0b2a53fc5650a3529f605781e894f702540034a139386187c2f28a1294f306bc1644a77876a147a53ac30f070929ce0ce852894e3012411a434b833e0d2c15b42158492057410a4a6f8222035a536c5e309f6228c31e4a6b87661472533c31514cd29a6101823294cf0a1c46d4a2389f215945114a65946206340f7851b0a3a0ffc00683bc94c706344ad48e9827623a2530c09d0171297e04e82cc94bb13e430583c50ac614fa52dc60103460ada52ac2630b12295252cc88d0545295e2b281ea94ab185c19c863314a7230c1c24a518c1a183c42184551099293e2a581a303a129365068a4b911a0a82513c493144d1bee3a686fa83370a4c1aa8304832f065c001819a94930cbc1504a47880615e41fa4a45829609dc17283a48dc30a34154435380a20d4c34c87150dc1290e4498632948306340f74a3f80e2016251ec19302fe001a51bc5e5146d28ee1da8434947313e41d785630a3928de21a861f0c4228761da83f4941b)) (q (ReplayFast.packedGroup 6 0x11b43b587570662021c3678b510c261c6e339835b13b9096612c846d0ebd096614e825904e20ba4242827104ea0a140a484a106fe1d2c1d0867308aa11b43b08b6f15950dfe13a826d00b225bc0628301040623d212cc1490942121414e825905d20e9c1ce86730e361d2c02a805306fd1c6e242896f008211b43ba87590c2a23d425b82030e5e08c4398858315f109660a4849109421214216862f0e3621c43a588830ce6115423687750ed61d8430a8acb069a09623a5c3371376115423687750ed61d8430a8acb04b31cfc3a0874d0e861d2c396864f0c22169c2d4854504b21dc2438c49102921c6c4b788f5040618ac180830301da26bc0c2822c8e37105c0178b4e816702cc3dc43e18b661992059c62f085a2914059823996aa2c8c54a40b38c5e10b45228485016609c411c889b16fa0f84438845516f62de21f0c0b304ea08e458e862f085a226c2428a4504e209b438d83e116ed1c6e3398629163e13844c9866887c30a1422a8b750c2a1b3c02c878909a613141f046cf8662021c58443e1941a1ddc4c587890e56026c3a684490e1a2dca11cc4850c5e10b452280b304e209d4136825701b208e41f0887108aa1b3c3398b1f08161384334871b0e861d045658b7a8e37169c38d872d0b9e12dc2a68b310b661eaa367c455050a12145b78acb0f36200440584b70aba016404d84c50e5611243a683c50e1a1b3a49ec5a70b9d1b3e5b8880687c302cc138826d04ea036411c862f085a29145b543d98136131422442398c5e10b45228485066e0e4c1c6896f00b226ec438811b022e13d449e83d907c208e4224861108aa0f562ae87a484730a14242872b0e5e1d3439886cf0e961d145658b4916ca202c15b84ff0c2a193c0ce85a70a7902ce11c83d501652df656587410e921d0c377872d0d9a283404386ba96f72c8c4004b79850a11545b78abe816718bc2168a45090a0e741d182e50ce6139c27180b316ef1df43fb87990662185425b8889912618d2059c4550c5e10b444d828516ea02cc3a087490e861bbc39686cd141a0cc444440b38c2a0a1426984850c6a18c41988585141a262c59887890f1a1cac3a686cf0e1a02ca5bac7930f5e0cc452cc08714b212da059cb730892022c05982bb07d6068c2b1878e96e70f143c78b718346113e2d4852a87ab113c317842d148a08e41ce82e51106138c339848510e20f5447a48718fc621c43cc43d588aa0b94242828507aa2dbe39f87410e9a1d0c367874b0e5a184425b85450aa615343d2879b0f5e1eac3d4861713e2022c58d43d5850a2b2c405879b1002185425b86310e56160c2c2874d100a1b3c27d8b6f016611241ed83d50a312dbe4e8808b057606740d1880714ba2d72227c62f085a291411c888309ce0e741728b6e889311242ef844e96df23d4101862b06020c0c07680c5019226bc116800b147a004c4e883e507da029c1e2856c847318bc2168a0104722c76317842d113626ec4b78abf0e821d243a186ef0e5a1b345068331010e0a8c35d82850fc52afe2428acb1692202c1988ab78c2a18d211cc4a108aa18bc2168a01066e121458e82390fda1f8c4dd861715961fdc39f87410e9a1d0c3a5872d0c9e18442d3854510e609663058ab68473115419b8485085a18bc1428abf0e7e1d043a4874d0e861bbc36786d90e5a1b3415b8611096e15142a9854d04b2185c18c82f1054208e40d481730d5e1aae39e86aa84b320043cd88070062096255fc285066e2b2c40089bb101618543188585100a2afc3cd84b70e562d943a68a5d0d9e067415b4abf85ca2afa5b6c60b078a113a58ec62f12de28065228417005a2d3c23a84f5072202fa183cb6900ca0c1c3dc469d802e02da183c62f085a2034522869d060e2c74138826d140217e45af4b6b96ce0162500c62f085a12c424284650f4e016425b8b670e5e28044014b67818a0c0410f80f0963b2d7c2fc8b1c8d331c5434c4b5f88ca1fba58ec62f085a203434e8307148a2d7c1ce82e5090a11943d3880310e32c7425b469d860e18bc216848512de26ec54a8b670c2211945b085450d3a21c2183c62f085a12c45228275005a010403b83f9095a11ec0784301860e179c1804a958be62a525b4c46508da1db25b3c72f0e621d14565846510052d7e2588b5b16be100c2564b658e561cbc3a687310d9e1d1456587e30f36201c5b1c28514b52d862328455109128065008aca96bf12c45ad84ad080a03c44edc9db04612d7622a880096b711ec5ab80f116b301144d74b5788f211ec1824b558bee17e43f644bb9006202c25d880096a7016402080f096a311b43ba875f0c2a0a145844b4f80ee101402084b4969b26bc2f747238e4618425a5c35b07452d2647a877e968f036425a4b45878a111a5a1c62b07e92d0602280ed135e0c2259fc0970895096612c869c967b003428e4b2d85960b2404c89b4964f06cc16446c78c2a1b1a542c57307e929160a0814f0961019603286fe920715342ad88368dff11a440f44e9866e169c327406588aa0192083c11700b1019624284e9020e18bc2168065065e162431c87410e861cb42328859109217cc34e84b70ace1e9a34ec60b078a2cb4256847788ee11d4223457d836e29743b74065865e162431c87410e861c6c39f874d0e961154232858910b2215430a80648af717cc5424107890a) (ReplayFast.packedGroup 6 0x222440586150be61b3c31a8283050a1d043f187430c1e0b6c04e872d059602f4443802b0d892226339874b898613c2366ca0d0efe1cdc5be86ef085e1b3435d46f9901a031c37c874b06aa0e8c1ce82d908da2da43ab87590ce60cc424587750aba18542f988890c211d2e37c80c7101a11b45b487570ebe122c142874a9487182c1e285388df3203437c82db06aa0e7237cc0c714b2290c30a8b090efa0cc424580870df12ae61e28ab89613185414286cf0f051a6634c805094b317542e985f90efa1b3e24586ce94872034063846514862c245a586730f161fbc3d38331050a2962584c7f7050a2dd2521c2e5073a2c4c4b740c7818e1cba48ac1b504a91cbe2368764844b00840f442218db61d0c3a740c7901a019406382db073a2bd436241fd8e5e245432741d38c1a17ba063c80d00ca2d441d1839d05ca2c3c33982210fce089454a8285018e2d5c1a6882c818f1154234879b0ffa20042ae84b715ea1cdc0fe86ef16121af407c80f300920114063822f147a01e403f80b7131e005c40381a303a507f60b4816f046a29c41178805008a03cc063c0c703fa0162112ca950b06089454a87f70f321f8c30a8a43096d08962c1846908aa2d9411287fa96cb0a14405883b0c2e0c645b78632844b0d345b34221844a0882063c0c701860fd40038a3d040208ba0fec1fd03f20fd4065800694870c645214225844a03e25a8c80d00ca0cdc57a89bb152a2d441438b578c2e2d9430b828716ad2d465a887fa96cf0a1c30b83190c661d2437786cd0d762d9618c842f01e62b2c060874905e61b7637786dc961320142c28b0896af1aec3a6c68b0d851b663a686d896a32bd44b7496980e225a25a1c2c901620b42566c2ed05912afe27e8166948b027c165497f92fe0b424f9c27300b10896024822493b7067415d49c9800e26bc25ac1ff0605088625a8af513b6012402282211391276e4ed80f4844b011411289c9935e0c0418180cd168512d611a804109691bde3158302896b08d41178a71008a07ec0ff8203135e016400383f5018a024c2148080896308040b343798b3216441fa437786f2015c1bb40b3922e1caa032c06501661ee2183c2930f6e0b6c159860f013a2722059c0b3090a0c1c40689f3151a1bdc4f9862f085a12c41368275159a0a4c52284b5072e01644f68a00948b04f402c4a0188aa11b43b549ed8c1e028416544b58c5e10b425886f704da09d44f98acd05262d5c25a83f908aa11b427a89ed0ed527ce216862f0dee09b4522827513e5220e2f3866688f311e423a8666880b100c20282308def220c2428a8d1402185444186f70c5e10b4242829316ae12d42018405046a05a423687570662021c31a88cd054d2806441848514022a365be8b249403220c37b862f085a12c41498b57096a100c202823103f6234c1d1867311cb11b43ba489b8bce0b2237bc35506c218bc216889b0962121455f87450e621bdc2368757010e10c2441c62f085a291416d88830739221e5be86110aba1e6a441c42d0c5e12c424283550d8a28045be86a68e1b05a4116437f8e9a1c34292430781660c1c472888304e209b413a8acd06fe12842428a8d110e19cc5a8488795961d043a487430dde1cb436686bb010a1d642ae84b7142217dc3ba876b110e2772546c14913e70b6c4c5c9f300b123d604e8448853f0a7c54680be86ff220c1bf87fa91070524242898b11060e7433982d905b623d45a8cacb0e821d243a186ef0e5a1b3435d80850eea1d645a7c55d142123d63fd8b2311e9262e19b8149090a262c143861706322b2c39f874d0db20bcc06080f100821b124c5c35513162c96236876093170d54362842d0c5e280435348e581660c1c47a8b25060e262c1228885016623940368455102611b43b1809d016d2396059848506e6016440e83690c2a17cc3fc8acb050e23925a0c031017d281e503853a966317a42f2858093170c1c47a80b313162c965928b230ff12c9647a84a10166121456587410e921d0c377872d0d9a1aec042876302862cc440e8609110e115459288130f3a130c25b866d0bea16cc40c4b31816617cc25b84550f3a204c16e8a6096470a4c523c62b04060c0a4c5c30701660cdc47a8491090a262c2c18a470b22205c2a98b1f103a0dac1b987f900820a1c18c822d02d222c258fc6151422224c318498b890a262c3fc82870c2e0c64565873f0e921d3437786d90d9a0bc415081f502d208ba183c0b3101a0c1c13a826d00b204d45b482db13e7026405c4307816620342328b6116d20c1c04e89f305b60e7405e802d0d8902ce03280b30f7121c631585730af221c43324b1d82be17ba4c9c33106321dfa438c5e106051a9e23487fc81671a9c059846908da1d9a353c0b30d4e1c6e23487e88d4f21c435380b3090a17e414284690e361ff430b88e515951c6e234845510620a14317842d148a12144c987850d9e184c30a871b1075264e58e826d04ea264a58ec46911ea18ac1018b410bf2262c11685830b2205a441a8b098aa62be654f8610932701644b78b66931723d4101862b168208c2438c0b316211a9e0598306847308e4028430788d2119441942598b4e150a11cc6930e721a9a059c065101a0c1c059823904b21ee211cc4850baa174c2fc82390d9e05243be4259890a09645be846d0ebe0a143b0874b88aa))) (q (q (ReplayFast.packedGroup 6 0xef627e851d0a3616541de4c9982d6075a645c449089a2bbc2f6811b13d91a4e0c182a88d1f322c28c40398d261a3c01c4c97883e10d264ac4ff0bdd324e21c800d017532462498436991f0ec421c4c8d86fe1c0a5ddc16f1775322e00983bc991325241514c878b0e1732467c285119d321631084930c81270645389c0990715cc3324c8182de143a63fc49707e92e9e38586bd174d25564aa892b171d23ee47d8baa98fb13e429f4c7b811612e44844c798bda10da63bc3f50776289a5d1c64517922e8c3204c75917214a2639c7e30c2e1fd2638c34302460e1a637c32506261f32623c313188d31b638f86ea98d3092463449c998d6272225ac299096931ae14d80c9060931a60ae820e98cf0a141a282b898cb257c28449b7852626da631c9a90545318603d80a698bf13c427b84c70e81317624684c109e1316e39083fd16ed31662eb864e98af0b6c36282c9059606fc5164c5585160b5c1664c538c1e02744914c518416059a627c16d04c2161c5274c4d898623ba625c9250c7131262db86649243281449085cc988f0c9419487cd0f6a3116158818f02fa2e5a621c8ad0e8e18ca620c6331242172a61fc58502de30f63198c3b919a0a8261cc58b171530de12881c0986b027c213898e920f099c4834c3385120d3452d88fb176110a621482910bdd20ce41983c510910cf64028a5d0ff903f619e80fd070d08de11e823703a130c630b831f11d503f607e82f286970a241a54c2f8bf21f9a616c1d1033a0b2212dc25b068e0e12615c0071853011407c4c278c1a14040de853a984b06441544c2386260c643e74c21869a193a60fc2570b993076239882e983716144134c198a12209a60bc4f90ac6146a60ac46d1041304e4598384982310942f744518c161142607c4fd0a3d30360228014981706ac0ea4c0983560742379c5cd0de61742603c5cd180b169c2c04c038e5e2082600c4b90ca12ffe19f8267061a0e125fec16d17f715742854bf997421ec25fbc5f90f952fd613082670f6d2fce0b7850a97e30a2c16982a897df074456ec33715b92fb6143830d05e52fae1888be982520e1a53ac33f14e92f9e40686758cea2092379c23d081f1a4c379840e97cb1a2c14487e697c719c44164be185160b4c1554bdf855e0ac414582ea97bb19c433a8858927f24fc40e4bad8c16158c5d6433b84b60cec1c243518b2e190a082c619020a0d425edc101020619421a7c619069e16b43274bd98b2e1ee212cc19d04b12f5e0c782b0977f0c345df4bd5867e2ec247bc8f7070d2f4e27e800697a316a42fd864c89b7173c26d865286a30d443284bcf8756158c28c491f8a9e16a448f4483818212e42414bcd80ae014c13f4bcb923a17325e4c61f0b1e190a5e3c94905412f1619b85a70cc92f0e1d383a106be2ab25dfcad7067e2efa5e0c949070927064e08640977f25241c34bbd868e0d2434b4bbb8a96142a5dcc619067e17f25dbc50b12bf257c2e64bb5849e070a5d9c6190bf92ec630c8baa975f14e429f82510b7d2eb61e284f914ba14e412885bf038215cc0aa851a9397102c27945fd8bfa272a5d5c5fb0b52193a5d4c5830c892e9e00d855f03ad2e9630f8ba38c4223e25d0c59b0b260fd25cfc8fb0c9d2e76373888b11b52e6e06080f29733161c5474b979236001a25dc4bb13f12e561e28539172717a42234a7584be29d25c8c4070b412e3e32086450c3e18845c6c59b07e92e2e0b6850a971309842e84b878b06142a5c2cb850ef20c3c3bf4b8586220c9c3da4b8380a609ea5c0c5ff056d2dfe30285b30a71038e244812901c52df642985590f4d2dee0888079014d2de6020822c96ef179421b4b75833a0aec04581df816e077c05c4b738b6613fc2c0465f89ee197c277421b84e6086a5b8c29303fe05dc0d781670bba0b34164809906ce0164015827303d12dae1aa82db16de0e741368aad01322daa5b7c27105ca0e725b5c293058e0b2c2ed860d060607fc0e14b6783fe1bdc1fa4b658536291c1fa4b61882e01da5abc4710ebd1b4614287010546222c3684b518c5a120a41dc7e908e61d7a3bac77508e620ea479cb5111e61d9a5a8c45f08e61daa5a5cb2d0eda11cc4194b2d88e211bc3b34b1b89f617ba584c0cd0c5a066a582c40307fe10ea52cc62d0dfa0c123a1c0c506d20c0239ec29306d61cee31483028e73008403b473184da09d439347298b0a1ea2049c29b0846024c06780808e4f25bc02c80c506011c9614c83088e43179421c47158bda10ea389c77702de1e32380c2850571150614282b68a7b14f42ee85408dfb034400346e38c42296235ac6e30d69014637e80508d231c5434846b18e521ac230dc73d0c351bbe39e87128d271ce434946bd8dde1af2360c6ef0d811a6e398869a8db71d0c36d46f18e021bc238fc7210e3d1c4639087108c371cec30d45d98e4e176234dc7250bb1014634d80508d271a4c02846978d2e0142567c56316352a9e16e8b2c9433002450c49eb852627aa52ac32914a92a3624c8aa694d317d44a049438bea250a0d2c601034929662108ace93e3164c53449e38a92142a4cec29313c5264e14789a2926f0a244f8489185b22242443c031126d21d6147899c8df32d8443a46cd849a2c12063c80d00ca031c37c86cc8e83105c02c46cd9326119422a86cd09162df454688031002) (ReplayFast.packedGroup 6 0x5fc2cc8a76825704ac1c445558abe15543d449b383fe000c4eb80f50e4a129c1fa494990ae214c3d387d90fde20541928948825704ac1c289b30eb937060ff800313ae0a64024804107ea25bc4ef85030e4a18ac08989eb06fa33bc129822b0b012de60ff800313ae0a640bb8b0116f201241fa85030e4a33bc6dfc11300b136f600189d70c4636ee2548db99742190a6dbc267149d36d65d587dc9a370c9468d4db1848a36c26d9cdb30aae153c42d4db38f52151c3d54d85850a361452d4db18e620df26d7c72507e9157e2ab855f106914462c2851092930e144a488ce9b5b18fc2018640928f251c1574dab8ba618ca6d4cc750e5501a607980f700d201326d3c34d1701369644588c113de0a8a6d1c28d055524b61f8892c93af033431689af13ad36863118d9f979223e43214d9d8aba1c1c285473b86b61cea2fec0b30bf9257e2d4895e99b3128c66c4d9b87761c526ccc0cd01e9365e0c082ae9b2b0d5c10483028e4b18ac3924d938536001a6c8c1fb0459363e31680cd06091bde2bc86f69b1b051401e80f8820f0e9c1d0824500da041a59fc427167d2bf60a18afc9b170d143f34d8990be0d143f8423985b60b2a097c239025d2bfe14c850102ee2bfa6c3cd39086d361636b870a98cf17fc6334d83819a2d426c0c9e718a30ebc4a94a0b954a124c31e45a58c1e282a2cfc50318a10a062cf83f10b4909e613c8055050135861928d60923f17ec48f45dd85b217725b8c54f17e50ef600183bc96cf0b745b84a6585322d9a520ca4114c92bae18f8aea9aff17e43084ccb8ac6332a071c32b01c5034631680d09aa709cc6a94d318c1234c2548c60f1521314614c8c5097bb0a441574bcf89f22f3a4e3c053138d2a5e3078a96927f2f7449f4b738c4a2dca5bfc4ff16fd33c63158cf09afb03e407980450192001a5b0c04116c135ee0ae81c29af3153c6bbc26703a135d60e88d738d4a0a826b8c189055935be66d80a69adb01ac01a4d6b84060c226b4c5930c7d2b8e57185409acf233431c4d65817210e405d806b075e00d26b1c96f060535862c28cb09abf0fdc20d4d5d8b26191268ac03f0002004c005821d04460c1403b840901d6035252cc11b08fa133a068c0d10536001400083f314b234541844d5b836e183463e4d0f84ee343a112c277044935661aa82930591354e0c282249a23160c284494d8c1e04422eec5670c1a06dc1e285dd0a7e09dc1378d528bbb06dc2b385dd129929062b48a408bbb17ac2ee81b70ace3442510c3af0ad2288263ec56518f9355e2c7863e9aab162442e4d538bd627b636289ed00b100ce680803303dd354614981b306ce0b226a7c501000d353625586449a9717b42234d4982e2161c4f14d478a0206c429d4d45819203da6a1c2cd022e0b226a0c42b0bdd34fe14b80a49a7b00f40784d3b884622042f682ac9a73129c24a83f49a6f10dc24287098a121c2431c4d35887210dc1fe83be9a670a44156427d83d6340413e4d3183660dc41644c438b0a310c6894d2f83d6002c0f84a79852a29e2498c9310b9934b62bf830a9a571f7468987da9a531624502411180f20442688c2c903e200bc362437b836e14ec16482cd022e0dea38cc5fb0b5216142a38cbf0b9a0cdc38c82c91172067468845af8bf60d1c2d7864e997f18542c28cbe9a4f001c4acc28f12b134962c289209a47188c67c4d218652263268fc81304c61efa68ec81904c61f1268dc585197a344a68cc3c507d1345e1a68bb09a2b092c1074d138b0a278a688c5470a4d11766888d13107e117441e4d1388ce115c4244d118ed21db4229876a9a1f00bc0f9411182220292686c4c10c4e199a649cc93000d342e14a81bd0599342629883c89a0f000c0e14d05890e18d2681c00d078520ce419876d08d620fa680c1eb00da07ba67fc08701061da24f9c24513e533f61988323103533ee30a8ae8952f0a5c54b4cf9851a0c1267bc88b11820a842eb863699eb0c944b5c26707090b1e4b582c699e7042451f4cf18c5a0fd2677c24b049e059a608c6270c0e304254cc407153133b61488ceb85c20aaa674c3b11591339e0ce81e8859f0b9413b826f0d8a016404c82ce99cb025405d4c578c1a315a4aac9550f69338e22d880099c3224c5024cdf93de0a824cbc2dd132d31361e28c4c99bb0b7404c80bc99b702fc08580ba99b32a943204cd78e5a33564ae850e99a706dc30682dd0591334616685ed129d0cf62ae833d036e1e6a667ca5d1001235609a88d4999b246c440433d8ab6154c19e4ccb89f2297461b8a429993062c158488386c218241d0839f1106283a663c3c518a533162fa85510c21330e0d1852899830dfc3954c3992ba30e265fc547179532f63848a04997718543184cb98986111c22485e5084e028c08b866698cb16146324bcb975616a45e541cb850a22a447886d703960e125cfc5ff0a7e14e40ce85a7173e150265bc917175532d62ef843883970adc0e582a0995716a46554cb3890a10da5f9c58517e5220e085810f110532c60b789f78a2227dc6214caf8aae05bc0e8465d876224421bdc65d04a60dea656ca3d0f6932ae5d5870f0a5532a62a385fb194d113e2a3844e994f16a42924ca5831e001a651c5e90bba2a42650ca05068a231a441c8830595327e1948384993b0a5430681bd05a1326e32185e30a35)) (q (ReplayFast.packedGroup 6 0x30162ab80f9090a08b40b482310b062ac631887450e0e1442335c73b0ba6185442f87af0aae36fc4ae866a90670d5c055800303fe370439889d7053e18bc07c845d880a12b21abc00313ae07fc055829915621cec0a4814111aa133c1ab84b50bca176c22e843f177620cc2234bbb8eca119c4104aaf8aae07fc1928dcf066e12d430986330e8a1c1c6df43c18b0a000c3e983c1151e0fd4383862b0e3a301a549c5570b0a18ac2c085a7176d25f60ff8dc10462000c4eb83f514ca2dcc6d843c18b0a0f043e98409151e12144be49f38aae257c5dd4949880603d232fc8b91951136e31586290b7d0a9612385be853f000c4eb81ff1b82372c41384db053207fc314830313be37041b78de1066e1cf439d80ab0006275c2a9882b174208cc118816902fa095c4b4806d00ea0b9c14f87970f461e646ee85f91afe02143958759116a02d40458700853f20342a9829f0e6e35fc3f584650fde128c32f429f8aa60cdc45488f10d7a0e144a4895d0e5a35fc30887eb0f96175423682a5053e1d7a4a4c5530a1d136e00189d703fe37046e58827105a25242ae84db02d2335c508494989b605dc3cf44db8006275c0ff8dc104662e8441540ab9b7a20ac14c89a30fa207fc6e089491bd6379c26d89f30462160c2ae80ab1bd22c7c242880d136725bc0a280f8815725246f58dc11bce0a640ff800313ae372c4f985010156059c0b484db0462160c2ae833713662a4c39e8aaf102e1fc467a88b31afd2abe6e7880c9527217c6e7881c93671cec1aa896f152a05146ea8aae89b70a640ff89490a0202ac0b389f31bd637046f389a30006275c6e582570e6208a44b484db0aba14040b38169066e03e424284a713662dcc1fa49b393662a4c3ed885f19ea22cc5084a938b0a2c7c67b87e09367207440b86b78b0a2c7a26dc9f31b8225a44d982fb053207fc4a485010156059c114873104ae0cdc6f58de71b7a000c4eb8dcb10ba206c2ac86b70e7a21942f98a1111a21cac39989170e3e03e424e84a710ae0fd460284da8d6f07fc4f98dc112d226cc08989490006275c14c85010156059c1148db116e60fd40ddc4a701f102ae4f98337129237ac6e08de71b7a0a644d1800313ae07fc6e5819d02aa06ec0de822d0466095c39889690b0626cc089805901561f7c42e87f50bf232bc35b8540815702ac54988170fe20c942ae85f91afe072c39b4a938ab205bc54981d081571f6c3e587cf0ab217e430888d10e561cdc39688b50d7a230415b82bd03aa175c05586310eba121457a4def89e620926f6c3250fc9370600189d7009237045324deb83622bfa6f3c00313ae07fc6e58dbd0532268c3cb87ad1bca0a644d187971b7a1eb400189d703fe372c3d4822d02d2154c6f387af14221cb44ae8dbe9bd30c946704de78e761cf43ce8799064a292e6bf8285149537963d482570e621e7439483250aa633843d786290e7a0c0c3cc8337182635fa670cce11421378e12b87310f3a0c942d48d249bc3086c5804949929227ce25a800313ae27cc5324ddf911a0a9a6dfc231045a160c6dbc1690a1527ce2538b76929337046de89491b6e27cc00189d703fe372c14c89a31b7e08c4116858302d22af439d8677093a03e26eec797134a1e626dfc9f303fe37046de8969048a1cc44d9811300b201d433e8679093a197a6dbcdc1160209cc4b482451b7e26ca4f9cdc11bb225244d981131b6e27cc5804db78532268c6e08dd90006275c0ff8dcb1b6636dc0b4822d04ae1cc46edc3371b861e5c3d687ab0f3a0c942fa8dd78dda0e126e1c3370fa205bc6eb885c9b6f0a644d18dc11bb225244d981130006275c0ff8dcb1b6e000c4eb81ff1b82372c14c89a30b0608c439883371b861f6c42e87a91baf205c42d8325198a374e459896a9b87000c4eb81ff1b82372c6d985850f5a218466b8cc49b6f376455e8aad1b6d2af619b8dd306d636cc55e87a90f561e644f187051afd2af66e18c6d157a375624280f89b87370c3d64dd39b66346c2bd8dd110ba21845bccb790c2137463a7885b0fba20646e7ccf51b3a1ba23a7c74f103a37243f04db79b6637641aa873b12de0e9c1748af5090a15ec557885d10c232865348b798e0a278a557c6110e5a257446086310c2a142c42f49498006275c0ff8dc11b960a644d1896916f208c4116858302d204ae557811f066e32841b689df06d6221409f812b0f4e11c43ac412b8256216c40c87f30bf2373a095cdd51b662dc40958267157a13744a44ca19b66047c19b8d1b194222141b38dc31ba21fdc42f881d1b6e218a650cd1b1b66043408f83371ba604fc02c83671b86375c3a787dd10321fcc1928ca09baf375c4324dd98c4624a26e9cd1b1baa374c6ebc81d0fc237244314dd590ae11c43b94dd39a3636cc6e8c74f10b620642bd8dcf84ce23423a7c61517562f2c3a7826712ba344c40b4d1b8f2e1ea43d687af0f56346c3ce4d85893a13ba636cb71103104ae5b8826712921744636812a96e31f3c40b87e51b0a2dc26e1c81b04ce370a6e6c7a90f5e32fc3d54dcb82fe0de41194dc999ea1b94373891712ba2dc442f8dc58c2a2eaa55ecdb31b8a371c55e82670f592af619286390e9223c41508285157a1fc26e3c2670f2d37166e18cf70fb61f2c3cb8a4f0fb933de192838519ee1b9a6e1c7ad0fea2174527886094ef) (q (ReplayFast.packedGroup 6 0x5f468d825500b203e457a811f110a1174408876308ce205222ec1ff045a05f40b482310b06099c22e870d090e210455787d48e1b07fc116817d02d208c42c18853155e1f6222ec63118961d1419287071a550f6e6e081ff038e1d0c6f0873d02560fc414f862f0156000c4eb8dcb1b6616ec1ab83db02fa08b411982570b06100c1fd86790e1a117442f857b11a21cee08f80f888bb18545e5885b108615ec4688465023e13dc42a43db8c5e117468d873b0b0608c412b83db0e1b205c40c8cbf10390f6e2c283db0fb511760b4822d04ae117438687f68e7736cc3178dd11a350d5e1aa8356838f04ac1f881ff1b820a640e387310e7610142dd89b306af07fc6e08731045a0554095840504aa235407c41c782560a7c00189d703fe37046e583570e9e23ec4b481c702ee378411980c51291071e3a78dc10006275c0ff8dcb053e04ac1ab88fb12d21e740ff81c702b608cc20180f891f707fc580822d0f3a056c0e3474f86ae0a7c317800313ae07fc6e08dcb096a0c0431480c51bc21e743cc87af068a1174116816902fa346a22ec2571b990d5e1ab817d15c10d5e14f800313ae07fc6e08dcb06ae1fdc26d8267104e05bc3e5845d0fc20d1465f445d8006275c0ff8dc11b960d5c14c829f0fee07241338db30c5e18a46ed830286af000c4eb81ff1b82372c14f83570462160c22e826711f62abc19287f110b6068c1428d731af111760e48db3102e20643f28c6d13c6068c30083370e0612d445c86290a4e16a440e43578006275c0ff8dc11b960a7c12b88fb06ae12d4314845d102e206440e87258b0a27ca22ec29f1b82000c4eb81ff1b96095c22e88fa87b707246d98dc907b6161442d435784ae23ec19b896918da0c9467a86e7111623041508dd513dd04ae14f800313ae07fc6e08dcb07ea299428187250c560cdc0628de1025608cc118858102d205f412b8731048a169c1ab874f1b66170439e8c6d11f60c9467a86e70dd6222c38f82a10b9a0a142c287f091f71f6c3ee87cb0b0a293a3a7c12b03fe000c4eb83f50e4a031413f897c86af07fc00189d707ea1c940628dc1025608c4398823302fa37842818a65053e372c3ce81c707ae1e5a095cdc103fe000c4eb83f50e4a03146f08a65066e0a7c6e5829902561d3c3d4879d0e621cec1ab822d0f5e1eac0b488fa8e9f37040ff874f02fa08b4398812b10191d3e6e081ff0006275c1fa8725018a37840958ab11b961fdc3a74ab18006275c0ff8dc11b9636cc2ab8357102d1fde0b4822d0e62205c0b787ce8e9f04ac2c1800313ae299419b829f03fe37046e587f70f9e0f5c40c874f0e7a2dc23fbc00313ae37040ff8a65066e0a7c6e582990e621cec1ab83550fee25ba47dcd130c2a32dc38147f78fee1f6c3f8885b10be2d8c30a88fa8fef05146df8703122e1fdc3ee8dc50fc11fde38187f710c6185460247f7922e22d45b18dc50fed04ae00189d707ea37040ff8725018a3784095879e838f1ea43d581c702d205f468987970e160c944788c430bae0a820e3c33703fe0a64116816719de095c0e3873d1b991c3626d8dc90fb632fc3f044db90b605bc3ee43db87021d3c42d8dcf0fb904ae15e83810006275c1fa85831b8207fc39280c51bc2299414f862f1b96136c1ed812b12d21c3226dc1ff0a060a640be816719de071c15f82b087b7370c55e42bd853e0f6c54984da856b0af42ea82b4952716142ab86811afd136e13f87e6888713bc41243db8006275c0ff8dc11b96209a1ebc27f06ae140414f800313ae07fc6e08dcb05320f6c221816902de08cc40b87f10b060c9414283d7066e362431484b4888707fc00189d71b82372c14f827f07b6110c22ec3250aba292c6b087f088870d5c406440980ca20421edcdeb0f3d0f5e116816704ae06741c286e50dce22d44608dab056d09fe6f5829f0006275c0ff8dc11b960a641ed84431bca07fc00189d71b82372c413829f0156000c4eb81ff1b820a6428081bd02ce18341ed822904fe095c0b4873d000a2a4c2c2855707ea0a94613854307a60f141eb8409085612142f786131561110e0ff82990a0206f40b3817d0fa109fe0ff874307b60a6428081bd02ce08a412b80ab0006275c6e08dcb02fa05a4306873d06ae37ac14f862f0cf215c4613853f048e0a9450783c704fe136c03a85ef088613d41e08acd0b0a2a4c22e4acd9082119442943c18fb61e5c3f085570c2a0f021edc29903fe14040de816702fa183439e83571bd6000c4eb8dc11b9608c41ed8acd078e15c461389ff09b6094c64e82c9013a0bb2566c3db03fe370400189d70a0206f46f58dcb0c1a15c429f445d8f521e743d787a1064a32f454743db83fe0a6428081bd02ce05f46f58dc10462183439e835707b60f142a189ff09b6179412985a515990f6e1ed845d053207fc280860d0e8602ac6e0800313ae001421585ef16c20bec07b4b618c1a06f40028c9d059202c4052445d83fe000c4eb840501d636ba1edc1ff1b8208c430681bd0a020a7c31780ab0006275c603840508ba0fd4315857313d6309c2a18cd707b62d8266bc00313ae07fc6e08dcb1bd6301c20283f5046215cc2b88c26980f370407c466b880a03e21abc29903fe370400189d71b9602ac14f8deb0e6208b40be866b06ae03e46038c0507021e8c0328796980f0e0442080650fb5) (ReplayFast.packedGroup 6 0xfec27a4a258046372c29788650146189c31285e70bf217d42f8846d145e19cc261866910861fac1fa85b907f62892517ca1d192d219629780a30c4e18942fb846b1b96008c1c083f5145e01944324a2f8bee14bc05186270c4a17945178b1b88da20f2517ca1d0869219624c883c8147008c6e5852f08da17e405485f110ca0d845aa87eb083e028a432c5f70bea19cc2f889dd0cce19944268b21107a131c2dc88d310c9104622384ed08220f22051c4c3129e19cc4ee836106ca0d8c05188d300f6222462e8b1b1191219624c84f7082a0162297cdcb0be6376c2f985f710a215ec05485f10eea158c1e28a2e88d7372c01185f10a5e19cc2fa85f70bf211ac3fa8861109e0d8426189dd1a1a19a42f286250b720fd44698a8d168a36c2235c5f90ce6187443284c31baa27741b0836506c61fac23588d300b22cac3f448658c3a2c8424f861d0ce6190239ec3c50e7914be4328dca87f710541fd83f700b2269c050852f05a12c8633985f70bea17c45aa884d06c225cc6868b20932b127c4ca48658bee17cc42888651b92376e23688469b93126c4e94a4d8e2629326b9c72d12ba32021f3c3c50ac613e42128427000e0fd41d98bcf07f6147400583e697e71cb44ae8bf29a5730f45a549958b2a2652679c5b312e5322651383f4925319c44944c5f89520d42626c4fd0bdd14861da85990a4128ae515851e906f129c6794023804620dc23687a2906f008c6e58dbf0bee1e9426185f111de267c23987a0804717dc2fa8dcb1b7e17c42368473004620644098811189a203a011c47308da17e42fb85f51b9636fc62f8023105e20c441b841f0be2301464488350f0a13e424e8c971b920ed42f78c111ae5008e6df8dcb18be11b42fc85f51bb617c46028c890046210c695885a8047130c1e28b6d11de111c51a87eb1082109c050856314ba2dfc0df81bd07ea016401180069bb70c942fb85f5107a213461e8c051095317e239846d18be20bc6ea883898bf11b42fb85f5015217c46448ddb0cde378462f8dd51085378630e883d12521e226eac66f1ba937763f883510f6522c60b785591161376e4228861189a213a6eac61d0936190262fc66f0c3a277426184d3078a23bc39e83710f0e369c62f4d2b9a561e3a6e8c47108da20fa6e7c7eb0f0e1ef43ff836b0956125c66b4dcd876210f26e5c471104937263f48295052e001c1dd843a9b8b0c941868cfd1012273414985ee987b174c2ea856309f228e44f381690b0630f26e1c30d0f3537061d483f49b7f17cc4164db19b6220e2554c5d31551220e441897298bf221462f4dbd8ba6175461f4db188d621126d7c16f13eb17544fa4da7907e128c3c3485990b2128c3c94d438f42350c41a4d7984e627aa6b9c62507e92f1636486830e3e1ba42e78bc5070910ce2f484330a3d35860b788269a87099c0b78c069a73174c5744d2b893a346e20f886e9a3310841fa4d1390c20c9440c402980520eb468c4cfd9bda1fd267bc655089519ae024866a8827107c21c43ed9362206c19787b68047008c1d6841307d933ce1db843c99df33f43c883250f012b96572886499af2c8c1fa4a5794c6295a65fc18503da003421e40338aca13e45318a4100651b1e36382a0997b0c6461f439987320e541654cb9884a360a5fec58717f932de1d98006858729741618b6c9913175404183231912241a636c7f50fd612a43be4c078baa2f1e5e3838a980b174c2ea8325187d2fa61d7843c9797212c2cb87be9703211469c879096e30cfc5b84b7985260b325b8c30d070d2d86131830f16870ce41c24acd8d622ef255ec08715ad2a06307829315012ac61908866955f04b4134838a9513004c1df45c98b920e12532c5531afd293e1318589124127be2fa889693af011407b49b38b1218ca4a6c2c9129a0b1a4cdc15d038125f6489861092bf0a2c16b82ac92930a2c47dc2d7055523963078a8890c7128c322485586722faa3fbc32317d11f860c88ae08fb32e4c2a1474f83062b9a3a1c2891b4d1cf63038cb88e770c9450247258a922de22ddc285068a2e0226dc64706f9119e51488c31409117616f895887b715342fa89911a910f0614282a085db350c6a88058857b0ca42438c4a838f000c6f582bd0f3d02163ed85590f2d000e00189d703fe37046e580ab0532071c39e87431bc236cc22e8257010a05f4154823305ae160c1e082ed0e661c7c2e683db0b5220a21edc8e5108d0f063d787ab0b5228441abcaf10b990bb66628a1110c5021614f81ff038e1cf46e0812b0e860fc42dd835708ba095c1ed8337096a184c2ed85e30602000c4eb8dcb1bc236cc05582990e4a136c042848508060ff41fc823302aa0b2416884671b6615b4176809d07960f8c1e083250c6a1d243a288f112260a842ea861089b707fc00189d71b82372c14f81c70e7a1d0c6f08db308ba1c9412b83db066e12d430984da8e4b1ebc3d487ab1bc61e5a26dc1690466160c3fb84db198a1cb439988c10e3e18cc2e683250b521f82042cdb30c5e346c12b8337010a03e467982431685021639d8467010a1f6c3ee87e10b0a1c364af89e2810b0c944cd838b0dce25742878841010a1dba233c8171032207439287ce88bb07fc6e0812b038e1d0c1ed8337096a184c1f8873d0b760d5c6f0829f0c5e02ac00189d71b9608b4202816902aa))))) (q (q (q (ReplayFast.packedGroup 6 0x57c0aa8c1111f2305a330cb0f0cc127260508cef07da0dac4e48d7993d635d600f8d3f827e02da424cdad07e919866898dbf0bf217dc2f8866110261f9423c88108cc3344c4248661107e17e43f58dbf07ce317e237882e87cf0f142d2856314ba2dfc0de83e68cc3344c2fc85f11b7e11e43f788850caf11bc3f44479883e32fc27c809d089624042f786250cae198423c48498bee20f42f885f30bee17e46df8c5f1092213c61ecc3d10f1212613385f7109221e42fb8a39075e05a44e6873d0f11317e6e2832506460c84427878918be1efa698c5910a3d344e010876492cb0b6c46e81bf12c934162ac8dae99b30b740db82c6997f0eec21c4c1d836e0b3a011c627004511e621c843708f228721f0c62507c12e4e0db82cf03e12dce2a184450cd92d2e3148c6a966b0eec58dc1930a3d2c360068d3495db00b405f49a1830e2682572c0b9017e026c5864add868209741c24aa78766109c0034a95827e0162462c485118929061018b72945f174c6824a078baa05bc13385571ae927660db88c900b217ac2dc81ec939b12a421e49ab8c5200a2464c373154d226e0d789aa910b107c50f4453910a114c2318830910b20f422c882e9087007c05f483b805a01623bacaed0bf617fc3f9473d864604a4603457b8aca290220ac0250175073e1c28add039d0b062e9840b00de2acc20d858307ee147a014caf513d5008e2648666804317c40118b4b004217d42fc857b0ce600a46f087f309860d8416c86670cd2179c3128414805317e42f88023004215ec5a5867301520b0426180290e7a20ea160c6730be20b045aa457b8bee008401185f301522a542bd88510bba1dd240cc2d9036e2a5c2ee8032882b34c42de42c1836e0d8416c8029058e0b242638d3e805306dc1b082d91136199a010c0290bea210c0148b4b0af617d46ea8861082a216c010886b0581105601485f5169615ec6f084c30be2210c20f88ef143e0f22014c029082a17e423687ea8e7318743378662882b00a454a80a9169617c42fc8b55098623bc1e2883a805336fc0148023036e17c40118415169511ae500883c85832aa42c28aaa83db281c2a140299b7e07b40108023036e2d2c05485f10e7200a420f880b103216cc235841f058236c240cc41f004606dc2f8890f08d711cc2358834901711cc41c47398bee213c47985f71b96212c39c85b308d610841fa8499075210f239cc5670bee372c42585f10a7617a4235c5530b0a34da160c627119228ba0f6c023036e2d2c2f881ed0582105620a84c308d614b62368c1c88d7159c1e28b930a7d10562fb8b1a858337545a541ed8be6376c2f985f710a237245a54021804207b42fa8b3483db17cc010857b1bc22d2c2f882b31b8a17d440c8d13061a19bc403836b13b9008601081ed0bf233f20f6c5f300422a545a5866f0bf21f941918cd90ef900865a580230be602a42f882b30e722b946e2846b01420dac01040a1853a028461183250ff102866f9881a804333bc1f680a11be2130c14e866d0b6616e4442802118460c940638d790ff100861f68cef10360c344048293139227ac1828045004209cc066841500ed028626188ef083e00a40db8909013e02840f6866d06e20dcc160888504e6354c6c2800700de27620f6c49d0b7214b402c888504e6361465f806f000e05dc0f6446b8bee204c192846a8e730acc5a580230be602a42f8862f0e723714337846b13ba0dac3e4866f19b11f266f3879386460c343bf47398c5e134c40e832306420c343c988590f92202c4e68deb13d6051c139804101ea03340648007030a1ce44f88415882a0fd26fbc6710c3a220a6e8c84f063220025a5cb4b1ba137d63f788151b8a0c8c1928321061a1e2c42b87c110060dac1498c6b1bd60c145918007019a23864f5818511c20fd26e2c29d0bc6179430e86291b8a206c61187f89be70c344044df190220c944224ded90220c343ff4de78ff20c5c3c0446b8bee11ac40948e184e6166c4704de58bea20a26f1c58f0a3d37862fa85f7109924ae19686410c7e24ac3d94d2f836e34bc4804b4b8bea20a42fc87e70a5e36fc01180a90be22d2c014c1b7083e30d41e28567088e14fc5bf84c90a02001c01483f49b9717c461e83c718f936c62b284f9146236c2235c5f70bea17c45aa884d109e06dc2354db1920217ba432c41f085a1fd43f1877d18da1ecc30e86430b36164c43283f499e70dac14982d0968b156c2a98834965710b44538b80964313e41d789e7144e24d2235c61d061a20041b5829308d60c12432c4c91b0511ae08882d08823109c2f740a3894e3632011c79f00460e042f88dcb08d6028c6df8673082217d42fc806510ca0d845aa87f30fd6130c2468a25919218942d9866290cb0e0403286730ba617542f88d0d0a5e277431486251192210465e87fe8823008c6e58dbf0ce610441b0836310ca2d52208c0a90046372c6df84111805210e236884290cb234c3a544118ce617c4686852f09862774334862508220fd2297c5f7104510462f284c30ce62a3420885b911a50fee3128cf2814711ac6e58023070214bc33985f90146189431383fb0cc20d841b2836307ea01644698a8d082a1fac03284f287f714bc05186270c4a179c2fc85f508d6372c01183810be22194512806511920fd442187eb0ce6130c33485b911a6) (ReplayFast.packedGroup 6 0xdcc1b082d9058e0b2404e88190bba17ac2f3876d0ee61dbc3b38b45014616142068c410b4e2dca0cdc3d7033636fc2fb80210ba617c43b5884f0f4a0b740db82c106c2356466c8a790592374404a809913b230742f58479000e052c1128d2f03da212c00785450b4e161458b840b18810b062fb819b0f4a00843b58dbf10260b0419b836b10020c1c43c42c1804217dc160876a87af17e41eb85f11b7e2d54010875f03361e641f087e908de1fba1f0c3c50062159c55c8b7f07d60fdc1fa84c914650f5e6df8d1307c20dce68985f10a5e02741eb83fb05ba06dc54b82cd0bda0a542d284790a6e2d1416e8661036e36fc2fc85f30be237d4003885306e627d46a981710f8119862328c5e8af7354c0034537813a324a23cc5eb036e15ec48043fb83361e7a1ebcd130a5e02740cd8cd90f4e0f5c1f3c46f0f410f5e04e8cd90336267c629837188ca1e8a183c30d036e0b740188567132e07c40b4825717822822160c5f703361e940db82dd1b7e17c466c82c914f2025404c85eb000e27640f6857b1aa6169c4258d1f0f7e154c2c38171176d066e1b88307058236fc0cd8673070217e401085f116aa1d7c3fa84c3029e222403287eb18ba28921b8c2c11b7e0d8401085f7033619cc2f88d0d06e20b6c0a783a086e319cc1fd83610ed60fd426189dd0cd216e44698a8d18050c1e1608dbf033619cc2fc80210be20c1c5aa875f0986053c39c84f509e216cc1fc888e860f0b040cd8dbf0c3a19cc2fb802106c227741f0876a833730bc0cd82c105b60f5c37c85f7060e213c2e983710baa30fc61e884a86e3066c2fb82c1060e0b6c1b883d7813a25945304371909e3744198832f0f121efc0a08b6a83370c1c1608dbf0bf200843af87730146066c6de876e83370084695837081470d841c0831906620cbc3b087570eb618a4584819b10662c8c5a5899d07ea031400389eb11aa2ab406380a30ed10c1e1608dbf0bf2175418383e707ae11e43f785370fe215640b782a10d9222b42858583124d14de6df81c90bf223e432b44799b7e0b04338861d0be20d8404e82db12e608e416385ed0a6e2a421f3c3071b7e0b04338861d0bf20f5c1f087ef07ce10be23287ea87cf2754495877c87c30b6c6fb43d7860e36fc16086710c3a17e401085f10ebe0d841fd802310910dc65b48768860f36fc16086710c3a17dc0108b550ed60b6c44142c19b7e17e42fb8d13060e0b0440987e5098602744a78b6d083e203c234881085830c1c6898dbf0bf217cc2f883d70a5e0f8416083710fea30143f843719b7e14bc261809d129e17b46b08660858317c42f985f91b7e344c1eb83070a5e0f843f384f90be236fc29784c3013a11e41f3894f089217b42f2866102d20dc4474897f066e0b044b585d30baa1b9c44588c1054610bc234863510710b062ae85d3108a099c67a88c505810dc62dc83710cd90b0627782c1016d19862ea85f105421b2434186850dd215741338bef12d50f8667e809d107d0f5e1838d131b7e17c430e866f07ae130c33185b30b7223a4451874a87af344c18383d70bee198441e83e11a0a212a1f0cdbf0cde18742fb8505132a0f840b4816b1796305c39ec46910610f862ae82671b7e17542f882a1180e1a0c5e2811f0dd2102c4b584f5066e13041f083f48cc3344c18383d71b7e19bc30e85f70baa22742c186611162212a330c3071b7e1874337889d1a260f5c2fb8505132a165c2c78bcb07ea347c0b58c5d023e301a1ebcdbf0cde18742fc85f106460c8418683d70986198c2d985b90cc21df443e88e909e1198630e866f13ba0c34191836b137a2d245c743d78cde17dc2f88b550f121efc40084a31aba0dac4318d0d17190c1e6898dbf0bf217dc2f985f10cc21cf440987e5102e02742ac816f060e27d43f28dc519de02841f6836b07ae1e12183c6610e7a205c0b7855913ea1cf46898dbf060e204439e8814860f17dc40985f90fca02742f8841f13aa112c21b87810f921324252832d06d6335c183473d8cc217e42ea873d0f16200c3f887ef19fa1fd40b78c3b145d200e3c5873d1822198468981c91b7e17e42f985f1013a200c41fcdc513911e2e39e8c110cc2344c2fc8b5f03921e2c401c465107d1e2e04e8dbf0c3a18bc2f88321061a219423287c10f16200a432c32303921e4c506878d0e2633cc39b8559033a1af46bb478b86d60a7c3c2cb4b1af2001a39ecc110cc2344c6df85f90e7a1e143c58d050fe11e2e412878b08de157c6d788348f170f146298841180a21123c2c325064633f467780a107da0dac5918b8113551cf660886611a2607242fc85d50f161e143f887eb0fde05bc4ea8a4d04ce1cf23c2c1c90f0a20fe5be8daf10a51e160e485d5107e1e145268129039211bc6a1478581b21e1241fc09d1b7e18742ea83c516da314c651855d108205bc15086c9115a142c2c1863f1b7e17c432d8543033a281a3c5c62f182236fc2fc832306420c343c58d8510ca1faa3c5c83f13aa1e2a6c2cd13064617e46df8321061a36143c2c46f105e27543c24d858c3a0f142d28c53084a373c6f687bd0c860dac2cd8cd69823198468985f710961be40b785590bee3044427832513e930460b7855916aa36fc2fb89f506460c8418687890f7e200425489aa961f11bc407481588ca205247cc4f9078a332c2b18a5d16fe)) (q (ReplayFast.packedGroup 6 0x1c4604d84488dab0a6c45d46d3868a2d7c3aa8af68c931b4c3a886d50e22068c2a7864917551d4e1a285a90ca61d4c38889fc96a7188c14d80c918d60c2410181fb16a603c4079804918fd2ee614d80c91ad60fd25dbc62306a2125c2558045032627c41fa4bb58c460c0c182820303f6031443e8862973b316415b49578bc22c1a1f4c95700260fa24fcc917116a27e2583c2830bda2c1c15c49f9878a2db415ac08b056909662a082590ca51f6654a8cc4856b182c15a82b9033a175c4fc864f0972169c3ec4a8d804e2a325c7c28d01462ba25c6c5e11a952df612f83270709231e19588c696f3021c45548c7918e2ada5b9c0430fcd0efe00883be96bf0c940e540a38536025c051481986422e7440c4b53821a0df25a5c25f193d20ce0668832969314fc29c8155186d2c86031812e96130a3457fc2af02d2143a203c0f90c86101c0264a958aa22a52577c345067e1f8a574c905055d2a5639588b91985028e21380a2952334d400984388087010c4164a8d8766064c6064a5985160b7452c8a878062009415681790316244469a4a5999ca1f02021c043104928ce2c2889693eb116c409499785ba27d23d3c4651021010e02187a692f3159453189968087010c3c381b70c1a0b7404e8a9712f2105400347a788b61e9c3078822945f00c4512c3af0ad20fa244dc85b0ad20fa444d8cb68f4f1e1c02182dd0f4e27d601889f4941315246d48610940f119442049f5813a02ea3d3c04305ba0f243d3887893b3116c425492389f6160247dc4ff10c923561c386e50dce245c44589f905411c661338718918b18646004849956a02f2401c45910791e9e04e8c8a80872094021880c8df30b5c145899e890307d40b3442b890210aa29ac7370f0622a4424404380861e7a26bc46f08b61844418855910960ebc13fc195030226220e7c46f08b6184442688310a8a15640e74043896e252439b88a9008609fc06c82bf109109fe39688c10e6e22a4395891700861e0c13f85350df20fdc26b46f984fe259437c45358f9a2ee43eb427f808609fc1fb84650a6a208234ec46f103d14d620f8cb30e5a230455b882a84ff27544d54043852623ec4628043096e14d422d827e8a6b1cb446085350f4e1f7a29ac72d11820c8c46a427f8e6e09fc3ee87d70c1a027423287d512460f14183c46f0fa509fe454812908ca0c8c1c3833710522084411860d052602741688923083e14d44934043808612da0e7cb211095010e22d80430f050206216841f03361a7421b40438fa20a4c46280810086267c411408190461cb446087370526183c04e808110520c1c4ec81cf1006119455b848513a61ef413f8af5000e0164022813301f1200e149830710061f1a0e7c6bd1152073a4ecc293060e1984401c27f000e01146ba8059053f0314429404390460a4c31189e90c5e183c04e808110060c1c02c813f016e007c0038c9d053e010a41fc311107d272622d87d6936b116c41e49b188ca1f524d5c4651041267e307809d00d702ec05c806b12cd26562548b770c851ce656b87fa89af1ce426b8ab692ff05bc504497388b61e924b2c4a916ee1d2a4a7c3270f152316462879e924f188c2f748d599f620aa462c55111a633123c3c45b10451a764538786839f097c0b588d5039e047c34e48038c1e2314493880282bb188c149815c92571cac39b89171152194426cc4d9070d249e1b4836700b220ec69f48f999e226b246ac3210f150dfe2d4837e91a716a466048c5813a183c1e48a9115de11242f6805700a604cc52c80b705a2341c01a48b182ee086c0f448ad8fae0c8c3c448a382662a5244ec9b5058d19263248526911f2ed462a476d941a02cc3b6488985260c0c1648883849235ea401c6230526200a432c2030b01218e57a805890a704cc078425b8642097c40c816b0f16096c1a481d700bb017409748158c320a1c1868b71067603f4097833f00c20e12401c803102905760ae88149007188c181820b10fa1d2a160c0c916a50afe19f87fa832f165c607415d85a2057418140438c4627a430782bf06ce01640cb859f058221f4066804301f1065e311819702b617bc212880301f22f24021c04307e9200e311880310f921260948beb070e20fe3e487cc9067125c07948198642097c1c2481585a20c0c12481c29007163c33d863e8fdf18340db8c55012a0a2c16b87c191020ab23d3c61506562ba23c5c25f07151e1642780070652063c3df457b8e6e1cb445488c1156e1eb44048a750f8d0bb616e81b70c1a0c9c18887b10f9a0a4c5bc8aff0af60bb20f8c2dd036e18340188567132e07c40b4825705420e141418a868af702542bd46978242049c34b4781864a20aa3b6c78917721dfa3a5c67b0c81135e3fd833f16e2135c57b4739909e2ee440446c984760d4a342c30d0ff519c63068d0a8cc326c43ef83290f6117c63cb83250f5917764de87cd061e1ec2297c4ab07f7011c07c43f798de02843ef43e19b861e5a1ebc6230c7d0ee629f853d09fe0a9217dc0c50c1a0a4c4f5805905f606fc164437387720052183c60d037e0d9c16842c190fa03ca112c2ad031234d2040c297084e027c67b80808337187c64a40219bca30bc0108dbf0be20fec0db852f0986344c04e82dd19a100862fc80210fcd028e06480808043066c1eb8dbf0042174c2f883fb036e) (ReplayFast.packedGroup 6 0x125c65c45278476149a1bdc4f908f20dea46cc5950c8523563118640915b164c101822e90f3125c6cc486d8c461fdc4e7485389f6146a3fbc4ab0f83166c321474b8c1a06dc48746d3866e0e0c616465791b2162c6b344d98a8a147213fc3af04fe28e226ac3af04fe2b2225dc16915c1010e416804310490ec627d8de282a7021c097410f91b223344c640a388423242040c5650a39010e4068081118e010a038cda3188d010e03889ab0086028c4e487e7068a054c22d8879109e293426c810f0c22281442585450b0636020a9c32508b6213a051c7d11356010c03880810fce028c1a2882b0c2a054a112c70f0e55028e1928cef07da02840e380a3000e00940c28045002a0ec432a410f8c2a24ac26c8611140a2adc28384df09aa2352057c7c108460892038c7f7135602041718da300e2010c369874b0cae0d140578031017602fc045811f070e1b9445a8917057224dc25d40af8fee26ac040887900e30b8c20f89d5086e124c436810f10a622b42f0828f171a112c00380af0312323c03881e9079214c40f948ad85c61f02087c10f099d0896156818b044921b617180bf0172009454380971215195e43682e3083e195c01880bb191e025c693474b8e960b8c15882ab030617b41468ad117091d2e4b2877b107e0c9c311874b0f611fde36987d088b31fb422c87e88da71e1c4d589d5083e1b4c5b9834508de1e0c3fb86e50dce1ba445a89171116244c1e08d7f02d2151440f82b512c620a44a188268da70a744d5832306420c3445689d508b61b4a456c7790f92188c3a5c74b114e164c52d46d3915a1b4c400415389b218d426a84df11ee2bda038c0bf19b601c40a944d98e7e1d2448b88a909b22bda367c2850d9d24b6066849713ad24262a48524918f0b8c46282b103122432462c2e305552186171818b0551214e1718427012e02ec0188908906f1f2c40cc2e30fb3060c158426b84d636423c2c2e31b451d4e66682b08c930d1432487528103020441247258e4a3312040c08110191db663d86508e4b22f45b140ab815617b42f284210846001c181883716051c3e41586150d15135e181870f0611073e1fa8bc90f85072e2808299124d02064d58043039602040e784d712e514d6094832b070d135e43689c9068a116c42784d70c2a15ec29a44d78fb2213442784d7109615643088a4d06520c4c3df880115c205f43c28423086e129c24a85fd87ea18ac5dc44d78bfa20041898a4d09ae28e443c45fd851a1f8415787bf09ae0ca452641cf839e1e7a29aca0d0bfa1e220e7cb73068a02044d587d9039e1cdc454872512ca14d2392c6d30f0604a446246d38cf6376229ac76d17d6338a0adc4a90f0504ae00980068103072c4d58043083e020409587990f5a1e5c1a2857b0eee10dc21c84a7092a12141fa88190f52056c3cd8313156e293439f846f128622d448b87a1056a1eaa0adc41f01460a3431582af02d2004c00389a302b61e542f7858b0c161c943d5412b810226ac0e58043083e04ac1a287d90a6a03642bd88610c1610dc21c892d07fa0fd423a8447078a195623788388af704a424488c68a6b1f641a2841f0fa210dc21c83fd0a6a1e442598a0d0f1e293418984750e560ca43bf89f90ef21f845488ae08a6b1b4c25b841f086e12143ec83450e561cdc45a891711522c1c29a8b39056a34d432a837d0af5195620f8437092a063c02282af12ae195442984ce96732184403831314992c1e39688c10e56245c45a841f08720d14051828d055e2a440098b07056b263c1e282b4960f216c43080071a42268c3e246d3883e32fc25b83450e6e22a45c7853512d60df40c88a9b17ba242a29acb4b14ea20221bec7c706261ed2095c41f0fea1f2c21b8439090a0ff40958535156e1fc43a2855912f904ae195831306521df43f187b30256028c1468ca5055d0206040879e839b01541be4081808626ac20f81cb039a0d143ec80810da62c1c308855f0ab2216c305898f078a10dc04d88ef0926133a583c1290e6e22a4462c26707111b4e0e683450fb2020425b841f197e04a439b88a916fa0e246e3890d086e10e454d84930f8a2874305819a810327543bd8a0d0f1e1cac3058081116a245c1468b07118a1dfa0e6c9d5083e1f2c3be85350fe2156430887370e5a22a44ae8b0915de2fac3f141cb808607340e586d312e5072e0e6897316e60d1459c87830646072c39b84b6967325944d54ae38e5a156466a41cd80860a744d5841f039a1b4c3cc85f10f5a0d1430a88190f5229344a186110f5611bc2a2860b0f420f144c78a1b173e025c6a74a4d8c2a0d14495481988720ebc1f346d38fce1b4c41547938ab21842369c345064a1b4c5af874909aa2ada29ac439075e195a0e6c9ab083e010c4ea81cd0f321ddc1a2812906460e1c23786e50dce1ba43d088b51116244c63383c10c22022c0b48545131e258c3d589430f51073602187e7068a14d4094832315c6072c1c387370dce222c1e081cd0c2114d602189ab13aa1f9c1428535083e0a741738a4d0fb228343c9878f0e56182c45a808118ce0a6414d808b192514d64d5841f197e010c4ea87e7050a0d1414e82e7103214d40948323070e1b9445a8c670116359229ac3450ef228342cb853514b719ec1eb470f82260352324c6490e1e175c52d470f8b52153c5d5870f1671))) (q (q (ReplayFast.packedGroup 6 0x334c41446fb8ee21d2c3b746d38eb62a043df46338b5217262a685c399821842282c7490e8a22a447889130c2215342a9855b0882023c40381f10ff901c60c187b8803711b430a80030a0a1d94355801b00e207f42d78633089f113c2e445af8e7e1d2448b88a907ef193c2e3838483fb185430885c303f901c61c083f710320df200dc6ab12ca16bc03885530ab61e143bd87b10fb61f4c0a181c7151a006a355c32904c6294c583407192ca16bc30a86110e561cb448b88c11756193c58385a700e21dec3d887dd0286103c2428491094218c41fa85830c5623ea038c6150c221cac48b864f0b860b8c03845c38c221cdc4548bef112d16be30a832b11d61cfc3a48745122e22a4489864f070a15f62e386108a0b000c4b28337067e0d1428284550afa15342a985af0fe21d7c3f1877d0f962e3c3f645af88d21104047877f0ffa0b740188b948afb2594308872d11822c1c2d786ab140a16142e186110e5a230450285850af91aae1c084f307ee1a4c1be44f383920a4c2fe82dd0c961dec3d881431b1e2c8c279464b96e626322fec75d0d261d6a2e1c7cd100a0b54664457d8e5a2304583857c8b5f1d7c3e582e30fb115f641387b90fc21f42282c003068a0cfc19b861511d6115439f8745122e244c308854d0aa614144038aef067a2002282c46908aa11043f987f10ebe1f2c3f687e914ba2b3c14682e3012e35c40d8800688831154216829314a2023c16e8a81059206dc426408f88d21dc4500857d0ecd000e4158003011e11043cf444f8dca1ba448b89130c9e170c3084441864a25ac1abc6e9122612da047c08f0f3d086604e8ace811f11b41338349068e0d1419f83250c2a259426984b70aba338439587370e5a1cd439985890df622a435e88c10de21c7c1c588eb00ba2c8409785cf00b616a43258c0b0d6619fc3b287e710521e0c3dc87fb011e0f3c4f58441103e17942d288228007000c41541758432075a001c46d06ae259432380030f2e1d643d5817505f7115423487a50f421be45d641758c2a1ea43948553112e2c7c1948313065612143ca879b0eee2bf40a181c71855000e30a83570c8e0e0433c896509a6099c17d84b70aba1cac39b872d0e66245c45486bd11821c7c4758b0702ea193c32883850712169c2d684b90626047c5ed805d0da6075c2c1816900061f743e687b10ef613e4207849109420fd431588648007160c1898003182e0abc14686a68007000c4034175960e1854475850509a60cdc19f834502ea113c3ae87cd0f621dec3e58b2302860a4c6c784f39666103a227c44f0b5d05d61a48347068a185458388eb04ce0e2c02e81d503ae06ac35786ab02e90bee133861506ae157425b87370e5a22a44ae88c111d60bec2fe84f30fb517f61898615096e1cb44608b0711d61ccc38f895d0e6e1af4454872b122e099c2ae8647070219e44b285fd0ca20e2425c811f0da616145e588048da72c7c2e88485139517f632384f310b61dbc6c4828b0c1a0b5c4c681690da513ce2c2850885f72c1c30a889714522adc1c2838b0b0a1fc4242833f023e1f6c42d876f0f1a1f0c16b82fb10090d5e236882b06ae191c1c086790c2a13cc2fe879912fb15341a28d7f01662eaa2fec5a90c2a2594324854f0f96293c308872b0e5a245c4608bd511d616be3f185fd0ef913ce2d484f30f2e1d642a6828b05ae293c612879489e716a430a896509a6153c1338a4f0c221cac39b872d0e66245c45488c10e3e2f545d58bd10b5e23ac2e78337069212e42058b210716113c3ae87cd0f621dec1498b230286363c59984f2889f0a2c03882d715361d6a1abc46d06ae113c5e087ac889f148c6d988270c2a16a42278a5f0706193c4be875094bf16142d485cd12fa1c721abc5231b660d5c42e876b8c22197c39547198c1e297a1abc76b0a4636cc2d48b030e321f6c6e383568e330b5c38c4b038eb2099c58147198516183c30a85231b661c6404e82cd0596067419b8caa8ed711543b54b038ede0d5e308858506ad1c6638c87588ed71f5c4a4876a889f16a46928267089d22ee3168007135e22ea536c59714da2682566c3790a35006e00d8006889f16a42c28615140a2c0c39f826904ba22e448b844f0c9e0d145664b5f803e01da2ecc28516be17622fec28d0bfa18b4066849101e6051c4d64bc5831e2b822fec77d0f66071c570818f000e2f146a280490bf9000e146878f00061f12600c103025d2fbe2e2838497970a343c687c3038e2f2a207c1c71af9006e0648bc501e5006600c801b081d000e0018bcb95c2063c00380c9178a35140798049008226b431685fc978b124425085fc978319243fa470d8a9e1c32527c329149d2b3656681a69773009c05f47198ee61dc438c876e973f26641e14b95828602fa1f4c0310ace0f141f482b0970b182c5ca47d9960e1f643d94b739236268a5b4c263190d2d8e20a890085f72bd417d80f296731b8448d8904960f0ca469448eb865623aa581c5a90a8e349257bc025017d033e0678058924316242d4892095a31eb4003862302ae0c0a564cda30ec12a8622a884e8e1b05b42c3870c950f11543d24a5b94f2001a526c60d1541268e44088bf0f29263614582a892cb0e04323804316d1027e213809f0895236625588d892af0a2c495c2d505551a4e14582d50d2521e6026887891ef) (ReplayFast.packedGroup 6 0xa4c36f878d093e123c2cb83f5040613ec18484d70b0201fc0e985c0811f017c3b286110e6e22a42278ab10f710146028808f06460c9c13981c90bfa069c2a682ed0fb909ce0b9855d034e1e5a047c0510a8a017c0018965070209cc04782dd0a9a154c151808704fa0afc1c286e70882222c1b48367054e0164474816900560d1c68042bf8ab615342a2862304ae0d2415f84f385ba15144358af316890d2612b82dd1a3a2bcc3dd427d85ba0e0410b8ab10dce1104445836906ce0a9c02c88e902d200ac13e8347858a02f219ec7db0fba0cd627c89a085470b744b2845508820da41b3805911d200ac05e809d12921f5a047c54d0aa6023a139c5450c4625940b9855d0a9a154c2ad87ab0f521e8430684f904e61e5c04382a30f2a0d442cb894b134e146c27183b302fe1154003809f0f490a8e55886e50dce115448b888b0f4a0a8c04e85d7159d09ce16b8b3882e715743ac405180be1d9413981c900a20c8c19381a705da184446987dc80a3017c3b282730c221cac39b872d122e22a4478895d070a098c19a80870546175c32785c511e2021c15388a9070e04841c2825d04d2098c0e480510d5a14240b943358392069c3e842bf86a2061c24f848f115a0fd2139c2730646113a139c6110e6e22a41c2825b84ce1e7a0d3c2d716e61b82040c2631bad017e001896509a60cdc19f8345068e0d240d3805f0ebe1f8c3be86230946050c63582050f3206a43c287370e661f2c454871f04e61ecc190826304b60e2c2ad886910e604bc3f48a6311b213e4040805b1b420ecc43c427398d612d4615425b8642098c2c642058efa188c635875f0286128c269855d0c221cdc45486bd040a0a3414c87cb000e096c61487b2840b1df43af84d3040a1f2c12d8bb50f6508166c781430946188c19e86431b4203e437b8b9080bf0afc02f81a7066e000c4b286470c460a4c10285450a9a154c13982dd150229341e589030f1e00c4635889a84e70a4c31187570df61dbc2518c6b13fe298c64d4205866e0cfc10289650c221cac45c827306421bcc19a838309e60cdc22a86d287070a4c16e8a4d0de6188c3c78ca90dbd0cd614986230eae1d6c6358d8f096a2c8c470800684e71844399871f0e6e22a419b8349068e25942698273066a098c3798783070613ce31180288707098c3dc43358526134c13982dd149a188c1c58b210b9e17442d485830f1e0b0e251864284e70a4c311875718d6363c4f482c30eb6267425a8b23000e0fd40c2859b00b209cc53842c384c60e2c59085cf0ba2169c2d485870df50816149862312ca16bc16e8a81129229343bd87dd0586128c2d4854d0e6613cc6c7871f16d2367c3ed405f80be0afa0eac61f0c420fd402480f880bf069c19b800312ca188c14986af0c221cdc39687330d7a257438f81d5040a0c8402f87770f2a363c377405f92ca0cdc14986af0c221cdc35e872d12ba1ccc38f820506421bcc311833500b6017c36f8d8f13d6073a02fc3830c462b7c02f87d8866b259419b83210de62ef435883348de7128c24f848f19ae1de219ac3210526188c19b83350dbe363c37781cf839e23643e146df8f1a0d443bc43358c220e0c39b86bd0c460d1c1a28caf15b227cc0d5420587060cdc311829306060d2431786f312921dec3cb84a30286363c63589e91b3e1f6c19a805b00b20814104800707f70fec1fa433587060d241a38345067e2ef434c86b10dbe0cd4386816d18111bce311830509a61d5c3ac84a31b1e190c2c186f70ba221b41fa875b0b2a1dbc0b681d103ae2e6402f86f283ab25940018337034e0a4c35786110e6e1af4399871f11520d241a3834503aa1d02357c6230aba154c3bb87a909460c1446c8bc9139d075614986230c5e134c0ea877709460c1406686af04c61e54377cb230fee0fd2357c6230b1b1fcc1c541d584ce0e2c12d8b2100ba173c2e88adf03aa16a40d586af0dde16323a0c1a706920d1c001896509a61d043a587370e6622a438f89491b8e1dec3cb838b0946157431187f396421f6656c85d08e9718442ae89490f2d1d0631184d30eae1d6425182670aba190c30885830e6e1ccc454871f07161ca659085d0834f069c6c541a992ca184422a85450ab621a443987ed03521fa219ec623051a0c0c69184b5055e080c311818f04461bf44508642834f0cfc0d387fa83fb184422a854d10020cf440341a78a0a1d941918337052607f416e8a81149a0b0c39b88a907b20cdc3b282dd149a0b0c39588b903920d1c1a28bbd0d62069c3a0854d0e511d0629487288587184422a854d109907f606c833700060b0c39b872d0dea07f239dc55d03a907f6191808711e20a9c3cf8623010e05ac0b787b9104e07f421842c38526000c31189650c8e10b430884550a8a15742a685530ab61e943d58a510f521e8447285a509f20b0c1e28c35148610942628baf01aa34b22d7c75d05aa2b22282c765089f25243e843d984d2049e093838a83fb12141a841a9806229741e283eb036a0f643a0415392ca134c2d4854d0c221cac39b8917115223c43278653070a0e1c2eb810304d209740a982a28007000c415401b83521d0a001c61500360c9400181fd0b5e113c39d400388da0d1400d80030fce0cfc19b83250a0a1cec2c286330e961d84403880505ba11e4526474b866e18cc14987298eca)) (q (ReplayFast.packedGroup 6 0x201c4028c170d4d08863e4877a839b1e0c2518946820b089c12a805882070384133809100522594269805f00061df40d487e30946157439587370e66186436c891711521af438f8651069e20541c481030f962c8402e85d103ae160c0b4894681c3099c0e4809112ca134c02f80030c460384324855d14221cac39b872d0e6622d448b819f11521af44ae871f070a0e2408f81751642017408285cf0ba2075c2d3858302d22b841028c810442073431182210f1e1b7c389849f091e13e443283f484430b0c3bc42058ef61ec40e6c4a3081d05d607f8bdb0bae0ae2082cb2100ba05d42e840e18006188c048802900be259432383810efa1d7c0d481430946157410287370e5a22a44ae80df0f962ac46408ddc81bf188c146864301f20abc079800f045603140e684068123017c06f822104b6048407086e50dd222d448b891308aa299423486330036200440287fd100e07f430584f90b2e0f143e684b904b1006e49b834f0036041404841fd8ec21e6c40088050ffa201c0fe888682430c4419382b5077d038612d822101be017c0018385070e2b7413181210f361ed415a805101c21f32090c12104b6088402f861905f61cac22a86110a9a171c32787550dae24dc00d80918d6619fc04842fb916a245c34b86b117aa006a15ac7610f3620643da425b81be017c133855d14221cdc454838506221fea110c0df0052017c3af81a90fc61cac39b86190622245c454864f070a099c13185c70f321ecc070883681bf017c001864701be1b9437386e9116a245c445891308aa1844234855d0a9a154c0d481730432075604381d484331d743ed87d70fa61e5c3ee8a5d03fb0ad435681b1154d05ce2a9854d0aba15142348623051a07f450081730ece1dc43b7818b09f2305c4ff8a4283fb11a421681fd0432218417d42198f52212c41a82e307d107f63d5886110d506a6308855d005206a20eac3231155067e48b88b50b5a067c5ce40df8052017c06f808706460e141c3896b024207543aa875111e2244c45581a98ebe06a43cc41d584ba09a44b284d300be03842e3865308aa12f2070c323010e00a4508873711e222ac3f340df8eca07543b281fd064e017c001838901be038411082190aa6096c0f8879684b71e143ca87e10f5108862ae821994221cb437a843083fb017c1c281d50ec907c610c87b083ab096c3c287d0834f1e143e5402980be1d940d380290dca1ba448b891303aa244c0fe8619050e1a6a0eac1fd08aa252430c8bd508d2194425c864a8053069c28286850051054e2b2833480a315142a68553100e0cd4402402980be1414558876500520b740018381070a095c02885450a9a156c2798349030e26840f984f90b89014602f896509a601440d38505070a09741c3811f0eca00a400181530c221cac39b86d9122e23c411084a303aa07c43538619050e0cf65cd82f283ab0754403422183aa1dfa10cc5450a9a154c19e41d58c32018432841a78eca00a416e8051000625942168623034e1ba44898a0d1422050c1e6854d14a235445898058834f191c4b280030eca0144014805f0a0a2ac40ea82dd0a9a154c2ad81a70f861eec3e2803119ca25e20eac6230c221cac45c8ca703aa128c1e687b9133a218a0eac62305260b743bc83830f1e37ac4ce836900b218340db8d5314f60b320a9c05f02a500a602f802903aa1b943748917122607f422a8a110c322f5423485450aba194432787ab0f421e9425c85a71709075601480510eca2594269805f00060e04282829d04321f244de830d07c2050c25181fd0aba1cb44ae8c81100a07541a84219870a0e1c4b5826904ba1e6c09780610c320a1c328822101f900a60288765000625941498623005215742a685530ab61abc3bb87ab0f521e841b483670286128c30684f900b22f2446c85ef082e0fd423e84ee80a31d9402f805104320dec37286e70dd2245c4458913142211540fe854d0aa6156c30c8651097215f455e864b8fae1f743e9809d16d915f637c88291062212c0db888686f71d9410c82dd00060144377805f12ca0e041c2825704c615f42a2854d0ab613cc1a4818714da07cc1bd85c58062240a2beca110e6e23c42be80870e7115f6508872b122e1cb44ae82630afa1a4c3e686190c9e36d42d385c50c1a06dc48785090fb515f63da87b117aa1fbc3e242198eca0144377805f0afa0e1437286e9122e244c308845503fa11a42ae854d0aa61e9430c87a10f5608643d4457d84ce192c3cd86c31116186448b872d0afa193a377c949077d192e13382630f36192c55e8dc68c970b5c3254061870e0e140308c008b5f0fbc2d7437b8c1a0dea2c6c60d0b191b4e2c28d9c8c9317ec324444f8c02113a368c60911911ab62b38ab88caf0a3461243bf87020efa0cbc17f032d17f630e89288b5f014c68a45978bfe27e21bdc56506f5163616c8b9286ff17ec1bf4555865e195a057c2e3015d152e3068db08a6f107c29b454180421b42227c54b10fd11063068c1c879b0a4c4f443bf81b220fa1a3c62306090bb61958d38857f13f453b42a780421c02151c0210a8109f601084b6813f183c04f4273879a15520e9c401077d023e124899a80530144001862300be259432387650c221cdc39688a912ba113c558808f034e32040148776834f188c0d38029894600a20d3c623133a) (q (ReplayFast.packedGroup 6 0xb940f947d9850e0c6415047c985ca1db215ac0210e560ad430847c78dfa0fd23e2c58917111f0e30c892e8f6f0c744d947b5851a2a7235bc48b0d6d1ece30386648f6317e444b4241843a0904107405f851625243118d230606017c441894c8f570e9c1d0835f12c11e564b688dd01691e462c585088f1f0b5c1458005012a223c165478d82520c8c1c547858b0a27da3bec3af13991dee5e48c7684770de4607405d8d7a22a41c281d103ae040411d805c8ef30a3c0bcc179055d1dde44986388baf1574010832f02d6162452485d7112d132627c8a7e808700842128447146a1324021477188fe2a8a200c01108020f0a3b7c427012e11323b6c3a7073e052c4b7470d9a6a10e4000870c8eb70a1c010830d18c50cf606680f716b20cf23abc50505411d563128c48824f049c2b48a3112b51d2e01085f70fad1d0634086108d670ebc01089e70a3e15140b486b28df7352445786fa8e7b028c1fa452b8b5606842954739869a067a394c61918411c5e0b581d08e27185c345410f865e043a0e7c62b039d1c36006867e8e0f107c69b46dd8b120ccc31c46d78c5617ba32ec65d08790ad6361873f056a0a82240c10100b90ade14486dd0dae0adc178819d09011c062e685d10b562c8237dc28702e20c5415046f984061cc411846f382520c9c1c546ef8a9226fa32fcd490cbe1c0a109c5e309f6084c107824b06091b7e01086b58aa61842359cddf0c211ac61f783f30b411abe49f86408d371c1c5fe43e184c20f82347c8b913f9142e2c5850a8cff35bc05d465388c22002328c75908c21e9219ac33510361edc18e87f88a23154c288464b82aa0564164464985160b4c164463382de075a301c9df0cd9171e2c888528b8b0a5c52245bb86722bac46185348b5b100c2d1459784c62da46aa85cc854f0e1c45b82a68afb01e4003457b86561e0a283c3790a3d141614282870fc513ce086837489df277441244bd933216544d3442b850a1f9a0c1c2af03060aaa207c71d16d1101e2c38b8a87ef0ce43fa43e98afe09342de43cd9b5a0f320b0c161000a35021f0c55702da07421e6ca850c7d0ef63c884a110ad0e0e26488f686fb1624625437b8b120af2030c28b00c220a21bbc61717c90da6314882c86cf0654157434f88d220e21a4c62b1ad50cf607b80f30092010447c425b8656096a19ac37d0652278217dc2fb066a1eb4189879a866b062c46f42fb851a21843d683290fc21e5217ac68f0a350bae52e88288587115439e42b984160c0a15ac507140902062f98553010109a600d882084cb1f741e287d684b70c8c3ef425988aa208a115c4690fa5089e2ac8c8084431fa423487ea84330a2c16b88e48307060c17541fd8ad2062c4b141cb839607f2102c2890c0507f66c9892683e318b42f741cf8c5a28720e6c12501062efa0d4c4231a69067e48b88b50c321db449b4175917e1f1a0b9c3450af5049e2b48962820b188c3214103877610f2070c265024d037e01880251a69030e0ca82ac81231ad438b401b88da006a03fc7fb0c322f92030c2d51499017e146892a80a301fc215402991b22f241fa40038be6000a00dc5f300be038406f80290dca1ba445a89171226115430881a914ca11a42a68051043216ec0ce801b100e201466787fc80a3006c0fe402981be0384048802912ca134c02f80030206128c0b987650286030c030810502ea07c414280510c320c340cf87550dba0cf2028c0510f69067e30c830d07ed05d606f8a110e56245c0ba834f0ff505d64b2805f01be0184269809114221cac0cf8685122e22d41c2838704d205d4097419f80be037c07081730eca030c3e88105918a0b8c14889a305610186061805f12ca134c014809101be1d940d487e30e56186448b834f0ca2018418688c70f95030e001805f12ca134c014809101c2037c08187650286128c323838106ee1e64061872b08aa184453284690f4a15343d487a1175a1eaa061c79b0c320a240b98795116a1b6448b8743069e1944327819d00c2169c1f080f901e6264c57a80450182001c17a8bdd018607d40824173842e098c1c2830f0bba1d84463879a82070e043ab877d141a1dfc3bb872b0c322d8448b86510ef20d3c03088190441037e07080910052017c00189650c8e10b41c081030eca037c37286e70dd222d448b888b1226283422a861114ca050c251846902e6153410c82a70116067c190822b044e073a0cfc54507020f040b480f3017202dc06482e7004a00c45a283bd000d037e3b2864712ca000c02f802901c207340a184a3033e154c06f840f039f188c41981ce81bf128c0a1862307022ac406f87850fb620cc6cf419f800607344b284a30eca050c081864700be00a404880e10c46134c1c08a110e5622d40cf8205054e022c11587b9044f2d4c0e382268457103c3ca4205828608143c280de844f001c01289d0833f284439587330e3e245c131838915b2067c2d685cc81bf128c0a1862f0f2e0a3406f8afd01f20abc0078ad0839b02443c1419f94221cac39988b50e3e05d4394410392ca000c02f8029012203843be875f03521e640a184a30e6e069c4548ab1081e1eca070c09112ca134c02f800304ce038408186490aba284439587370e5a1ccc45a8917033e22a435e895d0e3e0e240ba8b2100ba17440eb858302d207343e88bff1902) (ReplayFast.packedGroup 6 0x11b43ac439b81362a943118181032a24bc23687610ece158c6198be10ebd0c56152809b031628dc55286230ffe1e8c18a882f0ac630cc5f087ea862b026c51b81950302001c6768a3e854b026c0c08ba5146e178c28c812b042b33b4601409b928e1f444598a370c3a187c31185e30d4e270c2ca8a990a3e146c1d583fd0c8a19d404d8215062a1ef423187ba842b1ffc23187fc8137176c2f18235046609c4556839b072e0a9410a856f1806150c1e3809b01711a9e310861f07ea178c2ca851b0a8a147c1d58a370c461c8c3b682870d4e1ffa391c5e30b2a147c1fe8a99116628dc31086230bb6179c39182870a0a1dfc6a6839981ee03e453783988e47178c2ca851b0a8a2a942f986130e451dfe3ff80870efd291602b8b82916728dc310861f0bc622cc1fa88110b2a147c1d58b109167291451b8947154a188c00d87d50ffe1e8c5ff88b3169d29165228a370c42187c1fa88110b2a2a0c5884a45946e2a942f986210c3e188c00d83f50ffe165426480b317a9290e3ea87ff12b61faa520c52d0ec9251e4e185e30b2a147c1fe8946947f11cc3b44a378c3e229c51b48d784ee343c46b81f29473105c0a884f4946b062c6994a2f898a016441d841707d528a60a780b888fb11d423e843493cf158c27c89e694470f14223407389e201cc2764a0d893e19120c4c18915cd280e0518437099e126a4ffca1313fb126c320419f8bfe067a4e6c6171979269e17289cc8a57153c295492b85ca269a412c14b12551ca62ff87288f8717fc3e1480785b6201a3d5c2d90f5519de24d8da689a7134c33b44b389a612ca257c4d3095d12b626984ac8cf7134c33d467d89a619f220ec4d3083910662698418899f134c26744cd89a6133227ac4f5104913c6278882489db13b441244f789ee20920a6c14d104905460a88824826f04dc412413b8276209209ec13d104912fe25f882489231244412448f891e2092275c4eb104912362468824829f053c41244e789ce209220bc41710491396272882489c3138441244c5898a2092263c4c71049130626088248987130c41244e389c6209224cc499104912862508824893f127c412449d893a20920a1c1431049051e0a388248947128c412449b89362092337c66f104919ce33988248293052441249f980ae014c39349eb80421564308872d12ba05bc4f5484d84ce21324f9c58f13cd27ae5c3863c93d3165443f49e18c160f1429f48e1865e280a462c59311c1226e29c889b0ae62312055c0ab086d1ace27d86b293bb11c43b242b7869a0ada377c5f50ddd27462c285571961273e1708bd68e631cc4116421d843a1cc24e6c8dd036629f44b649cb8406164411949bf85160b5415649bd8c2a225a4dcc5a70a8526ce2b48a6a934f052c58949a38296220a2c6c567006216324d0c3af145e104c1e54941804225024cec4f90bdd266e5d38a8e8edf0f143b7434186222d0a061c2d70516030a12ec25d06820e22167c2e5035e29e4167835d0d8a26e446e806700de2c5a4ccc5010c1a0a542f74997932e0f24629498f850e0c5c150498d8c4623f24bcc96f060925960ce85428e2f098438b439385ca0e4c4b0896381320b1a4adc5a900421ca4059c0b3128121ce19088a9071605ac02e44e9837a21cc27482c8929b06d402c493f866233ea085c3a10486042c51f492f99da001a495c277162d135e00281ff038e135a140c217050124a630682d0924f107c30585ee905305c465045af8486070229ec2e105610bfe0d8853c85f30fe42018045018a03ac556866b046a0be40fd82ff05fa16bc02c452384c2173202fc52300bd1e3e291878e87d3148c1f444c9899220a225ec4bd1051072e0e58828922b2e14414490f9a8e20a2481ca4d105123ee6ad882882a7054c414427f84fe20a21dcc3b910510576291815c9113148c44448f9969220a247bccc7105119c633888288337066c4144441888220a2475c5231bc123a6487882888f311e441448e1948220a2469cd2f10511dd629187749193336441448c5934e20a22a5c54b10511ab635688288b1b163441441ed83da20a2461cb6d105122de52b8828806700cc414445188a220a2457cdeb105116962d28828915b31f441448a1948620a244dcbaf1051223e64e8828910f332c414488398ae20a243fcbcf105121e660b882890e7309c414486d96fe20a2435c915105121a6511882890cb28e44144863931e20a20dfc1bf105106d60da88288a6314c441441b1836220a20dec1bd10510f161e288288b7316e441445b38b6620a22dac5b5105114062808828836f06dc41446058c0a20a2305c60b105115962b288288acf159c414460d8c1a20a22b1c5631051070e29181c28b7b148c2de45438a8620a229ec53d105114ee29d88288a7f14fc41445398a7220a2430c52310d5170629185c08a6714cc41444ff89fe20a227cc4f910510f2e29183ca838b148c0e2456d8a4615b22b5c5230ad50f2629183c88adf148c2b7485b87460e8413882e890af03ac1804853832213ec698484d8aa6173a41fc2850ed920de30b88968edb008463145d784fa22342eb45b185ca1db41d0827712dd024604885b0903322a402e838a902b23b400347b78c2e1eda403c031013a25444b688dc8fe70b6c1ce8257155a026405a8ab5058d1fbe0b88a8a8f1b099c3c647dd8062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c340473b926a123c5d141a59172069200ec01d0e750f96171803107c90e1e25183868aff15fc2a148058cea19123dfc1a3198a22f451b47bd8b6619b2391c1150e451e563bc82df15ce246c095470388762c1454482ae8daf13f414c85ee8da3026c4ce465f91ba20ec4a8410b82160e7a1eec1b70ace0f7232ec2951899131633a89fc82230294088805715b5112e24d84418cba10da20ac56714b9100627e8a3487fb13fc36b43ef969e20b21f2c56903e50f7616c835f0d8a258457d439389fe16021c3c66f0c810b161e385428387294424d812b087902f6162824f00b220ec05e406b85ae0a2c035410d8132015c16b828b021a070c154410d821a026416b80b883870b1c16581c30c190d863768386859f17b40f2cc8f000d0536134882c8237208c16e814d0e3206dc4cb89ab02350536411809d05ba2d8a08dc1e51046183c04e82dd059e240438c81b3036e05344b380590f56046c1e488f4829b00ac05ec14d01790b3e411809d05ba10520f2c8230c1e027416e88e50bda079422580b9098a053444e41e59046027446482dd058e06740f285f51411079634e8823013a23244cb82dd11ca17ac48089b3140d07764d9800681b71cdc47888a90e561b645b881dd01b62b5a0eec619067e2fb20acc1dd0062269c04e839306c205640bd81e5059e177c54883c308aa11a44f643c3950620ba1b0c39303ba269c04a800b000d07760ee846507b909061b0882c83bb0774448898a83c30d7c4b141dd88820e4c16e854503c21e54403856907961ef41e18ce503ba0f9420583fd07de1004003839302d211040bb865f066e0d54368824113b2161c22d87be8483278c42f824110091b46381891708b6234a32fc14b05ba0e72200c6c5083a001c1fc8ad314f10ff6220880707960f9416e8ce5029e105c3628a7109ce2b4c52d43ef85ba0d843048a5a83bb0b746728569072607740f085450256055c1ee880708820e4c0b483ef0296237436282550b4e27642fa8c8d12e90fbe16e8b4087bb0b7453b43c385ba11041c98795100e15a43de883d08b6053c3d5865f013224041ee8401078620941f783fd0da22a0626884428cbf0b7422083930f2a201c2b487bd0796053c3d5809507ca2204003841702b205dc368865f108d1ef61e580130f7a20f422d814f16811ef66e68a7712560f941fc841c8cbf21043ea865f0f791e5640f8a810f2a0274541c45f10792a0622083c918a629fe40f8a7d88be208a53bc14f017d1e5616e8794934f0e4c16e81db00561b1416347ab806202f21c9c3930f5609bc4d34a7185ba0e9466e896093db0b74018802b13da20c21c9c3930366262e46e82dd1256262a1c9c2dd0726269c0f4802b0d8a0e72536c02b19cd234e4288bb11001163623a84cc88830b740db84410b1a07a4012802b1202220a2c6c44105ba163401581e511a6220a2c6c58d02960b7405f458d85ba220c36285ed052e0a54464812b017e02742c6814f0872114a037c43d1abe014c03780bf016e23b44e982db014d29860a6813b00b126464c88c8094bf053420b84f4858318a463589df06da0dbc09f82c094bb14040d889e091872784461819d14af022c51b4a538eba0c643b94a51893623b2137c26f11b90bfe27c856514620bfc0034a4f92721d8c16f8758936706344d94a4d89f2146a51fc2e11671270e16c86750f56270c4bcc13d12c20e7a42cc58b147d104614884108d5f216435740cf8536033c4bc4a438662337a43ac875000d28fe0b889f6946f008456a47858aa61e1251ac56912f527b630786c5164e27b2517c2e31469279624d863c938f12e420584ec828f051c02c491985c2246244cc3d70ffd0c7618e889892b313c41fc84f4923b127c31e424193ca24745d8410985be0a341cf83a112c2271c084862b06021b844ac82408f671ecc2664a238bf2101a506c5870d01270e36281510f55101e2a984070c211ec618e86170f61251e2a9892f9422101e396895d080d0c3e187833f010122ce0c8887890ff0f142b8459d87de0fcc2ce44778c160f1423b4705827a054402c45d38b0a1b4c3a286310ba61ad43828bfa8cef19bc33b480382920e8a059c61501662eaa3ddc461107919de33b86408f13123c24f83f48893123c1fa42eb813a0bac1e28449037e28ba3bfc2db029e29823b6c2e1152202fc5868ac48e4711fc26746a788421234437461d851618342f745fb8c16107c51145db8c8235a445344ab8ea61f2a231c499073312341fa435d84ce0e2a18accd50dcd078e2c48b1e8137026c0f1880c859b08ac3ea41e3954a28dc134409b8c42187c1fa8a37174a0c545dd8aa508c617ec0f1862301361544152c3ab0c21026e23181e30392026c2ed85e7059a02741528ba5062a2a9423185fb03c6026c0b486210c46176c2f385510c221cdc478845b1002299c4c787bf07321e22166c2db059a08e41ae81c2854b0a943e8439989563534024839888c7188430f83f5174a21fc18a8a3708c6317a1d5c07f0e55070e0aa81c283c7078c4e1437191f606dc54b83c683c70a941b8809b031a05ec0038ba5062a28dc55286230bc618740f185190756317a0f1c5650ad207740f18a43105e2a5c401461d974a118e232831486e32e9418a8a3706e10e6e2ad87a0862b19d450642a5862a11a418a82a50136062c1cd890519da) (ReplayFast.packedGroup 6 0x1ee2277c4ef0f71141e4ba87b888eb141c3dc417f82fe1ee20c3c1870f71092623a87b8842f085c1244111842e044245fc8bf0f711ac610b86b08053085c01445b1842e16c22fec5fd0f71176e2ed87b885830b043dc47c18f821ee2546cb350f71291610b8a449397272c3dc48c5918a1ee2545cbd70f71273e4e787b895132f143dc44d789ae1ee2542cdbb0f711cc639887b88437086c3dc421d843a1ee2523ca470f7122be45787b8950735a43dc485b90b61ee253ccc290f711fce3f987b88b5b085c2d642f985f21ee237cc6f90f710cf619e87b88427085c1094a719b721ee2258c4b10f710cd610b83348307060c3dc426b84d61ee22e3c5c70f710d261a487b894d72b343dc415382a61ee232bc6570f711fde3fb87b8925b24b43dc46938d261ee22eec2170bb9198610b866093af275c3dc4a63976e1ee2458c8b10f71065e0cb87b887db085c1f645218a421ee2335c66b0f71071e0e387b88e9f1d3c3dc47e18fc21ee252eca9b0f7129265d087b886f30de43dc44b5896a1ee215fc2bf0f7109e610b827881a3085c0684a3d842e31a251bca3d0f7128d610b8bf494372d943dc4a0996de1ee24ffcaad0f7127ee5b387b8880b10143dc49f596d61ee2063c0c70f7127c658087b88d9b085c36649ed96461ee24f1caf50f7126de4f887b89327264c3dc404180821ee201fc03f0f7107e60fc87b8843f087c3dc426d84da1ee2027c217009d080e10187b8840308043dc45a3842e168a114c2290f71164e2c987b88b2316443dc422384461ee22d0c2170b41011602287b883ff07fc3dc427184e21ee20ccc2170331013610b804c84f7085c13d420f842e083a106c2170419084610b8210846708cc3dc423184621ee2024c0490f7116662cc87b88b37166c3dc422f845e1ee211ac2350f7106160c287b882ef05dc3dc417d82fa1ee20c7c18f0f71064e0c987b884eb09d43dc435586aa356408589b693b330c44498d7e938f188c181488986aa22224dcc41b09e91dde3bb86108f67094c2de44b18a0612c20ddc04703751b860c586e0840f1ecc3dc41ad8a0606b410381668f930b9402b813915c907ee0fd87b884df09bc3e4456b83d207ac018856a845b08b43dc48d3878a182c2b384150ede286c00340ab81561ee2429c5510bf226e4308419183220ebc628885311a6147a4ddc99303860aba4dcc5f9152925d655683a290eb31143dc40ab893a02aa283c50712321f52283c3af0d4e141a0bfc3790a3e2cd40bf8988908f12ec4ba423b84761ee241ec2e1120a2b1240ec84f1072346c42244ef85c233b44e78874875b0eb45cf43d188da11cc2778813103a203c1e8881089df2a9423689fd107a211c277852c8b8715442fc85c28e870a3c6cb464f916a245c3a1864f033a26e24d3c261190d267613189978aa6260a25fc6c5073d11e625f84f087bb0f7423c498b8a2e1e224b3c1910f71258e0ca856314d5103e34d840e92a3214c3dc435186a21ee21bfc37f0e55100620f842312220f1c5318400921319ec5d146a98936190a34cc5f51211061e2b481870fb904c634c86a902611db60a7841f0ed921fe27f860b0ae6150c43f853a9297187c2b9863e926312641fa48f5850a0cbc363848509e10ef624883bc91c316244708a48916722cc3dc48e582fe1ee2469ca1f17d2108459746bf8b120cbc6b3897683ef140400340398d2a1afc01c81f68e270084389489b8c0231d242fc26112411ece04d894a8c53061c3dc43bd87ea127c1de44ed8b12173223cc47912050f4624d8c970c0e130c33788ef07a213b2301c6290c050dc658d87b8836f2f0c3dc403386e206dc01947af89f2226a3cac40b1bdd1df6314835b0cc91d4649a89e48c9b18543a2871d0ea218c42e5864d090a271a23ac629095a167423a8b5b046a283c336477995ba0694372444f8aae0db433285a70b7224c422742498d9a0834124853a8e73107c39c46af868a20b2293c7990ebe069c3f144ab8ebe12ac17187ca895712ac3cc423f847e149a33bc7b30cd117f604d84a306a1051e09b81468bc71044485457f817235b405d44838db2245c241450d851617a42ef841f08461084482851b0a3e28741d783bb000e0f1c2b781bd0afe2afa15bc619056d01a62a9858702e2008457c40298bc6207c41080d90f7201a44488a130cee1abc47e8029102e14342258779128e1e72286c5530b061f3c0b8850d12ba1cb45084029942612a4353802880d301a441087b90efa12a43bd88fd0b0612a44e9874b139227642a985fc8ef7179430f86211b8210ea2fec77b0c2101a641084a90f7201a44e988d30bfa1e5447287af08b6212c4a387a48f5f217c51187ae91cb2f843f348d3904212a44e989f48ef705c454f45e38bc6208228bc61f1aad032e22f87d680d3026c47e84a9179223643bd88e500d2287428b80cb12160aba3cac79511a51976307865c91cb12a45e48c888bc711bc2f1880c91a710ec38a842311020aba2f1c675098a179430f862107ea12a45828644857318ac14c82b88b63178c27f863f1b5a1682137c26f0b610dfe2a6837e9193182c2238b8d0bd217942a1808f060522f62fc8b4f0e5622e44fd44ef898613bc51c89ba89070a241a6861905e6120c3e1473b8e76026c31f489d8846107c05348918cea27fa08ac47f022a1332403c6b50b0a)) (q (ReplayFast.packedGroup 6 0x1d243a388f10e3e09cc47040bb808a005407882fd046603e423d840307ea16444db8573053e008c1498731045a095c2c182f7090a17b42f385e1102e1fc442e87a907c2119c31c882d0e8e21c4336871f09c6092464788350abe2c2a011c21b030a08b200ac8a301de09ac011814105260a3400a87d10176050c2f681330fca206c40b81711b0e20420b8c171090e1afa099c28d028200543e8802307da050c08f828304c604cc5e3817106f62172099c2630bda0a0c5e381711082323c23788348047050400a80ef004a02ec09f81430bd626cc0c6813307ea20342d1851f077619f44108003105a277c01184528267011c1b940158176050c1be824f017621f42f3864306fa03bc08f828d050604cc46c8014826702ec43e80ef028605042f583f5019a03dc0088a27026626cc484838308a504ce2f380bb10fa190c2d0837c802b098c01285a1008e0ffc00a81690a4e1f42077c0bb0bda179c077837d026623f42548d9b160a1682099c0bb01de0df40998143023e0a0c1228279166e098c293c321178d0df62f3892d057b1fdc1fa4279851a26c2122c13301de0a3405d811f0bce17ac46c8a6307ea125c06680f704c6003c008851d0a8a1f440108321130504ce0a0880c81df0504406813302860a3405d88a3023e0af4416800301de091433087d10a4e11bc1dd83b3105d091602281fb0326275c11980cd04f103be08f80d9090a03bc5c0837d03f6064c122885686fb1984131837c857b050c09f81411146179c2f089df057a215c12682c18cfa199215ec13302860a3405d88a3023e0a0c160866104c61f441c586e71116149c1dd82bd11b616243d6452784c60e2c373888b050617ac38a82bd0b0628aa160c04503f6064c160823304f316641fa4133827e228c08f828d0506149c4ef85f103f6215c16081410286228c099813f0a4e277c141828d023e17c405d83f5008e07ec2f3867d04f219dc300c2470461113e14682930bce17843cb87cb1b8e1f7c3ed867d0b0a113a2f8c66104c60e2c373888b0fa22cdc1504527817617b44168d8704d111660108bf6817702ec22c88a30412179c2f587750b02178429381b511d20a04135c04504d50af6131838b0dce222c46d87ad057a1e8a293c28d028202ec45182090bce17ac3ba8581027e050c08f85ed0bc219f413c85910a0620b42f9880d0cc2098c00189830aba32fc3d1450393be1d5213cc58305260a340f6867d0bf2203413c80851b8e1f6c281898284f3203413c83e10a0717e414685e70bc217c4133844f0d5e23421f0c817064a217213cc5f904f2205c3d482670aba260a13cc5f904f2201c3d642798ab205bc52541ed8f961fd467e87f113a21e6205dc459114608242f385eb0eea16041f9813f028604cc0a0811f051a0a4c2f0858f0b2602ec13c81ed13be180c42b8255099a274c0ce87e7049e281c2fc8a65133a1cdc19086bd07c21e5a127c465005107b62c788a30412050c0a0882d0cf623546ec885704d2093c22d887f102502ee45182090bd61dd422c813f0282178401281b503da150c29d89d50176079e55f882c8177277c301886b088a079c05d4459914608242f385eb0eea16042c1813f0282047c14c828d052602a41778459105a277c4be858f0b261e9c0e485030c0220a456687d08a07140c2934acd84c60c84430898292fb228c09f8459105a277c0a185e10eaa050433e426b830a09aa3d3c1c504f2095222cc8a30412179c2f587750b02050c0a0828d08b225f43d38003104125f62c7859304d220a640b83db0f9d11661f981330286191c2678141052617b42f08c8f079223bc22c867b1bb1140e41487f088b3191c22c845b1026140c4be4775914608240a181410526094c2da85b710ae1dd4416867b11aa0a0c5664acf8fca006c3f54acd844a29a2564c5b70c0509ce1398b0a958b02542bf43eb875e1a9c11d43ad87c60fac1d68d028eff11543bf87a4957f09a44064a2d82861e0a083c1070171261e5bd83090602045c63040ab84e20e9a050c0a1015633ba470c7a1119e1fa20a3c485087902ae24e81c7015610dc488804514f210f40a38013048922762c983f486a3026c1a84773891e11e22a5c3210a951ab61d986ac824f0ebc4c38126882b182c20a454b865a00a43c1440191f6159427c854b146210022fec49d0f0508de53080bf017200ac51641f9850e185c47041b9837207e455f405d896e260c02e8736835717f43c14035806a014c44e414982921e0a048c16d0e6e1af41f08237012206aa102c773109e08144044abd8ff605bc4c74ab987020b9449c8796956b0c7c4c040238c0e008a556c67513c9073e60781ff0532073c6b18275045d2a9e54680069547158c29d4a8b851e313241ec3af130e20f24ddc4211375218e33789e48e33107c431418784e2061a20ac4150ede001a086c07105c634cc5458d26817b0a2c16b811b021a086405e8718953f0cdc38f8c1f07392a761298a609537134c1d149a393ea0a4c4d1423b91ca08ea54cca8d0bd6297254bc29114b91e2e194878a90a321442944a9582361fb2160c0cd0582071c4eb800690a31e7c0d187e68a07213c30a88508403140c1008580951f1c54125843a9507063c67449bb8bca2a2426b89108497264c157818f12210916125824504591ee630f8a82832306443dc49759376) (ReplayFast.packedGroup 6 0x9c023801501de20b440680bb07420b9401e87d50fd61e8c0b588f4807b00540118027008e03bc416880d01760e8400f803d0287005405d83a105ca0e8c013802309ea01d413d403d8bce17ac10485810b0613c42428065163e157455c401f808e203400f8023002a009c1f983f101760e841d182e5048e09ec6c68075095a13d200fc29900461b3400a8047051a0a4c406801f01761c9c0a1818d0f95007e1f983f1003e00f46c684ad09ce02fc1cb8076831b169c2da82470b862ae41ce414385261f9c4158283002a008c013804701de20342b9882d0bd6043c1978143090a01940f186c71082151447141438ae60a6401186cd0b4e00542f58d8d01f21c9c00780110b6a091c28f85c3073a0b943d440ef8532179c2f080ef0cce19b436685b7101a0fcc1f886730e4e12b46c640478286011c24884a107ea0a4c1468023031a1f442f68027002a179c2f080d90152087441680ef0f7a19b42d3802107020fb453482630a9a1cdc399898311521c7c55884ed0b9e04043fa87791641011e149828d004606343e885ed028605c401380150bc217ac6c180f9008e003c008803d07ea06ec28f85730c06087441641bb8bda360c07c804707ea00f414687d10bce1784134882d01de1ef430185a7004221843088af10b2d06362f6814302e2179c1c3814c828700540a1818d09521c5400880f8831b05341468015028620cc29783f5004e0a4c2f385e101de1ef433685a708b217220a1c9ab051a008c053c7d108de079a013c023002a0a342f685e70bc20a0c2f580270702050c3e8818d01de029c6478171048a00441218715090a06ea122c5ed014e05c4647801502860a3401187d1050603e42428245037711bc0dd883883cf17b464781e7107109162f68cbe8487011c00780110a3e19f464185a2814f0a4c0118143051a1f440c680150536208441585d708ca130c26380a708aa11a405b87a5006220c20c6c1430526009c01180150bda063210ec38107da087464781710fce0d143558654843b098c0018381159e21142c48466831b20b40c6801b108a1fac1a286aa831b05c439180f1002210e20a1c027002a17b40a1882d031a03cc0628a0304d1063641684a904d1050e00a88330a5e0fd42f385eb01de050c32d818d043a03e4078863b05fa160210ec015007a091402c418d802a03bc419852f07ea050c32d85e7070e009c0118293051a098c2f5805500ae082420e84cd0b02160c31d858f01f2286422c8b450c221cb4399895d0e3e2c2c3e987ef1069009e25c8023002a0a3414985e1050617ac406818d043a09240138d8d01e603e406280cd008e0024007801109a201641fa80b701161114121867511a9090e4168233048618542c4824f0f2e0cbc087889709b21ea2127c5890c2a08cc2eb84b704c21f2c395891f116a16d44b282ba848720b411987f50fbe1eb43df83ef0b6a1cac2a188b513b5009e00a880d01760924416828d05320874149818d0046178414185eb090a128c24884e3048a134401384451006095402c82470486150c1278a6903c61cac3fa868f0f590956416823300aa07041278225844a1842127c5450a9a0ee205dc0bb12dd009e24884a107ea128c2428293051a20b411985ed004600542f385e10bd602dc2268d75002e009c1e4896f00b2200c10482470486095c2c0853b0b06151441686110e6e1cb435e88c119761f7c64c87ac848b0464122829e84930874406801505360a4c2f080ef0986131c33980a710061df41238d7500b10876232821c848b002405b4229851a1f4210ec28d0bda08743ea8c8f060d08760118029002a20340c6821d0bda21146478654843b11bc0f381ed8bae1e8a0f3c5ed0506323c63c8cbf090a06ee2aa8834831b0b9457b4171893a10da0a1c5e710e218fa099c5eb00162cf2077c9df01770bdc69e4023851a011414f801501e20bf40118293017604cc1be85930df203bc0b840bb808a0a7c07780590176002c00a80f901e20bf41468023052617b424e8c8f037602fc20c82e7043a01da099c045053e005407882fd052603bc02c80bb01f20a3417b8133001601140a1818d038b1f3c204881a831b087428384e700ed050e23d84ad05f22032099c059008a008c1c0814281df011400a80f901e211ec17e82f70bce1784077837d07ea12840dd866b05f2091c16081e681df005402280f105fa04cc2c980ee8267179c2f586010b0103be149828d008a0a7c00a80f901e20a6414d80bb025603bc41682330016064c17e802305ee12141418583045215cc12a819d038a04cc24e8269031a141c27180b701162dec46483c503d908ce01085ff0f9507b60f6834f108907b630a86310e7e22d415d87e6831b1784127881682672a6c09940ef87e2015417e847b0bce17842f585b71592140c12485810b1a18ec20984ac8177011400a80f901e211ec17e828d053e008c14985ed0bc217ac119822d0e62160c201825707ea26dc2c88573031a015412182450176093c077867d0a0503be2568c8f105a20340f6857101de0d1429d87250f59093e242849d049220b4134879d1036155c58f424980aa2b242718502848b015414684850bc21f3c04287df163e20b45648503089e138a0c6c045002a03c417e8731053e008c146829302e301640a1c01f02670b9c05f40ef864a12142568c8f0c72))) (q (q (ReplayFast.packedGroup 6 0x26c3a841cf91ca073a11bc2dd046d02f621f80bc87e315643cf43ef8aae269a1f2c8e514d50f8616d865e87bb12ac3cc43c38bda2ba2175c56305d5084e197885882cb059410942a780120a9a1e0c00914950ef6004896a877718b436a434f8c560d3a0dcc8e503710ee61718af686ab0b641ee42d385a60d521d9c29909ad0e6627c8962872f062c1f243938c4627f21c3c00913a10df627d89f2868f00241e042cb8c3e0b2a124c4fb0491009e2478026867b0a344dd41e185b60782192c60b0edd0c8e30785c486432ddc62d8398861b121424e857b0c710b1627c827f05890be61318c1314c90b2e2c78922839b190431f85930f11049e2ef843681df314409340ed823623ec21f83c6814f13044164083810611b4410847102e203bc07680a681df126c5f440a788e211b4410808308e605c423080ef04c61a9c1d7800900422074427849d09321e0c1fa8125130a029a041c083038f01a4413408381061e0c23688210152209c0e68053038e18841fa859b1329020e4138125001200844cb82630106154c3ad87fb039a11b441080a90c46014a077c0090d4e0de4077849d09321e0c1fa80830d650736166882a80a7014c2498765039a160c16585530d021b7a165c05309261d940e68bd9104d073647e81050399014e542805305960fd42cd8765039b1e0c2388863039a20b2165c053150a1e0c165882d0eca07360e687fa8597164c4ee886280a72a1415e83f50b26041435483d70f0604a41018593001200841c0867b118a15344c1836104ae0cdc1be83011436014c06a42bd894a1f02004c32106461e0c3c08009180612a43428623131a0cf43fb889c80130c8c3c1800906421e040e3887d13c5002618680090ff5071e30f859311fa20844d584a3003619140a6c66f105900263c083230f060c8400481c7148e164c4ef898d0299071e19187830f02188c19081c7019a0af20e3c3230f0600243c086230642071c1928347061226b44ef81fb105a0164134809316560be2085c2d30516192408582ca804f19d40134383899a045402b820f06150dfe1ff85a2807f001c029821b007e061411a437d84621014117800f00950dee2fa855104be260a1b9c25f10e50bb639b874905da18421b8c90713061b9c4608aa8869f080c1c940ed88e211b441082cd104e0c94230817110461a9c1d7841f1a3603b40cf848507ea369405382fd8e5a29a217cca79000d0bde1438712856b008430a868b05690b3601088068583130c41642bb88ba001a14fc5e715810a063378a80849717b41254279886e31e412542738842123421b426b96f602da07cc0f90f05095603380b481e703cc3c140cf9b2a033a127c4fd030225ea124c5911519091604785808487025c2bf42298cea262c46a421d810e122c1988da48413125c3c141f18842188430e41e7852607c20f1c485093a15ec55b41c5892a1e0a0ddc5df0bd21864327414b8c1a056400688dd029606fc44185eb0bda14fc65f8570801b0b6c42180bf11060034561419f893228ea0c6c34d033d05c6239881e82cf0dfc5344143900e209a099c5531465043e1d9837081df21bc1f585e908462a9a076c083017717f44e940a78ac6182c1e2886d0f5d011e30884610aa6212a01ec7d50fd6152c455402985860f0a013c6210c8100460548010804b06c40b340238a9215443d4401f96761faa00ac14f1631004639787ba80130a6c14c80070046011c004802908ca011c00484a317ce2352004c023001217b40b8828d014d00260238027002a0a34004801f002202ec0e240118532008c2f385e1004e009433686cd0b4e0054004801f090a00441468047052607144fc8301019a03b41fa83f9007a0e5c1728b5f00b216e4534854d0e5a1ccc460871f01de162431c8523065e2ae2077c7f50b861eb201ec28d008e00540138009003e178401285e7038a0a64011866d0d9a0e7412388430e4d009600a80270012007c023828d038a00f457b8024807b0b9414680258fa220b400a80270012007c023802305060094422846501b20ef2012c485065e0194363816b0f45007e2f68d8307f500460238015101a02ec1d082e500460a3414982e700221f540f6884480231194149801501760e8c12b85e70bc2009c333882d00120a34011879f01b200441de84f0802311642c484b70aba1ccc0f1871f090a1e542e84009802a008c013804701de20b4146882b0012160c0088bb9059a1854149828d0466008c00a832f140a1d24478832f0506225c1508545017e00940998b36802300242c180150046009c02380ef105a20ac30a803d05260a34119828304520cbc50288970e9223c446d82a102d219e42a285eb05ca0a0428e855b07661e82004c82b003e00540118027008e03bc416828d0bce0a0c2f5858105fa03cc07884850012003c00880bf0a3e043c3e78ab90fb605b42e9410f821e0194420403d803e0a4c14680150046009c02380ef105a08cc1f983f10bce17ac40680bb07420e8c1728257007a12b407c80f3001e004417e85810b060a0428e85450c221ccc38f8143137a119419787d4828715143fa87ad117a17442b1840d107100f61498299002a008c013804701de20b440680bb07460e8417285af003e0fc42f385e10bd600f43fa87ad09ea01d40a182090b02106c14088bd154500f6149828d0046) (ReplayFast.packedGroup 6 0x486003811f808a03e208cc1fb0605021621381dc80871ab420a40239056008c02180850fa1036e3238522810b1a742f9826909362d14308882700d2028c04286230101028e24d80810bca15c2021c02304d2010c24d8a130146071c04040a3814609a424d85f30fb6154c308872d12ba344408240a38146071c3ed830f0f99028e1348a1309360202042c0db0ff502060518a708087008c021805f83d21d92021c2690046010c41387d10702017c09485f308b61e1c20f8081010a1f9a040c0090be60d14153808106c10216004811b0b4a183c04e854906c20cdc0ae40818a92022c38c405f8c46056c04040438046209c13485f30702017c08f861112861e4c22d80850f4a04641e2860b0085047e2f9826900be047c19f8737024222a44e48beb083e056c21b41c392861e4c22d88f70f49048619f872b0e6e036c48b88f102b62ecc4bf89d30f49047e3e6879b02de2b8c3c9405f80be116c08d405f80be044622d89d31045017e57781c9015217cc0ad81210252154c1b04023905609a4011805f02b605c421e876503a6044451680f8822309a40ad8381086e1794040c4e70c81017e02f802310560444040811f0abe17cc1348279093604a423782d50ff9047e2f9811f16f9020613481c3064e088c24d8081106a117c13542238386088c372826902e211bc22d87650ffa1e844188a59083e06343f441c38be609a41c08b45038604a4273895505ab0c441b041c384d2070c16a83f5057a179c4ba42d58c3e164c35441c384d2126c3504111804604440e14223864e219a0e1c269051a0abc0d4c1a91522107c440818f8c0e1e92088c05f004620ac13485f302222df437489130f2620d4237845f093609aa088c2691512008c19e8d3480bf008c41582690be60cdc1a2805f0222088c3cc8aef0fe2188c1468d2306061e4c39b88a9055e055c0e18129129e063c15e82030f8d088e4a485c882f311cc3b24111867e0cdc134817912921d9408884730ff9044614582af1292056c3118d2306060414064822302ae1bdc3818a3d0bbe107c08882d082f3056c19b838115de188c146830311aa0abc0ab84e70385017e1a2882b0fce0cfc19b82d50516240c02f87fa804720ac011817908e2231c3b2417984d2126c2258c7902f1008e41585f307120ea435a826914261aa42c1838900461cb44ae838117be0fc46db43a9875220aa1e9c47702310ea601189dc8713008c3b2847100461d94134849b08c209ae4e9884a823f1ba44898793104d008e08f80230cb209a42f9838112921e643f8825f0ab2184439b88a90de629d40ad87e309ce235208fc02304d2028c24d843d024e31e44e28dc112920abc08f862b0fe1008e32c826905660d14011849b04c610f44e98dcd0752019c3cf855d104e05b418a411f8896284c35482af0ae605542a183d30a75019e1c48385023e0c9c07c80f3009a019c1354023868a196413480a30be6116c32d89d30232056c0118129064e0d8232dc84b14461e9232cc26901460e044c98279089612941fa861f0b26139c31f46558bfa09e2327c649151233e425a89ed102a1bf449846498bca33c424c8a168c8f074c07c462b82d21bba313c0c901e506a600081a88c4b0b0427a462186521dda30ec16d194118261608445098d181e22f87a08c0b0b0422288ee8a4f107429346038c2e1fea300c45f109d17fe2968b148bf7160c67045f1949e170c3af45eb86ca0d8c02c45c982e21d922e2c4550235170622f881e8b7f13e430e45b9883a090426145b78a0207022dac6ff104116ce227844d07e916be51e86cd0a7514062808b1c8b2f11944da41198e3204642fd457b837e08322bcc2e502820e9a0f4c0830fa106be0d78031116207a404c8cdd12d20b1a228c445058223fa10fc4b90116114207ac0f5043e0c022b8c5fd086d15561b6836b0381153e2c185890c52146a104c0a7041114be0e286a086170354185452786d61302291c5fd087908d62bc82348a0707fc1d980cd0611045608a830489fb0da41b584ca89f7028c26741198232133a1a4c0c9069101462f78051060913b627f849d098e150c16083c68413131c3d984c2826f08241fa407389e201cc09b805889d3169c26344af89420fd206cc0d9095d12ce06c84b2809f0364027404b81b2012a06ac0d901a9034e06c80d281e303c43c140f581ea1e0a07bc0f70f0504de09b87828947128c3c144a189421e0a248c4910f0504d609a8782808301043c14045808a1e0a0a2c1450f0504fe09f8782828305043c1404980921e0a253c4a70f050336066878281d703ac3c140c5818a1e0a074c0e90f050326064878289cf191c33d44d38c8e134a271c6470cf1133e32384ce89b3191c2e044d78c8e16fa268c64709a1132e336882c898f198c41644c38cce20b2260c665105912b6334882c8957131c41644a98ce620b224ec5b31059125e265882c892b16dc416436d86da20b21b7c36f10590d961b2882c86c70d8c41644878b7220b21adc35b1059119e32c882c86d70dac41644538c0a20b2227c62710591136312882c888b181c416441d8c1220b2209c29509d110362ff8738856f17fc15b437381060dca140c28109ed0f4623083d08813000456240a187da0282202c54f10bd0fee2c7887e806703b401942878aba1ec20b0c2871399057e0af816087f3)) (q (ReplayFast.packedGroup 6 0x99201fc14d05822a9430484450986094c53084f5015a127c2478b3f0366106c1d9803e881f154c0048087107e1f9a1b8c82700be203441080fd08da1d941b8838b821a1f421b8cb55029a1f9c2a986110e5a257439b88f103aa128c5d4850881fb300c1c5882100be209c1b8843f023603f43fa83f78aa60ee65068a6481fb209c234805f06e20ff4171844505822cfc40f83b911020fdc07e43fd80d21f421fbc48b104e162c2a38aab0db90ee65168b4086e320ac406805f104e171403487d105c60dc45168b4105850e2e601882700be20ac1ba843f02360e2a07ec2e301f90e2e086837788b2201a1bac25910410dc6245832b16aa0d062a985850eed08b61fb811900b106ce0a68aa5088a0b0405686090986127c12984f3113e26e208bc2c1088a0da430481b3098503f616080310ace10541e2891503e60ee419f8a0e81a7111416086090986094c2798375022e1eaa05ec49b14a2034a03cc9390561018e2f3817080bf1e7c0318827101a08b43b2812506820dc44138559045a03f43b2880d017a018c02f8079029a0ddc1b5864f101501e61b888270ab208b407e8765101a02f4031805f071601e41bb438b954a27f21bbc267024a2024188898308c205c42fa85e7109d0dc64138063101a08b43b2812500be0dc41a0c32706810dc63b2826b03050d062c3855704be05b41c58a150dd503f6406822d0682018a03cc41d05160da41b580fd15120cf467c89ed023212d400385ef00f216f429989288683209c3b282670ab20cac0928370845b209c031880d017a0ddc20782730ab20d041168aa5029a126c52889e513a629240b68407062a2d545be8337089508b63fa841d00d608b44af80950bee22fa1a0c26714ca288c39b872d115225741a0824b04f2126c2318809108e0a3422983fc881f209c4068377017a018c1d4855904ce12dc20387370e6622a438f840f10562a940a6849b13ca27ac2c18a490f961734053841d09d1103e13385590682103c3e687df06d2142a2eac36913f9103e0b7800912e2233a1bbc827081e25243f385590bf235fc395872d12ba2c241bb87fa8a4f1c1c5aa440f817a149c41340bd904211b43b288271042203403180bd029a198c41540bd870e208440680630cce209c133840f088a0b0433480bd154a131c261833704a60e1453086eb0e3e175205ec2c104ce19ac1c284690dd2244c05e88388cd7111419b821909860da415346698582111419383110cd22a9405684c7091e0f32334c2c110120a341b484bf07d229841b585d50fea1c744898a64881f209c2ac866902da161c207869b1942169c374845316fa0cdc2608455154a213a334caa1154a0732333c8271042203403186638656122c2ac85850e1102ee18f87f8815b053455282c10c1213c454e84c280c71e7c4068063104e198c056876508da20842fe80bb16ee142c2fbc84f0bee101a285c14d13f902b612f855902da142c61c86e70d721e2c05681d68ccb0f1c0ee466380c6203439788210caa017a009c01300b1018e031882b154a053432fc4a30c81175616084f50c12102c2d3884c817b299422a87f5017a213a02ec26700b913b6229844d09d90fc64ae879080c7209c054880d00c60fc43cf850b865205b412f88190e16142a031c82700c6208432a8527900e0ea63a5822d08b1018e031879e870f209c3e882278ab200844c8412f8e5a257411340fd86d2149a031c8270ab220343178a2d04ce16141c3865f02d20ac416b8a9300c603e40208045121a0ea43f18c7306262acc44b840b16aa0b04221406385620b5c2c282670ab218bc054848515c21f8c6398ac706262acc39f8749112e312c36c88a90baa018c19d80fd025d197e2c282670ab2174c36984850e8a1c7407c8ac70ba20104205844309560b0402c84bf16b9196e1b48298870f203441383870fa10ea625f83f700b10dbe1fb8119075203e205bc4f1016e0b045bd429f8b4e18220d9c25306de0162052c24109520b640ac841d027a1c140d9896d05920a7c14b85b905820292228c48714c108b604e845081d70524254835b074103a61b589ec80270da425a81fb02320c0414d80eb01d2001c38a8013045919661d383a10c8f0d944ff462b8012374c13e40f58bfa148c06d80bf017203cc1ef80790ee2110a062c0c501e911de07980f9019211da06dc5fd01b5188e26183a30c3f12ac4ff435787fe10f209dc02106ae1e32069c4f10276034a2bacb4f111a236a281c5750ae6228214cc2990a05183e16088c28c0f0d6c26045e7878a18122d2c48f029e11e22b8c5eb0985157e05385b88827104c0034107829e041c53b43e986d212b418184c307d2114a25fc28d02310126253804901f111de02280068217090420e810a88eb06dc09a814513fe12fa136c39f074209b4382447382a22ca213bc2770bd5036635880d88897257c16b843d0256049c325400180020d2429784391b8234d21fbc36906de0fda08cc36906da04621fbc0c506090ea6020805887131f541d78c510d4e11d44728379151a26221b0c241083a130219fc4ab0e210c3e255896085ab0b04261426b8bda11b441081e905220a3c1358006846b08d411642a787ee2022135cc8f02e1088e2fc880683bb114c24e844d048a150a048c6b50d36024438e83ee838f008455e888d0f25057612084a90749) (q (ReplayFast.packedGroup 6 0xcf408c80750002024c244812906560bb402c88a90d12016c29a833719f2030407180e5011200ec348869e80eb264c544800680db23dc3e9403f827e08b2014c9ab002b00a400a803f00da2a9425483a1016e12b4272864080db00fc25480150bd6054401483a700ea2a944fe806d0c4a0042036c765007e0544014806c80c712a4056830f064100a600a803f005212a4172876507020f4201bca490c8900a601f802905b6005401f84a90eca2a944fe824100320042014c015154a00fc254802900c600dc25680738c7e36b4052403780c6005401f84a9154a00a400c80370eca209c03984530ada0f2c31f864113fa160c27284e1075a0e8c12b879f02da313c4cd87e880e7018c00a803f09522a9401484c10c82127c052863e80c7005401f84a9154a00a4320848f00c60f342564063895212ac2728506806f0054014803f006e2a94254882700e6018c2614073954a12a42f0845313fa190431f87890dee01cc00f4063807e00a400a8037154a12a426080bd00c6007a05ecaad09360d5c052c5730b41018e00a803f00522a9425484c1014e12ac01f8029002a053c01b8aa50952209c1d1824704f601d4031807304461e24140406392960f5c6d685a0806f0054552803f09520732014c015154a00fc25489fd18060054552803f095227f41c785eb06b6209c031803714be00a42d2860912b2088403981a6805300fc2f584a9006e297c0148014806f00fc1708015154a12a44fe838d071e0d8c2f5836506b60cdc1c088270582029c32084a3006e007a039c073189e1bec55c4073989e1e6a031c03f05c20054254838d071e0d8c2f5836506b60e04413806300e6297c01485a512b21ee41fa4029954a27f40144073954a27f419b82c1014e01cc00f40778aa6209a039c9fd006f208422a87fb08b202a402d87a50fae2af418b80870d861b2c2348541116a1a8c418834b1076105c03b8281006e121407380ff0261018e2518116802b00544154019888a0b5200ac019007e209c00a806305b2029406e815c80c7005400c803f0952209c03180bd00e625e400a803f09520e8206ec4a90aa6095c4b084ab095a169c63240bd895204241bb406389520524190827100c60e8200ac015007e17ac120835b003212a4413847300e70b7c3fd845901b9005601f85eb003212a4413801508e6018e2a982df04261f4200ac03f095200641ad824106ca17ac1b180bd002a11cc16f845902a2209c2a985850d6a1cb439988c10e3e01cc27a8485081618c42e58613053d005623982df12c200540a8833708b2010441385850d6a1cb4460806301d618c424280f880c71d743b0850500c503ae30b8652817b00fc2f584a9003202f423940dd8c2e0c7c09940bd904e00fc00c80bd08c20b7c12082c116aa0d6c40087d70c2e099205ec2e505be09041608b5506b61d845298617026502de1d0839f027a283a056c4a906d2130c2f083e880c70c6430b888b0db6230435d82f30c6e030406e848501e50066415879f0032209c01f816d0b1612a43698ca10e8a1c74229831d07de169c03184c106d21fea031c58b02da1b4c3a2831d06b61fea00cc79f015a209c01f84a900c6090408587d10b0a15640b7827d060a1b4c39b83210e3a1af412b89ff195e18cc2e885cd01f608f400c4063904e16140568559007e02f405b846d10422a4c3e580d30fc631cc18f813313de018c5aa40b7816e305205ec827015200fc14e830502c20ba423680b701d61ffa056c82b04da02b401f8827017a1d7c3ac841d02da15642c584a90bae1d74169876115761eda05ec79f05f209b401f814f015a12a419f80bd05b60e8219fc82702da15642c5832f13ed02f605e87ca85f302b417c803e84db02b41368764864305241d1430582de0cc43c2426d807e12a417c826d05b61f9a17cc2410fcd099618c81328447114c226849d098106ce254814f05c219620d3c49d07e9060e05383f4822f010407c410789520da414684c30bde0c1425580a70846035207ec4a9029e0b6c12083a081bf113419040d389520d6c14684bf0e0a0e8c30f83e8817b0b84083406d80da02fa05bc03f0292195425480b705d2216c32383a6816f17f401f81490952036c29184f701e60f7c05b404785b611d201fc03f008e01a6552850a80c3014c3e8405f954a05344f2859b0b2617540344047901a017c05e8083015a011c3ef89570fe9011e02380bd007e209c02f880d06560494030858b133a098c4928daa80c307a40b888070bea1a4c2f38b54808f02f401f880d00be17f406980df13a6209c2a9826307e21b9c3968c9f008e29a419b806116a9037e40681e90179034e40680bd04d6020c054805f0fa21a4c0c140bd8eca02f401f83a9028620aa05ec03f00be0b8c69d80df086e02fc2318a6109d6139422684951266131a056c82b0446209a034c3f5014e02f4371403f901a017c413882108da03f4552814d0eca00fc0348117087e1114160811b098602b419b84a3064e0be4069411780be209c01f882108da1d941fb8455152900fe02f882108da1d942e2805f01fa2034413882108da1d940a68aa506e2111405684a3081e00fc53280d3834e1f2c0d982e301a500fe0a682c1154a182422284c304a6298427a840b0b4e10fc2a9872b0e6622e438f85cb0b0600fc52f811700b2034c19f82e30d32) (ReplayFast.packedGroup 6 0x4ce00085f3105619d44e1849b11aa01fa098c7df0cea126c6428bf90c89046641385850aa6042e00081098be61d0206dca2d01b503fe3b281e90f9d03ee3e880eb81062032074c10d0f9d02be16f8159015e1db42f6870c80e3000403880e38be6050a038c001104e251c03840d9901222d41a6840d040901c60748179000217cc413840710560054071807101b2208444887a105be1d4a06cc79f002a01c406c872e81c7038c4ee80e98f3e231c03840e788be2a52072ca450749038e413800100ee24ba06ec24d09ad0356450850313c2094426b40bd8ab235fa052c3c5122e22d41a687c3126e06ec10f408d878a23e2014c1c30f41005600080231019004e25383b7151d002e0e2847f01e5000600a84710002002c009882700520054052808d0eca273c17084890ba605a448682a8814b02340058013104e00a400a846f014a2eec3b382791506121448682af02d2174a052c0010016004c413802905c2273c158814102d205f405c85d3090a15f4079408d8016004c0008381149e02343a78758811b2dcc0734013802a11c4009407981d209d407589fe802700a441380130fa205bc2ac80210c221cb44ae851080eb016c01dc053007d004e00980750eca00a4317800b00020054413803b0f2e09c403c87fb06b6282446e8139023207ec4d7829b0602061406a859d045d01e60148827002a0004005803b0f2e01dc0ac845904e20c7c30b8aeb08ca11bc39f845b0faa1f4c45c87d711a6310c0b480e28077122419880210681004e014800b0002005441380a500ea00ec3b4875d0eb209c400980790ec1004e1ad8013073900ee05e807902820374046879b00760f9a046c141011903763d187ff06b6282205ec1410f2e1f54046ca09168217ac02484190082209203cc6170042099203ac0750ec9004e1ad8135028a004a03ac00105ca1e7a039c5eb074101b622984ff093a14ea014c0291056002c0008be3154a176a007c1370c81002e03c8827002a03ec005882b00022f8c039400b801620ac0008be300d9002e03c80710002209c0058a2317c21fd45f1800e8017002c5dd8014801701e40e4807100160002039c079039201c403a845300020054552807280db0054552806c801f2a9406e400b85c205041558da305620a3c0cc800b001e02d407c80f108f629ba039c63f0c82321403988a702161304263836506c6133420f85b707f501e603c879e8117022c0468719109d01e603c882701fe005403b858710560ccc244870880f300040388015017a00040388381002a01e4232810908de0392084c07100020b7c0a08b4081ff01c403a8453000200545f18aa50c7e190420185b1021601cc2d084c1098e0d941b1858d082203fc0368927051e001c0c481c107f503fe0ad89aa81f715640b6869b0ba61c7426e87c481ef0da430340bd88e20e043ac8a4f017903ae2f58135074103a61cf83a7028a17aa03ac07513ba005201eccff0079039e1c0807881cb06a44174075904e161c30e80750f3d03760ad864080eb037403a40e394e615aa06ec00101b30b9405ec45d03122e5a03ac82707b61f42030c14105ca2f8c1d082770af1000641380610002072400a8075053a01dc4ab83b908e20f7203ac06100e30ff44134061901a01d4000801500e202b4030869316ad01860568aa500c226aa038c80d002a02f403a8001104e299439b88a910aa037406c807115c21d8413582ae81b318bc06c87d081bb18bc1c580d994ca1cdc45488550252097439585f900120a141ec8c710d2a186c34540c185360d2205ec075104e00a42a98a650e5a2574552815b0c86160c60c403f87ea033401f80f7008a26ba03ac01508e201d205bc07115c101d603a882a815b116c08d87e68123207c469882280eb00044138765059a0e2a029c1c507e900063cf801508e20054413880d00a605b400081290ab20c544a7406d9b5a18fc06c864080030004036882700a60054317846508b62084511807512921d9203acc6d13a61fb2036c80d00a6097c00a882700ea04a419385591356260c010806d0eb901d64138053000200544d5815b135615640b68587144632844e9874b0121014e000880d014a208402980ad0eca00540948aa5057a209c4c98949049602dc321849308de0fd403a8a83000e0a4415781690dde114c0cd407584ce1fa42fc88d1066e0ce43fe8a1b00e902de2c980b70c7609e205bc2bd138102b60ad827880a700040528821101a2a9402980ad104e156400a8129154a04ec13380b700da0efc15e8643092611bc1d983f50fa603a4101845911a20cdc50d82cf138d01b6094898308de17d43a5806d08b102de41385830b36164c1fa8493016e274c3a540b784ce04ec2ac8129096e23444c18733066e0efc38f84b5161611043e940ad954a056c040405380a61d72052c4650029016e24e834e807f00fc1b74001800211c400a400180021e7a01dc65b007617b414d81e4807700fc576822c800320ac3b2838712921d941c3880d0052209c01d8001104e005401d85590496264c02d8279090a02943a28913198a11bc3088d7f16aa1fa46478325000d02964c087fa80b7209c00a803b0496156418987e31afe1cb44ae805b121a323c044c46f0ff9016e413855915fd00ee2ac858b065230e439685270c2100061468369104e156414e842d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x2125c6a70001091e1758000847b0bfc000423b945e0002117c8b3000108b64e58000844f0df4000421f9342000210dc3670001030e0618000842727a400042058aca00020ffc8e9000107f6264800083f713e400041f790d200020f4c4bd0001079e43c800083cb22b400041d38ac600020e6c8650001071e443800083872fa400041c1847600020b2c165000106de1bc8000835f171c00041a983fa00020d3c2f50001066e17d80008207040c000419989aa00020cbca2500010656482800083170ec40004189832e00020c2ccbf00010606219800082fb2874000417b9a3600020bcca21000105de6d0800082eb0afc0004173995a00020b7cbc9000105b649a800082c321bc000415d946200020a8c591000105162c7800082871474000413f8a26000209ec515000104de0bd8000826b0654000413383020002098c599000104be2ca800082270ed4000410b8a320002084c51b0001041e28f8000820b062c00040ff875e000207ac569000103ce25884d70a8503a6254844f0abd038e2428ab50bf9037e21081e6806700041aa82d90065031600084f90a3e077450e40298002036c13980df0b1202f422980bb09f200a41e380e3061a10f40628a1c81c7000427c8453051a17bc21180290b12097c3a4874711521c7c5a585cd066e169c26582c50956023c18540db800209cc05e8453017613e42fe852313a628741e380c5893a07742898538817b09fc00040bb800213e42b28a3105c6062c517890b055902de48c80008157000427c8565146228bc15d40a38fc20002048c00105ca05043e480b915ca258404b81b5116d020600084f90a3e293450e81dd1a1213b2037c14f0bfa03cc47680a30ee201bc2214071800213e44f3856301a9018e000827f02e1014e2c483331409004e0008a5d152e1d0c00382491b36004c0294029800213e41468369124d008e1ad8106800b0d6c0314001810201c44138005101a00045f087d1018a1d940ac879f02de071c37789a28003001440680010be6209c03887e7018a1d9427787d100461e7c04885490ed5008e2ac8d730179001600280010be6209c040802304d211c4195876519f611bc3a28913015602dc08d8793005102de3f38001004602040b98004815b056416d88f7013a102433885368103001400088270102203401180b701761f440048227056a1e7c14280ac8177020405b8001101a008c30a80711292043405d879e816f277400240ab88b60012040c0ab1042001405b808113b9036617b872a816f20ac06c8005016e277206cc0010c2a209c05d879f0122152460d8108818b11c400240bb8fce00042f988270ab202f4395872d0d1601fc4ae82850a1e12ec3e84091800a116c055882108e211bc0488764816f01c4002800109a6011a040c15b00e2050407c808103a6289c21d85e514e102060ad877b010102ae2328004811703144ff4077883637ba01bc4a311a900160028036809704343cf40058002038c03880051056128c03b4005800a012c4104077804e2924402404b8e5e00dc03884ef00961f444138559000217cc308873711e200dc0a78071010e071c46589f50fcd012e03b804b006e0004002826900e2209c055855300e200dc05b808b010e053c00085f30c2220fc4d2872b062e05a445a87fb0f3e0b941388a09066e25bc53682a2816f053c0ac82db0f5a19d40db40ab829e1e5c3ef89450155022e0a787990fea0b94055404b80021adc41340378002001455f40158be6184444981e2800b001400a80710caa02dc3e84005802a209c2c28001009615640028ce10656203200ac015000b012c4138559000201c401b8005029e17f405180f514220b6c2778233075500de4138071000a022c05d8585009615640008037090a2c7a01bc08b006e1f4205dc4ef0261022e0258827060a036c0e3403780e209e2002c0050096209c2c285590215001603880bb02622f843b28037009600045a7872b116a01c45f08a83112224343fa88bd011624dc404833d0c920364002891b027a09cc21c84991b82286c27f839112de0d6449384d1147103664868175000e0aa40ff84b50766358c184839108fe28e201bc04b00022d3c395807101b600dc06c40db826a20aa020c0410d8902ee413804b000215640978a10816f012c413855900022fcc50840af812a28a2051cb77053211da025c04b0f3d00de33a849b190a00da025c0710002209c05780ff0232154c0258585014602ec03880b70fa1028e00088270232154c025858501b5012e41380010232154c038802301d2206c24d8a511426373400380a302ee012c3fc8317020a0b740d74105800e1f944ad8a1103ee1cdc63c82b6809701c40008105135e07fc25a89fb0b360c24089821b09b627c402a804a8233053c49d40ff800204640578071104e154c0998585026e03fc05dcce10176195461187cc81770cac05d40ff800218bc27188270b0a154c2f9807114222c7c48984850c9a16a445780ff027b2a0c40a4137904e04cc2c285530002046406d4133802a046608c882700e21d3c09881330dbd02be03885c9015e04343e88827002a16140008b4501b737a440640af8b92209c5a280db015e04dc2c2814f00e200046708331063e28243e6892b12dd02ae33a80aa826f00040998a10826b19d41c9413382661caa06cc0d90fe9) (ReplayFast.packedGroup 6 0x1fea02dc45303f605cc0db81fb08a605cc15a805b02fa0704488819f07e905ce21083bb04f203660c2800680eb07ec10282cd04e6033201fc033001a00ac031803f00ea022618987fb00420364308407583f6081416680cd08de1f9c22d880f0ffa20c42dd81c513a500fe015802108a601d440683130012184439688c1007e04ec3cf403f86d2114c00081fb0cb600fc15a808192222d3203ac1fb040a057416688af11760332015c453000200ac03d80750952053c18e8089010209f408ec72b01e70bdc3fd40c5814e1234278408186620c4c010879b0c2e184444b87370b0623c4139898f02d20202044c4a906d20d6c311407580f6031418c8331011200040a0804900ea054401d407580ea0002062c02b004201ec18986110e561cb4460873711e2031428286030d15031603d800103f60da41ad84b5018a00fc1e382b501db364c49340c58056114c00081fb06d20d6c25a803f056a031448881690bde0a0c150403f8b0604c40a88639090a122401f40c588a607ec15a88bb018901f60fd853f186e14e203dc1d3039a0cf4210827e8057114c00081fb05ca08140ae82cd04e203340f981eb0842113c01581b5036217bc2f5805911ba001c03e807b092e0472019c0010fa21f9c41580bb014617e43cf87fb0c2e2f9439584b6801b00cc006882b015602bc074c5d70f3d02be00080ef01d902ae00087d1017a0b5c145881f133e29f2006c82b0c2a00340008033008e1f442f981fb00c603b4189880d1bd200242c18611056a1cb44608083920218d40758cb280c707341518193122209fa023c2b712bd0036415803300c6011c19786150be6000416d860d00fe02bc0a7800d0106160c5028ce10e7e151448b841281070004197815904d20c4c18a407f800202b40ac85d712e5011e03f858300660004056806302b207ec023831d0662338418980ff049605fa023c15909a6011c1988ce108b60f5203fc033000202b40ac826906260f1c0fd82b51346018c16d8a110e6e1cb447888c1120201fc057817301e501fe269893f008d018e00080ad0fa2208c16a85c080671f9c41585f30c2a00cc406834500c61e7c03f85d90fa101fe3f383450be602f440f856114221cac39b807f11522d2c05140639056185400080bb0fa20a14004870f11ce1b0c2c1834702d207f2019c5f3000200cc3cf82e90fce1c3c141828519d61f42019c5f30fce000405580ef0fa2207c142870f0e56156c5084001800200cc074876500c62774041880d17c6026c4f2855f02d903a60008765049e1f44041880d01d211c40ba40e98eca0004019824f0fa2020c406817104d211c4098815101d20fd20bac00100660904254822302ea05c42d681c282eb09a40b840eb884224440ba81bd054612c41fa40338eca00cc0b8847101d501c60fd81f102da097a019c765000220ac0318083101a00cc3cf81710bae01c2031c0630ec9093e127817084bf026c16e825f05fd06e604d81b902ea0a540de82a3096234644cc41b983f60aec15a860d1222001c14b826a81e718340fd8007037206f4079417382e605a43ec4001800220ac19c834086932f8c103407985760ad403c43418b9203ae134824b042605141fa407985be264c00340018eca1f9c19c834900f203ac000806380c61f42075c0eb0ec901e61a483390fce1d940758169056e0b341a080790fa10d263b287e70bf218541a480eb02d2018c3e882850e9a25da1a4c6150eca1f9c2fc80eb056e0b343e8879f050a1a2c174c72b169d03ae0e68170800305a44bb888b0e5a0cbc010800101d60c4c30840eb80420cbc0b4897700021b0c45a81fb03a6183c2eb86508003222c39686830e8a07ec102815d026e000448886390c2212142ad816102e21d9a03cc29d05d20a1403c8313078203ac3b14079804212a403c8313066226a4150434183a6092c19e433f840a114c0fd831f0a710cf616681fb036e042c0be844d093a0914036433990ee09745964107820e05441fa432583f610f421b817d027e107c332417b87a605ea18fc20503f607f40a185730226168a18ec5fd038601ba18bc32f062b162467040cd828606bc0be400b884203340058b5084f318b413c43138aba0e6a187c143020e15142fd407184d201c4098815107ea21dc125430d859e001a185c17d07ea04c4083424f84d207340e9824f04f60adc48882ff160a15dc2d140018a9e0002182cbd30001021604280008087010c00043018712000217fc5bf000106ae0d58000833f067c00042fb87f20002124c24900010be632e8000845308a4000410f821e0002165c2cb00010bd66cd800081db03b4000424f849e00020e7c1cf00010bce3da800085db1d0c00042eb9532000216fca9700010b76200800081df03bc00042d98e76000216ac83d00010b4e1f58000859f2a2c00041b9837200020c9c19300010b363148000830f061c00042c598a2000215fca5d000106460c88000857b28dc00042bb97b2000215bc9670001054e0a98000840f081c00042b5951a0002158c521000105fe0bf8000855b195c00042ab8dc20002154c3e500010a8e4728000853f2544000429986a2000213fca1f000109ee1cc800084f31b5c000427787860002136c397000109ae368800084d3279c00042658a2e000212fc50d000109764428000849b28fc000409b8136)) (q (ReplayFast.packedGroup 6 0x36006800a8007000441080031019018e0008c0280bf04140fe405980022082011c00113550086242806515961ffa006c1fb03a60352005c60b03f6074c1e288f903cd0006006809b00160164010800100e50086038800c8003003404d800b00c60164306802303f6017c0008021078e1294034829505260fd40a2849d0b0215ec2a14069801a129404d806300b2183401181fb04d605b41fa8181093a16042a18157037e08341b5811509f9018e0fd841f00c6249a000c05f060e003400580210002056c02f80af101a04ec1f34001801600042f68063852a0a5c06c400180be000400580ad078e0b6c057800d00b21834010831302b609ac0b68409029606040038169037a35643e885f30c221cdc478845b131e2002010c00d0016008402cc60d01361084249899904d60a5c17a80068017003402c800b00d101860fd814503b9002e02f800b10f5008604d864302de008201fc1fb00c1008609783f480170164229800d013607ec20f818500161044186400b800200340fd805908a600fc010841f030a026c493800b004626bc03184a507ea051424e858100f6058c1738243000d01ee0fd820503ee085a031cc9702de05f2010c0ef0041016600680590136018c039c16d0d5100d608184370cfe00d42bf406384e601663c3800d013607ec305841f124e06142f1805903f6003404d8927050605ec011842d060e152c2ba879e80b30034005809b040a139c0f48c85005709941fa400b801a00040058be30056053c023c0c505f500ae006800b08a600ac0238be3013607ec02f83c700b204bc0a283f50842124c21a813f00c314fc280807c80b3003404d81fb00b1017e00680ff03a6084c1138c8880b318f450581dd1149013e5f180f711aa252c4534047801a2f8c2298023013600040fd80ef040a057403083c703d214fc027853908320944412849d0bd601641fa8497098500ae006800b17c600ac097814507ea00fe24989d28057003404d863e804307ec0e9808d0399002e006809b098a002c0068023000210b4010802b12e602dc4e4854b0a0a15d2015c17b00420034189800b0be6008c04d8001085a07ec20f8927050602dc183854b0c221cac39b88f111b61e640c6879a80430034010812f028a1cf2010c20501de07ec0fe81f7021604ac43d80010c162cfc3e484fa80170034011809b000210b412684c5004227242a5800b12e610ac2ba400b801a026c2628021004600040fd80ef040a057413783c7005604bc0a2863b0832002c027882512de05dc0fd820502ba008c006809b01a226bc11e80dd0605002e0a08c89001605f2015c1fb040a057404d800103ee190c0858493000e05f4495829b019d008620f81850041008e00681b9001a00cc00080230056017c0fd807902a600cc15d826908b20c4c18386110e6e22a43cf878d101900ce0ad82988057003415d809b0d52008c00684e7040d008e00681fb00f20d2411982bb04d2054c18982a50532129424982bb0136081c0fd82b50002073c4888021000e024c50d83f513fe25bc1c88395040608c44c38254804307ec30581ca801b0034011802b006600fc02380af07da203413180210566114c03182ef05260dac1b480730c22260c39b88a90d7a2ac408080e90f5a0dcc07086c90e2d01ce0fd8545062609a40e683030dee055c2d74047804600cc01f80af008e018e01080630f5a202425b888d14cd018e2eb80730f360c4c0fc81690399011e019802b00460034229800103f60a4c06f836b06d2249c33e8223098613341c18099111d00fe0558022806720ac00680230002011c05787d10066018c044403388a607ec14980df06d217bc0758249056a04c41fa402b8046003400080fd1056008c019807f005500ce4158023005600044d180ad0066116c6e8403380c602bc1898001015a268c1e380210c221cb4460814b0ff6185c041402b80460034120800108a61f44061828b17e208e40998a7a804700ac011802910560034019803f004600ac077802101021f9c229800112ee01ec0b48a61063e02460da81fe81031a0c44587450e5a1edc308855b0ff901ee0fd820502ba0004077845312ee05a418f833f03fe243c1e38007012e077a03ac4ed03a601b2039c32f0042175c2c488370f35016e0a784a905ca11cc039403f804600ac006805b005303a44154023806600ac0068453000207ec3e887e7105602f405d80db06261e7c2c482870ff6008c014880c806700ac0068033105600fc1f6807b00ea11bc3f3880f14aa1ff203dc03f0bae1e7c02dc36908a607ec102815d00b60c7c09b808080b707ec29c80ef02ba243c07683c6807f1f4405e869c806720ac015800d08a600fc0198021065e141402d80750626184439b872d11e2230446d87b70f3501d607f8269039a051c2c181690c7223343ab405b800202a407782e5040a016c244846f0fd21afc22d816910620c7c46b87c9129a07fa02dc20500020b9407781fb028202441e381e50a720c7c0ed80be807f00ac006845306b600cc07481fb01de081401f848908de1fa435f845b02d220c40a1817313a6044c259403f840a000417280ef03f60504048839d078e079429c81d9063d00ce00080b70fa100ae4158033004200340fd802b007e028403a807b0626184439b872d11e2230402d875702d209cc066832501c6) (ReplayFast.packedGroup 6 0x29a439688c1043a2ad43ae87cd08ae0d6c1b480190fad00ae017802b000900be016800509162082016c199004e092c07f8005005a00bc0e18485093201042eb827d0e6e1cb447888c1148605a44a98106808300041fa85b3198a1cb44608ab50dba1f34124835b135e080c181402f805a00140e184850fa20cc455b8745122609f2016c00104ba0f2c01681c30ca2009c24c84a9049603fc07a819707c600bc27085eb095a0fd42b98178805b001430a81c3090a1f44198802d0c6900ae3e88001066200ac55b402d800200ae3a289131281009e3c3825d1355005e191809f06be090423e84ce800b00ac05b882b002e00ac002802d0002005c01580050aa205241c0802700820b6c41087d1018e331412b89ff0e6e078404c86bd109101063f380170056001401fc8530001001601f8041000a0004534872d11821edc3fd4005800a1e7a020c03f029200042d485890a9a17d4534831701661ccc55c8a9e807f00040a48381030e009c3cb87a300fa01943cd808912b61dfc3cc403d9a2e0002016c5d70fa100ae00b8c03004703fc2914017804602dc01184650002050401588450fbe087c3d6855114d21cdc35e802702d6098438b81d70346005c3fa82db017d009e0a08026805700ac000804105b600f40e48141007e03fc3908cb5038614bc5dc80b9017e22242538a6f005a01340784041807a07242eb8024807f07b43ea403d807a03bc410403d800215342c485f50f461e5c07f832f028e1dda015c00102820e040c380270faa1e8c2a8802b198a27d439b872d0d7a230401080f900821fca015c001030e050401387a310a61faa013c0ff058a09fc024852f08460af4083402388ca008c410402580021f2c42987968047097443b400392be01ac04a81948003000c0318001104226ac37f824704b1007e61887cc801712a422780a714be15c2001c0230002000c410800b003e0534006802508da1d9401383f4804b053403080750a620092013c14d08a6026c24780a709e211442634025893a01b404782ca8017008c001800b0022026c0fd815300be04bc0a2801f08a60534034802704220094015800704f60fd424780a70986227c27980768057026c214816c804b04140fd828f0049009e01e88d4803f000c0008023157e004633a8027001a00aa005c0230006002c0a682d8801b026c097891c8017000455f802300060044005831308b208a4152400b80a21d940a7800b0002084c006801f005219d4000803f04520204395873711e201643e6832d16f1016648b86d905120d3430c831b0e521f0c17885a7097207d427882cb089101460008c14807f1f543d1854b050a15d2008c023000619d4005800108b2026c0fd820503d200440a7826f05ca2d040d38221028a053c0148675007e014418d822b010e20fc2ad845507ea1dcc41840518f9a1ff4043832d0ab620fa01fc09b00021f542a5882f0f120fd43ff855b08f20d3450883c70e5606ec24140118046000c00087650a5a00a43b28675001611b4008403d891e05b2008c001040a11640fd87eb0faa00f4361801101aa029444c40298cea026c32f400b80022afc33a8206800720ac0008029000601644108051091600fc2c4833308aa208c00583130eee17e438d403f80b200a40288001104200fc051871b062627643fd403f8052000400180591042114c0fd81d300f60aa4227803f04b1014601180290006016403f80b70106017402887e70052008c02c807f016e020c2c4879f050e1fea028c2ed145a114c0fd8369051a086c1578051000e04f420884290c4e0f1c25081dd07e9017601480230006016403f80b70106002c5aa827b03a602a417680070522246c157805102d20cd43f38589010a1574143805d0ff102165278a550f35020e15b80a305be0afc4868a2d008a047c07884910942035c1fa8bcd046901fe014800300b20004410807f1402002c2ff407f800220842ff899300f708bc09881d303f60adc0d7827b08a6001c1fa844f08510166014810511be000401180290006208402f820503f604140a183ff08aa11ac02c83f50a0617fa02cc0011042114c2278425059e01ec2ff40038052000c0008059026604d410a800680b3000429e8c0280531f44014882b0fce0cc402c8b790916021c343404390420874367872d04fa1e62014c023008601fc3e8802901060c4c22c86110e6e1cd445486f10f3e1f9c0008821101a11b4004862b06ba2b741a1881f09022c841e7408388b21e7c3f384b70e5622d40e98001104207ec307825880531f4403f80430052008c254808501060222042c1fb093a11340a880848113052425484f1029212a4255811713fe17ac1904085848a01d203fc7e70086116403f87d1050a0c4c112407f800201fc55f4083892212ba03fc04300fe1f44415800103da175c22a800d0f4901fe021845900461f44415807f001a000441083ab01032d3c543407f82920e0402c807d80ca031c13a896f0115010e02180010b69010e031804300020dd203dc45303f60b041e28085088d00fe0e983c5084a00fa028c45303f60da42f7800100a1002e0e981fb038e22840058133093a0dfc0a1407394ae02d2028c2ed04ee109c064805106120db42aa806d041d01c6196828508ca1e8c2ae88db111a35fa007cbe3013636b404d8265001d01a622984870121))) (q (q (ReplayFast.packedGroup 6 0x1c022822d07e9008e41580010fa215342fa811d0c21007e0078445167e196c0904015800626aa009c82100070004009801504e6008400f80111056003c0008023002a00842a685f50c221624310872b090a22e4093800310a1008e00080150042004c0c882b7004a15bc0d784628043231c007401f94a2126c0b68195038627142b78108802b0004007801304e6008c0e480150136294424d82fb0386040c4e9843d086e31e44e2801f029a15bc003811302fa177c0b6810902ae05542c084d904a6015402b864b05a2106c0588280802b008c0088013004e17f412d882b0002004413385f5096e1cdc45483850aa2260c08080130bfa0f64242872d11821cac45c80150c6a14a40d18020804f000400880230bea12dc39b88f11152099c0e4801304e623b4081843d004a001c0be8661070a0cdc3e885d7057200ba00fc00505ce007a011c0130046126c0e189d3031e00040078013093609cc21e817d05f6053421b8c7902da044c5288103000e15344e9809b002217d409b81ad046e136459882010416098c57786ed00cd008e011879e804b00040098273038623b408189c50ade0aa40034023801e000410f8023103e009401387f508be046a013c00f0002004c008821f103e0f242a685f50c221cb446081e30c0a039a012c001001e087c40f89d301cd008e415800f000200442a685f50c221cdc47887d1068e05a4395821f07921cb446080130046078c3028a7e8047000400788b5050a004c13985f511da040c21e8c79000e05f40d68a6116ea167c079401f801e23b44e980348027003c0008013003e009c011854d002204a4012894f08de1b9422d8029079220c462987e90346226a014c199002700042fa80250aa200a40098261002204a41938982802700a40128013002200ac237813b005a1f4a015c13b0fbd00a600080250aa217d400882670fa2002453489830e6e048c09688f10d821af4014816b14ce1c5c0d080388053004c019882a8047007c0ad8110803f20ac009c001005217d42a680230026007c13381290656260a00fc0010052004c244854d0bea007c2c483330eed007e0148191003d004e002880d00260ca40184023801e00a43178023033600ac018c00104c616242a685f50eee137c4c1402b8096003a011c46f004500a6000854d0bea0094662872b0e6e22e445480110fa200243158aaf06ba048c29282f70a5214ac2d481a306a5009622d846f004a1e8412e87a4804b0004007846f043e207a011c005001e00043ce821f101d007e0028b0e802f02a4007cc030eca00040088023002e0c9c092800f06f605c40d4879e802f277400f800f002e00ea011c9dd003e008c01d40218002185c11f8352802f0adc07f824b053e254c1854011800a2032007c765000a03ea005c00107e60822002c031016e003c00f803101fa00040078031029e007c254800507920044010856f004a002c30282c1088a111c4ac85e90bca10941fa81a70ae61822005c14f0952001400b834900520cb402382c30015009600087d30fbe1f2c3cb809b0b86169c30480ca8043003c00f805b00610046000800f0062007c002802500b615bc074800112821cac008835b01e5004602d87e700022504399871f0e5a230439b88f1029e12a4142801100560cc42348821054203140b481af05620fd2008c0010a9a053c254800507020c84037825713fe12ac25685a70b86173c008840b004237ba012c05b004900ee00083c911e618145204031800a1722017c7ad14ce2022008c14107020d6c1b484b500fa1e8c024801107e600ea015c005103d005e300883880230fd412480c1000d003e34e8005800a003c008400b800215343f582850f46068c005400f805602dc01580050136003c0ac82db003e2f8c1a4824106c216e401780170b2e0b6c04e83e104a20b1a00bc00501fe11f400b84cc805f04e4072401785b6026c20f801705f214da016c2c501fe00ba007c02b000a00b400f8349001e00c40128071085d00c6002801f001e2f8c13787d108ca000401882e501ea1fac3ff8a690e561cdc45a88f1131e05a43ee81ef12c2067409c8072805b00ac00f8001000a0d2407f802d144e087c65a843d009e129401283f514d20cb40c5873702d223c43ab402f857606240878988805b056c21e402b93ba1d9460a88910009009e15d807905be0bac182401f82ce0002005c7170d4a236a002c82b000200ac00f82d5005a002c4758001004e06cc16a8589000a208424583330a9a1dda016c02b003e000417080050a9a00b43cf887506661012016c00104da061c12b83331241007e015801f000200b42a685f5004e184439680fd000a00bc410821d004900be01381188017009c254814f000a0b0422284f112b2002c5a3402d804e03f4000821f0a9a17d4308872b1172214200fc02b004e053c002802d000229a439688c100a6061c01789f51042087400f402f800218540218797117a1f2a016c001058a03fc2168027000a29a439688c100a60c041698331061e2adc0c9848512220582015c02d005600bc000882105fa0014245802711821b7455a80d3164900be015802d000a00042a685a907022844395872d122e230402982b717e200bc618846d0be20ab43b0402f800216a43f585c3007a1e8c17987fe8057009c015802d000a2084000848b0952) (ReplayFast.packedGroup 5 0x843cd828d0436001c06880c902da348c184863f08ce059420880410f49003e01080288013004c41580050012098c018804d0e6e005c399871f1152162464f8015001e1e2a00bc01700270014026872d1182004c415401780120134399871f0e6e22a400282630062000401d804713060e140808015003e005c3d6401f82020004004804d0e661c7c00282630062041401c89bf05560a9c00bc5890095002601880050002008c02687370e5a1af446087b700560a34010802900b60022009c02f0db90026010802900be0abc013816900660742002c005040e002400d801502990026000802d0052017c0044005806200b400280010076004c00d804d0e6e22a435e8035003e1eb44048267062200fc19d838513060f643fa8697066e0094145841d05921a34024819d0c02005a01ac0a30001004e01880050002008c00980a30055004e017803b002500b602e8000803f00c401d86110e5a23040178ab50ff50076028841d14b5004e44a8ab4800b000402e80150009002601f8026800300ec0188011003618443958737117222a4478800904c6000419383d9070a260c08087d1005a014c0094001802200241318015003600040a6809b006200ec30887330e3e1cdc45484a3006e18f42ee8583070a260c007c5cd0ba2040401e80448013000400880150036053404d80310076184439686f5057606ac31e84850fa200b401a4001802200c401d86110e6e23c4454872b1172006c3e88009001e098c558898302020004016805307b2004e3ad805706a5000600787d1002200c401d86110e6e00541b9879f0062004400a803b0c221cac399871f0fa2003c39b88a91562002413189830082040419b8263003600740258589109e1fd415382c1088a00041b484cb008a24f2007c041002200c401d86110e6e003c3e888a90e56006c00a879f077a0cdc41588b901e6010c41183690b4e0b0422284ca801f00c401d86110fa21cb400780131055003e020801e800b003c002808280bf2524007405d821a003a009c21d0025016e0028a34803b046c0074017802e0072000c1a50001016600b83dc80af08fc00040558476003a029c1d500250146061800e809f003c3c78000809b29a4000404b802e1c0400040038006057a024c219001d011e0cd800e808b005c590401b8036004a021c5250001010622a8012807b16ac000403b8bea000201cc2e3001d00d621880128067068c00040318a9a0002017c48b002500b60438012805700143fc4029800a1e72013c0050fc9009616b800e8047001440d401f9046004c001800f002226ac51682cd00360b042228b3f0046196c00f84a10922)) (q (ReplayFast.packedGroup 2 0xfa41328182802f00140088263001e0c9c026873711520e1419b801b00021e7c02a8039003a00043cf80391b46004e3f3801100360014007832704c60054004814d0136013439b88a9070a0cdc00c8b6100822002007c00100be1f9c01f800100120bb402f809b000a0a7402c800f0036013439b88a916c2) (q (ReplayFast.packedGroup 1 0x2404d800f0022006c1318327009a005439b814d11520e1419b8019002e07240068013004a0a2c028841d009e002c1648003000d00360a6800d051a) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482640 : (runProg 6 (evenMask 217) (s2482640,get4 s2482640 0) p2482640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h74 h94 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u56 := (R (R u33 Z4095 33) u120 120)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2482640 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1056,(R u101 Z1938 101),(R u57 Z3014 57)⟩,⟨(R Z436 u74 74),(R Z1234 u120 120),(R u101 Z2320 101),Z3331⟩,⟨(R u7 Z713 7),(R Z1494 u94 94),(R u121 Z2529 121),Z3763⟩,⟨Z899,Z1606,Z2748,Z3965⟩⟩,⟨⟨⟨Z179,(R u33 Z4085 33),Z179,Z179⟩,Z1108,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨Z538,(R (R Z1310 u28 28) u58 58),Z2370,Z3428⟩,⟨Z761,Z1511,(R Z2593 u122 122),Z3830⟩,⟨Z924,(R Z1655 u94 94),(R Z2802 u120 120),Z3987⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,(R u71 Z1158 71),(R (R Z2196 u35 35) u41 41),(R (R Z3207 u94 94) u122 122)⟩,⟨Z599,Z1373,Z2411,Z3534⟩,⟨Z796,Z1558,Z2645,Z3874⟩,⟨(R Z964 u67 67),(R Z1762 u97 97),(R (R Z2857 u103 103) u120 120),Z4010⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4160,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u56 Z1195 56),(R u60 (R u44 Z2233 44) 60),Z3253⟩,⟨Z668,Z1432,Z2463,Z3610⟩,⟨(R u65 Z853 65),Z1586,(R u60 Z2667 60),Z3944⟩,⟨Z1009,Z1863,(R u121 Z2938 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4063,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1064,Z1957,(R u121 Z3038 121)⟩,⟨(R (R Z464 u2 2) u9 9),(R u57 Z1248 57),Z2345,Z3339⟩,⟨(R u71 Z733 71),(R Z1498 u94 94),(R (R (R Z2562 u34 34) u49 49) u58 58),Z3780⟩,⟨Z904,(R (R Z1631 u28 28) u64 64),(R u56 Z2768 56),Z3972⟩⟩,⟨⟨⟨Z183,(R u33 Z4093 33),Z183,Z183⟩,Z1115,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨Z546,(R (R Z1336 u94 94) u122 122),Z2374,Z3472⟩,⟨Z774,Z1515,(R (R Z2618 u35 35) u49 49),Z3854⟩,⟨(R (R Z940 u3 3) u17 17),Z1749,(R u56 Z2811 56),Z3993⟩⟩,⟨⟨⟨Z293,Z4140,Z293,Z293⟩,(R u71 Z1167 71),(R Z2218 u108 108),Z3225⟩,⟨Z631,Z1389,Z2420,Z3568⟩,⟨Z800,Z1563,(R u60 Z2649 60),Z3879⟩,⟨Z970,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2872 56),Z4016⟩⟩,⟨⟨(R u71 Z362 71),(R u56 Z1202 56),(R u60 (R u44 Z2237 44) 60),Z3261⟩,⟨Z680,(R Z1444 u124 124),Z2476,Z3616⟩,⟨Z864,Z1591,Z2689,Z3951⟩,⟨Z1017,(R Z1868 u108 108),(R u121 Z2942 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1073 u69 69),Z2048,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨(R (R Z515 u3 3) u9 9),(R u121 Z1271 121),Z2359,Z3376⟩,⟨(R u71 Z742 71),Z1503,(R (R Z2567 u34 34) u58 58),Z3789⟩,⟨Z908,Z1639,Z2786,Z3978⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,(R Z1126 u94 94),(R (R (R Z2142 u34 34) u41 41) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨Z578,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2378,Z3501⟩,⟨Z783,Z1519,Z2630,Z3861⟩,⟨Z947,Z1753,(R (R Z2832 u39 39) u53 53),Z3999⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4146,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1174 71),Z2222,(R Z3234 u64 64)⟩,⟨Z644,Z1393,(R Z2434 u103 103),Z3574⟩,⟨Z804,Z1569,(R u60 Z2656 60),Z3883⟩,⟨(R Z992 u28 28),Z1845,(R (R u56 Z2885 56) u64 64),(R u33 Z4020 33)⟩⟩,⟨⟨(R u71 Z368 71),Z1219,(R u60 (R u44 Z2242 44) 60),Z3294⟩,⟨(R (R Z699 u74 74) u94 94),Z1469,(R Z2484 u108 108),Z3658⟩,⟨Z882,Z1597,(R (R Z2699 u120 120) u124 124),Z3955⟩,⟨Z1021,(R u101 Z1892 101),Z2999,Z4044⟩⟩⟩,⟨⟨⟨⟨Z158,Z4074,Z158,Z158⟩,Z1094,(R (R Z2058 u103 103) u120 120),(R u57 Z3118 57)⟩,⟨Z525,(R u121 Z1279 121),Z2366,Z3386⟩,⟨(R u71 Z749 71),Z1507,(R Z2588 u122 122),Z3826⟩,⟨Z913,Z1651,Z2798,Z3982⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),Z4112,(R (R (R Z269 u2 2) u5 5) u38 38),(R (R (R Z269 u2 2) u5 5) u38 38)⟩,(R u7 Z1141 7),(R (R (R Z2167 u74 74) u108 108) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R Z595 u74 74) u108 108),(R Z1364 u28 28),Z2382,Z3509⟩,⟨Z790,Z1554,Z2641,Z3866⟩,⟨Z954,Z1757,Z2850,(R u33 Z4003 33)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4152,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u56 Z1186 56),(R u44 Z2228 44),Z3244⟩,⟨Z652,Z1425,(R u44 Z2442 44),Z3589⟩,⟨(R u65 Z845 65),Z1582,(R u60 Z2662 60),Z3940⟩,⟨Z997,Z1851,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58),Z4027⟩⟩,⟨⟨(R u65 Z424 65),(R Z1230 u120 120),(R u101 Z2310 101),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R Z704 u74 74) u94 94),Z1487,(R u121 Z2516 121),Z3713⟩,⟨Z892,Z1602,(R u101 Z2736 101),Z3961⟩,⟨Z1050,(R u101 Z1933 101),(R u60 (R u57 Z3003 57) 60),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1058,(R u101 Z1939 101),(R u57 Z3015 57)⟩,⟨Z452,Z1235,Z2325,Z3333⟩,⟨(R u7 Z714 7),(R Z1495 u94 94),(R u121 Z2532 121),Z3775⟩,⟨Z901,Z1608,Z2753,(R u33 Z3966 33)⟩⟩,⟨⟨⟨Z180,(R u33 Z4087 33),Z180,Z180⟩,Z1109,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨(R Z540 u67 67),(R (R Z1311 u28 28) u58 58),Z2371,Z3456⟩,⟨Z768,Z1512,Z2594,Z3833⟩,⟨Z926,(R Z1656 u94 94),(R Z2803 u120 120),Z3990⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,(R u71 Z1161 71),Z2207,(R (R Z3209 u94 94) u122 122)⟩,⟨Z626,Z1375,Z2414,Z3563⟩,⟨Z797,Z1559,Z2646,Z3875⟩,⟨(R Z966 u67 67),(R Z1763 u97 97),(R u56 Z2860 56),Z4011⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4161,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1197 56),(R u44 Z2234 44),Z3258⟩,⟨Z675,Z1434,Z2464,Z3613⟩,⟨(R u65 Z854 65),Z1588,Z2676,Z3945⟩,⟨Z1011,(R Z1865 u108 108),(R u121 Z2939 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1067,Z2011,(R u121 Z3039 121)⟩,⟨Z493,(R u121 Z1265 121),Z2348,Z3341⟩,⟨(R u71 Z736 71),Z1499,(R (R Z2563 u49 49) u58 58),Z3783⟩,⟨Z905,(R (R Z1632 u28 28) u64 64),Z2771,Z3973⟩⟩,⟨⟨⟨Z184,(R u33 Z4099 33),Z184,Z184⟩,Z1121,(R Z2112 u97 97),(R u121 Z3149 121)⟩,⟨Z551,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2375,Z3489⟩,⟨Z777,Z1516,(R Z2619 u35 35),Z3858⟩,⟨(R (R Z943 u3 3) u17 17),Z1750,(R u56 Z2813 56),Z3994⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4141,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),(R Z2219 u108 108),Z3231⟩,⟨Z632,Z1390,Z2424,Z3569⟩,⟨Z801,Z1564,Z2651,Z3880⟩,⟨Z971,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R u56 Z2880 56) u64 64),Z4017⟩⟩,⟨⟨(R u71 Z365 71),Z1209,(R u44 Z2238 44),Z3262⟩,⟨Z682,(R Z1445 u124 124),Z2477,Z3617⟩,⟨Z875,Z1592,(R (R Z2694 u120 120) u124 124),Z3952⟩,⟨Z1018,(R Z1869 u108 108),(R u121 Z2943 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1074 u69 69),Z2050,Z3105⟩,⟨Z520,(R u121 Z1274 121),Z2361,Z3382⟩,⟨(R u71 Z745 71),Z1504,Z2579,Z3811⟩,⟨Z909,Z1641,Z2788,Z3979⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4107,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1127 u94 94),Z2148,(R (R Z3180 u58 58) u64 64)⟩,⟨Z580,Z1341,Z2379,Z3505⟩,⟨Z785,Z1520,Z2633,Z3862⟩,⟨Z948,Z1754,Z2843,Z4000⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4147,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R u44 Z2224 44),(R Z3235 u64 64)⟩,⟨(R Z646 u69 69),Z1421,Z2435,Z3575⟩,⟨Z808,Z1579,(R u60 (R u56 Z2658 56) 60),Z3884⟩,⟨(R Z994 u28 28),Z1847,(R u57 Z2919 57),Z4022⟩⟩,⟨⟨(R u71 Z369 71),Z1220,(R u60 (R u44 Z2243 44) 60),Z3300⟩,⟨(R (R Z701 u74 74) u94 94),Z1470,Z2485,Z3689⟩,⟨(R (R Z887 u2 2) u17 17),Z1598,(R u101 Z2729 101),Z3958⟩,⟨Z1022,(R u101 Z1901 101),(R u60 (R u57 Z3000 57) 60),Z4045⟩⟩⟩,⟨⟨⟨⟨Z161,Z4077,Z161,Z161⟩,Z1097,(R (R Z2060 u103 103) u120 120),(R (R Z3129 u45 45) u53 53)⟩,⟨Z526,(R u121 Z1280 121),Z2367,Z3388⟩,⟨(R u71 Z751 71),Z1508,(R Z2589 u122 122),Z3827⟩,⟨Z916,Z1652,Z2799,Z3983⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z4113,(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,(R u7 Z1146 7),(R (R Z2168 u74 74) u122 122),Z3198⟩,⟨(R (R Z596 u74 74) u108 108),(R Z1365 u28 28),Z2388,Z3512⟩,⟨Z791,Z1555,Z2642,Z3867⟩,⟨Z956,Z1758,(R (R Z2853 u103 103) u120 120),Z4005⟩⟩,⟨⟨⟨Z334,Z4153,Z334,Z334⟩,Z1187,(R u60 (R u44 Z2229 44) 60),Z3245⟩,⟨Z653,Z1426,Z2444,Z3591⟩,⟨(R u65 Z847 65),Z1583,(R u60 (R u56 Z2664 56) 60),Z3941⟩,⟨Z999,Z1854,(R u121 Z2935 121),Z4028⟩⟩,⟨⟨(R u65 Z427 65),(R Z1231 u120 120),(R u101 Z2311 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z705,Z1489,(R u121 Z2519 121),Z3716⟩,⟨Z894,Z1603,(R u101 Z2738 101),Z3962⟩,⟨Z1051,(R u101 Z1934 101),(R u57 Z3010 57),(R u33 Z4051 33)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1060,(R u101 Z1940 101),(R u121 Z3036 121)⟩,⟨Z456,(R u57 Z1239 57),Z2329,Z3335⟩,⟨(R u7 Z723 7),(R Z1496 u94 94),Z2541,Z3776⟩,⟨Z902,(R (R Z1628 u28 28) u64 64),(R u56 Z2764 56),Z3968⟩⟩,⟨⟨⟨Z181,(R u33 Z4089 33),Z181,Z181⟩,Z1112,(R u121 Z2102 121),(R u121 Z3142 121)⟩,⟨(R Z541 u67 67),(R (R Z1312 u28 28) u58 58),Z2372,Z3458⟩,⟨Z770,Z1513,(R (R Z2615 u35 35) u49 49),Z3837⟩,⟨Z935,Z1657,(R Z2805 u120 120),Z3991⟩⟩,⟨⟨⟨Z290,Z4138,Z290,Z290⟩,(R u71 Z1163 71),Z2214,(R (R Z3210 u94 94) u122 122)⟩,⟨Z628,Z1384,Z2415,Z3564⟩,⟨Z798,Z1560,Z2647,Z3876⟩,⟨(R Z967 u67 67),Z1799,(R u56 Z2863 56),Z4012⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4167,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,(R u60 (R u44 Z2235 44) 60),Z3259⟩,⟨Z676,Z1437,Z2465,Z3614⟩,⟨(R u65 Z856 65),Z1589,Z2677,(R u33 Z3946 33)⟩,⟨Z1012,(R Z1866 u108 108),(R u121 Z2940 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R u33 Z4065 33),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1070 u69 69),(R u56 Z2028 56),(R u121 Z3040 121)⟩,⟨Z503,(R u121 Z1268 121),Z2356,Z3353⟩,⟨(R u71 Z739 71),Z1501,(R (R Z2564 u34 34) u49 49),Z3784⟩,⟨Z906,Z1637,(R (R Z2778 u38 38) u53 53),Z3974⟩⟩,⟨⟨⟨Z185,(R u33 Z4101 33),Z185,Z185⟩,(R Z1123 u94 94),Z2117,(R u121 Z3150 121)⟩,⟨(R u44 Z564 44),(R (R Z1338 u74 74) u122 122),Z2376,Z3495⟩,⟨Z778,Z1517,Z2626,Z3859⟩,⟨Z944,Z1751,(R u56 Z2815 56),Z3997⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4142,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),(R Z2220 u108 108),(R Z3232 u64 64)⟩,⟨Z635,Z1391,(R Z2430 u103 103),Z3570⟩,⟨Z802,Z1566,(R u60 (R u56 Z2652 56) 60),Z3881⟩,⟨Z974,Z1818,(R (R u56 Z2881 56) u64 64),Z4018⟩⟩,⟨⟨(R u71 Z366 71),Z1210,(R u60 (R u44 Z2239 44) 60),Z3263⟩,⟨Z687,(R Z1446 u124 124),(R Z2482 u108 108),Z3619⟩,⟨Z877,Z1594,(R (R Z2695 u120 120) u124 124),Z3953⟩,⟨Z1019,(R Z1870 u108 108),(R u121 Z2944 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4072,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1075 u69 69),Z2052,(R u57 Z3106 57)⟩,⟨Z522,(R u121 Z1276 121),Z2362,Z3384⟩,⟨(R u71 Z746 71),Z1505,Z2580,Z3823⟩,⟨Z910,Z1642,Z2796,Z3980⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4108,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z1128 u94 94),(R (R Z2164 u108 108) u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z593 u74 74),(R Z1362 u28 28),Z2380,Z3506⟩,⟨Z787,Z1525,Z2636,Z3863⟩,⟨Z950,Z1755,Z2845,Z4001⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4148,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,(R u60 (R u44 Z2226 44) 60),(R Z3236 u64 64)⟩,⟨(R Z647 u69 69),Z1422,(R u44 Z2436 44),Z3577⟩,⟨(R u65 Z840 65),Z1580,(R u56 Z2659 56),Z3886⟩,⟨(R Z995 u28 28),Z1848,(R u57 Z2922 57),Z4025⟩⟩,⟨⟨(R u71 Z370 71),Z1222,(R u101 Z2304 101),Z3306⟩,⟨(R Z702 u94 94),Z1473,(R Z2486 u108 108),Z3708⟩,⟨(R (R Z889 u2 2) u17 17),Z1600,(R u101 Z2732 101),Z3959⟩,⟨Z1023,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 (R u57 Z3001 57) 60),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4078,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1103,(R (R Z2061 u103 103) u120 120),(R u121 Z3132 121)⟩,⟨Z529,Z1288,Z2368,Z3390⟩,⟨Z754,Z1509,(R Z2591 u122 122),Z3828⟩,⟨Z917,(R Z1653 u94 94),(R Z2800 u120 120),Z3984⟩⟩,⟨⟨⟨Z284,Z4132,Z284,Z284⟩,(R u7 Z1148 7),(R (R (R Z2169 u74 74) u108 108) u122 122),(R Z3205 u122 122)⟩,⟨(R Z597 u108 108),(R Z1366 u28 28),(R (R Z2404 u39 39) u45 45),Z3515⟩,⟨Z794,Z1556,Z2643,Z3868⟩,⟨Z958,(R Z1760 u97 97),(R (R Z2855 u103 103) u120 120),Z4008⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4156,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 Z1191 56),(R u44 Z2230 44),Z3246⟩,⟨Z659,Z1428,(R u44 Z2446 44),Z3596⟩,⟨(R u65 Z849 65),Z1584,(R u60 (R u56 Z2665 56) 60),Z3942⟩,⟨Z1000,Z1856,(R u121 Z2936 121),Z4029⟩⟩,⟨⟨(R u65 Z430 65),(R Z1232 u120 120),(R u101 Z2313 101),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z707 7),Z1490,(R u121 Z2523 121),Z3756⟩,⟨Z895,Z1604,(R u101 Z2740 101),Z3963⟩,⟨Z1053,(R u101 Z1936 101),(R u57 Z3011 57),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4060,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1062,(R u101 Z1941 101),(R u121 Z3037 121)⟩,⟨Z459,(R u57 Z1242 57),Z2341,Z3337⟩,⟨(R u7 Z725 7),(R Z1497 u94 94),Z2554,Z3778⟩,⟨Z903,(R (R Z1629 u28 28) u64 64),(R u56 Z2766 56),Z3971⟩⟩,⟨⟨⟨Z182,(R u33 Z4091 33),Z182,Z182⟩,Z1114,(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R Z545 u67 67),(R (R Z1314 u28 28) u58 58),Z2373,Z3469⟩,⟨Z772,Z1514,(R Z2616 u49 49),Z3841⟩,⟨(R (R Z938 u3 3) u17 17),(R Z1658 u94 94),Z2806,Z3992⟩⟩,⟨⟨⟨Z291,Z4139,Z291,Z291⟩,(R u71 Z1165 71),(R Z2217 u108 108),Z3211⟩,⟨Z629,Z1388,Z2418,Z3566⟩,⟨Z799,Z1562,(R u56 Z2648 56),Z3877⟩,⟨(R Z968 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2866 56),Z4015⟩⟩,⟨⟨(R u71 Z361 71),(R u56 Z1200 56),(R u44 Z2236 44),Z3260⟩,⟨Z678,(R Z1442 u124 124),Z2475,Z3615⟩,⟨Z859,Z1590,Z2683,Z3948⟩,⟨Z1014,Z1867,(R u121 Z2941 121),(R u33 Z4036 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4067,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1072 u69 69),(R (R Z2033 u38 38) u39 39),(R u121 Z3041 121)⟩,⟨(R (R Z514 u3 3) u9 9),(R u121 Z1270 121),Z2358,Z3372⟩,⟨(R u71 Z740 71),Z1502,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3787⟩,⟨Z907,Z1638,Z2784,Z3975⟩⟩,⟨⟨⟨Z186,Z4105,Z186,Z186⟩,(R Z1124 u94 94),(R u44 Z2130 44),Z3158⟩,⟨Z577,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2377,Z3500⟩,⟨Z780,Z1518,Z2627,Z3860⟩,⟨Z945,Z1752,Z2824,Z3998⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4145,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),(R Z2221 u108 108),(R Z3233 u64 64)⟩,⟨Z637,Z1392,(R Z2432 u103 103),Z3572⟩,⟨Z803,Z1568,(R u56 Z2654 56),Z3882⟩,⟨(R Z991 u28 28),(R (R Z1841 u34 34) u35 35),(R (R u56 Z2884 56) u64 64),Z4019⟩⟩,⟨⟨(R u71 Z367 71),Z1213,(R u60 (R u44 Z2240 44) 60),Z3293⟩,⟨Z693,Z1447,(R Z2483 u108 108),Z3620⟩,⟨Z879,Z1595,(R (R Z2698 u120 120) u124 124),Z3954⟩,⟨Z1020,(R u101 Z1891 101),(R (R u121 Z2945 121) u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨Z141,Z4073,Z141,Z141⟩,Z1076,Z2055,(R u57 Z3112 57)⟩,⟨Z523,(R u121 Z1277 121),Z2365,Z3385⟩,⟨(R u71 Z748 71),Z1506,Z2586,Z3825⟩,⟨Z912,Z1650,Z2797,Z3981⟩⟩,⟨⟨⟨Z247,Z4109,Z247,Z247⟩,(R u7 Z1139 7),(R (R (R Z2166 u74 74) u108 108) u122 122),(R Z3183 u58 58)⟩,⟨(R (R Z594 u74 74) u108 108),(R Z1363 u28 28),Z2381,Z3508⟩,⟨Z788,Z1553,Z2639,Z3864⟩,⟨Z952,Z1756,Z2847,Z4002⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R u44 Z2227 44),Z3240⟩,⟨(R Z651 u69 69),Z1423,Z2439,Z3579⟩,⟨(R u65 Z843 65),Z1581,(R u56 Z2660 56),Z3939⟩,⟨(R Z996 u28 28),Z1850,(R u57 Z2925 57),Z4026⟩⟩,⟨⟨Z386,Z1225,(R u101 Z2307 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z703 u74 74) u94 94),Z1485,(R Z2487 u108 108),Z3710⟩,⟨Z891,Z1601,(R u101 Z2734 101),Z3960⟩,⟨(R (R (R Z1049 u5 5) u17 17) u53 53),(R u101 Z1932 101),(R u60 (R u57 Z3002 57) 60),Z4049⟩⟩⟩,⟨⟨⟨⟨Z178,(R u33 Z4079 33),Z178,Z178⟩,Z1105,(R u121 Z2093 121),(R u121 Z3136 121)⟩,⟨Z535,Z1305,Z2369,Z3417⟩,⟨Z758,Z1510,(R Z2592 u122 122),Z3829⟩,⟨Z922,(R Z1654 u94 94),(R Z2801 u120 120),(R u33 Z3985 33)⟩⟩,⟨⟨⟨Z285,Z4133,Z285,Z285⟩,(R u7 Z1149 7),Z2170,(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R Z598 u74 74) u108 108),Z1372,Z2409,Z3519⟩,⟨Z795,Z1557,Z2644,Z3873⟩,⟨Z961,(R Z1761 u97 97),(R (R Z2856 u103 103) u120 120),Z4009⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4157,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,(R u60 (R u44 Z2231 44) 60),Z3247⟩,⟨Z664,Z1431,(R u44 Z2448 44),Z3602⟩,⟨(R u65 Z851 65),Z1585,(R u56 Z2666 56),Z3943⟩,⟨Z1004,Z1857,(R u121 Z2937 121),Z4032⟩⟩,⟨⟨(R u65 Z431 65),(R Z1233 u120 120),(R u101 Z2317 101),Z3326⟩,⟨(R u7 Z710 7),Z1493,(R u121 Z2525 121),Z3757⟩,⟨Z897,Z1605,(R u101 Z2742 101),Z3964⟩,⟨Z1054,(R u101 Z1937 101),(R u57 Z3012 57),Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482640 ok2482640)
