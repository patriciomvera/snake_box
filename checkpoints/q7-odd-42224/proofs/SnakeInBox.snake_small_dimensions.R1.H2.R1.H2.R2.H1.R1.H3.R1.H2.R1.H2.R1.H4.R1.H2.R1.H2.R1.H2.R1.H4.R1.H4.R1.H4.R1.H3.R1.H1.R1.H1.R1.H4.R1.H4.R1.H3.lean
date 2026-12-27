import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13893025846) (lf 286739) (lf 286739)) (lf 130304007577771) (lf 14295802005) (lf 974903)) (node (node (lf 1695919) (lf 15034081376) (lf 1695919) (lf 1695919)) (lf 1387137825643986964) (lf 105784551419033653416149022) (lf 1157564758318907584)) (node (lf 720660063086346376) (lf 140200686117051) (lf 7047258185) (lf 3211631)) (node (lf 8338730055520019054755) (lf 745539) (lf 140203907735783) (lf 13892780056))) (node (node (node (lf 13221568645) (lf 123157785346106) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 794711) (lf 8389615675)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 1581239) (lf 17248821457) (lf 3244303)) (node (lf 2214846487) (lf 12953575601) (lf 15906726115) (lf 3219847)) (node (lf 15369347237) (lf 15906513101) (lf 13577312604388730732592) (lf 109961632350236))) (node (node (node (lf 9731907717) (lf 131954281152576) (lf 9731907717) (lf 9731907717)) (lf 132503030849709) (lf 14967070931) (lf 16980599021)) (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 1126002723126591642) (lf 59930162274341) (lf 3244331)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 68726792429645) (lf 12214255623)) (node (lf 15503581351) (lf 1712209) (lf 1007699) (lf 109962706092076))) (node (node (node (lf 918820095555379332) (lf 16912449603) (lf 918820095555379332) (lf 918820095555379332)) (lf 3691405331) (lf 14295867549) (lf 9445881521099733975230)) (node (lf 47832447000599) (lf 3557138461) (lf 108203214782563297027211302) (lf 3342663)) (node (lf 123708011454623) (lf 98530627489893313900199942) (lf 139104127393965) (lf 15301927012)) (node (lf 102815948431523) (lf 8855446076609906966672) (lf 2056403) (lf 109963242962996)))) (node (node (node (node (lf 1335429) (lf 125356540198966) (lf 1335429) (lf 1335429)) (lf 792728653582860428) (lf 52232641372183) (lf 7986667575)) (node (node (lf 5436219409) (lf 15436734566) (lf 5436219409) (lf 5436219409)) (lf 1499191) (lf 123710025162911) (lf 3227907)) (node (lf 102815008776339) (lf 105015911309487) (lf 15638257893) (lf 3457393)) (node (lf 55528894341157) (lf 1794253) (lf 140203773452463) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 138550948364346) (lf 11074183301) (lf 11074183301)) (lf 16040452267) (lf 6510256153) (lf 17114833147)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 1482905) (lf 6913040483) (lf 3391763)) (node (lf 6375596059) (lf 680003) (lf 16040943787) (lf 3359103)) (node (lf 99517413499013) (lf 1941709) (lf 132507192107185) (lf 117658213859356))) (node (node (node (lf 10268844169) (lf 1695811) (lf 10268844169) (lf 10268844169)) (lf 11879686289) (lf 16980386011) (lf 2089087)) (node (lf 99516339658901) (lf 8389140539) (lf 13134568226422339960868) (lf 3391797)) (node (lf 53328528793625) (lf 125908377215173) (lf 139104127639781) (lf 12886007872)) (node (lf 11208532105) (lf 101553310987325458780586000) (lf 679987) (lf 117659287601196))) (node (node (node (lf 253959) (lf 13893173320) (lf 253959) (lf 253959)) (lf 12148170915) (lf 1008926177527169180) (lf 141304359002353)) (node (lf 84023517438318590189256710) (lf 1564735) (lf 9076870068535266394278) (lf 3342667)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 9298226494919463764140) (lf 16912539772)) (node (lf 129205167022243) (lf 14430150867) (lf 1728691) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 1062944631225090188) (lf 1108007568553951382) (lf 16577781975)) (node (node (lf 11879456905) (lf 16913129596) (lf 11879456905) (lf 11879456905)) (lf 11437512784544503578646) (lf 8265145767599913156766) (lf 3293443)) (node (lf 1286173) (lf 140200551866527) (lf 132506789388489) (lf 3252619)) (node (lf 11611185315) (lf 1794243) (lf 9372022478413690945710) (lf 139648178307096))) (node (node (node (lf 188423) (lf 109964048269376) (lf 188423) (lf 188423)) (lf 8781505959783715651750) (lf 794649) (lf 17114816747)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 105015911276699) (lf 15369789603) (lf 3178785)) (node (lf 86441664369572614550798358) (lf 1728707) (lf 62129722712165) (lf 10200743943)) (node (lf 8412526040113556504708) (lf 663631) (lf 8892402629997261095088) (lf 131951865233436))) (node (node (node (lf 7379382255801213173892) (lf 14228676692) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030833297) (lf 16980336797) (lf 14093884496544365527102)) (node (lf 99516339626117) (lf 8389091373) (lf 8707908163813707907236) (lf 3350935)) (node (lf 53330676293661) (lf 125907840311429) (lf 132507057823949) (lf 1105999)) (node (lf 1450149) (lf 123709085556881) (lf 2007267) (lf 131952938975276))) (node (node (node (lf 1187975) (lf 125357748158536) (lf 1187975) (lf 1187975)) (lf 12282388627) (lf 1135030265628426396) (lf 141304358904001)) (node (lf 118209782161559) (lf 34638576148511) (lf 9076870067985174806694) (lf 3211615)) (node (lf 123708011454617) (lf 936859236700815496) (lf 69826572574827) (lf 98966247473176)) (node (lf 1053944578930204834) (lf 14430134419) (lf 16980549813) (lf 131953475846196)))) (node (node (node (node (lf 4630683653) (lf 12482895930) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 5839167561) (lf 25233899624)) (node (node (lf 82814444134824463330082835) (lf 123159530176596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 15101321425) (lf 3449251)) (node (lf 86322065875085) (lf 9371810785588483047582) (lf 7449976939) (lf 3449251)) (node (lf 125905692565667) (lf 5436448837) (lf 62129722499121) (lf 102265050841116))) (node (node (node (lf 1237127) (lf 117660629778496) (lf 1237127) (lf 1237127)) (lf 62126769446929) (lf 1827035) (lf 16846119099)) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 855786745484361882) (lf 8634112179769926238370) (lf 3309861)) (node (lf 12819095707) (lf 55531042054213) (lf 62129722662989) (lf 11543085063)) (node (lf 56628540203047) (lf 1712335) (lf 1007735) (lf 100067101294636))) (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 16980385997) (lf 140204578824415)) (node (lf 6641530511650192507012) (lf 8389140533) (lf 1892455) (lf 3547567)) (node (lf 88521357631641) (lf 8412634141899923931268) (lf 132507057627309) (lf 14362001415)) (node (lf 1044931881714614408) (lf 132505178546321) (lf 2023651) (lf 102266661453876))) (node (node (node (lf 1302663) (lf 14227767375) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 69825498701855) (lf 141304224555201)) (node (lf 7896026205551489900678) (lf 69823216672799) (lf 57731273498697) (lf 3424613)) (node (lf 11476967587) (lf 1044949476249731208) (lf 69826438324327) (lf 10201096216)) (node (lf 7315267629) (lf 1531270608053633044) (lf 2023543) (lf 105565330604086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119232770189) (lf 1098995421161226388) (lf 8523800679)) (node (node (lf 927837191354318982) (lf 15301640271) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170901) (lf 123710025195735) (lf 1157563658807279808)) (node (lf 102815008792731) (lf 140200686117047) (lf 7584161865) (lf 3285391)) (node (lf 1351717) (lf 12175328519692063703106) (lf 140203907735727) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 125356808634426) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 712777) (lf 8523833451)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 1499289) (lf 17248821409) (lf 3260687)) (node (lf 4228128799) (lf 1153027620231053472) (lf 16846266603) (lf 3391869)) (node (lf 12148056197) (lf 1679557) (lf 132507192107241) (lf 10469629980))) (node (node (node (lf 10268778629) (lf 138551351017536) (lf 10268778629) (lf 10268778629)) (lf 12953460911) (lf 16846151899) (lf 17249050861)) (node (node (lf 117108525670547) (lf 138554572243056) (lf 117108525670547) (lf 117108525670547)) (lf 4362559541) (lf 13134568226422340206660) (lf 3522861)) (node (lf 1318945) (lf 117111747322053) (lf 132507057873125) (lf 12214919222)) (node (lf 15503646887) (lf 62128917192781) (lf 1007667) (lf 11543371820))) (node (node (node (lf 918828891648401540) (lf 16913031292) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959840803) (lf 16980287645) (lf 9445881521099197104318)) (node (lf 30238650327059) (lf 8389042221) (lf 131407143297191) (lf 3195211)) (node (lf 88521223381137) (lf 127008023060679) (lf 9298240007368016167116) (lf 15436144742)) (node (lf 129204227498147) (lf 1728595) (lf 2056371) (lf 12080242740)))) (node (node (node (node (lf 1597573) (lf 126456051843126) (lf 1597573) (lf 1597573)) (lf 1062946280693907620) (lf 135804116066455) (lf 17114783975)) (node (node (lf 10805715085) (lf 16107044943) (lf 10805715085) (lf 10805715085)) (lf 34638307581975) (lf 140202833862815) (lf 3252619)) (node (lf 120409073868947) (lf 105015911309471) (lf 132506789404873) (lf 3482023)) (node (lf 55528357404677) (lf 1925325) (lf 8855513644349823500462) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 139650460008506) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 696393) (lf 16980599019)) (node (node (lf 29138736029715) (lf 131955757547606) (lf 29138736029715) (lf 29138736029715)) (lf 1581209) (lf 6778806307) (lf 3277079)) (node (lf 4228112407) (lf 811075) (lf 15772442795) (lf 3383707)) (node (lf 125906229502117) (lf 1679501) (lf 141303419347177) (lf 123155772080156))) (node (node (node (lf 110511187435657) (lf 1597519) (lf 110511187435657) (lf 110511187435657)) (lf 16174686381) (lf 15101288605) (lf 14093884496544902529118)) (node (lf 117108525703317) (lf 3959857197) (lf 130307497435301) (lf 3522869)) (node (lf 18143888220177) (lf 117111478853765) (lf 130307900350637) (lf 1597575)) (node (lf 1450151) (lf 123709085556937) (lf 13651140118577370775602) (lf 123156845821996))) (node (node (node (lf 647199) (lf 116561655005256) (lf 647199) (lf 647199)) (lf 12148170899) (lf 1135030266031145116) (lf 141304359002337)) (node (lf 87421443301523) (lf 35738356244535) (lf 8781695141208057757862) (lf 3244369)) (node (lf 123705863938193) (lf 1646665) (lf 9298240007367613317292) (lf 17046757502)) (node (lf 837765199746654370) (lf 14698586323) (lf 9224480056518695862450) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 105565599039546) (lf 1597587) (lf 1597587)) (lf 1062946280693858444) (lf 1108003719927611542) (lf 16577781943)) (node (node (lf 11879587985) (lf 17046683727) (lf 11879587985) (lf 11879587985)) (lf 11437512780695877238806) (lf 9371954918371161129118) (lf 3326211)) (node (lf 2214830101) (lf 140200551833775) (lf 16175145189) (lf 3375481)) (node (lf 12148056227) (lf 1925315) (lf 1974385) (lf 94568469331996))) (node (node (node (lf 319495) (lf 12885549120) (lf 319495) (lf 319495)) (lf 1450033) (lf 598041) (lf 17114816731)) (node (node (lf 29138736029701) (lf 126458870415456) (lf 29138736029701) (lf 29138736029701)) (lf 105015911211163) (lf 15772475619) (lf 3211553)) (node (lf 12819112095) (lf 1859779) (lf 62129722712109) (lf 10201653272)) (node (lf 1368103) (lf 647239) (lf 9445818464107209818288) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 12953460881) (lf 15101239501) (lf 14093884494345342271550)) (node (lf 117108525670533) (lf 8389091357) (lf 9003056068993060733092) (lf 3375425)) (node (lf 35736342700049) (lf 125908377182341) (lf 132507057823917) (lf 1695879)) (node (lf 1908901) (lf 132505178579089) (lf 2007251) (lf 138550008840236))) (node (node (node (lf 1302673) (lf 126457259802696) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 1826911) (lf 141304358772929)) (node (lf 118209782145171) (lf 69823216705591) (lf 1908841) (lf 3318163)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 69826572574823) (lf 100065759117336)) (node (lf 1053944579064422562) (lf 14698569875) (lf 16443547861) (lf 138550545711156)))) (node (node (node (node (lf 4630814725) (lf 13893058618) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 712789) (lf 2056315)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 17248821471) (lf 3547567)) (node (lf 10537361557) (lf 1581121) (lf 7449960547) (lf 3473785)) (node (lf 125906229436579) (lf 7315529805) (lf 13577312605488510992464) (lf 105563585773596))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (lf 11215908654132681342992) (lf 1794259) (lf 2072701)) (node (node (lf 46732801122309) (lf 131956697071716) (lf 46732801122309) (lf 46732801122309)) (lf 1126004372998078634) (lf 1876069) (lf 3211559)) (node (lf 14966579355) (lf 55530236715013) (lf 62129722662957) (lf 11543830572)) (node (lf 10847144907794593103878) (lf 1695943) (lf 974947) (lf 102266124582956))) (node (node (node (lf 112711552868493) (lf 15302418532) (lf 112711552868493) (lf 112711552868493)) (lf 3691421747) (lf 15101173917) (lf 140203773386943)) (node (lf 1237015) (lf 4362444829) (lf 108203214782563847118798918) (lf 3178821)) (node (lf 106113677910173) (lf 8412670172895966150788) (lf 139104127590605) (lf 14362402902)) (node (lf 1400875) (lf 132506252353681) (lf 2023635) (lf 105565196386356))) (node (node (node (lf 1433735) (lf 14228774996) (lf 1433735) (lf 1433735)) (lf 3557187621) (lf 69825364451415) (lf 141303419248833)) (node (lf 1253401) (lf 106115691405495) (lf 7584161895) (lf 3359079)) (node (lf 11476983971) (lf 647245) (lf 110620845065368920025317422) (lf 13087473688)) (node (lf 90673421184014633310388236) (lf 14295916693) (lf 1040503) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 130303739125925) (lf 1761367) (lf 8523800631)) (node (node (lf 1187857) (lf 15302516836) (lf 1187857) (lf 1187857)) (lf 16443154581) (lf 140202833862875) (lf 3162371)) (node (lf 102814874558611) (lf 140200686117039) (lf 132506789404901) (lf 3375473)) (node (lf 55528357404707) (lf 1695949) (lf 140203773485287) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 126456320278586) (lf 11074117765) (lf 11074117765)) (lf 11745452199) (lf 712729) (lf 8523833435)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 1581237) (lf 1153045214564843680) (lf 3293455)) (node (lf 6375612447) (lf 565315) (lf 15906726059) (lf 3416479)) (node (lf 15369412773) (lf 15906480325) (lf 141303419363565) (lf 13892812828))) (node (node (node (lf 110511187370117) (lf 139650862661696) (lf 110511187370117) (lf 110511187370117)) (lf 16174686383) (lf 14967070875) (lf 16980549869)) (node (node (lf 117110136283283) (lf 139654083887216) (lf 117110136283283) (lf 117110136283283)) (lf 4362559533) (lf 13134568226422340206628) (lf 3178801)) (node (lf 35736342749213) (lf 125907840344261) (lf 139104396091627) (lf 12483354682)) (node (lf 8486322024707295297670) (lf 62128917192777) (lf 811091) (lf 13892943916))) (node (node (node (lf 385041) (lf 17047249022) (lf 385041) (lf 385041)) (lf 12282405043) (lf 16980222109) (lf 9445881518900173848766)) (node (lf 47832446984211) (lf 8389042205) (lf 135805189808295) (lf 3244363)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 9298240007368016167084) (lf 16107233392)) (node (lf 129205167038635) (lf 6107603027) (lf 1859795) (lf 13893009460)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 8707655931444491223180) (lf 1108007568553951430) (lf 17114783959)) (node (node (lf 11879456909) (lf 16107823216) (lf 11879456909) (lf 11879456909)) (lf 11437260579116744491030) (lf 140202699612375) (lf 3260675)) (node (lf 981871590655615122) (lf 140200551866551) (lf 16175145191) (lf 3359091)) (node (lf 55528894275589) (lf 1794255) (lf 9372026984762365821102) (lf 131951596797976))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 696345) (lf 16980599003)) (node (node (lf 46731190509587) (lf 138552827412566) (lf 46731190509587) (lf 46731190509587)) (lf 105565331554456) (lf 15504023779) (lf 3522841)) (node (lf 6375596055) (lf 1614019) (lf 9224444023324234498218) (lf 3408255)) (node (lf 125905692565637) (lf 15906480269) (lf 9445818464107210014928) (lf 125354795368476))) (node (node (node (lf 13490069641) (lf 1695939) (lf 13490069641) (lf 13490069641)) (lf 106114751766673) (lf 16980336853) (lf 14093884496544902529086)) (node (lf 117108257235077) (lf 3959857181) (lf 9003074085041039229124) (lf 3359031)) (node (lf 35736342732825) (lf 125907571875973) (lf 139104127639725) (lf 13422878792)) (node (lf 1368201) (lf 132505178579145) (lf 2023669) (lf 125355869110316))) (node (node (node (lf 647215) (lf 117661166649416) (lf 647215) (lf 647215)) (lf 12550856883) (lf 1135030266031079580) (lf 141304359002305)) (node (lf 118207768879251) (lf 69823350956091) (lf 9076843046387410583718) (lf 3342673)) (node (lf 123708011454621) (lf 114912455598217) (lf 1957999) (lf 85772107743256)) (node (lf 1053937981860438178) (lf 14295916691) (lf 16980549861) (lf 125356405981236)))) (node (node (node (node (lf 1597603) (lf 13087752250) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 1108007568553853078) (lf 16577650871)) (node (node (lf 14027202705) (lf 17047347326) (lf 14027202705) (lf 14027202705)) (lf 11437512784544503480342) (lf 9371950412022486253726) (lf 3350935)) (node (lf 88521223397517) (lf 140200551833759) (lf 15638241481) (lf 3408249)) (node (lf 15369281699) (lf 1925339) (lf 62129856946225) (lf 98966515908636))) (node (node (node (lf 581639) (lf 13893107776) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 1794139) (lf 17114816699)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 102816351084699) (lf 15504007331) (lf 3277089)) (node (lf 14966595743) (lf 1613893) (lf 68726792478821) (lf 10469212167)) (node (lf 30239724199971) (lf 778319) (lf 9445818464106941382832) (lf 139648446742556))) (node (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 16174817457) (lf 16980386005) (lf 141304358887647)) (node (lf 117110136348821) (lf 4362510381) (lf 9003074083391570215076) (lf 3440961)) (node (lf 53330676293657) (lf 8412670172896167502018) (lf 139104396091597) (lf 14227767303)) (node (lf 1908913) (lf 132506252353737) (lf 2007219) (lf 139649520484396))) (node (node (node (lf 1433745) (lf 131954818023496) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 69825498701915) (lf 141304224686305)) (node (lf 6715326495144419672198) (lf 69823216705583) (lf 62129454243941) (lf 3342687)) (node (lf 1335331) (lf 1044945627757707400) (lf 62129856897071) (lf 102264782405656)) (node (lf 1417261) (lf 1744981) (lf 16443547829) (lf 139650057355316)))) (node (node (node (node (lf 9463472261) (lf 116560715481146) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 5839167513) (lf 8523849851)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 12953510069) (lf 15101321377) (lf 3162383)) (node (lf 10537361549) (lf 4362592305) (lf 109412288176133265261609002) (lf 3539321)) (node (lf 12148121765) (lf 14027432133) (lf 13577312605488510992432) (lf 10469531676))) (node (node (node (lf 1630343) (lf 125357211287616) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 2056411) (lf 8389615725)) (node (node (lf 86321931657363) (lf 138553766936676) (lf 86321931657363) (lf 86321931657363)) (lf 1126004372998078618) (lf 59930162520133) (lf 3227943)) (node (lf 12819095703) (lf 55531042086981) (lf 68727060930605) (lf 12080021511)) (node (lf 11745419427) (lf 1827023) (lf 974899) (lf 105564659515436))) (node (node (node (lf 95118293049477) (lf 15436636262) (lf 95118293049477) (lf 95118293049477)) (lf 3959873587) (lf 16980385949) (lf 9445881521099734106334)) (node (lf 30238247673875) (lf 8389140525) (lf 108203214782563847118798886) (lf 3227973)) (node (lf 123705863954589) (lf 1630279) (lf 139104127590573) (lf 15033491552)) (node (lf 10994520702001000833058) (lf 8265082710607389065360) (lf 2023603) (lf 12080144436))) (node (node (node (lf 1433759) (lf 14362001487) (lf 1433759) (lf 1433759)) (lf 3557187605) (lf 69825364451359) (lf 1157564759124345024)) (node (lf 10330320810210796666888) (lf 106115691405487) (lf 7047274569) (lf 3424615)) (node (lf 12013887651) (lf 745551) (lf 132507192090855) (lf 109961363914776)) (node (lf 97318390292645) (lf 117112149942421) (lf 974951) (lf 109963377180726))))) (node (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 130303739076749) (lf 6376054807) (lf 7986798647)) (node (node (lf 5436088337) (lf 15435874383) (lf 5436088337) (lf 5436088337)) (lf 1098977826827436180) (lf 140202833862871) (lf 3195139)) (node (lf 120409073885339) (lf 140200686117023) (lf 128108608659657) (lf 3441009)) (node (lf 55528894275619) (lf 1679555) (lf 131407411994799) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 131953878499386) (lf 13221601413) (lf 13221601413)) (lf 12819226795) (lf 794709) (lf 8523833403)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953493657) (lf 1859683) (lf 3326223)) (node (lf 2080595991) (lf 581699) (lf 16846282987) (lf 3441021)) (node (lf 15369281669) (lf 13758931085) (lf 132507192107217) (lf 116558702215196))) (node (node (node (lf 13490004101) (lf 13423370312) (lf 13490004101) (lf 13490004101)) (lf 12953460909) (lf 15101288661) (lf 1153060609606975724)) (node (node (lf 86321931657349) (lf 139654889193596) (lf 86321931657349) (lf 86321931657349)) (lf 4362559517) (lf 13134550210374361710628) (lf 3326257)) (node (lf 35736342749209) (lf 112713432342661) (lf 132507057873069) (lf 12885426183)) (node (lf 1368229) (lf 62128917192721) (lf 811059) (lf 116559775957036))) (node (node (node (lf 647185) (lf 13422420040) (lf 647185) (lf 647185)) (lf 12550840499) (lf 1135030266031145164) (lf 9408965512754617893054)) (node (lf 47832447049751) (lf 8388976669) (lf 9076870068535266394310) (lf 3260747)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 9298240007368015970476) (lf 16912449543)) (node (lf 129205167055019) (lf 5704933395) (lf 1859763) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 1062946280693907596) (lf 999917328870719638) (lf 17114783927)) (node (node (lf 14026940557) (lf 16912449615) (lf 14026940557) (lf 14026940557)) (lf 11437512784544503578662) (lf 140202699579551) (lf 3285391)) (node (lf 981886983952621714) (lf 140200551866543) (lf 15638257865) (lf 3391859)) (node (lf 10773132750418740527108) (lf 1925327) (lf 9372026984762097385646) (lf 138548666662936))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 794697) (lf 16980598971)) (node (node (lf 46732801122323) (lf 139652339056726) (lf 46732801122323) (lf 46732801122323)) (lf 1531963) (lf 15772459235) (lf 3522847)) (node (lf 6375858207) (lf 1630403) (lf 1941613) (lf 3441023)) (node (lf 125906229436549) (lf 1695823) (lf 9445818464107210014896) (lf 126454307012636))) (node (node (node (lf 13490135177) (lf 14227767363) (lf 13490135177) (lf 13490135177)) (lf 132504104607917) (lf 14698586269) (lf 14093884496544902398014)) (node (lf 117110136316053) (lf 8389091381) (lf 9003074085041039229092) (lf 3424567)) (node (lf 35736342732817) (lf 125908377247941) (lf 139104396091621) (lf 1695751)) (node (lf 1908903) (lf 132506252353741) (lf 2056437) (lf 126455380754476))) (node (node (node (lf 9961593105864873607174) (lf 123158724870216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388643) (lf 1135026967093543068) (lf 141304358904033)) (node (lf 118208171548823) (lf 69823350956087) (lf 9076870068535266164902) (lf 3391829)) (node (lf 123705863905425) (lf 1044949476249747652) (lf 62129856929895) (lf 94568200896536)) (node (lf 1053944579064430763) (lf 14698602707) (lf 16980549845) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 109963645616186) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 9076798001593970114710) (lf 1144050110474928310)) (node (node (lf 7674638256168252833928) (lf 117661971955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16577454263) (lf 1843297) (lf 3416479)) (node (lf 10805813403) (lf 7084410014100092207262) (lf 16175145161) (lf 3424633)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 62129856716849) (lf 100066027552796))) (node (node (node (lf 1122439) (lf 116561118134336) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 6376087635) (lf 16846250171)) (node (node (lf 46731190509573) (lf 138553498501216) (lf 46731190509573) (lf 46731190509573)) (lf 138001260044443) (lf 15772442787) (lf 3326241)) (node (lf 10671579287) (lf 55530505183301) (lf 68727060930661) (lf 10470088732)) (node (lf 56628540137507) (lf 909391) (lf 9445818463007429755056) (lf 98967589650476))) (node (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 16174686353) (lf 15101239453) (lf 141304358756543)) (node (lf 117110136283269) (lf 4362510365) (lf 9003074085041038983332) (lf 3522881)) (node (lf 87046200935750735069642768) (lf 7822338331541218279556) (lf 139104396091565) (lf 14228185172)) (node (lf 1908873) (lf 123709085524113) (lf 2056439) (lf 100067638165556))) (node (node (node (lf 1695889) (lf 138551887888456) (lf 1695889) (lf 1695889)) (lf 6863008549520194945170) (lf 69825498701911) (lf 141304224686273)) (node (lf 7895918115861830975622) (lf 69823216672815) (lf 7047274597) (lf 3391845)) (node (lf 2617548835) (lf 1044949476249747592) (lf 69826572574767) (lf 105563317338136)) (node (lf 3288703013) (lf 5704818709) (lf 16443416757) (lf 102266795671606)))) (node (node (node (node (lf 11074084997) (lf 117660227125306) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 6510272585) (lf 8389615723)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (lf 1499317) (lf 141302345490641) (lf 3211535)) (node (lf 720662262378037388) (lf 1441187619047604256) (lf 16040960235) (lf 3187075)) (node (lf 11611185285) (lf 1712333) (lf 13577312605488242360368) (lf 13087506460))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 1794203) (lf 208915598884972)) (node (node (lf 117108257235091) (lf 138553901154406) (lf 117108257235091) (lf 117108257235091)) (lf 1126004372998013082) (lf 55531981545509) (lf 3309863)) (node (lf 14966579351) (lf 55531042021381) (lf 62129722466349) (lf 12080701492)) (node (lf 15503515811) (lf 1958095) (lf 1007715) (lf 13087637548))) (node (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (lf 3691405347) (lf 16980287693) (lf 9445881521099734106302)) (node (lf 30238650343447) (lf 8389140509) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 123705863954585) (lf 56630687899719) (lf 130307497500845) (lf 15301640199)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 2056419) (lf 13087703092))) (node (node (node (lf 1695903) (lf 14362992726) (lf 1695903) (lf 1695903)) (lf 3557072917) (lf 69825364418591) (lf 1157564759124213952)) (node (lf 10805780631) (lf 106115691405471) (lf 7584161893) (lf 3391851)) (node (lf 15235113123) (lf 876623) (lf 140203907735787) (lf 10201194520)) (node (lf 97318390292621) (lf 16443416773) (lf 974935) (lf 12214460470))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd34041801709120fc420644a392220d2424c836e836303fc279879f0e6e109420d876d0f4e06c43d884ff0f5a12b42f9834912d2069c26941b188361e9c07f87ab09e61e943cf81b1096623da0d8c7ab084a1db41ea87a508361e9c3cf89e7009e0ddc1bc834b11ee15f446981b109d2072c2da867b0f3616c433a854713e21eca0d8c0bf002215f43d2873709ca11543d984a30a8e1e4c0d8825505ba1e6a0d8c1d9055206c2251c5ad0b62128c12b8245020203ac04148d38afa1e7c39b8017037e13a42ee88d30b5a16c433a867b04961ecc3cd89f185ba1e4a469c79f0e6e14942a2854703021ecc3c988d313d5279e25685f3069213342a188f681ff1eac27987a50f3e1cdc3d784fb09ee1ec43d683d501fe1ea41b4841b06de0d243d340ff8f5613ec3d883d509ee1eb427987a50f3e1cdc4f387a7085a1db40278379068a0d3407f85d30bca0fbc1f88397002e150c4f4c195099d03fe27987ab07aa013c1bc834d068a1e7c3d289e70e6e27c44f485cd0bda17d43d9879501fe120c23740ff87aa104407f84a50cf627ce16c879a93e3176425884af002e0e5c0768483082127a627989e893df091404149ed85520b643ca49e993d2153c2a987b30f260aa44f5c2e30f2927a626781a503421e543c989e905c61eca4f4c7ab07aa19d40e885b693cf17cc1a488f713cb150c4f1c4af099927860e184ec93bb274c3cf8737085e1e84213843108421e9c3b687a907d227743d784f70f5a25a42f9834913bf033420149dd87d213cc3cf873706c618444c280ed13b2005c25a81bf09d92766022834b06e9274e4ec89d30f552626314898893b3276430c49db8a2e16da4ecc9d70f6a17e42fe85ff0c021ebc3d48797090e27643b680f1082210541f483630f4e10ac3d049d9886610b43d087a706c624424ebc5fb0c31274e4e989d588621db24e9c6190bf217f42ff8601084e10bc3d787a90f2e1e9c3d083e901e20d8c20949d189521312329c3690a1e0d92328c51f0b1a08bc11482ba8a370d8c4c285e509d9146628c851b098516e632985b90ca1273e2de85c30c9d273644f86751131272e2c182450b6927260b281671075271e30282f30521271633a895e86130c24041830b82060c2c15e430983be0c224e1c349099927062b9859a924b19b449249bf86c6105a4dec4b1099d26ee371838293730694143430986120aea4dbc2dd0f9526d6155874893670c3c18880829363109c41d49af8cd626b6243860d0cc126ae15187d69353078416049a782ce04024d2c62f0c6a231a4d1c31905791a5634a86e892df0bf44b74995857a0b040998994934308f404149698a2a25a24cfc2d505861eea382c305060e020a37dc7050df5267616c878e93370784105499985aa0b643e9499784ea09cc00b4995844e020a4c9c4ad099926460cb8286931f1574267498d8a9e133a4c5c24b0aae16da4c4c5810cbd261e20d87e8930b0d8c308841292d30d242f98969032a005c4c1c0bf07da100a34bc69712ed26062eb82bc92ff106c3c2497d8be60d2426941bd837a07624bdc41b10711b26300825b0d920a024bcc25b050125de25484f7098d25d62fe894692e7258c00b49718412082c1d6806092df0bfc041496d844204cc041496b87720eec1bb49698be60d2447e84d28487090c04149678e4a1bda4b2c4270fcd258e196832f06e92586180866092bf155c323494386ee0dd41ce835a91fb17cc2f284b11286100a34bc6f70d2e1c544a746d789fe1b5a34cc6990e2e186236bc31f0dae23f430c495d89fe18624adc95b048e092c420495b8f7a09543e84905920a1bda4acc5ed0aba191a4abc1a10a2a07624aac2ab0f79254e155883c92a306743e6494f89ee1862428c851002d25361ea837692970aa43f0494985521fb24a3c4fb0c3125163ab887b0105250e05f801692830fb4053493f869214541ba46f98e321be240ac8150e8a005a49ec66b107524ee154893985561f6a49bc5f10bee228249ac2a50ee124ce306865c926309542da492f82760432382c72b0e0924b6179864e925701bc1c1869f12531c84371492787d20cd420149258c52191a491c3e90825248639487048dfb1c6437e47298e561ca248fc7190e2d2476256850909d1246e09b80a101e92466239864a922f0fa420846cf8e5e1c6436749158aa60944109808f0b6d244e22d844b072d1b2e34d86ca92230fa4206490f82de020a386c70d0b95243606a828692171df4212886c92130a94418490780b2084a353c06f0d2a1a9a364c6c9120b1a5c38a861892070b3c40b41c582f60712480c24f064523fe389861891fb1a6c38e48fb8aa606ac26748f98aa6133a0f9c213041e05e40f948f7888e114c1cb47238e4a1c8a47ac3f30bd523ce39586fa91e3109c43748ef8e561b32476c7170e321b52345c00300de1a1c390869e8d13000c345868891d71a6c36b48e9889a117c1cb48e781b60a42377c7250ddd23960398075062d238e00183830d121c4437248e1872a11ba349c0030d2a1a4a46fc2ab0ef9237639187250e29236e12585ae8d8b1a7438f86c491b30acc10748d782d6057404148d582da0c8a469c1930346005a1c9c393002d23462288465072d15d60dc857509b9233e210842f10d9233621084310f09232e44b84211131232640584fb1019202640484ff1019) (q (ReplayFast.packedGroup 6 0x18dc0f282ba920715fc32f48f18c3a275c46ec8dd0c7d07fe1cf83a90b650246048802e83af0b8c0eb81ff08561f0235bc6370a3e149435b865e90e30b9437bc2cf0f311ade2ee82ba88d70c0433141ff83fe075c21583f7885a1df20ffc1d703fe10ac3fe41ff91e21adc0eb842b120610ac31d83f508d607fc17287a083ff10ac423874d10d20fdc11f824d12de07fa1fbc42b10d2211c48986370e9a07944e4860114be082429785470a96060c43a887109fe1864364871507ee1c9437b84c894bf244c0f286371392083a478c1d714811ade0eb86a28d2b0e0c34a86b68e3f19c42c085ae8d3b1a7403746b18c1a199a351c42b11e11a7634e871f0d61161e2a981a109ad075e17185870d460aac0eb89b1885a1dba0ebc1d7085a0b943b64997885a1dca0ebc24703ae10b439941d787ea18ec12981d7085a2356167877484a710b43c041d7889605b44d8896f11aa12844cb832d065e094c0eb8370932f244c0f2863705720aec08e899714bb067c10449b187ae01344d84a5b8b0a197a52cc0ef0912103a20ac3bd07721292207c40f0bb6105252bc1b3051d284e308836308291a8e3518a5283ff020c08182b903c207fc509811e8d470aac2c342bf8e061a8a15cc2bf0bc60ae252ac52f0c7d20462fd881094a7109c216878688e3109c2384a51887e293c08f805d132d293e21e843f057929362ff86011009292e02c811e946f15642d94a0f84a6283a4d8c09707560164237435b865a0d6a470c30106451c5e28585810b691b361b1840c8b0f1fe42c3871705c61ef441a882f059e204c172879b0d9a109c41d8a3708b6112c31b83968d9b1fe430085870c320b943cd82cf10261c4c39586cd0e2e0b8c3de89b1016a1ddc0278749106a20bc22d844b072e079431b88e1132e01740cf8210946f0b3c4098749106a20bc36482e503061e6c22d844b072e079410889c980ba04744cb82c091c3096c41a882f015202e43cd844b134e0e5c06d81e505220ba415d471981da104238bc60105c61ef441a882f07521c5c41e854b072e0b943cd844b13611c5e1d4852f05c61ef43a4883507ea18ec25d8a4b0a2e158c1ca88e10a3e148c30c84670e2e125c38c8727059e18fc409861d108a106c21688390eee183424389c90cce197418783110942020c1248a3694970ea42978835105e186438b87150e321c9439386f70c7e0b9430d85bf0c3a1e6c2618845066a109c20d842d107620e43bb844b0c1a121c027839706f2147c250865c946f016402444d1834212b4268458789e60b8c3de8749106a20bc213841b085a20ec41c8777009e161c41f84fb09ee21044ad883d07aa06842a985b70b6219bc51b4a0f8b6a16dc1d4851f072d11ae0b2817108d5230621d8439081919962fd88c08b0f18441b188d314920ddc507839709320f5c2c38665082929261d1839f06dd24662b68918948f178432e43158c02202a129c32d065e0dba121c25304850c4e1898315010529161eb84a48ccb03bc04140498092025a331c6650bae198a521c42b0ef92906215883091c30e2c4704a3f8b9a197251ec3bf077216d226bc4d70ba2134251dc2ab0f0d11c620d88a488d711c41c4846a9473036c20847458e8a020a51bc83505c60b3c3de88130aa6082c0ef81e50b2128d606d8473082128ce25684af0b2128c629481ec945f17b40d384ce945b06440f08208945707840c049e18b9a17444f04a298c3a193a342c71f0d0a000a36ec7110db9289e10a859c944b182c2c084e694470eac0304a2185b22112374c6e90705287e21888b8943b099c1434a1b84b60a4a50cc2eb0c11285e2fb84030bd20a1a50ac5e509e1284e06380bd002d28460278374941f0d8c46984e709660e5a345c0df01ba1a2a500c33914011826070860905211b16126823f01051ab611d86c500dd1a6e34d86ac8d3f1a7c0374a0d88621e42505c4a909b523a631488950c56219446888e911452826300861891a318a44688a07885a0aa43c84a0583560a1a501c505099d204630088108dcb1b941c14a018952130a214c4290f21234631487f50c5218bc415862b11a127fe21388b8918317f446049fd8a12133a468c89510ca0b3446887b493f703c44c246e7869e1352347c3830d1e1b9a4fcc05f042527de1a684d293eb079410849e9895a14244f4490f82be243a4f8c4ad0c220d8c28384ec93cf00c4019829293bb02744e9c43f021923de25683490a0e134a07fc79f0e6e274c27989dd0f5603fc3d085030a0213f43d887ad0f5e12b447b842b084610cc3d387a90eda17cc308896913ce005c0ca81bf099e169427449e787d203b424d841092d317cc0d3835309a523de4e980ff0f4213f43d785010f5a12b428187b113ba1eac27987a50f3e1cdc4b483db0856108c21987a70f521db41f4861111ee13a40e089e692d3274c07f87a109fa1ebc28187b113ba1eac27987a50f3e1cdc215842308661e9c3d4876d07d218444b48257048a279e041848901de10424b4c5b511ef15f447b40ff93a6277407f44a38afe06c62a285ac81ff1eac27987a50f3e03fc0d887a906c6184425187b107aa0dbc1bb88d312d20e5c2be84b309cd25a61a187a7085a013c3b648d3890613961f7840c894718441b184f30f4a1e7c39b84ff0f5a12b427681bf0382128c3d3842d0eda013c1bb837507ae) (ReplayFast.packedGroup 6 0x100a490c64b1242166a47dc4b111f52bf607983f11309241e060828687e70fcc13585ea849b09344834afb81a2030439b426384c612ac2e54219843215ea178c25d01be0bc2570c57f0c621972443c3b70766129c2568ae1110d2be639a879d12552bde16482cf0fb52bd6179864c95e710cc4354af18ae21932577c3b1076e166a42cc4ad0a0e133a3afc88310b21d7c4954aed87de17aa4dfc611137d15be2b784da95d709741484ae982a61a42573c4b109a92b9602e802e95c717d445e4ae18bfa136a178c2f105212b7e29c86a895bb224400a800b00261cea3dfc87b0f7d2a56316862b0f02002c54a4adb8c5618b45504aa595aa2a9256ccaa10aaa210256bc5570ac22b4a56ac54f0ab62b4e44680150016004c00b4aa5917622142aa801500162a92568c62b0c5a2a8a567c6010fad2b3617c82f70d3d2a563c0862b0c5a2a52565c0c101a21c92564c66d0cf222e249ec93d10892b1e19883330bd52b1656288450cd22102562c66d0cee2312378c6f106c1048e09181250c9d2b0e1db83b50c950ca6194832b0e190bd631382f50aee1932560c56d09d12afe29c86e4957b0bb43274abb85da2aba55cc5730c06192a55bc5710a62167255ac4a709891efe00587be954320d45504a9180162a42559c55b0a922a8e3f28aa29563147c2c547219002005400580130e412abe3138aaa955b139c276822d0b192aae30185730c992a4e0058a92955311d423c892a942b285420b4aa78f8a1f442aa8a9b80162a6a552c0130dfd2a8e00a801300161c3a550c0150026002c38846cf8d9e193254fc40f082200f41f783f1002a0cc254ec47306ba103a54dc013002a1b7a54cc36309ce2a5e2f2840c952b005400987249527005400988149523005400987028f7f00543df4a8f951a1e4c1628798951b0b1c16d87ba951718141474a898c1616142734a8780b20822542c585096614b2541c1e114d60052540c2751226004a53fc88108621e02519ca33110129f6434842f110129ee2e782bc94f31c94212870a94ef201c218877294eb1d44218872494a3233445284250f0d28ce210887e941f1ff421987729217242c21184330f0921be4dd8787086621ba4ddc431130310bc3be4941881e1044308836690cb17cc25785ea90c709d413983908ff718e43fd82bc90bf09b41868635057508fe11f824d10a921762ee898090b717cc26a485784ea2502075c27507da03ac08480a690ab25bc0418103057120be21f8639105e214613982c0909b173c2f084029097096c148484784b60a3a417c63907221fec13a82c089d713ac2ec84ee8ff7042c1c847df90f607840f2800b0f7f004c39b479f83be078436880828ef7009c0304757906a0794005883503c207940098710802f1d9400b47518eba1e7a39dc7690ef51c9639987248e431d0c39047118e921c42387c73f0e1d1cde3ab88508e171d6c38547098ec61c22381c7370e051bfe3b086fe8de71dac37946df8e761b7a36cc74d0db1194e1dd86528e9717c44c843978ea60e5a363c7510d8d0cbe01e832e838b00ec0e2436987760da21b2c3bb06c90d9e1dd83668da31d4c368403587660c9c01a43978e960e5a00ac015072d002e00583968027004c1cb401790be005a3cfc857002d1dee43180168e4b1dec00b47218ff6005a388c82f002d1c3e3ef80168e17215400b470990ba005a381c79f002d1bfe42d80168de7219400b46df8f7e005a36cc847002d1b4642680168d8f212c00b43918722005a197c32f002d0cc61988016870f0e1c00b432d865a005a199c333002d1b0e36886c680df1bcc03740038de6000a346c7030d191af638886bc8d5f1c4436f46a98e4226ea343c7210d0d04c636c81308d4b1b6436145cb8e4a172a28ec7250a39026639280988d431c2c38445cb8e1e172a28ec6ff0a3904c6357813081331aa404c406f8d4a01ba348c6a100dd000e34880028d1b1a3400149f5872229424b1ca3d141d1a2e018868a861309b4184457b876e15ea328c3bf0ca123f619988fc9287258c4a1451b8c22146a4a7c5fd129d15d6303857489a3142426849d18a9a27d2251c6690945271e27b89d08ca70cbc329499184d22642240c25d138d06ee01981ba86c30ed42404341864a0d0201ac03506c10f261d883c881d300c407448fb8bea23ea494c3bf146523de1868928919717cc47b4357865a0d5a028c03700a10f7e1dc83de87bb0ee41ee43e187720f8207bc03901ed03d601c80f481f300e407c41c5844a07122c5c3bf0b1511c623888ca89270ef42494355865a0d521acc32d06b116361df858c8b1f0efc2c744b9866612e224ac3bd092912461de849086d30cbc1b44365865e0d922c8c3bf0b210d9e1978366946308a451849dd8236277248dc039123529ce33988e094e315cc25484dc94df18441b184e694230d8c50842bf857e01ba494c60f0c6a199a118c1c104610e0e1c189290de11a1e343800292db078c1054093812625b24d0c24913411cae25881808e1b1cac386424184a209040414a6d83c20aea535c63705751c060f181808dc70924041457b870615ec37187210e01297e394871283af075c1508a5e94d3106c216878494cf0ea41d5820e94cb00e401d876b0c1e0a6a531c42d0eed297e2168a5f0eed2986078840e8e8b206c3a24a5f8546075a4e4c26d1227))) (q (ReplayFast.packedGroup 6 0x10345194bd390f62f2e1c6838f070a0b6416f87e5121a2a4250ac61114292f26448881b17922f2c41a4bd191122f3e286856a97972f2c5e6c2a50fc92f2e167889097930b2440d4bc588ca114400a49a9884e21ea428c42d10f516f627d85fd120a2e2a14ac22f0b1d081e14a81e1040e06441d48210852b003c00489a903c2081c00a8bc510a10a3614a85bd05192f1e0eb8836934307841038bc704e6268408182c107522d822ddc5c70b760a3a51aca350c9d2f1e0f0820703220842541c2d90ff1081e00780091352017c1038a82945706fc51546e383c2003c00489a90dc62a0c15c805f178b040c4d0c00f134228b25e1c20f041214bc0c184c48dcf06642af86e68dc7003c5e18221178a04e43714bc583c2003c00489a910a2118400a4bc18a962f02103c1e1001e00244d4827300be016400a896f136612dc428863702720c2418c822b045e081c2964bc383c2003c00489a904e606445168a8700be005425b8851045604e40414bc18abe00525dfc3a90c8d2ef61798a8a9353041c31c886313512eee28a835697730bf415c43a18b6a0e842d74bb783d221425dac25506452ece02e821297630bf40f382ba920718c448148518c6e21425d7c543099d2eb60ef8208975718e408382bc94d714945354ba98a8a191a38cc3f10e312e9e2a8854315b91a7634e8156945709cc25a819114552c1e5838b60961f18145874ac183662b025c8c5590a8e2b725b2c1e50a8e15f42964477864e11da268c24b09a11fee00687fa946f12dc51b456b87760efc27545658aca0e2c2b54337864a0cda59bc3b7166d11de1da847696a317b45c844d18a0a1342342c3250d092be63d18af8950709cc5414b478a122d92500c559168d25b62a5896c8ff718e43fd49e38be6278a27cc4f9140104de09b896a940712b45014b178bda2c5a51bc273146d241e1358906954f2b545534b4b8a162d2a57dc54f16a12b5e06a8afa959703245654ad58a9a2b5a564c54915a924f6564893c950b18c45424a8989662a2254dc7c515352a4e40d8a9281d702fc0754b618c6e2d8259ec26716791dee1d3877a8ca700f43294369807a0da21b3c03d06cd25b60cc896c9737175c2ec8227045e14b2349c89500162e6a2b7c3e507ce1a4c37086e9006a15ba5d2c1df05752e8e0f282c097430d242014b9f8a9a191a5cec24b0b612e6e44a801500261bca5b9c057000e007c0fe82bd012e045c08647fb821609d40088007072a1fec5b982c0973317642e684ce972f070c3098b1c972b14bc59940f381e60fc4208447788ee11d45864b938a2a13324f1c3490a2a278a5c8c35309aa12bc226845f00152c762848b1c971f15243234365807a0d925c6c5e908192e2e0c4853b09e90cee25a81bf09d10cde19b833b11c52e263c7877105b21dda5c3c61d0c952e1602a811e8df71bec2cd4b838326068c1984857820a215a5c0c40307460d625bfcb7f0fe60b2c3e94b7f859e0b443db40f7814203da5bec62f04ce0af24c6c1a513192dee1d2835a96f320dc11b87c696ef0d8c1ba472d8e5a1c8c31f4b7585e62aba5b9c22703d92dc629281ec89eb12a427a84c494e3180c5384b6f84d61c425b6c3bf077a19725b5c51f0b2104de1c283b9077600841b740f7826e03da010c02106b509be137832e96d302e4058878296cf0b9416b884296cb12b40d38195065e13b2548c7a515212d8e33b893089df1844287836309dd2d86317863915b908ae113822b03012d7e2ae892495db18cc3068aec948f0eec1de83bf0c1a291c20b4277802a09da5aec0130016036213bc01300160e5c13b8ac6921b17dc4864b198b8a130a36dc6db10422c64218877496b7182c5ad46db8db60b9441446db85ae204c33c8b190eea10b436d881c96330b5c15588128db70b8458c87ba8d0b1a1436d834096b71624182865e96b3109440f4b578c2224425aac2a30ee92d4e306840c931319a43058988931719d44c54689830e1a225a8c505169f12b45a6c5ed0999056e0b4815a969715f42598a6e969315f425984e8968f092c4fc415b82b6020a031c11f0756018a268c4ad0aa6068426884cf0426009c2f983a706ad2d1615287d8963317bc58c49c38be6270a5a1c5170b69014603a8050968304fc07a4b3f890e103420785e107e203d409e8660967b09a413588148d9f181427684e7036615b436788468bb7176c2014b3b89862ce62df863e966f15dc2b8892a966b13d43018573141529c627a8a7096670cd42614b3187460d5a597c413081a04fc04d80f4964b2aac2df84da957f2c9426645318a622afa554c573155616e43118aa8965b036c2074b2b896617aa594c6250c952c9e1a589de844716dc2d682230b212c960168356964714ec2ce46fb8df6136a58ccb230a9a2c62591c6470c562c6640d844d16312c861d184d6963f06640d68392963b12b42764b1b81b611cc4a04b1988be2a4a58bc51313190ca6477832913ce0a4c147868d02561aac0744b1585b20b243ec417b844a05ea589c18d05012c464f7873b14db09cc53649ef84ea041415e417b82f607b212bc25713dd2c3e12d82ef05212c3601a86af0dc92c2e29c853111c52c261ea8378960f0e8c4264a3783d206021e9c25f04c21a1a128c25107a628da582c5f7019e2872581c5f306922bfc2694b01890e244257fc5d10bca) (q (ReplayFast.packedGroup 6 0x12ac30884f10366070c1948800882f0ce4434804f06e1105607a889102fa164c4ac845d0d010e3e0c782c3106907362028a32831f0aac3c080f5112229fc2168b6281eb0e3c44a80f5106a0eec58b8673039a25ac0c789a8871f03d441a82ab0f0221443c0838f082a10cc434441587760ee428a8904871f05f4442853709fe23c2142c91f13ad063e20280f5082a20d208cc0030d72063a07ac6d102fa164c1c783850c76158c18d807f05920b6416e82df10361f943e287a504ce06745e5887b00ee17342e98285053e0aa43c0811901ea105c5e64119877601fc1de8105014e103407c4077833a099c3a9807f00ee241c14380d10f3e2f4408c82108da30b2440d831b0ea601fc03b82d905ba0b7c3f287c50f4a069413386f9018203443cf86d117a212c408c8181039608225e7c4ff14112f3620e887e979313ec4eb4a7d94fa21fa5cec33d0985281620d887a8df317d450243738f020eec1de8373084a246c37c4a1587760ef41df8a1496af0fa40678402962f28cc3068b5694fb0eec1de8a60944b066c0d783ed066122360d28b1682fb2f2453f8a7d11220efc1dc817d111a28942d6867b106a2e745e64bc994fa22445128bc9077e0ee40be888d0b5a19ec41a85b104962f3616e87c4979328945f14b5791020eec1de8b56973b2234512817d07720efc5ce4b579466109c488887a94fb289444683bf077205f45f085ac944b2d5c512889114fa22341c6838f070a117454882d705b60b1c3f287c5152617c431789c4977b067450e4bb384ce020403f838f05760af40f689dd02f20a1a102c20514fd28965ab8a2505b21f9253eca7d11192dee2fa81ab14392896512888c96db2a5c2784a258a2e289253ec51714f92d5e0be888d07720efc41a851704aa16cc33d8a7c967f067c5d94b3d833e008c1094a8b87760efc2ef85d709e1291e12e8bbc882f0eec1de85cd0ba6105a51ec3bb077a2d5a1b9c3bb077a10942168372840b0eec1de820485330eec1de83bf0bf217ec2fe86010bfe2254444880110fe198c5b68a470bbe0a6427849a990fe25c63068b3e92d70ef41df896a882b109451981cd0f0108165308a32839b05c420a417d911a08141c68ad51722073451e88010aa622145e788890bfa092c29783b9077e15ac0c1817d0b6a145c4348971106a0aac4d44971911a092c1df83b90b6a0e341c7838505922f6c549417d82fa2234102824b030608240e6838d15aa2e4403b838f070a16ac0ec801d12e22dec3f282a5106a0b245498b3d17a2041408c86d1143a17440c04a3d979a0b645e941cd911a073451e496b8606198a1b9c87f10f6185448841cd911a08142a9838d15aa2e440be85ab16f61f941b987151516221430c850110d207344b54b7b911a16ac102838d15aa2e445ef867b17912a2e2fe860115150dce4b385ab0aa6092c1b9881b05920a9441a4373833a0e3403f807704120dcc4b88007021a0a945e8437384ce0674442852f07760ee4486805d10f62dec1528bd1020a1b440df81cd11120dcc27c886897a3099c040807f05820ae431a829f06312f2616c8834840b22343e2820517a220d45e482d50fc92f8e5ec8a7c9793223410285ab179222445f0c67517bf29f453f8bd9809e25aa5e4c5ab071e0e1431d856917922896512886897930eec1dc896b009e1e042168bc897a319ec440843105561e02545c88903862002102c205111a28f60e781cb147911ae12d82ef151508163e28205112211ac15282e30fc92f2643d890586920dba102c88d179e22240be838d071e2a94102881b120a2f225e6c29f0fc92db63078b6c97930b1441a490590360b2c5e642058a5e08122b5c4f70ad5081631784a90bfa13dc48287e504ce0b045e4818304092f262f8807f13ba0a1a482c189040b241426242018c920c620bec88d071a02041c7820115aa2a9c55281ef03da05ec0be817904092d8e22a887a8df3103c43f420597a214bc10284f30a2e21a437c87e5144b0aa44d4c4330f011be62fe81890ad724144e3420587720efc5b180110c5e14bc040807f0bfa13dc30c871512ce271c0c487e50be20a1c14f82a90f0203d410282bd063219a4523842510fd08162a7838d00fe043406a813684032234040838f070a224410087c503da15a40bc817f040a11ae16e8834840b08142898255147908162d5867b110229f44be89a8840315ac44688910a5e08042a98885095211ac51e82050ce219ec44a861d09ee1be4393863e8df30eec1dc86f909860cd41b78a7c840b22441028bc9106a2f645124bdd84ce17dc5ee4a258aa604da235c891111a154c4428205179215ac2978a25100211ac5ed883497bb0a1c06280d70da12f6e30384f3111a145c43486190e2a259c27c887b17b30b645e582670fc911ae29782050aa616ac51288010c0e13cc23588950c3a237430c446b877a0efc2354bd784c203741494a25877a0efc13688f7112a28945e9c2a110692896442860309e6145c43486190e2a259c27c8bd28ad722344448bd7110a289428681c30ad52f5e1c785530a0a05ec2b54a25900218044488889111a14bc1dd838f077a0e1425d8569040214345128727123e1864280813710d225ac0278781084a2d5c43f4a258a1a0efc1dc85b5144a22545eac61d0c7d04de43d842b026e21a2512c3bb077a182c3378a250bca) (ReplayFast.packedGroup 6 0x26961a981ad10b5236e28688da934718cc246865c9343031c572498f8bda06844c7499d80261c924cac34d07e20cc24b8c163010525be0058013002a1bfa4b5c1e515090e3e1c78a44926716b404ac0950b5d1a5634a81568097012c041487f933a1dda14dc48d0cc103de07b85fd0c020a6c150880a8537180407b8933053619cc07d896b054221fc507496b85422932499c0f705422042329c6290cd61972278c4f10ca613a23d2c43310ed19962168af28653143c1b18a9709d90c56216889681ef03dc19485fd06290ca62fd80f70cca0ca414d85f905121e942fe883f06a20b0c3358825061a26b207bc0f71266180414c493381ee0a6c30087f9120b0b5c1b9c45d0f2d03de14d85fb01f617e41448933039a1e9407b83d1061a09b4532837287a309e41e88af705b2204a1e8c90510850dce102845711f2121c33385850b120dcc1e882d903ad0f4613d820510860b0c414826d16220c2415e805d00820924083809707a22b7207bc5ff10720b6407b493385120a6c2fd80fb0bf218ec49987a50cd603dc4d6830d08ba214642882d705861e62499c497108a1c1616b870485370a6c218890f885a22623d2c2790bbe173c2f086290c6a1e944218af710252416161882891f320dc47bc2d9114120561618814915320dc448c2c31039214640982cd0f3503de2ff80f710711d4e06d8a9c8cb3152426a43298bfa17fc454429b8bfa214430080fb14ee0a6c44880fb026f17e443781c307d204dc57e83630a1e13bc3a9840d09da2a2424686590bce12d456383290015235e218883a84df1424256896904de17aa07bc5ff0bfa17e452688a9115a070c07b48b988be2152137c1c304de2c7244ac3f500fe020214dc0fb14a103de31482c3103e0c3413682bd01ee0a6a448c5fb143d22262268692910b0fc42f5426f84e209ba440c415080521fe1b1897090f70b343d948698016004c00a870a90ab004c00580150ea1214621888b290930d4c1a78397106b004c00a832c9037004c00a800b0e11200625885ea8fcb0d3c2af84d68f3f18d43cf47c5802a1b623d2c2d905860a6441489a50f3f09b42f547819082151456c4753807200f4209474f913211743d34705917211743da46e38a9a1b4622887be8d8b12b40d084d28d73160427446b188be2a822e4c3530e0517165a0840c8adf068425688f880ef01dc5e2420780ee081a121c0770485131e03b8bc0888701dc4d0441d80ee1b8a20bc07716a1105603b8b5c84ef01dc13b415b80ee056a12bc07704ad002e03b800a802701dc00943e380ee2a021dfc0770d890ef603b8a9e847f01dc11f43bb80ee215200ac0770029024e03b8092862701dc18943b980ee26ca1d7c0770e09090603b8240871f01dc487438d80ee2652184c07706110e1603b896e810701dc041437380ee235a1a8c8bf05b220fa194c047068e2dda14cca83101d09fe3ea82e3118d09f608f843f021d09ee4cc884305c61ef2129c55f035a0d4426b420596ce27cc3d941cd9442231a0c7c077149e004c0058397158d05f6231807f03ca1e4a09bc50f06c6278207ac4430bd502ee259863716c9020645087b308c2113c56e407f88c6113422f8a9080ef01dc07a8891053217ec3008895100219ac102407780fe21ec129807f10f601dc215886880ef01fc43d807702fa2f6428a8885179e200420d8a7c80ff03d4448845502fa01dc1dd83bd039a21fc4888a3d0c1a22245e4889480ef063c05d87e500ee206c13e887b106a1c4c39488ef01ea22440be807f11a209ec55d829f11122004545825d14ad01fe05d87e5031e01dc40d827d10f620d4389872911de05f4040807f053e0aa440083170f021074175825d10fe0a44147813701b606cc44a8a151576222203bc71d11d609f443d80f5112217c441a808100fe0ef41c283bf16c2099c13f87c5033a01dc14f82a9143a190c3c089dd083a0af443f8933063109fe0be823704fd01de07a88910be20e145b0864704ce0e34040807f033a01dc14f8a1d08d2277433589a284ff03d4448838516c217c40fa8bb305d20c7c16d87a508ba22040aa82a90f0109f607a889108c61e9441a827d058e206a13ec0f51122118c3d2883504fa0b6c3e2427d81ea22442f8807f033a28745ee89dd03c22f4205dc18f106a03d444880bb08c60b5c3d2427b81ea2244314862f112a0bb440d40bb831e20d407a8385071e206c5b08a0510fe02ec1748137112a0bbc400826d05460dcc15e4137877a0efc35840bb831e20d416a87c501ea0e141c7881b16c2224416b87a50176221420a845d162d02ee502887b0e2a259c377871d0d9605f4424874f075e13fc05d813707f217242e283e507ce0a0458984c3030e2c2a09bc87b140a02ec0be84ff10fe0e3c40d871311e623bc42483af077a0efc19c833d067e21a409b827b097e061c13e870d04fe2224194880111ee22543118625161a2cd2194c71311de0eec1de8b2d052109fe1df84ef0366070c423880084fb21a443f88f311de05f4424874f075e0ef41df83e30ade222427789bf0366070c06d828d100104de43d833910d205f425d871d0d961c4c39483bd077e25e414088010b8623dc44a8aab1112143c09b40bb87760ee405a80bb015e09fc13e878106520cd420b432982fa13fc43f871512ce1c4c1dd83bf12ee131c44484a70b7e)))) (q (q (ReplayFast.packedGroup 6 0x2a4416d8a9a982b06a450e4ae9828e2ba225fc4bf07f10cae192832b0985304e31c89ee9823112c22d8b2d965a18dc0094a998c222a6258ccb1907f12c8e11b8b22981f01940ab494d8a2e2532193c3270656136a606c41b1159302e0278517161130261eb8082980f06740c981a30dbd301616d87aa94a7192418d817d14a5300e0a9869e976f046c5db4ac191de1ca45238ac10c9926f60cd89bc98030a7c4074bff804e0d5a5fec5530b6d2fee1038aca83ff299c1d581ff045207ca5fcc3a904252fde13586de97eb153c28985b089bb18e408388630579086e10d84dc97e715845504bf187ce1c32272c4e515f52f8631782070eba215459689d100ba0e4a5e2c54d03ca082a572c4af099d287e31284750c9d10762188a1e82fb05f4572817d083a0732592c427114510760be841d15cb0aa43fa4a258692285c512840293ff033447e441d82fa27fc20e88a293ff05f44ff4a97809e0d1c017441d908a0b5c23187b482fb05f420e883b116e0b64238441d82fa10742384a7f8ae623cc3948b24944706440df81d8883b05f420e883b05ae1a8e23187aa883b05f420e847185521faa20ec17d107610741618820883b05f420e883b08e2196616b87aa88e305f441d82a308e20b543e54471809e2f141038a970ea2067c02e89d1005e0d1c53f441d82fa1a8c44c4299895e19620bec2a9054605f43fc82990fb6288c2108be1107210741798813085e20c413d8205009e11c40cf834b15c9107641c83e91086187451e841d0ba217342f98a35107a1c4c30c84f309ee20fc1b186ce883b20e41f48a3d164e09ec102841d07a12a7e2848a9e94470a8c0be829908c617bc226845f14452fbe2a681e513a2082c1248060947b10bc4184a23954218ac3cd82e110a21ef43ab854d0c8e1a04125820b041e06440cf806117de1c420bec2a902fa288c58682d9084222b2511c29902fa288c3f982df0f2a032c58a887f147a081c3878043033e0174017834b17b310bc3f04a23853205f416c820504f60f440658207147a1cec021819f00ba00bc1a5842f10ed05f6151829902fa0aa42f7873f08c61e5452682db0f6e113422f8aa30a9a07941c786810496083c1058191033e0e4c03080eb17b20f8a4c6c50d1319107e402841f0ff905f614c82a305ae0b5423185ef0f262144226845f02fa01fc2a6838f0d02092c105820f0322067c511870317df01d4039831907c50a6614c8427106e2fb645082d917d70aa43f344719782081c38842998552109c41b87e705ae109c3f387a71152109c3f3842f10d611c441b8bc117d6013c31d84430e6e0a640cf805d005e27441a386d097d70b543e3498d895a2632505c4f714152fa6027810097cf0edc1da85b897cb010c0cf81d897c70aa43eb4bad847a2eb25f0c0cb04092d0605f8b40946b23bc3948a3510952f7e25b8bda96372c6c327441d978210743884bdd8c5e17a41f583ed02fa2f3615d8bcd05812f6e1398afc934326141b189a097b301d418c4bd3889a21225e8c34d09ad2cde2dc864f0c4a2cda5e6c13902192f2e077840e91eb09d447a4bc98a8a1efa5e2c62f017a09d408289ef058207940ef8b81023e017c2288012965b09d40828ba3002506b6228846500ba06b44e8800a93370d745964197832e266a12cc5dd04b128e639488ef1789096612c85e914720a425e2c3631426268606d89a096db06a414349a18c220a3414881b30b86273c32684730ada2db2022c04513412e362ee8b8c978302f451e48b9889a22e25d9c03100660a321acc02706b128f613a80ed14792e8613a8a3c970304cc18c4b778c36193234ec0870d392d9e2ae838e8fef0bbc17687f696cb0ce44bb4a3d87e228f25b1cb81005a100a5aec19f0de526861a681ad13412d462108838968303343884b17884e20da588c04f127d2c3621087e894fb12cc53e46b1889a1ac253bc10314ed29361638a4c96170d24288836e95fb18bc2f785ea95e717cc5d04ad980fe1e9a54fc5ed09a52a763f482d70f512a5e06380bd0ea12a2e0c981a30e212a0e0c981a30e6d25c60ac89709503189c55e4a7f88a2215253ec1e50a5929de0ac811e94cb1144502435f86be1e82025c0370095292e00681051496020a52dc5551545295e2a78511099d293642887d894670b5c3c94a0384fa04e408f44e5874613924efc05d0e6d26b6065829890ff26643f982dd0f6d20564cf87d9058a1eda405c8150e1d194e58a83d10fe5139657d854f06ae00b4501438f8c5e191a194c0bd018e1cea14cc0bd018e1cda09bc0c501ae2b1a078c48701e210442f0840f007a19ac32989ad045e0e3c18940f7826e17f4300880b01ee0a8c3c541378c0203dc19487730556180419485f913be293407b877309ca1ff443f83290c0204dc22a829890ff10ac401432985460a8407b887f01ee17e40e181371466277c24383290efa1154527c42b0f0528f608280a6946717fc07b82a30f0904de30081370bf2277c52680f70ee613943fe842f100d13961b1804f0a1e28445448377073a1c8424684e4944310bc4354137854603dc09b8a1f94a61e0a09bc0f713be17fc09b8784942b117c4cec00b002a2672507c6310c660052502c465001526fe2f989be93c3152c42d49df8bf603dc3c882a3102126fe1a989de853718cc14d49b38c62296a4d4c63513dd) (q (ReplayFast.packedGroup 6 0x6845e28a90800306cc07f871512ce1c4c39487350f46000409680e70c9e16e43d485bf0ada15cc2ca87af098613bc19c87a080031ca400040658246294c2c98443061201a407f871311de049c0a287930e361a8439488f30f3a1e8c24b831f0226021c3d783270f5a2adc032849701fe1c6c350871311e61ca404387af11de044c39a862f024a1a74297859f0ada11642248a7d1521051616a812985521e52093ca530b26110c0348c1c800301bc35382bf0d7e1bd435586950376000420d80e880cb01942bb81570c9a1674359862515bd04964eb87130e3623bc35081130d3a1682091ca530b26110c60f806906e5048642887948227048409185c3052101a603480ad858e2934154877480d3164c18484430c9201a436986d511de1ca448f841b0c3210ac27d84ff015a044c16b87710e7e1fb43f487e10fde27c44d08a11037e2652089c4ff09f613cc215862f0b26099c2f882a914d21df43c58789034a12b442c865114dd02b660f8593015902de39488ef0252049c4e7829080d30b5c03440ad90121dca034c59308860b6c034872f123e186427d84ff024a1e2c3c483270edd01a660f859306122664034831f029e044a034c2db0b26110c5298233046a263c092806913ae1c4c38a88ef12ce0c9412f80ad016e0aa43eb87dd028a273c32785b9051e16fc2ca84c502ee04620a2c12d028a0a4429c833d0b8e130a12fca530b26110c16d8233064a263c088825e864b0aa44e487b684bf164c22181250836275c38a89670dde1c4c4778235161e0aa43eb87dd153a05144e785b9051e15b42b981b308561fbc27787e0828b2f9c23e812d05220a342e1825f0c9a2aac2b886ba8227266416d8c1f14a6125c2c9830908860c7c0898145024a275c20d833f0e2a1c6c2bb86ef0d420c9219fc9d708361c5438d86ef0d420c942b9833f05521edc3f783270fd90cfe4eb871b0d421c544b386ef0e2623bc20d8be7161e2f8c1548bb30fba1a7c3538b370dea1bb419f432597ce16e4326859d0b3e1704311862507360fe41b0832507050cfe4b386ef161e0d841c083e50c4a10ac1fc83c9067e16841e984bd0b9526662c984430ee217c416d876f0222294c0ce8a1d13322c664e88023174d2c3e19e85391631049615481250f6d263e2c98443046e08d411c8a5317c60aa43db81250fba2f9c24b89d70e261c54477896717661a9c37a86950fde0c9c3f6898f0c9e16e459b85bf0b2a2e724c7c473092e275c3898be711de2ecc35386f50d2a1fbc4c7847b0fd228e452c498f97ce1a9c37a8c288d2b23bc2b98c3715550c9e284898e824b13cc27d84ff161d021e5f385731556167c2ce83270b72188c312839b010e049434a4c1f8546164c2218a53146f28dc60ec45d0ed92dce1c48b7296fb17b45be4bef8be22fba604c5f1183909be2f9826e9423143c5084a4d86362932373c5f30dcd2d7e2f68b5e946b03dc51a4b7380e62dca51cc60514711a761d8869c96fb2d9c5be4bef8cea30825d3c38b17dd29fe3018a7e84df184c13740f18c1e03c22b5c5fd0ad529160b78a44953f12b454f498d8bda2632185c26d0615295e2f68a56949b0444526456f8a0a15ba3cfc60f0f3d1b1628486c48dcf12c4373484b81ee212a423c0f7108d2d9e2f68b6681e71854079441d892e10724dec5f51379194e18d86529173115445c42998bda0a624d1c60d134526ce30589b29723155c5c84b558a9e2e9a1acc3a706b12c3e3f687ef131f12b44c74a5988561f824e4c7ed034211642248bc515450c262218a5305de29641b982ed16aa296422182e9185a0b54151826d0c5e1db43b789ef175629b44e48725133a00140cf8561061209244fc4a5985de28dc3b988c985520b5c3eb48098e86294c30c841b09e6140c40488c9100a29643fe4a3785ae30b24ccc459183d110e2168409946e230c529831b0f1e30d461c87f3133208141e884430546203c20488bf181a0ca40b38c0917821c4c39d88ef00862c3c06d810098131da430c8bcf09e6140c45e887714b3013c4f8836306ee070452c8c08987328dc4cdc2a90f1d10262b984fb0c321c4c477872914fe19342dc85c308e60a44204899b115930de2dc8a7f0b861894148840906c130d63c782ef0546203a51bca37186a0b643f84c35946e30c61548c3090eb10ac43a4c31885a1e3251bc2d9146d30a620d8360946f10b451b415382a608e418f4a37985228dc6188c3386360aa43294c3185ba294c16f8c3109e613fc28182a90e7e1e543db87ed0fc2081c0278045182225ca618ca5305be187430c87130e2a1ca43918aab0c9a0b742b682a90f2a1edc3f7844b08b618fc551852f0c6e29f251bca3715970b243ba4a3785be1db43b88267186213cc27d84ff0a061e2c3c4877d095a17d40d28859050e134c5658345037e28ac51b856698630b7c3b6877105ba1dbc1038acb16f61e24617c53711e130a61778c29185b0a8c615c29f0ee130a65f18772984f106c4554c258a8218fa611c55f0a962a8a601c557071d266e4778a7f13360a4235dc6a90d7606ea0a3c1471805305e2ad8a9a96fb18bc22e8c168f8b004c00587c48fef18ac3168a908e430ba43fb862f04ce2df415d8647177e10fc2928720984318bc3238bbf0a8a307e224899c983b271460dc459152930662248a90982f191c5df85490892) (ReplayFast.packedGroup 6 0x187c29a863e8dbb1b743754a5187b216d251cc2070edd28de161877490df21bc11a8a370f1e0b7c22b876c946f08d422a886f90de08d43248a510c220fa41b18985122204fc519c439092528662108784846b08d43c14a158b9e175417e8ba493ff113450a49cf87061db24e4c1e5047e083a4e2c15b03be2ee24ccc1e90575235e29d856a90a310c43bb402990a200a43bb89990fb609ec22a88d6805326643ed8029017e032c388879b03220b843de46b98a1a182c35c41f18bbe12bc0f881ed044e0af24dec0f712b921464cc87db00520644388809d013e030c10288510c5e0b04226845f0ead269e04e809f08f5268631b8bcc933303145454995884a20e24c7c5f7018a28724c5c51317f9043e317862d021d1bfe38484f70dfd257e218878a929718c4595412d825a212a4a4c425115924be12e8a18921b10943d44907885a228416e87c6920b109444b48c9871e113456a46e388ca1b8c32348558a962b92344c53711350636230844f10a903460c686888183034406086f291770b0c413487390b228cc3db485985b60b543ca485383aa26f240bc4c709a920361248a869013098408c475995aa2a9c2a287d08e4319a44af40418082067c01746ed917e17c43f7406580ca2b8c3f946cd8ba6173436646d587b2276a369cac9154a151445d46bb82660c5a35ac3a30ab62d3a359c19f13a11a7629d8ab50bd5062e0c584c48b1714a4114858a872f0e5c00980688d2b1ecc22d88b68d1f18a431a882889f321f427c468b888a24ba2e0c19d120d15ee0688b6c8a33067414344f990a61d64495417b8a5205ea26fcac30c3a223a240c6750c5e191c5df845d0d39064e0c9828688ff18dc240447b8c6e2e8a235c2df08fd0e9e1d38bfe88132afc267435b840e1c22184c2a90fc508d609282190c121e340a785ed0a9e19d460d8646829f0c6c3c78b89029e0b7c16e82c90eda1dbc5fd87748433182410c82350f4e117410c8bed0f0508d610c878305ae2faa10cc609043208d43d6830908ba22f2184c78905b2252211ac125043222ec3c4860905b61f3411a88bd06120b5c3f643098be2271422c84490c5625ba11ac2e512910866304821908ba182410c8235024a170436a840908d60aa418482c30f261e6412584590da610ac0cf86bb06b6302a235c45d0f61102616a82a9061311743ca42358432170436a81250c120b5c16d823505521edc21587e107aa0c22194c7ef06c61fa211ac2a90fe1086623d85c10daa17ec30484090af608643d9868b0e261c544778967046a1f4c125832910ee137c45f850d05521fcc329846b040e06cc6088be50e750ca63e987b30552013c3f986531096081c06d8329134d137e27c8b650a5e060c109805d0552194c1038c110e7508d60fa82a910fd08662fd8409043213dc16c82dd18660aa43ca87b70fde112c22d80bb1545086616c82c905ba18742fd8409092e186438987150e52259c3918a290c9a309423984df085608d428b804f18662c2419a851905521f743ca87b70fde0864225845b147202ec43444df8bf6186438a89670e2623cc16c82dd095210ac4a58517009e2534584835d066a137c4bb81b303060764154824b0f6d1a2e30c84f70a0222fc43b841b009e1acc456457b85be0aa423fc2d70fe511ee2e086950daa1824464879708ba1a2a11ac7a1102e1f044398207182202ec11a86d884331c4c3948be70e3a23ac092847b08fe1a3c10c857b0d6a303c18f46d58c121b5460e86090dda0b5c3b846ed824a1e3436a8bef18122a3236ac78f05b217ec16f876d0c3a04943c687710daa1c4c38a87290e460b74326876f0ada092c215877d07aa145c52a85b08dab04943c685fb0c3213dc2808a690f161df43088b4b06c6234c4ce82dd0ede067450046d388b22f1422e8c188d7711743d0469d8a8a306234ac2a30d2a28dc304469585461e3c16c8c2a8b8f003400287248b83171c17785c11005171e2e382ef0c12049434a880d0cea1a7448287d68d670d8c4a6469d85de17c43904695854604942e382ed0c121dd43c68bef0ee21174328c2d70ed9171e2e382ef0ca21a2e40782a905b21f5a328c2a30b8f0c6c2e38b888c1317ec324831b02fa294c3c145cb8546200a2e3c2ef053e1dca2e0c2a30f051656211889683730a3c14881b9036e1a2a295c61515f914962978b92826f0d242f98515034a134c58185d90bbe12c409b44bd8f9e081c5968708897315cc591425988e60962240c525058111f631588b887370974304438384ce24321c0c63910910dce3028ac0867f081c56b8b7a867b1ca447786271636120219ccad714390c961038ad68613145c4c542bf895e2eba12fc3490a2a08e64be89ff160500b6016832c846b112c22d800a830b18e400a417f8186034c392415788c2113c596414f85920b743ba8b7b0edd051606b80c50e49049e0c284ab098904962168000824714ac0bf84b882270a64015828680d3002c00a8ac6800317ec00085930886294c034845d01cf0c6c3b6808785520482000c0690b26110c52980010daa247c22e80fe8003294c2c9844308ba0002032c5ed0be21fb2000c1270b26110c03481450f26000427d84ff0f5e0c9c3d640018246294c2c98443061201a407f871311de049c0a282a90f2a11ac4258793092e01941198239046a00043d684590892))) (q (q (ReplayFast.packedGroup 6 0xadc15a8b730105171624082a50e211206002889d0e4a0c6c1c986490bf605f42e288b30e1e0c6c44e87250bf619240be8737043204942f6801705ae120440548b3800a0c6c44e87250bf619240be8333065a0e441c985f10b8a1cdc10c81250976005c369867509aa2df40d5845d151d227607d889d107e1cea44ec42d0e6e03ec53a845705be1c0a2e2c4971171104e2e28412907f1c942168a7508aa1cda26cc583060a198a1adc4d906b50a5626c829487b313641ec412389b2048a2c5c4d90b15007e469801e8d731ae400f48259296007a40dc4d914f91fbe26c8ab08d9b1b3400f46b58d6a007a1b9c373003d1f3e54c801e86770cec00f47af972e007a193c327003d1e2e54f801e8ed7288c00f44e589ca007a3b4c98d003d1d9648e801e8ec725ac00f476191b6007a2b7c56f003d1d764d9801e8eb7264c00f426f84de007a362c6c5003d1d36508801e89e313c400f47459426007a05dc0bb003d1d0e515801e8e7f27ec00f44ef89de007a399cb1d003d1c7e5a3801e8e2f2d6c00f422389b2088a268c4d1003d1b3e367801e8e1329bc00f46ff955a007a376cb4f003d1b565a5801e8c2f2d2400f46139312007a308cafb003d182e38f801e8b8f2a1400f45919512007a118c231003d163e38b801e8b1327a400f45859196007a2c0c9f1003d15f64c2801e8383070400f44e389c6007a0dfc1bf003d0d8e1b1801e8a37162400f450f8b0a007a286c57d003d12d625a801e8387070c00f450b8c16007a284c611003d141e286801e8a0b142400f44ed8a1e007a275c613003d13a6283801e89cf142c00f41c589b2071226ec4eb003d12f6274801e896713b400f44ad89ce007a1b4c581003d0d9e259801e86a312b400f41fb89b20da2059c4d90b2101ee26c836680f3141400f407189b2185a02fc3010c6a205a01ec247064500ee08b82b8807318bc306866d12c100de0d584af13c1003e2b5801b098500360598b12800b01e401e800f000a00e40068071006e1d44210875b1246103c3068a32806f01c401d876900be180401e8037001e001401c800d00f6171c53c843307d2248c207874d130a1834239801f0ed6187426e86190e261ca455c894d0ec901ee154803b05561cfa038c03b0ed2017c300803d001e001401c800d0e6e106c213842d06a21d6c3ae87330c32103c3898473090e1ca43b58a2905de26d201dc05f0c0201ec03c8071007a003c0028039001a00ec38987290a361cdc20d8427085a1d6c3ae8733081e11cc243876b03f61d1425e89b48a37115403c803d001e001401c800d0ea210843ad8923081e183422684928077017c300807b00f201c401e803b006e003c0028039001a18642798351128a163c3a88421085e1d6c3a6851b06ea0d2437f458f80e201ec03c805f0c0218641a88945007a00ec26e874d09fa140421187630ec21d6c3088b1c89bb13cc01e803706ea0d244a6876109fe1d921a8c4f3007a00ec01b80390836109c215875b0eba1d341bb851b07aa007c27d876480bf1d0c1a8805f0072003c03d807900e200f415185c7085a248c4a244bd801e00140068737085a049410c87650cea2df21a8c7430c2a017e3ad842505461cca00fc05f12be1bb43f7801f06360d42233c6350cbe19842338a3105760ae413a868a88cf0044139868b0579007e37687ef13fa007c22e88b280bf2ad444e86ed0fde007c4598aa5156a017c44e435b845e164202fc01f08aa22ca00fc4310f161bb43f78763097a22fc1a882e5059e0b8c1ad87af104a1f3c0b2820700be047c53b843f020a0efc384801f0752206c0f28a5c803f1d8c1df805f092e1b54107821308ce077c00f839f012e020a25ec92d09790a561ca8bcd0bce14b414a858f057201f44e944bd88621e2c37687ef092e03dc41f817d05aa0b5c16187cf0f5e2094228846509ba12f4359881a93930bec13682ba80bf081c3b1805e86b71bb43f782cf05c60b9441287cf0f5e02f4063835a8dab081c3b1815708c2113c384881b00ba27221ecc3d900ea145c2da8b6b0da9017e02c805d00be0e143848a9d13dd04560ad89c503be0454107495f855620fa11cc349047124b6155895e89bb1f3c3b1805d00b2017c25e83b909b91bb65538ac7117e18bc13c86ed054a20fc133892d089a117c231881b0f5e0b6c3e781e5179a031428c4ac785522b7c3d78ac711661e2c216845711392b7e15282df107d2b261748290958f0aa44af4ac18a22270a553c825154e22cc560892d925a2272560c2a5107e0b2422a88be954f0a9441f8825059222fc213889d08c60b1c3d7492d885a2a9a0fdc6271259014e02981fa957f0f5458548178c1a197a1fec3eb07fa205a55ac42d0f152a9e154878a954b22fc17284570f5d2a7631c8637103527f616b87ae8aa3150c2a8800a898f131c57348178be617941f68817066122062238880901313dc25486010ad61864389871511de259c261801b101206e2469c4ad13f921be07b83ef081a234c246817c852714545e8412b87e203b420940e985260a3c09580e8906b21bc3c5474986960d0c41a473f8e921cfc16c8768951b097c28a8b1112d20654197487b951621c443d4a8b8fe60b4c3ca4a7d8f9a1a5c3e74a0394061ef219ec2f30679294e3138af4940715345f946eb813a0af2099c13314050e0631b83808c3f) (ReplayFast.packedGroup 6 0x114c0c6445b88b6063222cc45903190f2e1e5818c8cdf19bc0c6445788ae06320b3c167031905ae0b5818c88bb11740c6467b8cf6063222ac455031919d633a818c8cd719ac0c646738ce606320b6c16d031919e633c818c8d130ea459041b18a1a06c20bec6690cea05f2078c2390df6219c07887a30eb621e421686888eb717b41a884ed0b0a0d244b4845f089a06543ad80130d8d1e8e419823901e20c9c41d46cd802a004c00586c681e303c40c686cd1066208440c82c70f46109c231887890431bec43380f1031a1b3441984310efe08e40be850b05aa1f0c35c8421084e21f443c83630e9a21bc3a446cd81e20634218868985561dfa078c689055603c2344c77f085a115443c40f1906603c407d845504310d1e2848363096503c637d886711261154314866b10f210b420d877f10fa1a2437d886708aa21e4216877f009e224c33586290472142c276827906c61d3424389af01e221bc2c88943068e291436683b904ed1fae07b8aef0d331a6438347cb884621f237dc43308561dfc43c82ab10661bec16c888e8df720cc23182d70f450ed61da83b707621874490468f91261ca426f44e18a6e12a437d423989c2063411c8525885e219a11cc4e1031a222411c84a91106129c1db83b10be60d24347888b09f625d438d86a10a4a166a347cac10a9e154c44782e30f85138611c84a9110609e4347888b09c214443e544e189c2224c03d8867084621f43068b01085621e2347c4e1112608e42548883076e0ec407b84fb0fd620cc4a3871b0d42167c11b87c305b20b0c447868f0cd625623f5c4e1112608e425488210f860b8c17087ea9043220c1238b5f111e0b9416787a3116620623a8c51509fb108c43344e181ee08e42df8ac30e5e247c2548883128e1d44445423981ee08e444184f70f0e23cc47f423981ee08e444584fb0f0e23cc389894684730edc1d980f70ea21c4c479878709c213f40d988670a2609e411c87cb90421f2c3bf4239831a08e4440c4310efd08e628982ab106622040e882391113109c43c4881809e255c41dc2d50f851d4628980f70ea21dfc41d818d0c32109c27e887904be219a41dc7510efe208641082ab1065208616c82d70fd7223c22e87a28ea31d44219886701f6144c13c87cb8fd6114c3e547eb885a21e23e5c5f306922afc4f281fb07d2115c440478787660edc26d476396f2227a35cc54d0ec519465df854d11110dce179837282fb1ae40c6843102f918262308b6082fb03dc0be865101ee05f43c886090f0e1eae231878e8f0f0b6435c47518862063235cc0f702fa21440c645db8692232a23ec5cd0bb50d4e2f3835314aa216a238c5f701ae3052189c9a711fa215211fc23f041107f60fe823e847b092411e8082831b11c441d847d0626063417287aa879314241b18b2e831b11c441d86b910420a943f583130792081c41d824703ae22640ab8751033e017410481e503191b760d085530a26082c11485ae8d7311c441d847d059e0c4a238c6b90f0e1b7423846b987921ae40ce87eb0dbb0b6418946b98d720c4c216889905b21fac189838305922082108c1e50a96084235cc31305be1eaa1e4c3130f9626dc41d4399896a06fc35c434187320d0436e83c88f971f2c23e48b98a2a27da12fc3490be6013c12f8b11032a069c0fd88db07d202fc20148b789620cca3e5c31305c61f2a452c50b06d2197a351c3510bd504ae1b1812a86270c4c3f582a9116e1e1c216889908c61e1c351883b0f560c4c3f588a50f96067445b842d113217c41638821143a2c6445c48a58d4620ec6028787085a229444c490f89622232351c31308fb0a943f5431388fa1f2c18986a3116d1d6e2a485050eb51a8e17086a2916b15244f148b1832a0a6223ec313116e243c23e88b8900f0bdc2bb8a27108d11f641d847d048e22d431584630f5624cc0f28bc51392060c0d08807116213fc36480b1147524ce23187ab059a208223ec5ef0cee155c23e8646921f0c4c16b87ab114b118c45b465990be048c3cf4313916e243c41d8899085a1e1c16a87cb0586208420d88a50cb2081c228846517822f840cf875084430da4283865f0cba16bc4998141077208841898316921f243c51d4985870a0af24b9c5ed171d25c62b980f714a625ae52f894692c300440f08207179915960fa856492bf0fa428485ea822b0b943f84005800a045211cc00504710ff600283fc929b00144e24749800a1d224a5c00512e10cf6002833c805b00140164945800a2a3209bc005026d01a6002806884bf001412f4941800a2892496c00513e924760028b8282b700140ad48fd800a2c7a12bc00504ad218e0028862877f00141df432d800a0cb2199c00506650e46002839091b700144b94393800a0e4a198c005066120be002882e847f001411f4387800a0e1a1ddc0050775234e0028940812700140494313800a0c4a1dcc00507710ebe00283ae84830014120438d800a0e321c2c0050709232e00288fc810700140414243800a090a45fc58b0a1500e6420803910170a943f84039913e210401c87b11016075c46148b382da29ca405c3010cda1adc1d4845115a500e6420811105ca230c613866d0602183401c8467091a2b52344c005090e26bc52283ae89bb06fc26e439f8d12227a15bc005073e0ea402e8103077e299c10988d903be)) (q (ReplayFast.packedGroup 6 0x1ac1bd837d009621e420d84f9084e01a44418021111613fc078888f0a6e1bf424383b511250086034804b10f20dfc1be837b00da01ac033841b084e10ac27c886706c6139c1ea819b06ee0e8c010419b89ce012c43c837f06fa0dec036806b00ce106c213819b09f108b61b1836e83370d8c04dc3d506dd01a6347804b10f22224034887d0096232a034c5090b0204ac0df874d069a1b1a025c19b06fe0df41bd806d00d6019c02585fd0bfe180427c87ff07d210bc433873f1101012e0cd8525033623f402585d1076608b4445806909fa1f8a034c5d10bca100c2f385df0bb208e44c4836706c615f427384391492026c03443b3809617641d987e304720d9c1b1858e876720ec0cd404b89be220c078888f03360dfc1be837b00da01ac033804b0c0e222c29b84ff085e1fac1da83b30842219c3f1889309f20d2c2fb83b70a162bb41f488250e91181e025819b06fe0df41bd806d00d6019c21784210862219c27c877f0696145c15487e3047214241a3812b037e1b1a2c7c8c10e91012e0cd822d1116012c292422d89be220c078888f0a6e13fc3f5858e809708b43bf819b06fe0df41bd806d00d6019c21084f907d2012c11c858f8fc617dc27e422d8862066a025c4e7068e1c241b1857d045a0dd4077804a89bf137c3f186fb10ce0d2411c819b06fe0df41bd806d00d6019c210843109f21d343bf44df8be6137c27ec19b06fe0df41bd806d00d6019c210843109f22d5c3bf44df83360d2429243b784d609a4363419b8336137c339867b1126222c2fd89af0c0d0ec6078888f076e0ec429b84ff0b35137e49988328337066c44180f1111e13f427989af0a0213dc445886707aa137c28685b504aa092c41982dd0f85137e39684de8a7b0f5424183630daa1d241b744fd89be1bf427e84870c0e224a27ec87d09fa14f444584df0dfa066c44183d50c32181c389889311e6122c36682570b1d1b3625487868a7b137c37e80f1111e066c44183b7076214dc432419b89be1d44445875f135e1f8c37e853d10ce264c0cd887d03f61094588877e833717cc1a484390ebe1f8c078888f07d2121c20184531126035c06286cd076a1b1c257852f0336135229ec75f0a791d4626f87510d1f1a3c43347518be60d2428889e50e5b10e4490460781e2181a37ec37f06fa0dec036806b00ce17ec2ff889911251a3e37d853d8fc60aa4219877e89bf1a3c43386fb09be1f8a270c1a5057d137e347886709c214f422984df1126111c3668ae10c1a1f2a347c53d0be6138422983490a22279434744df81e217cc2fd84df0e5e247c4eb84f3034a0afc347c4470d9914f6441853d095203c41bf837d06f601b403580670bfa13dc3c386fd0e5e137c449868f10ce108c03d84f907d22d4a347c0f10a7a17f444184f709521e1c37e872f09be224c270845307aa063422386cd0afe198c0498b428a7b03c444784e108a614f427383d5031a111c36689630daa1434049887d0b5a198c2ff852f1126187439684de8a7b1384229837f06fa0dec036806b00ce14f42fc85fb0bfe224c27c8ae106d2268c366453d90ce220c270850101e2114c1bf837d06f601b40358067084613e428484470a7a1b343898ae10d1d14f62708453088e1b3457089d711251386078888f111613844a189b310fa17fc4d7875f0fc60edc1d886190e261c6c47986a1110e166c297853d0f8606ac3a884ce9367220c078888f111614dc4d784e110fa0edc1d885ff10c926be4d784ff110526be27d875f0fc6264c2818866932706942c2475f81e2223c1bf837d06f601b403580670df608e443389930fd613fc3af858508ae068457c82e70f85264e37d8867047203c4447837f06fa0dec036806b00ce14bc29b875f131b13a41a889c2928703c444783b7076217cc2fb88830fc614dc27f80f710cb1a642cd44e193121f8c2fb888b01e213842fc85090c1a13ec449860789be0a16142872e89c3222c4c487e307d20dfc1be837b00da01ac03389111286181c03d85fd07661d7c1a48453088e100c36680d7018a12bc36382690336219429184d4876703c444783b707660ec42704607926620cc4c487e306c6219c219860693130fa437d823910ce14244a3c3630819250e27d850306c6219a499c0f1111e0dfc1be837b00da01ac033845705be2be2490c4530d9923fe306848715c120ee218883a91fb108443e48cb883621e2459c3d50b6d226624384f8911310b43bf4819885e1152078c81901e21f8a43dc4b5037e0d1a40cc81910f210b441dc2a90efd2066154883a8b230d8c1f48591103120ee3bf88218862115240cc74908051e8e243865c8c0f0a9c3bf41b98c0e06e23adc31b03ad02de30280b68e9f181452944d98ce21362341c2af10f5161e2898586888717ec221467f88aa1d3a0bec67702f9125e24b867e88db125c2364469892e11a2340c4970d01129624b868287bb125c1ee43e1892e0f82249c4970925124624b8490831b12940c6416f82de06320b9c173031905760ae818c82bf057c0c6416182c20632241c4830319112e225818c889311240c64447888e06320b8c17103191286250818c87b70f6c0c643d787ae06321eac3d50319127624e818c893312640c644898912063224fc49f0319122e245818c890b12140c64487890e063224dc49b03190f3e1e7818c88a7) (ReplayFast.packedGroup 6 0x46a029c025114601c4029889f09f6022c08d8123867e029a08dc39f11e1022e13388a1126e028c3168959087e10ec16081230bd5014e02988a1126e300a029c0251146022c2e785f5113613dc4eb87150e46092c053861d0c7e014c2978b3f040e1cda045c19d011501c60ce85cd00e2227c60188a10117287419280a680e300944518071112e185440182ef0bf61b1c0e94071804a101414f8070804b022c31a80250cc2183444b82a9084a1e0a012c635004a04f418088370236029a09ec8a1126e1c8208dc3b900b20c440ce82a90236076c3c140258116099c0cd83b906020c3441b813d004a1e9a09ec2670116066c09e81d39142028c0d4c10f0891066e31a8661057622fc331413d86020b7c41b408b8116043c0ce826708f60aa43c18425112e120c24487bf047a0eac5fc413385de04ca09dc4310431043e154841c811b05840b98082811702340454091854a20da046c10f033a02341dc809081171114051808b113604ec23988a3027a18742fd82e90566193c397819d047a247c105895d0dfa227a09ec13b088a124c24a80a313ba022c09e8083033620dc451821901f6099c2fd819d047a0a7c14388031236174c17786650afa1b1c1ec889e8147228431780a283370efc0b98322827b04ec4ee826703be0aec2e78bbc821f196c32a819d012318d413382bd088a0aec0f287bf0276077c041805b14da04f4086873715ae043c1d18090827b18d413382bd088a028c1528837020a029a099c29f1005046e37e819a821f26a41d487370352084a046c08b088a18d4051889b04ce258409d808d0cbe205c15d85cd0a1612443ef8251073e043c41b83bf02e62382087c56b05be060c19c87a6811b111431a80a304ce258418082b3106e0234053c2df0f4d028e45089370c8e2efc2a687be811b041439b81a91019022e19f8b7b013a1a2a03bc0fb0839018e2aa8bc880a7041405389ee804b0094154811b0145009601280a70f8e0b7416a88a10fce014c08f86410279014e45080751296043a012c0a70f8e0b1440e82d50fce099c16e88a10c5e0094045838c804b029c3e382c5103a0b74450862f05aa1f9c13382c1044e17c418d811100ee0e2c1ca81e908fe14a456b8647050e1a3c0c180251136018c039808d011e0a7c0e983190b62014c46b889e80ef029c3e382c5103a0b74450862f05aa1f9c13382c1044e01dc0f6410f822204ca053c31b021e029c3f388f904fa081c13a84650e6e01740cf89d10da109f623d813d88a211943df40a7821e081c133833f15ae029c07d821911460ee402c8163023d029e053813c821f0c6c088881d11520b243f388a1126e043c0648133883a19fa087c31b1322170439b805d0af611442328133023e09943df831701261534113820e8147029c18d810f0146041440e88a9058a1f9c09e87c6821f029c08787c7058a0b5440e87e7056224dc5418286821f029c450831b021e1cdc3a58207022f22a43f3410f814e228409c810f00ba171c08b827c8b8f017409c88a10f06200c30082e902220acc1588107035a226c09e87e70cfe11942e381550f7e1b8c2a6817d041e227c11986d68b8f180433f864502aa083c11982410dae227a09ec9370a31029e16e82c905b21f1c40e87e7040e029c1598139020a047439b81a9047a0822053c2c9103a0b643f3826705ba1f1c28c85d30b9e081c16081df0b8e020c1c6813d023e029c4ef45c785ba1f1c02c811f083a05aa0edc4310895050e154878280a72284334889f126e18bc3d38267063609e4321845108ca1efc34785c70d72190444d87c70ec60a1c0c1805313de2a0a029c53b03b60ba418682b3100618045e786d70e3a050c3528053023d1d4621088968e7f145c2d7472d87aa0dda383c3db03191bf62ac85470f7d1bee164881c8dd3145c45946e58c1a121c33046cd84ae16d2184c4eb06111b1e30e86ad92d62aaa354c44908b20df229ec3e90a120d8c20684e70a791a9e0868bcd00fa2dc234fc50907d2251a0f1c1e30a9a082a348ca3f0c8d1a3e3f385f50f7e099c4dc8641976e2b5a010c021101114c601085308c0f008447141b9804206e20a3c021028d17460108ae88b8b0084356433780420cda2c7c021155114960108acc89fb008449544f980421aa226fc0210dd1110601086a6876f008434f406f804201ba1d9c0210dc90dfe0108690805b0ecc016430983861d92016c3090c820dfc316862b0bbe17b43df8013002a002c0168b9308561b621d9c37f0c82116418485df0766074c5a6834514410ece213845886ff0dfc1d9862d0c562a8c2f685df156613541a287e1061210ac3f343b38bbe17b41d9862d0c5618bc2ef85ed002600540058a93065a0b2c26a855d15350ed638989d686ff177c2f6837f0767156c1d184d4876321ac219878286ff23a4316862b0026005400585c486fb2a84009801500161202184c819061218ac31688490bbe19045a6437b82220362184c62b0c5a117c00980150016145436c423980b20e1207ac44101e9066e120821281e3144c47d406d8c1a01ae243840c80d306944a8404b82c2020a010c04b10f210b43bf802104720c22033c3d702e60632010c021111601a444183b10e0e247c025887906fe0df41bd806d00d6019c20d842d085613e43bf886706c603c45308bcf0ffd03c61bf806700da))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c28487d50fa618743e8868f0f7218044eb87130e2a23bc394896706ee129c2f28351081a1f3424f8537166608b21bbc7091232138a034c3630a121f443e980f90f7a13fc3e683510b021c2437f81c102f6147c03487b716fe0b943dd879307760f5c02683768293121c3728067075d037e0a482f901bd1d7e3db80f9054a1ef20bcc44d02f11cfe2f4875f0d4f17dc1a580d7080516462c9895b0e7d05e6284817888fb0aac3b7413187d2142451a40f982620c6c13d887f0b221a9c23e80f90f751f0e33788fe8d4f1e4c09886a688f301141dc4131826209e423c845d10e511e621387ca82631f2c3e189b081bf037c05b847902611f2e3e587c68fc710c433547cb88c61e4c16b87b708aa0aa42fc409381260632397c72f0f811f0e15487b68c8310b410c447d855e20544cf8a8f0b220fd423e45918f8e0aa44d8447d81aa1cbc3e0847d0bee1f0c1434383832a0e0a23ec7c708fa118c3e9447d8f8e1edc2fb80d512821f340c180f90f761a3c3dc86010c4216443e887cb08fa0fa432084028b2314dc46e895c88fb1edc3e380d50bee139c3e583e90a7a0d8c284847d118216423e5c7c70f6e0aa4466845681f303e43db47c3942e09a4135834b0dbd1e1e3c384570f8d1e1e3db842d054e1dba30fc50f0ccd137e30f863f0a82137a3bfc4b104e617aa3afc26917ed1d1617287928e5f10cc3b7842f08aa115c3e9879305be0b943de82a70f6d1ace2ce86b30b351cb61ea818c8e4309845f840698bea01a400f45c1805a1702379c67b0dd105e61f481788dd71b1c2b98ab9025e1b8e2ce859b042e1ace04485c48d4b17bc3368bbe8d1f0a8415189b10f8e1dbc3de86a50d1d1a9e16f87d28d4b10c413c845710e50e0e0d386de81f303e41c146a389da21ea349c4b107191a3e14f87b68bf310c43b745c18bda1a8a23ec509089e05e61b1857d0d1e244207cc1a501f203542fb869316c503e606a81830bee03e42fc894108fa0cd440d850902f21f2207cc0f901aa060c2fb89410b811a4e1f6891c8b8317f40bc87c9124e206a07cc44f01f205e43e483e906c615f4488813f0926115a0bcc42108ad03e62fb8267089e03e41f48461104a2a6a07cc63504ce03e415e82bb020605e451886670b82115a07cc29f01aa0c4415480f910ae301a347c13f092519462a48c168393072449f44158be614543f28855088e1054581464f86ce14b22e3c5170b8d19162ad85490025190619a86968c5b17dc2fa82188b8f013c39645c1887212422bdc42310d105be211870a802f0b5400b406d87d201b20afc16f02be020a2b1c3ed0661158621683f511a200b410c447f88b21124569404582de0f5c0c640179176158444f82d70f6210b43c6847f0fa2081c2b18443118a14a400b804510e9158e10381ad08ca114459680168ac30b5c16c87b108c6230a23fc47f0586209c3e882d70f62081c231889f085a1e3410c88c50a52005c228805d0d662812294c635017a27bc1dc830f0622058c52544e3868e1d140d980db073911fe16c88c288df17bc2f6821888771dc4167878e825304a4214c4250ed90f3e33d8bb4825304a41e783d9855608121e7c421083619fa1d5c0a912f105fe3ba876d147205fa19cc9cf0f050ade00980150d4d027e04f86ea84ff069c45c427d86a2133a126c9390ee108fe15282a90eed08e60be8c0284070ce40be8b6683fb10b43b6415b879e0d5a002c63b059e0b9413f882b000a1ed2060c26b11090016103800507160e540f28b2d0de601740cf823e800b03044a6800507521a4c0ad892d0472047a0adc00507521a4c22583d91146081c13e8428800b00141268385048e0eaa002c31b02b6030415c82030009030608382b70d2500160fe800501810ade1038105056e1bca060c31b01810f66230844f0d250eae10389f90426082c02e81e50de6304c34943a391d21944323439d81ee286a17fc51308110bf60be86808567138c2d8415b908a0bfc1df8385040e056c1c5839503ca2cb45ae8a8682b721141c2805905fa056c17f83bf01820acc0838a670d250306103811f01821fd41d1869308c211941ce43a388a2113c1cec8c703ae228a1c6c51512f90ce65b383178d021152141c2a505050b460d2834906a2134a141c845140e228c14182d110560c5c16488c6862f0aa4410879085a3281c45185f7177a1f5450388a305521e4421882db08ae1ed2141c2a90f22281c451828301aa031406b87b5113a0b1c41582db08621f54229844712c218dc349427d818e02f4379425186ee0e741ba422785be0b7416487a70f8e0cfc40e409b8a2e026a0edc2570b65074e01288910fcd066e168881c804b043c0e981db114200940cd41ed82d6020a0edc1110cfd074e3d380250f8e0a9416d883683730e1415d41a985ba22820cdc2a5106e18ec4838142827b112422c87be80970f54243806709b2012c0c64123871e207208dc51704aa258a051c085037102461d1846e8117092c4ed4025804a207404580911141022e04585f10c8e18ac31687bf00a61162045c08b114215842a681a90f7d024616480908117024401286fa80ef0e241ca856280e314241b188c080a710c40a140258122009445180531142028c3168959043201dc224405380a60094451812300e202ec10c819d05be1e9c50081db0f7d01c644d889f09fe) (q (ReplayFast.packedGroup 6 0x1dd41238bc48c27182c3bb84a30bde1e0c2e78a69085605243be460b85ae11743b6430d8ee2128c2f787830b9e0a843bb809b0f22182c04d8791061a28da305c6e514d1128e22c845d080e2a543b68b9f05c2017a20cc4070a8a10643c8809b0eee19d412a86e908aa293c3be44198c16115420387830f86128c3c283d50831182e22a8783080e1f0c3c28517083310643be4407889211644ce41ab8356017a190c5f712bd08d64d48311149507ee2a2855506f9026e0fd8235050a026c4ff42858c5627fa04dc09b0ee207ec142878d02fa11bc5d4409b83f611bc142878d106a08d42fd8407066a026c23183e90eda100c22f845513fe051454a854511621e2427b861911da0c82203c835046a0a143c681fb13fe151422a842f0efa278c3c484f7119a0fa435384630eda117c54a846f0bf61a5c30c81830e3a23ac1908145107e09ac1434321846a0fa40a88269096e17ac30a877305de0b1c16d831f0eea017c1198196806f00dc02f41fb8f1e0c8411a409b921607ec466809a850b08d4142878f06430b643b8862d0c150a1641a84fb06421dd41768285155d0c8623784070b2620d411a8649063618443b9832108aa08d2203c4070ee618743c7846f0c4e1dd42c982350c920c6c22a83218d020c841c7852113fd101e41a84fb13ae1c4c39488ef0b8615cc2fd82ef01220a442dc84070f0918462fd82ef0d59182e16e82c905be017c0bf8bbd0ee917e61f483ed0ac60d9438f86928aa7154c02f45e1922a017a15bc5ef124a18bc180866d0d4a119c35b85dd10ba113415b458f87ea0c6c1bb8b0d05c2160621087a8839f07840e7872a8a7f17f450544a787aa129a299c44b09b5139630885ed17a613920ccc19900bd14ae00a800b00260cba274c42d0f110cce25a8332862b0c543c244e3805a25620d0c1a100bd136e26d84590d29136e56e845d152113260fd85c6894f057c0c6449f85ba1f6a189c7ed0a021f8214ac403066a2cea045c431085a1f9c22a84330fc210b43f384250fd210c424f87db01161fd433981490c6218cc2298aa2811710b43f3843101161f6422b8a8a811719243f9842d0fce10943f483e908661f84218808b0fda17cc1a484470806115c229879515460b9c31b805f0626308c0f289a70a220a54274408b8fe6127c3ed842d0fce10943f484330fc210c404587f30fe210c421287e9085a1f9c21987e1094e30ba045c4a70c3a17ec33d83d508ae1e54173805f0c321c543918a550115129e27b853d09fe1fc224fc42d0fce10c424dc45708d61e52127c24f00bd11e62a28a5a844b11e433041eb946207ac11284bc8817102c23ec2a50d05102e2058475854a1e52205c0ff0e261ca420587b505561db433686290596017c207842d0f4d103e2f78b9f00fd102e150879702521ea4179825d0c022abc3a7856d05561db407f871311de0a3c0d984ef079710cc3d043c3885e1e821ddc2cd0db50c86136841d119a0fa4295422185521fa20fcc475165107de0fc81f7138d086e10f821a83db19a428586290c260884190860a82bb05740f6415b87aa056a04ac09507b90ed61f4883886ef118c1bb40ef89fe03ba1d9c1950d250e0e218878886ef20dc22e837385561072116c573006a1b84357822d1382167404483c308820be42c7422d8a6614fc23b8b29076505ee23286d101f318ac4b940ef83121322052c62706e5028631b82731331017e02f87c1014210ac3e340a18e5e017e02f87c901f21ef4212847c813b0f5408d405f80be03ba034ca350769017e02f80f90f7a0aac3b7843108ad017e1f48793013a017c2f385dd0e7e1edc17282cd0fa61eec22a8bdb04ea1b7c59385f880bf1e4c02f87bb059a1d7a02fc793013a01a402f409d8bee17bc3db82e50fa501a6317809d0fa5017e3c9875f00d203e43de868f0f72180417287d30c8e2efc22686510eb22a6c3e6851f0a4229ac4ae805f12be0ba438980910fa9027607c87bd05ca0a943db406980d202942fc409189f61ca447785730c021ab42e18a7f05221d4c2dc406981f21ef433c86730cf61f4c3ea87d100d213b42b984f301f21a3c3dc86010e7214543e6853713ae1b1c38d82f905ee1a84359406981f21ef433d87d10ce61f5434787b90c0201a42b984fb013a02440bd835d094e136c47983b4813b01a407c87bd0cf21f4c33d87d10ce61f5404e80a1081e175c2ee80f90f7a1a3c3dc86010d8e0ba417987bb057a0aac48d409d8bae177427d857301f21ef434787b90c021ce41ae840b13ae1b1c389871b05d20bcc17c82f711e61a843dd86b3166a0af429787cd17320a941c187b7013a2e843a2417b80d203e43de86790fa619ec3e886730faa02441ae868f0f7213ec2b980f90c021ce44eb86c70e261c6c17c82f711e61a843598b350a5e1f344e180ef8f8e10b43b780a581f22552048c06901f21ef433d87d10ce61f5433c868f0f7202842068911081e2e342f083ef0f8e10b43b780ef01220f2c1eb8a9b01062ec43dd89711275024607c87bd0f8e1f4c1b781d70f0e0242050c0f90f7a19ec3e884fb0ce61f5433c87d30c3a11cc1428ab880d303e43de86790fa619ec339850906c601a43db87870f260b4c3dd8267045a0d1c38486ff02f6149c1ca82c1179a0294050857c845b0d8c28485e509361032034c0f90f7a19e4339867b00d2) (ReplayFast.packedGroup 6 0x23bc04387a705520a7c3b687970c0215843cc82eb04ba24bc14887a901b60f2a2b0c5f70f821d0c0a2c0cf018a035c44e814488ff0fa42be43cb87d215f41e5446f85921e62168c0870f4e17dc27984ff0a061eb416887a084a30c0431a8673011a198412888e088cf0c043398466877f13b402786a30256236a128c48b077d021e043842d0eda20341ec879483ff0aac3b641fd914a1d743198a9082431424073c1290f51021e0438121085a1db4154879501ce1eb416a832681cf048421680e70eda0aa43ca831b010e0fd425d82d50c821ed428586b9083610ac3d487a109da013c1b1886f04a22a42090c1fd0f35039e07385f103fa0482073c0e70f3611bc3d8879903fe0b2c23a41ff8cee0ef4127855703fe1fdc323446f8f32039c205879a844b0a843cb40e7885a039a043c1fd085a1db404381fd0f3620243d98561085a1db4154879510b2089411c87b1024a1ed423780750b9a1fbc20d84270f5219ac23f45cd8ac2191c213866a88df07f43cd842d0eda20243d982a910b21e5411282390f6204943da85610772109c20d866b0ffd089640487b303fa1e6c216846f0f6a17342b0876d084e106c215866b0f5208943d0481584961ba2406c42d10170aa43b6480983fa1e6c21689ed0ed9089624382248fff1b943d441fd855607f23fdc2e50ff621c417185470ab22a443ff808d03be10fc15c47ff85ca0aac4ea47fb85ca0b8c127832305561db4218867a8fd7175453d423b850600143fa4199833208ea3f2c0d70f7a179c37c40d984d6031437c4023804603623efc9290b611f563c787d3885a22823e4c8ad0c3a22ba3dcc0150f910afe28982be8d072efc07c844915410906133847b0f72047408182410d051f46198832d0fa6100c3e844d58356157426a47d3819e1f4621387368f9b265c40147cb89d2226a3e4c01300161ede44e8724880f153456c43bd8c561eda15bc8e70779017e203805e846b08d402f41f583ea0ada0e7c1cf00bd1f1e480805e83d707d40f547c39846017a20ac41500bd103e207805e83ff07fc02f433f867e017a3e0cbbd00bd1bf637e805e8a5314a402f4325864a017a0f1c1e300bd1ef64d2805e87470e8c02f42038406017a11cc23900bd0846108805e8d731ae402f447188e2017a078c0f100bd1eee4b0805e8ec707d43b1423d847a017a36ec6dd00bd1b16362805e8f73244c02f43fd87fa017a3b5c76b00bd1d0e3a1805e8f6f2e7c02f40bb8176017a3b0c76100bd00f601e805e89a3134402f446783ea119a3d5ca1500bd07c60fa81f0896f12dc02f47a39316017a28cc51900bd0106020805e8f272eb402f415782ae017a3c3c8c900bd1dbe42a805e8b0f161c02f447b88f6017a3afcb3f00bd1d6658c805e8eaf2d9c02f4327864e017a3a9cbc500bd1d3e5d3805e8e9707d443f41ad835a017a3a2cb2d00bd09ee0fa827a8e7f1f9402f456f8ade017a103c20700bd1ce65bd805e8df31be402f472f967a017a129c25300bd1cae5c8805e8e0325b402f46ff9786017a373ca6d00bd1b86373805e8dbf07d43fd46d18fbe017a361c75700bd0f8e1f1805e877f0efc02f46af83ea2a3a352ca2d00bd0906120805e8d2b274402f46938e96017a347c95700bd016602c805e80af015c02f41e583ca017a2b3c1f50acd15362a6805e8a97152c02f456983ea15a202ec05d00bd07860f0805e848f091c02f41ef83ea07ba0f9c1f300bd0836106805e841f083c02f405b80b6017a2afc55f00bd082e105805e8427084c02f468391b2017a2a3c54700bd15662ac805e8aaf155c02f455d8aba017a0cfc19f00bd06460c8805e8493092402f424b8496017a0cec19d00bd11fe30687a2832f18bc15d411587be063200bc0170d061e3200bc197002e230c34781150f61065e0cb82a51081065e00b88c30d1e0b7c3d84039832e017a00bc47f0d2600e421880168073231434a868f10822b1401c88c9056d11fe23f86938bde1a4a051c2e901460e1223fc64908fe0c6c216889f062e1a5434787b111920b6c02f447f90820a943f884310d1e1ec433c847f08920b843ac4039908200e449246958d2a202c413868f059a1ec223fc6470c5611fa34ac8410d1e1ec41638826802f005c3f884551862227a25bc4b70e011a4e216889e8d1f1a0c3c684310d061e342168457113d1a0e15482ab0ca31fc400b884089c7005c3f8421f89c6017a0efc1df00bd087610e821f108d04b6097812c84bf145412f42098412017a316c50902560d8c02784ed0d46276446d4615865a100a309c2a30ff107363118af0800b18ec00281cc8c17022c3b8460588621eac20e45db87d2183424384108b6f1db407087a8898f0f5428885b6883317cc2f28b270bb50f1e01287e68477131c02f422d88a62b720a4c42d0292115441b414991d210b422a88971146052433241f986c61bfa01ac4a90ae61814389871b11e61ca43508b350aea07e401a822d0dc21abc36185310b3616741e3823a850b106414287828833109c1404407973e27fa140c419094623a43c882810be2191c22a84070f06147c305865d090e29a2305c60d12fd128e04d8419047e0a0220cc66b0cf21e44186c09b0eed0a063b884190f1a128c2f785ed0f1213fc18687730c161ddc309879113ae1c74365825b08ba101c3b68b6905c20a0402f82cd0306))) (q (q (ReplayFast.packedGroup 6 0x4243d3406d80420954306867101fe1c4c47780870f4e0ba418083af06061e643cb825d0c020a3c0d9806d091a196c04780e7021301ec49140e78042095428383a10c2e2a42047c51714a101b63068916809703fc38988ef0042021c3d3806d0f2e180402582e906021e6412e829101b60aac2ed85b680970084155876d0096121c486404b804219c403f87ad01fe1c4c47980870f4e1364331808d0ada0da429f804b0f521cb41af406d85420082025c06d009601ea03fc0870f4e039c047807f0f65039e04787b3010e1e9c07388b50f41039e04787b3010e20643d3408f810e1e9c2f98021021203c407387b10cf6093c2a981a10dba023a085c67311c1039e31d802101ce11f43cc40e781e2039c0e381090042042c297863d03460684123820b03be0234470803d0f6a0ba436341a381ce03c40e3810901fe1c4c39480210ce61ed43638ab905d211cc1128021010e1e9c14481290f52068415283e90556105403d88d31222246c42e410b81ce13ec07881c7021203fc38d86a10e261ca4010831b0e6a042c33981a28217039c27d80f1038e03fc38d86a10e261ca4010831b0e6a042c0d1c7b50c3a1baa085c0f10212008431a83010dca1ea40d187a9010e1e9c2f983490396100c085842881e303c401041cf81fe1c4c394802105d20c0451487b481cf073c3da861d06a2021c3d385f303da080c115895f01cd08ae07f87150e46021c3d3826904d61c0c0d7835284071e5437b82e303da021c3d382030bd20fac1f681cb0f761722101c1cf0f6a18741a88121010e1e9c2f980ff0e2a1c8c3bf85eb04ea1c0c52a87bc83db042404387a703c61e5437b86370c72114c54841e3854a00820e7c121021200840e786f708e9073e33984670c6a1c5c12841c7804203dc3008795053a1e5a047c2470426161c289877b0bc2133c04786710fbd04261e18109038e27520e5c0870f4e17cc2f283eb07da066438187bd0abe152c54841c7810e1e9c1a4863b0be61064085840307d60fb423681990abe1ef41c3410b810e1e9c01082a70f2a0d242f980cd017e0b3c3818799033207844174109804210c43b682a713d503c61718474815309a44004021838e0082052c67f0f65008608587b301e21eb401085370f6214bc05480870f4e17dc3cd82c90f3206741258a1d00720512010c0a9010e1e9c3cd810b0f6617dc13c80f10f5a02943ce87350ad60b240c18799021228743b6814502ea07840e587b50c6a217c373879705d20ee404280208397042c3d980ff0e2a1c8c5ea410b82160b4209cc1e3039612da085c4310eda0aa405441098152021c3d3879b160a11ba054c79b0f2a0b643ca80870f6619fc4ea80a9010e1e9c2f780a501e21eb43cd82c30f322f7407f867f07861c544b38403164e0cd41a1844d12ee2a440c1874e81531e6c07f871d0d9603c405280870f4e02a4161879913e61ecc2f7823917ba07b408486590f2e25e40c1875900fd042604383170f4d03c60e380f10aba042410287948213071c078855d0f66021c3d3855f0a962a441f581090f3617cc0d5814501fe09a4258871311de0b243cc863903c21dfc37382c103020ba414b822b027206cc3cb8319039e0a32078c109038e1e6c04387a702161e640788795028a214c01c40f18f3603c43cb80ff0e3a1b2c08480a9010e1e9c4bc818305b2081420082991129042e085879b01e21e5c07f871311de04240e380a50bfa097417582910342073c1618794839f021c3d385f3019e035c0a285b707fa09a425886e1141e18342f5410b8f3603c43cb80ff0e2604240e380870f4e17cc05285fd0f6a0e6410181290f2a1ea40d5814507d2216c2678269039e0d2419e879881e304240e3879b010e1e9c2f980a502161ed41cc82030f2a06ac0a28265099e03fc3898729039e1e6455d80f10f61073e0d581ce8407071c3cd80870f4e0b0c3cc820304090e66084879b010e0e643d3410b8212071c3cd80870f4e042c1ccc4af096205143ca82d91129042e04387a70be61ef4085879505861e641fd879e8217183c2f981ab028a09941fe86e1141e17aa084c79b07321e541618799038e0b641e5405b84ea0aec15e81df0216042404183e3047a016c10943cb8342021c3d387b30aba105c3a788948733071c04387a70f361ce43cc82c90f661a4c37c855d01b21c0c2f387bc838f071c3ca880b08621e6c1e582d1810e19fa0e3c2d50f3502963cd80a510b202943ca80870f4e071c2f78204838f02943ca8205014a1e543cd808705861e640e381ed05fa19fa0f6c087080e0e3a0e3c2c30f3218ec04387a70d7222520d1c4230f4102963cd80870f4e17dc07f87130e52068c05284b504d20a7c28383990f2e20443da812105de04a419d87a90ada2ddc4af40a5853e1e5c09081a3038e0b442ab80870f4e1e6c0a280ff0e2617dc2b085070a321e640f685e7014a1ed2168c1c70f36021c3d387b30ac211ba0e3c79b0346071c13386ae838f048428380870f4e05142fb8287038e185c16883cb85ba1eca168c08715b1068e07f871512ce021c3d385f70f361ec41e582c50f320b743d9862f0b9a099c0a2828703060b440d181a50ac61eb4090869c8b9b1e6c1e582dd010e1e9c2fb826903261ecc3cd83cb010e1e9c067876d121a09a425a80870f4e14241f48afd0d5d0f2e3cd80ff0e26) (ReplayFast.packedGroup 6 0x106c035870a8003099c139827500021c3c02a810102c60b64388416384ea09cc00080550202099c38784570eb61cda080c3930722044426d405584ea09cc000832d0bd217542138737135a100a000c001020100ee3ed8bc71085007608885328003099c18d81b5003a117402a846300aa1144232800b0636099c07d8001000a086407c82fd12c90006133803b00aa11440638465001600040da826d0bc617742ea85e7037a071c30f86670cd215b40b384e3046e13ec30c871b0d422c8c2cf83c505aa1fb413f87e080ab0c6c0da826700390006000826702020c6c0da801d82b20c6c13d40018202178c2ea85e701f61144232800b0002151423186470cd2001410c8513145d000608080fb002e00740028001000a0c6c22e84630d0205ec10c401d818e00ec22884650016178c2f381bd038e19540b1801d023e190c15a852c803b00ec02a801d0105058e063803b037a1144232800b038e19542f185e703ce190c29641018556058a00ec0c7027e29dc00e810082c706d413387db04f6058c22e41c78bc6175435b8646837b0ee41588b84836b0174063803b023e0ad453b8165847a067c104403b929606d413381650076066613d815882c7109c1bb403b807629920acc49f0fe500ee4a581990076058c0ac416781ee2b3a0b1c5dd0bce070428384bc82b3056401d894b03ce178c2f381990a5a17740e08765037905664a581e70bc6179c0cc852d0a9200ec0b1816702ca177407d81c109e212f423184ef02b2001410c8a3c82b30ee40ea82308077252c0f3816302b200141dc803a837b15940dac05d0347067c3c941599296079c2f185e7033214b41ca816702ca099c07d81590346154410c8b168347068c58b84430432228416e854a834715242a68545043220f43ed85bd108105661ca815902ce1924249894b03ce178c2f381990a5a0594133826d0bd217742ea8b2700f6244423181a30a8e1d2c5a841a38c92107c21088390f92184445541999296079c117803a81ab0354010417987d22bca0b6c349088e0662096c2e104f60084213845c825311642248adb1406191a090c1670041042e10d812f0d65032e22b8204814b032c010407f85ae0082002c0050f2210b403f80a508aa228a052c0051419021e16a80a4800b0a0c3fa8087000a231a084c0f1069a1d3207fc5f30692260c4a2408f832a06f2043c08f05061fd4382808681e314241df40df83a2131a047c08f1649029617083770041023e11d88c7055617bc14187f5108a0bf416a83a2810f0aac42240858f5e14140e1835109d609bc4b485f880ff08ec463406d88ae0082034c16d0041012e3c788ad073620a2011c6db16890086036802103fe008403f87ad01fe1c743658023001a096c112402380961ec4010807f08161e643d684ff01fe1c4c47780870f4e1e7401182e906020bec04287b50f2e04a412d80a30f5204841f480690c3a11543d9402381e2008c052408580961ec4078802100fe102c3cc80f70f5a13fc07f871b0d421c4c39488ef0e3a0c6c04387a70f3a1cd4174830105f60e143da8797010a04a406f81cd143e096c051884710961ea406d80dd07d215f43d083c5011e14e427e81b50c0d03c602587b1004201fc205879904f21eb407f871512ce021c3d38b8b05c61ecc0fa84550212163a052c04b0f62008403f840b0f321eb427f80870f4e0ae442e81df0862115412887b3185e1ed2011c021054203ec02587b10042102c3cc8279010e1e9c05285d50bd209d413982b50e0603c422a87b305c6091c0cf82090046009c20140f180961ec4010807f08161e6413c87ad010e1e9c07885bd05c61ecc2c781f5021305e41e140f180961ec4010840b0f3209cc13a8703056a091c0cf820b04120eb421f8a910ea611b2052c79700961ec4010807f08161e6407b87ad01fe1c544b380a50bae04845c582bb03be10c402587b1004201fc2058799048e1eb427f80ff0e2623cc25485750e361a8418d80870f4e1cd422a808d0f66042c29b87b50d8e15cc17c86b2814b03ec48d8087086203c417180a481e3012c3d8802108161e6404387a702521ea41f48411088a1a2c22983e281cf08742ce8215042e211a047c8070b8a1682025c021010e1e9c047879901ce18ec07881090bee1eac3ca804b025a0f644ea412d8cf602343e341098042089408489d505560082084c0870f4e04a43d483e903c61e54025802101e2093c073808f0f3201fc07f871d0d9619ec1e7808d0ff6077c374820b03060eac5b1404b80961ed4073808f0f3217ec0108385039e11cc084867b02e61c1a084c08f0f3200841c2808501fe1c4c47782fb0f2e012c3da80e70bf6073c09687350c3a1ca4174864d043a110403f87ad0e2a1c8c3ce8a1f09bd03c607880e6811f023c073c0210f6619dc04387a70bde039c32385451129039e3d980870f4e18ac44a408f859e01b60f187948097012c2c0860d004219c403680e70bfa023c08487a11206068c54883cd0235068e306829a81cf01b401082550c1a19c41b485071346039c1d081c303fa1e5c300810981fe1c4c477802105d20c04181879915d61e5a047c42f009501b630680870f4e0fa406d8411004219c430680db00da240c12a80870f4e12342478a910212023c1b485070741042628b8749079a272c1bc804d0105023e30680db010e)) (q (ReplayFast.packedGroup 6 0x67c02e8a77005e2e5410a40a7814e2faa037c02b0f060aa43f380a700561e0c15487e700de0b0c40e82d70e86008439b89ad00ba010c0cf8a77005e08541d28354814f001c00282c305ae080c40e406f97d6001c00282c305ae20740108743135a14a439b805d033e068c53b8a971296059408f81070da1014e0cf802e805700ac4508007000a10c43358153078d00ae01586fb0c760b641e3831b094a1f9c003800504ce18d402982bb014e2eac22d86d080a70b643f38007000a0ee4187831105be0084192820702d60164225845b046a1b440b2873680570b641e38007000a10c4337400786361924003863b05b20f1c24b867d0b2600ac06f86fa80570b74003401b85b2089c3f3400780360754450806f103a00ac44d831b00a624dc003402b91420aa404d813300a6015418d801b0ec6005c2fd884f0eaa13fc29d86d70c321c4c38a871b11de259c350859d09720a7c2bb8803028e174435e802b024e06ea015c28f0b76062c1e9401b863622840298055002e00ac037881d0bf61d5409d802102f6063c3f3893702660aa414f819d0f82026c40181e90eb2053444d87bf0dae13fc5e784350112165c2cc87130e2a23bc39489670c9a07342e185bf051e0a4426284c301ba05dc00d83370681063e09d807e82f7228402984588277228422e805380a6228409187e70636192417e817b0275048e15481138862026a029c0210862086418d8649114201bc40e809b05b61d5c15482fd0fcd00ae450831b00a600ac10c811300a600ac10c843100a601bc40e81230fce2284119819d0ea60c6c354412382462284324831b05fa054c450412391420f1c091815385ae19fa091c053005604ea089c76308620152015c233114201bc40e831b00560b54324875703421d4c17e86a8805722842f6823300de2074324831b0fce0f1c13381a5050e00ac2c982370d0207a2015c7e7034a0a7c13385ed050e0f1c3178017139a153c4468769121e144c2708b9915ae1a2426b818f08d200ac1ad882f087e2cc45fa81c503e20db434740539142014c089889b043213fc07d8017083a0152089c05309e62284324831b0226153c2a4801709f6140c1a8886b03f2225c21086a8822722842f6805302261f9c0918055002e13ec043832682471f9c450806f103a192418d82fd071d044e45085ed00de207418d82a9083a001a029c8a10c920c6c0898153113606bc09182fd00a61f9a091c8a10bda01bc09141af8bf614bc2a780170d3216820a9c113097604ea089c8a100de207431785fb0636015400b81130fce186438d86a10b42167c297856d0ae60b540a986a882270c6c4508055002e01bc40e8937035e226c003c1a5004a1aa422c8643022612bc14c84cf000e2eea0f4c1a5067e1d6435441af8bf6186438d86a10b4214ec0ce87c10d5211743ac415383ca193a089c2670bda1aa4224845d134207a439b81af022501be18d82af11521f9c11282c5058e008418d82af11521f9c49b816305da189c45085fb0c921d5414f819d1006088c44d822b002e1a043568bcf0e261c7438a88ef0e5223ac178892f148e2af417a8153088201bc37a86bf06c206ec21b8262845703ec30280548447192422e845108ca1a0415f837c81bf005c1e3866f000a17ec02a88a10c3a088c29785a50b56154c37e889b043218fc393891f0c32199406f84f709061f3a111c7e7002e0f1c337800504460896154809a8447005c3f380fb0446008402a82df1141088e225845b04821ee210ec66f0009086e2f9844706920f542888b0b13ca114c2954217890e001210ac23d0ebd08262138054840b0aac2744095812a16b2101c529004103ce07a80f283ff1b4c5aa88c283f314240fc41fd889e00820fac0fb086219940fa887708ae00840f68909086219940fa88770363115c0d841fb85be20c20fac8210cc9074617281d083db0b9430541e7859e20720f1c2cf103d076e0ef808d00790746152860a837b02c403641b185be00820c0c0870fcd0156224805481bf10b4482406384f224ea02ac055000a018c0fd845501bd04b60df818081bf015400280630d52015400280630cea06f406f81b103a214340ed85f1025a1d820edc6750c56191a0e9c33b09ba14241b241bd81be018c02a80050bda153c1a8807908b2115435481b10811037e02a800500c619d40e985ed0a9e115435481bd01be0afa0e9c45503b619d40e98055000a018c2c980250c821e0433a8025085a0a0426486750dd2091412b8489094d076e02a806308aa076c0f185450cea20540e941e383a60f5402a800500c619d41be85550a2e088a0edc12d106e075616a87e6825b0014320812d0fb5074e0318055000a11540e886411481074641b86650431073e41e86411135072e4b785010f8906c633a81b080c7018c33a854500aa001422a81cb0556199425141bd8a8a0e2c25781bc83630f5427381b083970954374413d88aa04f2080c1010f7d071e155860a80c7116433a825500c61ba43e2845508561efa031c555002a002c009883f0aaa00540058013065e1154031842b0b8e1f12080c42b0f89015622c810108aa112409e80150016004c20d80550c1a1c2a0dec5ed05fd06d62248459154104063148675020215fc2a2869082c7074c41b41018a8a15fc33a848b0932076a035c839083620da02ac331065e) (ReplayFast.packedGroup 6 0xb9c2a3416b812601b417385528237024c036808d0a5e187431f8727123e275c01283a90436027408d84f705be20f208dc53d05be2a8441c8547084a0c34080c2e30552127a04ec3d5004a19ec08d4093811a14bc30e863f0e4e247c4eb80250752024c33d809d07520234012852f0c3a18fc393891f13ae024c15281010a86151c17183128127047c215841b012620c43e28543024d024e27983d50126049c0e78aa1107213dc36a40938a860afa012c08d00aa111c13782c5004a19ec08f803b00fb0aa4160402584de111c03e802505ca0f1a03ec093011a111c13782c508720154450884303aa05c439640258126075421c83d5031a05c4253807d04de111c02a82df007600940b541d584de075421582e50fc20a940fd41d5888e01540b74093888e024c0a0c2d10761024e137844700aa024c1e382e51141024e046844701260154160842d0f1e075c15887708127026c003c42d000d023602a821d0282024c0ea829d0872111c13784a7011a0b7c3ea408d843a024c0a0829d0872111c02a802507aa00ec046818c853b024c2d485a302820f5410e896281270a740a083d5043a16d41ea821d02d6089c049822a853b145c0a0408d811a080c14e42bf8aa214ac00a8013065a0dba0a0c2bf075205042a182ed05ae1efc29582ea85af0ea40a0854305da0b5c10e843d088e00142ca42d78282150c1d485a703aa06bc03d82bf05ae0bb643584470f890b5e2a183a905ae1efc175c2d90af50b5e10e8439088e047c046818c857f0fd421582be8283050416b82bf87520bac435821d08360b4443680050b46147c2d485a7057d0bae0c8818f0f890b5e0a0821d0266108c2158783112e047c0b88217031a169c1ed82b5045505be16b8876800b085c0c580048283111c1d481410a8e14ac005801500261f1416c816e828301541d485690a3e148c03682e7043a015443b814100f60b6421188ac85b3085c0c58910853b19ec24e829d01190b5e21588a08563009415842d18cca290a012c2a505520092162c12705b6154a012c51f0b4a0ea402a829b088e09bc01287d505be298a160c42d06190afe0ea815f0856063421c89630f890ad6103820301050ac628b83d50cf624c20a0c50703460014118849902821b3214ec1d504550a6e3dc8aa08533068c2ef8191031e14ac256410588fe041434f40958bde117c2268ad108f2191a03cc05509ca153c03c86b50a1a025214bc4e714a10a4e2178054852317cc0d0873f0ede2a8c22687f303421cfc2f9876f15460b7c0fe428f8002022a026c37506de01341f0428d83c2054c08382c084af0d6434a413f88fe1a7c09f844d0489041609f8244818f041423d4097809a0f5c02c8096817b031c05e871082d7095c5a1411183aa08c2030c11100c10436088810c804305ac010428388ba0082138c45b004109be225802080b30164010405d80ba0082063c0c70041034e069802082d305a4010426d88c6008205ec0bd0041030e061802081930324010426388c20082083c1070041047608e80208207040c0104105820a008212ec6490d0109463248496848b192424940b38c9202ca120c6490b1908ee3248494800b197400242358cc20012118c65f000908ae3318004844f122c00242258ce60012111c50f000908661878004842b0c440024207860e0012101c305000907fe246800483f3146c00241f5860200120f8c303000907a632b800483ab160c00241c58afe00120d7c369000906b632d8004835319c400241a78cda00120d1c50b000906463198004831f18c4002418b8c1a00120bdc635000903ce13880f2829310940a44139832204e20bbc02d0d05017e2f7805e81df14ec07741758c3a19320b6c5fd0d2d05962f78786816f0be405b41638c7223d20aec5f302d902a62fa80a882af17b426a415384e61eea0a3c2550de5015e12587a28083015c0204143897607fa095c509025504ee0d38292826710cc0fa41278c82001a08fc007106d04660878842822f1f5c16a87f8821f015400b40ff883203fa06fc15d0041029e2f9856e81031214002407f800e10b401582808003000416b802108c600ac22e401d8cd60012000c2d700420b64000889500560072000c31b07a20b5c010807f00020b6416a820707160e540f2847b0e8a040c053407f85ae008416a831b07a2081c16c87d507ea01fc0ab873b00ba182404081e501be01f4039810306160ae408f83b91701037e16a831b07a20b643ea83f505ae02040f28021040e055c053c73b00ba059203fc0d301861cea019cb1505be00040104031806200cc1ce874080df17ec540400f89fe05d43a184a909ea003c08c402f80e608f402b819f042500ae2138007863600ac0038116805700ac003c10f000d00ae01587e7005e23dc0438207035a114423287450e6d00be03f87e6803707141064007800e23dc00d40078036001c002802f005619ac16a8756803700ac003800500360f1a017c02b000e001418d8163003719ac00d88a0805700ac0d4802b05aa1f9c0a1802b000e001416a87e3078d00ae44d802b0f0601bc27b84a9014e037c00b824b0546200c504871512ce0aa43f382c3103a01fc1038737135a010c0cf805d0ebe2e5401740df913600ac3c1806f0b96029c25484f7179e1c544b382a90fce0b0c16b881d0042081c39b89ad0086)))) (q (q (ReplayFast.packedGroup 6 0x1a41914005800a115400740219356182a007c00f00420b6c0174021801e011400080830fe606b40028133004208740464021804206742fb82c70a3220a40a2807502f607840a9821500ee08f41054083801e011400282dd05be06b400080fb0042182a022c00f010601143c740838552020c3f98001001d020e007804585be00be0368004804317dc06a8518800b003c010800505b60a0a002c021023e10b414082a30042015400b800f00ca047c216828103be00040028bcf17c5001600e821711d200140c58235045e057c0c683c10ada101402a801709fe1c4c38d88f30d42166c297802f008a020c0ea82a906ba14fc194402f803a085c4748005031608d4117815f031a1164224871900aa04541ef82a902a600bc38741df801e047c010842d03be0a02010c00f023e00840fd842d05ba08620fdc021001e00ce16a82a902b10086019800f023e10b410c800105be0b243b882d100421dd2019c00f006603d615480f48067047c21582df0552000416487e10fb200cc024402183f600841248096811b092c04686e883bf0aa413040ad83be02b404142618002261a024c12103be02b411e808300b20f5c024412985ca1f6a007c12908aa0984007829385ce210a130c06d025304a43bb8259885a047a122c4ff002d089e17087da822b015400e88e90316085c002823508b208bc35d88e50229037606e88428253003c094884305060b8449d4129801e037615482e30fb5003e007884308aa047c531800f1086007409487db050623a420d88390316085c0028235045e10ac4188045010608541dd4081810208d2007c293053a096403282a90eee003c420821d048a2652007c4ff001e18644ba85ff0266089c41c400f8a6e067413c882d0e8e1c4c38a88ef12ce0b4c409817b08e2263c14f87110ff2003c373860104c20374564429d84b20a663ed82978c76032a149c06d04b10a36300861284fb0aa43ed425984b2047a0fdc26703f5096612c82a914c5096631d803a84ab06440c787b8825317c4094424588a608cc223829a8467063c0e2800484330a043c7420582f608ca0fdc1fb03be020a0b7c56d000904460bd8219022105360d484e7052e0e840a6406580ca1fb410288bd05ca05ba0fbc2550a0e07da11dc06903ea0f3a0fbc22503ed05be0b7823b12a60e0a11dc16f047601b444d423b840a22f403281d70fd90816102883d02df01940b742378a42147c384423384e60a32116c3630a1213b425984ad0382147c120410783ea041c3f5422786c60b62102c20508aa0aac1c14205840a226a032c065054a20f2100c17b04560aec11a858b034507ee13380ac82072614081808283ef06bc2da83a107b60532064c1690105019606482db00c9032615487cb0f1210c4036406583ee17dc0ce806501920aa414381ad0f11019616f806483bf05ec10a81de815b05ec10c80ac80cb07dc03288bd08be05141348139089a25ba032c27900ca0aa43c481ad0a3107de15487ca8193032406a87ca83bf040c15e414d834606bc15a8299029907561138bca80eb05ec03a41cf844e090a0e5c217046906b62f480fb063610b408f828f04d609a40d687b68393111c11641ad8d4e04ca0c9c27504e61c3a0a8c351034609f42b38223031e12b40028364829b06bc0d48230815b077c15d409d90ee22f428a8351015a0d1c456815106a221dc28a809c815b22f443b814d115a02b40a8c0ff083622820a6c8bd021205443c7414389fe13ec28188bd10ee05343c78143084a22b40a8c36302a21f4a0b8c5d307e209fc1984151839216120a6c50310ee13fc45e80ff114213ec0848c0c828713ec27f88bd06a213cc2818877013b0d1c04e412b88621e3a056c4250f1d018603080ad01eb00043f940ad80c202b400080f505261f8207ac12704da0c6c09382db01ea048e12e845481eb0c6c52680bf8bde048a056c14d02260184056817100022c3409385ef01ea0a8c05f40f587d22c9c082869f02561424431833301e902fe09380010fae0bbc2f783e9164e101418d826d02a218bc157894f0e261c7416d809111d6117c328831f0aae08cc226815306fa12043a980bf0306100c19a814282e301840b7c0010fd902b609380fb015a09b2091c45f071e11342a6837c80eb17dc03a87c080c30184091814c82d70aa4186415584d2064a0a6c455024d01c603881048287004c093831b028605b4453882301da03ac1f18201048a2e6c48b4143825602ec40f411b88a62d8203ac6e70289018603082a900df04cc3c740618bf6053430c871512ce1c7447587130e5223bc45e8127055230041778075063e08cc0308017046e01bc0a280d5058e20a42b080390c2201dc30d815280c308cc1b58061023501d63c7814302aa01b2030c31b03ee0c74154829f00de035c0a280d5058e20a401c86a50e561564030863900ea01cc10086e680df17dc14f880f0bf61f0428c882900960964037414d917a049c27f84f70a02005c08dc11b10ed050e0a6899a8237046c2108431115a18b43c7411b855214f404ec9490f1d024e012818d0b6610e411d81ac804b024c02a808d004a1cac2c98143013a210c09382db00d9027604e8055004a024c395887702de01b408d843305561e3a08dc05505b6210a049c3a9004a0234297861d0c7e1c9c48f89d70236024c036816b0396) (q (ReplayFast.packedGroup 6 0x21c40740458042000c21682190546045c01ec2ab003310b410c400385c2000c009c08700a5000e03280130b2600bc0c4853b000a17ec30c871512ce131425586c901de006438988ef0e361a84073832b04b6279c2de80b5015e106c001868d0d7e1aac0dd80e88043011401087e110ee1ff415183f7010d0086022803d0042004c00280650a7606242b5842708420a844078803027e2012022c0450fc201d443b4045800a108401e80610026164c0178065084e0254022873d0fba1fcc3f4813f006a275a022c00508420a2400980650a7606242b582cb010e22b441482ab008902560c088a0807b001403087db000a018403a88428027025400982e7007a0324036811e819310b404a80c88027005c01e800500c20464009813301b9004e01e80130562051a06ec03d000a018408c8013054e086201ec013054a004c154803c81b70aa401140c9800a05ac0094095854a004e00980c9012a182a064c0130c16004c00280fb00c20932049c2a10045004e17080130126182a056c5790a39024e0098093012b0aac24f40938026001403087db0fe21fcc33b8055012a2592009c2e3002502060fe8104808b0fa42848363020a1b7c20940138026005c022821900aa01ce216805380da2282022c013084e021c095403d800a008e218830c8027005c155800500c2210c1048052800b008c15280050862004c01e8023055601061728770807b0014009802301260114032808100821e0c3b880f7048e186438a89670e4603241678775007a005c29b826300e623341f4829480e707d40bd85d5020e0aec0f2899c807b07d40d48073007a17740b480ac81930b3c0bf40818126008c03284f70a0200bc06d88de8027032406e8013008202043c740ab81561a12070c1a306ce088c25e40138126008c0d388e90bde0ef4207845f089a002c00980150ac60cb4020837b08050376020841d0009036e0d7824f0299033606d80e108fe22b2064c2a50045024e01182a500820014049860b05c604aa049c041000a182c03ac427010d01ce0d4817b03ea04441918235026a0322020c2ab004500ce134832c8047010400288510552010401982270045010601982db004500ce03a8023000a00cc02082dd025501060198851000900ce011803301b9008e03980050126010447482c7004600ac22f80c7019a113414d40cd833a17bc0668775035a0a1c09c8144819b0e54238898f02a60e4a063c0010c15008e00082c70056117c15487d900460aa42f788e9072a15340f281530c8e10bc3f084210442062c1f48b2703260e4c0cb81e90e31008e2f7844d1546005401140bb84ea031a039c041000a02ec4288613158a005c2ab895b11d20a24213811f02ca113422f86b1038a16442d983dd00e62394118822b0316124205dc00508620014210877701260aa43ed8045023e001441c8613017603341668812819b0194146895d0e2623bc022811f07d201042f780eb019a067c593840304ae1ac2075c8e908be0aa43ed825b07d2062c14680eb1682054c3738bdf03fe0ba415b40eb87d217bc201844d0d620cd40a9816d0e22060c075823d0ea502ee3bb80a5907218b451e4093808201d6022805384da047a022c427000901060028431008a010407a878e80830114002806500a600ac02084f700ea02940498770814b158456540938a0201d43be801709ee06bc0498773038613bc466409384f20a24156407585be13dc00b82a900020b243ec826303fa02ec55140418056029400b842f05be010429782a9000201d2020c00101260004020407584960b243ec817b04c607f455181c503ca01d2029c045000a0194029802b014b0004049c771033a0b7c1fa83391595014e00084ff0a6e00ac217804185be0aa405289ab0fc20b24504804f0fb21c5410289670e46098c0fe8041154617541ff80c708f60e4c08e8052808b01940028045010310c4002407782aa2dbc14340458eee0aa442187db05ca01143ed8427023e0f444ad801702f6098c0fe8aa10d86151c0e28075841e14b402c85e701590116213811f108604a43ed87770a6e13fc146895d0e2a259c39182cf102601142ea80ad04c6092402c81fd0d862ce437f40458eee0a344ae8715014a0112020c205014a0a542f48563015a0d2c02040458e46259c29b84ff08420ed414a40238016004c3e8400f844a01d40e7800e800b008c002822505560a0418d8148805f09140324023800a008c155878f005e08942128045115a063c0c581ca80cf091c007402f800a0ad401182ab0f1e089421288ad042e00ba011c077000a024c01182a501260aac041817b044a076c01e82bb02c217740408066812708940078093048d01de03b800503ea008a03bc00500ee024e152808d8556020e171860a80ef001415a82070486080c0f881f5044a01640418077046600940f94077800a08940fa81f1040e0ad403b8083054a059c0b98065002e13fc29b895d0e2a1c6c39186a1031a0f0431f859b0c3605ba041c2a504860aac0b9808302ce019400b853712ba1c543918093011a18fa049c8d50ee102363108b5881070f6c049402385a6008a03bc00500ee1094152821703ea207c16787e880ef0aac15281f508761dd203ac22502f608ec11a85dd0401019e112817b03b60aec15c82750219011621681c9114100be0338132801f) (ReplayFast.packedGroup 6 0x12e2a78002808b069400140418bea000a01ec5ed000500e61a28002806b0d2400140338a2a000a017c5f30005004e0098039007a0aa41868777006a000c1a885f30a0a25a40d2802f09a609ac0194035861a00d201ec2a50073004c3b882ab02b2000c3ed8505052100be00183510be614140d2802f09a616141b2834f04aa0c82012c00306a217cc0124035800606ac0d183510be614144b486c50e7e1dbc14d819107d60fcc054832c805f000c0d183510be614140d2801f09a612b41a781af0446159a012c4d3069e0542009c0030116264c099400f83ea003a006c0a70005001625d8003800a000c020882c800b001403082df0025000e0258025006a00f442180030072204a001c5ef001a000c0178004807b0b940094039859a004a012c02504fa00d61558025801a1074006800501260092017c23904ba02fa012c025001a00142fd800300ca00f401c82850ee61cc402f842102fa1e143c6802f12ba10bc3be8035027d00f6009803905ca1e3a012c00d000a008c00684311269004e02d8013004a0a240224025800a00340098113007a009408f80030fb606742fb80d504ca0a1a02dc001002600940068289000a184c0114045853e26aa009c03d004a047c136806300ca016c27b802500260112031c025008a019429b805b09ee001400682510bf6005c03186190e2623cc3948001085e01942a085350a5e00142fd800d000620c42c8856d0a7e11dc5c34063800a009401c830d008a019429b80170a5e016c00682510bf6000c03182a90496253c3eb871305de1ca40ba856d0b5e145c5ec4063804a011403285370a5e00f408f80030fb6256c2fb80d5033a01dc02e821280b700940068005007a047c01c830d00b6000421080a480b70094006803d023e0aa421087e90c5a2f62022c00500c2210a020c03905561de2012c025007310c40064025804a00341368044804b016c001831b00960aac398878f054a1dc401c82cf0f1a1dd40208247072a151c31b81e5004a082c107819f00b21c9413a81b880b70aac00684210f0a00f43c18981001a0204002404b808a0032023c0d301861c92020c26303fa267201ec427001900662ea85cf0f56040a006c00d007a047c155800d007a047c03280190a0200bc03a886a803300f400687830032010400288f11141010601e800d0032228408f852f073e051c332401980320a0a01fc05d0e1d00f601f8005001a049c01e87db03ae00140068127007a00641418842807b00f401f875b038d00fe00282a500f9006600c800d0082228401f82e50fcd00fe152803e808300fc001800d0032091c02a8679054200bc1e382ab10062da436482cd030620743a9813c80330064002800d024e10b411f4019885a011c0208019008f0aac01fc047000a00340938747105a047c2fd806500c61f6c05c82e5023213fc4eb87130e3a1c5438d88f30e521b2c37789670d42012c12d8979059a2c4c20d8b0f1072022404183e7010e0fe402d84c1016e00fa044c0050bf6019431283e5097e1c32043c3e707f210ac19a874d1061020e0328187000a034434386070a6215c40e68ab70b360224292405b84b61ca4479806509fe001400681270e8e20b408f85fb095215cc538857500b60f9c39080990c46038c14580e509f21bc42dc405b80ca12a40c38003000a034430386c10a62188c0ee80ac8097001400681270c25011e002800d00a500fe001800500ca12a42b985750d65009631b8152801b00940068087000a0aac06d400d804a021c00280db004a0194041800c802723c4002400d804a0a9405a800d0542004a006c2a10019004e0028065137a1c4c4778455101e20a417989710c4e04c4025400d8432009403284ff000a0c6c057836b07ea000c22a82a50ece218440787f313ae096c389871d0e3623bc47986cb0d42003400984a90ae62cd4538857501460d740db803f05f21acc2978539008e060c0b680ab0d91011e22a8247041607840ed8091160e016c39d8047069612841b840918e5e1cec08d809e807f109404888ac80270094002806509fe275c38e869b0d961c4c47780af08aa0a943f988610ece000c2fd824709da033442582f905ee01b41ce81b304b6003405889790306061c0ec8013007e052c07e40af815e032415480e701ba06c43ed40e7852e037600280db80c2115442140c9855602be0578133043102d622a87f2815f0094043c065010713fc61780048073019400285fb12ba1c6c35087130e5223cc27f85370c3a000c25485730d8e042c55c4025810606c4043802501060aa414c4025810600140438017061a02bc01281b1132900960d883e90006092c02a80cb0fb60674353806d05a6204c4c78711004a00e2057c005010e04cc1864095828a1c42043c2ab010607440364083802e00140308119055601543c787a500eb00940a34045884e0dcc08f4021845202ca001c003054a0082001c00301060aac010c0450006008403a82e700d901d6002805384b20c32022c00500460086080800280270edc1bf86870d7a06ec5eb40038042001403088430026000c22a811e8007000c009801880070aa400140138026008615280028027001406d80038006004c3f9842f085611543f34013885e10ac17080128007000c00280611276182a001c0210006011402982a1000a0184043884280a7))) (q (q (ReplayFast.packedGroup 6 0x14024800300520a9408f810f024a2904002800300520124152811f021e049402a801f004a25ea024c029000a017402480eb0006116401e80e500ce02c4044811f08b210ac22487c480cf0194001811f00ce106c000883880cf000c4c3811e80cb1a8c038405d80520014024800300aa047c00b81251482000c02a811f002e049401e863b01ca03d42168219083603c441c4049855600a40028281022e10b40018180801b19e408a4005800a0aa40018029000a0034152811f003e010407580e5008a021c1d2841b062a012414d823705a10126001811f034606441f780a900e20b42006c005054a000c03e811e800b000c002804905ca0032024c0030fce296400180650fcd003e137827115450036014800d00ce0124007808504f602141e880030e86047408f80eb0856000c08f81a3083621b410b87190db2017405280f704de1f12042c00314b2047a03ac00305a2047a002c8a108560012033c00d0006012408f806702b2000452040678006047c064844300750126155800f801a000c168800307610036014836b001a003c033804900ea02740028003023e106c0f1407580061f54001811f085a2b2c3bb404980ce03ac072807504f6013c10280490baa09d407a88da80eb019c13d8003023e081453480718346039410b836302121032033c003023e01962168771013a261a007c029001a004c06f836b06360aac002800f00b2182c0eb800303350166112824700ce025c15a400d800600a400680590002019404e806a80cb000c02940598006047c07587db02b210b404d8443023a017c02783d50b8e092c15981d8801b000c155800d038e1f34075805906d61d6c002405980060394450881d0f0618741798425112e14241b186ce801b00a41b5800d011a0012006c31b00060034040808b000a09bc08581d70f7d00e601c80628053109c0144013834607e4009402980061d440018019013a288200fc041008a007a00cc0030839003608e8247001a084c02c8018804b0394116400d823a007a001c0650005002601680288007002422a800d0552000c004802500ea0d940d1802d005e0394075809101aa12b40df82230ac6040c04280a701c601dc0388276810b113400440758006068c004802d001a00bc07283e9015601d406780c10152185203ac00d0012039400181a3089a00941f480ab005e00b44af808500e2117c13b8089044614b407280eb01ba07aa038c27304ea10bc36c400380121154001800d01fe233a001c009001a01c403a82a901d62f64001825d01b6113407c837c810b045c004400382fa000a009c1c101d10026004807504f6004a028c08101162b72004c01301ae002441482c300ea210a004c009034600bc07280eb01220474086874300a2058c196407585560032032c2a30019002600682a30011009607f800d804a0194006402980ee02241cb400d8026003401482e30f1d00a60898029004a03940e180eb010a04740708191012500a6012802900cb00b40424029804a0254006c013004a000427582a1038603f4075800d01ce021404c85270052019403a884c80cb13ac01780e502020194079836482270a8401240f381e6029a04ac2a10619009604a802481a7046408980d3024d0096012878f0f4a00941b58004812b025422a40d381b20cb42008692804b18ec00982e30049016e02d8016804b04740098279055a04fc04a8009044a034c07581f7004904fe04a80e501d6111c0284095919a26ec1f483c9026900260098009012a04ee0008842812b004c00480cb0026002413d811d01a6025416f8a3c80a300bc04380b9014d002615580130012203c02888c302861e3c09d81830d9210c40de413b801a1e3a028c00900a102fe09d813280a304ac09d806e801b034c099400980120b8c0094009801a035c08e80130f1e002404a82cd1052039401780eb0122043439d80bf04ea257c4a4400981a600bc00480eb048e02e402840d7823a004c172809480a303ac0e9876b00a2090204ac02f021a03ac05c81fd014d01e606b80788127029c14d8081012501e60628094800701e4001413d916e000a084c171000502760848002800b001404e413b8436000a09cc7e50005036606c8002810b021400140ff81fe000a09bc177000504d60bc80028263057400140a98152000a093c1570005023e0478002823b0684001411b916a000a08cc55d0005045e1938002822b087c00141138f7a000a088c757000500de01b8002821b1b14001410b8f86000a083c645000504161d98002820717040014101931a000a07cc0f9000500b6016800281fb0c2400140fb871a000a07bc211000503d613f800281df097c00140eb8a0a000a074c7650005039e3d78002803f007c00140e586a2000a071c6ed000503762c4800281b71ad400140d58e66000a069c585000503463c58002819b2d3400140c989a2000a061c13b000502fe1c0800280af015c00140b98ede000a05bc587000502d609b80028163102400140af829e000a056ca57000502ae4df8002814f212400140a584a6000a051c7010005027e370800281331c7c001409390b6000a048c9690005022e2a5800281131524001408789a6000a041c195000502062af800280ef156c00140758996000a032c4cd0005018e26b800280c312bc001405f8aa6000a02dc5130005) (ReplayFast.packedGroup 5 0xe2c01040238016000c0038389072a0d5c059804f011d006e0038003023a010c013801b03b1007e21380198016001408f400b801a0064005845480330064000800b093500660058455000a002c06587da8017002c006c2a9000d002e217800d001600043f0400d81fe001a005c005000e000c0778830800f0064003802300320034012801f0432002c16e802e803f00640d6801f004500964dd8023086200a450c400780fe001c0574023818e0066002877704b200140128023003200b41494025800a1ddc0128258805f00140ce8035088e04c401b807915fe024a012c005004a00643bb8133000a004c01a8447006e2a82016c005001a24f40178136804b00143bb8259000a006422a8843000a04a4011c0050eee0064036825880330014428400d800a0c3412c8005061a008c0068019026600140228041020a009403c85e7050d00661478005044d0036002830d001a06b40038019003f02d40994019818e0036002802d061a003412c80051082000c002801f108613ec4eb87130e52180c36382e900820a7c3fc801910261f0403c809f0dce02840c2400d800a0c3412c80050fb6008c01682cd102600c40068123022100c600287db05ca008e0028053004601b2016c005061a0964002830d017e008e0028022801b001409d87f2800b0a94002400b800601ec48582d90281001615581c7001600341708283000a0b8c037400d805a002c00681c7000a0b94037402d8016071c006800500da01bc002831b03ae0ec2005c2ab1376001615582a5000a002c140802d001a10b40c0402d88aa001200fc11901a6036409c813c8017107401a80050066002c08d8033006a113422f852b0099002e01e804b08be0334226800a800b0aac152801f0f1e1f4c00f802d000a00d422387f300660b84028811d00c5007e15582a5003d00b615588cd0256107400f802987d21a9c09a80c5027a009602280fa803f07b4002c2ab054a001200ccb7500050016002801900e61e3a00cc0050c160a8417180030032005c4ba87130e3623bc39486a10eb6000c01880690032005c27d85fd0636016430e85730d8e192c097801f0a5e1b8a00fc013023a091c019820b00c600d40f3826f0da1006602f8146800b0aac002841c8027047401980810071002e2ec85df0bce01841cb4005820a10c446680470269000e00282a3000500263f982df0fb5000e00480750012002c00c8003023e0194534400b8006014c004c2a1000b00a4002804901ca045c022801f01a201dc04480250346004c00481ef00ba00b41968449001500b6016803d07e6041a02ec04501ca09a40964009807a099c2248008804b)) (q (ReplayFast.packedGroup 3 0x49400c40058016006400287f3000e000c092802b02b211ac08e8af70fb2081400780f7017600fa003c01f000e0a0c00287db05c2001c00f8019000a047401e81b5017200cc52040078016001401d40038006004c00b4003800a066400580070056000c00280010ca6002405d800e800f0014421801f0006002c00c8005000e1f6c00882e500d6290409080bd01da2fa2001c00b002e000c02a802b000a006452080050096030c09e8711010602b2009c2090031000e002819900060a8c00340038016005c02f805b023a092c05b801f00360cb40ad80570b62087401180030026028c00a40038016000c1d38357041a) (ReplayFast.packedGroup 1 0x34003800305b6001c00582830001000e00080070016000c004801d0229000600380010009002e005802a8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h44 h58 h60 h64 h84 h92 h110
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4040,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1106,(R u110 Z2161 110),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z332 71),Z4119,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1312 u28 28) u58 58),Z2404,(R Z3315 u124 124)⟩,⟨(R Z594 u108 108),Z1583,(R u60 Z2661 60),Z3820⟩,⟨Z859,(R u37 Z1882 37),Z2837,Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1163 71),(R u60 (R u44 Z2229 44) 60),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z424 65),Z4138,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 (R u84 Z1425 84) 92),(R u110 Z2475 110),Z3385⟩,⟨(R u7 Z710 7),(R u92 Z1637 92),(R u101 Z2732 101),Z3868⟩,⟨(R u84 Z903 84),(R u101 Z1934 101),(R Z2885 u64 64),Z3968⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4075,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1212,(R u101 Z2313 101),(R u110 Z3192 110)⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,(R Z1498 u94 94),Z2560,Z3521⟩,⟨(R u71 Z751 71),Z1734,Z2770,Z3905⟩,⟨(R u84 Z950 84),Z2011,(R u57 Z2924 57),Z4005⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4099,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1251 57),(R u110 Z2373 110),Z3260⟩,⟨Z503,(R u30 Z1517 30),Z2620,Z3651⟩,⟨Z794,Z1787,Z2799,Z3928⟩,⟨Z1054,Z2061,(R u121 Z2940 121),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1123 u94 94),Z2188,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z344 7),Z4123,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1341,Z2415,Z3321⟩,⟨Z637,Z1590,(R u84 Z2677 84),Z3829⟩,⟨Z882,(R u101 Z1891 101),Z2850,Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1171 71),(R u44 Z2236 44),(R u121 Z3132 121)⟩,⟨⟨Z440,Z4142,Z440,Z440⟩,(R u92 (R u84 Z1434 84) 92),(R u57 Z2490 57),Z3403⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3880⟩,⟨Z907,(R u110 (R u101 Z1939 101) 110),Z2889,Z3972⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4082,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1220 84),(R u110 Z2358 110),Z3211⟩,⟨Z478,(R u30 Z1504 30),(R Z2567 u58 58),Z3564⟩,⟨Z765,Z1752,Z2784,Z3910⟩,⟨(R u84 Z999 84),Z2033,(R u57 Z2928 57),Z4009⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4104,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u121 Z1270 121),(R u110 Z2377 110),Z3292⟩,⟨Z515,Z1553,Z2642,Z3670⟩,⟨Z798,Z1817,Z2804,Z3936⟩,⟨Z1067,(R u121 Z2093 121),(R u121 Z2944 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1127 u94 94),(R Z2219 u108 108),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z366 71),Z4129,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1364 u28 28),Z2430,Z3325⟩,⟨Z652,Z1595,Z2685,Z3854⟩,⟨(R u84 Z891 84),(R u101 Z1898 101),Z2858,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1177,(R u60 (R u44 Z2242 44) 60),(R u121 Z3142 121)⟩,⟨⟨Z452,Z4147,Z452,Z452⟩,Z1485,(R u121 Z2523 121),Z3469⟩,⟨Z728,(R u101 (R u65 Z1703 65) 101),Z2754,Z3895⟩,⟨Z915,(R u37 (R u7 Z1962 7) 37),Z2908,Z3976⟩⟩,⟨⟨⟨Z189,Z4086,Z189,Z189⟩,Z1224,(R u110 Z2365 110),(R Z3235 u64 64)⟩,⟨Z483,(R u30 Z1509 30),Z2590,Z3613⟩,⟨Z774,Z1757,Z2791,Z3919⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2052,(R u121 Z2932 121),Z4013⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4108,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1277 121),(R u110 Z2381 110),Z3299⟩,⟨Z529,Z1565,Z2646,Z3752⟩,⟨Z803,(R Z1866 u108 108),Z2808,Z3942⟩,⟨(R Z1074 u69 69),(R u121 Z2106 121),(R u121 Z2979 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1139 7),(R u44 Z2225 44),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z410,Z4133,Z410,Z410⟩,Z1384,(R u110 Z2463 110),Z3333⟩,⟨Z683,Z1604,(R u37 Z2703 37),Z3861⟩,⟨Z897,(R u37 Z1906 37),Z2875,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1202,(R u110 (R u101 Z2304 101) 110),(R u121 Z3150 121)⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,(R Z1494 u94 94),Z2537,Z3495⟩,⟨(R u71 Z745 71),Z1726,Z2765,Z3901⟩,⟨Z935,(R u101 (R u71 Z1988 71) 101),(R u57 Z2919 57),Z4000⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,Z1235,(R u110 Z2369 110),Z3251⟩,⟨Z487,(R u30 Z1513 30),Z2594,Z3620⟩,⟨Z785,Z1761,Z2795,Z3923⟩,⟨(R u84 Z1019 84),Z2056,(R u121 Z2936 121),Z4018⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1288,Z2392,Z3306⟩,⟨Z544,Z1572,Z2650,Z3778⟩,⟨(R u65 Z843 65),(R Z1870 u108 108),Z2817,Z3946⟩,⟨(R u30 Z1091 30),(R (R Z2142 u46 46) u58 58),Z2999,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1108,(R Z2167 u108 108),(R u57 Z3010 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4120,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1317 92),Z2409,(R Z3316 u124 124)⟩,⟨Z628,Z1586,(R u60 Z2664 60),Z3823⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z2841,Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4059,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1165 71),(R u60 (R u44 Z2231 44) 60),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z430 65),Z4139,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u92 (R u84 Z1428 84) 92),(R u110 Z2477 110),Z3386⟩,⟨(R u7 Z713 7),(R Z1656 u94 94),(R u101 Z2734 101),Z3874⟩,⟨(R u84 Z904 84),(R u110 (R u101 Z1936 101) 110),Z2886,Z3969⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4077,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1213 84),(R u101 Z2316 101),(R u110 Z3198 110)⟩,⟨⟨Z473,Z4163,Z473,Z473⟩,(R u30 Z1501 30),(R Z2562 u58 58),Z3534⟩,⟨Z758,Z1749,Z2780,Z3906⟩,⟨(R u84 Z952 84),Z2025,(R u57 Z2925 57),Z4006⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4100,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1253 57),(R u110 Z2374 110),Z3261⟩,⟨Z505,(R u30 Z1518 30),Z2639,Z3663⟩,⟨Z795,Z1799,Z2800,Z3930⟩,⟨Z1056,Z2064,(R u121 Z2941 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4045,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1124 u94 94),Z2216,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z362 71),Z4124,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1358,Z2418,Z3322⟩,⟨Z644,Z1591,Z2679,Z3830⟩,⟨Z883,(R u101 Z1892 101),Z2855,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1172 71),(R u60 (R u44 Z2237 44) 60),(R u121 Z3136 121)⟩,⟨⟨Z443,Z4143,Z443,Z443⟩,(R u92 (R u84 Z1437 84) 92),(R u57 Z2497 57),Z3427⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2745 101),Z3881⟩,⟨Z908,(R u110 (R u101 Z1940 101) 110),Z2896,Z3973⟩⟩,⟨⟨⟨Z185,Z4083,Z185,Z185⟩,(R u84 Z1221 84),(R u110 Z2359 110),(R Z3232 u64 64)⟩,⟨Z479,(R u30 Z1505 30),Z2586,Z3570⟩,⟨Z769,Z1753,Z2786,Z3914⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2048,(R (R u57 Z2929 57) u58 58),Z4010⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4105,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1271 121),(R u110 Z2378 110),Z3293⟩,⟨Z520,Z1554,Z2643,Z3691⟩,⟨Z799,Z1818,Z2805,Z3938⟩,⟨(R Z1070 u69 69),(R u121 Z2096 121),(R u121 Z2945 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1128 u94 94),(R Z2220 u108 108),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z368 71),Z4130,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1365 u28 28),Z2432,Z3327⟩,⟨(R u30 Z664 30),Z1597,(R u84 Z2686 84),Z3858⟩,⟨(R u84 Z892 84),(R u101 Z1899 101),Z2859,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4068,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,(R u60 (R u44 Z2243 44) 60),(R u121 Z3143 121)⟩,⟨⟨Z454,Z4148,Z454,Z454⟩,Z1487,(R u121 Z2525 121),Z3470⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),Z2757,Z3896⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),Z2909,Z3978⟩⟩,⟨⟨⟨Z247,Z4087,Z247,Z247⟩,(R u84 Z1225 84),(R u110 Z2366 110),(R Z3236 u64 64)⟩,⟨Z484,(R u30 Z1510 30),Z2591,Z3614⟩,⟨Z775,Z1758,Z2792,Z3920⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2053,(R u121 Z2933 121),Z4015⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4109,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1279 121),Z2382,Z3300⟩,⟨Z535,Z1566,Z2647,Z3756⟩,⟨Z804,Z1867,Z2811,Z3943⟩,⟨(R Z1075 u69 69),(R u121 Z2109 121),(R u121 Z2980 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2226 44) 60),Z3105⟩,⟨⟨(R u65 Z415 65),Z4134,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1393,(R u110 Z2464 110),Z3339⟩,⟨(R u110 Z685 110),Z1606,(R u37 Z2712 37),Z3862⟩,⟨Z899,(R u37 Z1908 37),(R Z2880 u64 64),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1203 u20 20),(R u110 (R u101 Z2307 101) 110),Z3158⟩,⟨⟨Z460,Z4154,Z460,Z460⟩,(R Z1495 u94 94),Z2541,Z3500⟩,⟨(R u71 Z746 71),Z1728,Z2766,Z3902⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57),Z4001⟩⟩,⟨⟨⟨Z289,Z4092,Z289,Z289⟩,(R u57 Z1239 57),(R u110 Z2370 110),Z3257⟩,⟨Z493,(R u30 Z1514 30),Z2615,Z3632⟩,⟨Z787,Z1763,Z2796,Z3924⟩,⟨Z1023,Z2057,(R u121 Z2937 121),Z4019⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4115,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1293 30),Z2394,Z3310⟩,⟨Z546,Z1580,(R u60 Z2652 60),Z3784⟩,⟨(R u65 Z849 65),(R u37 Z1873 37),Z2829,Z3947⟩,⟨Z1099,(R u110 Z2150 110),(R u60 (R u57 Z3000 57) 60),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1109,Z2170,(R u57 Z3012 57)⟩,⟨⟨Z334,Z4121,Z334,Z334⟩,(R u92 Z1330 92),Z2411,Z3317⟩,⟨Z631,Z1588,Z2674,Z3826⟩,⟨Z871,(R u101 Z1889 101),Z2843,Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2233 44) 60),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z431 65),Z4140,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 (R u84 Z1431 84) 92),(R Z2486 u108 108),Z3388⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3875⟩,⟨(R u84 Z905 84),(R u101 Z1937 101),Z2887,Z3970⟩⟩,⟨⟨⟨Z182,Z4078,Z182,Z182⟩,(R u84 Z1215 84),(R u101 Z2317 101),(R u110 Z3201 110)⟩,⟨⟨Z476,Z4164,Z476,Z476⟩,(R u30 Z1502 30),(R Z2563 u58 58),Z3545⟩,⟨Z761,Z1750,Z2781,Z3908⟩,⟨Z969,Z2028,(R u57 Z2926 57),Z4007⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4102,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1265 121),(R u110 Z2375 110),Z3262⟩,⟨Z509,(R u30 Z1519 30),Z2640,Z3665⟩,⟨Z796,Z1813,Z2801,Z3932⟩,⟨Z1058,(R u57 Z2070 57),(R u121 Z2942 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1125,(R Z2217 u108 108),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z363 71),Z4125,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1362 u28 28),Z2420,Z3323⟩,⟨(R Z647 u69 69),Z1592,(R u84 Z2680 84),Z3833⟩,⟨Z884,(R u101 Z1895 101),Z2856,Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2239 44) 60),(R u121 Z3137 121)⟩,⟨⟨Z447,Z4145,Z447,Z447⟩,(R (R u92 Z1443 92) u124 124),(R u121 Z2516 121),Z3439⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z2748,Z3882⟩,⟨Z909,(R u101 Z1941 101),Z2906,Z3974⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4084,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1222,(R u110 Z2361 110),(R Z3233 u64 64)⟩,⟨Z481,(R u30 Z1506 30),Z2588,Z3572⟩,⟨Z770,Z1754,Z2788,Z3916⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2049,(R u121 Z2930 121),Z4011⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4106,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1274 121),(R u110 Z2379 110),Z3294⟩,⟨Z523,Z1557,Z2644,Z3696⟩,⟨Z800,Z1857,Z2806,Z3939⟩,⟨(R Z1072 u69 69),(R u121 Z2100 121),(R u121 Z2977 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4052,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1135 7),(R Z2221 u108 108),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z370 71),Z4131,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1366 u28 28),Z2434,Z3328⟩,⟨Z680,Z1598,(R u84 Z2689 84),Z3859⟩,⟨(R u84 Z894 84),(R u101 Z1901 101),Z2863,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4069,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2276,(R u121 Z3144 121)⟩,⟨⟨Z456,Z4149,Z456,Z456⟩,Z1490,(R u121 Z2529 121),Z3472⟩,⟨(R u71 Z740 71),Z1712,Z2758,Z3897⟩,⟨Z928,(R u37 (R u7 Z1973 7) 37),Z2910,Z3979⟩⟩,⟨⟨⟨Z284,Z4088,Z284,Z284⟩,(R u84 Z1226 84),(R u110 Z2367 110),Z3245⟩,⟨Z485,(R u30 Z1511 30),Z2592,Z3616⟩,⟨Z777,Z1759,Z2793,Z3921⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2054,(R u121 Z2934 121),Z4016⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4110,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1280 121),Z2385,Z3304⟩,⟨Z540,Z1568,Z2648,Z3757⟩,⟨Z811,(R Z1868 u108 108),Z2813,Z3944⟩,⟨Z1076,Z2117,(R u121 Z2981 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1148 7),(R u44 Z2227 44),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z418 65),Z4135,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 Z1421 92),(R u110 Z2465 110),Z3382⟩,⟨(R u110 Z687 110),(R u30 Z1608 30),Z2722,Z3864⟩,⟨(R u84 Z901 84),(R u101 Z1932 101),(R Z2881 u64 64),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4073,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1209 84),(R u110 (R u101 Z2310 101) 110),(R u30 Z3167 30)⟩,⟨⟨Z467,Z4156,Z467,Z467⟩,(R Z1496 u94 94),Z2547,Z3501⟩,⟨(R u71 Z748 71),Z1729,Z2768,Z3903⟩,⟨(R u84 Z944 84),(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57),Z4002⟩⟩,⟨⟨⟨Z290,Z4094,Z290,Z290⟩,(R u57 Z1248 57),(R u110 Z2371 110),Z3258⟩,⟨Z496,(R u30 Z1515 30),Z2616,Z3635⟩,⟨Z788,Z1765,Z2797,Z3926⟩,⟨(R Z1044 u5 5),Z2059,(R u121 Z2938 121),Z4020⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4116,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1294 30),Z2398,(R Z3312 u124 124)⟩,⟨(R Z567 u28 28),Z1581,(R u60 Z2655 60),Z3787⟩,⟨(R u65 Z854 65),(R u37 Z1879 37),Z2833,Z3948⟩,⟨Z1103,Z2152,(R u60 (R u57 Z3001 57) 60),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1121,(R u44 Z2177 44),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z343 7),Z4122,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1339 u94 94),Z2414,Z3319⟩,⟨Z635,Z1589,Z2676,Z3828⟩,⟨Z873,(R u101 Z1890 101),Z2845,Z3953⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4061,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2235 44) 60),(R u57 Z3118 57)⟩,⟨⟨Z436,Z4141,Z436,Z436⟩,(R u92 Z1432 92),Z2488,Z3390⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u101 Z2740 101),Z3876⟩,⟨(R u84 Z906 84),(R u101 Z1938 101),Z2888,Z3971⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4080,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1219 84),(R u110 Z2356 110),(R Z3206 u94 94)⟩,⟨⟨Z477,Z4167,Z477,Z477⟩,(R u30 Z1503 30),(R Z2565 u58 58),Z3551⟩,⟨Z764,Z1751,Z2783,Z3909⟩,⟨(R u92 (R u84 Z998 84) 92),Z2031,(R u57 Z2927 57),Z4008⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4103,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1268 121),(R u110 Z2376 110),Z3263⟩,⟨Z512,(R u30 Z1520 30),Z2641,Z3666⟩,⟨Z797,Z1814,Z2803,Z3935⟩,⟨Z1064,(R u57 Z2074 57),(R u121 Z2943 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1126 u94 94),(R Z2218 u108 108),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z364 71),Z4128,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1363 u28 28),Z2427,Z3324⟩,⟨(R Z651 u69 69),Z1594,(R u84 Z2683 84),Z3835⟩,⟨(R Z885 u20 20),(R u101 Z1896 101),Z2857,Z3958⟩⟩,⟨⟨⟨Z87,Z4066,Z87,Z87⟩,(R u71 Z1175 71),(R u60 (R u44 Z2240 44) 60),(R u121 Z3138 121)⟩,⟨⟨Z450,Z4146,Z450,Z450⟩,Z1447,(R u121 Z2519 121),Z3467⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),Z2753,Z3883⟩,⟨Z910,Z1958,Z2907,Z3975⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4085,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1223,(R u110 Z2362 110),(R Z3234 u64 64)⟩,⟨Z482,(R u30 Z1507 30),Z2589,Z3575⟩,⟨Z772,Z1755,Z2790,Z3918⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2051,(R u121 Z2931 121),Z4012⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4107,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1276 121),(R u110 Z2380 110),Z3298⟩,⟨Z526,Z1560,Z2645,Z3708⟩,⟨Z802,(R Z1865 u108 108),Z2807,Z3941⟩,⟨(R Z1073 u69 69),(R u121 Z2102 121),(R u121 Z2978 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4053,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1137 7),Z2222,(R Z3050 u124 124)⟩,⟨⟨Z386,Z4132,Z386,Z386⟩,(R u92 Z1374 92),Z2435,Z3331⟩,⟨(R u110 Z682 110),Z1600,(R u84 Z2692 84),Z3860⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),Z2869,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4070,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1197,(R u37 Z2287 37),(R u121 Z3149 121)⟩,⟨⟨Z458,Z4151,Z458,Z458⟩,Z1493,(R u121 Z2532 121),Z3475⟩,⟨(R u71 Z742 71),Z1724,Z2764,Z3898⟩,⟨Z932,(R u37 (R u7 Z1974 7) 37),Z2911,Z3999⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,(R u84 Z1227 84),(R u110 Z2368 110),Z3247⟩,⟨Z486,(R u30 Z1512 30),Z2593,Z3619⟩,⟨Z780,Z1760,Z2794,Z3922⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2055,(R u121 Z2935 121),Z4017⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4112,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1282,Z2388,Z3305⟩,⟨Z541,Z1571,(R u60 Z2649 60),Z3776⟩,⟨(R u1 Z814 1),(R Z1869 u108 108),Z2815,Z3945⟩,⟨(R u30 Z1087 30),(R u44 Z2132 44),(R u121 Z2982 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1149 7),(R u44 Z2228 44),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z421 65),Z4136,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u84 Z1422 84) 92),Z2469,Z3384⟩,⟨(R Z699 u94 94),(R (R Z1631 u28 28) u64 64),(R u101 Z2729 101),Z3866⟩,⟨(R u84 Z902 84),(R u110 (R u101 Z1933 101) 110),(R Z2884 u64 64),Z3967⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,Z1210,(R u110 (R u101 Z2311 101) 110),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z470,Z4160,Z470,Z470⟩,(R Z1497 u94 94),Z2551,Z3505⟩,⟨(R u71 Z749 71),Z1732,Z2769,Z3904⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57),Z4004⟩⟩,⟨⟨⟨Z293,Z4096,Z293,Z293⟩,(R u57 Z1250 57),(R u110 Z2372 110),Z3259⟩,⟨Z499,(R u30 Z1516 30),Z2618,Z3645⟩,⟨Z791,Z1773,Z2798,Z3927⟩,⟨Z1051,Z2060,(R u121 Z2939 121),Z4021⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4117,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u30 Z1305 30),Z2401,(R Z3313 u124 124)⟩,⟨(R u92 Z578 92),Z1582,(R u60 Z2658 60),Z3803⟩,⟨(R u65 Z856 65),(R u37 Z1880 37),Z2834,Z3949⟩,⟨Z1105,(R u110 Z2160 110),(R u60 (R u57 Z3002 57) 60),Z4039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
