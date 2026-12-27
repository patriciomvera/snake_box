import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640250) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 14967070875) (lf 3408153)) (node (node (lf 5436088337) (lf 125358553464916) (lf 5436088337) (lf 5436088337)) (lf 66524816023593) (lf 1612349146718330950) (lf 3211601)) (node (lf 101715631349909) (lf 98531217821735768159698950) (lf 69826438291503) (lf 3539327)) (node (lf 1306066984232058915) (lf 14430150867) (lf 2056429) (lf 14227767324))) (node (node (node (lf 581639) (lf 16643981376) (lf 581639) (lf 581639)) (lf 26941055115281) (lf 14832804045) (lf 3309863)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 172627285327898) (lf 62129454243881) (lf 3277151)) (node (lf 18143888236565) (lf 1695949) (lf 13577312605488510992432) (lf 1105992)) (node (lf 56628003266595) (lf 119311307415701) (lf 9445881521099734106334) (lf 13892911144))) (node (node (node (lf 83572548509830) (lf 16107724912) (lf 83572548509830) (lf 83572548509830)) (lf 1466531) (lf 8265145767599913156766) (lf 3473719)) (node (lf 116558434312338) (lf 140200551833775) (lf 7315742763) (lf 3506535)) (node (lf 12819112095) (lf 14832771277) (lf 137455463973042) (lf 16644104312)) (node (lf 57727649128487) (lf 119311441649815) (lf 1157564758855909600) (lf 14227767340))) (node (node (node (lf 1187975) (lf 14228774996) (lf 1187975) (lf 1187975)) (lf 105015777091735) (lf 9445746397716005191840) (lf 3195205)) (node (lf 118209782210711) (lf 1613893) (lf 132507057873125) (lf 3252619)) (node (lf 35736342732817) (lf 1712209) (lf 206716307046456) (lf 123155503644696)) (node (lf 32438747488291) (lf 136904298930329) (lf 3227913) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 17046683706) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 53332555816989) (lf 3522841)) (node (node (lf 14026940553) (lf 139652204838996) (lf 14026940553) (lf 14026940553)) (lf 12416639129) (lf 135255904018630) (lf 3424597)) (node (lf 7969714099905612644488) (lf 57729796874311) (lf 140203907735783) (lf 1105948)) (node (lf 24741763391523) (lf 14430134419) (lf 2105565) (lf 15435874332))) (node (node (node (lf 1630343) (lf 1695811) (lf 1630343) (lf 1630343)) (lf 62125695672337) (lf 69825498701915) (lf 3424553)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 35738356244511) (lf 66528037642341) (lf 3408225)) (node (lf 10478164982626875818004) (lf 1794255) (lf 132507192107217) (lf 14227767303)) (node (lf 88859811120685952352403462) (lf 972894631594852500) (lf 9445881518900173848766) (lf 125355600674856))) (node (node (node (lf 24740957921293) (lf 17047249022) (lf 24740957921293) (lf 24740957921293)) (lf 1515699) (lf 1585320401457348688) (lf 3391803)) (node (lf 30238650343447) (lf 35738356228129) (lf 16846282987) (lf 3457387)) (node (lf 14966579355) (lf 15906611405) (lf 17114800375) (lf 92369177608216)) (node (lf 89464347826474012186542088) (lf 9076770979996205891734) (lf 3252619) (lf 15435874348))) (node (node (node (lf 1302663) (lf 15034081376) (lf 1302663) (lf 1302663)) (lf 9076653869361651925142) (lf 1876069) (lf 3227975)) (node (lf 7896026205551422750854) (lf 55530236715013) (lf 132507057823949) (lf 3473785)) (node (lf 53328528744465) (lf 53331750395921) (lf 140754200477912) (lf 136349643374616)) (node (lf 10994736881380318601250) (lf 1117015867454570648) (lf 3162383) (lf 131953610063926)))) (node (node (node (node (lf 2483101701) (lf 647232) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 51132995575837) (lf 3391773)) (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136901614297241) (lf 1108016365720617126) (lf 3424599)) (node (lf 1269787) (lf 12101532526851584983048) (lf 9372026984762366017742) (lf 12214255623)) (node (lf 55528088969221) (lf 51132995510293) (lf 69826438225983) (lf 11274649640))) (node (node (node (lf 40134925950981) (lf 14362001475) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446929) (lf 105784551419033653416149022) (lf 3162411)) (node (node (lf 46731190542357) (lf 139654083887216) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956087) (lf 66527500738601) (lf 3514795)) (node (lf 2214846487) (lf 1925339) (lf 1153054011731607728) (lf 15033171975)) (node (lf 127005875314855) (lf 188022797295686) (lf 17249067233) (lf 139649252048936))) (node (node (node (lf 9887797112474236461060) (lf 14362001480) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12349489300) (lf 1585320401323032608) (lf 3375425)) (node (lf 47832447049751) (lf 1441187619047604256) (lf 62129722712165) (lf 3285391)) (node (lf 1318945) (lf 663631) (lf 17114783975) (lf 10201071640)) (node (lf 96768366002312) (lf 136903762043093) (lf 3391749) (lf 12214288438))) (node (node (node (lf 1695919) (lf 16107044943) (lf 1695919) (lf 1695919)) (lf 1515577) (lf 1933541) (lf 3424585)) (node (lf 10330320810210796666888) (lf 97926681079912863791333380) (lf 1957999) (lf 3219847)) (node (lf 123705863954585) (lf 62128917192721) (lf 140754200232120) (lf 12214255644)) (node (lf 59926672416781) (lf 6376087579) (lf 3326223) (lf 548922)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15033172032) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695688749) (lf 14832853205) (lf 3359011)) (node (node (lf 1234000593027235859) (lf 126458870415456) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 136901614182553) (lf 57731273498697) (lf 3359067)) (node (lf 10404368998033204142098) (lf 876621) (lf 1974385) (lf 524295)) (node (lf 30239724216359) (lf 121510330785989) (lf 1720444884026638398) (lf 11274838056))) (node (node (node (lf 40134926082057) (lf 15301640259) (lf 40134926082057) (lf 40134926082057)) (lf 131953275027624) (lf 140202833862871) (lf 3457327)) (node (lf 10268876947) (lf 34638576148511) (lf 62129453998121) (lf 3539301)) (node (lf 6375596055) (lf 6241787981) (lf 2023603) (lf 15436144742)) (node (lf 8486285992611741450374) (lf 119311441748167) (lf 17249018097) (lf 1597484))) (node (node (node (lf 647185) (lf 16107044936) (lf 647185) (lf 647185)) (lf 1396149973103861782) (lf 123709890961617) (lf 3506497)) (node (lf 118207768879251) (lf 581699) (lf 62129722466349) (lf 3457393)) (node (lf 35736342749209) (lf 1712335) (lf 16577781943) (lf 10201194520)) (node (lf 1400875) (lf 136903762043033) (lf 3547567) (lf 12214403126))) (node (node (node (lf 2214731789) (lf 17046683727) (lf 2214731789) (lf 2214731789)) (lf 31339772715033) (lf 1892455) (lf 3195211)) (node (lf 10330428900450345582600) (lf 1630279) (lf 62129856897071) (lf 3408255)) (node (lf 123156108083344) (lf 132506252353741) (lf 17114816747) (lf 1597468)) (node (lf 3288719399) (lf 16846135515) (lf 3211543) (lf 1695802))))) (node (node (node (node (node (lf 1204359) (lf 15435874362) (lf 1204359) (lf 1204359)) (lf 91277957943850287122169894) (lf 9224371956933029675162) (lf 3424537)) (node (node (lf 82209907429036952849055752) (lf 126458065109076) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 66524816023577) (lf 1612349146718330918) (lf 3244369)) (node (lf 101715094446217) (lf 963883583311200390) (lf 110620845065368920025317422) (lf 10200743943)) (node (lf 11476983971) (lf 14698586323) (lf 2056413) (lf 14362001436))) (node (node (node (lf 1122439) (lf 17046683712) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 1008927827197329612) (lf 3326247)) (node (node (lf 14161207443) (lf 131956697071716) (lf 14161207443) (lf 14161207443)) (lf 1564735) (lf 66527500755017) (lf 3293535)) (node (lf 51129505521691) (lf 1679555) (lf 111225344864161882050265136) (lf 1695751)) (node (lf 56628540137507) (lf 121510330671253) (lf 9445881521099734106302) (lf 116559507521576))) (node (node (node (lf 92368641532038) (lf 16643981379) (lf 92368641532038) (lf 92368641532038)) (lf 1466515) (lf 9371954918371161129118) (lf 3506487)) (node (lf 1237015) (lf 140200551833759) (lf 7449960491) (lf 3539303)) (node (lf 14966595743) (lf 15906513101) (lf 991333) (lf 17046683655)) (node (lf 57727112241161) (lf 9076798002144061571270) (lf 3162371) (lf 14362001452))) (node (node (node (lf 1302673) (lf 14362001487) (lf 1302673) (lf 1302673)) (lf 105015642841239) (lf 9445746397716005126304) (lf 3227973)) (node (lf 6715326495144419672198) (lf 55530505183301) (lf 16175177963) (lf 3375481)) (node (lf 53328528777233) (lf 53331750395977) (lf 141303956299961) (lf 125354526933016)) (node (lf 58827026554915) (lf 1117015867454570708) (lf 3326217) (lf 123157516910646)))) (node (node (node (node (lf 1597603) (lf 548928) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 53332555767885) (lf 3244315)) (node (node (lf 11879587985) (lf 123159664394326) (lf 11879587985) (lf 11879587985)) (lf 16711622839) (lf 135255904018598) (lf 3473749)) (node (lf 7969822190145161576596) (lf 57729796874309) (lf 140203907735727) (lf 11274616839)) (node (lf 55528088969251) (lf 14698569875) (lf 1941725) (lf 16107044892))) (node (node (node (lf 1122313) (lf 1597519) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 69825498701911) (lf 3457321)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 69823350956091) (lf 62129454227529) (lf 3440993)) (node (lf 10478164982626875768844) (lf 1925327) (lf 1153054011731837136) (lf 14228185172)) (node (lf 100616656707747) (lf 990909030104334484) (lf 9408965512754617893054) (lf 126455112319016))) (node (node (node (lf 42334217707533) (lf 647240) (lf 42334217707533) (lf 42334217707533)) (lf 12416606357) (lf 12986944728738600452128) (lf 3440955)) (node (lf 47830836387863) (lf 11806208975238511067168) (lf 16040943787) (lf 3506539)) (node (lf 12819095703) (lf 14832738445) (lf 16712130791) (lf 10200907800)) (node (lf 89464347826477860678582280) (lf 9076798002144061472918) (lf 3293443) (lf 16107044908))) (node (node (node (lf 1433735) (lf 15301640271) (lf 1433735) (lf 1433735)) (lf 9076626847213796245654) (lf 59930162274341) (lf 3260743)) (node (lf 1253401) (lf 46734412128261) (lf 16175177933) (lf 3506553)) (node (lf 53330676293657) (lf 62128917192777) (lf 140754200477880) (lf 139648178307096)) (node (lf 11678343330) (lf 1117015867454554264) (lf 3211535) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 1695808) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 12839352759550854397980) (lf 3522845)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (lf 12416524441) (lf 1108016365720617126) (lf 3473751)) (node (lf 32437673631771) (lf 12101532530700077023240) (lf 8855513644349823500462) (lf 12214919222)) (node (lf 1368103) (lf 1531274456545656852) (lf 210015244632158) (lf 100066832859176))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 105785658223678075989245982) (lf 3195179)) (node (node (lf 46730922074117) (lf 139654620758136) (lf 46730922074117) (lf 46730922074117)) (lf 69823350956079) (lf 57731139051561) (lf 3539297)) (node (lf 2080595991) (lf 1053962173398220994) (lf 1153054011597390000) (lf 15033491552)) (node (lf 127005875298467) (lf 188022797295638) (lf 141304358969585) (lf 12214255660))) (node (node (node (lf 9887797121270329483268) (lf 15033172040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499191) (lf 123710025212121) (lf 3408193)) (node (lf 84022336846697872777953286) (lf 11806208975238511067168) (lf 62129722712109) (lf 3342703)) (node (lf 18144022470681) (lf 647239) (lf 17114783959) (lf 10201096216)) (node (lf 101166412513416) (lf 119311441764505) (lf 3449251) (lf 12214337590))) (node (node (node (lf 927837191354318982) (lf 16107823216) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953558569) (lf 15839568068) (lf 3457353)) (node (lf 10330428900450345598996) (lf 125908377247941) (lf 62129856929895) (lf 3416479)) (node (lf 123705863905425) (lf 101553310987325458780586000) (lf 2089211) (lf 475164)) (node (lf 11068262641749675245580) (lf 1558297154291458074) (lf 3490065) (lf 1597498)))) (node (node (node (node (lf 73735) (lf 15301640256) (lf 73735) (lf 73735)) (lf 35737416622121) (lf 123709890928845) (lf 3211559)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 1116994424628641944) (lf 57731273498665) (lf 3195229)) (node (lf 120407194820755) (lf 745551) (lf 62129856946257) (lf 1105984)) (node (lf 56628003282983) (lf 121510330785941) (lf 141304358887615) (lf 13087604776))) (node (node (node (lf 79791760533807327459983364) (lf 15302418532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 131953275027600) (lf 140202833862815) (lf 3359031)) (node (lf 117108257235091) (lf 69823216705591) (lf 66527500509225) (lf 3359079)) (node (lf 86441664369572614550798358) (lf 6241755205) (lf 2056403) (lf 16107044871)) (node (lf 8486322024707295297670) (lf 122610110881991) (lf 17249018081) (lf 589868))) (node (node (node (lf 647199) (lf 16643981384) (lf 647199) (lf 647199)) (lf 1396146674501730326) (lf 123709890961569) (lf 3522881)) (node (lf 100615985504407) (lf 1614019) (lf 59930162339885) (lf 3482023)) (node (lf 53330676293663) (lf 1695943) (lf 16577650871) (lf 13892780056)) (node (lf 32438747504683) (lf 136904298930389) (lf 3383707) (lf 12214460470))) (node (node (node (lf 5435957261) (lf 17047347326) (lf 5435957261) (lf 5435957261)) (lf 66524279136297) (lf 61029942616103) (lf 3244363)) (node (lf 88520954929301) (lf 56630687899719) (lf 69826572574767) (lf 3441023)) (node (lf 1335331) (lf 132506252353681) (lf 17114816731) (lf 589852)) (node (lf 7449485359) (lf 14832853147) (lf 3227927) (lf 14227767354))))) (node (node (node (node (node (lf 1335431) (lf 16107044922) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 1810525) (lf 3473689)) (node (node (lf 10805715081) (lf 131955623329876) (lf 10805715081) (lf 10805715081)) (lf 66524279021593) (lf 1612345848116068390) (lf 3342673)) (node (lf 119309428007061) (lf 1035941177349128326) (lf 132507192090855) (lf 10201653272)) (node (lf 12013854883) (lf 14295916691) (lf 17248919773) (lf 15033171996))) (node (node (node (lf 1237127) (lf 589891) (lf 1237127) (lf 1237127)) (lf 35737416605713) (lf 1826911) (lf 3375401)) (node (node (lf 12013756563) (lf 136354743648356) (lf 12013756563) (lf 12013756563)) (lf 35738356244535) (lf 66527500754985) (lf 3318163)) (node (lf 51129237069845) (lf 1794253) (lf 13577312605488242360368) (lf 1105999)) (node (lf 56628540203047) (lf 990910679573217476) (lf 9445881521099733975230) (lf 117659019165736))) (node (node (node (lf 15944059559941) (lf 16644595832) (lf 15944059559941) (lf 15944059559941)) (lf 12282388643) (lf 9371950412022486253726) (lf 3522871)) (node (lf 30238247673875) (lf 105015575691422) (lf 1630363545496281130) (lf 3178857)) (node (lf 10671579287) (lf 14832738501) (lf 991317) (lf 17046757502)) (node (lf 89462576903014139050622984) (lf 8191327264458147414166) (lf 3195139) (lf 15033172012))) (node (node (node (lf 1433745) (lf 14362992726) (lf 1433745) (lf 1433745)) (lf 7010591510958326464662) (lf 9445746397715736690848) (lf 3162439)) (node (lf 7895918115861830975622) (lf 55531042054213) (lf 15906726117) (lf 3424633)) (node (lf 53330676293661) (lf 62127843418185) (lf 136905775325369) (lf 126454038577176)) (node (lf 10994520702001000833058) (lf 1008925627905638552) (lf 3178765) (lf 125356540198966)))) (node (node (node (node (lf 106663500726406) (lf 1597504) (lf 106663500726406) (lf 106663500726406)) (lf 12819226795) (lf 53332555767837) (lf 3277083)) (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (lf 101717107875993) (lf 130857387475110) (lf 3539285)) (node (lf 7969822186296669536392) (lf 44535120437257) (lf 140203773485287) (lf 11275395112)) (node (lf 24741763391493) (lf 8043744303020015894674) (lf 140754267504860) (lf 16643981340))) (node (node (node (lf 22541666164741) (lf 14227767363) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446953) (lf 53332690001951) (lf 3506473)) (node (node (lf 46730922074131) (lf 139653412798566) (lf 46730922074131) (lf 46730922074131)) (lf 35738356211759) (lf 62129454227497) (lf 3473761)) (node (lf 1302559) (lf 1794243) (lf 1153054011731837104) (lf 14362001415)) (node (lf 127004935774371) (lf 990910679573102740) (lf 17249067257) (lf 131952670539816))) (node (node (node (lf 24740957888517) (lf 1695816) (lf 24740957888517) (lf 24740957888517)) (lf 1466517) (lf 1585320401457348640) (lf 3522875)) (node (lf 47832447000599) (lf 1441187619047669808) (lf 1126030764565946538) (lf 3195245)) (node (lf 14966579351) (lf 8707854109071898083468) (lf 16712130775) (lf 100065759117336)) (node (lf 89464347826477860678565896) (lf 9076798001593970114710) (lf 3350935) (lf 16643981356))) (node (node (node (lf 1433759) (lf 15302516836) (lf 1433759) (lf 1433759)) (lf 9076653869361651826838) (lf 13134568226422339960868) (lf 3342663)) (node (lf 18143619768341) (lf 97926681115943860034904130) (lf 15906676941) (lf 3539321)) (node (lf 53330676293649) (lf 53331750363153) (lf 1153058410315055288) (lf 11274616860)) (node (lf 15704899755) (lf 1794139) (lf 3244303) (lf 139650191573046)))) (node (node (node (node (lf 4630618117) (lf 14227767360) (lf 4630618117) (lf 4630618117)) (lf 1450033) (lf 123709890978005) (lf 3522847)) (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 16711622825) (lf 62129454243941) (lf 3490135)) (node (lf 32437539397651) (lf 12101532530700077006856) (lf 9372026984762365821102) (lf 475143)) (node (lf 30239321546787) (lf 119311307530437) (lf 210015244632126) (lf 11274764328))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (lf 132503030800529) (lf 123710025195735) (lf 3391789)) (node (lf 46731190509573) (lf 69823350956063) (lf 66528037642313) (lf 3391845)) (node (lf 6375596059) (lf 1679437) (lf 2056439) (lf 15301640199)) (node (lf 127005875364007) (lf 188022327394326) (lf 141304358969569) (lf 475180))) (node (node (node (lf 1179789) (lf 15301640264) (lf 1179789) (lf 1179789)) (lf 31339772698647) (lf 123710025212113) (lf 3440961)) (node (lf 84023517546408279781031942) (lf 1441187618644951072) (lf 62129722662989) (lf 3375473)) (node (lf 35736342749213) (lf 778319) (lf 17114783927) (lf 13087473688)) (node (lf 828759099802173576) (lf 136904298930391) (lf 3457285) (lf 12214362166))) (node (node (node (lf 1187857) (lf 16643981391) (lf 1187857) (lf 1187857)) (lf 35737953558553) (lf 1876164) (lf 3490121)) (node (lf 10330428896601853558792) (lf 116561924366530) (lf 69826572574827) (lf 3359103)) (node (lf 88521290481808) (lf 101553901283135817486237712) (lf 2056427) (lf 524316)) (node (lf 11068532859376786292772) (lf 14967087323) (lf 3391763) (lf 589882)))) (node (node (node (node (lf 188423) (lf 15435874368) (lf 188423) (lf 188423)) (lf 62126769446959) (lf 15101305045) (lf 3227943)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 172627486793770) (lf 66528037642343) (lf 3211615)) (node (lf 10604470418) (lf 876623) (lf 62129722695761) (lf 1597575)) (node (lf 56628540153895) (lf 117112149942421) (lf 140204310388927) (lf 11274879016))) (node (node (node (lf 79791760605864921497911300) (lf 15436636262) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 131953274978448) (lf 140202699612375) (lf 3408183)) (node (lf 14295408787) (lf 69823216705583) (lf 108807456308923179341512744) (lf 3424615)) (node (lf 10805829787) (lf 5167947789) (lf 2056371) (lf 16107233392)) (node (lf 1384489) (lf 135804653084887) (lf 17248952545) (lf 647212))) (node (node (node (lf 647215) (lf 17046683720) (lf 647215) (lf 647215)) (lf 11437260579666835849238) (lf 123709622460577) (lf 3547567)) (node (lf 118209782161559) (lf 1630403) (lf 13429734148749317144620) (lf 3506545)) (node (lf 35736342732825) (lf 1827023) (lf 9372063017957162926262) (lf 116558433779736)) (node (lf 32438613270563) (lf 123709622493337) (lf 3178761) (lf 13893025846))) (node (node (node (lf 5435957257) (lf 117661971955796) (lf 5435957257) (lf 5435957257)) (lf 66524279136281) (lf 57731273252903) (lf 3342667)) (node (lf 119307280507029) (lf 98530627489893313900199942) (lf 69826438324327) (lf 3473791)) (node (lf 2617548835) (lf 1008921229322190992) (lf 17249034477) (lf 647196)) (node (lf 3154468903) (lf 14967070931) (lf 3277079) (lf 14362001466))))) (node (node (node (node (node (lf 1335443) (lf 16643981370) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 53332555817045) (lf 3490073)) (node (node (lf 11879456905) (lf 136353669906516) (lf 11879456905) (lf 11879456905)) (lf 12416639145) (lf 13208364209916567142438) (lf 3391829)) (node (lf 119309428072601) (lf 8486466157489704943750) (lf 140203907735787) (lf 229383)) (node (lf 97867944738979) (lf 14698602707) (lf 2105581) (lf 15301640220))) (node (node (node (lf 1368199) (lf 1597512) (lf 1368199) (lf 1368199)) (lf 62126769446957) (lf 53332690034775) (lf 3408169)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738356244527) (lf 57731273269289) (lf 3375457)) (node (lf 51129237020685) (lf 1925325) (lf 13577312604388730732592) (lf 1695879)) (node (lf 88859811084653856798556166) (lf 990910679573217428) (lf 9445881521099197104318) (lf 123156577386536))) (node (node (node (lf 42332338626565) (lf 17046683715) (lf 42332338626565) (lf 42332338626565)) (lf 12282388627) (lf 1843297) (lf 3359035)) (node (lf 47830433718291) (lf 139650795946142) (lf 16040960235) (lf 3441003)) (node (lf 12819095707) (lf 15906480325) (lf 827477) (lf 10200776728)) (node (lf 89464347826477860678582308) (lf 9076798002144061571222) (lf 3227907) (lf 15301640236))) (node (node (node (lf 1695889) (lf 15033172047) (lf 1695889) (lf 1695889)) (lf 9076653869361651925158) (lf 9445746396616225063072) (lf 3211591)) (node (lf 7896026205551489900678) (lf 46734143692805) (lf 16175177957) (lf 3449251)) (node (lf 35736342700049) (lf 62128917192781) (lf 141303956054201) (lf 131951596797976)) (node (lf 10994736874783114616866) (lf 1117012018962530456) (lf 3195149) (lf 126456051843126)))) (node (node (node (node (lf 872488965) (lf 589888) (lf 872488965) (lf 872488965)) (lf 12819226791) (lf 53332555702301) (lf 3326235)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 136901614297257) (lf 135255433986214) (lf 3359063)) (node (lf 7969822190145161560200) (lf 12101532530700077023300) (lf 140203773485231) (lf 1105964)) (node (lf 55528357437477) (lf 1744981) (lf 2089087) (lf 17046683676))) (node (node (node (lf 40133852209157) (lf 14228676692) (lf 40133852209157) (lf 40133852209157)) (lf 62125695639569) (lf 69825498701855) (lf 3522857)) (node (node (lf 15944596496389) (lf 136355548954736) (lf 15944596496389) (lf 15944596496389)) (lf 35738356211743) (lf 66527500738633) (lf 3490145)) (node (lf 2214846491) (lf 1925315) (lf 9445818464107209818288) (lf 14362402902)) (node (lf 100617059377319) (lf 1761367) (lf 17249067249) (lf 136350717116456))) (node (node (node (lf 42334217805837) (lf 14227767368) (lf 42334217805837) (lf 42334217805837)) (lf 1515669) (lf 1585320401457250336) (lf 3350935)) (node (lf 47832446984211) (lf 1441187619047669792) (lf 1941613) (lf 3211631)) (node (lf 14966841503) (lf 1695823) (lf 16712130743) (lf 10201022488)) (node (lf 101166882300070) (lf 123709622509781) (lf 3375365) (lf 17046683692))) (node (node (node (lf 1695903) (lf 15436734566) (lf 1695903) (lf 1695903)) (lf 9076653868811560468630) (lf 15839568068) (lf 3375433)) (node (lf 31337759301641) (lf 97926090784102505085681668) (lf 1080994218402152652) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 62127843385361) (lf 136905708208312) (lf 360476)) (node (lf 26941055131661) (lf 6376104027) (lf 3260687) (lf 524346)))) (node (node (node (node (lf 2483200005) (lf 14362001472) (lf 2483200005) (lf 2483200005)) (lf 35737416622125) (lf 15101305051) (lf 3178785)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (lf 16711622809) (lf 66527500755045) (lf 3539287)) (node (lf 50031738724379) (lf 647245) (lf 9372022478413690945710) (lf 1105978)) (node (lf 56627600613411) (lf 119311307530389) (lf 210015244501054) (lf 11274813480))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (lf 97318457376912) (lf 140202833862875) (lf 3522861)) (node (lf 10182981046451145187346) (lf 34638576148527) (lf 66528037642281) (lf 3457381)) (node (lf 4228112407) (lf 5436448837) (lf 2023635) (lf 15301927012)) (node (lf 6715398561535624495238) (lf 1540282755446259734) (lf 141304358904033) (lf 524332))) (node (node (node (lf 1671309) (lf 15435874376) (lf 1671309) (lf 1671309)) (lf 1396149973103861798) (lf 123710025212065) (lf 3473729)) (node (lf 100615582834835) (lf 565315) (lf 62129722662957) (lf 3441009)) (node (lf 53328528793629) (lf 909391) (lf 16577781975) (lf 10201137176)) (node (lf 101166882300040) (lf 123709622509721) (lf 3482023) (lf 13087719478))) (node (node (node (lf 1140957193) (lf 16644694136) (lf 1140957193) (lf 1140957193)) (lf 66524816023607) (lf 15839568068) (lf 3539273)) (node (lf 10330428900450345598984) (lf 125358017388738) (lf 69826572574823) (lf 3383707)) (node (lf 123156108132504) (lf 101553901350691461298487312) (lf 2056411) (lf 548892)) (node (lf 11068532859376786243596) (lf 14832853203) (lf 3195157) (lf 647226)))) (node (node (node (node (lf 319495) (lf 16107044928) (lf 319495) (lf 319495)) (lf 35737416605737) (lf 15101305037) (lf 3260711)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 172627486793754) (lf 62129454243913) (lf 3244383)) (node (lf 14631026843) (lf 12175328519692063703106) (lf 13577312605488510992464) (lf 589831)) (node (lf 30239724199971) (lf 121510599237829) (lf 140203773386943) (lf 11274936360))) (node (node (node (lf 92919001391241) (lf 16107044931) (lf 92919001391241) (lf 92919001391241)) (lf 1499315) (lf 140202699579551) (lf 3424567)) (node (lf 14295441557) (lf 69823216705567) (lf 1925227) (lf 3457383)) (node (lf 10805829783) (lf 14027432133) (lf 1728691) (lf 16643981319)) (node (lf 57727112241189) (lf 122610110881943) (lf 141303956250849) (lf 1695788))) (node (node (node (lf 9961593105864873607174) (lf 14227767375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1396149973036613654) (lf 9445746397716005191888) (lf 3178821)) (node (lf 118209782145171) (lf 1728707) (lf 13429734148748914294828) (lf 3539313)) (node (lf 53328528777241) (lf 1958095) (lf 2039929) (lf 117657945423896)) (node (lf 58827831877675) (lf 136903762026649) (lf 3211529) (lf 116560447045686))) (node (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (lf 35737953443865) (lf 61029808136231) (lf 3178833)) (node (lf 119307280507017) (lf 98531217785703672605851654) (lf 69826438324271) (lf 3506559)) (node (lf 2886000675) (lf 1080978823360118928) (lf 2105595) (lf 1695772)) (node (lf 7449468971) (lf 16846151899) (lf 3375385) (lf 15033172026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22d638d82770e81 0x22bc15282270599 0x22a245bc8070f9a 0x228a45cc4a9092e) (w 0x22e645c88a1093a 0x22ee20484270899 0xd9c45ec40f08a1 0x69427c8482917f)) (q (w 0x230e0ce84829183 0x23162bc857b0665 0x1632463c63b04b1 0x1b8433d48c9883a) (w 0x232e000831f0b8e 0x233603180650589 0x1a1a467c4e708e1 0x108419948d18de6))) (q (q (w 0x176432d48d38832 0x1ade36d86b691ab 0x42e3c5c90b8d 0x171437885ea8b93) (w 0x44c46bc00100be 0x4ac094804d022a 0x236e145856a91b3 0x1b9446ec6e70ca9)) (q (w 0x942470c2cf11bf 0x22429948e38512 0x18ea472c23503ae 0x23a632888e78dee) (w 0x23ae0ce82cb04ae 0x1aea476c273043e 0xa542b548ef8dee 0x23ce11f854091e3)))) (q (q (q (w 0x94247ac8e70dc5 0x8fc14488f7817e 0x23ee1ef856c91f3 0x14ca47ec6f30ca5) (w 0x15242b548ff842a 0x175c35f84829203 0x17342f849038c82 0x17c633685cd80be)) (q (w 0xf42f486ef0bb9 0xe141d3466d80be 0x152447840bb8176 0x241e1c083c2920b) (w 0x1502484c6f70ca1 0xbcc237490b8706 0x243e3738690921b 0x244e1d989118df6))) (q (q (w 0x18fa48ac1b1091d 0x245e37d863f8dce 0xac4066859704b2 0x24543ec891984ea) (w 0x1d5c42883030856 0xa542b783df07a2 0x12b424a879d10ae 0x216442e8853101e)) (q (w 0x213c2dc85ad0b76 0x1c8442688270a8e 0x24762c384709237 0x10944288381078d) (w 0x9642cb80c3019a 0x19442ed863b0dea 0x24862ec8700923f 0x87c491c15d05a9))))) (q (q (q (q (w 0x176c34783b2924b 0x51405080e2924f 0x51637386e48143 0xac40b5891f05a5) (w 0x1d5c3ce87d9045a 0x216442e8853101e 0x158c14b82950516 0x16e42d685bb0ace)) (q (w 0x150c2a3885b109e 0x158e138891d10aa 0x158c2a1856f10b5 0x247e11f82688acf) (w 0x1bea494c2ab0fe9 0x165435ec6bd0dce 0x6c442b84f70906 0xf442b3492b8326))) (q (q (w 0x1bd42cb842b10a2 0x89c16886510bb6 0x151c42789290f76 0x16b442e85b910b2) (w 0x203c2dd885302d6 0x159e42a854310b6 0xe9c1d4842105ed 0x1652496c3df017e)) (q (w 0x10ac06682b11226 0x215c42887d909ee 0x159c2a5854d0a9e 0x213c413892d0eae) (w 0x21742dc88590a8e 0x203c2dd88530b5a 0x159e42a854310b6 0x8b4489c27f05a5)))) (q (q (q (w 0x30c135892b0f3a 0x174c32886910766 0x165c37a86fb0bb6 0x5ac49489190fb2) (w 0x1bd2348c8510856 0x23dc3ab49298dee 0x14fc1c0891b0d22 0x214c40785670a6e)) (q (w 0x16b42dd885910ba 0x151c42d884f0b72 0x158e2b188550a86 0x158a2b3c589074d) (w 0x5942264563923a 0x17643224691881a 0x246e2a6856e8c8b 0xe9c495c53f04a1))) (q (q (w 0x24842cb492d87ba 0x242437a465b8cb6 0x1652484c2d30deb 0x24a436a49218dea) (w 0x24c62638488925f 0x1aa2499c3810791 0xf7c2b749358de6 0x1ac43574937852e)) (q (w 0x113449cc6590d5f 0x24f62a5856a9277 0xf6c49fc41d074d 0x250e0ae877a9283) (w 0x9624a2c5370ad1 0x2526167894791d2 0xe5423a494b819a 0xa944a382ca929b)))))) (q (q (q (q (q (w 0xf4442880cd0fea 0xea24a3c2970eae 0x152c2b4494f85c2 0x158c476885712a3) (w 0x21742a4856892a7 0x87c4a389530562 0x158c12882950f3a 0x250c3ab49478f76)) (q (w 0x250e4a38251052e 0x250c29c82490ad5 0x14e412849438ac6 0x9d43ab88fb128f) (w 0x250e2b1894304e2 0x99c135814b01c9 0x8fc145825092a7 0x250e4a187d912ab))) (q (q (w 0x255e12885390ad5 0x19e24a1c943101d 0x17c18f85eb0de2 0x18ec37b85fe8bd7) (w 0x15aa4acc0f30c77 0x256e4a1824f0ac6 0x203a4aec2bb0b2d 0x176c2ff80f304ea)) (q (w 0x57c21583b30d1e 0x1bdc36a495f819a 0x214c1ed857092c3 0x217442887d912be) (w 0x256c2a4854d0a9e 0x93c05f87570ef6 0x250e2b189430152 0x15b24adc21f0f75)))) (q (q (q (w 0x15024afc54d07a2 0x24a435349638aea 0x23b24b3c59312cb 0x1bd41684969854a) (w 0x11d427682f492d7 0x151c42a882708e2 0x15c24a1c943109e 0x153c2b6496d852a)) (q (w 0x2484166496f8516 0x187e368861e9243 0x25c614b82930f5d 0x324b9c5b11031) (w 0x29a4bac7f30e2e 0x21840394977870a 0x16ec2b849798e56 0x20be417800c92f7))) (q (q (w 0x1ad2319c6f10c65 0x24d434348fd91fa 0x2f44bb468788a2 0x18d63798634926b) (w 0x10e44bec553078d 0x11442e986aa92ff 0x260e1c183a69303 0x184a35ac6f30d69)) (q (w 0x50403946138bb2 0x9b24c3c207130b 0x914135426d8a72 0x153418349898356) (w 0x237c16a43078a96 0x263615282ca9317 0x19aa4c7c29311ed 0xc1c2b7466b8da2))))) (q (q (q (q (w 0x264e28485a29323 0x25ea4cac5730b19 0x6c40e9499787c2 0xd1c1a2858c9333) (w 0x26760a181749337 0x18424cfc45f08ce 0xa44c846118de6 0x26862a7856e9323)) (q (w 0x268e2a485ad0ad1 0x1aea4d2c1af00e5 0x15dc19946bb92c2 0x13040f449618aea) (w 0x165a0f9c1f303ee 0xaec41149a78856 0x10e42a985a49353 0x139c40f49ab8b62))) (q (q (w 0x19e418f49ad9036 0x26c62ad8268935f 0x26324d9c4f70a3d 0xaec12c49b584ee) (w 0x1a263738688936f 0x26e644285bd10fd 0x10060a484010885 0x5de0bb806302f1)) (q (w 0x149a0bcc1470239 0x264a4ddc23106e2 0x6c424549938ae6 0x26fe270846e937b) (w 0x15024e0c23300e5 0xac416644c98992 0x271628284889387 0x271e28384e30a55)))) (q (q (q (w 0x139c3bd84b50f15 0x15842a1878708e2 0x272e1c183aa9393 0xeb2347c6f70d1d) (w 0x272a4e6c41d07b6 0x6740e349cb8832 0xe7417a49cf8936 0x274e0ce825693a3)) (q (w 0xc4a4eac0dd04d5 0x9aa4ebc4b906d6 0xbe424949d9847e 0x276e292830f09e2) (w 0xb2c4eec8dd0c05 0xa8c4f0c0f313bf 0x278e13582670186 0x1bac303c6b10c0d))) (q (q (w 0x66415b825693cb 0x279e0c681cc856f 0x11c24f4c1ab04cd 0x84428a49eb89da) (w 0x27be1f0856c93db 0xe407c42918522 0x27ce170839293e3 0xe4a4fac15f13e1)) (q (w 0x27e620689f785ca 0x3ca4fdc3d90add 0x16e44f649fd82d6 0x14d42b58489091e) (w 0x18124f6c5750ae6 0x3e44ffc62b0db6 0x8b413f8039039a 0x280e0ae82ce9403))))))) (q (q (q (q (q (q (w 0x9aa33dc67b063d 0xdac2284a0581be 0x282646e8670940f 0xdac0b5831505a6) (w 0x237646e86289417 0x283e0e68a0d85a6 0x23c2508c5bb113d 0x24e42284a138b72)) (q (w 0x21ec4f58960942b 0x151c4538a179092 0x2c44fa4a198ae6 0x287637386289437) (w 0x232a46ec8dd0399 0x262c2b04a1f83ba 0x99a510c1651317 0x6c44f14a238362))) (q (q (w 0x7b610281ec944b 0x18aa102c8d505a1 0x18fc4e94a278bae 0x3344634a298caa) (w 0xcfc1d245db8bb6 0x57441148c788ce 0x231a515c5730f1e 0xeaa463c53b07ba)) (q (w 0x41629d83a5020a 0x227c3c781651045 0x2584515876b118e 0x212450c888911a6) (w 0x5442b9887b0aea 0x28ae2a188a6918f 0xeac1ef82f31166 0x258429d80bf074e)))) (q (q (q (w 0x212450c888911a6 0x28b62b9887b0aea 0x1202517c29911f5 0x13b44864a3185f6) (w 0x285e2b98a16921b 0x28ce14182271441 0x285e2b98a171455 0x285c459853511e1)) (q (w 0x24344534a358ae6 0x217451a87b10966 0x2224424887b12c2 0x15aa486c5731432) (w 0x14ec1d58535049e 0x285c459857511a6 0x212443d8a191112 0xa2c13448d38ae6))) (q (q (w 0xa8c15280c30fda 0x195430282cb01ee 0x18a431585d30bae 0x87c13f818f039a) (w 0x229c01c88230f9e 0x14d446982f310ba 0x21ec4b088090a7a 0x231c50c88891092)) (q (w 0x285c4598a2d0ed6 0x1ec22e9c90d0ae6 0x174e2b985d3146a 0x175e11382831315) (w 0x22ca2ecc5d90c11 0x1b9c30146098a86 0x18a61d084748c07 0x962315c2fb0909))))) (q (q (q (q (w 0x6ac4a948c7819a 0x24361ea856c91a7 0xc524b0c4250799 0x31446b4a1786d6) (w 0x23a44634a2d8192 0x28d613a82a50596 0x1b9251bc6ab08a1 0x26061b585611302)) (q (w 0x28e6128853f0751 0x261251dc2a51011 0x26161358269041e 0x22b251ec4190805) (w 0x277416a4a3f8a96 0xa2c48f4a4181ee 0x19f633e831e923f 0x15ba521c5b90ae1))) (q (q (w 0x23bc3124a458a96 0x292631d80f6948f 0xf241e583870885 0x14d4275858c9497) (w 0x293e2a88540949b 0x29462a885090911 0x1b5a2f0c6e10bc1 0x198a372c6e50dce)) (q (w 0x170c00046638dc2 0x109c1d845c38dde 0x1fce3f988c4884f 0x1682462c71700e5) (w 0x30c1e34a538a12 0x1544284848a94ab 0x29661b5852694af 0x296e1af83590a61)))) (q (q (q (w 0x169e2d485350b4d 0x1b8a01fc03f0121 0x1ca2d4c3b50d1e 0x215a52ec2c10586) (w 0x1eaa52fc79d094a 0x297e52f84bb0946 0x215a530c4f10b29 0x2692531c49d096a)) (q (w 0x2696134826701b6 0x1ffc404842b0ff9 0x299e278849094cb 0x95a2f7c6d10bdd) (w 0x14dc1e546d18326 0xd6423243c5878a 0x13c429243cb86ba 0x29a628685a288cb))) (q (q (w 0x185a535c5570915 0x185e02f85e90dde 0xd261a083490a5d 0x1692462c7f91189) (w 0x9a21fcc3f907ea 0x1b8a536c55b01c2 0x1bc43674a6f9252 0xc7e18f85030cf2)) (q (w 0x46400085c70c15 0x19e606f82688b8f 0x191a367c08b130d 0x197432646478dee) (w 0x12c425b88a28c9b 0x17162e28000930f 0xeca2f7c5ef00bd 0x940504a71819a)))))) (q (q (q (q (q (w 0x10061ae84008143 0x145a182c2dd0609 0xb74181451786be 0x11061ae84408607) (w 0x1452222c35d0889 0xd7c288451586be 0xbde16d82f68a23 0x110a1c6c2df0719)) (q (w 0x9c0dd444386ba 0x6de01381b68377 0x6e2289c35f0a25 0x9407341b9804e) (w 0x38e01280e281cf 0x392074c02501d1 0xd641be40e5804a 0xdfe1ac837e86fb))) (q (q (w 0x10a020c0230081 0xb6c17a40438046 0xc1e16e830685eb 0x35248fc54f123d) (w 0xd441bb40d5803a 0xdce1a8837286ef 0xbfa17ec02105f9 0x8418042ff8042)) (q (w 0xee00d803a8603 0xbba01ec01b0079 0xd5421842ef85ae 0x10ce1aa84328863) (w 0xbc2281c3570a05 0xb5c17642f185ae 0xdd61a8837485db 0x34a0d3c01f034d)))) (q (q (q (w 0x7c0d440d3803a 0x271e2d789c68353 0x28f24e8c2db13a1 0xb744c84a3d8706) (w 0x19b600d866c9323 0xc7a4c0c4b51301 0x12e4500431f86ae 0x28b600e8a2c9403)) (q (w 0x24d2c28d1349 0x173c00c40018b96 0x173e2e880188b97 0x17a00cc5d50031) (w 0x17a402f45d18bda 0x20e2f9808280bf 0x4ea04cc5f50131 0x18640c0413b8c2a))) (q (q (w 0x80e31c82028303 0x13121f9c69907e5 0x1b2c26245d58d92 0x131636384c48bd3) (w 0xfca0c0c6f70301 0x1b6c33943f38dee 0x17ce36d86be8bdb 0x622fac6db0db1)) (q (w 0x1b6c10140198db6 0x175636d85d48407 0x1a5230ac6b10ce9 0x1ac404146198d62) (w 0x18e637986488107 0x2622e7c6f30b9d 0x1b9c33840998de6 0x18de32e86368c93))))) (q (q (q (q (w 0x4ea317c65d0c5d 0x1bbc332413b8cba 0x18c637786308cbb 0x179a02fc6ef00bd) (w 0x1bc42fb45e78de2 0x198637886608bef 0x1b32332c6f10d35 0x1bc42e246718de2)) (q (w 0x19ce37889ae8b8b 0x17ea334c6e10cd1 0x1b8430e45fb8dc2 0x19d635286a28c3b) (w 0x178a000c6a50001 0x193c30745e38c9e 0x188e32786228c1f 0x3216dc2db0019))) (q (q (w 0xb7c00643238646 0xcbe197800c85bf 0x3216ec2dd0019 0x20ac006432d865a) (w 0x1a56413800c8c9f 0x3234cc7b90019 0x2124006469b8f36 0x1a9641d800c8d47)) (q (w 0x32358c7790019 0x20cc00646bf907a 0x1b26406800c8d8f 0x32365c7d70019) (w 0x1d5400646cd908a 0x1b6e41b800c8db3 0xcca006c8410019 0x2c19940098012)))) (q (q (q (w 0xcce38e83328017 0xbfa17ec2d905f9 0xb6418042ff85b2 0xbf61a982fc8603) (w 0xc0217fc35305fd 0xd6c182430186a6 0xc0e1ad8302860b 0xb72183c35b060d)) (q (w 0x1c9432742dd8052 0xcce39383328c9f 0x1a52370c5771479 0x1c3c34c46958e42) (w 0x1a6e386869a8d33 0x1a92351c7450d45 0x1c2435846a58e6e 0x1afe39c86be8d63))) (q (q (w 0x20ba363c72f0d8d 0x1c6c36446e78e56 0x1b2e38986ca8d93 0x1b62366c7410d99) (w 0x1ccc36d46d98e0a 0x3639e800c8db7 0x2452377c35b1321 0x2436446f18ab2)) (q (w 0x1bde16d83aa8de7 0xeaa38ec0090dcd 0x155c18247258a7e 0x235a393c3c5078e) (w 0x1cae41a88670e62 0x40e0e88103039d 0x235a0e8c53b074d 0x1222397c79f0f32)))))))) (q (q (q (q (q (q (q (w 0x119a398c5510a1a 0xdbc1b6887f1372 0x1d56024808306c2 0x28b23bcc19904ad) (w 0x3e407b8755015e 0x9e442f882d0072 0x6540c481c48eab 0x9e401c87550f37)) (q (w 0x180c50e8779109e 0x194432a865911ce 0xa94501815d043e 0x1e8c3ae881504f2) (w 0x7323aac7c10f02 0x16ec2b447b9831e 0x1241b680828faf 0x20343cd8a2c901b))) (q (q (w 0xe44fa80f7015e 0x1de41ea884f10fe 0x239c3018a1d10fa 0x194432a8659146a) (w 0xa94501815d043e 0x205413c885f105a 0x1f7c3c087c10eaa 0x1fec3ae87a3110e)) (q (w 0x1f5e2a587d68eab 0x152c413c5b90ad1 0x11441b587669057 0x1d84206882b02ca) (w 0x1abc4e987650fae 0xb34328865911ce 0x1d3c3ab821f054a 0x65412b47d78e96)))) (q (q (q (w 0x212c417c779145a 0xb401c8033104a 0x239c30180f301f2 0x20ce16786510caa) (w 0xe416a89dd01f1 0xa943da87f5043e 0x2c40ae88339066 0x20dc3eb8768906f)) (q (w 0x20ee0ed829c8faf 0x28642a0483d945a 0x77414e48418712 0x3e40178035107a) (w 0x1954323860301e6 0x280c058815d0ca2 0x1e643ce8749054a 0x1f5c3c887950f3e))) (q (q (w 0x20f61a382f48faf 0x1e1c422c47508e2 0x1e2c25c81cd031e 0x28744e987891056) (w 0xb34328865511ce 0x1dec10f82a50072 0x1dcc3c687470eda 0x223a3ebc7d70ede)) (q (w 0x1d22424c54b0a9a 0x149a48ac27304ea 0x24543eb4991844e 0x3e401c87d88faf) (w 0xb5432a86030162 0x9fc4d7c21f02ba 0x1e4c3a687711373 0x1f5e3aa87d70f66))))) (q (q (q (q (w 0x28f61a985f10601 0x722539c54d102d 0x1b5a0e4c1950312 0x149a53ac527143a) (w 0x29cc2b44a778446 0xdac3018a3694e7 0x10340af89f5146f 0x16e44078819103e)) (q (w 0x208a53cc0b10b76 0x152451f4a7b8b4a 0x28640ce842514f6 0x26dc12d8a710546) (w 0x334473868f118e 0x3d401c880e947f 0x33451fca3f0bfe 0x29ce0588a7914e6))) (q (q (w 0x190c53dc6190769 0x1fbc539877494fb 0x6545164a739042 0x2a062dd881894ff) (w 0x2a0e00580090d99 0x1e5c3e9827914e5 0x1f5e3aa87d70ea2 0x165c0ee83f10b8d)) (q (w 0x10ca2e3c29d053e 0x1a7c228844f080e 0x32451685c906da 0x2cc06485c70f36) (w 0x5ac41980f7015a 0x1de43c183d50f0a 0x180c50e86af118e 0x196447386471252)))) (q (q (q (w 0xe416686510caa 0x1df43bb877b054a 0x9e441b87730e0e 0x20dc3c645c7843e) (w 0x23622e3c2790b8e 0x12418581c9056e 0x1aac095839308a2 0x239c30888d1144e)) (q (w 0x17fc30086050c06 0x2044407803913ea 0x2c413c87191016 0xf5440c815f081a) (w 0x10942d241c9902e 0x9e451f42b78546 0x29e405881c9019a 0x15242d241c984f2))) (q (q (w 0x1fbc0e487748617 0x1e6e0cc8a7e8393 0x1d542e381c91041 0x10a40ef831e8b8f) (w 0x294a419c29d0b2a 0x1d9c419876b1432 0x11341b1836b084a 0x1d4c206816508a2)) (q (w 0x1652419c765054a 0x1d8a51fc92914ce 0xdbc0c7876709ce 0xdc024808303ee) (w 0x6342e74037899e 0x2d402682e70062 0x17440b080368063 0x28642c680310b92)))))) (q (q (q (q (q (w 0x33c0c98195147e 0xc0c12c825701a2 0x20cc3b083d50ebe 0x1d6438187530eae) (w 0x1abc32986351252 0x152c32387790cb2 0x194447389d30eca 0xde152821f059a)) (q (w 0xdc409c84290bd5 0x22fc228844d03be 0x10340b289b7053a 0x16e43b0876b0ece) (w 0x1de401b85bb0b5a 0x196447386470d5e 0x245415282cd0ca2 0x1d643818753043e))) (q (q (w 0x1d3c3a387690ea2 0xde3eb87550b8e 0x1d343b889b90fa5 0x1dba01bc755006e) (w 0x1ecc3db8279106e 0xde3aa80370e96 0x1034228830d0725 0x1e941ea879d0f4e)) (q (w 0x180c35788c701f2 0x195432c88e711a2 0x57450186510ca6 0x1d240588915054a) (w 0x1e4c3b687af0f2e 0x1d543eb80370f2a 0xb9e005871c806f 0x1ac22e3c03913ad)))) (q (q (q (w 0x25d22e7c00b0012 0x216a38ec00b0012 0x1de632a860313e2 0x1f5e058815d1406) (w 0xaec13c882f136d 0x103451b8a1a905f 0x20dc382483382be 0x94c3aa80370e12)) (q (w 0x87c1664709922a 0x20de47389d28eab 0xb4a4dcc2410a81 0x1f143e5816b045a) (w 0x133c29349d78eaa 0xc541c88450946f 0xe425c836b13e2 0x28fe278848a8723))) (q (q (w 0x294e004800b0d31 0x15aa533c16b0721 0x1abc1c84a798b72 0xd9c2f54a7f8c92) (w 0x8b425c8a0a950b 0xf544154a0b8072 0x204c00586f2950f 0x2a2650d87748de7)) (q (w 0x29ca545c5471035 0x9e440a87b70392 0x29ce2d688228393 0x7da546c0090d49) (w 0x602547c2210092 0x7243a84a9183ba 0xe1c2a041c98e12 0x2a562a388a49527))))) (q (q (q (q (w 0x2a5e01c84b90399 0x2a66214842f0bd5 0x72638481c91041 0x15aa384c40b1531) (w 0x192436b4a9b8a9a 0x174433482fe953b 0x2a8627b8594953f 0x122417082f9061d)) (q (w 0x149426784f108de 0x2a8e2f685f50a4e 0x15040d9838905bd 0xa2c2a789ed091e) (w 0x15fc2a049ed847e 0x15fe2b789ed0772 0xa2c11f875b0e0a 0x1d5a552c7650a9e))) (q (q (w 0x1bf42fa852506d6 0x1d8427b84a11542 0x1d443b3822d0ed6 0x16e42d685bb154a) (w 0x2a9e04986d8954b 0x14940b684fb0ba1 0xbfc25c836b089e 0x34c2fe85fb0cd6)) (q (w 0x1c0c3b281b3154e 0x34e116874d0eb2 0x6e400380c104a1 0xb1c09680d308f2) (w 0x30c134826b041e 0x1abc2fa83b30762 0x165c37f86fd0c32 0xaac552875f0856)))) (q (q (q (w 0x1d443b0876b0ece 0x1d3c2dd85ad0b72 0x1d3411f828b0a9e 0x1b74357845081a7) (w 0xdb41b18a988bf7 0xa2c069856a8cd7 0x2a82069c74d0a9e 0x2a9e1668aa58dea)) (q (w 0x13c42904aa98556 0x102c33e4aab899e 0x24441d84aad880e 0x1452557c5931223) (w 0x2ac6244848f0422 0x1f62559c9a70fc1 0x180c32486af0722 0xaac16986550cb2))) (q (q (w 0x16ec3f187ed02d6 0xe4613f822d0b5a 0xf0416382130919 0x64c135826701c2) (w 0xb4c32a8a1d038e 0x5ac15584ad0ade 0x217442a828b047e 0x2ad613f822d10a6)) (q (w 0x9fc2dc85bb13ad 0xaac533889e93af 0x1854357865713ae 0x7343168a270c0e) (w 0x16b42dd80390972 0x2ad455bc27f045a 0x2ad648e85ad0b76 0x2ae642a818f0f75))))))) (q (q (q (q (q (q (w 0x1924301827f14cd 0x299e32c86af0caa 0x2aee44b818f0f89 0x2ae255ec27f05a9) (w 0x2aec0b58abd14ce 0x8b42dd891d156a 0x165437a89d6956b 0x215c42e84f70556)) (q (w 0x2a8444c4ab98b5a 0x19445338929113e 0x2afe2d685bb13ae 0xaac44f88330f1d) (w 0x9fc2d685bb157e 0x15ba55acab51572 0x196c4eb4ab98516 0x214c42e82ab0856))) (q (q (w 0x2adc2d685bb10a2 0x63c3e149d7956a 0x63c3e74ab7911a 0xa8c55b89a7114e) (w 0x180c4fe80c304d2 0x2af432886551252 0x2a42388abb02d6 0x16ec4eb82510b0e)) (q (w 0x8fc145827f0b5a 0x6e24ebc22d156a 0x275c1c84ab5841e 0x2424550439181a6) (w 0x1f8c3f6816b0556 0xe442a5854f0fce 0x16ec069822d04fe 0x204c2bf43918b5a)))) (q (q (q (w 0x153c145823f0e36 0x242605185408aff 0x16ec4ebc3e50add 0x15fe2bf828b0a9e) (w 0x149255bc6af0db9 0x57c20685fb8bf6 0xdac3db87750446 0x13dc2508a81101e)) (q (w 0xf0a55dca73103a 0x2aea070c0e10886 0x34c1c887d30afe 0x299c16a43918392) (w 0x9fc11687f50aff 0x2aee3f787ff02d6 0x1b5c36e85d914fd 0x29fe1b585250dbe))) (q (q (w 0x17fa55dc5bb1575 0x27f41d98abd8d1e 0x34c1c88aba93fb 0x180c50d43918392) (w 0x9fc167878b0caa 0xaac42c889b02d6 0xe44402881f1162 0x34c2dd85ad0b72)) (q (w 0x299c16943918392 0x299e13f822d02d6 0x1f7400580090d95 0x2afe2a387e49577) (w 0x2b060b5815d0f09 0xc5246dc54f11b5 0x26c0724ac385ca 0x2b1e2638512958b))))) (q (q (q (q (w 0x9ac05480c301e9 0x8fc0e5819304a2 0x2b2e15589a69593 0x2b22566c8db0fa1) (w 0x1f4a567c62f0bb2 0x26bc3b84ad191b6 0x27da4d7c27f0f66 0x26ba569c60111a2)) (q (w 0x34e56880d311b6 0x286a4d7c1df0bd5 0x2b4e058840d15a6 0x34e0e4839101a5) (w 0xad615982b50ba1 0xf221c8c4f10911 0x153c3f640e181c2 0x2c0064ad58a92))) (q (q (w 0x30c1374ad78012 0x12e45644ad98326 0x180c50e884f0072 0xaac11682d30caa) (w 0x2224442827f02d6 0x16b42dc881510fe 0x15ac145854f0b76 0x153c3ae87fb0516)) (q (w 0x2b761558a0295b7 0x7240698adb0fbd 0x19f406585cc81a7 0x19f649785208393) (w 0x2b6e08884250805 0x574058877905a9 0x9fc15587d68ef3 0x9fc10f87788faf)))) (q (q (q (w 0x221c41087cd0f1a 0xafc2cb47798ed2 0x34e0698778857f 0x1de606182a3123d) (w 0x57c206836b0bf5 0x9fc0b5857e8bf7 0x2a4128457f845a 0x3be07783b495bf)) (q (w 0x1a6a570c2ab1541 0x165a571c00b0012 0x10343b64ae58556 0x10ac37f86af089a) (w 0x15f42384ae79596 0x1c344f683b90a82 0xee611f854f0f42 0x8c410e84c10e11))) (q (q (w 0xa7422784510a3e 0x193435785f505a2 0x1c0437f86fd11aa 0x1eac24f8ae109ee) (w 0x151c3d4856f0772 0x2b9c3d2879d06d6 0x1e9c3d8816b0556 0x1e542dd85ad0f2e)) (q (w 0x153c3cc870b0f3e 0x1e8c3a4856b0516 0x1eb21dcc28b0a9e 0xa2c1dc84c194f2) (w 0x187c30643b98a9e 0x5fc1f88119034e 0x165406280c90402 0xa7414f8ae10b2e)))))) (q (q (q (q (q (w 0x191c49489b704ae 0xa94167865111ce 0x1c262a387a88c3f 0x2b8a486c54d1219) (w 0xee401b49ed8f42 0xde069870d0f5e 0x34e15e84fb0b29 0x20a15fc42f057d)) (q (w 0x8be019822f06e2 0xee61ab83550b25 0xfce203842907e5 0x10c20b4c169045d) (w 0x207a117c5c50d3a 0xb32571c8230b5e 0x21c2573c21b054e 0x113a433c8670b7a))) (q (q (w 0x1502574c35106aa 0x5142b04aeb85be 0xce419b839295db 0xd441ab852495df) (w 0x16c42d7889a95e3 0x22c42de889e95e7 0x25cc4114af395e6 0x7400d80f692e7)) (q (w 0x101e203844c95eb 0x72a57bc2ab0ea9 0xb3a008c1c70022 0x59c07c4af982ca) (w 0x151401b4afb8066 0x88c11687b695fb 0x2c0615185a295ff 0x21b4275800b1519)))) (q (q (q (w 0x21cc56b4a8d9146 0x73256bc4e709da 0x2b5c54642218442 0x2c0e0ae898a951b) (w 0x1d5a582c4e70b19 0x21841734b078976 0x2bb6576865485cf 0x213a584c16b059d)) (q (w 0x150c4404b0b8976 0x2c3e2128596961b 0x20543e089250f01 0xa142b086ed11aa) (w 0xdc57e8b0b0eba 0xae615c8258924b 0x72a0d4c1a90395 0x7320bec1cd02fa))) (q (q (w 0x17420c8c02d0322 0x1e6c12c4afd82ce 0x6540e34b0b84ae 0xb44f34b118312) (w 0x2c4e0ae85d693cf 0x1e7258ac5450f45 0x237c1664b17896a 0xdc4928b149633)) (q (w 0x20e439a85ea806f 0x27cc23b473590d6 0x27ce01c8312924b 0x16aa58dc4f50b29) (w 0x13fc2ca44cb8996 0x2c76120800c89ff 0x122a58fc2410d45 0x9044ba4b218366))))) (q (q (q (q (w 0x15645904b238486 0x2c960b582d49643 0x2c9e38387770bd5 0x2ca628385790b41) (w 0xa7a064c0c90571 0x4be15482cf025e 0xae609881390899 0x1fd2595c3010625)) (q (w 0x12ec4074b2d8072 0x12c425d8854965f 0xfce08b83f29663 0x2cce1c582430a81) (w 0x2cd64d38917118d 0x54c0944b378576 0x90436641538226 0x9fc3e94b398486))) (q (q (w 0x8b44914b3b84f2 0x2bc454e83129247 0x94259ec35106a6 0x153c55c4b3f847e) (w 0x259e4b384489573 0x96a5a0c92f0a49 0x5744f84a7d94fa 0x15a25a1c27f0162)) (q (w 0x6da5a2c54d07aa 0x152c24784890422 0x3e40548954968f 0x2d2e13c8b369693) (w 0x120c2788b0104ad 0x147a580c279033a 0x274a5a6c593125e 0x12143618b4f8c8a)))) (q (q (q (w 0x2d46253819d04e6 0x97432186190765 0x20dc3124b53819a 0x235a4e7c18f139e) (w 0xb6a065c0cb018e 0x9aa5aac245048e 0x3e25abc23f0512 0x119a5acc02d015e)) (q (w 0xe925adc41b06f2 0x4fc0714b5d85ee 0x66c2f882fc96bf 0x3ca2f8c4830902) (w 0xbc46b4b61819a 0x2d8e2df856891af 0x168a4e0c2351381 0x241a5b2c20f0422))) (q (q (w 0x195a5b3c54d07a2 0xb442938b698bea 0x1ff45328a7096d7 0x1ffc25d8a2096db) (w 0x270a5b7c3dd0fea 0x1f445b8c6ed11aa 0x16c414485611012 0x1c74272858d04a2)) (q (w 0xe9c0e8853f0706 0x107417987f916de 0xa0425d8a210ffe 0x174c5824b6f8fea) (w 0x2c0e581874e96e7 0xa0410f84bb16de 0x14fc1d34b6f8fea 0x24b6149892c96eb))))))))) (q (q (q (q (q (q (q (q (w 0x12d45bbc8cf1009 0x24b45814b798fea 0x28843ff492d883a 0x89c5bb492d925a) (w 0x8fc3e8492d925a 0x24b4138827704a2 0x11d45b7879516f2 0x20043b987ef0f6a)) (q (w 0x237416a492d8a86 0x30c212872691bb 0x67424788029607 0x17fc473825b0326) (w 0x15943ca803901ee 0x2c8c1284565852a 0x1fd413a816b0aca 0x1ff406687170606))) (q (q (w 0x1f441ef874f07a2 0x1fbc496880712aa 0x2dbe12082da8acb 0x28e61288a390486) (w 0x64c21284cb030d 0x96c5b683b30546 0x17fc473868f118e 0x1ff400580cd01ee)) (q (w 0x14dc29d83810706 0x1fcc52744cb8ff2 0xac40ce88091006 0x17fc473825904b6) (w 0x15025b6c7f901ee 0x3343fe854d0b06 0x1f4426583a716da 0x1fbc0b5827112aa)))) (q (q (q (w 0x1fd401c82f31646 0x1d3c14a879508ea 0x1ffc2b28a39052e 0x132e49688070e2e) (w 0xfec3938149023d 0x30c06689770ffa 0x150208fc3850e2e 0xac440485490fe6)) (q (w 0x3dc2ff88e704b2 0x25d41c283a7023e 0xbcc3fa80390996 0x1d3c0b58b2308ea) (w 0xa5414b87ef0f2a 0x1ffc2b28a3904e2 0x25543e887f90e2e 0x29f208fc92d100e))) (q (q (w 0xfee0ce814985f6 0xfec401893108e1 0x1ff4181871d019a 0x250429b83810706) (w 0x1f443fc82f30fea 0xa543ca827112aa 0xf6c51c82970e9e 0x24b44038717023e)) (q (w 0x24b4403811f139a 0x1394276871c823f 0xa5452144cb8ff2 0x160e4cd82f68acb) (w 0x1fce1d3834505ed 0x24c648c89550fa1 0x15cc2e98a650fde 0xf7c3a789411336))))) (q (q (q (q (w 0x24b440383d10ffa 0x2c8e5b482d494fb 0x29f608f8a7d05ed 0x2db613f822d152d) (w 0x1fbc4048a651261 0x1ff41ef874f0b5a 0x29f4496880707a2 0x1fcc49688071282)) (q (w 0x16b42b64931823e 0x1f4448c87ee94fb 0x15242a7880914ca 0x1ff41ef874f1282) (w 0x201c49883a907a2 0x258c38e4b77925a 0x1fe44e583ab0842 0x149a5bbc93116ee))) (q (q (w 0xcba55bc451156e 0x2ddc5bdc2430482 0x272c210871d0e2e 0x24c649883ab0ff2) (w 0x27fc07b4b779256 0x27fe2598039039a 0x87c0c780cd0fea 0x1ff43b9815d0f6a)) (q (w 0xa2c3e882710702 0x24c43f782970e9e 0x201c5bb82950f2a 0x47e08f8801125a) (w 0x24b65a1815d13bd 0x2b32498c29713dd 0x87c13f892d0562 0x255e14a8956925b)))) (q (q (q (w 0xac4212830b1011 0x1a3c4638a710546 0x33407985ff11ce 0x236c5a287d10ffa) (w 0x1dcc3f7815d0162 0xc2e2a288070b76 0x28644f7c5ad0b45 0xa8c27884f71012)) (q (w 0x9fc0b58a6714fe 0x1b02538c4a1045a 0x21144004acd8c32 0x47c5bbc7fb0a8e) (w 0x2d4617d8b50823f 0x3ca5bec929134d 0x18a408f4b7f82be 0x2e06422891d0ae2))) (q (q (w 0x2e0e2a485730a81 0x234a5c0c2951701 0x299448c87d10a9e 0xf6c3fe8b831012) (w 0x1d3c38b83d1072e 0x2f44ba82410fde 0x1fec14a811f017e 0x2e165c088010a8e)) (q (w 0x202453289190ff9 0x25ec2a4854d0fa2 0x1fbc5c2856f1572 0x1fec14a80bf0e9e) (w 0x47c5c088010a8e 0x90414388d29233 0x2e161c085409703 0x1ed41138b791315)))))) (q (q (q (q (q (w 0x20143f7815d0506 0x2fc3b9874f119e 0x150c2a288010ff6 0x246608f8919100e) (w 0x1fd25bcc5bb1689 0x47a1fdc0cd07f6 0x9e41fd4b87849e 0x15343e888030ffa)) (q (w 0x2e1c2b5854f0a96 0xfee48c87950b72 0x67427b890304b5 0x1ff413c80cd0942) (w 0x153440487d11006 0x1e542a4854f0a96 0x2cb407a49039232 0xc0c2474b2d8c0e))) (q (q (w 0x96c0c9819d1006 0x33448c87950e2e 0xfec40289030ffa 0x1c5c59686428e2f) (w 0x1e5408f80a9019a 0x236a38bc7fd1232 0x2af40794b2d8b5a 0x2c844014abd8766)) (q (w 0x32a590c4f109ee 0x3e457d82b3005a 0x1c0446a85d905a6 0x8b455e8b210b26) (w 0x1ffc53287ef02d6 0x2cb440488db0b76 0x1fc43fb87170fa2 0x1e5408f80a90e2a)))) (q (q (q (w 0xfec402817b1232 0x9fc3f747158ffa 0x181238bc9190f2a 0x27c440088031546) (w 0x151c1b58a710972 0x1ffc3fd87f502d6 0x2a42b48b4507a2 0x8b44818717023e)) (q (w 0x113a3f8c9190f2a 0x1aac29282d30b22 0x181430185f50caa 0xe41b584b901f2) (w 0x20243fa816b045a 0x1fc42dd85ad0ffe 0x2a438b87150fde 0x201448c8795023e))) (q (q (w 0x2c4c3f743fb87f6 0x1ed43b984e7100a 0x20043fa84bb08e2 0x1e541fd88070a86) (w 0x2fc5bb43fb9232 0xfee08f83fb0e9e 0x10341b58165156d 0x1c5e05e89748e2b)) (q (w 0xfec08f85450ff6 0xfec38b811e8fe3 0x47c05c89748e2f 0x233c400411f87f6) (w 0xfee38b87fb0a8e 0x20143ff88330fe9 0x1c5c3fd877307f6 0x1d3c48c879504fe))))) (q (q (q (q (w 0x9fc18583fb823e 0x47c3a789190f2a 0x1fbc38b87fb0aee 0x1fec2a388010996) (w 0xfec3f7430b8e2e 0x28644cd82f487f7 0x1fbc23b87b5125a 0xc2c1fd85bb0fea)) (q (w 0x1dcc3fd85471002 0x201c08f874f0e2e 0x47e48c87950fe2 0x8b41588a291385) (w 0xfee0a184448617 0x144a265c21f139d 0xe3c42247178426 0x1b0430c83b08fe3))) (q (q (w 0x5ac48948338902 0x23ee14b88fa9207 0x1482489c0bf074d 0x12e4292491989ae) (w 0x24e4169492d86d6 0x1094151844f139f 0x290a532c5a10b46 0x1bd44814a71852e)) (q (w 0x14ac10485169547 0xa8c1654ab78a66 0x2a161b88a8495f7 0xc3a590c419074d) (w 0x10ac54c8a3d05c6 0x2dde1c083a4947b 0xc3c24088ef0cdd 0xac10a81d6970f)))) (q (q (q (w 0x8745a085989713 0x123a5a0c2b309f6 0x179402843c18782 0x1394238405180be) (w 0x29b25c5cab10bcb 0xf24525853f029e 0x24e42274a4b878a 0x1664497892c94db)) (q (w 0x53404d80e2925f 0x113a5c6c3c90786 0x2b341db4b8f86d6 0x28c25c9c4851723) (w 0x2fc51c4a3189ee 0x2e5e27b8480972b 0x2e6655086bd090d 0x15ba5cdc3e10add))) (q (q (w 0x64c2434b9d87a2 0x2e8604d8954973f 0x26ce1b5849f1365 0x2e8e16789dd01ed) (w 0x17aa5d2c9290b2d 0x15aa27dc4fb09ea 0xc2a5d3c54f051e 0x16fc2b8430b84e6)) (q (w 0x2e6627b8b989753 0x24c25d5c3d90ae1 0x23c25d6c5490b6a 0x15aa5d7c5490b66) (w 0x27ea5d8c5490b66 0x13dc33e49fb8532 0xf541e24bb39542 0x2a7418a4bb58872))))))) (q (q (q (q (q (q (w 0x2cc2e243158a4e 0x16d45a240ad815a 0x2ee62a5848e976f 0x2d1233ec67d0b29) (w 0xbec1da4b458b7e 0xfd42214bbb819a 0x24cc5c6814d074e 0xe041e8854d16ce)) (q (w 0x165c4b2844c977b 0x2f060ce825a977f 0x1c025e1c6191775 0x5ac4d380f70bb2) (w 0x2f1e32288c6978b 0xe24071814b0b49 0x10e41e183c50a76 0x1a5c322825a9793))) (q (q (w 0x526066814884b7 0x38a5e5c2e10749 0x18ec4634bcd829a 0x2f4617d83b6979f) (w 0x17aa5e9c3d11235 0x1a3c5dd4bd589fa 0xe041e883a697af 0xf4414a891a97b3)) (q (w 0x2f762a588f097b7 0x15442d0814f0b45 0x16dc2d04bdf8a12 0x15444c94be18872) (w 0x7e424149938b5e 0x18742e841fb83f6 0x43c09f810c97c7 0x2666146899897cb)))) (q (q (q (w 0x170e2e1865f05dd 0x3742ad83d31265 0x2fa61b5844897cf 0x2fae20484290899) (w 0x2761c5809d0805 0xe2e2bd85531525 0x21dc27584e31505 0x13942768a829527)) (q (w 0x9d44e14bed90ee 0xf3c20e8b5c97df 0x10ac4194b5d8702 0x9b4132483385f6) (w 0x9b62a58b8a84cb 0x9aa2e7c77f0b9d 0x2e2e0d8823f1742 0x254c4ccc0ff1331))) (q (q (w 0x8fc13580250ade 0x9ac5c583c10362 0xf062b781b1047e 0x1452502c2471409) (w 0x166c13580a30992 0x28e12382670426 0x21e0e7808703a5 0x9aa264c24505b9)) (q (w 0x16922cdc2450366 0x24fa5c5c4370af6 0x9fc4f8493f879e 0xaac4104ba182d6) (w 0x89c3f44807900e 0xaec12f4bf18f66 0x844263851684bf 0x16825f9c5330a62))))) (q (q (q (q (w 0x1b225fac35f06ba 0x269a5fbc1850486 0x33415d825f122e 0x2fe62068bbe84bf) (w 0x9d43f64bfb8856 0x9d45f84bfd9046 0xe9405e82da97e3 0x16e440f4bff874e)) (q (w 0x206c11387c69803 0x207411387c89807 0x205411387c0980b 0x30262d687ce980f) (w 0x1dc2605c5ad1161 0x9043654c0d881a 0x2b2c155896a8d97 0x2a941684c0f823e))) (q (q (w 0x304e0b287469823 0x305e3a88c15981e 0xace15985010b29 0xeaa280c1b104d5) (w 0x27a260cc3850136 0x91446949e9848a 0x1a2456f89f691a7 0x6bc16082668d13)) (q (w 0x73c043823a835f 0x203c13a87d88477 0x1b2e12186ca93ef 0x9aa56fc2410d91) (w 0xea260dc025004e 0x16b448047f38fe6 0x168260ec2711203 0x2e442404c1f8776)))) (q (q (q (w 0x2daa5c8c2fb019a 0x15025b5c16b06d6 0x108c2c64c21871a 0x144c1938331098e) (w 0x15cc2d285a10426 0x1f7c13a88149847 0x1f8c13a8818984b 0x205c13a87e0984f)) (q (w 0x13cc0ef84c49853 0x207413a87e6898b 0x2fce5f981ce89e7 0x2240eb4c2b8a52) (w 0x145c1938c2d86fa 0x145c10881ce8a2f 0x30b228bcc2b0a66 0x145c29685310686))) (q (q (w 0x1d8a28bc271183a 0x30b63ae8c2b8a8e 0x30be40d82750fc9 0x236c6168c250a8e) (w 0x9c42b8851707b6 0x30b417a8474985b 0x145c1ed8bf306f2 0x2f741388571183a)) (q (w 0x9ac0a582668a2f 0xf6c60b876097e7 0x15c43b5875f0182 0x30b60b58c0e982f) (w 0x1f4c24c80cd1725 0x11d42158c2d1036 0xbec1ed83a1184e 0x30a45fe84f30182)))))) (q (q (q (q (q (w 0x1c1288c1713ee 0x8542b88c1d0376 0x9c449e85170466 0x236c478854d0a72) (w 0x10602081d28377 0x9c428b82350376 0x1d6c13a87dc8377 0x9d438242339026)) (q (w 0x232a5c9c71b0e26 0x10260bc2e305d2 0x145c11a81bb0326 0x18aa0ddc5b904e2) (w 0xdb422745178932 0xdb40b684508c57 0xe2406f83cc985b 0x10604380409863))) (q (q (w 0xbdc1d54c338356 0x234e00388d2986b 0x1dd261bc471185d 0x207a61cc77104ea) (w 0x47a61dc7e904ea 0x30fe5b58c3d8556 0x30fa077c0ef0621 0x12ac5f887b309ae)) (q (w 0x16ec613891d185e 0x30ec5fe89f704ea 0x30fe0d6848a97e3 0x28f461280351585) (w 0x30a442484f5173a 0xafc4d385950b2e 0x9c415d8aa101a6 0x1f4c40887191016)))) (q (q (q (w 0x47c51ec4ab06d6 0x1b5436b89290c92 0x30bc25584d70a4e 0x2a041b58bfd123a) (w 0x6ec61d8c1d17e2 0x192451e4ac393ee 0x28f635386ab1252 0x77c2ca85d50df9)) (q (w 0x22fc5c78a9909ea 0x1c6440584d7147a 0x1f4c15d815f1022 0x161c3ba811f186e) (w 0x1edc56182190452 0x30ec5fe89f71502 0x86660e81bb17e2 0x103434380b113f1))) (q (q (w 0xe8441e422982be 0x25b44ab847508e2 0x127c27b88328d0f 0xbec24f80ee907b) (w 0x3bc29b8bca81df 0x309420e83db0ada 0x1b0430a86190a8e 0x9c44868c291462)) (q (w 0x8a461c40ef893e 0x20f4614895f184a 0x30bc0778c2706d6 0x86449e84f30d0e) (w 0x9c44fb8bfd1876 0xc0a077c1bb183a 0x306c4a942198052 0xc0e12386cc8453))))) (q (q (q (q (w 0xbec279c68f0769 0x221c1c0889292a7 0x248e13f892292db 0x27de42a883d1119) (w 0x21ec00580090d45 0x28f60c9804093f3 0x22b456a885d0292 0x15242a688950a96)) (q (w 0x153c07580ef01d6 0x43404280429503 0x6740a44ac38216 0x1dac5e5c85d173b) (w 0x9c414a82970f62 0x22542a588ad15aa 0x2f2a5f8c5490a9a 0x1dac54087b104f2))) (q (q (w 0x14e45f88251017e 0x22542a588ad15aa 0x2dfa540c5490a9a 0x13842384ad5819a) (w 0x251e14a894696ff 0x3a24a7c0a9129d 0x151c4534bcb97ca 0x22245f8c84517cb)) (q (w 0x121a540c5491502 0xa418244878d76 0xc1e0148306860b 0x1c7235dc8771505) (w 0x1efc529471d8ff2 0x2a0e2728ad694a7 0x30c256bc4e708dd 0x156c5024c258ab6)))) (q (q (q (w 0x12462a58490940b 0x3ba5f0c55317c1 0xa3c1e040ef81d6 0x6be2aa81ae8783) (w 0x28c25cec2791739 0x144694a31892a 0x261660d898491a7 0x2032397c70b0e5d)) (q (w 0x156c070480d82c6 0x2c9e3be8b2681c3 0x170a5c0c0071701 0xd5454c45c385ae) (w 0x23ae13988ea9533 0x2a12065c01d0195 0xd5c27d4a8586a2 0x28e2ac80a289f7))) (q (q (w 0x305a335c3550cd5 0x9e45854c1785ae 0x29fe25c8a7e9617 0x8e611c80650479) (w 0x24fa11ec5590781 0xc1c5b143c18702 0x24fe0028b80860f 0x2d4a505c27f1415)) (q (w 0x9d430f4b5384fa 0x2e0611f86ca8c3f 0x174c614c4190b19 0x30c65408568985f) (w 0x30de1f082991751 0x1fca51fc193147d 0x72a5c6c381171a 0x12cc3dc4c3b941a)))))))) (q (q (q (q (q (q (q (w 0x3106152811e8f73 0x2caa621c5b511b5 0x334516866706de 0x3e407b80b3015a) (w 0x6640ca86030c92 0xb4c61d8655033a 0x12e4116803904fe 0x18ee31d8258815b)) (q (w 0xb1a0b7c61702dd 0x2fcc1338187041a 0x2cae2a78b9a8c2f 0x10ac5df4c458516) (w 0x31261408560988f 0x312e45382b10fc9 0x17f62f785fd01a9 0xf32626c5070a5d))) (q (q (w 0xd0c2964c4f860a 0x29bc4d34c518a62 0x10642108aba98a7 0x315e15d825698ab) (w 0x31663d6883d0f61 0x22cc44e85b7115d 0x31761ec821898b7 0x317e45184b310b1)) (q (w 0x317c25684b910a9 0x2ace55987e298bf 0x1e743d28c590f55 0x20f440e4c598f4e) (w 0x206440f880f1046 0x317c25587a898c3 0x8b444d4c638a32 0x2e7442c4c658f4e)))) (q (q (q (w 0x1eb44c388ae98cf 0x31ae1ea821898d3 0xd7443d85ad0b41 0x225a636ca8106be) (w 0x12224fbc8a113ee 0x31be1af855906b6 0x21da638c54b0911 0x57451a4c738a86)) (q (w 0x21a40b28c0e98eb 0x219463a875b186e 0x296c3ee854d042a 0x173c6368ba711e2) (w 0x296e19083290656 0x31ca5fac55517e9 0x204c2c3858114b6 0xca41958a8d0ff2))) (q (q (w 0xd7c638458190e6 0x150c5464a5b86b6 0x2a3643b83290656 0x21ba2c0c5810f41) (w 0x8dc2984c7198e2 0x1c4033835906be 0x160443985b9037a 0x154c5e44581951a)) (q (w 0x2f262158bd0951b 0x21ba5e8c2a515f1 0x8fc4714c738912 0x21b4467887298ef) (w 0x1942436c8770a86 0x16e42954c7996fa 0x21cc1af83590b02 0xb142d3435990da))))) (q (q (q (q (w 0x1c4037835d06be 0xf141c480e280e3 0x1c6038887a81c7 0x38a2c0cb690a49) (w 0x38e1ad806f06ba 0x21ba0c1c183036d 0x204a0dbc83d14b6 0x21b646d87dd04e6)) (q (w 0x38a439cacf0d65 0x15b41e1828b052e 0x38e2a6835b06ba 0x1f745c7828b10e5) (w 0x169c43d82b10b22 0x299c0b582a314fe 0x21343ad84b90072 0x2d9c43080e307b2))) (q (q (w 0xd6c1ae835f0a9a 0xd64409822d10da 0xd640db884c81c7 0x2182071c0e310ca) (w 0xf2c1ed884d015a 0x24c43ad817502ba 0x1c8c1a7806f00ce 0xca419585cf1052)) (q (w 0x1c415883590642 0x19e40988db0fba 0x1c403380e310d1 0xc2c437406791b6) (w 0x1f7403880670a96 0x19e1ac881311b6 0x3042037c83d1099 0x1fe40b280718556)))) (q (q (q (w 0x16b42e7886910f6 0x8b452d886f0b76 0xca419583211026 0x124a033c06706b2) (w 0x95c43781930aa2 0xa041ad835f13a6 0x1c72056c06710ee 0xcac19080ad054a)) (q (w 0x1b8c2b040ad8652 0x12dc05680e391ce 0x19c43b828106b2 0xd6425b8560815b) (w 0x2dc403388770502 0x21dc1408359045a 0x151443041b780ce 0x2b40db887a869f))) (q (q (w 0x15cc2aa85aa815b 0x1c720dbc35d06be 0xa8c0db887b0556 0xb34194832b0642) (w 0x12dc2b086ed11aa 0x21dc1408359045a 0x2bb4166406780ce 0x1f72190c22d096e)) (q (w 0x19e40980ad00ce 0x21ba056c2fb0761 0x19c3d0432998de 0x2a04550886e80cf) (w 0x2e52195c3590a96 0x156c47943cb87a6 0x1c7613e88c68b23 0xa8c15581b710f5)))))) (q (q (q (q (q (w 0x6de4da82d10fba 0xb32391c23f0fb9 0xca23d0c277054a 0x1fe4409835915c2) (w 0x21a40b2877e8653 0x21ec2b98bf50b62 0x1b8c4948329036e 0x1efc11386ed11aa)) (q (w 0x6de3fc83591026 0x1efc194c2270f41 0x204c0db87dd0ff2 0x6de37688d506b2) (w 0x20a643d857318d9 0xaac570832b18e5 0x24a41ac835b06be 0x6dc43b88290dc6))) (q (q (w 0x135454c41b79026 0xcae118821d09a2 0x1fe2268c5bb0ad9 0xa5403341b7836e) (w 0x31ca3fcca9b09ab 0xd6c432854d06be 0x16062c082d290db 0x1efc11385fb0efd)) (q (w 0x213443684f7093e 0x218441483591026 0x1d6c1ad835d16ce 0x21943fc85bb10d2) (w 0x17ee4948aa086bb 0x21942a689fb06b9 0xa3c4d0435d80ce 0x20a40378358851f)))) (q (q (q (w 0xd6c1af8c7106ba 0x19c14c899680df 0x2eec5e3869680cf 0x1f7411982b106b7) (w 0x204c2b5854f109a 0x20a4033875b0b76 0x21bc1ae806f10d2 0x21a42dd84d5127a)) (q (w 0xa0c409406780de 0x6dc42684b50ac2 0x1be033887706b2 0x204c12882770e45) (w 0x12d42b08271017e 0x6dc037875b109a 0xd3c033887706b2 0x137a033c06710ee))) (q (q (w 0x173a037c4dd0632 0x113a0dbc4190842 0x24ca119c44d0672 0x23c0ea431985f2) (w 0x160c1d240898112 0x106421086ba83ab 0x1ce03380728673 0x26921a7c0671309)) (q (w 0x19c52e435980ce 0xd7e03386ce86bb 0x22005c0670015 0x19c4e0400980ce) (w 0x19e0338a4a89ab 0x11da26ecbcd0785 0x29b416744df8732 0xe7c239458382d6))))) (q (q (q (q (w 0x12cc24d88568d9f 0x1e7424c87aa8e47 0x108437947238e46 0x1dfe1138b248eb7) (w 0x22223dfc2150595 0x16b450847dd8b5a 0x204e15182648ff3 0x996012802704c9)) (q (w 0x10fc414c50b00e5 0x21361ae85a50b46 0x218601280290791 0x2c12432c4b71315) (w 0x12dc42c48698b5e 0x914181486d8976 0x219611688648607 0x2652437c50917c1))) (q (q (w 0x21de210887389da 0x21ee004800b0d7d 0xccc004800b05b5 0x2c36d42f385e6) (w 0x2d545bb49318012 0xe041e789858a82 0x107c43949a1883a 0x132612384c890e7)) (q (w 0x27e24d2c3890a81 0x11d24dac4210832 0x123a4e0c57b05e6 0x2152264c1b10992) (w 0x2162254c4b50952 0x27ee25488a3095e 0x1502508c4211261 0x15e42a04a4b8992)))) (q (q (q (w 0x2976272847694b7 0x1682533c40d0895 0x17aa536c5730b62 0x19e43664a7f897e) (w 0x8b449643038606 0x24b649c82d48cf3 0xd62567c1ab03a5 0xbca1accc1b06ba)) (q (w 0x8645284b718af6 0x2f36047852c978f 0x15cc4f74be18a56 0x2400586a493df) (w 0xab410e82cc97eb 0xab600486d8843b 0x266c047c08f06f9 0x31b656b852b0a5a))) (q (q (w 0x31be2bd843d0b41 0x29a250fc1df143d 0x12ec6244a698af2 0x31b62738c6c98e3) (w 0xab2639c6ed0ac1 0x31ee21082ad8016 0x236a63ec0bd15d5 0x8fc30b4c7f8b72)) (q (w 0x320e14381b11903 0x37c05384011849 0x1bd456540a78712 0x3216155840195f2) (w 0x6cc643c5470d49 0x156405c80fd16ae 0x322662e826d12aa 0x17d429384d70f81))))))) (q (q (q (q (q (q (w 0xdac0b28b8f0d5a 0x1e042158c5f045a 0x21f43d188851102 0xf7c13683d91912) (w 0x2222356c94318ba 0x9b43568c8997ca 0x2d5a356cc5d07be 0x2e407e86db0366)) (q (w 0x1ab635689550ab2 0x9b43568a8b1029 0x1ab663f83df18ba 0x281c645c2050d65) (w 0x323e05c86cc991b 0x2d5c0d98c9184a2 0x15641c783e301ba 0x2b2a649c289047e))) (q (q (w 0x1f3408f821f12d6 0xf4c4498c95900e 0x22cc3d78c93110e 0x2274410878d02ca) (w 0x26645ab46ad8d5a 0x156435689998362 0xbd617a8ad68d5b 0x1ed22cdc5590b35)) (q (w 0xbd2649c7c31596 0x86c16942f5868a 0x1dca10dc5d1056a 0x2be215ac7831596) (w 0xaac2b0834591be 0x24a44d38830992f 0x2a7e1a98a9e9933 0x174264dc42b0761)))) (q (q (q (w 0x18aa64ec15502c2 0x2bdc3ff462b82c6 0x2e457c86b0993f 0x3284140869a9943) (w 0x9a415182510172 0x328646a8289047e 0x1a6a651c0dd0dda 0x31dc05c869518e2)) (q (w 0x151443f4ca39946 0xf4c3568ca3194b 0x156406e82890b36 0x329e2a288889947) (w 0x1e94654cacb0f29 0xa0410f82d49957 0xad40b28cab195b 0x235437189291926))) (q (q (w 0x32ae3568ca30dda 0x2142657c0fd04a1 0xb3c3288929134e 0x15840b284bb1963) (w 0x1c02659c2811392 0x1e943ca8acb1942 0x9a42cd82a31966 0x32bc144823f0ab2)) (q (w 0x328c6558289047e 0x32b43e74ca18d5a 0x1bb446a878f02ca 0x32ae25d885c9947) (w 0x1ec41408ca30ac2 0x32863568ca11947 0x1bb446a8c9f0f89 0x1ab4140889f193f))))) (q (q (q (q (w 0x158425d88529967 0x1e9c1408cb3196b 0x1b22356c6ad1942 0x32862cd8c770172) (w 0x32ce13482a3134d 0x8fc65782891941 0x2662356c6ad0512 0x220a356c6ad0ab2)) (q (w 0x26662b08545094a 0x1dea650c21f1441 0x20c265bc78905f6 0x21f216cc2d91936) (w 0x1e0265cc89307be 0x112265dc78d07be 0x30b446c4cbd86c6 0x24a430886af0566))) (q (q (w 0xb4432886530cb2 0x5ec05487cd043e 0x83c15181b904a2 0x216c5ab8269023e) (w 0x8fc449855b01ba 0x1cfc42188750512 0x32543c681651156 0x15143c68165081a)) (q (w 0x87c3e0417b8d5a 0x1e0452f8a21185b 0x325a65fc28107a6 0x223c3c187fd094a) (w 0x221a3fec281197e 0x1ff63fe889307a6 0x325e4e48a6f0569 0x324a65fc4a51941)))) (q (q (q (w 0x2884371821f1252 0x325c52f85611927 0x59464a4cc18502 0xebc6608cbb192b) (w 0x5ee356817b0ffa 0x165422884fd0cd5 0x196449486af0566 0x1f0c10f82d10ca2)) (q (w 0x1e0c0b2840d177e 0x1cb4418888f10a2 0x1ff608f82ab07b2 0x32dc5fcc16517f1) (w 0x2b2c37f86191936 0x47c15587fd0856 0x59410f8c0e8ffb 0x1ff465c87810f82))) (q (q (w 0x5ec2af83d907be 0x2444654417b8d5a 0x1e943ce842b05f6 0x15143d183d30ffb) (w 0x2446356817b0f56 0x24443d783d90ff9 0x5ee356817b0f56 0x5ec44583d31949)) (q (w 0xebc1c783e28ffb 0x244447b887e9223 0xa2411f889d0ffa 0x211444b47fd82f6) (w 0xf7c488c87f0a8e 0x2d5a0bdc17b0ffa 0x23dc40a47fd956a 0xa2411f8ab58a8a)))))) (q (q (q (q (q (w 0x15aa660c17b1953 0x205c407883d1802 0x330441083d90a9e 0x1ab40bd8819103a) (w 0x1514459417b8512 0x2222661c17b1983 0x8fc6618cc591ee 0x1b0a661c17b0512)) (q (w 0x1f3c242821f040a 0x247c5ab82a30326 0x1ec4253895501fa 0xf6444a885d05f6) (w 0x1e3c0b288230a9e 0x227c4568cc31046 0x29a0bdc6ad02f6 0xb7c37b40a7848e))) (q (q (w 0x1bde17d8310840b 0x120c0fd812d17a9 0x17cc16882c70c56 0x103c20488d50d5e) (w 0x2efc38086ff0dfa 0x1e0425181650b2e 0x217c394882d109e 0x7ee15185451106)) (q (w 0x10941e68c2505bd 0xc140c9820f03f6 0x262460d826b04d2 0xa34356855b07a6) (w 0x22820fdc23f02f6 0x23dc1f1420f8a86 0x5ec241c28d07c7 0x9420fdc1fb047e)))) (q (q (q (w 0x2fc5eac23f051a 0x156c4c48c909987 0x269a648c23f051a 0xec448786fb100e) (w 0x3244449842b05f6 0x1ab40fd88ab10b6 0x3f45ea41fb82f6 0x120a0fdc17b03f6)) (q (w 0x2ad44104483847e 0x5ec146823f03f6 0x1fc10b816e83f7 0x1b6a487c2cf059a) (w 0x2e436d40a7814e 0x156c4c480a7156b 0xa3418283e3051a 0x7ec356817b047e))) (q (q (w 0x5ec146823f195e 0x3f44c486c6814f 0xf6414689550172 0x2fe435841fb8a9e) (w 0x247c4c482a30dce 0x153c1ef80b901fa 0xf8e2158955051a 0x203c41e8c0111e1)) (q (w 0x1ab40fd83e3103a 0x7ee053854f02f6 0x226c1f1c49f172d 0x1a4c2f981d709aa) (w 0x30c06d80ff076a 0x214c17d8733051a 0x255206dc3d91116 0x226406d8989156a))))) (q (q (q (q (w 0x1ab4053854f03f6 0x22ca053c17b051a 0x120c1ec83d3194e 0x1a8a06dc0a702f6) (w 0x255405c80fd1312 0xa3405380db0a9e 0x10a420340a782f6 0x3f61b0845081b7)) (q (w 0x158207fc1b70f01 0xd3a0bdcacb14de 0x374086810b010a 0x324c64b40858ab6) (w 0x11e425282811332 0xaac0b28bfa83af 0x75c3ca876d0f4a 0x1294140817a83af))) (q (q (w 0x7ee3d1887d0ff6 0x156c06e830500cd 0x7ea1a7c479014e 0xd3a0ebc34f03ae) (w 0x1a443c641fb8512 0x2b2c37f86af069f 0x47c0fd88930856 0x75e14481d7110e)) (q (w 0x2cfa0fdcaf70f85 0xa240eb8407817e 0x8cc45d85ea83af 0x1ab62a288148907) (w 0x75c399cca91041 0x15841408c9e83af 0x22743d38281094a 0xe9a0ebc1d71032)))) (q (q (q (w 0xe3c1c0896301fe 0x2b2c37a8af681ff 0x1bd63fd887d0f82 0xb724ccc4f10b31) (w 0x156406e80670b36 0xa042a288830dea 0x29c05c80bf0512 0x2c52033cc7703ae)) (q (w 0x31dc03386f5817e 0x2142cd8c8e80cf 0x216144823f01ba 0x24a41d980c31965) (w 0x103422686a70d1e 0x1564443878d02ca 0x224c2158289047e 0x8fc14488f7010a))) (q (q (w 0x75c05380671156 0x2160ec818680cf 0x1cca0ebc4190eb5 0x23dc652406780ce) (w 0x227411f82890b37 0x20f43e5406780ce 0x2aa2399c7c30f76 0x20f43bd475b845a)) (q (w 0x326a537c7890f16 0x29c55c4ab5996e 0x1f22033c067172f 0x151444047338e66) (w 0x6ac30b4bd5914a 0x324e2a188ae9923 0x151c64dc543110d 0x327e4228bd597aa)))))))))) (q (q (w 0x221a653c5451105 0x23dc64f4ca9952a 0x19e11f8067051a 0x1ba264fc5471119) (w 0x2ae403345ed8bda 0x2e5c6608067814e 0x19e47c80671112 0x29e3d185450f5d)) (q (w 0x1f7a41bc8370dc5 0x1f925cbc7eb0a8a 0x1ab44104caf8a86 0xac415587d08d5b) (w 0x1967 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853459),(5,128657491853475),(6,131952268165232),(8,89464347826477860678582277),(12,128450877253388956818538501),(24,126033652970105136648265733),(27,990908477529653400),(29,9740205143287027277828),(30,9740205152083120300036),(31,62870636635070971071570060),(32,101166412513432),(33,11275468937),(40,1582216129874555527191914881269764),(47,14351918195407746891782),(51,139653010612377),(55,1639371844329701420),(56,38387564200831634362466336),(57,95668115996806),(65,129660245848911147956273160),(66,97867676278827),(67,101166412513425),(68,941353488532947089),(71,123159329734833),(76,1878015339741216787),(78,9224371956933029175443),(80,100065961246871),(81,636373724560446438963072516243),(83,136353670299688),(86,1540287703718486089),(93,990910679572750483),(100,11437247068867953680409),(101,1764762774112797123438590556241924),(105,1720444884227678255),(106,10256777044239291965458),(109,12987079838376621940768),(112,628941247846624910751009652919),(113,170982179143736),(114,963857191877664914),(115,963870386419859607),(116,963870386419851410),(119,1121496374115246105),(126,1585381974309830688),(127,74356907868130566590332956),(129,792726454291079317),(130,9261256434031359631513),(143,58),(151,11807330373195195154463),(157,130869688240410236721250326),(162,3449209),(164,31133049917339089525587993),(169,85837127659277656353087508),(180,129661463554701342867070988),(183,1947304454500553425822304321011718),(187,15033704600),(188,12819062930),(189,314473343821889596685472456760),(190,89464347826477860678557704),(192,1860009738398629923),(193,819750801170038951),(200,732891939054749633958316810245),(211,10847144907794660253730),(212,402943173672859391873706630938115130540040),(215,9408668240540568248489),(219,128657693253660),(220,1035923583082487970),(221,1121528809709043769),(228,144294679154193265947890597661805279051782),(232,1130524467246309524),(234,77380476854314797773791442),(235,128657693253696),(246,15704924331),(249,6085460710890110692861538700902412),(253,792346307359853098624554041385),(257,128452426897000134244384806),(258,8117526748223207784582),(263,126459139006566),(268,1753287),(269,539060440898657080717902982357675717820422),(270,11806425149669892349999),(272,732891937394493123879929782280),(276,609131183648982553635815882898),(279,15952663001186538795149480332208685060),(281,1585320401457225760),(284,16107577512),(285,1080965077317001382),(286,136904701305001),(301,1544765462204956694),(303,38386973832960382815485977),(306,104465954168967),(310,9372067517708566831302),(327,136903694672041),(328,9445854497301536891033),(342,1053962173263577112),(345,1720444883556638767),(346,14094276312459853176860),(347,9445881521099732934719),(348,1585320401322631191),(351,1720444883153936415),(364,1540348728828502083),(365,108312768168070),(366,13355991186),(367,116009349562502),(371,1053962173800874068),(374,11953940565911115726917),(375,11953868503918762827780),(376,11953940561512800755716),(377,1053968221517553861),(378,1085493419110465733),(379,15302492357),(382,179226167279687),(383,179227241021511),(384,179227241136199),(385,614092616356410652835869638776),(386,1884359),(387,1121528813467664583),(389,4685981958109330333737),(394,279807093712908632553433726984),(396,9076770979996406825031),(399,277332120402588647808542720046),(400,4464621008333893468201),(401,112710814679174),(404,96718530190178667668627501),(405,21103786615272209641360240988515606534),(406,120407396073606),(407,129203489095814),(409,128657491853447),(412,1117021365281136760),(418,13909281916479145967645),(420,9445818464106203160752),(423,106394622251633215219081281),(428,631423775762676315617599103120),(429,31133049917342388127719449),(430,1148522920622030982),(431,105015240040582),(441,12396644407632368042000),(442,12396716465226405969936),(443,12396716473473078755344),(446,123159329734800),(447,131955422757008),(453,140202431144114),(454,981902380739747986),(456,135255433986159),(476,25636626511),(480,123709488275604),(482,999917878962077846),(485,968391030222299270),(497,13208440776058034790470),(505,124826276785104381853261853),(508,9445881518899032973502),(509,1144036915530088609),(512,314466089639638481471925583901),(515,117110337888409),(531,1540284404982276166),(536,12913153249393756520478),(537,12913288357382577635358),(544,1008928926708973726),(545,1144037465621479582),(546,1144036915530088606),(562,13577880060690558484528),(577,32154218092820564882544938410919758646215176224774),(579,13614192579538177277990),(584,1121527164602728614),(596,125352446664809),(608,9187586535382034808872),(610,126941380510144312243609645),(612,1108012514208538793),(613,255046175868089589565036535849),(616,1121531562246734008),(618,1085464828318040198),(622,4990007617582793537179848369430674),(623,1062975420973621459),(633,227054990180374),(637,2576145827663652890332513010057222),(639,1720444883825049647),(640,74357461130824696754151574),(641,13503521126143666995246),(648,1144046262788374758),(649,1080995317913796782),(650,1144046262788374702),(651,13208332683068834390054),(689,2105416),(690,136905372663977),(691,1157543865785925780),(703,34155733455309678701781017),(704,2292184663456304623366733671301152),(705,29319919473864323361079321),(712,137453383598263),(717,8264970105220118814816),(723,1153061708313116862),(724,207263780880406),(737,207996898847158477818741964804),(738,14499438098204019703812),(739,99136086609449551411879961),(740,14647012050793696116740),(741,124521868339641412000743429),(742,15089787958356128956422),(743,128657491853340),(744,14610172612439680614406),(745,17181925502),(746,1914090322020622378),(747,36574175475913289288122393),(748,3547417),(749,15237402452140289875993),(752,3252489),(753,3350793),(754,1925349),(755,3219725),(756,1927601120902733866),(757,2150158270771006118235229424582662),(758,3088713),(759,14794640053176776130566),(760,487302628425351562695454515688255405555718),(761,3481959),(762,3481969),(763,3219733),(765,1860056472676524094),(766,1744480360882367976155257424183302),(769,3449113),(771,3514649),(772,139654620758117),(775,3350811),(776,3416349),(777,3547421),(778,3514697),(779,76775866172376166390087843),(780,3514711),(782,3252519),(783,2576145813759862172041821817110553),(785,3350823),(788,125908645748885),(789,12986944728737324965905),(791,3547433),(792,3186987),(793,3219755),(794,3416365),(795,3547437),(796,3416379),(797,1265545583910117398),(799,3449143),(802,3547447),(803,3383611),(804,3449161),(806,3547451),(807,10872832079),(813,176480139853886),(814,3187015),(816,3219781),(817,3252549),(818,3219805),(820,3252551),(821,2576128492272047016320048250077190),(822,193140408490553001469529890820),(824,3219821),(825,14499618272979467206722),(826,3318111),(828,111225344864155832655814697),(829,14610298737421724516418),(830,38387564232380474274070576),(835,140754200338601),(836,127246231717955110936682569),(839,3383639),(840,12986944728738130567197),(842,10872832072),(844,10872832044),(845,92369849565224),(849,139648849559678),(850,125355198398564),(854,16644735040),(855,3514721),(856,10872832028),(858,3416421),(859,3481957),(861,1117021365079736440),(862,3137895),(863,126454710026342),(867,117658617004118),(868,10872832064),(869,12215279670),(870,136350314676344),(871,1062975420973654229),(872,1396207697866981431),(876,89070643593240),(877,123156175143008),(880,122060489269402),(882,3088753),(883,116559105376340),(887,136903694803128),(888,127006882062505),(889,128657491853376),(890,756688860037980200),(891,99135754595085519187116040),(900,125355600551976),(906,2292179711696774761222180664901661),(907,1080995317913796799),(910,11437526309087750840345),(913,126455112343653),(914,990909029164671124),(915,8191327264458147020934),(917,554626153516774707917492453380),(919,415961757322706005379592093700),(920,140203505017030),(921,8855473100951147782188),(922,564532698138107373520033136656),(938,11806208975238511042601),(941,38387564200831634362531881),(956,136901479096343),(959,96718234970215894076465177),(973,1582191373794258791633498526580740),(976,11806461178467112640560),(988,732891031327367254858969456648),(991,11806713380046446723104),(1003,5030352054746503579426562685247513),(1006,1157562007659987028),(1016,1876053),(1017,1026939476592181396),(1020,141303955308640),(1022,609136019610515423686621864086),(1027,136347965653055),(1030,1062181872851422762905601449992),(1033,828762947891413055),(1043,136905708413144),(1044,9408924976504311513222),(1045,136905372786904),(1047,51510160895823749418672850371321397252),(1049,38387453524891685003911241),(1051,13909308936427240087593),(1053,1414164371814604845),(1054,4685981958111478079561),(1056,9076766456051384959061),(1058,1876180),(1060,136905774383190),(1062,5192928283521803781955003379482758),(1072,1108004270019068039),(1074,4464621008333490692128),(1075,141294761148495),(1076,1148555360108060892),(1078,131949516365865),(1079,9408965510005369086167),(1081,1153061707709161677),(1083,1153061707709063373),(1085,1053968771273293926),(1114,136348502007863),(1115,96723216235160779543216183),(1116,1080990369707925609),(1117,12986944727088997072925),(1118,12986944721041012031517),(1119,12987016787980898795549),(1120,13208377720715449131055),(1121,13208364209916567019561),(1122,95668115996730),(1123,11437373172956122243097),(1124,1153058959399854293),(1125,2150158270771006118228631549427716),(1126,12819284113),(1127,1974501),(1128,3416405),(1129,74356833941526190025367704),(1130,3547457),(1131,106180229023547272559514011692603965251590),(1132,25942680003081725013854013281011702741382419578886),(1133,17181909175),(1134,257511175282179366483094929416),(1135,3088705),(1136,1697892797807788064),(1137,100617260572820),(1138,9445818463004208210065),(1139,3383607),(1140,2629943),(1141,31132238211059700178690080),(1142,31132238211059699977363488),(1143,3383655),(1144,140754200477865),(1145,137455463973047),(1146,3088695),(1147,117110337847449),(1148,14295687321),(1149,1153058410315030681),(1150,2924865),(1151,1153054011597389873),(1152,17114800312),(1153,96717644530288697490612249),(1154,140754603155625),(1155,9076798002144061595846),(1156,1126035158719455379),(1157,1126035161471426738),(1158,1153058408905760952),(1159,435577381976939552253948177742494624317446),(1160,15034122336),(1161,990910679573217433),(1162,756688304644497463),(1163,3137847),(1164,111225344864159682825420845),(1165,136903694934200),(1166,2105573),(1167,136901949841558),(1168,4685968426419525976112),(1169,11806425149668885504025),(1170,12544848945534810628116),(1171,227055460081686),(1172,3383679),(1173,14161477780),(1174,1589806406348177440),(1175,2576145827361679770914531381215273),(1176,1053965472738410592),(1177,9076770979996407218326),(1178,959364587500781715),(1179,136905708183705),(1180,2892097),(1181,1445708813008863264),(1182,140754200355000),(1183,9076761955202013356184),(1184,1121520016569286804),(1185,2039880),(1186,140754200232147),(1187,136905774932116),(1188,2398355983549155508246),(1189,26296534932601733705367577),(1190,125908645748947),(1191,972894631593811989),(1192,140754200355032),(1193,1860043276791914518),(1194,16711606420),(1195,140754199847060),(1196,11474127033020337799188),(1197,39586781077545),(1198,1720444882952609847),(1199,1153058408234655928),(1200,9076766473646993752159),(1201,135255702519986),(1202,3137889),(1203,4685968444013859799120),(1204,31132238197548901095252000),(1205,1724914395571945504),(1206,1117008714118381652),(1207,140754200232119),(1208,101715094208552),(1209,141295700672576),(1210,10872832058),(1211,7859114700806403817619),(1212,954858789118541908),(1213,136904298922168),(1214,9408839395470833500310),(1215,9408852906269715611798),(1216,36574175444402937182748704),(1217,990912329042010260),(1218,5071211533911136053717542293135494),(1219,1080989263015518249),(1220,9076626847213192241302),(1221,4464580475936844415008),(1222,96716463911643084250021920),(1223,117109935120537),(1224,111225344855152482161532973),(1225,140203907670206),(1226,140754603049180),(1227,136904298659993),(1228,1720506457818644542),(1229,140754267250885),(1230,122606352269456),(1231,77379554481080115716620432),(1232,75566940537426716472565894),(1233,17114800344),(1234,1126035161202704531),(1235,1720444883154165822),(1236,1143949493952536631),(1237,1148555359034204350),(1238,130299644903488),(1239,122514613606123305572641435666738422349830),(1240,7932955736791659724950),(1241,111225861386506744732852297),(1242,1144042963045359742),(1243,11437553315291949621270),(1244,137455463973027),(1245,111225344855152483302383633),(1246,1108016365720494249),(1247,132506923606212),(1248,1148555909394112725),(1249,11806488200064675536944),(1250,1108018015256764614),(1251,140203907702992),(1252,206716306653212),(1253,120410819035284),(1254,1121520016569172116),(1255,13023694084103341473824),(1256,116012168552597),(1257,11437445230550160171049),(1258,74356870835014338048475289),(1259,75264709078018909728604312),(1260,1107986675685179542),(1261,500950147445493340739928194793177233260592),(1262,2629913),(1263,10367362937489166041120),(1264,160950945523554989120541605908),(1265,334868425006228215408098527200119993081876),(1266,3088665),(1267,732891937394506636878170759173),(1268,9076653869361651851427),(1269,1876173),(1270,1053962173263708200),(1271,1148554810687865022),(1272,84627500849882925092773908),(1273,99135754491495030974652441),(1274,693275741144415467583658205204),(1275,69521647352062761900056676),(1276,1144042962843959422),(1277,131956697145449),(1278,240188780588150950705280237588),(1279,2048704126141286925042070294044694),(1280,279796514172965306069961351188),(1281,11806208975238510911513),(1282,968375087236694163),(1283,12987016787981905764384),(1284,2695489),(1285,279803768023152512159233417241),(1286,10957658747847871692832),(1287,2109531549725297279084583215955976),(1288,8634085154323267493984),(1289,136905708413097),(1290,1445708812874547232),(1291,99136086640987943144554504),(1292,16845357141),(1293,693275741587213894793495289881),(1294,3449129),(1295,14955397168716223824780826801470488580),(1296,36573843402994765862928413),(1297,74357461157846844609806505),(1298,2743306110902257618317400337951213651017015316),(1299,3481897),(1300,11843273600171770306601),(1301,139653278580857),(1302,1582191373794443236556237485244420),(1303,9445854497300731469977),(1304,108203546837467422882717769),(1305,299615645498825792032363225113),(1306,26296534919090384597680153),(1307,13577871053491303743536),(1308,972894629849628806),(1309,1143983578947248183),(1310,101166412398631),(1311,135255433273383),(1312,19647110820264355536486408),(1313,136905372663992),(1314,136904701575352),(1315,2941225),(1316,11474127033020337799176),(1317,9224480049370796318889),(1318,1153057310467915981),(1319,1148555359436816562),(1320,140203907670214),(1321,128657491853356),(1322,9076798002144061571095),(1323,140203907670182),(1324,111225344855152483302449200),(1325,1148553160681996466),(1326,15772459204),(1327,126455112474729),(1328,210022760964158),(1329,126451958292585),(1330,348491517940618170126855715686683899199520),(1331,106389051217822766613135389),(1332,9445881518899972595902),(1333,130857387614374),(1334,1148553160883445982),(1335,8855473053120378626076),(1336,136905372663961),(1337,141303955308608),(1338,10957874945921974403120),(1339,111225344855152482161369129),(1340,136905708413112),(1341,235851083202582),(1342,1148554810687684792),(1343,4766589109642071602924424840478726),(1344,16712130686),(1345,130307497607280),(1346,2292174757820739162940200003551238),(1347,1121528813870391511),(1348,693275741587213899192548532249),(1349,15301517376),(1350,633902377437122862257838407832),(1351,90673421170501635002310673),(1352,15237276342003666550819),(1353,1117025214645616760),(1354,136354743648341),(1355,732894658104826098746225098777),(1356,2576128492272046993798200480104454),(1357,140754200223928),(1358,3023177),(1359,30830265051100522454581254),(1360,1720444884228038718),(1361,115758226189219106992234521),(1362,1445725306958438462),(1363,38387564200831634563858480),(1364,38387564200831634362531888),(1365,13577880128860883583024),(1366,123314344747336099095494722),(1367,572017632124526662),(1368,9372054006909886062790),(1369,115460680878412492402311222),(1370,12618608844157127155740),(1371,77380624486822979907141840),(1372,16711876791),(1373,1053962173263822902),(1374,28412966746631784064270356),(1375,125356540076086),(1376,123149664657433),(1377,7969822194543208087700),(1378,963857191877664917),(1379,1080995318115123374),(1380,402940850404171992541148535043096561524744),(1381,14093884482798926438459),(1382,2941271),(1383,828762948092846216),(1384,140754198986806),(1385,250093207523047756379608817689),(1386,693275741660924309344107044884),(1387,16175112388),(1388,9076653868811559428119),(1389,9224362949183414198299),(1390,96718751334931471333040153),(1391,12013682752),(1392,14093884491596093202491),(1393,141295700803648),(1394,1720444882952659003),(1395,11806208973589243617321),(1396,193520556695584),(1397,9224480020230516654214),(1398,176479737282616),(1399,1531270607986597908),(1400,1657386792259280944),(1401,141295700803680),(1402,1261038684137005063),(1403,96718751334931471333171241),(1404,11806353092076257083421),(1405,11806776430440827191328),(1406,980472087565787576298069237766),(1407,7583703081),(1408,487335862208548828691430625266151129948185),(1409,7969961829220125237271),(1410,1153058959735431388),(1411,684613670860562456),(1412,11806353092076257083417),(1413,6287740115727710018373574700695556),(1414,125358553636948),(1415,210021687222334),(1416,732891937394538163725098360867),(1417,36574175475913289288097817),(1418,116559507824680),(1419,756671265435885608),(1420,1697892797807788080),(1421,1720444884228071486),(1422,131953409015920),(1423,139649990410366),(1424,986407079945846932),(1425,1661864000386105376),(1426,11806353092075854364697),(1427,32039854976019803310096400),(1428,9445881518900375281886),(1429,1121520014622908569),(1430,17114800311),(1431,66527500435497),(1432,125352446599209),(1433,137455464046739),(1434,38386973832962032150175769),(1435,38386973832960382882734105),(1436,16644464760),(1437,100059383668761),(1438,4169432578455213834248),(1439,12349530260),(1440,38387564205351178317865007),(1441,84627943648315082530856985),(1442,136905372737751),(1443,9187518989085145628834),(1444,84633994675762269868204040),(1445,38386973832960382815510553),(1446,38387564232380474274332752),(1447,15975344272682709868585),(1448,31133049917344037797814313),(1449,36573474423075646063558681),(1450,108314177724550),(1451,1107986124788408470),(1452,84626873593025476553809925),(1453,77380144799408472895103136),(1454,1026944424528748748),(1455,819743653069250706),(1456,84628017358724685541613588),(1457,1121531563320549592),(1458,9445881521099733590183),(1459,1121518367436087494),(1460,3023169),(1461,2292179711696774707174586888618009),(1462,89464679944441726964629529),(1463,108313909018758),(1464,9408970009756571443397),(1465,1153054011127726206),(1466,990910679572963476),(1467,990910679707459780),(1468,16711950551),(1469,15772049542),(1470,1860056471602651198),(1471,16175161573),(1472,1466422),(1473,140204444369074),(1474,1126035161202991282),(1475,33249297426084380874948676),(1476,101166411554825),(1477,9445881518899301408958),(1478,609135416070086959987015729304),(1479,12987016787982039982112),(1480,272378244514546306219145355289),(1481,100065759780921),(1482,972894629849669766),(1483,136353670414390),(1484,38387564205356125449076774),(1485,1121531562246471833),(1486,3800421132487614603289),(1487,13208620918393929523270),(1488,84628386370172851560062996),(1489,19647332217222037070069768),(1490,227057674731582),(1491,140754199961769),(1492,1121528813467664568),(1493,1153058408234418329),(1494,140204444491929),(1495,140204444623017),(1496,140204444623032),(1497,38387564223371075928965168),(1498,9408960997608574730390),(1499,140204444491991),(1500,136904701427878),(1501,12618036865012607672345),(1502,628948803854353926367921750168),(1503,4685909895569302077472),(1504,11437445227251558064150),(1505,15827770333838069653529),(1506,2576106206327918440216363035443208),(1507,140203907670230),(1508,103367843513969610435665942),(1509,4381530368342877960579801465110664),(1510,9445818464107209826449),(1511,10367462016680968249369),(1512,96717644530287048760156189),(1513,136903627808952),(1514,16644866260),(1515,15237474523479364001817),(1516,1121517267924459668),(1517,136903627808937),(1518,140754200354985),(1519,9445881521099398504607),(1520,1153054011731837073),(1521,10883930309550351187974),(1522,139653278580821),(1523,968391031162069145),(1524,12987016787982040137801),(1525,12987079838376621506589),(1526,1117023015085490296),(1527,11806488200064608370713),(1528,139652204838997),(1529,9076626847213796245663),(1530,1053967671761666148),(1531,12013854784),(1532,38386973864499874529525789),(1533,38386973832974676936359965),(1534,1144014369366417433),(1535,8117540287063797284998),(1536,141303955193920),(1537,125351909687345),(1538,126451421331505),(1539,116555816534065),(1540,141303955308588),(1541,1157562009539035248),(1542,819708464737198134),(1543,4685909891719199326240),(1544,38387564200831634563792928),(1545,684600474036609048),(1546,45943867055247627838160920),(1547,2150185509078721673959301611405318),(1548,990909029164441747),(1549,1107986675685277831),(1550,17114800185),(1551,633902378359595186577796161735),(1552,75566940505900969258008722),(1553,633902378211994207992778834132),(1554,999917328065290387),(1555,1008906378532036633),(1556,1153058959399805141),(1557,125354526810136),(1558,954809304853389353),(1559,1153051261677510782),(1560,140754200232062),(1561,828762948092846232),(1562,8412706206641659936916),(1563,1121528813467279513),(1564,100059383562265),(1565,2109531549725297279084583350173704),(1566,8523358271),(1567,1108016365720379555),(1568,4362592311),(1569,140204444491959),(1570,136904298651801),(1571,4685909894469454905376),(1572,1693419987324641321),(1573,9371972910221762240575),(1574,77380661380311127393173680),(1575,9076834034239615418518),(1576,1153054011731583152),(1577,1697926885017313342),(1578,1053963823135244342),(1579,11437553315291949621286),(1580,76775645018635407138816040),(1581,9482743415871583944800),(1582,136903761911961),(1583,131956697014313),(1584,9372026979813891432512),(1585,1026913081601368137),(1586,8855446054062535483441),(1587,72539681711468855488225305),(1588,9150666049826107293801),(1589,136904298930375),(1590,9445858998153257984224),(1591,9445881518900173824215),(1592,1693419985244266537),(1593,237502632624184),(1594,26296534919090384597655577),(1595,12282175636),(1596,1445725305884565566),(1597,8634071641874781896728),(1598,75566940483363176556175494),(1599,16712081591),(1600,9372053976120137400483),(1601,9372054001958660677795),(1602,38386973832963681618952221),(1603,125355198398549),(1604,139653279285374),(1605,1589806406750830624),(1606,279803768724151304958333288480),(1607,1116981778298609784),(1608,76775866172376166390112419),(1609,136355548889189),(1610,614056647307976855513528082461),(1611,64682217367366268661202972),(1612,15237974445029845393470),(1613,136353669750868),(1614,119686534126683053747314694),(1615,125358687567957),(1616,299612925157333121948908331037),(1617,9371702663459203981377),(1618,123159530381408),(1619,126458065264742),(1620,136354744402040),(1621,1143983582705688617),(1622,11806461178466173001760),(1623,125356540370998),(1624,529876723787908167344234889248),(1625,100064081485887),(1626,13872960416273010196521),(1628,8006850782430895980628),(1629,977365239832674332),(1630,12986944728738600427593),(1631,299612622925878218291614654493),(1632,139654620758101),(1633,117110270664857),(1634,9371774749642691952724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123241bc2b1106d 0x129c42d4cb78326 0x1faa663ca5f1156 0x2082664c2730502) (w 0x332666487d304f6 0x332e2a58a7904d9 0xeaa666c54b14f1 0x2e5a667c57705e6)) (q (w 0x7c12e4b9780ce 0x30b4169425d803a 0x31c40b286ed11aa 0x33242a2884f0f02) (w 0x30b65cb82b100ce 0x239c2ab86d10915 0x248432888ab09e2 0xac410f82d311d6))) (q (q (w 0x2e5c0338cc90f9a 0x1b46616878d02ca 0x5943688c471125 0x30b4443878d081a) (w 0x1e1a368cb970562 0x32ec616c8450a8e 0x2fec3f04cd18abe 0x1f0a5fdc1650fbe)) (q (w 0x332c44788eb043e 0x2efc215888d052e 0x23ae0b2840d0a8e 0x21f463ccc7915f1) (w 0x33446598bfb11d6 0x2afa475cc5d07b2 0x23ac13987df108a 0x1e92475c0670da2)))) (q (q (q (w 0x59405383d9188e 0x1e8c3b682b1081a 0x23ae03388eb0f26 0x206a5fdc5451041) (w 0x20542a38c47908a 0xb4a475c8eb19a3 0x315a115c22b02c2 0x1f143aa8cd391d2)) (q (w 0x335613982b10ffe 0x31c2475c8eb1221 0x1dec1588cd798a6 0x1dc465d876d0f06) (w 0x12ec0bd87d099b3 0x33243f587e10fb2 0x336e46a82ce82f7 0x59444988e118e1))) (q (q (w 0x273c5c74cdd8562 0x335c64a49cf845a 0x1c0264ac2b119ba 0x32c266bc9a719b6) (w 0xac46648165192a 0xf4c1c78cd902f6 0x325603388eb07be 0x1e94158827719ad)) (q (w 0x59464a87930f5e 0xf4c1c7806719b2 0x1fba64ac8eb07be 0x1b8c5be8cb18576) (w 0x332425d856119b3 0x1e5c4108817101e 0xf7c0338c950fa6 0x284264ac8eb07a6))))) (q (q (q (q (w 0x1d543e24a118832 0x158437688d50562 0x12ec40c889d04e6 0x1f8c3d3889d10a6) (w 0x19c47583df192a 0x32562a287ea91d7 0x96266dc07d08a1 0x29a52ac53f14aa)) (q (w 0x36439340a78da2 0x29c35643898712 0x1ab614b856e814f 0x10ac3f086d18a9a) (w 0x337e033877099bb 0x2ab45f48ba50d4d 0x5b45a084f50b9a 0x273c1b5892f02b6))) (q (q (w 0x56e13982b10972 0x15b22e6c8490d59 0x245c2cb4b41852e 0x152c356491798ae) (w 0x8b40ad877a8d5b 0x15345a085b90f16 0x56e3bb877d0e0e 0x2e961588b510ef5)) (q (w 0x1e0c5d28a450f11 0x29c475829702b6 0x1e0a0adc78119be 0x23ac0ad842b0da2) (w 0x25ac2cc415b814e 0x25ae0b2822d09ee 0xa5c4b58a430fd1 0x25ac52287e692d7)))) (q (q (q (w 0x19c4758cb3052e 0x13d4542845092d7 0x24a4357859501a6 0x1c4416886510cb2) (w 0x33744b54ba58faa 0x56c05388eb00ce 0x67448b811e92d7 0xb4a5f4c2730562)) (q (w 0xac40b2822d0cb6 0x1ab4454465b84e6 0x196e5388be90cb6 0x67408f8cd315f1) (w 0x10ac2e682730562 0x23ac0ad896b0cb6 0x17363b6815b814e 0x196e3d182b117f1))) (q (q (w 0x1e92356caa515f1 0xa5c32d842b1236 0x19c0ad87930b9a 0x31820adc0a711d6) (w 0x1b4440b8a450a32 0x30042b845cd852e 0x56c47585cd052e 0x2c3c52a40a7814e)) (q (w 0x3fc0adc8e71252 0x1e2405f86e30aae 0x106417940ff9392 0x196e54184708b9b) (w 0x1fac15888ed0f99 0x1942368c78d02ca 0x155c4b18af902b6 0xe9c19c86d11156)))))) (q (q (q (q (q (w 0x1fac3c682b1017e 0x11420adccc90702 0x1abc159844d0cd6 0x1b8c37587e71252) (w 0x1f642a08c710aae 0x101462a84bf0aea 0x2fc0b283a70d96 0xe0438887d50ee2)) (q (w 0x10bc334821a8d97 0xee42cb802105fa 0x194437d84850456 0x239c31f81650be6) (w 0x274c63889c90c82 0xac40ce84a5106e 0x21845bd85408437 0xbcc2ba88570aae))) (q (q (w 0x2fc1d383a90832 0x8ae1c0834518e2 0x258c12182410d49 0xe9c20c842117ea) (w 0x8ac45080bf0aae 0x1b2c158821b01fe 0x19c664815b0a86 0x29c4758381075e)) (q (w 0x150c2f287a881ff 0xe9c20c842113da 0x23ac07f87af017e 0x14b207fc0a70702) (w 0x2c0c2cb408f811e 0x239c494825902b7 0x19c0bd87928437 0x314c3c1417b81fe)))) (q (q (q (w 0x31c4428422b9392 0x19544948145134e 0xac41158af90ca2 0x5ec07f80671992) (w 0x224c63c878c8457 0x3fc0338cc90456 0x1e52115c17b0562 0x9dc17ec76d0802)) (q (w 0xac411587af0f4a 0x2f6207fc0ff02f6 0x153405f8b410b12 0x3fc05388eb02f7) (w 0x1f8420087708457 0x10ac32881fa868b 0x6744e9891711ce 0xee6424893683f7))) (q (q (w 0x1c043b788d515ed 0x7ec1dc8acb0802 0x19c08f8cb3068a 0x7ee11580ff014e) (w 0x2354168821f0f65 0x2b2c3b8870102ca 0x9cc3f0811f1966 0x7ee033822b03f6)) (q (w 0x23ac0bd82fd0f49 0x1e4c15880a701fe 0x1eb2115c06703f6 0xb443c882271486) (w 0x1c0446a876d02ca 0x5ec3d2811f1596 0x1e4c158822b04e2 0x29c475806703f6))))) (q (q (q (q (w 0x56c4db40ff81fe 0x158410d86e282b7 0x1c6c3e9880f0976 0xe040338cc91042) (w 0x19c3e988eb1962 0x5ee05380ff0f2e 0x205c66c8b2f0ac1 0x332441087d302f6)) (q (w 0x5ee03380ff0f2e 0x2fc14b871b1471 0x29c0bd80ff11d6 0x269c5a78700814f) (w 0x5ee2a2889c81ff 0x291444c819d19a9 0x38c4e941fb852e 0x9cc15880e3894a))) (q (q (w 0x22743d380670fc6 0x86210dc0a71032 0x64c245848d0aae 0x248447384f104ae) (w 0xac410f87550ca2 0x1e9c03387e304e6 0x29c10d88991032 0x23ac0fd80a70f8a)) (q (w 0x20643d380670fc6 0x10ac3f040a7814e 0x2e920fdc3d917f2 0x194449483f3057e) (w 0x86e206816505a2 0x1fa410d82270f65 0x47c65981fb1486 0x1f7c5cb82990ee2)))) (q (q (q (w 0x7ee05380670fa6 0x86e1ab83550b31 0x8ae45788cf1951 0x2be432c86af140e) (w 0x216c3c68165081a 0xbf60fd82b10a8a 0x9421a2c2271919 0x77c33543b99672)) (q (w 0x216c1a2822a87e7 0x1e3420681650562 0x7ec17e82770f9a 0x19ac45e42fd97f6) (w 0x77c23d84b5063e 0x16542b08beb0402 0x213c62b829d0b2e 0x191c49481450d5e))) (q (q (w 0x194432a865911ce 0x1fec3e0816515f2 0x221c15882770f02 0xbf440a8729105a) (w 0xdac4c842fd83f6 0x1e2c200c4ab09ae 0x2ad46658ccd0f0e 0x1bfc37e86190bea)) (q (w 0x1dbc3bd8783056a 0x166614c83d918ba 0x29c17e82991236 0x1b4653787828d97) (w 0x16645218a450d96 0x166605382fd0532 0xa7422882b307e5 0x1a2432586ab0df6))))))) (q (q (q (q (q (q (w 0x14e44248687111a 0xd144488a130b72 0x1f0c396883110a2 0xf645fc842b023e) (w 0xac40b2840d0532 0x1a2626b8bb287e7 0x3042355c2991235 0x224444786cb844e)) (q (w 0x1aac5fc842b0f86 0x5941f98a43148a 0x29c17e82990b32 0x2a2a1f9c1fb0562) (w 0x166663085b90d0e 0x205c2cc8ccb1515 0xbf414c83d918ba 0x17222ccc3f3014e))) (q (q (w 0x2a642e8839305d6 0x259c22881630242 0x45408b8a85081a 0x76c0ee81df0226) (w 0x2344357829d053e 0x1c0437c86ff0c9a 0x1fbc3db82bb1542 0x291440e877509ee)) (q (w 0x1c642cc8a43103e 0x7ec1f988111016 0x48617e80a70532 0xbae0ef81130905) (w 0x1934357829d053e 0x1c0437f8225042e 0x1f040b28acb181e 0x21f42158781023e)))) (q (q (q (w 0x217c416872907b2 0x59460843d98562 0x29144418781180e 0xa641ec8a43110a) (w 0x205415880a705fa 0x1f62090c1fb0242 0x1f9c3f487e1107a 0x1fa44678cae83f7)) (q (w 0x2b2c37f86af171e 0x10ac3b887d102ca 0xbf63f587e10fb2 0x12d444688cf1121) (w 0x19540a28561095e 0x9dc3c18165059e 0x335a1ecccb910a2 0x9dc64b43f38562))) (q (q (w 0xf4c17e838f1976 0xfca2ccc0670242 0x44c4d743f382ca 0xa7c14e862b042e) (w 0x235432686af05a2 0x1c0437f840f0812 0x1f3408f8acb177e 0x21d4421873f10b6)) (q (w 0x16640b283f304ee 0xbf415883d90856 0x4841c7806707a6 0xa4c38983ca87b3) (w 0x3645b742fd85fa 0x43c085802311ee 0x272206cc293017e 0x42e3c6827711c2))))) (q (q (q (q (w 0xe220a1c1430885 0x218416d43898006 0xe244c785390482 0xe9c20c80d90286) (w 0x36605f83810752 0x223a0a1cc970f19 0x128c2788193091a 0xfcc428859504ae)) (q (w 0x24a447382190ac2 0xb3c32a81450ca2 0x224a1c4c2b102ca 0xac40a1838918f2) (w 0xf6406c806705fa 0xbaa0a1c121014e 0xa7414f8225042e 0x235432686af05a2))) (q (q (w 0x2b2c3e687010dfe 0x1e3408f842b02ca 0x21d4421873f1126 0xac406c814304ee) (w 0x29c03383d905fa 0x159c51741438242 0x2fc47b85390a7e 0x50c175c3df0532)) (q (w 0x28e20a1c121014e 0xe0c59042fd8e82 0x17ac0918cbc8713 0x45c0ed81df0906) (w 0xa7c14e862b0226 0x1c0437f864d0d5e 0x205c407842b134e 0x1c64405881107a6)))) (q (q (q (w 0x17ac1b1880e8247 0xa74224811703b6 0x1abc0ab8163053e 0x1c0437f8bbf0c9a) (w 0x1c644058811134e 0x108437984bf0856 0xe241d38817080a 0x1edc15d812301b2)) (q (w 0x19c3e987750fde 0x50c14980bf1256 0x2aa206cc0a70242 0x2e41284121844e) (w 0x151c43f41238486 0x3644884143912e 0xd8e12086da82af 0x55c14988f70486))) (q (q (w 0x22ca06cc0d9014e 0x364411889f1946 0x123c53188b082af 0x86429c8561119e) (w 0xa4c3a282510796 0x15144448a2b017e 0x239c0a282570326 0xa9457c86510caa)) (q (w 0x9dc0ab878f1012 0x1fb4411889f1166 0x21720abc0d900ce 0x1abc45883cb940e) (w 0xb2c4568659199a 0x103410f82a512d2 0x1e3c3e7880902ca 0xf2a1ecc29704e6)))))) (q (q (q (q (q (w 0xa9416886590d5e 0x20241138165081a 0x284c458878f0f9e 0xf2e54083d90f62) (w 0xf2c1ecc9371111 0x208c44f81571502 0x19e03380d90fda 0x26f206cc4290b2d)) (q (w 0x10bc27d41578ab2 0x102c1b384508797 0x2c1417a8ad687e7 0x16541e5859685eb) (w 0xf42f186848797 0x1f4577830d06ea 0x1f61c9845101f2 0x1da2205c4f50cf5))) (q (q (w 0x211461544438a8a 0x1d2a2b3c0670907 0x1f22ccc2cd043e 0x1abc0958393002a) (w 0x196430888d10c06 0x6ec16786530caa 0x1034058816b0a32 0x174649c82ce80fb)) (q (w 0x17a2f1c21f0f71 0x1a0433f867309fe 0xb5c18683cb06ea 0x86c07c839315de) (w 0x10bc5df437595ea 0x2344301837489ff 0x194432986551252 0x1a621bac45101b6)))) (q (q (q (w 0x285416946818486 0x3e2342c23106e2 0x196430186af19b6 0x13fc1ba46ab8caa) (w 0x1aac32c86af02d6 0x3bc3c9437595f2 0x19b400e80f08df3 0x13402482d70796)) (q (w 0x34c095839307e6 0x184446886030d5e 0x194c32a86591252 0x89c1a282d10ca2) (w 0xf2e0b5840d09fe 0xdd21f9c5450f19 0x1034058837582d6 0xc1227fc3f3187a))) (q (q (w 0x3045028c250362 0x10942158893167e 0x1fac40387af177e 0x9c413a828304fe) (w 0x19c1f9840d09fe 0x1dea1f9c56702d6 0x1db45a484ff8072 0x1e2c09087888df7)) (q (w 0x1dbc37d8a13047a 0xaac16786550c06 0x1aaa090c54d023e 0x17242f78aad0166) (w 0x464305860d0c1e 0xa7c100817f03be 0x26dc62b80c5053a 0x165406d81210ee2))))) (q (q (q (q (w 0x24a435782bf056a 0x194432c88e70c8e 0x47c155816b059e 0x1c1c3bb877d0ede) (w 0x1e2c36587888167 0x1db42a78a13047a 0x1dbc059827f1872 0x2ce08f82ab02d6)) (q (w 0x103405882ab06e9 0x281c4b28aa081b7 0x8f43e587bb0f92 0x130208cc7910376) (w 0x2552090c54f04e2 0xc1461282b58182 0x48403e823d1122 0x9fc37c81190796))) (q (q (w 0x10a421580db04ea 0x10345df842506aa 0x47c15580b30162 0x159c033816b07e6) (w 0x1e12059c17b00fb 0x27c442940db80fa 0x87c16586550c06 0x4865b0888a8233)) (q (w 0x2c40ae81190f89 0x2aa408f41198f4e 0x1f1444c889b044e 0x5ee2a7823d1426) (w 0xafe21886750c41 0x165c0ee8117034e 0x31d457080d3053e 0x1ffc62b80c9053a)))) (q (q (q (w 0x222c06689e086eb 0x226a1e5ca130a9a 0x1f8c0de83cb06ea 0x24a432388e702f6) (w 0xdd60ae82cf0ca2 0x226c509854d0241 0x19543018375044e 0x5740bd87e3059e)) (q (w 0x46605881190f8a 0x226c3e286cb1131 0x153c3d38a13047a 0x30f408c8c2704fe) (w 0x1f405980db02ba 0x3f4297407d8ace 0x36e4f483028167 0x1f207ec01d0bf9))) (q (q (w 0x1da203ec58f071e 0x249208cc27f0502 0x25945c7412191a2 0x315c51f859482f7) (w 0x19441bac8e71252 0x288a1f9c7550797 0x311403e44318ab2 0x2cac2a288068983)) (q (w 0xaac138807d0e9e 0xbec1f145679966 0x1f42dd88da87c7 0x130626084430bfb) (w 0x22ba305c49710a9 0x211454a460d919e 0x13062a284c1071e 0x8fc64781b30c2d)))))))) (q (q (q (q (q (q (q (w 0x2cac45582510ab2 0x183e11f807d0b1e 0x1d3230bc3e11489 0x33243d74675922a) (w 0x1f8413987a48d57 0x1fa413987ac8d97 0x1bf42f983e28df7 0x9cc3d543e39542)) (q (w 0x2ea437d47d18fce 0x1f41f0827107c6 0xf8c48d86ca87c7 0x1f41f087d104e2) (w 0x1f64139879c87c7 0x9dc3c943e387c6 0xf8c365ccc90d56 0xf8e26085670cea))) (q (q (w 0x2e6437f825514f5 0x1d7c17d82559542 0x1d9c24f83d50df7 0x13423e8c7570376) (w 0x153437d483784e2 0x1d5c24f87d1106e 0x9dc3b481bb0ece 0x159c03e874d0eca)) (q (w 0x327a37dc3e30982 0x246a3e8c38f108a 0x20de03e83e104e2 0x1bf43f285f31461) (w 0x127c17d8aa104aa 0x228a12ac38f108a 0x95403e8c370a8e 0x228212ac38f108a)))) (q (q (q (w 0x1f4442282550a8e 0x159c4a1838f106e 0x95637d83e30982 0xe3c64a82771951) (w 0x130412a83e38fe2 0x1da42dd8bdc84ab 0x2e6c3a6867504ee 0x9c412a854b0982)) (q (w 0xd9427d425580fa 0x149c08b813506de 0x24a42fa829f0b2e 0x19f432886570c8e) (w 0x130412a83e2826b 0x19d40dd876684ab 0x130620f858c87c7 0x1be22b3ca930d76))) (q (q (w 0x95413f82750bfa 0x36e2ad80da8ceb 0x8fc135809b0181 0x574038811e8183) (w 0x6c437dc8ab0f1a 0x9d43f587cd044e 0x1f46141827f0f5e 0x1f4406085590df5)) (q (w 0x89c0758271071e 0xa0c13a87eb0f9a 0x1fac11f827104a2 0xe3c115828304ea) (w 0x30612a82830cea 0x248a115c22d154d 0x290212acb4313ba 0x28a233ac167006a))))) (q (q (q (q (w 0xe40e546fb8562 0x20de635826c8fa3 0xa74424c17f034d 0x11c4555848a917b) (w 0x180c50e8ac88917 0x6a60be81a891c3 0x2ea2475c15915f9 0xa42488c3e1052e)) (q (w 0xd5455742918a9e 0x245e431835306ae 0x1f46158297132d 0x1d3418587649237) (w 0x136446549258ece 0x194c25c81350062 0x1944494859509ea 0xe3c422891a8063))) (q (q (w 0x20de41b895089b3 0x246e5a189dd15b9 0x151c45182550f0d 0xfc4117425589b2) (w 0x231c14f8195018a 0x32462b89b70b2e 0x24a450e8191023e 0x194432a88e70c8e)) (q (w 0x17f43ec82b117de 0x136403e80c1088e 0x215438f882518be 0x8be12a8859045a) (w 0x5745a1821f13bd 0xaac2a387870f8e 0x215a12ac0c1023e 0x31d44e98851150e)))) (q (q (q (w 0x194447388db0fb2 0x1eec0ae821f0596 0xaac08f85bb0ef6 0x3041178255023e) (w 0x1e22117c4d900fa 0x47c48d878b0eb6 0x9562c785bb106e 0x1f622fec4ed14a5)) (q (w 0x215c42c830b11b6 0x163c467883704aa 0x30411782558b76 0x1342117c4d900fa) (w 0x1c2226cc54f0516 0x1af45184709845e 0x89c3c846bd9542 0x163c41b87ab1552))) (q (q (w 0x1f42dd811f0f5a 0x233c384822f0182 0x300c4e1422f8e12 0x1f9462585fb0ca2) (w 0xa462dd858f0522 0x236c3f28c4b06b5 0x223442a82910ec6 0x3042c78295121a)) (q (w 0x151c03e85bb045e 0x16ec5ee822e8523 0x26dc08f470980fa 0x21545dd86970c8a) (w 0x2de43f2888d019a 0x228c61b8ba70ec6 0x151c38488a10522 0x8bc060807d0b76)))))) (q (q (q (q (q (w 0xa54020422f8fe2 0xa462dd86868083 0x2752384c5bf0d0d 0x2b6407b491b8ab6) (w 0x259e149860e92cb 0x25ae0ae80b101e5 0x110a4c8c4b7162d 0x82c0c14997845e)) (q (w 0x82e63583068307 0x29f2183c55114d1 0x15244f749af8a92 0x27562a98c6e937b) (w 0x2842439c5b110e5 0x6f466349e1883a 0x132629c84c893df 0x1be2502c021153d))) (q (q (w 0xa341ac46f99676 0x21362aa884c86b3 0xc0a508c5591495 0x156464143038ab6) (w 0x288e1228c90942b 0xd62514c2930771 0x134c26243598aaa 0x21961408864898b)) (q (w 0x1a124d0c55b1341 0xa24307416d82da 0x30461e822b132e 0x8ae2a2822f0f5e) (w 0xb34113822f0f99 0x183e2a280c1187a 0x151408f8ae112cd 0x8ac30786511252)))) (q (q (q (w 0x8bc3c6422b932e 0x1cfc018885a8c1f 0x1f340ca88751086 0x239c4db809718ae) (w 0x1944323829f022e 0x30f4060822d059a 0x8bc11587eb023e 0x146406088b68063)) (q (w 0x1a16117822b0fd6 0x13420880b50255 0x17143398c9d03ce 0x69c30d861d0c66) (w 0x5fc04b84c3022e 0xa7c0698ae10b2a 0x184462b89b7053a 0x194c47386471252))) (q (q (w 0x21d401886850ca2 0x1fac08f873f1086 0x8ac61e822f0182 0x2d645e8c568063) (w 0x151430785450061 0x10340b28c8c8063 0x79e1ea84d0834f 0x2a52115c5451155)) (q (w 0x2c57544118a8a 0x186e5a1885a8c1f 0x8bc08f87d70061 0x1a162a2822f0f1a) (w 0x2a8445585591449 0x2c416986511252 0x89c143823f02ba 0x1a143d78c3d0f9a))))) (q (q (q (q (w 0x1e340608031045e 0x2f3c4b547d7845e 0xc406682b104ea 0x8bc3f588930f1a) (w 0x18ec4b548bd8fae 0x235445b463b84ea 0x146408f8ae10e02 0x1fac455803104ea)) (q (w 0x2d245bc7d7045e 0x34c2cb8117057e 0x191c49480c9053e 0x47c501865111ce) (w 0xac401882750d0a 0x8bc3f5807d088e 0x11e445e83af0fae 0xc6117878d116e))) (q (q (w 0x26c2064c2270f99 0x156428042bf850e 0xa1c2184501850e 0xc62a280308863) (w 0x1a162ac81b104dd 0x22bc467822f1529 0x1b4a3ebc22f0062 0x130c05a85030c46)) (q (w 0x315c14e85950402 0x2d647386471252 0x1212281c5450fad 0x182a010c021003e) (w 0x23dc443460b8946 0x13661ed84d88c47 0x1b4e3af883d0ead 0x13643b08ab907a2)))) (q (q (q (w 0x22dc53c8766916f 0x2f436c48b78a9e 0x1d8460a875e92cf 0x1d9c1168bd309b2) (w 0x1da445b8765199a 0x19a45bc7d70eba 0x2ae24cbc58f188a 0x2e6c05349b187be)) (q (w 0x22dc0de858f0a9e 0x163c1ee80a6944b 0x22dc5128622947f 0x942311c23f0fae) (w 0x8fc1e8893f12ce 0x1da43a48ab90a9e 0x22de31187d70eba 0x330c3d74997932e))) (q (q (w 0x188c45b8997110e 0x2ea449246238fae 0x1d9245bc3db08f2 0x22de1ed88b7148a) (w 0xf443af8b510ead 0x3fc3af49978562 0xac44cb856f0a9a 0x22dc3b0874d04e6)) (q (w 0x10ac60989ce81ff 0xf443b0875f0eae 0x1d3413982b107b6 0x3fc3b28ccd0ece) (w 0x3fc3b2854b0ade 0x2b2c0bd83e281ff 0x1d1c0b2874f190a 0x1d843af87570856))))))) (q (q (q (q (q (q (w 0x1d7a1f1c3db07a2 0x257c3b187570d7a 0x1b4a35ec5bb0522 0x1d9c35e876117a6) (w 0xf8c52287651486 0x1d3415880ff0e92 0x188c3eb875d0ed2 0xc2c488888481ff)) (q (w 0xf8e3ef858f00ce 0x19c1f186171105 0x301c34443e38b1e 0x220444184950f82) (w 0x30dc4228a45110a 0x19c1f083e30f46 0x188c2c787df0562 0x1fca1f1c7d701fe))) (q (q (w 0x14dc4a044958a7e 0xc3429346179736 0x28742fa846d039a 0x194c32a86570d6a) (w 0x185a186c4d7031e 0x163c0de80a7017e 0x2e52053c0ff07c6 0x251c2b746178e1a)) (q (w 0x185e05f83df0c2e 0x185a24ac495131d 0x29e07f83e3014e 0x163c03383dd05f9) (w 0x1f5c0538887017e 0x28a43d740a781fe 0xf444d3875e81ff 0x25144a042fd9252)))) (q (q (q (w 0xf6c2dd824f07c7 0xbf617e86508c2f 0x12b4116830d0ead 0x10ac1c8892e8c47) (w 0xf443af87570432 0x152c116874d0562 0xa543a48519124a 0x1d2a1c8c2970516)) (q (w 0x9c40b282d30c46 0x1d24116874d0562 0x185c3b0828b052a 0xa5c3b18747052e) (w 0x20ac37d87648c47 0x188c3b3859905fa 0xac414a874904e2 0x185c3b0828b0e9a))) (q (q (w 0x27442a042fd852e 0x11c423a84ed0afa 0x1614238424b8496 0x2544125821917b2) (w 0xe44492854b04da 0x1d24145858f0a32 0xa5c30b8761052a 0x233c3b3424b85fa)) (q (w 0xa5c3ae82fd0496 0x1d5447e846c8497 0xbf6256818f09ae 0x165428d819313b5) (w 0x19242fa813504ae 0x195432b88e71252 0x270c08f878d0ca2 0xe9c1d6853705c2))))) (q (q (q (q (w 0x22ac42d84b9083a 0x1cfc421822d0616 0x1fac03382b1017e 0x74446441358b1e) (w 0xe2420e85bd1526 0x28fc0338135115e 0x2fc144829312e2 0x9c412588870ed2)) (q (w 0x29e2c787d7014e 0x75209ac5bf12a1 0x107426885370a6a 0x14d4582424b8b76) (w 0xbcc1d2439196c6 0x10742dd839089a3 0x146e1c18a928723 0x2f122bec5bd1609))) (q (q (w 0x2e322c2c2b1019a 0x4d22ccc3d10a9a 0xf4455c413587b6 0x1f542c288348c2f) (w 0x2f400646239062 0x1b4e14a8a448d7b 0x1dec3c280390b09 0x240a2c2c27f0ee2)) (q (w 0x1bee11685c71412 0x2c2a3ebc21f11b9 0x19544738a1d0322 0x9fc16686750ca2) (w 0x277c07b46758966 0x24a4473815a8fe7 0x2e844a7831082b7 0xc4601c86030c92)))) (q (q (q (w 0x1be241ac2e116ed 0x64c24548b784ea 0x152c01c84b90396 0x1944501448b845a) (w 0x23f62a689329193 0x244624f84a10f39 0x24443d584b910ad 0xfd41ff89849223)) (q (w 0xe044308b6701c2 0xfcc3e240e18a9e 0xfce15587e30f4e 0x25521ffc4e908dd) (w 0x942274c28f0c52 0x56c46449258c52 0x17c33f83769193 0x19fe0c787d686ef))) (q (q (w 0x1f5e05e8c330d99 0x27ba06dc28701b5 0x6240be81c5196e 0x8fc3eb8250838b) (w 0x1b32497c2870faf 0x2842014933817a 0x1ccc3e243cd879a 0x25065d387de8e67)) (q (w 0x273a4a2c3051779 0x1f024a3c42b02d6 0x1e040ae894f8cfe 0x12cc3d1827f1102) (w 0x8bc3d188810072 0x265e1178884930b 0x270e10f8a0d0f71 0x251a4e8c22f109d)))))) (q (q (q (q (q (w 0x1e8c43e887f04fe 0x27424a3c997045e 0x2341bf4985930a 0x118422f89cd067e) (w 0x165c07c84250152 0x194432a89290c06 0x10741ed85bb05a6 0x1dc4066867493b7)) (q (w 0x5743c187870eee 0x22dc1168b3d13b6 0x2e8a33acc5f0072 0x1fa43c580cd02ba) (w 0xe445b86751122 0x239c4db467589b2 0x2b7406686510eef 0x277e3d2876d0f26))) (q (q (w 0x117c4e6837905ed 0x165c07c84250152 0x194432a89290c06 0xb3c20e83db0b76) (w 0x1dc45ce8788939b 0x5744e649ef8f06 0xe433a813513de 0x261426c88b713be)) (q (w 0x57452489b68ceb 0x1fa43c58039019a 0x1f0a4e6c7ad1122 0x1e2a504c88d1386) (w 0x31944488a0d990a 0x49c2284a25845a 0xdbc041888b0f06 0x2734559879b019a)))) (q (q (q (w 0x2d240e580170c46 0x2874357821b01f2 0x195432c89290c06 0x283c16987f30ca2) (w 0xe413f8ac1144a 0x20e33a8c5f002f 0x10ac565816b02f5 0x20c3d287ad0f4e)) (q (w 0x3343f140838cea 0x28242c28c851746 0xe413f8ac118fe 0xedc27e81c8824f) (w 0x1c8c17d8833084e 0x9c410b8ccd0f56 0x1e441b682cf05a2 0x1864357844f0466))) (q (q (w 0x2b2c38086ff11aa 0x1e943d3816b0856 0x1ea43cf870b0f32 0x20e33a8083024e) (w 0x13643ec8c750ef5 0x214c5518aca824f 0x49a0bdc22d024e 0x32143bd412792b6)) (q (w 0x214413f812710a6 0x47c4c280830f3a 0x1f8a041cc3d014e 0x24a44cc412783f6) (w 0x31645c784890d4e 0x1e7410c858f0f5a 0x7263d287a70856 0x265c136875b1105))))) (q (q (q (q (w 0x276a0e5c2190b1e 0x27344f7822d02ba 0x21620fdc27f0072 0x7ec3ec88570616) (w 0x163c0e584d904da 0x72e13f82550432 0x72a0fdc3db0721 0x251c4e841cb919e)) (q (w 0x72c25c80168437 0x2244506889a802f 0x5c0bd885086db 0x72c13f821b06da) (w 0xd840928450802f 0x14ac14f888b0f06 0x2acc07c84f1019a 0x24a430186af0b2a))) (q (q (w 0x194432a86590c8e 0x5ee56082cf1746 0x1f143f1821f18e9 0x1f6210dc88b0f0a) (w 0x239c64c884b105e 0x194401c8033005a 0x236c10d8b0902f6 0x72c00b85b909ce)) (q (w 0x15dc268401784fe 0x2c120bdc53b0aea 0x27141cf82f30aee 0x16e42a5882b15ae) (w 0x136445b89de8397 0x72210dc22f0f46 0x1e9c62c816b0a96 0x72600b821b0b1e)))) (q (q (q (w 0x2c1413885350ad5 0x2efc46a84051612 0x5ac565842b0e02 0x7242dc81fb0f4e) (w 0x5c3d2822f0f46 0x30f40538083023e 0x213c0188858802f 0x72612783c08107)) (q (w 0x13ea0fdcb79002d 0x17d421784291376 0x273c2c082e308d6 0xdac5058657141e) (w 0x20b443f890302d6 0xc411688810e52 0x20c4cb803904fe 0xc343e2421b98be))) (q (q (w 0x8b456082d3112e 0xbe45de42e384fe 0x180c17186fb1692 0x163c11682d30caa) (w 0xe4560827f01d6 0x30c18c831085a7 0x1e2c57c8ba30caa 0x153401c82d31136)) (q (w 0xf44560838104fe 0x185c0ad87d885a7 0x214c3bd8af90ca2 0xf441c0886105a6) (w 0x317c13f854d0436 0x5c61e81fb023e 0x5ac4a7421b814e 0x8bc440887f0966))))))))) (q (q (q (q (q (q (q (q (w 0x29c4e8803904fe 0xa2c4a242d383f6 0xb4c1e8895f1056 0x5c05380eb0b1e) (w 0x7ee0fd821b0b72 0x79c0e4822f0f45 0x9c45e9421b8a9a 0x101441a830e85a7)) (q (w 0x1abc4838a0705f2 0x195432c84250c92 0xdac1698a030b06 0x5ac2a687ad18c6) (w 0xf443b6879d0f4e 0xc141458b8c85a7 0xb4c2dc882b12be 0x3ac11787a307a2))) (q (q (w 0x30f400b821b0a9a 0x1f7a0fdc1fb014e 0xa2c44188850616 0x79c5a2883704aa) (w 0x9fc2a6858f0b76 0x13dc13688828437 0x1bec0b5858105f2 0x21fc11684b906d6)) (q (w 0x163c041822f110a 0x7ec10d827f187a 0x7ec46780a7002e 0x15340e481e68437) (w 0xa2c37780e08393 0x122c3f440e187a2 0xdd450e85f50fb2 0x2c2432886550cae)))) (q (q (q (w 0x3845de830507e6 0x3ac2c781c9023e 0x209c053827f187a 0x15340fd821b07a2) (w 0x23243c941c9802e 0x3843b6811f116e 0x1c3461e80a70b1e 0x1e8c1e88b790702)) (q (w 0x5e00b81c9045e 0x176c3288a030f01 0x8bc43e894104ea 0x30f405385bb121a) (w 0x21fa070c017052a 0x22f443e8883107a 0xf942b28a45132e 0xa5405380eb13a2))) (q (q (w 0xcac29241c9802e 0x1abc2fa8b8f1366 0x13dc55086ff0dfa 0x280a0f3c4ab06d6) (w 0x7ee3c0854d0796 0x3140bf84f5182d 0x26dc14e8595061e 0x24a4324842918ae)) (q (w 0x19542c188e70c8e 0x12ac1b58a030ca2 0x3bc0fd87de8437 0x5ac0f38883047a) (w 0x1ca4416887f110a 0x20c08f822f1102 0x3840e4854d1426 0x211400b8c3d014e))))) (q (q (q (q (w 0xa441ed824a8107 0x2dac44c40e1852a 0x12ac26b82270d12 0x1bc40e4c9f70e66) (w 0x280c3c241e78432 0x222c3f185db0ca2 0x102a117c0ef03f7 0xc042ca88bf0cd2)) (q (w 0x86c21489290d5e 0x1f842c186510cb2 0x280c43188310e5a 0x86e1b5816b190a) (w 0x5ac0de861f0ee1 0x321410d888c847b 0x72423c822f047a 0x72607081e701de))) (q (q (w 0x79e0778b370fb1 0x23543dd822705a1 0x214c565816b0e02 0x29c08f81c910a2) (w 0x5c04180e1187a 0x24fc35e89548393 0x47c1b688b70a9e 0x20c07080eb0392)) (q (w 0xc3a0e4c0a7002e 0x11fc10dc66b182e 0x68c06281df0852 0xa7415985970b2a) (w 0x24a43248c57136e 0x194432a88e70c8e 0x223c3e184991612 0x20c4396888d0fc2)))) (q (q (q (w 0x32143b8422f90c6 0x7ee0fd822f166e 0x7ec42881e710a5 0x16e45d38ccd023e) (w 0x30f407581c90376 0x5c04180e1052a 0x1b443c241bb814e 0x315c47386511406)) (q (w 0x152c5584127824e 0x47c27480ef024e 0x1042dc81930bca 0x163c10c81bb0d0e) (w 0x38461e80a701d6 0xa545e980170106 0x32a400bc083002e 0x1e340ae89c28083))) (q (q (w 0xaac01c827f0f9a 0x29c3d788a5023e 0x235a041c01710b6 0x3cc0ee8113012a) (w 0x181c14e829f01ee 0x89431f86430c96 0x33451a88c7042e 0x57449787eb04ea)) (q (w 0xaac02087cd0f1a 0x1cfc42180eb023e 0x216c053889310ea 0x22aa041c083002e) (w 0x89c03840959542 0x57446788af024f 0x1bc445587cd0f1a 0x9d413f87eb0f5e)))))) (q (q (q (q (q (w 0x20c10c8017014e 0x12e40d441bb823e 0x333a069caa101a6 0x22bc2be853b0aea) (w 0x1074000862101a6 0x28d444380c70152 0x2d640e28ba301f2 0x210c01c821f1686)) (q (w 0x216c44982190e7e 0x195450e86030106 0x1944494859509e2 0x29c0ae81bb059e) (w 0x608f82ab002e 0x1fac45786f10129 0x43d785db119e 0x224c16786511252))) (q (q (w 0x47c15580830432 0x1e340ae87cd0376 0x1e32000c0a7002e 0x224c000889d190a) (w 0x60dd811f002e 0x10741e78a2317fd 0x3042ad888712da 0x9d413f87eb0f5e)) (q (w 0x1d04053858f04e2 0x20e00083af002e 0x285404ac15b0fd5 0x2a8417e88ab0f5e) (w 0x1f3400087410b1e 0x29c50186511252 0x5c3c6811f100e 0x10944cc852e81a7)))) (q (q (q (w 0x2d6c4cf845f0116 0xd1c06988af0b7a 0x2ffc1d2833f05c2 0x10741c083cf16ba) (w 0x280c32889290082 0x29c07588a50106 0x1e3440380010e82 0xf3c0bd4083802e)) (q (w 0x221c59f8c7d083a 0x30411f855b1446 0x9d413f87eb0f5e 0x1d04053858f04e2) (w 0x1832069c001002e 0x6ee04180170062 0xf3c0bd89a10129 0x6ec443896d083a))) (q (q (w 0x20c0698a030ca2 0x41d78741014e 0x5c3c6811f100e 0x25601c89c28107) (w 0x9fc3f587d70f5d 0x29c075827104ea 0x86a069c041002e 0x11fc27e81a3018a)) (q (w 0x315c4db84990566 0x16542cb88e7016a 0x30c4c440b59252 0x2a405e80f30d9a) (w 0x5ee143855b167e 0x10040bd80b50fd5 0x19242fa86af17d6 0x195c32c87af0c06))))) (q (q (q (q (w 0x2be404a86510caa 0x210c452804101a6 0x5ac00088750e7e 0x29c42d8083113a) (w 0x1e343e6811f100e 0x1f44434041802e 0x24ca05ac0170106 0x1ebc2ad8b3f1446)) (q (w 0x9c413a827f0fd6 0x3f641d80fc81a7 0x3f2089c113053d 0x203452080ab105e) (w 0xe410f89f116b2 0x180c473865902d6 0x194432381130caa 0x1ab430641bb95f2))) (q (q (w 0x64c2788a6b1156 0x5ec3f58c570b2a 0x24a430181bb0f5e 0x2be4328865511ce) (w 0x1e3402080b501a6 0x163c403811f0f9a 0x41d788751086 0x216c041889d02d6)) (q (w 0x2972000c0a7002e 0x89c3d640178746 0x44421286e08083 0x29e10f87ae8107) (w 0x9640d281a31459 0xc36c40b584ae 0x42818b0c81a7 0x6ee2a1800082f7)))) (q (q (q (w 0x1f320e2c84502f5 0x1e920e4c7cf183a 0x1f520f3c893175e 0x1faa0fdc843123e) (w 0x86e1418275116e 0x247c2d283bf12dd 0x168c21d8828844b 0x1eb2117c5b70b4a)) (q (w 0x2ebc3c9423d90da 0xf54546424b8fd2 0xace1f3845e84ab 0x4a2169c545115d) (w 0x15fc42d42e3881a 0x5f446c42fd8f5e 0x18043028611144e 0x1ecc0588a1b043e))) (q (q (w 0x129c03980750ee2 0x1f9c285843f0072 0x26f42d28c0d0fb2 0x16cc4c9816b0496) (w 0x1f6c3ea87110fd6 0x154c3f487130fc6 0x5f62818a191356 0x8962a985ad0449)) (q (w 0xe3c125c4711951 0x6240cb8a908603 0x10f454983008617 0x89445785af0b4a) (w 0x140c50c855302fa 0x23543bf87b282fb 0x109422683018d66 0x5ac2d685a5181a))))))) (q (q (q (q (q (q (w 0x26ac2a987e30fd6 0x1e32188c5031432 0xafc061831992d6 0x10941a742bf847e) (w 0x63c0e3432b8b4a 0xafc17e4347895a 0x32459286550c06 0x286411289ab113a)) (q (w 0x5f60be83110a06 0x5f215fc0090c1d 0xa8c15282a70a8a 0x16bc46d417d823e) (w 0x2cb42a288928623 0x47c152817d0fc2 0x1f8c112889c82fb 0x1c61042259356))) (q (q (w 0x266c55d434f8372 0x2dcc27383f908e6 0x26f428385470fca 0x1fac3f48a810b5a) (w 0x140c50c82a3019a 0xdd6620877086db 0xe460ae80b11579 0xdd62d2842506ea)) (q (w 0xa8c2818a190b62 0x2ebc5e0876c8747 0x19143b8878d0f12 0xecc55e86970162) (w 0x16bc4c985a5084a 0xefe2818a190546 0x1694058842513f9 0x22bc44d8c0b0f16)))) (q (q (q (w 0x28641d18ac1077e 0x1faa1d1c2a30a06 0xf062a483bf9882 0xe321b6c36d0746) (w 0x6e4003854107fa 0x16bc4c985a516ca 0x9a413788af050e 0xe8e11f8555123e)) (q (w 0x16943c684250721 0x155450c85af0622 0x2cb445743118a06 0xdb41d180c30622) (w 0x28641d782a3071e 0x21cc55f43118a06 0x8e4048436d9576 0x11544d7829500ae))) (q (q (w 0x2654039845308ae 0xdb419384c70a1e 0x1c4c28c80f90056 0x10ec3b880b102ba) (w 0x131c1b642398b5a 0x29fa1b6c5ad0b1a 0x2aec024804f022e 0x101420f812b0252)) (q (w 0x2c43ed861106da 0x8e21b6c7b30ee2 0x47c153836d0c02 0x4dc00e83111716) (w 0x2a042d280c303f6 0xa8c4de877102ba 0x140c50c87eb0b5a 0xc04348401d819a))))) (q (q (q (q (w 0x10943b8801d0fc6 0x1fac54085ad0b4a 0x140c50c82a3019a 0xccc15f401d8622) (w 0x28641518374826f 0x761e0801d0a06 0x7600e85ad077d 0x7ee1c788731951)) (q (w 0x7ec35d8307069d 0x28645b2838f1716 0x24e419541fb8a06 0x8e62818a19164a) (w 0x9a4137828703f5 0x7ee596823f0aaa 0x10ec0fd890901c9 0x15542d28239113a))) (q (q (w 0x286459680c9047e 0x3ac15183af0a06 0xbf211cc311003a 0x15540618269050e) (w 0x8e42d8889d047e 0xa8c188801d165a 0x2c9432a86030632 0x32411c85b1113a)) (q (w 0x76188801d165a 0x7211cc5290565 0x32a200ec17d0a8a 0xa943f1417d97da) (w 0x2b1412842b38ffe 0x22742d885a50876 0xc0c4494225844a 0x1ebc2aa82670356)))) (q (q (q (w 0x109449342bf847e 0xbf619585a50d4e 0x2a142d584bf0a25 0x1a4445d8451084a) (w 0x1243364301881a 0x4ac1c982fb0026 0x184c46883b501e2 0x1acc354868f0bb2)) (q (w 0x16bc45783010d4e 0x89420682bf05fa 0x2c421881af1156 0x21d4421873f0f5e) (w 0x140c50c80eb0f1a 0x155411f82690186 0x72415382a9165a 0x9d413882a3023e))) (q (q (w 0x9fc10d82c90506 0x11ba009c503003a 0x1fb200ec99b09da 0x12628180131476) (w 0x1242a288db1165 0x4a2078c5030026 0x3302094c15d0162 0x1a8a15fc0130a06)) (q (w 0x3ac0bb803713d2 0x37c1458a81071e 0x16ec0248589123e 0x140c44a82a3057e) (w 0x1ec201bc0f10026 0x4c3c74049852a 0x180c4b540df8a06 0x1dfc48f86550186)))))) (q (q (q (q (q (w 0x202415287cf0fda 0xa8c3fc85b91816 0x37c15f85030026 0xa444eb40df81e2) (w 0x9fc3d88547114e 0xafc54080df04e2 0x140c009838f01d6 0x1c32009c037075e)) (q (w 0xde11f8c1b050e 0x13341c6800703d5 0x95206fc4e10a82 0x2ebc0f387a70416) (w 0x23c2078c55f0b66 0x174450341e79502 0x142460f8a5083d7 0x254212ac5b312a2))) (q (q (w 0xbc05a429187ca 0x15e4117402f806a 0x15543a086bb06ba 0x8fc1438250857f) (w 0xbf61c78c2c8593 0xdfa180c1410589 0x10f41e643038686 0x14a41814307870e)) (q (w 0x10e44668a6d08c6 0xb12181c5531356 0xc0c0a08a6d0426 0xc0e2a989ab0872) (w 0xc4616589dd1685 0x159c20b8305060d 0x154c21c886f1652 0xcae066863a8633)))) (q (q (q (w 0x286418c83439126 0x140c07587eb115e 0xc662a282fd0026 0x26521a7c4eb0981) (w 0xbc33643038606 0x3e40d28077002a 0x180c12b812b0726 0x1954473861111a2)) (q (w 0x89c16586510ca6 0x57400987cd12d2 0x22ac42188750162 0x4b435d850d0fd6) (w 0xb14202841f082e 0x29b4109811f0606 0x28644d585530872 0x151428182fd0632))) (q (q (w 0x4c1a187ea805f 0xbf40178545025b 0xc14612811c805f 0xe1c43784390806) (w 0x2ca41618567082e 0xc662aa84391356 0x10dc4ca82390b41 0x15541c780eb082e)) (q (w 0x37c65442398632 0xafc2838065047e 0xd3c2aa838f0ace 0xbc2818a190632) (w 0x140c4578a190472 0xd741174065805e 0x91c1c540df8aaa 0x91e11f8500845f))))) (q (q (q (q (w 0x32a2032c54500c9 0x32416586530242 0x144c263858d080a 0x10e44d585a10582) (w 0x2c40ae8013071e 0x19450c85190aaa 0x48628182fd005e 0x109455e80c303f5)) (q (w 0x1554058815d0b4a 0x140c17e802f1432 0x5f2090c1211126 0x16820bec38f086e) (w 0x26540bec17d158e 0x19450c85190aaa 0xbc09082c10a06 0xa740f085ea83f7))) (q (q (w 0x45c00a833d1196 0x4a40958393022a 0x191c30888d102a6 0x32416586510ca6) (w 0x107c20b86bb097e 0x47c03a81fb080a 0x574009812106ba 0xbf401780650162)) (q (w 0x210c43a87410e7e 0x76c0d082028243 0x91c30d87ae8343 0x1954301896b0186) (w 0x19409080c90596 0x4c17e815d005e 0x46c162402f8a8a 0x142c20185a502f2)))) (q (q (q (w 0x2a4c4ea8387087a 0xb3a032c553132a 0x57449d815d0026 0xbc212889d081a) (w 0x1dc05a411b85fa 0x180c09580f9001e 0x194c32a88e70c22 0xd0447f82cb0ca2)) (q (w 0x2c40ae801309d6 0x2274206884310ea 0x140c50c812d00ca 0x22ac3f582fd005e) (w 0xb140a58c4e80ef 0x28642d0850b0b4a 0x1dc35d83870a06 0x4b42a9811b1652))) (q (q (w 0x2b4c3d7407785fa 0x108c1a484d510b6 0x2f7c63689d5114a 0xe3c03280770a12) (w 0x140c50c889d0e82 0x1de17e802f025a 0x78c0cf818b0301 0x19cc2f782f1007a)) (q (w 0x1a8433185e10b92 0xfc4219869f0d3a 0xae445f800f018a 0x25ac07c8a07089a) (w 0x1abc171812b0726 0x196430888d10c06 0xb3c32886530caa 0xebc03b88af02da)))))))) (q (q (q (q (q (w 0x4c28187eb025a 0x21d439f80b102ba 0xbc44e840d1086 0x8bc0bc400f85fa) (w 0xe1c21e84030b4a 0xf62aa89951526 0x167c06d80a70f99 0xe3c21e84230692)) (q (w 0x85401788af001e 0x7bc2f485ea80ef 0x45c3e6821703e2 0x1844171812b02a6) (w 0xac07c86010c0e 0xcd41a0834b0122 0x21d439f80b102ba 0x85403a840d1086))) (q (q (w 0x29e1f5897c8123 0xe1c05382630715 0x5dc1c780910d76 0x1d04426889d01d6) (w 0x16842788b29007a 0xbc50c85a5023e 0x3c2aa850305fa 0x3c457803d00ee)) (q (w 0x47a01ec5031432 0x17e42f3805301fa 0x25c19e801501aa 0x4ac1c9896b0266) (w 0x1844468860305c6 0x194432986550c8e 0x213403a803d0596 0x2c40ae8013075e)))) (q (q (q (w 0x227420688750e82 0x140c17e802f1432 0xf6457800f04a6 0x140c1c78b731951) (w 0xb0c0a683a280a7 0x1de1c783f50882 0x1aec11f83f70a81 0xd74278811f0122)) (q (w 0x1dc59485a50b42 0x22743a080eb02ee 0x140c17e802f1432 0xf4029800f0aaa) (w 0x287c14e400f915e 0x5408f87cd022e 0xe4c4b58097067a 0x234430182e30256))) (q (q (w 0x194c32a86470c22 0x4c00782cb0ca2 0x21d439f80b102ba 0xbc44e840d1086) (w 0x281c42d400f85fa 0xb3c32c86af002b 0x4c44e840d001e 0x151417e802f02ba)) (q (w 0x2a4c6268566801f 0x37c11c837b046a 0x1ebc10d85031432 0x3c141874104fe) (w 0x15541128268805f 0x13e40d0403d847e 0x13402785eb1196 0x4ac0a98115022e))))) (q (q (q (q (w 0x1a3434586130252 0x14e058815d0026 0xe4c17084771951 0x105c35d84bf00a6) (w 0xe3c2c68405083e 0x210c43a873f0162 0x72445780c91156 0xf41ae8075023e)) (q (w 0xbf401785031432 0x3ac1388275088e 0x3c10d82830e82 0x15542818a1902fa) (w 0x86c138823f035e 0xa0c017827f0f5e 0x6bc11d403d801e 0x1ebc11f81b100a7))) (q (q (w 0x9fc138802f007a 0xbe007821b0506 0x16940a680db0881 0x8fc2aa83f904d2) (w 0xf4472835c807b 0xf63d787410b1a 0xf601e84e71529 0x89c2128c8b0899)) (q (w 0x72401e88af1846 0x4c281838f1432 0x155413f827102ba 0xbc44e840d0436) (w 0xf617e800f0506 0x142426a80890a61 0x3240d3885a80ef 0x2fcc1ae8077115e)))) (q (w 0x227401e81b10862 0x1d0417e8013005e 0x86c138823f0aaa 0x3c141827f0f5e) (w 0x22742068014801f 0x16bc35788af0b62 0x57400982cf0cb2 0x2b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(4,128657491853459),(5,128657491853475),(6,131952268165232),(7,9445881519989416534041),(8,89464347826477860678582277),(9,46733606772761),(10,5213210692516343260421047470759961),(11,1058471821346250901),(12,128450877253388956818538501),(14,140754267447501),(16,196819561537543),(24,69826572361793),(27,135252212244520),(29,9740205143287027277828),(31,62870636635070971071570060),(32,8855193795855399624744),(33,11275468937),(36,1144051206965936168),(40,1582216129874555527191914881269764),(41,77077876266350939169169574),(47,14351918195407746891782),(50,5192928283521877568934049144553592),(51,17047486617),(55,1639371844329701420),(56,38387564200831634362466336),(57,95668115996806),(62,123153825833025),(65,120410818207771),(66,97867676278827),(67,101166412513425),(71,77380144857966263905427660),(74,2048704128861886595567992621498393),(76,1878015339741216787),(78,9224371956933029175443),(80,100065961246871),(81,636373724560446438963072516243),(86,1540287703718486089),(89,7140042078632064448836949919891488),(93,990910679572750483),(96,69824693149753),(101,1764762774112797123438590556241924),(105,89070643503128),(108,1720444883154198590),(112,136904298897577),(113,4464575970687949660201),(114,963857191877664914),(115,963870386419859607),(116,963870386419851410),(119,1121496374115246105),(120,631424684559965333094190989352),(127,1116976830160502824),(129,792726454291079317),(130,9261256434031359631513),(133,9149877828624268394524),(137,1414164371814473757),(140,1116976274834137129),(143,58),(145,12349284499),(147,38387564200831634362441760),(151,11807330373195195154463),(154,1121528813870391509),(155,9224480051020600803506),(157,130869688240410236721250326),(161,125359359688800),(162,3449209),(164,31133049917339089525587993),(169,85837127659277656353087508),(171,130857387352233),(173,68625776815248361142013301327202287671),(180,129661463554701342867070988),(183,1947304454500553425822304321011718),(189,125358553686081),(193,100067035119783),(200,732891939054749633958316810245),(211,279803768465896887926399565853),(212,49187399129987718734583328971937882120),(219,128657693253660),(220,1035923583082487970),(221,8523653185),(226,14228119617),(228,69277286080556),(229,9187564043226515677382),(232,1130524467246309524),(234,77380476854314797773791442),(235,128657693253696),(243,140754199847038),(245,279803768724151304958333354016),(246,15704924331),(249,6085460710890110692861538700902412),(258,8117526748223207784582),(261,136905372737735),(263,126459139006566),(268,1753287),(269,100059920670745),(270,11806425149669892349999),(272,732891937394493123879929782280),(276,609131183648982553635815882898),(277,136354877718613),(281,1585320401457225760),(285,1080965077317001382),(286,1080956277666742377),(293,136355281272952),(298,77078245494001027983925463),(301,1544765462204956694),(302,1396149973103861767),(303,38386973832960382815485977),(306,104465954168967),(310,9372067517708566831302),(327,136903694672041),(328,77380439974339648125829272),(342,1053962173263577112),(345,1008906378532102207),(346,1121512867729965202),(347,9445881521099732934719),(356,12282306708),(361,136355548889173),(364,1540348728828502083),(365,108312768168070),(366,13355991186),(367,116009349562502),(371,1053962173800874068),(373,136903493230745),(374,11953940565911115726917),(375,11953868503918762827780),(377,1053968221517553861),(378,1153058959735431380),(379,15302492357),(382,696348),(383,179227241021511),(384,105015575691425),(385,77380661420837475718979766),(386,1884359),(387,5172633493307874108342654270357656),(389,15237474508084322050083),(390,6510933288656862583106005081890857),(392,14124528232066743245098892233636290585),(394,279807093712908632553433726984),(399,277332120402588647808542720046),(400,4464621008333893468201),(401,112710814679174),(404,96718530190178667668627501),(405,26297272815878779504402457),(406,120407396073606),(407,129203489095814),(409,128657491853447),(412,1117021365281136760),(418,279803768724151304958333263904),(419,732894659137843766874228465702),(428,9408663734191557648528),(429,31133049917342388127719449),(430,1148522920622030982),(431,105015240040582),(433,123157315993696),(441,12396644407632368042000),(443,2271867584580155762065474714730502),(446,123159329734800),(452,120411020501140),(453,140202431144114),(476,136351791087736),(482,999917878962077846),(492,9372067521001866379348),(497,9445854485756061065364),(509,1144036915530088609),(511,132506520756420),(512,111225344823623436009480237),(515,117110337888409),(520,16644866133),(544,1008928926708973726),(545,136349643087896),(546,1144036915530088606),(562,13577880060690558484528),(577,116558433787928),(579,13614192579538177277990),(584,1121527164602728614),(586,8412688192240398573716),(596,125352446664809),(610,15495773987504701005869),(612,127005875396777),(613,255046175868089589565036535849),(618,1085464828318040198),(622,4990007617582793537179848369430674),(623,1062975420973621459),(633,227054990180374),(637,2576145827663652890332513010057222),(639,22541867622409),(640,1040432131183288470),(641,8523522113),(648,1144046262788374758),(649,1080995317913796782),(650,1144046262788374702),(651,13208332683068834390054),(653,9150670558376557699192),(689,2105416),(704,2292184663456304623366733671301152),(712,137453383598263),(716,75264044954699308843057304),(717,8264970105220118814816),(723,1153061708313116862),(724,207263780880406),(737,207996898847158477818741964804),(738,14499438098204019703812),(739,99136086609449551411879961),(741,124521868339641412000743429),(742,1053968221718880453),(743,128657491853340),(745,17181925502),(746,1914090322020622378),(747,36574175475913289288122393),(748,3547417),(749,15237402452140289875993),(753,732891031327407791653662302216),(754,1925349),(757,2150158270771006118235229424582662),(758,3088713),(760,487302628425351562695454515688255405555718),(761,3481959),(762,3481969),(763,3219733),(765,1860056472676524094),(766,1067481769916973100),(769,3449113),(771,3514649),(772,139654620758117),(773,125352446599271),(776,3416349),(778,3514697),(779,136903627808951),(780,3514711),(782,3252519),(788,125908645748885),(789,12986944728737324965905),(791,3547433),(792,3186987),(793,3219755),(794,3416365),(795,3547437),(796,3416379),(802,3547447),(803,3383611),(804,3449161),(806,3547451),(807,10872832079),(813,15369715824),(814,3187015),(816,3219781),(817,3252549),(818,3219805),(824,3219821),(825,14499618272979467206722),(828,111225344864155832655814697),(829,14610298737421724516418),(830,38387564232380474274070576),(831,257522055946633322468816977928),(832,12013813804),(834,8523251546600273944726),(835,140754200338601),(839,3383639),(842,10872832072),(844,10872832044),(845,92369849565224),(849,139648849559678),(850,125355198398564),(853,1116992774421282873),(855,3514721),(856,10872832028),(858,3416421),(859,3481957),(861,1117021365079736440),(862,1080981019430133872),(863,126454710026342),(867,117658617004118),(868,10872832064),(869,1116992774420832313),(870,136350314676344),(871,1062975420973654229),(873,136904701575337),(876,89070643593240),(877,123156175143008),(880,122060489269402),(882,3088753),(883,116559105376340),(888,127006882062505),(889,128657491853376),(890,756688860037980200),(891,99135754595085519187116040),(892,1121496366599028761),(900,1121528813736173737),(906,2292179711696774761222180664901661),(907,1080995317913796799),(910,11437526309087750840345),(913,126455112343653),(914,990909029164671124),(915,8191327264458147020934),(917,554626153516774707917492453380),(919,415961757322706005379592093700),(920,140203505017030),(922,564532698138107373520033136656),(938,11806208975238511042601),(955,15237582594476117254166),(956,136901479096343),(959,96718234970215894076465177),(976,11806461178467112640560),(988,732891031327367254858969456648),(991,11806713380046446723104),(1000,732891938021731965830582026265),(1006,1157562007659987028),(1016,1876053),(1017,160950945523554989120541605896),(1020,141303955308640),(1022,609136019610515423686621864086),(1030,1062181872851422762905601449992),(1033,828762947891413055),(1043,136905708413144),(1045,136905372786904),(1047,51510160895823749418672850371321397252),(1053,1414164371814604845),(1054,4685981958111478079561),(1056,9076766456051384959061),(1058,1876180),(1060,10847144907794861588519),(1074,544997681681211424),(1075,141294761148495),(1076,1148555360108060892),(1081,140203102314701),(1083,1153061707709063373),(1085,1053968771273293926),(1114,136348502007863),(1115,1121496367135924249),(1116,1080990369707925609),(1117,12986944727088997072925),(1119,12987016787980898795549),(1120,13208377720715449131055),(1121,13208364209916567019561),(1122,95668115996730),(1123,11437373172956122243097),(1125,2150158270771006118228631549427716),(1126,12819284113),(1127,1974501),(1128,3416405),(1129,74356833941526190025367704),(1130,3547457),(1133,17181909175),(1134,257511175282179366483094929416),(1135,3088705),(1136,69955613206560942772929443320440233992),(1137,100617260572820),(1139,3383607),(1140,2629943),(1141,119686534126683053747281926),(1142,31132238211059699977363488),(1143,3383655),(1144,140754200477865),(1145,137455463973047),(1146,3088695),(1147,117110337847449),(1148,14295687321),(1149,1153058410315030681),(1150,9187451444438664528022),(1152,17114800312),(1154,140754603155625),(1155,9076798002144061595846),(1157,1126035161471426738),(1159,435577381976939552253948177742494624317446),(1160,126455112409193),(1161,990910679573217433),(1162,756688304644497463),(1163,14362337359),(1164,111225344864159682825420845),(1165,7932928714643804045465),(1166,2105573),(1167,136901949841558),(1168,4685968426419525976112),(1169,11806425149668885504025),(1170,1031443625975152818),(1172,3383679),(1173,14161477780),(1174,1589806406348177440),(1176,1053965472738410592),(1177,1117009816449097848),(1178,959364587500781715),(1179,136905708183705),(1181,1445708813008863264),(1182,140754200355000),(1183,9076761955202013356184),(1185,2039880),(1188,2398355983549155508246),(1189,26296534932601733705367577),(1190,125908645748947),(1192,140754200355032),(1193,1860043276791914518),(1194,16711606420),(1195,140754199847060),(1196,11474127033020337799188),(1198,1720444882952609847),(1199,1153058408234655928),(1200,9076766473646993752159),(1201,135255702519986),(1202,46527969795707083714542525142395985928),(1203,959355791273533464),(1204,31132238197548901095252000),(1206,1117008714118381652),(1207,140754200232119),(1208,101715094208552),(1209,141295700672576),(1210,10872832058),(1211,7859114700806403817619),(1212,954858789118541908),(1213,136904298922168),(1214,9408839395470833500310),(1215,9408852906269715611798),(1216,36574175444402937182748704),(1217,990912329042010260),(1219,1080989263015518249),(1220,9076626847213192241302),(1221,4464580475936844415008),(1222,96716463911643084250021920),(1223,117109935120537),(1224,92367097831529),(1225,140203907670206),(1226,140754603049180),(1229,140754267250885),(1230,122606352269456),(1233,17114800344),(1234,1126035161202704531),(1235,1720444883154165822),(1236,1143949493952536631),(1238,130299644903488),(1239,140204444418232),(1240,136903493345433),(1241,111225861386506744732852297),(1242,1144042963045359742),(1243,11437553315291949621270),(1244,137455463973027),(1247,132506923606212),(1248,1148555909394112725),(1251,140203907702992),(1252,206716306653212),(1253,120410819035284),(1257,11437445230550160171049),(1258,1153061708313092311),(1260,1107986675685179542),(1264,128657693253728),(1265,334868425006228215408098527200119993081876),(1266,3088665),(1267,732891937394506636878170759173),(1268,9076653869361651851427),(1269,1876173),(1270,1053962173263708200),(1271,69521130653999992341233689),(1273,99135754491495030974652441),(1274,693275741144415467583658205204),(1276,1144042962843959422),(1277,131956697145449),(1279,2048704126141286925042070294044694),(1280,279796514172965306069961351188),(1281,11806208975238510911513),(1282,3763460089245669244944),(1283,12987016787981905764384),(1288,1126026914529992873),(1290,1144041311227420835),(1291,99136086640987943144554504),(1294,3449129),(1296,36573843402994765862928413),(1297,9372053976120137425059),(1299,3481897),(1301,139653278580857),(1303,9445854497300731469977),(1304,108203546837467422882717769),(1305,299615645498825792032363225113),(1306,26296534919090384597680153),(1307,13577871053491303743536),(1308,972894629849628806),(1310,101166412398631),(1314,136904701575352),(1315,2941225),(1318,1153057310467915981),(1319,1148555359436816562),(1320,140203907670214),(1323,140203907670182),(1324,111225344855152483302449200),(1325,1148553160681996466),(1326,15772459204),(1327,126455112474729),(1328,210022760964158),(1329,126451958292585),(1330,348491517940618170126855715686683899199520),(1331,106389051217822766613135389),(1333,130857387614374),(1334,1148553160883445982),(1337,141303955308608),(1338,10957874945921974403120),(1339,111225344855152482161369129),(1340,136905708413112),(1344,16712130686),(1345,130307497607280),(1348,693275741587213899192548532249),(1349,15301517376),(1351,90673421170501635002310673),(1353,1117025214645616760),(1355,732894658104826098746225098777),(1357,140754200223928),(1358,3023177),(1371,77380624486822979907141840),(1372,16711876791),(1373,1053962173263822902),(1375,125356540076086),(1376,123149664657433),(1377,7969822194543208087700),(1379,1080995318115123374),(1382,2941271),(1383,828762948092846216),(1384,140754198986806),(1385,250093207523047756379608817689),(1386,693275741660924309344107044884),(1387,16175112388),(1389,9224362949183414198299),(1390,96718751334931471333040153),(1391,12013682752),(1392,14093884491596093202491),(1393,141295700803648),(1394,1720444882952659003),(1395,11806208973589243617321),(1396,193520556695584),(1397,9224480020230516654214),(1398,176479737282616),(1400,1657386792259280944),(1401,141295700803680),(1402,1261038684137005063),(1403,96718751334931471333171241),(1404,11806353092076257083421),(1405,11806776430440827191328),(1407,7583703081),(1408,487335862208548828691430625266151129948185),(1410,1153058959735431388),(1411,684613670860562456),(1412,11806353092076257083417),(1414,125358553636948),(1416,732891937394538163725098360867),(1417,36574175475913289288097817),(1418,116559507824680),(1419,756671265435885608),(1420,1697892797807788080),(1421,1720444884228071486),(1422,131953409015920),(1423,139649990410366),(1425,1661864000386105376),(1426,11806353092075854364697),(1427,32039854976019803310096400),(1428,9445881518900375281886),(1430,17114800311),(1432,125352446599209),(1433,137455464046739),(1434,38386973832962032150175769),(1435,38386973832960382882734105),(1436,16644464760),(1437,100059383668761),(1439,12349530260),(1440,1153058410315055257),(1441,84627943648315082530856985),(1442,136905372737751),(1443,9187518989085145628834),(1445,38386973832960382815510553),(1446,38387564232380474274332752),(1448,31133049917344037797814313),(1449,36573474423075646063558681),(1450,108314177724550),(1451,1107986124788408470),(1452,84626873593025476553809925),(1455,819743653069250706),(1457,1121531563320549592),(1460,3023169),(1461,2292179711696774707174586888618009),(1462,89464679944441726964629529),(1464,9408970009756571443397),(1465,1153054011127726206),(1466,990910679572963476),(1467,990910679707459780),(1470,1860056471602651198),(1471,16175161573),(1472,1466422),(1473,140204444369074),(1474,1126035161202991282),(1475,33249297426084380874948676),(1476,101166411554825),(1477,9445881518899301408958),(1478,609135416070086959987015729304),(1479,12987016787982039982112),(1480,272378244514546306219145355289),(1481,100065759780921),(1486,3800421132487614603289),(1487,13208620918393929523270),(1488,84628386370172851560062996),(1492,1121528813467664568),(1493,1153058408234418329),(1494,140204444491929),(1495,140204444623017),(1496,140204444623032),(1497,38387564223371075928965168),(1498,9408960997608574730390),(1499,140204444491991),(1500,136904701427878),(1502,628948803854353926367921750168),(1503,4685909895569302077472),(1505,15827770333838069653529),(1507,140203907670230),(1508,103367843513969610435665942),(1509,4381530368342877960579801465110664),(1510,9445818464107209826449),(1512,96717644530287048760156189),(1514,16644866260),(1515,15237474523479364001817),(1516,1121517267924459668),(1517,136903627808937),(1518,140754200354985),(1520,1153054011731837073),(1521,10883930309550351187974),(1522,139653278580821),(1523,968391031162069145),(1526,1117023015085490296),(1528,139652204838997),(1529,9076626847213796245663),(1530,1053967671761666148),(1531,12013854784),(1534,1144014369366417433),(1535,8117540287063797284998),(1536,141303955193920),(1538,126451421331505),(1540,141303955308588),(1541,1157562009539035248),(1545,684600474036609048),(1548,990909029164441747),(1549,1107986675685277831),(1550,17114800185),(1553,633902378211994207992778834132),(1556,1153058959399805141),(1559,1153051261677510782),(1560,140754200232062),(1561,828762948092846232),(1562,8412706206641659936916),(1565,2109531549725297279084583350173704),(1566,8523358271),(1567,1108016365720379555),(1568,4362592311),(1569,140204444491959),(1571,14227898432),(1572,1693419987324641321),(1576,1153054011731583152),(1579,11437553315291949621286),(1581,9482743415871583944800),(1582,136903761911961),(1586,8855446054062535483441),(1587,72539681711468855488225305),(1588,9150666049826107293801),(1590,9445858998153257984224),(1592,1693419985244266537),(1593,237502632624184),(1594,26296534919090384597655577),(1595,12282175636),(1597,8634071641874781896728),(1598,75566940483363176556175494),(1599,16712081591),(1600,9372053976120137400483),(1602,38386973832963681618952221),(1603,125355198398549),(1604,139653279285374),(1609,136355548889189),(1613,136353669750868),(1615,125358687567957),(1616,299612925157333121948908331037),(1618,123159530381408),(1619,126458065264742),(1621,1143983582705688617),(1622,11806461178466173001760),(1623,125356540370998),(1625,100064081485887),(1626,13872960416273010196521),(1631,299612622925878218291614654493),(1632,139654620758101),(1633,117110270664857),(1634,9371774749642691952724),(1636,136351656124457),(1640,1736768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a017c5b1001d 0x16bc45781c9068a 0x54017889d081a 0xbf40ae80130a06) (w 0xcaa007c545001e 0x8b418840158026 0x327c00a8abe805f 0xbf41c78845176e)) (q (w 0x1c15a403d801e 0x247c13582c10372 0xba03bc28b047e 0x3a017c15d0026) (w 0x3a01ec03d1886 0x87c61d4089975e 0x1f1c01c84a7033a 0x4c2a387e50f52))) (q (q (w 0x2b4c44c409182ba 0x24604887ab1142 0x21543ce84cb0f75 0x233c04888570fb2) (w 0x22401e82fd0026 0x2462d6800e8113 0x23c204bc93b059d 0x140c0078a810122)) (q (w 0x1e9c017889a814f 0x103404b402f90a6 0x2446118425005e 0xbf40ae8013071e) (w 0xf4281800f1502 0x222a044c0a70112 0x314200ac7e3002a 0x180c49886550f7e)))) (q (q (q (w 0x214c12a8b430af2 0x16cc28480f113aa 0xbf40ae801301d6 0xf4281800f1502) (w 0xba05ac3af0112 0xbf405a809117ba 0xbe044803d001e 0x3c540857304a9)) (q (w 0x1f2a048c0890a06 0x180c32a82cb043e 0x57400987ad13ea 0x57400981eb0162) (w 0x29c009c943081a 0x3c17e802f0122 0x3ac2d98290805f 0xbc044800f071e))) (q (q (w 0x2f740094091807a 0xbf404880150b5a 0xf40178089001e 0x3c60e800f165a) (w 0x4e1c78bf0801f 0x2172007c503001e 0x10f41e34015896a 0x9c0e9402f870e)) (q (w 0xf3c4bf40238046 0x30c066889312da 0x2ce42a0403d910e 0x2462b988688113) (w 0x1002053c3e903a9 0x222a05ac77f16d2 0x1f1a064c87f07a2 0xa944a440d588e2))))) (q (q (q (q (w 0x227401e811f02ba 0x135201ec00f0fd6 0x141c594852d087e 0x19420c83391526) (w 0x16bc3a085730aa6 0x2445bf833880cb 0x163428d80a681b7 0x271c283808e814f)) (q (w 0x108420c83391526 0x36c2d78573014e 0xf422380eb00ca 0x3c44388af0f1a) (w 0x19663a8892807b 0x3c44383810111 0x47a044c5730aa6 0x224449808f946a))) (q (q (w 0xf4113815d0fd6 0x241201ec7cd0f1a 0xf444d140898b5a 0x139c3678090814f) (w 0xf6044803c81b7 0x176a044c3d11861 0x119453240df9882 0x29c3d140f186d6)) (q (w 0x49422540a7801e 0x1a5c298813b06c2 0x10b45c883b709e2 0x68c165872f042a) (w 0x1c8c0a48c41034a 0xf6c3d380db0f52 0x2bc05580351346 0x194435380f301ee)))) (q (q (q (w 0x1eac17d80df0bfe 0x1eb43ce821914a2 0x16b40ae800f0f46 0x1e4c3d280cd0f5e) (w 0xd4113808e806b 0x1e440ae80a70f4a 0xf43d787930eda 0xf62aa88f2806b)) (q (w 0x3c44385730702 0x25845c7408f806a 0x37e17983fe814f 0xa1c49f8c7d04a1) (w 0x1d042aa80eb047e 0x23c00788870ae6 0x236c047c0350f5e 0xe5c5c14035806a))) (q (q (w 0xd207ec23f12aa 0x30c201ac08f0b5a 0xc12047c58f0b66 0x16cc044411b92a2) (w 0xe7423b41218b1e 0x4ae152871c8253 0x4b617d84a30909 0x1d22099c57b0805)) (q (w 0x1d4209dc2830502 0x52e09d8797050a 0x306a0a6c16b1959 0x8fc3668aeb0516) (w 0x10610f804082db 0xeac52d8b710a81 0x5e615289d282ef 0x206c3db818f0f2d)))))) (q (q (q (q (q (w 0x4365e5810c82fb 0xd1a0c0c0010f6d 0x344502418b8446 0x2dda0cfc3b30762) (w 0xf4410c41a187a2 0xa740ff85948347 0xf7c4d741a5857a 0x1d445ce8816835f)) (q (w 0x1daa0dcc3df07a2 0x7260008889001e 0xaec0ad866f0b8d 0xf4417c811f101e) (w 0x1f4c38d8381177a 0x7863a888231032 0xbca0f1c2971201 0x10dc53641eb8bca))) (q (q (w 0x7c60b282d483df 0x2e2a0fdc41918f5 0x2120f7c1ef0e2e 0x191412b829d0326) (w 0x140c3ae40858c9a 0x15041208bfe8407 0x3c210bc5570702 0x198c34140f182d6)) (q (w 0x14e414b88f6844b 0x8e63f88a8a845f 0x2054117c22f126d 0x2e7440e42478472) (w 0x1d442df8951101e 0x16ec1f142638f2e 0x3bc59d879684d7 0x206c4d6847281df)))) (q (q (q (w 0x91c38482628523 0xf6c5b1854f0fa6 0x2d1440b87f1102a 0xa5413142b5903e) (w 0x82c3e98599102e 0xad440f83db1752 0x207c1ed8ba90516 0x205415a8a8a8417)) (q (w 0x2052105c2470416 0xf4408d42638a8e 0x3004131811b8b32 0x164a131c24708d2) (w 0x208c244842b09e2 0x2e7440e854b14a2 0x1f4c1058819103e 0x207215ac2470ea2))) (q (q (w 0x23c45ee8a811792 0x1a3c49482b50f2e 0x3343ba8ad50bfe 0x1d4413188170432) (w 0x2a460087d3048e 0x236a105c20b1032 0x311c105c20b1802 0xad614a879684c7)) (q (w 0xad215cc6291035 0x153c40b87d3173a 0xad62b4881d0a9a 0x1d4415c89510ae2) (w 0x30041058263048e 0x91c07787508417 0x9c42b5854f04c7 0x2072105cc010416))))) (q (q (q (q (w 0x82c40742b994a2 0xaf63bb87ee8417 0x1d4440789510569 0xad61238c010ae2) (w 0xa4215fc4a70fa1 0x2a22148c39305c2 0x1d4440788150c02 0x2c414842e3848e)) (q (w 0x23442a38775081a 0x20640dc881505c6 0x203c5ce881707aa 0x236c3e982470ea2) (w 0x862058c2b51802 0xe542a041b98776 0x36c618429192a2 0x2e7415c40db8b1e))) (q (q (w 0x1f4c3cb88170432 0x2cec3a842b9901e 0x1e5c058824711b6 0x255a171c93d103a) (w 0xb8e171820b8416 0x21141e882190395 0x207c15a80b1103a 0xb8c105879704e2)) (q (w 0x1fba0e5ca8b0163 0x20643cb87d31696 0x2e74411881d026a 0x205408d88170572) (w 0x1f4c40780b10396 0x1e5c123828b0ea2 0x300440f82e30416 0x4d630b87d28163)))) (q (q (q (w 0x9e412981e10161 0x4d61238751026a 0x205a0adc2bb02b5 0x2074182883d177a) (w 0x91c41188190162 0x4d410c41cb901e 0x2c428c879704da 0x3840e541358396)) (q (w 0x3864d1828f0da6 0x72e135824f12f5 0x3840e58ab90269 0x22445940e19346) (w 0x3c01a8889112a 0x7dc19e846c826b 0x14dc09b41cb89b6 0x82e1c483a703c3))) (q (q (w 0x2416d82df0749 0x206a135c3330016 0xa3e41082798a86 0x89c2b086e50a4d) (w 0x3ec04d8b5e856b 0x3ee1cd892a8137 0x6260c4818d1195 0x12bc25580b11041)) (q (w 0xae62a88a5a831b 0x1d94171cc1d0069 0x454042f18abe 0x90435f43119156) (w 0x7045f188488633 0xa7409781f900fe 0x19343d082cf04ae 0xa9413b88d50c8a))))))) (q (q (q (q (q (q (w 0xa041168a2080ff 0x22a44558789096e 0x7e644c87ab103a 0x157c0008b2d1159) (w 0x1ff4134432b903a 0xa2411f800701ae 0x111c2d781f8800f 0x69c42b40d78656)) (q (w 0x48c35f89e90546 0x16bc3c488a9180a 0x3c3b2828901ae 0x278a06bc555103a) (w 0x31f43b281ab0506 0x8fc39c80a9017e 0x7e6143832b1156 0x15cc4548c0504a2))) (q (q (w 0x5942aa823f0b5e 0x207406b88830f12 0x219445440d7850e 0x22ac3c481650b5e) (w 0x207406b87ab0656 0x87c52f8a2081af 0xa0c3d583338f92 0xcf63c4832b1156)) (q (w 0x108407d8a5b10f5 0x174c456858d185e 0x138c485887a81f7 0x155411f80fb09d6) (w 0xcf40078883050e 0x3ee45685d30eca 0x22a411381f90591 0x220c19e87c901f6)))) (q (q (q (w 0x15543b2800f02d6 0x8aa07dc5d3115a 0x23e40fcc8830656 0x207445680d701f6) (w 0x223c2ad8a2281af 0x2f435f8803190a 0x220c14387890592 0x19c3b2828300fa)) (q (w 0x22ac06b858f088e 0x1e2203ec81d0656 0x1eac19588ab0666 0x1f403387650506) (w 0x35c40e84470b1e 0x200a03ec32b1156 0xcac455828315ba 0x15841648a5e81af))) (q (q (w 0x1e2207dc32b1156 0x3ec37688d501ae 0x22ac40e88ad0506 0x238c3b240fb8656) (w 0x158207dc23f01f6 0x35c32a814514be 0x1d941418789115a 0xcac45580fb017e)) (q (w 0xa1c61940d7903a 0x2fc35f80d70457 0x22b440e81c501f6 0x1d9405c8c7681af) (w 0x2bdc40140b981ae 0x297c2b086ed11aa 0x22ac14188ad0f92 0x2f416487ab0656))))) (q (q (q (q (w 0x2e4007888301ae 0x7bc43d40b9903a 0x21cc048858d09ca 0x226420e85b10ae6) (w 0x83c05c855500fa 0x1f60fc832b1156 0x24d205cc22313cd 0x61c35f40d78486)) (q (w 0x76408880d70632 0x30c0c9829d053e 0x239c323825904ae 0x2be42a286511106) (w 0x200c13b82a50f12 0x35e40e807d0fce 0x9dc1528a030f11 0x235440e807d0fce))) (q (q (w 0xe240f540fb8dda 0x10741ee80bf075a 0x298c46788a883d7 0x7ac3b280fb0ac2) (w 0x1f9c13b85431142 0x2264653881d00fa 0x265206bc80301ae 0x78c3b240fb8b5e)) (q (w 0x22b44558883001e 0x7ae40e80d70002 0x215c488822d16d5 0x23c449b87ab0eca) (w 0xc4403e87e7054a 0x200c0f580d71156 0x9244d741ef903a 0x297426f839f0a82)))) (q (q (q (w 0x133c4ca8c2f10f6 0x36c43b88a903de 0x22ac2d681eb0622 0x35c00088ad0ae6) (w 0x100442b41ef903a 0x301416886570bea 0x1f43f382a50f92 0x7bc450880302ca)) (q (w 0x4844548789103a 0x1f9c0b58a35111e 0x87c3b2880300fa 0x7ac2d688fb05e2) (w 0x445688ab0622 0x4863e4881d01ae 0xc0c3c48c75111d 0x87c0908899083a))) (q (q (w 0x1f2447d876505e2 0x1f43f385ad0ae6 0x22b445583111006 0x7ac40e80d70002) (w 0xe041e983a680fb 0x4862d6806681af 0x1fa20f5c92d140d 0x1d9c3d6889118ce)) (q (w 0x1a403088c483df 0x2da459241f980d6 0x1c4a078c4b901e2 0xc351857302da) (w 0xdc389420f800a 0x1ac41518a02806f 0x940698b8104de 0x1bb446a8713004e)))))) (q (q (q (q (q (w 0x1b2401b84bb0ac2 0x14001872104e2 0x9c0128b57041e 0x9c01289d90e26) (w 0x8fc13740378e26 0x9401b858f058e 0x1c4c0358069004e 0x34c1428560806f)) (q (w 0x153c3a084a5000a 0x1c4c01b855900fa 0x235450186b0841f 0x34c386820f0dda) (w 0x9941388289050e 0x1d1436482c70556 0x1c4c0fc80370aaa 0x1ac03480050006))) (q (q (w 0x34e467873c806f 0x7e62af88b5006d 0x25d4387832901a5 0xc37688d50d92) (w 0x150c39b8037000a 0x1c8425a80d2841f 0x83c2b085430e6e 0x154c18340d383f2)) (q (w 0xa40128bb483f3 0x1ce2107c0d30e82 0x9c5dc42659772 0xb1e06987410052) (w 0xa401384a704c9 0x1cda013c0d30e82 0xa944624265908a 0x1a4030816b0fe6)))) (q (q (q (w 0xbc601b80cd00d6 0x3c3518bad0e09 0x1b9c06987410002 0xd2181c0050006) (w 0x1d0401b8253116e 0xc06980010d46 0xa640114311800a 0xc4438280d30e82)) (q (w 0x2fc1d640238d92 0x1b9c2a382648633 0x8b401c82f084cb 0xc3648b930622) (w 0x3ac01b8253000a 0xcae23c855c85e3 0xc12199c93d00f9 0x142403e430588f2))) (q (q (w 0xd0623c88b8867b 0x1f21a1c4790a21 0x123c03e43458912 0xd26246807c868f) (w 0x144a1a5c49300f9 0x156403e434f88f2 0xdb62a5807c86c3 0x1f21bac55700f9)) (q (w 0x6c403e437f8aa2 0xe1e282807c8363 0x1f21c6c50d00f9 0x6b403e41b38366) (w 0x6d60da807c835b 0x1f21c8c95100f9 0x293c03e439394a2 0xe5e23c8a5e872b))))) (q (q (q (q (w 0x1f21cdc82b00f9 0x2d1c03e439d8e62 0xeee522807c8747 0x1f21dfc49100f9) (w 0x11e455b43c19326 0x28e051807c878f 0x1f21e5cbdd00f9 0x284403e43cd978e)) (q (w 0xf8e264807c87bf 0x1f21f5ca1500f9 0x1bc403e426d84da 0xfce280807c87e3) (w 0x1f20abc15700f9 0x1a1403e43f7987e 0xff6535807c87f3 0x1f21ffc47913dd))) (q (q (w 0x11e403b425584aa 0x102e23c8ac680ef 0x1f2206ca5700f9 0xa4403e42b98572) (w 0x85e10b807c8523 0x1f2003c479000d 0x34c3a0407d858e 0x15b414b86d8858f)) (q (w 0x16d4540807d173a 0x1a8c10786c7058e 0xc06986c90002 0x1a6c34a8037000a) (w 0x28ba03ec0050006 0x1b643518a810b6a 0x1b2418880010606 0x14001807d037a)))) (q (q (q (w 0x321a03ec2c701a6 0x1f41ed8979108a 0x1a403080050006 0x992030c2c700d6) (w 0x1ac2034c0050006 0xc03086db02ca 0xf4447e406b800a 0x961638029004a)) (q (w 0x1b242d980010d45 0x34c0028003001a 0xbc436c407d858e 0x1b6c163807d0242) (w 0x1a401286c700c2 0x160203ec0050006 0x174c53284f11882 0x8b403586a31502))) (q (q (w 0x34c01b82730002 0x1f434d8027058e 0xc03086db06d6 0x1400186c9000a) (w 0x2e7447d86d8804f 0xa43518a810726 0x1b1c34d8037058e 0x3403e8069004a)) (q (w 0x960018005004e 0x34c01280010d91 0xc34a8003000a 0xc0114025800a) (w 0xe01281bd000a 0xb6c2a184750d49 0x13741e440058006 0x30c40985fa8047)))))))) (q (q (q (q (q (q (q (w 0x88c290402592a6 0xa61268b82804f 0xde09580cd12b1 0xa4002c0050d75) (w 0x1b2400786e7040a 0xb7c191832d065e 0x278413540298006 0x8a030c44707ba)) (q (w 0x2e0c351406987a2 0xa0c5c086cd0002 0x1ae00182df04ea 0x1b1c63a821f0d31) (w 0x2e040148069036e 0xcbc16e816d023e 0x2a0400786e701d6 0xd416f8b830ae6))) (q (q (w 0x1ac2af80010d46 0xcb419780050006 0x712002c0030646 0xc8c196832f00c2) (w 0x1436c858f00ce 0x6b41a440298006 0x19e001807280c3 0xd7a034c00306b9)) (q (w 0xc393406b8006 0x1f6001832c80e7 0x28e2069c00305b5 0xc26a41218006) (w 0x6de0018b5482db 0x31f2107c00317fd 0xc10242658006 0x56e001815a840b)))) (q (q (q (w 0x1502001c003042d 0x17fa10bc38106ea 0x247c06180f709e6 0x35e05f80d6858f) (w 0x1d9c00080351161 0x157c1388299103e 0x3344db42db837a 0xbc603a806685bf)) (q (w 0x127417d8b9f0049 0x165a012c8ef09ee 0x13944ca43038272 0xc8e19e8c6c8623) (w 0x53c10380690589 0x168c2d0852d17c2 0xc145f34207867a 0xcbe1228540865b))) (q (q (w 0x13321aec1b1039d 0x15021afc575070e 0x233c44b43c98aa6 0x175a211c89b0a86) (w 0x12d43e284279582 0x108c40c876110a6 0xa4c09183628847 0x108c149859b0846)) (q (w 0x21e04383588847 0x16821acc09510a5 0x16bc1914429867a 0x15cc1e443238ae6) (w 0x1e2aa80068793 0x2c44008883b0e55 0x18f43208639144e 0x25a44e9815502c2))))) (q (q (q (q (w 0x1c3f182b3033a 0x1e9c10f8281094a 0xe141ca80930ffe 0x32942b984230486) (w 0x461598320800f 0x1e9c14082510512 0x42049c0bf0846 0x1e9c1408093047e)) (q (w 0x46191889b0846 0x24e1c083630791 0x19042f9812d10a5 0x1f8c159819d13a6) (w 0x222c1b182510512 0x1e1400380110126 0x2fc21187a70502 0x1e2a18897194a))) (q (q (w 0x226a008c28101c5 0xacc00883230642 0x108c3d382810fc6 0x109a008c543112e) (w 0x1e9c191889b096e 0x1d842a188970846 0x137c2a04093800e 0x15cc44d84e70122)) (q (w 0x12942138555047e 0x1c3b080110126 0x150c44b84230f4e 0x12ec2b04007994a) (w 0x19540a28cb48023 0x1c44f87ff15ee 0x1f1421187a70502 0x6f417140079032)))) (q (q (q (w 0x9fc15983588127 0x2b0444f80930f4e 0x1fe454088fb0ec2 0x1c44e88190002) (w 0x2543bc89fe81c7 0x2b04071885302ab 0x24c3d3818f04fe 0x89c0a188fb0ec2)) (q (w 0x2a0444f889b0f8a 0x227440c80010ff2 0x38a0a1c897000e 0x225c007887f18fe) (w 0x227440c81430f8a 0x78c3b040e3800e 0x2064000889f01c6 0x2112071c007113a))) (q (q (w 0x38c14b889f035e 0x1c44e88190002 0xb1c32a8afa8287 0xa2c19988e105f6) (w 0x32408f8a350fc6 0x3194560827f1502 0x1e9c42984b90072 0x38c06d889b0126)) (q (w 0x1d84007887f113e 0x444e87f90286 0x47a064c819000e 0xe443f180e392d2) (w 0x2b043e280c912de 0x50c3b080930f4e 0x2064000889f0ff2 0xbca003c007113a)))))) (q (q (q (q (q (w 0xeea064c38b0572 0x31741364143852a 0x8941b941618776 0x10320f1c33705de) (w 0x28c1df4225835a 0x21615d80848147 0x10641cf89bf13f1 0x2a044138b730842)) (q (w 0x68e0d1856884db 0xace1a983570901 0x2e1a15cc00f10bd 0xd4c1a8849905ca) (w 0x440842c786ae 0x96e12d83b685c7 0xb961168b2315e1 0x1d62191c5ed061d))) (q (q (w 0x2432742b98572 0x16d400343598016 0xdce2dd800686c7 0x1a1c5c3db000d) (w 0x16c4003439187aa 0xeee2de8006873f 0x1a1dfc3e1000d 0xf7400343c9883a)) (q (w 0xf6e2df800687ab 0x1a1eec453000d 0x106c00343e1883e 0xde61bc8006881b) (w 0x1a20dc439000d 0x10ec003441d886e 0xdee1bd8006883f 0x1a211c45d000d)))) (q (q (q (w 0xf5c003442788b2 0xf3e1e7800687af 0x1a216c45b000d 0x105c0034415882a) (w 0x10c621a8006882f 0x1a0b8c171000d 0x119c003417382e6 0x10d622f80068867)) (q (w 0x1a21bc461000d 0x111c220400788c6 0xdf6223837c8873 0xf9221dc4470b81) (w 0x111c1f443e5888e 0x10fe1e4878087d3 0x36e13685b901b5 0xc3206fc32501bd))) (q (q (w 0x9fc04a426d8956 0xc3620b8358812b 0xd5c1a884b51699 0x21c426782e306aa) (w 0x110642588cf08e2 0x1cd2223c54510bd 0xc5c18d805b0882 0x110618e805900ba)) (q (w 0x1f6c3cf8cc30eb1 0x150c171444b8506 0x9541e644418882 0xb9212ac37f0ae6) (w 0x21c43cf84b904fe 0x21e443a82550126 0xc6c593815d0882 0x16402e805b062e))))) (q (q (q (q (w 0xb964258811063a 0x10f420e83e903a9 0x13ac27183590706 0x233c10385a10b16) (w 0xdfc2b985af067a 0x217c075844110f2 0xb942af8811001e 0x21c425a85d686b3)) (q (w 0x1ef40ae82e506b2 0xc6c4258b271022 0x16402e805b062e 0xedc43142e5863a) (w 0x6c41f9891b0186 0xa2411f835506a6 0xd64624879e86b3 0x23540a287a10fb6))) (q (q (w 0x1b5436f86d70d1e 0xede11384b515e2 0x21d42d682970665 0x1ef42208879076e) (w 0x1d6442587f71022 0xf34438433385ca 0xede22088790666 0x9dc3cf83590fb5)) (q (w 0x1a3c46a8af9195a 0x59457486a70d66 0x20443de83b70836 0x16c18b831b164e) (w 0x1d6418e805900ba 0xdfc19e85a105ca 0xf0415185af0ae6 0xccc438825510ea)))) (q (q (q (w 0x2b2172c44110f2 0xcce172886306aa 0xccc34985f30565 0xcce42582e50946) (w 0x1d6442f800f1021 0x96a1acc3bf0716 0x1d640668035033a 0x2d043ed82711022)) (q (w 0x2a041ac896f0ada 0x163c1cf833310ea 0xb94431835506a6 0x96c48b887884b7) (w 0xa0413b844a84b7 0x75429b85a086b3 0xf2421a84e70a52 0xede251884a83ab))) (q (q (w 0x21d42dc82e301b5 0x126442542e38666 0xb8e17282e310d6 0xb8c438849f1095) (w 0x59453342e385ca 0x1641a88811164e 0xc6c18b805d00b6 0xec434786a7063a)) (q (w 0xd4c12d82e310be 0xec212dc86306aa 0x1b0430c835506a6 0x218c172825b0566) (w 0x212c4f9875884b7 0x96c1a983511756 0x129c42542e38b5a 0x16e454d433385ca))))))) (q (q (q (q (q (q (w 0x22442f435584b6 0x20443ac8001001e 0x96c2dc8355052e 0x121c292435590ea) (w 0x20443ed822d033a 0xd5c1a983510516 0x149454e82e2879b 0xd44000822d10f2)) (q (w 0xd5443883cd06ae 0x2044172833310ea 0x23bc15942e38f3e 0xb9419985610dc6) (w 0x1e7c17188110502 0xb941db85608567 0x2ba40b2877c85c7 0xb8e17186eb0d5e))) (q (q (w 0x217c32780c11081 0x8fc19680dd1312 0xa0c3ed87590ab6 0xb94171827104ee) (w 0x1d62060c2b304b6 0x21e42d680931756 0x96c43a8001052a 0x30640882b30182)) (q (w 0x5743de81270fed 0xe041d380bf0eb2 0x217c1e78b270792 0xb94060825b0062) (w 0x17402d83170636 0xc6408831d00b2 0x102c4ca83c9088d 0x106c2d285a10426)))) (q (q (q (w 0x21e42b98553073e 0x30412d85190062 0xf84186403185ca 0xf3c15c40dd8182) (w 0x2044060825b07ae 0x1cd40e28b72824f 0x16c02c885f058e 0xc7418d831700ba)) (q (w 0x219c42582e51022 0x166060803110e2 0xe041d380bf02e9 0xc141e2813f00b2) (w 0xb9421b8435011a 0xc4433812704b6 0xc8c2b040598182 0x212c251835306a2))) (q (q (w 0xb945bb835905c2 0x714408825b024e 0x96c02c841b10f2 0x2ca202cc0c11022) (w 0x71443c85530836 0x219c02c83c901ba 0x30412d803110e2 0xdcc61840319022)) (q (w 0xc443a800100b3 0xc60608811024e 0x16e1bc840d0869 0x4202ec3810191) (w 0x3c3db4011850a 0x2c014408d8e96 0x11d2014c6f30012 0x15d4004800b01a6))))) (q (q (q (q (w 0x20ba060c9eb0aee 0xc433d40c98062 0x17e018805e81bb 0x17aa093c0310ce5) (w 0xc42f8425b8062 0x32e01880ca8567 0x5ba028c03100a1 0xc4487416f8062)) (q (w 0xb1e01888ea8573 0x232a171c03106ed 0xc40c442e58062 0xc6018807e8313) (w 0x30c203fc4f10689 0xc4409b430d8716 0xc4606088770792 0xb5218bc3bf1681))) (q (q (w 0x198c06e431b845a 0x127451940dd85de 0x1e5c2af8000863b 0xdfc214429b8536) (w 0x8fc1b085408647 0x2a0449b8844865b 0x2a042a383d88667 0xe4410c4351914e)) (q (w 0xd560608b0486a7 0x1f7a1abcc9b1101 0x106c1e1435991b6 0x45408b82e486ef) (w 0x10045b482d0822b 0x2e3c2e982b6822f 0x89c3c0816505a2 0x235435787c11112)))) (q (q (q (w 0x213c20086df0dba 0x22143e08b41077e 0x2c3444380011502 0xa941ac42b79102) (w 0xb4658688870ff6 0x59c0ae815900a1 0x76c17482d1012a 0x7d40fb81cb08da)) (q (w 0x2db431386350d6a 0x89c26b8729109e 0x12b43e0818f0ff6 0x24c3d18881110a) (w 0x2c340008889110e 0x14640a82b70eba 0x205400082551111 0x2c020acc0510abe))) (q (q (w 0x23bc473849b1502 0xe42f185d30c4a 0x564440827f109e 0x22245d787a30eba) (w 0x14440a80010f82 0x30c4ff41678abe 0x22243c0807702ba 0x9fc2af80011502)) (q (w 0x59c3ef87a30eba 0x22040c78159109e 0x22245d787a3043e 0x14440a855f0002) (w 0x291c28b40778f82 0xa5c5d84159838e 0x4444807702cf 0x146028855f102a)))))) (q (q (q (q (q (w 0xd5a03bc3e10b19 0xf84173405180a2 0x211402841c7882e 0xade06082f480a3) (w 0x1d52168c0c10a81 0x9cc152817911d2 0x11b40f1852682f3 0x16320f1c5f50d6e)) (q (w 0xa4c09142e98792 0x2fc58f825085eb 0x22221abc2f50526 0xd5c64483570fe2) (w 0xd66120825086af 0xd5c3b5800f1045 0xf0e5e8878e876f 0x19444738a3d04ad))) (q (q (w 0x9f440482a50786 0xd5c3b581e71166 0x2e2407b43c38fda 0x181c3c7815d18ea) (w 0x22cc13e812b0c86 0xf3c44a80cd03ce 0x1fb41db88890786 0xf0e40483570ed6)) (q (w 0x64c07c802b03a5 0x1954473860304ae 0xa9413e8a030ca2 0xe9c054876b02ba) (w 0x202445987ed06ae 0x79c1db88890f1e 0xda0e9c8230786 0xe0449588950152)))) (q (q (q (w 0x1dac13e83b71112 0x48201bc7ed06ae 0x26d42a188a7002e 0x1e3c0ae803703a6) (w 0xd5c3b583c31012 0x79c45983b71112 0x179445340179046 0xedc44489b50a86)) (q (w 0x82a01bc1e71166 0x13b42728895079e 0x150c47388a70256 0xa9413e8a030ca2) (w 0x5445841d38ba6 0x514453856106aa 0x74c57c86550a86 0x16343c7824f0492))) (q (q (w 0x9f444482a50ba6 0xdc404876b1166 0x1fb41ab8823002e 0x158200ac1e7076e) (w 0x2f6c30440178946 0x231c44a8471114e 0xa94501865111ce 0x1fb42c388090f1e)) (q (w 0x22245fe8823002a 0x561ab876b076e 0x1201bc2a51295 0x222416480bd0456) (w 0x208c1ab876b001e 0x2f461a4015802a 0x8240b6823a83a7 0x55c1ae83e317e6))))) (q (q (q (q (w 0x8a115c3610362 0x2692011c53f0486 0xd443b5423b8486 0x1d1c661876c8493) (w 0xcec05b85ca86af 0x8cc023844902c6 0x1bc2ea404786d2 0x49414f81f303ca)) (q (w 0x11620980450b96 0x1be5df80810891 0x18cc3388045024d 0x1ec22740458cca) (w 0x102405b801900f2 0x11c176806f008a 0x13c433085f70b8a 0xbe417f83490cce))) (q (q (w 0x1514067819f0762 0x186435782d90766 0x1bf4494864d0c6e 0x70c4d387010dfe) (w 0x12ec0e081bf0962 0x2cd421583af096e 0x6740c9801f04f6 0x12f200cc1950332)) (q (w 0x103c4e4401f8d8a 0x77c0ed825a808b 0xc414e87b7008f 0x191412e864d023e) (w 0x3441d782d9008a 0x18641d8847d04b2 0x95c2b0842b0dfe 0x1b8c4d387010c8a)))) (q (q (q (w 0x1754093403196fa 0x1b1425e851d06ce 0xbfc0fe86670cba 0xc42248309033e) (w 0xb6437e85430d4e 0xd242788019075e 0x18641d8847d05f2 0x64c2b0842b0dfe)) (q (w 0x269c380864504ae 0x47a018cb7d0dc6 0xc240cf81fd053a 0x11f432686a70892) (w 0x10ac37f86190762 0x1c0432282570ac2 0x1165be86e3134e 0xc402284091391))) (q (q (w 0x7a018cb7d0dc6 0x113c17f83710cba 0xc44e481630c56 0x95c1d8801908fa) (w 0x1c0437f86450c32 0x1b8c2b08543134e 0x662158b7d0d4e 0xbd405f83590d91)) (q (w 0x15143cb8751102a 0x9dc13d827d04e2 0xaec08f40198032 0x18403e40198032) (w 0xc62a18786803f 0x1161ea83c90175 0x1dbc3b9812f0571 0x191c46a82b10e0e))))))))) (q (q (q (q (q (q (q (q (w 0x9dc4e486e30dda 0x18600c80eb0eea 0x1b8c47389b70ee5 0x1d1c066827d1392) (w 0xf9c21b406180c2 0x13c423d83fc80df 0x84c18040798326 0x1ee2d085a500d2)) (q (w 0x2060b9817100cd 0xf3c1c0855306ed 0x2ee1fa8438816f 0x142067c54700a1) (w 0xd8c2b841258a8a 0x9140434127877e 0xccc5f24087851a 0x3304097c9b11112))) (q (q (w 0x58e144823f198a 0x65620e8417000d 0x23543d08a210ee5 0x8f20ccc5610dda) (w 0x48c366419d9322 0x6ac0434123851a 0x48c41080011166 0xf3c00140878f5e)) (q (w 0xa1c28c80528007 0x4459823f0f5e 0x24cc16440539042 0x5b445741238356) (w 0xa1c0918bf300a6 0x22cc4438555047e 0x1ebc4108001001e 0x942029c0870ed2)))) (q (q (q (w 0x3c44381ab1266 0x1da44108287047e 0xa1c0e787af010e 0x1f3a029c0530f5e) (w 0x21e3e680010126 0x48e3e681811811 0x6043e789010f99 0x6063a587cd052e)) (q (w 0x1f3c1c583631861 0x1edc04680010f82 0x67e0c080eb0f9a 0x1f0a0dfc4e50bf9) (w 0x1f343d98b9d0112 0x2343e080010246 0x21c3c887bb01d6 0x25ba0e0c1810f6e))) (q (q (w 0x1f343e781c101fa 0x4075808d0f82 0x2360c087b70246 0x9543e58aff01e1) (w 0x1f3c0cf87bb011a 0x42e987cd1502 0x21c3c8827f0246 0x1a62043c7b70302)) (q (w 0x1514043408d8482 0xa0c56e876e81e3 0x150c04340fd810e 0x235407e87b48247) (w 0x1d2c14185610dda 0x23cc1b084a311f2 0x1eec043803d0f9e 0x3f63db80f10f82))))) (q (q (q (q (w 0x94405f88d304c9 0xe0429b823f050e 0x57443287ca8303 0x67e043876f119e) (w 0x67c0e0c5430f8d 0x6043c888f90e96 0x1f043db808701fa 0x70404340f181e2)) (q (w 0x3c607880c101fb 0x19e20cfc3cf16ed 0x4fc03341c388fe 0x7961208680839f) (w 0xf543e18bd70e95 0x7ce07887b3079e 0x2441dd80190f9d 0x3c43d9808706aa))) (q (q (w 0x35c3e180fd03fb 0x1e4429f898e81fb 0x9dc05f8321074e 0x8ce07887b3010e) (w 0x1eda11ec14f0871 0x1ecc043856104ee 0x1fc28f424581e2 0x24744ca407f899e)) (q (w 0xbec1bf807f04b7 0x1ba430a85f5061e 0xf541b582450dd6 0x35c10c87c3074e) (w 0x21c07e87cb096a 0x1fe09187c705c2 0x1f1c1c181bf04b5 0x1fe05f807f0246)))) (q (q (q (w 0xf543db82b10465 0x1ecc03f87cf0032 0x1f2c06b87c301e2 0x11da03fc08701fa) (w 0x1fc05f89cb037e 0x23203fc1230f8e 0xc1c182805d014a 0xfa421e85530806)) (q (w 0x3c4043807f0abe 0x5da02ec57b0706 0x2940bb40fd8482 0x107420180fd0d32) (w 0x1582052c57b0706 0x128c07887b304fa 0x7cc37140fd810e 0x174052837f01fa))) (q (q (w 0x17603f874b1306 0x33417d85a901f9 0x1ecc1bf85530f86 0x27c04640a581e2) (w 0x15ec02e80a50a82 0x1761c1807f0e96 0x1f2c046c4b50ac1 0x231c47386e303fa)) (q (w 0x3c43d9808704fa 0x12d446787ca813f 0x1ecc043827d0ac2 0x79416840a581e2) (w 0xef40ad41238706 0x44407e86e10dc6 0x21c13e864d053e 0x27c3e183750706)))))) (q (q (q (q (q (w 0x1d2c07887b30576 0x1d2c05286ed00fe 0x284039407f80fe 0xf3c21886e100e7) (w 0x27e1c1832b1366 0x1743e7807f0f69 0x21da02ec2f30246 0x17423a407f873e)) (q (w 0x10643dd80870382 0x6fc27285450f82 0x150c06a405d810e 0x150c3e3805d010e) (w 0xabc12c405d810e 0x29647788c0810f 0x3561c083cf074d 0x3c61c2838101d1))) (q (q (w 0x3f605f83d50241 0xaec14f8adb12b9 0x90412182048243 0x5de02987ea8247) (w 0x2a5a0dfc55b065d 0x1d420e0c4d714ea 0x7961ea856104fa 0x7ce2a1891d1035)) (q (w 0xdf20fec553102d 0xbec0fe4205979a 0x1854090830f1046 0x1b8c37586471252) (w 0x9442a082710ac2 0xeac17087ef0246 0x48625a836b0706 0x1d445eb86e303c9)))) (q (q (q (w 0x4841e783d5102e 0x4864c1880f096a 0x48e2a08bf7068d 0x208c4db88f503c9) (w 0x3343f7812306fe 0x1d4413e83cf102e 0x12d41e7821907aa 0xdfc41141e5901e)) (q (w 0x205c10c80190246 0x85c11d8ade8247 0x4840f2812306ea 0x11a44d680c11306) (w 0x139427686f30706 0x9f40428c728243 0x9341ca87511046 0x12d43f7820f017e))) (q (q (w 0x1b7a091c383101e 0x94c411809f010a 0x52451e8796810b 0x2142a98817173a) (w 0x9343a8854104fa 0x1fbc107824f017e 0x3042af83a10246 0x11a44d6880f099e)) (q (w 0x13b437983830242 0x11c423a858b09ca 0x27e1e7815a810b 0x4863d682db0ad5) (w 0x113a091c37f040d 0x241a0a4c45107de 0xa42e9415b879e 0x79617485750aee))))) (q (q (q (q (w 0x15b204fc381013d 0x29432841fd8716 0x1a42d240a5843a 0x81e47788c280d3) (w 0x1d420f5c22d03d5 0xd43a4421d848e 0x9fc0b581ea806b 0x8ce0bc811e83d7)) (q (w 0x12cc111836b0381 0x440b41c1831e 0x9162af854d1502 0xb72126c00f0ec5) (w 0x206a12dc00b0012 0x2c212ec8a70002 0xada132c8b10002 0xa3656b83550b9a))) (q (q (w 0xdc4215842f0565 0x164c25084f706d6 0xabe27b88ef1252 0x2882159c42101f5) (w 0x4ec15bc21f160e 0x1d1c02e80010e92 0x10142c480b28277 0xae60dd876a8167)) (q (w 0x1d5c13b84b50331 0x89c03881570e9a 0x594000805d0e9e 0x47a038c7470ece) (w 0x1144353892915c2 0x1d5c3a3836b02ca 0xd0c272858d080a 0x157c2c7843b0ece)))) (q (q (q (w 0x30409d80710002 0x9dc115874c82af 0x24820ccc00104e2 0xe0410c42d18562) (w 0xb443a683df07e2 0x55c02e82270332 0x13c43b382030182 0x2c12038c13b00e2)) (q (w 0x11c43b1413b8776 0x30f45d941578376 0x13ec18182588333 0xd941b788e71252) (w 0x158415a867d0dc6 0xcb43a682770562 0xe0c3ab84b50332 0x174014822707da))) (q (q (w 0x55c26784e509da 0x1d9c00087030ea6 0xf240dd87630276 0x150c3b141578406) (w 0x40ab80c10333 0x138c275802882af 0x80e27381988377 0xae43b188cf00e1)) (q (w 0x1d72038c1570b1e 0xf8415642b58a8a 0x80c3b342b9882e 0xb5410a80b28407) (w 0x1bb437588d50d5e 0xb461dd89948167 0x168454082030ed1 0x163c1dd85190a52))))))) (q (q (q (q (q (q (w 0x138c156841d0ae6 0x2c140cc420389d6 0x1d7216cc3bb0ae6 0xb643b4838b0a8e) (w 0xab420e8203086a 0x1d8c16884eb09c6 0x80e1dd8573160a 0x271c21389a30885)) (q (w 0x80c1e482b90eba 0x55e0ab87508407 0xb4610182b98ed6 0x1d7216cc38f0905) (w 0x1d4403882d9061a 0xe7c15c42d986e6 0xb6e16c84428573 0xab420e83830265))) (q (q (w 0x1d8c08884ed09ca 0xf241748543053e 0x194432382db0eba 0x55c2e9876b059a) (w 0x89c16c87690e9e 0x1d9c02e82b90ea2 0xcbc4b342ad85a2 0x15143ae81810592)) (q (w 0xbb60c0854085b7 0x1d340ab85d305b5 0xab40a5875104ee 0xae416c87690546) (w 0x9dc57687a085f3 0xdfc2aa849d0e9a 0xa9415642ff844e 0x1da43a8874f04ee)))) (q (q (q (w 0xad43b442ad85b2 0xad41888198856b 0xbfc17c85a5083a 0x1d9c02e87510e9e) (w 0x55c2e9876b05a2 0x1d3411f82d90ed2 0xb6a0ccc2b9055a 0xab6038876b0ae6)) (q (w 0xadc0cc42b58296 0xab43a4874700ba 0x135c53b42ad856a 0xab61568750856b) (w 0x1d4215bc2231231 0x16b43b5807180e2 0xab6156876911b6 0x1b8a013c02700b9))) (q (q (w 0x129413d8561040e 0x9e2678026840f 0x14445384e705d1 0xeec2e985450a86) (w 0xb462a188a28573 0x35216cc2a51351 0x4442a42db817e 0xbfe06983a885f3)) (q (w 0x40de8c0b0241 0x207c2af82650a92 0x942132cc930243 0x5c42c4301963a) (w 0x51416486bd07d6 0x163c1558a030caa 0x4844578283100a 0x1af200bc81f0f16))))) (q (q (q (q (w 0xc0e0c082c9065e 0x22c42b9855505d9 0x224200bc017047e 0x280c01b8651013e) (w 0x22bc3c5815d0506 0x25f2183c2a50242 0xdc4484309879e 0x1b841c180a10612)) (q (w 0xa0c0758a83083a 0xf244ca88050fd2 0x28413288a28143 0x28618388b115e6) (w 0x48445780170fd2 0x207c3c5815d100a 0xb4a00bc0fd0ece 0x5c07ec8850242))) (q (q (w 0x5740508884802f 0xa1c3b387e9001e 0x1e2c40280170526 0x5e09088af103e) (w 0x95c2ca80790ac1 0x19544738929028a 0x645e888910ca2 0x484457878b04ee)) (q (w 0x321444840a18556 0x32043b3855b0506 0xb2435e80bf0356 0x22c405087e9050e) (w 0x207c00b88050f16 0xc0a050c121115e 0x1b82132c5550ae6 0xa7c21e82d38222)))) (q (q (q (w 0x59401b88910cb6 0x2f443288647054a 0x1fa409088af04ee 0xc02132c78b04ca) (w 0x1d9c14982f5017e 0x5c40280a104ca 0x22bc16880fd103e 0x84c1a740178242)) (q (w 0x3f601982208143 0x1d32110c2731319 0xc340e442658df2 0xf844f642d18002) (w 0x936126881a8603 0x86c3ec803710a1 0xc1e00286d88607 0xc263bd83ff0e8d))) (q (q (w 0xc1a132c91504c9 0x1f7402840098012 0x9361268880861f 0x157c000812f0fd9) (w 0x1f7c007874c825f 0x105c37943118fa6 0x13b41f089948657 0x2600580088667)) (q (w 0xc32005c0170f59 0x2d4219dc5b30b1e 0xe441c9875f1882 0xc44007808f06a6) (w 0xa2c01a833b00a2 0x1464058855f04e2 0x16cc2a48317175e 0x10ca047c9431762)))))) (q (q (q (q (q (w 0x304c47641018202 0x13ac21e8008862f 0x48c19183e509c6 0x146405885b30736) (w 0xd219dc573011e 0x144132800f062e 0xa9419d8baf00ba 0x2c42d9855f0622)) (q (w 0x32a18bc08f0a32 0x65c303880d16b2 0x2540ac862d054e 0xe40c785e313fe) (w 0x1f943ea87e1094e 0x5944b487d90e9a 0x99401a821f0612 0x157c5d7805d04aa))) (q (q (w 0x36c04785190162 0x163c2d983170112 0x30bc1598008811f 0x236c04741598b1e) (w 0x23e0b3811f0b66 0xd420b3ca8111f5 0x157c28c80b10002 0x3440434197811e)) (q (w 0x3464678196810f 0x157c0008a8114f1 0x10ca0cbc5190162 0xc941bc805b07f6) (w 0x157c168405b85ee 0x2c41ed80d1011e 0x16c1d242558a32 0x63c06689fe80b7)))) (q (q (q (w 0x46c12e885d112a 0x87c3f685b901b6 0x65c138805d0516 0x3443b5816b0392) (w 0x1464058800104aa 0x4024808f0abe 0x157c04781970162 0xae445940498a32)) (q (w 0x2ac079408f8092 0x32ac51040c7818e 0xa14411878f043e 0x22cc04780150f62) (w 0x2ac0c4408f8092 0x23e047805c81a3 0x240206dc54317e9 0x1e3c04987470532))) (q (q (w 0x24e2af87750002 0x3ce3c780010ee9 0x8c2a0411b8abe 0xc2418283d10702) (w 0x1524049876d0ae6 0x1d1c3ba800f0f02 0x16b408d40238236 0x27040c28290832f)) (q (w 0xe8c1ce834708ea 0x1dd20c2c5490346 0x61442241a3801e 0x8c08d8093032e) (w 0x46e0d187468047 0xe2c21f824f0759 0x1b5c236840105c2 0x2a5c3138a1d0d6a))))) (q (q (q (q (w 0x88c26b818f0eea 0x46c3c0877b00ba 0x1e1c256874704e2 0x1db4024878b0046) (w 0x240414b828b0126 0x5ba011c55f01e6 0x96408582310262 0x239c38382a50f42)) (q (w 0x272437688d50dc6 0x24e011878d04ee 0xdd43c780610f05 0x186011878d06fe) (w 0x9dc3d088df1391 0x89c3b9822b0ee2 0x1dd4011878d0ede 0x1e34467803081e7))) (q (q (w 0x3ce079878b0046 0x2fc05e800512cd 0x1e040d98251000b 0x42e11f877505fa) (w 0x1e341408b191391 0x99a08dc21f0046 0x1dc41bf823f0216 0xa8c15582a50f1e)) (q (w 0x1db43ba87730236 0x6a2079c76f01e6 0x1d1c163861d09fe 0x1e8457387710512) (w 0x18bc46a87070636 0x12dc13889c90dda 0x42e11680230f1a 0x1db2098c43f01a9)))) (q (q (q (w 0xca40858771050e 0x9c44e486ed11aa 0x1dbc3b980230f1a 0x42e07987750f16) (w 0x4ac3c18b090261 0xbf43c08773054a 0x1bb446a86e311ce 0x1dc4011878d1392)) (q (w 0x9c414982870e8e 0x4ae17e8781000a 0xf043b982ab0f1d 0x42c3ba811b0546) (w 0x3cc095876d0237 0x1dea095c05d0eea 0x46c02e41319742 0xac453083f68237))) (q (q (w 0x8943b8878f00c2 0x4ac08d876d050e 0x272437189290216 0x8c3c680f304e2) (w 0xe7c17440618eea 0x42e060803c81e7 0xa94052835b0125 0x1e0c085877104ee)) (q (w 0x1dcc3bd8305016e 0x1fc27285cf0706 0x12743ba878101e6 0xbf421f813b0f16) (w 0x8c3c680610182 0x27242fd86e280ff 0x8c3c682770562 0xd5a049c0610eea)))))))) (q (q (q (q (q (q (w 0x8c3c682830502 0x1dca052c2fd0f02 0x2724371892915c2 0x1e3c0498771014a) (w 0x10fc09d878b00fe 0xbf4011878d0182 0x1dc2030c77500c2 0xa0c13b874711f2)) (q (w 0xbf43c080230f1a 0x31dc0a6874680ff 0x235403082c90eda 0x1dd403f89c90dda) (w 0x4c2049c0230f1a 0x1fc4e486ed0bb2 0x2fc3a387750152 0x1e3403082fd0f02))) (q (q (w 0xa1c56740a58046 0x3e401580a50eda 0x2fc002874702d6 0xbf43c080930152) (w 0x272437685d900c2 0x8c3c6877500fe 0x1dcc194878a80c3 0x23540308771119e)) (q (w 0x1e3403f89c90dda 0xc402e87750046 0x7a2011c0230f1a 0x17c055840902a6) (w 0x197c2e180dd0c62 0xbbc100817f0986 0x62c15b81f5151e 0x10040c881cb08da)))) (q (q (q (w 0x3c0c784ad09ae 0x194c35a86350c22 0x195c2fa8655143a 0xc6111827f03e2) (w 0x52420784d301a1 0x7ac52c89f516da 0x1abc42e84b906d6 0x19643018a1d0bea)) (q (w 0x1d0c0f886550cae 0x22c402e8223108e 0x1ec413f88b30092 0x8c411816b002a) (w 0x1661c5805880c3 0x22cc03080eb0392 0x8cc0b040619046 0x4bc14b805d0092))) (q (q (w 0x1dac12380150f62 0x92203fc8b300c2 0x186459807f00c2 0x10e021806301e1) (w 0x18203fc4e30415 0x2c4c01140939456 0x12dc02e8823014b 0x1ec43b5808f1162)) (q (w 0xc82047c061002a 0x4ec458880905b2 0x18414080c10792 0x540b187ed0f62) (w 0x24c0098889011e 0x87c0118a211046 0x208c1408cab00ba 0x4e03080150f62))))) (q (q (q (q (w 0x4407883d0489 0xcfc08040158abe 0xba40f281d1020a 0x412340618792) (w 0x1e92047c0130abe 0x150c3d440938032 0x157c59f86ca816f 0x3460a586f504e2)) (q (w 0xe5c25a83930015 0x101c58a40dd8f3a 0x16b44b8856a81e3 0x3c0098a810e92) (w 0x1ebc1c78797038a 0x406093808e81f3 0x3e206ec21901b9 0xa2407840f98a8a))) (q (q (w 0x10dc017830081e3 0x2c06181511652 0xb3c1eb841b073e 0xa945e8832904b2) (w 0x239c46a80f10f26 0x154c06886e30dda 0x16443c9402f8f4a 0x1ea4060807918ae)) (q (w 0x5142ca85610a86 0x194432a88e71252 0xaac3d28af90702 0x8c07c87a3190a) (w 0x141c0ac407981a2 0x16bc04884e70166 0x28842b08041005e 0x59406880f90f46)))) (q (q (q (w 0x17403c80130046 0x16bc2738122805f 0xbc25a83970016 0x1e400985730f3a) (w 0x2cc28389ec805f 0x24427382b30832 0x34451085610082 0xbc1d780dd02ca)) (q (w 0x4c01180f90f46 0xbe05b805d00f2 0x1e7203cc8f90e91 0xca432a8145011a) (w 0x1fa046c0d10016 0x2341dd82e91336 0xf245ba81d1075a 0xeec1aa80b680ff))) (q (q (w 0x1e8c01783c9011b 0x2c5c589409181f2 0x2fc3a480910016 0x1e8c02e802300fe) (w 0x10203fc02f01f2 0x1e943a48c75011a 0x8c03f83cf07aa 0x3e43d183c900ba)) (q (w 0x2c4c03c407f805e 0x1e8c3ce800b096a 0x1e4c02e802301f2 0xbc1e4808d00fe) (w 0x34a017c0f90f46 0x1fe1d480799372 0xbe3cb802f0f29 0x1ebc13882970069)))))) (q (q (q (q (q (w 0xbc3cb80010026 0x1e5c00080131202 0x4a017c02f0f5e 0xa2c14d8797006a) (w 0x208201ac55f04e2 0x2bfc40f408d8002 0x3cc0924091843e 0x92c2b983bb09c6)) (q (w 0x15cc02484e301e6 0x4ec199832a8167 0x2de05985730776 0x1ec035859d0a61) (w 0x1ee2b983bb000e 0x3761f085450d75 0x2cc024807b082e 0x1c0a0817480f7))) (q (q (w 0x1ec02883c907aa 0xe0c01e407b8776 0x242b988cd00a2 0x1ec1dd80b309d6) (w 0xf40ac8050807b 0x1a01ec0b30776 0xf41ea8173038e 0xf603d80b30776)) (q (w 0x5cc003819501b9 0x12401e800f0332 0xf603d83bb0166 0x12441080b704f1) (w 0x47201ec03d00f7 0x4cc02880b783a6 0x29341018009001e 0x2cc2168081160a)))) (q (q (q (w 0x169c03d850b0a6e 0x15cc01e83bb0b4a 0x15c01f40dd80c6 0x2410389ed046a) (w 0x6541f086bb1576 0x2cc02480dd000e 0x1ec27885550646 0xf41dd85a50b4e)) (q (w 0x1514173403f8ae6 0xf841e486bb00af 0x1240598007032a 0x100c00440dd8776) (w 0x10b4040813d149a 0x1ec01f806701ba 0x16942d385370a16 0x2cc2b983bb007a))) (q (q (w 0x169c0a380b6807b 0x3cc37083830a52 0x2c14211804900de 0x241dd8573084e) (w 0x7e401e83790166 0x109c1bc80b30012 0xeec191803d060a 0x2c14024828f0ae6)) (q (w 0xeec2b9803d084e 0x1a62aa8068807f 0x1042037c0db0d75 0xeec2b98b050092) (w 0xfc1ea805100f7 0xf41bd842700d2 0x3ea01ec5730776 0x1ba01fc03d07ba))))) (q (q (w 0xf74582803f09d6 0xeec024803d083a 0x220201ec0b30ae6 0x107420b81d500f6) (w 0x2cc2b983bb17ea 0x150c27584e7007a 0x75403d8886807f 0x124549841d082e)) (w 0xfc01e85730776 0x7b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,9224362946984592326752),(2,117108861214785),(3,9445732885816805687392),(4,1053962173263577153),(5,16107044904),(6,131952268165232),(7,5704785945),(8,1693419985244069913),(9,2080894),(10,9187591007641889726561),(11,16107511920),(12,572023679639806007),(14,140754267447501),(15,8781636576267134451814),(16,196819561537543),(17,28),(18,8377090783555639170393068859482185),(19,13577871053491706593321),(20,128657491853439),(23,1376296),(24,18777394204012222819145922218060619782),(26,1121498023316357160),(27,26296534919090934823256089),(29,9740205143287027277828),(30,140203907719264),(32,1080956273908129837),(33,7859263334988477816969),(34,117108257218656),(35,1825605051164074658084741137432582),(36,2040049),(40,17181605972),(41,136351723749416),(43,1053962173800874105),(44,136903492878432),(45,42540448193912651282021122508888621152),(46,44),(47,1751925545827958790),(48,77379960291433688006336608),(50,5030567456312601338807650433081369),(51,11678236816),(53,12819243169),(56,10201587736),(57,67103352950441142543147160),(59,1153058959399690336),(60,1126035160867315858),(62,14698168466),(63,75566940496893220112990354),(65,120410818207771),(66,1031441420776898615),(67,11437373174605389684767),(68,1153058408234655870),(70,16644038776),(71,17047691417),(72,131944684036137),(73,64683730027415106895667240),(74,250085953230210760012963512345),(75,29319919527907518889525280),(76,1878015339741216787),(77,100066363891861),(78,9224371956933029175443),(79,1022603460071413378718280122423),(80,1080995317913477223),(81,5213195834820898334625230700568678),(82,4464621029774571446297),(83,58491021819676489522521343176452153376),(86,1540287703718486089),(88,16711024704),(89,140203907702880),(90,279804977834438360324200833049),(92,732894659248524229666949767173),(93,1004424227301081185),(96,2056421),(99,84628017358712040956567571),(100,6287861433851449305176072557559812),(101,215421515808933400127878594564),(103,17181605989),(104,756671262214266920),(105,13221773458),(106,990910129816895584),(107,120960709206169),(108,1720444883154198590),(111,1085496168426414285),(112,1121522215793893440),(113,3800322043399536713760),(114,963857191877664914),(115,963870386419859607),(116,963870386419851410),(119,1121496367068815385),(121,1148555359772385376),(125,140203907711196),(126,732891937394493123879929847825),(127,1116976830160502824),(128,136901546942560),(129,792726454291079317),(134,534854781291855219797137703048),(137,1414164371814473757),(138,2150123604822501335320604474130436),(139,2292162378419719047779151960711200),(140,1116976274834137129),(143,58),(144,136905305170032),(147,1148554806526419040),(148,1062975420436734101),(150,13208413748961638686758),(154,633863385705038484563487424537),(155,9224480051020600803506),(161,136903694557286),(162,3449209),(165,92369178271801),(170,2776691880692632931711213422173029494293790745),(171,83571407323160),(173,9076798001594171441248),(179,1153058408099946622),(180,129661463554701342867070988),(182,132503030800542),(184,88521357598816),(187,136347495350312),(188,3800322045599231090729),(189,125358553686081),(190,125355600379941),(192,1126017018992451753),(193,100067035119783),(196,2150158270166174178968100162125830),(197,89464680070537568997154854),(198,57731139051584),(204,10201333784),(206,131952670613609),(207,990910129817288800),(208,1121517267924459716),(210,1720547689504399407),(211,279803768465896887926399565853),(214,92919941062758),(215,1148554808472830105),(216,100616656707686),(218,100617059360870),(219,13221945523),(220,14967054535),(221,132507057733759),(223,1126018118436970659),(224,279804977834438355375660277785),(225,7464206539726112064183526400270375),(229,881503981245039526144649830436),(231,95668317380752),(232,1130524467246309524),(235,128657693253696),(240,9224425999028509573298),(241,4739062180264293245549874890880678384057319428),(242,1153051261274783840),(243,140754199847038),(246,15704924331),(247,72543445203088799530090599),(248,11806353092075854364701),(249,17247969344),(253,1053963823134998552),(254,9445854497300731592800),(258,77380144857966262898753633),(263,990910679573217442),(267,1126018118638256230),(268,1753287),(269,100059920670745),(270,16710631448),(272,96716463911642534024388640),(276,609131183648982553635815882898),(279,16711852185),(281,463906499438420009),(284,696384),(285,137455464013971),(286,1004422578033909857),(291,16711360576),(294,125358553890916),(301,128657491853511),(303,38386973832960382815485977),(305,136901411995705),(306,9187298296208715948089),(309,8634067138275356352716),(310,794791661102189346211097845801),(326,140753663508709),(342,135252212383768),(343,1022576860013924956294701457414),(346,111225344837136434384445481),(350,15237582597224896323606),(351,732891635790277062173288349721),(356,12282306708),(361,122060489269275),(364,139642205069367),(365,990910129816936544),(366,13355991186),(367,93696436884974090198638617),(369,277327586008310771481005129734),(370,262470491963644302907209203716),(372,1153058959399755872),(373,136903493230745),(374,9224480039473379688617),(376,11678236689),(377,1053968221517553861),(378,11342651539),(380,13872978430671787991065),(383,7969952822022749978770),(385,64684246288520402381832217),(386,1630311),(387,89070643593281),(389,15237474508084322050083),(390,1153058408099725408),(391,136903425769556),(392,116560447602742),(394,279807093712908632553433726984),(396,990910679573102745),(398,299615645461932303884944121881),(399,277332120402588647808542720046),(406,137453047832678),(407,1126035160867201187),(412,1117021365281136760),(414,140203907735654),(416,1080989263015518311),(418,135255903748198),(419,135253219131494),(420,130855172620390),(421,1108016363505762406),(426,140753663467740),(431,1085497268340342886),(432,16577388646),(438,16712130662),(441,17249017952),(442,16577650790),(444,132505178579040),(446,114912656490593),(447,17114783846),(451,132507192090726),(452,120411020501140),(453,136903762026592),(454,140203773485158),(463,17249067104),(465,9187370361500409806950),(476,136351791087736),(477,17248952416),(483,77380624486822979906961511),(484,14832803936),(485,140754199847014),(487,119311441764448),(490,119311307055200),(496,14832738400),(500,1117012018962038881),(504,108863933456486),(508,7010587004609315913830),(517,1080995318114664551),(522,121510733455456),(523,14832853088),(525,140202699579488),(526,140202699612256),(527,140202699120736),(536,122610245099616),(537,9445723876418527690848),(538,9445732885817342951520),(539,9445732885817342558304),(540,1004422578033639521),(546,1144036915530088606),(586,8412688192240398573716),(596,125352446664809),(610,15495773987504701005869),(650,1144046262788374702),(689,2105416),(712,137453383598263),(723,1153061708313116862),(737,207996898847158477818741964804),(739,99136086609449551411879961),(747,36574175475913289288122393),(748,3547417),(749,15237402452140289875993),(758,3088713),(762,3481969),(771,3514649),(773,125352446599271),(791,3547433),(793,3219755),(794,3416365),(802,3547447),(803,3383611),(804,3449161),(806,3547451),(831,257522055946633322468816977928),(835,140754200338601),(845,92369849565224),(853,1116992774421282873),(855,3514721),(858,3416421),(861,1117021365079736440),(868,10872832064),(869,1116992774420832313),(880,122060489269402),(882,3088753),(889,128657491853376),(891,99135754595085519187116040),(906,2292179711696774761222180664901661),(910,11437526309087750840345),(914,990909029164671124),(938,11806208975238511042601),(959,96718234970215894076465177),(976,11806461178467112640560),(988,732891031327367254858969456648),(1020,141303955308640),(1054,4685981958111478079561),(1058,1876180),(1117,12986944727088997072925),(1119,12987016787980898795549),(1123,11437373172956122243097),(1126,12819284113),(1127,1974501),(1130,3547457),(1133,17181909175),(1134,257511175282179366483094929416),(1139,3383607),(1144,140754200477865),(1148,14295687321),(1157,1126035161471426738),(1161,990910679573217433),(1166,2105573),(1168,4685968426419525976112),(1169,11806425149668885504025),(1170,1031443625975152818),(1172,3383679),(1173,14161477780),(1179,136905708183705),(1183,9076761955202013356184),(1190,125908645748947),(1194,16711606420),(1199,1153058408234655928),(1201,135255702519986),(1202,46527969795707083714542525142395985928),(1204,31132238197548901095252000),(1206,1117008714118381652),(1207,140754200232119),(1209,141295700672576),(1211,7859114700806403817619),(1216,36574175444402937182748704),(1217,990912329042010260),(1219,1080989263015518249),(1221,4464580475936844415008),(1229,140754267250885),(1230,122606352269456),(1243,11437553315291949621270),(1244,137455463973027),(1253,120410819035284),(1266,3088665),(1274,693275741144415467583658205204),(1277,131956697145449),(1279,2048704126141286925042070294044694),(1280,279796514172965306069961351188),(1291,99136086640987943144554504),(1294,3449129),(1296,36573843402994765862928413),(1297,9372053976120137425059),(1304,108203546837467422882717769),(1306,26296534919090384597680153),(1307,13577871053491303743536),(1318,1153057310467915981),(1326,15772459204),(1337,141303955308608),(1344,16712130686),(1351,90673421170501635002310673),(1353,1117025214645616760),(1355,732894658104826098746225098777),(1372,16711876791),(1377,7969822194543208087700),(1382,2941271),(1384,140754198986806),(1386,693275741660924309344107044884),(1390,96718751334931471333040153),(1393,141295700803648),(1394,1720444882952659003),(1398,176479737282616),(1402,1261038684137005063),(1404,11806353092076257083421),(1414,125358553636948),(1417,36574175475913289288097817),(1421,1720444884228071486),(1432,125352446599209),(1433,137455464046739),(1435,38386973832960382882734105),(1449,36573474423075646063558681),(1452,84626873593025476553809925),(1462,89464679944441726964629529),(1466,990910679572963476),(1471,16175161573),(1474,1126035161202991282),(1478,609135416070086959987015729304),(1479,12987016787982039982112),(1486,3800421132487614603289),(1505,15827770333838069653529),(1512,96717644530287048760156189),(1514,16644866260),(1516,1121517267924459668),(1526,1117023015085490296),(1530,1053967671761666148),(1548,990909029164441747),(1556,1153058959399805141),(1559,1153051261677510782),(1568,4362592311),(1581,9482743415871583944800),(1588,9150666049826107293801),(1592,1693419985244266537),(1594,26296534919090384597655577),(1595,12282175636),(1616,299612925157333121948908331037),(1622,11806461178466173001760),(1623,125356540370998),(1625,100064081485887),(1631,299612622925878218291614654493),(1633,117110270664857),(1636,136351656124457),(1640,1736768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfe01e841701f5 0x1aec01e80f300ad 0x15cc0598049007e 0xfc1f080fa807f) (w 0xf54135403d807a 0x14f42c6403f8792 0x125c25287a880af 0x1be0bd881a80d3)) (q (w 0x4c02485430119 0x2062a1806e80f7 0xf40098049011a 0xeec271832703ca) (w 0x13ac1bc83c68167 0x4c1dd80b30052 0x33a059c8cf007a 0x4c467806f0776))) (q (q (w 0x354073406f807a 0x14ca04dc13f0136 0x6ec03781e506f2 0x2de1dd803d0026) (w 0x205c3e982d916a5 0xa0c49040cf8fde 0xd1c0c980cf1966 0x4c024808d09e2)) (q (w 0x8da067c52b042a 0x1b403180cf07e2 0x10940dc844502ae 0x10cc00383d5079e) (w 0x79452683790166 0x6ec1dd806f0792 0x1e05b803d0026 0x22c11b806d02e9)))) (q (q (q (w 0x9a40da81ce819f 0x4fc1fc40d584ce 0x18206dc06b02da 0x35406d80cf020e) (w 0x79452680570166 0x6ec03783c90776 0x22c035803d0026 0x742030c0b7000e)) (q (w 0xba41e483d5017e 0x4c0dd83bb00de 0x267421a406b807a 0xe8402a834c819f) (w 0x8dc0d6818680ab 0xeac4bb80d303da 0x5d4036813d00aa 0x33c045832700ae))) (q (q (w 0x22c030806b0136 0xde429d80b7000e 0x1bc1e481e505d2 0x4c1dd80b30376) (w 0xb6c02d4007807a 0x664037838307aa 0x1c20b8355007a 0xd8411440558776)) (q (w 0x20c57240578362 0x19443238929053e 0x200414182ab15ba 0x124046807b1036) (w 0x8c01e83550026 0x1541dd8007082e 0xd54009808d0102 0x1c1dd8049082e))))) (q (q (q (q (w 0xaec38e4007807a 0x1560db8540807b 0x16e21880730805 0xba427684e5007d) (w 0xe0c2bb832c80c3 0x7d4027804680d7 0x60c266404783ee 0x1be05f83b8809f)) (q (w 0xe9a039c71510b5 0x1ee1c183d5082a 0x20610f826d03e1 0x2152041c2050a55) (w 0x1e8432a814518e2 0x4a045c21f1002 0x2474028409b8836 0xc3c443405182f6))) (q (q (w 0x1464228051161a 0x37a059c2a504ad 0x85c10c40b7864e 0x3561cf8012819f) (w 0x36e4218049107d 0x3763b480490ecd 0x1cea06fc41d0025 0x44a073c73f0092)) (q (w 0x12442c40f18552 0x14dc48940f390b6 0x3ee1ea831881f3 0x288a082c299024d) (w 0x9f441041078a6a 0x41a077c7d301de 0x1d4436480ef0ae6 0x41e13880bf017a)))) (q (q (q (w 0x482085c0511029 0xa0406841138092 0x3be10d80ee81a3 0x31a208dc0491525) (w 0x6bc0474121802e 0x496271835e8247 0x1b2a093c53b0301 0xa5401a412b84ca)) (q (w 0x23e082808e806b 0x7ba082c0010269 0x9dc5e8412f802e 0x4ce25682b48263) (w 0x285a00ac0151501 0x3040304135896a 0xde13a803680c3 0x4a09dc5730025))) (q (q (w 0x154c009413d8aaa 0x5062bc8012827f 0x4a0a3c57b0025 0x16b4009414986fe) (w 0x54e2d78012829b 0x4a0abc33d0025 0xb0c00941598a0e 0x58e160801282c3)) (q (w 0x4a0b6c38d0025 0x169c009416f883e 0x5d62d1801282e7 0x4a0c0c5a50025) (w 0x163c28a40138b42 0x6160ac852e8307 0x28600980a10301 0x79a0c0c37303f9)))))) (q (q (q (q (q (w 0x26e41d1419194e6 0x205c10c8b9d129a 0x42c07083d1101e 0x1e5c09d8a810472) (w 0x65610e82530322 0x4c0ba89cb0479 0x148c07a84f10152 0xe2c40b836b019a)) (q (w 0x2a0411c810b07a2 0x181c01c813b14e6 0xb8450e86d70c5a 0x2a5c31386b508da) (w 0x2441298263043a 0x2c425684d70092 0x1740c8817d0f2e 0x2a042b481951036))) (q (q (w 0x4a07ac80f14e6 0x3d4568417d884a 0x57c01140f594e6 0x4cc36e86af171e) (w 0x2c40c0836b0856 0x17407a82390216 0x33415e4133843a 0xa2c3dc87d30c4a)) (q (w 0xdb407a813304e2 0xe402e80490122 0x60610e83cb0f2e 0x7041e4824f17b1) (w 0x60440b895f04e2 0x42c05883cb0f2e 0x60610e805d0472 0x15341e8896f1719)))) (q (q (q (w 0x1f4c13182de8323 0x1b0c4b787ef0c8a 0x205c41e8a310716 0x2c40c083050322) (w 0x91c07a82390216 0x606407881b043a 0x8fc0d0896303ad 0x70418a80ef05c2)) (q (w 0x50c3cb80910072 0x42c024838107a2 0x63402e84d70472 0x203c058836b1036) (w 0xdb410e818106e6 0x70413881328287 0x206c10e805d0162 0xdb4407818106e6))) (q (q (w 0x15a099c143102e 0x12411f81b10146 0x98c59b87ee80af 0x1e5c01a80570fa6) (w 0x50c40b82190266 0xdcc10e824701ea 0x2ae45c640578302 0x20f400a881707a2)) (q (w 0xdcc4078057060a 0x8e408580b10302 0x1f4a00ac24701ea 0xcb40c987ef04be) (w 0x20f41b6894d068e 0xe2c40788170432 0x5407080c107a2 0x8e408580b1043a))))) (q (q (q (q (w 0x37c050401581ea 0x28e20a898280af 0x2082058c1570691 0x38640d80150a86) (w 0x139c00e83870105 0x7600380c1051a 0x51c0a0825b0689 0x9f43a440f58292)) (q (w 0x4f42a0413384f6 0x6062a2810a8287 0x206a004c0090de5 0x1da20c6c7630506) (w 0x3bc3a8874d04ee 0x37400788208323 0x56a0cac0490a32 0x4a0adc09b027e))) (q (q (w 0x5d20cbc09b027e 0x206a0d0c13d02c6 0x142045c7e50116 0x150c40041a3801e) (w 0x1d520d4c2ab0002 0x89c00541af95da 0x6c657c82cd000e 0x1b8409283350051)) (q (w 0x4440ec84c3063e 0x20e414e81a5084a 0x27ec2ca8597053e 0x150c08f84a90c16) (w 0x406c817b0ac2 0x51432889290c8e 0x44602e81b10caa 0x44400389fb0ac1)))) (q (q (q (w 0x1740d88655028a 0x2cc40d741118002 0x6a4088805d0002 0x9dc65741118046) (w 0x1c405f82c90002 0x4068817b0506 0x13c1a541118222 0x13e0a4816d0282)) (q (w 0xe409a85ed0021 0x5060ab8174826b 0x48445284ab10b5 0xfa4003412193f6) (w 0x89c63a417b8092 0x2a0d2c00b020a 0xd045898a21043e 0xc1a0b6c15902da))) (q (q (w 0x3ae07582430482 0x15820d4c1570025 0x1520d9cb5913ca 0x260442a40558732) (w 0x10940a981a8836b 0x4ec09e898700d2 0x6f40888ca1089a 0x196435782810116)) (q (w 0x101402e8165195a 0x56404140698046 0x20e210815309c6 0x101404181b51145) (w 0x2fd4088802302ca 0x1f9413b84190842 0x20e03487a91986 0x50e09d81270285))))))) (q (q (q (q (q (q (w 0x223404b813f02f9 0x20040b68037054a 0x594202805d0b12 0x1f9401181110276) (w 0x10642108bf50286 0x1d8c0c680eb0222 0x1a603487a90106 0x1252041ccc30fc9)) (q (w 0x1a41e44097817e 0x344041818c80d3 0x2c44fd408384ee 0x2cc2b081930c16) (w 0x194432a88e7028a 0x23e43f288010262 0x24ac1d383d50432 0x20c08880230526))) (q (q (w 0x20e03480d7017e 0x20c3d48c770115 0xbe2041c05d017e 0x1ea46568655028a) (w 0x20c3b1815d00ba 0x4ec2a0408b8046 0xe04041876301d6 0x228a058c111027e)) (q (w 0x24fc10783e9000e 0x1a42af8127027a 0x2c404580830222 0x1f9401b880080d3) (w 0x20c3b1815d00d2 0xde058888d0046 0x1d8c01b84a91625 0x2f5402e80230106)))) (q (q (q (w 0x53446d40378abe 0x1a601b88a50002 0x14442a8c41034d 0x8c14b81010246) (w 0x229402488a3044e 0x1a43f2805d006e 0x1f9463a811e80a3 0x89c028876300d2)) (q (w 0x17445280491146 0x2232034c0370046 0x9340a680690112 0xdc452800100a2) (w 0x15dc61440379036 0x1a614b810080a3 0x2082041c543006d 0x31dc3e94089802a))) (q (q (w 0xdc2a3810a8117 0x2ce2a380368163 0x424087826101d1 0xa8c01582cb02a2) (w 0x4c0ba81cd02de 0x1ae426388d50c5e 0xb844cd846d007e 0xba406b80fb01f2)) (q (w 0x4ec06a83c9008a 0x17403d818f09ae 0xdc256822d017e 0xae05883d501c2) (w 0x1a401fc007115d 0x23e43f5402b8056 0xac13882730202 0xae04180b101c2))))) (q (q (q (q (w 0x1a601c8965057d 0x7f2074c38b12dd 0x9c408c87f91502 0xb40f1865681f7) (w 0x19fc16a80330072 0x135c256821f031e 0x25a40018892805b 0x4ec1e4811f18ea)) (q (w 0xc3410f815d0fd6 0xac011819900ba 0x316a019c0e10162 0xcc016c7f9005a) (w 0x3ec01b838f00ba 0xac0cc815d0162 0x262019c02301c2 0x170c08a80cb0156))) (q (q (w 0x2e40ee81db03be 0x28740fa81cb08da 0x195403a86350d6a 0xb2c04a80670ca6) (w 0x6840ba82a302c2 0x87c0c7813d02ba 0x32a033c4d7095a 0x2bc54781f503ba)) (q (w 0x189c1538a010c6a 0x5745b6809513fe 0x216c26b821f031e 0x3ec01b80031126) (w 0x47c1e480e91086 0x19c44940038276 0x19e39f8843032e 0x266c1378c1901c9)))) (q (q (q (w 0x1b410882130136 0x131c20580a109de 0xdc28c800300ce 0x4f407580fb071e) (w 0x4ec17483c901d2 0x664074803f023e 0xcc02e802d00ba 0x2c407d8037071e)) (q (w 0x384015819902ba 0xbc01b85430046 0xc1ea80968007 0xd40fe402b8162) (w 0x47a016c7f91502 0x6640118275034a 0x35400181bd0056 0xae070805d000e))) (q (q (w 0xac0bb808f0059 0x20c0588003037a 0x27408e84028007 0x51c20a83830146) (w 0xb62588ca08057 0xce0a68153115d 0x50201ac13d0559 0xd4095403f8292)) (q (w 0x17c07881e880cf 0xec2ef85dd0c66 0x7fc261804d02fe 0x7d40fb818b0a42) (w 0x18d450e85f5151e 0x195432b801b0c8e 0x20446e86510ca6 0x5940c7821f05aa)))))) (q (q (q (q (q (w 0x1aaa01dc4d7095a 0x48c05f804d98ee 0xec13880670162 0x1740118003006e) (w 0x21c023403b81c2 0x46c4498a8f07da 0xce42c680d7099e 0x239c31a820d024a)) (q (w 0x194c009814f058a 0x5240ab803f0ca2 0x4ec3f589690442 0xfe08f8167043e) (w 0xce405d81590025 0x31dc01f40138276 0x2c405f8167115e 0x59401b805d031e))) (q (q (w 0x36c07080030046 0xec01980dd01ce 0x2fc0b3804c807f 0x374019803f0162) (w 0x344016403b8076 0x38402e80230076 0x11b2016c003006e 0x6c35a803105ae)) (q (w 0x8c0f8867f0ca6 0x8b402e818f09ae 0xc0b58037095a 0x6e016808904fe) (w 0x27fc06682171121 0x38c024803701e6 0x9fc001816b01d6 0x4ec02e818f043e)))) (q (q (q (w 0x5540794031806e 0x5ac02480310fd2 0x63c10f827f0006 0x3ca018c03700ba) (w 0x5d201dc2a5012a 0xce4009815902c2 0x46a009c13d0276 0xc009858d1216)) (q (w 0x164201fc13d0276 0xec3f5803f0702 0x17401888af023e 0x5ac085801b0066) (w 0xdc044800f01d6 0x150c016813b0006 0x10e2007c02f006e 0x6e0ba8173027e))) (q (q (w 0xeaa016c24101a5 0xc64e5872503c2 0x108419c837d0309 0x6a01dc13b0b1a) (w 0xce403188cd02b2 0x4ec2c680510076 0x2cc037810a8037 0xee00782930226)) (q (w 0xfe28c812100e5 0x2a04023c14d0ad5 0xa4c0118003007e 0x89c01b84d7001e) (w 0x45a01fc05d0076 0x5dc42d811f054a 0x89c01f810b05d6 0x3c0de80370076))))) (q (q (q (q (w 0x8c02e800302ca 0x6c1c4811a8077 0x181c56a80a902f6 0xa9410a88c70c86) (w 0x4141d7811f146a 0x5dc029810b04ea 0x44c01980dd032a 0x6e0b281bd002e)) (q (w 0x1da442d82750169 0xa54023403382ee 0xec00d80331502 0xc00781bd006e) (w 0x642001c02300ba 0x3e2af8283006a 0xe07080830005 0xce06180ed014d))) (q (q (w 0xc000c0010111 0x27c40b40038106 0x1b2201bc8e7007a 0xdc3f7403b800a) (w 0x216201ec7d3006f 0x2ccc03c403f800e 0x33c1a240478706 0x1360ab80b701ea)) (q (w 0x132028cb7f0005 0xa026c0030292 0xb4128405f88e2 0x2fc149847505ea) (w 0x8ec03f40638006 0x90c12082dc80cf 0x5240ab804d068a 0x11dc02782f2809b)))) (q (q (q (w 0x139c001406d8006 0x1ce239800280df 0xa03ac4ed0005 0x1394001407988ea) (w 0x2061aa800280ff 0xa041c6870005 0x2fb40014087919e 0x23e17980028113)) (q (w 0xa04aca5d0005 0x3040014097908a 0x21604280028133 0xa04dc9250005) (w 0x184001409d8252 0xe00e800280c3 0x47a00ec0bd0075 0x3ac25a82170606))) (q (q (w 0x2143e9403b9626 0x8c0af803b013f 0x21c00b805d0132 0x28dc039403b80e2) (w 0x8ec4dc800c8143 0x26444883750702 0x12c0c4400d810e 0x2c6c06280fd02d2)) (q (w 0xaec4db80c901b2 0x1c7c3ce80b90fea 0x8ec4dc869a8097 0x2643d283750702) (w 0x88c17080a0814f 0x29c050c36b026a 0x18bc2fa800d0096 0x1bac37488e71252)))))))) (q (q (q (q (q (q (w 0x642b086e30dda 0x36043819d0266 0x1fa400886e50141 0x17400687930fb2) (w 0x1c401d8087033a 0xe0c1e7805a801b 0x1fc0f9858c8077 0x67c01d80eb011e)) (q (w 0x6641e48099042e 0x19440d880228077 0x214440782b10bb6 0x1b8c05280368097) (w 0x5c02584b50ac2 0x5e13e8007037a 0x20140488c750045 0xde0058891103e))) (q (q (w 0x2942b0803d0dc5 0x1c00b819d006e 0x64402e803b0332 0x12d40524017801a) (w 0x1f643f487d3006f 0x664003805d002e 0x23a006c08d001a 0x17c03c807f008e)) (q (w 0xee0a480178132 0x3ac405400d801a 0x26400c8831042e 0x343a988430faa) (w 0x209401b880a8033 0x17400c8007107e 0xec00687531086 0x8fc0358136801b)))) (q (q (q (w 0x26402f807500fe 0x36006801986c2 0xde03a807f026d 0x36006836d002d) (w 0x5e06f8415086d 0x40a01dc0930f25 0xbfa01ec1830412 0x85c05f823b0482)) (q (w 0x341e983750702 0x12ec2b140478132 0xc0f980231942 0x18c01d8cc900ba) (w 0x27a001c047001a 0xa2025c0231442 0x12a014c07500fe 0x3324001819d0122))) (q (q (w 0x3402380630076 0xf2406b400380ba 0x6b401e403b801a 0xcc4051807d003e) (w 0x17a00fc00d07aa 0x1c022801f0052 0x10c561401f801a 0x6ba01ec3a7021a)) (q (w 0x9c40f9802f1966 0x2fc03d803d00c2 0xec10c801f033a 0xf241ea8045000e) (w 0xe02e800d0006 0xf4c1c080bf00cd 0xc0a48099001a 0xee03f804e803f))))) (q (q (q (q (w 0xe0c59989b900f9 0x1d4036403d8132 0x23c05f80990062 0x18c01d8149007a) (w 0x1045104031801a 0xc401181d70d96 0x13410c819d0076 0x174006801f00c6)) (q (w 0x5c4015401f8006 0x354030801701be 0x34001801f07aa 0x5e04c80368007) (w 0x64001401f80be 0xc401d83388007 0x18c04680470432 0xe00c8003001a))) (q (q (w 0x34001836d126d 0x1d403b4003812e 0xabc292400d8132 0x1ba42ec85f515ea) (w 0x57c2b086e30dda 0x66001849d09ee 0x1ca015cacd0159 0x1c0054031811e)) (q (w 0xee0038890806f 0xc17d802b0901 0xc19880568057 0x10e04f8000807b) (w 0x9400e81bf102d 0x10c14382c9024e 0x207c40780990dc6 0x15840018001010e)))) (q (q (q (w 0x4043881f093a 0xb4c01440258006 0x1fbc32682e90542 0x120421286c303e6) (w 0x76441e82fb0056 0x6ac0df8187102e 0x49c407801d020e 0x94077823f0592)) (q (w 0x440f849d09ee 0x6040018071010e 0x7cc17440258002 0x4440740298132) (w 0xa401386d7028a 0xc000849d09ee 0x1e5c04880190302 0x440f80250296))) (q (q (w 0x174011808700e2 0x244252898a8023 0x6600182830016 0x57400c849d0bad) (w 0x21c011805d0022 0x6001800100e2 0x75c09e80550129 0x2645718081013e)) (q (w 0x440f80151042 0x4600a88210302 0x49c00e8107065d 0x27c41040198592) (w 0x8fc176401d802a 0x9604c801d027a 0x1b8c262830b05c9 0x31c3f78003028a)))))) (q (q (q (q (q (w 0x1c6440588171176 0x1abc45f86ed0bb2 0x15840af81b30dd6 0xc00a8821093a) (w 0xe401980f6804f 0xe04182880f13ea 0x17400e813d004e 0x8c0af80250f2e)) (q (w 0x1abc37685d90002 0x4424e85610dd6 0xc3a880151042 0x7600a88210302) (w 0x1fc09e803d0011 0x544108029013e 0x3404c80110a32 0x60400e800112e6))) (q (q (w 0x3342004c0151042 0x3bc000813d0032 0x54410814b0ea2 0x54c04040098012) (w 0x4665f8002801b 0xc200ac31d0005 0x1440a9806f185e 0x17400880150016)) (q (w 0x2e01180090002 0x1d9c02881fb0019 0x1d5c2518a21044e 0x24011805d0002) (w 0x1a2005c0030016 0x176431782cb0546 0x4600180eb11aa 0x56001849d1625)))) (q (q (q (w 0x660018007025d 0xb8c0b1816105e1 0x30c0c9819b04de 0x8409683370272) (w 0x1bdc18980ad076a 0x4433b86970d86 0xec17d8019027a 0xc1401f815b0072)) (q (w 0x5401b84a5043e 0x574075800b0002 0xc004802300ba 0x4400581988023) (w 0x3c004400b812e 0x642005c00b0002 0x2c004827f00a6 0x25b409f8540801f))) (q (q (w 0x1dfc32c8bc31126 0x6f40bb80990036 0x3c075838f0002 0x216c004805d0046) (w 0x4a008c0030016 0x25a43f5813d170a 0x40a9800d023e 0x5ac075805d0016)) (q (w 0x3600180990012 0x4e15f81c30b8d 0x195c50e86490bea 0x34457877f0caa) (w 0x216c008802f043e 0x1740058009001e 0x26c2b7400d8006 0x3e0008a81052a))))) (q (q (q (q (w 0x47c4b489550fd1 0xbc024805d0012 0x1f62008c003001e 0x17400489550466) (w 0x4c007802f0006 0x195c50e86490bea 0x5ac00889230caa 0x12402e80410046)) (q (w 0x3ac007802f04fe 0x3e001800d0012 0x26e448580170139 0x2a0400780050132) (w 0x240758001001a 0xbc0bc874e800b 0xd4041874d001b 0x1740048001029a))) (q (q (w 0x14001800b0ed2 0x23c40068310800b 0x2a0402e814d006a 0x140d180010ed2) (w 0x1600180090016 0x4f409f80650fd5 0x47c0448227007a 0x1c01182e9115e)) (q (w 0x24000809901aa 0x140cc805d0016 0x6002800100b2 0x1400081a30331) (w 0xb403c40018012 0x417a829304a2 0x1e63b8000800b 0x22a004c22f0001)))) (q (q (w 0x2e00080bf010a 0x405f8005005d 0x12941408ca0800b 0x174011800b000a) (w 0x2407f40058006 0x2e0008005017e 0x2c00380e30fd5 0x174002882102ca)) (q (w 0xc00480bf0046 0x2dd400f40038002 0x2fc03d83c901f2 0x25c000800307aa) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h64 h66 h82 h90 h94 h100 h113 h116 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4059 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1148 7),(R u101 Z2317 101),Z3433⟩,⟨⟨(R u7 Z343 7),Z4134,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1412,(R (R Z2615 u49 49) u59 59),Z3690⟩,⟨Z584,Z1791,Z2824,Z3886⟩,⟨(R (R Z833 u25 25) u49 49),(R u121 Z2093 121),(R u126 (R u94 Z3193 94) 126),(R Z3971 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4076 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,(R u126 Z2372 126),Z3505⟩,⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2654,Z3754⟩,⟨Z653,(R u101 Z1889 101),(R Z2881 u64 64),(R Z3916 u100 100)⟩,⟨Z930,Z2158,Z3258,Z3989⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4096,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u121 (R u90 Z1270 90) 121),Z2430,Z3577⟩,⟨(R (R Z488 u66 66) u78 78),Z1597,(R u37 Z2710 37),Z3791⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3934⟩,⟨Z977,Z2205,(R Z3315 u96 96),(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1373,Z2484,Z3633⟩,⟨Z538,Z1712,Z2780,Z3854⟩,⟨Z772,Z2011,(R (R (R Z3077 u44 44) u59 59) u64 64),Z3953⟩,⟨Z1034,Z2268,Z3353,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4064 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1165 71),Z2333,Z3439⟩,⟨⟨(R u71 Z367 71),Z4139,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1423 90),(R (R Z2641 u113 113) u116 116),Z3710⟩,⟨Z594,Z1824,Z2837,(R Z3898 u78 78)⟩,⟨Z865,(R u121 Z2106 121),(R u126 (R u94 Z3200 94) 126),(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1198,Z2385,Z3510⟩,⟨⟨Z440,Z4158,Z440,Z440⟩,Z1556,Z2658,Z3759⟩,⟨(R Z675 u30 30),(R u101 Z1895 101),Z2888,Z3921⟩,⟨Z943,(R Z2167 u122 122),Z3262,Z3993⟩⟩,⟨⟨⟨Z261,Z4102,Z261,Z261⟩,(R u94 (R u90 Z1315 90) 94),(R (R Z2456 u44 44) u64 64),Z3591⟩,⟨Z499,Z1612,(R u101 Z2740 101),Z3806⟩,⟨(R u71 Z746 71),(R u101 Z1939 101),(R u121 Z3026 121),Z3940⟩,⟨Z994,Z2220,Z3322,(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4119,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1390,Z2541,Z3645⟩,⟨Z545,Z1728,Z2791,Z3862⟩,⟨Z776,Z2026,(R (R Z3099 u116 116) u122 122),Z3957⟩,⟨(R Z1049 u5 5),(R Z2274 u100 100),Z3382,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4068 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1174 71),Z2347,Z3452⟩,⟨⟨Z386,Z4143,Z386,Z386⟩,Z1430,(R Z2645 u116 116),Z3719⟩,⟨Z599,(R Z1842 u44 44),Z2853,Z3905⟩,⟨Z880,Z2135,Z3231,(R Z3980 u86 86)⟩⟩,⟨⟨⟨Z157,Z4087,Z157,Z157⟩,Z1202,Z2404,Z3517⟩,⟨⟨Z453,Z4164,Z453,Z453⟩,Z1560,Z2662,Z3763⟩,⟨(R u7 Z710 7),(R u101 Z1901 101),(R Z2910 u116 116),Z3925⟩,⟨Z952,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u126 Z3293 126),Z3998⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4106 u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z2461 u44 44) u64 64),Z3614⟩,⟨Z512,(R (R Z1630 u30 30) u64 64),Z2754,Z3823⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121),(R Z3945 u96 96)⟩,⟨(R (R Z1019 u82 82) u116 116),Z2252,Z3330,(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4124,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1394,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3654⟩,⟨(R Z568 u44 44),Z1735,Z2806,Z3868⟩,⟨Z791,Z2031,(R (R Z3104 u116 116) u122 122),(R Z3963 u78 78)⟩,⟨Z1092,(R u37 Z2291 37),Z3390,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4072 u96 96),Z61,Z61⟩,Z1186,(R u126 Z2361 126),Z3477⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4148,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1440,Z2650,Z3733⟩,⟨(R Z621 u5 5),(R u37 Z1876 37),Z2859,(R Z3909 u96 96)⟩,⟨Z922,Z2148,(R (R Z3236 u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨Z161,Z4091,Z161,Z161⟩,(R (R Z1230 u86 86) u96 96),Z2414,Z3540⟩,⟨(R u90 Z469 90),Z1565,Z2666,Z3783⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),(R u121 Z2938 121),Z3930⟩,⟨Z966,Z2198,(R u126 Z3301 126),(R Z4004 u86 86)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4110 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1364 u25 25) u59 59),Z2472,Z3618⟩,⟨Z523,(R u37 (R u1 Z1672 1) 37),Z2769,Z3829⟩,⟨Z764,(R u101 (R u71 Z1988 71) 101),(R u121 Z3040 121),Z3949⟩,⟨Z1023,Z2259,Z3339,(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4130,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1402,Z2594,Z3663⟩,⟨(R Z572 u44 44),Z1765,Z2813,Z3882⟩,⟨(R (R Z810 u78 78) u96 96),Z2051,(R u121 Z3142 121),(R Z3967 u78 78)⟩,⟨(R u7 Z1135 7),(R u101 Z2310 101),Z3424,(R Z4055 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1151,Z2325,Z3434⟩,⟨⟨Z360,Z4135,Z360,Z360⟩,Z1413,(R (R Z2616 u49 49) u59 59),Z3691⟩,⟨Z586,(R Z1813 u100 100),Z2829,Z3895⟩,⟨(R u65 Z849 65),(R u121 Z2096 121),(R u126 (R u94 Z3194 94) 126),(R Z3972 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4078 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1195,(R Z2377 u78 78),Z3506⟩,⟨⟨(R u65 Z428 65),Z4154,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1553,Z2655,Z3755⟩,⟨Z656,(R u101 Z1890 101),Z2882,Z3918⟩,⟨Z932,Z2161,Z3259,Z3990⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4097,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u121 (R u90 Z1271 90) 121),Z2432,Z3578⟩,⟨Z493,Z1598,(R u37 Z2716 37),Z3792⟩,⟨(R u71 Z740 71),(R u101 Z1934 101),(R u58 (R u57 Z2948 57) 58),Z3937⟩,⟨Z980,Z2217,Z3317,(R Z4009 u86 86)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1379,Z2485,Z3635⟩,⟨Z540,Z1724,(R u126 Z2781 126),Z3858⟩,⟨Z773,Z2022,Z3085,Z3954⟩,⟨Z1036,(R Z2270 u100 100),Z3359,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4065 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1167 71),Z2340,Z3445⟩,⟨⟨(R u71 Z368 71),Z4140,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1424 90),(R (R Z2642 u113 113) u116 116),Z3712⟩,⟨Z595,Z1830,Z2841,Z3899⟩,⟨Z868,(R u121 Z2109 121),(R u126 (R u94 Z3204 94) 126),(R Z3976 u78 78)⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,Z1199,Z2388,Z3512⟩,⟨⟨Z441,Z4159,Z441,Z441⟩,Z1557,Z2659,Z3760⟩,⟨(R Z678 u30 30),(R u101 Z1896 101),(R Z2906 u116 116),Z3922⟩,⟨Z945,(R Z2168 u122 122),Z3263,Z3994⟩⟩,⟨⟨⟨Z263,(R Z4103 u100 100),Z263,Z263⟩,(R u90 Z1317 90),(R Z2457 u44 44),Z3593⟩,⟨Z500,(R Z1627 u30 30),(R u101 Z2742 101),Z3808⟩,⟨(R u71 Z748 71),(R u101 Z1940 101),(R u121 Z3027 121),(R Z3941 u86 86)⟩,⟨Z995,Z2221,Z3325,(R Z4013 u86 86)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4120,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1391,Z2560,Z3647⟩,⟨Z546,Z1730,(R u126 Z2793 126),Z3863⟩,⟨Z777,Z2028,(R (R Z3100 u116 116) u122 122),Z3959⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R Z2275 u100 100),Z3384,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4069 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1175 71),(R Z2354 u62 62),Z3458⟩,⟨⟨Z387,Z4144,Z387,Z387⟩,(R u90 Z1434 90),(R Z2646 u113 113),Z3721⟩,⟨Z602,(R Z1843 u44 44),Z2855,Z3906⟩,⟨Z917,(R (R Z2139 u41 41) u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3982⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,Z1215,Z2408,Z3519⟩,⟨⟨Z455,Z4166,Z455,Z455⟩,Z1562,Z2663,Z3764⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),(R Z2911 u116 116),Z3926⟩,⟨Z958,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3295,(R Z4000 u86 86)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4107 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1341,Z2462,Z3615⟩,⟨Z514,(R Z1631 u64 64),Z2757,Z3825⟩,⟨Z759,(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121),Z3946⟩,⟨(R (R Z1020 u82 82) u116 116),Z2253,Z3333,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4125,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1399,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3656⟩,⟨(R Z569 u44 44),Z1755,Z2807,Z3875⟩,⟨Z802,Z2033,(R u126 (R u121 Z3132 121) 126),(R (R Z3964 u78 78) u93 93)⟩,⟨(R Z1097 u30 30),(R (R Z2299 u41 41) u61 61),Z3397,(R Z4052 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4073 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1187,Z2366,Z3500⟩,⟨⟨(R u65 Z415 65),Z4149,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1445 u96 96),Z2651,Z3743⟩,⟨Z638,(R u37 Z1879 37),Z2862,(R Z3910 u96 96)⟩,⟨Z924,Z2150,Z3246,Z3986⟩⟩,⟨⟨⟨Z163,Z4092,Z163,Z163⟩,(R (R Z1232 u86 86) u96 96),Z2418,Z3572⟩,⟨Z470,Z1566,Z2667,Z3784⟩,⟨Z728,(R u37 Z1910 37),(R u121 Z2940 121),Z3931⟩,⟨Z969,Z2201,(R u126 Z3302 126),(R (R Z4005 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4111 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1365 u25 25) u59 59),Z2474,Z3619⟩,⟨Z525,(R u101 (R u65 Z1692 65) 101),Z2772,Z3830⟩,⟨Z768,(R u101 (R u71 Z1997 71) 101),(R u121 Z3041 121),Z3950⟩,⟨Z1025,Z2261,Z3341,Z4039⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4131,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1403,Z2601,Z3665⟩,⟨Z573,Z1773,Z2815,Z3883⟩,⟨Z811,Z2057,(R u121 Z3143 121),(R (R Z3968 u78 78) u100 100)⟩,⟨(R u7 Z1139 7),(R u101 Z2311 101),Z3425,(R Z4056 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4061 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1158 71),Z2329,Z3436⟩,⟨⟨(R u71 Z365 71),Z4136,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1414,(R (R Z2618 u49 49) u59 59),Z3696⟩,⟨Z588,(R Z1814 u100 100),Z2833,Z3896⟩,⟨(R u65 Z851 65),(R u121 Z2100 121),(R u126 Z3198 126),(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4079 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1196,Z2382,Z3508⟩,⟨⟨(R u65 Z430 65),Z4155,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1554,Z2656,Z3756⟩,⟨Z659,(R u101 Z1891 101),(R Z2884 u64 64),Z3919⟩,⟨Z935,(R Z2164 u122 122),Z3260,Z3991⟩⟩,⟨⟨⟨Z258,Z4098,Z258,Z258⟩,(R u121 Z1276 121),Z2434,Z3579⟩,⟨Z496,(R (R Z1600 u93 93) u96 96),(R (R Z2722 u49 49) u61 61),Z3793⟩,⟨(R u71 Z742 71),(R u101 Z1936 101),(R u58 (R u57 Z2949 57) 58),Z3938⟩,⟨Z991,Z2218,Z3319,(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4117,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1388,Z2486,Z3642⟩,⟨Z541,Z1726,(R u126 Z2784 126),Z3860⟩,⟨Z774,Z2023,Z3088,Z3955⟩,⟨(R Z1044 u5 5),(R Z2271 u100 100),Z3372,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4066 u96 96),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1169 71),Z2342,Z3446⟩,⟨⟨(R u71 Z369 71),Z4141,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1428,(R (R Z2643 u113 113) u116 116),Z3715⟩,⟨Z596,Z1831,Z2843,Z3900⟩,⟨Z876,Z2112,(R u126 (R Z3205 u122 122) 126),(R Z3977 u78 78)⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,Z1200,Z2389,Z3514⟩,⟨⟨Z444,Z4161,Z444,Z444⟩,Z1558,Z2660,Z3761⟩,⟨Z705,(R u101 Z1898 101),(R Z2907 u116 116),Z3923⟩,⟨Z947,(R Z2169 u122 122),(R u126 Z3291 126),Z3995⟩⟩,⟨⟨⟨Z264,(R Z4104 u100 100),Z264,Z264⟩,(R u94 (R u90 Z1320 90) 94),(R (R Z2458 u44 44) u64 64),Z3596⟩,⟨Z503,(R (R Z1628 u30 30) u64 64),(R Z2748 u113 113),Z3811⟩,⟨(R u71 Z749 71),Z1957,(R u121 Z3028 121),Z3943⟩,⟨Z996,Z2222,Z3328,(R Z4014 u86 86)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4121,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1392,(R Z2564 u49 49),Z3651⟩,⟨Z547,Z1733,(R u126 Z2796 126),Z3864⟩,⟨Z778,Z2029,(R Z3101 u122 122),(R Z3960 u78 78)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2276,Z3385,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4070 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1182,Z2356,Z3467⟩,⟨⟨(R u1 Z392 1),Z4146,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u90 Z1435 90),Z2648,Z3722⟩,⟨Z605,(R Z1844 u44 44),Z2856,(R Z3907 u93 93)⟩,⟨Z919,Z2145,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z3983 u93 93)⟩⟩,⟨⟨⟨Z159,Z4089,Z159,Z159⟩,Z1227,Z2409,Z3528⟩,⟨Z458,Z1563,Z2664,Z3776⟩,⟨(R u7 Z720 7),Z1905,(R u121 Z2935 121),Z3927⟩,⟨Z961,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3296,(R (R Z4001 u86 86) u93 93)⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),(R Z4108 u100 100),(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86),(R (R (R (R Z294 u66 66) u69 69) u78 78) u86 86)⟩,Z1349,Z2463,Z3616⟩,⟨Z519,(R (R Z1632 u30 30) u64 64),Z2765,Z3826⟩,⟨Z761,(R u37 (R u7 Z1973 7) 37),(R u121 Z3038 121),Z3947⟩,⟨(R Z1021 u116 116),Z2255,Z3334,Z4036⟩⟩,⟨⟨⟨Z334,Z4126,Z334,Z334⟩,Z1400,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3658⟩,⟨(R Z570 u44 44),(R (R Z1760 u66 66) u100 100),Z2808,Z3880⟩,⟨(R (R Z805 u78 78) u96 96),Z2034,(R u126 (R u121 Z3136 121) 126),(R (R Z3965 u78 78) u96 96)⟩,⟨(R Z1098 u30 30),(R u101 Z2304 101),Z3403,(R (R Z4053 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4074 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,(R u126 Z2367 126),Z3501⟩,⟨⟨(R u65 Z418 65),Z4150,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2652,Z3752⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R u37 Z1880 37),Z2871,Z3914⟩,⟨Z926,Z2152,Z3255,(R Z3987 u100 100)⟩⟩,⟨⟨⟨Z164,Z4094,Z164,Z164⟩,(R (R Z1234 u86 86) u96 96),Z2420,Z3574⟩,⟨(R u90 Z476 90),Z1568,Z2670,Z3787⟩,⟨(R u71 Z733 71),(R u37 Z1912 37),(R u121 Z2941 121),Z3932⟩,⟨Z970,Z2202,(R u126 Z3304 126),(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4113 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1366 u59 59),Z2479,Z3620⟩,⟨Z529,(R u101 (R u65 Z1698 65) 101),(R Z2775 u62 62),Z3831⟩,⟨Z770,(R u101 (R u71 Z1999 71) 101),Z3050,Z3951⟩,⟨Z1028,Z2262,Z3351,Z4040⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4132,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1404,Z2604,Z3670⟩,⟨Z576,Z1787,Z2817,Z3884⟩,⟨(R u1 Z814 1),(R Z2059 u100 100),(R u126 Z3186 126),(R Z3969 u78 78)⟩,⟨(R u7 Z1141 7),(R u101 Z2313 101),Z3427,(R Z4057 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4062 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1163 71),Z2330,Z3437⟩,⟨⟨(R u71 Z366 71),Z4137,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1422 90),(R Z2619 u59 59),Z3708⟩,⟨Z591,Z1817,Z2834,(R Z3897 u78 78)⟩,⟨(R (R Z859 u82 82) u113 113),(R u121 Z2102 121),(R u126 (R u94 Z3199 94) 126),(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4080 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1197,Z2383,Z3509⟩,⟨⟨Z436,Z4157,Z436,Z436⟩,Z1555,Z2657,Z3758⟩,⟨Z670,(R u101 Z1892 101),(R Z2885 u64 64),Z3920⟩,⟨Z940,(R Z2166 u122 122),Z3261,Z3992⟩⟩,⟨⟨⟨Z260,Z4101,Z260,Z260⟩,(R u121 Z1277 121),Z2435,Z3589⟩,⟨Z497,(R (R Z1603 u93 93) u96 96),(R u101 Z2729 101),Z3805⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),(R u58 (R u57 Z2954 57) 58),(R Z3939 u78 78)⟩,⟨Z992,Z2219,Z3321,(R Z4011 u86 86)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4118,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1389,Z2487,Z3644⟩,⟨Z544,Z1727,(R u126 Z2790 126),Z3861⟩,⟨Z775,Z2025,Z3097,Z3956⟩,⟨(R Z1046 u5 5),(R Z2273 u100 100),Z3373,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4067 u96 96) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1172 71),Z2344,Z3449⟩,⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1429,(R (R Z2644 u113 113) u116 116),Z3716⟩,⟨Z598,(R Z1839 u44 44),Z2847,(R Z3902 u86 86)⟩,⟨Z877,Z2117,Z3211,(R Z3979 u78 78)⟩⟩,⟨⟨⟨Z156,Z4086,Z156,Z156⟩,Z1201,Z2392,Z3515⟩,⟨⟨Z451,Z4162,Z451,Z451⟩,Z1559,Z2661,Z3762⟩,⟨(R u7 Z707 7),(R u101 Z1899 101),Z2909,Z3924⟩,⟨Z948,Z2170,(R u126 Z3292 126),Z3996⟩⟩,⟨⟨⟨Z267,(R Z4105 u100 100),Z267,Z267⟩,(R u94 (R u90 Z1326 90) 94),(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨Z509,(R (R Z1629 u30 30) u64 64),Z2753,Z3820⟩,⟨(R u71 Z751 71),Z1958,(R u121 Z3029 121),(R Z3944 u93 93)⟩,⟨(R (R Z1018 u82 82) u116 116),Z2250,Z3329,(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4123,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1393,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3652⟩,⟨Z554,Z1734,(R Z2802 u86 86),Z3866⟩,⟨Z780,Z2030,(R (R Z3102 u116 116) u122 122),(R (R Z3961 u78 78) u86 86)⟩,⟨Z1079,(R u37 Z2278 37),Z3386,(R (R Z4050 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4071 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1184,(R u126 Z2358 126),Z3469⟩,⟨⟨(R u1 Z398 1),Z4147,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u90 Z1436 90),Z2649,Z3724⟩,⟨Z609,(R u37 Z1873 37),Z2858,(R Z3908 u93 93)⟩,⟨Z921,Z2147,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z3984 u96 96)⟩⟩,⟨⟨⟨Z160,Z4090,Z160,Z160⟩,(R (R Z1229 u86 86) u96 96),Z2411,Z3534⟩,⟨(R Z463 u26 26),Z1564,Z2665,Z3780⟩,⟨(R u7 Z722 7),(R u37 Z1906 37),(R u121 Z2937 121),Z3928⟩,⟨Z964,(R (R Z2195 u44 44) u59 59),Z3298,(R (R Z4002 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R Z4109 u100 100),(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86)⟩,(R (R Z1363 u25 25) u59 59),Z2465,Z3617⟩,⟨Z522,(R u37 (R u1 Z1666 1) 37),Z2766,Z3828⟩,⟨Z762,(R u37 (R u7 Z1974 7) 37),(R u121 Z3039 121),(R Z3948 u100 100)⟩,⟨(R (R Z1022 u82 82) u116 116),Z2256,Z3335,Z4037⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4127,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1401,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3660⟩,⟨(R Z571 u44 44),(R (R Z1761 u66 66) u100 100),Z2811,Z3881⟩,⟨(R (R Z807 u78 78) u96 96),Z2035,(R u126 (R u121 Z3137 121) 126),(R Z3966 u78 78)⟩,⟨(R Z1102 u30 30),(R u101 Z2307 101),Z3413,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4075 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1193,(R u126 Z2369 126),Z3503⟩,⟨⟨(R u65 Z421 65),Z4152,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2653,Z3753⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64),(R Z3915 u100 100)⟩,⟨Z928,Z2154,Z3257,Z3988⟩⟩,⟨⟨⟨Z184,Z4095,Z184,Z184⟩,(R u121 (R u90 Z1265 90) 121),Z2427,Z3575⟩,⟨(R u90 Z482 90),Z1569,Z2700,Z3789⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),(R u121 Z2944 121),Z3933⟩,⟨Z974,Z2203,Z3307,(R Z4007 u86 86)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4114,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1367 u25 25) u59 59),Z2482,Z3632⟩,⟨Z535,(R u101 (R u65 Z1703 65) 101),(R Z2779 u62 62),Z3832⟩,⟨Z771,(R u101 (R u71 Z2000 71) 101),Z3052,Z3952⟩,⟨Z1032,Z2265,Z3352,Z4041⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4133,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1411,Z2613,Z3689⟩,⟨Z581,Z1788,Z2821,Z3885⟩,⟨(R u1 Z823 1),(R Z2060 u100 100),(R u126 (R u94 Z3188 94) 126),(R Z3970 u78 78)⟩,⟨(R u7 Z1145 7),(R u101 Z2316 101),Z3432,(R Z4058 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
