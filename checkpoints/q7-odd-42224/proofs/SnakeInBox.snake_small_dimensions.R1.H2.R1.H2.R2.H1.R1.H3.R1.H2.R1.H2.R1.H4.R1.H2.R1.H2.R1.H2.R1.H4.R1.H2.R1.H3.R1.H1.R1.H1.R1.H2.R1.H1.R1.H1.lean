import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358969585) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 15302099044) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238511067168) (lf 107598678076771388835266596)) (node (node (lf 1302673) (lf 3359011) (lf 1302673) (lf 1302673)) (node (lf 6936768500368374268044) (lf 123157785346106) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1695949) (lf 7449976939)) (node (node (lf 2214797335) (lf 3490139) (lf 2214797335) (lf 2214797335)) (node (lf 3959873587) (lf 2031695) (lf 3959873587) (lf 3959873587)) (lf 14430150867) (lf 110621361574202983892762670)) (node (node (lf 123705863905425) (lf 11543830572) (lf 123705863905425) (lf 123705863905425)) (lf 103916399599773) (lf 139103053717709) (lf 2097401))) (node (node (node (lf 2483134469) (lf 9482770506747171700960) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 117659019165736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1614019) (lf 128108608643271)) (node (node (lf 11879456909) (lf 3375405) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 16644571200) (lf 11879702695) (lf 11879702695)) (lf 100344827939109294114897932) (lf 62129722712165)) (node (node (lf 120409073885339) (lf 3424615) (lf 120409073885339) (lf 120409073885339)) (node (lf 12617924772) (lf 126458199326806) (lf 12617924772) (lf 12617924772)) (lf 118211661586583) (lf 13577312605488510992432)) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 105784551419033653416149022) (lf 17114816731))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 116559775957036) (lf 32438747504683) (lf 32438747504683)) (lf 125907571875973) (lf 62129454227529)) (node (node (lf 14161240211) (lf 3326269) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 15435874371) (lf 35737416605737) (lf 35737416605737)) (lf 909391) (lf 139104396091627)) (node (node (lf 6375596059) (lf 3408241) (lf 6375596059) (lf 6375596059)) (node (lf 100617260679318) (lf 131956831289446) (lf 100617260679318) (lf 100617260679318)) (lf 6510157849) (lf 974965)) (node (node (lf 11342749859) (lf 92369177608216) (lf 11342749859) (lf 11342749859)) (lf 106115691405495) (lf 6510321745) (lf 139105067180221))) (node (node (node (lf 6198790635083801870468) (lf 3490065) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944579064422562) (lf 117659958689846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5436416071) (lf 128108608430249)) (node (node (lf 30238247673875) (lf 3342663) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766697) (lf 131954818023496) (lf 106114751766697) (lf 106114751766697)) (lf 132505178579145) (lf 9298240007368016167084)) (node (node (lf 53330676293663) (lf 3473789) (lf 53330676293663) (lf 53330676293663)) (lf 9224227824150620029098) (lf 68725987057755) (lf 2056371)) (node (node (lf 1368103) (lf 16644243480) (lf 1368103) (lf 1368103)) (lf 7084410014100092207262) (lf 6778806307) (lf 141304358985919)))) (node (node (node (node (lf 1204357) (lf 141304358904001) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 16912711804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744817) (lf 130307766132901)) (node (node (lf 1433735) (lf 3227943) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 16644522042) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1794255) (lf 7449960491)) (node (node (lf 10330428900450345598984) (lf 3277151) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840787) (lf 17046683727) (lf 3959840787) (lf 3959840787)) (lf 14430134419) (lf 132507192058031)) (node (node (lf 8265006124671624773776) (lf 12483354682) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16980123837) (lf 8265136760400524181660) (lf 8523849851))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678565896) (lf 131952670539816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1613893) (lf 1071984270166999238)) (node (node (lf 14026940553) (lf 3522861) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 13423370312) (lf 12819226795) (lf 12819226795)) (lf 14027432077) (lf 68726792478765)) (node (node (lf 981886983952621714) (lf 3342697) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307680279) (lf 139652339056726) (lf 34638307680279) (lf 34638307680279)) (lf 118211594469526) (lf 132507192107241)) (node (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956087) (lf 123710025195679) (lf 9372081034554964132026))) (node (node (node (lf 22541666164741) (lf 3211529) (lf 22541666164741) (lf 22541666164741)) (node (lf 10994736881380318601250) (lf 126455380754476) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 7822338331541218279556) (lf 13282160193960349040712)) (node (node (lf 14295474323) (lf 3350935) (lf 14295474323) (lf 14295474323)) (node (lf 62126769446957) (lf 2031683) (lf 62126769446957) (lf 62126769446957)) (lf 1958095) (lf 139104127639725)) (node (node (lf 10805829787) (lf 3539313) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558553) (lf 16644964464) (lf 35737953558553) (lf 35737953558553)) (lf 104576584825608357357961242) (lf 1007735)) (node (node (lf 15369281699) (lf 105563317338136) (lf 15369281699) (lf 15369281699)) (lf 106115691372719) (lf 141302345490653) (lf 1153060609606779068))) (node (node (node (lf 42334217674757) (lf 3227927) (lf 42334217674757) (lf 42334217674757)) (node (lf 59926403964965) (lf 131953610063926) (lf 59926403964965) (lf 59926403964965)) (lf 114912455614661) (lf 136904835899593)) (node (node (lf 84023517438318590189256710) (lf 3244363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 14227767375) (lf 132504104607917) (lf 132504104607917)) (lf 132505178579089) (lf 9298240007367613317292)) (node (node (lf 53330676293649) (lf 3383707) (lf 53330676293649) (lf 53330676293649)) (lf 9224227823600260169882) (lf 68725718556749) (lf 137454121795762)) (node (node (lf 56628003282983) (lf 11544002604) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 15504023779) (lf 140204578824383)))) (node (node (node (node (lf 1335431) (lf 141304224751809) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595480224) (lf 1062975421309026468)) (node (node (lf 927837191354318982) (lf 3375401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 109964048269376) (lf 4228259887) (lf 4228259887)) (lf 1925339) (lf 15906726059)) (node (node (lf 87971199107208) (lf 3514795) (lf 87971199107208) (lf 87971199107208)) (node (lf 1466515) (lf 125358553464916) (lf 1466515) (lf 1466515)) (lf 5704933445) (lf 8855513644349823500462)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 12684992669) (lf 9298167940976408625308) (lf 8523833451))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 100067101294636) (lf 97318121824393) (lf 97318121824393)) (lf 46734412128261) (lf 1071983720075411622)) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 14227767363) (lf 16040583343) (lf 16040583343)) (lf 15906611405) (lf 68727060930637)) (node (node (lf 14832345229) (lf 3162479) (lf 14832345229) (lf 14832345229)) (node (lf 93696104730989123407855654) (lf 16644833376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5839167561) (lf 132507057856689)) (node (node (lf 55528357404707) (lf 16107233392) (lf 55528357404707) (lf 55528357404707)) (lf 34638576148511) (lf 140202699612375) (lf 14020088513050675216444))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204227498147) (lf 139649520484396) (lf 129204227498147) (lf 129204227498147)) (lf 56630687899719) (lf 136904835916005)) (node (node (lf 1253509) (lf 3473729) (lf 1253509) (lf 1253509)) (node (lf 62125695639569) (lf 17047249022) (lf 62125695639569) (lf 62125695639569)) (lf 62127843418129) (lf 139104396091597)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 17047683198) (lf 1531963) (lf 1531963)) (lf 14832853147) (lf 1007715)) (node (node (lf 11342749829) (lf 10201194520) (lf 11342749829) (lf 11342749829)) (lf 140200686117023) (lf 1013431976714698912) (lf 69827243663455))) (node (node (node (lf 95118293049477) (lf 3424537) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 105565599039546) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044949476249747652) (lf 136905372803241)) (node (node (lf 100615985504407) (lf 3457357) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030800529) (lf 15033172047) (lf 132503030800529) (lf 132503030800529)) (lf 132506252353681) (lf 69826572574823)) (node (node (lf 106113677910169) (lf 3539327) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 123709890977949) (lf 8523800679)) (node (node (lf 88858040197222780681601030) (lf 1278019) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356228129) (lf 15504007331) (lf 1153061709118554302)))) (node (node (node (node (lf 873787397950718084) (lf 141303956250849) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786647049) (lf 109962437656616) (lf 26940786647049) (lf 26940786647049)) (lf 565315) (lf 108203214782563847118798886)) (node (node (lf 5436088337) (lf 3522857) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (lf 5436448781) (lf 15772442795)) (node (node (lf 1270046982769172498) (lf 3457381) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12550824099) (lf 138552693194836) (lf 12550824099) (lf 12550824099)) (lf 14832804037) (lf 62129856946281)) (node (node (lf 87650737709102135901454371) (lf 1695879) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401632412) (lf 69825498701911) (lf 16980599019))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 1044928033423917192) (lf 13087637548) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 125907840344261) (lf 57731273498665)) (node (node (lf 1237139) (lf 3326265) (lf 1237139) (lf 1237139)) (node (lf 62125695688749) (lf 15033172035) (lf 62125695688749) (lf 62125695688749)) (lf 1695823) (lf 59930162339885)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (node (lf 100617327796375) (lf 131956697071716) (lf 100617327796375) (lf 100617327796375)) (lf 5839069209) (lf 8892402629997261095088)) (node (node (lf 55528357404677) (lf 16912539772) (lf 55528357404677) (lf 55528357404677)) (lf 69823216672815) (lf 6510338141) (lf 141304224768237))) (node (node (node (lf 92919001391241) (lf 3260687) (lf 92919001391241) (lf 92919001391241)) (node (lf 129205167022243) (lf 13087719478) (lf 129205167022243) (lf 129205167022243)) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 1745053) (lf 3178821) (lf 1745053) (lf 1745053)) (node (lf 106114751783085) (lf 117661166649416) (lf 106114751783085) (lf 106114751783085)) (lf 101553901350691461298487368) (lf 139104127590573)) (node (node (lf 14966579351) (lf 3375485) (lf 14966579351) (lf 14966579351)) (lf 94905178124557991190806554) (lf 14698569883) (lf 811059)) (node (node (lf 15369347237) (lf 123155503644696) (lf 15369347237) (lf 15369347237)) (lf 140200551866543) (lf 1153045214430625952) (lf 14093884496544902398014))) (node (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (node (lf 90673421238059478307602444) (lf 12482895930) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1044949476249747592) (lf 9150666052579048063144)) (node (node (lf 118209782210711) (lf 3342673) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497320592) (lf 15435874383) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1728595) (lf 69826438291503)) (node (node (lf 106113677893777) (lf 1278087) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187741) (lf 123709890928797) (lf 7986798647)) (node (node (lf 127004935774371) (lf 1695900) (lf 127004935774371) (lf 127004935774371)) (lf 96716463925156082222497824) (lf 107598678076773038304280644) (lf 141304359002361))))) (node (node (node (node (node (lf 286725) (lf 141304358969569) (lf 286725) (lf 286725)) (node (lf 127005875298467) (lf 15436316774) (lf 127005875298467) (lf 127005875298467)) (lf 11806208974138999439392) (lf 107598678076773038304034852)) (node (node (lf 1433745) (lf 3309861) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 125356808634426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1679555) (lf 7315742819)) (node (node (lf 1677910025) (lf 3244381) (lf 1677910025) (lf 1677910025)) (node (lf 3691405347) (lf 2031823) (lf 3691405347) (lf 3691405347)) (lf 14698586323) (lf 132507192090855)) (node (node (lf 123708011454617) (lf 12214255623) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 139103053717661) (lf 2040040))) (node (node (node (lf 4630618117) (lf 9482770506746634698944) (lf 4630618117) (lf 4630618117)) (node (lf 89464347790445215167578120) (lf 123156577386536) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630403) (lf 128108608643239)) (node (node (lf 14026940557) (lf 3391789) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 138551351017536) (lf 12819243183) (lf 12819243183)) (lf 14027432133) (lf 68727060930667)) (node (node (lf 120409073868947) (lf 3457383) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (lf 122609976533143) (lf 13577312605488510795824)) (node (node (lf 12013854883) (lf 15033171975) (lf 12013854883) (lf 12013854883)) (lf 69823350956091) (lf 105785658228184424395685918) (lf 17114816699))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 117659287601196) (lf 32438613270563) (lf 32438613270563)) (lf 125908377247941) (lf 62129454227497)) (node (node (lf 1253523) (lf 3244351) (lf 1253523) (lf 1253523)) (node (lf 26941055115281) (lf 15436636262) (lf 26941055115281) (lf 26941055115281)) (lf 1712335) (lf 132507057873069)) (node (node (lf 4228112407) (lf 3441009) (lf 4228112407) (lf 4228112407)) (node (lf 104465886920854) (lf 16644882534) (lf 104465886920854) (lf 104465886920854)) (lf 1794139) (lf 1007733)) (node (node (lf 125905424130211) (lf 94568200896536) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 53332555735073) (lf 141304224653533))) (node (node (node (lf 7379382255801213173892) (lf 3358995) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 44535120453641) (lf 136905372803301)) (node (node (lf 30238650343447) (lf 3424585) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318390276241) (lf 16644636744) (lf 97318390276241) (lf 97318390276241)) (lf 114912724066449) (lf 8855504637150434525356)) (node (node (lf 35736342700049) (lf 3506557) (lf 35736342700049) (lf 35736342700049)) (lf 9224227824150620029082) (lf 68725718605909) (lf 1859795)) (node (node (lf 30239321546787) (lf 138548666662936) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751483038) (lf 7181492323) (lf 141304358887647)))) (node (node (node (node (lf 1335429) (lf 141304358772929) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447494) (lf 17046929534) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 869299194305052832) (lf 1062977070778040516)) (node (node (lf 1433759) (lf 3260711) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 138550948364346) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1925327) (lf 109412288176133265261609002)) (node (node (lf 10805780631) (lf 3318163) (lf 10805780631) (lf 10805780631)) (node (lf 1499315) (lf 17047347326) (lf 1499315) (lf 1499315)) (lf 8043744303020015894674) (lf 140203907735727)) (node (node (lf 8265006124671624741008) (lf 12886007872) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557073053) (lf 9298167940976811344028) (lf 8389615723))) (node (node (node (lf 13221568645) (lf 3195139) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 16644374568) (lf 97318121824421) (lf 97318121824421)) (lf 55530505183301) (lf 1071984270166999206)) (node (node (lf 11879587985) (lf 3178801) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1695811) (lf 16040452267) (lf 16040452267)) (lf 14832738501) (lf 68727060930661)) (node (node (lf 10805813403) (lf 3359083) (lf 10805813403) (lf 10805813403)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (lf 122060220711062) (lf 141303419363565)) (node (node (lf 1351717) (lf 15435874311) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 140202833862871) (lf 2072701))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218878664867) (lf 131952938975276) (lf 96218878664867) (lf 96218878664867)) (lf 8412634141899923931268) (lf 13282160193960348811304)) (node (node (lf 1745043) (lf 3375425) (lf 1745043) (lf 1745043)) (node (lf 62125695672337) (lf 2031811) (lf 62125695672337) (lf 62125695672337)) (lf 1712209) (lf 139104396091621)) (node (node (lf 10805829783) (lf 3359091) (lf 10805829783) (lf 10805829783)) (node (lf 31339772715033) (lf 138554572243056) (lf 31339772715033) (lf 31339772715033)) (lf 14967087323) (lf 974947)) (node (node (lf 11611218085) (lf 10201096216) (lf 11611218085) (lf 11611218085)) (lf 106115691372703) (lf 141302345490641) (lf 1139548160517701820))) (node (node (node (lf 1207006482650996740) (lf 3277079) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 33538393350181) (lf 16644489270) (lf 33538393350181) (lf 33538393350181)) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 84023517546408279781031942) (lf 3260747) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 14228774996) (lf 132503030833297) (lf 132503030833297)) (lf 132506252353737) (lf 1957999)) (node (node (lf 10625756950164884619280) (lf 3408255) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1548349) (lf 12839366271999406669900) (lf 8389566565)) (node (node (lf 56628540153895) (lf 12215091254) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260921) (lf 15772459235) (lf 140204578693311)))) (node (node (node (node (lf 1335443) (lf 141304224686305) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 105564391079976) (lf 26940786663433) (lf 26940786663433)) (lf 1153027620231053472) (lf 1062977070777794724)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 12885549120) (lf 3154468903) (lf 3154468903)) (lf 1053962173398220994) (lf 16040943843)) (node (node (lf 1269787) (lf 3375461) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 126458065109076) (lf 12550856883) (lf 12550856883)) (lf 6241820741) (lf 9372026984762365821102)) (node (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 16980091053) (lf 1826911) (lf 8523833435))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 128104447402121) (lf 102266124582956) (lf 128104447402121) (lf 128104447402121)) (lf 55531042021381) (lf 1908841)) (node (node (lf 1812127763) (lf 3473719) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 14228676692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738445) (lf 68727060930605)) (node (node (lf 14832607389) (lf 3211631) (lf 14832607389) (lf 14832607389)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5839167513) (lf 132507057660081)) (node (node (lf 24741763391493) (lf 2031623) (lf 24741763391493) (lf 24741763391493)) (lf 69823216705591) (lf 8265145767599913156766) (lf 14020088513050138345532))) (node (node (node (lf 92918464454789) (lf 3162383) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 102266795671606) (lf 129205167038635) (lf 129205167038635)) (lf 98530627489893313900199942) (lf 128108608659657)) (node (node (lf 14295441541) (lf 3506497) (lf 14295441541) (lf 14295441541)) (node (lf 62126769446929) (lf 13422420040) (lf 62126769446929) (lf 62126769446929)) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550665770) (lf 139654889193596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967070931) (lf 1007699)) (node (node (lf 15369314469) (lf 13892780056) (lf 15369314469) (lf 15369314469)) (lf 105015911309487) (lf 1153045214564941984) (lf 69826975227967))) (node (node (node (lf 112711552966797) (lf 3473689) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421184014633310388236) (lf 12482797626) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 936859236700815496) (lf 132506789159081)) (node (node (lf 118209782161559) (lf 3490125) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607889) (lf 15034081376) (lf 132504104607889) (lf 132504104607889)) (lf 8855446076609906966728) (lf 62129856897071)) (node (node (lf 123705863954585) (lf 10200743943) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 139103053766869) (lf 8523800663)) (node (node (lf 88859811084653856798556166) (lf 1597596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356162593) (lf 15772442787) (lf 1153061709118423230)))) (node (node (node (node (lf 1089541) (lf 141303956250817) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 11274936360) (lf 57727649128485) (lf 57727649128485)) (lf 581699) (lf 108203214755541699262988326)) (node (node (lf 82209907429036952849055752) (lf 3195179) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 16846250155)) (node (node (lf 1270064574955216914) (lf 3539301) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 12550824083) (lf 139652204838996) (lf 12550824083) (lf 12550824083)) (lf 120960574963908) (lf 62129856716849)) (node (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 69825498701855) (lf 16980599003))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 1044931881915957384) (lf 109962706092076) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 112713432342661) (lf 62129454243913)) (node (node (lf 1269907) (lf 3359035) (lf 1269907) (lf 1269907)) (node (lf 35737416622121) (lf 15033983072) (lf 35737416622121) (lf 35737416622121)) (lf 663631) (lf 68726792233005)) (node (node (lf 4228128799) (lf 3309935) (lf 4228128799) (lf 4228128799)) (node (lf 105015642742935) (lf 16644866148) (lf 105015642742935) (lf 105015642742935)) (lf 6510256201) (lf 9445818464107209818288)) (node (node (lf 10773096719422698307588) (lf 17046683655) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823216672799) (lf 6510338129) (lf 141304224768221))) (node (node (node (lf 110511187435657) (lf 3293455) (lf 110511187435657) (lf 110511187435657)) (node (lf 837765199746654370) (lf 109963377180726) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486430125394151096454) (lf 132506789404841)) (node (node (lf 1745029) (lf 3227973) (lf 1745029) (lf 1745029)) (node (lf 106114751783081) (lf 123158724870216) (lf 106114751783081) (lf 106114751783081)) (lf 101553310987325458780586000) (lf 130307497500845)) (node (node (lf 14966841503) (lf 3391869) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 16846119067) (lf 111830139851395718072385586)) (node (node (lf 125905692565637) (lf 125354526933016) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866527) (lf 1859683) (lf 14093884496544365527102))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 13893058618) (lf 97318390292645) (lf 97318390292645)) (lf 1044949476249731208) (lf 8855486620552901755048)) (node (node (lf 6715326495144419672198) (lf 3391829) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497287824) (lf 15436734566) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 123705863938193) (lf 11274616839) (lf 123705863938193) (lf 123705863938193)) (lf 12685107373) (lf 139103322218701) (lf 7986667575)) (node (node (lf 100617059377319) (lf 14228357204) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568176) (lf 107598678076773038304280612) (lf 141304359002353))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304358969537) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 16107405424) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421873) (lf 130307766132963)) (node (node (lf 1695889) (lf 3162407) (lf 1695889) (lf 1695889)) (node (lf 8707655931444491223180) (lf 126456320278586) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1794253) (lf 7315742763)) (node (node (lf 2214797321) (lf 3277149) (lf 2214797321) (lf 2214797321)) (node (lf 3691405331) (lf 16912449615) (lf 3691405331) (lf 3691405331)) (lf 14295916691) (lf 140203907735787)) (node (node (lf 123708011454609) (lf 12214919222) (lf 123708011454609) (lf 123708011454609)) (lf 12953559213) (lf 139103053652125) (lf 17181909224))) (node (node (node (lf 4630814725) (lf 9482770504547611443392) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 125355600674856) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1728707) (lf 131407277777095)) (node (node (lf 10805715081) (lf 3440941) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 139650862661696) (lf 16040468655) (lf 16040468655)) (lf 14832771277) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 3539303) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772796967) (lf 16644751446) (lf 31339772796967) (lf 31339772796967)) (lf 122060220809414) (lf 13577312605488242360368)) (node (node (lf 15235080355) (lf 15033491552) (lf 15235080355) (lf 15235080355)) (lf 35738356211759) (lf 123710025195735) (lf 16846250171))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 123156845821996) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311429) (lf 57731139051561)) (node (node (lf 14295441555) (lf 3277119) (lf 14295441555) (lf 14295441555)) (node (lf 62125695672361) (lf 16107044931) (lf 62125695672361) (lf 62125695672361)) (lf 1695943) (lf 139104127639781)) (node (node (lf 6375596055) (lf 3457393) (lf 6375596055) (lf 6375596055)) (node (lf 855784546461073558) (lf 138553901154406) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376104027) (lf 958563)) (node (node (lf 11611185315) (lf 100065759117336) (lf 11611185315) (lf 11611185315)) (lf 106115691405471) (lf 6510223393) (lf 1153060609606910172))) (node (node (node (lf 1155085) (lf 3391763) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 125356540198966) (lf 26941055131685) (lf 26941055131685)) (lf 44535120437257) (lf 132506789388489)) (node (node (lf 47832447000599) (lf 3162443) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833321) (lf 138551887888456) (lf 132503030833321) (lf 132503030833321)) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 53328528744465) (lf 3539325) (lf 53328528744465) (lf 53328528744465)) (lf 9224227824150619963546) (lf 68725987057749) (lf 1859763)) (node (node (lf 56627600613411) (lf 139648178307096) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588483047582) (lf 6913024035) (lf 141304358887615)))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 94569274638376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1153027620231151792) (lf 1062977070778040484)) (node (node (lf 1695903) (lf 3309863) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 1794243) (lf 16040960235)) (node (node (lf 10268893321) (lf 3342687) (lf 10268893321) (lf 10268893321)) (node (lf 1532083) (lf 117661971955796) (lf 1532083) (lf 1532083)) (lf 1744981) (lf 140203773485287)) (node (node (lf 8265006124671490523280) (lf 1105987) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472877) (lf 9298167940976811278492) (lf 8389615707))) (node (node (node (lf 1155205) (lf 3227907) (lf 1155205) (lf 1155205)) (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (lf 55531042054213) (lf 1044962122311188646)) (node (node (lf 14027202705) (lf 3359031) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 1597519) (lf 12819226791) (lf 12819226791)) (lf 15906480325) (lf 62129722662989)) (node (node (lf 10537361549) (lf 3457387) (lf 10537361549) (lf 10537361549)) (node (lf 65425170161687) (lf 126458870415456) (lf 65425170161687) (lf 65425170161687)) (lf 999917328870719638) (lf 132507192107217)) (node (node (lf 24741763391523) (lf 15436144742) (lf 24741763391523) (lf 24741763391523)) (lf 69823350956063) (lf 123710025162911) (lf 14020088513050675347548))) (node (node (node (lf 40134926016521) (lf 3178765) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082665643) (lf 16644407340) (lf 102816082665643) (lf 102816082665643)) (lf 8412670172895966150788) (lf 13282160193960214593576)) (node (node (lf 1286297) (lf 3408193) (lf 1286297) (lf 1286297)) (node (lf 35737416572945) (lf 16913031292) (lf 35737416572945) (lf 35737416572945)) (lf 62127843418185) (lf 132507057823949)) (node (node (lf 12819112095) (lf 3391859) (lf 12819112095) (lf 12819112095)) (node (lf 35737953443865) (lf 139654083887216) (lf 35737953443865) (lf 35737953443865)) (lf 14832853203) (lf 974931)) (node (node (lf 95119098552453) (lf 13087473688) (lf 95119098552453) (lf 95119098552453)) (lf 140200686117047) (lf 141302345490593) (lf 1153060608667254972))) (node (node (node (lf 95118293082253) (lf 3375385) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723173) (lf 138550679928886) (lf 59927477723173) (lf 59927477723173)) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 100615582834835) (lf 3293515) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751733905) (lf 14362001487) (lf 106114751733905) (lf 106114751733905)) (lf 123709085524113) (lf 62129856929895)) (node (node (lf 106113677910173) (lf 3441023) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026797) (lf 12839492372788973043788) (lf 8389566549)) (node (node (lf 56628540137507) (lf 12483526714) (lf 56628540137507) (lf 56628540137507)) (lf 35738356260897) (lf 15369789603) (lf 140203773386943)))) (node (node (node (node (lf 1597587) (lf 141304224686273) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 11274838056) (lf 57727649128487) (lf 57727649128487)) (lf 1153027620096835744) (lf 1892455)) (node (node (lf 1140957193) (lf 3424553) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 13893107776) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 16846282987)) (node (node (lf 32437673615379) (lf 3391845) (lf 32437673615379) (lf 32437673615379)) (node (lf 12282388643) (lf 131955623329876) (lf 12282388643) (lf 12282388643)) (lf 12544308438262509879364) (lf 9372026984762097385646)) (node (node (lf 3422855203) (lf 1695751) (lf 3422855203) (lf 3422855203)) (lf 16980091037) (lf 69825498701915) (lf 8523833403))) (node (node (node (lf 13221798021) (lf 3293443) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 105564659515436) (lf 792726454291169416) (lf 792726454291169416)) (lf 97926090784102505085681668) (lf 62129454243941)) (node (node (lf 5570256915) (lf 3522871) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 14362001475) (lf 1450033) (lf 1450033)) (lf 15906480269) (lf 68726792429645)) (node (node (lf 8117414157133615939724) (lf 3244399) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 93696104703966975552176150) (lf 139653010145376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6510272585) (lf 9445818464107210014928)) (node (node (lf 55528357437477) (lf 2031751) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 9371954918371161129118) (lf 114852565098911132447113276))) (node (node (node (lf 110510650499205) (lf 3211535) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816082649251) (lf 105565330604086) (lf 102816082649251) (lf 102816082649251)) (lf 98531217821735768159698950) (lf 128108608659625)) (node (node (lf 1745049) (lf 3522881) (lf 1745049) (lf 1745049)) (node (lf 91882494582086001678942224) (lf 13893173320) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 62127843385361) (lf 132507057627309)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665754) (lf 16846151899) (lf 1007667)) (node (node (lf 125905424130181) (lf 116558433779736) (lf 125905424130181) (lf 125905424130181)) (lf 105015911309471) (lf 9445746397716005126304) (lf 14093884496544902529118))) (node (node (node (lf 918828891648401540) (lf 3522841) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238059478307651596) (lf 13087752250) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8560226109437932765320) (lf 136904835670185)) (node (node (lf 100615985488019) (lf 3178833) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497320616) (lf 15301640271) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 8855378520966094717072) (lf 69826572574767)) (node (node (lf 123708011454623) (lf 10201653272) (lf 123708011454623) (lf 123708011454623)) (lf 1423172670715281452) (lf 139103053766813) (lf 8523800631)) (node (node (lf 88859811120685952352403462) (lf 13423050824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738222010417) (lf 8634112179769926238370) (lf 1153061708313116862)))) (node (node (node (node (lf 872488965) (lf 141303956119745) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 13892911144) (lf 57727649128457) (lf 57727649128457)) (lf 680003) (lf 108203214782563847118569510)) (node (node (lf 9731940489) (lf 3309867) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (lf 5167947789) (lf 9224444023324234498218)) (node (node (lf 102815008792731) (lf 3359079) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466533) (lf 123159664394326) (lf 1466533) (lf 1466533)) (lf 1761367) (lf 62129722499121)) (node (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 69825364451415) (lf 16980598971))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 1044931881915941000) (lf 11543371820) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 125908377215173) (lf 62129454243881)) (node (node (lf 1728659) (lf 3391803) (lf 1728659) (lf 1728659)) (node (lf 62125695688745) (lf 15301640259) (lf 62125695688745) (lf 62125695688745)) (lf 647239) (lf 110016382146554406048989228)) (node (node (lf 6375612447) (lf 3342703) (lf 6375612447) (lf 6375612447)) (node (lf 104465887019174) (lf 138553766936676) (lf 104465887019174) (lf 104465887019174)) (lf 6510256153) (lf 9445818464106941382832)) (node (node (lf 10773348923200854310916) (lf 17046757502) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 96111964126363120197550110) (lf 6510338081) (lf 141304224768189))) (node (node (node (lf 110512261177481) (lf 3326223) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053937981860438178) (lf 13893025846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489704943750) (lf 136904835915977)) (node (node (lf 954848893111255172) (lf 3211591) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132503030849705) (lf 125357748158536) (lf 132503030849705) (lf 132503030849705)) (lf 101553901350691461298454544) (lf 139104127393965)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (lf 138001528610971) (lf 9224371956933029675162) (lf 2056419)) (node (node (lf 15369281669) (lf 126454038577176) (lf 15369281669) (lf 15369281669)) (lf 140200551833775) (lf 6913040483) (lf 14093884494345342271550))) (node (node (node (lf 9961593105864873607174) (lf 3326235) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 130304812884139) (lf 116560715481146) (lf 130304812884139) (lf 130304812884139)) (lf 876635) (lf 9150666052579047833768)) (node (node (lf 7895918115861830975622) (lf 3424597) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827363070096) (lf 16107044943) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 123708011454621) (lf 11275395112) (lf 123708011454621) (lf 123708011454621)) (lf 12685107357) (lf 123709890863261) (lf 17181909224)) (node (node (lf 127005875314855) (lf 14362574934) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779568160) (lf 107598382910851810972958756) (lf 141304359002337))))) (node (node (node (node (node (lf 1106053) (lf 141304358904033) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 2031772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197744829) (lf 130307497681061)) (node (node (lf 1302663) (lf 3211559) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486540) (lf 131953878499386) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1925325) (lf 7449960547)) (node (node (lf 3825475609) (lf 3211615) (lf 3825475609) (lf 3825475609)) (node (lf 3959840803) (lf 16913129596) (lf 3959840803) (lf 3959840803)) (lf 14698602707) (lf 140203907735783)) (node (node (lf 8265006124671624773784) (lf 12482723847) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953559197) (lf 9298167940976811344076) (lf 2056315))) (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 126455112319016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1859779) (lf 128108608413863)) (node (node (lf 11879456905) (lf 3457325) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 13422362691) (lf 11745452199) (lf 11745452199)) (lf 15906513101) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 3211625) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638441930791) (lf 138552827412566) (lf 34638441930791) (lf 34638441930791)) (lf 122060220809366) (lf 13577312604388730732592)) (node (node (lf 15235113123) (lf 15301640199) (lf 15235113123) (lf 15235113123)) (lf 35738356211743) (lf 140202833862875) (lf 16846119099))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (node (lf 10994736874783114616866) (lf 125355869110316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182341) (lf 62129453998121)) (node (node (lf 1286291) (lf 3326271) (lf 1286291) (lf 1286291)) (node (lf 35737416605713) (lf 16107724912) (lf 35737416605713) (lf 35737416605713)) (lf 1827023) (lf 130307900350637)) (node (node (lf 6375858207) (lf 3482023) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558569) (lf 139653412798566) (lf 35737953558569) (lf 35737953558569)) (lf 6376087579) (lf 958515)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 12986944728738600452128) (lf 1153060609606910140))) (node (node (node (lf 24740152582149) (lf 3211543) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926672416811) (lf 126456051843126) (lf 59926672416811) (lf 59926672416811)) (lf 99135754491495030974873608) (lf 132506789388457)) (node (node (lf 30238650327059) (lf 3195211) (lf 30238650327059) (lf 30238650327059)) (node (lf 106114751766673) (lf 139651399532616) (lf 106114751766673) (lf 106114751766673)) (lf 123709085556881) (lf 9298226494919463764140)) (node (node (lf 53330676293657) (lf 3359103) (lf 53330676293657) (lf 53330676293657)) (lf 9224218816401005428890) (lf 68725987057741) (lf 1728691)) (node (node (lf 30239724216359) (lf 11275567144) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 7181459491) (lf 141304358756543)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (lf 1153027620231151776) (lf 1044961022799544484)) (node (node (lf 1695919) (lf 3326247) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 13087801408) (lf 3288719403) (lf 3288719403)) (lf 1925315) (lf 15906726115)) (node (node (lf 88520954929289) (lf 3490145) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 123159530176596) (lf 1466531) (lf 1466531)) (lf 6241820755) (lf 140203773452463)) (node (node (lf 1335331) (lf 1597575) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 9298154428528259072156) (lf 8389615675))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 1071984270166769830)) (node (node (lf 7674638256168252833928) (lf 3408183) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 1695939) (lf 16040452263) (lf 16040452263)) (lf 13758931085) (lf 62129722662957)) (node (node (lf 14832345243) (lf 3309933) (lf 14832345243) (lf 14832345243)) (node (lf 93694038668630720082395158) (lf 131956428636256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6510272597) (lf 141303419347177)) (node (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148527) (lf 140202833862815) (lf 14020088513050675347516))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 138550008840236) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 132506789404901)) (node (node (lf 14295474329) (lf 3440961) (lf 14295474329) (lf 14295474329)) (node (lf 62126769446953) (lf 17046683715) (lf 62126769446953) (lf 62126769446953)) (lf 62128917192781) (lf 132507057823917)) (node (node (lf 14966595743) (lf 3424627) (lf 14966595743) (lf 14966595743)) (node (lf 1405154423445192728) (lf 16913465468) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 16846135515) (lf 974899)) (node (node (lf 125905692598437) (lf 109961363914776) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 1153045214564942032) (lf 2089087))) (node (node (node (lf 112710479126669) (lf 3408153) (lf 112710479126669) (lf 112710479126669)) (node (lf 90671650296583557193433100) (lf 139650191573046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 128106595147913) (lf 136905372803273)) (node (node (lf 118207768879251) (lf 3342667) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607913) (lf 14362992726) (lf 132504104607913) (lf 132504104607913)) (lf 132505178546321) (lf 69826572574827)) (node (node (lf 123705863954589) (lf 3473791) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 139103322218715) (lf 7852564565)) (node (node (lf 56628540203047) (lf 12886179904) (lf 56628540203047) (lf 56628540203047)) (lf 35738356228145) (lf 15772475619) (lf 1153061709118554334)))) (node (node (node (node (lf 1597603) (lf 141304224555201) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 13087604776) (lf 31339370061861) (lf 31339370061861)) (lf 1597507) (lf 108203214782563847118798918)) (node (node (lf 5435957261) (lf 3457321) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 116561118134336) (lf 7449468971) (lf 7449468971)) (lf 7315529805) (lf 16040943787)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388627) (lf 16644735060) (lf 12282388627) (lf 12282388627)) (lf 14295916741) (lf 1974385)) (node (node (lf 2886000675) (lf 1105999) (lf 2886000675) (lf 2886000675)) (lf 139100905906333) (lf 53332690034719) (lf 17114833147))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 1044931881915957412) (lf 11543273516) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 117111747322053) (lf 57731273498697)) (node (node (lf 10109185075051814371347) (lf 3211577) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737416622125) (lf 14362894422) (lf 35737416622125) (lf 35737416622125)) (lf 8707854109071898083468) (lf 68726792429613)) (node (node (lf 1302559) (lf 3260783) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407757334) (lf 126459138850916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510272537) (lf 9445818464107210014896)) (node (node (lf 55528088969221) (lf 16912449543) (lf 55528088969221) (lf 55528088969221)) (lf 69823216705567) (lf 1843297) (lf 14020088509751603462204))) (node (node (node (lf 110512261111941) (lf 3244303) (lf 110512261111941) (lf 110512261111941)) (node (lf 129205167055019) (lf 12214362166) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 136905372803303)) (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 97318524526761) (lf 116561655005256) (lf 97318524526761) (lf 97318524526761)) (lf 62128917192721) (lf 139104127590605)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550600218) (lf 14967070875) (lf 811091)) (node (node (lf 11611185285) (lf 117657945423896) (lf 11611185285) (lf 11611185285)) (lf 140200551866551) (lf 1153045214564843680) (lf 14093884496544902529086))) (node (node (node (lf 918828892453707908) (lf 3195163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421238057828838834188) (lf 109963645616186) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1044945627757707400) (lf 9150666052579048063176)) (node (node (lf 118209782145171) (lf 3211601) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 15302516836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8855446076609906966672) (lf 69826438324327)) (node (node (lf 106113677893785) (lf 1277959) (lf 106113677893785) (lf 106113677893785)) (lf 12953559227) (lf 139103322218709) (lf 7986798679)) (node (node (lf 100616656707747) (lf 1278031) (lf 100616656707747) (lf 100616656707747)) (lf 35737953509409) (lf 1876069) (lf 1148555359906676926)))) (node (node (node (node (lf 2483101701) (lf 141303419248833) (lf 2483101701) (lf 2483101701)) (node (lf 89462576903014139050622984) (lf 116559507521576) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 811075) (lf 108203214782563297027211302)) (node (node (lf 10805715085) (lf 3326251) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 1941613)) (node (node (lf 102814874558611) (lf 3408231) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548453) (lf 125358687682646) (lf 1548453) (lf 1548453)) (lf 5839151175) (lf 13577312605488510992464)) (node (node (lf 15235063971) (lf 14362001415) (lf 15235063971) (lf 15235063971)) (lf 35738356244527) (lf 69825364418591) (lf 17114816747))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 13892943916) (lf 1400875) (lf 1400875)) (lf 117111478853765) (lf 57731273269289)) (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 15302418532) (lf 62126769446959) (lf 62126769446959)) (lf 778319) (lf 132507057873125)) (node (node (lf 2080595991) (lf 3375473) (lf 2080595991) (lf 2080595991)) (node (lf 104465887019158) (lf 139653278580836) (lf 104465887019158) (lf 104465887019158)) (lf 5704851481) (lf 9445818463007429755056)) (node (node (lf 95119098552483) (lf 10470227992) (lf 95119098552483) (lf 95119098552483)) (lf 96114251522628260181950494) (lf 53332689952801) (lf 139105067180253))) (node (node (node (lf 110512261243017) (lf 3457297) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944579064430763) (lf 116560447045686) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1646665) (lf 136904835915945)) (node (node (lf 1237015) (lf 3227975) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 126457259802696) (lf 132504104607919) (lf 132504104607919)) (lf 123709085556937) (lf 9298240007368016167116)) (node (node (lf 35736342749209) (lf 3441021) (lf 35736342749209) (lf 35736342749209)) (lf 7010609527555859234970) (lf 1810525) (lf 2056403)) (node (node (lf 8412490009117514285188) (lf 131951596797976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 7181475939) (lf 141304358985951))) (node (node (node (lf 1187975) (lf 3178785) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 117660227125306) (lf 130304007577765) (lf 130304007577765)) (lf 12175328519692063703106) (lf 1925227)) (node (node (lf 1253401) (lf 3490133) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 16107823216) (lf 1466419) (lf 1466419)) (lf 5704933395) (lf 110621361578709332299202606)) (node (node (lf 106113677861009) (lf 11543085063) (lf 106113677861009) (lf 106113677861009)) (lf 16980091067) (lf 139103322218653) (lf 17181909224)) (node (node (lf 100617059360931) (lf 15033663584) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779502624) (lf 107598678058756990325784612) (lf 141304359002305))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c40484ca581aa27ea651c3a907f532865bc8958993f0b740484c9d8bd6182a64dc75d0fe132662918472992f10dc28d4c9585e60b7c0484c9381560a940484c919052239423f4c8f8de216643ed4c8d85a6322e26b8726991311743308458990f1e243d74c858d1a1c4c15882ab06c131163e687c90d821b446224b5788ae30943b1862c831b1dd41d486f10c7a2d5a0c3c187010206323eec1550aae16d23edc7dd0e921f6a641c79506a532063a787550fb123f64a988fc98ff1dd41d9833298fb1d543d84c7b819a279a63cc4fd0ac6145263bc6f10e3d31d622b852c98e72754638c0d9137d31be2f6860c98db302c3934c6b91ce11fa5adc39516b531a61bd836298cf1fe43e44c6586da2a2a631cb3306e62912630c3d907b6024262fc1e1035131763fe8c5b8b561fca62cc1bf0351315e0df823498ab1d7c2934839907223ba60cc3c31831314e2cc87d8987705241b18367029a30ea628c3d7067d313e33a8784989b279c06689c0989719bc3be4b5b8642031c5ad4c4989be1762623c799188b1e6c2494c438fb22f665d98958923b2f6448e4c4187820cfa61fc1fb012130f6127828298770aa40484c39838608e261bc5ab0a5530d636c860c986707146154c318d3e1ce2617c3df067d30b625684ab0f8930ae1c9832098531e5c3e24c278f460da2612c4570a51308e3c486b70f5d2dfe5bf861a98431e3c3d84c1184f230443d74c1f928e258260ec1f7062a0d0260dc421084611da60cc3c50121305e0fd83c906853056151814d0121304e26184c508f130464b088a7928e229a607c2db01213036393860318172504604c95d1229301e0e08320980b0c3c1904c038da61f1a600c47908ee128c226486790ce21de4ab887697ff25744514bfd85c2072c11a4bfb8db21f1a44dc95711352fe621c861095672acc00c4bf783a62b725fac80f0f092fce408878497e32674575809097df13ac2ec4bed9552264c5ad491792a6245a5f5ca75131200625f4cb0f1636200c58b4be785de1cf2445c93911152f963a1874117c72f0c1fd4be18cd61e125efc2870f012f765bc889097b705540934bd992d224fa5ebc3b30fb12f5603e847f10aa2f4e4ab88e697a30cf41a0815701f92f3e46a8402979b198c3be4bcb8b061f225e4c7970f8d2f1e328877e978b2e44201490f9222243a5c3c5010a510a1e1438ae50eda2e1a5e0cb8f12812e9e39087d516cb2ecc49f4287850e2a444088ae2850f0a1c57387f915c50a1e571828716ca2e2c4e7880d101e1e0c5708adb0cd6059c50c834d174d2d965b28bc09787259c3eb4bc193262aa41cd83a314ee1e741bf832106c602ec5da4ba78e861d04328866b15be286437882cf0fae10044b3cba712cd2e0e5df86189243254c4904b6586160c345c18a5a916b210c45a428795ba1dbc5718ad7101e2b6c14385010c462d925dec913176725a44b348ad869a1002143cadd0ede2b5c06a8287139d188e29b8ad8850f2b7457188111522203c56d87f915ce1dbc56b89931552059c311828714b60ea41a488ad108a232c1fe836b17820c441878bb2915b0d2445642878c462b7457188111522203c56d81670ff22b9c4068ae10ede2b5c3a1874113262aa41858bbd17820dac1c98a3b05920ffc46588cd108a20ec4b389150fae1f64378828715bd2f0619080cb16b52efe490895312d92ef61858aa907360e8c19e8a7703fa07dc3ce837f06c21da434c85f48c472b8c4088a91101e2b6c0b387f915ce2034570899315522864167834d0c46100c200836b07360ea41d18a5b14ee0c2c3ce836106c60cfc1908769034e02fc018801897770c2c19f4623919a20ec48a88cb108a259c56e8ae310222a4450c834d0ff22b9c40687430e821e0c33d88ad14b60c2c14387d907360e8c19e8a770c4618863ce8768850f0c2c57187831762203c56d87f915ce203457088110ede2b5c3a28ad51552164c2cc8ad90a4e149407c86270c420cf43b487bd0f321e6c3ce87b90f760c8424983e30a3606ac25782a3055210a414385fd0d5e28ea456c967115a1d1c3a1874107520ccc3ec80df01ca164c2938ad8977317a432a862a976f054405f80fa976b07240ee80189767036c00c4bb18c661e0a5d7c96d1163254c4584bad8a061da25d5c7450e8207ac30c4ba982ce10025d3c96911952e96280852492971d6c3d8894b12d225625d1c94b0eb5211e03e805110a625544234ba18abe1eb25cfc06d05152e76470885d80fa20e442e4b9b8d9e2e660ec860c91ff0bc402c823a9083210447f4b9582ce2e525cbcb9107f92e561fe8b938f622e464668b8f92ba256a5c6c9cf171703344fa4b8989e217525c3cad7170b03644fa4b83873a29da5c0c7790bba06d40f585fb0c322dfe4898b7d92d224725bdc8cb16f325a44564b778032082405c834096eb067c2fa4b738ce21dfa5b8c953119d2dbe002807d1056255c42a482f800a20b6417882c96db251c48c48d5908623525b5c0df066523ee4ae88fa96d315bc2bd849296cf020404183e096cb03544e74b63800a11fc416895111d12d861c487c696bf12442c748ab8f1e1eba41bc005107220da16ac07d05aa214c4aa88aa96bb1e7c3d0849282df05ec0b7809096b707040e8801896b3196c0fe823a891f123c00c4b5783d60d1c30c875906612d560f786f30c31) (ReplayFast.packedGroup 6 0x3a26d0c3d71b4136b640c8c4a992713246494cad898e32b2619c30f18651126210844880c300fc0304063807e018a27ac4c309e913de26184f689e7130c27940fd808203f207dc04101f5082e021820a8413010c104471189921c42103c043040d0836021820c8b6b131c2da450b884a142a225c42108951c4e26487128e2b132438a4b75884e2dd22fac4270be916ce26385b288bb108c22e44598846116222dc42308b535561558d54996f04bc65b47dd898e1f725dbc041176d366e26384c31b3536ae3788da98bba18626d3c52d15dd36962d585d29b47115c314485990b201f26d0c7a30fed23163eb8721057a1f54390814705a20ef646283bc9b3f115c53f4bd38b4211fc5e98906905720ac0024d9d80a608d26cdc5d115e536660f58224917f235c45f48bb92d222ea60ac0ab1829365e2f681a89b2b1d743154d9381ee0cfa6c8c4eb0b9d2e8e4b48ba29b1f093c1b048e78f4a0d8243cc251035120b608d8005105a21e244fc47f0df6239c4ab89329073091c23f8839113d12ce6af84b3005a01da6c6c7d51b17164c2924d8981f20cfa2a7c54f0a961fca6c3c04100860d126c2c5ab0fed360e079852a84a70c4c3d2825306c136062cf859d17a921fe03e885312aa21fa6bfc08301020f9a6bec1eb0de218726bdc7890f6135e60f083309937115c295458f890212242c748d999222362462c8c500f9216649c885886cb1c1c64d8d4c86bf0d943b0835e9aef153c2a883629aeb2a04546859914fd35b636a873a9acb35946b6444d884211326b9c5ab18aa1fca6b8c0df066935be0778526987f0cfc19e80f1187d35b639e873f09621a3424943c586f20f126b5c6eb0fad15360ab8090895715342a58524894b12ac25284709ad30f2c1e480909acf14943af87ee9acb10842118470981f0bb460746958fea1fcc26487610d2a0cf40fe87109ac70f741ef80909ac313b42eb4d5f80b202ba5afc48716bd357626484c30e79356e35b86b3167135662698726995f17a431445918cca182a2c5c591090a162a02bc057195d2d7606f852694eb1e8c53a8b5c9aaf037c2c985269aab1a5c12e4d5380ba08ea6a8c7890fb1236e4a888da9a9f19d402f847a9a9b1c1c3144d4b8be21da26a4c5290a56141c2da4d47968e1de45374d4596521dec5374d4396fa25626a0c61b16fa2242477c8ef08fd31f63a38c7c96f734645bd83fc9a7f1e0c3c0866f104534f62ee86391986341c2fd495b92ba256a69dc36b0d3e1f2a69cc5730ab934de48c85fa9a6b0df41904d3396f63462698c4790c5e011c6944d2f81c603845b74ccf86de333a681c42d1a0534b640e87809a57079430d4d2983c2089a682c6710cd634145a64d278f5e34965e087269a4707dc5e84d1981ca1dec1994d058d562cfa1e2c3c5023a0d7a623c4510c350b6617382d90121307e48c85f8976b1eb448ccc1f12312da61c2832096b71b3c331860c922b1dac43ac6ab0f5d21c64a988709087210c43a485590aa01f2472c4511147177430b48978f2e209c44acb1b110b036450548278ec2209c6828320908b0554094483d919e22c4669483b8cba1df2414c0730511209e44b839503561e5c5ad8a2f1a322a945688b0b188e12543ce8a8d137a2b3c4dd8b09018e033406b8bb50032279459f818f038a066c1a6876f14a20db416088291076209c5a686d116d2338a41dc7971a322a945ad8a2f019a27941a683fa90531d841cd839d1a45209e3578643119623344678845107620f443188a3122a225413882790bf6180c11482210482091404a80230eae1d642ee806b109a20a4413888511ca00140fa847f01c2045c05b48978f2e282a41fc83f112d348e19e8a6e9a4301f447a895510a52d6e3cb8ad1137a1d845ad4d1f853e097a68ec1fd06792da64098b6896ef1d8400980b916ee0d04156833e9a37129c25287cc9a3334043cb8b509a2f1d841904d1592a62252689c1d306413446180839d03d6334c5ee82269a1f20345b94d0d901e2cd25b8c22908022dc444a4d058f2e3412685c0f706812d6e5ad8a0a91d323a423f4d09819a282a683cc09112534161ca8a0a9a0717742fc4d0190221e0267fc0f30a5133f633a878299f318cc32e8cf90bf533ee21686410c05336e05f8cda99f317745a34cf78bba1abc2fd4cf581e60cfa679c6690ef933c6089815d026933be32a860c99db01bc09a410f821e08d2675c6d70c1933a60fb833c99cf110c3084ce5836608a2482c36d07f523ae482883388fe20cc4754ce38a7a2cd2670c0730515337e0f383af0661325e3af8c9699bb0a9c0d0826099b705440944cd98882183a655ccab03aa08e4306860f095a00ac2244cd781e60d025b4c7cd0f8e1e645b44cd58bd2115c329862c96af19745ab4cd38ef207ac1984cd185921acc6674c4398861eba667c78f073a33363d78ccb97220fea664c03900760cd2203c40706b60e624adc76b122a256c663c5fb198b1d443d74c238ed6308a661c63903d608825f1c7550e9e2f8a660c36106be1e9c0a88126997f07ac31f8224988b31143e384ab188d32f63318cbb90361dfa65cc167178a1eba65bc0bb0aa2049a65ac17f05da104a659c377037b0c341904195832a06f2658c07d077e231642c8939118932be0ea8238995b053c055809099570754223860e995316942838524994f)) (q (ReplayFast.packedGroup 6 0x31fc68c833101be07846a5853f15b1352e3ca8d4b0ebe149c2c987d912e223544828dc89a970e543e5869f1a961d8c3b38509084a372c34886c5035206ac6e68a3b1496291c0278647059e33ec68382289b9b0b041b68dc707f6044c466813517fe019413c4d4b8a52116c0638423061e352a6e5c5070a12109400b84b5026a044c6e38dc9947615045224dc785820db41fd83551b8722f44664d57961e31262a08ad68fbb2b2c3ee8d5697532de466947dd95960e543e487cd0eba1d7c3c387970f321e6c44b877d0fba2ea45e1c53f14ed1f76679866f0cba1b8c25684a7189212d409a80c719b604a43ee852701021174030847297530ea43ba832317862de445888cb12da1f642c985d31b862ea42cc8a45120b0b044824ba994862c741608ba89b871f342938525176e116c09a8abb178e12d43714bc386020ea43ba8d1919a631fc19880df03c2370c521845916420b041b6863107f61bac5e14dc597661f5a6e1c7cd0a52149c22d8abb178e1b8c25384b50bb21f7409a4d5794fa2904180836d073a0e5416087c907f61d7c3c3889711961dd45bc8bb31a3231fc3ec8d5716192abe1918aae9b831f243e687990f361b746b24db593f6281c6da89be9b7f1f243e687990f361b746dec017002a25326ddc7c90f9a1e643cd86dd1b73005c00a8bea9b6b28241c98db5101e36de29e89fe9b6b1f243e687990f361b746d9c017002a24b26d8cacb0efa36bc5a2865d15c936be1c987c90f9a1d7c3cc879b112e1b7463f8017002a037c49b84230a5134e63e487cd0f321e6c36e898b802e262a644c1e71a7120b618087750f2a320c1aa87d90486151c4164aaf955e32226b2c017002a251a6aec811101e2a6269cc1e31a21322650389ef1a022822635c2c50e4d309e3938c1b9a2a250a22ac4bd173a1152557caaf13d52dde0da876f19ed2abe5638acb155d2b4632e8a02959b0b243934acb868e0d244e04ac793d20db44f64aaf958e27a44f68a07137e279c50482c106020e741fd88cb16f2346466989fd140619743be87f9155e282a563c9e913da281c4df89e713ea2824160830106da0e7402783fb1196233c5bc8d1519a6280c55d8a050c8e08a40d581b5140219442f48ac38c1e183455fc4ad08912aee4068ab78cae1df2559c80f0bb21df45e384cb0c66195c4ed89df0d5e1c9a1f3c38910221f343e48bf3081e10543cb873105460f9c04082f6955f1dd463f8331155b037c0f08b56955306d41144a8f8eea0cc252cc30103ce0904198874906a528e655c8af113462dba50bc4f1100e17624f9c2bf0d462f524e6c70d0bde1a724dcc313067d26a63d3855c934b17ac3b4499d86260f5c613498d8f4e26341b149978f460d82029c053015d263e51286ab145115462a887a7131e0c641b3498f8f4e12344c6831b06cd2636091848c931700544ae497d849a093c479809092f3005449c4975801e2dda4b4c087183500664d8801892a326944a8494f9372253a4a6c9751299251e4da8946928b26144a24939931624e24aec99d156524de4d08936926326b4498492d92f224b2495c9a91255248e4de8922922325f4488490b9302242a480c9931201255e3cd8d3892ab131464444939332124a464c9971191108e0228422882f263420b49538562357222ec4c508b91166262845888b7131422d48f3933223ca22ac4bd08a9114e25e845288ab106c22a44538836114a249c98f0925005e00b8492801b00342494015802a124a00ccac70031254655d8018929f2b3400c494d939a00624a3cacb0031251652c801892732a3c00c4937956e0062498cac3003124b64f9801892572afc00c492395a20062488ca170031242e51c801892032aa400c48f3955e0062464caad0031123624680188847108c00c4417882e0062212c4250031120e24180188843108400c4427884e0062463c8c9118d230646488c09173232445c488f9192223a43ec8c910f92146464885090972324425447f921611fa03ec90b00f900164858004906324e441848f1927224da444c951111121a64a8886891bf254446f48ed92ae31aa415c9571055213e4ab884e90a7255442948d792aa24c244cc8d7113122a646b88a88eb7254c3ad48e392a6238a431c95d10c5216e4ae885a917b257445e45499222152242fc91110bd215e488885690c3251c43044a1928e128204dc947013522064a3894490cb251c491468b92d21a2a0ccc969033102de4b480b68eb7253c3ad4863929a1d6a345c92b0d152186496868a8a9324042a444a191e2128242fc8f3094111fe476847e833322040cc40b790c602da42dc865016d026e42f809a90af218404d407d90b601f2429c85300f920d642b807c800b20d40024831906200126aec7e50d1a1cac3894d2f9aba35925bbc01516ed344601c8d2e99570034655489f8982227a668c3471a2131162108c44990b13246424c3b86e6334260dc08d1875300660d8c00970318e45c04847806e211a67dc76f19f52d563bc8b549a73140c69c4c898846322263cc76d18f131fe1808c7e8dff130437f41f5807607d20f8c03b03e107ce01d81f28dfb130437e46fb89821bea380c4c10e01168625f85a0886b106421a4051806e014222ac03d08a9114e01e845289b712ec26d44d98976136226ec4bb09b9168e25f85a281d700e407540e98072) (ReplayFast.packedGroup 6 0x1e6c6b284a70bb135960068d649b832c0c0a28dc0913b01f442c889d10f6091c08d83589bab2c5c4f08aa1102e36ea6e9c5950b362f526e8c04f0c8e08a24bcc6330c8e18a422b8ae28fbb01d44bc87dc8bcb090c2f281989b9f01241124dc989fe038405b4d39828a34e26e3c015125536c640887f9154925e64bc87809abb005c00a800d1271264e29e8a9692f3204443b8a9684ff0e4c3e687c90ec225e420a827f185525e63e4879b0f9a1b743648a95028a005c4bc48778a7a35723eec323139220441f389d3071a264a03ac0751512278458b8b4f159636c45268a07073a24144658bb311762de4468839510ee1f746dfcb510ffa36ee29e8b309b6301d45a78981940e30cc478c0d7018e251a03acacb00ea2a2c4788a4f13c60e74180890511962de46698b45119a302458c8981178e1df459e86570cba06d45a58ae50d5e33ea4c0c39d060224144658b791a322ecc4c08b3310062d4c3ba879518fe371c3ec80e101c6151c08d85a110fa24324c0c53d1631241e29585290fc62602478ca0901ae2c64483839d0602278c5838acb11e23464669853f1b6123c61ce89e316f2232c4788b530efa36ec59985d30b5614cc5934dbb82ce10041678b4b0cde26da478c8b112da0e743ba879511e21f6459985930ba536d61878ab3838a0c82483c26313c62b2c4838ab31b5f2d4c4018da78a7a2cca559c39d0602334c5a28d19164e1dd463f833101be07845ab89b78a7e2b92483c39d13c62de4465890716a6200c4008b331b922d2a483c8b112da2de446588b3107e22bc45e839d13c62c144db87750f2a1f5c3ec88f1166620645598b4a91e314f44f145bd818e253a03acacb00ea23c41cb85bd14f629f44e38907028a36ea483c80f0ff220345408a8d150e059c3ba83a9059e241a4c0c7630c5116f64c089d501ae0e5c4e985bd1325352e063894c8b7b20344ef82cf0ff227943ca8775101e27641ce8acb1a962de445888cb12da10042de87d89a9720344ef82cf0ff227943ca8775101e27644e88973073a0c041318cd318fe0cc44ee80df03c2079c0f18d4b12e225bc46a88bf110210040b4816100fa216444e886b0a5e037c4eb80e916ae02cc4e783590c8e134c12386850e4d352e3fc89e5101e27643ec85930b32275c29585270a1230cc2114993828a36fa4c0c3971596264c4c04d339866031c4a84aaf818e25724c9c80d0ff2203c1cb8263155e264a563c0df18fd2abe1ce88af11662de445888bd107e232c4b68aaf158e2cd46e48b4c958f0e743ba87950fae1f6429e8ac695a3031c00c4ac789821e541ce89a3165e2ace16786f50dde10040af816300fa216444e8909156614cc2d04ab38602151c1ac824703c6064c082821e955f2c3c6e48b14932720343fc880f073a0c0468c8cd313262c6c5948b35168e2d344138167059e1f2c200869f0db2233c4688b3f1a2a220432187210a7e1c9c3758ae70996115c32e8d3093270e741808cd31a32203c3ba8c7f0662037c0f089930a7a0c041ce87750662078463f80df19a6346458e8b2d16ae296629f8ada935b133c5ea4993961e2c345898b571891260656587c90f9a1d7c3c387990f36225c34f86dd0da6264c0a2898093270e7418084c70986131457f85d5059e2bcc0b3840111962de463f8d1901be369a4c0c39d06022b2c3be86331302131c2628d9b15fe14940b382cf15de34cc20049818eea0e7400a801700320b3c4c088b316f222c444088cb12da1c9c20087d90996059c2c985d512a126061808d191b5d23c64f689bf11e220343fc880f073a0c0456589fb13fe282c50281670eea0b3c20088cb16f234646698c7f066214fc4fe8a0301be07845ab89f491e301d44fc8db5072605163e487cd0f321e6c36e800c80eb01d406b814490ef0e7448288cb176622ec5bc88d10f921f7444b414593da01d400d8acb10ee26fc4f487f914160e74180880d101e372c4658b79176622ec0a24877959626fc4f4839d060224144658b7919a61df456889fb105b14fc4fa4145958e1dd463f8cc901c2038c4f8882c80eb2abc0a28481010a02342448075072a219e09a80c702511f761ce836d14b20c046698d190eea1e5463f8cc90fae1f6407080e310ed051656581450fba0104021804513022624160836d06020e741ca83fb1196233c5bc8d151a32334c4d089ad16ae14a455d89930ece26c40278647045206ac19041459386271c160836d06020e741ca83fb119623445bc8bb31102334c4ee8ab313b223c43fc89e50eea1e5463f87d91b8e05142cc85950166046c43380e891e31f243e68bc70f0e1a7c4ed81b51b991f7656587dd101e1fe440688f1146629f45408a8d150e0b040b387750752241e20088cb16f22df45d9818d150a14fc53b865d120e1d5464087d70b2635d437584570c522ab63b18524920f34641988333155a29fa478c395073a372c46588d116f222ec5d98d4b11e2338c58d48f1873a0c046698d190eea1e5463f8cc906621f5c3ec80df01c2038c0f081e710ee290c5ab8a4890ef13043ca82c106da371c64181130a8e091409a811b00ca21ec43b88f110b2241c37d804b02c6026c26b85a09a970e746e588d11102232c5bc83951aae352c4138a51166a2b9c5a687cb0582134c323869f0e4d372e4828a45149637260b382cf0801352e3ba839d0602))) (q (q (ReplayFast.packedGroup 6 0x2d3c6768b4b136e381633787829b5f0f2c64a4ced94da2a2c58c878113c633b46d74dbf949e0e445044ced99da0b141678a4f15460e146df8d3099db278c6768aa3069a37346f68b451baf37744db4dcd86d60db46988a4f1b7f28242dec1d7038a16f2676cdd713c5181644481f484ff01d413f860498931bc43b887d4974f2b8c22b863093031a842ef85fa8b7f1c942df87da8c0f1bbc35087208c0b18143038b491c52254a2c8c4390b21254e58187cd0f921b04368879b1ac9181e7148606896f10a425b4607962e278454486050c0e1e64581879b1aca225c3c38a6b06161f346e0869f0dae293459d876f13022a84190803103be254c00980dc930306d4321834d074624144668c090bf61d646e68a068c0f38a43e4460594d60c2c5448b030c0a2a841c487ff102a0c845a88b490f2a260430387990f3635945038953861626d458188f103360cf41a08d6919b633b2303c30b0642181c3e548878c7a1bc45d3460780620c2c58b888701ba004c05e81df0c0e1da2443c69f03560c2c4da88f1018e067c0e4819b17a21da459d833d06821dbc321839b12a614843188b431a961774702896a8c0b278458b86051692204c6dd460593c20d345358a89162e0b3c3028b3b0ede190c4c08a4d06da312435781b5119a233c4688bff18123454440827904e217ec30182210e4e126404b82430482177421981f5110e213c0354d398ee62c9243bcb650e41181638b89e107d22a2458b8877149a34e40d58dbf1c5227841858b03162e389c30287cb0eba1e6c3088d65087238b629f8ae28c0b27845818b170f721b5c30287691aca141c715c5331649389e3cc86c50f9536fe7148b1713c234e40d5834d059e0db462488cd17fe389c5a18ded1b7d389e18589b5160617a4307860d095a00cc34f87b90d8a1da46b280bd0ab2108406e8135040601940d4823f04e934e61a682cf06da31244678d15061637445718e270ca62d0c6f68827140e0e5469c87ca9c4f0c2c7138e29872a281a713c34d059e31244678d151ba22b8c5818d390f961d743cc879b0c1610e46b24d39859e31244668bff06da2c0c34f87b90dae1b1413c8d651a721da42f68e2391e2281a69cc0650ab204d45034c4986da0d3448284030746059c5a887fd166121de581839303b21b643e5875d0f321e6c3088d65006612bc144828b053e098417d8013010204a409a80dc84ff01d443b827f14bd262e006898a84ff275453e8c490efe18cc69c8a411c462c54337866315ae2c4402781b51c4e2a5c1c4827e9c4f34e4520834d05820db4114883f11a20fec1d189fb112e38961ca87c89c4729f44ea8c491a721c5c70a8e21872a27ea46cc8d9086934e657583931a713126408880f0ff2203454b8b0f16362c541a6816707460b3c20088cb176637f45898ddd189133de5188a6519ee299a70fc1e101be0d126aeca951ab938763188afa9b6700346d94df99bf214a270dc6eb0c5138664658bb30fb5385e1d583ad106909fe3bf827f0f9a1f246988e150e621b04368879b0c1200c420a81df152a005a43bc8770f01314e1c48c529c2b1dfc18587cd0f9234c43cc879b0c1200c437181df096a004c0cd80dd0682336c09a43e784fe0f9a709c1b50bf5384634687109c1f0cf41a081571c1b02e407e4e0b82ce27fa6f3ca5d002e003400a894490ef01d46f3880f101a21dc29e8b2e90ef203c03a8de710ee381a704c39513d9381e29e8a809c0b30242fd49678336082243bc0751bce259c43b4e03836a1abc2fd8e0198161c826fcc0f90b6a14926fbc0c71271314e1ca89ee92cf379c4b38c529b970ab41044cf98bd219443064967901e37dc29f89671bf61e0c67c853d1bf134ee009800b01b933e6319853f12ce0c2c1a682cf0ff2203c6e5839b07460cf44138b35167e07840b3876f0442224c41f8c0911a233e469d84029b970b3c3fc880f1b96232c5d98dff1bfa338a6ffc53d165937f63ca8d4a9bf719a43c14967859e1fe456f8ae70ee21bc43ca83a30fae259c6e54df983562cac18581b5185629126fbc80f1be714fc3c1865d0a7a2b6a6e5c34d101a203c6e5840102ce34ce4ff80d71a6534c6185832098a70d3416787f9101e298c53781670f2a0e8c20088cb119a233c4688bb3181234544408d4b0a7e299c52d8d3118a62982698c65d101a1fe422b8df114ca1dbc3218df3036a28c41c98d310d3e1f2c3ae87991beb18a431682af0e2534c639087270dd6132c6984df3844208a40f080470c5a11dc2ed84290bfd37c622b85e919aa18a41578713040e1a340cd860c981b0b1435784d318190a9615287109bdf1a7c37587209bdb1e541d18deb87f637a64b38d4a9bcf1e044e289c710221fe44e489e50f2a0e8c6f349d78a5e275a6f3c811101a1fe44078de71392277c16789e513b20c2c30a86f10c7a352c4b788810e4a1c84269869f139e1e0c33489db0d5e270c1c98c2b038a1f2c0eb89751299379e40789d913ba37746f2c53b139d314e3b98c529bc70e544df4ddd8cba1e0a6a5c7710de21f5a3eec1c503ae352c4df407580ea1f7458c89e3169e37743c04de18ef207ac31c85dd0c35377e0cf87689bbb2d3c5518dd7903a369a6dcc00d1b71375632e8a768fbb01d43ee8aa11baa375a6edc8971bb30e243e44dd7962e278429e8b3116060e243e487cd0f32) (ReplayFast.packedGroup 6 0x344a691c30f1a4536362808d8c9e7b2a2c3b68f3b94fa3ce606c89ec988b1b2c3e38c450eba182a78dc63d059e1bc478d4f379b962eea1fcc8cf07f13cd60e881c117d53cce3fc87809e630d341678dd0999317a4316486b8a6a29fa418ca530f1e29b220ec3a702c20ff2074cb79083a332419a83311062050c43580e89e030dbc7804f2f85921acc1ff8f2d8e4e3cae44088d09e530b2435983ff1e4f2e443d74ed793de3b5c51a4f2590061e02791c2a71e45363e18c8d8e823f0c6c08f83629e47068412e4c9f85e2327a790c8190efa195c337845a9e3f072c186837b06413c7601880dc9e371dc40f583a90802186443288d098830c4c6204873859e07ac3bc886d10e62de45be883f16aa089c0258d11066a0cdc66183a710a93c6622988df11d12e7630c861703d22e74229447b89d611ea78bc03308953c5627285d89e271d543eb4ca79ad20cf419f8205194d3c4618583409e1f03cc5c34f0d862a0c5c2104d6d836a0b143578d3c99870c0c182882a89d306d46618d3d11221d1c5d442eb85d613a46b64bc5978a1eda785c69f0d661aac5198a8316d207643b28311061e18440198bea9e131f545b2871e9e0f1e2431986690cba2a0c54286ab0bba1eb44ac895f12c22df448b8ed591023b542fd4f05990e3c0e5e087209cbf25244b887251cbe1f52780c36b06e628cc4f68e47038a392277fc3911a6207145574efd9de61adc77dcb6d12c21eba77cc7730b321f5277bc7af17821c7a767c76b0d563b3a77ac1d9072234c2779c6b71c253bc631686291ddf0abc1034eed8bda2e6a775c8eb148a34c40e28e9897df20645f7487d86aa02cc08dc35306aa1a1408d887d11dd3b1e22b85d108e232a423c85ad10ce00ac7634da590063692774c6b3058a349a773cd2d16593b966968a449d8b280c06b8ec49dc727ac06b89449dc327d476fc0d712013b7607b850918493b6e4018cf29daf0e4476b4ed986960d3452a4ed1869a1db42b28ed09daf34c401881c51bed3b3e1a68ece9dab1bc43b8872104221862568cd3103ae07145684b958eda15945ca4ed386020ecc6698baf1bf93b463c7836f02ce0b3c5e287b0875f0ec41d788349d9f1e3c1b782cf19713b3606389229d4b2bc47524ecb95b6115c58e4ec9858232e2763c09d00c13b1650180c712613b0e2f48b9a973f0e1c4f642e785ce2e7a758cea31d613b061d08ec107f92abe06b8aae90c70c2427f88629d8304e41aa4ebf8bbe17e266fc30119bd39ae18080e31cd53af60f0833c9193031c06b88c89d7725dc4f88bd49d7328cc75bc39113d93ad61608eb382ce100a758ceaf17aa057c1d683fc9d5f0aec1d583fa9d5b226c42a4eab8cb217c4101862a9c8f0c84188830f1c8d2da60ec8b68925f0c0466946bd8d7a11fc4974ea993762b3c5ea4ea7935e2b145ea4ea593462ae45ea4ea3859a058c2014ea18722282a74fca050722292a475c9ff0722291216cc40b1b120b622b5c8eb0ad53a7618583cd067d3a6e1c3838513d104fe09f83549d3327fc74bc0c701ae254274ac5690d621eb2749c1dd03b20724748c90b018e27a2747c31112893a360ec8a309d1723d426d4e898976130438f4e4b8bc2392a743c5e90ca61832742ca3d12fe28dc5ea4e838a0e1da2740c6ed0c2d36be20a8daf081d39fe73e882f19cb01246724e7d835a078c1104c89866232241994e7b8b561fd273cc163106939de2f684269ceb17b43084e73809206dc1144e7181ae253a737c2290322089a722ce450c5539b602581f5044d387e70f82269cd70ec419941459302051435688ec9cd324cc3804e679a42136a732cb07002e003400a894e9cc71bac6d14e6182ce0ff24c5caeb1315397e2c984cb0ba136f63cd879913a600346de4e5d904e1f2272cc4290c21371e72c8dc685870b0c1144e5b89ca175272bc6d30dba395a72cc6cb0dae395e57f8017001a005400c4dc796722bdc3688017001a371a72ac1e10c31394e15a84109ca3169c2ea4e4f858a0b3c51a4e4d87760ee442a4e4b835e17ea724c0c71c8f035c5f54dbd93a61e643cd8dbc9c8b07840d582209c87088400f82269c83031c06b894c9c7f0e8c4824a57883a0c0452b4e3d897613043924e3b87260e544f44e39884a109c3b44e3780622b4271ac39b1a9538ce3298df09c5f057c1d083fc9a37295440b8a6290af0b340b1840082cb059442b413b827604f43ec4ced898212fc3ea441d883a107c5d1485780960b4426b8856876b1e541da86f50fad0f9e219882a828b2604301842f11d901d603a8a11143e28b451581451c660f9c67688271c5e1f22676ca0f159638cc4e08d1b13ce0e543e687c90f321e6c67686d10dba28a4506836d0535346e0b38a2313ce0e543e487990f3633b468d85d899db287467643e7943e051471983e7142538ce4078a230a7a270268bc6eb0c551b660ec86d91a2e1f2a70ac75b12d9222e06b891085371e543ba839d06020ff44658b7911762ecc63f833119060d5413f87d90fae0384071829b032e151c08d81f3111621ea0a2ca1d028a28a470a8e2f872a279a70ac80d0efe198c3e68d310f921b4c36086d10f3600c400b81de828b287c4e087171c66279c50e83951c2a30cc0a28e2e9c67203c718c53d144538be063891099db003400b8015122109fe1d18dfc80eb01d413f8b1913c6)) (q (ReplayFast.packedGroup 6 0x37ec33a865d1506284454285dd1aea29c4647c167059e0d342014a758c663cf428f8a8b01921edc4b0888112ca226446a8959176636345438323130e29e440e880314e22a3453a8a111e0e0b3c1a68a770e420fec7518eaf009e1bc470b82271cde1812064cd8d150e147c5458f3d191e29c40648f7110060d345468a11190e1e0c4ac8bb314e9323e2af851f15163cf4402881d151a2a0464385370a7a15042dc895912be29fc53e8a771766245c2808c8f1bf6146c1cd8783150610a46a886330e9617e27b8cd8d150e147c5458f3d07d203244018a8d06161e0c643863312b225945d988d5113229d450882cf08060fec082839b1c2b3af41134d8d90322a042a08e0514ed29d628f8a8b0f12262433a865f14ee116c542853f0a721dc43788a7d1b1a29fa064c55f0a3e29ec4c48a81104614dc29e854114fe29f453b89ed0a02146c3c18033019211ac21b8f0d17d6385453a8769034a1f9c19e4c8f95023dbc4e3854114ee147c5458a8d0f1237ec3c18a830c66323c3378675150a2a1c4118a110ee2177435586f1177b35d45de87d49edf2a0428f8a7b131203cc6a48783191e2a1422d866f150e1e4c4114f6d8a3e2a2c6968a810aca3cea24fc8d1110223345c788cb176629c4167851f15163cf44c38a7314f21e2464387b10d3e127c35186ab150633e4542863d0ee21bc46a587250faa0eac1d6854517aa13546fd8a76972f321c1d48b9688c7113c02386330996118c53b8669150611cc21485f89ed70b3c3198f3d1e021e044018a8d1ed31bc478245c1859e177475b89170b813ade79e8ef30bf628cc0d58eb71a6117063938f3d12be3c042e087b6918b0c8c28f8a8b0eee19a454186ab0bba19d45088633130e29e45388d751226245c5d98943118a3d7e5468ed5900a1e02462c6f10f1223126bac51f15163cf477985fb146606ac1c28d308f27147c54586150c663cf47a48a7f0eee1e4c33a866914222a0c3c085dd0d5620744028a8d1aea1bc43c487d512d625bc60488651da91e4e30a8f4914fe29dc3c0881d0f253d2653d89890f0234b44028d4908b611bc088817713d93d161b983fa83b7071c0ed8bea9e6b0c5410183449c1314a470485249df314f453e4e0982b202e407d4e039a961d4430b451f8a3e1e043fc8a8d101a2a1c6808a711e9e2a044c48ef9150a1e0c3198e0314ee116c2698f5f1c12294c1a38349075228444e3866b15063d243788f3d05921abc392893f12822ecc60487db1a06164c5d28a7c9c133d3c6808a710f021fe428f8ef91c0629dc7af898908b629ec6a480f301ee271c1a68a111e6a0c2c7044d498a5614a46a4876702b63622701c7830c661e044068a870ff22a3477c8a850de2147c6808a711e7a19d43348a1115060b3c1a683470bba271c529830b1e8a380c5194c2b839630aa7b2c853109a01aa7a2cc2b03ae30cc7a24f5f94fe1e4e29a8a808f231e443c94f5781e629fa5c1c5010a351e4e3c98bd48a3f3d3c6808a710f0220343fc8a8d150e2a043c1851f14a63be45428b830de21dd431986690cea2a0c50885dd059e07ac78d86190b8a2df449f87249df33d3c3c18a810cba2e0e53b85410a763d0c4e346078bde1da228fcf4f1a0229c43c087f9101a2a1c3c1851f0c0e2a345408b830cba29dc2a0853b1e1e271c53e862701e60d0418b831501a6108a5c1c633150a1bc43b88b831c2a3c3c2c98a770fb619d44b8896f1422235444082cf1ec92e0e54286331312113c22d8ef90cd219d44928a83142223542ee82cf080217147af4607951a2a041cd83a914a6323c54286f1151a2a041cd83a914a6323c542877107560eb43198989130e29cc53c8b83127e3d5c227845b1df219a433a8921150628444b685dd059e3d7c30385bb135a3d9e3c987d49eaf1dc428e8633130e29cc53c8e150b263c3c53b86690cea2a0c50885dd059e1c9430384d7135a2e743c9892112da1f52787c5410a76271c7878a7c97072a34540839b0752294c6478a850ee20eac1d68633130e29cc53c8b7d17663be470a85930faa1d443c887930c3226b40f08b8306860b3c0798a11138e19d47ab4ef9950a18cc4c4844f08b6185c33485dd150538562958ba501e629f429e89c6991f197453b85410a76271c53e80f31e1e189c1a14b838ea21d245408f5f0c32113c0f0833d06861d9c18b831501e637e42928beb138e152c29e854114fa29dc21f851a8a3f18cc5468a811e7a261c5398a7914fe35d43b9852f0a6e14d453e89c714ee19a432e867515062a1450885dd0de20b3c5c18a53191e0e6c1d683ab0a3e25bc77c87910f2626b4392893f16fa18640f0833d062e0c540698bea935b135c4d6451f8de217743b988651102186430b87250c0e078428f84d7099e0cf45ea82ff0f2638543ea4c8f8de2323c4b8896f11aa22047b2c4010b8a1c925c1c6f10ee60ea40f58b83191d3d8e29b8a808eaf1d5c3004f618cbe1dfa7afcf530e493d7626986470e493d6e35787209eb3271c06789ec9eaf150453b4f55835634c2456c16711593d4e48e86169e9328cc6198f489ea31e643e34f4f901e1e027a6c91b113237427a5c2cf075220f46514f4981a23d160618bea9e7b3cf4724ce4913d93cf67a28f3c9e8f114453f4f459e7229f43b78a83061e0724704ce0906413d0e06a8a7c9e8314fc79d4f3f8712) (q (ReplayFast.packedGroup 6 0x2a145438f25151a1e246b887810f0a20743d78f0514e225641f78bb31a950af615e846707ed1156400877e87ef2a0c3c186710b6a2a1c43584d30a3e2a2c31b8f3d07ee3c0453887811146201463e8a8c87ef134c28f8a8b0c6e117c4c4861508b63cf429d8a7d174a228c2c987b71a4a31f44b18a8d121e3b542e383f714e110764e3804d142211544718f2515021284543841d1daa29c2250c80116e5107628f8a8b09423c040648a531e7a261c5398a79083a2fac70d840305a61e0c2da87af0f6e1e342b389f29c37032452984d30a3e2a2c7808f3d130e29cc53c83f30f0618cc2da80e68943238c4af89170f02200454384a10f063cf4319865f0cd62a145418d031e752fae1fd82c9146627b40e583911c8d238e0648a530a3e2a2c79e8a8d0f121dd43c28beb190e25644718bb31c3629c25f5c7830b6b147c2da8a8a8f0b147c5458f0114e2238c3c28beb150e32ee3388cba8f0b147c54587891e7a1e143d648e392c2220447147858a3e2a2c7808a710192294c3ba87890abe3cbc540881d030617643c285d3099618cc3388d710b263c245434f2f8a3e228c54545b58ce219ac2da8a8688ab271c0268a11119623344688bb3171e220422a8a711daa2a34471c7810f06238c32f8a8491c7206c40e8a871502134c31d8beb18ed115622a80c914a6147c54588e3151a1e2470dc3a90fae1e0c6b8c65f0ce22a143788a8691c7147c5458f010f02147c5458f3d100620045408a870942228c3db44a18a3e2a2c3558a8308cf19ac3c144558192294c3bc82bd950a085e32f878281d315843c687b081cf1c9c6928d27129215842b3878b11aa05a2026c781138e3d2c5408f2f14fe117c0648a530a3e2a2c79e89890f06228c0268e1b01ce2a1c32b880110362a1422d8a8d14e21de40f5878907520d1c29d87b114fa25645c38b7901be0cda073c9c71e5e3d2c54087830a3e2a2c451804d1c362a0c319820f08be03245298f3d130e29cc53c871709a61aac33d8d250f6e185415a82cf05a20af4162895912be25844b18a7114662ecc47189171102243c402871f151a1bbc3c4877501ce374c1c28d7081cf392c5bc842b0942180c2fc80210432085c108875901d2119c19a80e708a9386e5418633041e117c0648a530a3e2a2c79e898714e629e41b58f0114e2201440d8a8d150e19ec3c4877509a61aac30a87ad12b2257c4b089631766238c48b8881121e1c9c38f82b505a20af43778d710b36374c22a842b08ce08643014d719aa2171c1cd815d0815013628f8a8b1e962a0445187830c663cf43288663150a2a1c269804d14e220145468beb18fb1e243d68bc118ed01367a58a810f06198c54384d30192294c3288a8503d61de428f8a8b114618cc79e898714e629e41a382cf1e02349435186b11ae231f43d887510f1a05a446588cf16f22df468a8331066a2d541138143009a2f520b4c3fb080610741d2816917a935c6167834703d61de44ac896512c22de446a88991102100c20e82271c86386c0ae8169008e21540888cc31ae13d2e0648a530a3e2a2c3c0881d1032200c5388a87151a3c045f18a851e922a0c3c1881d100629c454680c914a60d1c28f8a8b0f123cf432b8a870d563c0416787af1722328a7a4c6510f053d0e40c8bcc97c70ea41a38f4b0de20b3c5f14f2f8a623d0a064c0c90f013c3e3a885f8973f2e7c5384f0b9e02059c7974d259a4a1eda75bc5f91d631d443d64e5f8cde2a1a70dc63d0de61c9270ac6a31c2927ce15f89f317aa38563c587ae9b571bd43778bd49b1b2ecc6a84d75804e00c411c4d4389a618ec63b4beb8a3e3c2c5454bbd8cbe18ba53ac6ab0c82349a472c789190e1ec474a86a30ac63ac246ccd43190d23160798cff0a561d9c3f3833e914715947a140c993120324543881915021e4c3c1866f14ee116c29a8f0f14fd1e4e32b87828b7318d43b886f11145127e31a8daa83b7352c3eb8e1b1509032624f8a811006076c1f480c9138e1e0c2dc8a770f2629f42988a7f01e62314294852b0ece16b419f8341055a0f8a462c98908b6189c788479381923d622e0c7730de223922dcc51f151637743348675150a2a0c50886ab1ed5127e38b851f1516076c78083e90192271c79e8a7314f216dc41187830c66127c53e85b914fe14d453b86690cea19745418a11150a1aac2ee85c1128230245c785f90bf61ebc3db849b004a1e2c3c688d88b7303cc280852701a61f9c19f8317062a2faa24fc6330a3e2a2c7808f3d0aca14ec53b86690cea19745418a11150a1aac2ee87b712be245c75b41db94e2076c24f45b58d562a0a24fc81d1502201406489c714ee14ec29a8a7d14fe14040798f6f0f06149c7a480d3079616d432884850a96112c28d41db94e2206c54380c9138e1e0c538865d150a1e4c4628f568193147c5458f3d1b1a2a1c0648f0114e2201440e8a8d15021e242a08a771bf61e0c54186330cea19743558a11150a3c1c2ee87710de216e45de40c99b1a2a1c28f8a8b1312032435586b3150628cc3c186330cd619443348a11150a116c53b853f009e14e42a08a7d14fe2a045c38ba50a02207440180f70b9a17245388a8d03b6146c167834d0f121dc4378849f00660fec72f8f0d0736226470a40c98f063cf428f8a8b01921edc4af891712ca23546c68a870c6629d4540854114ee) (ReplayFast.packedGroup 6 0x3c408849878c9e3b0a487c5850da21f2a451c1791145239638185ef1b45238e1728ce0914705b404848578bd233547778da28ef73c3c3d745cb8b56201c3f7451f99a607ac3ac861888c7078411c43f78f161aa43d743ed804e018a15ec63502d1032648c8c86809b013479d80c9142233f45e141db82b203ea064c0c9150a076c538804d1a5a2a042a08dd50f05032606481db14e23b5454687831cbe032428f8a8b03b629c479e83f68193032402686151312116c53b853914fe03fc15e887314f90d9632b8364844b16ac292852b0ebe142407d81570fe5076e79d804d0192089452981db07522a342318e0683b708940268f3914fa076c54387851c0d076e11281db151a118c2e58a8083b73ce453e81db07da29dc02680c914a6147c54587890ef6215c54284570a6629fa42bcd4b177e06323bdc0c914a61dd428f8a8b0f123ce453e81db07da29dc026834b1e7a261c5398a79115e2de44588b8f119625b474a88570fae35446a586ef0dea2a146c08d9e8b973ce453e853d0099076e112804d01fe03243bd8a7f11462a342e5887303b5172e0648a530eea147c5458789009a0d2c457896b0fae354437585930a4a14ac3b180df0c520cdc0f58a8483b729f40648a5311462a343ba851f15161e24107877b14fe089402683ed14ee1df41a58f3d1812076c29285290b26037c3ec8971116a0cdc199853d03d61d645408a850f0a172c6f88a8708e22a0c21486ab0c8617e20edcb8f14fa032452988a3151a1dd428f8a8b0f12083c3bd8a7f044a013407f83ed14ee1df41a58f3d130e29cc53c81db0b261f644b8896f11aa22d4432853d15021e142e485cb0b9a2a1c472818d06d62a1476389ec83b71dec53f876314fa147c54588a3151a1e240648225009a1df4529834b0a56037c0ed8a871032381a0edc77503b621ac4b88a85116a18b40f0833691471dec53f8225009a118c5408ef90192013407f88728ef70894026877b151a118c7b14877998621523bdc0c914a60134072877b07da29dc112834b041e03fc28f8a8b0f1221dc4518a87059e21ac54288e3066e0784316862f0bd21bac54186ab0c86171a471c0c9041e013407f851f15161e2411283ed14ee294c1a5887711462a1c3bd80e510d62a14458896d03b617c4724486b83d621ac6a548a3903213ac23884790056018405280a717de175c2a58d2e90ef3d8c02643658e0e0d946a6862f0be20ab410348738a023822435cbaf066d1e1640c877c8b8f21dc3eb45b5844e2f7419b446390061df220ec56317a90fb679d82bd8a7e0132112c04d044a2a1432e8f4114ed0896319804d0192294c1a5898714e629e43bc81eb057a2a1c337866314ee2a0c027841d07da235445a889910ae0cc419b8225044e0c0c18280e3036e0aec5b743ed8c660af4543866f14ee198c541841d0bba013430a898908b6032452981eb0ef2147c545892512e2186430d86eb08a229fc1f68a8d1aa2164c5d2853f14f90fb63378a77009a20041f68d66883b1774026804f0192294c0f58779130e29cc53c839b07522a3440081af124a186430d86eb0fea3d1c1f6c5ab0a822a020d7c3a7074a0d2c45a8899044a089c0db81af059a344442a8cc306690af60648a5303d61de430a8633009a0d2c4c482cf057a29dc22d804f044e224468a8b7916fa233c4a1818d151a118c3ac8cd3066a0e6c06f80e514fe0fb43758f5d0839118e02680c914a60d2c167863303d60af453b804f044e22445bc8b7d031a2a3468a88cf0c2a262422d87790c32186c375845114fe0fb41cd8337115a037c20ecc3715010fb602683ed0806059c54088031cf50fb628f8f0115150af616780c914a607ac3bc8633009a0d2c28f8a8b1e7a261c5398a7908be19a454186ab0bba34f40db81af10e610741d283a7057a22cc4b08463066a1d5466187af10aa0fb4025810888c707ac3bc834b01c20394688882b0096237411384531a8110763348a830bba147c54586ab059e032452981eb0ef218cc026834b1e7a10743aa8cd3115e22cc604883f10ca2204113861b08c61c9a20ec51f151619a454186ab059e032452981eb0ef218cc026834b1e7a05a454682bd11a222cc4b08401115a0cdc3d6815d150203942af8da514fd0af63348a830bba147c54586ab059e032452981eb0ef218cc026834b1e7a20fc5b688651102089c2fc861b0e4e011c214844f099611ca0b4cd4b0de221da026c0c914a6147c545804d14ee0af4508841d14e205a4546878907521e0c319866f0cd219745438a83150a0b3c6a586f10d5621da0b4c0c914a6013453b81690ef237745424169809a29dc0b48dfb150505a60b4804d14ee147c54586ab0b6905a60268a7702d216d67028a8682d31e0c20e8a710a3e2a2c15e8a11059e03245298347009a29dc79e898714e629e431986690cba2a0c5428f251e022a040738169124a247c46a8b8f0806170c3db416994f229cc4c38f3d0a3e2a2c0648a53057a284420e8a71068e0b3c78080e7099e132c2ee81eb009a29dc30c861b0dda113c0b485f908523ce42398a7d008e159411387b70acf2e3c44941699236245c46a895f02d215843db441d9ebe0af4508804d14ee147c5458f3d0f0619bc54383f79eda3c1a15ec04d19fa29da026c9c70a3e2a2c79e804d1422107415e8a810f0618cc32f86710b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x19b402b4c9d8cda3272664c65519913db636287c69e7324844b68dfc9e5b09841424bd193622f4222cc04508b139566b48d890121018e6858063047135d618981fb07a60cf2629cb7d1caa0cf255fc38f0b0a1f32193c3270f01236600580271aea00cc11e860f054217a410643279f7a3ed47e0822f1e7233f47968a550eea314c7b68abf1f5a1aac3b58327009a0ecc7e18789180e0dac3d78959176637f47d987d6864f2afc7d6822f1e723db43c48a550eea3ed47e0830d1e3e28d47df8939180e07041b58c2312b22ecc3c1865f1f4e0c9c46c4abf99fa19ac0e98abf1f752f665ec8dfc957f031c49c85ed0c1e183406c8abe98a733f41178fb51e5a3efc49c8c53180d3f0e7df89389f673e9c375865f1ea717c40fc862a9e5b3f0479c83491ea63f0c796880f1eda3e547d984671f593ece1a486410d561dac6a08fc69ea70d247e08f39035607040e989451f5a0c447d98fc51ea6203c7b680c91f8f085c5334fc5869216dc7e1cf7f10453f065348349153d3efe0638fba9f7b035c7ddc9eb069227ba691c0131a450fb668583ec9f73142407b852c9f6f0c4c68e4c478c6e17746234fb58ce21e0a7d9c36b1ef13ec654a89d3069229721f6c3ed04713ebe1a0815706793eb654d834914c93eae50080d71f053ea606d892c98db0dac1be8c6c9f4f2a741a48a669f27301c7bec0c701ae23ca7a9ca6306922a62785ca5f06922a5a770c50b0ed13b1e2b8855c9b63032c06d894c845f08bc3c04d9f9ea61c7a681c76f1a052fbe3b5856517de340a117c803045e276467e89cf0a7631ca636cf930f5d2fbe48c87b2845f1e0c67e8c6d061608bc4d8c04100860d02117c9b1045e34c41b5865f0cd618cc40188050ff21f3c5f78a09018e0e4406b894f1b620e6c6744bef88b634c440188051dc23df46cf8bef19d2150474c4d9f900a200c698836b1f521aac3b58ec706161fe41be80d901ae01347d3878f03ee33a469187af07361f9c4ac895f0a4a22ec48b8763035208fc1a987590bf210b45208d9f152e134c7854fa98a822caa7c2c0d914013df61b58f1f072201343c78a0114061dac35587af12be245c4018d030a82367e58780cb01b6367c4a84ee19a623b841c889f49dc32014548880315b6059c5ef8d3106d628ec7638ee119d20e6c1eb8f931e513b1e6988805018e3e12117c30b0cd6200c40287f9045e07040e881cb0682010405c8fa69363197c40089b115c2116c4008803165e3b1c29d8b149d8f26c406580db0032367e6748d230fce2e92636c7830cbe19ac4018801100a1fe43e78c6d1d8e0d245344c6d9eda33f47968c6d1efa0d247ca8a631b3e29927beca9913de37de29e80d9152d367e269834913d6031c7be876b06920df41c888311b3e29d2636c1cb03a606ac67e8f2d1bee0d246cf8a6314ca299c26986ab0c8231b47874f6d94da0d245514f2d95220d2452d4db19b622a8c5728b33168a2cf47b6816707fe134c31d86af1e593e9e49c8e39120225444a7892b12161e1c269876b05920dcc53a4fa5846e342c17c4fa383f60f7419e4fa181b228127cfc6ab1df63c3a014c237005208ea674c31519d11ede05c833e8f671edc3a187b29f3b07f41a04f9b80da04d207ec6b3190d02fe05f80fc9f331dc437886ab0c6a0af4390839b127e0cf45be81e11be13e5e5e087ac8df31dc41d586f90fad0af63c486ab05793e561b581bd1e013e4e3c7804c9f232abc4fd4f8f8c6a3e32603c30f180d3e363b586ab1e0903263b580c89f173bfc4fd4f898dd61c8a7c3c9fb1dfe29027c2c0b917de2eea6f4cb2d1bd20ffa7c1c92b018e28027c0c79d061a0dfc1b14f7f93d60e540638f7d9ef23dee1878ee29ef327ac063832103823b8a7bbce41137d397e0e081d11cbd3dd6599880d165d3dce1b98c229ee312b42264f6f9632203458a4db19eda0b246d88aa29edb293c3fc8a509ed72a5c1648a409ec72a6c1648a4681931aac0648f0e9ebf3d7c40d881116953d7e54f880d15453b1e7638aa510022a7a7acc819103a2a7a7abca9710222c627a5c9191e1d3d1e1d98dfc9e83146c06584209bef37dc4f74f3d95323cee1c389fe9b3f0d246cf4f39954a0d245374f2f855209726fbc1c103a237da787c76b0d563c1a726c7751c9a21542cd87d89e0f177431a85fa864f0c9c6a54ef98ee2127a763c80510362d32761ca9910362cba741ca9710362c5273dc0c713f9397e4ae80c713f5392626484c70fdd391e54b8e1b81b227ba703c537164523665518a9d0ed61aac37883211be20dac46c4df18bba18d430c49d793ae37145878dd58a6e2c326e2c53d0a662c724ebc9d513ae27626d9c0d913d5367e51882c914d135c608d8c86935b19d402f823c8e37017411e468b935a1c6c345415186fe0e2454483a3154103f60a880fc9acf1db461d4c778b4e1e843f947d586020dbc6698ca10f6116ee4b0888112b22ecc31a86f118ee16ec3ea4d4d862a080c1a04d418f121dc43788c871e0a25641f78dc4805700ac2264d37862a108a685c237014e08e2634c3171a1530de2f481d50386108c3164bef8ff20f5c1cc4beb861a31a25eec9f91b652f0e58186c50dae35925b9cb030da21b046b24b6f8cc2115c3174b6d8f423a0a541c1c9180929e63c586a50f5d29de17682db1ad20244539c0f1068529c669b8c229313) (ReplayFast.packedGroup 6 0x2c2c4008e490f46131c26487f5041e023c04686151a1e3b541f04d0f9a62075c0e2800911e5083657f8a1d1a1e40641064c478ee233f46238ad4a03312242458481202f0e445ee420d960619c417281cb0642083411b50158912122c263848109921e3c3c48d651b422c2a687ca1d1a1e2c0a609c05f1825404e1638bd4a0230e1c5ee420d898a023c264876506160c3c314820c9a1f2bfc8088d0f160d404624584810f56119c3734caf898a132465746e987360e7437487f6a01f0e545ee500d868202e4479500b86fe0c82804c37f0379401e32d86e0a00b0df45ee500399462e44643500186d62a0a7ffc5651ff13ff618280e106693fee06180d111e53fe657580d917b93fde4e98ff5819a2f727f9c55f0b9d3fc62c28575002d3fbe407857f0f913fb60f08cd68e3b1c745954d759f5e35d40484feb86e61db42b28bc49fd30dcc7a28b9118453f9e29f8a189fcb14fc5704fe3819a277a7f0c76d0ed62c42050c0a11e0d3f76591853915c13f663558a64870314fc548431987020c645594fd58a7a278219bc6430ed606dc2198996865f0cdc3a7832e9fa714fc5734f7b8f4a1a343b4863108ae142a7bcc2030679362e3ac874b066116e65be8bb30b7231242278d8a8b7f233c4a185bf080118163028e169d1732447454e5181ca1682700c6f11f19339e59d8b490d562d3a0e3c1c70db6339a6bfca23059e2cba68dc717139a19045124aa58d8e2a9267bc6dd0d92005a552c6db002d2a3e5478aa5166e18f459c4aa58c72190c5a04a8f944a28a431a8a26939b2734321864715b9273659c864515c1265e355860290631fe43cb83c58f8e12c43e443c3949a200c528435d8e821d243d7431d9376200c4d142fd954a200c54c42f796a22cc44038b4881f70ecc54740819f9e3f64534898514ba031c7bd831d1ef2035c0668ee3141e3f544e2819d1506067c0cd8a3114ca0b14357808105ee14f453180fb0f4a1e9c7ee8de705fa0d7c09a806f18310bf61ae8fe1081d03ee1e18a6f078a03ec7ec8a6907d20d841b3839b196e04844188a6d0f12190c4e2850d05fa219e29f8a5a9063346c3e443c3878e265a17ec7690a1629bc0b48a6716ae29aa17bc8a302560f0c1af4081819a2714040817d1fb502863788e0081033f6453480c71ef606ac18e8f79141e03344e280d71faa28c47718a8314ca3f8c529876f0c861abc0ce8415081e0a8c17b8081015a02846bf87cf1fa6298c72e8a6d10620bf41b888670abe3f743da89cd12be245c67b48679ca2219a72ec57f1cb93f8e29e8a631fc32074535431d818e0c747bd4c0d8ede10b46064f7b9ef60c8239bc73d094e1cda7efc121026930463b586b7036a3042747c30f1d1d095e3d283c304ae0d827eec5710afa379a7ecc0d914d6297c40d8fd914c614ec6258a5a9fb714f45314fd9903e1e027ebc6bf0c193f5606381c512893f4e066853d13893f463d3812106c5239e34888e68a9b1b043e340a7807e105420782a3014e15326b7c5091add3f3e06c8a5e9edf2cfc1d48a649b1b39846c688ca9b372c547b78c4a8b1f163c6cd44078f023c9418f80d1019a030c18589b1080e0dec3d482030be237367d7833d03520aa41f147a99c72123c24687a8880f24b410185f1067a101c0d4487f9b9a37b20b5c87f02d50fe668a83f89f9b031c6038e709f9707140eb894e9f93341c67d4fc7964e14c45724f9f8f460d627acc5dd0eea07ac31c861b124a248445a896d1e5332046694aa98c8a2aa268bc1e11a2d399636a86c31cc926a609089a8931b020c4c6429b86920a6a2ddc7710b7530360da8c0c9e370d1c78d4f2186e63ca278cc41b1e31048e00781228dd31e8c3cf87a11ac91b8626284c90c5d0bf637084870dd10bd617a808305f927ce16989f28d1712ec345498d808a263273fc34b1cfd32261a58c88828b1dbc0a24c0d8c8e3032024c03700911f561a387d497df18dc5f74dab898236aa53ac76b14e9147e3bc851e910f1dc44434d81897e360277ec76b1df9374e25f8dd29e3312fc78c4ef38ed63e7a754cb091d513a9e57e8ea69d7727dc75d4cab841e01d202bc057195500561838014986f195461b4d238022348a2e0c6350b81238e36a88e290af194c42b436590020d92761c0451e412b461c88ad09d471dac7794e958eda3a5236cc3930db137261a68ea28bcb0c1c2f24975860a3722004c00912e9048e3d38122839b0b8c0e64a798ed629e2681c6371a050c9e07f83268b231b342c842e787160b9a6e6c36f1b9925a604089689caf3d6476148e58cb22392557c0d9155d39060668e409b731b2472b49cd8f3e27326b2ca7b1b712a265818d6492ab01144aa445d808a117222dc04508b50d660268a88802b1e3c1218358801b2c2c00680149d0313f427f88371d013f160d082089d03238447784531d0121de31e82cf04410126025804910ed3f0e2998b28980720346014fc1913208827dfc6c90f8d1f563c7839d0fa93ef63388784802b2c2c00b801512451c7656e8535163d1a2e38e868a9e5f031c6038b5f81ae248a4c6c71108b613b42eb85cf02f62d7a18dc3c306ce067412e412382460c6c00980090922263479783669f77015c19e8fb3862e251a664c1fd19913eb6176871a9b3b0f04189833c839b07346ce4fa7805208dc0df89469e3316642ca8f1880af)) (q (ReplayFast.packedGroup 6 0xdec52e8a3f068e35b2073c08d0912122c24080e7032b405c51f40e7811a12242458481201e2dd457b81b5041a1abc321808d06d62acc54a82cf098a13243b580e714ba40543d78efd1dd225944af85db1132245c31886290c06078432e822308ca2b52073cb7515ee1dac1068643011a0dac5598a95059e1e041078aab132a12e41918347176a400c32e8b0b15aa200c57984d301cd02361068ab3152a0b3c3c0820f032a28fc0468b0706e6082c52e834707ca2bec5ba8fb915ed0f965598a95041e1e040ca808d160e28fc1b9820b14ba0d1c10686b3059e18f448e8b0b0dd2200c1fd8af3119623344688b79171e220466987b30e4e1d1c3aa85c31e41082e047830b1a62405470e408d841e023c1058b75011a0c2c6988a8303ba3922046c20d04162dd457d863d0f021fe4585880f15e62acc54a82cf011e023452e83e5068e0ea476983591fea1e7481689d30f96059c34f8f1b0ea205a2105c7810ff22c2c4078af3032a28fc1068ab3152a0b3c1078af70c861abc1058a5d068e0ea42748afb176a197456a84d30e4e252446a88ad2045082e2458481041a1c5c371808f011a0c2c698803103be06740cd833d07c61e748188366832b1224245848117561e040ca8b070ff22c2c4078af3041a2acc54a82cf011e023452e83e5068e0ea43ba820b15f618f40f58ed30de20d643ce8beb0db22bdc6f8892112da16fa36cccb70db1082e3c08195160e203c579820f098a023c2648bb50cba30cc56a82070c621d94190902701861b9a0cac263041a2acc54a82cf041e2aac4ca808f1a1e29741a38ff70bee2dd457d820b0c7a07ac4be8be316161ba41fd88cb119e2de468a8cd30442390c1818305032a0014441497d83b22664244808d010a122c240836f17ba0d64063830d01ae23cc4be8d969fef2acc54a87811a1e29741a3820d059e2bdc8208fb98ed608343558489091612048018b0b0dd2200c1fd8af3119a2e3c7ff87b29a1f122424584811757406c6984ab395660e145d54ab39a1e2acc52e8781100a2c2c4088b070f12083c244848b09024044185808f1a6238760188e1d16ea2a0c724c209201938760d5820d098a132457b81df1de6066c0cf8e1c9a1f2acc52e878110222c1c107836b1a6200c45d58a3f203e0dc40ef8359033636725d5cab314ba34c43c0881d098a131c81380c301963ee44eb4ab3841e131404784c906462eac1b58e4915f63fdc51f8ab30eca0c3c6874ab38912122c2408ab29fef083c1918e4915f62ed432e8ad516ea2bdc3c0881d15e60834244848b090230347fc4e4997561e044028b0b0eea2044583820d0c7a1bc40f58e49147e0b1435983710e420d6449f830d16fa40046f88af69c932eac1b58781100a2c2c244848b090239245594f2b818e2f72724c20d0912122c240830d061e29ec7698bdd069639025d5c3230f022014585820f041a131404784c917561d94186830f062229ec10388f30c622bec769834b01a2274a5d5c3230f0220145858811160e1e2440e8af3041e083438b8bab15f62dd45da865d15ee273456a876b09a614ec7748aeb147e0e1419080cb204d2eae3c08805161620445838789041a247451f838516d20c8457b81ab1de52476378863d058a1acc7828721123a2eaa687c2070c6132be0d08206988f3cac3924b758ca232ba57fce491615083657f8b03041a2a5440d903e8dcf15044e9420d8dce2bdc581820d15fe130c2648ff716ea19c439c8735056a0b944068819100228fc5838af316160dcc35b8fe91ee61dac3c4900307360e8c4ac8cb914ba0d645be89d3200e0c4c57d833d067e07840798c4715dd2dd65818aff16ea39945834b75943a2c0c57f8b7514ba40fc40c880115e62c2c81c8d0f15f540e65818aff0cae2ed2687c3a91fee2c0c57f8d0f0dce2bdc26284c7207214ec5778ba515d54106244848b09023e5480dd01b17b940e62cc84511eb13926047808d098e13243fa8e490f460f825bacb0315fe40e456a879316e940e65818e0515fd2dd63738af7143a2bec31c85dd202a40ec5ba8a3e95672acc5ee4ff7891612242408aff160640e43388a1d069a3fda5bacb030dce2bfc244848b090240fc40c8af30a762bac80b8b74a07f1e04581503d8a762bca81dc3731df940e63c18b028dcf2bfc3738b02a06f0ea46c6500fa01e2c1a803c1fd200d1ba6263848109921ba281ac0cd073140ce0768340a06332dc3e5502f86fe1f1a816c30d011a32dc1b14aad955a18c2559c0c701ae2acc479502b82ba175280dc1c503ae406a814c1eb065d03ee18080faa04f07140eb88f2a04b0e2478ecf1d1a61408e4e98ff58912122c2408ff4841b083458150218aee173a80fc489091612041b58bdd1a622a0c80f420d95fe08343738af6a0031224245848106d640041908bdd203f00c480dc0c711e51b9e3318782841b2bfc24584810bee08343738e65901a1e026dccc091a052ed6262808f099218a437085f1040d08361068aff091236e47329019176a1e4c57d4bb58d3e2ed25bfc5dd08a22dfc6814bb5976a343e7028ad4976b406c3c484c5098e2ed45758ba515de407429a8af296eb26642458d310616343c5ba81d7038a032c2128768976b2ed4579901d90321e025dac76b0aca2ed4681501ba03a406c57d501d96162004724875d098a132432b8628a037) (ReplayFast.packedGroup 6 0x276c60689c29d672c6c3b98b0c977b004c5de4e5594161dcc4fe4e498196036c71c4e1d92461dcc49b4d399a722d42700c0330c1d2fee1c68bfa9a93119400b8d489b5f1e7c3d080169b2b00cc3084c2f81e230ba52ec1fd14b905fe018894682e305fc0b880909b272d343b98b229aeb2d4c3b88b449ad32cd43b98b1c9acb2d4c3b98b268d87293436a86c31511358e3d085b10fdd353e6288a06986b07540e18946839f073c61a4d499e5625326a3c3a5057e0fea6a2c80110062cba3f1c7630fc6149262bc1cd05c6315c4a34d37840618b2697c09112fa362248ec9b112fa247261cc1f71871349e60f8b748313020c0c44d0f9a1e14bc29d8ad89a1f2c3429a8ad680b7016c0484d0d9e061eba683cd470ee21dd453344f7810613da67fcd450eea1dcc5304233842e03cc67e87830f02116c67f852b0ece173466b82330221307e2168c1e99ef197c33a845a994f0e8c1ac4c9f99ae189c67f46e98f920f143e38a0b0dd2294257bcaf70ee21dcc5904c9593ca1dc44ee4c7d9756364c4a3405783fa0cf418b8ce91f76015a630c7070cb631824aac63112aa18aa630cd950b95317e38685ef0c6131663648a8898a315d42c28a88986f1d940fe862d005230da623c3d706260d12622c1fb012130fe2848768986f0c5c69b4c1988ca3cac00b8936888f3cac232801712a1110e2238443182b124c609cf2b002e1082607c5ed0ed12fae17984ef1a5d2f7638385ca97970c4c6284bbd84062f425dac01712012eae18a8fb2974701040228528931b26340484b758e921d0443a4b0b8082010c1a14b0795ce19d45174b039656340c5964afb95ca2fec51d42fd95f60bf257fcb3f10062caa57bcaf7168d2bee40e880516692bde3bb8b2895e72bcc6868b5295e71fe44018b3295df2c6c3fc8b1895d70b24759429385262f5235ec779141d1a1634286bc95ab2b7c29c8b209567317c1134aab8f2e0e5c5e541db83b61492002c0051fe12a960028d74814f00140534a95800a303a53dc00519ed29de0028aa494bb001453b4a59800a395251fc0051a91228e00288a2943b001462249f9800a329a4e9c005193d0b6600282d8935300146d74017800a005a4ccc0051ad126560028c1492fb00146b14921800a318248ec005187d23ce0028c949107001460c4091800a02420b7c00502dd1ba62ba86c900191b9e0e68c59128d1b8635a856a80af195402b44c383fa198476e8457195218b42f785f11512130c4a345818066146a031c5730b022a2202bc5e9186e015c03146d98a7a29622e1c65f0cba28622dfc7990f362a222c7c507135113263a587410991134632185fa89931abc3218e12898f37042bd856f151213163cc8fbe898710ec26f84708917341c798448988821082240cb43164a2b8c66a8b3a85f32c5c5038583169d08362c185730b022f72105c313068106ee5a18671168100165818005160e130c263820d15e6203c0dd902115d506ee0dd820d15e6082c0028bf5160d082e10589d3091219d429f8ad484170014583880f0986131c10585cf15aa15dc2988aea841b06ec29a8ad5041614dc4e9420b891219d460941bb800a2c1c24484c5098e2bbc5d28aeb19fa1e0456a880f207902d66818c0b0e3d023e6238400811b222470b4005800a2a544fc83871f261222042c4d30c7615943b68c7c800b13441058a5d160602143c483e915fe08340028a3f059216fc57b8fb91606134410583e9010a1e2457f8b0b10062bcc2df8489098612047d880d101aa11345758d4f0b1d02161068005147e0b241f4808f0e2e021417c8b0309a2082c52e85bf15ee1dac35584890f5e25944af88d5122e023457d86351e1e380469381ab16162bfc401848b15e63ec426989ad15a902361068005147e0b242688b03041629741f48489098a13245de81f909163fec7d8400589122c0c002821715f50016268820b14ba122478f8a7b073a1e3c18085bf15ee1dac10686ab0f5e256445d835306aa257c48b8263011a2aac4ca85dd0c6a3c3c3bc85f9174600940c980b5000a220c0dd45bf8b7e1222268c4891e020dcc78f8a3e8917328c1fd86e9161512260468a1c8417082c2688afa841708340468a1d09161224240820b1aca3c7c51f82c90992131c6d08b0b06163e6457b85bf88ce2c0a274c2c90d663c12105c35109d22bdc0468a1d0912122c240820b03ee3df45ee420b8616023450e81d30642023c24583410172082c1c880d704be365c479458f8a762b52274c76b041a405435587af12be245c0468a1d09a22bec31a85dd0bf22c0c2748aeb085a33f456a44e9811a287426284c7174a035406580db1a4623ca268cb03011a28740fe865f0dc112e635887b288cb035c5ee43e589a21c9a18dc2cf07f5088e35987ae84171204244848b17b9039e18d8362811b2c0c244848b09020234807808d0912122c24090050f56023455980e70eda2bac105819581b20e62073ca7b0f5608340738afb0c7a02341b58ab3152a0b3c3c0819515e6200c58586f1074637b46fe8f05069a25c435989d311aa28fc1ff839101aa05742c741958f1e065457b820d01ce2bec31e808d06d6082c51f8ee909a637ec56a420ba03202320cac20d01ce2bec31e808d06d62acc54a82cf0912122c24085dd0ed63804585820b14f61e3c77e81948417083426384c91b42))) (q (q (ReplayFast.packedGroup 6 0x243e185832113b239044878a83038a277c4ed89c31c9e3c0c3b786af0c86273c0508ddd13b913de0c484f713be422c4df8395121f20344878dbd0b0a1b443e647dd87360ea41d189c5009a0c2c5dd833d06fe0c8405c819b0062253227bd08b031227644eb853b139e33f44e08dfb13b61dbc3ee84f71bc634c227bc9c10e2e27140c689dd0cba115c70487631de218b46fa800b09ee121c84647dd8c860b3c0c48ddd13ba028435787dd138542362268061015211c2845c18913c1422614c8618a0271b5c3e54fdf81c220da7e2c3f7202535263e483c51a913dd63d58f750f3a3f126bbc5751fbd35266bb8588921f203448787c90f8e15d43608d489cef161436e87ca888319a4309860d088239da0c4c1891a11421e06180d1124521de0f58876a10b1adc5cb4e038de22df45d98e02a08f0e544ff4fc587061f2482383c51f89411e3d58b2f1eea15320c4c18920093c5e82389fc831306242868ca5019e0622710cf17170506267d98e210312420e3c087830ce2208a840c391140d41fe60380d10f0619c400c507d980e40f606880c3129d3fd606689e89c43388481e81891fea14ec1ca907a959b190435784d3159941ee67e89f49feb3fd40c4507981a2417e066892c9c4338840c4503d831238a47fac0cd1fe938867108c07201d1f46061892c897f130425f87da81df1424077878319ee14a2301c76b068e0b3c3559002831b0d1c1d487d1031906260c490048bfb17f43a286029adf0d846b78366958f2b1c2934fb9984a115c82f4e7da08238fc5454a33949e0dbc519418981aa062270cc4410c2536ae378903c98f738640098fb88313062480347919b561e443eb4189831231ea70cc79d061a0dfc7dc8321033e06743b4836106ce141c6b7c153024d30ce1b0832101860344600c19d12892efe16786f11c3210020c4cfb3031203344fd8e7d177e34fc6004bbf8b2616644fe8d6f068e0ea43c0880d140a1f445018f491bba28044fa8c0d186627a23e8c7d1177e1d546694e7d819a27ec0c4834707523ecc73e8a090aca1db46a8897112d623545c790411af627a41b58f0120ef0c3419080c301a241d60e2892ca0e714bc4fe5071901a312a73ec781101a28140c68a031bba300629d89f4977f1bc431e8d4b0fa22efc28f4baf8f2a03ec5d787d88fa322c44b688b310ca07ac31e87d11a950f9e32181b50d5e39f41f3860289ef300423c8477001610ec27b8206831b0ea437887db12e225bc45a8865031928764068a1ca0df141c0934da983d636a2836c1eb01f541ae7898330a0d3030c0688910987b071461e50678f2a0d62586c1b7161941960e481dd128d41865d98b7920c1418e17f876716ba0cca830c4571936417e06f905d865e0ccc0f0875519021f5c2c986eb155906260c4905b819a27aa365c4570ca617a47198eef0d953ee61868fb8a0b31eac5978f75143b198c50e50579af218aa82ac03900760cba619c0d1186624b2829c02f089541461608fe8a09f2a84826c34714d5412e3c48e951b5541061608f449ddf18b4314819b1ddd40fe04c816aa04f07744a84f298c121f1a601c30d0c412c3621985fe94a70c64480491f96f22ecc794471d83ba072448845c187520e8c529446f98062c5a0c4cd0903120c2c06a902719fa119c10b878308b61e043388a3f10461c743d58c2b019a11bc5968b0f15b62c745228f750b821abc48f8c09160511be3388633208211bc5908b0d15b22c8c37884d30d5e02d2813c0d50312030c8138b311ff214bc58b503d96fa2ecc30c87511891409e0798a3f183a40f26e6c1f719d217b46e6835b03513eee097836698730e0c3e487c711ce3142244c9b5167619b423b8c390911082e069894680870104021808701122c2c10583e2831306248024d0f8bd61a720c4cfb30f061e040c48657104619bc22d8a3f01aa343a0c4c0d51f6603347dd9027031240c64fe846f8a5e27ea0c4c78301e628fc5dd846f03120442813d027207e343a813c45b147e343a805ce931a613eee18590271f760dfc3ce900b002634c40cf819d2061412659090431645411e29a89f4a08b0b3c7cc5043859e37b251fc0f3147d41065218535147540fe0798a3f1a9a030c81ec0d1084540e60798d4d1f61409e1858fbb06fe1e741908013001617c40ce902720631da41b3902d8ab2142a813c0f3147e3534211502386f6293a810c5dd0c723a8a805c31301e6372c105819b2015407e2978b24a03708344fd405b8626016a80cc5dd167517063358671165617045974189829a06241f15017838207444ae501582a22d3a808c0cd1405403e06180d112b9403606180d1126d3fd66038ff4988b2c2c62283428fa31d443e88618a00f03344f75005819a27fa800c0d5162d3ffe06689fa9ff703345044ff9819a27f2601c76f16751b4e1cb880d18061b4c3cc879b0f9a16142234fc58aea111a6e5c3130416372c19f4345854e3f1202dc3451ff100fe01f805a8d971b2c332860c868b0d140d083609ff30d141b082a704113fde0eb89509feb030c7f8c0d112593eee18589b11f731e7406180d11c713ab675682469f6703345034fb1818603444a34f9381b22c5a7bec9190c0521f60e081d1128d04fe09f887c8caf1e0c3c0865710453c6e0fe830b0be207046e6417f980e05fc1904d378be234da781ca831866) (ReplayFast.packedGroup 6 0x3a5e0da86af0141378e4e3900913c5345e68b8de31c270ea482d4de39a2e378c7094e7d90fa28aa44ec89d0099384e1cd83a3113a0d62508ca1106fa279a38ec1d30e3937a62ee86391c25378e68b87ab088e098c1f4903506fa281c1858d170eda111c1cd800517761e04076878301a2206431983eb073624b45028f790d6635045014d17874614344e390b71a2d11ee013803308f5345e1d189c7075227141cd8b57837a0c345dd833d017200c482e80dc96070dfc8114447888e0e8c75c8a7b86f60df44f44a1d938e0dec4e1444787520e8c1cd83e9088e287453d904f0b8228c478f8a0e94f70c2c53d832092172c0c0e581c103a2242a581ca0d03ae07144884a7b949a07147d84a1d87360e8c1d48447138e270c8608f1f1381111e026830d064200c422380c3113a25140e28a30913b030c18680cd064200c419e86d3833624b2223c031138a270c5dd81c501722532002c7cf07d2378c2238189000a288c1b589d90f9e0fa45988cfd1f6a2b6c59788eb05921b4c59984f706fe0e540268e0b042e1e546f446d3965e1f3c3d5876d0d66208c6438f6117c2257c48b8b02888f378c0028075a146288a002cde31662378c0028075208e2cca03ac7cf07d2378c0c489d9069a29ec0028075148a0b043b689ff1e8a3fa44668b2b171e3a5c63641b382c6215203ac39113fd00166f18b311bc601d400281b5165606b40d987cf07d206ac6988a6314f606244ec834d041e1b4c5999059143a06345968cf90ca217a436286d7088e22740268795120a232c540cb79176603ec68b87d6913b1e6c1868c03190a15643158f8106ce0ab465746d3858229ec1f487cf0312378c4ec834d1572268c578876d06e63d1480188cb119a1a7c35486bb16f22ecc5c78cf91aa235ec596854520523f7c47740059502378c44e8b33148a1f3c1f4850d00ea06ac6988a6314f606244ec834d041e013418089ff0da63a645978d7f031a2cb40028cab02ba10044658b7918fe03ec68c853f01be078458e8b5715b522766f18e9907d21f3c0c48de313b20d3453d89ff0f121db45228075035634c45318ab913462bc418c804d06de0c04059889c80eb1f3c1f4850d1bc629ec0c489d9069a01d4599876d0f124314026836f218e39f41608fcc827f0c0409f50c79bc6431c74c40b3869a25640598b7903c603ea863cde3148a1f3c1f4850d00ea2ccc862804d06de06244ec834d14f61e243b68ab913462bc40c781c51a62298c18080b3113b35ec3d785690ac622745adc8cb16f222ec09fc13f18fd227634f836f069a083c55c89a315e20fec7178eaf1b920ad46bf8bd505061a940d38b5b165502ce180836f0f120d344ac896516f222ec5d988d518fe337c7358c8306aa35443eb8dc901661a263448547113943161f487cf0312378c4ec834d14f6143403a8b330f121db454082c120820dcc7e6cfe9119a2cac5c787af1d2f1a7c3598b2f0cc63a64637c1c918dd2a066f189ff2142291253dcde307462a0418683a914c60e6c098825186fa27fa098cd3117760cf401880b903362542002c1310aea001453d8251051137967e68a089bc714f46f28e9703560fa43e7818913c6378c190830f1eed430e5a7900906b143061a689e0805f1b3c331861319c20a2c0178448a17f28c485ec9eb018e42ee18c8ee29bcb14f46f250b986e6422e1b78f749bcb37941f487cf2115379629e87ab07d21f3c0c48de4a16f0df44df50b586fa3f322dec3910b7a0c82859c3910642031c01881c50f513a5e3e783e90a1a3a5c03a81890a7a379669f8de4a1630dec857c1d9064142b61b583731e020c848488031215142ae8558cfd1f6a2b82855cd3f14311ede1cd8f6f0f6e24aa854cf1f180e3a42853ca01148e0c647c15097a12e281220bc319082d4296500909986323eaa5cdc3191736035c0638426a0bb0df4698819b1c8134ce4df83731a663c025e8cbd10099404e28480f70a4d30c63c488cb119a2ecc5c787d70f5a1bac6184df59bea2932738c0c71ce137d66fa8a069eeb281c5268df506b13a5e0c48fd49beb0c644784d3393862f4618c8e4089ef0e6c1d483a314c6062e026830b0f3a0dfc7c08f7f06c101d68528df509ee27fc1ca818b0d96288c1a680748d97301c74b418b872a0e6c1d483a314c60134185879d023e42641b040759bea429427b81891a6601d45318a23058227fc4eb853f0a662b6c5e88401120a0404082804d03163dd4448818d04522cb432186cb16552f4656d88cb119e34540c580df0206087c0f081eb16ae2cb20c5cbb316f240a45968ecb20b904be2c2901280eb27fc1ca830b1a62031c74c819d0336067c0e483411f5e0cf45e88b2b0ede288c16087ab025e0f8c04182b1031601d43c080050f761f0c34e412f872a1e747ba836718061c5c32186af025e148405087cb165a32143184d339a662912852cdf51661428e6038e98a1430c6474c509f83a2070400c509d9f5e274c11a509b864e283a7bfc0bb213139367bf8a0e897f12fc644908f0eaa393284ccd31008600c40ce8e38882f27c406380d7082d425e52590958632424e06380d7003142464f38a0d0632031c445508f99863222846c01d1ec93cde186836098570c2c61544c59b8213146284f03861605fa727c41f0832180455e4df58a7a13da2c7c5750b1d36f605c8f3718d1)) (q (ReplayFast.packedGroup 6 0x204c71483249b9b074c714832097ef0c2c19e83411f5e02e443e817f20120e541f180dd0546009c11a416981320d244e58a6b069a28ac3e7816908f7074c185832107d237347114169939602640b48b49069229ac185834d145626d423d865b03fa3ebc4e982371cfa31a4715447b93962cec5fb847a8e3719cc4e9871b03f608da38dc67313a61c6c04844c383ee388a23dc9cb01320d345158b4f069229ac18590ad0986272c04c816916920d345158ae30ce62d3c3c4834914d600145268f7312b225945d988d5020e14cc23d8b2518fa0e6c3ec83ff0b260ad4809887d128e07dc11b4c7d99d231f25fbc9cb16862d3c04c89cb069229ac1858b3b069a28ac3508a4d0987072c840832082d3026407f89cb169e0d24535830b069a28ac002907d15c605a433684c3069229ac185834d1456074c19090ad0f121db45fb87af12b22ecc13f835906fa281a5fbc69f18de388a0b4c9cb013241f4571871701fe2d3c3b6834914d60c2c1a68a2b000a2cec673816909872d0c0fe84c31c1d05a631a816907d635025efc3731be9272e0028f4f07d202641a6834921360c2c3e78043000a41647da8cfd042e41f456f8ae115ca2f7c4e58add17ee34c46e690b713e9272e31a89caa16f0df406380d70f5136063208d80a147292c83fcad1140941f629f8098a0b30d3451690591fcf37747f3505987d20d341a4909b203a289c18590ad0eda28a47a88d41151e18ec6fd8a189ea328a44c786b3141a2a2e77a89e6888f10b42ee88bd1812111c1a945ff9f662782192c9530af615bc5448b731ea1026604c83250bfe2a2c7d94db987d242da545c325042e431a2ffd0a3042e2782192d0c9064a3eca223cd0304d217fa192d0c9218e026422380051f7a0c942338cfd15be2b84192800521963d3c41cccfd15c90c9600283250a624162192d011000a119c7a780ef1f7a0c9483f8b4b16723a7c350cf730d6e257c48b8d02864b00143c1863308ce3d3c37883250f121e5459e907d009a2c0c83486af1b722502192c6f1000a1e0c31984671e9e352c4b8896b12de25b445f8c0910ca220420d90cb167a2c1483e8a6d0ede17748348d031be20dac5aa8b030d421ab419281ed15161d6c64184fd1071432e3b68169069d41667de8b211e9e119c593876d20b143268638447000a27744f08fb513be3d3c23389e313b61db40b450c78132428c862c0cd13d60d1c4f350b7a09e28aa851cacb138941a61648f5aa0b32c9c58f816916453fb63c18781103219ea09dcddd1201026609d80991df63fb4808504783ae07144a350239456170c3c14fed819a2e2c6ee8a069f8f03cc6a690689df73bec7d98f7d842e404277dcefb1f663d248084efb91723eca745cf730d6e06d47be48b988be0c2c00287cf07d2010c3c08783103219ec45c8cd7193e080c45b4d818eda10b43558efb132d22e6066853113f9101e2038d30916f03440618424813304ec04c8fb287eb1ad46c041698c6a1aac0b4434f819a280207ec37301f905a63c48d4107ea05a204cc13b0646111c0028f4f0132083c1198cfd08ce0d3c45b8fc7000a1e0c319830b215a3a2c45c4f698ad223b2745c76d13962af457a8f6915b90266002813b1e9e02647fd4d838fb625bc43285311fda186250dc5931b0614c45934461859e1bc40028f4f1a9625bc43288810e4a14c45938cd703c2118430e4099827600143c088190132405245cc7811032405204cc789088e04ec81180050f0618cc19185b70de2352c4b8896b12de23545c7886511023a5445c81691c7a1c9435186b31436106c04c8f95019a3a4c50040998eda1ec41ff856301323a2a20dc41b083e185a50dc0050f0220643c1861508be40d433d48b99d2a1db41fa82cf0f62385450a8a1b069e158c45c88eea06b1e246a5896f11021bc43c1863302d21c9435984cb206a3a4c7ca503592d62e3c4b888d50f121db4002830b0f9e0fa43d883ff0abe05742e885311ff2335c07985ad019a2eec4f482ad21620f8a811c0051e9e408c7fd4fed9fda2c9a7e5cd3101863f2a811c0050f061e0440c876f0c660c2c4e59015819a28127efc37b0099272e7cc86ab07ea350209dc13b13c1133616486af02d202843ca81ab218504ee1918447000a04ec1078fb519fa0d3c4ef89cf116e085c4ee84cd13a2272c6998f698f121db431d8d4b1a8225ac35886a3171e23b43c8c5630f6104ee00289c1027613367a789e2817b300c80480bd0062109209dc9d1139625cc22380050eda1e246998f6913ba37744e78f8f13be0b3c3238f4913b61aac2168a751f1a321c26a84cd0dea25644b2895f1766235447e83ff027631e43c84f8f90322ada7b4cd330eda1eac18587cf07d2010c2238005203a277c167863d0de23da478286b3138642cc4df4f699a660b3c15e863d13b635046f1d0b10d66270a68bc6f11f1d30ce3598f68888f0ea41cd8d17088e17044e28a6d061a0dfc3ce8c32888f345c1d1839b000a0c2c2238de31fbe0c7c1ac830b169e3ec43ce819d06c13f7e1858bbb067a3d3c076819b1f9b03444a74de3938e278c1bf879d1f0200c41b080bb033a2532223c30b1a2e111c1f783a3073600146f18f79202a0c827bcc30b009a2eec698837f067a1e043c180f301da034440c8633164e253c5a58f7903ee2d14516853115ca37ec59e8eb98ede) (q (ReplayFast.packedGroup 6 0x57c0b18105044e00ec03e888d03ea360c20cc419083e17e24bfc643059e1db45188a3712fe360c74a87ad0ac623a44778dab0802057c0b1885c9b57190c3b688cb119a2de460483371c9620bc07083050665360e4ac896516f2235444c84011ce6057c0b1908f10a92f4e08d816b0c0a3d2409f837317a61aac694c9cb148d2f4e09f836f009a0dcc1b58a539a6237740d58031214e2f444fa8a3b018e294a5e8cfc91e6104fe3c482cf0eda02641fd88cb119a233c5bc88bb17662e3c68a87d701fa3a5464387b10dd61c6434f86ab0ac6227455e8a4713962994852813e939728041c88d3103ae07147c1460582d6046c1d183a9009a18141b990bf07460134189839b17a113fe321876d12ca257c4b0889911fa245c4408e73044e392c393804b139621542b4842f105613fc28a4bd186d62eec698833d1bba02e40188203117314fc48046058752185404c84070c0a299432888b90d3e1acc7468cf891730ea404c8615080e29942f482cf0f121db43e787af12ca235420188b90c8e296c7198b038a662982302c0990c2a101c1d1804d0f9e3d2430248b98f121db43d7896511323c1437581050f6f34a431544078d56101a302c3130736280419e820301ae1eda203c2cf0f121db43d7896511aa100c6e4895f122e22641d583a90c86392c0828227007618120b5c11b080e22e44e0413d8f1225644b28bb311aa1f5c6a883fb07fa1bd409e82d302d522e604c876d20463d2445c898f141e2c0c6679003009a2d9618690ac96070b2444544078eda046c04c840716062d941b5837306de0134066907713d12d9616787890eda02641fd88cb119a233c5d98b8f1a2a1f5c64386eb0d3e1aac38c889d069d2c0e581837306de270c5e889be96070b3c3c483fb119623344678bb3171e34543eb8c870dd61a7c355871913b6227632885e91c8a33e2203c3a9080e384c4e2440787460e6c08d8005009a0c4c19e83e920ba26fc203831f1139247e02782268d07058c6e4804b119e21c468a8e1f02111a0626d87228a3f1e2474a83a90eda328c6a383fd0f623854169815f083904060f583a90f121db404c80050b6e2c0c75783fd1b92057c42e88e1121a040448f8959190e1ec42b48bd50d021a0c3eb897112de22d443290290a3e187c072863f08a5247e5bc891f1ca240a2080c76d0ac61ec44ac8b79020240a2581c7890eda232c4668b791766247c5c790290fae1ec407280e30dee15a42b18bd285f70a2c144824d05f5272e025804f1ccd26de6768b651c7904fe09f804c82d330ac501411b82d2046c5168b4b168a0634536411b82d21db43c4811b141e28a451383a91a9625ac5c780fd1117279c342ca0d0722031c4858321061e222a08dc1690eda02645818afd158a2d0453483a903d6281408d85f710fe013407d87d5060222bc5bc85690ac622f45c788cb20823c043c483530d0a321a43fc30d06fa272c190411b81320ea45a08c2d140a07ac5628afd135e1e243b68b3910fe17745258e9f136e013407d87d5060202cc4578b790ad2158c45e886311963c043c48c871d82046a4dbc0c7061a0c644db8320985b40544ef4b038eda02641678b0314ce30b459b8d8314920dcc35990029b07280c1c88a831d8930b650183a9059e3fa43018a491e0230ae18c8ec496070b3c0c6863d0de211845188b0314ca07647ca9043009a2fde18690b096071aac68b80a103563e520b4c169145a289c51486f10f121db41858f51215a1ebc4ac8b7d176609fc6a5804d07360cf40f08df1144a37ec8588a19141a18ec2304169813205a45a28b410eda286e50182cf0b7a0df41c8804d14920e8c4828b9101f916f61858d311d8a07240e2819b166e292419e839b1fd105a60b485bd16961e245028ad1149621fc6fd8fe493972a0c71b49b78062006243fca8f16721b4e2ee903a8b7b05a404c82cf10fe013436980ff0a1a16f44e38b3d1bf626da4e3c63d1d7116f61898a4f160616f46988031038a037405c8dca8da70c4c378863d059e1db47cc846109d30c4c23790b113d20df4805446f94024264523446186e613a2046c08d03e105a623081691bf62e320b4cc4d151e0c2c04c8169019a0344061846f067a0e6c3698b4b168a2cf4167876f10fe3a5c0268a4f16063f2a369d011140a0b3c15e8a00899b0b3c6f5446f813211bc5a58b45167a253c167876f1d2e066c43f8a4f1fbe34c2237c4cd08de280a266c6d31f2911be2378d310336006449582cf1a2d11be3b68099140a0b3c3788d1720863c1402686b306f6291a230c00508be3fb42668c4d06160cf41cd845f08b6026423780cd1df618fc4e38b4b08c21bc43a88a1b1b05271e5028efb059e40d2266c00508be3fb4626830b013211bc06680d101861334541892c899b001404c830b08de1e0c31981e108be116c1b5831f099a2d2c5a282cf208601345818f7907360fec4658a1b1b55133677d80cd061602642668a0513d2410c858804c899b1db43c18633058230cc502446f93c6277c4ee876d1a660b3c31e90430de2271c6f18f0482d3278c4ef89dd208a276a04cc005139605a47148098889b30b42264099939602641a68a2b069229ac0b480ff0f9e14341f48b4908de2d0c0fe8bf688df0d34515834914d630ac52687ab061637341648b3b08de1abc31a80a1099a06ac1d190c29c53) (ReplayFast.packedGroup 6 0x18e474b4cc79362427227bc4f7166930e63ce8c38816b18ec05a4b0b8ed6331a16ccb0b05b132be25d903e975f1dc47014b7f87662eba04ac09521192a964d88aa491b318dc5bf44c583aa2362192c81306490e5e1cb84c490ef0d1c43b4131861604c2586c76f1619328631c8da8977b0c545de49978ed6265a61ec3971ced0e0e1c18d7697bf3b6484d4b8b86f630f2040c3870101071e2f681c6950f0e2460349b988be346a257c4af20a50a9e1538cae92f30c2c74741cf8bd2073a446c05904691a2672c85148a3f033428f44978e421c9424b84da8a3f0c4c3ce837f1f020d840618b0b201203440ce848d024e03c44dc429b808203e404841f589ce02ba0cbcb8b00722d2404c8dcb111a1db420c81f5041e00e456489b31602293450381cb072225e41ac836f1a6229ac180829b02be058c28f8b7911761a2407d81971905147e46589590a3d1a26180878916f222ec5d98c7f06aa320c6a887d7076a0384344497981321db44468419007237d2446c1f507520e8c1cd876d041e00e41ac8a6b061a281c1be8d1d168637d41b9808d1a262cea20cc3730592332c07e43ad83fa2c820fac039169e00e40fa8b4887572a1c50241f5807228ac6e58ca108320b3c3b68039013200142db8b43020a07d44668b8f01fa29347ba81d906de321c34f8e871c5907d6820908b07f504165a185e9140e2c044d982cf0eda0e6c1d183a907560eb41ac8f75061a0df41b980fd0d663f444b2896111aa22046e484031c2e217444488f9020a18cc0fa849515121e94473811f20ca18320fac64709b61c8c37589791c5504164b28899083e041473781f488330b3c3c4876d0072026456489b316022cec6738643080e223420c440796020e8c2038bdf06b12a165cc8a849b9700e44f080391f6501c60388946994300e45a7803919422d22543c37306de2a1c5254ca1807228ac378876d0072026431e8461185a3dd220ec76d1b9210746bd4c2d86de410a5c5c039169d2a1e84a8a86947b1db42b486b50f5925ae510818d14c121d6185837306d634cc06680c30642034436dd07513d11b1e3788f8d059e0232302cca118fd127e51e89f487db183456186db0d8e119209ec66b03a60fb201cc03908ce04f21a7d01113b90b4e1ca8fee827b00147a7813c83671a7c681413d8c0a04f20c8c15f0365023631a86f10d561e2464380c91a2e3bdc4ac82d3057e12ec5be8bb3093e1f5c01d81910752023209ec039027a2d2c59c834f0d43281474f865f980e424a1a7c34f042e2d021a7c0390d4233f4570413d827a00e404c834f009a197c59e8f0110ea2bd455e89a707d209fc6f6897112d63d8c46a8b8f1396147c532465f80721dbc527865f042e2d1232fc76f009a0e8c3ca803913a225645d987d70dd614fc67e8adf13ea197c7a98a3c949f01343ca86f104fe18d44b5896f171e220483489d1149e28241c88de493a31aac78087ae869f083c1f48f1f061a0d3c59e8a471ec61db485680fd0d66400c4b28a6511aa3d141cd8ce91f550d3e1a78cfd0a7e085c56f434f8ede3c7c3788635069e282431a86f10ede11844f4434fa16a0df423080d7215104f601c8dcb009a30b401c834f027a21d610b8b36827b0d3c01c8f7d0ede0e8c3ca8099000a16dc4f1897313a221d4699813c869f00e41a78cfd17150d3e1a789da971709fc4b58b8f0f2a1dbc43a8b8b0f2a09fc4b58b8f0ede21d46048d030d563fea43ac9e31a6621d26e5ccfd061a3c7c6e580cd042e375c5a58ae116722d043508a4a9baf083c5018dd715ca2b7451d90ad0592345a6ebca0914021a844f44dcd968a400c5334dcb93c6273c4ed89c30d42085c4ee4dab9496410c5244d8b940a410c5014bb59e5611945da4ced9a3227f201cc0051e9e00e2445c8191f1e1dfc5138663144a1a844454c2b82be2f525cdc98513d62e6c5184bd3916a037c8144b99940630ac5244a3d818e3b7a51bc0c7063226de06b89369307362c30d40398072181680e80048237057c73c40398072046c6eb860492ff39c45044605807218144f1489f99f237bc31546059ff600e608d8039145230b4302837306de292c0268687a12a2812302c61503e629a47a48099075228145628afd135e1e243b68b390c0a356c35a86a51496425402680b302d61ec446585631d5e37247178ea68c0b0ea43c4876d01321ebc5cb900312b2257c0af816305762de45d9891710ba215484787d7127a10cc0db86fb0d0e18020f9c76d1e92377459c8ae1139a10b474590a282d70c043c48b7911762ecc66f83550fae35442a3889e8073046c0b580391fcd04fe1a9819703e500e63c4876d02360b3c01c84bb098233b44db896b12de18cc3218b8f11022bd407e87230bd228f434f8b98807305ac08d86150c0a04fc1b9836f009a2f4c7a480388b6b14cc521441f92ca226408282268833171c20086f502be058c20f904b0ac61eb201cc46f0d561e24167876d0132190c2e386ef0dea25fc20f8e950f5a158c20c840102be058c75d8417209600e401b803b0b6a260a20cc6430eda026446588cd16f2302420c888d20aa260a446c2cf0c86234444087270eda23346048e4b119e34543c485c70dea107c3d685631d2a1bbc04c80050b6e14fc47788ed11d2223c47b8dab1cda136a20fc643059e02644b2895f11aa226448b84011c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc3b185f1084e2a24612843b00aa32621c1c20311e1094e082837f0f3a09fc0cb89b5000a03f412983d507a60244503857f02de1f2c6fa83ad0bd22f0c60183830aa6028c2e843ad84c61e741bf87cb0d3e0c2c38b850d167606d45e88ae311e2031c2f8820316fe300c37184850a15094e07e8197020a09fc07f825284ff009c002819701fa0d3416781050f5603fc2868b43075a0d6413f897111aa281c200857f02ba32aa1d6c19716860014082879d06fe0eb41f18a070afe1f2c1f5cbc30b4a163a1f1c2cf1676271c6fa43ad832e0a8e71580fc804f0e8c1ac8027073600140cb80fd020a1f3c151812f86fe1e7418580ff0a1a0eb42f4812f0e9a300c284850701ba2f0c6ca43ad86fe0c2c3ce83610e2e2cec503857f1fa21f2c34f88e7190a2a2461e8a4d1e4606d45e88ae308ae18c42f888f08547009c082839b01fa03fc0cb825384a6281a060c0c12059094e7c080bf1e6a23c2013c3a306b20e6c0028197061604141bf82a3004d016e23280171c71009e082839b004e065c167837f0f3a083c02d80f701f23e045a18b3b138e29346c782530bea251c60180d720dd009e1cd810506fe0c2c0028197004e0a8e0828a07025f1e742bf8fd1025e389c544402787d6083c22e81970e2e19e45a181050736065c167837f0f3a3e0459d8ae3138e29346c780bb128e00cc013847684673804561419781fa041401c8771032e3d3c6f941979e9e37fa082c717032e1dd43e781051a0e29ac4c283e901fa041438b81970eea29ac5ef87cf1a0e29b43a082cf046617041ac841906de28c41fd88cd171e0d745ba869f14ca076467c423381fa1c5c0cb8775020a29b453583e917be1d041198419217d08ce3ba89eb06fa0c341078a6b0f9e33fc68387410e2e14341cd87d31fa208cc7b786510bd238cc52d864708c228c40ec83ec84671dd43a4874b0c8640ec85f41058e2e065c3b8874b0e8203f43e783e9061608cc5a78d391686041451581fd18d20cf47d7887d075a0d6478d83e306de251c15882a317722dbc0148b3b19ce2b8c3198d26875b07f446c8d0b0cc238b2082c717032e1dc41198b43169e1d3c3a080fd0a1a0b3c1a68a07020a0d641d1836f08320fec52688cb119a0e4445d8b8f19060d7411f869f19ce17a40ec80d71d0e18444148448820b08cc38b819701fa2d3c1a6874106a2041420c8df4820b03f438b81970e922d3c1a682cf0ee21d041d68f75020a1acc1b98cb8875b03f41a68717032e2d3c3b88407167508ce07e8233075a085c7f343ad84661c5c0cb877101fa289c67e853f15bd08ce38b81970f9e0fa4021830b0e8203f41a68233075a0d641d18ddd07d627d457290b3083228ea1f5c53f01f90eb611980fd069a1c5c0cb87411bba0eb41f580c701ae14fc572890108320c6451d43eb81fa1c5c0cb8233075a0d343a08a09083227a45fb89cb06f61aac52943ad84661f3c07e8717032e0eb46ee830b07360cfc19e80f704060fac06b88b887d703f41198ddd10590eb607f8bbd1caa0df40638d3100623872119c0fd069a1c5c0cb87710e821f3c50d8d7481fb03f46e587750ee21f3c11988b714d508ce07e8dcb0eea416c07e8dcb0ee21f3c1d640fd9b961f3c64a89e10fba372c3ba89c513c203f47a7823281fb0fac6e58775138a278c3e7830b136203f43a08359074626fc20c90b313850fae6e58775138a278c69987cf07de1d241f589be81fb372c3ba87710f9e03f428f890f9a722d0c81c8a6a8a3f147c1d68a1c8a3f083c1d690c481fb372c3e78c9513c21f746e580fd13c23d3c3ba89c504670fa44df83951a6206ac48740fd9b961dd43b987710f9e0fa407e851f046634e45a18a6b145603cc0fe8f10846708cc50ecd07130b085c50742338466085c7e38a2084672bdc51382332105147e07e8dcb0eea1dc43e7851f0e961d243a08717116e29b4683904d1e92377453289cd14b61aac60f89d0916f22dc1d6c3e90616010c1d6451fa0b6147c45bcd3920722d0a28fc3e900860c341d6c0cd1caa280c09cc0f31a9a1e0c45b8c9e81fb0eb46e587750e921d3c3a087cf07d2278c4e28973192a27841f78043061634cc4df83eb009a42cc4e180fd1e42256445d8355190604e4120851f0fbb085c4e0451f8c8e3ba429d8cae87d70df469881ab1c82360454189da875b372c3ba87cf07360e8c1ac83ad07d6147c67f8985019a31ea1f5c7dd13c10eb66e583a306b20e6c3ba87730ee21f3c1f58a1d1c260c4c67a833d075a288250ec9c5192a3edc4e043eb9b960e8c1ac839b0ee61f3c1f586330c8e0fbc1868a1d19ea1e0c8264a1d8f062c921f7cc9513c237744e743eb9b960e8c1ac83eb0fa60fbc1cd87750e82143450e8e130ee61dc43a087cf062633d419f833d164e2c9459080ed04063c142308f8d1c3a1a7c5218b1f03ae33e250ec35913c627142308a1d16ad04fe1808795027e03ea0f3cbb316f21bd40f3906a8e9b17a461f90648a9313f42a441cf8caa073a27dc4fb0e9918de15b863687cf0b141f344478ede111a5bfc5ef1b512a961628cca89ef0fa427b40958eea2dfa01bc037012923661898aa48eef1ddc46c418d8ee20632650c77919411d363a68e808c6f0dcc7e243e78ede0f9a223c637088d36a62488f7a9aef1dd48304d1b86163dfa435c77110d5028631a80a09997) (ReplayFast.packedGroup 6 0xb3c2e386f51b061eb42af8b830b02032c257844b125a12b40e2824f051118162b580d90a6e27fa2fac56b0a722e122f5c1bb027e0dcc1b58d310b1f036406580db0db5159e0658fa8837704fc02181bb0ace163c07f88730e32116a2c7c567037604fc2c785f48b931f3c67f8a231442283c2cc8349206d163e2f585c90b1e28622e4c0430b92163e1f48043064e163c70581670d962c74531837d11d603941ac86051ee5163e34c83e9064e1f3c67f856b0b1e19e234cc3a91b6519e653189ff080e23ac36545eb811a1b4c7de8fa08b9314e45104567837604fc2b386991709159e3e783e90ace19e438c876b144e116c7de8783170e2e943c08b410c6603dc2c985c90d56036c5c18c87126210a44ac895f19d22ecc48b839b0bf21d2c6a845678f9e1854046845b0ace17aa34cc1bb027e1a642fac5f50e33085c369c0d913cd1a6602180ff0c2a02342a98fed203a348c1fac0db019600620ddc13f170a06ec021813f01fe0fd436988730d3215042e646999d861a62369c5530bea3e3c34ccfa10c0636ca2fac0d914050fd62fa813f00860d343b587cf07d219e43c0881901b2281435582cf07ea321c0d581b512ca34c44f488d506f6329c1fd46798bd6185e32b845a8beb06ec09f804301fe0c2c06d80cb01b2383c49682031405159e80e8fa087eb1dac3558f310ace321a0ddc043069a1dac3c4813f01fe18543b8845b037621cc2fa8aa71322296c56c83a901ca40a44578b7911622e3c465896d0f5e29e46e48eaf07ea35422fac0430a7215aa0ddc13f170a04fc30a845b041e1f3c0dd8fed0bd506ee02181bb0aa517ae2808ba51bf212142a58e208b9b03644ff458f8b3236322b5c0d913f9154e2a0851f8a722c720ddc615041e3fb209fc13f0376147a2a2c1cb0722122a203c76b06e6421209fc13f0a3e1dd43a480430a8a2c645888a1f161e297c2038f868a8b1b64021451f808604fc01c8d56898f1504587448b86420c3c5574407869a1dac1b986b71d9104fe2038fbd027d0afe3b586b714e104fe203813f03771dc43c182171626009c0dd413f841e010c1f4803913362ba456b8b1916222c543c4876b0c821aac2458a5f1e160ea420c8a4103963c7c7ca8359149e27448018b9712b20afc09f448b80722c643b58b15041e0c2c10b90ad0d8e2c4a203c043203a101c245802700722ce45148775036a428c534448b96322c4450f8b150ed606d4355834d059e29047c58a5f08a3333c53e842b93f60c6455744078b6e101c3a0874b0ee21dd42158b1514522d0453481f3169510ae0138ad716322c4450f86ab09161342203c03915d22ac456b8b191622287c58a89b90f121dac3558f311122224c5d98c09171e26044cb8f730f5a10ac520856b13f6151477f8d510752297a1f7c7cf1d66009c6c943ed8bd63f5a105c0c504150fae22886f10c76185a01ac03508410f8e1678b21075a29821eac75f0f4a1e9c1e9c4430a350eb63c483a90bd2194465188cb119e2de45d98d150fae1bac31581e106621d1c801869f0e3222721cbc2c1059a3ab2069c0d30031094e5bc86eb20ad010e12980d5008505ae3b5877507f6400c46586b50d4a05aa15ecbe3059e0af4532404380863ffc129408d8ed61dc404643838c421e740cf8e4885470e6c37585c684ff18e43694253808631ca0c5c2c10c7a04e637887710f12118435987450e42171c49f839b18a500ee01e803b0c35010e3e78dcb0ee21dd4021890f13c1010e6e587750ee61dc401387cf07d2062c02181390f26325457b87810f062064337845b147d04e618589df164604e45a0418b94d6341c3c98a6882a31a640d385f4827f046c5bc88bb111204fa082cd771f72164c3b18e630fb5009e0a8818b004e04145038395049728ac60388f0832f1dd45bc8bb31e2634620c5c027020a00e43ba8e4c82a3065c082830b004e28ac097ca07072a031c0bf40fd8f9e0fa41cd83a3031501561cd83a90b823e04186879d06fe40241b0803101763002013c02701fa015400287751fb5015601380fd020a1f3c02a87751a0e29ac5fa865d10cd015601380fd069a0b3c08287ab01fe1f3c286803914d60ea40c68b4300aa2c94503857f025e0d64655879502ba10044658b79176603ec3ec87d703c20f4a097ca07072a1c5c186879d20121f2c3a68df511e21a7c6428b3b0be2066c1d68ba680ab14cc07e4027859e041407e87170f9e0fa40cb80270ee21dcc5a1812f00aa2cc4412853f115a23346048a07072e29342648383090101560978197004e26d43b88b430f9e34e43b980fd069a0b3c08287ab01fe143402a81510afe32ac0ae816f080208144668c0904962934264853f0901092e4da816f040a0e5418584c70b9a404c82388f10be2092c0d44151832e281a02ac9b506161c5c286879d06fe0152097c027032e1dc45a187cf1a720c2c08280fd0e2e14341f4839b074605441ac879d025e209461c8d48804f009c002819701fa0d3416781050f5603fc28689b504fe094c1ac87950546281c2bf8cab02ba05bc200820511962ecc3ec87d707a7164c3758e2d08ae2ab2129c27f032e26d4002830b020a03f438b87cf0a1a1e741bf825300ab04bc1ea83d30122281c2bf816f0f9637d434f8c850706015457183ad07d62cea1d6c1b517a101564da84ed08ae3b742e88ca90c62)) (q (ReplayFast.packedGroup 6 0xe4420c8a40827302546d681390f2633f40f946db86fe1f4c3ba80390db51f4e04a837d19fa36b450489fb03e627aa2fac095008633f42fa43f9809e0fe2097ca2b061604ba0bfc30b02fd135616081b516e1025604a84d48f6f0e5406b80c7180e25723a7cf4908b51d1e5419092898f2c4c58a818d14bd12be013803914521dc455d8a26812b025473284ae87f30db41fc44af80861d3c2578747098e14fc58a44c7804e131a3a7cf4f01291d1e56b802715c11d163698a1e87a71d7c3cc879b07a51cae29c89fc8df335a401c8b0e87f30b041fc8aa88dc30fbc01c8b148d53116c43946999dda23c232bc789172a1db41fe83fb02be058c15b885910ba24242a985a11885188e06d80cb128d185e6a586f905a9172618981d31a6915563d985538d761aa4477451f8a7e2c5a274c36f07461dac3c488af116222f45c7896d06aa29e46438d7b1aa2151c370417f819605fa230c30106de0e8c3b58789172e0ff435a8b5a85bb009c5a4820f0f9e02643b88d3906162d0c7ce81fd0cb6118407b82dd1cfa08da26acae3008614fc1f14095812a0f8c04a8e2d008511861078f9d03fa196c07b829b1cfa342a1f1cb1707ab0364503418b8f1209fc6fa4095808602540c58b3304a71504572425183c204f20c5c095027f04e41448b188273009c80e8b4a812b025409c87cf07d2420a09cc09504a21e2409f804301fe1f3c1f4818b06b20e8c1b782530e3204e4439845b0ca217a45e38823130e0f8c73088cb07aa150452d43e38746298c5118a4507aa232c71f41398e320dbc3e783e908b217241f1813884a71f3c1f482530c2e14045d18b87174a37e407b854b0aaa2e0c2c084211e1a303a0c5c0ff0f9e0fa40c582530c2e21ca1f1c6510bd22f1c3148eef10461cac67c418b8f9e0fa40c586570a022e8c189845b170e2e946fc80b90a961e9c5c185810ed217b421042538aa62b6c2a9862283171f4c06c8f1682731f3c67f836f074604e47308d8d119616645bc8a61125e2c8209cc51f15b5025609f846704a204fc021818b06b204e4369836f074602547c782531f410f563ba8a8084a71c6416783fb119e234468a888104a6135452d4253859e17a4328804f0c8e094c79840958e320dbc1d187cf08b6341c7a1809514ce2d0418082cf1946232c5bc8c7f1a32037c5c383e2812b1c641b78c2d08b61c645348ae103d614e404a84e9209104e60c5813f1e8604e2129c2270356078444f4139827e1e0c1858f490c66094c545813884a704fc7a4835906de0944021834d04a636ac77a8d8a84a70d3422d836f0746098c71f874f11962b845a08bb30ee235442c98539174a41220c5c251027e010c0c5825306e636cc1ea8b9908c242421eac6510bd20f5428cc0d913d111860c68f431f41094e7a1825287d728ec29c8a4284a71c641f586510bd20f542308a0d1452283c16486b307521dd4651900311961d1c1298be488c319442f483d50e321e242308a6914960ea43ba82c107f6232c5bc8bb31aa21f5c2c986eb0c5218ac22c81e10a022d7419744618ca217a41ea8bc70e320b3c2308a3109ab1dd41d643d5861a076430785170a320f543b44461859e17a434c83fb0832233c1438be51a2a013c32386eb0f6d0fae38c87890f9e341c1f58a29144e283c37883a90fae25c446a8ca3059242421f5cfa1061a1c643c482cf07d6118456f8a4914ce013c32381d91946036c06588cf1262345412785ed156511860c684cd14620e6c1bd80db019625146c781c70f4a1e9c6f343eb859e1f3c68387190d660fac56f8af91582299c6e686470752328c3a388cb119e23445bc8d151102339439384d519110fae35982cf0f9e341c22d8789031a18f4378888714b6118439085930e8a24fc5d28b7d07d625aa38cc3e906922f7a0c5c13f00863d0c38c83130f063d245fb8633031604e23a7c45b0f120b3c26683fb1492232c20c8bb30e82354456a84e98b262e9209cc1391451062e2fb867906260b3c274818b0b7a0df4501471986260d343c18f4914522fdc3198139944e283416481388db70df44fd42518db604fc021825106b20e8c1b78d5700721dc401387890f9e0fa438c8b950cae2cb2128c2511aae1e241f480390ee21dd43a78a6314ce2f7c3c98b950ca20dcc5cd474f804e1e243e787190fa61d3c5ca47d393fe0df40638d311506409a128cd5707523f6c1cd82508e9f0dac1b9900a84a314f412881308e330fa41a6853f21551b6e09f80430db60d641d1836f08ce17d438c874f143e297c3e98f4316291d3e7a187928e333d0c0f98719143d07ce013803914521dc40f98b408db7119c36d85f50e9d10ae3c98a5f162a1f4c1b9842b14811f4e167877517c60eb45894793804e00e43ba8a688e9f3d0c3a78a1f0e9e1c641b98bf714811d3e01386788e331e2458a84cd1e922c4a36dc3a90db6297c013901d14d11b6e23385f50db6287c50c8027111628a236dc3130bee3d0c33c8027059e27ec1be8f4909d2062c2de467990fe28122fac34d20b2287a2f5c1e11df106ee06580db129d04fe0dd813f0513036450441bb83763e1409f41bb83760dbc1ac8b6503760dbc1ac837306d604fc02185eb0bea0a24257c0d913ea15044ff444b8b023d02144c0ff10e614041a6876b0f123b0c6d980d9139a3e841d4877512ee27c44f489f70d56) (ReplayFast.packedGroup 6 0x13f437d85dd129604fc661408b808600e453583490eea1db40138789160226cc56490511bea0d641b780b3020228f46bd8a7902d6158c15d82cd1856118200ac0fd012a147401c8b17004e2d242758b3b01ca2d0c3b885dd140e022c5158673020a0d6400a8a4d03960b9411b81f711e100561b780990eda1e2401c8b0113662b240218c231fd20adc4ac896512be22ec5d988d511fa35441fe86570322158c27e854712960054184882b027f10cc63c410586fa092a045c771013217742db80390eda1e2458089b31592025422f90510c7237d41ac836f0116232c4668b7d18122e3c4318b0d147a35ec53c856311d2237c41784531a55022e1b786390ee202642ee80431b923abc1fd8e2f020a256453c808a820b025422f803913662c0442e88e108a624341b787710f1222ec5be8bb3173a186c6a886f703ca16841cb854706ad03f604a8039162e009c5a484eb167626d41cd83a307520d64535830d01ca2d0c07e8a2b18fa36240e8871a81fb00e40c540e588ae3b7432c8d3708e211e44a3843b005502366918e2281171e2401c8b0113662b240218a3d0839015601c8b250a66010a01cc09519fa00e436980951bf6010c09f808d0072025407e80d91c1641c408280ff0f9e21cc22b808b1a0e113c38c8501032a2a3c02a80e5059e0594456835911961e545bc8bb3175e1f645338593158d039659c8a6901ca2d020b2ca8f0f9e341c1f482cf115a232c46788d111a62de45d98baf1a2a220456089ab14ce2cdc73981e7097e024c0258165191a13545b880650d3e29240d582fa8117022c5974105807203f404a808d032a377408287811a620c2c065819701b62442082c0951bf60654046803901fa14040828095174604fc838804301b21e04698830b13fe0e0c1ac8795032e06341fa41978a02067c3b487990f361eec64b8016831b036416788ad11962ecc6a58a02820b0e6c1d183590f3a0c4c310815106c103f604a813f008604146ee80fc820b288c29b8a2081fb023404a90710072036402180ff012a00e422e843d0f9e06542288cff0e3204fc0468e0b020a03f40f98e07059e06344568af916422b044d58197166d07ce5308a6914ce16645df41058f9e33fc38c8b1d13462ae457884f7165e35fc5958a63032e100207ec3a913d5022e596818d14c5015602a808c807300e409f8095011a022c8388043095e0d343d58793098e2c3c52f8d9b0cba0ea43ba82cf115a232c5bc8bb3020900e604a808b011a12bc3d58195008603fc3c08d3101fa1e0c4068dfb1bba00c431981f301ba00e46cd8b1116263bfc16786f10ee229043578aa50e86171a01cc02700721dc45a041f3802636f2045c043011a04fc0ca87cf0df2022c67f80391ba9022e07f8d310616383c045819b04122aec1f780391f2104fe7a7808c8273160428d84371829023604a87cf07d234fc09f808d03e503967ac8de10b2624945e98526811b02540728195008603fc6d6808d06de0dcc1d58359061a04e46fd80d91402279c1a682cf057a36cc0c68b9908ae21ca15ecf991bba16f209cc0951b5a02341d5802706de0d641b98a1f0bea29044fd8eff14be10ac20c408d812a377404a8dad027237ec1d68a8f011a0af47d043ad812a04e406c8dad032a34c46fd80cb01b61f4c1d6808d0f1211dc59c84cd166d11de3c4876b20a2112c2668a1a889700640e28a4a875b0c2c0ca839b07462eec19e8359068a330209cc139012a36b450f8b15075a377458944198eea10621d6c2cf1a2e37ec58840e5875a0394302804281cb02546ee80e4832f190c0cb43e58ec617c422541979196233c4688b791766065c0f38d15110234643778e7306063204182882f0b3a167c41a88e90d5a0f92072c04301fe02540ca84510e3236b41d6850d08ba0394274843d8cd210f423b84710152036c03040e58d8e1e24021836f06e60d646d98a850ad60ea407283ab10d64242274ca8f0d8e13a4046ca25144e023451444e98f9e33fc2db80430c060af41ac85c116462b1457e8a6916720c042748d188d8f20945a546038f120af45a08b3904fe425a15ec6c7057a299c3018b3688a334c41858ddd1c1e022c4b343ad808603fc445877313ae1f3c67f803914be287c0218719012a36b437082cf031a2c4c20c83ad08563c0220cc039143e0b3c1d48fe116221064355845114811dce0ca804301fe34c418580311c1e066c7c887cf00721dcc73d8e1c81170c2c707808b055a22767068bba832b025467e8194898f1e4c2634195832a0dfc1ac8043072a02541b587830cde19744f3834d1b15208e1648a288df31f3c37c44af895e287a0f9c0950f9e07ca0cac781032a02543e783e91c0a208a445c7cf1632359401c487f8a5e288a412ca2d168a063453647db8f122452363c7cf1a0e0ea47b78a6d14ce1dac36341f387d234fa0cacf4f03e602546fd80951b5a065474f81950fb60d641b580951b5a1f4c6df809506d620941078ddd01b228040468a02904b1e541d1836b0fba0b3c1fd88cd171e2454523839114011f764f38391141906563ed83e904c606523edc36b012a36b41be8a7b1402282450282c91a2e377450147d3812a010c1a68cfd1bba2894516898f1452289c547876b1a8107ce7a780951bf607ca36dccfd143d07ce2fa86db06b20e8c04a8dad02722c644fd8b151fc2))) (q (q (ReplayFast.packedGroup 6 0x23b433f878b1e46059443086eb0fee07cc2ab801104aa005c093809100de04ac0f7c0af09c6139c56d406980920b0414882c7059200141d382b703de14cc29e806883df1db40b581ef0d761eca15ec39b032e01a40c6885d02d6155210cc35114220df45058a050942281a034c963061a0e6c10e819702d2063442e836306c2243447c81130b460a3c2a9853f09ba086415e843100d2217a15ec2bd04350b366a287f084332174470853f08a6086c1cd818d121a168c4b18113051e154c4ac8975047e24f449489651152210c4b082630a1a23bc33f878b1e46059443086eb0dfe0b3410c877912be245c4ac8b7d0eda0cac194861b1296193428881b90c010b3642a882b031e07ca15ec959061a0e6c10e816906c6044c4ba8361032e21540c682631056063c15dcd5503e50ade1d3804905820a4416382c90eda00142b1856903de25644b2895f12c2210c4548533033f159410e830d0736065c0b4819f06c6044c4ba421d8f46086e5178b35169a3ef45a8419f90ba24f42b485630aca098c186876d073614340b4818d06c60d844778553047e19fc3c58f230a7e143c0cf816510c21bfc3bc875b0652086608480370413007c13b41658bb6177c2f1816509021da40608209042628bc67e8ae68427351462d42098d96288a0cfc8550736067c41588470bce0424196875a83e73a6471188030fe107be16082c705920fdc7548ea703ce18dc4d984a112f5079e56484a1142906be3c387a30f5e28bc5378a0b0d6e172459f4195835e288c0ca8a28835f1adc0d7819513fe298c2e48b2a835f356c50285c914d1065640387f0831b2ae45678ab5031a2b120b4c35106fa02cc5058a05031a27fa09dca51149a08bc50640b1948a290c1e18c5a809301241a681f32121012653d830d073601241468291074a100c4668c09171e07cc8488df50a7a14fc0588bbb1a620cf405c8031033604ec10440b1946227ac5318a5b01d60c646d6909280930e6c00281f3212201241d3853d1bea14cc05882cf080623346048b8f01d6294452281e7148503ae53d807d0356076423786430d562c2a058ca7b032a1a1c03e81c5056d01f669890bc809300141cd81f321220d4429e8533032e01241df8cb1118637240258869119e21c408480df01d62eec0588a31217627aa024c005073614f4299819703e642443b68df502d201241678403119a2e3c0b58e1503163a145ea84171d7501266fa8169000a0e6c29e8533032e14fc0f9909103de0654343807d08de086c4ac896512be258c46a8049080501f633181af1799012648b884316fa2de415a853d000a0e6c29981950d0e0d443b6807d02120864109821d00920cd43a585fb0d3e2e2c15bd01d1d31086e0b58a7917aa15a435a87b282d30014191853d073607cc8488a7b0eda14346e4804b059a23344678b8f10e23454084832b044e087c31981ab0efa06bc321863d15fe05a41e18a4482d30c340b485e919f208cc34f87af0f0e0d8c6c7876910ae03020d7cd45166a1e145a64119956a040e4018c5a80fb245c47e80050a6614f442c89090b4621ec3b68103065a0cac19480e1035e046410d828f00fa15a435a842f0eae1452147c78d0ac6152203ec9170eda2f5403e86a50bbe1d6c288860083e729ec78f8c071d22035c4f441ef95922b3c5628aa703db2004625419f8606330c51c8ac9159e2ad40cf8ac480fb01f449d87870f163aa437e8bd51d4a3a9c6508ab517ba2b020cbc9b31376268c18e8197133d079e4018196833f20040cbc7a318b506565288a451496290c3d1818d900e316a0b5c76d02d5062e2b484b882d71e343c84165941627fc5028a0317ba27f209fc0bb01b90416519810186e6319207ecfff13a902ce53f837d13f902661858cf4812b0cc419981ef03da3442002c03907aa0012045c79d06fe1f2a002c039162e009c5a48015011629ac3ba8e290009022e01c8b17004e2d2400a80950f9e281c1ca8325000a1dc469c8b430cb2115c69b88f0802b00e41ea801480ab036c065804383ee251a00ac039162e00545038095004e2d2433280b3002a00e45a78b1700720264021805514d60d245038775217202540138b490cca1db43c48b0113662b244788c6f01161a7c2a187af12ca2354299865680ab00e45038095004e2d24332805501671a64526405580721f3c02a847b145501560598099007242e404a8027169219943b69041119623345d98b8f190e1a7c02a80e51dba404c5a185930ee23542072cc6f20ca38644a340b38072010c1a682dd1455026601c8027169202541cd83a307520d645358313140e0df47e888f1011719942f681c90b220fb4544401580722c5c00a8039000a1dc45a1877514d602540138b490cb21f3c69c84571a6e388a00ac039162e009c5a4809509d62cec5a780550a3a03f400a8a6b140e022c5158099149a37d40e5839106b2238c0598b4308ae23946548a8881670c041b780391456009c5a48a4d05ca0254339804306921dd43b6878916022b242ee80b3119623346188b7911762e3c43185630ad239ac6b840b386020dbc02183490f1200e458089b319460ff471781630c2e0b544b8828f117e0d4a04cc77500860d243b680270f1200e458089b315920dcc2038c231fd20adc0af8163032225644b2895f10ba2ecc46a88fd127a1f5c32b847d0ac6) (ReplayFast.packedGroup 6 0x745288a0b1b1e047c5af401d94f602c46c78df5003a27f408f89b6803b363c0818e988007006c1f9816702c6057c00283e900060074299839b00ce0d440cb80511961019e18687a314de282c19e837d018e34c4018819b1245014614a829d04c60c343b6839b016e04641b1836102ca007c03386b300a205ac1fb818b11da23bc47b885100422ffc4a087210c8e01a2033c067067a049c03d405192c222044b288a904ea09c40d580510e421c8c323849909b6008442888f880a305946988066803b000c00d83f107e6059c0b1815f02ba0e6c00283a50a660072024c7a31fa2047c3f883610a1635540d38768803b0c8c107876d032e2164429883510ba2154484884d0b4600743c387a30f4a1e9c5678b3514162d44594800d06fa12542be8049169a1acc3d7895912ca257c4548899122e008411f835f022625d473f83e70c7a191c59f8b471c662b9a024c8191e2900760cb830d016e04641b18361022608fc028876d00920c0c0d681e304e22284453819912c23312001c01b07e6059c0b1815f000a0fa400185330039011e06b8e38803b03fc1cd8263008e007435983510eda065c08c8cb1052a04740b583f7031623b464888f7109a00845ff89410235008613a8271004201aa08ec295053a1acc4b289611152220413a82710e46008424c806b109e23dc08dc53f00d1000e00d83f307360e942998005008e059c0b1815f032e046c0018190808f1e8c5178a0b06fa3cba001c19710ba216448485a3008e1acc131830d0eda02dc08c836306c2044c11f8049031e3554001816b07ee062c476400380061acc3b68965115209d47b28569093204746924047832e098c1868219043a04b410d836306c2011c089823f031e0124028c55302d60a3c4b140498eda01240b583f71ed21eca024c95912ca25d4454882f04ea0084138401b8736001407f804904c6006c1a4834d00a201e2096cacf03ce2b12093c6971e4501ee166810880a30c346c3805100f60d8c1b0833d01760684791848f006234c203dc35106fa2844505822f140d01e61a4871914d501a603d829d0d0101463d187a50f4e28bc4de8a6f141600340638ce901ae120a00dc0490eda006c20188cd171e05ac1fb807900a21acc7f587af0f0e14cc002806882332b2455c8119159d01a620188cd17fe0c341cd80b706c208fc13a827100420d8c1a883e9024e059400f812d11de2144463806900d504b67928ac8824f100c4668bff061a0e6c05b8361047e09d41388021032e234444083a5074e3d9404b87230e4e1bac08ec633023a1e0c5a8411d8f0604265988d85164902de1a8837d0166282c4ff8103140d0146299805080f31db42b486bb178901a603d8079077d014629e801b080623345c78049061a1db41cd800507d201a40b4836306c201440b2801f013635143c0409b85ee01be62d8b2480cf29ac1098a6080a30c341cd80050eda012400d8403119a2e3c034816906c6044c0c6819700a20fdc0b588cf1a2a232c5be83a512ea019c5e287b10d761adc3a4875111da23a446e8927126639fc37e853f08a619240f5861e80cf00143b680490036100c4668b8f00d20e6c0cb805107ee05ac2b4806680d31e1c3d187af166a2d345a886b71e862cfa033c3a7074a100c4678d1510e22344465830d073600140b48363031a044c47788ed17aa25d447b804b0a7e1364084809b0656019c10f81ad106d0146299801b080623345c7804904c61db41cd800507d203fc02881af0a7a007610c830d06c60d8400f8165003a084c17b8c5a80a314f41d383a5000a0864024876d0036100c4668b8f07ee05ac47d8bff11a2233c4658263061a0e6c10e8197043606341b18361022608fc4ba8047031e01445e287b1057a1aec3a98b6300ce1454012826e80a30c341cd8219043a0d84131821b008e0954008836310e2157c0cf8093012204740a489ff13fa36945034047861a086410e82bb06c1006e299801a803b0864186821d06c60d8405f801f003a06846238c07141d007e68d8a6e803701a402482c105220b1c16482b504c6001400d853d04320c341a8876d0736143407f821d032e086c0b2836306c232c409b8143196e02ec00e800b0022095412c80dd01220484096812b002e139c0578047021221bc47d8b8f0f621ecc3a9869f096e145200ecd55059a388a00dc21905220ad4131830d06a21db41cd850d01fe157c2b285630ad208740cb821b031a0d8c1b08cb1026e050c05d806f07ee23b449986fd02ca14fc289850f003606546aa82ab0016004404880dd02f6285c33c8d5a80370fdc47688dd08a6059449388ef111e02ec11f8113061a03fc1ae87af0eaa1d44028801b000603740f88fd1025a04ac00e810910da21bc5be8c090c3e192c2fc80b70022068412a8259002e120404884e71a8a176200ec01b047e011c00e801f04ee229448b8601016e004412a8259002e07d404840b79c4624ac6fd890080a323bc4258051021221b443780b717fe049a0b2c13114c5049e477885116c601ac0c782771eaa3b8a037c30d043208741b18263043602ec1b0850d01fe25944b088431152042429f804700de06546aa82ab0d2e002c008809101ba3f44096812b03de005a037c30d043208741b0823f00de0074104406f808e0c3410c821d06c602ec1b0823f031a086c13180511092)) (q (ReplayFast.packedGroup 6 0x2e5417b81a111760d4c11f835502262de43b68a071662201c6b38a4d032e2c942d589b5033e1fdc0ca8a890d261c345a1877919a6418c1988a2b01ae1da40f081cb0a1206a421241a18eda000c465895907f638bc08d41978f1e15f403981970f5e1a7c67381d919c220a415a823f07f6370c1a94157969e36ec08481570ec21e843cf81a10fd21fac535800306021e3c3b689b5140e2a240d387af0d3e06b45a48ce71ace42bc52641ad82d213944ca873a834f15f44b2819711aa12a481583fc8343055c535819f8212000c180879f0f421d843c7876d140e00b454487171ace15f45268073032e1ebc8578ce6832f25644b288bb11aa0d5467883fc82af0424037815714d5054e2e5870505620f840b7815302d22a240cac5071d8d055e180878f0eda0d441f480ff136a281c59285ab0fde0ac41f0816f02ae14fc11285d30bae149c571846908ae157c2be85710ece13e45a187b10faa016c3bc895f14561a3464e90190eb504267cf835902120f6429e853f169e26d45038a6b164a2cc457189210b5605bc6b085b70eda000c00289b516022b244d982f71242024c6fa82c90d660fec46588cd16f22ffc5c7835d02d6062c70a87af11de1d54428833306620084071c0e3052506363f7870500b605a62be8e5a82130c3407f836306c22edc29e853f164a04245988ae305561a5c62d85ab100e326c388411b831605ac4f94003800a000c0b4811b030f14f4579411b823600145a8417b86d60db43744169800a046c671811b000a000c5a9812d141502e605c8e7c82cb2d3c1178a2c827f1fe46dd413783b22fe202dc49300b504b61ca8e5c823714cc08d411d834a004c770411b80060e6c002850d01fe14f408d8827023a275c7a78b24823b31747998b3082372d3c7928b3282331ff472e405b9e56016a04dc643036a0882020c1ad03ca1792016c79f0f422d245928a0700822a22006c16b16c5000e1cd8005000600343b08787005a2a341ce8a6f16a20014671833d03c2001404d8a8c8083201c2d58119008235ca08cc4e50afa04da029c639204206d47e0891a805b000c1ac839d07420e7c00687610736046408d812d005a1c5c09f833d03c238c476889ff023a014a09fcb311da228aa016c12d023604640018359027e050c016816390021e02016d07f0059050e5118a2908aa19bc29d8a18827f36ec096c12d1e4a38aa09bc7f50baa1c2c0b7412d82360464001835907420e7c1b7800d0f3e1e841cd85ab1e4a2a245158137025902c60588b42826f281c2be82cf069a125458089b315921d7c3b0876d0a7e149457184df08ae17445a1815d0c7a100c4668b8f02d638543418bd4826316ac62a412d8b5616dc3b080051b0e1e7c3d08a8916920bdc3fa870b1ae60a6c503812b82de15f45c4411b87360464674811b0a7a3a6208dc39b023233a47928e228233000c1ac839d14d63f6c006839d06de1db41cd80ff100604645078b0310061e1c2d5877d044a1fd43198ec30c4a1bac534845b059e33cc7ec8d0c82331dfc33a8866801b000c1cd8359073a00340028ce3000a29bc1858b51067a07841ac878f01370dbc00289bd0eda1eac3c08783103218cc5a6809b069a0b3c50590b314a21acc3d78965083e2f3a04dc0050a7e2c1a006c00306b20e741d0839f0736026c08c811b001a0c2c19e81e10f0220040298263023a281476888eb026104761c88ad11da20592029c34d0f1e0dbc3b6802d1da20b3c5788ab91346291435987af09fe259459588d51bf6100c56d8647083d00b63c7836f0eda2cbc5258565172602fa006c09b02320474016800d20e627fa016c26317760c2c28683e901fe03dc3c0890b100234c41c880dd030e00b44f3800b19fa3e8c14d82e300a613cc25384871e590476185809b067a2eec08c87ab07d20474006839902ca34c405c80310336049e2978936801b003443f8a20801b031c006411d97761eac28683e901fe03dc08e83991e3904765dd80f71c6200361858ce90019046e1cd839d1fb6046607f810310061fcc2d7889d1605026e503809b1b7502fe1a68eb4813729ac1ac878f06de02fc71585b706162c044d98ac90eda1eac002851d18b601f404d8807069a0b3c08c869f19ce1ac43518e230bda31bc3b4863309f21a0c5ea856302d6258c42081d90d1104663d78bc1016d02fe3c7836f0eda00147158a4d0b6e0c2c58089b30f56147462d81090136201c37586b305921ebc4b2896111aa22043918721017e28ac6e48d21023102fe185833f01ee02fa08cc63d0c86191c5a18b3b15c6136c386874d1d0e125437240bf8c660c2c68e8fa316861c4431a863b0d1a2cec0728ae2816f147408486eb0e4201f431e86430c8e2d0c24080b18406388a03eca2b01ae31f2001c39b00062c0403e853d15e101f60028b090f461434081880313ee1e8c186837d00920df46c788c880f71cac4fa40698aae2f6a033c31901ae3b3200dc07d03ae04fa006c0d71dc6361c71c40038a7a000c1b9836b0736001400d87a3001a26f459a8a51141605bc126812b06bd007629989fc80370e6c001853306e6001400e4003800a006c0ae8167000600341cd85330039014629c8900803f0c3453d836106c60c8c0b2801f1bea040c05f8bba801b29ec3d187a50f4e2cd45288a0b001a0c642be8073026a02ec5af401d94f6) (q (ReplayFast.packedGroup 6 0x84002808d169a2d445678b091376000c537807515e61db403d8093145e0c6c46588cd16f22df45c7818b1c2a05ac47688dd0a7e2b9c22980b31c662cfc5ba8643122a1d4400640b394de2d1c683863d03d6260a049ccfd0f06119c10b8ae71a0a023e59f8d03168d01d601080050f022d42006c021000a2d345678b091376000c18d86ab00f6233403a8e4b0bf22c345c780e1085e3854006408d800a00845a880050042338c00280211b5a3f4a03dc0031236245c46a895f023501d646588cd16f22e3c1998755122901be3558bc48043000c07f8021069a01e403780750ff208bc401880102ca279c5118685008e28a43b6816706b21e3c79040759b7603fc010834d00f204bc0b28a0704960df41ac878f000a0e4409d876d00de000c2db807505ed01be0108079069a03fc03781651e6604ba037c02100f20d3400180ff0eda01bc03d822f13ce288c342804702ce0d643c78f21028501ee6dd806f8f021db40108079069a000c00280ff1456281c125837d07220d6409d878f00de2d2403ac1071e4101be503830b1f4602344da85ab00de34ba010c02100ea04fc3c08dba80eb001401087fd025a3c9450340459d8603fc112804480e7017423a402d8c7a2dda010c021005a01267928da6804300b403a802100923c946db40498eda000c7928163008e0d643c78b951dd62cbc3598f271209011e18589b10f460f5c1be8361023e34c40ce8046804314cc01040459b5a01ea010c0750eda00b428680ff004227f46db89eb100608947618073140a01c450082cf06b21aac667402180ea00b40108dc5008a3f6c10780030a7a35fc02483fb11962de429f8adb1d9620ec32e890701be0cbc0f0862d0fc618ba024c20f0eda2ae457889a3165e35fc59683fb0c7a07ac46588cd119e2de45c78d1519a638540c5816b1c860c141818b62808b2004017cc4b0db1008603a876d005a000c2868803005e01145308b23059e0fec46588cd16f22ffc5c7818b02d600843c78301122a334c58f8bc71641008655a8aed1c2a324442689a1133e200c02680b3061a28dc0248a4312421acc04987af06ba00843aa833101c60cca022c02d00ea143407f807106b203fc401822500e61e3c022877d0c6616ac3b68003000a02dc16783fb119623344688b79171e220470a818b02d61ec448a8e3d0abe299455e8da50b9e0c0423f815d02de132c669893b051a1c0404740b781fe200c11280730efa16ac3b68a69016e20ec7f240b7841e19ec5a0846d1fe61f52039c8031db62f1c22d402f9006083c001850d01fe3b0c6d6822506ca2b645308b21009e07ac31f80730f1e0c046688cd3056a0b0445788b3148622f4604883f07220d4c65f823f035600bc14181b3163d01ce4d08803009a02cc3d1830d146e290c02482c100a60f644908b1f02de13c403986630b4e1fb439a86bf0d9a306203ec3d7067901d603a802d13ce14fc83d4075805a1db4001807506fa0d643c78b951e4a23ac51184a1165e0b2435983fb172231b203acf250a7a01d2028c0c700a101c63d1810310061df42d5822507b60f643f780450c4a2632016c071005a2d3c503837d06b20e44526807d0a6602da07bc6cd0cca1cd205bc0030f1e2e54598876d000a2c942d59041119a2e3c3d787b10d66157c5a482f71b2238b203ec003140e0df41ac878f172a2cc41c88a4d0eda0c2c07f8a2b1f4601f428e808c80fb281c4da8b250b5634bc0378b4905921acc666406f900e01f2016cb4f140e02dc1be8391149a14cc00183590f1e2e5459880050eda29ac61d82f71692281c4da83e9164a00b42d5806f0f421e7c3f48a89035a15f40b486cd1b22057459d83f915c502de5038a2b06fa0e44526853300060d643c78b95166200143b68a6b18760bdc5a48301140e26d41f48b250b5600b4037875f0f421e7c3f48a890afa05a40d68d9102de1b3457182ad167631845a1845b0ef2111c29688af16d501be2d589b502a500b6001878f172a2cc400282f7005a01ba038c071169d01ce0c68571171101c66dd8533164a01c4503824b136a1db41858003000a16dc2d5807305ee201c16783fb119a23445c78881016e0d643c787af0f621acc673855f149a23c406385ed16da03dc1ef83dd12fa04a40b78f9a81ef1db400182cf07f623345c7878f0f5e1a7c3598a4d0bda31bc3198e1503162b24580816b192223d4468888106161a0c29f8ae3092e04dc3758daf0fed02de50383510f460f5c08980b680e72c942d58a07049626d4185810900e60d641ee897d0f1e05bc03e8b49059e0fec4668b8f0f5e1ec434f86b319ce157c52681d90baa01b4056828a80fb26d40b78b89025615c4544879f031901ce5038b250b5604241ac878f136a316c01687f518ee01f43cf8717059e2a241fd857d119a2e3c3d781310d3e1acc67380f901ee336c526906500e63384649813482130f5c08440718a6601c208dc3fd07f6057c08d41138d663dd2084c7a30fe501c65a7800302121e3c5ca876d02ae00145808ac91366281c5358b2516620bdc18085ab100e359c5268197034222ec1aa8353022608fc0cf87e10fca0654544867f00e223345c787af0d3e343c6734071847e29344d98b0107fa0fec6a382b5059e0644515889b0396091c0638281031e01c20cfc10914d60c04001878f02ae2c0456489b3000a) (ReplayFast.packedGroup 6 0x29740c64367977a063202bc05703190d9661b818c86bb317c0c6435b92aa06321abc5c303190d1630a834486ab31d40c643519b4606321a7cddd03190cd642b818c866723940c6433190760632197cf6103190cb67a4818c86573bc40c6432993f20632193cedd03190c96743818c863b33e40c643099d560632004c61500110c1666a818c840308040c64205840a0632181c627031907e60fc818c8407080c0c642fb88ae0632172c70903190b76387818c85ab1c340c642d38e060632168c5f1031907f60fe818c859b185433d42c78ca2063215ec65b03190aee32a818c856f19840c642ad8cba0632155c65303190a7e32c818c8537185438842958c620632149c62f03190a46315818c851b18b40c6427b8c52063213bc707031909d630a871484df17bc0c642618bd2063212ec61508b9096e30a867684ab185422d425196b20632126c64f0319092e30a867c848f2f1c0c6423d8a7a254211cc9b50022001c007823d047224e211ecd2d136908e60028f2512450876001821c845f1afc39a4225895213d2111c92d0022390210fc04f1b310876557892c843703640088007001e24b210cc01704c1084e7ee89de841302ec0bd41f592322452034c069133906be3c781ae83e7135c0f7c2d10e4d07a61c68fbe83cf1594610419f86f207940bc88a31106067a0f2c40f082a0bcc44141a18ff630a20c6ca03034206320f1c78d0ac21eb20ecc6b318d506ce3ca8bd6835f0dc411141ad86421d9411941a196860d3c50180d903422c4a0d3c30d1a25068629e8ee6833f0b7c206419784f60a7c12e4195882a103c1e58a9483230dcc35b877a803f140c28b801e831f0c540fb888d123906360c680cd13b9063654e800301b22c4a0c5c22f0089007e3b18505003e1092075cb8f181206d4075418980be198411c41878bd233ba0bdc557108905be32d8c371a3905ae40d8780819f2c540678a0482d31e5c6334165887e10dc609415f8ec617cc09c41578926005c2328f2b0842109428d41538d7209e424e85fc82871bcc0f4861c8283306c09fc63f123d04c60988a9f027e312c548413f9c8e401c09ec53f139104ee1938ed9142504de1be89ee825b04b44f74131a00e272470d89931cad04b68038df7139104ae3c586a50f5902de18680cd01860c8401880b7033a24b205bc30d064200c406180cd0f460d9c6b784850ab202dc496412989de1cf208fc25f0351046e1db835502821f6208cd0071391044e0028b1b00062792084c35b0552096a083cf4f0f2e0622082c48509221b8a081c79d0f91026e162809a81d71adc58540e38582208a05bcdaf1bbd02ce3cf860681271e842ae408d83a6199c11e407b87ae0f045a98005154501d6185833c808b0124799800c80372004022400d801a1b4c03a400d809201d4006800301fe01ec00d8d230a8a159a00dc5010f021e0c5d18cf700362e9203dc00d00f6000c2a28a0880f7012403a800d000601ec1ac808d1e4a15147058f0113d6023e1ce830107fa232c5bc8cec811b03fc3c18cf710e501ee78f800c80eb000c50f80490f9e000c67e8ad70f0215045f440718dba3162033c5b112ad012600183e280371f7c3f38ce906163922006c00d0036279a022cc4b156e1aa200dc0451e66006a022c00d003601140248a0913d20dcc35982c915d623444408cfd13ea01462698bb10e4d012679289fe808b006c00684a11409006e503800d8006003400d87970091006e00d800300a1006e022800300350116006804500e2019c2508d5b16961abc59e407181b200340018b190942011400680671fc2000c1b983e9162a3dac7928b0f19721e3c023835880cf000c1f484a10cd60c2c0e98fa31f4a07dc5574045800601143cb800d00931fe471285830f6e287a022c04500063f3a022c00d008a000c024805181b22902024c0030092036458c4049800601240b3837307fa232c4668b79171e036407f8a1f005e12841ac8b1506021e3c359891506ba2c441988cfd04a101261ce8359005e006a022c003001a006c0228359020a01247928a62809303fc7928b33148a0c041ce84a119fa2cbc61d82c90e821dac1fd8b2b119604f45bc8d78808b000c017c37d018e122c06c90168037036450f400d9f26000e002801b16a2001400d8003001a2a341b78b53104e061c0bd400d80360014505800500362d44006882705a6001400d8ce2801b006c002800316a60dcc006402186de27b200fca770c21006e00d8f33140e006c002800306d604646dd401d8a0e16c4293401b803601245a7401b80060dac28680ff06e60dbc1ac87a3061a0074191804707ae27a400d8362803b0074001836f06b236dc00f853d2141007e001853d18c5007600f800306de0d6407f90b90a1a01c400e800306de0d64010800306e616d2010c533146d007e00f8da7000642e4400802f003f00842db8003000a0fa407f837306de0d643d190b9008a0f5c00f404581fe36b47618807008a08941f5831901ae014451b4021a03a2d3a001c021000a000c5a8834d145e33f47e9400d80ce2942001c021000a338c01080051f8600840028b510b6e02345a68acf161226ec001800d06461e043c18af30eda01ec03a8a2f063623345c7853f15ce37ec6ee8b3f168e00b448a8a510f1e03ac5464075841e085c2338d05011e2c1a006c51d0b6e))))) (q (q (q (ReplayFast.packedGroup 6 0xe4013820d027b401c09e8a90841b34041e94027801207240ee879d07a6013444b8039004e08343cd87990f56262c54b8f5712ba2afc0618247197a275426c8b1514be0fbe1a58ed2806b0f4c01380090f361e643ae866907de182c795803487df0f4c013875d07dd005600a841c89f300545b14095802a025201bc015006d0ef600a83bc89ef005427d44f3802a3d92278c01517390ebe00a83ae89db00546444145802a0512275c015106513a600a88ee89cf005442e44e5802a23a226fc01510690e5e1cb81fd18d2116226dc43d09b511160c2837e87a700240e48e22863b14fc4f040278f321e6c2fb8dc7112e002430486d71e56119400b820d1316009c49c8bf320c9002644b80050f361e643b0875d00123cfc5508d5d0cd633aa004c0090ec20c741c48320863b1e741ac8897000a1e6c3cc8aa11aba284c52a8131200e1b5c4e4831d1db23b4a004c897000a041c5508d3100121ef41234107871234c2004c8970ee20014106879b0f321d7469887c107120e540048611020e357422280dc841b1e6c3cc875d088608341e98610841b00c410681c909bd138e1c487cc841b1e643cd803109c6182444b8f2b002e001449c838909ca08343e644e5902216fa271c7990f36110c3ae860b0f721dfc5e144df81960e2a1e9c7bf07a513760028d5c89b30024812447788ee1282260c0cd0a7a270a23ec0c701ae0334238839108fa36d449c44bd8ab2156c3b4447d819a11c4066800301ae031c4a683911b6911c64e180031469020604089ea87bf0f7c1bf81fb00e910de2408185033d0ff617d8470855b11f4048803f090211e200acb01097a2ba41568ad30f0214ec00a42ad8f0612f457484d9160a1e0400a85650eda18cc3378669055a2bf457a84370d561d247cb8e8881671404059826107f9005626c8b01089610fc00a44bd81b227da25dc47f09260bec199816508e100565498015161110de26c8b05098212f425d843689b711a43e644d9960213646808a9289b32c040028f331611114e22984970e5a1fba26ac46f0fdd0b96048822305ca1cf204ac77901290b5e15682d682371e5408d421f8c7e087a150c7710541050e31e8142817f0dcc05f418b81fe062a0d9c775036504ae3b5812a81ef138407b44cd8b6e2082263c5b70b1912fe2db8588897316dc2c344b78b6e13ca257c5b70b6512a62db858a833f175c0cf44a18ba2067a24ec5d5033d12662e9819e892f173c0cf44958bb2067a0c0c181033d06160c2819e82e705cc0cf417582ea067a249c5a5033d123e2b8819e891b15bc0cf41838306067a242c4e7033d120e278819e890313b40cf447f89d6067a23ec5ad033d11ee2d7819e88ef16a40cf44758b4e067a237c5ab033d11b62be819e88d315ec0cf446189be067a22ec807033d116e2bc819e88af15fc0cf4455903e067a229c577033d1146409819e889f1ff40cf444b903a067a223c80b033d05f60be819e8883203c0cf443f9006067a21ec817033d10ee17d828c886f1aac2ee8d9e86573dac58a42d785f60cac009800e84a30b8c16b8090821f05c40fd810f182d05be0b7825088630b841c2840c88570bec704442781da2f2a212c0591239108618b9032883b39fc113804b106910663758294833f27fc0cf900513b203646dd8b0e882f19b466c44038e9e040a189c31300f90ff65b68442833f067c1fe4401868e0c6a150c7890c7a1acc16286f10b8d067e0cf85cd161e000c79e419f833e1004595419f882e173458780031532100c3b68419083a3cec0cf8e57154a0a820cfc5cd161e000c54c8f3b033e0a8652289ff1b6a031c7fb82a0833f173458780031532105c20c8403083a1db4810891712be27fc0cf8c22883f0d2c836419f88060dc45528359033e2cba20ec5cd161e000c54c8ed5166910662e68b0f0a7e0d3c56d44178b9a2c3c0018a99144627fc1c386ca88130b445d6831888072cc42018a99000a2bcc3c0418b841e062a203cf4d19f5100e5998d01166110065418e9887fb40144ec43fb84ee1fba1fcc1a506790fd602c811087e70b4418a876882df05bc02c837e84db0dfc209426b84da09ac39043f1881229cc1f243ef887219a430542a186420c3c74c40ab881e0a840a580ab0121006606880c300310c66009824f063235ba0cac5010ed1001e0038194833f001c0cf41e5800e079200fc007003d05960038164806b001c01a43ed800e1c6a1d1c007074502f600380bc87d7001c2204383800e0e0a0b8c00702e10f9e0038e4887cb001c54a43e1800e1ea21efc00714b10ca6003832887b7001c4e943d5800e38e21e1c00713510efe0038420876f001c21343ad800e12321d5c007091d0ea60038424874f001c2a8438b800e120a1bfc00713310a960038994847b001c4be4239800e324a111c00711e5086e0038cac83b7001c4414091800e0242081c8c50f010226525838b01ae031c849844b180901fe03f892c810f0dfc081407f929a000c06c895c80e7253410e8938802319cc2778072801f076c294400784360044007800704460044007800700fe02240438bf1047208f20c6c6150549054630a8150830f061c0c640b3816606320c4c189031905be0b7818c874b185470843a387ca06321d0cf9d03190e7e68e818c842f085c0c64397999206320e7c1cf03190e36777818c8707) (ReplayFast.packedGroup 6 0xc58b8a2b02fe0c2c0028b5101b23ebc03e825107321e5c0148e0f07ce14046074029954200145a8800713c20c2c5158003162e05fc00887171f46117c12d80428023001c008802880870c7c7d2402993c2004e0248aa0802328ac009801115c5004e0fe82b700ea0f2c1bf83e51aa5004651580070022004c25581fd008600a4185839f020e0f341e480db0196383c1f0850105a206a41f9869b04bd00a651581fd00ea06ac515800708be015c59d8043002219040098a4d0d5e12ac1ac81fd07360f345a8879502fe39f4014838918d22d3c69c876b190e0afc4ac85db176635ac1ad405783fa015c15d839706fe30d46854043800e147c4f0402986e204ba009c1fd00260dfc03a40138e2e004c15d81fd010607345d58341067a0f340148c69128e315c0df82d110f2029405481a90e260a542908523008609f4053805900e21ee43e184bd0ab9016636f84cd09621282021c2e7140d00a60fe81cd1756383a009c2e103fa3e9c1b2823b18d20cf41bf83cd0792017422c828d052609bc389401194562d2415e81fd06160e847d783db017208da003ca2b00262d2400381fd057a00a2003ca2b00262d2402c8ae30ce600a40fb81fb00ee147412e8043000e2a840028b5102a60c2c1f6820b07b6024473e81d109de00440768f7105ca0cfa02cca2b00ee01640fb820b0a622c5a02cc30b1456001c550800516a210840098b49123a016473e8cc68053001c550800516a223fc48e823d17560d0c01480f107b502363b281d51755010e3338007154200145a88043123a0164178808c80871d9418b8bab186a3802009c04300263ec2021ce7d021e28ac0038aa1000a2d4403b851d02662eac7d18043018a07f40c4842108b2047c4a340c59f6205bc59d8043200214345d58007154200145a881f7031e03146cb866d1a3e121c34884491ce905be03b851d04ba29340038aa100860d641b690010a1a00145a88bab123a01642fb816f1f62063c05684730852017c5a78797089a14bc22740439756001c550800516a2109c021807c823f0b441ae811e82df2b8c38b8b3b04b61abc23187768267002c7d8412f825e2d3a087ca2b1f62001c550800516a20c542128013062a07dc62b891c821b0014684410b800a054c68440f38d5e3c1c6059068818b0c540e18d0b123901de0618ff901e6307483c405f8c6a17743b586ab0f1e07d42fc4007821e33f402f800701862fb202fc05f018a042c03b40c5821a017a03bc05f01e20f94003807706fe0c7c2054077818a04cc066805f01e20f94003803101da117c0e581c1071612dc03b8d5e82af0eac1d6838b098e055a099ccbb021f001c02f80ed10f9031602f80f107ca03b4062833b0476043c18d84550ce2120c62b8495026612ca087c0070062017c076845f02de043c088c44b0f01043e4a381c304b50316003803101e20f9407681ab02de03140c1840b087a111c2258b4906d62d3c5a889470192070c59d405f982e05c40888007045a01641bf8342800f0604087800707ea0dfa003c181000e043c02f8cb5082609b46224181800e07ec02f8382800f017c087800703020f942028a72870703c419d8cb5012109b61188988821f105c08740c587e2104a02fc38303ee017c4028fb080bf0e0c0fb9087070607dc02f844b1f61017e083838303ee07ec185817107be403402f8b4f0a6a20e202fc38303ee07ec185817107be40343c4805f1f620fa440d80c50a5e3a0a02fc38303c207dc0fd830b02e20f7c806859902de1c5c29a8c49099a25bc233886504da017c4d683f193120f921efc0f307ea0f7a1c1c3f1046a01641bf810d06850ca622a8b4884db2b8456e8ef915cd05be0fe838302de08d402c826c82df0e0c0b781fd04da020c185839f018607040e88cd7079a0eac1db871306b509b61858328830308d4087805904d905960b2825482e706040b98090875314141d444ff800a209a1d2c481092907e615883a481a70b440fc843a818b031406944fd88fe125227dc0c313ce2a1c7f84137973e0ddc09b441785b605c20eac1d5082d13ce130860c89b703f426cc0d518e1060e22a8183082512ee6da856686370bbc18d845508190c6e22a831a894b129452844ab83fa36720dbc1b71b9d129625288850225129675080c301a236d449144778d6e1eca21cc39d06022dea20ec8951a122794001853d16a20bf617e878087fb15d471243fb8c16128c39a43d3879603d41a143b5801240ba1c9c47507f50d7e1c484da82a70c2c617411b86e222aa04bc4690f89008e5d988bb06e21e2435781b5058a190c7748efd182213240a985fd0eb2025c1da8023023613ca0cbcfe1035d0526186840d081e0f944b481490f4a0d7c6598c07032d0c6e1bf8185000d0aa6206840f02ea0f92145c36f06020e741a3883d06350a0e1c98bc8829b0a2c141809f029a0aa2199c2fb09550c163c08b1685530aa404842e58e7e1f9439c42ad891a11a426e4201840203cc18282fb0a5608141564201853e11fc19982fb07fa0c1419a84790872080400b803f095605cc23b42d3870e05f41e1402b88fe0a7c17d822f07fa125423c84a5005508be22a818502ea0b92106c50105f6149414f84ba80730b4c11740358f3e2692013c43511b61392004c00903a60f4c44b8039004e340450940278012072401a83d3112e)) (q (ReplayFast.packedGroup 6 0x10e210ec21d01aa36c210ec0db01960872039c07304a60dac144850d0ff206fc12f8169046e406a039c35914f60fa406d830d050a01ca129c0d51e66278c0c580d514da28b44f1834b041e07dc3c087f9009a29b44f183a302ce10e4593850105ae094a142c7a30509082e23e89be83ef08840fb415182a22a6a0fbc1f70f0107a63cc81e883ef07dc0028895089607dc002847d141507de225900703ee386c105428d97be2712131c36f13dd091e00284a48417044c54b41f9800a27ba0bfcb4902fe2d3480a89df00063b5454f410582d220c43e384bf020a152c2a7824703f21fba0bfcb4b16921f3c680817e8053082c014410584c60412143c4bb005105360a68028850b10240144283863200a2140c263065509f62188028803f007c014426d9b6a00a20f4c1e900510426131810884d3411c01441cf839e00a2133cbf70051097e555802881cf098c073425d84c60bd2091c2630245096e5b4802884a30b64014424f9b8200a211ecbfd005101b603680288477098c37242378d9200a211ac2630dc508c6170802883bf098c0ef41c5838a00a20ebc1d7005108b617180288397072c014422b872200a2044cb49162a2d2c0ba822b169a05fc0448a05070e1d1a044cb4901122ce43c485650eda033c514853b1ab62b843d6895f122e40841a7408981122812115cb491daa2a7c5028b1500063f8a0bacb4902ea088621f878084330f046ce8c4106ee018a0bacb49022205fa025c04b058503be158829a819f2d2410c8a9f02fe062c4ef80cf042e08640bf8781087e2a7c0c589df19fa2b84110817501de119c59c909f1f2a2fbc6ad86a082eb08640bf878102ea10fa110c21902fe3ccc5a54219940a0e1c32f420b80122fea0fecf391df107ee140802883ef11f44f741f586e21e3c18081eb19a622bc45988bd171e20fc1a987b504d2099c11041e19a02278207dcb79176603ec3eb81e1083107463fc881103a107c61628f5a83ab1abc63541cd839a27820e8c9e5000a27220e6cd011392001479989e4838f11fc14f822e83831b341fd41bf850600a20d4c6c10da213720c4c6cf0051060e59e866b1459050e31e86f109a6135c26785990b3613c42f18dd31e32050a00cca83003106060b58b1482ff2d34002813082eb14bc59141718f3215320b7c48d08d22a220acc53d07c5054e00185fe802f005c2328f2b08450136026802882a3000c4ed414b85a20eda03ec1b50c8a0b14269807c825f0b1461941258d6607645e087b2809b0494097880102a201340a980d909b22814504855f06de1e3c7678c8f119a2e3c3d987b10a821a7c143814b1401055e2a08adc82a7054c131868502ad011602289c082af279c0a9c125031613620a8c30d06f6036c3d183e7049e0e9c18c414b81960faa092c1251c3504ce4f1808f14d904be0e281d7024a01ca047c1670692023a039c0d5019601ca092c3851b6a1e042258125019604bc0eb838b075a0364263412f81961434245812e824b0e146da8124825f036c0ab41258952031c06b838b075a12e208fc47f08ba125a087c4810941041e2b2876d0f5903e63558d5881eb0984163827a81e30ba401440ed92da257c3ba83b31aa21eb42c9855f093102e6378863d03d61de435982c505421c841dc83bb127e25245bc88991ffa0052033c06703e100465038111017228245008a07018a034c74d80111daa282a008c78f01a60dac48a895916fa1dac008839b076627ac18580548023004410b40d3980e159a062c9fb0a7641ea05cca0710222a1c2b38305041e13ec4df8811189e20b2055c5dd085a10bc27b40a987660042053c5951ecd027614e9088811b0b2c64540838f323db203ec6af184e374203bc00714d501c62ab8155095d019e44484de80b3115420780590819018e055840c80bb052c048405982ea088a02bc45502fa116c27e4055873e17ac19e4049856e034a021c63d1af900a628c8a41005213044f4403580120e247948106805300a47728a4c805300a407f84710a322902014cff51385008e1b8876b0fb625644b2895f1152245c01140139456301c311401197b206ba003c007009239f2003ce23000e30141c38a06800f004c008800713c228ac550800500062d4458b830b01b205fc7d1804306263ebc19e80290122015411b80cb1c1e188c092850100ae0e6402c80350bda365c0e38b6d0431016611a809d046e096c02c86e70ed22db443c82190fd21f84175405982a217cc14286d50e5e1ca46b18a8880af14043cb80670ed217b42f9825b00c62dcc0d04055954228ac00389e100062c5c18f817e808728ac00389e11542000c02a8b16805328ac00389e1154200145a8830b1f46000c58b817f00263ebc048805d063e08d2009c00713c2004c0148ae30022001c515804300ae08ac08340579456001c008802915c6010c1f283d31cfa041a021c9e100862d441f282db05de3a741e580f902b22c9434a8537088d010e1f283cb05de0ad402183430456016402b8b3a80b32d3c5a48d1706d634c202bc3cb011a0cfa024c0c7140d010e5a782ef16920f9415a80f501f20974021823106723e64244404381ea2d3c5a4804900862cea024cd1706d63c0a021c08d1f5d00a6515802907ca130c1858fae8053001c4f08a2b1542000c58b830b00aa3ebc01483db169100a600389e11542) (q (ReplayFast.packedGroup 6 0x289400487c70ff2204420e8005142505960b2874482d328ac0028167844210720b2c1431426000c6264051945601cc00f800d0d66038c028416387fa00420afc3930839055e132859b0d1502d637880b482730b143c486b3020e04e4443414b95ca14d45934143870e004209cc63d0de21dc44ac896116fa22040a18724826f116c0084103858a1acc0814133868a0cf2093c3950021044e0be8010821b036400841038c8e356207ac2d3002103ae06680118022281a06ec03103bd01fe22a807f00b102ce1b98476804f126c21a802711b6240c2b6837307ed023e5c78c091d461adc758406986ea230427440118f02004450488110ff2023a008c06914020cb43c08011087e112c047c1f9141500460398a050022279c31e80691402003435982c5011e26fc0598a0b100a27bc05f88d1110235646fd89f4816701a45008073140a0034359801113ce0b143c488870b2616644fe8dfb13ea09540428ba513f5023e0348a0100e6281400686b3011e282c6fd80d513ea02144fd408f80d228040068073140a201406a8dfb13de27ec4fa82550eda159426980b280d301cc502800d0d6600444f382c50c861dac0da808f1e1e246c48b88d5115222644af80d314161e04402843f13de03cc08d837310ee323c37589ed04e227ac4df8da1084e08fc03440d38ed62a92047c01113ce01cc5028643001a1acc1628781069e27d404789ef000a0dcc50580eb087e25046ac408f811e26fc1a789f50f02112c29d8ca4811f023c3c0801113ce00340da8073140a190c16280d31ba2224c68a80eb12860dcc07c844b13dd034e3c0801113ce0d344f78541089503161b980ea802300444f780051416062c4df80d5018a00444f780050442282a008c11107d2119c0398a05002233f44fa853b13f604dc06940cf88962f82059c37305921acc3d98d2512c218ec4408f8901e902ae1a580b9001902863b586ab122a246426840938c822862047c34f13e901fe0ed818503c901ce38b807302d604c2039c163000a1072037c371001901164f18003163100864e7800315ad007e0678a28803b3c1c0508913056a2ecc71a840c801f0e6c5d4400d8f02003400e800f1f0e297a007c06f001e003400f8113003a07dc4e289d503a201fc08c89e313ca0c2c2b2876d04b61e244ed86ab0a761eb44e785bb069d007e007801d001a20140108ed7003e00340018f868043295452f80031389003e00e800d03ee03fc06680d1018625e401081cb001e0464002841d13d62474116818f00e5008607f802110221fe4086811880430334504801d01a225e406680ff001a008408c810d100202244f580c301a2033400681f700e601146fd8403206101ce4ae84230206049a022c00d1fc2033450080cd001a27ec0668045059e279a022c0ff10ea07dc2b287830c661aac69280ff10ea0714039835903ee1e3c48a852f12ca235406685c507fe0e6c67a89fc804300740688979018600340fb83e91d362014007825b009a09b484381ab0042403a00ec00d03ee011400e835914f6099c039826d0356075c720808f0232201440d8811011226fc84380c3201e253c010c92b0f120082047c045003a0d6453d826d1c8201cc0eb830d048e1e8c1ea80c3137d0076022800d0126007400fc20b13a9007600680cd13f6030c066808f125a01140498119048e1fe4006880101123fec0668263073a07dc3b681e712ca2354200826d003e0e740fb876d03ce259446a84010f1e0c044ac88bb06a62df44af80cd001a14ec00e89f48127023c0228e9b04da39043e88e9b04da3dda047c04501ae03444df407f83a2277c0268801022501ce1868a7b06410116037800d00e6011406b89fa80e7003406389fb00df14f40fb405f95222044572404d8262206c044404581fe00340fb80dd045609b429e8aae804315943b7853b0d5624043d6834f12be245c783401f8456280423387dc803b245c3d5876f0bee33f43c1834f03da28544bd86330bba1de4044898f0eb617ec2fc8193086602aa006c58f0a1a003474d848b050d00360068e1a801f3a6c190400d848e0034187831101aa036c03f400d81aa03640398781003a003401080db003e003c037804506b2017c4df8a091002023a010c1d7038a0ea2006c00f00de017c0fb8781009a200400687690f3e0082047c1f71a52279c7678a04804304e43c1851b08860b3200ec00f00de01140fb805f0f0201340068021003901163d1808f0ed10086037850117061da4704879f02c9007600e80450f02200402f800d004207da047c75f14f6036c14183a880e7062c4df406f8f422eb202fce3b0f2e1fe40df8169106215cc11b805a801f003c3c0401d87d22b2c146400f8eba00340fb87f9009a032c06a83e700be2e0c00783f90f061f9c5d2846b04a9003e3b1800f04aa057c2d8801d176e024a02fc75d001a07dc3fc804d07ce06942f680d501b220043b1851b0852017a010ca0906b200844f5806f0516277a02fc1f704da383c1b58a7b06b204cc03789db00be277a037c08f13d50036006830b01aa036c065814b00fe080c1b3833d032a1f843c0400d80e61eac0fb800d009a1e0200dc76b059e01ba006c1f700e61eac10e830f01b227ac06a89bf02ce01e4006825f06b2094c4fe801b0a022e0c502842b01663b3c0ab425f861e29ec142425386de) (ReplayFast.packedGroup 6 0x2cea03fc39b08aa01fc078815e80ff01fc15e82c900b201e407180730abe2d3c5358b3b0ed60ab214dc0eb0535016622a80590e62057a14ec4b100e61afc14e429b88aa04dc182822f80e61c5c14d405988aa0af416a873d045e088c0a1805902b7056c0cf42d588aa1ccc0af41a99d3606a215fc0730e2e02fc0018aa0857b12c43468073053901e615f82bd00e603ac03c82d388aa0bbc0afc11302bd0b36123824301210b26339847f08aa2f9a03cc07913c1057e0a18414802f0544142815f002d0b0e06b83aa857f0af41078073000d0af6075807313c20ade0398a2b00e60d341a58aa101ea29aa158c0730e2e2c9429980be855b2d3c1ac81f514550a760c98a8885372b8c29f80be850b1d741058205002f005c13d401596f23ff452b8cdf002906860d08b4e82cb05943cd8815031e37620b2c81502ca01cc54488150da20a1c14287cc82530a7c0944293953e038c551406d80da004206fc59301be0d5213fc10d03b50926100821f04fd0896124889b1cd104f608c8e4681831da40608362826309bc12f8277052a036422c4119826204641a783808263046429e813d026233f4509413185fa04f400681310f02110455180d31bf62a6a077c27701de09b209ac22504d1004609a8010851b11b4008406d80da00420bcc179002105de0bb80108517160c008428986f20042143c38f00210a162c280108243048400842838f9e133213ac7cf04e90a063e7871284ff1fdc20e42778fde1072136c7f3083909a63f8841c84cf1fd420e426588f61072131c4470839097e16a841c84a70f6420e424787a21072121c3cf083908f61ee841c846f0b7420e422d878e1072115c3cd08390896385841c844309dc20e421f87ae107210ec809083908563ff841c841b201420e420b8f421072102c79f083908063d1841c802b0d2c00a40ed8f1e03b205cc34b0171068e3b58eb681e718d4079412f8c7a04ba08ec1a3023900ae106802a82e301cc0b841d58c8607520f8c64303e1010e3b8804283f70d2c10f41f980e6254a0e8c1cb03a105261bb81488073093401c414d854a05320fbc00d1be906463cc8190805f123401741ed80e61b0a0d3c377034d079e006826883cb00947ab413b80e62dca03cc079027506060c081da8147028c11241db804a2a5a09dc13b154106463628d0e83172b8c0398ae081f326cc03989ae81d311d420e40bf93c201cc4ef4075959201cc5624063889e1072023c30b00ea018c19f402f887a1e6c6ec4025804a2c5a013c37d00210096002802517d20c12012c00d000a00945778304804b009c50f8073162a009456b81031292235405f80fc804b37ec0124027800a10740c580fc804b001420e83e91622075c58b8073162a0a041828aef087e0dcc0128ad709a603a453a81b50f1e287c4fd802f06b1009658b8005060a2bbc7f0841d087e2c440398b15004e18d40eb8ab108be009444986db03ae2c5c002830515de10740138b1100e62c540da827f10ee1e3c52f8359008e27ea013cb17000a107401387f90609009e0138b1881d30dcc3578acd0c82256c4a04027962e009c10b8a1e804f2c5c002841d060a10fc0eb8073162a2c441f482810c8603144a080f9069e2b5a012cb8f18120dcc35b8191161602cc0748025004d075e0068b1682a3117420e40d988de1072066c3e900220364066815081b3036458841d19d3608c40fd4199836a178412183071c96066410a8270838f14ec57141c5858203144668f448057115401540b1816236720b8c56500222d3c40a81c5071e05c20e2c815071e31444a941bf93b6190c4ef41bd88960cc20b6c16d002106e6249819e81eb115407a41a988aa0f0c2228058834b0a9c34e41a186e20d620cac9cd00e62b8c3228b3a8327123c008406188fe071c22a82fb040211e424a806106662faa0c7c575002101fe1bb807e82fb08f41188cdd03f503ee3b1879501f5015e02b801082d7032c06d893682d304341824045808a2a8a0b1c377081d047e039871708aa02dc17b40e381c61e6c228816280bb0cf419f820500b9038e071841d023e06a4071841d023e05a41568451024e1f320b4c4510f3203743e2411f88a2047c0b2c6c10f322d8208fc07316e60d7c54441058bbe1a9c2fd40e3820a1e5c228807316e611d42468453023e125c58b8ae30e5a14c4071410581ba0682071c07308a21e5c26a8b2481bb115c00840b7800a2a82028ca2b003b043450f8165001a05ac039801f12f6285400e8a13000a000c0b480e3083a270406e8a2d0eda0dcc2b287b312b2257c4b08b7d122e22040288a19069e1e0c3348bb1016e289469283591e1e1774267878f035606e40d88d31064213dc35e82ff129503760868a1f003a284c00189c1000a10740b48073001a059427f87f9019a041200ec01d01933b5420e401d821a287c039801f001a059400e83590f2a03741878a83064228940d58d01145a0dc406440dd82fa0374063871c81bb05f406e800c82fb059419083111222035e06b8010819303246c0834f143100760b281bd0062007448880c7818e004200ec165037a0c34075810d143e34ec0ce817d003a28b4043879d1f7500760868a1f02ca06f40d58a83144a05f43b7800d02d601cc00f8789003a1dfc1ab853b022105f607589c10a7a112a0b5c073003e1a7c35986af145a)))) (q (q (ReplayFast.packedGroup 6 0x2b8a029c00700ca0004029850d06620be46ed8b4e80cb083410a8b4e80a703ac000830500a60cc45a74053800e094c29e81e08097001c02580c91691012e0258007000201cc066825300260f8c10e8221003e0d643c787ab00e6068435b876b036a05c40e387b5053e04a44b282b504460bcc16f88a904f2091c14d806504ce13840aa821b0e6a050c25880108097001c0248215008b05940224049969e01cc5a54013800e000400982528083301c711401380a20104106814300262c5c29d8ae3203e0144010c0491c45007e10082bc8003007c075800704a60334010804b041e06d431c8053041a2b244d989e1169e339c5a4876b20420b1448d8917115222644af8943035e078c0f8808d0e4e0d6437684cf045a0b6418684e909ca08fc1a2885104e601ac0008e7f067a29aa029c0cd04a6001c075801f0042012c02282c50286011c04081eb00e20d2c0298781169d01c605f89e30d5e1dac8108027122e0d644af811a809701440a18041041a2784009853d162d01060a1803f05da0f94166816d081d008600f80eb000e033438b8073017e2d3c3b586b700f64084489891b11322de431c81b50e2e03e403a821d0286011c00d8779069607ac69e804b1ffa06dc15a802106b20104417807080f7001c10e805105de00fa038c301075e025201fc143081a10540bc82cc803f001c10a8389008e225c07580cd03c2007c01f40458f022d2200fc3891bb21eac145801f060a1dbc0bf8081069635b201fc897000e08540288389078a2d8400f8235150e00de06382c2805b0d64013c201045a0a2415e826d081e10340a7823880430874100822d051204d4208826d029e04e200fc7c703f2063c09d4007821a024c129800703b6000c07589e10a7633f40104007812604f400380eb0399001e003813d0135001e0038c7101aa001e028800702ba03340ed876f04a6009c04d8265058206d400f8045169e01cc0448c0d15ca0d3c01680f312361bac46a803702020ffc1cd852f02b5009e0ed8253019a009c8278073023204940064027819a094c04d8027018a2d3a013c09b000e057406681db04a6099416086b71fd5006e535807314d1001e0138007004e026c00d80cd03b61dbc1298195058206d400f8045169e042c03980c3011209743578c0d15ca0d3c079802d0dd6246c48b88a9128607542658037020209e41388065047e00fc11e82b303fe3f3201fc091007e02ba01bc30b00f604cc01b401f819a006c013809b032a06d416081db0ede094c2b286b706e602cc4b2895f12c222a448b888104e237a4727801f017e25cc15f81bf03e201c47258105052e089200fc0cd04a61594059896111021adc3b7895f122e37a400e81b506e60b044b288a904e208fc727803706b2007c4d981c700e202241848fb080e306d41b986b7058215940598965115209c4120824512be245c4ac876f033237a44b0888112c6190c038401f819a06d4129853b06e61adc1608565016625944548271048209144af891712b21dbc0cc8e4f1bd22584440896300e60d3c044801f132201c619b8c8d03e21c0449a8933127a20bc0a284e7022e165c14740378616080410f824906d20264038401d8dd608840f880888037009c00d8007803a001a00dc0270136076c12980cd006e09941608565003602cc04480bf12ca01cc46a8f450736026480f402783b6094c066809b004e36e41328073003a04960da8089068e30345368a5b0aca02cc7a5834e804f026c0668253018a28ac06681db04a600dc53585650ede099416081b50d6e02cc1b98ccf12ca23544548f4504e20e6c11f835904020c340138360818b076c3b78073003a00340448c0d00362b945368d6d069d026e0968252806f03ac022401b859e09940da86af0c860dcc2b280c5038a02cc00d8125112625940b084cf013608a44548299006e09e20bdc0dd02f501b6104806c840b081412f826885b30ddc1008f3684a704341298263060a044407589e11c5a036606c8e2a833f0d2c20340d981b2044c1318437033e12641668461032609b413fc2051511099600685fe84a7043412941a380c6225c136826904ca068a129c09303b603ac001816713c1068e11b825f02e602440b783a4832b024c075800d218104f6001827e80d32e3c03487b28263049c3e4412b840a04c2049c13d154101a65c78c090ed6068c3d6812b085e1e343c78068803f03340ca8093003d04d61008253026904a610e829f02521cdc14d42d78896313a16ac23702e50b26347868d06a10af61168268855b0374271422b81ba3762066c0cd1675011e1158046827305e404840cd819a2a6c088810d019a2a6c58880c9055a2cf415e8a2500e600346ad8b39157a269c3c48139020e25844408103069e2b7215ec0cd1536050c6038faa855b03346808a9a82f7031c24e817b00210a6e11082cd050a0a6a152c0d904d9069612f8205034a0a5214ec26109e608ec12f820504f709ec03f84588537088410e8268837708ac0a1804682b70264593413786ee301c0dd40258006009203fc0d904ed01e606c8ba480b3016409b8073162e03ac15f40598536038c0398b4f08aa01e415e805900fe0b2414e8a2b167603d453581eb032607b402981130286394a03fc45508fe0af403f86650e7a088c152815a80ff0af4164805900e603d403f8a2b0c72) (ReplayFast.packedGroup 6 0x1eb4034895f1282245c02e853f15c614cc592832703ce34c2029c03b14d601dc02f80418abe0d644f087ab00020014049811300363a6c0d48b4919ce014c489893f00820176066864300021bc47878721056a0844205839b03f9014e00d8001000a024c0d48b490abe0d644f0805300830104716405397662df41858001019a37f477c839b1d79010602083671c45010618581131d3601041bf806d021d00ee00d81f706b20c0402f87ab00020014049805308aa339c01d89b3159227843c480cd0ede0234321853f15c614cc592805d1226256472583370f5a3a542b185130a1e3afc27584f91212038463f88af1162216c4b681150b4206ca029c01b03ee278400080050126044c00d835900d6014c0f6806708fe06e4715406786b208bc035405386b2019c00080050126006c06680f1045e11fc029873f124a0a7c45a906c80d7019c4f0800100be1e243d580cd0ede339c0358533164a01740388959174101c602f817500d6019c066864300021eac673830107661dd456489e1000a024c089876f00ba244c49f849501da0cdc26588b103de13b2035ce2d13c1019e00080050126044c00d8e9b145608c420a405f803600040028055012501765bc801b04ca00043ba841f00e101560068e9b169e10f40f4816f049d014e23f873b0e7e1bac650829e808309440c2805c8077112c1944031800a024a011c01b001a004a010c05f15c5006e0008005012601040888001000a024c02a808100a600043c4801b019a00ec321876b0042134c774837106b20dac002809301a6083c0188d3080430004002809300aa00ec00d80cd00a6034c10780211322296c0118359196600c66ce80310406077a02ac10d0076019c29d805501f9019e0108ad70a7a2e32029c001000a024c020811101d6014c033854113c5019e0008041000a34040494055803603341a5807c80a7010400080050042024201dc04100020014049801b019a0144029876b0f120154225832f0bba18d43b8807516fa2ecc01d8ef91a9631241cd809d028e0aa40a4836b06b23bcc68b80a903620b2c0334055821a014c02880410002001400d80cd00aa1904269853b133601ac52f830b042e006c0008789019a1dac35786f10ee201d47cc8ef71e122ecc15c82cb06e2166c1de8d4a80d701040288217019a006c02980550a761dac0288001000a024c054807a80ab006c00080530f1201440208021019a1abc56b810712b22df45d9806b14b60c2c02a839b1a96085a035c0cd00361abc00080530f12041c0108aa713220144020806b042d014e00080050126010408880510082085c000800501260084020805100a6023c00d80cd0d5e350c04a893f0f02140440885b9026e419a04ac08f0a6a052c543816a811f2b9454380cb01b62402029c001008200140108053011e024602f8780811f000400d80510082001404984d3011e0cbc40881431bc9023e066801b0d5e02d40004041821a00845718b1701d60c72010c001000a024c00d80cd0082008404782d700a2034c0de408f821a26cc00080050126010400d80cd011a034c0118359011e02c4040408f962e03ac4f08e2b008226cc00d8001019a02340118643058a034c3c486af05f603ac3ba832306b20c340028093028632cc7118e0905a2066c0ce875f052a0a8c1b0408d80020014015809280eb033400d863500021bc43b586af122624fc4ac80748043008400d80010082033404680d3069d02360108cfd00a101ee1ac8e5f196501d6787826b190d0086086801b0e2e01043d58001050626cc5648789019a1dac00280930d5e2c5c083895912be25845d98917110200840da864303b2008c26481f303e2041426783590dea374c6a8839b1faa05dc0b140218002033400d86af00821e2458b810713662b24515807700d614bc0108b2480d700043ba89611102257c48b895917662df400d8789019a1abc37885dd0c6a3c3c6248b550e421c7c0538156808300040028093008204440008005012601040898b4f050e10f406e82ad0262021c2df8461096a05ea02bc351059210ec157828080830434009804100a7079418240418002001404980eb0a7a07844f1402b82860104028401b80d601cc1f1807b003603fc117401b80a60234039801b00ae2c5a00dc053011a01ec07f80f50226006c1698051056e01d401582b080eb03340da805308fe023422a80750d6e1dac5c08d3d0dd60ad439d8059092902360008073016d01ee03985fe80eb014c0008005052601240718111169101c617d8bb316f20ecc0d98c7f01f6037a029c05300d70004002806b0f560434044406b969205fc7af816880a701cc1f180eb0a7a02fa025c181162d011e105827e8003011c000800d02b2094a023c00104c9007e0e582311d3609f420a822d059a053404f80a503a21a440be401d84de097c14840078a9603ba000c10d000e094c000820d00272c5c0758fd48003012c1298047019a1dac3d58013058a190c35781b50002001c1828565011e25040ec808d03e20074267801f06b20dc43c78197014230444b2895f0bbe22a448b8271066e0904035870111ae2132023c00700ca05a4029800702860194023808101d6004c02582c5019a1abc0da807115ca067c4f1407180a6001c0a18065008e0204075801300960b1406686af036a07841a584070f02)) (q (ReplayFast.packedGroup 6 0x2d846ec80070129002e005810d060a14ec005810d060a1db42b28037000a004c4c889cf03162b8c00680150059002e000803703d6083c0028013041a08744f08ae304962d241a5810d00160b140a081028017004c06f801101410016075808100320074002800b00c204445a7400b800218f40f586f10ee2008401183890016003416280991eba24fc5be8bb30c32007c2ed80bd06b1002e00589e08047000431e81eb169e278c006834b009e0b141138c1b1eb90086000801307d22b9401089cf00120e2404d8083078a0fbc04c8bb506b2048c1d6806d1965001600e8051000a033c0178b4e800b000400e8051005603841ac80230032007c4b788811a861a7c0028009150e01f45b087650622204402e8033128d00160008019003a01440158d430d3e008c5a7800500f60152015c01307d200840478ae28033007401580190712012200cc03902ca0062015c001003a004c12a804902ca084c0bf8873009500760758081000200ac01e863d0de200ec020801d0356037c35982c50e42252444c81fb0222278200ec02b007a007400082a1076632cc1ac401d800209940fb801c808300040098aa71322014c4e7403d81d602fc009818b021a14fc025402b807600ac0678050807703ac0008041006e18fc107877100761bc402b86b30206021449f8b7d0102106c021803d008e136a02bc0010e2e1eac009800d01be0044141824b00be1a7c0428168807701042a080be806f004c0a180c70132027408680d7006e0314488838b075a00ec54440418026010452d405381720034571404180262e340008013008228644c88aa715c602ac0c540418286004c603849e8037004c572800900260a1c3e48083078a063c5da40138026010400d8bf28083010400983890186034404c905e800f000424880068083004c4f080ef0006004c0058a6a803b0fbc1ac400b800205945a4838900560fbc1ac830d03ee002c04a808b1a9e095c13a80e304b200da009c08d01d6004c0868b1713662b240018b4f13c200ac040801d00822d2406c804781720002020c01300d2044c02080590121010623f811f09290076015800301020d2c0868b1703ee00741ac8b4901b23b4c000401f9e8e000200ec06900810056000863d058a1de41a581eb0f1e06bc0fa895912ca0ec444c8014802f02644bf4011818e014c06b83b680170c340a184910f4e04840738cb28003000405487828003043458b80ed0002000e0a1806b1a6100060868013162e002c000806300ce00bc02d8aa1000627840088017012a2a240658076802f018c0338009002e1234074826d04ee2d9c11b84f502e61272008c0130002002c0318067001202cc0d18075012a2a243e380b504be007403880e302120372000c10d162e03b407589e10026002c0008263021a021c04b8011051a011c544825f01ca081403f811d0486081a008c0130016050c00f811304c6005c02b84950146082400840578192004c00580870286044c1318017093a015c05180470022129c25180bb013e017204bc0130016043406c8b16810f044c131820b01d2064c136849d059a02b40af40578016004c131827704da127412f82cd090a2a22017c43d001200bc04a8b60801703ac0868b1713c238b404389e1016e043458b801300ae2d240058e2a80af021c4f0810d162e1c5c02b8e2a8123031c0524087812202da03bc06300ee0394181801c80eb018c004848d01d2126416a8276803b097c00e82a701c5016e069830d010e123402d40678012019c04b4061887a00241154039813240f200fc263021a0324100830d045a0a94060400181960334064802300ea12b400b8263003e00047d680610475005e0648221015e054406a847f014e00e400b400b8166002a030c2cd0409002e058800b00c1010622a847f01e2010439f40d581e60324110815101aa0a12079c0c90442054413d40ef824e002410a8dd90106353a009c10d002503b60a98aa080d701ac7114091841e00aa03dc14300f602641888091077d015e02b80ec8197008c0654057819202cc02b40ed819202cc17d838d0169016e004805a80ef032403b81a481cb04ac059801c80b7019c03b805a805308540144001853a0002030c0610001038e0c88000819f033c00040e1834e0002002c0050305037e749800081bb073c00040298052000206dc25b0001006600c8000806b00d4000408381060002004c009000103560e0800081a70ed4000403980720002066c2bb0001032e0c380008193098400040c5835a000205ac325000102ce155800081630cd400040af849a0002054c2c70001029e07b8000814b039400040a18466000204fd0650001027638e800081372bec00040999506000204acbc3000102462628000811f2f84000408d9bf6000203ecf3f000101ee689800080ef1b1400040758c1e0002038c1c3000101b60ee800080d7072400040698cca0002033c6d70001017e306800080bb184400040558c260002029c5ed000101060c48000807719ac000402383a6000200dc669000100162fb8001821a008c00d810d03ae006c0068001000a024c00d8055011a00ec07589e1069629ac00d81f70082017201dc0eb0036003401d801b03ed00ee01d8a6b00ee017c029805d86b22b244f080010f121eac00280930226006c74d80cd0ede06a45a48ce70c86) (q (ReplayFast.packedGroup 3 0x4440014001800a0004001820d037500060028003000200243bf8035000d002600080031022001e0a18016800300140018073000e023c10c805106b201bc08680010f56001418580db060a02243b6812e800f000c00087ab000a0c2c06d801307d204340a180c7009a34c404c86b300da3e4404289008007000c002c0eb0102001400383e905fa0004003800504c6004c12a89e115c614e459280790a7e0c12003c00b00020034003805103d60014032814300221c5c00d82c5007e009c1ac8301002e00240f08083069604fc0c68891001e09a2006c005001a00a45a74011808a0122003c00500ca023c5a7800902ca) (ReplayFast.packedGroup 1 0x1d60004002810d004a2784001816680030004002810d03b600944f0853b011a273a002c0010125000e01880018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h14 h44 h60 h64 h74 h90 h92 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3295,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,(R Z3974 u14 14),Z956,Z956⟩,(R Z1631 u64 64),Z2566⟩,⟨⟨(R u71 Z320 71),Z3477,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1123,Z4058,Z1123,Z1123⟩,(R u101 Z1889 101),(R u37 Z2703 37)⟩,⟨⟨(R u44 Z553 44),Z3739,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u57 Z1248 57),(R Z4126 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2093 121),Z2832⟩,⟨⟨Z802,Z3902,Z802,Z802⟩,Z1534,Z2372,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3311,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z3991,Z992,Z992⟩,(R u101 (R u65 Z1692 65) 101),Z2623⟩,⟨⟨(R u71 Z363 71),Z3527,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z4076 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z1931,Z2754⟩,⟨⟨Z635,Z3787,Z635,Z635⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z4142,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,Z2211,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z849 65),Z3924,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1556,Z2404,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z4008,Z1025,Z1025⟩,Z1754,Z2659⟩,⟨⟨(R u65 Z431 65),Z3604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1193,Z4093,Z1193,Z1193⟩,(R u37 (R u7 Z1974 7) 37),Z2781⟩,⟨⟨(R u7 Z720 7),Z3827,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1391 u92 92) u123 123),Z4158,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u44 Z2241 44),(R u57 Z2914 57)⟩,⟨⟨(R u90 Z892 90),Z3940,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1580,(R u44 Z2446 44),Z3193⟩⟩,⟨⟨⟨Z188,Z3397,Z188,Z188⟩,⟨(R Z1075 u69 69),Z4042,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u44 Z1823 44),Z2683⟩,⟨⟨Z496,Z3651,Z496,Z496⟩,⟨Z1219,Z4110,Z1219,Z1219⟩,Z2049,Z2801⟩,⟨⟨Z768,Z3877,Z768,Z768⟩,Z1495,Z2332,(R u121 Z2941 121)⟩,⟨⟨Z917,(R Z3957 u60 60),Z917,Z917⟩,Z1600,(R u57 Z2497 57),Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3299,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R Z3978 u14 14),Z966,Z966⟩,Z1641,Z2580⟩,⟨⟨(R u71 Z328 71),Z3501,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,(R Z4062 u60 60),Z1127,Z1127⟩,(R u101 Z1895 101),(R u37 Z2716 37)⟩,⟨⟨(R Z567 u10 10),Z3754,(R Z567 u10 10),(R Z567 u10 10)⟩,⟨(R u57 Z1254 57),Z4130,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u121 Z2106 121),Z2839⟩,⟨⟨Z808,Z3908,Z808,Z808⟩,(R u90 Z1539 90),Z2377,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z996,Z3995,Z996,Z996⟩,Z1712,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z367 71),Z3534,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z4080,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u101 Z1935 101),Z2762⟩,⟨⟨(R Z651 u69 69),Z3800,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1353,Z4146,Z1353,Z1353⟩,(R (R Z2220 u108 108) u123 123),Z2886⟩,⟨⟨Z859,Z3928,Z859,Z859⟩,Z1560,Z2412,Z3155⟩⟩,⟨⟨⟨Z155,Z3352,Z155,Z155⟩,⟨(R Z1049 u5 5),Z4012,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1760,(R Z2668 u60 60)⟩,⟨⟨(R u74 Z473 74),Z3613,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1197,(R Z4097 u60 60),Z1197,Z1197⟩,(R u101 (R u71 Z2000 71) 101),Z2788⟩,⟨⟨(R u71 Z733 71),Z3832,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1400,(R Z4162 u60 60),Z1400,Z1400⟩,Z2299,(R u57 Z2919 57)⟩,⟨⟨(R u90 Z899 90),Z3945,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1584,Z2464,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z266,Z3425,Z266,Z266⟩,⟨Z1083,Z4046,Z1083,Z1083⟩,Z1845,Z2687⟩,⟨⟨Z515,Z3665,Z515,Z515⟩,⟨Z1223,Z4114,Z1223,Z1223⟩,Z2053,Z2805⟩,⟨⟨Z778,Z3881,Z778,Z778⟩,Z1499,Z2346,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z924,(R Z3961 u14 14),Z924,Z924⟩,Z1606,(R u121 Z2516 121),Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3303,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z3983,Z971,Z971⟩,Z1656,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3508,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1137 7),Z4067,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z3763,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4134,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u44 Z2119 44),Z2855⟩,⟨⟨(R u1 Z814 1),Z3915,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u90 Z1543 90),Z2381,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3323,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1002,Z4000,Z1002,Z1002⟩,Z1730,(R Z2646 u123 123)⟩,⟨⟨Z387,Z3575,Z387,Z387⟩,⟨(R u71 Z1175 71),Z4085,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u101 Z1939 101),Z2767⟩,⟨⟨(R u74 Z696 74),Z3818,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1363,(R Z4150 u60 60),Z1363,Z1363⟩,(R u44 Z2225 44),Z2898⟩,⟨⟨Z871,Z3932,Z871,Z871⟩,Z1565,Z2420,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z164,Z3380,Z164,Z164⟩,⟨Z1056,Z4016,Z1056,Z1056⟩,Z1773,Z2675⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3617,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨Z1201,Z4102,Z1201,Z1201⟩,Z2027,Z2793⟩,⟨⟨(R u71 Z742 71),Z3854,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1447,(R Z4166 u60 60),Z1447,Z1447⟩,(R u101 Z2311 101),(R u57 Z2923 57)⟩,⟨⟨(R u90 Z904 90),Z3949,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1589,(R Z2483 u108 108),Z3225⟩⟩,⟨⟨⟨Z290,Z3434,Z290,Z290⟩,⟨Z1098,Z4050,Z1098,Z1098⟩,(R Z1865 u108 108),Z2691⟩,⟨⟨Z525,Z3675,Z525,Z525⟩,⟨Z1227,Z4118,Z1227,Z1227⟩,Z2057,Z2811⟩,⟨⟨Z790,Z3886,Z790,Z790⟩,Z1509,Z2359,(R u57 Z3010 57)⟩,⟨⟨Z938,(R Z3966 u14 14),Z938,Z938⟩,Z1612,(R u121 Z2529 121),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3307,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z982,Z3987,Z982,Z982⟩,(R u37 (R u1 Z1666 1) 37),Z2616⟩,⟨⟨(R u7 Z343 7),Z3515,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z4072,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u37 Z1909 37),(R u101 Z2745 101)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z3780,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨(R u121 Z1279 121),Z4138,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u74 Z2161 74),Z2860⟩,⟨⟨Z833,Z3920,Z833,Z833⟩,Z1550,Z2388,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1020 u92 92),Z4004,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1750,Z2651⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3587,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1186,Z4089,Z1186,Z1186⟩,Z1958,Z2772⟩,⟨⟨(R u7 Z707 7),Z3823,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1381,Z4154,Z1381,Z1381⟩,(R u44 Z2232 44),Z2908⟩,⟨⟨Z883,Z3936,Z883,Z883⟩,Z1571,(R u44 Z2436 44),Z3186⟩⟩,⟨⟨⟨Z184,Z3386,Z184,Z184⟩,⟨Z1067,Z4037,Z1067,Z1067⟩,Z1813,Z2679⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3632,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1210,Z4106,Z1210,Z1210⟩,Z2032,Z2797⟩,⟨⟨(R u71 Z749 71),Z3873,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1473,(R u101 Z2320 101),(R u57 Z2927 57)⟩,⟨⟨(R u90 Z908 90),Z3953,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1594,(R Z2487 u108 108),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3445,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1102,Z4054,Z1102,Z1102⟩,(R Z1869 u108 108),Z2695⟩,⟨⟨Z538,Z3696,Z538,Z538⟩,⟨Z1232,Z4122,Z1232,Z1232⟩,Z2064,Z2824⟩,⟨⟨Z798,(R Z3898 u14 14),Z798,Z798⟩,Z1529,Z2368,(R u57 Z3014 57)⟩,⟨⟨Z947,(R Z3970 u14 14),Z947,Z947⟩,Z1627,Z2562,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3296,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z958,(R Z3975 u14 14),Z958,Z958⟩,(R Z1632 u64 64),Z2567⟩,⟨⟨(R u71 Z321 71),Z3495,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1124,Z4059,Z1124,Z1124⟩,(R u101 Z1890 101),(R u37 Z2706 37)⟩,⟨⟨(R u44 Z555 44),Z3745,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u57 Z1250 57),(R Z4127 u60 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2096 121),Z2833⟩,⟨⟨Z803,Z3905,Z803,Z803⟩,Z1536,Z2374,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3314,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z3992,Z993,Z993⟩,(R u101 (R u65 Z1698 65) 101),Z2624⟩,⟨⟨(R u71 Z364 71),Z3528,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z4077,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u101 Z1932 101),Z2755⟩,⟨⟨Z644,Z3789,Z644,Z644⟩,⟨Z1341,Z4143,Z1341,Z1341⟩,Z2214,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z851 65),Z3925,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1557,Z2407,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z4009,Z1028,Z1028⟩,Z1755,Z2660⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3609,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨Z1194,Z4094,Z1194,Z1194⟩,(R u101 (R u71 Z1988 71) 101),Z2783⟩,⟨⟨(R u7 Z722 7),Z3828,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z4159 u60 60),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2276,(R u57 Z2915 57)⟩,⟨⟨Z894,Z3941,Z894,Z894⟩,Z1581,Z2450,Z3198⟩⟩,⟨⟨⟨Z189,Z3401,Z189,Z189⟩,⟨Z1076,Z4043,Z1076,Z1076⟩,Z1825,Z2684⟩,⟨⟨Z499,Z3654,Z499,Z499⟩,⟨Z1220,(R Z4111 u60 60),Z1220,Z1220⟩,Z2050,Z2802⟩,⟨⟨Z775,Z3878,Z775,Z775⟩,Z1496,Z2335,(R u121 Z2942 121)⟩,⟨⟨Z919,Z3958,Z919,Z919⟩,Z1603,(R u57 Z2499 57),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3300,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,(R Z3979 u14 14),Z968,Z968⟩,(R Z1653 u92 92),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z330 71),Z3503,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,Z4063,Z1128,Z1128⟩,(R u101 Z1896 101),Z2722⟩,⟨⟨(R u74 Z573 74),Z3756,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4131,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2112,Z2841⟩,⟨⟨Z809,Z3910,Z809,Z809⟩,Z1540,Z2378,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,(R Z3996 u60 60),Z997,Z997⟩,Z1724,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z368 71),Z3545,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z4082,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u101 Z1936 101),Z2764⟩,⟨⟨(R u74 Z679 74),Z3801,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1358,Z4147,Z1358,Z1358⟩,(R (R Z2221 u108 108) u123 123),Z2887⟩,⟨⟨Z864,Z3929,Z864,Z864⟩,Z1562,Z2414,Z3158⟩⟩,⟨⟨⟨Z158,Z3359,Z158,Z158⟩,⟨Z1050,Z4013,Z1050,Z1050⟩,Z1761,(R Z2672 u60 60)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3614,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1198,(R Z4098 u60 60),Z1198,Z1198⟩,Z2011,Z2790⟩,⟨⟨(R u71 Z736 71),Z3833,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1402,Z4163,Z1402,Z1402⟩,(R u101 Z2304 101),(R u57 Z2920 57)⟩,⟨⟨(R u90 Z901 90),Z3946,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1585,Z2469,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3427,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1087,(R Z4047 u60 60),Z1087,Z1087⟩,Z1847,Z2688⟩,⟨⟨Z519,Z3666,Z519,Z519⟩,⟨Z1224,Z4115,Z1224,Z1224⟩,Z2054,Z2806⟩,⟨⟨(R Z780 u14 14),Z3882,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1500,(R Z2351 u14 14),(R u57 Z2951 57)⟩,⟨⟨Z926,(R Z3963 u14 14),Z926,Z926⟩,Z1607,(R u121 Z2519 121),Z3253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z3984,Z976,Z976⟩,(R Z1657 u92 92),(R Z2593 u122 122)⟩,⟨⟨Z334,Z3509,Z334,Z334⟩,⟨(R u7 Z1141 7),Z4068,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2738 101)⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,⟨(R u121 Z1274 121),Z4135,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u44 Z2128 44),Z2856⟩,⟨⟨(R u1 Z817 1),Z3916,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u90 Z1544 90),Z2382,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3324,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1006,Z4001,Z1006,Z1006⟩,Z1732,Z2647⟩,⟨⟨(R u1 Z398 1),Z3577,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,Z4086,Z1177,Z1177⟩,(R u101 Z1940 101),Z2768⟩,⟨⟨(R u74 Z697 74),Z3820,(R u74 Z697 74),(R u74 Z697 74)⟩,⟨Z1364,Z4151,Z1364,Z1364⟩,(R u44 Z2227 44),Z2901⟩,⟨⟨Z876,(R Z3933 u60 60),Z876,Z876⟩,Z1566,Z2430,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z179,Z3382,Z179,Z179⟩,⟨Z1058,Z4034,Z1058,Z1058⟩,Z1787,Z2676⟩,⟨⟨(R u74 Z481 74),Z3618,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1202,Z4103,Z1202,Z1202⟩,Z2028,Z2794⟩,⟨⟨(R u71 Z745 71),Z3861,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1469,Z4167,Z1469,Z1469⟩,(R u101 Z2313 101),(R u57 Z2924 57)⟩,⟨⟨(R u90 Z905 90),Z3950,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1590,(R Z2484 u108 108),Z3229⟩⟩,⟨⟨⟨Z293,Z3436,Z293,Z293⟩,⟨Z1099,Z4051,Z1099,Z1099⟩,(R Z1866 u108 108),Z2692⟩,⟨⟨Z529,Z3677,Z529,Z529⟩,⟨Z1228,Z4119,Z1228,Z1228⟩,Z2058,Z2813⟩,⟨⟨Z791,Z3895,Z791,Z791⟩,Z1515,Z2361,(R u57 Z3011 57)⟩,⟨⟨Z940,(R Z3967 u14 14),Z940,Z940⟩,Z1614,(R u121 Z2532 121),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3308,Z35,Z35⟩,⟨Z983,Z3988,Z983,Z983⟩,(R u37 (R u1 Z1672 1) 37),Z2618⟩,⟨⟨Z360,Z3519,Z360,Z360⟩,⟨(R u7 Z1148 7),Z4073,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u37 Z1910 37),(R u101 Z2746 101)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z3783,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨(R u121 Z1280 121),Z4139,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2164 u108 108) u122 122),Z2869⟩,⟨⟨(R u65 Z840 65),Z3921,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1553,Z2392,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1021 u92 92),Z4005,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1751,Z2653⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3589,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1187,Z4090,Z1187,Z1187⟩,(R u37 (R u7 Z1962 7) 37),Z2773⟩,⟨⟨(R u7 Z713 7),Z3824,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1384,(R Z4155 u60 60),Z1384,Z1384⟩,(R u44 Z2234 44),Z2909⟩,⟨⟨(R Z885 u26 26),Z3937,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1572,(R u44 Z2440 44),Z3187⟩⟩,⟨⟨⟨Z185,Z3388,Z185,Z185⟩,⟨(R Z1070 u69 69),Z4038,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1814,Z2680⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3635,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1213,Z4107,Z1213,Z1213⟩,Z2033,Z2798⟩,⟨⟨(R u71 Z751 71),Z3874,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1475,(R u101 Z2322 101),(R u57 Z2929 57)⟩,⟨⟨Z909,Z3954,Z909,Z909⟩,Z1595,Z2488,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3446,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z4055,Z1103,Z1103⟩,(R Z1870 u108 108),Z2696⟩,⟨⟨Z540,Z3708,Z540,Z540⟩,⟨Z1233,Z4123,Z1233,Z1233⟩,(R u57 Z2067 57),Z2829⟩,⟨⟨Z799,Z3899,Z799,Z799⟩,(R u90 Z1531 90),Z2369,(R u57 Z3015 57)⟩,⟨⟨Z948,(R Z3971 u14 14),Z948,Z948⟩,(R Z1628 u64 64),Z2563,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3297,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z961,(R Z3976 u14 14),Z961,Z961⟩,Z1634,Z2568⟩,⟨⟨(R u71 Z322 71),Z3498,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1125,Z4060,Z1125,Z1125⟩,(R u101 Z1891 101),(R u37 Z2710 37)⟩,⟨⟨(R u44 Z564 44),Z3746,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u57 Z1251 57),Z4128,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2100 121),Z2834⟩,⟨⟨Z804,Z3906,Z804,Z804⟩,(R u90 Z1537 90),Z2375,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3315,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,Z3993,Z994,Z994⟩,(R u101 (R u65 Z1703 65) 101),Z2626⟩,⟨⟨(R u71 Z365 71),Z3530,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z4078,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u101 Z1933 101),Z2758⟩,⟨⟨(R Z646 u69 69),Z3792,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1343,(R Z4144 u60 60),Z1343,Z1343⟩,(R (R Z2217 u108 108) u123 123),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z853 65),Z3926,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1558,Z2409,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4010,Z1032,Z1032⟩,Z1757,Z2663⟩,⟨⟨(R u74 Z470 74),Z3610,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1195,Z4095,Z1195,Z1195⟩,(R u101 (R u71 Z1997 71) 101),Z2784⟩,⟨⟨(R u7 Z723 7),Z3829,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1393 u123 123),Z4160,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u37 Z2278 37),(R u57 Z2916 57)⟩,⟨⟨(R u90 Z895 90),Z3943,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1582,(R u44 Z2453 44),(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z247,Z3403,Z247,Z247⟩,⟨Z1077,Z4044,Z1077,Z1077⟩,Z1831,Z2685⟩,⟨⟨Z503,Z3661,Z503,Z503⟩,⟨Z1221,Z4112,Z1221,Z1221⟩,Z2051,Z2803⟩,⟨⟨Z776,Z3879,Z776,Z776⟩,Z1497,Z2341,(R u121 Z2943 121)⟩,⟨⟨Z921,Z3959,Z921,Z921⟩,Z1604,(R u57 Z2503 57),Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z3980,Z969,Z969⟩,(R Z1654 u92 92),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z331 71),Z3505,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z4064,Z1129,Z1129⟩,(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨(R u74 Z574 74),Z3757,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4132,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2117,Z2843⟩,⟨⟨Z810,Z3913,Z810,Z810⟩,Z1541,Z2379,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3321,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z999,Z3997,Z999,Z999⟩,Z1726,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z370 71),Z3572,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z4083,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u101 Z1937 101),Z2765⟩,⟨⟨(R u74 Z683 74),Z3806,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1360,Z4148,Z1360,Z1360⟩,(R Z2222 u123 123),Z2888⟩,⟨⟨Z865,Z3930,Z865,Z865⟩,Z1563,Z2415,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z160,Z3372,Z160,Z160⟩,⟨Z1051,(R Z4014 u60 60),Z1051,Z1051⟩,Z1763,(R Z2673 u60 60)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3615,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨Z1199,Z4100,Z1199,Z1199⟩,Z2023,Z2791⟩,⟨⟨(R u71 Z739 71),Z3835,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1411,Z4164,Z1411,Z1411⟩,(R u101 Z2307 101),(R u57 Z2921 57)⟩,⟨⟨Z902,Z3947,Z902,Z902⟩,Z1586,Z2471,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z287,Z3432,Z287,Z287⟩,⟨Z1094,Z4048,Z1094,Z1094⟩,Z1850,Z2689⟩,⟨⟨Z522,Z3668,Z522,Z522⟩,⟨Z1225,Z4116,Z1225,Z1225⟩,Z2055,Z2807⟩,⟨⟨Z787,Z3883,Z787,Z787⟩,Z1502,(R Z2354 u14 14),(R u57 Z2952 57)⟩,⟨⟨Z932,(R Z3964 u14 14),Z932,Z932⟩,Z1609,(R u121 Z2523 121),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3305,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z3985,Z977,Z977⟩,(R Z1658 u92 92),Z2594⟩,⟨⟨(R u7 Z335 7),Z3510,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z4069,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z1905,(R u101 Z2740 101)⟩,⟨⟨Z611,Z3776,Z611,Z611⟩,⟨(R u121 Z1276 121),Z4136,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2142 u10 10),Z2857⟩,⟨⟨(R u1 Z819 1),Z3918,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u90 Z1545 90),Z2385,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),Z4002,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1734,Z2648⟩,⟨⟨(R u1 Z405 1),Z3579,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,Z4087,Z1182,Z1182⟩,(R u101 Z1941 101),Z2770⟩,⟨⟨Z702,Z3821,Z702,Z702⟩,⟨Z1365,Z4152,Z1365,Z1365⟩,(R u44 Z2228 44),Z2906⟩,⟨⟨Z877,(R Z3934 u60 60),Z877,Z877⟩,Z1568,Z2432,Z3183⟩⟩,⟨⟨⟨Z180,Z3384,Z180,Z180⟩,⟨Z1060,Z4035,Z1060,Z1060⟩,Z1791,Z2677⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3619,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,⟨Z1205,Z4104,Z1205,Z1205⟩,Z2030,Z2795⟩,⟨⟨(R u71 Z746 71),Z3866,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1470,(R u101 Z2316 101),(R u57 Z2925 57)⟩,⟨⟨Z906,Z3951,Z906,Z906⟩,Z1591,Z2485,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3439,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1100,Z4052,Z1100,Z1100⟩,Z1867,Z2693⟩,⟨⟨Z531,Z3689,Z531,Z531⟩,⟨Z1230,Z4120,Z1230,Z1230⟩,Z2060,Z2815⟩,⟨⟨Z794,Z3896,Z794,Z794⟩,(R (R Z1521 u14 14) u26 26),Z2365,(R u57 Z3012 57)⟩,⟨⟨Z943,(R Z3968 u14 14),Z943,Z943⟩,Z1617,Z2537,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3309,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z3989,Z989,Z989⟩,(R u37 (R u1 Z1677 1) 37),Z2619⟩,⟨⟨(R u71 Z361 71),Z3524,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z4074,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u37 Z1912 37),Z2748⟩,⟨⟨Z628,Z3784,Z628,Z628⟩,⟨(R u90 (R u74 Z1322 74) 90),Z4140,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,Z2170,Z2875⟩,⟨⟨(R u65 Z843 65),Z3922,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1554,Z2394,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1022 u92 92),Z4006,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z1752,Z2654⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3591,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1189,Z4091,Z1189,Z1189⟩,(R u37 (R u7 Z1971 7) 37),Z2776⟩,⟨⟨(R u7 Z714 7),Z3825,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1389 u92 92) u123 123),Z4156,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u44 Z2236 44),Z2910⟩,⟨⟨(R Z889 u26 26),Z3938,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1574,(R u44 Z2442 44),Z3188⟩⟩,⟨⟨⟨Z186,Z3390,Z186,Z186⟩,⟨(R Z1072 u69 69),Z4040,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1817,Z2681⟩,⟨⟨(R u74 Z488 74),Z3644,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1215,Z4108,Z1215,Z1215⟩,Z2036,Z2799⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,Z1489,Z2325,(R u121 Z2939 121)⟩,⟨⟨(R u90 Z910 90),Z3955,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1597,(R u57 Z2490 57),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3449,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1111,Z4056,Z1111,Z1111⟩,(R u37 Z1885 37),Z2698⟩,⟨⟨Z541,Z3710,Z541,Z541⟩,⟨Z1234,Z4124,Z1234,Z1234⟩,(R u57 Z2070 57),Z2830⟩,⟨⟨Z800,Z3900,Z800,Z800⟩,(R u90 Z1532 90),Z2370,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z952,(R Z3972 u14 14),Z952,Z952⟩,(R Z1629 u64 64),Z2564,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3298,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R (R Z3977 u14 14) u60 60),Z964,Z964⟩,Z1636,Z2574⟩,⟨⟨(R u71 Z327 71),Z3500,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1126,Z4061,Z1126,Z1126⟩,(R u101 Z1892 101),(R u37 Z2712 37)⟩,⟨⟨(R u44 Z565 44),Z3752,(R u44 Z565 44),(R u44 Z565 44)⟩,⟨(R u57 Z1253 57),Z4129,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u121 Z2102 121),Z2837⟩,⟨⟨Z807,Z3907,Z807,Z807⟩,(R u90 Z1538 90),Z2376,Z3105⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3317,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z995,Z3994,Z995,Z995⟩,(R u101 (R u65 Z1704 65) 101),Z2630⟩,⟨⟨(R u71 Z366 71),Z3531,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z4079,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u101 Z1934 101),Z2760⟩,⟨⟨(R Z647 u69 69),Z3794,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1346,Z4145,Z1346,Z1346⟩,(R (R Z2219 u108 108) u123 123),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z856 65),Z3927,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1559,Z2411,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,⟨(R Z1046 u5 5),Z4011,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1758,Z2666⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3612,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1196,Z4096,Z1196,Z1196⟩,(R u101 (R u71 Z1999 71) 101),Z2786⟩,⟨⟨(R u7 Z725 7),Z3830,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1399,Z4161,Z1399,Z1399⟩,(R u37 Z2291 37),(R u57 Z2918 57)⟩,⟨⟨Z897,Z3944,Z897,Z897⟩,Z1583,(R Z2459 u64 64),(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z259,Z3424,Z259,Z259⟩,⟨Z1080,Z4045,Z1080,Z1080⟩,Z1841,Z2686⟩,⟨⟨Z505,Z3663,Z505,Z505⟩,⟨Z1222,Z4113,Z1222,Z1222⟩,Z2052,Z2804⟩,⟨⟨Z777,Z3880,Z777,Z777⟩,Z1498,Z2343,(R u121 Z2944 121)⟩,⟨⟨Z922,(R Z3960 u14 14),Z922,Z922⟩,Z1605,(R u57 Z2506 57),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z3982,Z970,Z970⟩,(R Z1655 u92 92),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z332 71),Z3506,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z4066,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 Z1899 101),(R u101 Z2732 101)⟩,⟨⟨Z577,Z3762,Z577,Z577⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4133,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u44 Z2118 44),Z2850⟩,⟨⟨Z811,Z3914,Z811,Z811⟩,Z1542,Z2380,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,Z3998,Z1000,Z1000⟩,Z1729,(R Z2645 u123 123)⟩,⟨⟨Z386,Z3574,Z386,Z386⟩,⟨(R u71 Z1174 71),Z4084,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u101 Z1938 101),Z2766⟩,⟨⟨(R u74 Z685 74),Z3816,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1362,Z4149,Z1362,Z1362⟩,(R u44 Z2224 44),Z2896⟩,⟨⟨Z868,Z3931,Z868,Z868⟩,Z1564,Z2418,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨Z1054,Z4015,Z1054,Z1054⟩,Z1765,Z2674⟩,⟨⟨(R u74 Z479 74),Z3616,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1200,Z4101,Z1200,Z1200⟩,Z2025,Z2792⟩,⟨⟨(R u71 Z740 71),Z3837,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z4165 u60 60),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,(R u101 Z2310 101),(R u57 Z2922 57)⟩,⟨⟨Z903,Z3948,Z903,Z903⟩,Z1588,(R Z2482 u108 108),Z3211⟩⟩,⟨⟨⟨Z288,Z3433,Z288,Z288⟩,⟨Z1097,Z4049,Z1097,Z1097⟩,Z1854,Z2690⟩,⟨⟨Z523,Z3670,Z523,Z523⟩,⟨Z1226,Z4117,Z1226,Z1226⟩,Z2056,Z2808⟩,⟨⟨Z788,Z3884,Z788,Z788⟩,Z1504,Z2358,(R u57 Z2954 57)⟩,⟨⟨Z935,(R Z3965 u14 14),Z935,Z935⟩,Z1611,(R u121 Z2525 121),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,Z3986,Z981,Z981⟩,Z1659,Z2615⟩,⟨⟨(R u7 Z338 7),Z3512,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z4070,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u37 Z1908 37),(R u101 Z2742 101)⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,⟨(R u121 Z1277 121),(R Z4137 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u74 Z2152 74),Z2859⟩,⟨⟨(R u1 Z823 1),Z3919,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1546,Z2386,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1018 u92 92),Z4003,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1749,Z2650⟩,⟨⟨(R Z410 u10 10),Z3582,(R Z410 u10 10),(R Z410 u10 10)⟩,⟨Z1184,Z4088,Z1184,Z1184⟩,Z1957,Z2771⟩,⟨⟨Z705,Z3822,Z705,Z705⟩,⟨Z1366,Z4153,Z1366,Z1366⟩,(R u44 Z2230 44),Z2907⟩,⟨⟨Z880,Z3935,Z880,Z880⟩,Z1569,Z2435,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z183,Z3385,Z183,Z183⟩,⟨Z1064,Z4036,Z1064,Z1064⟩,Z1799,Z2678⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3620,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1209,Z4105,Z1209,Z1209⟩,Z2031,Z2796⟩,⟨⟨(R u71 Z748 71),Z3868,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1471,(R u101 Z2317 101),(R u57 Z2926 57)⟩,⟨⟨(R u90 Z907 90),Z3952,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1592,(R Z2486 u108 108),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3443,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1101,Z4053,Z1101,Z1101⟩,(R Z1868 u108 108),Z2694⟩,⟨⟨Z535,Z3690,Z535,Z535⟩,⟨Z1231,Z4121,Z1231,Z1231⟩,Z2061,Z2817⟩,⟨⟨Z796,(R Z3897 u14 14),Z796,Z796⟩,(R u90 Z1527 90),Z2367,(R u57 Z3013 57)⟩,⟨⟨Z945,(R Z3969 u14 14),Z945,Z945⟩,Z1623,Z2541,(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3310,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,Z3990,Z991,Z991⟩,(R u37 (R u1 Z1678 1) 37),Z2620⟩,⟨⟨(R u71 Z362 71),Z3525,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z4075,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u37 Z1913 37),Z2753⟩,⟨⟨Z631,Z3786,Z631,Z631⟩,⟨(R u90 (R u74 Z1331 74) 90),Z4141,(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,(R u44 Z2172 44),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z847 65),Z3923,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1555,Z2401,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z4007,Z1023,Z1023⟩,Z1753,Z2657⟩,⟨⟨(R u65 Z424 65),Z3596,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,Z4092,Z1191,Z1191⟩,(R u37 (R u7 Z1973 7) 37),Z2780⟩,⟨⟨(R u7 Z716 7),Z3826,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1390 u92 92) u123 123),Z4157,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u44 Z2238 44),Z2911⟩,⟨⟨Z891,(R Z3939 u14 14),Z891,Z891⟩,Z1579,Z2444,Z3192⟩⟩,⟨⟨⟨Z187,Z3395,Z187,Z187⟩,⟨(R Z1073 u69 69),Z4041,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1818,Z2682⟩,⟨⟨Z493,Z3645,Z493,Z493⟩,⟨Z1217,Z4109,Z1217,Z1217⟩,Z2048,Z2800⟩,⟨⟨Z764,Z3876,Z764,Z764⟩,Z1494,Z2329,(R u121 Z2940 121)⟩,⟨⟨Z913,Z3956,Z913,Z913⟩,Z1598,(R u57 Z2493 57),Z3240⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3469,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1115,Z4057,Z1115,Z1115⟩,(R u37 (R Z1888 u5 5) 37),Z2700⟩,⟨⟨Z546,Z3713,Z546,Z546⟩,⟨Z1235,Z4125,Z1235,Z1235⟩,(R u57 Z2074 57),Z2831⟩,⟨⟨Z801,Z3901,Z801,Z801⟩,(R u90 Z1533 90),Z2371,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z954,(R Z3973 u14 14),Z954,Z954⟩,(R Z1630 u64 64),Z2565,Z3294⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
