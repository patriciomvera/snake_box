import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2480668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 97318390292621) (lf 1728595) (lf 8389615675)) (node (node (lf 3288473609) (lf 17046683715) (lf 3288473609) (lf 3288473609)) (lf 12550856883) (lf 9224371956933029675162) (lf 3195163)) (node (lf 102815008792731) (lf 68723570860077) (lf 9003074085041038983332) (lf 3457381)) (node (lf 99517145063587) (lf 581699) (lf 140203773452463) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 1531272257522516036) (lf 1711436586065559612)) (node (node (lf 10403111059) (lf 15034081376) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759972) (lf 139103053717709) (lf 3424565)) (node (lf 6375596059) (lf 106115557073053) (lf 7047274569) (lf 3219847)) (node (lf 8412526037914533249156) (lf 1026932878448541828) (lf 811059) (lf 12080873524))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 1777753) (lf 17114833121)) (node (node (lf 14295670917) (lf 125358687682646) (lf 14295670917) (lf 14295670917)) (lf 9076653869361651826838) (lf 140202833862871) (lf 3506497)) (node (lf 10625612834976808763408) (lf 69823216705567) (lf 15906726059) (lf 11274616839)) (node (lf 57727112241189) (lf 1925327) (lf 9224480056518695862450) (lf 94569274638376))) (node (node (node (lf 647185) (lf 126456722931776) (lf 647185) (lf 647185)) (lf 12953460905) (lf 6510288921) (lf 3482023)) (node (lf 7895918115861830975622) (lf 94905178124558541550665770) (lf 15504007331) (lf 3490133)) (node (lf 2886000675) (lf 140200551833775) (lf 15906676909) (lf 1695879)) (node (lf 8560118009301034107016) (lf 14832738445) (lf 7986798679) (lf 98967589650476)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080185396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130303739125901) (lf 14430150867) (lf 16980599019)) (node (node (lf 9731940489) (lf 14227767368) (lf 9731940489) (lf 9731940489)) (lf 12550824083) (lf 68725718605909) (lf 3506467)) (node (lf 981886983952621714) (lf 68723570810925) (lf 108203214755541699262988326) (lf 3178861)) (node (lf 125906229436579) (lf 1630403) (lf 1941681) (lf 10201137176))) (node (node (node (lf 1351813) (lf 13893025846) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 1761367) (lf 16980484285)) (node (node (lf 12147990675) (lf 15436734566) (lf 12147990675) (lf 12147990675)) (lf 11437512784544503578662) (lf 9298167940976811344076) (lf 3359031)) (node (lf 10805829783) (lf 139100905906333) (lf 7047028777) (lf 3441021)) (node (lf 88859811084653856798556166) (lf 44535120453701) (lf 2007267) (lf 1278019))) (node (node (node (lf 40134926082057) (lf 125356808634426) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 53332287348809) (lf 2072801)) (node (node (lf 954862087519223940) (lf 125359358771296) (lf 954862087519223940) (lf 954862087519223940)) (lf 101717107974297) (lf 53332690051161) (lf 3195205)) (node (lf 123705863954589) (lf 106115691405487) (lf 68726792478821) (lf 12080021511)) (node (lf 57727649128457) (lf 1053962173398220994) (lf 16443547861) (lf 105564391079976))) (node (node (node (lf 647215) (lf 1597512) (lf 647215) (lf 647215)) (lf 1466419) (lf 119311441764505) (lf 3211535)) (node (lf 1261056275853262856) (lf 105015911211163) (lf 59930430972003) (lf 3277149)) (node (lf 12013838499) (lf 9371806279240076607646) (lf 139104127590605) (lf 15033491552)) (node (lf 58827831861283) (lf 778319) (lf 16577781975) (lf 11543273516)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 6936768500368374268044) (lf 14430134419) (lf 17114816731)) (node (node (lf 11879587985) (lf 15435874376) (lf 11879587985) (lf 11879587985)) (lf 169328817643570) (lf 123709890978005) (lf 3375401)) (node (lf 121506572230797) (lf 103916399665325) (lf 9076870068535266394278) (lf 3285391)) (node (lf 99517145063557) (lf 55531042054213) (lf 1007735) (lf 117657945423896))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (lf 12819226795) (lf 122610110881991) (lf 14093884496544902529086)) (node (node (lf 12147990681) (lf 17047347326) (lf 12147990681) (lf 12147990681)) (lf 105015777091735) (lf 1826911) (lf 3359035)) (node (lf 12819095703) (lf 35738356244511) (lf 15638257833) (lf 3359103)) (node (lf 127005338443943) (lf 745551) (lf 2023635) (lf 1695900))) (node (node (node (lf 684626317392527492) (lf 13087801408) (lf 684626317392527492) (lf 684626317392527492)) (lf 12953460911) (lf 53332287332425) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 126459138850916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288703145) (lf 12986944727638820388896) (lf 3195211)) (node (lf 106113677893785) (lf 140200686117047) (lf 13429720636300764741676) (lf 12483354682)) (node (lf 92919941079177) (lf 7315497029) (lf 2023543) (lf 13892911144))) (node (node (node (lf 1433745) (lf 14362894422) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 1794139) (lf 3211543)) (node (lf 101715631349911) (lf 9224227824150620029082) (lf 13134568226422340206660) (lf 3293535)) (node (lf 8338730055520019054755) (lf 1441187619047604256) (lf 9298226494919463764140) (lf 15436144742)) (node (lf 129204227498147) (lf 1827023) (lf 966760) (lf 13892943916)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 51133264076883) (lf 9372081034554964132026)) (node (node (lf 10109185075051814371347) (lf 14228774996) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 103915996995749) (lf 123709890928845) (lf 3260721)) (node (lf 2214846487) (lf 139100906021037) (lf 9076870067985174806694) (lf 3391859)) (node (lf 125906229502117) (lf 125908377247941) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 1122439) (lf 105565599039546) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 9076798002144061571222) (lf 17114816735)) (node (node (lf 14295670937) (lf 126458065109076) (lf 14295670937) (lf 14295670937)) (lf 7010591510958326464662) (lf 69825364451415) (lf 3350935)) (node (lf 53328528793625) (lf 69823350956079) (lf 7315742819) (lf 3539327)) (node (lf 127005875364007) (lf 1679555) (lf 2056371) (lf 15302099044))) (node (node (node (lf 95118293049477) (lf 116561118134336) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766673) (lf 48933972287513) (lf 3252619)) (node (node (lf 118209782161559) (lf 139653412798566) (lf 118209782161559) (lf 118209782161559)) (lf 864792845495894168) (lf 15504023779) (lf 3211601)) (node (lf 106113677861009) (lf 105015911309471) (lf 130307900350637) (lf 1597575)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 974903) (lf 125355600674856))) (node (node (node (lf 1695919) (lf 15302418532) (lf 1695919) (lf 1695919)) (lf 12282405043) (lf 16846135515) (lf 3408153)) (node (lf 12416393353) (lf 35738222026805) (lf 9003074085041039229092) (lf 3490145)) (node (lf 55528894308389) (lf 12953559217) (lf 16040943847) (lf 10470227992)) (node (lf 1053944579064422562) (lf 123709085556881) (lf 2056315) (lf 125355869110316))))) (node (node (node (node (node (lf 155653) (lf 102266661453876) (lf 155653) (lf 155653)) (lf 103915460059301) (lf 5839167571) (lf 8523833435)) (node (node (lf 3288604689) (lf 17047249022) (lf 3288604689) (lf 3288604689)) (lf 12282388643) (lf 1810525) (lf 3178785)) (node (lf 102814874558611) (lf 35738221977645) (lf 1892455) (lf 3359079)) (node (lf 125905424130211) (lf 680003) (lf 1958125) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 1531274456747122756) (lf 14020088513050138345532)) (node (node (lf 10537345171) (lf 15301640271) (lf 10537345171) (lf 10537345171)) (lf 1499191) (lf 121510330736797) (lf 3473717)) (node (lf 4228112407) (lf 139101174472861) (lf 7047274537) (lf 3375485)) (node (lf 8412526040113556504708) (lf 98530627489893313900199942) (lf 13651140118577370775602) (lf 12215091254))) (node (node (node (lf 22541666164741) (lf 116560715481146) (lf 22541666164741) (lf 22541666164741)) (lf 35737416572945) (lf 53332287348821) (lf 2089185)) (node (node (lf 810733705035399300) (lf 126458199326806) (lf 810733705035399300) (lf 810733705035399300)) (lf 9076653868811560468630) (lf 123710025162911) (lf 3522881)) (node (lf 10625756950164884619280) (lf 69823216672799) (lf 16846282987) (lf 11275395112)) (node (lf 57727649128487) (lf 1794243) (lf 16980549861) (lf 98967321215016))) (node (node (node (lf 253959) (lf 138551351017536) (lf 253959) (lf 253959)) (lf 11879653521) (lf 5973286937) (lf 3514795)) (node (lf 1253401) (lf 94905178124558541550665754) (lf 15772442787) (lf 3539285)) (node (lf 87650737709102135901454371) (lf 140200551833759) (lf 16980484301) (lf 14228185172)) (node (lf 1400875) (lf 8707854109071898083468) (lf 17114783975) (lf 100067101294636)))) (node (node (node (node (lf 1106053) (lf 12080242740) (lf 1106053) (lf 1106053)) (lf 103915728511141) (lf 14698586323) (lf 16980599003)) (node (node (lf 10805715081) (lf 14362001480) (lf 10805715081) (lf 10805715081)) (lf 6863008549520194945170) (lf 68725987057749) (lf 3227943)) (node (lf 10805813403) (lf 106115557187765) (lf 131407277777095) (lf 3162479)) (node (lf 99517413531813) (lf 1728707) (lf 1908945) (lf 10201194520))) (node (node (node (lf 1613957) (lf 116560447045686) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 52232775720983) (lf 9335178535360133824700)) (node (node (lf 14295474323) (lf 16912449615) (lf 14295474323) (lf 14295474323)) (lf 11437512784544503578646) (lf 9298167940976811344028) (lf 3408183)) (node (lf 12819112095) (lf 1564735) (lf 13282128667113555558440) (lf 3473789)) (node (lf 100616656707747) (lf 57729796874309) (lf 2007219) (lf 1597596))) (node (node (node (lf 92918464454789) (lf 126456320278586) (lf 92918464454789) (lf 92918464454789)) (lf 11879702701) (lf 6510288983) (lf 2072769)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 12986944728738600517712) (lf 3227973)) (node (lf 106113677910169) (lf 106115691405471) (lf 68726792478765) (lf 12080701492)) (node (lf 10920688686960707141640) (lf 1679437) (lf 16443547829) (lf 13087604776))) (node (node (node (lf 9961593105864873607174) (lf 1597519) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691421747) (lf 123709622509721) (lf 3260687)) (node (lf 10330573015638421454856) (lf 138001528610971) (lf 59930430971973) (lf 3162463)) (node (lf 11476983971) (lf 1581121) (lf 139104127590573) (lf 15301640199)) (node (lf 96218878664867) (lf 909391) (lf 16577781943) (lf 13087637548)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 8707709976289488486564) (lf 14698569875) (lf 17114816699)) (node (node (lf 7674638256168252833928) (lf 16912449608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 169328347856932) (lf 123709890977949) (lf 3408169)) (node (lf 14832378013) (lf 103916399665309) (lf 8781695141208057757862) (lf 3342703)) (node (lf 125906229469349) (lf 46734143692805) (lf 974947) (lf 123155503644696))) (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 16040452267) (lf 118211661586583) (lf 14093884496544902398014)) (node (node (lf 14295474329) (lf 117661971955796) (lf 14295474329) (lf 14295474329)) (lf 105015642841255) (lf 69825498701915) (lf 3391803)) (node (lf 14966841503) (lf 69823350956091) (lf 15638241449) (lf 3383707)) (node (lf 127005875314855) (lf 876623) (lf 2023603) (lf 14228357204))) (node (node (node (lf 95117487743109) (lf 12885491776) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766697) (lf 6510288981) (lf 3187075)) (node (node (lf 100615582834835) (lf 138553766936676) (lf 100615582834835) (lf 100615582834835)) (lf 106115288703129) (lf 15101321437) (lf 3244363)) (node (lf 123705863938201) (lf 140200686117039) (lf 15906726117) (lf 12886007872)) (node (lf 128104447402149) (lf 7315628109) (lf 1040503) (lf 116559507521576))) (node (node (node (lf 1695889) (lf 15033172035) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 6376104027) (lf 3227927)) (node (lf 119307817394327) (lf 9224227824150619963546) (lf 13134568226422340206628) (lf 3318163)) (node (lf 1351717) (lf 1441187618913386528) (lf 1957999) (lf 16912539772)) (node (lf 129205167038635) (lf 1958095) (lf 966744) (lf 116559775957036)))) (node (node (node (node (lf 1597603) (lf 139650057355316) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 51133264076869) (lf 2072701)) (node (node (lf 1237139) (lf 14362001487) (lf 1237139) (lf 1237139)) (lf 16443187381) (lf 123709890928797) (lf 3309873)) (node (lf 4228128799) (lf 139100906021021) (lf 1908841) (lf 3252619)) (node (lf 125905692565637) (lf 125907840311429) (lf 1007699) (lf 139648178307096))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 9076770979996205891734) (lf 17114587327)) (node (node (lf 12147990661) (lf 138552693194836) (lf 12147990661) (lf 12147990661)) (lf 9076653869361651925158) (lf 105784551419033653416149022) (lf 3375425)) (node (lf 35736342700049) (lf 69823350956063) (lf 7315742763) (lf 10201653272)) (node (lf 6715398561535624495238) (lf 1794253) (lf 1859795) (lf 15436316774))) (node (node (node (lf 112711552966797) (lf 117660629778496) (lf 112711552966797) (lf 112711552966797)) (lf 12953460909) (lf 5973385241) (lf 3285391)) (node (node (lf 118209782145171) (lf 139654889193596) (lf 118209782145171) (lf 118209782145171)) (lf 864792845361676440) (lf 15772459235) (lf 3391829)) (node (lf 123705863905425) (lf 140200551866551) (lf 139104127639725) (lf 589831)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 8523800679) (lf 126455112319016))) (node (node (node (lf 927837191354318982) (lf 15435874371) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550840499) (lf 14832853147) (lf 3424537)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 8707908163813707907236) (lf 3514795)) (node (lf 29140078338053) (lf 7121298999747529801888) (lf 17114718439) (lf 92369177608216)) (node (lf 1417261) (lf 14027432081) (lf 8523849851) (lf 126455380754476))))) (node (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 95119232770189) (lf 6107603027) (lf 8523833403)) (node (node (lf 5436088337) (lf 647240) (lf 5436088337) (lf 5436088337)) (lf 12282388627) (lf 53332555817045) (lf 3277089)) (node (lf 120409073885339) (lf 68723839311925) (lf 61029942616103) (lf 3228009)) (node (lf 99517413499043) (lf 811075) (lf 1941737) (lf 105563317338136))) (node (node (node (lf 1155205) (lf 12214403126) (lf 1155205) (lf 1155205)) (lf 7449468967) (lf 14564368581) (lf 1711436585126035516)) (node (node (lf 12147957907) (lf 15302516836) (lf 12147957907) (lf 12147957907)) (lf 34638307680295) (lf 139103053717661) (lf 3506485)) (node (lf 6375596055) (lf 103915996946589) (lf 7047258185) (lf 3391869)) (node (lf 1368103) (lf 963883583311200390) (lf 2023669) (lf 12483526714))) (node (node (node (lf 22541666230281) (lf 117660227125306) (lf 22541666230281) (lf 22541666230281)) (lf 11215841098488869093392) (lf 5973401685) (lf 2089153)) (node (node (lf 954848893111255172) (lf 138552827412566) (lf 954848893111255172) (lf 954848893111255172)) (lf 106115288719541) (lf 9371954918371161129118) (lf 3547567)) (node (lf 88521357631641) (lf 96114251522628260181950494) (lf 9224444023324234498218) (lf 11543085063)) (node (lf 57727112241161) (lf 1925315) (lf 16980549845) (lf 100066832859176))) (node (node (node (lf 385055) (lf 139650862661696) (lf 385055) (lf 385055)) (lf 12953460881) (lf 103971162662587912732344344) (lf 3547567)) (node (lf 48930482233367) (lf 94905178115550791936065562) (lf 8634112179769926238370) (lf 3359063)) (node (lf 11208532131) (lf 9371810785588751483038) (lf 16980484269) (lf 14362402902)) (node (lf 32438747504683) (lf 663631) (lf 17114783959) (lf 102266124582956)))) (node (node (node (node (lf 1204357) (lf 13893009460) (lf 1204357) (lf 1204357)) (lf 97318390243469) (lf 14295916691) (lf 16980598971)) (node (node (lf 11879456905) (lf 15033172040) (lf 11879456905) (lf 11879456905)) (lf 1482805) (lf 68725718556749) (lf 3309863)) (node (lf 121506840682651) (lf 106115557187757) (lf 131407143297191) (lf 3211631)) (node (lf 95119098552453) (lf 1859779) (lf 1712305) (lf 13892780056))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 103367511432038939215151174) (lf 2089087)) (node (node (lf 14295670931) (lf 16913129596) (lf 14295670931) (lf 14295670931)) (lf 11437512780695877238806) (lf 9298154428528259072156) (lf 3424567)) (node (lf 10671579287) (lf 35738356244535) (lf 15638257893) (lf 3506557)) (node (lf 127004935774371) (lf 57729259970569) (lf 2056439) (lf 1278024))) (node (node (node (lf 92919001325701) (lf 138550948364346) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783081) (lf 5973401673) (lf 1843393)) (node (node (lf 17044108140563) (lf 138553498501216) (lf 17044108140563) (lf 17044108140563)) (lf 106115288719513) (lf 12986944728738600517664) (lf 3227975)) (node (lf 123705863954585) (lf 106115691372719) (lf 68726792429613) (lf 12214255623)) (node (lf 10920940892388331929636) (lf 5436448837) (lf 16443416757) (lf 11274879016))) (node (node (node (lf 1187975) (lf 14227767363) (lf 1187975) (lf 1187975)) (lf 3959857203) (lf 123709622493337) (lf 3391763)) (node (lf 1261056276323049480) (lf 7010609527555859234970) (lf 59930430971941) (lf 3211615)) (node (lf 12013854883) (lf 1441187619047702576) (lf 130307497500845) (lf 15301927012)) (node (lf 102816082665643) (lf 1712335) (lf 16577650871) (lf 11543314476)))) (node (node (node (node (lf 1335431) (lf 125356405981236) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 8043744303020015894674) (lf 16846250171)) (node (node (lf 1204243) (lf 17046683720) (lf 1204243) (lf 1204243)) (lf 1387141674136125476) (lf 139103053766869) (lf 3457321)) (node (lf 14832345229) (lf 139100906021045) (lf 9076843046387410583718) (lf 3482023)) (node (lf 125905424130181) (lf 55531042021381) (lf 974931) (lf 125354526933016))) (node (node (node (lf 319495) (lf 138550679928886) (lf 319495) (lf 319495)) (lf 12819226791) (lf 9076798002144061571270) (lf 14093884496544365527102)) (node (node (lf 12147957893) (lf 123159530176596) (lf 12147957893) (lf 12147957893)) (lf 105015642742935) (lf 69825498701911) (lf 3244351)) (node (lf 1318945) (lf 35738356211759) (lf 1925227) (lf 3408255)) (node (lf 127005338427555) (lf 12175328519692063703106) (lf 2056419) (lf 14362574934))) (node (node (node (lf 95118293082253) (lf 12885549120) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 53332287332377) (lf 3195139)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 101716973658265) (lf 8302034753247350751392) (lf 3260747)) (node (lf 106113677893777) (lf 140200686117023) (lf 16980484331) (lf 1597447)) (node (lf 101716705222823) (lf 14832771277) (lf 974951) (lf 117659019165736))) (node (node (node (lf 1302663) (lf 15033983072) (lf 1302663) (lf 1302663)) (lf 3691405347) (lf 6376087579) (lf 3277079)) (node (lf 119307280507017) (lf 9224218816401005428890) (lf 13134550210374361710628) (lf 3408225)) (node (lf 29140078370853) (lf 12953575613) (lf 13503516619794991923246) (lf 17046683655)) (node (lf 1053937981860438178) (lf 12396576851988690042896) (lf 7919698008) (lf 117659287601196)))) (node (node (node (node (lf 873787397950718084) (lf 102266795671606) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 12544200349672429731908) (lf 1711436586065690716)) (node (node (lf 1269907) (lf 14362992726) (lf 1269907) (lf 1269907)) (lf 12685058213) (lf 123709890863261) (lf 3375413)) (node (lf 6375612447) (lf 106115557138605) (lf 7047274597) (lf 3449251)) (node (lf 125906229436549) (lf 125908377182341) (lf 1007667) (lf 11275567144))) (node (node (node (lf 1368199) (lf 12482838586) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 9076798002144061472918) (lf 9408965512754617893054)) (node (node (lf 14295474309) (lf 139652204838996) (lf 14295474309) (lf 14295474309)) (lf 9076653869361651925142) (lf 105785658223678075989245982) (lf 3408193)) (node (lf 53328528744465) (lf 69823216705591) (lf 7449960491) (lf 1277959)) (node (lf 1384489) (lf 1925325) (lf 1859763) (lf 16912711804))) (node (node (node (lf 918828891648401540) (lf 123158187999296) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686289) (lf 6510288969) (lf 3416479)) (node (lf 118209782210711) (lf 1531963) (lf 15369789603) (lf 3424597)) (node (lf 123708011454617) (lf 140200551866543) (lf 16980484325) (lf 1105992)) (node (lf 8560118005452542083208) (lf 13758931085) (lf 8523800663) (lf 138549740404776))) (node (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 12148170915) (lf 14967070931) (lf 3490073)) (node (lf 1269787) (lf 68723839311931) (lf 9003056068993060733092) (lf 3391845)) (node (lf 55528894341157) (lf 1597507) (lf 16040911023) (lf 94568200896536)) (node (lf 59926672416811) (lf 15101206673) (lf 8389615723) (lf 138550008840236))))) (node (node (node (node (node (lf 286727) (lf 13087703092) (lf 286727) (lf 286727)) (lf 130303739125925) (lf 5704933395) (lf 17114833147)) (node (node (lf 5436219409) (lf 1695816) (lf 5436219409) (lf 5436219409)) (lf 12550824099) (lf 68725987057755) (lf 3293473)) (node (lf 981871590655615122) (lf 68723839311917) (lf 61029808365607) (lf 3359083)) (node (lf 125905692565667) (lf 1614019) (lf 1941713) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 12214460470) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 9003002018649834406084) (lf 16980599021)) (node (node (lf 14295441555) (lf 15435874383) (lf 14295441555) (lf 14295441555)) (lf 11437260579116744491030) (lf 139103053652125) (lf 3522869)) (node (lf 6375858207) (lf 139100905971869) (lf 7047258153) (lf 3416479)) (node (lf 56628540153895) (lf 1035941177349128326) (lf 2056437) (lf 12886179904))) (node (node (node (lf 40133852274697) (lf 123157785346106) (lf 40133852274697) (lf 40133852274697)) (lf 97318524526761) (lf 48934106603545) (lf 17114603713)) (node (node (lf 954862087250788484) (lf 139652339056726) (lf 954862087250788484) (lf 954862087250788484)) (lf 101717107974313) (lf 1843297) (lf 3178821)) (node (lf 106113677910173) (lf 106115691405495) (lf 1941613) (lf 11543830572)) (node (lf 57727112224777) (lf 1925339) (lf 16980549813) (lf 102265856147496))) (node (node (node (lf 647199) (lf 589891) (lf 647199) (lf 647199)) (lf 7084346957107568115856) (lf 123709622509781) (lf 3162383)) (node (lf 1261056276323049494) (lf 105016045559979) (lf 1876069) (lf 3277145)) (node (lf 11476967587) (lf 9371810785588483047582) (lf 15906480301) (lf 15033171975)) (node (lf 58827831877675) (lf 647239) (lf 17114783927) (lf 105564659515436)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 130303739076749) (lf 14698602707) (lf 17114816747)) (node (node (lf 14026940553) (lf 15301640264) (lf 14026940553) (lf 14026940553)) (lf 1387141674136125476) (lf 12839366271999406669900) (lf 3326247)) (node (lf 14832345243) (lf 106115557187741) (lf 9076870068535266394310) (lf 3260783)) (node (lf 125905692598437) (lf 1613893) (lf 1071986469257216176) (lf 116558433779736))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 103367511432038939215151126) (lf 14093884496544902529118)) (node (node (lf 10537345157) (lf 17046683727) (lf 10537345157) (lf 10537345157)) (lf 11437512784544503480342) (lf 9298167940976408625308) (lf 3522871)) (node (lf 12819095707) (lf 35738356244527) (lf 128108608659625) (lf 3539325)) (node (lf 100617059377319) (lf 647245) (lf 2023651) (lf 1278031))) (node (node (node (lf 92919001391241) (lf 139650460008506) (lf 92919001391241) (lf 92919001391241)) (lf 11879702697) (lf 5973401625) (lf 139654889996480)) (node (node (lf 84023517438318590189256710) (lf 139653010145376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107875993) (lf 12986944728738332016672) (lf 3162443)) (node (lf 88521223381137) (lf 106115691372703) (lf 68726792233005) (lf 12214919222)) (node (lf 97318121824421) (lf 6241755205) (lf 1135041811574325428) (lf 11274936360))) (node (node (node (lf 1302673) (lf 14228676692) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 123159866687700) (lf 3162391)) (node (lf 10268893321) (lf 9224227824150620029098) (lf 57731139018789) (lf 3277151)) (node (lf 15235113123) (lf 1441187619047702560) (lf 139104127393965) (lf 15435874311)) (node (lf 102815948431523) (lf 1695943) (lf 7919698008) (lf 11543371820)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 8707709974640019669132) (lf 1744981) (lf 16846119099)) (node (node (lf 1812127763) (lf 14227767375) (lf 1812127763) (lf 1812127763)) (lf 169328817643556) (lf 139103053766813) (lf 3244337)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 9076870068535266164902) (lf 3359091)) (node (lf 99517413499013) (lf 97926681079912863791333380) (lf 974899) (lf 126454038577176))) (node (node (node (lf 581639) (lf 139650191573046) (lf 581639) (lf 581639)) (lf 16040583343) (lf 8191327264458147414166) (lf 14093884494345342271550)) (node (node (lf 14295441541) (lf 125358553464916) (lf 14295441541) (lf 14295441541)) (lf 135802505322663) (lf 69825498701855) (lf 3277119)) (node (lf 35736342749209) (lf 69823350956087) (lf 7449976939) (lf 3441023)) (node (lf 127005875298467) (lf 1695949) (lf 2056403) (lf 15033663584))) (node (node (node (lf 112710479126669) (lf 13893107776) (lf 112710479126669) (lf 112710479126669)) (lf 11879686313) (lf 5973385289) (lf 3227907)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 106115288604825) (lf 6913040483) (lf 3178833)) (node (lf 123705863938193) (lf 105015911309487) (lf 15906726061) (lf 1105987)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 974935) (lf 123156577386536))) (node (node (node (lf 1433735) (lf 15301640259) (lf 1433735) (lf 1433735)) (lf 3691405331) (lf 14967087323) (lf 3375385)) (node (lf 10805780617) (lf 1548349) (lf 9003074085041039229124) (lf 3440993)) (node (lf 55528357437477) (lf 12953575601) (lf 13503584176538181550126) (lf 17046757502)) (node (lf 1053944579064430763) (lf 15101206733) (lf 852056) (lf 123156845821996)))) (node (node (node (node (lf 1122437) (lf 105565330604086) (lf 1122437) (lf 1122437)) (lf 4228259887) (lf 1531274456747122770) (lf 1711436586065690684)) (node (node (lf 1728659) (lf 15033172047) (lf 1728659) (lf 1728659)) (lf 16443154597) (lf 139103322218653) (lf 3391797)) (node (lf 2080595991) (lf 106115557138589) (lf 57731273498665) (lf 3187075)) (node (lf 6641602578041397330052) (lf 954875284410613892) (lf 811091) (lf 11544002604))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 9076798001593970114710) (lf 2089213)) (node (node (lf 14295670941) (lf 123159664394326) (lf 14295670941) (lf 14295670941)) (lf 9076626847213796245654) (lf 123710025195735) (lf 3440961)) (node (lf 53330676293657) (lf 69823216705583) (lf 109412288176133265261609002) (lf 1278087)) (node (lf 26940786663461) (lf 1794255) (lf 1728691) (lf 17046929534))) (node (node (node (lf 253969) (lf 125357211287616) (lf 253969) (lf 253969)) (lf 106114751733905) (lf 53332287234073) (lf 3449251)) (node (lf 6715326495144419672198) (lf 33539064422427) (lf 15772475619) (lf 3473749)) (node (lf 8265006124671624741008) (lf 140200551866527) (lf 15906676941) (lf 1105999)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 8523800631) (lf 139649252048936))) (node (node (node (lf 2214731785) (lf 16913031292) (lf 2214731785) (lf 2214731785)) (lf 12148170899) (lf 16846151899) (lf 3522841)) (node (lf 1270064574955216914) (lf 68723570860085) (lf 9003074083391570215076) (lf 3424613)) (node (lf 95119098552483) (lf 565315) (lf 140203773485287) (lf 98966247473176)) (node (lf 97318390292645) (lf 1008921229322190992) (lf 8389615707) (lf 139649520484396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2376225845d1115 0x77a1e2c3c50039 0x1f3246fc5310366 0x147429388910366) (w 0x55c0a4807a91c3 0xc5c174821491c7 0x239e393869e91cb 0x187a474c51d0be1)) (q (w 0x197c35048eb8c02 0x23be39386da91db 0x23c624a84a10791 0xa42361c6650d85) (w 0x1c5438048f384d6 0x195a47bc6a311eb 0x19a232bc0090cb2 0x2403586550e42))) (q (q (w 0x196638e86be8cab 0x1aa247cc4530be9 0x1ccc38146a98e66 0x23ee20985c08e07) (w 0x1c9247ec5d50be1 0x240635e88ff8e4e 0x240e09f836f0c42 0x86410a816703f1)) (q (w 0x2416136829083f3 0x1ca2331c6630dc1 0x5e4147490791da 0x242e2b084f89213) (w 0x24362b0819909f1 0xb8430f81fd06d9 0xc240be828e83fb 0x24460ba828e921f)))) (q (q (q (w 0x223a489c0550431 0x10407549158a66 0x1c5e38b85a28083 0x1ea48bc5231121) (w 0xf6c1cf491982b6 0x7426e84fd09f2 0x21a405c80b5014a 0x1a9248dc5cb0eba)) (q (w 0xa3c20e891d8cc6 0x18942ce84ed09d6 0x13bc20e491f8c42 0x197c35086dd051e) (w 0x187a277c91f0e52 0x1c9c33c465f8a8e 0x102421a469f8d3e 0x248633286a6923f))) (q (q (w 0xf22491c44f1115 0x13da249c49d0926 0x189e31383c90732 0x1ab639b871d0d59) (w 0x16d4304860b0c4d 0x1cde142801c8c4f 0x37e09680a101bd 0x249626c852f0a21)) (q (w 0x249e0c9853309f1 0x1aba398c7330e61 0x102421d46af8cca 0x1c9439386f49253) (w 0x1be2495c4cd0e4b 0x4c407046f98df6 0x1b42496c2bb057e 0x1ac1da86690e42))))) (q (q (q (q (w 0x24c619e8632925f 0x1f32337c71f0cdd 0x1d4400e4915922a 0x1c7437f483b9076) (w 0x1d8c44c807a8dff 0x24d622285f29267 0x24de4048193111d 0x1fe2437c86f0039)) (q (w 0x239c35e49398316 0x95c13087e69277 0x1a063908680927b 0xa8249fc5e50871) (w 0x604150494184fa 0x77c0b281a29287 0x1c9c37e41a383c2 0x2516126807a8dfb))) (q (q (w 0xae2330c6610d45 0x4ac03d4947869a 0xae24a5c22d1293 0xb024a6c1ab0506) (w 0x251c1a6894f8b66 0x1b7a4a8c1af128f 0x1ea36fc7010e2a 0x23dc27a434b8696)) (q (w 0x2556135829292a7 0x255e0d58283057d 0x18f238ac7150e55 0x166c310450d8a1a) (w 0x256630086208e57 0x256e2fd854d0c3d 0x13e24aec1b303b9 0x136427b495f8aba)))) (q (q (q (w 0x258e2ec85f092c3 0x724b2c93b06e5 0x7824b3c289050e 0x1ff24b4c257031e) (w 0x1e624b5c303060a 0x2474210496d860a 0x25c60d7807a92df 0x7824b9c3470579)) (q (w 0x1ea4bac1df02ca 0x1c8a1a9c35306aa 0xbe43f243558e62 0x175c2f949778606) (w 0x25ee22585f292f3 0x25f6304860b0791 0x17c24bfc24700f5 0x12d431949818a36))) (q (q (w 0xd261a4834a9307 0xd2e306861311b5 0xbd24c2c1050791 0x114c2f9498783de) (w 0x262e0bf81d69313 0x1cda4c6c10100f5 0x9841bd47378506 0xd741af807a931f)) (q (w 0xd7e2ec85f286bb 0x10824c8c5e70579 0x1af42ca865d0db6 0x1fda32ec3730be6) (w 0x213236dc8cd060e 0x82408b499385f6 0x265e1ab82ee932b 0x13e24ccc6d10769)))))) (q (q (q (q (q (w 0x17b415e499b89ba 0x26360f6898c933b 0xbc24cbc1ed132d 0x1ec4cfc10106b2) (w 0x167431049a1932e 0x177c19e82aa9347 0x269e38e86dc934b 0x54c42e49a98e52)) (q (w 0x192445a49ab82a2 0x26be29485f6935b 0x13d447bc8f7051d 0x169c02a89a09363) (w 0x174c46a49b38b56 0x26d62fb85f30a4a 0x26de2cb859d0c65 0x18d24dcc60505c1))) (q (q (w 0x10ba31ac6370b22 0x1c74394442f8806 0xa54483861e8c6f 0x187a14ac26d05fe) (w 0xbe414749bb8bf6 0x11743d649bd84da 0x1b3c1da49bf8bee 0x94403d46538ca6)) (q (w 0x190c3df425184ca 0x1eda132c5f10ba6 0x1442132c265137e 0x1e8c4dfc57b0366) (w 0x17442e985d90f7e 0x1ee43dd85f309b2 0x1494290845d0f3a 0x1eb4132851b0a52)))) (q (q (q (w 0x154c26d84f69383 0x2716127807a9387 0xdb24e3c18309f1 0x137c28749c9866e) (w 0x174c2f949cb8af2 0x273e2e885f2939b 0x13f24e8c5d50be5 0x274e2e48195073a)) (q (w 0x6b427c85830a21 0x274c053801d0306 0x1ed43bc85c90bd2 0x115c22684630f66) (w 0x136432187bf139a 0x14843ce87b90f76 0x1edc3d685290a4a 0x1cfc132851b1382))) (q (q (w 0xe641e442658f56 0x270621386090c16 0x27024eac399084d 0x61c00e49c18b6e) (w 0x1c4435b49d78336 0x276603583450cd6 0x276e1ef85410791 0xbc24eec309051d)) (q (w 0x1b924efc281068e 0x69c0e646e58e66 0x166430f41cd8a3e 0x111446149e189e6) (w 0x278e2f585ed1172 0x17d24f2c52f03b1 0x27a62ec89e788ba 0xafa4f5c4630bed))))) (q (q (q (q (w 0x11742fb49ed81b2 0x24660a6891893df 0x13f41ed8023073d 0x274c0ca81dd09f2) (w 0x136429789c68047 0xc640f9821693e3 0x196632c867a93e7 0x233a33ec6fb0cf9)) (q (w 0x16c10c49f58c92 0xed432d86d493ef 0xdb236ac6e90cb7 0x6ac15d46e985f6) (w 0x27ee29085f493f3 0x27fe2ea89fd88ae 0x17da4a9c9531379 0x25bc4de4a0188ae))) (q (q (w 0x13e427b8173071e 0x280429288d50ad2 0x183442785b50b4e 0x181c44188b112fa) (w 0x14c43ef496f88ae 0x23541c8895302f2 0x21944b7851b0a5a 0x213c2c985950c96)) (q (w 0x17cc30388950c1a 0x181c44a84571036 0x36416782bc92a7 0x254c4ff88d892df) (w 0x23624a9c607112a 0x1240764a038baa 0x36415e404988b2 0x11441c8842288b3)))) (q (q (q (w 0x115409f80e6940b 0x282606c843a940f 0xed2505c6fd0d25 0x176441b46d38da6) (w 0x283e06d82be941b 0x1082508c0b10f7d 0x164c2ca84f50dbe 0x139c4da44f58bea)) (q (w 0x13e236fc60708ae 0x115c4d74a138a5a 0x285449387de942b 0x15a44a985b50b4e) (w 0x22c44be86df11aa 0xa822b4c6071106 0x17d236fc19305a2 0x6cc15d49278bae))) (q (q (w 0x25f628e85f492a7 0x15a630385691129 0x1ac36b871f0ccd 0x17da50cc3f5142f) (w 0x2fc3df4a1b88b6 0x287e22085f6943b 0x19fa334c66900d5 0x146c50f46658cca)) (q (w 0x23c42d386271382 0x18244418569117a 0x1ffa313c6071162 0x2cc3df467f8432) (w 0x19ee38e867a91e3 0x13c4380c7150e01 0x24b60d5892c8e2b 0x188c4e0c9a9083d))))))) (q (q (q (q (q (q (w 0x19863308694943f 0x241234ac48b119d 0x9ac4ee490585fe 0x1b7e2e586de93bb) (w 0xa82510c48b083d 0x1c042794a238626 0x2896051801c8e03 0x153433f4a27815e)) (q (w 0xcac161467f8a8e 0x28ae17f89589453 0x18824efc61513bd 0x25224d4ca211352) (w 0x252615f82bd046a 0xa42156c26b0559 0xa42516c26d05f2 0x13ca34fc0ed0d3e))) (q (q (w 0x135c28f81cd1416 0x28be0d282c29417 0x2192518c4550d3d 0x247420f4a33860a) (w 0x14251ac291123b 0x22e045801f01ee 0x10ec21e840f0989 0x2546165895081ef)) (q (w 0x28de2f1857b0a1d 0x22365c71b0d95 0x18ca004c71f0ca2 0xad40ef46518bf6) (w 0x6c42be85109473 0x5c251dc5a50b52 0x7bc1084a3d83de 0x65427c4a3f82fe)))) (q (q (q (w 0x165c2f94a418b86 0x1a8431b86209487 0x17cc14885910c6f 0x16542f94a459486) (w 0x1a9437d86e1083e 0xa42523c48308b6 0x116c5238a499486 0x1d4403d4a478612)) (q (w 0x292e26c8a368ea3 0x28d62cb85951469 0xb0428a80d90749 0x293629781b309b2) (w 0x12ae25783bb0955 0x2172257c4d90a1d 0x16443104a4f8c8a 0x1c743948a518be6))) (q (q (w 0x290c4888a538d42 0x294c1474a558612 0xf0c2544a439486 0x17542f74a538772) (w 0x14042d484fa94af 0x18842cd841c8a03 0x16a622985f68b37 0xc2442f817d1485)) (q (w 0x120c52784530c8a 0xd441af87c494b3 0xaf4057873694b7 0x93c03d836301ae) (w 0x93e2f382cf04c6 0x215c52689d110c1 0x72526c2cf0ea6 0x2bc051804f12ea))))) (q (q (q (q (w 0x29341b0836300f6 0xb3c299875310ae 0x215c229824f0bce 0xd7c40f424f8ea6) (w 0x1e143e4824f149b 0x29545298a590c8a 0x186c2558a4f08a6 0x93e5238483082e)) (q (w 0x93a255c04f0125 0xd8c03d424f8c86 0x97c4a24a4f86c2 0x27fe4ff8852928b) (w 0x29663a185290eb9 0x1f6a48bc9170f99 0x245e48b85290a42 0x17d252ec26b1221))) (q (q (w 0x29862948a5f88ae 0x298e1a7834d00f5 0x18c2501c5d31405 0xafa532c32b0ae6) (w 0xa40644a678e6e 0x18de2fd86368193 0xd7a534c1af0575 0x1345334a6b88ae)) (q (w 0x231c0d988df01b2 0x220c2e885d71406 0x35c4b84a678eee 0x23624b8c2bd0576) (w 0x25c42f58a6d93f6 0x13c026873714c6 0x299c3bb88831162 0x237c536473784c2)))) (q (q (q (w 0x115c1308a670e6e 0x20dc4d782cd0fbe 0x1e6c44a845714d6 0x114c326888c8e6f) (w 0x1cdc4e68a6788ae 0x29b622b89cc8e6f 0x1cdc4328a6f90a6 0x214a127c24f148e)) (q (w 0x136427d473788ae 0x35421c44fb831e 0x4444b382f481ab 0x18541e4411180b2) (w 0x7343308292948f 0x29c6229835e8cc3 0x12b2539c5270be9 0xf8604983e100aa))) (q (q (w 0x12b62eb85d91059 0x20b61db83bf0951 0x11e623c847b05e1 0x1e4a23dc98d0429) (w 0x283253ac45308b6 0x29de2f98a0d8ba6 0xbb253cc35f0e9d 0x1f8a179c2f30b72)) (q (w 0x29d42f94a7b86be 0x19ae388866a94fb 0xbcc513c1ef144d 0x188253fc07b0202) (w 0x16c421e4a818bf6 0x440634437886e 0x7cc249843d8032 0x1ec1a4810105e6)))))) (q (q (q (q (q (w 0x16c612c82490642 0x2a0e333871f0d05 0x17ca0a0c06b0282 0x29ac4294a8588ae) (w 0x2232544c81f150f 0x17cc545c45708a6 0x132c1d4842c951b 0x10b6541806a8753)) (q (w 0x2a22541c5610a01 0x2a3e5468a0d0c8a 0x442548c5290be9 0x7cc30a8215062e) (w 0x1d74088c5570926 0x115c44388690926 0x9641a48a7e9527 0x1d744438a930492))) (q (q (w 0x1eb4186845710d2 0x1a9c4824a7f88ae 0x28ac353c72f0d8a 0xd7c22b8a7f107a) (w 0x1b165448a8f0906 0x208c249874f0221 0x191c41b41119052 0x1b144128457139a)) (q (w 0x17ca249ca8f1512 0x29ac3c486c588b6 0xbfc5224a7f8bb2 0x29fa54ac45b1527) (w 0x16c40884a7f8926 0xbdc17f87a3103a 0x1d3c4148457148a 0x124c5448a7f104a)))) (q (q (q (w 0x2a3c2418417051a 0x5b60b685c08223 0x17d2249c9cd0ffd 0x19343f345b18a4a) (w 0x446547824f0222 0x741ea802107c1 0x43408184a90432 0x97402a81ef13b6)) (q (w 0x268417782f108f2 0xa0418b861306b6 0x2a0a1eac82d14a6 0x13bc20e885f071e) (w 0x17dc2ca81730a36 0x9b422985f31486 0x1ca438e86dd05fe 0xf5441c83e19456))) (q (q (w 0x186c20b81110906 0x21721eac85d0ea6 0xf5443285d31312 0x165448e829287ab) (w 0x29d4149c5f30b2e 0x5cc089837b059a 0x12a41ef848313ee 0xc841a3828108f2)) (q (w 0x44e12d861b082e 0x191423cca93109d 0x2a2c08989cd0906 0x2192088c11107aa) (w 0x444089ca6f0c86 0x18540f982ee87ab 0x13ba36ec28109df 0x17ca277c281062e))))) (q (q (q (q (w 0x21043a8482d8e6e 0xec01e82b88ea3 0x21063a8807b0502 0xf5248ec0d9086d) (w 0x1882088c1110c9a 0x179c16143d59382 0x270601d803d0eee 0x276e2f680dd0579)) (q (w 0x28ae222845b0f21 0x17da088c11104c9 0x19142494a438a36 0x1f9c32687f708a6) (w 0x1a12088c24f0222 0x842127c6990e22 0xba618b811705d2 0x1a1621c85bb0a21))) (q (q (w 0x15d436887210e19 0xe3c20e4699876a 0x1c3653088528da3 0x84c02c81ef1449) (w 0xbba512c3170432 0x26541794a538c2a 0x159c2ab83c9020a 0x26341084995862e)) (q (w 0x291a4c6c317022e 0x259c17982ef020a 0x82602c8209148f 0xc5c02a8a270429) (w 0xc5c23d8116944f 0x1641028a4688f7 0x2894513847b00b6 0x7bc177447b862e)))) (q (q (q (w 0x11ee4ca847a944b 0x265612e824b00f5 0x16c1008059148d 0x1ccc38b4201862e) (w 0x291e22d835e8e2f 0x259c081861705e1 0x7cc02c801d0792 0x84c4fb821903de)) (q (w 0xf5c0494967862e 0x150406383c9003e 0x45c10881050206 0x8224c6c317131a) (w 0x2652104c31700b6 0x29fe08b8a6f8202 0x92e42e824b11c5 0x45c2b385571309))) (q (q (w 0xd6403d8055144e 0x1e9c18b847b06ae 0x1d4c42b88510222 0x273443249859512) (w 0x114c4d08613144f 0x215c18b89ab029e 0x2a243d382810ea6 0x122c1f0414f930a)) (q (w 0x1bc321836487c3 0x1434161498580e2 0x24fc21b85bf0b6e 0x218406c846b0982) (w 0x175c2ea886510b6 0x1542286c5d10ba6 0xed4367871f0e12 0xf84089885c876b)))))))) (q (q (q (q (q (q (q (w 0x1e9a089c14f1072 0x293a0a7c3e11356 0x40c0634551930a 0xba4063c1170052) (w 0xc5c03d86cf80aa 0x2192384c35706b2 0x17cc42e85d30aa2 0xa34384883907c2)) (q (w 0x1d4c42b8111082e 0x44c3c2845b1512 0x259c104898c8aa3 0xf2408282ec8413) (w 0x824063805b040a 0x31e140831709de 0x16ac102c0db0579 0x136427b89d705b6))) (q (q (w 0x13ac42f850109f6 0x187c2108547071e 0x216c43087290dc2 0x175c2ea871d0df6) (w 0x1a9428d85d10b2a 0x24142fb85f30d42 0x31c41c860105fe 0x105c14687a70aa2)) (q (w 0x1d4c42b88510222 0x44c3c2845b1512 0x2a241ad8a2685db 0x1546089878508b6) (w 0x174c0ab8a4f10c9 0x20e41f085f310ba 0x2a243a988570aa2 0x1e143d382ed08b6)))) (q (q (q (w 0x42c17845518226 0x116c4e688650c26 0x154418b828105da 0x2a2408987850f4e) (w 0x259e2b382148e13 0x160431e85b50a21 0x216c43084c10372 0x175428d88e310ca)) (q (w 0x21742e885d30bae 0x20e41f085f30bee 0x215c3d385510e12 0x1e1422d8a890ea6) (w 0x2652089c2ed0226 0x2a243a9885706b2 0xf8441c42ed8226 0xd8c4ca455185da))) (q (q (w 0x11042c684d48e13 0x21941b289cd0266 0x215c384822d0222 0xbb40898a890ea6) (w 0x5c2116c55110ba 0xb6c15d42ed89ba 0x2684123822b0b5a 0x154618b828100f6)) (q (w 0x1d4c089820114fd 0x8b442b8111062e 0x1434416420190a2 0x275c04e81168a1b) (w 0x217c280820d0416 0x10842a3838f09d6 0x1bec39486e10c3e 0x1a8435285950e3a))))) (q (q (q (q (w 0x17dc14885f30a36 0x2174286878508b6 0x1d4c428811107c2 0x9b411681131512) (w 0x80441c82ff0c02 0x3c416142018f4e 0xd5c11585ad0576 0x1ec14083171342)) (q (w 0x215c0a781451072 0x8040488a890ea6 0x2444a540f18226 0xb0c0ea82da828b) (w 0x15442d681291292 0x24414083171342 0xf841254091828a 0xa3407880911072))) (q (q (w 0x44c544875310ae 0x12aa048c7a70402 0x114c14940f18b0e 0x149c46441138916) (w 0x21d43eb896313ae 0x44c3268129905e 0x28c0b988e501e2 0xd2402a82e9022e)) (q (w 0x1584424414f8642 0x296c522817905fe 0x75624584530226 0x1a74100c7330d61) (w 0x180417f890505c6 0x191c417884704d6 0xf1c0fc80f103aa 0x45c05180fd0212)))) (q (q (q (w 0x1c4037805506d2 0x3c60a7832b0642 0x273207eca0d1311 0x3f432688cf1516) (w 0x17c2078c0f106a6 0x1584464814f8a4e 0xb840f1821283ab 0x1ccc05186b10252)) (q (w 0x20bc13589050d3a 0x242094c84705fe 0x20f2078c11101e2 0x187a0f1c7c7142a) (w 0x82e30082ff0d4e 0x2732106c1730225 0x21d4441821388a6 0x1914078811108f6))) (q (q (w 0x7543eb422d8122 0x7563228a0d1312 0x4a2125c52712c5 0x233c42385fb067a) (w 0x8b40ea80fd105e 0xc84078837b05ae 0x193404886450122 0x82c0f140f18122)) (q (w 0x7e42a385870956 0xd3c0518109078e 0xd341a38111022e 0xb341bd8a6300aa) (w 0x3c604880f10642 0xd7c450844109a9 0x3f61f683f114e2 0x110422984d51141)))))) (q (q (q (q (q (w 0xdec1a888b1139a 0xfb407e8829059a 0xc8408880f107e2 0x1b3c1a440f18122) (w 0x29d41af40fd8642 0x20bc10682088213 0x42420b828d1046 0x3f620b828d01fa)) (q (w 0x17ca084c04b03ad 0x207424582ff146a 0x3f41af8a75105e 0x3c4048811114ea) (w 0x3f4326809081fb 0x20a4523878c81fb 0x31a07ec0f101fa 0x105c1468347087a))) (q (q (w 0x3f407880910222 0x191434a8478818f 0x24454585f30ba6 0x31e048864d018e) (w 0x4a62f386130c79 0x18f445485b50a1d 0x17442ea851b06a2 0x27342f985f71162)) (q (w 0xfc41f7878d08b6 0x24407e80c707e6 0x19ac035409181e2 0x2460488264818f) (w 0x22a06fc03b01bd 0xe241d3408b8072 0x3f61c483a481e3 0xe820eac38d09c9)))) (q (q (q (w 0xe2c20a41e3870e 0x8261f884c483f3 0x3820ddc03d0375 0xfb41ff40e18076) (w 0x14601c80508417 0x4a2106c387073d 0x14c451d412986b6 0xa4e2e5890c845b)) (q (w 0x342067c033019d 0xdc1d140d18066 0xba61f484ba806f 0x15d21a6c3e90979) (w 0xdfc1cb435387d6 0xe5e1f283f486d3 0x23820d4c0350351 0xfac2bb439f8a4a))) (q (q (w 0xe8e29989688743 0x265a1d2c2731349 0x156c4f943a78502 0xfd629784fa87c3) (w 0x249a1ffc5d511d1 0xc5c4d944158896 0x11e61f58698887b 0x8a23dc2811341)) (q (w 0xb3c4b840238022 0xea622483a88977 0x262035c66700d5 0x1a240b140998cda) (w 0x1126383853e82c7 0x112225ec7190b45 0x1c9c35944498e66 0x2663938098898b))))) (q (q (q (q (w 0x1baa25ec7270979 0x1c7c38544e58e3e 0x1ae38f806a89f7 0x2662286c7210d91) (w 0x1c6c366453f8e42 0x15d638d86728aa3 0x1c122bbc71b0d15 0x1c4438745878e36)) (q (w 0x168e37986f08b1b 0x1a3a333c6f30d0d 0xe3400e466b8d72 0xe1e1c3801c871b) (w 0x721dcc3b90039 0xdf400e438b8716 0xe261c4801c86fb 0x721e1c3c30039))) (q (q (w 0x21ac00e466d8eaa 0x1a1e434801c8ce7 0x72344c7eb0039 0x220c00e468b8f96) (w 0x1a5643c801c8d1f 0x7234cc7ab0039 0x21c400e46a190fa 0x1ac6403801c8d4f)) (q (w 0x72359c8510039 0x1e1c00e46b99046 0x1b3643f801c8d93 0xf2200ec8750039) (w 0x441e440198032 0x6e00d83c88023 0xda1e4c7590791 0x3c201bc3e70702)))) (q (q (q (w 0xfbc07e40f187de 0xdf63ab837c81fb 0x19b21c4c03f0711 0x1d7c33943e7805e) (w 0xf263b083c88cdb 0x1a22339c75d0d0d 0x1d0c34546878e8e 0x1a2e3bb868e8d13)) (q (w 0x1a62347c76d0d29 0x1dc435046958e7e 0x1a863b286a68d33 0x1ac2353c76310dd) (w 0x1d4c35946b18e96 0x1ae63a786b88d67 0x1b32364c73b0d91 0x1da400e46cd8ee6))) (q (q (w 0xa563008294803b 0x11ea367c52913d5 0x440d0447b862e 0x8442ab85610036) (w 0x16bc28b41a1842a 0x9ac15445138a26 0x1b8613582aa8a2f 0xbca375c28705e9)) (q (w 0x1bc61a4807b0202 0x1bc2379c5c909fd 0x926186824904b2 0xbba12cc04b0125) (w 0xc36140835b0c26 0x1bee080835905e5 0x174c50181b70d15 0x9bc13886568e0b))))))) (q (q (q (q (q (q (w 0xa2414383c284df 0x172426d85c084e3 0x10e42f480f08caf 0x11743c44707886e) (w 0x118c446470988c2 0x1e42385c7090f26 0x1e22387c44d08c6 0x2252387c70f1246)) (q (w 0x1c663cd871188c6 0x1c6e41284630f01 0x120238ec44b1139 0x239c355471f8c2e) (w 0x1c8613586e10522 0x1c9e3cd8461119d 0x1cce364844f0d41 0x1cfe443845d1141))) (q (q (w 0x1e3238ec71d1141 0x6a3aac8a108c2 0x19523abc1ef14a6 0x244a1bec37d0cda) (w 0x3e40ec4655862e 0x15410840f983b6 0x149c3eb4759862e 0x177c154475f9192)) (q (w 0x13e41ed820c8ec3 0xbec3d243db89fa 0x6434a47638f3e 0x8fc37447878036) (w 0x1af447389108dd3 0x6400886b28f57 0x4435847cb8036 0x107a3f5c01b0032)))) (q (q (q (w 0x643474407880e 0x11409e80ec900f 0x21462ee89829047 0x25923f5c80d0fd5) (w 0x3a2434ca2d05f2 0x1e1a435c0330062 0x24ec1b647878022 0x1f2e42b87ca90df)) (q (w 0x21c62028485083d 0x144243ac6bd06d9 0xe1438b48798ae6 0xfa431743858706) (w 0x474319487d87d6 0x494073411b8236 0x1bb4174487f826e 0x220e22d89cc8ddb))) (q (q (w 0x23542b585c30c55 0x18fc432456b8ffe 0x72443448e18c96 0x9b409f8a3110d3) (w 0xcbc1b648e585f2 0x344074490d847a 0x19d41b480030086 0x21ac03580c70d8e)) (q (w 0x21ae324889e8007 0x244609b833106dd 0x2394486886b0006 0x198c35e8421079e) (w 0x16542eb85d90cfa 0x1a9447385270a52 0x28b42fb85f3146a 0x206a472c45b05f2))))) (q (q (q (q (w 0x19f407649138c7e 0x239435280450276 0x116c4708913145a 0xdfc21048e59106) (w 0x1a0407f49138706 0x19c604b80d10ce2 0xf3e20f83cf0841 0x107e1f283e9099d)) (q (w 0x248e11e832f06e1 0x249e1c5838d0b81 0x1bbc1cb834d099d 0x248c03580c70dae) (w 0xe5c37c84ce80d7 0x139436c86c1069a 0xcbc363850d06e2 0x149c0e4800306d2))) (q (q (w 0x116c02480ed0bee 0x26bc0354003827e 0x19f433d86c10dee 0xe09f845b0006) (w 0x1aa024c63f0ee9 0x19f433d86c10dee 0xc021839301da 0x21c4470813f0092)) (q (w 0xf3c21085d90bae 0xe22d86c50b2a 0x58a024c63f115d 0x133c00486f903d2) (w 0x21fc06681c7038a 0x4e40318a0701da 0xb7c092809880d7 0x7a41b784cf0012)))) (q (q (q (w 0x19ec22486c10dee 0x1ac33b86790cfa 0x194c36c83a1072e 0x1b1c286854709f6) (w 0x149c19383690c56 0x171c2fb89af04ca 0xcc403280630ad2 0x15aa004c45b0272)) (q (w 0xdbc17b80638c7e 0x3b433e86c10dd2 0xcc40048043072a 0x4e422d80490ad2) (w 0x10841e7800311c2 0x16442c985950baa 0x244c43886c50b2e 0x18a001c45b0092))) (q (q (w 0xdcc17b800985f6 0x238409f80ed0392 0x1b0c33285f70a4e 0x15a422d80030dc6) (w 0x18e31f89f48007 0xc9c00440038006 0x2384121826506e6 0x19f436085f70a4e)) (q (w 0x15a422d813d1046 0x2394441800300c6 0x2629385f68007 0x1ae019803101d5) (w 0x1ba204cc4850999 0x2ec36440cd8666 0x18fc3cd40eb8152 0x6144fb801a824b)))))) (q (q (q (q (q (w 0x174c3248a7c8273 0x213a001c003024a 0x4ec076413d8c7e 0xcac5174045808a) (w 0x116c4e6813c82c7 0x2ec41d413d8f06 0xb1415041c58152 0x9bc36941c784f2)) (q (w 0xe001813c83d3 0x201a09ec5d91001 0x22942b1801b0022 0x174c2f8426f8aba) (w 0xd3631f88bd05bf 0x22221c9c13f06dd 0xc1a683958a52 0x4400c86cc8007))) (q (q (w 0x22ea1a6c8ad0036 0xe8600187991436 0xc1d085291125 0x18fc4e687de8007) (w 0x1f4c3bd845b0fba 0x1dac49740038006 0x24ba1d0c8a310ee 0x11263f787450fd2)) (q (w 0xdfe1c1837f0839 0x132a1c1c27f0d71 0x1e7a242c3e507d2 0x6640c486870152) (w 0xb1413c82a1033a 0x2a405d801c899f 0xc743cf44e58f6e 0xd444c8431d863e)))) (q (q (q (w 0x123e36a848e89f7 0x2352286c4631111 0x1fda2b5c8c90c86 0xdca329c7b7064a) (w 0x133a09dc2430276 0xcf431844cf8b96 0x22d432188bc8cef 0x17dc2f884610ba6)) (q (w 0xbfc40246c19436 0x115c3c446c785fa 0x1b043c785f70dab 0x13840db85108d83) (w 0xce41b646d78bd6 0x96c048423d847a 0x1cf43d4892e8db3 0x2ec05486a68dc7))) (q (q (w 0x1bbe25886508dd3 0xe5a37bc2fd10a5 0x122c268841d079a 0x13641494397827e) (w 0x1eec05486988eeb 0x1ea6321888c8d33 0x1fa62e9848b112a 0x4fc1cb806b142d)) (q (w 0x287a1cbc13b1222 0x18042f985950fd2 0x201e22d85290dee 0x269c2f985951441) (w 0x122c411c6210e52 0x15aa438c45b0c02 0x17ca43fc45b139a 0x1b04294845b0fd2))))) (q (q (q (q (w 0x165436847e98006 0x269c26c85f309ee 0x18844e6872911b2 0x1ea443f85cb0fd2) (w 0x146c403854710e2 0x14a429186f70c02 0xc360845b0a4e 0x1b4636085290f12)) (q (w 0x191422d89cd11a9 0x137401386988def 0x1584541821909b2 0x96c37b81990526) (w 0xc04249425b8a36 0x116c300848b1046 0x124c4e688ce8927 0x116c322864d04b6))) (q (q (w 0x209212dc5270a46 0x29d44e644938bb2 0x96c322864d0f36 0x222400186c10da2) (w 0xe5a12dc6c10a52 0x1cbc33286c3121a 0x1be42428729134e 0x122c30086210e5a)) (q (w 0x1654132831f10a6 0xe5e22d82f71312 0x108e39489a70845 0x2252368c5290f51) (w 0x116c2f986f78ba6 0x14a412d83970da2 0x99212dc0030d82 0x96c3c44397863e)))) (q (q (q (w 0x14a444486c10a52 0x1ea437b425b8d82 0x122c54a46d18be6 0x116c36847a99012) (w 0x2732368c5290f52 0x1b443c447a98882 0xc12d88890a52 0x14a441e86c10a52)) (q (w 0x122c48140038d82 0x1b0622a8a2084b7 0x115424584230c39 0x1e8c05d86b88847) (w 0x1eec05d86988da3 0xc7618e84ce8d33 0x2a0a267c4dd0525 0x241c14747e98332))) (q (q (w 0x177425a862e900f 0xa0c142838690e3 0x9e416482be90ff 0x78e01581e29147) (w 0xde01b85510da5 0xa822a8c28112e5 0x23960c5827b0622 0x7d2131c2631389)) (q (w 0x40c178490382d6 0xa1c51249078512 0x248e48386cd121b 0x28c2481c22f1205) (w 0xbf4401494b827e 0x14cc4af4965860a 0x32c258870692d3 0x25ce26c851492e3))))))))) (q (q (q (q (q (q (q (q (w 0x260e0c3819b0789 0x261613e82c71259 0x1a724c6c02909f9 0x9ac48449918e2e) (w 0x265e26f85c09213 0x276a4ccc409084d 0x10ec07b85bf0266 0xc1c1b640f7886e)) (q (w 0x187439284ca886f 0x7c01481dc8c3b 0x24ae49586208e4b 0xa3a4d0c48b1351) (w 0x1abc1b682a9037e 0x6fe13586c31242 0x1ab631886ad055d 0x269622a848b0999))) (q (q (w 0x23bc245872b0d81 0x4fc1b946c191fe 0x17f42a5861e8e57 0x26a6135828e8a97) (w 0x175c4d5c44d0be9 0x175429185f09367 0x275e2968a4a938b 0x9c2e483dd0419)) (q (w 0x63c1fa84f90432 0x1ea4f9c4d90ac2 0x170c4b449f5828e 0x281e12b89f692d3) (w 0x20f40d985290f8d 0x20f250bc51b0a22 0x285c26c88490a4a 0x212c40e884f0af6)))) (q (q (q (w 0x17442ea85d90ba6 0x137c28848498be6 0xb440ec484b8af2 0x5544fa4a1b84c2) (w 0x1dd6296877493eb 0x136450fc5c309ed 0xb3c15d4a218a5a 0x28a2512c1b30bd6)) (q (w 0x2922513c36f0196 0x2572514c6bd11ce 0x1c044ad495d859e 0x28be23085f2945b) (w 0x3642f684691251 0x1ec06b82c09463 0xb5c12f824d14c6 0x10842cf84f0849b))) (q (q (w 0x17f42a4861e8583 0x6400880c289e3 0x172c0c489408b3f 0x8c411a81709283) (w 0xae64a782b8846b 0x188a3c3c7b10f0d 0x239c47f828f0b3a 0x60c1c485148c47)) (q (w 0x283a3d8c4d9032a 0x2340ee494f850a 0xa0c1c4408d83b2 0x28ee2458620941f) (w 0xafa524c01f01f5 0x382525c283036e 0x2b41c340e1825a 0x27d41bd4a5b884e))))) (q (q (q (q (w 0xc1c4ad49f5861e 0x257e0c9895e94fb 0x183413d831505e1 0x1a3c05487b894ff) (w 0x250e13e89428d1f 0x2a260c081910d15 0x7d20cac19503c1 0x1ec378812d13be)) (q (w 0x6ac4fa825304be 0xc3c15e82bb035e 0x382129c281068e 0x151c27b40a18142) (w 0x97e14189f881c3 0x77a15ec2831259 0xaea187c1d90042 0xafa378c1af06c2))) (q (q (w 0x166a496c03b007a 0x17022cdc8ef11fe 0x2ec34741f983f2 0x4c415d49df8f72) (w 0x36c21f4131857e 0x5c15e49f58822 0x13840d68510857b 0x6bc1ab82ba93f3)) (q (w 0x1440ee4a8f8502 0x276c03d4051811a 0xfc07e41dd94c6 0x25ce297897281fb) (w 0xde25a84b3006d 0x422549c5ed0141 0xa0415d4109831a 0x17ac4b94a95868e)))) (q (q (q (w 0x169427c4a978366 0x43408345af8b5e 0x81c178809307c6 0xb4010820303fe) (w 0x2912010c053001a 0x14e22a848b060a 0x22c400d80190d15 0x124424c801a821b)) (q (w 0x81e32c80e68407 0x43645880110219 0x3aa078c03f01e1 0x2fc37440eb8162) (w 0x28862ae8a208dd3 0x253a4fac5ed13e9 0x1c14506494f8bda 0x284e26c8a128e0b))) (q (q (w 0x1bc2504c5ed1411 0x95408446f18bce 0x281e2b38a068213 0x1ec215ec0150579) (w 0x24b44a447b18a5e 0x1d5e14387569293 0x248a371c7af0dc5 0x5c4c24923862e)) (q (w 0x285e2f58a16930b 0x94a4f9c52d13e5 0x173452d42538596 0xde1f4803694b7) (w 0x4e21bec3e706f9 0xf3450c4139864a 0xcc26684cb010a 0x89c217812307d6)))))) (q (q (q (q (q (w 0x1cb437c83a910a2 0x12d439489a7083a 0x110c37284030bba 0x1884391873110e2) (w 0x144a1d4c48b0bf6 0x26121f3c3ef07e6 0x95c4f94403802a 0xde1c08036885f)) (q (w 0x15121c0c1050e3d 0x110e0f985570af2 0x1b962b385570699 0x28f238fc1a510f1) (w 0x214614384e102fe 0x1862216c42d0285 0x21c649383c50786 0xaec0b8823106c9))) (q (q (w 0x159c4fb42318262 0x2616182829690f3 0x19d6063867501a1 0x3524f9c4611399) (w 0x150452940d58822 0x185c08282f08a83 0x294e2a984f8947b 0x17d2375c6150dd5)) (q (w 0x209254cc5271406 0x193441789cd08ba 0x2a7632288371537 0x89e31982270c5d) (w 0x8621c1c27d0705 0x116c53b4a9f80b2 0x2a8622e85f294ef 0x17c2551c105022d)))) (q (q (q (w 0x115c1604aa5941a 0x1ca44ad42c18722 0x9c44c34aa791da 0x9c618b81050c2e) (w 0x239c47f89a30521 0x268e19e8760930f 0x2422554c5910c3d 0x6a484c36d1276)) (q (w 0x159c0d04aab8ada 0x156c00d41a1842a 0x4bc03d455b8ade 0x6c27186eb046a) (w 0x5fc51f875900b6 0x3c1388317050e 0x15123acc1ef002a 0xd9c11a8237041e))) (q (q (w 0x1bac30a812f08f6 0x6c1a4835d09c6 0xc5c143805b00aa 0x7bc00a800f04e2) (w 0x21741828908841f 0x23243eb8813105e 0x8de2ac8aaa846b 0x45c37584a30035)) (q (w 0x540078271062e 0x1d640d0434983de 0x3c138899506bb 0xbd4097820f002a) (w 0xa1c0f7831705de 0x234c50588d686cf 0x1af2251c7dd106a 0x138e182836d0c46))))) (q (q (q (q (w 0x20043e18a0b102d 0x128e25184e3102a 0x8de0c38237042d 0xd72271c49b09a9) (w 0x7bc10780bf028a 0xc5c00a800f04e2 0xd24175836686bb 0xd2605f820f06ba)) (q (w 0x5451f825512fd 0xd7405f81a086bb 0x16c0f782f30202 0x3c13883490eae) (w 0x4044ca8317002a 0x5418b834905e6 0x6b4428434983de 0x16c10787568ab3))) (q (q (w 0x540078271062e 0x188e182881e841f 0x20d23abca6f05e5 0xd9a125c8d30496) (w 0xc5c10b81850c1a 0x92a3acc1ef041e 0x1d643ee89950df6 0x8dc10b821502fe)) (q (w 0x3c13881ef041e 0x1b92125c317002a 0x3c138824b0ab6 0xf7c08b424b802a) (w 0x17762ee881087bf 0x83c10881850341 0x9c40f782490ab2 0x84618b8015001e)))) (q (q (q (w 0x1b963e98527116d 0x3c138820f0341 0x61418b8559002a 0x7bc27081b702e2) (w 0x7bc37d8995050e 0xa5a3acc317002a 0x2162428c30510de 0x5cc08b88510222)) (q (w 0xbcc10b832b028a 0x265400d81010ace 0xd9c0d086150472 0x540078271062e) (w 0x92c1a4820f03de 0x4461088559051a 0x23b447a872913c1 0x165c15341a18d46))) (q (q (w 0xe4427a4211855e 0x9c42ab801a854f 0x852157c015001e 0x1bac08082af132a) (w 0x9c40f7820f0036 0x85618b8015001e 0x14243198a05006d 0x1a4c381873111de)) (q (w 0x147c0d381cd0d22 0x21d201bc5db09ae 0xda0e6c305130e 0x203c40a881b0a92) (w 0x128c0e688171002 0x198201bc1bd0c36 0x217c430881f04d6 0x127411a8037100a))))))) (q (q (q (q (q (q (w 0x184c17581170906 0x5cc0c283670bf2 0x9c40f7820f046e 0x92c1a48317001e) (w 0xcac0de82150796 0xde00a81450472 0xdc0e6c567042d 0x85418b81ef041e)) (q (w 0x7bc1078966806f 0x1d5a11ac215062e 0xc5c00a8235006e 0x26544b3403783de) (w 0x83c1798101046b 0x85418b801503de 0xbae0f78966855f 0xdb41a4c93b11e5))) (q (q (w 0x85c0c287c3060a 0xcac3e487c50ace 0x85401b82eb0472 0xc5c10781ef0496) (w 0x4041ef4037855e 0xdc0bf835d042e 0x83c15782eb028a 0x85418b801503de)) (q (w 0xdc1248966806f 0xc5c00a81ef041e 0x1bec11a4037842a 0x7bc1078215006e) (w 0x73201bc317002a 0x258c40041cd830a 0x7bc1078215039a 0xdc0888759062e)))) (q (q (q (w 0x205429387c28493 0x83c11b8249039a 0x54007827103de 0x4442ac8215062e) (w 0x125c00d4037806e 0x11342f94111894e 0x83e2dd843e839b 0x85644c8457110d)) (q (w 0x8de443873f13f5 0x9264e489011375 0x17c4125c521110d 0x14c41f342718baa) (w 0xbae1ff88a9055f 0x22a21aec8f709e5 0x1d82138c2af04e2 0x20a2157c26b066e))) (q (q (w 0xd7c1b3c8a90366 0x19341e5c73f046e 0xf7e32288b10ba6 0x275c45485d5046d) (w 0x186c1f784c70c9e 0x1e3405c8898846f 0x221c2f9846308ae 0x228432188b10ba6)) (q (w 0xedc30d8571046e 0x1cfc2f942378782 0x18fc32488b10ba6 0xf7c11b88ad0947) (w 0x92c454423784e2 0x1aa415788290366 0x190c45889bb0e46 0x92e0d285f10796))))) (q (q (q (q (w 0x175445889d71151 0x92c1e5c3ef0ba6 0xc0c25188ad0ae2 0xf7c42b8237101a) (w 0xf041db87f104e2 0xd9a11bc7d10a8e 0x221a125c5d50bb2 0x92c45285f10a4a)) (q (w 0x9c63e882370ac2 0x9c42b082eb1149 0x26ea11bc7d1046e 0xc1c1244271860a) (w 0x247438e42eb847e 0x17a438e85f286cf 0xfbc1f984d90a1e 0x128e4e288a887bf))) (q (q (w 0xf7e1e5864d07be 0x128e1f789d70945 0x20a445485eb095d 0x128c4588249138a) (w 0xf7c42b823f060e 0x15842ae87f1115a 0x8dc2a383ef07e6 0xf7e29382de8493)) (q (w 0x128e11b8249114a 0x10fc44e85d70be1 0x138431e81bb056a 0xf9c2f185b50b76) (w 0x22c41ff88a9146e 0x1e41f883f30946 0x229429381bd07de 0x17d211bc2370492)))) (q (q (q (w 0x161411b424988b6 0xfc42208366846f 0x9cc4d142b587de 0x128e0c68a9e86cf) (w 0x129e28d89ef110d 0x12be2e986431161 0x129e25388a11302 0x229222cc5ed08b1)) (q (w 0x17cc2fb83cb0a4e 0x92c1f388a88797 0x364107424b8baa 0x175c454889d0a1e) (w 0xfc41f985d10baa 0xad42f9420f87de 0x34c15f420f841e 0x1cfc1af8828856b))) (q (q (w 0x1e1a107c4a7041e 0xefc1e083b70166 0x12bc2f94215842a 0x83e1078215076f) (w 0x1e341db8463110d 0x92c2f94215841e 0x1e4039836b04ce 0x19144f988b080e7)) (q (w 0x22843c6807310ae 0xf2c3e840738eaa 0x854039875504ae 0xfb411b84a70b1e) (w 0x25a2039c20f07e6 0x5ac0dd40798326 0xaec54982b8841f 0x17b4140896e842b)))))) (q (q (q (q (q (w 0x92e17c836e846f 0x92a133c281057d 0x15d4068424b8666 0x137c30a844281a3) (w 0xefe31b828e876f 0x1421e0c47f0b81 0xf2e26c87b10046 0xf2a1f3c02b084d)) (q (w 0x7c0ed43cb8a5e 0x1ec44f243ed831a 0xfc651988da87df 0xfce3de83050f4d) (w 0x1f9a1cdc39b0a01 0x110e4b588630612 0xe6a23fc6231069 0xc14430439b8ada))) (q (q (w 0x1cc47144a791ae 0x1ee039807a895f 0x246223dc07308f5 0x1cc21e44f380e6) (w 0x9460398250887b 0x265227ac0731291 0x1cc420450980e6 0x12ee03984ba8a3f)) (q (w 0x5122a4c073149d 0x1cc531414580e6 0x6e039801a8aaf 0x4200cc0730031) (w 0x1cc09c401180e6 0x98e03982628273 0x77207bc07301ed 0x1cc12941dd80e6)))) (q (q (q (w 0x15b6039859e84a7 0x80a126c0730499 0x1cc2ad420380e6 0x15c603989448ab7) (w 0xda11ac0730469 0x1cc088403780e6 0x63c26c890a80e7 0x1cbc49082908223)) (q (w 0x63c27c85471552 0x14422bac5b50b2e 0x5940dd45858af6 0x167e12a847a8377) (w 0x127e467849f0f7d 0x28d2311c03d0571 0xec31146378916 0x218c31b88588c47))) (q (q (w 0xec01f843a8cc3 0x1a4600488d48877 0x2254351c52913dd 0x225237dc8cf0dd7) (w 0x1f7c38c8703935e 0x230238ec0e30ba6 0x11842fb473f8012 0x1d5e31f871c8eab)) (q (w 0x223a3acc0fd13ad 0x1e1e4d787618012 0x17da3c6c9af1121 0xa042e047d18a4a) (w 0x11fc426834b0fe3 0x224a406c30505f2 0x2f43394829935e 0x20943d68283050a))))) (q (q (q (q (w 0x17dc434869e9083 0x6c33948518b2e 0x184c428883c90af 0x17444d788410b82) (w 0x4fc23085c90bb2 0x1d64204880d0812 0x17242ec85d109b2 0x11842ea878d0ba6)) (q (w 0x1e3630987f08eb3 0x11843ac89af10a5 0x26bc44647598e3a 0x38c3ac870b0fe3) (w 0x2446947598eae 0x214618288289083 0x11844d784610ec1 0x1d7c4f5888c8ec3))) (q (q (w 0x8123acc7590ec2 0x2584016868910fe 0x2aa419585471426 0x174435f872906de) (w 0x1f542ea87db060a 0x21a62ec87c50bae 0x1b5c43488ed0521 0x165c28d8a590af6)) (q (w 0x1c74071828d05b6 0x17242ec87c5027e 0x17543ed87c9060a 0x1f32434c4610bee) (w 0x118443487d90fa2 0x1d5c3ac87dd0fae 0x28a40e483728eb3 0x4fc230894b0bee)))) (q (q (q (w 0x7244d788888393 0x11843ac859710a2 0x18fc3ee41c98eae 0x1c740e487d300a6) (w 0x174c47041c98eb2 0x146c1cd87ca8eaf 0x17dc27786b3020a 0xa041ad890705e2)) (q (w 0x1f9c42f8613006e 0xc240b981791072 0x44c17b83f305fe 0x207c3ab88630cc2) (w 0x11840e488590f92 0x44e2ec87590e3a 0x22d43eb845b0fe1 0x230a089c7590226))) (q (q (w 0x1c720e4c0fd13ae 0xa3a089c1130c86 0x13742e041a18342 0x38c39387028737) (w 0x191408946618ba6 0x6c1c346618cc2 0xe741cc83c90032 0x1c76008819e8793)) (q (w 0x1d5e2948527111d 0x723acc5d30e05 0x1f2e00c80110036 0x14b4345839d1319) (w 0x10242e082850506 0x136450685d10b92 0x174c2eb88c71406 0x1984326811290a3)))))))) (q (q (q (q (q (q (q (w 0x119c1e489988cc3 0x126424d856c90d3 0x174c32287de8adb 0x283a089c6610226) (w 0x185c0fb4661850a 0x5c427e82330792 0x36c2ba83890f62 0x189c46d85110a86)) (q (w 0x14bc4e986610b82 0x283408981b312e6 0x174450184d90b92 0x174c2eb88c70812) (w 0xcac514836e8467 0x189c1f882330586 0x17244e986610b82 0x4fc2eb88c70812))) (q (q (w 0x6cc297897310ca 0x13642e88113141a 0x17022bac5d31406 0x21fc3d8886f8822) (w 0x157451089691482 0x14c46d86270b86 0x14bc26c8575117a 0x28340d987770ba2)) (q (w 0x175c46381131406 0x2252029c5d310ca 0x1c9c4678053136a 0xf2a029c5d301c6) (w 0x38c39389b50b92 0x175c4638895129e 0x280c0d985d10596 0x174c50680530226)))) (q (q (q (w 0x235429282a68aeb 0x9840ec83ef02e6 0x22542ba88bd0a62 0x231c02982cb129e) (w 0x280c39385d70366 0x174c07185d1141a 0x28416140538226 0xfbe18d82f0854f)) (q (w 0x19f435f8a2701cd 0x174414886a511da 0xf2427e45758b2e 0x19c429d82e48e4f) (w 0xf4c24389d9125e 0x187c3108123043e 0x1ca4073872b06de 0x11c100867d0d7e))) (q (q (w 0x1a7c34e86a511da 0x174c2c885970522 0xb9622f8305027e 0xd6c14082a707dd) (w 0x181c17c87b5108a 0x6cc3308972854f 0xd6c14082c287df 0x23140d982a688bf)) (q (w 0x17542e884ad1186 0x18fc46242a78bae 0x12b629289ea890f 0x18fc469853b9126) (w 0x17440d9851109b2 0x44c02985310af6 0x1a7e31f88348ce3 0x19c602985d90ce2))))) (q (q (q (q (w 0x14c338863f11ad 0xfbc2e046718baa 0x211629784d913a6 0x14c42bd80fd0a25) (w 0xc1409f857490eb 0x22343e888c8910f 0x1c2c2de84d9110e 0x38c2e881b30a22)) (q (w 0x15ec08985310ce2 0xb94412488780a6 0x20bc3a68821104e 0x19c42ec85d7110e) (w 0x229c17288908e9b 0x1d343b788cb10f6 0x19c42ec85d70baa 0x14bc26c858485cb))) (q (q (w 0x217a3a6c1b30ce3 0x1184429874d0fa2 0xb9442e8861103e 0x44c2e885d50bb2) (w 0x191402942e580a6 0xc3c330405385ca 0xb962de81b30a2a 0xc3e2ea85d71185)) (q (w 0xb2c129803d1529 0x9542b7865484a7 0x175c153885a8adf 0x1d3617c883a854f) (w 0x1dbe42c83051175 0x20e23e8c2f91099 0x184c40688630d8e 0x16d42d385b70c0e)))) (q (q (q (w 0x49c4ec4607851a 0x6342b78010824f 0x270400e810508f6 0x241c2ac82f10dba) (w 0x1fdc423835b0502 0xc0c17c87b7119a 0x217417b8607060a 0xfe4086456f905e)) (q (w 0x1a2c0c6825907c2 0x15408b81050206 0x156423d815704aa 0x127c3ff884f0696) (w 0x219418182f90f7e 0x186c17b84c70eee 0x14c08985d30c82 0x216c18282a680ab))) (q (q (w 0x5fc0ed418d8bae 0x138c1f6808f0712 0x142c03d84af04aa 0x23c4c542a78b02) (w 0x95408484e30712 0xd842a482b1095e 0x36c06e82a70c7a 0x247c20481b30e0e)) (q (w 0x102421d84c108ce 0xfe41a6408f88ce 0x12c12a81050126 0x248c23d82f100b2) (w 0x218c17c884d0502 0x24e22183f305ee 0xc14048859f1071 0x160425780930d8e)))))) (q (q (q (q (q (w 0x1304146863d0afe 0xfcc221808f0ede 0x24e3e88862811f 0x24c36383051071) (w 0x27040474093851a 0x634049835b0502 0xa8c02a83f10c0e 0x44c2e980e30ba2)) (q (w 0x1904029405580a6 0x11fa047c055141a 0x15602a808f0bb2 0x14c2ea8641094d) (w 0x18a02ac0551406 0x174c029808f898e 0x12fc2b6886881bb 0x8cc28885430e0e))) (q (q (w 0x14bc26c88510b92 0x102444a8719136a 0x38c14685d108ce 0x1ddc08981b300a6) (w 0x6362e985d7118e 0x3a409b80d10da5 0xeb42ba80950a96 0x22542d587b10ffe)) (q (w 0x136427b850107ea 0xe3c2a384eb11aa 0x198c39484211552 0x1234244851b0cfa) (w 0x29142fb86a511da 0x63445e845b0522 0x22bc43288db0bae 0x16542cb85d11102)))) (q (q (q (w 0x6cc15180550ba6 0x21a202ac0dd0226 0x15ec28940958406 0x190c02940d18a62) (w 0x146202ac05501bb 0x116c28640e981fa 0x15406e8a0c8227 0x3763218a0280ab)) (q (w 0x14a02ac05500a6 0x1e12029c0550c9a 0x58c0e5405592da 0xa40eb413786da) (w 0x134524814502c7 0x6362978022828b 0x72e16781b30e49 0x16541c884510839))) (q (q (w 0x164c2cb89b08407 0xa9e2cb82908467 0xac649685490975 0xd2e03d854913b5) (w 0x3a21b0c1b70a29 0x98c46f40e98b02 0xf862c88a3a875b 0x15421fac0190d91)) (q (w 0x52c03d43f981b2 0x66c379414b82b2 0x1c0430f4159873a 0x9360d9824c873b) (w 0x10ee16781b30571 0x3dc228c661057d 0x11462288972893f 0x253c15f82830d15))))) (q (q (q (q (w 0x138e2e986ea8977 0xb3c0d981cb08a1 0x29c1f3838888a3 0x172421c840909a6) (w 0x140606c84091462 0x6dc25f884b0129 0x10242e485010872 0x1bdc2948a01117a)) (q (w 0x11443ef84e3119e 0x283406c85d10a5a 0x14c3cd85d7118e 0x27bc44a40958ba6) (w 0x138e2e988d50a4e 0x6cc29881cb093d 0x233c27187df059e 0x231c50680d90ba2))) (q (q (w 0x174c029879b0bae 0x22f224fc0950c92 0x18842fb841b11e2 0x8cc14788ed0e52) (w 0x5e424f83f111b6 0x1e6c2c885970a4e 0x174c04a88d500a6 0x14c40e584ba812b)) (q (w 0xfc606c82cf0366 0x25420dc4410e05 0x17441f887df012b 0x231c029879b141a) (w 0x1efa24fc5d30bae 0x198415f87050146 0x3642e882cd01ee 0x1e6c2eb88c7141a)))) (q (q (q (w 0x292432685d300a6 0x231c24f80d9059a 0x174c029879b0bae 0x3de2e9841b141a) (w 0x1a2a20dc441135d 0x155c141804f02c6 0x93421d894f057e 0xb3407b87df0366)) (q (w 0x3643bb85d1093e 0x1e6c2eb88c7141a 0x251a07bc5d300a6 0x254166814b0372) (w 0x175c46380d901ee 0x2834029879b0eee 0xfc43ef40958ba6 0x28343cd88c7012a))) (q (q (w 0x175c2e980530ba2 0x3de4d78788812b 0xa9a0b1c0530e16 0x190c0b142a785f2) (w 0x18fc02a42f9812a 0x175c2ea81c880ab 0x18e42e041c9812a 0x36451884390cc2)) (q (w 0x102405b85c909b2 0x20bc351882487e3 0x174404a83f1093f 0x222225dc2f90bb2) (w 0x140645a84e38d46 0x25225dc1c90976 0x2bc491450b8c7e 0xfcc221850d86b6))))))) (q (q (q (q (q (q (w 0xc1428585198126 0x17642e985d10c0e 0x224a2a1c2f9012a 0x17dc22985290c6e) (w 0x1fc22a8c50b08a6 0x12ec2a185511516 0x114c4d784928a87 0x12ec2ec8543105e)) (q (w 0x150e22989ae8927 0x124c42e855190a6 0x2cc13244938976 0x1d5c4f788888977) (w 0x12ec45a45598976 0x156624982f90ab2 0x22322b6c4530f0d 0x23240bc82330722))) (q (q (w 0x14622bac56d0ebe 0x17442ba8607060a 0x6f404a85d90ba6 0x142c2ac849305f2) (w 0x5e440383e085f3 0x20c4417847f106a 0x165c2ac850b05f2 0x21620bcc4930bb2)) (q (w 0x27bc42942f98aa2 0x5e442e885f0a4e 0x190c04a41798926 0x1cfa0bcc1790927) (w 0x175c0bc84410392 0x25402980548393 0xfcc286847e80ab 0x15428580930886)))) (q (q (q (w 0x174c2e88607060a 0xa9a02ac0950bb2 0x4a43978a171242 0x224c2bd843107c2) (w 0x25428d8529146e 0x13642fb81c902f2 0x58c0e484690a02 0x5e422080550a16)) (q (w 0x127c0bc84410fe2 0x5e422087870bb2 0x5e420d885280ab 0x11ac07b405580aa) (w 0x5e422081c900aa 0x6c1fa405580a6 0x191404a40f78022 0xfc202ac0550253))) (q (q (w 0x6341f7416388d2 0x5e62d585bd0366 0x63651880b70711 0x1fda0e4c51b0b09) (w 0x1524119810902fa 0x74464800b0722 0x17442b788b5111a 0x6cc04a85d90ba6)) (q (w 0x2c02683ac8467 0x8cc2d482cf0d4e 0x724167809506c6 0x16f41418179031a) (w 0x2520e4c94f057e 0x1543ea81b310ea 0x114c31b42338bae 0x14944f742a7860a))))) (q (q (q (q (w 0x58c3ec87cd06c7 0x2542e882a70fa6 0x58e02a80530ef6 0x1f5c0b186450f91) (w 0x142c02a80950fba 0x174433841638466 0xd8c3c443ef812a 0x14c3c983ef0f2a)) (q (w 0x10ea1f7c1630366 0xfbc06c82cf0392 0x6cc11980950ba2 0x58e04a864502c6) (w 0x6b405b80a70d71 0x20920e4c57b124a 0x17640b1882f06c6 0x17442ec81c88467))) (q (q (w 0x7244d0882a8393 0x164423f82331062 0x117428588350b2a 0x1e0402a87c5104a) (w 0x58c417809500a6 0x15624981290bb2 0x235a04ac0f11461 0x2184501863f054e)) (q (w 0x176441980951172 0x15418780530f2e 0x191450140538baa 0x232a029c05500a6) (w 0x1542ea805301ba 0x14c2ee881a80a7 0x256270836080ab 0x33206ec609132d)))) (q (q (q (w 0x3360ba89bd1276 0x4a605180af0d4d 0x58e05180af0d41 0x72605180af0d99) (w 0x18ba119c93b1379 0x1f4a153c22708f2 0x1ef21b0c7d50752 0x24c40c43638752)) (q (w 0x1d3435843ef92ca 0x200c17d87e087e3 0xc143ee43f392ee 0xc1c3f043f58f86) (w 0x292a20dc96b1032 0x82421f44318bd6 0x4a605981288887 0x1ac223fc5650c55))) (q (q (w 0x25cc42f4493815e 0x127e42980fd0a4a 0xdb2280c23f06e5 0x862285c303047e) (w 0x5ac177450d8a12 0x1fc21645198586 0x15462ae862a80ff 0x90c21645598b86)) (q (w 0x1432121c36d06de 0x2c413245658ac2 0x15d64be88148adf 0x16060c081910d41) (w 0x722cfc26303ad 0x1ea2eec1810322 0x5fc0eb824704aa 0x181e28d85ee848f)))))) (q (q (q (q (q (w 0x1402119c2330495 0x1984504424b8606 0x12cc04c45018b7e 0x18de05887b68133) (w 0xe2231cc4bb1111 0xa3a320c0a5016a 0x1af439888e7136e 0xd72147c36f0d76)) (q (w 0xd921aec59d0b32 0x1d403b862304ce 0x7822ccc03b007a 0xb9c0b846618a36) (w 0x6ac12f84dd0462 0x14cc05a83da8463 0x62434442e78326 0x8fc21b4663833a))) (q (q (w 0xc0c3d5850a8ce3 0x6fe18281be8a17 0xd601980350421 0x114c33ec45d1111) (w 0xa2447d46a58be6 0x41e09781068d73 0x32c0d285730d09 0x1cd437085170c62)) (q (w 0x12ec352412f8d56 0x1ff417e87e48d0b 0xaac4b886508d4b 0xbd2363c6a90e62) (w 0x22d2083c2ef020e 0x11e2370c685151a 0xfa431a46f38436 0x64c15043eb87d6)))) (q (q (q (w 0x2d4353463585aa 0x21c26846f7814a 0x1c9626c895e8e03 0x266239fc67d0be5) (w 0x14c439241e383c6 0x1d3655088088e4b 0x11fa3afc4dd138d 0x2a9c48743198632)) (q (w 0x1edc05986e08edf 0x6b40ed46858d0a 0x1a7447941db82fe 0xabc28386308dc3) (w 0xcdc35487310e2e 0x17ec18286e104d6 0x141e2948894855f 0x1c5e2308a750f1d))) (q (q (w 0x7a23c3c4971545 0x239c4c382910912 0x10e02180ec83d3 0x7a647f854b03d1) (w 0x1eae0c081910d91 0x1a223d8c27b05dd 0x1f0401b80a90176 0x4c42cf47d18f3a)) (q (w 0xb1c4a184e48b3f 0x81e10383708fcb 0xdc605480bb0d99 0x201e20880db0871) (w 0xe320cdc19b0ac9 0xdc14980bb0152 0x87411086ac871b 0x1fe401b868e8acb))))) (q (q (q (q (w 0xcc33a468f8f72 0xc440cc82a08067 0xa40c286cc8ceb 0x61619282a10152) (w 0x1b42356c8490bed 0x1e8c01b880d8152 0x9e013820c9043 0x83641a82c70fb9)) (q (w 0x1cc2ad81f1042d 0x266a039c115092e 0x1c7c31841158312 0x7c6354873106ce) (w 0x198a24bc5eb12a5 0x1224310455b8326 0x98c3d581d88cc7 0x17b413c8131129e))) (q (q (w 0x1eae4fe87888e3f 0xb9a413c46b1239 0x222a173c69509ba 0x246a424c0f1123a) (w 0xe2a428c4e7122a 0x16644ab80b5014a 0x11ac2f680d91412 0x216c4ab864090b7)) (q (w 0x1b32320c5ed01b2 0x149452f485b8302 0x124e051849290d3 0x90a43ac0bb10e1) (w 0x47611e836f023a 0x58617081610351 0x1cc4361811d0ca1 0x1ef208ec7230e5e)))) (q (q (q (w 0x4442b423d86e2 0x17b44f642438032 0xc6018807e86e3 0x16942e5825f13bd) (w 0xe0a03fc2c711ca 0x8bc107438384f2 0x2562f58094841f 0xfba117c5e708bd)) (q (w 0x172c08a43ef86d6 0x117e2638716822b 0x124a38bc5ed100d 0x14c28b44938162) (w 0x1e362f3878c8a2f 0xfe2088c52d0221 0x16cc0bc43f9859a 0x201e140899e82f3))) (q (q (w 0x18d2392c5c30e49 0xc6c3c346358b96 0x19d62e586748f0f 0x932172c5b305c9) (w 0xb3c158424d8bd6 0x91e00a82468563 0x1ca0cdc00b0335 0x14c2f940738652)) (q (w 0x16ce02985f48653 0xa390c0530e41 0x14bc2284003837a 0x21162f5884488a3) (w 0x27ea0a2c00b0289 0xa0c28c48578bc2 0x190616486408a33 0x167a0dfc053037d)))))))))) (q (w 0xa0c118459f925a 0x8603780208463 0xfe2097c5e9025d 0x9ec33a43f98bda) (w 0xac62f382b08ceb 0x2112228c5eb08a1 0x8458b92 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,990908478737547305),(4,6778716201),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,2787889910604369205882404913006213814969049221),(17,604184865318429923084078465157),(19,116561924366477),(24,29017097570010325697363977),(25,212949262803023434589264822288),(26,170428463505415),(27,102815948365981),(32,10330793722806957973526),(33,10330573020586693566469),(34,10330573033781437079569),(36,16979574863),(40,70124486700667224745771140),(41,974901),(42,139652339499127),(49,16979574880),(53,1261056276323049479),(57,9335047891933444989085),(60,1139536614974202025),(61,95668115996806),(63,57430876338236702393180260),(69,1319049),(70,8560118005452542083217),(71,16980385918),(72,435807185773713844138603446325),(73,1135012671696379957),(74,1044962120432017571),(76,106390158035981287140532256),(80,117658147291287),(99,14794640053176776130566),(100,954862088123285650),(102,4685765761137155350569),(103,10256777031044749778962),(104,1148544911861424294),(106,9076798002144061104275),(110,76473634987717077598093490),(111,100065961246871),(112,9003056068993060733037),(116,77078097838972648086167718),(117,99516675235864),(120,1884359),(123,1053962173263577112),(124,8560081976655523119257),(126,1753287),(131,619035913036677177452637946002),(132,6789181034780523896965),(134,1144042962843959422),(136,1099005318040756393),(137,14227808281),(138,1062977070777671843),(141,14093884496544901898271),(142,4248464844534060541382599131103583094450618374),(146,139098422493208),(147,2555818842243952729146609094492166),(148,89070979194964),(151,4638870821716833852410061333389164856199274549),(152,9076626847213796245663),(155,3568522166964807085882078008816484914179637256),(156,584378428746742609997659922589),(157,11806208974137992618001),(158,100067638698036),(160,193137990638882247014325813254),(162,534847829968333896031388483717),(165,869290396399902854),(167,7919673385),(172,8707894651364685750405),(176,427443504456250335922409810196876501516327),(177,963859391236481110),(182,75566940623001156505100451),(188,8523427187535832834217),(194,623995531064045219454630731900),(198,7933059319031923941522),(202,70126146975193350909526149),(205,8449455557607280443525),(208,309517654655852327595355291684),(209,4706083584322330994628697533776004),(212,10847144907794660253730),(221,819750800968704165),(223,130870831952070099880812585),(226,837769047366148154),(227,9002880406064719110308),(228,1134996177076559996),(229,8560329682331811127429),(230,7919558729),(234,1053968771944571042),(237,70126220726139199461548168),(238,532372554352735999789439778950),(241,73752887702700670920073420),(244,567611758935757454295969285680708580327428),(248,562187348620351752458918858312450883149879),(252,5071211541165059919798140304507026),(254,517282373208643998530327267998798855946285),(256,3383611),(257,102763085447249917576388681),(258,74356870862036485904154771),(259,26598766387500991408971798),(260,1144037465621479582),(261,123159329734800),(262,9297992278594801811496),(263,100067035119783),(264,1396149973036613654),(265,8523620437),(266,57430765657770610398552216),(275,14093884496544902397999),(278,134705677983913),(279,1148520721598955670),(280,42207978905968150681363856102205456547),(281,4685765761137155276832),(282,61964385010237664622903430),(283,7932955738440927092889),(286,138550613131388),(289,128657491853384),(291,55616971036922052972101768),(292,64878166056985),(293,11806208970289970487328),(294,69822587350213336656715910),(295,2498849),(296,106114751643782),(297,9076667381809801404573),(300,62870636635070970534658181),(301,309521885637894506920878243865),(303,9076653869361651851427),(305,97318121750662),(306,156),(307,9076640358562769715350),(311,1139541013557887076),(312,14020097521898660306997),(327,314465182133603519358027726880),(329,1044961022799421613),(330,563009331009069092),(339,63473212966842433501781209536843579458),(342,11437512780696078565398),(343,314474553264245064227499728949),(344,9408663734191557648528),(346,74355727132375418844422291),(348,855785096552431766),(350,74356833941526190025367704),(352,107606942218118060183298121),(367,1040488),(370,70126220762173494709846185),(371,4949474983908747209733171431227524),(372,12913153249393756520478),(373,38388006945207401260097577),(374,8449410519962276364451),(377,855787295844155546),(380,954868680628895785),(390,1148521271623344298),(391,15436791927),(396,9335178535359059812525),(398,1031430429822328876),(404,720949),(420,176475643240501),(421,631414406587574302241830600838),(422,1135035763589218428),(425,1648378493627318318),(426,3137917),(430,37178453918299658996064292),(431,720951),(432,529902416081260367648156778536),(433,76168082591883120215760956),(435,1396185707433091110),(436,11953940561512800755716),(440,7932928714643804045465),(446,3286111874179291240596150509764612),(447,1531274456747122755),(448,8191345281055680061597),(449,99517815881782),(450,1860053724232704050),(451,887298196832829572),(452,109412279795844),(453,950348591616016516),(454,70126146988706898839314566),(457,11806353092076257116185),(458,116555279663145),(459,12953559221),(461,75566940623002805772632227),(462,309521886043808464729033637924),(463,100616521982053),(464,564532698138107373520033136656),(465,1031425481348817032),(466,1396185707433091094),(467,9224218816401341014189),(468,4686035998007800537148),(470,69822255308815611099938950),(474,269902968788186869195566759980),(475,129208119943341),(476,923326993851793540),(479,38388006873147058308923428),(480,74357940935343790536409266),(481,986377388634980484),(482,1058434982672908420),(484,1053968221517553861),(485,4990076947061397710151019712938130),(487,1531272257522516045),(490,37783433282890696774795324),(493,73753035317191154599231620),(495,8523653161),(496,14020088511400132649020),(499,9003002018649834406021),(501,210015244378174),(502,8560081978854747717765),(503,1135009372758876221),(504,56221692169610204904169533),(505,837768498280669245),(506,9297969753445880012840),(508,968380035307593881),(511,843877),(513,74356833937021490886369432),(515,1531274456747122707),(522,6980116567),(525,1135006073687121981),(527,1585320401054588960),(529,37783433354953238614933529),(534,237708063293524588112805756934),(535,1040457420621848745),(536,1040432681274597526),(539,11806479192865823391789),(541,8523251546599669833878),(542,74053606357933454424907910),(545,5152341173534742342002605238239382),(548,425883413369146834369548369936),(552,8523427186985137283222),(556,7932955736791659724953),(559,116558433886297),(572,33551602663466231138893870),(573,75564763632451740893315206),(575,9335178535359059820717),(578,1585320401323098191),(579,140202094854230),(583,262472305979671137239970709570),(585,89070979194932),(587,8523251547150365376681),(591,609136322690561087681225105472),(593,71333560125763489614766213),(595,9298194946623871098933),(597,62870636635070971071570060),(598,6778593305),(599,1013405584475791494),(605,1745049),(606,15385134061506068627506),(610,3416379),(615,1044961019779457187),(625,116554742792233),(626,123157450342496),(631,8670825501389309190301),(632,1711436585059000380),(633,1013405584475758726),(634,74355727132375418508853392),(637,9408708773487305965718),(640,7969961814379738636420),(643,139646433304617),(644,97318390186118),(645,2398355981899552628777),(646,71333560112247742191992966),(649,1071984270166769830),(651,1396149973036736550),(652,619044375591205964700001263766),(655,57430765657768410838335546),(669,138546787426329),(671,14499618272979467206722),(672,8744815141316982169778),(673,53332018798633),(676,1148522920622030982),(677,1711436585058664493),(680,9335178535359664062652),(683,869299743725060230),(684,1139548160047939772),(685,1031423831544315944),(690,314473646569695690826415726614),(692,139105066270805),(693,125352782102624),(694,125350835822633),(695,1482905),(696,869292046204256390),(698,8412526010422581198900),(699,3252519),(704,7896021708000048857174),(706,9408947490659057287334),(707,3252585),(710,3285359),(716,9372053980518251159687),(717,126035128795223068785541180),(719,609122116668419432823647404168),(721,3318111),(724,6980116565),(727,1112518865903722660),(728,64877964755017),(729,6980042805),(750,8264956589474239889504),(771,15637332056),(782,309521886043776935682948923472),(785,104465954168967),(787,139105067114622),(794,8449455562006669369497),(795,123157450268768),(796,10268344392),(800,628941549967291245980856688793),(808,14093884498194169839678),(809,1008910232527306796),(810,71333523232275341860118673),(811,75566940582470409327886514),(812,2629913),(813,14794766178158820032578),(814,26599504284294885283332128),(815,1711498158918287420),(816,6789194545579271716969),(817,14020088513048997437500),(818,3547417),(819,3318049),(820,14462598659850004201478),(821,3350823),(822,89070240825423),(823,3186967),(824,11806479192865823367209),(825,89070240825416),(826,1031427131354554541),(827,115457101795695841518247991),(829,3449113),(830,116554742833236),(831,5152197557981082816339049771278437),(832,3219739),(834,15033639030),(835,774708206148550700),(836,756693807639068712),(837,1144003375592931454),(839,8412557570256535322668),(840,1144039658134110249),(842,89070912028804),(844,126455985225830),(847,140199947370550),(848,963859390498111574),(849,6510157865),(850,9297996777242667491372),(851,954852191243370580),(852,3383607),(854,12482969658),(855,3547447),(856,810737003167514676),(857,864780198695960640),(860,75566940623001157109244051),(864,15385147560759206051865),(865,3547457),(866,7919542297),(867,562182363670514574475373248231653660614706),(868,729666712316706840),(869,3252549),(870,1134996176338190460),(871,4899282969),(872,819754648856576054),(873,14610298737421724516418),(874,83568857096216),(875,1071984270166646947),(876,477897147109416773485173669941),(877,9298167914030587977789),(878,8670825501939333521581),(879,8449478083853298319529),(880,226503422304309),(881,47152018080079915230937104),(882,1026937274548166740),(884,99516675235924),(885,139646433239081),(886,14462679751585358856222),(887,14094316844858378993726),(888,9408668240540568248489),(889,52894600262762031548563522),(891,954862637677748308),(892,3514721),(893,139653010145321),(894,3416421),(895,3449189),(896,106389051208817214545461265),(897,139646433165353),(898,1144006124372000887),(899,8191327264458147020934),(900,10201342041),(901,15033630809),(902,864756005345951785),(903,14362542169),(904,139646433173529),(906,14056905430107817787460),(907,999917878961954963),(908,139648178307161),(909,100065759404086),(910,579421832369809290518511001762),(911,38551973051444594915101418144327057432),(912,279256165937225750),(914,1139537714687156393),(915,604185469892033728732838142116),(917,11806353092076122800153),(920,3383679),(921,7895936130260004798553),(923,105559089651776),(927,116556152184916),(934,98963966140468),(936,837765198806908986),(938,6980116505),(939,15301681193),(940,139645963403305),(943,9003074085041038762147),(944,125350835462169),(945,837764099160416317),(951,38388006913679454955257901),(954,127008962420909),(963,9335038892430503157900),(966,9408938480159858057399),(980,1777791),(981,684612021459263512),(984,9224227824150620053674),(997,1053965472738410592),(1000,842272647395246120),(1010,73752739984614748943884384),(1012,1044961020786155693),(1013,1053962173263806516),(1016,123151745482793),(1027,9224218816401340883101),(1030,819754648856666166),(1040,842273198024532022),(1041,37783433305410894136254524),(1043,8302034750497363517593),(1044,138546787319849),(1046,105561035808832),(1053,837758600931737658),(1056,1135032458745151529),(1058,75566387153117803982545065),(1060,69521425955088039680852040),(1061,1108014716520554662),(1064,8449424027461750423592),(1067,56630755123273),(1069,76169005118275377398055036),(1076,64877964730441),(1077,16979329103),(1079,75566940623001156840734867),(1080,42208100642531449852036821725117202564),(1082,345768760463617637187996396102994055282822),(1084,7564011843719496237213),(1086,1720444884832141391),(1087,887309743919513732),(1089,8523522073),(1105,9076622342513851834518),(1134,14362091609),(1135,8523224525002375504008),(1136,16979574848),(1139,3416373),(1140,7919689829),(1141,1711436585125773371),(1142,3449141),(1143,3416405),(1145,169328817659957),(1148,64878166155349),(1150,852071),(1151,3416445),(1153,128654404575399),(1154,169333179768885),(1155,9224227824150619857043),(1158,9224227824150619988131),(1160,11806208974139200626713),(1161,186922882998339),(1163,15436415081),(1166,8191327264457341984921),(1167,9076798002144061595846),(1168,3547445),(1170,9076870067985375895718),(1171,619044377583409274917980520580),(1172,9076770979996407218326),(1173,309521885637935054162676383776),(1174,1107986675685277831),(1175,2150158270771006118235229424582662),(1176,115457101795695840444506167),(1177,954858789118541908),(1178,7919558741),(1179,761199053446381620),(1180,8412530542063915925548),(1182,97318120980524),(1183,9408839395470833500310),(1184,1031427681110368419),(1185,9002857885867424686243),(1190,7010591510957722460310),(1191,968375087236694163),(1192,869295345141883030),(1194,169328482099236),(1195,9076626847213192241302),(1196,1711436584052031547),(1197,14020097521898190503981),(1198,70126220757662197494259848),(1200,9003074085041173471428),(1201,852023),(1204,1139536614974103716),(1210,8560118009301034098824),(1212,720983),(1213,7919640663),(1214,64878099079256),(1216,1908854),(1217,8671001134076987064454),(1218,1387177409069359140),(1220,7919640661),(1223,7121298999747529744544),(1224,11400637341584805478450),(1225,9297996750854388424749),(1228,9003002018649968648388),(1230,7932955736791659724950),(1234,106390084249006641368006681),(1235,3449173),(1236,1387141674270367780),(1237,64878166073417),(1238,139102448779348),(1239,5906178089),(1241,6980034633),(1244,94905362591999278646181930),(1245,1711437685778645052),(1247,77078097843478997297979561),(1248,855784546460819582),(1249,1099007517265797316),(1250,843817),(1251,73753182904656193364762787),(1252,11806488200064943972400),(1253,1108014716520554694),(1254,1040472),(1255,2023512),(1256,843864),(1257,8560320698775009304709),(1258,73752924596188818204934349),(1260,2555776747748960717202868393869318),(1261,7932955736791659724959),(1262,11363757329598632009764),(1263,125356473598052),(1264,940942028867007175288410308644),(1265,1112505668474814553),(1267,64878166155337),(1268,57181114802231),(1272,9003074084491282948259),(1273,8523620377),(1274,999917328065290387),(1275,71334187369106840803901597),(1276,9076870068535265927331),(1277,64878098972745),(1279,105560029175872),(1281,17047535735),(1283,7564011842069960360093),(1284,7969961829224420925593),(1286,17047142519),(1288,139650124685438),(1289,1099008066954502308),(1290,5704851497),(1292,200569863221943473470368251910),(1293,8560158544446459527332),(1294,139652272398462),(1295,9335115478367811158212),(1296,139103724937412),(1297,73751374907537796214587549),(1298,8523251546600273944729),(1301,117657945448533),(1302,2576175537318417996189787459264548),(1303,7919640601),(1304,968391031162069145),(1308,574461911225529120721575534728),(1310,8080529691580627828893),(1313,1908824),(1315,5704704025),(1316,7969822190145161576581),(1318,105565330800704),(1320,1711436584052260924),(1321,9003069581441411858596),(1322,4612100397975174750249),(1323,6980165720),(1324,11275395177),(1325,544758907139085341769740632196),(1326,11363464595622852927529),(1327,64878166057033),(1328,64876890890281),(1330,14094388937636923261046),(1331,12952739925),(1332,74355948497810652570968233),(1333,5704851511),(1334,8523522121),(1336,6510256183),(1337,64877964754985),(1339,139650191237145),(1340,12214919256),(1341,100067101573164),(1342,14020097521898190544941),(1343,1139515171880214682),(1344,1711437685778513980),(1345,1044961020786090148),(1346,7919542345),(1347,105558821044279),(1348,9371761233896812986494),(1350,15033352277),(1351,9076640358562769789097),(1352,64877092216873),(1354,9076667381809868628134),(1355,1040457421293019305),(1356,1144040755968016425),(1357,106115086934070),(1358,12953501750),(1360,7919640649),(1362,17047142504),(1364,1711436585864364092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480668,get4 s2480668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c242bc44d10ad 0xeec01042318306 0x7a618481e88043 0xd9a097c5df025d) (w 0x586139860502c2 0x46408d859d0555 0xb1c4ce442d885a 0x36c01489268b3b)) (q (w 0x17b415089430c46 0x125a43dc2c70b3a 0x25c0194887858e 0x19ac3894033823e) (w 0x89429e816106a6 0x1cc41b389b90c62 0x25e13986a90402 0x216a08fc5d30f55))) (q (q (w 0x147444741918322 0x14f616f82258a42 0xb9a335c0b10f39 0x19ac05a80b1014a) (w 0x271420b853d0b96 0x14a43c4411f823e 0x14f62e985f105cf 0x6cc38f8a2b0be5)) (q (w 0x166429e877b0a62 0x18b41b587970bd6 0x14a444745998ba6 0x19ae2e983df0be2) (w 0x1eea2ccc56f0b31 0x2b436447138162 0x2f436440ad8182 0x1a7414840c18156)))) (q (q (q (w 0x109a148c26b060a 0x185430b871f8792 0x1b1c370479d8b6e 0x100613580530802) (w 0x145c041821d0859 0x1aac39a89c906de 0x87618280530d7a 0x25428bc02d070d)) (q (w 0x13642968a1309ee 0x13c51c80fa8f57 0xd5c13184f300f6 0x294a1abc2cf06b2) (w 0x153451644f389b6 0x1cc4377812e90b7 0x17ec029869d11ce 0xf9c0558386825f))) (q (q (w 0xf9c52d46ef884e 0x1cbc49089849133 0x228601b86e8913b 0x7c2452c3070fc5) (w 0x1cd432841f18bbe 0x22a630b83c8914f 0x2272456c55f09ed 0x216a44eca7d02fa)) (q (w 0x10141ea485b82fa 0xf4c24743d58912 0x10164dd8a810a96 0x172c0c982c71445) (w 0x1b1c14848b18502 0x1b1e13585df066e 0x1c7a144c2890711 0x16de2db86090c16))))) (q (q (q (q (w 0xa3e181817d051d 0xc4618983110f3d 0x16ee2dd84e11131 0xc5630683150c55) (w 0x18ae13c82c908b1 0x1e2438fc5250be1 0x1f32472c5d311c7 0x149c2928891144a)) (q (w 0x20f441282810a3a 0xcac47282df0a4a 0xa9a478c3370666 0x14fe43e853f0dda) (w 0x23c44478a85116d 0x221c45c46ed8ba6 0xb2408f859890fb 0x1a14546878e823f))) (q (q (w 0x1b544e645998ba6 0x223a47ac78f11e3 0x23ee4e688f788ae 0x1b22480c6490b31) (w 0x1e22484c0130016 0x238c3ca490b8a4a 0x93c0a148e38ba6 0x72c339424f848a)) (q (w 0x222c06c894f12ae 0x147428d839f1122 0x278c3e682cf0a4a 0x14742938525088a) (w 0x238c2e985f10be6 0x72c47b85f28397 0x62c50341cb8ba6 0x14fc032847891c7)))) (q (q (q (w 0x2c440444798912 0x149441248f78f5a 0x72e0e585d30be2 0x1cc401a83eb0859) (w 0x256c11d87230d52 0xdb41b780830ba6 0x46c110824e87d7 0x842110c0830c62)) (q (w 0x199c0d481430232 0x91434b869b0aee 0x19bc34141198106 0x1942b28143019e) (w 0x12f413a82770232 0x2a044dd841909d2 0x1ce439a86af11fe 0xdbc04183eb0442))) (q (q (w 0x17c428e85fb06da 0x1962e985f3088a 0x1af447388f311ed 0x131c2f8852500ca) (w 0x149444940658ba6 0x194067c5f10107 0x149447b40658ba6 0x33c032830505be)) (q (w 0xf7c47285d30b32 0x23ec48081cb0dda 0x46629289aa80cb 0x174c2f885251111) (w 0x1960328143916e 0x7a20d4c4890a7d 0x26ec2a7829702f6 0x8dc445417b91fe)))))) (q (q (q (q (q (w 0x111422b883d104a 0xccc19588f1139a 0x239c0bd41cb866e 0x1aa401a821d02f7) (w 0x174c13586e1070a 0x24dc42840358bf6 0xd641280351012 0xd40f4c4571109)) (q (w 0x229a01ac9cd08ae 0x2024424817b0962 0x219c06c864108a2 0x111422b888b0eb6) (w 0x18b41b589cd0882 0x23c42e980650b32 0x84454288848423 0x166426380350ba6))) (q (q (w 0x1940de88f109ce 0x2a1444940358396 0xd62e980350423 0x10ba10ec357046d) (w 0xabc1328891062e 0x87441285d30802 0x23c403285330eba 0xb5433a421d8b32)) (q (w 0x23c4032821d1012 0x29240518672843b 0x88616780d912ae 0x100437082af012d) (w 0x9940a98221104a 0x111444584410bf6 0x174c22b81bd0eba 0x25c4288808812f)))) (q (q (q (w 0x63c2d7821d107a 0x115c44587ed0ac2 0x16644e68441088a 0x19429981bd11e2) (w 0x174c10880350396 0x92c0188136806b 0x5d411f86bd0d26 0x25e22289cc8063)) (q (w 0x4de2e98a850f99 0xa0406c85ed0061 0x20f4412888b02f6 0x115c442875b10ce) (w 0xcdc1998097139a 0x2002018c3390676 0x202204bc7a30162 0xc404b811f142a))) (q (q (w 0xd409b84c7066e 0x11e2018c59911e2 0x2a042a589c50a9e 0x1cc447f86311376) (w 0x115c35d86bd10ce 0xc44e68671088a 0x174c2cc84c7026e 0x4da018c5fb006a)) (q (w 0x2bc3394097806a 0x1fb43d680370146 0x273422b883d023f 0x4de01888f10666) (w 0x5ee13689911209 0x14e40bd82931011 0x47c1da84d9107a 0x123420c851b122e))))) (q (q (q (q (w 0x26ec54085f10912 0x22143ad8867023a 0x4dc4e684570fda 0x139c2cc84c7012e) (w 0xd42e988f100ca 0x224a018c0310bf6 0xc64e6803108ae 0x9a01ac5990c92)) (q (w 0x95c10c8a8307ba 0x106c2998561031e 0x264a013c2f707ea 0x1e9204bc6a5060e) (w 0x133c11e82fd038a 0x65c286411d812e 0x198a08fc00b00b2 0x221c3fd41378bfe))) (q (q (w 0x190c3fb417b8fc6 0xf4432d41978ffe 0x18942cd837f0bfa 0x23fc09b88ef0c42) (w 0x4e403f86d0838b 0x14d4278817b0a8e 0x17545548a3d0152 0x12342f982650cb6)) (q (w 0x23fc0e28913026e 0x204076867911de 0x116c188827b0472 0x13ac023852a80ff) (w 0x23fc33d8aa901da 0x17dc2ea86bd0d7e 0x1fc2f983730cba 0xdf2023c7d108b6)))) (q (q (q (w 0x1cf405480bb006e 0x400280070e8a 0x1adc2c38047018e 0x220c52383450d6a) (w 0x4ea000c2dd0656 0x1daa002c0450cb2 0x17dc28d8527071a 0x1e01787450e7a)) (q (w 0x140038a4713b1 0x116c16e88830002 0xdc3f489de8003 0x10841c784eb032e) (w 0x17cc13285951552 0x146c47788ff0d82 0x48c07385f70cf2 0x6441845b0002))) (q (q (w 0x1e1ea83cf125d 0x172c4b081150d31 0x19741c784eb0d1e 0x2aa428d85470176) (w 0x17cc2fb82650baa 0xdcc35e88ff08b6 0x1eda000c001043e 0x190c440402f8c86)) (q (w 0x16442f9404590e6 0x20bc45888c8808f 0x1fe2a686430f6e 0x1fe03f86430fad) (w 0x20dc3df88b111a9 0x187c2a6807f0fbe 0x1fe245845b008e 0x39a040c45b14a2))))))) (q (q (q (q (q (q (w 0x1ac063c9d90246 0x291c040872f0cca 0xb744418241047e 0x31a040c45b0002) (w 0x1884035807f000a 0x1afc2c888ff0cf6 0xdcc1af85f30d7a 0x416e88830102)) (q (w 0xda432e400588b6 0x152c09b86d30d96 0x164430f854d0a9e 0x26bc35e88ff0be6) (w 0x1afc33d845b0086 0xf8403f804506e6 0x1af42c888ff0c42 0x87c19a83730be6))) (q (q (w 0x4441845b000a 0x1ac09389a48003 0x1cbc39686650df2 0x2ec345400588aa) (w 0x16c08b809d0087 0x1efc0868037093a 0x185430b88cf0ffe 0x1f5a022c3110c26)) (q (w 0x175446588870fe2 0x190c417807f8be6 0x4fc13d832b08b6 0x1f7a000ca470002) (w 0x17cc50188870eb2 0x220c00088370103 0x291c22d827b0656 0x277c2e589268003)))) (q (q (q (w 0x190c272409d8176 0x1141888197121a 0x2ec14d8926818f 0x3b6223897881cf) (w 0x9ec4e084af018d 0x65c48681ed0da2 0x9ec17783071106 0x1392063c2f7120e)) (q (w 0xc1c06387f7121a 0x4523802f05ee 0x241c021402f8656 0xbc3ff87bf121a) (w 0xc1c17b832b1106 0x42c179402f8002 0x1ffc3df84af03da 0x184c0228777119e))) (q (q (w 0xbdc1958883005e 0xd7a017c001060e 0x1f02021c02f08aa 0x1a1a022c7f90012) (w 0x1fea063c9070176 0x146c2918433012a 0x1f0414d85f70f1a 0x8540508117858e)) (q (w 0x31c0b5816f0a32 0x38c02187e30bce 0xbbc0178455060e 0xcac00082f705e2) (w 0x159c08f40a184f6 0xaec1cf85f6818f 0x1b444e080e7013a 0x241c22a811f84f6))))) (q (q (q (q (w 0x2082093c883121a 0x28402181270bce 0xbc00082f70656 0x31c086402f84ca) (w 0x28f448381010d16 0x1ffc3df890d03e6 0x220c17882ef005e 0xc1c17b827b0656)) (q (w 0x2a4345402f8002 0x28601b80438176 0xbc30987ff0f7e 0x64418001060e) (w 0xbe4418643115d 0xc1c3d781270891 0x17cc2ec83e105ee 0x4fc20f86f511fe))) (q (q (w 0x226c2f2802f113e 0x184195845b12f2 0xec41d7806900ce 0x445786130766) (w 0x79c00340019106 0xd7c40e40078c02 0x31e22d8001005f 0x12c409bc57b0c79)) (q (w 0x17442ea892b1066 0x20bc4c4813f0916 0x31c17e8601065a 0x31e22d832b0c86) (w 0x1af437a87010e55 0x27641a286b7038a 0x122c09f845b1106 0x1af447f83e08273)))) (q (q (q (w 0x4ee22d872b0be6 0x17c00283e10be5 0x220c09d821f0272 0x1ab2002c13f08b6) (w 0x17ca02fc45b0002 0x2a404e4139861e 0xeac0438a18813b 0x1ac20e84d1079a)) (q (w 0x19944d386f907d2 0x1cbc394872d1256 0xf8409f848b0276 0x17cc2fb807f0b2a) (w 0x180417e827908b6 0xcbc198864300d7 0x1fe19580c700be 0xcb441b82790101))) (q (q (w 0x220c22d807f109e 0xb6203fc0010656 0x29c4423408791c6 0xeac41240c7903a) (w 0x269c37c841d09a2 0xf842fb87290e5a 0x262409f848b0b2a 0x31c17e832d105e)) (q (w 0x1aa063c45b0002 0x31c02f832f0662 0x20202fc6430656 0x213c196883708b6) (w 0x403f85b900be 0x2002000c32b1106 0x116c0008a470652 0x1ae22d832880bf)))))) (q (q (q (q (q (w 0xfec2b380210ca9 0x40c3f5825d0d62 0x1b7423d8037020a 0x106c18682f10f42) (w 0x200c002828105ee 0x17c151861b0656 0x204c3a4880b0e96 0x205a002c0010c86)) (q (w 0x24ac2ea84b1026e 0x1417e86011312 0x4fc02f85e70656 0x190c409848b08aa) (w 0x8400e40058002 0x8d42b3890713ee 0x1da401b831704ba 0x1202bc05707f6))) (q (q (w 0x1154411400580d6 0x17e432188130916 0x4002861307de 0x206a002c06b0c36) (w 0x14000805f80d6 0xd7c34f40019106 0x12c33040058002 0x1b3413185f70322)) (q (w 0x97c4ed851f01b6 0x1f741068a8f0b3a 0x179c15180011052 0xcac44182811382) (w 0x18fc40c404b8c7e 0x12e000804b00ff 0x121c025863f1099 0x1622d80050002)))) (q (q (q (w 0x9e444389d111ad 0x12c41487dc8097 0xcb400088350656 0x160008819000a) (w 0x664054807301cd 0x116c31f80048097 0x1ce29185f4800b 0x17da002c0ed0009)) (q (w 0x47446940818106 0x12041c51b0a4e 0x15c3e5400580d6 0x31e029898880af) (w 0x1a4206dc4550be5 0x43c3df40e78aba 0xcb44278a7f062a 0x446d832b106e))) (q (q (w 0x236a081c0051106 0x14441800100c6 0x21ec37587de821f 0x236c2b48279064e) (w 0x1419588c70002 0x1efc08781031106 0x272081c0051106 0x1ddc46a804b1282)) (q (w 0x40c02f404b8f7e 0x43204ec0051106 0x9ec51e85410ac6 0xcac41b832d109e) (w 0x39c3ef41038f7e 0xcac081827910f6 0x27431488c70ad2 0x220c22d800111b6))))) (q (q (q (q (w 0x14441805f000a 0x2742e3805e813b 0x220c000800511b6 0x2a24150400181da) (w 0x1613c82c70152 0x190c417409d864e 0x11e023825a81cf 0x41af883501ce)) (q (w 0x291c41a40e788b6 0x24b4163874281db 0x1f943eb410384f2 0x116c0008046821b) (w 0x190c3f8810c808f 0x436073804708b6 0x1f7405481910541 0x116c414410f841a))) (q (q (w 0x9e4151810f023b 0x436073810d0f7a 0xc4c0238643108d 0x165400382e0826f) (w 0x24442f9823b0b2e 0x80436189a706da 0x4391872f0e52 0x1392003c60108b6)) (q (w 0x15344648533022a 0x1804003861f0a8e 0x11c3b3889f10e6 0x1bc41a5807d0ca6) (w 0x190c45f87d7058e 0x40c0238279026e 0x1e22d89790bce 0x116c02386430fe1)))) (q (q (q (w 0x237a003c265000e 0x235c0f280330082 0x16442ea82e105c6 0x80433d85f30b2e) (w 0xa8c1b786bb0d7e 0x190c466813f1156 0xd2c037807d04c6 0x25e43b986f1118a)) (q (w 0xc4c42683250ffa 0x1f7400087bd08b6 0x9e400382a3041a 0x1c08e810d01ce) (w 0x204a003c10d01ce 0x14c400403380d6 0x116c020c5f306be 0x190c023803281cf))) (q (q (w 0x2062081c0070067 0x1e003810300d6 0x1a081c55504dd 0x12b444640078c7e) (w 0x172c32180471192 0x2044694047800e 0x171c023845b0b96 0xce0198047800e)) (q (w 0x11e019804700fd 0x23242fa85251119 0x14c06d88cd0b86 0x1c22d8643008e) (w 0x172c40b40078066 0x1c53b403391a2 0x8c40548874808f 0x1fe18982c704f2)))))))) (q (q (q (q (q (q (q (w 0x17b403f84ad11a9 0x1430d877706d6 0x220c00387bf008e 0x1b142eb88c7112a) (w 0x220c02f80071106 0x1c0c3ef4005800e 0x1c441845b000a 0x283406d8062800b)) (q (w 0x220c003800511b6 0x11c04e87be808f 0x220c003800511b6 0x1f7c22d8702808f) (w 0x17c4418007008e 0x2252023c883000e 0x23544418007095a 0x1c44180470b96))) (q (q (w 0x1e003888300be 0x128c1eb810b04b1 0x40402c807b04aa 0x1ac40f681f30fd6) (w 0x241c1778a3d05e2 0x1a1a023c0370e96 0x1b1202cc23d060e 0x5bc0fc40638ba2)) (q (w 0x20d203fc2ef147a 0xb1c1af8081914a 0x2ec05480591286 0x36e003845b05ee) (w 0x81c183823f021d 0xa8c28c80cb022e 0x59c0b782a105b2 0xdac07182ef00fe)))) (q (q (q (w 0x116c17b8001082e 0x2a405d805904f6 0x291c0404001800e 0x4fc000835b00b3) (w 0x18c06d80070db6 0xf41178a788003 0x116c05489270076 0x413d80bb006e)) (q (w 0x102000c64300c6 0x102031c45b06b6 0xbdc03180470502 0x4003841b08b6) (w 0xfec0108878808f 0x28f428486b10fd6 0x201c277851f120e 0xa041d3835b061a))) (q (q (w 0xdc02382db01ce 0x38c000841b0e96 0xb7400382f706d6 0x8602c80068003) (w 0x8401b8a471019 0xb1c12f811e8043 0x241c151845b1106 0x11e00382f706b6)) (q (w 0x1c22d83070089 0x11442087dc808b 0x15a022c45b008e 0xbdc09340478b56) (w 0x11c151835b000e 0x11423d84ef100e 0x27042d285cb147a 0xbdc2d5888306b6))))) (q (q (q (q (w 0x43218021000e 0x241c0cd86b08043 0x39c1ad8807087a 0x106c3a585cf006e) (w 0xbdc20b80010042 0xba000c06b000e 0x3b422d800705fa 0xbf435640218002)) (q (w 0xbe003800108b6 0x100c1a58a430119 0xb1c378823d0356 0x9e42f380e30316) (w 0x20c2fb40458ee6 0x25c22d80450fba 0xbc00383ef0042 0x21a000c2650002))) (q (q (w 0x8617b836b01c6 0x4309845b0d59 0x612017c00705fa 0x8600387bd0042) (w 0x16e41518829021d 0xd343de80210b4e 0x183c1f78097005e 0x16e42d386130c22)) (q (w 0x116c00382f70002 0xc0c3d040018c7e 0x453b40218f3e 0xc1c05087fe805f) (w 0x1164418001000e 0x220c022808f11b5 0x2743ef86fb0002 0x11446d85c7005e)))) (q (q (q (w 0x220c3df88830002 0x149c02540458002 0x15a436285f70ba2 0x9e404e87df08b6) (w 0x15a42e3847f005e 0xbec46d87ff0f7e 0x220c022884f05fa 0x1e000800705ee)) (q (w 0x1c441800100bd 0x23fc35d81fc8003 0xc1c35586a9098a 0x153445b40078c02) (w 0x60c0ec402f9176 0x11e0d980d0808b 0x812025c3c91159 0x11841af4057850a))) (q (q (w 0xcac2ea887c80b3 0x1cbc36183930be6 0x17e23082790002 0x402c86431169) (w 0x221c4e888b880c7 0x1ba203fc27906b6 0x151c0178533022a 0x210c300861f0f66)) (q (w 0x22ec183805f00fe 0xca2017c4610002 0xbc407405f88c2 0x20ac32188b500be) (w 0xbe00087f300c6 0x1c82031c34906dd 0x3f2031c06301ca 0xb1415d407f929e)))))) (q (q (q (q (q (w 0x5a415d408184f2 0x14cc0f0408382ca 0x184424040878326 0x1f9c1808838811f) (w 0x3a204bc09710c6 0x15344f0409d8362 0x179c29889be8143 0x3460d582468197)) (q (w 0x214c06dc5290be1 0x27cc47040e580a6 0x3a62f1858481cf 0x53a076c52510a5) (w 0x88c318410b80a6 0x18ca086c33f05c2 0x43e1a082e30242 0xc6208bc2e70ef5))) (q (q (w 0x1c2c4e6411d8c1a 0x1b1c3248798823f 0x47c47a873b0812 0x1e62090c7810882) (w 0x10ac32841278522 0x174c35487310556 0x9ac3cc8127066e 0x47c09087910c92)) (q (w 0x160c4fc41218f02 0x157c07b84911132 0x1dec0c98a1309e6 0x1c3c29485e90812) (w 0x110408f873b0f12 0x3de47a85cd0a36 0x1e52093c49b0ef1 0x4843bf80f71216)))) (q (q (q (w 0x226207bc5d30be2 0x17a420485c104fa 0x4440fb81708243 0x15f42e481830f3a) (w 0x10243ca88450af2 0x27e43c4870f0a4a 0x1104060828309c2 0x45c0d9851b0bd6)) (q (w 0x1de407b88f505be 0x30647a811f024e 0x1dba07bc6151151 0x181433b41178612) (w 0xd742d0839c823f 0xc143b941278342 0x1e5a09bc7530e96 0xb9424b40c18182))) (q (q (w 0x14c2f8413b8a62 0x39405f8804829f 0x118c448416b85f2 0x2820b7c0530be6) (w 0x28647f86fd02ee 0xd20bbc45d1121 0x2182002c417000a 0x9f434c417b8c9a)) (q (w 0x43cb41858542 0x64605f80b11172 0x224423180b30f2d 0x66e0c887ba832f) (w 0x22e40d0c0bf0f75 0x66e0cd88608363 0x2a620e2c0351171 0x20c3ed88d106a2))))) (q (q (q (q (w 0xc7c0c289431282 0xb1400b800f018a 0x22e422d85ed0336 0x1a6438987970342) (w 0x29ca062c29f0107 0x1e5c0d088b908b6 0xd4450180330e26 0x61614680830336)) (q (w 0x1a640d5860703b1 0x68445c845b058a 0xd4450187130f2e 0x6143ed8571018a) (w 0x3163b8819b069e 0xb14062825f0d31 0x1f6a062c5ed0336 0x22e422d80c50012))) (q (q (w 0xcc38987970342 0x4e4019c28d0106 0x20c22281b08107 0x7d2019c0331186) (w 0x20ca041c1ff0452 0x232a019c03314e2 0x68445c80330c9a 0x31630289308067)) (q (w 0x1eec019819110c1 0x4e632488ca8067 0x205c02981770be5 0x6ac02241778066) (w 0x6160268194808b 0x27a20c8c45d0b61 0x117454841958a4a 0x3cc4a8419b80a6)))) (q (q (q (w 0x122c4ac40f38296 0x4e60bb81388343 0xcc40b816f0f2d 0x5dc32188ca82df) (w 0x17cc0cb87ba8363 0x5bc0718053038a 0x205c09c836b094e 0x6c446c40338066)) (q (w 0x5dc465817b0066 0x4c4f9801c8067 0x8bc3bb80150016 0x1d403680770ea2) (w 0x4e63a7803b007a 0x174409c86850e75 0xd432481368273 0x1acc34a80b30d4e))) (q (q (w 0x4c39d82cd0592 0x8bc3bb80150016 0x5be311803b007a 0x8bc3bb844f1399) (w 0x1d940b7803b007a 0x1d4409c874f0bda 0x4e603a806d00ee 0x15643a3828f0ed9)) (q (w 0x2fc252874b023a 0x12d44848933027e 0x1b400e8685151a 0x2c359807700ea) (w 0xc6c3bb80150026 0x16b42d286950c92 0x4c00587650ba2 0x1ccc4e6413f802a))))))) (q (q (q (q (q (q (w 0x1449980b302df 0x540058013060a 0x169403b807500da 0x242400086e8800b) (w 0x54002874b0162 0x5400580130d2a 0xd1c359813f0ee6 0x4c2f681390656)) (q (w 0x8bc3bb80150016 0x1d403680770ea2 0x163a7803b007a 0x54009800b02dd) (w 0xec01e822f0eee 0x174c52c85f08273 0x1ddc1338139059e 0x4e601d803d045e))) (q (q (w 0x4fe2e986490d09 0xec01e822f0eee 0x1743c3869482df 0x8241dd8477023a) (w 0x1024233843f02be 0x449989290b8a 0x1b401f816f1212 0xd1c359807700ea)) (q (w 0x4c00582810586 0xec01e822f002a 0x1ea4494405d8272 0x57e01f803b023b) (w 0x1a9c01ac0010069 0x1acc09b815f02df 0x4de00a80130016 0x2424000811d1265)))) (q (q (q (w 0x4e402e81371146 0x1416183470d66 0x1d44140822f0eee 0x54005803b0026) (w 0x1d4036803f007a 0x1a52002c74f00ee 0x4499805d817e 0x24b448482c50d66)) (q (w 0xec00983831146 0x1b401e80150016 0x4763a7807700ea 0x119c484805f0039) (w 0xec00989291462 0x1d3c01f80150016 0x1d2a09bc11d0e96 0x4dc353811d00d6))) (q (q (w 0x1ae00a80130016 0x7432883550341 0x10fc23587770962 0x16fc280832b06a2) (w 0x1cec16682bf0572 0xfc01e803b00d6 0x1d2c17f80530e9e 0x4dc3538005023a)) (q (w 0x1ae00a80130016 0x26243b484c1104d 0x439d80310d16 0x4dc353806b0d66) (w 0x4743a5805305fe 0xfc00a800b0026 0xc600287730e9e 0xca2035c2cf0e85))))) (q (q (q (q (w 0x2cc34a411d888a 0x540058013026f 0x228c3a5811d1266 0x1d9401e874f0076) (w 0x1b403b80750062 0x2c39985f280db 0x1d942eb80150026 0x1da2018c03100da)) (q (w 0x110422580fb02ba 0xc201cc0390076 0x2c009868b0c7e 0x4dc399406d802a) (w 0x2c01f803b1252 0x5bc22080150026 0x9e43a583f10652 0x1b431683650586))) (q (q (w 0x2c01d80130d66 0x1dc03a803d002a 0xf600282dd0e9e 0xc601e864b0061) (w 0x2c00980390e65 0xc42f68765002a 0x273c01840398e9e 0x1ccc1668038807b)) (q (w 0x17b400a800b0026 0xe601e874f0062 0x27344e2806b0e65 0x2c2f580330bda) (w 0x188c3bb80150026 0x179c03a803906ca 0x1dc00282dd0062 0x17a449440058e9e)))) (q (q (q (w 0x1a9c22b875c8063 0x2e00a800b0026 0x14843b280310ee1 0xfc01d875d089a) (w 0x2c3a5814f0882 0x1d72005c00b0172 0x54005890908c6 0x1600285d90be6)) (q (w 0xca005c52d0065 0x140c078401391be 0xc626c8032802b 0x75201cc4df0065) (w 0x15ec019403b8a06 0xfe2878032807b 0xca035c5150065 0x144c019406d8a22))) (q (q (w 0x1de2f5803280eb 0xca078c52f0065 0x17a4019411d8a62 0x4e62f18032826f) (w 0xca0afc1b30065 0x15e4019416f89c2 0x5ee2bf803282ef 0xca0cbc57d0065)) (q (w 0x6b401941a1836e 0x6c60dc8032835b 0xca0d9c1b50065 0x140c48b41b593e2) (w 0x6e61168032836f 0xca0e2c6d70065 0x288401941cb92ba 0x796509803283ab)))))) (q (q (q (q (q (w 0xca0f3c84b0065 0x1dd401941ed885e 0x7d61db803283e7 0xca0fcc3cb0065) (w 0x25401941fd88a2 0x7fe4b08032812b 0x280a102c43b0065 0xeb401942078a06)) (q (w 0x4460888032841b 0xca0bcc1790065 0x9340194211924a 0x37606e8032842b) (w 0xca10cc4310065 0x1c94019421d893e 0x76e0ed8032843f 0xca110ca970065))) (q (q (w 0x27e40194223892e 0x8be3d58032845b 0xca097c12f0065 0x16ec01942319396) (w 0x7c60f88032846b 0xca023c0470065 0x32c01940e981d2 0x4ee09d80328197)) (q (w 0xca090c1210065 0x11ac2214033813a 0x2762f68a0901b2 0x8de19484630ce5) (w 0x1a9c11b805d0d61 0x4fc364405d8002 0x46c266405d80ba 0x2a7440f411b896e)))) (q (q (q (w 0x1ee002807a827f 0x142211bc00504a1 0x142a4423b800a 0x9060028556847b) (w 0x1c1a048c0050121 0x141dc4245800a 0x92e002838a848f 0xf0a126c0050789)) (q (w 0x141c3424f800a 0x956002892684a3 0x260a12cc00504c5 0x1443f425b800a) (w 0x77600281dc84bb 0x15c2131c00510e1 0x141064267800a 0x52e002814a841b))) (q (q (w 0x8ba10ac0050429 0x1411a422f800a 0x9d600286ee846b 0x48213bc0050a2d) (w 0x140794121800a 0x1600286d881e7 0xa3e20481370b81 0x5c0f78037020d)) (q (w 0xa4653282ba820f 0xae214dc0d700f5 0xddc13382a181ae 0x902157c2d70557) (w 0xca209dc13b009e 0xaee02986850e16 0x3ea161c0151461 0x5dc2a242d9809e))))) (q (q (q (q (w 0x79201cc6090072 0x1b3c44642db8aba 0x204c05f87b685bb 0x9f413f801c85c3) (w 0x9f617f88ea803b 0x3a2172c0310b81 0x11a173c00b0062 0x14a416f404781fa)) (q (w 0x147426b885a85df 0xc7c3db42f18612 0x8ae11581ba85f3 0xc3615d86371025) (w 0x204a170c2bb05c1 0x22d217cc2bb05f2 0xc343c982e10d8a 0x22d2187c82f0bb2))) (q (q (w 0xc343c982e10492 0x1f5a124c51d0baa 0xb8445a845b00e6 0x1ce2ea830d0f26) (w 0x72124c2491191 0x98404386df003e 0xaec409807305a2 0x139200ec24905f2)) (q (w 0x7415d88130342 0x7c1af882e803f 0x1e4c17088b508b6 0x177450d401f861a) (w 0x9e415f809b023a 0x7403b82bb1026 0x1f5a00ec01f061e 0xc343c9801d05ba)))) (q (q (q (w 0x204c162830e803b 0x22d200ec01d0576 0x7442e8001017e 0xaec409830d0f26) (w 0xa1415a401d8f6e 0x4e09d8012803f 0x72039c33d03e1 0x148444240878c9a)) (q (w 0x7c6321801c8277 0x1eba124c52113cd 0x122c24242b58166 0x149422e85b2857f) (w 0xb8622e832885bb 0x115c3c582b5112d 0x19b215ac32908c6 0xbe600d80190022))) (q (q (w 0x7215dc6490575 0x192400e430d8c8e 0xc46236801c861f 0x720abc1570039) (w 0x126c00e415382a6 0xc6624c801c8627 0x7218dc3f70039 0x130400e432589a6)) (q (w 0xcbe261801c864f 0x72198c3fd0039 0x119c00e433388d6 0x5760ae801c866b) (w 0x7219cc4910039 0x53400e433b897e 0x5260a4801c829b 0x720adc15b0039))))))))) (q (q (q (q (q (q (q (q (w 0x131c104401d89aa 0x82e263820a8413 0x11ba19fc4c70951 0x131c3274341898e) (w 0x3162ef80c4868b 0x4a08fc5df023d 0xeec025401385ae 0x43e302810e8097)) (q (w 0x12086c6050219 0x176c4fd400586d6 0x58619e81608693 0xd418a82fb107d) (w 0xbe41e483d9112e 0x83c03a42f98b8e 0x8c40bb803900ee 0x7cc00587ef05f2))) (q (q (w 0x202c2ae807903aa 0xe60188885056a 0x1e609b89b31135 0xe4107c64b10a9) (w 0x9fc20880dc8073 0x6243f7805d05f2 0x75416d81f3005a 0xad440585c70206)) (q (w 0xe407e8137110a 0xebc1d880670742 0x83c1d9806100d2 0xad410f880a8073) (w 0x171c16d40dd910a 0xe8444282b51016 0x1a41d783b100ce 0x1702081c3b300c2)))) (q (q (q (w 0x93c209827f00f2 0x40c294819d0312 0xe430580dd0f9e 0x19c03083a10062) (w 0xecc1d883af00d2 0x221415a880b0b8e 0xe429282de8073 0x1b8a01cc049110a)) (q (w 0x2cc3714049817e 0x114c23088970f16 0xebc034806700c2 0x17da03cc3b30762) (w 0x21ac03c80390276 0x1e623185f28073 0x2e43c584631109 0xad444240dd939a))) (q (q (w 0x22ba06ec0dd1016 0x221206ec0dd03e2 0x202a06ec0dd1542 0x18406e80530092) (w 0xec41d7806900ce 0x3c427c40498766 0x151c2e580310326 0x1754101861d0742)) (q (w 0x1841f483e50b22 0xec41d7806900ce 0x122c15a880b0766 0x22ac15f86f511de) (w 0x1f3c02488970072 0x22ba01cc5f3135e 0x221401c81f1139a 0xe6024889703d2))))) (q (q (q (q (w 0x1f9a024c1931271 0xf02030c77d0002 0x6c38e406788fa 0x16d42ae8a1e80d3) (w 0x376304860b0792 0x6c02e864b0d65 0x182c01486270032 0x290c06e41038c12)) (q (w 0x40c25085b70882 0x9bc27f40dd8b86 0x170c27383c901ba 0x37630586090b6a) (w 0x17c2081c5b512d1 0x174c2e182db036e 0x17d2081c1030c4e 0x57c108413b8ba6))) (q (q (w 0x8840af807e836f 0x3400b819e80ff 0x7a60cd8888802f 0x63e01a818f07e5) (w 0x123a107c0390cd1 0xe41da42118072 0x50601c8140843f 0x202201cc0390809)) (q (w 0x189c06e880f14da 0x407587628463 0x183418784e3006a 0x40c0cc862701ba) (w 0xbec01a40eb8462 0x6643e387d30f82 0x63c3e141998326 0x40c0758199101e)))) (q (q (q (w 0x189c15d860d01ba 0x63e15d880481d7 0x66632581030326 0x37442c84570275) (w 0x214c0cc87c90a52 0x3ae075864b0c4e 0x210c3e980cd0fe5 0x6661f98035101e)) (q (w 0x21643e485d30e19 0x6240c181870332 0x189c306864b01d6 0x48206ec10301ba) (w 0x1dc2e040eb846a 0x16cc40d410384f2 0x38c33587188243 0x148c16f87188333))) (q (q (w 0x61c0f2423181c6 0x26ec01c85470fda 0xbfc48288ed0e52 0x30c3398381107a) (w 0x11c419d82450136 0x99201cc80910ce 0x79c0b2809b84ea 0x266401c83c909e6)) (q (w 0xb7c28d85c907ce 0x99201cc1370812 0x38c01c80c38626 0x172427987268073) (w 0x91605f8264846b 0x8c438c870f0072 0x116c230844101c6 0xe6089819908c6)))))) (q (q (q (q (q (w 0x2252040c1b10101 0xe44e681998d9e 0x292405287048363 0x9e4164837101b2) (w 0x6241c44231941a 0x283406d889484df 0x231c199823084eb 0x8c602985d71036)) (q (w 0x9e416480d909e9 0x8c440d88c702b6 0x17c42e880530bae 0x6c43cd86eb04ea) (w 0x59c13b42318a0e 0x18542a281f5002e 0x5dc27989c30aa6 0xe5416f41f58062))) (q (q (w 0xf4c29b821e84eb 0x6de03b81b6843f 0xf6a038c0710415 0x64c2e580f10046) (w 0x132410840238062 0x84619b80628417 0x194215ac45f0be5 0xc9c21a42bf8ba6)) (q (w 0x47412b81d88593 0x7660c582c702be 0xba217cc62b1165 0xb8c34684750b46) (w 0x586139860502c2 0xba622f844b05f1 0x23aa17cc44d0691 0x250437b42fb8602)))) (q (q (q (w 0x64c01584fc85ff 0xc062e5803101e2 0x1ea169c2d305fd 0x2284421415782ae) (w 0xc1c17e87b30fe6 0x2bc051868a85fb 0x4740af81e685ff 0x14942a682c08627)) (q (w 0xb444a180428583 0x29dc3cd4315863e 0x287445e43499422 0x7721a4c3490697) (w 0x7762f6824114d2 0x269c37f82c11129 0x1ffc2a682fb0e52 0x23542e388db0316))) (q (q (w 0x213c05f88bd0b96 0x1efc18a85a504a6 0x21a0c5c8650692 0xe44044867f0846) (w 0x77444a837703ae 0x10c15e825f0356 0x235442786010316 0x171c2e5825311b6)) (q (w 0xc5418f88bd0b4a 0x1e6c43287bf017e 0xd2413c82c71422 0x10c000834a8087) (w 0xc3a021ca110f36 0x206c02187df0dd6 0x14c15640898576 0x94e018806c8317))))) (q (q (q (q (w 0x21ba093c17d024d 0x153409342ad84fe 0x21604284ca824f 0xd4a15ec44b06bd) (w 0xc427c42c18a6e 0x21604284cc85f7 0x1e9a18ac9f30f31 0xb5c4c7416b82d6)) (q (w 0xfc0dd85ae863f 0x94a1a4c03100ea 0x146c2b98505026e 0x10341254253834a) (w 0x10242f282c88497 0x85400942c9866a 0x4c12480868027 0x13435880530ce6))) (q (q (w 0x85613c82850506 0x1eca015c02b04b9 0xa140948695016e 0x81c28d88f90506) (w 0x78404380130c8a 0x81e167821504c2 0x1a8433982f90d15 0x4c05b8215814e)) (q (w 0x13ec1ba894d08b2 0x21a124c207059e 0xdd422c82490682 0x782124c207059e) (w 0x110412480f50c0e 0xb3c1bc80130baa 0xf1c01d806681eb 0x98c04f89f5013a)))) (q (q (q (w 0xee00a83410b9e 0x27600a8a310429 0xec05280b10d29 0x162c2558025013a) (w 0x7840d582b70a66 0xd3c1a3804f03ae 0xc7c322864b0482 0x3cc10382cf04c2)) (q (w 0x9604380f50026 0x4a01dc64b1125 0x3bc15c409d85f2 0xabc0eb804f0482) (w 0x58c3da409f859e 0x27c0d580d901e7 0x13c0ee80f281eb 0x81c16780f501f6))) (q (q (w 0x27c0d7814b0356 0x3d604e80f3804a 0x19cc0ebc0a30f59 0x6ac1678a4901ea) (w 0x9404f81af0296 0x175422285ee81eb 0x146c00980f31112 0xb3c06b826703c2)) (q (w 0x19cc05b80f501de 0x27c07a80d30356 0x99c0f0851b1356 0x3cc07a80d701de) (w 0x3ce00985d5059e 0x225207ac8570025 0x222210ac2cf09f6 0x225405b830d11f2))))))) (q (q (q (q (q (q (w 0x99c0f0851b0ce6 0x85406980d701de 0x6ac10382cf01ea 0x3cc00985d5013e) (w 0x36416c81dc81eb 0x191446341dd859e 0x77407980f503c3 0x9404f81af0296)) (q (w 0xc8c0e44025840e 0x3ce2998814813f 0x74402782410571 0x9207ac025059e) (w 0x192c46241d18052 0x60c3fa88c105e2 0x1a842c0881102fe 0x28c431c8025013a))) (q (q (w 0x7440538013002a 0x6043228120813b 0x784226851b004a 0x48600980151462) (w 0x27409086450d15 0x27631c80a703a2 0x22cc090c2f91179 0xa14069894f09f6)) (q (w 0x4820bfc013059e 0x5a41b888b30c8a 0x74c00982cf0d4e 0x2740bf8029004a) (w 0x27601281d30c72 0x48633988570d41 0x5fe05380130586 0x25d20c0c34f0541)))) (q (q (q (w 0x9416781650556 0x94014817e83bb 0x28c3d9417f83ba 0x7740bf81d10d4e) (w 0xd8c3df409d813a 0xea40b1417f8f6a 0x58e17b82ff013e 0x21c0b1864b02fd)) (q (w 0x73c1bd82f70356 0x11640d7814b004a 0x68a0b1c09d059e 0xc8404f829501c2) (w 0xac06486b11076 0x16f42d582850502 0x6ac04e841702e6 0xdec14e802903a6))) (q (q (w 0x6bc0a582cf039e 0x13ec0b1402b804a 0x1e82015c2cf0056 0x6ac24980250326) (w 0x4c2ea8574813f 0x192c13140c98882 0x27c06480a5053e 0xd4401280290356)) (q (w 0x27e15b82b3068e 0xac04f80c7010d 0x52c04e82cf01f6 0xa4090402b835e) (w 0x4c06c81ab01a6 0x4a012c0250056 0x99c0ef851b14ae 0x114c01282cf0302))))) (q (q (q (q (w 0x3d2009c09d010e 0x7da009c01301de 0xae42d2835909e6 0x96412b80d70262) (w 0x60c17680450452 0x9616782830356 0x1eb2014c52103ad 0x940148673015e)) (q (w 0x146c290851d111e 0xca2015c8fd0053 0xb7c463404588ae 0x274292888a813b) (w 0x88401485f0813b 0x174c04e88c101fa 0x2760158047118e 0x17ba04fc4930f41))) (q (q (w 0x31e2ea84410052 0x27406c802b0409 0x56c15984f48193 0x3641678a49028a) (w 0x27419980c90bda 0x13c0ad80fa81c3 0x3d600a891c81df 0x3bc090c07b0266)) (q (w 0x14041b881af02be 0x364167833301c2 0x57a070c0c9013a 0x14041b881af0242) (w 0xb3c07d8a49009e 0x486064809d01b2 0xb3c15981450a01 0x4c6064809d01b2)))) (q (q (q (w 0x4c41b8801502bd 0x822099c2cf013a 0x4cc504840f0c76 0x48404e812b01c2) (w 0xdc40af80f50192 0x32604e82cf0262 0x1e82063c0c702bd 0x32422080b50652)) (q (w 0xca424940e1815e 0xb3c4ab80e10d2a 0x3642f680c90882 0xd440d40e1813a) (w 0x31c4a740f5901e 0x27406480e1059e 0x3e007809e813b 0x862010c0af0041))) (q (q (w 0xac03b40c78056 0x1ac2015c2cf003e 0xb3c007802b018e 0xae0d5809e801f) (w 0x23a4023400f801e 0x27e40a85d70852 0x27422585d712f9 0x27c04e40c7902a)) (q (w 0xb3c12c81de813f 0xbe404a40c9835e 0x13407e88090d62 0x181c04e84290192) (w 0x175c00780d701a6 0x27404f881b0896 0x13c063820c813f 0x35c167809f00f6)))))) (q (q (q (q (q (w 0x614358409f801e 0x31e1678259004a 0xa0c0c1808d0561 0x14cc063408d859e) (w 0x3c06980d7013e 0x1ac4079808c801f 0x206c2f384e7003e 0x9a015c02b059e)) (q (w 0x29c4078035061e 0x6f407980250d62 0x9e01584e7001e 0xc44015c1f101e9) (w 0x35c0a68a490042 0xb3c07983a3018e 0x13400684e7001e 0x464404400d804e))) (q (q (w 0x13c15880550043 0x3440a809d0852 0x2dc05386b10506 0x13d42e88020804f) (w 0x27416780ef01f6 0x3c188800d102a 0x2dc05386b10506 0x35c106404d804e)) (q (w 0x9e01382cf009a 0x27401385e10041 0x7c2010c00d102a 0x84032881b001e) (w 0xa6a006c00d01c6 0x8f42de82b90066 0x27421482cf0562 0x3aa007c15f00ee)))) (q (q (q (w 0x170c1724021866a 0x21408d8140804f 0x12cc3018099044e 0x148402481ca8067) (w 0x13c52f81190a36 0x175c13c87ff0562 0x18d2024c061013a 0x105c032803505ee)) (q (w 0x9e43f380490002 0x1f02024c7ed00c2 0x1fb43f08049142a 0x1f8405f879e8093) (w 0x12602487f3009b 0x1243f6805300f1 0x2740e687ec80ab 0x1f0402980550efa))) (q (q (w 0x12402980db0092 0x15632280498fda 0xe6a03cc4610619 0x27cc3be40858506) (w 0x2360248013010e 0x17c43e085290fd9 0x1543ff808d00a6 0x122026c7f3009a)) (q (w 0x29843e0408d810e 0x174c4f9877d0026 0x1263f6804d0092 0x23402480550ffd) (w 0x115c026ca7b0093 0x23622e81f080ab 0x26611685830369 0xc44e980a70d0e))))) (q (q (q (q (w 0x1f043fc81370b92 0x146c29485250a42 0x118c3be844d0fea 0x31e059879e813f) (w 0x2a92064c0870fcd 0x23604f8049011a 0x170204fc2bd061d 0x1fb206bc4dd050e)) (q (w 0x1f8c2ec85f3011a 0x5ec31e40498092 0x1960008064811b 0x1fb206dc52512c5) (w 0x1fb2026c04d08ba 0x15606387f300aa 0x15403080490fe5 0x12602680c906d6))) (q (q (w 0x25ea026c5ed0109 0x14c530405580a6 0x2160a4815680c3 0x7e2063c335123d) (w 0x202203fc07f02be 0x118404340c988c6 0x3ae2ec874c81c3 0x3be40a85251011)) (q (w 0x17642f8802b0b92 0xae40280eb060e 0x1f0c05b80990d61 0x115c2948815101e) (w 0x35440485210a4a 0x11042f8851b1022 0x2662f980c90efe 0x26409b85211011)))) (q (q (q (w 0xc9a04cc8110be2 0x3ae40780f51312 0x8d40c180a70d61 0x20543e18031016e) (w 0x148429285290676 0x264075880908ba 0x17cc28d80c90efe 0x201418385d90be2)) (q (w 0x2022015c8110056 0xae2ec802b039a 0x1dc0af81790521 0x5e41114099836e) (w 0x91c127833e81d7 0x2224245889281e7 0x14a4173888e81eb 0x466149804881f7))) (q (q (w 0x6fc21b811b9012 0x94c31887390d86 0x17ec19b81c30a36 0x1e52090c1a70062) (w 0x641c4412b8002 0x122008c01b0022 0x9dc17d4019830e 0x172c08a80a503fe)) (q (w 0x192c0d88892822b 0x69c294852701f6 0xa642a84131834a 0xf24404828f092a) (w 0xb6c0ea82bb072a 0x224c00085c301ba 0x222c09b81e710a6 0x1d5c294851b0062)))))))) (q (q (q (q (q (q (q (w 0x149c07d81310362 0x452098c1a5034e 0x5641c441158b06 0x143d68889006e) (w 0x5064ee81338092 0x11cc26483d30a7d 0xc242a583bf1376 0x23b439481330bf6)) (q (w 0x219c01885d90282 0x45440441338b06 0x17cc22080d50266 0x20f41a182a50962) (w 0x1cc403986310c5e 0x22542fd85d90382 0x1ac129852701f6 0x4dc03681970296))) (q (q (w 0x6943c4851b0062 0x1ce2948131034e 0x1a7408a89551011 0x1b4429878900e6) (w 0x4c40e0851b026e 0x69c29481a50062 0x356294888a80e7 0x1ce29480731115)) (q (w 0x176403981211115 0x14a429380fb112a 0x9ba039c1a5034e 0xb415d8809055a) (w 0x170c06e82db03aa 0xc409b806b1126 0x1d5c039888b00d7 0x14a428d81a7034a)))) (q (q (q (w 0x14a404f889280e7 0x19c408d409f80e6 0x18c439c86c3037e 0x3ee2fd85d9066e) (w 0x3ec08ac08710a5 0x225403a82bd0ae6 0x1cc214852901fa 0x69428d80e9013e)) (q (w 0x1ce3ab81a70062 0x200203ac08710bd 0xc4065409f801a 0x149429488150f86) (w 0x17542ec88011012 0x17dc4e6881b0be6 0x4862b0804881d3 0x174c2f885210f11))) (q (q (w 0x1dea098c9cd0182 0x14942948795036e 0x1e6c2ea803d0f12 0x2fc3bc41338ba6) (w 0x51602981418efe 0x7c422f81330bed 0x4ce0a285d30f36 0x1702092c1310249)) (q (w 0x1e120a2c24b050a 0x1e12092c1250c96 0x177c4c441498262 0x22dc05987b88297) (w 0x22604488da829b 0x1f220abc0c90efd 0x1f1a0adc81f013a 0x58e04e87d507f2))))) (q (q (q (q (w 0x266405383e704a1 0x24fa0bcc4690812 0xc5c024417b866a 0x6062b3804882ff) (w 0x12202dc05b0091 0x7ec0cf4187842e 0x67e0f78048832f 0x1220d1c1eb0091)) (q (w 0x24402441a78476 0x6be12d80488123 0x1220e0c1fb1205 0xfb402441098212) (w 0xde01b80488387 0x106a088c1110091 0x7ec04b41cb83f6 0x3460688048812f))) (q (q (w 0x1220e6c1ed0091 0x1402441cf83e6 0x7460ed8048800b 0x1a200bc1fb002d) (w 0x41c024406983f6 0xbe0fd802e820f 0x1220e9c1d90091 0x4ac42f404982b2)) (q (w 0x2b605c80ac8257 0x1e02095c12b116d 0x56640f882b0002 0x22220ebc51d03a5) (w 0x22ea0ecc7890002 0x83a0edc7990002 0xca207fc0ff0d02 0x6643ef41dd8e22)))) (q (q (q (w 0x6660ee881b0086 0x10c3ef82310111 0x1c6038858e8087 0x9a050c3070141) (w 0x4840f240278822 0xafc239821e83bb 0x77e4dd85fb0c62 0xb7a0f0c3350e2d)) (q (w 0x6643cd41e789da 0x10c022881a8333 0x54e0a9826483d7 0x206c029871f1129) (w 0x162407c41ed8086 0x1a2c0c181ad036a 0x225405380b70a42 0x7b446a85330b92))) (q (q (w 0x10c40d80530be2 0x22f40f588948087 0x8c43ef40438086 0x10e0cc80890086) (w 0x10a044c5250f99 0x5ac3e440f983e2 0x4f6029813c82d7 0xae400802b1031)) (q (w 0x10a0ccc7370651 0x19f44e641b58c8a 0x7b6043886283d7 0x1f4a0f7c30d0085) (w 0x1f120f9c7c90002 0x22da0fbc82500c2 0x27320fcc85f00ca 0x76c43141fb82ae)))))) (q (q (q (q (q (w 0x862e68020840b 0xc4a103c31913a9 0xe416f87cd044a 0x83632b82098c5a) (w 0x93c00e808b03a1 0x227403d81c30662 0x214c0dc815704b2 0x8421c81e1025a)) (q (w 0xcec240808703c6 0x17b422083bb0672 0x81a045c88f0812 0x248414b412d8b92) (w 0x70e18287390373 0x18bc2b989810b1d 0x6042fd85d30386 0x79c13841c3913a))) (q (q (w 0x15cc317873511fe 0xc6c0e189810b1e 0x223c44e81a70302 0x11040898409025a) (w 0x17ec2e9832f0962 0x38c38783270086 0x9140ab41a788c2 0x38c08981a70387)) (q (w 0x7461878892834f 0x8ca0d3c461034e 0x68c41e817102e6 0x540b780370366) (w 0x9740f080c70712 0x60441283e30bda 0x21444e821100b6 0x740f88711026a)))) (q (q (q (w 0x2fc0ab83050636 0x223c18c8265017a 0x1c3c2048461025a 0x69c220811301c6) (w 0x11840e880e110a6 0x216230830e803b 0x44c20484410135 0x90a04dc0e30e1e)) (q (w 0xc9c19d80430412 0x214449801d08c2 0x44c2e4870f0bda 0x2f413240bf81c6) (w 0x118405f81e10ce6 0x26c07181130e1e 0x146c04582428137 0xe416f820d0f9a))) (q (q (w 0x2fc06380150342 0x110427381e30b4e 0x74089840908c2 0xa0c071870f0bda) (w 0x214449862d0136 0x151c4e387cc8117 0x146c394827d0072 0x20f4482814f11da)) (q (w 0x1374026842701ee 0x1104045888f0b92 0x38c38781130812 0x214449862d0136) (w 0x3e407181130386 0xc14031404d88c2 0x234010832b02ae 0x37c04782430c1e))))) (q (q (q (q (w 0xb240bd8853002a 0x118403c85e5064e 0x7438781130812 0x13438d80851126) (w 0xc14108401d81c6 0x13438d8461022a 0x224c00e804301c6 0x38c08981c3010a)) (q (w 0x7623081130186 0x1e24229815d0009 0x10ac4454021803a 0x10ac2828160809b) (w 0x43c086811f018a 0x18e19e83a506ce 0x743c480210c71 0x1e60a882648043))) (q (q (w 0xa9a010c0211011 0xa1c238828f009a 0x1e74339839900d2 0x29c17d81ff03ea) (w 0x219c22085c9016e 0x136018880900a6 0x222407a84450351 0x48c2a3854f009a)) (q (w 0xaa44dd854b107a 0x1ca424183670316 0x23b41df86a90e62 0x1cc52e81750d3a) (w 0x1e2443381bd0a46 0x17ec30d8053003a 0x45c44783090a36 0x21a026c80904d6)))) (q (q (q (w 0x19ca039c61b01ea 0x1cc2e480a70ebe 0x26ec2a38261030a 0xc2416f851b1502) (w 0x1e2416b8117111e 0x24844794073803a 0x1cc045c72f010b 0x84184804d0f9a)) (q (w 0x8640482df04d6 0x36410c80a70319 0x112c043404d859a 0x299c444804d1116) (w 0xb7c0108523104a 0x29c3394073851a 0xa3c15e888a811b 0x174081827f104a))) (q (q (w 0x214c40481890496 0x17601680dd0062 0x46a047c5291049 0x224c04dc305060e) (w 0x146c1ca8035017f 0x30e29180310a52 0x6c424181790f11 0x3dc41e826d077e)) (q (w 0x1240b9825d051e 0x77400c880903fe 0x172402181190242 0x90a062c0310136) (w 0x7d4147804b0c2e 0xa34066883d0502 0x3362e48031037a 0x17cc0d880b90181))))))) (w 0x224c06280cd1012 0x148c2e985290a36 0x14a444780430186 0xc18a4e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,990908478737547305),(2,7121163857117447626796),(3,93998594453823910320685101),(4,6778716201),(5,15638241382),(6,6752319071829623316532),(7,9408663729242681507942),(8,128657491853511),(9,106115154387097),(10,1630311),(11,810740302977589293),(12,125905155678252),(13,128657491853475),(14,5973278745),(15,9076626847212990832787),(16,58337312196298271244222519),(17,69218825421186621683056742),(18,8560320675132556468377),(19,626473226818957860211589800038),(20,824251650809864295),(21,9298023804345707298861),(23,77078319114301793599070233),(24,15369789542),(25,4259921471595861698996825273899758552220893190),(26,954832945695694908),(27,102815277228076),(28,1143983030801866777),(29,12953026632),(30,17114718310),(31,9076870068534930620518),(32,12215287896),(33,2080894),(34,5704851509),(35,1148535565005955174),(36,8707894651364685422636),(37,73753109117679898526916813),(38,7933059324530891366502),(40,70124486700667224745771140),(41,974901),(42,6510272565),(43,9076766462650938220691),(44,6510010393),(45,112710479093804),(46,2821376421257710683739813288557537070401781812),(47,6509994009),(48,46734143561769),(49,34896853230242715349927306379587425367658248683560),(50,1026937271796539457),(51,9076897086833958805682),(52,70730204146705235390537773),(53,70126147114799438779695176),(54,9076870068534930358374),(56,71939794175220502351962209),(57,477891101262793039285741592617),(58,125351037239360),(59,16577388646),(60,12953329817),(61,11678236816),(63,609140252252841136337093591142),(64,74356059205296692793827430),(65,1053939631060721826),(66,238048294395957),(67,1581152),(68,92366023991336),(69,209460992073781),(70,959355791340503112),(71,100062605000745),(72,53198639584143957704482860),(73,1135012671696379957),(74,1044943977483362406),(75,1135012671696379949),(76,7748447500750270777895837724754022),(77,70126147164316491202437181),(78,100616656592982),(79,6641589058989466239028),(80,126035128849273409797201961),(86,117110136389656),(95,76170886956420403552591933),(96,76776087672916634453418025),(99,9076798001594171441248),(100,98962019614745),(101,1148542162075721830),(103,138546787565669),(104,55617339971801877559967788),(106,117654791307305),(107,75566940623002805772705955),(109,6778593335),(110,16980599013),(114,105557411668009),(115,139094730997785),(116,12080316468),(117,8449464570855527096422),(118,105560163524672),(119,125356406022196),(120,128108473950310),(121,76170481051454408871673953),(124,1032288),(125,38552257109149082310683591372555345961),(126,1753287),(127,27202528176906771145818118),(131,75565907353110007013204012),(132,6789163018731337588780),(133,6778429481),(134,945881095376874730880709836847),(135,945881095376874730880709836831),(136,1099004214502015020),(137,14227808281),(140,1044961022799421484),(142,15637749862),(144,15906676780),(146,16979787800),(147,4612154448317998604333),(148,89070979194964),(149,1026937276159164516),(151,51346137391075504198572469295090425909),(152,83571407069208),(153,100615515463704),(155,16577650790),(156,17114783846),(157,8523677784),(158,12215287927),(159,12214337590),(160,117108189331480),(161,125358553686100),(162,5071211541165059897263096381726852),(164,105563317854232),(165,69825498619959),(166,125354594041940),(167,852021),(169,10805780576),(171,98966247776308),(172,954868686333870134),(173,7084238822330750910504),(175,100616656707686),(177,7121267455302107086888),(181,105564391350336),(182,75566940623001156505100451),(183,15235047526),(187,16040943718),(188,9003002018100078198937),(191,103916399468588),(194,70126146975193350909665413),(195,8707709972990349377580),(199,139101107290176),(200,64877964828745),(202,55531847360567),(203,6641584561993418833965),(204,105558821044277),(205,53331213328425),(207,102815814148140),(208,100616522457190),(214,92919941062758),(215,1058471817587605548),(216,139646365671449),(218,1581182),(219,1071982617677865062),(220,238048294379556),(221,819750800968704165),(223,130870831952070099880812585),(224,128654337433645),(226,1071984266945257574),(227,9002880406064719110308),(228,1134996177076559996),(229,1135006066506440749),(230,1031427680103088172),(231,125906228920364),(232,8322285640),(233,824258248953348140),(234,139103590449254),(235,6752323575426029756460),(236,116558433681473),(237,1135023664531472449),(238,1099004214166470700),(239,520014597561169296016584266218486792421420),(242,1099008066819752038),(244,954816452954071081),(245,116556756164692),(246,138546787385408),(247,12953043040),(248,2089056),(249,954868685393428505),(250,604185772123488610947104571494),(251,819747496862859317),(252,1026937276158959716),(253,98966248087604),(254,8449433037409784873062),(256,3383611),(257,102763085447249917576388681),(258,1135023667216056444),(261,262472003748216236331858755650),(265,8523620437),(268,828762947690086502),(270,609131183944067401819221704768),(272,1031433178601300070),(277,819752450236145829),(278,9076870068531105128550),(279,73753182891128349166551142),(282,8560320698775345209508),(283,12953460894),(288,106115691372688),(290,1745077),(294,129203489095812),(295,120407396073604),(296,108312768168068),(298,75566940622974765004636292),(302,108314177724548),(303,9076653869361651851427),(306,156),(312,14020097521898660306997),(314,116556756058153),(315,108312969625746),(324,896319142197739652),(327,75566866754954021261688934),(344,9408663734191557648528),(346,116558434058337),(349,2072629),(350,6510272567),(351,1720444885033271358),(352,1648378493828644910),(361,69218825461722867425288276),(365,1139544861512597606),(366,55531847360565),(367,1040488),(368,6510157877),(372,64080079026581600010444884),(373,38388006945207401260097577),(375,8523423785),(377,855787295844155546),(381,9003074085041038721126),(382,7822234707510518358077),(384,1031423831812644966),(391,2072672),(392,119311307055200),(394,1134990677504917601),(398,1031430429822328876),(402,14967087200),(403,140202699579488),(404,720949),(410,119311441764448),(418,139654889734241),(420,4827797863493787298636242756108390),(431,720951),(432,529902416081260367648156778536),(452,109412279795844),(458,116555279663145),(459,12953559221),(468,4686035998007800537148),(479,38388006873147058308923428),(484,1053968221517553861),(493,73753035317191154599231620),(495,8523653161),(503,1135009372758876221),(511,843877),(515,1531274456747122707),(522,6980116567),(539,11806479192865823391789),(559,116558433886297),(605,1745049),(625,116554742792233),(640,7969961814379738636420),(645,2398355981899552628777),(669,138546787426329),(670,83571406872600),(673,53332018798633),(685,1031423831544315944),(693,125352782102624),(694,125350835822633),(695,1482905),(710,3285359),(719,609122116668419432823647404168),(724,6980116565),(815,1711498158918287420),(824,11806479192865823367209),(825,89070240825416),(836,756693807639068712),(849,6510157865),(851,954852191243370580),(852,3383607),(856,810737003167514676),(857,864780198695960640),(860,75566940623001157109244051),(865,3547457),(866,7919542297),(870,1134996176338190460),(874,83568857096216),(882,1026937274548166740),(889,52894600262762031548563522),(892,3514721),(900,10201342041),(903,14362542169),(906,14056905430107817787460),(907,999917878961954963),(909,100065759404086),(920,3383679),(927,116556152184916),(938,6980116505),(939,15301681193),(944,125350835462169),(974,75869098223371226418159803),(980,1777791),(984,9224227824150620053674),(1046,105561035808832),(1076,64877964730441),(1089,8523522073),(1134,14362091609),(1142,3449141),(1178,7919558741),(1182,97318120980524),(1184,1031427681110368419),(1197,14020097521898190503981),(1201,852023),(1214,64878099079256),(1220,7919640661),(1235,3449173),(1236,1387141674270367780),(1238,139102448779348),(1245,1711437685778645052),(1250,843817),(1254,1040472),(1256,843864),(1257,8560320698775009304709),(1262,11363757329598632009764),(1273,8523620377),(1279,105560029175872),(1303,7919640601),(1304,968391031162069145),(1318,105565330800704),(1322,4612100397975174750249),(1328,64876890890281),(1333,5704851511),(1336,6510256183),(1344,1711437685778513980),(1347,105558821044279),(1354,9076667381809868628134),(1357,106115086934070),(1358,12953501750),(1364,1711436585864364092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb413b825d004d 0x1ac0ea82db02ca 0x186c44785c301ba 0x149c294851b0182) (w 0x14a4445852300ee 0x84c18780be804f 0x14a428d8395006a 0x26a2016c5230062)) (q (w 0x7744048173025e 0x1ae01883370232 0xb0417d821b0375 0x163403582eb0a8e) (w 0x273403684650dce 0x26c07d85730362 0x6f418783351126 0x105c01881370086))) (q (q (w 0x2cc098406b8b92 0x1ac2e98265145e 0x14a428d802d0086 0x148c013808f01aa) (w 0x149c294888f0086 0xb60ef8a80804f 0x2024035c523039d 0x1ce436181bf0ce2)) (q (w 0xb2047c3370a52 0x9ac0df850b0e5e 0x174c433809b1012 0xe52016c3370062) (w 0x146c016409b926a 0x23c29385230a52 0x153c3798348805b 0x3f417585470a6e)))) (q (q (q (w 0x15cc016806b10ce 0x23c15f86310972 0x14a428d81bd0bf6 0x1d5c21485d30a46) (w 0xb60218337004e 0xb4035c52903a1 0x14a44128027057a 0x4c405b808c805b)) (q (w 0x146c07e80950362 0xb401384290a52 0x174c04d80430a46 0x26a016c043004e) (w 0xaec404408d8ba6 0x23e01685291126 0x1ac0ea805d05b5 0x172429185291126))) (q (q (w 0x2341b5808f051a 0x223c0218027005a 0x2222013c5290a4e 0x14a404380430426) (w 0xe40398788805b 0x214a01cc043139a 0xb62948027005a 0x273400e80b90f11)) (q (w 0xb60218529005a 0x7740f283090cbd 0xb401c880880bb 0xec013852910a6) (w 0x9e013852910a6 0xb611580710375 0xe603384250e2d 0x8fc05086bd086d))))) (q (q (q (q (w 0x43407f82e28077 0x1c631f804280d7 0x72039c3270085 0x236194801d88c6) (w 0x23e2e981130be5 0x203a04ac9ad1175 0x22ec15d809b8ade 0x25604a89f30262)) (q (w 0x172c35384dd07b5 0x2d44078193014a 0x11cc10540a1901e 0x18c415f83d30a6e) (w 0x1cbc39c82710c42 0x174c19b85f3010a 0xa404c40858bf6 0x26616785d30e72))) (q (q (w 0x1a9c069802903f9 0x941b68239030a 0x20ac04c86c3059e 0x21b428d80a1010a) (w 0x17ec31680270fa6 0xa40754025812a 0x20ac16780250656 0x28404a886d010a)) (q (w 0x146c31680270fa6 0x203a012c13105be 0x92013c30505fa 0x50c04a8027011e) (w 0x17dc0e986e4804b 0x176441588b707fe 0x7c4230880f145e 0x9e04680250086)))) (q (q (q (w 0x13c08480d10d4d 0x57c007801f00de 0x2222007c139059e 0x10c007882b01b6) (w 0x9c3c788b7004a 0x14740a7809a801f 0x22dc013878f001e 0x2c40a7880e801f)) (q (w 0x3c37280270f1e 0x1134444400f84ca 0x117c187802e803f 0x9e01280430f1e) (w 0x7e013801f0139 0x22da013c02501f1 0x10a42eb804712fa 0x3c00f80250086))) (q (q (w 0x1e3c31f802e803f 0x94021801f013a 0x94038401f801e 0x7c40c888888053) (w 0x176445b80250086 0x7c200fc01f1056 0xcac407882b05d2 0x2401d812712c6)) (q (w 0x1b9401488bb060e 0x94021801f0fa6 0x10a004c00f116e 0xd7c415400f807a) (w 0xc401280430196 0x1f4c444845d0012 0x9402181f109c6 0x992014c9c5003f)))))) (q (q (q (q (q (w 0xa43e9402f82fe 0xee05782648053 0x179c0d581830b3d 0xf6158804f059e) (w 0x2401e812904c9 0x203a004c0250086 0x274004827900aa 0x274400f4009804e)) (q (w 0x992012c02708be 0x2401240278176 0x14844b140098052 0x24415801f1112) (w 0x3a200fc9890013 0x24229801f00a6 0x9619682a8803f 0x2c26d817700d9))) (q (q (w 0x17241de804a8053 0x2f405586cc807b 0x24c01b830503b6 0x724132830306d6) (w 0xc0c1b58093006e 0xde15d8265060a 0x3f2023c01f061d 0x12e04e82210852)) (q (w 0x22027c00910b1 0x59c0414035806a 0x196032800880ab 0x1e7202bc5ed00ad) (w 0xb4c027406f8b92 0x23e14381068107 0x8a049c6170d71 0xc24093402385aa)))) (q (q (q (w 0x961398024812b 0x1fa04cc00b03e9 0xa1401c407f8096 0x26e30980428073) (w 0x10a050c5e70085 0x183c02140ab8bca 0x2c63088042815f 0x10a059c1390085)) (q (w 0xd4402140b586b6 0x2ee31686188087 0x99205ec62d0689 0x41413240bf8202) (w 0x16e02d82648183 0x992054c0a904c9 0x55413240a38146 0x3160a382648187))) (q (q (w 0x32e01380a90d65 0x67c04780c105e9 0x5bc0b6408f805e 0x2bc008803e8183) (w 0x2be05985b50162 0x31a058c1130da9 0x22039c0730156 0x3943e440098002)) (q (w 0x31e12280648157 0x174c15d80ef0be1 0x33c46940c7818e 0x3a2063c5d3018e) (w 0x5140d740c98192 0x33626d80190092 0x4aa067c45d111d 0x3461b5856f048a))))) (q (q (q (q (w 0x1d2069c01d1399 0x27cc0da40d581a2 0x346068885f01aa 0x346068856f0f29) (w 0x1e52047c287011d 0x7c20b808d029a 0x217c0688815061e 0x7e42b540d58c96)) (q (w 0x223a06dc07506d6 0x1f6204ec09d089a 0x214418809d0eae 0x105c2b589cd0be2) (w 0x23401b879501b6 0x234c029887700ea 0x1d6068881501aa 0x205402980cf0be5))) (q (q (w 0x17c203ac0d100ea 0x17640ad40858266 0x1c54554409d8bae 0x14941c888690b26) (w 0x1e02067c3070a9a 0x55c07440d186be 0xc2c04d87b081ab 0x37600f816a81b7)) (q (w 0x37e027856d01f1 0x1d406f80890b51 0x2022044c04f01f2 0x3e403a810b0d46) (w 0x1a8c4b1882481bf 0x38603a80f90a4e 0x37e06f80b90111 0x38406f85270109)))) (q (q (q (w 0xb743e6408580ea 0x3e404280750f86 0x224042877b0172 0x2143b080f8810b) (w 0x23412287c28113 0x216042808903e6 0x214a044c5a9009d 0xb7442940df90d2)) (q (w 0x3863c2856f100a 0x11843aa81d71499 0x1d4042805f100a 0x3e403a80e101f2) (w 0x15bc4b1809e81c3 0x3960998780813f 0x342075c45f0bdd 0x75c229801f0ade))) (q (q (w 0x22600f804f0112 0x53c0a0814f013d 0x12ec3c4409f8112 0x1d4044809f0a4a) (w 0x226070808501f2 0x27e046846101d1 0x234230824501d1 0x224000804f01f2)) (q (w 0x644429408981c2 0x21403a81bd013a 0x97c065408d81f2 0x207c05082c7016a) (w 0x17c402809700b2 0x80c42940598f0a 0x3b4027848b01d6 0x1643128729134e))))))) (q (q (q (q (q (q (w 0x218c2a6804f0916 0x1e1402f8805048a 0x22407c8075011a 0x12ec00f4059810a) (w 0x17e07c80590ade 0x1dfc3c485250129 0x33c0ec4085813e 0x2160428245009e)) (q (w 0x17c042853b0f31 0x22407c807500b2 0x1d202cc1b500e2 0x9c126405f87fe) (w 0x4c41540858152 0x2dc35840898fa6 0x9143c7408d814e 0x176407240958ade))) (q (q (w 0x27605f8236812f 0x27e009864b0fb9 0x28603a819510a5 0x1dc214821d0829) (w 0x28440f815b02be 0x28602c80c70f92 0x22ea05ac14b00b1 0x192c09f80b50976)) (q (w 0x16406380a1013e 0xc3c0f6405f80be 0x17e02c80c700be 0x27e02c89f30291) (w 0x16404f864b0629 0x31c0f6405f80be 0x17c04fc30f00b2 0x1d41ef805880bf)))) (q (q (q (w 0x6e4397405f80be 0x1d4184895b02fa 0x16202fc05f00b2 0x3bc16f40a193e6) (w 0x16202fc05f00b2 0x17c04a80b58426 0x19406f40a18142 0x1642e98075082e)) (q (w 0x2fc05c804e817f 0x21c02c814900be 0x273402c405f8142 0x222202fc05f003a) (w 0x203a050c07505ba 0x2d407180a1012a 0x2fe06981488143 0x31e25d808700b2))) (q (q (w 0x21c2b788830291 0x1b140a440cb80b2 0x24f40488153019f 0x20143e485d300be) (w 0x32c0638065010e 0x224a02fc059013e 0xf7c02f406580c2 0x13a02fc05900ea)) (q (w 0x17c0638091810e 0x17a04fc0b500bf 0x1e22050c4bb0142 0x1dfc02f807505ba) (w 0x1d604f80950142 0x16403a89f300bd 0x904040807a80b3 0x17e03b80c50186))))) (q (q (q (q (w 0x172419a806f051d 0x162037c0590062 0x9140644075839e 0xfc14780fc80f7) (w 0x2c007803d015e 0x16405980310b92 0x25629489628103 0x77401e802d00d9)) (q (w 0x17240058121001e 0xb602c80b30062 0x27e03d84bb0efd 0xb4402881ad0159) (w 0xc407889d30326 0x2543bd405180b2 0x2e43c0878900a2 0x92028c09f00f6))) (q (q (w 0x6943c1832d000e 0x204036826904f6 0x2cc03a800b001e 0x5243c28781012e) (w 0x14405c80590062 0x1e62003c09f00f6 0x1ec00388190172 0x1dc165807e800f)) (q (w 0x7ec0da402580b2 0x3f4053822e80a3 0x1ee02c85c90242 0x112c40485290275) (w 0x13401287c31022 0x6d404380590b92 0x2022028c00700a2 0x34040c7c305de)))) (q (q (q (w 0x714046400d900a 0x3402c800b001e 0x1e003805101aa 0x162006c5c900b1) (w 0x64c02c40518b96 0x2560908058811b 0x16204bc11900b1 0x67402c409f89ee)) (q (w 0x2b60c180588143 0x16205ac4fd00b1 0xc7402c40c393a6 0x31e4a08058818b) (w 0x162064c3c900b1 0x156c02c40cb87b6 0x356117805881a3 0x16206fc1e500b1))) (q (q (w 0x2c02c40e1839a 0xc601880588017 0x162011c02300b1 0x8d402c40998132) (w 0x3ae0db805881cb 0x162041c08300b1 0x35c02c40ed8602 0x3be088805881af)) (q (w 0x16203fc07f00b1 0x12402c40198032 0x3c60ee80588093 0x162025c04b00b1) (w 0xf402c40298052 0x17602e8058807b 0x1a02cc0cd00b1 0xb1c03f4007848a)))))) (q (q (q (q (q (w 0x185c06b407f80ee 0x8422e8086819b 0x1c14689cd0e36 0x3d6170800681af) (w 0x35e06b8315010d 0x94207bc8dd1399 0x12404f8019014e 0xc4006809501e2)) (q (w 0x22c02e40fb8016 0x17618485fb001a 0x5a43e3806f0fa9 0x14a41288063015a) (w 0x27c05b80a708ba 0x27342a38021089a 0x1cc439489bb05be 0x23b424186a90402))) (q (q (w 0x5cc4ee83bf0d3a 0x9ac07d830900ba 0x14c1468031001a 0x35c0038a9b0016) (w 0x21c07a889280bb 0x12ec02ec0bf00ba 0x1be38485f280c7 0x22e003805380a6)) (q (w 0x22e045806301f1 0x1744f9864b0291 0x22a02ec05d061e 0x32202ec05d00e2) (w 0x1a407240398072 0xe407e40698132 0x1dc0068031013e 0x9429e877a8073)))) (q (q (q (w 0x17400680d30292 0x17600780ea804b 0x1c012805301f1 0x352012c02500e2) (w 0x3da00bc0df002e 0x18c0438025009a 0xc940bc404d817a 0x36420480190872)) (q (w 0x1dc006807b01e2 0x18c02680250622 0x14e0258024809b 0x440cb81a10051) (w 0x2dc280806701ca 0x28c406c84090872 0x14c03b8025001a 0x460058031007a))) (q (q (w 0x1c14687a901ee 0xfc2c180168053 0xc4005801101fa 0xc440298077001a) (w 0x1c1468029004a 0x2c01e8068802f 0x132014c00d0062 0xa3a00bc063002e)) (q (w 0x3bc016404d8512 0x93a016c017001a 0x102c04980cd016e 0xb407c4053801a) (w 0x13407e402d802e 0xfc00680c3045a 0x14c014404d8062 0xc4007800b009a))))) (q (q (q (q (w 0xa3404d80b3004a 0x29c1454029800e 0x3f4204828f0182 0xf401f806d015e) (w 0x34018800f0016 0xa3401480b3004a 0xa60168017000e 0x12402c80390711)) (q (w 0x3c40e2803f015e 0x3c005803d012a 0x5c059800d0062 0x11a4008400d8052) (w 0x2c01f80fd004a 0xa340598031001e 0x5c014800d000e 0x202422e80e8800f))) (q (q (w 0x1c01280b90576 0x1ac2003c007061e 0x3634486730336 0x3e00385d30569) (w 0x1c40784530081 0x5e03287dc8023 0xb8444440259176 0x4600380110426)) (q (w 0x84c00383970105 0x13a008c011001e 0x4600380110426 0x262409e80070e7d) (w 0x440da4029827a 0xb600f818e8023 0x13c229835f02b1 0x3b41284039800e)))) (q (q (q (w 0x1c01180a5035a 0x474018808d016a 0xa4008803900a2 0x1c538804e8047) (w 0x150c41240298022 0x4402780290f8a 0x32a008c023000e 0x8e00c808f0b4e)) (q (w 0xd2014c011010d 0x29ac4044037806e 0xe6003880f1002 0xd2017c02f01c1) (w 0xbc416803d87de 0xbe003804f027a 0xbc01580370331 0x3e40038029009e))) (q (q (w 0xdc05540298022 0x1c01880228057 0xbe13a87d28047 0x8201fc0450f99) (w 0x7dc01f832900c2 0x1c01c802f002e 0x1843e440178052 0x13c040803710a6)) (q (w 0x5e0148007002e 0x5e00b801101f1 0x5a010c0070121 0xc1c01a402980ea) (w 0x21c0148a87005f 0x8600880070042 0x207c017800b012d 0x1c0188021153a)))))))) (q (q (q (q (q (w 0x15bc1024021802e 0x440038021010e 0xc3c00880f9002e 0x3c04340118022) (w 0x5e067804e801f 0x3e00385d3001e 0x1740b54021836a 0x840078011003e)) (q (w 0x3e00780f9000e 0x440098a610f85 0x2024003880f001e 0x7a404440218ba6) (w 0xa8c00380050053 0xa2002c0790022 0xa600882a3000e 0x4c02b803b0019))) (q (q (w 0x1f4035400d859a 0x101c006832b0482 0x1be408782190066 0x3641008731134e) (w 0x1c8c394872d04da 0x2a040b1874106c2 0x114c24583a914aa 0xdac07180070052)) (q (w 0x174c00882cd0026 0x3c00283090bf6 0x4c00380250042 0x21c010800f0022) (w 0x28c3584005836a 0xbc005803b0046 0x1c40c8805007a 0x12c00280070056)))) (q (q (q (w 0x3e2005c011001e 0x12c003800501ba 0x160058011001e 0xdec0e0809d05e5) (w 0x95405d8347152a 0x2a40138085049e 0xe5c062805f018e 0x9e40288077058a)) (q (w 0x36028807e8017 0x44003800b002d 0x142b785d3000a 0x3cc06d80028017) (w 0x2140f7805501a2 0x31c1bd80a10152 0xe5c02f8043038e 0xe0288007058a))) (q (q (w 0x5ac00081331311 0x2c0018007009e 0x3e40088005001a 0x6002856f0016) (w 0xaec00040038c96 0x40238003100a 0x240734003800e 0xc3c0038001024a)) (q (w 0x600180010ade 0x12ec00085db00dd 0x42ed898903d6 0x1e3a001c087036a) (w 0x1c3c039801d0162 0x2fa002c001002a 0x142f940078006 0x42ea806e800b))))) (q (q (q (w 0x175400380048013 0x12ec002c0010012 0x1c001804e800f 0x2e016830e8013) (w 0x6a006c03b0009 0x185c30a818700b6 0xd40cf808f05ee 0x3e0038019007a)) (q (w 0xc00089ff0011 0x2601b80f88003 0x1ac2008c03501f1 0x7c07c800d001e) (w 0x2400380950002 0x260038001003e 0x240e580070021 0x2c0038001003e))) (q (w 0x12000c0070006 0x12000c0010146 0x10ade 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h74 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1105,Z2064,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z340 7),Z4101,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1274 121),Z2325,Z3443⟩,⟨Z628,Z1509,Z2593,Z3780⟩,⟨Z892,(R u37 (R u1 Z1672 1) 37),Z2850,Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1139 7),(R (R Z2141 u10 10) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4119,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1336,Z2372,Z3566⟩,⟨(R u7 Z720 7),Z1540,(R u60 Z2655 60),Z3868⟩,⟨Z914,(R Z1761 u100 100),(R u57 Z2927 57),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,Z1196,Z2223,(R u128 Z3293 128)⟩,⟨⟨(R u74 Z486 74),Z4141,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1392,Z2414,Z3618⟩,⟨(R Z779 u14 14),Z1569,(R u101 Z2736 101),Z3899⟩,⟨Z974,(R u101 Z1896 101),(R u121 Z2945 121),Z3980⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4074,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1226 120),(R u60 Z2242 60),Z3335⟩,⟨Z541,Z1469,(R u121 Z2529 121),Z3713⟩,⟨(R u1 Z823 1),Z1597,(R u120 Z2792 120),Z3920⟩,⟨Z1022,(R u101 Z1940 101),(R u57 Z3013 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4022 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1112,(R u121 Z2093 121),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z361 71),(R Z4105 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1280 121),Z2335,Z3485⟩,⟨(R Z651 u69 69),Z1518,Z2618,Z3810⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),(R u128 (R u120 Z2900 120) 128),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4040,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u71 Z1158 71),Z2170,(R u128 Z3199 128)⟩,⟨⟨(R u74 Z472 74),Z4123,(R u74 Z472 74),(R u74 Z472 74)⟩,(R Z1363 u28 28),Z2376,Z3572⟩,⟨(R u71 Z736 71),Z1546,(R u60 Z2667 60),Z3876⟩,⟨Z940,Z1819,(R u121 Z2932 121),(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z161,Z4059,Z161,Z161⟩,Z1210,Z2228,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u74 Z491 74),Z4147,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1423,Z2436,Z3633⟩,⟨Z788,Z1581,Z2758,Z3903⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),(R u121 Z2980 121),Z3984⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4080 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,Z2253,Z3384⟩,⟨(R (R Z570 u10 10) u28 28),Z1487,Z2542,Z3746⟩,⟨(R u65 Z845 65),Z1605,Z2796,Z3926⟩,⟨Z1041,(R u37 (R u7 Z1973 7) 37),(R u121 Z3039 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1123,(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z368 71),(R Z4109 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2356,Z3508⟩,⟨Z687,Z1531,Z2642,Z3823⟩,⟨Z904,Z1726,(R u57 Z2919 57),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),Z2201,(R Z3233 u64 64)⟩,⟨⟨(R u74 Z478 74),Z4131,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1373,Z2382,Z3589⟩,⟨(R u71 Z748 71),Z1556,(R u120 Z2680 120),Z3880⟩,⟨Z950,(R u37 Z1879 37),(R u121 Z2937 121),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4066,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u120 Z1217 120),Z2234,Z3317⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,Z1431,(R Z2461 u64 64),Z3663⟩,⟨Z796,Z1586,(R Z2776 u56 56),Z3908⟩,⟨Z999,(R u37 Z1911 37),Z2999,Z3989⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4088,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1245 57),Z2276,Z3424⟩,⟨Z578,Z1496,(R Z2562 u58 58),Z3755⟩,⟨Z859,(R (R Z1631 u28 28) u64 64),Z2804,Z3930⟩,⟨Z1056,(R u101 (R u71 Z1999 71) 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,Z2118,Z3155⟩,⟨⟨(R Z410 u10 10),Z4115,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1319,Z2366,Z3548⟩,⟨(R u7 Z710 7),Z1535,Z2646,Z3835⟩,⟨Z908,Z1755,(R u57 Z2923 57),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4050,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,Z2219,(R u128 Z3240 128)⟩,⟨⟨(R u74 Z482 74),Z4135,(R u74 Z482 74),(R u74 Z482 74)⟩,Z1388,Z2394,Z3613⟩,⟨Z765,Z1562,(R u37 Z2706 37),Z3886⟩,⟨Z961,(R u101 Z1890 101),(R u121 Z2941 121),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z290,Z4070,Z290,Z290⟩,Z1222,Z2238,Z3322⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,(R Z1445 u124 124),(R u121 Z2516 121),Z3690⟩,⟨Z801,Z1591,Z2786,Z3914⟩,⟨Z1018,(R u101 Z1936 101),(R u60 (R u57 Z3003 57) 60),Z3993⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4092,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1265 121),(R u101 Z2310 101),Z3433⟩,⟨(R u74 Z586 74),Z1501,Z2589,Z3762⟩,⟨Z879,(R u128 Z1647 128),(R u120 Z2833 120),(R Z3939 u14 14)⟩,⟨(R Z1075 u69 69),Z2052,Z3105,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4018,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1107,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z342 7),Z4102,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1276 121),Z2329,Z3469⟩,⟨Z631,Z1511,Z2594,Z3784⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),(R u128 (R u120 Z2887 120) 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),(R (R Z2143 u10 10) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R u74 Z467 74),Z4120,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1341,Z2373,Z3568⟩,⟨(R u7 Z722 7),Z1542,(R u60 Z2656 60),Z3873⟩,⟨Z915,Z1787,(R (R u57 Z2929 57) u58 58),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z155,Z4056,Z155,Z155⟩,Z1199,Z2224,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u74 Z487 74),Z4142,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1393,Z2415,Z3619⟩,⟨(R Z780 u14 14),Z1572,(R u101 Z2740 101),Z3900⟩,⟨Z977,(R u101 Z1898 101),(R u121 Z2977 121),Z3981⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4077,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u120 Z1227 120),(R u60 Z2243 60),Z3337⟩,⟨Z546,Z1470,(R u121 Z2532 121),Z3715⟩,⟨Z833,Z1598,(R u120 Z2793 120),Z3922⟩,⟨Z1023,Z1957,(R u121 Z3036 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1113,(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z365 71),(R Z4106 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1282,Z2341,Z3501⟩,⟨(R u74 Z679 74),Z1527,Z2626,Z3818⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),(R u128 (R u120 Z2902 120) 128),Z3949⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4041,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u71 Z1161 71),Z2177,Z3209⟩,⟨⟨(R u74 Z473 74),Z4128,(R u74 Z473 74),(R u74 Z473 74)⟩,(R Z1364 u28 28),Z2378,Z3574⟩,⟨(R u71 Z739 71),Z1553,(R Z2670 u56 56),Z3877⟩,⟨Z945,Z1830,(R u121 Z2934 121),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z179,Z4060,Z179,Z179⟩,(R u120 Z1212 120),(R u60 Z2229 60),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,Z1425,(R Z2456 u64 64),Z3635⟩,⟨Z790,Z1582,Z2762,Z3904⟩,⟨(R Z991 u28 28),Z1905,(R u121 Z2981 121),Z3986⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4083,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1239 57),Z2256,Z3386⟩,⟨(R Z571 u28 28),Z1489,Z2553,Z3750⟩,⟨(R u65 Z849 65),Z1606,Z2797,Z3927⟩,⟨Z1050,(R u37 (R u7 Z1974 7) 37),(R u121 Z3040 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1124,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨Z386,(R Z4112 u100 100),Z386,Z386⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2359,Z3509⟩,⟨(R u74 Z691 74),Z1532,Z2643,Z3825⟩,⟨Z905,Z1727,(R u57 Z2920 57),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),Z2211,(R Z3234 u64 64)⟩,⟨⟨(R u74 Z479 74),Z4132,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1378,Z2385,Z3591⟩,⟨(R u71 Z751 71),Z1557,(R u120 Z2686 120),Z3881⟩,⟨Z952,(R u37 Z1880 37),(R u121 Z2938 121),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z285,(R Z4067 u100 100),Z285,Z285⟩,Z1219,(R u60 Z2235 60),Z3318⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,Z1432,(R u128 Z2464 128),Z3665⟩,⟨Z797,Z1588,(R u120 Z2780 120),Z3910⟩,⟨Z1000,(R u37 Z1913 37),(R u60 (R u57 Z3000 57) 60),Z3990⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4089,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3425⟩,⟨Z579,Z1497,(R Z2563 u58 58),Z3756⟩,⟨Z864,(R (R Z1632 u28 28) u64 64),Z2806,Z3936⟩,⟨Z1058,(R u101 (R u71 Z2000 71) 101),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4033,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1129,Z2128,Z3158⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4116,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u74 Z1330 74),Z2368,Z3550⟩,⟨(R u7 Z713 7),Z1536,Z2647,Z3854⟩,⟨Z909,Z1757,(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,Z2220,(R u128 Z3247 128)⟩,⟨⟨(R u74 Z483 74),Z4138,(R u74 Z483 74),(R u74 Z483 74)⟩,Z1389,Z2404,Z3614⟩,⟨Z775,Z1563,(R u37 Z2710 37),Z3896⟩,⟨Z964,(R u101 Z1891 101),(R u121 Z2942 121),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z293,Z4071,Z293,Z293⟩,(R u120 Z1223 120),(R u60 Z2239 60),Z3324⟩,⟨⟨Z535,Z4167,Z535,Z535⟩,(R Z1446 u124 124),(R u121 Z2519 121),Z3708⟩,⟨Z802,Z1592,Z2788,(R Z3915 u100 100)⟩,⟨Z1019,(R u101 Z1937 101),(R u57 Z3010 57),Z3994⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4093,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1268 121),(R u101 Z2311 101),Z3434⟩,⟨Z597,Z1502,Z2590,Z3763⟩,⟨Z881,Z1653,(R u120 Z2837 120),Z3940⟩,⟨Z1076,(R u120 Z2053 120),(R u57 Z3106 57),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1108,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z343 7),(R Z4103 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1277 121),Z2330,Z3472⟩,⟨Z635,Z1513,Z2601,Z3795⟩,⟨Z895,(R u37 (R u1 Z1678 1) 37),(R u128 (R u120 Z2896 120) 128),Z3945⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4038 u100 100),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u7 Z1148 7),(R u74 Z2158 74),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u74 Z469 74),Z4121,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1352,Z2374,Z3569⟩,⟨(R u7 Z723 7),Z1543,(R u60 Z2661 60),Z3874⟩,⟨Z917,(R Z1813 u100 100),(R u121 Z2930 121),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,(R Z1205 u56 56),(R u60 Z2226 60),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u74 Z488 74),Z4145,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1421,Z2432,Z3620⟩,⟨Z785,Z1579,Z2748,Z3901⟩,⟨Z980,(R u101 Z1899 101),(R u121 Z2978 121),Z3982⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4078,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u120 Z1228 120),Z2245,Z3339⟩,⟨Z553,Z1472,Z2537,Z3716⟩,⟨(R u65 Z840 65),Z1603,(R u120 Z2794 120),Z3924⟩,⟨Z1025,(R u37 (R u7 Z1962 7) 37),(R u121 Z3037 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1114,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z366 71),(R Z4107 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1288,Z2346,Z3505⟩,⟨Z682,Z1528,Z2639,Z3820⟩,⟨Z902,(R u101 (R u65 Z1704 65) 101),(R u128 (R u120 Z2905 120) 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1163 71),Z2191,Z3211⟩,⟨⟨(R u74 Z476 74),Z4129,(R u74 Z476 74),(R u74 Z476 74)⟩,(R Z1365 u28 28),Z2380,Z3575⟩,⟨(R u71 Z742 71),Z1554,(R u120 Z2674 120),Z3878⟩,⟨Z947,Z1834,(R u121 Z2935 121),(R (R Z3968 u14 14) u100 100)⟩⟩,⟨⟨⟨Z181,Z4063,Z181,Z181⟩,Z1213,(R u60 Z2231 60),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z494,Z4151,Z494,Z494⟩,Z1426,(R Z2458 u64 64),Z3645⟩,⟨Z791,Z1584,Z2771,Z3905⟩,⟨(R Z992 u28 28),(R u37 Z1906 37),(R u121 Z2982 121),(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4085,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1242 57),Z2262,Z3403⟩,⟨(R (R Z572 u10 10) u28 28),Z1494,Z2554,Z3752⟩,⟨(R u65 Z851 65),(R (R Z1628 u28 28) u64 64),Z2798,Z3928⟩,⟨Z1051,(R u101 (R u71 Z1988 71) 101),(R u121 Z3041 121),(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,Z2112,(R u121 Z3149 121)⟩,⟨⟨Z387,(R Z4113 u100 100),Z387,Z387⟩,(R (R Z1313 u10 10) u58 58),Z2361,Z3512⟩,⟨(R u74 Z696 74),Z1533,Z2644,Z3830⟩,⟨Z906,Z1732,(R u57 Z2921 57),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),Z2217,(R Z3235 u64 64)⟩,⟨⟨(R u74 Z480 74),Z4133,(R u74 Z480 74),(R u74 Z480 74)⟩,Z1384,Z2388,Z3609⟩,⟨Z758,Z1558,Z2700,Z3882⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,Z1220,Z2236,Z3319⟩,⟨⟨Z523,Z4157,Z523,Z523⟩,Z1434,Z2483,Z3666⟩,⟨Z798,Z1589,(R u120 Z2781 120),Z3912⟩,⟨Z1001,(R u101 Z1933 101),(R u60 (R u57 Z3001 57) 60),Z3991⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4090,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1250 57),(R u37 Z2291 37),Z3427⟩,⟨Z581,Z1498,(R Z2565 u58 58),Z3759⟩,⟨Z875,(R u128 Z1636 128),(R Z2829 u56 56),Z3937⟩,⟨(R Z1072 u69 69),(R Z2034 u56 56),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1135 7),(R Z2138 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4117,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u74 Z1331 74),Z2370,Z3563⟩,⟨(R u7 Z714 7),Z1537,(R u60 Z2649 60),Z3861⟩,⟨Z910,Z1758,(R u57 Z2925 57),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4053 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1187,Z2221,Z3263⟩,⟨⟨(R u74 Z484 74),Z4139,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1390,Z2408,Z3615⟩,⟨Z776,Z1566,(R u37 Z2716 37),(R Z3897 u14 14)⟩,⟨Z970,(R u101 Z1892 101),(R u121 Z2943 121),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1224 120),(R u60 Z2240 60),Z3331⟩,⟨Z538,Z1447,(R u121 Z2523 121),Z3710⟩,⟨Z803,Z1594,(R u120 Z2790 120),(R Z3916 u100 100)⟩,⟨Z1020,(R u101 Z1938 101),(R u57 Z3011 57),Z3997⟩⟩,⟨⟨⟨Z334,Z4094,Z334,Z334⟩,(R u121 Z1270 121),(R u101 Z2313 101),Z3437⟩,⟨Z599,Z1504,Z2591,Z3776⟩,⟨Z882,Z1659,(R u120 Z2839 120),Z3941⟩,⟨Z1080,(R u120 Z2057 120),(R u57 Z3110 57),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4021,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1109,(R u57 Z2074 57),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z344 7),(R Z4104 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1279 121),Z2332,Z3473⟩,⟨(R Z647 u69 69),Z1515,Z2607,Z3801⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),(R u128 (R u120 Z2899 120) 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),Z2164,(R u128 Z3186 128)⟩,⟨⟨(R u74 Z470 74),Z4122,(R u74 Z470 74),(R u74 Z470 74)⟩,(R Z1362 u28 28),Z2375,Z3570⟩,⟨(R u7 Z725 7),Z1545,(R u60 Z2662 60),Z3875⟩,⟨Z926,(R Z1814 u100 100),(R u121 Z2931 121),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z159,Z4058,Z159,Z159⟩,Z1209,Z2227,(R u128 Z3300 128)⟩,⟨⟨(R u74 Z490 74),Z4146,(R u74 Z490 74),(R u74 Z490 74)⟩,Z1422,Z2435,Z3632⟩,⟨Z787,Z1580,Z2753,Z3902⟩,⟨Z986,(R u101 Z1901 101),(R u121 Z2979 121),Z3983⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4079 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1229,Z2250,Z3382⟩,⟨(R (R Z569 u10 10) u28 28),Z1475,Z2541,Z3729⟩,⟨(R u65 Z843 65),Z1604,(R u120 Z2795 120),Z3925⟩,⟨Z1032,(R u37 (R u7 Z1971 7) 37),(R u121 Z3038 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1121,(R u121 Z2102 121),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z367 71),(R Z4108 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1310 u28 28) u58 58),(R Z2351 u14 14),Z3506⟩,⟨(R u74 Z685 74),Z1529,Z2641,Z3822⟩,⟨Z903,Z1712,(R u120 Z2908 120),Z3951⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u71 Z1167 71),Z2193,(R Z3232 u64 64)⟩,⟨⟨(R u74 Z477 74),Z4130,(R u74 Z477 74),(R u74 Z477 74)⟩,(R Z1366 u28 28),Z2381,Z3579⟩,⟨(R u71 Z745 71),Z1555,Z2677,Z3879⟩,⟨Z948,(R u37 Z1873 37),(R u121 Z2936 121),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R u120 Z1215 120),(R u60 Z2233 60),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z515,Z4152,Z515,Z515⟩,Z1428,(R Z2460 u64 64),Z3661⟩,⟨Z795,Z1585,Z2773,Z3906⟩,⟨Z997,(R u37 Z1910 37),(R Z2998 u124 124),Z3988⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4086,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1244 57),(R (R Z2270 u100 100) u124 124),Z3422⟩,⟨(R u74 Z574 74),Z1495,Z2557,Z3754⟩,⟨(R u65 Z856 65),(R (R Z1629 u28 28) u64 64),Z2799,Z3929⟩,⟨Z1054,(R u101 (R u71 Z1997 71) 101),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1127,Z2117,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z398 1),Z4114,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2365,Z3547⟩,⟨Z702,Z1534,Z2645,Z3833⟩,⟨Z907,Z1735,(R u57 Z2922 57),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),Z2218,(R Z3236 u64 64)⟩,⟨⟨(R u74 Z481 74),Z4134,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1385,Z2392,Z3610⟩,⟨Z764,Z1560,(R u37 Z2703 37),Z3883⟩,⟨Z958,(R u101 Z1889 101),(R u121 Z2940 121),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z288,Z4069,Z288,Z288⟩,(R u120 Z1221 120),(R u60 Z2237 60),Z3321⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,Z1437,(R u57 Z2490 57),Z3689⟩,⟨Z799,Z1590,(R u120 Z2783 120),Z3913⟩,⟨Z1017,(R u101 Z1934 101),(R u60 (R u57 Z3002 57) 60),Z3992⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4091,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1251 57),(R u101 Z2304 101),Z3432⟩,⟨(R u74 Z583 74),Z1500,Z2588,Z3760⟩,⟨Z877,(R u128 Z1641 128),(R Z2831 u56 56),Z3938⟩,⟨(R Z1073 u69 69),(R u120 Z2051 120),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4035,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u7 Z1137 7),(R (R Z2140 u10 10) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4118,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u74 Z1334 74),Z2371,Z3564⟩,⟨(R u7 Z716 7),Z1538,Z2651,Z3866⟩,⟨Z911,(R Z1760 u100 100),(R u57 Z2926 57),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,Z2222,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u74 Z485 74),Z4140,(R u74 Z485 74),(R u74 Z485 74)⟩,Z1391,Z2409,Z3616⟩,⟨Z777,Z1568,Z2722,(R Z3898 u14 14)⟩,⟨Z971,(R u101 Z1895 101),(R u121 Z2944 121),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4073,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1225,Z2241,Z3333⟩,⟨Z540,Z1455,(R u121 Z2525 121),Z3712⟩,⟨Z809,Z1595,(R u120 Z2791 120),Z3919⟩,⟨Z1021,(R u101 Z1939 101),(R u57 Z3012 57),Z3998⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4100,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3439⟩,⟨(R (R Z621 u5 5) u14 14),Z1507,Z2592,Z3778⟩,⟨Z891,(R u37 (R u1 Z1666 1) 37),Z2843,Z3942⟩,⟨Z1103,(R Z2059 u100 100),(R u57 Z3111 57),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
