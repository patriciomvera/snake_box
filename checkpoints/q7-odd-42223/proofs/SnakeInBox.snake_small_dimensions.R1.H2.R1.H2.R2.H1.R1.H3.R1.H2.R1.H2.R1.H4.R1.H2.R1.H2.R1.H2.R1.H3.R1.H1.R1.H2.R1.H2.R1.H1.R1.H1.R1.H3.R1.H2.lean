import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13087719478) (lf 286725) (lf 286725)) (lf 1062946280693907596) (lf 119311307415701) (lf 1157564758855778496)) (node (node (lf 5436219409) (lf 15301640264) (lf 5436219409) (lf 5436219409)) (lf 1499289) (lf 69825498701911) (lf 3309873)) (node (lf 120409073868947) (lf 106115691405487) (lf 1925227) (lf 3285391)) (node (lf 12013854883) (lf 12175328519692063703106) (lf 1153054011731837104) (lf 10201137176))) (node (node (node (lf 1105927) (lf 13893058618) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 9076770979996205891734) (lf 3547567)) (node (node (lf 15944596496403) (lf 16107044943) (lf 15944596496403) (lf 15944596496403)) (lf 1414163272302936090) (lf 9371954918371161129118) (lf 3506497)) (node (lf 8117414157133615939724) (lf 1441187619047702560) (lf 62129722662957) (lf 3187075)) (node (lf 127005338427555) (lf 5167947789) (lf 827477) (lf 105563585773596))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783085) (lf 6376087579) (lf 3227927)) (node (node (lf 30238247673875) (lf 123159664394326) (lf 30238247673875) (lf 30238247673875)) (lf 68723570860077) (lf 15839568068) (lf 3244363)) (node (lf 14966579351) (lf 581699) (lf 1067481769849749676) (lf 11275395112)) (node (lf 10920940892388331913224) (lf 1827023) (lf 140754200477912) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 15302418532) (lf 1302673) (lf 1302673)) (lf 12550824099) (lf 53332555767837) (lf 3359011)) (node (node (lf 1261025489527685140) (lf 15301836900) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1564735) (lf 1108016365720617126) (lf 3408225)) (node (lf 53330676293649) (lf 56630687899719) (lf 140203907735727) (lf 15301927012)) (node (lf 1053937981860438178) (lf 1080978823360118928) (lf 9445881521099734106302) (lf 102266124582956)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 972894631594852500) (lf 3195139)) (node (node (lf 14027071633) (lf 1015880) (lf 14027071633) (lf 14027071633)) (lf 1581209) (lf 69825364418591) (lf 3473719)) (node (lf 1286173) (lf 105015911309471) (lf 1630363545496281130) (lf 3441009)) (node (lf 55528357437477) (lf 1925325) (lf 2056439) (lf 117657945423896))) (node (node (node (lf 581639) (lf 125356808634426) (lf 581639) (lf 581639)) (lf 62125695688745) (lf 136903762043093) (lf 3162383)) (node (node (lf 46730922074117) (lf 1015887) (lf 46730922074117) (lf 46730922074117)) (lf 138001394393243) (lf 1585320401457348688) (lf 3195205)) (node (lf 6375612447) (lf 12953575613) (lf 59930162339885) (lf 3416479)) (node (lf 8486322024707362447494) (lf 14832738501) (lf 16712130743) (lf 116558702215196))) (node (node (node (lf 24740152582149) (lf 131954281152576) (lf 24740152582149) (lf 24740152582149)) (lf 106114751766673) (lf 14967070931) (lf 3408153)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 68723839311901) (lf 15839568068) (lf 3391829)) (node (lf 35736342749213) (lf 1613893) (lf 62129856929839) (lf 12885426183)) (node (lf 32438613270563) (lf 62127843418185) (lf 16846250171) (lf 11274936360))) (node (node (node (lf 1433735) (lf 16107724912) (lf 1433735) (lf 1433735)) (lf 12685041813) (lf 68725718491165) (lf 3408169)) (node (node (lf 88520954929301) (lf 15436054630) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956091) (lf 66527500755017) (lf 3514795)) (node (lf 123708011454623) (lf 963883583311200390) (lf 9372022478413690945710) (lf 16643981319)) (node (lf 26941055131685) (lf 14698602707) (lf 9408965512754617893054) (lf 116559775957036)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 52232641372183) (lf 3293443)) (node (node (lf 1812111379) (lf 14362001487) (lf 1812111379) (lf 1812111379)) (lf 2039961) (lf 123710025195735) (lf 3391803)) (node (lf 33537319477269) (lf 140200551833775) (lf 16846282987) (lf 3539313)) (node (lf 30239321546787) (lf 1925315) (lf 2056371) (lf 131951596797976))) (node (node (node (lf 1630343) (lf 12483264570) (lf 1630343) (lf 1630343)) (lf 62125695672361) (lf 136904298930389) (lf 3293455)) (node (node (lf 10537312403) (lf 117661971955796) (lf 10537312403) (lf 10537312403)) (lf 9224227824150619963546) (lf 141302345490653) (lf 3342663)) (node (lf 6375596055) (lf 12953559217) (lf 132507057873125) (lf 3359103)) (node (lf 26940786663433) (lf 14832738445) (lf 16577781975) (lf 126454307012636))) (node (node (node (lf 9887797112474236461060) (lf 589891) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7084346957107568115856) (lf 16846119067) (lf 3522841)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557187741) (lf 1612349146718330950) (lf 3539287)) (node (lf 35736342732825) (lf 97926681115943860034904130) (lf 69826438324327) (lf 589831)) (node (lf 10994736881380318601250) (lf 53331750363153) (lf 2089087) (lf 123156577386536))) (node (node (node (lf 927837191354318982) (lf 1597564) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 121510733455517) (lf 3522857)) (node (node (lf 32437539397651) (lf 139654083887216) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956079) (lf 62129454227497) (lf 3424615)) (node (lf 123708011454609) (lf 12101532530700077023300) (lf 13577312605488510992432) (lf 17046757502)) (node (lf 59926403915789) (lf 51132995510293) (lf 141304358904033) (lf 126455380754476)))) (node (node (node (node (lf 2483134469) (lf 139650191573046) (lf 2483134469) (lf 2483134469)) (lf 12819226791) (lf 1540282755446259734) (lf 3391749)) (node (node (lf 10403111059) (lf 15301640271) (lf 10403111059) (lf 10403111059)) (lf 1116998272919339160) (lf 140202833862815) (lf 3375425)) (node (lf 85837127663781805736230924) (lf 9371806279240076607646) (lf 68727060930667) (lf 3449251)) (node (lf 56628540153895) (lf 5436448837) (lf 991333) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 12885491776) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 1117015867454570648) (lf 3522835)) (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 35738222026797) (lf 9445746397716005126304) (lf 3457353)) (node (lf 10671579287) (lf 12953460897) (lf 132507057823917) (lf 3506559)) (node (lf 10920688686960707141640) (lf 778319) (lf 25233924200) (lf 139648446742556))) (node (node (node (lf 112161730035853) (lf 14362001475) (lf 112161730035853) (lf 112161730035853)) (lf 1466515) (lf 68725987057755) (lf 3326235)) (node (node (lf 18143619768329) (lf 139653010145376) (lf 18143619768329) (lf 18143619768329)) (lf 12953559213) (lf 135255904018630) (lf 3277151)) (node (lf 53330676293661) (lf 125908377247941) (lf 132507192090855) (lf 14362402902)) (node (lf 129205167038635) (lf 101553901350691461298487312) (lf 210015244501054) (lf 136350717116456))) (node (node (node (lf 2214731785) (lf 1695816) (lf 2214731785) (lf 2214731785)) (lf 1396149973036613654) (lf 1008927827197264028) (lf 3326251)) (node (lf 120407194837147) (lf 69823216705591) (lf 66528037642281) (lf 3228009)) (node (lf 2885984291) (lf 12101532530700077006856) (lf 132507192107217) (lf 100065759117336)) (node (lf 90673421238059478307602444) (lf 121510330785989) (lf 141303956250817) (lf 139649520484396))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214403126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1062952877763674252) (lf 121510330671253) (lf 1157564758318907584)) (node (node (lf 82209907429036952849055752) (lf 15435874376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2039991) (lf 53332690001951) (lf 3359031)) (node (lf 981871590655615122) (lf 106115691405471) (lf 7449976939) (lf 3309935)) (node (lf 97867944738979) (lf 1695949) (lf 9445818464107209818288) (lf 10201194520))) (node (node (node (lf 73735) (lf 116560715481146) (lf 73735) (lf 73735)) (lf 26941189365801) (lf 9076798002144061472918) (lf 3383707)) (node (node (lf 46730922074131) (lf 16107823216) (lf 46730922074131) (lf 46730922074131)) (lf 1414164371814563866) (lf 9371950412022486253726) (lf 3522881)) (node (lf 8117414157133615890572) (lf 11806208975238779502624) (lf 68727060930637) (lf 3219847)) (node (lf 127005875298467) (lf 14027432133) (lf 17114800375) (lf 13087506460))) (node (node (node (lf 92369178402950) (lf 123158187999296) (lf 92369178402950) (lf 92369178402950)) (lf 132503030849705) (lf 14967087323) (lf 3277079)) (node (node (lf 47830433718291) (lf 125358687682646) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860061) (lf 1933541) (lf 3293515)) (node (lf 14966841503) (lf 1614019) (lf 1957999) (lf 12214255623)) (node (lf 96768366002312) (lf 1958095) (lf 17114816747) (lf 11274838056))) (node (node (node (lf 1433745) (lf 15435874371) (lf 1433745) (lf 1433745)) (lf 12550824083) (lf 68725987057741) (lf 3178789)) (node (node (lf 1261021641035644936) (lf 139653278580836) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356244535) (lf 66528037642343) (lf 3440993)) (node (lf 87045020344130017658339344) (lf 98530627489893313900199942) (lf 140203773485287) (lf 15436144742)) (node (lf 1053944579064430763) (lf 14430150867) (lf 9445881521099733975230) (lf 105564659515436)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 990909030104334484) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 17046683720) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2040001) (lf 105784551419033653416149022) (lf 3506487)) (node (lf 18143888236565) (lf 140200551866551) (lf 16040960235) (lf 3457393)) (node (lf 55528088969221) (lf 1794255) (lf 2023635) (lf 123155503644696))) (node (node (node (lf 1122439) (lf 126456320278586) (lf 1122439) (lf 1122439)) (lf 62126769446959) (lf 119311441764505) (lf 3211535)) (node (node (lf 10182981046451145187346) (lf 1695868) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7010609527555859234970) (lf 1585320401457348640) (lf 3227973)) (node (lf 2080595991) (lf 12953575601) (lf 68726792233005) (lf 3473789)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 17114783975) (lf 117658213859356))) (node (node (node (lf 42332338626565) (lf 136352327729216) (lf 42332338626565) (lf 42332338626565)) (lf 132504104607917) (lf 16846151899) (lf 3424537)) (node (node (lf 47832446984211) (lf 14362312790) (lf 47832446984211) (lf 47832446984211)) (lf 68723570745373) (lf 1892455) (lf 3359063)) (node (lf 35736342749209) (lf 46734412161093) (lf 69826572574823) (lf 12886007872)) (node (lf 58827831877675) (lf 62128917192781) (lf 16846119099) (lf 13892911144))) (node (node (node (lf 1433759) (lf 16643981379) (lf 1433759) (lf 1433759)) (lf 1548437) (lf 105181121517887267174711324) (lf 3424553)) (node (node (lf 7969714099905612644488) (lf 139653412798566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356211759) (lf 66527500754985) (lf 3539297)) (node (lf 123705863938201) (lf 1035941177349128326) (lf 1974385) (lf 16644104312)) (node (lf 59926672416811) (lf 14430134419) (lf 141304358969585) (lf 117659287601196)))) (node (node (node (node (lf 2483101701) (lf 131953610063926) (lf 2483101701) (lf 2483101701)) (lf 11745452199) (lf 188022797295686) (lf 3326211)) (node (node (lf 1812127763) (lf 14362992726) (lf 1812127763) (lf 1812127763)) (lf 16711688361) (lf 140202833862875) (lf 3440955)) (node (lf 51129237020685) (lf 140200551833759) (lf 16040943787) (lf 3252619)) (node (lf 56627600613411) (lf 1925339) (lf 1728691) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 139650460008506) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 123709622493337) (lf 3326223)) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 9224218816401005428890) (lf 9445746397716005191888) (lf 3375433)) (node (lf 10805829787) (lf 12953559201) (lf 132507057873069) (lf 3383707)) (node (lf 57727649128487) (lf 15906480269) (lf 16577781943) (lf 131951865233436))) (node (node (node (lf 95118293082253) (lf 1597512) (lf 95118293082253) (lf 95118293082253)) (lf 1499315) (lf 9224371956933029675162) (lf 3195163)) (node (node (lf 7896026205551489900678) (lf 131956428636256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107373) (lf 1612349146718330918) (lf 3195229)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 69826438291503) (lf 1105992)) (node (lf 102816082665643) (lf 62127843385361) (lf 69826438225983) (lf 125355600674856))) (node (node (node (lf 1187857) (lf 17046683715) (lf 1187857) (lf 1187857)) (lf 170428463505446) (lf 123709890928845) (lf 3162411)) (node (node (lf 50031738724379) (lf 16644014200) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956063) (lf 66527500738601) (lf 3457383)) (node (lf 7084274890716363292816) (lf 99135754491495030974873608) (lf 13577312605488242360368) (lf 85772107743256)) (node (lf 90671650296583557193433100) (lf 1531274456545656852) (lf 141304358904001) (lf 131952938975276)))) (node (node (node (node (lf 2483200005) (lf 105565599039546) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 9076798002144061571270) (lf 3449251)) (node (node (lf 12013723795) (lf 15302516836) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 140202699612375) (lf 3408193)) (node (lf 103914654638235) (lf 1581121) (lf 62129722712109) (lf 3473785)) (node (lf 56628540137507) (lf 6241787981) (lf 991317) (lf 94568469331996))) (node (node (node (lf 40133852274697) (lf 12885549120) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 1794139) (lf 3195157)) (node (node (lf 14295441557) (lf 136353669906516) (lf 14295441557) (lf 14295441557)) (lf 35738222026781) (lf 9445746396616225063072) (lf 3490121)) (node (lf 12819095707) (lf 17248559265) (lf 132507057627309) (lf 3539327)) (node (lf 10920940892388331929636) (lf 909391) (lf 17249018103) (lf 94569274638376))) (node (node (node (lf 253969) (lf 14362894422) (lf 253969) (lf 253969)) (lf 12550856883) (lf 53332555816989) (lf 3375389)) (node (node (lf 18143619751945) (lf 126459138850916) (lf 18143619751945) (lf 18143619751945)) (lf 12953559197) (lf 135255904018598) (lf 3318163)) (node (lf 35736342700049) (lf 116561924366530) (lf 140203907735787) (lf 15033171975)) (node (lf 129204361715875) (lf 132506252353741) (lf 141304358985967) (lf 11275305000))) (node (node (node (lf 3288473609) (lf 14227767368) (lf 3288473609) (lf 3288473609)) (lf 9076653868811560468630) (lf 1826911) (lf 3375405)) (node (lf 120407060603027) (lf 69823216705583) (lf 62129453998121) (lf 3457387)) (node (lf 2886000675) (lf 745549) (lf 132507192107185) (lf 102264782405656)) (node (lf 130304007577741) (lf 117112149942421) (lf 141303956119745) (lf 102266795671606))))) (node (node (node (node (node (lf 1204359) (lf 12214460470) (lf 1204359) (lf 1204359)) (lf 1062952877965025420) (lf 990910679573217476) (lf 1157561459784024256)) (node (node (lf 14026940557) (lf 16107044936) (lf 14026940557) (lf 14026940557)) (lf 16711688375) (lf 69825498701855) (lf 3408183)) (node (lf 981886983952629915) (lf 140200686117051) (lf 7315742763) (lf 3375473)) (node (lf 24741763391523) (lf 1679555) (lf 1153054011731607728) (lf 13892780056))) (node (node (node (lf 188423) (lf 117660227125306) (lf 188423) (lf 188423)) (lf 35737416622125) (lf 9076798001593970114710) (lf 3178761)) (node (node (lf 15944596496389) (lf 16643981391) (lf 15944596496389) (lf 15944596496389)) (lf 105016045559979) (lf 1843297) (lf 3547567)) (node (lf 2214846487) (lf 1441187619047604256) (lf 68727060930605) (lf 3375485)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 16712130791) (lf 10469572636))) (node (node (node (lf 1155085) (lf 125357211287616) (lf 1155085) (lf 1155085)) (lf 132504104607919) (lf 16846135515) (lf 3326231)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 35738221912093) (lf 15839568068) (lf 3342667)) (node (lf 1318945) (lf 1630403) (lf 62129856929895) (lf 12214919222)) (node (lf 1400875) (lf 1712209) (lf 17114816731) (lf 13087604776))) (node (node (node (lf 1695889) (lf 15436636262) (lf 1695889) (lf 1695889)) (lf 1548467) (lf 53332555702301) (lf 3227943)) (node (node (lf 1261025489527685128) (lf 131956831289446) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356244527) (lf 62129454243913) (lf 3473761)) (node (lf 87046200935750735069642768) (lf 98531217785703672605851654) (lf 140203773452463) (lf 16107044871)) (node (lf 1053944578930204834) (lf 14698586323) (lf 9445881521099197104318) (lf 11543314476)))) (node (node (node (node (lf 1597603) (lf 123157516910646) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 990910679573102740) (lf 3252619)) (node (node (lf 1204243) (lf 14227767375) (lf 1204243) (lf 1204243)) (lf 1384601) (lf 105785658228184424664121374) (lf 3522871)) (node (lf 15944730714125) (lf 140200551866543) (lf 16846266603) (lf 3482023)) (node (lf 10773348923200854310916) (lf 1925327) (lf 2023603) (lf 125354526933016))) (node (node (node (lf 1237127) (lf 131953878499386) (lf 1237127) (lf 1237127)) (lf 35737416605737) (lf 136904298930391) (lf 3244303)) (node (node (lf 10182981046450943836164) (lf 17046683727) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9224227824150620029098) (lf 1585320401457250336) (lf 3211591)) (node (lf 6375596059) (lf 12953575585) (lf 110016824881924623630630956) (lf 3506557)) (node (lf 1384489) (lf 13758931085) (lf 17114783959) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 12885917760) (lf 24740957921293) (lf 24740957921293)) (lf 132503030800529) (lf 14967070875) (lf 3473689)) (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (lf 12953559227) (lf 61029942616103) (lf 3424599)) (node (lf 53330676293663) (lf 55531042054213) (lf 62129856897071) (lf 1105987)) (node (lf 10994520702001000833058) (lf 53331750395921) (lf 1144052309766652090) (lf 116559507521576))) (node (node (node (lf 1695903) (lf 16644595832) (lf 1695903) (lf 1695903)) (lf 12617924756) (lf 123709890978005) (lf 3457321)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 35738356211743) (lf 57731273269289) (lf 3391845)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 62129856946225) (lf 1015815)) (node (lf 33538393350181) (lf 14698569875) (lf 141304358969569) (lf 123156845821996)))) (node (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (lf 12819226795) (lf 188022797295638) (lf 3350935)) (node (node (lf 1234000593027235859) (lf 15033172047) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 16711688345) (lf 123710025195679) (lf 3522875)) (node (lf 51131384569877) (lf 7084410014100092207262) (lf 1126030764565946538) (lf 3375481)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 137455463973042) (lf 10201563160))) (node (node (node (lf 22541666164741) (lf 12885450816) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 136903762026649) (lf 3457297)) (node (node (lf 14295408787) (lf 125358553464916) (lf 14295408787) (lf 14295408787)) (lf 9224227823600260169882) (lf 8302034753247350751392) (lf 3408201)) (node (lf 10805829783) (lf 17248559293) (lf 130307900350637) (lf 3441023)) (node (lf 57727112241161) (lf 663631) (lf 16577650871) (lf 136349911810076))) (node (node (node (lf 112711552966797) (lf 1695939) (lf 112711552966797) (lf 112711552966797)) (lf 1532083) (lf 1810525) (lf 3244315)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 12685107357) (lf 1612345848116068390) (lf 3211615)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 110620845065368920025317422) (lf 1695879)) (node (lf 102815948431523) (lf 62128917192721) (lf 210015244632158) (lf 126455112319016))) (node (node (node (lf 2214731789) (lf 17047249022) (lf 2214731789) (lf 2214731789)) (lf 170428463505430) (lf 123709890928797) (lf 3195179)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576148527) (lf 57731139051561) (lf 3506535)) (node (lf 1335331) (lf 12101532526851584983048) (lf 13577312604388730732592) (lf 92369177608216)) (node (lf 90673421238059478307651620) (lf 119311307530437) (lf 141304358772929) (lf 136350985551916)))) (node (node (node (node (lf 4630814725) (lf 13087752250) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 8191327264458147414166) (lf 3457285)) (node (node (lf 7748434236364146507923) (lf 15435874383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1414164371881812010) (lf 140202699579551) (lf 3440961)) (node (lf 121508719730843) (lf 11806208975238779502624) (lf 68726792478765) (lf 3506553)) (node (lf 56628540203047) (lf 7315529805) (lf 1024101) (lf 100066027552796))) (node (node (node (lf 40134926016521) (lf 13893107776) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 6376104027) (lf 3277077)) (node (node (lf 14295474325) (lf 14228095060) (lf 14295474325) (lf 14295474325)) (lf 68723839311931) (lf 1876069) (lf 3539273)) (node (lf 14966579355) (lf 9445602264933595480224) (lf 130307497500845) (lf 10201653272)) (node (lf 10920940888539839889416) (lf 1712335) (lf 16712130777) (lf 100066832859176))) (node (node (node (lf 9961593105864873607174) (lf 15033983072) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388643) (lf 68725718605853) (lf 3391773)) (node (node (lf 10330320810210796666888) (lf 131956697071716) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12684992669) (lf 130857387475110) (lf 3342687)) (node (lf 53328528744465) (lf 125358017388738) (lf 140203907735783) (lf 15033491552)) (node (lf 129205167022243) (lf 132506252353681) (lf 141304358985951) (lf 139649252048936))) (node (node (node (lf 3288604689) (lf 14362001480) (lf 3288604689) (lf 3288604689)) (lf 1581239) (lf 53332690034775) (lf 3391789)) (node (lf 120409073885339) (lf 69823216672815) (lf 66527500509225) (lf 3195245)) (node (lf 1306066984232058915) (lf 876621) (lf 132507057660081) (lf 105563317338136)) (node (lf 846773498580123788) (lf 121510599237829) (lf 141303419248833) (lf 105565330604086))))) (node (node (node (node (node (lf 1335431) (lf 13893025846) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 990910679573217428) (lf 3162371)) (node (node (lf 10805715081) (lf 16643981384) (lf 10805715081) (lf 10805715081)) (lf 1581225) (lf 69825364451415) (lf 3424567)) (node (lf 981886983952621714) (lf 105015911309487) (lf 7449960491) (lf 3408241)) (node (lf 24741763391493) (lf 1794253) (lf 1153054011597390000) (lf 116558433779736))) (node (node (node (lf 319495) (lf 123157785346106) (lf 319495) (lf 319495)) (lf 35737416622121) (lf 123709622509781) (lf 3195149)) (node (node (lf 46731190542357) (lf 16644694136) (lf 46731190542357) (lf 46731190542357)) (lf 103916399583387) (lf 53332689952801) (lf 3178821)) (node (lf 4228128799) (lf 1441187618913386528) (lf 68726792429613) (lf 3391869)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 16712130775) (lf 13892812828))) (node (node (node (lf 15944059559941) (lf 126456722931776) (lf 15944059559941) (lf 15944059559941)) (lf 132503030833321) (lf 14832853147) (lf 3375385)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311917) (lf 1876164) (lf 3178833)) (node (lf 18144022470681) (lf 1728707) (lf 69826572574827) (lf 12483354682)) (node (lf 32438747504683) (lf 53331750395977) (lf 17114816699) (lf 11274879016))) (node (node (node (lf 1302663) (lf 16107044931) (lf 1302663) (lf 1302663)) (lf 1466517) (lf 68725987057693) (lf 3375401)) (node (node (lf 1261025489527668744) (lf 136354877866086) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356244511) (lf 62129454243881) (lf 3490145)) (node (lf 106113677910173) (lf 98531217821735768159698950) (lf 9372026984762365821102) (lf 16107233392)) (node (lf 1417261) (lf 14295916691) (lf 9445881518900173848766) (lf 13892943916)))) (node (node (node (node (lf 106663500726406) (lf 125356540198966) (lf 106663500726406) (lf 106663500726406)) (lf 7449468967) (lf 1761367) (lf 3260675)) (node (node (lf 1543675923) (lf 14228774996) (lf 1543675923) (lf 1543675923)) (lf 2039977) (lf 105785658223678075989245982) (lf 3359035)) (node (lf 51129237069845) (lf 140200551866527) (lf 15906726059) (lf 3506545)) (node (lf 1368103) (lf 1794243) (lf 2056403) (lf 126454038577176))) (node (node (node (lf 1368199) (lf 136351925076026) (lf 1368199) (lf 1368199)) (lf 26941055115281) (lf 136903762043033) (lf 3260687)) (node (node (lf 117108257235091) (lf 17047347326) (lf 117108257235091) (lf 117108257235091)) (lf 9224227824150620029082) (lf 1585320401323032608) (lf 3227975)) (node (lf 4228112407) (lf 17248559295) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 57727112241189) (lf 15906611405) (lf 17114783927) (lf 125354795368476))) (node (node (node (lf 24740957888517) (lf 139650862661696) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607889) (lf 14698569883) (lf 3490073)) (node (node (lf 84023517546408279781031942) (lf 125359358771296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115557187757) (lf 61029808136231) (lf 3490135)) (node (lf 18143888220177) (lf 46734143692805) (lf 69826572574767) (lf 1597575)) (node (lf 10994736874783114616866) (lf 62128917192777) (lf 1711436585126035516) (lf 117659019165736))) (node (node (node (lf 1695919) (lf 1015875) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 123709890977949) (lf 3506473)) (node (node (lf 32437673631771) (lf 16107143280) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956087) (lf 62129454227529) (lf 3359079)) (node (lf 123708011454621) (lf 44535120437257) (lf 62129856716849) (lf 1106044)) (node (lf 59926672416805) (lf 1744981) (lf 141304358969537) (lf 125355869110316)))) (node (node (node (node (lf 1409392645) (lf 12214829110) (lf 1409392645) (lf 1409392645)) (lf 16040452267) (lf 188022327394326) (lf 3375365)) (node (node (lf 10134659219) (lf 15034081376) (lf 10134659219) (lf 10134659219)) (lf 16711491737) (lf 140202833862871) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 9371810785588483047582) (lf 1941613) (lf 3424633)) (node (lf 56628003282983) (lf 1679437) (lf 1024121) (lf 139648178307096))) (node (node (node (lf 40133852209157) (lf 13087801408) (lf 40133852209157) (lf 40133852209157)) (lf 35737416572945) (lf 1008925627905638552) (lf 3490065)) (node (node (lf 10537345173) (lf 126458065109076) (lf 10537345173) (lf 10537345173)) (lf 1548349) (lf 9445746397716005191840) (lf 3424585)) (node (lf 14966595743) (lf 141300197728417) (lf 132507057823949) (lf 3473791)) (node (lf 26940786647049) (lf 647239) (lf 2039929) (lf 10469998620))) (node (node (node (lf 112160656195725) (lf 14228676692) (lf 112160656195725) (lf 112160656195725)) (lf 1466531) (lf 53332555817045) (lf 3277083)) (node (node (lf 18143619768341) (lf 15033401440) (lf 18143619768341) (lf 18143619768341)) (lf 103916399599773) (lf 13208364209916567142438) (lf 3244383)) (node (lf 53328528777233) (lf 97926681115943859833552900) (lf 110621361578709332567638062) (lf 14228185172)) (node (lf 129204227498147) (lf 101553901283135817486237712) (lf 210015244632126) (lf 131952670539816))) (node (node (node (lf 5435957261) (lf 647240) (lf 5435957261) (lf 5435957261)) (lf 170427993604118) (lf 121510330736797) (lf 3309867)) (node (node (lf 102815008792731) (lf 17046683772) (lf 102815008792731) (lf 102815008792731)) (lf 34638576148511) (lf 66528037642313) (lf 3539303)) (node (lf 2617548835) (lf 12101532530700077023240) (lf 141303419363565) (lf 94568200896536)) (node (lf 90673421238059478307651596) (lf 119311307530389) (lf 141303956250849) (lf 11543740460)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12482838586) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 3482023)) (node (node (lf 1220629) (lf 15436734566) (lf 1220629) (lf 1220629)) (lf 1414164371881811994) (lf 8265145767599913156766) (lf 3473729)) (node (lf 8117414157133615939732) (lf 1441187619047702576) (lf 68727060930661) (lf 3539321)) (node (lf 88859811120685952352403462) (lf 6241755205) (lf 1024085) (lf 102265050841116))) (node (node (node (lf 40134926082057) (lf 116561118134336) (lf 40134926082057) (lf 40134926082057)) (lf 91882494649641645491191824) (lf 6241869851) (lf 3211543)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 33539064438813) (lf 13134568226422339960868) (lf 3195211)) (node (lf 12819095703) (lf 565315) (lf 1080994218401956012) (lf 10470088732)) (node (lf 10920940892388331929608) (lf 1695943) (lf 17249018073) (lf 102265856147496))) (node (node (node (lf 1187975) (lf 15301640259) (lf 1187975) (lf 1187975)) (lf 12282388627) (lf 68725987057749) (lf 3178785)) (node (node (lf 10330320810210796666888) (lf 136354743648356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864795044787617948) (lf 135255433986214) (lf 3375457)) (node (lf 53330676293657) (lf 1630279) (lf 132507192058031) (lf 15301640199)) (node (lf 837765199746654370) (lf 1008921229322190992) (lf 9445881521099734106334) (lf 100067101294636))) (node (node (node (lf 5436088337) (lf 15033172040) (lf 5436088337) (lf 5436088337)) (lf 1499305) (lf 69825498701915) (lf 3522861)) (node (lf 120409073901723) (lf 69823216672799) (lf 108807751488355205487820872) (lf 3211631)) (node (lf 11476983971) (lf 876635) (lf 1153054011731837136) (lf 13087473688)) (node (lf 1062952877965025450) (lf 121510599237781) (lf 1157564758855909568) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae41718235063d 0x23e641787f511da 0x23ee22d847d0955 0x11961e58465095d) (w 0x23f606684830829 0x23fe0ce854d09a5 0xe52269c19909a5 0x9d2480c5c30b8a)) (q (w 0x185430949038d06 0x9342c246138006 0x145c261490587ba 0x182c38986c0920f) (w 0x9b2484c0030702 0x18c18a490b813e 0x1ca4364490d80c2 0x243e1d484c08d93))) (q (q (w 0x1a8a488c0bf04e9 0x183430549138c42 0x18aa306c0030c17 0xc02e86090e46) (w 0x13c07880ef122b 0x1a7248bc119022e 0x246e38b89198e32 0x1a6448ec7330d05)) (q (w 0xc74490c273123f 0x1bba491c22d0332 0x1ca439349258e66 0xe52494c69b124f) (w 0x130a495c46d08e6 0x119c255492d8a72 0x17430a8632925f 0x9b2498c6b10c67)))) (q (q (q (w 0x1c843124933817a 0x10602e80410c52 0x101a312c2b704d9 0x106a057c0af07ce) (w 0x1ccc34c493587c6 0x24e61f28594926f 0x24ee39a87190d99 0x1c64343493d882a)) (q (w 0x9d449fc7350d0f 0x250617780c90bb2 0x250e12c8257001d 0x6642a184db1105) (w 0x1cc413985d7031e 0x188439d49458d06 0x25260a88326928f 0x3424a5c4810955))) (q (q (w 0x1c5a04cc1390132 0x107c43e41398e32 0x176405f80c908f6 0x1cc434182ef04ea) (w 0x10a4064887c929b 0xbbc341894d04ea 0x253e3998730929b 0x1bc2346c6210d19)) (q (w 0x251c2ec46f18e32 0x24dc39846a38d46 0x200c24089408e63 0x24de2d385a910fa) (w 0x1c124a3c7310bad 0x15c42ea8951929e 0x2556493870692a7 0x1e922eec5dd0b29))))) (q (q (q (q (w 0xadc164826d017a 0x22142fb887e92af 0xc7c190823902be 0xbbc4a286230d32) (w 0x1f1c14887810b76 0x255c1418803051e 0x221c4a1828b1072 0x21ec42987530b2e)) (q (w 0x107a4a2c8890b3e 0x32443e83e30bba 0x16ec2df8275017e 0x188c34182831006) (w 0x221411c83270d32 0x255c14787c70bd6 0x21ec42987531286 0x17b443f815f0b3e))) (q (q (w 0xa443c089451116 0x165c443828b1072 0x142c26c45dd9112 0xf941b4839512b3) (w 0x131c2ca83ab07c6 0x1d4c43c88530986 0x25761f1842092b7 0x9dc05f80c910fa)) (q (w 0x256c1b588830332 0x1774171881f0b8e 0xc9c34c86230d06 0x21fc442815f0472) (w 0x251444585ed0bd6 0x1e043e3880312ae 0xa4414782831072 0x250c2df85bb0516)))) (q (q (q (w 0x221c3a9887910a6 0x21ec2ce88810b2e 0x1b822eec8890b3e 0x1b9a393c7270e52) (w 0x250e35086e78dd2 0x2516444859d1101 0x255e07680bf0139 0x11ec40f85c70bc5)) (q (w 0x105444582e105c6 0x1a0c365894d04ea 0x177419386990c46 0x24dc445494d8192) (w 0x255c14f49378b46 0x1a3c34182e304ea 0x256c154809c92af 0x9d444180bf0b4a))) (q (q (w 0x255c40f86831246 0x1652154c3e7056e 0xbbc44585a30b8e 0xf9c4ab881f0552) (w 0x10c42e042a9856e 0x188c34c832692b7 0x167444082b70552 0x11d420342a9845a)) (q (w 0x1e9443f843112bf 0xc824b0c15102be 0x255c31189638d32 0x1f94169881f05c6) (w 0xadc44489610552 0x1e043e3880304da 0xa4414782831072 0x96405a83e70516)))))) (q (q (q (q (q (w 0x255e29a84c28553 0x21e442984071256 0x1702495c59d1102 0x16524b2c5dd0b16) (w 0x21fc23c8445126e 0x101c204892b0752 0x9d2495c88912ca 0x32449bc321123e)) (q (w 0x24ac214887d12cb 0xb8c148878102a2 0xb7416987a5103e 0xfd4263492b856e) (w 0x1674440894d12cf 0x16f4444842910fa 0x25361488781056e 0x17024b4c3490811))) (q (q (w 0x248c441896b8b4a 0x168c2e049238bba 0x248c177888b12db 0xa3c3e3822d129a) (w 0x24ac3f282b70bba 0x21fc2c5895a9247 0xa443c0815f12c2 0x99613285dd1246)) (q (w 0x99613282831005 0x994491c28b1071 0x18ac39186be84cb 0x191a495c05d0702) (w 0x17624a6c6830e66 0x1ccc382495b85f2 0x996135826492c3 0x3824a2c4c71289)))) (q (q (q (w 0x27c05e87a502a2 0x1a0c311864704da 0x21f417780c904ea 0x16342d185a71116) (w 0x1e04145883904ca 0x1a0e14188030522 0x1a0e34185dd0b81 0x1a0e34184011289)) (q (w 0x9b24a2c91d0ccd 0x214c007896f84ae 0x1a0c13282a90ea6 0xaa64a786de84cb) (w 0x99443d859f1111 0x1a0e4a3831e84cb 0xa444b8c28d0fb1 0x20743a3800e92e7))) (q (q (w 0x25de1f3809c92eb 0x114a42bc857001d 0x1c8c33a4979892a 0x25ee05a89768ceb) (w 0x194a33ec7290cf9 0x25f631f86538e46 0x107a4bfc91b0649 0x260e24b89818b5a)) (q (w 0x12bc30dc61b0dc5 0x261e1f28406930b 0x262616582bf1061 0x1cb2376c7290dd9) (w 0xc0c038498b8dd2 0x263e1328886931b 0xdb62d285a706d9 0xc7248dc91b064d))))) (q (q (q (q (w 0x187c38d499185c6 0x1976394865c9327 0x1bba4cac1d503fd 0x167c47946ef92c2) (w 0x7e428281d092c3 0x2e407541f383e6 0x265e24085d881d7 0x1b12180c3011319)) (q (w 0x75415946158c2a 0x266617c884e931b 0x266e24b85ad0bc5 0x1c24cec18f0305) (w 0x20c2186c30d061e 0xc1c156430f8572 0x267e35f8380860f 0xaba183c1d3060d))) (q (q (w 0xc1c03880f70612 0xc2617c8274860f 0x1c24d0c7230c11 0x175a122c24f048a) (w 0x1c24d1c273099a 0xbbc18f42438486 0x12441f4841a934b 0x26a62cb87b6934f)) (q (w 0x1b2a4d5c3590809 0x13b40de46cb8e66 0x9c13b49ad8332 0x66413949af804a) (w 0x13ec1e783769363 0x26d648c864a9367 0x1c744dbc6e90c9d 0x65417a82729373)))) (q (q (q (w 0x26f615c831e9377 0x39a4dfc1870381 0x270e0a989c1807e 0xe024e2c1510641) (w 0xaec4e246c18d82 0x27261e784ae938f 0xc944e5c9190d6d 0x27361e7815f06f2)) (q (w 0x6fa48cc9190cd5 0xb8c0cc89b1128a 0x27461d684c8939f 0x702335c7190cd5) (w 0x246c2dc49d39232 0x19b24eac1591237 0x264c336461f8c3e 0x1a7434389b08cdb))) (q (q (w 0x188c06489029327 0x41e09e81068c47 0x172481c23513a9 0x8d448d462b8c56) (w 0x1886310865093af 0x193a325c7190c95 0x1004263464f9316 0x262e0a984ae8ca3)) (q (w 0x906124824100e1 0x6fa4ecc0c904e9 0xf3c1bc49db831e 0x314060891493bb) (w 0xc7448f89d893bf 0x261438b49e185c6 0x9b24c2c3cf0b72 0x279620489e38b26))))))) (q (q (q (q (q (q (w 0xc9a4f3c3d106ed 0x9b24f4c0e5136a 0xe024f5c25505a6 0xf8c21c46c58d8a) (w 0x1b324f6c40b081a 0x1b36255861b8c36 0x13624f7c5ab0b29 0x1c224f8c5ab0aba)) (q (w 0x211a38bc7170e32 0x32407149f389b2 0x1aae38986aa93eb 0x181e39086070005) (w 0x60a4fbc47d0825 0x144c0f049f983aa 0x2fc23d841e93f7 0x171c40e890093fb))) (q (q (w 0x24063a38070903b 0x27fe2d5855d09b5 0x1612500c3cf0ae9 0x1792501c3c3077a) (w 0x220a2f2c5e70b12 0x1f522f3c7c709d6 0x179e2f384fd09d2 0x160a502c1cb0539)) (q (w 0x1612503c55b0a66 0x12044124a098aba 0xaaa505c8271066 0x18ba155c2b10b22) (w 0x63c13942b18e02 0x10742c584228c5f 0x108e2a18572883b 0x1312506c5630bc1)))) (q (q (q (w 0x16c426d4a0f8a72 0x18a4390865e9423 0x58e02e81630cbf 0x24aa32fc65f00b9) (w 0xab2509c489090e 0x285612d85c903b2 0x19e2480c8211201 0x18560e783810c2a)) (q (w 0x1bfa33cc94f0e29 0xe042aa86bf0e46 0xc30586548d7f 0x75c0c1460b81ea) (w 0x1bfe2e482ac8cab 0x1a3a50bc1d50559 0x1a9434a468f8e66 0x286623d85e88d2b))) (q (q (w 0x6f250dc1d703fd 0x18240014a1d8332 0x287e06482768c13 0x268600189a10c7d) (w 0x1052158c2b100b9 0x125c25b4a218192 0x26601680989447 0x10a10bc21713f5)) (q (w 0xd141b540438056 0x15a61e1856886d7 0x127a1b4c34506d1 0xf04251449f8782) (w 0x159e1e185668947 0x12821aec34306b9 0xbc0d544a18782 0x69601781a48357))))) (q (q (q (q (w 0x6a20d3c02f034d 0xb406941a9805e 0x34601680d081a7 0xf821efc3bd07bd) (w 0xd0c1ad43e1877a 0xdb61a2836c86b7 0xf62067c025019d 0xa41b143d9876a)) (q (w 0xd96014836486c7 0xd4a1b3c02906cd 0xcfc1ab4353867e 0x12361dc848c86af) (w 0x123a245c3b90915 0xeec2aa448f8772 0xd5619f83548aab 0xf5a1a8c33f06a1))) (q (q (w 0xeec2ab43d7876a 0x67e013819e8aaf 0x240a020c0230081 0x13dc4c24903858a) (w 0x1afe1dd86be930b 0x277a183c25b060d 0xafc48b49df804a 0x183e3078002922f)) (q (w 0x7a001c6110005 0x186400f46118c2e 0x7e30e801e8c2f 0x17230cc62d00b9) (w 0x18c402e461d8c52 0x18a631b808280bb 0x252041c6350105 0x19840be40958c72)))) (q (q (q (w 0xe06361838082fb 0x5f2284c6fb0a11 0x1c3435c417d8e66 0x18c638686f28c5b) (w 0x7a31ac70d0e15 0x1c34041401f8e1a 0x142638685088107 0x1b3a31bc6e90d75)) (q (w 0x1ba431446398dd2 0x198639486908c53 0x1ada30bc7290c2d 0x1a9433f46918e32) (w 0x19c635286708cff 0x19ca04ac6a50129 0x1c8430e46738e42 0x189e39186268c3b))) (q (q (w 0x1aa231dc7230c75 0x1c8c36946a58e46 0x1ade39186fc8d53 0x267a304c7230c11) (w 0x1c4c35746b98e46 0x190638986408d5f 0x1be2332c7130cc9 0x1c0430746bb8e26)) (q (w 0xe36d80028c1f 0xe0202ec6db00b9 0x1a5c32243818db6 0x196634b86588c8b) (w 0x3a1a1c343001d 0xd1c0074385870a 0xe461c8800e868f 0x3a1a2c345001d)))))) (q (q (q (q (q (w 0x2154007438f871e 0x1b0e429800e8d2f 0x3a367c7c5001d 0x218400746d390ea) (w 0x1ba63d1800e8db7 0x3a379c865001d 0x20dc00746f990b6 0x1bf6400800e8df7)) (q (w 0x3a380c86d001d 0x21c4007470b8efe 0x1c4e42e800e8e1b 0xe52007c869001d) (w 0x341ca400b8016 0xe563a78394801b 0xd921b1c34106c5 0xd041b343658682))) (q (q (w 0xd8e1db836286cf 0xd9a1b2c3b706c9 0x1d5434b4367876e 0xdae1df836a8d2f) (w 0xdb21b4c3bf06d1 0xc41a2436d877e 0xe563aa8394868b 0x1b3a361c7530d85)) (q (w 0x1dc436946cf8e82 0x1b6e3b086da8da7 0x1bca374c73f0dd1 0x1d6437c46f38ec6) (w 0x1c663ab88568df3 0x1bf237dc74b0df5 0x1dac38046fd8e8a 0x1c2e39e870a8e03)))) (q (q (q (w 0x1c4a386c76f0e19 0x1d9c00747138eba 0xc1e16b8306801f 0x1c2390c00b0df5) (w 0x1c8e0e981d50d2e 0xe3a394c3430815 0x98c15947338202 0x1cfe2e5838f0e66)) (q (w 0xaca3a7c5930815 0x172c39f875384c2 0x11b44bc473f888e 0x1d5e1f285cb01fe) (w 0x1d661d783ab0815 0x98e1318261071d 0x107420f85b106d5 0x75437f800c8ebb))) (q (q (w 0x1dc631986dc8dff 0x1dfe1ee85f10b0d 0x13623d1c58f080d 0x9ca3e2c5ab0ac6) (w 0x6140dc4801832a 0xf4431448378322 0x6441394853809a 0x21dc42ac80113be)) (q (w 0xd401f803910a2 0x247432580e101ce 0x215e19086990d3a 0xc9c42dc9b501cd) (w 0x1f8440f822d007e 0x54442bc85705c6 0x72414e485d814e 0xaec16287e090c3))))) (q (q (q (q (w 0x130c1d5835a90cb 0x169c4624869898e 0xae43cf486d8b4a 0x15d2432c8650f36) (w 0xfc4014871846a 0xedc498836690eb 0x6440c281bc86cf 0x65411181be9263)) (q (w 0xa2c424497993be 0x27ee3358708933f 0x8c42ba4a258aea 0x1a2c31c8416944f) (w 0x38c4a683089453 0x28b60c889de9457 0x1c02517c1c71229 0x182a518c00d0016))) (q (q (w 0xa7c2ec81c90882 0x115c2474a33853a 0xf4436b84af095a 0x115e06289df0c1a) (w 0xa2c42646d7906e 0x28b60ca8a2c906f 0xd7c51ac03f1365 0x28e643685c0946f)) (q (w 0x28ee006800b0dd1 0x25d251bca370f49 0x185251ec00d0016 0x222251fc19101e6) (w 0x290634e864b1382 0x215617c88550611 0x26c24dec22d1379 0x198434d4a43923a)))) (q (q (q (w 0x8b415c831f053e 0x291e12b8594948b 0x29260af82390649 0x27041bc83f1095d) (w 0xfc601f84fb079e 0x175c525c54309b5 0xfc2526c699129e 0x19dc0e74a4f82be)) (q (w 0x341a340038006 0x107c01883e907d6 0xf2c4954a51883a 0xfcc21e848a8797) (w 0x1ad44a786c90bb2 0xd3c36c83750d66 0x35c42a82b106ce 0x18b41ba40d782b6))) (q (q (w 0xd3e073834f0c9a 0x36c278835507e5 0x5e40dc81bb007e 0xa8c0e780010322) (w 0x61bd843d0882 0x3d404880c101c1 0x47c04c841e81b7 0x5d438680b107d6)) (q (w 0x36c1518507039e 0x17415886770cae 0x232c11b82270b4e 0x1204242847f064a) (w 0x22a43b6826f02be 0x1a1433081090f2a 0x247434c868b136e 0xb8c2ec847b0bae)))))))) (q (q (q (q (q (q (q (w 0xde21aac6870e6a 0xd9401f84fb0696 0x122c36280c9082e 0x19dc36c86b10002) (w 0x17415886330d4e 0xc940a5815b0c3a 0x8e42a7854b0a8e 0x17dc25a88ef078a)) (q (w 0x176423d835511ae 0x22a4437876d0bae 0x1b2433082e30f2a 0x1a24316861f0d0a) (w 0x247434c868b0c72 0x23ba000c6870e6a 0x17b42f588d71492 0x247434c800111ee))) (q (q (w 0xd3a000c2e30f2a 0x6cc42a83670152 0x3144d889d9046e 0xb8c13981950612) (w 0x2934192434b807e 0x2764436815f0696 0xb8c139818f1362 0x31417180d6869f)) (q (w 0x278c20f40d7807e 0x17644e0847b013e 0x1a6434e894f0c96 0x8e427d80d7064a) (w 0xd3c46b85f711de 0x9cc05f81951112 0x22a4437876d0612 0x23a44ec886d1196)))) (q (q (q (w 0x222206bc2e31362 0x192c34886e707e2 0x8e4192869d0d42 0x17ac46b88ef02be) (w 0x406b88f70bda 0xb740f382e30f2a 0x35e12b870c8003 0x271a000c5bf0001)) (q (w 0x1edc0a880a71482 0xb8c3ca8001014f 0x235c23d84b68003 0x1cd417183550bb2) (w 0x25b447b43558d0e 0x26c451c435586aa 0xb8c3ca835513b2 0xd5616e800103ce))) (q (q (w 0x277c2aa81791359 0xa8c07280a90a0e 0x222406d803f1382 0x17415887030cae) (w 0x17642eb848508fe 0x1984454886f0eda 0x26dc344861f0d0a 0x36e34387350d16)) (q (w 0x1c3450380fb0015 0x14c02a817507be 0x2a408f812308ae 0x2704072809f0146) (w 0x21bc3b68889007e 0x1b9c4db88ab1152 0x10da051c8f7094a 0x23bc06d80a3081e))))) (q (q (q (q (w 0x88411b82270472 0x22f4252815f064a 0x1a2c08482e30f2a 0x1552051c91d0d32) (w 0x834283805d0e06 0x23da06dc5d70546 0xf842b580db13e2 0x48c076805300aa)) (q (w 0x52c0ad88e9023e 0x3941b0809f0972 0xfc20b80e308f6 0x22241b480c91442) (w 0x28c46b842d1196 0x19844db86390e6a 0x1db4342868b0d0e 0xb8c3b787951152))) (q (q (w 0xf4404140a385ba 0x2a409189df008a 0x1a7c32580e7013e 0xc940ca81910d3a) (w 0xb8c184834b04e6 0x238206dc15f007e 0x5e61a4834d098e 0xfc11c84fb1399)) (q (w 0x16140fd857e8547 0x7ee029805507be 0x23841af84f506e9 0x1934316892d13e2) (w 0x7ec091809f1382 0x5e415188ef0aba 0xfc0af80db11ee 0x23a4216888911ae)))) (q (q (q (w 0x28c4ec89b11196 0x22a4437876d06aa 0x22f400082e30f2a 0x1e5445e80a705ba) (w 0x16c42a400185c6 0x17ac477405b9466 0x22241a783f111ee 0x21bc3b688bd02be)) (q (w 0x1a74348864b1152 0x26c447486a10dce 0xb8c4de8699123a 0x122c32c86dc8147) (w 0x304062844101ea 0x23dc1848a450bb2 0x253c05188d70bda 0x26f434c891d13b2))) (q (q (w 0x26c443685c105c6 0x26f434c891d13b2 0x28e084879505c6 0x304054805b0dad) (w 0xfc0af80e501ce 0x28c216888911ae 0x21bc3b688bd0212 0x192c4a7822d1152)) (q (w 0x1a84373869d0cd6 0x232c34782b91002 0x26f434c891d13b2 0x1eda02dc79505c6) (w 0x1fdc15c805b10ba 0x22f43ca88310002 0x16e05887008003 0x175a000c00111e5)))))) (q (q (q (q (q (w 0x6542a78273127e 0x20f400687208147 0x2a627d8838814f 0x7e206dc5a11089) (w 0x5f20bcc22f009a 0xfa42ca417d8392 0xd2e2d088de83f7 0x7021a6c4fb110d)) (q (w 0x24aa1a7c03f09f6 0x22221aac47f090a 0x20dc479437b89f6 0xfce348870887e3) (w 0x10de30c86af06c9 0x175a000c00107e1 0xf1c1aa43f18a96 0x1cc41f8435587a2))) (q (q (w 0x153e1748457863e 0x195e28b85430ae1 0x136426f821b0acd 0x1a443258a4e8d63) (w 0x1b2635086e70d3a 0x191a36bc03f1071 0xc9236cc4150d96 0x1b2611c815f0d92)) (q (w 0x201c006800b0df9 0x1cc617489968e43 0x20de17882f30c31 0x206242ac54309b1) (w 0x3a42ec5a30b52 0x9ea4e6c00b001a 0x271a503c18f017e 0x25442b84a3385d2)))) (q (q (q (w 0x139c2a5895292a3 0x28e6332819e92a7 0x205a520c4fb1401 0xa0c4794a458506) (w 0xfc2000c001102e 0x9641364a4985d2 0x293e2d385c0949b 0x1752000c0010fb5)) (q (w 0x1762529c3bb0772 0x33a094c1270252 0xb9418f49a19342 0xb9c1904a55844e) (w 0xee42564a578296 0xd1c2ca4a59876a 0x297609c85b894b7 0x13e411c897f0b71))) (q (q (w 0x9b4129829892ff 0x9401180e494bf 0x298601f81bc8047 0x1b02531c2e91379) (w 0x1824306862b0a92 0x2996058870a8a93 0x4e0dd8013037d 0x299e15d81590641)) (q (w 0x29a611882390fc5 0x39a4e6c8a31399 0x1322535c039029e 0x297434e4a6d8692) (w 0xc82537ca6314bb 0x11ec2ec4a7182be 0x34005870c94e7 0xbdc13a4a759156))))) (q (q (q (q (w 0x35e12c80d694ef 0x453cc59b1179 0x29ee50381be8003 0x6fa53ec03f1111) (w 0x29f4072419f833e 0x7040bb81be94fb 0x2a060a5832094ff 0x702541c4fd1111)) (q (w 0x1fda0c5c0350316 0x29ec0724a85925a 0x2a1e0ad861894f7 0x9d20c6c6630319) (w 0x6ea331c273145a 0x26fa544c1850322 0x2a2430689bf806a 0x2a3601d80e69517))) (q (q (w 0x24aa547c2350f75 0x1d7e44c885f0ebe 0x175a42fc9af0e85 0x144c2f448998a8e) (w 0x26be01f83748a27 0x2a463d682dd0fd9 0x2a4e11b815b064d 0x2a5612c82570da5)) (q (w 0x254bc2f90bad 0x68c26d40018b2e 0x96412b89749533 0x2a662d98a989537) (w 0x8b454ec15f064d 0x9c613881be953f 0x29da0c6c6070319 0x4c42554a77818a)))) (q (q (q (w 0xd242634125824a 0x1ec405886f29543 0xfb412c85949547 0xbdc17a861887db) (w 0x26c449f83f0954b 0x2762554c2f9154f 0xbe4555c997127e 0x3bc0a38116955b)) (q (w 0x96412b8700955f 0x252611c89489563 0x2ace16e80b104d9 0x170255aca2904ed) (w 0x69255bc5a7085a 0x169426f84d90436 0x61c11789de9573 0x26b44988277037e))) (q (q (w 0x26b601f84ed0332 0xdd22eac4810ba9 0x29b6276836114da 0x6fa55dc64b0dc5) (w 0x125c49a4abd8332 0x2b0605d89ea957f 0x9e434586390829 0x30c48a4ac38192)) (q (w 0x7740c14ac5818e 0xd405280e6958f 0x11b424984b6806b 0x18c631886889593) (w 0x382565c13501a1 0x17dc2e04acd8192 0x90e1268242959f 0x285a568c17f03c1))))))) (q (q (q (q (q (q (w 0x84c5684a1784c2 0x2b4e32580e695a3 0x2b5610c821b0bc1 0x2b5e2d384291269) (w 0x15d456cc6350d3d 0x5341904adb8646 0x288256fc2ed15bb 0x20c2505c8251416)) (q (w 0x274c1934a218b2e 0x2fc23d875c93a7 0x66426f882a95c3 0x191c48e8277031e) (w 0x16f43df803f01ca 0xda440f815f051e 0x10a441280c90e8e 0xa0c3fd84350ef6))) (q (q (w 0x206a571ca21105e 0x28844178ae30516 0x96412b834295c7 0x11ec289818295cb) (w 0x282c20a82e1031e 0x247436589d904ee 0x3406480e50c8e 0x163c1f183e5104a)) (q (w 0x27ba289c8210b16 0x664419882b103a 0x247413a827705de 0x27be41080e50c8e) (w 0x130c00685310c05 0xdac221881d12d6 0x169c210875d0b2a 0x27bc05f80c9104a)))) (q (q (q (w 0x1fec4108513080e 0xa2c40d815f0506 0x207c01f83591536 0x1dec14787bf098e) (w 0x1d1c4138ae30522 0x412289ca21105e 0x474223875d027a 0x2fc0648977104a)) (q (w 0x1652082c3e70e8e 0xbbc41985a3103a 0x394323891d04ea 0x25d41f38407020a) (w 0xd6440f803f0a26 0x57c54d826d098e 0xa4440d87bf0ef6 0x209c571828b051e))) (q (q (w 0x20bc14187fb1042 0x255c51e41059442 0x101c4af846d05be 0x4761ac84311042) (w 0x66409ec3611569 0x20764ac84c28a27 0x28f406485131056 0xf8c1f2882506d2)) (q (w 0xd6440f811d0b16 0xa2c14187fb1042 0xa3c3df8a9b04da 0x1d1c08282910ef6) (w 0x28f208eca21105e 0x11cc26482df0a6a 0x474206847508da 0x10c454d828b04da))))) (q (q (q (q (w 0x28844178821020a 0x4761768914820b 0x1d1e20383a906b9 0x20c2372c62d0dc9) (w 0x41608288290b3a 0xc924acc6390de9 0x20a24f7c9b1123e 0x282e41185a110d2)) (q (w 0x253c4cb4105820a 0x2b8e0a980e09537 0x20ba573c3e30b29 0x2886147882f9442) (w 0x20940648513103d 0x1efc2d285a71056 0x219442b4ae99442 0x208c41480bd125a))) (q (q (w 0x206c2cf859d02be 0x17dc2fc8831104e 0xa0c3fd8ae90b82 0x28843df8105013e) (w 0x208c328882890af 0x20c4082859f0b3a 0xfc569482990ae 0x5444a4881f0d3a)) (q (w 0xa2c3cf881b0592 0x20c42cf8823017a 0x41404f8829105a 0x208e4178a210f7e) (w 0x208c3bd80bb1415 0x264c4d24105820a 0x20a611c82ef1047 0x287a416c2391349)))) (q (q (q (w 0x2534071482f8332 0x18e4209485784ee 0xc9237ac4d10dea 0x14842b8486582be) (w 0xf3c27d85729417 0x12b44a18324943f 0x177c2f0847b05c2 0xf2e1ea83ca9443)) (q (w 0x10121eac1610649 0x8ac1924ad387c6 0x25c0684ae985e2 0x2bae210841b0282) (w 0x136a576c3cf0959 0xb1c18f4aef8b4a 0x176449d841895e3 0x25b62f7896c9277))) (q (q (w 0xdda579c54b09a1 0x24ba57ac4e506c2 0x26d40724af782a6 0x15342b949b58642) (w 0x11f44954af989ce 0x584193447d8906 0x152c4a84afb846e 0x10b420e4afd87e2)) (q (w 0x278c4af4aff892e 0x2c0616e89e3817a 0x392581c0a10c19 0x9c6310867104e2) (w 0xfce2ba83f306f1 0x25160df894504f1 0x175a582c5a509bd 0x2474139495192a2)))))) (q (q (q (q (q (w 0x2f44af4b078cce 0x2c2e05f875c9613 0x105a55bc5f7156d 0x1282586c0c906c2) (w 0x2bac0a084070886 0x10a42d38ad712ba 0xaa425544a187c6 0x8640d242a98bb2)) (q (w 0x394310873a961f 0x1b42588c15f132e 0x4fc2f14b139226 0x10742c783eb01a2) (w 0x9da58ac4970836 0x4f258bc6d10d1a 0x504068413d8192 0x2c6636584188283))) (q (q (w 0x245258dcabb01c9 0x123248ac1950322 0x25344ec448d8daa 0x2c762a8892a8dab) (w 0x2c32539c94f14e5 0x10a42034b0d8d96 0xf142c24b1f87c6 0x125c2f885de9643)) (q (w 0x2c961d6835a9647 0x5b60b6816700e1 0x181e30386a706a5 0x2c9e0888115095d) (w 0x2ca622d847f0955 0x1e3a595c2dd1265 0xa7a596c9b113b2 0xecc4e84b2f857e)))) (q (q (q (w 0x17142d681fa8767 0x85410c818283f7 0x2cc62e58a7493a3 0x1bd61b084810de9) (w 0x1ac2599c50b0985 0x2cd62d2881d903a 0x178a3d3c7a71475 0x270251dc4930b8a)) (q (w 0x193c06f4b3782be 0xf0c1e085de81bf 0x2ce612c86fa8c9f 0x234e42185f911a5) (w 0x2cee2f785f911e1 0x101c20280b50685 0x1bec2fc800e967b 0x17dc2fd8848967f))) (q (q (w 0x213c2f588489683 0x17e44774b3b9676 0x95c37e4b43909a 0x1b6c05887ae968b) (w 0x2d2617c8996968f 0x173a5a5c3ab0b0d 0x119c393c4af0e4e 0x9645a24b4d82a6)) (q (w 0x2d3e2cf883e968b 0x2d4612c82570df5 0x10225a9c2c30f41 0x56439347478e8e) (w 0xf3c5a6472788ce 0x57c1e78ada969b 0x2d562cf878695b7 0x10625abc59d0f19))))) (q (q (q (q (w 0x584257461b8c36 0x249c2e74b5987a2 0x2d7612a810496b7 0x2d7e272854b0de9) (w 0x23221b4c03106d1 0xc925b0c8bb07c6 0x2c3694b638d3a 0x325b2c8af001a)) (q (w 0x4f25b3c46d08e6 0x2dae4458b698332 0xa3c14887dd0f2e 0x2dae5b587dc96db) (w 0x16944758b6d10b9 0x21762d185a7119a 0x2db61e784e506e1 0x130a571c0c915c5))) (q (q (w 0x27c4b44b6f8a62 0x2dc6148879692d3 0x22fc43485a111c5 0x1b5636a80e096e7) (w 0xdaa5bac59f11ed 0xc41b6436b8062 0x2cc62e48b3086db 0x28f2518c8a71461)) (q (w 0x2dc53248219042 0x234e5a088d2947b 0x2aca1b3c02906cd 0x9845634a6584b2) (w 0x2b1e2d68b229567 0x2be250dc5351435 0x98437f42298452 0x214e0ab88528dff)))) (q (q (q (w 0x1c9a303c33f0c0d 0xee450947278592 0x2b160128ac49427 0x11f248ac0271229) (w 0xed41e5447d8772 0xd561dc83548797 0x13722a4c3bb0a91 0x208257cc02f0062)) (q (w 0x20862e385c30b8a 0x17021b6c36d159d 0x143c15a4b2390ba 0x14cc53a450f8b92) (w 0x63c5254b778a76 0xf8c57587469497 0x3944a6827896f3 0x178c2e3810496f7))) (q (q (w 0x23825bec2e105c6 0x2e064348b7f8b42 0x253413a4b8387de 0x59632f8164929b) (w 0x197e29b853114e9 0x5645c2c4810551 0x118c2e74b8788ce 0x1a8e3518a709713)) (q (w 0x2e2e47182ef101d 0xac61588643019d 0xb54321c2551265 0x2e3e2ce880e971b) (w 0x20523a9c5c90ea5 0x167c4044b918b2e 0x2e4a5cac8171727 0x9b25c9c817017a))))))))) (q (q (q (q (q (q (q (q (w 0x1743814b9784aa 0x57401c80e49733 0x1d3e3a7826c9737 0x205a5cec28b1029) (w 0x2d141364b919722 0xe8c2064b459726 0x2e4e33c89968747 0x13e42dc866d069d)) (q (w 0x172c131898c8cdb 0x9ca4c6c2d701fa 0x249426a4b9f85f2 0xd842dc87151743) (w 0x279a5d1c4ed0332 0x17ac46e49e7807a 0x17c44764ba591c6 0x20325d3c8f511aa))) (q (q (w 0x210a5d4c8190bda 0x22125d5c84f0bda 0x22025d6c8dd09ea 0x2eb65d684f109f6) (w 0x24ea5d7c53d0019 0x1dd424083610192 0x1f1c3e787bd0faa 0x274418b493b8fa2)) (q (w 0x1d4c2e4813b060e 0x14c0068301061a 0x263416b826100aa 0x2eba029c1d5000e) (w 0xc5e10183078a6a 0xb5c02a80530dfd 0x2caa029c007131a 0x2dfc45e405584c2)))) (q (q (q (w 0x26340ea8053062e 0x1bfe02a82d7000e 0x22f23a9ca39106d 0x167c45a48379706) (w 0x26340ea8053062e 0x1bfc02a82d7000e 0x1f4a029c6ff0b3a 0x167442240558b3a)) (q (w 0xc5e5b4883885af 0x2da444246ff9082 0x167c2ce88b4931b 0x2e0e21683689473) (w 0x1a125d7c4311645 0x167444d4bb18cc2 0x229c2cb88aa9767 0x2ede2d284d8976b))) (q (q (w 0x201a5dcc0c104ed 0x165c4534bbb8506 0x17a25dec28f114f 0x208617082e31042) (w 0x2eda5decbbd1155 0x1f2a5dbc3bf0786 0x23c13b4bbd977a 0x2f062da8934977f)) (q (w 0x228c1c5859d16ed 0xe341c1854096ef 0x104a2a0cb77097a 0xd842408a9d1626) (w 0xa44449878510f2 0xf042cf888f15ae 0x17ac44b88af077e 0x8b41638a030bee))))) (q (q (q (q (w 0x194142883d04a2 0x227c3f381ad00de 0x24844d24285976e 0x248611682c705de) (w 0x664490828b1079 0x942501cbb7113e 0x17ac2f285850656 0x1941de83c10786)) (q (w 0x280c457425180de 0x1f9c142880704a2 0x150444d85390cbe 0x2ef40d688a30716) (w 0x16b458a4251976a 0xcae2158934850b 0x20821dec2e314cd 0x15061e083830786))) (q (q (w 0x1a8a128c2510985 0x9445d9482185de 0x171c18a42519156 0xf041e185e50c9e) (w 0x342327c06f00da 0x193a20ec41d07d6 0x1072327c8af10ba 0x10761df806d0782)) (q (w 0x227a0bfc17f0349 0x228e5af889b976e 0x201c43c8b691135 0x280e14887850506) (w 0x169c216841d0835 0xa0c1488a031126 0x1072501c3bf0782 0xf0420d82830522)))) (q (q (q (w 0x2eea20ec5a7077e 0xb842f288af05de 0x10bc43c87850d92 0xf0c56b888f083a) (w 0xa2c41e83bf0782 0x228c43c43bf84a2 0x193c1df889304a2 0x280c44b828b0506)) (q (w 0x1bbc26943bf8b76 0x139c11885250ae2 0x1c8c0c143c18a96 0x41453282550d2e) (w 0xe0c16482bd0f4e 0xe2c0368065071a 0x264c18f40658eaa 0x20a4036c8af0a82))) (q (q (w 0x2edc44f81a900ca 0x6b40378283100e 0xa2c41e8239077e 0x1b2032c8ab04a2) (w 0x201c12882390782 0x22ac3f382c70506 0xa2c41e83bf00ca 0x297418f40659136)) (q (w 0x45408884aa80db 0x446164894880df 0x2b2032c0651769 0x80208ac60f0c7a) (w 0x11a42e742018a2e 0x8e418f42518a46 0xe2e0bb82768707 0x1f2a1c6c3610825)))))) (q (q (q (q (q (w 0x22ac4538065051e 0x58411e832680cb 0xf061b08b6c877f 0xdf6296837d0a5d) (w 0xf0e4658b1f1179 0x1edc23b847114e9 0xe6c256441d917a 0x2c7c461452d8956)) (q (w 0x1fdc29c88ee8a5f 0x183e2fb8a4e8a83 0x23cc46b842d1195 0x3d44be80ce8c7b) (w 0x112c2ca40938126 0x3844fe8aec8c9f 0x17242e58a308d2f 0x1c02364c3590b2a))) (q (q (w 0x19403846ef8306 0xc06032830080e3 0xc32122c0650489 0x194006430d80ca) (w 0x1c8e0328a50801b 0x2a120c0650481 0x194121400b80ca 0x5b6032816c8487)) (q (w 0xc1a3aac06516cd 0x194029430780ca 0x1960a0841a80a7 0x6fa0a0c3f90991) (w 0x170c00543f9933a 0x8d454e47858b2a 0x23dc2f688d68f4f 0x17ec2f788d88f97)))) (q (q (q (w 0x4be09780e48fcf 0x1c23f3c7e71755 0xc421048078ac2 0xf945184829805a) (w 0x8e427c891a907b 0x223e2ae8ac690f3 0x224e1ac853d0989 0x225e005800d0de5)) (q (w 0xe54005800d0685 0x34389489b86b2 0xe8c25d489f8016 0x2c1a289348747) (w 0x1d5623984270eaa 0x131a1f5c3eb0b29 0x229e2e288a39136 0x226c455c5c30b29))) (q (q (w 0x25f65758408915f 0x24a4cec5371461 0x158c27040938256 0x1d56236875493fb) (w 0x287a501c89b0981 0x250c1934a1f8472 0x29460d184de949f 0x226a52ec4731461)) (q (w 0x3436d4ac788e2 0x8ac18f4b138016 0x14d45184b1585d6 0x14c45184b678a7a) (w 0x126c2f445318a6e 0x170c5064b6d8b8a 0x2dde27e85b8941b 0x12aa5d5c5350991))))) (q (q (q (q (w 0x17140064bb388aa 0x2d452d4bb58b86 0x2eee5c388bc976f 0x2dfa5dec5770985) (w 0x28e445e4b7f8b3e 0x167c46b4a3996fe 0x167c42648b39166 0xc8c16488f296ff)) (q (w 0x8e44e486eb1226 0x1184425815911da 0xeb41ae432391aa 0x10de1db84369787) (w 0x18625e2c4810825 0x1f6a0a4c14902aa 0x165c53c41558b2e 0x2f1e116832694f3))) (q (q (w 0x16e45e4c5971505 0x2f362cb88f69797 0x21325e7c59711ad 0x8b418f4bd18b2e) (w 0xb1411689d497a7 0xd045e2885897ab 0xc8411b816490b3 0x10d43d44165863e)) (q (w 0x8b43f44bc58f6a 0x2f662cb88ca97af 0xdd2394c3470e51 0x16644704bdb86c2) (w 0x1eda5efc59717bb 0x13945794be18b3e 0x5de0bb84d495e7 0x2f1a040c0810959)))) (q (q (q (w 0x19e42dc4be3858a 0x258445d46798e62 0x167446f473194f2 0x2f3e5e788d497cb) (w 0x23a25f3c2d30fed 0x7140c14be98b2e 0x2fb611c854e97d7 0x22e25f7c8c5118e)) (q (w 0xd2c45d4bf18b36 0x18b6316871a8697 0x1f625f9cab104d9 0x1c525fac7cd0b36) (w 0x166c4044bf79486 0x63c26e4809902a 0x20603e808097f3 0x2a42398c2910e61))) (q (q (w 0x2bc2548c2b717a6 0x13b44434bd3845a 0x17625fdc5e711ce 0xdc40d88325094e) (w 0x2d64092836706ea 0x2ff65e8884a894f 0x2e025ffc1550fb1 0x2dfc41f4b818b3e)) (q (w 0x19e45c687fa9803 0x2054405880309fa 0x232233cc42b086a 0x10ac21a87fb97b2) (w 0xbbc5c98bca9807 0x23b415e882c9797 0x2f944f5892d020a 0x244c5e987f5105b))))))) (q (q (q (q (q (q (w 0x2f2c47989970e76 0x2e433c82ef1806 0x10d41408bff086a 0x2e3440d46798e62) (w 0x1c544a7899705f2 0x210441c84fd0b72 0x19e43fe87c11096 0x1cc421584350502)) (q (w 0xaf44dd81648cf3 0x12243f68ac1104e 0x244c46b85d917a6 0x1c5438f891d129e) (w 0x21fc17784fd0b72 0x1f4442188d51182 0x19e444a875b101a 0x42439884350856))) (q (q (w 0x20220b2c28101aa 0x24b45eb46798502 0x25fc48988b9064a 0x22d45bb81590e3e) (w 0x166c2cc887b0f52 0x1d6e0b2867905de 0x136a404c92d0fe9 0x24742d8862f8c5e)) (q (w 0x1a0c34c88e70a86 0x8b4162832513de 0xc8c1a5880905de 0x22ec33c82ef110e) (w 0x5943ad87b502b2 0xc8c5c288c88647 0x22ec3da846102b2 0x59433c82ef0eb6)))) (q (q (q (w 0xd2e5f08bc48647 0x11842cf8b851195 0x2eec458467982b2 0xd2c5ca82ef0cf2) (w 0xa0419185b7085e 0x2e143e7432382ca 0x11840ac8bf5085e 0x1ef43e6879905de)) (q (w 0x30040b282810646 0x8b4162831e8647 0xc8e19188b28697 0x1e941778b9316ed) (w 0x1e745e287990f56 0x1b9c4978816885f 0x200c2408b770e3a 0x11860ac88151016))) (q (q (w 0x1fec5e58b8711e5 0x10d4217846105de 0x59419183ef0856 0xc8c21a8bff0502) (w 0x2f3c191843517fa 0x9ca0b2c323086a 0x6645cf4323841e 0x2e7c49f85d8885f)) (q (w 0x4ee09d810288c3 0x1b6a253c195094d 0x1f8233cc25904ae 0x20c236dc7f7057a) (w 0x24ca3adcbd314c6 0x129c13947fb85aa 0x244c31b86e704ea 0x1c7c38e891d129e))))) (q (q (q (q (w 0x13f45bb8bf70e2a 0x102422a83491112 0xbbc2cb80bb080e 0x209e57085d8894f) (w 0x22c648e894f04ea 0x2cac0828a670f69 0x1a645e987f513d6 0x23cc05d8ab11162)) (q (w 0x2e4417784a70ed6 0xf8c20781650502 0xf520b2cbff0e62 0x16e40ca84370366) (w 0x26c447e841316ee 0x1a3431c813904e6 0x1cec39c87351226 0x1db44658481132e))) (q (q (w 0xf565c882ef0b2e 0x2f4c3fa80bb1059 0xb2419044a785de 0x244c253482d82b2) (w 0x232417789970e76 0x2ffc1ea881511e6 0x596398828102ca 0x4ee156813b0565)) (q (w 0xc220b2c29102c9 0x5945fe43d5904e 0x167442641658522 0x1cc61778aa6894f) (w 0x235c2cb829111a9 0xb14190416582ca 0xf3c438482782b2 0x22d2438c4ef0a42)))) (q (q (q (w 0x23f645e859d10d2 0x204c4058b5f1005 0xa340b2493f9022 0x96412b871292ff) (w 0x299e1f188b093df 0x3342418b190d31 0x25fc5e6448395be 0x2a9c14888f4954f)) (q (w 0xcc0e1497f92fe 0x2b0604f8bf2954f 0x1b3a58cc2550559 0x1e643dd80530162) (w 0x2d8e3258b62970b 0x23b2245c7710915 0x165c43547718b2e 0x2e4e2cb8792970f))) (q (q (w 0x1c3251ec0531479 0x14c02d40b18162 0xac601282b080b7 0x16e3fa805b0f69) (w 0x1e740298a650df9 0x1b9c52c4b958fbe 0x205c13f87da9777 0x2e7c52585d6978b)) (q (w 0x1a64525c91d129e 0x56c3154bcb937a 0x2f865f3883097af 0x2bca5f3c4f5110d) (w 0x13b43ec4af386c2 0x121c4644bf589d2 0x115e11c845697ef 0x27a25ffc59f11d1)))))) (q (q (q (q (q (w 0x27aa600c15b0076 0x27aa551c0531546 0xfc0df4b85970a 0x276e4ed84da9807) (w 0x1fbc0298b4713d5 0x2e143dd4b478f5e 0x130c32b84da970b 0x2c605887b68caf)) (q (w 0x2e02602caa106e9 0x29fc0cf4b8187de 0x2a1e0a58a86833f 0x1dda603cba10d31) (w 0x2a8c3f84c09925a 0x24b43ef4aa38f62 0x284e50984149817 0x129431e860f1195))) (q (q (w 0x1cc43c7460f8b6e 0x1fda31ec7910ef2 0x167c4704c0d8b3e 0x2f5e0a58bd6981f) (w 0x30463e787311015 0x27aa5f6c2bd17d9 0x1fd4082805b80b6 0xaf460ac2c91827)) (q (w 0xaf46094c17858e 0x39260ccbd3063e 0x16cc4734a07940e 0x5fe109817e9837) (w 0x2caa109cb8306d9 0x16cc528436d84ae 0x27f62d589fc94a3 0x2db2506c5ab1419)))) (q (q (q (w 0x6b45fd4b6d8b5a 0x265616989949707 0xe8a21bc029086d 0x6b400043a388e6) (w 0x118617c84608003 0x4ea051c2fd0145 0x24744004bfb83aa 0x250e4a189c89003)) (q (w 0x2a1a52dc00d14b5 0x9bc53d819f0cca 0x16e02d87f4833f 0x5444a48a8f064d) (w 0x167443488de8ccb 0xa401384d494f7 0x2a3e2d48c1a8053 0x59260dc0b50e15))) (q (q (w 0x2e0447e41658866 0x9d4098875e983b 0x15d421e839b07a6 0x249c48e85250b9e) (w 0x176434f86350d36 0x1a644a785d70a8e 0xdbc2ba439b934a 0x19ac31a84bf0382)) (q (w 0x1a6c34e869f0dda 0x2d5a0e0c5210312 0x150c317436f8522 0x1a0c2d2891d0c5f) (w 0x8e44d2863d0d32 0x1d7e3bc82ef0ad6 0x1e3c490c1991241 0x17dc496896b0eee))))) (q (q (q (q (w 0x1dcc164875f0f22 0x1dd41418779017a 0x307e2188291051e 0xb1c3bd89eb0eed) (w 0x301c5e94c21857a 0x664276892d0eee 0x25ac3c4878f06c2 0x1e442fb8ab70f02)) (q (w 0xdbc60f8c210ebe 0xbbc14787750862 0x1d7e14182910ef2 0x249c603c9070b9d) (w 0x119c4168c1f8d36 0xbbc05e87730592 0x308e14182910ef2 0x253c21489970f11))) (q (q (w 0x18f4301869912d6 0xc6c2b58239134a 0x1e2c3bc82ef0ba2 0x1e3c4908c088c7b) (w 0xf8c41488b09243 0x253c4cb87890852 0x24b43bb8bd30d32 0x18f43c889210b4a)) (q (w 0x16743c68c231842 0xa3c3ba875f0f16 0xa0c148877905de 0x1d7e2c989328c7b) (w 0xa443c3863d0f29 0x24862ce88f28c7b 0x15d422a83c50965 0x28fc14f4c098b9e)))) (q (q (q (w 0x27ac0828b9f053a 0x302429185250fea 0x17642eb847b0a8e 0x253c40089270c6a) (w 0x1a6c34f891d0d1e 0x21ac16489a50d32 0x17fc11c82ef114a 0x28fe18d856b0ba2)) (q (w 0x11d434c8a73096d 0x28fc3da8c1902d6 0xc6c4bf82ef0bfe 0x13ec11c856b0ba2) (w 0x205447980bb110e 0x17fe057870082d7 0x2acc28a821b0351 0x2dbc44d41dd83ba))) (q (q (w 0x101c51fc40d07ca 0x2fda539c8bb0176 0x26c40ca86bf14ce 0x175c2e7852b04e6) (w 0x24744a789270bb2 0x21ac5e986990d36 0x140440482ef0ed6 0x115423684731462)) (q (w 0x23b447982c914e6 0x174440a897f02d6 0x140645d831b02ca 0x1ed423a8a3f12bd) (w 0x23cc2ce88df0a02 0x5944bf816b11da 0x2ec140828d12e6 0x2e0431e88bb0f26)))))))) (q (q (q (q (q (q (q (w 0x25aa0b2c5d10636 0x18bc2eb416b8bee 0x269434c891d129e 0x18be17785a50a03) (w 0x101231ec5cb0019 0x163c2e485cb1136 0x5ec10586149013 0x2314317880a8c2b)) (q (w 0xbc43a9495f8472 0x174e2e984d08ea7 0x2c4251fc46d14b9 0x104a52ec2ef0192) (w 0x169c5bc4a67887a 0x10c40b54a738852 0x2c4606489b482d7 0x1d1a5bccb090f65))) (q (q (w 0x2b844da4747817a 0x1e62570c15f0d46 0x12044104bf79602 0x20863e887cf0f7a) (w 0x2ce20280b30685 0x302625686e506ed 0x1b364fb84590d99 0x9543f58b2b0f55)) (q (w 0x1f9459587a493ef 0xfc52e4c1984aa 0x1eb63ce87a50f5a 0x8e451a89cb10c9) (w 0x308e45886989397 0xa0c4078b8b1621 0x6541cd4b1182a2 0xb7411c87ef128a)))) (q (q (q (w 0x5ac09188dd175a 0x2da44da88db028a 0xa0c4078b8b0192 0x2f423a840d1786) (w 0x17442188b110f5e 0x22040b2803f1186 0x2974141880e8737 0xfc461839b119e)) (q (w 0x4121cdc88102ca 0xaf416382c9168e 0x1b2c1c6439b8736 0x251614787d291b7) (w 0x25221cdca390736 0x1ebc46e82c91846 0x10a43b08b090426 0x1eba109c16507c6))) (q (q (w 0x233c57082c90e8e 0x203c5c58a730426 0x3542e8803f0506 0x10a4440876102ca) (w 0x251451c839b07c6 0x62c33142138b3a 0x1a6434e891d0cd6 0xe6e27a831f1802)) (q (w 0x10323a3cb6301c9 0x2f423a81231786 0x1d1c0a281510f6e 0x23bc11c839b056e) (w 0x22a4470843102d6 0x324177803f10de 0x22244658b6911d2 0xe6c52e88d68737))))) (q (q (q (q (w 0x28e401f8283102e 0x84c44481651196 0x1d8614787da8737 0xf521cdc2130736) (w 0x1c321eac94f123a 0x9544f580b513f2 0x6fc0c783d5020a 0x1a740e0866b0fee)) (q (w 0x8e40a883250d32 0x183c58488ef0f6e 0x10a41f1840f0ede 0x13d40b2803f05de) (w 0x25a41ba41c19112 0xfc3258691166e 0x2fc4a680e48c1f 0xbbc255847b0eba))) (q (q (w 0x8124a6c15f007e 0x2b4c5e1835d0a76 0xadc3fb894d08aa 0x21941908221045a) (w 0x23bc307869d0dc6 0x70446b815f1396 0x22243b788e109ea 0x205c177842907c6)) (q (w 0x84c1418a7306be 0x59406a8a390736 0x30220e0c2130ec2 0x104a109c3b5076e) (w 0x57c5dd439b8ba6 0xed652988950e72 0x702059c0b3080d 0x11ec56b45d390d2)))) (q (q (q (w 0x24945798c108c1f 0x15c423d870515ae 0x139c2a589531006 0x149411c836b0e62) (w 0x15d41e98662912b 0x24743358635137e 0x269434c869d0d3e 0x218c40884fb05de)) (q (w 0x149444a8883113a 0x172c39048958472 0x1bf450b88930b92 0xb8416989eb016a) (w 0x115e39884570fbe 0x1bcc33581d507f1 0x27ac4d280b50d3a 0x1fc4408803f09f6))) (q (q (w 0x8e444a84571106 0x5444b143f984aa 0x231c1f18b791486 0x204c0cc82ef027a) (w 0x10c41fc888511ca 0x8d40a88b8487f3 0x1cec48989a50642 0x1ef42a582ef0bae)) (q (w 0xfe61fc87d70faa 0x1d4a22bc2d513c5 0x18d40df857507a6 0x1a7434f81850cd6) (w 0x1e740a8894913a6 0x1d0c01f84fb08ae 0x8e41778803100a 0x13ec2a189da88af)))))) (q (q (q (q (q (w 0x1774341866b007e 0x149422b831f0d3a 0x165222bc2390996 0x131c1fd84031012) (w 0x1f7a341c25513d6 0x25ac11c84570c5e 0x115e21885a50d06 0x63c1f18b0b04f1)) (q (w 0x136426d8af906d2 0x17642eb847b0a86 0xc7c34c891d129e 0x204c3f982ef045a) (w 0x10c42d2868308ae 0x8d4177850088af 0x115c3dd87d70f7a 0x10c41fc85a50d06))) (q (q (w 0x1a743488c0487f3 0x13b41b08151064e 0x2044405879d007e 0x8b441144579006) (w 0x5444f4450185de 0x220c3d880c9007e 0x8b422b850110da 0x1f945b487ea88af)) (q (w 0x115e22b87f10fbe 0x1e64177815112c9 0x2c2422b87bd0f9e 0x2adc567858b125a) (w 0xfe621883f902d6 0x27dc1f18ab716f1 0x1406218873116d2 0x169434189e30f35)))) (q (q (q (w 0x14045c246838862 0x2e5460c86831546 0xfe416382c9056e 0x174c0e081650506) (w 0x6fc0c7865687f3 0x11843078bee8a03 0x204c442819916d2 0x2c2422b460f86d6)) (q (w 0x2adc567858b125a 0x2fb430744578862 0x21b44ae460f857a 0xc244ec80bf12be) (w 0x8e44d28699123a 0x115c307881111ca 0xaf4174843106d6 0xfc27d850088af))) (q (q (w 0x200a280c2390b4a 0x19ac31a85010c5e 0x8e418f869d0d3e 0x1fcc58087b28a03) (w 0x292c34c8bd31466 0x16940b585011026 0xaf4174843108ae 0x1eec5198bf688af)) (q (w 0x153c39d82351226 0x271a280c2e907e2 0x24743cc860f8d32 0x1f3c2c589d91612) (w 0x18be2188ab7159e 0x8d43cc8b010f75 0x292c34c89a51466 0x1f5c28087d50b4a))))) (q (q (q (q (w 0x10c422b87bd0c5e 0x41414182bd05d2 0x174c0e0816507f2 0x115e2d3895c87f3) (w 0x1f1a1fcc28f07f1 0x1d52280c4e509ce 0x16542e488090962 0x251c19044b187c6)) (q (w 0x2c72317c1510592 0x302437a83c707a2 0x12041b084ed0d9a 0x1a0e2e5889a8caf) (w 0x131c366c50b0b2a 0x169426c84c312ce 0xfc0af86571022 0x1d0c405880d04aa))) (q (q (w 0xbc43de88030ffe 0xed41b482ef05e6 0x2da446846f58852 0x1c8643f88c1101a) (w 0x1d4e462899314e1 0x1d4c16382c913ed 0x1c8437a87539016 0x1eb2411c4290506)) (q (w 0x1a8c15b82c90c86 0x10a439088230902 0x1652321c2830dea 0x98436647ad8b96) (w 0x2ae426184c712ce 0x24ea366c5a509b2 0x1b3406a86f50c86 0x190e21483690506)))) (q (q (q (w 0x247440589b11189 0x29c435186990902 0x1bd615e82e90e42 0x244c5388a9104d9) (w 0x18bc2eb84010e76 0x2ae42a184c70302 0x1bd42d284d909be 0xba415e82831042)) (q (w 0x10a41b48643020a 0xfe42e981c102ca 0x190e2e589388c5f 0x15dc2ac84c11136) (w 0x16a44b584d90c06 0x57c32b482384b6 0x202c4068811007e 0x1ef440187ff0e86))) (q (q (w 0xed417782f305e2 0x24ec3a98720876b 0x24fa3a1c0d5076a 0xb1c34689d91816) (w 0x12044cb86a30e76 0xed449d87210e86 0x2ef430143b581aa 0x1a8e2d2896b09b2)) (q (w 0x174418d8369076a 0x172c45143b58506 0x169c12a85950b92 0x1bd21dac3b507c6) (w 0xc6c1b488210d46 0x1fb2351c2bd0ba2 0xba440687d11796 0x200c01f8ae08deb))))))) (q (q (q (q (q (q (w 0x29c434c8a4b0f7a 0x25ac301892d0dea 0x169c250882906d6 0xaf414186a307c6) (w 0x18bc1da810505d2 0x59406a85d10636 0xed61fc85d30382 0xed21fcc5370981)) (q (w 0x202457343b5851e 0x16940b5881c8ba7 0xda44658b6911d2 0x18be40b87db1112) (w 0x183a258c2550961 0x2c2408287b707aa 0x1cc4474896b0962 0xf8c2d38ab711de))) (q (q (w 0xa0c40b82ef0c5e 0x7040b285d10fb6 0x2e0445e84310ede 0x2912258c28f076a) (w 0x183e465888916d2 0xd641fa8b310b29 0x1304321865e8c5f 0x208c12d8b350c5e)) (q (w 0x2dea317c5a50636 0x18bc40b82ef0192 0x23a42d284df031e 0x222401f815f0c1e) (w 0x22f446b88cb06d2 0x2912307c5d11702 0x232c3078105155a 0xed425888d70382)))) (q (q (q (w 0x197c501460f82ca 0x9542ca85c90b96 0x12841af89cb11de 0x2e0417788bd07c6) (w 0x3542e88283102e 0x169c3ed88d71112 0x1d6c54288ee8c5f 0xf541af86991396)) (q (w 0x22f421483e30942 0xba414188171702 0x1f6c307862f020a 0x7040b280d50ba2) (w 0x12c446b88890ede 0xf620e0c28f076a 0x1ed21dac61d0d8e 0x16a1ecc1511656))) (q (q (w 0x1ed2258c2c70592 0x2ac41ec460f8ff6 0x18be5f288f287b3 0x1a8e43486438382) (w 0x239c5c183610735 0xf94364439b910e 0x23b42ac84c71136 0x16cc0cf84fb09b2)) (q (w 0x192c335839b0996 0x1a6434e86cb124a 0x22943b48151064e 0xbc4170825b007e) (w 0x59446483690c86 0x67e11681c1110e 0x1c04449863d142d 0x27ac16980b5142a))))) (q (q (q (q (w 0x156621385d28737 0x28fc2e9c5c90b29 0x16d42acc3e30ab2 0x12c43fd87b5033e) (w 0xe6c3fa825b11e6 0x67e0e0864305c2 0x17544738a8f10a9 0x21ac46483690cae)) (q (w 0x12c644388a50ed2 0x2d6422a86c913d9 0x103c2da83e30562 0x2cdc04f808f0962) (w 0x1a844a7864b0dce 0x2a744f486990d3a 0x67c16388d502be 0x3541cd87f5045a))) (q (q (w 0xfc13788f3114a 0x96c0e0888702ca 0x190c17882f305c2 0x67e0e087d90d46) (w 0x29fc0dc8bf91705 0x147436242f1830a 0x141c0fb42f38a56 0x173c23481130d8a)) (q (w 0x39c061861305e6 0x8b40a8803513d2 0x150c178860f0737 0x19ac2ec85d7090e) (w 0x253c33e89270c96 0x2f4c34c869b0d3a 0x22943b4886b045a 0xda412d803f11e6)))) (q (q (q (w 0x70444381651192 0x27c42d832088d3 0x1fd460989eb02a2 0x59414d803f08d2) (w 0x3052234c1c1110e 0xbcc2e744b1858e 0x191446a84671652 0x4c43ae80cf084e)) (q (w 0x2fc04785d908f6 0x229443589b501ce 0x103c443803f0ed6 0x249c34c894f07c6) (w 0x1b9c34e864b0d36 0x7044798bd30d42 0x183c2eac16502a2 0xa6c258846904de))) (q (q (w 0x183e0e0825b11e6 0x27ac325809f166d 0x183c53887f50d3a 0x11a42da855911aa) (w 0x70447988870962 0x96c14d81650c86 0x7043ec819f0d46 0x5c17981f8833f)) (q (w 0x3d430586590036 0x5e4da80e70186 0x3d4061809101c5 0x71c00b8bd70ca6) (w 0xbc41cd829f053a 0x175c24484870a86 0x249c325866b0bb2 0x1a74347894f0cfa)))))) (q (q (q (q (q (w 0x8b453186990d36 0x1c0200bc2bd05d2 0x141c4bb800302ea 0xa7c14e80ed041a) (w 0xd40738253013e 0x1a3c4a7864b0bae 0x1a6434e80bf0186 0x21ac0a889c7136a)) (q (w 0xaf4174803f0ed2 0x94c595401b82ca 0x1fd400d82f18f6a 0x21ac4648369002e) (w 0x1f6401f88a50ed2 0x67c082888702ca 0x5e35181c111e6 0xaf4174826f0ba9))) (q (q (w 0x4143ec86a3002e 0x6e0e088f3033e 0x26d4600815f0915 0x1104049812d038e) (w 0x6c2ec829f053a 0x298c34c868f129e 0x9bc4528769045a 0x221c0b287d9007e)) (q (w 0x67c08282bd05d2 0x5c20781c111e6 0x173c1ce86b88037 0x43411b86290c7e) (w 0x39c15880cf021e 0x8342838151136a 0xa7407880ef01e6 0x249c32585d7053e)))) (q (q (q (w 0x1a74350868f129e 0x21ac4e386990d36 0x221c0b2803f114a 0x70447982bd05d2) (w 0x6c3fa82f1081e 0x67c08286a3002e 0x9fc13781c10fb2 0x6e05a8700802f)) (q (w 0x1c0c0828a050aa9 0x8943da805d171a 0xd840a8815b046a 0x105c190831f0bae) (w 0x198431c86990e6a 0x1a14345891d0d0e 0x1da44a089d90912 0x22941778c170192))) (q (q (w 0x2caa049c8bb02ca 0x4b63da810d9562 0x188c34c83d90641 0x258445d80930fea) (w 0x23cc60b88871192 0x5c40a82ef02ca 0x109c58440938382 0xc8446a81510f6a)) (q (w 0xdc20b2c16514e2 0x133c26683551542 0x235450888e70aa2 0x9cc213818f041e) (w 0x17642eb85431162 0x1a7448e894f0d22 0x1da443581650d32 0xbbc4798c170ed6))))) (q (q (w 0x103c4b088bb16c2 0x221c00b88150126 0x1ec200bc6430382 0x24e3d5879d16d2) (w 0x5963da8ab11265 0x67e16a82d30f35 0x1f5a0e0c47b1765 0x165c00b42b1846a)) (w 0x1ddc51e877a85d3 0xb2416382bd0ee6 0x178c7951842 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,2150098839976533167854894152990724),(5,128657491853459),(6,128657491853475),(7,131952268165232),(9,10920940892388331929605),(11,8523808833),(13,1117009816449097848),(15,128450877253388956818538501),(17,153933775577095),(20,196819561537543),(26,10330361346456203501573),(32,193140408490553001469529890820),(33,11275534473),(41,102815948365981),(42,125355600879656),(45,1116995519978504220),(46,14942214005766452543494),(50,4990007617582793537179848369430674),(54,4464580475937247166512),(55,12986944728736519659541),(56,95668115996806),(64,1585320401456996369),(65,128451320029296518781566984),(73,569517102317941753621516615705),(74,1950072933779144723),(76,100065961246871),(81,572019278774394921),(83,1053962173263904832),(84,864753257909059625),(87,990910679572750483),(88,89070442086428),(89,66498890031626627358892166),(103,10256777044239291965458),(104,819742003801809042),(105,963870386419859607),(107,1466492),(109,125357211164736),(111,14056563113100126093320),(117,65289853292827638014066824),(130,1523770),(131,1004422576154566802),(134,1117009817187360888),(136,96718677764131256136867865),(138,207993875130472236912331505668),(142,106179065928810647463260142686384058056708),(146,1585320401322631191),(148,210015244001311),(150,1117009817187057692),(151,10330460425648139870216),(156,3449209),(157,619035913036677177452637946002),(158,3800421132487614578713),(160,1062975420973621459),(164,119686534126683053747314694),(170,11275280424),(177,1582186419313723367543556622385158),(178,1117009818193690652),(181,1121528813870391509),(182,869290396399935622),(187,13208337187766832242723),(188,742796666782169733297973993489),(190,15237276342003666550819),(191,100067035119783),(197,89464348029139843910148101),(198,247607956756579826726766428164),(207,103916398542876),(210,819750800968704162),(211,1035923583082487970),(212,1035927981531660455),(213,1035927981531652258),(224,1585389679212765216),(238,619041354937053045945206636707),(249,49852094148566569341403767552728121356),(253,140202431144114),(256,792728653582663789),(265,31435650401712458776707080),(267,131403183644834),(276,13577312601638340780073),(288,869292046472691846),(289,1085464828318040198),(290,1085473624947933318),(296,14020088508100255383581),(305,120409074065542),(306,2039880),(312,8782540868951955669640180626825224),(322,633902377437122862257838407832),(337,279803768023152512159233417241),(340,4685909895569302077472),(341,855787295844155546),(344,8855193795855399624744),(363,125357211492416),(372,8523849793),(376,83567246286872),(377,123315045777652445849600045),(384,869299743993495686),(387,1067479020399337635),(388,1396185707433091094),(390,1148522920890466438),(391,837737704774410285),(395,58032239762629740198174745),(401,1396176911541395503),(405,9076798001594171441305),(417,108312768168070),(418,13355991186),(419,116009349562502),(421,11806208975237772812317),(422,1116958685869711401),(423,89464679944432381115793433),(424,11953940565911115726917),(425,11953868503918762827780),(427,11953940565911115702276),(429,14228750533),(430,15302492357),(433,179226167279687),(434,179227241021511),(435,3763523139640452431888),(436,1753287),(437,1884359),(438,117109599527069),(439,136904499503128),(445,68177305083945),(446,13429788193594314358828),(448,14942340130748496445506),(449,11806425149670295044137),(450,112710814679174),(453,1396146123537932310),(454,1540287703718486089),(455,120407396073606),(456,129203489095814),(458,128657491853447),(465,77379554463064067738435732),(473,15369609357),(474,2271867584580155762065474714730502),(478,11806353092076055748637),(479,11806425167262682415121),(480,99136086636484344456749124),(481,9187469421997560873044),(485,2292174757820739162940200003551238),(490,8377170021392622209718420572168247),(491,12396716465226405969936),(492,74961259908271119695880217),(495,123159329734800),(496,131955422757008),(501,1126035161202704531),(502,137455464046739),(504,1720444884228038718),(505,279807093712908632553433726984),(508,132506520756420),(526,1053963817161752604),(529,13577880060690558484528),(535,11437553339481406758953),(539,3763460089245669244944),(555,9187451444438664528022),(560,572008833682432038),(562,12987016787980898795549),(574,2150175607069896720337866078683142),(577,29319661174411295019425823),(582,14462814860124271362078),(583,12913288357382577635358),(591,1008928926708973726),(592,628948803854353926367921750168),(593,1144036915530088606),(595,12885729344),(617,13208364209916567019561),(640,92366560895079),(644,1914090322020622378),(647,8744815141316914987162),(649,3800421132487614603286),(662,1585320401457225760),(663,75264044977217303623794774),(664,9150670558377631498360),(672,1067479014090604588),(676,153826074712310752356334116195437035700228),(679,38387564200831634429665328),(682,13503521126143666995246),(683,13503584177088541573166),(691,1144046262788374702),(692,1144045712696983726),(745,1108014715043799218),(750,2105416),(754,1153061708313116862),(755,126455112474729),(767,74961518356394069407768696),(771,207996898847158477818741964804),(772,14499438098204019703812),(774,14647012050793696116740),(776,124521868339641412000743429),(778,262470492037476332792252293159),(779,126033025614159698469126149),(780,14610172612439680614406),(781,1589822351347335190),(782,14351918195407746891782),(783,3481897),(784,3547417),(785,1860034479021023257),(786,11946590269),(787,3219725),(789,14462598659850004201478),(790,3088713),(791,16644866168),(792,2941239),(793,15089787958356128956422),(794,3481969),(795,3514697),(796,3514711),(797,3219733),(800,3252503),(805,3449113),(807,1108008118578200754),(808,125908645748885),(809,3219739),(810,1058443780578132131),(814,3416349),(815,1085497817693896828),(816,3416379),(817,6287740115727710018373574700695556),(818,792333615151501756252408750105),(821,3449129),(822,36574175336292354722398233),(824,3547433),(825,3186987),(826,3219755),(828,15302287460),(830,3416365),(831,3547437),(833,9261319493223376789691),(835,3449143),(838,3547447),(839,3383611),(840,3449161),(842,3547451),(843,3925312312070483527227606915794411110178955284),(850,3219781),(852,3219805),(853,3252549),(855,3252551),(856,9372054006909886062790),(859,3219821),(860,14499618272979467206722),(861,3252585),(863,277332120402588647808542720046),(864,14610298737421724516418),(865,10872832072),(869,3383639),(870,5050891988826425800490963994853544),(871,92369849565224),(873,139648849559678),(874,26296424220598897903583252),(875,864726315578892297),(876,154487692648470),(877,837764093053476908),(882,2892105),(883,3514721),(884,89070912028700),(886,3416421),(887,9150386794763239178360),(888,3449191),(889,126454710026342),(892,117658617004118),(893,105563989098560),(894,100066430959670),(895,64684615363012914997174297),(896,136350314676344),(901,89070643593240),(902,10872832124),(905,123156175143008),(907,3088753),(908,116559105376340),(912,69521499733056581682929689),(913,74357571982444069276713110),(915,4612172460518827106333),(916,8117526748223207784582),(921,986391133604241542),(927,8154447272264659714182),(931,19647332181193240051105800),(935,990909029164744852),(938,74357571995958167096451285),(939,1013430326977323167),(940,1067470223769706644),(942,8191327264458147020934),(943,117112149868701),(944,16711122984),(952,136355548995696),(959,9408924974859540627601),(962,77078097780417056166264979),(977,1130524467246309524),(979,96718234970215894344900633),(982,1108005918950777010),(994,140203505017030),(997,1157562001888608352),(1011,1157562001888378944),(1024,1860020734655848489),(1027,9408924976504311513222),(1028,9261296970277639069883),(1043,11806353092076256993309),(1044,1108004270019068039),(1046,11806479210458210877469),(1047,11437445244293988294681),(1051,1736828),(1054,9150639019984892297336),(1065,1062181872851422762905601449992),(1067,2029312998639262662664),(1068,1540348728828502083),(1070,16712130686),(1071,20805238791),(1072,11584834534455804010531),(1074,11806353092076257017881),(1076,1876180),(1080,111225344823623436009480237),(1082,819684821747048457),(1084,4464621008333759127584),(1095,9408965510005369086167),(1097,125908377247917),(1099,1053968771273293926),(1100,1720444884228071486),(1101,1053968221517553861),(1103,1053965472738410592),(1105,128658230165717),(1107,1148555909394112725),(1109,1148553160681996466),(1111,631423777423040927482622025906),(1112,1022603762377029078334768136247),(1113,15034122336),(1129,1157562000948854848),(1133,1860043277261791305),(1148,792356587398734402421600559159),(1149,12986944727088997072925),(1150,1736788),(1151,13208377720715449131055),(1152,837765198806908986),(1153,36574175475930882816450589),(1154,9445818464106471301265),(1155,1876077),(1156,2150158270771006118228631549427716),(1157,12617924629),(1158,864796144299327633),(1159,129757741818061),(1160,170434436251703),(1161,3547457),(1162,1582191373794258791636246970105860),(1163,25942680003081725013854013281011702741382419578886),(1164,2629929),(1165,4464580475937112850464),(1166,3383607),(1167,2629943),(1168,16643981413),(1169,16710697024),(1170,3383655),(1171,3416445),(1172,3121473),(1173,2150158270771006118235229424582662),(1174,16175112365),(1175,12987070831177568092189),(1176,89464347821972611783745544),(1177,117110606282909),(1178,9076798002144061595846),(1179,2398355985748178763798),(1180,1126035161471426738),(1182,210562785665046),(1185,11843318655411913564192),(1186,136904499298344),(1188,96718234826097956214775833),(1189,12987079838376689066016),(1191,3383679),(1192,38387564232380474274070576),(1194,3121521),(1195,15772459181),(1196,2941271),(1197,1720444882952609847),(1198,9076770979996407218326),(1200,16643981397),(1202,26296534932603932728623129),(1203,125908645748947),(1205,140754200355032),(1206,140204444418241),(1207,12617801876),(1208,136349710483496),(1209,10268639272),(1210,102265454215226),(1212,27038940035551093305113510616247447296829231792132),(1213,959364587500781715),(1214,4990007617582904271696285201252504),(1215,139653010686105),(1216,9408839395470833500310),(1217,9408852906269715611798),(1218,4464621025928092917792),(1219,990912329042010260),(1220,102258675392541),(1221,12986944727638283100185),(1222,72539681711468855488225305),(1223,983112),(1224,96716463916148333144834080),(1225,1445712109395959849),(1226,1062952328209211555),(1227,1720444883154165822),(1228,9371810715761507786807),(1229,9445881521098324631742),(1230,74962293214232306752635000),(1231,136905304703040),(1232,1744450650320982405170890815881220),(1233,115463853326537670055673911),(1235,9076811514592278274246),(1236,10469974044),(1237,8449599696438547857613),(1238,421999318507089066469463952974057493045273),(1239,99135754459968184181399577),(1240,1396172513494884393),(1241,99136086609449551411879944),(1243,3514649),(1244,3088665),(1245,1396148323769245737),(1246,11806208975238712369193),(1247,89464347790447414392070149),(1248,10330505466592283009044),(1249,84628386370159656615223316),(1250,11806208975238779346969),(1251,11806208975238712238105),(1252,12987016787981905764384),(1254,1080992568060772464),(1255,257522660409556646080314417160),(1256,105015307264163),(1257,257511175429753319072771342344),(1258,36573843402994766131363869),(1259,36574175475913290294861856),(1260,1396163717401862169),(1262,99136086640987943144554504),(1263,1582191373794443236556237485244420),(1264,215421214094099937019488895001),(1266,972894630655262868),(1267,99135754568056224639950865),(1268,19647258394216945212899336),(1269,12550774932),(1271,15033852000),(1272,140203907670214),(1273,9076870049840950460480),(1274,10330568524683177787400),(1276,842270998464348323),(1277,3023145),(1278,1148547113099509926),(1279,140203907670182),(1280,111225344855152483302449200),(1281,1062978170289602773),(1283,5679683812952524867488520520015880),(1284,9445881516150924902576),(1285,111225344864159682825420845),(1286,1153061708111863998),(1287,132506520682669),(1289,56827072948294402598061191660564512774),(1291,9224227824150619988131),(1292,9408965512754617630815),(1293,8671001142324062691491),(1294,89464348038150891455676424),(1295,111225344864155832655814697),(1296,42540468498610616470563441856284590112),(1297,77380661308244735987212448),(1298,10957874945921974403120),(1299,111225344855152482161369129),(1300,170979897163798),(1301,38385571736276898901295112),(1302,1582191373794258791633498526580740),(1303,106179065807071620372715647736749119029252),(1304,1117021365079736440),(1305,11806488200064876650521),(1306,99136086609449551411879961),(1307,812148815586628399219605733401),(1309,9445881518899301408958),(1311,9150639026582633226360),(1312,111225344855148633400934441),(1315,137455463973027),(1316,14093884491596093202491),(1317,124830667713696064459989047),(1318,12617678995),(1319,1589806406616612896),(1320,127006882062499),(1322,11806208974139200757801),(1323,11806208974139200626713),(1324,193520556695584),(1325,619044377214654560520776073350),(1327,9150449855053761282196),(1328,89464347903035205851840537),(1329,11806488200064876781609),(1330,11611119763),(1331,1540282205959020614),(1332,864785694038827049),(1333,10330361344806667583505),(1334,812160000843639427809382047752),(1335,38387859353240413342638121),(1336,11806353092076257116185),(1337,75264044954699308843057304),(1338,128657491853436),(1339,1396148323769114649),(1340,1736825),(1341,136353669947512),(1342,10330735150173278904342),(1343,10920940892388331905032),(1344,11806208975238779363353),(1345,68177841954857),(1347,119686534126683053747281926),(1348,89464347821974261319671843),(1349,540417582215828345356596821566431277760518),(1350,10330505461644010881041),(1351,135801967935590),(1353,11806208974137992618001),(1354,17047117950),(1355,1720444884026351671),(1356,130857387352227),(1357,1860056471602651198),(1358,11806353092076122800153),(1359,96717644530287597777657881),(1362,119686534117683002794442758),(1363,96768366002185),(1364,4685981958108927680553),(1365,4685909891718998056985),(1366,4685909891718796730393),(1367,703177749821822150881258446868),(1368,16644464760),(1369,129205166981283),(1370,391851654179504150),(1371,136905372737751),(1372,9187518989085145628834),(1373,2892057),(1374,89464348038150891925479432),(1375,77078097811945552831226054),(1376,136352059293717),(1377,3468379733113528696857),(1378,1764762774112797123438590556241924),(1379,8634107672321068671133),(1380,77380661308244186231382176),(1381,819743653069250706),(1382,10330568524683647590420),(1384,128654404575399),(1385,990910679707459780),(1386,9445881521099733590183),(1387,1121518367436087494),(1388,3023169),(1389,18777536198219978401174215792364224537),(1390,11806353092076257116191),(1391,11806353092076122857503),(1393,84628386433217747979804692),(1394,13221912710),(1395,1126035161202991282),(1396,11806488226453558517792),(1397,609131789255712101706524459157),(1398,12987016787982039982112),(1399,136905171460262),(1400,11806479192865823391789),(1402,99136086636478846428848136),(1403,12987070831177568067609),(1405,11806353092076122742801),(1406,38387564223371075928965168),(1407,9408960997608574730390),(1408,1013428677709766813),(1409,982944339723124794798035222532),(1410,136904701427878),(1411,163281637924902),(1412,1013428677710069917),(1414,15237474523479364001817),(1415,860287595661549730),(1417,1053967671761666148),(1418,11806425149670160785455),(1419,188569935462422),(1420,1126004373065261226),(1421,1589788262325731336),(1423,1121517267924459668),(1424,1153054011731345489),(1425,140754200232062),(1426,14228693133),(1427,12986944721039938265109),(1428,12987079838376621506589),(1429,117109935153309),(1430,93700237207002643710795817),(1431,11584834533905108541466),(1432,138002401026172),(1433,16040943845),(1434,9372067517708566831302),(1435,84628386370172851560062996),(1436,105565130080320),(1437,1157562001888510016),(1438,8117540287063797284998),(1439,9482747939264165445696),(1440,1157562008532287552),(1441,1157562001754292288),(1442,103366308110390),(1444,14093884482798926389303),(1445,9445818447612454936752),(1446,309519165960682791220285775897),(1447,116561118470208),(1448,12886368320),(1449,7084252354570109820987),(1450,116558434115608),(1451,125354527137816),(1452,12986944727637813633041),(1453,1878069771338743868),(1454,1466426),(1455,4685981958111478079561),(1456,1117008714118381652),(1458,1144042962843959422),(1459,9150652539580336939128),(1460,3800421132487614603289),(1461,76772988219047902739619865),(1462,1148548761561784510),(1463,16175161573),(1464,139654687866904),(1465,17047388286),(1466,17046683733),(1467,206716306792489),(1470,77380661402821417538936887),(1471,12885598272),(1472,85),(1473,136354877743145),(1475,16644022339),(1476,14020088505352818630716),(1478,14295720093),(1479,125356540403766),(1480,16644489270),(1481,136349643415576),(1483,12617998484),(1484,13540261456164526620678),(1485,10330613552982870114321),(1486,106115086876726),(1487,1396185707433091110),(1488,1860043827621445670),(1489,4464575984432985858089),(1490,9482747975546706985060),(1491,9482743415871583944800),(1492,9482747950257939415094),(1493,129207985799341),(1494,131956697014313),(1495,1153058408905744510),(1496,2580791),(1497,1585388571379613728),(1498,140204578537635),(1499,75566940483363176556175494),(1500,1396146123604959251),(1502,141303419363557),(1503,1396146123604926483),(1504,8191327264458348740791),(1506,8321941544),(1507,11806208974138261184544),(1508,8121032745),(1510,17046683769),(1511,16644833376),(1512,12885893184),(1513,11806479192865823367209),(1514,36573843402994765124673565),(1516,14362288214),(1517,99135754595085519187116040),(1518,15301836921),(1519,1867897),(1520,103912170799148),(1521,11806208965891655467037),(1522,136354743689336),(1523,1116958685332807721),(1524,15436030054),(1525,97867676278827),(1528,131955623403632),(1529,136352059523192),(1530,1116985073611890761),(1533,5071142199596459437693659790934162),(1534,16644571200),(1535,15435874389),(1536,22065294554938932279296017),(1537,89464347903039054343880729),(1539,1711493760871530556),(1542,11543420972),(1543,15301640277),(1547,1116961435118215229),(1549,959355791273533464),(1550,212),(1551,1445781382856671292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1c05b89eb0f75 0x2de14687db0f32 0xa343ed82bd0f7d 0xb1c18740b7816e) (w 0x1421aac6db061f 0x660fb81f50032 0x178c2f08499100d 0x2d9c3fa40518be2)) (q (w 0xa16216828486e3 0x229451883971255 0x20c21cbc86b0ed2 0x64c0be439b8b8e) (w 0x6240dd417d830a 0x2c52d439d89e2 0x11a65b488888883 0x205a220c3950881))) (q (q (w 0x150c50c448785c6 0x102245c573095a 0x1f72020c07b045a 0x13e4036407b851e) (w 0x13dc444406d8472 0x13364a188888963 0x2b12267c9290b9d 0x156653f81bf032e)) (q (w 0x13222dac90b01cd 0xaf43cf45d5860e 0x2e3445d460b8592 0x109c4c1460f9702) (w 0x2fc06488c916c2 0x2e343e646139176 0x18f62f68bae8c53 0xa3c3e686438fa2)))) (q (q (q (w 0x17445c0860f0c8b 0x2d8421384068caf 0x247405e89d91192 0xb8c23a83210d32) (w 0x2e0445d881511aa 0x1a6431187ce8cb3 0xb8c23a8321163e 0x1f343de87d1017a)) (q (w 0xd5432c8b81051e 0x1dfa32bc657020a 0x1442ad824d133a 0x1463b585e11476) (w 0x171426187591461 0x109c55f424d8b1e 0xf9424984528d47 0x2f45b7824d072e))) (q (q (w 0x173c21f859d11be 0x72c0e381eb01da 0xa7414f831f11f2 0x247433089270d32) (w 0x41417182750d0a 0x195c0ad814b0c1e 0x1fd416388bb08ea 0x205446a861311e6)) (q (w 0x17445c086451702 0x93455885948297 0x20a0f5c0bd16de 0x221c306803b0092) (w 0xf2c360892b0182 0x118c22c8a7704ea 0x23b429282350b9e 0x21ac452876903d6))))) (q (q (q (q (w 0x1a6c493869f1176 0x7240e58b8116c2 0x16b4347829d038e 0x1a6448e89d91192) (w 0xb8c163815f0642 0x22ec5c6810517ca 0x1fd440a88f31702 0xa3c31440498296)) (q (w 0x1f32041c2e3020a 0x2b942ca40c1851e 0x1024238889b0b86 0x1f3c21483e3163e) (w 0x174442e828f0e82 0x167429741c7817a 0x25120e4c5cf08aa 0x27640e381c90a4e))) (q (q (w 0x247449380c1017a 0xb1c19086990d36 0x1d845c0808302be 0x30614787ba8107) (w 0x20e024814b0106 0x124041828f0f79 0x20e3ec827f0093 0x12604182830091)) (q (w 0x130c29b883d0b29 0x2b540d5408384ae 0xc7401982210386 0x188c323869901ca) (w 0x132c1b586a31192 0x2e0440a86131176 0x27c444783688297 0x20c170814a8357)))) (q (q (q (w 0x6ac4738b6f00a2 0x2ad2028cb811176 0x21c0e1814b831e 0x15842bc80710972) (w 0xc342f240878486 0x124c3ab8087120a 0xa7c5d889d8810f 0x3b4043810505c6)) (q (w 0x226c1b0849308a6 0x16b426184c71192 0x6ac47380510b16 0x28fc40a86130ed6) (w 0x2e0445d888716de 0x229c2e888d5174e 0x2e0445d88ed16de 0x2324586888680a3))) (q (q (w 0x28245be88e70b5a 0x1ccc44d4087878a 0x85c2bb82b5098a 0x229c3b580830bd2) (w 0x102041c25516de 0xcc0e1818f027a 0x32457180e5014a 0x16b42d588c911ce)) (q (w 0x12ac23d80870106 0xb8c11081050e4e 0xc9c56f82e105d6 0x244c31086e7105a) (w 0x173c392872f0e5a 0x2294476805108ce 0x54440a8b811176 0x7e2019c7f5058a)))))) (q (q (q (q (q (w 0x44c31586090716 0x38460080370142 0x19f434c891d13d2 0xc9c34e864b0d36) (w 0xbb44438151058a 0x2354309827505d6 0x247449385cf08ce 0x8d419386990d36)) (q (w 0x21ac45287690066 0xb140a888151702 0x1ed447989070fea 0xce4798be50092) (w 0x171c020c2550b29 0xce147803280a3 0x20e29284cf0f4d 0x2c8a043c3af0a7d))) (q (q (w 0x11ec5be41ab8852 0x1b2c31184190387 0x70c57b41c98192 0x2c8c21887d1105a) (w 0xd840e486990dbe 0x1f3c1b489f10faa 0x1f5c2f587c70356 0x21743de8b810f9a)) (q (w 0x190a0e1c5d10fb2 0x1a6c49385cf08ce 0x1f340e185250cca 0xb142e887d91702) (w 0x12401987990f76 0xf3c2118a208093 0xcc02487da8387 0x12604481728067)))) (q (q (q (w 0xcc0f5c27f0fb1 0x93644d83f88487 0xc3616284670105 0x90a1c5c51f1699) (w 0x2f92019c0330506 0x4b445d4243925a 0x125c5be8936825b 0xe5e2d68b810c26)) (q (w 0x9544f58995176d 0x88417181050b8e 0x1bac4898a9d105a 0x1dac5a685171392) (w 0x5445c088bb182e 0x235444383cb88ce 0x16b40968151072e 0x90c4768b81182e))) (q (q (w 0x280a1cbc8f3102a 0xfe62e285c316ce 0x3921cbc3970065 0x90c4794423954e) (w 0x196408242438066 0x47202dc7b500b6 0xc8405280a10076 0x191c34c80e101ca)) (q (w 0x4f40e4819d0336 0x21ac452876906c2 0x2ac449c411d8192 0x13642b184c71136) (w 0x4744738be507f2 0x305c40a81e700b6 0xf2c5c088bb11e6 0x2324479888706d2))))) (q (q (q (q (w 0x2054096815111da 0x285c00d405b9702 0xb8c08282d313d6 0x54449b811d85c2) (w 0x16342c48b2b0f6a 0x2e0445d8c1700b6 0x23cc40a88c90192 0x16e01983970486)) (q (w 0x16a096c4271445 0x474019405b83d6 0x47640a8b811176 0x205430982751029) (w 0x305c1908699123a 0x11410041c99702 0x1ed423381190b9e 0x41414e81c5021a))) (q (q (w 0x82c00140418082 0x173c139850502f6 0x4343da8467014a 0x41414f829d0122) (w 0x1da40f3809f13d6 0xe5c088bb10d6 0x1062d683e30081 0xc0208acd1191)) (q (w 0x72446a8605048e 0x1a3c32e89270c96 0x1a6434d869d123a 0x22ec18d8c170642) (w 0x47440a88f31702 0xe02d87d90066 0x1065c083d91175 0x10400183f917c9)))) (q (q (q (w 0x23cc5c088bb0066 0xa3c001c7d904fe 0x16e5c087cd0083 0x2464ec891f138d) (w 0x101a086c4671391 0x2fea08ec409158e 0x2e3405a8bb71272 0x72612a82d313d6)) (q (w 0x16c2e8885d0066 0x1042e387410006 0x17442f58b228403 0x148c28c86148417) (w 0x90e23385cf04e6 0xa141cbc96b06d5 0x3cc12142858bda 0x1e6414e829f0487))) (q (q (w 0x71c48e868f124e 0x57c19086990d36 0x82c3eb82850fa2 0x1f2401981e701aa) (w 0x103c3ed82bd0f86 0xb8c02d80030852 0x80408280410f7a 0x17442f581aa838f)) (q (w 0x1f6c0e380548797 0x15600182830082 0x1f3a0e3c4311601 0x1ef417180550122) (w 0x2460208201020a 0x1f4404881c70f31 0x276448e869914e2 0xc01987bd05c6))))))) (q (q (q (q (q (q (w 0x80408282bd00b6 0x10402a87cf0fb6 0xcc14180028067 0xce2d680508007) (w 0x4b425981350091 0x109c24b83e31302 0x4fc10e80708083 0x170c4cd85df121a)) (q (w 0x2c2401980410eaa 0xf8c4c085ad1052 0x2a02019c427092e 0x2e642ab404185da) (w 0x49c09740498776 0xd8427484d480a3 0x16e141870080ab 0x21343f182c11035))) (q (q (w 0x8b4158409186aa 0x4b62cb876e824f 0x26c2097c3e51145 0x2d44f541c785c6) (w 0x876118839c8403 0x105420980cd086d 0xd562148ad28563 0xda21cec9c31071)) (q (w 0x270c3d043bb8852 0xa7410685d687b3 0x8540ef420d85f6 0x5c5b941df854a) (w 0x5641628326842b 0xbee2a284d0854b 0x2faa1fccb8d0ee5 0x1a34139829d031e)))) (q (q (q (w 0x2f409144378d2a 0x95c59e412385b6 0x10fe2d883e30b2a 0x173a0e1c15f0385) (w 0x2832267c5250596 0x2132282c9fd161e 0x2d742e9452785ae 0x11cc55480a71036)) (q (w 0xf8c4d3884f133e 0x169c1428ab7163e 0x211c1b58b691082 0xa443be896b1072) (w 0xa3c3e082830ffa 0x14be28684c2850b 0x226c2978b510b29 0x14be203840908da))) (q (q (w 0x226c2858b6913e5 0x131c261883906d2 0x14bc1f283e31082 0x1f0429382850b76) (w 0x1df4141828f0ffa 0x95c59f42858522 0x101c222893904b2 0x2dbc263889b07ca)) (q (w 0xa142e886030ad6 0x13ec53483f28a4f 0x145c29a803f079e 0x130c41c83491136) (w 0xa443be83e5098e 0x22aa297c2851086 0x54c3d0811d16a2 0xde434886e31392))))) (q (q (q (q (w 0x20e401f83cf09f6 0x101c20484550692 0x210c148877d0a5e 0x149c4278b3b050a) (w 0x47614787c10b76 0x226c06882591155 0x2574204849b093a 0x169c25083e3126a)) (q (w 0x1ff44238b691082 0xa0c4b5883906d6 0x1f0414282910efa 0x1e82068c11d051e) (w 0xa0c3fe411d971a 0x12862e48682850b 0x1f02293caad0ff9 0x191c1ec452f851e))) (q (q (w 0x20e4458809f017a 0x10a41f1884501a2 0x1ff417c874b0b3a 0x1df440d85271082) (w 0x167c41f83d992fe 0x21242f58b411686 0xa0c29788d31676 0x183e49c889a8aaf)) (q (w 0x2f43d08467180d 0x18565a78b428c27 0x2f4068c5bf01a1 0x18841ce87c08c53) (w 0x27c309872f051e 0x185431487a101a2 0xa443be88d31686 0x1e845c68b4e81a3)))) (q (q (q (w 0x2d0c06882d6873b 0x344165839c81a3 0x3465a187e30aae 0x3445a1892d05ad) (w 0x10a41cb40d19092 0x2da4297439794e6 0x16a4420839d8ffa 0x25ac2e088470b4e)) (q (w 0x155e4f888468a5f 0x3443be852f1071 0x25bc59c452f8522 0x14bc2148b4e8c27) (w 0xa443be884d0dfe 0x300a30ac2830ffa 0x247413b462989da 0x25ac1fa85948c87))) (q (q (w 0xda45b4855687eb 0x20e43fe87c11082 0x213c1ec884c8aaf 0x210c1b485570d9a) (w 0x1df43e084310852 0x185442388690522 0xa3c3e088490a5e 0x36e06d83d98506)) (q (w 0xfc0a986d901c9 0x206c08e84810192 0x210c3e087fd155a 0x2da4427884702d6) (w 0x20fc1cb88410aae 0x1ff441c83d901b6 0x1f0414882830efa 0x1bea06dc849051e)))))) (q (q (q (q (q (w 0x10a42e0411d94ca 0x131c1a483f282d7 0x34606880da872f 0x36e29e8535014d) (w 0x6fa1eac2f907a9 0x14be01e83d98476 0x15362a6819709ad 0x22fc46681ab11e9)) (q (w 0x12fa2abcb810006 0xe8629481f90742 0x2c1a183470809 0x2b2a1cac395001a) (w 0x28ba04bc0e9012e 0xa7c14e80ef01e2 0x3be23384ce81d3 0x2422083c44d020d))) (q (q (w 0x212a294c185030e 0x16ac455461581a2 0x195e0cc80548c8b 0xd1a32ccbff116d) (w 0x1e3a332c3e70baa 0x25e2341c5b70006 0x5c42e46a39262 0x170c44b46c591ce)) (q (w 0x2f432c46c98b8a 0x1b6e2cb88e68db3 0x1bd61418be911cd 0xfee1f283fb0cc9) (w 0x51e062814701c1 0x199612a82cd04d9 0x1bfe474828b0db5 0x26fa396c2fd1001)))) (q (q (q (w 0x149451347318462 0x1d2e12c897a8e87 0x23ac473863d0cb1 0x1bfc4238be9002e) (w 0x115436c8b1e8c7b 0x239418680830f62 0x57c4f088c50796 0x1964116863d11a2)) (q (w 0x1a0c41588e9057a 0x2fa400b88eb11ce 0x204437f88470f1e 0x2994379430d8dea) (w 0x1ec231ec65906da 0xf2c472863d0486 0x2cb414e829f118a 0x1a6c48e868f124e))) (q (q (w 0x22744318a710d32 0x23a415e865905c6 0x23ac47386831056 0x211c3c78be9002e) (w 0x1fc437a88110dfe 0x17b40194243861a 0x156c29985148067 0x2b241d188970d92)) (q (w 0x3940718145013e 0x7144728883007e 0x26dc34c829d0706 0x1a14345891d0cc2) (w 0xcc46289d90192 0x90c46885ed0862 0x1e3c341830d0fe2 0x239c37a881105c6))))) (q (q (q (q (w 0x19645f4801711d6 0x23a437f8847057a 0x2fa447382911056 0x1b1412a8ae68067) (w 0x16dc00b88eb0b8e 0x90e01986ff108e 0x544116803f13d1 0x1e3c34188830192)) (q (w 0x23ac37a88110522 0x1bfc42385b7002e 0x1fc447482c7118a 0x5c47585c70392) (w 0x211c12185b70d8a 0x1d8c5c687b10dfe 0x23a436d86590066 0xf8c21584068067))) (q (q (w 0xc3611c8a9c8487 0x2722086c1590219 0x263440943a3949e 0x14ce3c887d7118e) (w 0x1daa31ec0bd023d 0x165c3b54659825a 0x1a0e3b787450506 0x12ba362cb810e31)) (q (w 0xfc50e46c982ba 0xf861d383e08db3 0x1dac018802d15fd 0x2c143b146db825a) (w 0xc40178b048de7 0x1bca37ac12d0ed6 0x1dac018802f09da 0x171c245402f825a)))) (q (q (q (w 0xb8c31a86e31202 0x1d1c326864b05c2 0x17c1e7815f01ca 0x14369806900ce) (w 0x1dac00b885d000e 0x17e34180c9025a 0x19e00380050d89 0x1a609682930ed5)) (q (w 0x4b400b80030da5 0x1daa245c007000a 0x122c39e812d052e 0x2ec20646c58df6) (w 0x2da403487408de7 0x1bfe34186f50066 0x8e401f802f00bd 0x1c00286fb0916))) (q (q (w 0xdaa02fc7670dfe 0x132c2b4436b8996 0x15762ae80328ad3 0xca26cc4d90065) (w 0x136c01944df89be 0x137626e803289b7 0x69a270c4e10065 0x132c0d441a78996)) (q (w 0x16ce2d980328353 0xca2d2c5a50065 0x16ac01945b18b62 0x158e2b180328b57) (w 0xca2b2c5650065 0x68c019455f8abe 0x6860d080328347 0xca37fc96b0065)))))))) (q (q (q (q (q (q (q (w 0x132c2f3473d93e2 0x1d063e280328bcf 0xca3a2ca990065 0x2bbc01947479572) (w 0x1ac635880328ea7 0xca3aaca510065 0x132c5c14757966a 0x77626581dc8eb7)) (q (w 0xca3b0ca4b0065 0x132c04946cd8d9a 0x132e26587208127 0xca390c9ff0065) (w 0xfd401946458c8a 0x10fe21f803287eb 0xca282c5050065 0xa4438540338dea))) (q (q (w 0x196401986f596d2 0x5c36986db0df2 0x1c002812d0df6 0x1436786c30d06) (w 0x1b6e32c828b000e 0xa5c385476380d2 0x6b43b186fb0916 0x196400380050db6)) (q (w 0x1ba45ae89328917 0x1415b82c9057a 0x10d407546db800e 0x5640af86e90e16) (w 0x1964015802d028a 0x1c002848b0e26 0x2b5c23e86f88057 0xe8c2318aed08f6)))) (q (q (q (w 0x1964018874d0042 0x1c002848b0e26 0x1b6c19386a10dce 0x664114852f0056) (w 0x287c2ba85030066 0x1a7434f866b0c6a 0x8e436d802b064e 0x1b3c01780670d06)) (q (w 0x142458713079e 0x10a422b4021800e 0xae32c8031005a 0x1bec14a805f0e15) (w 0x1c4c2b5870d0042 0xac37c86590916 0x860338007000a 0xc436986f50e79))) (q (q (w 0x1be436786830cb2 0x8400780670056 0x1bea007c005000e 0x4b400780170516) (w 0x1b0c00280070cb2 0x1b12007c007000a 0x3c0d68007000a 0x1082002c00f00d2)) (q (w 0x3e214800780ca 0x6b43618b690e8d 0x3c37c86d30006 0x165c380801710ba) (w 0xd1c06a8b810e32 0x16c00286fd068a 0x12aa010c70d0b2e 0x1e72015c4850252))))) (q (q (q (q (w 0x944d0402d968a 0xfc35180e2804b 0xbe338862114d6 0x3a2018c36309a9) (w 0x165c4774033857e 0x17e002807080b7 0x912032c0050601 0x143ae4067800a)) (q (w 0x1c6002838480d3 0xd1a074c0050e7d 0x141c840eb800a 0x4b6002838e8253) (w 0x902114c0050685 0x141314241800a 0x98e0028732848b 0x2cf20b6c00502d9))) (q (q (w 0x145db4295800a 0xc060028728857f 0x722059c0050165 0x141ea41c9800a) (w 0xd1e002843e8687 0x1652002c00507f5 0x4ea1b1c3e30b62 0x14e00481d500a6)) (q (w 0x4ee0de81ed037d 0x23c20f6c0bb0485 0x21243c880170006 0x6b42db8293052e) (w 0x27243728a34870b 0x1ce039805e871f 0x277a12ec25d0b29 0x38e07380e3029e)))) (q (q (q (w 0x8ae11582eb0649 0x177a192c2c513ad 0xd7c27043918aba 0xfee0d6800287ab) (w 0x126c12c88af0811 0x168c56b800f15d6 0x10861b5828307c6 0x1f4421082830995)) (q (w 0x210c2db80d507f6 0x604307442192da 0x137c3a385db098e 0x10fe2d184d90e82) (w 0x115e0fd86451135 0x99e1f18267098e 0x27bc0fd8645113d 0xf8c133840906b2))) (q (q (w 0x1bfc141843f06d2 0x25b442183fb0842 0xa2c42141fb8b6e 0x7ec2db88d9002e) (w 0xa3c26587d083f7 0x99e0fd84290506 0x236428588a70b29 0x5c261896704ae)) (q (w 0xa0c14788430e8e 0xda426c85b70516 0x7ec13385a50852 0x233c2ce88d683f7) (w 0x24e402941fb83f6 0x7ec45942678b4a 0x14941188afc83f7 0xa443c5442189ce)))))) (q (q (q (q (q (w 0x18620fdcbcf03f6 0x121654581bf0072 0x210221bc2f9086d 0x122e2d485a70a4e) (w 0x1d82265c62115c5 0x118c257450385f2 0xeec2e043c7878e 0x26e04d85948777)) (q (w 0x149e45680171075 0x243a20ccb170831 0x17b40fd452f875e 0x5be0b781fa8bdb) (w 0x7ea218c43103f5 0x17d40fd442d885a 0x17ee2fd81fa8beb 0x7ea219c43303f5))) (q (q (w 0x17f40fd45f78bee 0x11d623a81fa8bfb 0x7ea2f8c5f103f5 0xf6c0fd447388e6) (w 0x125e24b81fa87b7 0x7ea249c49303f5 0x12640fd4495892a 0xf761ee81fa8933)) (q (w 0x7ea213c42703f5 0x11bc0fd446d88da 0x124624881fa88df 0x7ea0b4c16903f5) (w 0x12ec0fd417182e2 0x12ce25981fa8977 0x7ea25bc4b703f5 0x12d40fd44b98972)))) (q (q (q (w 0x127e252849e83f7 0x18121efc4a507bd 0x129421c44b5894a 0x11e625284788873) (w 0x180a300c4a50c01 0xb1c54f44a5894a 0x1536273854c8c07 0x932041c2c70105)) (q (w 0x13b436c424d870e 0x19c2af85848c0b 0x4dc0b8858580be 0x12ca09bc4b30976) (w 0x22a2044c4b70112 0x10c4452860f8b2e 0x1966145883a8c8b 0x165c4528b23002e))) (q (q (w 0x149a322c8a90c8a 0x1a0e45285fb0bda 0x1a0a22bc3e308ad 0x191645486450b2e) (w 0x57c064861b14b1 0xa2c141883b100a 0x183c45283b9076e 0x57c32c43b78c8a)) (q (w 0x229432283b90426 0x149a109c8770c1e 0x13ec450828b0416 0x10a443b803f0426) (w 0x1f22109c60f114a 0x22943c18213051e 0x183c45282910c1e 0x183c14888a48427))))) (q (q (q (q (w 0xee41db87828773 0x2232109c2131122 0x84e45482130b3e 0xede22784510b29) (w 0x19b21dcc4490c9d 0x84c48b44498462 0x114610989de889f 0x1b02293c2130c31)) (q (w 0x84c516460f8426 0x186e109861c8c33 0x18aa02ec21300b9 0x84c319461d8426) (w 0x18ce10986b88c57 0x24aa1c0c2130701 0x84c33146458426 0x19661098aa48c9f))) (q (q (w 0x2b12331c2131359 0x84c48a466d8426 0x52610981488d07 0x2a1a0b1c21302c5) (w 0x84c1da46a38426 0x1ae61098908876b 0x1562179c21305e5 0x84c29445598426)) (q (w 0xce10980328a53 0x38a017c213005d 0x84c24240e38426 0x12162a184d88427) (w 0x1fe2360c60d0a4d 0x5c11c82350006 0x1b162188b228d87 0x25ba367c15117c5)))) (q (q (q (w 0x1aac30746d98176 0x240a372c3530db7 0x16ac1c846e989c6 0x5c4127833c8723) (w 0x94c2d98594849f 0x3c405081168deb 0x11cc2368b64822f 0x1c4e5b788a28dfb)) (q (w 0x17f40b881690b09 0x1c6621683688b0b 0x1ca60cc8b070c09 0x1142399c3dd0b05) (w 0x24c40c38223045e 0x66401f86050c52 0x5a40b8805e8447 0xb8c4c9838282d3))) (q (q (w 0xb9c56e473f857a 0x3c407986b885cf 0xf560c783d48e9b 0xcf23aec2c51389) (w 0xe420b3c1670606 0x19415643918926 0x1d8648c8628855b 0xb8c0e3891f1379)) (q (w 0x106e216841a8ec7 0x10b61478bcd11e9 0x1a3b3c2e312c9 0xf623b5c59304b2) (w 0xf9c36943d98072 0x1dbe218836d0166 0x1dba3bdc15f16e1 0x8540a887b908ea))))))) (q (q (q (q (q (q (w 0x16dc3bd82910f2e 0x1dee045805e8edf 0x33c31f863b0159 0x1abc01840ad811e) (w 0xc606480c50a4e 0x2b2062c25907d5 0x1441388b270822 0x3940c58a35095a)) (q (w 0x1b9c4328327166e 0x244c31086710d22 0x13bc38887090e1e 0x2b601f8239079e) (w 0x8fa1f5c2371579 0x184209dc1bf0276 0x12a40ab839f0156 0x12e1e6852d0096))) (q (q (w 0x7cc0e6837d0a11 0x1844037810f053e 0x12a2023c46b008e 0x18ca037c2a900fe) (w 0x1aa433a86b7008e 0x1d403b84ac808f 0x11c22d80ab003e 0x1824025835100de)) (q (w 0x1ab42a186a50c76 0x104c1af836509ba 0x166c2cb80cb0562 0x18e43738859082a) (w 0x1cdc4a786950cfe 0x6d44cb873b0e72 0x13f40d981af09e6 0x2aac240840f09f2)))) (q (q (q (w 0x6540cc818f004e 0xa343ca401f8322 0x1a34139801f0fb6 0x165c2dc89970e76) (w 0x7e5558a9b0e2a 0x8fc0c389310c11 0xfe43c34047836e 0x1c545bb88888097)) (q (w 0x1e5406484150d96 0x213414387db0512 0x7c17784810b2e 0x1be07f82aa803f) (w 0x18f203ac5850971 0xf7425c84a301fa 0x5bc0b3833d00ca 0x18f203bc5fd08ea))) (q (q (w 0x5bc03b806701ee 0xf9c075407788ea 0x2ae23385ce80ff 0x230a07bc5fd11d9) (w 0xca07fc8cb0b3a 0x11e41ca403390c2 0x1c6094812d00e2 0x136a087c3dd0115)) (q (w 0xda427041298a86 0x55e1db8452825b 0xca0b3c2870fb1 0x1f8a019c04f009a) (w 0x17ac2fc87f9002e 0x5c1fd87f8809b 0x13602687f48323 0x7363bb82910fe9))))) (q (q (q (q (w 0xe3431980c70919 0x7ce1b08a67082e 0x1fe421885ed1645 0x1f8c5c080170fd2) (w 0x10c42e0423f8fea 0x1fd4145823e84e7 0xaae1dd873c847f 0x1fdc28f80ad1401)) (q (w 0x8e411f815f1702 0x7340c887bb09f6 0x219413887de815b 0x57c38889130506) (w 0x6443dd87f5047e 0x171450142b1839a 0x28040e185170b86 0x1fbc15884fb0472))) (q (q (w 0x1f9401f84fb015a 0x21743f487bb0472 0x5c5c081910ff2 0x70e11f81cd0fea) (w 0x1f8c158c28b0fe9 0x169c0b541c38386 0xa0c3ef416b8fea 0x21743f282ab16d2)) (q (w 0xac43f180170ff2 0x1fac3fa81c30fe6 0x3043f481cd02d6 0x1f92060cc0d0fea) (w 0xa0c3fa416b9392 0x136459986b08387 0x5ae373816a8563 0x1fd411f828b0949)))) (q (q (q (w 0x1a821a8c0c1009a 0x1fdc233811102d6 0x1343f9823f02be 0x17bc3f181910f76) (w 0x73406087f506a2 0x130c28b8ada82d7 0x2e343f0809105c6 0x8fc3ef87e509f6)) (q (w 0x1343f981c30d86 0x1e6c3f181910f76 0x17bc5c087e902d6 0x73406087f506a2) (w 0x1fbc05687e482d7 0xd442f787e302d6 0x1fd4060804d0fe6 0x2b60a88034809b))) (q (q (w 0x3061088209063d 0x29820b5c42715a5 0x157c10f419189fa 0x17840a1849e8387) (w 0x12842ca41438bbe 0x26604c8068839b 0x165203bc2d100ed 0xec228420984c2)) (q (w 0x165c3fb4211806e 0xbb413a404d809a 0x8fe49288fe843f 0x101a13ac2eb0645) (w 0x262a168c3e3084e 0x54c4c2432388ce 0xd96341827686a3 0x15d21bec3e30871)))))) (q (q (q (q (q (w 0x964180439f87a6 0xf360f58814876f 0xdf6205837d0819 0xd0a1a7ca25069d) (w 0x58430e43d3884e 0x10f42564161829a 0x109c49a43dd895e 0x1834066852687f3)) (q (w 0xcfc36d83568823 0x104e1f183d2867f 0x10563d7859d0f6d 0x24743388bb90425) (w 0xbf417f87050e22 0x149411884210ae2 0x84e2a584e70332 0xbf62e789290705))) (q (q (w 0x8fe58a823f0d31 0x132210c2cf0099 0x283c026443d8496 0x65c3b08a5488d7) (w 0x24942694227844e 0x54c58d8322891b 0xd9617f8364893f 0x169c21483e312f9)) (q (w 0x31c49e85d88947 0x25c0fd44898912 0x142617c829c89df 0x3fe0af876701fd) (w 0xe8a28fc8750f79 0xa443be45758472 0x17665ab87948b0b 0x205a2fcc38b1071)))) (q (q (q (w 0x472308c79501fe 0xb0c2fc411d86da 0xa443be811d0f42 0x476145884d01a2) (w 0x17e614580db0985 0x130c28b8b4d1071 0x17e423887a10586 0x1df4426811d108a)) (q (w 0x47614580d10522 0xafc0ea80e900a5 0x95416989eb0b8e 0x17e408e81048bf3) (w 0x3442b584a50b46 0x16dc001411d8516 0x18cc14887748c67 0x1dd2319c11d051e))) (q (q (w 0xb8c15146398006 0x279231dc80f1102 0xdb453285bf0452 0x1e5231ec2dd017a) (w 0xbf21b7c36f0522 0x1de217ec2e3120e 0x1e543c882fd0506 0x11541b7829105e2)) (q (w 0x21742fc81050bd6 0x18cc2db811d002e 0x1b9c4e485dc86df 0x115415e830d0d42) (w 0x13344a445dd82be 0x11542ee87b70576 0x307c1de44cd82be 0xa0c40945dd857a))))) (q (q (q (q (w 0x17e408284550bba 0x18fe2db801710ba 0x1ecc31f859d1749 0x18f41b784cd11de) (w 0x17ac2fc81050c66 0x16dc08e801710ba 0xebc1d88202823b 0x1c40ea80e908f2)) (q (w 0xb4c4f5820107fe 0x3a60af857480e3 0x2e8434c82a50095 0x13b40cc878906c2) (w 0x21741f782ab0356 0x16dc00b87970ef2 0x25542e7404b845a 0x4121b7c5250e86))) (q (q (w 0xdbc02685f905fa 0x217422a83cf09f6 0x41217ec5b7002e 0x283c026804b0ec6) (w 0x1e4410582ab07fa 0x1de4178878105fa 0x5c3cb885d0f2a 0xbc63ca8b570b6e)) (q (w 0xbc417ec28f0ee9 0x217400b884085e3 0x22121d8c5b70b4e 0x24b402644cd8e42) (w 0x2eb42ae87528aeb 0x17e646f8199031e 0x1332319c11d0099 0x13d42788199031e)))) (q (q (q (w 0xd3447644cd8bf2 0x3400583448bf3 0x17b438c86fe8c7b 0x137c1dd8c1c8c7f) (w 0x19d60cc85ab031e 0x1a9645c84fb10f5 0x474261852f0a7d 0x18fc1b486a5068e)) (q (w 0x176c26f85630e42 0x6642d5818f09b6 0x133433a85bf1702 0x57c06489e8823b) (w 0x1c8408e85f8868f 0x130a08ec199031e 0xd361a688ed0a62 0xb2c2338b5b0c91))) (q (q (w 0x2f43da88871386 0x1e4c04f859f1176 0x130c144826d0a2e 0x133602682cd04aa) (w 0x1a3c33f803303f1 0xbe42e787250e5e 0x4ac31545db8582 0x13fc4298309165e)) (q (w 0x1cec39c868d0d2a 0x183c35f86bb0bae 0x176c179851d0a56 0x2322095c2f908ce) (w 0x253c2818b490b62 0xce40e1816c85e7 0x117c45d8123065a 0x173c0e2804508aa))))))))) (q (q (q (q (q (q (q (q (w 0x19ec39281f503f2 0x4ac3da890705e6 0x13426681050582 0x6540c78027125a) (w 0x21ac0da81b3035e 0x66425e80171096 0x23d4479834d0876 0x1e4a091c56b023a)) (q (w 0x29ea095c0c90512 0xfa4248841f084e 0x2fc09588c90b62 0xb6c23781208257) (w 0x21ac02280330f6a 0x11617c80171096 0xcc022816f0f69 0xbe400b884b10d6))) (q (q (w 0xcc48381f88067 0x1a14330829f01da 0x134160812b0612 0x6bc013867b125a) (w 0x66400b884b0366 0xbe409188f3069a 0x212a013c11d11ea 0x247418480170256)) (q (w 0x23cc1a68199004e 0x9e08e88f50246 0x10cc24a80430ef5 0x15e40b484bb0972) (w 0x137402c855f0af6 0x9141b1836900ee 0x11b42e585fd070e 0x79c26188690067)))) (q (q (q (w 0x41447a80171096 0x6b409180270aea 0xd340cc811d031e 0x2ec414f40278bf2) (w 0x11617c82c10612 0x237a03bc9f90e01 0x9e01380ed97ce 0x48647180171089)) (q (w 0x48e478801701a1 0x13ec44580171071 0x2ef41dd412b823a 0x169409084db09be) (w 0x5b606882150246 0x5c0b684f51115 0x4740c7812b01a2 0x9c1458199004e))) (q (q (w 0x13f44448597004f 0xb3c19e4027804e 0xc0c037411d8496 0x16941b188c880df) (w 0x20b2095c5890b1a 0x241c393416d9326 0x5be3c0877d079e 0x29b42a181b109ad)) (q (w 0x173c11085170b02 0x244c4938691064e 0x1bac37086e3124a 0x65627683610dbe) (w 0x161c0d7c5390099 0x6ce110822d0363 0x15fc2a186f109a1 0x1a7449385cf0a2e))))) (q (q (q (q (w 0xf140d983270d36 0x1dd42768195095e 0xda439e8361051e 0x82c21487810f12) (w 0x2d540b787910bd6 0x16dc00b87970592 0x5be3be846702b2 0x1e520cacbab0099)) (q (w 0x1c5c50f41b385d2 0x8c450541b596ee 0x7e60d9877c8387 0x13ac2dc848d0e29) (w 0x16b41b5895c8417 0x293437d42458856 0x232c32b88888497 0x132122c8bd048a))) (q (q (w 0x27ac02642cf8baa 0xb6616c804c85d3 0x5260a480130c19 0x2132179c2e31331) (w 0xe3444443038bea 0x125c23d86cb1196 0x71c2cb83030bca 0x26c4170820b0a86)) (q (w 0x2e7c47b8715123a 0x165c38a891d0332 0x19141e783dc8607 0x15141ec84650062) (w 0x23da196c1530332 0x1c5448e8199173e 0x19c590433d8b2e 0x179423d849d095a)))) (q (q (q (w 0x232c19688ef0be6 0x1e5443780c902a6 0x24941058543067a 0x1c74373871f0ce2) (w 0x217c0cc82771376 0x26c417b82e104de 0xc0c2cb8715123a 0x71c2cb884d09d6)) (q (w 0xc2196c715123a 0xc60cc83d915da 0x2f41b68a650601 0x115400089a90603) (w 0x8c42b7804d0952 0x443380468003 0x18740df81bd0d02 0x5140ae80d900ba))) (q (q (w 0x6105819909d6 0xe601c808104e1 0x19c4492803100b5 0x9dc137885f1376) (w 0x1c5448e83030332 0x13ac38f871d0dce 0x5161a084d48103 0x2f442f980010101)) (q (w 0x1b9c38f86710536 0x9dc4dd81c70e3a 0x26c417b826f10be 0x1c5448e8bb9065a) (w 0x1092040c3030332 0x16b42f4858f06d6 0x150c040847b17b2 0x2fc4d882e10416)))))) (q (q (q (q (q (w 0x1c5448e82770192 0x4ec15040818332 0x141c1eb80f5007e 0x1a04363865306fe) (w 0x17430d861d0092 0x12b429680390062 0xc60cc82f70ce2 0x1a04023856b0001)) (q (w 0x17430e81bf037a 0x11ec018815d01b2 0x150c5dc80810bca 0x19c4347829b0416) (w 0x71c38e86e70e3e 0x217c13b8b9f1376 0x26c417b82e104de 0x24940a28303123a))) (q (q (w 0xcb427581990e2a 0x1e403e81be8003 0x2ecc08f403182c6 0x17a4083833b08f6) (w 0x16342c882590bc2 0xa6c16d80bd1266 0x2d543b9871d0dce 0x1df401887950a86)) (q (w 0x1c7c338820b0002 0x9bc42f89bb038e 0x24744d882f705c2 0x13ac0cc87150606) (w 0x24745cf8bcd065a 0x912000c1990e2a 0x249448e8277017e 0x438a85970332)))) (q (q (q (w 0x13ac2dc859b067a 0xc634c834a8003 0x102201cc54b0415 0x7f402640478452) (w 0x1e60e9804c8093 0x28404a86d1082d 0xe143b8407d81e2 0x7fc026408191de)) (q (w 0x3663438308812b 0x2e6c341836504f1 0x3d616e804c81e3 0x132083c2490099) (w 0xb4c026411f848e 0x51629d804c8277 0x1320aec1e705bd 0x79c0f24163840a))) (q (q (w 0x79629e804c83a7 0x78a0fec2030099 0x79c0f041e383ce 0x7560ea804c83c3) (w 0x14fa0ffc5350099 0x75c026420383ce 0x7660ec804c83af 0x85a02cc1e700b1)) (q (w 0x904026420583ce 0x9060f38a68842f 0x2b42122ca650099 0x2cac026424783ce) (w 0x9c6449804c8493 0x13213cca170099 0xdb402642a19436 0xb76183804c85a7))))) (q (q (q (q (w 0x1320e4c1c90099 0x80402642df92ae 0x2460f380908403 0x13217bc6550099) (w 0x79c0ef40db81b6 0x21e0f3808683bf 0x132002c0050099 0x99c026405380a6)) (q (w 0xc0e3b7804c84cf 0xca038c0710099 0x1dc026403383ce 0x47608e804c80ef) (w 0x482026c3010099 0x16dc26181e78b3a 0xeac1d784048603 0x21045b48284860f))) (q (q (w 0x112c1b5883915ae 0xc042868307014e 0x16142c7828f0f82 0x10c42fd85b7002e) (w 0x107c1e284ee8603 0xd7c1b486b306e6 0x112c22289870a06 0x13ec3fe82b1020a)) (q (w 0xd24250889b007e 0x131c41c828305be 0xa3c3e085850b1e 0xac62db80170862) (w 0xeb409d81d503f9 0xa541ca85cd0756 0x79a0fec58f080a 0x5c41f83010562)))) (q (q (q (w 0x1c8a180c5fb0b6e 0x20cc22582e31222 0x128444d8ba906d2 0xa0c16f82710d62) (w 0xc1e21887e7098e 0x20cc39f82831751 0x1f9c21687dd0942 0x10140ca86fc8613)) (q (w 0x167447183070612 0x4442188699123a 0x1f9c3cb88bf0fba 0x163c18087b9085a) (w 0x2f42188406860f 0x85441f430988ea 0x3d43af8308865b 0xcee16e84c28613))) (q (q (w 0x17ec2db807f03ce 0xaf45a9433d87ca 0x85422a89868683 0x145c0f285cf16ca) (w 0x1d5c261871905be 0x1a6c493859d0242 0xaf411c873f1322 0x23dc21687dd1752)) (q (w 0x17ec09180170606 0xd2e14185f70b6e 0x167c22a89870659 0x145c06d87250b9e) (w 0x213c2db84c30a06 0x1ff42db81e70b4a 0x17ec1a5884d0506 0x91437d40db8b7e))))))) (q (q (q (q (q (q (w 0x36c15b834112de 0x1ff43e08aa9109a 0x17dc2db81230506 0xa3c2fd834b109e) (w 0x4a60c7812881b7 0xfc42d282b10b29 0x48400284370e76 0xd0437d859d04ae)) (q (w 0x167c1968309016a 0x17dc2db812305e6 0x17ec426884f01b6 0x91619e85948243) (w 0x48414242b1860e 0x5c5ba41218bf6 0xcb62db8121050b 0xc1c369833d148d))) (q (q (w 0x22fc05d8309016a 0x5c47b885d065a 0x17ec09180db0242 0xac206dc5f70b6e) (w 0x95445f83090522 0x41400b885d11ee 0x16dc2fd812301b6 0x4862db82850bee)) (q (w 0x912142c5fb16fe 0xa1441f85bb0602 0x954090884f109a 0x17ec09180db020a) (w 0x9cc06dc5b70bee 0x486145884d169e 0x4842d283170761 0xa0c2c287c10ffa)))) (q (q (q (w 0x852090c28b051e 0x484122c0170d8a 0x28aa06dc0db0b6e 0x167c47e41218192) (w 0xa162e3826684e7 0x17b45c086c511f9 0x2d5a06dc0db0ba2 0xe0c34c891d13b2)) (q (w 0xc0623488ca8563 0xc1e2db80171645 0xf8c04f86971111 0x232c1e1864b0dce) (w 0xc343b3869d0d42 0x205c3ca88ef02be 0x36c18385eb0c66 0x16dc00b885d07de))) (q (q (w 0x232c0af87668613 0xc2421488170f2a 0xfec14887db01b6 0xc262db82910f2a) (w 0x21741cd81c90209 0xe3a186c5b7002e 0x23bc282888906be 0x1154319841d0556)) (q (w 0xc06d815f07de 0x2174148879507f6 0x1edc16985b7002e 0xc5e18683090576) (w 0x276434589b714f9 0x2f418b83c30192 0x1edc171815f0006 0xc2415d88170f2a))))) (q (q (q (q (w 0xfbc06d8291061a 0x1d9c43e43098b6e 0x3d4136430d9006 0x231a196c79d062f) (w 0xcb417187670546 0x36c0af82bd061a 0x4142e381c88547 0x96420583490546)) (q (w 0xda439e8021016a 0xc03f82950852 0x16dc00b885d0612 0xa4418b87728393) (w 0x306a151c3b70392 0x7260e482a30176 0xa12151c2bd0ecd 0x18ea142c2570276))) (q (q (w 0x1ecc1a484570b3a 0xa8c3d583cb06aa 0x57c0018285020a 0xb4c3ce82910ee6) (w 0xc242db81c904ae 0x18ec46e41c981b6 0xd541a484570b3a 0xc362db80030796)) (q (w 0x119c16485dd01fd 0x226c4538938862f 0x2e3a196c4c705be 0xcb45ab830d062e) (w 0x36c12b8291061b 0xc242db801710ba 0x217418643178392 0x36c0e485b7002e)))) (q (q (q (w 0x1c2a0e4c2910612 0xa5421a830d8042 0xc5c0e4859304b2 0x220407488dc8393) (w 0xcb603f8594862f 0x41412a85c7050a 0x16dc00b885d0392 0xb242ce83168393)) (q (w 0xbc400182ab08aa 0x16dc00b885d0522 0xc2406d81c90c66 0xda42148306850b) (w 0x11c423b89cd0a0a 0xa3c15587b305a6 0x18cc2db801710ba 0xc1e14280db0392))) (q (q (w 0x1412184c59d0611 0x11dc1c78b1306be 0x1ebc44082d308e2 0x115414283070612) (w 0xbc4001815f051e 0x72431985b70522 0xff437f400381b6 0x7243198003098e)) (q (w 0x2e3a001c28301b6 0x1e4207fc61101fe 0x182c5c780ff0e7e 0xaec30841c9820a) (w 0x72608281c90f6e 0x24e3d280930ee5 0xa1640b83010f29 0x3fe0e480ff05f9)))))) (q (q (q (q (q (w 0x71c407859d102d 0x2e3a178c699123a 0xbc40498611077a 0xa3c17ec63905e3) (w 0xc062db81050522 0xb4c03f87850619 0x5c42e80db08f2 0x171449c43078b6e)) (q (w 0xc241d783068613 0xc1e2db801710ba 0x11041f1850b0285 0x2c18641438b2a) (w 0x50c2e18bb5062f 0x41414180fe8287 0xc15b813b01ea 0xc1c1d5835503ca))) (q (q (w 0xc241488143028a 0x36c2db801710ba 0x18e405e81c881ff 0xafc14780530506) (w 0x794001858f04da 0x51418383ab06aa 0x217418482910286 0x3fc06d85b7002e)) (q (w 0xa0c0e4863881ff 0x1d642e380bd051e 0x5141aa80ff0b2a 0xc1c0a181e50756) (w 0xa44184800301b6 0x3fe2db801710ba 0x36c0e4836b001d 0xa0c05e85c70006)))) (q (q (q (w 0xa3c31c8bb504e2 0x5c42e8291061a 0xbc2007c5b7016a 0x3c1e580930576) (w 0xa3c14182710c72 0x2d405e830d176a 0x414148800301b6 0x165413685b70b8e)) (q (w 0x3e2db801710ba 0x10a423c83a90811 0xa0c1804143963e 0xadc2ca85c70006) (w 0xc2400780f50286 0x36c2db801710ba 0x16dc17e81048287 0x280c1358142828b))) (q (q (w 0xc242ca85c3001e 0x3fc2db801710ba 0x4ec029807e801f 0x182c14240ff8b1e) (w 0x50e2db81450c72 0x5bc29980e91005 0x50c23385750bba 0x36c14280930c16)) (q (w 0x16dc31c81050636 0x3fc14182490287 0xa4400783e3051e 0x5c42e83090006) (w 0x50c001400f8b6e 0x10a41b58aea8287 0x16520a2c3e3163e 0x50a0e4c5c701fe))))) (q (q (q (q (w 0x3c3198003028a 0x217418481c901b6 0xe14185b7002e 0x1e543b9816f0bb1) (w 0x92418d800307f6 0xe14880db0b6e 0x95c12c82910619 0xa8c40c40038006)) (q (w 0x3fc46681050506 0xc0c2c983e507c6 0x5c148879711ee 0x2cda007c0030b6e) (w 0x1a74325888b1216 0x36c18d82f314e2 0x10b43ee82910f2e 0x5c00188f7057a))) (q (q (w 0x17240fe40ff8b6e 0x80403886d300a6 0x36c07f8105171a 0x16dc00b82831032) (w 0x5c54a40718006 0xa54222859481ff 0xc00780ff00e2 0x3e2db801710ba)) (q (w 0x99c13c82e102d9 0x17740f341438b96 0x1ee42338143020a 0x3fc038800f05a6) (w 0x1f7406d88f70636 0x5c1418819085a 0x79a007c0030b6e 0xc0c15181050d9a)))) (q (q (q (w 0x20644458b6906d2 0x1e5c21687dd0506 0x3c21488cd0522 0x5c00188f70636) (w 0x3a4445400f8b6e 0x167447185750246 0x1ee423382910f2e 0x23dc00782b701ea)) (q (w 0x5c001842d0fba 0xe06d85b70636 0x20e41a186df1391 0x2ab442083e30852) (w 0x41442782830ffa 0x54c426846701a2 0x1acc4d9400f8b0a 0x1dac01f834306be))) (q (q (w 0x2ab442088390852 0x9243e087fd0b26 0x3c3d0828f0506 0x34414885850916) (w 0x41400180db109e 0x174c358400f8516 0x21041b4883916be 0x213c2de842907ee)) (q (w 0x2b8a038c0d10ad6 0x3fe0a9894b1576 0x1c407f83b10b81 0x1ff42b58467094a) (w 0x213c0688585109a 0xa2c14187a1013e 0x3c12a8b8d05d2 0x2702007c00301b6)))))))) (q (q (q (q (q (q (w 0xc8c3e080719576 0x20e41e7828f02a6 0x3442c2884d0f42 0x27c00180db0516) (w 0x1c44e44123817a 0x127c02687a080e3 0x20e406483cf007e 0x21343e087fd1082)) (q (w 0xc06d80d10b0a 0x48c58f8283051e 0xc309404d8516 0x2c8a091c28b04da) (w 0x13409183ff0c66 0x3e00785d101b6 0xe2c5a689071089 0x3442c287a11072))) (q (q (w 0xadc16c80f5109a 0xe06d8003001e 0x23f2007c96f0495 0x36e2d0804d8006) (w 0x36c607800310d1 0x2e0445a4003809a 0x36e0eb8514809b 0x1f5a091c00d062d)) (q (w 0x174436241438102 0x1dd20a2cc1d0bd6 0x1e0414780030096 0x15ac14580d10bd6) (w 0x11f4405404b828a 0x24bc0cc81970ffe 0x8b40af862916b2 0x1a84373869d0cd6)))) (q (q (q (w 0x147434c891d10be 0x1a6c49385cf0a56 0x5b616484670c06 0x5b4401882f10f9) (w 0xc3018699123a 0xaac31c8093050a 0x168c2db804b07f6 0x5142b5828b01a2)) (q (w 0x2e342e885eb0356 0x279c336404b8506 0x1a740c281870d22 0x89c1b089e913a6) (w 0x147c276815f0c06 0x200c3bc87ff1016 0x18e4142822d0ec6 0xa3c00182ab0572))) (q (q (w 0x15ac14580d10b46 0x16dc0258105028a 0x17442f582830356 0x23da025c291183a) (w 0x33410f41458b3a 0x5b614580d0819b 0x17dc02585b70489 0x6ae14287da82df)) (q (w 0x5b62b5816f02d9 0x107a0b7cb6b1031 0xf8c2148b1f0382 0x27a41a380bf119a) (w 0x222c350803f0dce 0x8b416388190c06 0xc14180bd0fba 0x217410a88f7085a))))) (q (q (q (q (w 0x16dc00b879702be 0xa2c068804b0522 0x11420e0c16d0ad6 0x186417581b9030a) (w 0x214c05689e90c9e 0x1a84116815f007e 0x19ac3258699123a 0x222c16286030d3a)) (q (w 0xa0c40c800310e6 0x1e5c47b85b7002e 0x7043dc816d0522 0x15ac14580d1002e) (w 0x5c03d804b0b6e 0x16dc025828b01a2 0x1e404a404b8ad6 0x30c05080e080f7))) (q (q (w 0x96405a826c815b 0x6e6109800282db 0x1ee41fd82970ee5 0xa4c2db87a1002e) (w 0x1c250809a8383 0x10a41f184a312ba 0xa2c3d0409b8b4e 0x7262db87b9002e)) (q (w 0x1e64049836b0135 0x1cfc3d7879f0382 0x2e043d487b70b3a 0x12c3d9828b0f42) (w 0x24e3ce81c10f32 0x1a7421f8691146d 0x2e0400186030f52 0x17bc2f687a10f6e)))) (q (q (q (w 0x7043cc804b0f66 0x75e04981c90ee6 0x131c453818107e9 0xeec3a3874109be) (w 0x7040eb88690b46 0xa0c20a80930392 0x26a43da40938522 0x8460d40938126)) (q (w 0x2520e0c0bb016a 0x98425082ad020e 0x41e21084c903aa 0x1e540e4c9d91195) (w 0x79e14588f483af 0x28422d8aaf03a1 0x181c37286730c36 0x83c0bd85070d4e))) (q (q (w 0x70c0fa817906a6 0x62c1d084bf043a 0x624278852110e2 0x19f432e82c51702) (w 0x1a74335869b0dda 0x8c4152869f0c6a 0x5ee56c8a0082f3 0x13ec47b85250c06)) (q (w 0x12c47882311116 0x213c001842d0fba 0x213a0c5c8f503ce 0x5bc3ab41c38516) (w 0x23341b4828302df 0x10b405e847505a2 0xda40b741d18096 0x15c20b7c04b119a)))))) (q (q (q (q (q (w 0x19ac31a81bf0252 0x2524292869d0d3e 0x8c442e86ff0f96 0xfc27d82c50862) (w 0x273c04d81048253 0x13ec06a881902de 0x222c01f804b11e2 0x4a4141836b0fba)) (q (w 0x12c47882311116 0x24c001842d0fba 0x70c10a81c303a2 0x23d40c5814511c6) (w 0x24a04dc8f516e2 0x27c05e89c102a2 0x5160a883248253 0x290204dcbcd0135))) (q (q (w 0x24a0b7c2310a4a 0x1fc059418b88ea 0x70e2918b888167 0x24a059c0b30125) (w 0xe0433b40b98172 0x79e523822883a3 0x7d60aa828b0fb1 0x26c3ec82910c71)) (q (w 0x7d60fa87c1002e 0xa2c3e041fd82aa 0x8062db809b002e 0x80414586390f81) (w 0x24cc04942018b6e 0x85605e8092841f 0x212210ec0171095 0x904424421f82de)))) (q (q (q (w 0x87c4264241845a 0xb44069421f9072 0xe4204bc135012e 0x8745d341358b8a) (w 0x876025856b0bfa 0xa7c0e780f303a1 0x11cc4d540f3853a 0x124404c8452839f)) (q (w 0x74620184c68133 0x91604d8bc9002d 0x24a124c4710125 0x96c3d6424b8592) (w 0x99e32f88ee84b7 0x9ae5e4804b11e5 0x6b427685011109 0x9ac1bd88ee8527))) (q (q (w 0x2eb402580ec84d7 0x10dc39d8a9681db 0x16542e581050582 0x6b440a81a50302) (w 0x26c13e83e50096 0x137c0258531035e 0x69626c855f0a86 0x5a214bcbc91561)) (q (w 0xa5425b84db0342 0x1d603a84270af2 0x119c0a980df0b9d 0x27c05e80bf0126) (w 0x2aa05ec40700d2 0xb6c28180930e4a 0x100413e826d102a 0x1e4c01f8075017a))))) (q (q (q (q (w 0x41416084c703da 0x16541dc85cb088a 0x9ac0d28369052e 0x9142b586150136) (w 0x6bc28b875b110e 0x3b4025853107ca 0x27c07f40ab9792 0x24c3c9826d08ce)) (q (w 0x4145c68289059a 0x43a06fc48108c2 0x1bc156806702e2 0xcc166805902fe) (w 0xce0d78537171a 0x39416d810b0125 0x1a2c04f89b704da 0x4145cf8121008a))) (q (q (w 0x1e4c01f80c90066 0x6b406f82890086 0x14c40d788870136 0x9c019c04b102a) (w 0x1624547812b102a 0x185413580ab0b1a 0x12c3ad82450ad6 0x9b2013cbc901da)) (q (w 0x19e2638401066a 0x7b43c9803f0179 0x16c41b183b9088a 0xca055c3e5110e) (w 0x13742c48a8f031e 0x12c1b488c909b2 0x2f616081048067 0xcc1b180ab0b96)))) (q (q (w 0x8742bb829700ce 0x145c0d78531004e 0x9142b5861504d6 0x2f24076804b0eb6) (w 0x19e0bf8514804f 0x2f2407680270985 0x91427d8922804f 0x267c5e480270bf2)) (q (w 0x9c5e485f9048a 0x2a60548848804f 0x1bac48e862101e1 0x29405082ff0dbe) (w 0x32407f8aab15ee 0x52c4670902 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992183720534057),(1,2039852),(2,1031441426817392684),(3,609131789255712101706524459154),(5,128657491853459),(6,128657491853475),(7,105565733945408),(9,10920940892388331929605),(11,8523808833),(12,49851485795126144171606686325478227984),(13,1117009816449097848),(15,572023679639806007),(16,89070240276505),(17,153933775577095),(18,212945636025510547506212257796),(19,139652271775785),(20,196819561537543),(21,14094897809208430526495),(22,103366307266588),(23,589386340951789948401060592039356545531908),(24,15200409884800330309661),(25,23204026056412703099882299078758057866297554550825),(26,10330361346456203501573),(28,4686017992406457573417),(32,11806208974138932191257),(33,11275534473),(34,38388006724525521289560086),(35,7969952822022749978770),(36,846773498378551340),(37,2040049),(38,15302557796),(40,1261042532360593416),(41,75565907353110007013204012),(42,13208413748961638686758),(44,112160656171053),(45,16107118704),(46,1823983139865886726),(47,11678236816),(50,106115691405456),(51,75566645439072126056595623),(52,999917878962176150),(54,4464621008333893500969),(55,8080543202379509874847),(56,279803768724151291762180300820),(57,11678236689),(58,2854830263308770819373152312477346859416600672),(59,74960300700122579140018220),(60,102816082649132),(61,8707709982337003806764),(62,26296719386516826498449427),(63,14295916706),(64,16107511920),(65,37783101264017565820493849),(67,1080994218402095149),(68,9445732885817342435424),(72,105565599014957),(73,1277980),(74,1062952877965000748),(75,66498779211523657947078752),(76,5071147160726861759037939098255456),(77,2080894),(81,572019278774394921),(82,2576175533993244645301423370903577),(83,1053962173263904832),(84,1080969470732140585),(85,22655717604267926678062655129844156094366601412649),(86,10330568512039062544403),(87,990910679572750483),(88,89070442086428),(89,990910679572824092),(91,689086481209557020),(92,117108257234972),(94,102262970490925),(96,1441212908016468015),(98,137455464013971),(102,1396163717603188767),(103,10256777044239291965458),(104,136902083477568),(105,963870386419859607),(107,1466492),(108,1896085266071216150),(109,9224444023324233981996),(113,46524318627693204784707841249490567172),(116,279803768724151304958199013401),(117,14161297554),(118,125352379490345),(119,14020088508101597437981),(121,427412266665269416948591183847394459795485),(122,12684861484),(123,9482743452705223475296),(130,1523770),(131,71335072925421716334993452),(134,106390084321065883868340253),(136,96718677764131256136867865),(138,207993875130472236912331505668),(139,703177749821822151431014260755),(142,77380144655278989422886956),(143,132503030800428),(144,38386604771975918021410824),(145,1053962173263577153),(146,1585320401322631191),(147,1080956273908129837),(148,84632666357075923513450521),(149,1112506214002770006),(150,1108016364579504230),(151,128658230124755),(154,9445881516150118727776),(155,633898146012286766470004523104),(156,3449209),(157,12685107244),(158,3800421132487614578713),(160,1062975420973621459),(161,16107044904),(162,36574175475913289288097817),(163,10330424396301230874644),(164,27038940019217373397434599910185845447625615228934),(165,752148971224752150),(170,11275280424),(171,75566940523918666772398258),(174,864795044787486765),(176,14462684238689358585862),(177,1062952877964754988),(178,1117009818193690652),(179,136352394838056),(180,106114550341728),(181,990910129817288800),(182,14295728275),(183,111225787599524400567001129),(187,13208337187766832242723),(188,18777394204012222819145922218060619782),(189,97020466474680590499651632),(190,15237474508084322050083),(191,100067035119783),(197,121510329843740),(198,247607956756579826726766428164),(200,89464975092333711976595481),(202,129207985799212),(207,103916398542876),(208,96218475946086),(209,100616522457190),(211,783718705347706983),(212,819750800968704103),(213,7896026211049047818343),(215,132507057823788),(216,9445818459157528182828),(217,83571407069208),(218,36574175502952481117708329),(220,41374797544344336082350565050001072134),(224,117108861214785),(225,14020088508101597700156),(227,11437445232199628939305),(228,11437945164194061410329),(230,74357387474467635791880370),(231,8449581680390569566304),(232,125908914184341),(233,1053944578863022125),(234,102815814148140),(235,11437945179591385006135),(236,129205167022124),(238,619041354936859388411511070823),(239,860291444153532461),(240,1053937981793255469),(241,1053944579064422445),(242,130307497500716),(243,1126035160867315858),(245,136351723749416),(246,120960709206169),(249,465527215438967893095715708206660276731929),(250,11275272232),(252,105563317854232),(253,8191345279406278180960),(254,1376296),(255,130307900350508),(256,136900473192488),(257,1080994218401955885),(258,131403116462125),(260,1126035160867233955),(261,544996034964021289),(262,14094726672420107149359),(263,117110606282780),(264,180759195041038193900940091401),(265,21104030014091577094719889767741464582),(266,14295408668),(267,106114751643692),(270,141303418388576),(271,111230030706445723722162217),(273,49183545469678380495379195807093956631),(275,255037713387343281610289389593),(276,13221773458),(277,11806425149669825175584),(287,34155991790787105546231855),(288,1080969466973888553),(289,990910129816936596),(291,128654337433645),(292,121510733455388),(293,85770296107069),(294,1085496168426414285),(295,77380144655278989489872992),(296,14020088508100255383581),(301,1108005918950777015),(302,1126035160867201187),(305,120409073926299),(306,2039880),(307,1067479020398936176),(312,125908377247788),(313,1736829),(314,1396176911742722095),(316,9224227824150619906092),(322,7896026202251075575849),(329,131948442607657),(336,8671001142324062609452),(337,37782141889192402234900505),(338,11806353092075317469213),(340,4685909895569302077472),(344,37886081115649022617438360089280307241),(359,1031444174589943852),(360,990910129816895584),(363,125357211492416),(364,12953559084),(366,1067479020399255596),(367,15772459052),(371,11806353092076122890271),(372,12550570028),(379,1058443780108345388),(381,13208377722364784074822),(390,89070643593281),(391,102258943959085),(401,12987070831176628543513),(405,9076798001594171441305),(406,1126035161068486818),(413,125908712448044),(415,32040223973972566092587012),(417,124829560837039681943593015),(418,13355991186),(423,2292179711696147517866733505642521),(424,36574175444402937182527513),(427,11953940565911115702276),(429,14228750533),(430,15302492357),(433,1126018118638256230),(435,3763523139640452431888),(436,1753287),(437,1630311),(439,309519165813086324480763338793),(440,9150652539580336504876),(446,74961518342873924005691489),(449,11806425149670295044137),(454,1540287703718486089),(458,8634067138275356352716),(459,567010694132073417445858476040),(462,616552174718539640525700988953),(463,111225344855152481691631633),(465,279803768724151304958199070752),(473,15369609357),(474,277327586008310771481005129734),(478,11806353092076055748637),(479,11806425167262682415121),(480,99136086636484344456749124),(481,9187469421997560873044),(483,12987070831176427577376),(486,136347495350312),(489,1022603460071787194532265156663),(490,1108016357062533159),(493,132505178579040),(495,114912656490593),(496,131955422265485),(501,732891939128577146498091982856),(502,137455464046739),(505,279807093712908632553433726984),(508,9076798001594171441248),(520,14456693229382109350876470473903882244),(521,124829523934498703456821303),(524,3468379737511575207958),(525,75264709069012260095574112),(529,84631301388137586630008854),(531,119311441764448),(535,11437553339481406758953),(536,136903762026592),(537,119311307055200),(539,130872787748330411039088695),(540,1117012018962038881),(542,132504104607788),(548,36574175336290705454956569),(551,3166831053069703132748883200831401373210902534),(552,163424709612943488351884935172),(565,132506520682540),(566,121510733455456),(569,121510330736736),(570,121510330343520),(572,995415378107793505),(574,2150175607069896720337866078683142),(577,29319661174411295019425823),(578,135253218680934),(579,819723306264944699),(580,572004985592864793),(583,12913288357382577635358),(584,122610245099616),(585,140202699612256),(586,122610244640864),(587,140202699579488),(588,140202699120736),(591,37782510891611376148725768),(595,12885729344),(600,68177842020457),(601,9445732885817342951520),(602,1157561459783762017),(603,9445732885817342558304),(604,9445732885816805687392),(613,130869799033477313912315924),(615,14020088508101261893661),(617,13208364209916567019561),(620,135255903748198),(623,135253219131494),(624,1108016363505762406),(641,15238118560218256728119),(644,11585127268431583174698),(647,8744815141316914987162),(649,3800421132487614603286),(659,1783450743219552262),(660,2150158270166174178968100162125830),(663,15369740493),(664,9150670558377631498360),(672,1067479014090604588),(676,153826074712310752356334116195437035700228),(678,13208377720163478659113),(679,38387564200831634429665328),(682,13503521126143666995246),(683,77375901575322080635060249),(684,3300651863962746514136990435403236947538280452),(686,140203907735654),(687,132507191599206),(689,140203773485158),(690,140203772993638),(691,1144046262788374702),(692,1144045712696524903),(698,16175112236),(706,136902083084312),(722,16712130662),(725,17114783846),(728,16577650790),(729,16577388646),(730,10331023455865977118728),(745,1108014715043799218),(754,1153061708313116862),(755,92367097765991),(758,141304358969440),(760,141304358903904),(762,141304358510688),(764,1117024657037140009),(765,141303955857504),(766,141303418986592),(767,74961518356394069407768696),(768,1157564758855516257),(769,96718677692073662367473689),(770,89464311009554755215458329),(772,14499438098204019703812),(774,14647012050793696116740),(779,126033025614159698469126149),(780,163424709428498565612926271492),(782,1765436344710070278),(783,3481897),(784,3547417),(785,1860034479021023257),(786,11946590269),(787,3219725),(788,89464311009550906924777497),(789,1841997538375368710),(790,3088713),(791,16644866168),(792,2941239),(794,3481969),(795,3514697),(798,128657491853511),(800,3252503),(801,227052842434582),(802,262470491963644309505084358662),(805,3449113),(808,125908645748885),(812,14610105065593773359110),(814,3416349),(816,3416379),(817,51513588684945884393682256584855855129),(818,12953542804),(821,3449129),(824,3547433),(828,15302287460),(830,3416365),(831,3547437),(835,3449143),(838,3547447),(840,3449161),(849,14610114065644726198278),(853,3252549),(860,262470491963644302907209203716),(864,163421989087109479419942584324),(866,1153058408099725408),(868,12986944727638283067409),(869,3383639),(870,5050887033439343558613345137655910),(871,11806208965891655442457),(874,26296424220598897903583252),(875,864726315578892297),(876,117110606160025),(883,3514721),(884,36574175471427283189080093),(887,9150386794763239178360),(889,990910679573102745),(890,137453047832678),(892,117658617004118),(893,105563989098560),(895,140754200232038),(896,136350314676344),(902,10872832124),(905,132506520862933),(912,140203907137638),(915,4612172460518827106333),(916,31132533358964879061712921),(918,1860056468783751209),(920,89464680084042320296747013),(921,77380144857966260683677792),(926,140203907399782),(927,37783101291024319775170601),(929,111225787599528249327460393),(930,130854165962854),(931,9187370361500409806950),(933,117108324352147),(934,2150123604822501335320604474130436),(935,990909029164744852),(937,136905170927718),(938,108863933407334),(940,1067470223769706644),(941,136346489118761),(942,11806208975237772714009),(945,3800322045599231090729),(947,26296534923596183718068249),(949,74356907868122320521814168),(957,62870636657588969543925896),(977,1130524467246309524),(979,96718234970215894344900633),(1011,1157562001888378944),(1028,9261296970277639069883),(1043,11806353092076256993309),(1051,1736828),(1065,1062181872851422762905601449992),(1067,2029312998639262662664),(1070,16712130686),(1076,1876180),(1084,4464621008333759127584),(1100,1720444884228071486),(1101,1053968221517553861),(1133,1860043277261791305),(1149,12986944727088997072925),(1150,1736788),(1161,3547457),(1165,4464580475937112850464),(1166,3383607),(1168,16643981413),(1170,3383655),(1171,3416445),(1176,89464347821972611783745544),(1178,9076798002144061595846),(1188,96718234826097956214775833),(1191,3383679),(1192,38387564232380474274070576),(1196,2941271),(1197,1720444882952609847),(1200,16643981397),(1203,125908645748947),(1207,12617801876),(1208,136349710483496),(1209,10268639272),(1210,102265454215226),(1219,990912329042010260),(1220,102258675392541),(1223,983112),(1233,115463853326537670055673911),(1239,99135754459968184181399577),(1240,1396172513494884393),(1243,3514649),(1244,3088665),(1245,1396148323769245737),(1247,89464347790447414392070149),(1249,84628386370159656615223316),(1256,105015307264163),(1257,257511175429753319072771342344),(1258,36573843402994766131363869),(1259,36574175475913290294861856),(1260,1396163717401862169),(1262,99136086640987943144554504),(1268,19647258394216945212899336),(1274,10330568524683177787400),(1277,3023145),(1280,111225344855152483302449200),(1283,5679683812952524867488520520015880),(1289,56827072948294402598061191660564512774),(1300,170979897163798),(1304,1117021365079736440),(1305,11806488200064876650521),(1306,99136086609449551411879961),(1315,137455463973027),(1316,14093884491596093202491),(1322,11806208974139200757801),(1323,11806208974139200626713),(1327,9150449855053761282196),(1329,11806488200064876781609),(1333,10330361344806667583505),(1334,812160000843639427809382047752),(1335,38387859353240413342638121),(1336,11806353092076257116185),(1338,128657491853436),(1340,1736825),(1341,136353669947512),(1343,10920940892388331905032),(1345,68177841954857),(1348,89464347821974261319671843),(1350,10330505461644010881041),(1353,11806208974137992618001),(1355,1720444884026351671),(1364,4685981958108927680553),(1366,4685909891718796730393),(1368,16644464760),(1369,129205166981283),(1376,136352059293717),(1377,3468379733113528696857),(1393,84628386433217747979804692),(1396,11806488226453558517792),(1397,609131789255712101706524459157),(1400,11806479192865823391789),(1402,99136086636478846428848136),(1405,11806353092076122742801),(1409,982944339723124794798035222532),(1415,860287595661549730),(1420,1126004373065261226),(1423,1121517267924459668),(1426,14228693133),(1428,12987079838376621506589),(1432,138002401026172),(1433,16040943845),(1435,84628386370172851560062996),(1445,9445818447612454936752),(1446,309519165960682791220285775897),(1453,1878069771338743868),(1454,1466426),(1456,1117008714118381652),(1460,3800421132487614603289),(1462,1148548761561784510),(1463,16175161573),(1467,206716306792489),(1471,12885598272),(1475,16644022339),(1480,16644489270),(1481,136349643415576),(1483,12617998484),(1486,106115086876726),(1489,4464575984432985858089),(1491,9482743415871583944800),(1503,1396146123604926483),(1504,8191327264458348740791),(1506,8321941544),(1507,11806208974138261184544),(1508,8121032745),(1513,11806479192865823367209),(1514,36573843402994765124673565),(1517,99135754595085519187116040),(1518,15301836921),(1519,1867897),(1520,103912170799148),(1522,136354743689336),(1528,131955623403632),(1529,136352059523192),(1530,1116985073611890761),(1534,16644571200),(1547,1116961435118215229),(1550,212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a206fcab10ddd 0x9e5e480ed004e 0x101a076c9d10629 0x3c61f2843308da) (w 0x22ec36c816d0e01 0x43447640ff92c2 0xef435086e70aea 0x2484049810511be)) (q (w 0x23cc07f80f50276 0x212c1408815110e 0x22ec05d80f10512 0xdc426140ff92c2) (w 0x3fe4798be501fe 0x2382086c5fd049d 0x125c04d410f8b2e 0x306060855482e3))) (q (q (w 0x16d20d2c5f10135 0x72c00c41b7836e 0x29540b086450c4e 0x66193814d15f6) (w 0x620a6c2d50125 0xefc17386450a36 0x8d418f82e5054a 0x5861c4824c8033)) (q (w 0x2db452386f5161d 0xda41f187130b8a 0x1c842d5855d0e7a 0x9c0d685f90eb6) (w 0x7860f082b4804f 0x17a122c3db1695 0x15e425c808b092a 0xb4402c80330abe)))) (q (q (q (w 0xccc09a846d05b6 0x130c389826d0086 0x23cc2ba821d0512 0x9141ae8ab10fb2) (w 0x124403a4059843a 0x4dc2bc80330b62 0x100c2618531026a 0x2ac41ae80590802)) (q (w 0x87412287d911e6 0x1661b183688067 0x17e435804b10cd 0x1d63c9804b0f21) (w 0x22e0f281ff0245 0xed209ac4930135 0x12c3b241ff8732 0x12c442421d8ed2))) (q (q (w 0xf41f54245910e 0xf3c2928888849b 0x1bca127c5730ae2 0x92c2e7426b8866) (w 0xf82125c45508ea 0xc07f4295810a 0xa5e025853081ff 0x6c2100c28f0401)) (q (w 0x98402941b1823e 0x98600b855680a7 0x277214ec58d0ed5 0x30c03e42ab89ee) (w 0x88e276822280fb 0x26a14cc0030531 0x16bc04d42ad8b8e 0xaf62d6809a8573))))) (q (q (q (q (w 0x26a15fc5c30135 0x16ac04d42c18b8a 0xb562f7809a85a7 0x26a172c5f30135) (w 0x157404d42e78616 0xbce2ad809a85e3 0x26a17ec5610135 0x159404d42ff860a)) (q (w 0xc0e24e809a8603 0x26a182c49b0135 0xc4404d43078626 0xc2e2b1809a8613) (w 0x26a188c5ed0135 0x126404d43138bea 0xc6e2f2809a862f 0x26a18fc5e10135))) (q (q (w 0x177c04d43258bc6 0x26e2f4809a866b 0x15a219ec5d10acd 0x174418c43418ba2) (w 0xd1e2e886008633 0x24a07dc0fb0125 0x46c04940f981f2 0x3f607e80928237)) (q (w 0x24a16dc2db0125 0x424081409381ea 0x15e084805681eb 0x11e2081c10902e5) (w 0x4240ae41738212 0x249417d81f28213 0xcf20aec3610d96 0x137c26c821b1666)))) (q (q (q (w 0x106a0f9c5a50096 0xda21a5c85d02e2 0xc2c19a84e102e2 0x10d41ce877c869b) (w 0x23f421488411072 0x21a1a9c28316fe 0x12c260840b0a16 0xd760d6820086ab)) (q (w 0xd7e5bf88fd086a 0x29c260835503c9 0x144419e82c11136 0xf9c3a3825f0b2a) (w 0x137c10d804b0012 0x23f4214836909b2 0x86e1a985a516fe 0x165455682c1014d))) (q (q (w 0x259c40d83590a16 0x1ff436684c70986 0x1df442087550302 0x137c26c8431086a) (w 0x10a41b483530b4a 0x86a0c0cb7f11fa 0xd7c0c086fb0ca2 0x213416b8b7f11fa)) (q (w 0x29c22288088303 0x60412a85d306c6 0x86e5bf88fd07c6 0x6fc2a1818f0ea5) (w 0x140c17c866712a2 0xf8c0e7821b1036 0x1bfc3f381f306d2 0x2dfc47e859d108a)))))) (q (q (q (q (q (w 0x213406885250302 0x1ff4001804b0482 0x6062c286d70506 0x20e401f83cf072d) (w 0x213406885250b0a 0x2114001804b0482 0x27d20c0c181094e 0x2a40c041f3813e)) (q (w 0xf8c1a540a98096 0x1d245b481b91082 0x16145bf88fd106a 0xdac41c884d01a2) (w 0x6fc4fd821e8303 0xa0c3fe81990302 0x139c001804b0482 0x2a441c803f01a2))) (q (q (w 0x84c3fe40a98b0a 0x2a442e85a50b52 0x213406888350e92 0xa4410085850006) (w 0x14c07e82b28153 0x1032029c19f03aa 0xad2068c0b90316 0x9244c340fd81ea)) (q (w 0x67e23689868303 0x101a0dcc0b90485 0x2e621980b90316 0xf8c213817100d1) (w 0x21604283de80d3 0xf601e822f10a5 0x23ca10dc63d09b1 0xafc10d40bd817a)))) (q (q (q (w 0x21a210dc2d30582 0xc6408641d183a2 0x2582030c06300c2 0x2f92086c59b0096) (w 0xae419a421f852e 0x29e09180a6845f 0x205a0d2c1a5045d 0x11a117c7db0416)) (q (w 0x2ec006800b01d6 0x1a005c46d0866 0x23ca006c4270b62 0xb4c18f404797ba) (w 0x97e2cb829681d7 0x15ac479826717b9 0x23f423682678096 0x165c10f42d7821a))) (q (q (w 0x43447e846d05ae 0xaf41fc410d8096 0xaf419a421f82e2 0x100c1ad42d782e2) (w 0xcf60a6826c8633 0xd4e10a834b84aa 0x39c07081750421 0x702108c09f0382)) (q (w 0x268c2dc435584f2 0x1a7448e894f0272 0x4e617780170d32 0x6ca1aac35505d1) (w 0x13820d9c0bb0252 0xb4c18582bf00ce 0xaac3168b7680cf 0x5ec3d342ab807e))))) (q (q (q (q (w 0x20c476417b846a 0x121c418435b91e6 0xd96179851486bf 0x35412c82570619) (w 0x1964581844e861b 0x26e42dc42f585ea 0x5dc0de436d806a 0x33c30683610326)) (q (w 0xab409d8354819f 0x4ec13f835e8277 0x6f614088168327 0x95413689d50299) (w 0x1d8c275822d1062 0xa0414688170fb6 0xdc6186826c86ab 0x237a1b9c2150099))) (q (q (w 0xdfe001837b821e 0xe0617082ef0275 0x237a1c2c29106f5 0x8041bd43898b2e) (w 0x2202100c1ad070a 0x180c34f863502de 0x8043e983850f1a 0x237c02588dd06fe)) (q (w 0x203c17182b086f7 0x62c16882831186 0xe14026837306f6 0x12c46e82010fa6) (w 0x8061bf82c711be 0xdcc100833d0209 0x43e08788e10cf2 0x1b12100c0ef11c1)))) (q (q (q (w 0x1a6c49388e101de 0x12c46e8235064e 0x1e3402682c502a2 0x43c1bf88df070a) (w 0xc42026cbdf002e 0x13402588dd0402 0x544193869b124e 0x43c16283850f1a)) (q (w 0x12c46e8235002e 0x1361bf8bdf11be 0x2112077c3cf069d 0x23841c4804d0516) (w 0x43e17f8324809b 0x132100c2ff063d 0x2a442542838b3a 0xb4c15f834c8563))) (q (q (w 0x854049826c869b 0x297a1b9c30d069f 0xc2418d437b842a 0xdee049837a86ff) (w 0x23cc1c2c3110d89 0x1342cc8283106e 0xbf617e837e8713 0xc7c156828106bd)) (q (w 0x11cc005437f85c2 0xc461888ba68017 0xe2e01f8a070c51 0x48e16082bf0245) (w 0x20c218ac3170629 0x27c36a438f829a 0xe06064838105d2 0x101a1c8c14d041d))))))) (q (q (q (q (q (q (w 0x1e4a1cbc18b042a 0x28c21cdc00301fe 0xab4087439d857e 0x1a404b84b6821f) (w 0xc2c16b409782e2 0x11cc2368a31057e 0x23220b8c427012e 0xb5e05f80c900d2)) (q (w 0xe86239846d1461 0x10cc15f800b0f45 0xab458c43a98176 0xf9c07a43ab859a) (w 0x16541578317026a 0xb341568255064a 0xafc53a43ad8626 0xc2c18f43af8582))) (q (q (w 0x25a1d8c2d3057e 0x81204bc42708e6 0x3aa102c0f50012 0x12c40940eb8602) (w 0xb4c2ca43b7902a 0xeee0548bfc8773 0xa0c3ca829111e5 0xdcc41b43bd97be)) (q (w 0x3bc4444373909a 0x23bc2788521045a 0x246a077c04b0312 0x3bc47984f30c4a) (w 0x13410a8373045a 0xe240af830d106e 0x3be14183bd109a 0x11e1418003008d)))) (q (q (q (w 0x12c47984f317a9 0x3bc023817911de 0xa0c426876d10de 0x7f41de8389009a) (w 0x119c16485ce808f 0x96412b822881df 0x11c0d6897282f3 0x6241ae89208313)) (q (w 0x11e5ef804d008e 0x23ca0c4c33d06bd 0x11c2ce82298516 0x802023cbdf009a) (w 0x2d34443404d855a 0xa0e02588ee8403 0xa1c0fe42c991e6 0x165415e8438867b))) (q (q (w 0xb04182832486bb 0xb041ce4325857a 0xe2616d8b9686e7 0x4418439d842a) (w 0x7f616681fd077b 0x18ba1dfc28703e9 0x11c00b82b10516 0x104c0eb404797be)) (q (w 0xf2e418891d05f2 0x205a1ebc1c10df5 0x5c15843d98796 0x32e0658410802f) (w 0x3da11dc23b073d 0x42c07240f78bf6 0x1a2c33089b7053e 0x32409089d90d0a))))) (q (q (q (q (w 0x472085c2f9007e 0x23c08a406580ca 0x64412a81b6822b 0xe9c042411d8c52) (w 0x48625e8046810b 0xd8a0dbc575008d 0xa7e02384271012 0x59a158c2ff0759)) (q (w 0xc1438941678b2e 0x86c26c833506d2 0x58416982f105ca 0xab41b1439f808e) (w 0x25bc4ba43a784aa 0xeb610a82e902da 0xa7c1a489af103d 0xc64167416b82d6))) (q (q (w 0x73c1a2816b08da 0x103c213800d06ce 0x6420b5c04701aa 0x38c1ba818f003a) (w 0x75401f81750306 0x209443e86f906ce 0x2d740b5814714d6 0x27c0a38a6b000a)) (q (w 0xb6c0b2401d808e 0x173c28e86b881c7 0xd408b8931078e 0x145c20080aa822f) (w 0x130c38984c70596 0x221c03888ed0aea 0x2fcc04f801b04ae 0x54c23380a51192)))) (q (q (q (w 0x12e2055c047102a 0xcbc2268049052a 0x5a413c82b3042e 0x68423685cb00de) (w 0x754083807705ba 0x2fc06c4049808e 0x11ec079841f0d26 0x9444ad8899084e)) (q (w 0x1cbc39d88c90256 0xbe421b810b0146 0x23b402481050586 0x2d44438575000a) (w 0x11c00d825702ea 0xcc2be81368093 0x131c23683e50802 0x23b407b87130986))) (q (q (w 0x80c2614033808e 0x11c2b583870726 0x73c2e9863c80df 0x109c1f185b1001a) (w 0x151c509400d808e 0x18d4128823b0ae2 0x1934365872d124e 0x3244fa86470c92)) (q (w 0x8c429282cb007e 0x354037800c80ef 0x3600d8257016a 0x6fc3a686190089) (w 0x151c11d82510e62 0x2544388872f0cce 0x41417c84370686 0x2d844648427001a)))))) (q (q (q (q (q (w 0xcc292823100ee 0x5d412b80490596 0xfc5f9809f0036 0x6b41f780ab110e) (w 0x20540718769004e 0x1c9408b400d808e 0x191c32d86670dbe 0x140c01f846702a6)) (q (w 0xbe43b482a908fe 0x4ac443846702a6 0x11c40a8027014a 0x11c38988ec808b) (w 0x133c1e987248093 0xb440cf84550092 0x7ea024c427102a 0x115423d84b3066e))) (q (q (w 0x1d0c267895b078a 0x10dc388872f0e76 0x12400d82690066 0x42c5b088c9084e) (w 0xb340828045110e 0xfbc00682b705b2 0x38c40a8027035a 0x2b04038400d808e)) (q (w 0xce2338153110e 0x95c1dc827106e5 0x11c5f9801b000a 0x60c18081e2808b) (w 0x63c1a68049825a 0x27c00d885704ae 0xfc0228bf300df 0xc4c158888702e2)))) (q (q (q (w 0x205406a803305ae 0xce1cf88ed05a6 0x11629282b70401 0xdcc44d87590991) (w 0x4bc02383b90582 0xc4c55883290762 0x5c401f806f008e 0x11416b8313110e)) (q (w 0x23b401982d9059a 0x38c00682d3073e 0x3540b38597102a 0x3e1b8800e801b) (w 0x80a019c2150126 0x13641ac82f10616 0x11c16984c3098e 0xf941f681e6808b))) (q (q (w 0x9c416f80a70582 0x1be02382d3098e 0xdcc1b14077802e 0x114263836906b2) (w 0x16426c40a3808e 0x16617881610436 0x5c425830d0145 0x354006859700ee)) (q (w 0x1de4b7870c801b 0x1d3a051c16d042a 0x270c1a48455013e 0x72055c2ab06a2) (w 0xf6414d82e903e6 0x19c431b80a30156 0x1c7c38e872d0c42 0x205c06a85b90e2a))))) (q (q (q (q (w 0x15d447784f902da 0x760238889007e 0xeba03bc16d00ed 0x1406b859504e2) (w 0x1f6c00e82d300ee 0x7602382d9050e 0x5842818b311061 0x36616d80a28157)) (q (w 0x28d42a183d5037d 0x8c4444824f007e 0x19c431b863501e7 0x16e438f871d0e36) (w 0x23bc0558362820f 0x18dc31a80f301ae 0x1c7c38e871b0ce2 0x222427e8b770e2a))) (q (q (w 0x205c00f88cb0b62 0x11a055c0470fb6 0x19941ec410b96de 0x1f6c54185b90e2a) (w 0x185a08bc0d5050e 0x1ad40178187009e 0x4dc1e283790d7a 0x131c08683490802)) (q (w 0x27c01f85fd0986 0xbc38f404f808e 0x23bc22485b9030e 0x205c08b809f009e) (w 0x22243ed8a8301b2 0x41a017c2870156 0x55a027c4f905a6 0xb0409a846d07ca)))) (q (q (q (w 0x3ac18b877a8157 0xe942c784b90086 0xecc23984c90816 0xccc1d88a751136) (w 0xa1c13683310652 0xb4c055831301aa 0x11ec5614043808e 0x63c19a82e11196)) (q (w 0xd3418583b106c6 0x122075c2d3057e 0x232c0648857031e 0x1c340758a75012e) (w 0x2ac021809f016a 0x1f6c444803f0626 0xb4c15880d5050e 0x23bc02780d7102e))) (q (q (w 0xa1c3ed802f073e 0x1ba00ec01d01b2 0x84417488311466 0x1c7c48986210456) (w 0x54425888890b72 0x3542ba803311de 0x11c42688f3102e 0x29c42818698805f)) (q (w 0xd8c59880911062 0xc3400f88cb0b62 0x131c1ac884d05de 0x1c0c0604043808e) (w 0x2a5c106805d0396 0x1cd4244815b0a12 0x1a1c3b386990cc2 0x75c41883d90d0a)))))))) (q (q (q (q (q (q (q (w 0xb4415b814d1196 0x1db406a8215001e 0x4342b5884d05de 0x11c26188170086) (w 0xf2c14f81c8801f 0xb141908699123a 0x354086800f02a2 0x130c42682ef061a)) (q (w 0x3e02388170086 0xd8c38a86231195 0x80c258850d0b72 0x131c1ac800f11de) (w 0x2134177830d0986 0xbc4798047102e 0xd640918362801f 0x11c02284c706d2))) (q (q (w 0x11c16980588087 0xbc0078042808b 0x23cc00e884d061a 0xe6a006c0d5001a) (w 0x130c023400f8b2e 0x341448b92803b 0x1260fc806e805f 0x11c0218179098d)) (q (w 0x10e0fc877d0092 0xbc024c597002d 0x2ec0788712809f 0x340074059808e) (w 0x96412b8344801f 0xb4c178804509b2 0x641a5810480bb 0x118c22c89130cfe)))) (q (q (q (w 0x5bc1b7871108ce 0xc2c26c4019879e 0x7b444d836900df 0x10cc169818b01a2) (w 0x24602380bb01e2 0x4b418b817f01f9 0x15c417085430136 0x1cac489863517a6)) (q (w 0xe9c292822d0e5e 0xb4c12a859507ce 0x9ac037889a812f 0xe9c1b480970496) (w 0xea429282d3051a 0x11c04880bb01e2 0x1a6c493824a80df 0xb8c4b783830bfe))) (q (q (w 0x24403781050212 0x305c29280190866 0x221c3ec802711da 0x165c3b4884b102a) (w 0xa34027800f00ba 0x3401780430176 0x35c0e6400f808e 0x16c41a184091062)) (q (w 0x1c5446583e30856 0x16402e8b77003e 0x1f6c44488170176 0x1b200fc047051a) (w 0xbbc03b802f856e 0x1e5414687db0176 0x10e479884d11de 0xdfc06b862500d9))))) (q (q (q (q (w 0x12d40da85430176 0x13e42688ef11e6 0xba403b835f005d 0x23bc14687db0176) (w 0x19c44d402f803e 0x15c202cc0470992 0x18d402c8517090a 0xe9c1b485b90e36)) (q (w 0x23bc11c888909fa 0xb4c14687db003e 0x1b202cc0bb01e2 0xbc162805906be) (w 0x10c169804f0122 0xa24426801f11de 0x1e5414687db1112 0x34007881711e6))) (q (q (w 0x3e1f2825a801b 0x11a00fc1af008d 0xd64023402f898a 0x13e0f280468087) (w 0x11a02cc12106ad 0x11ac023405d898e 0x1b6536804680cf 0x11a037c271008d)) (q (w 0x150402340918542 0x26e44d8046812f 0x11a060c141008d 0xb7c02340d192ce) (w 0x35e0d8804681ab 0x11a002c005008d 0x1c4c02340eb8a5e 0x41e090833e81fb)))) (q (q (q (w 0x11a08bc1210319 0xcec0234121832a 0x4be14b80468257 0x11a013c027008d) (w 0x73c023408b8116 0x5060b08046826f 0x11a0a3c25f008d 0x9f4006404783a2)) (q (w 0x157c00781e282af 0x1d140c1810b01fa 0x6dc12985b30346 0x3f605a83d6801f) (w 0x26c053804f005d 0x102c15f809a809f 0x8540c5807f0dea 0x56e12985b30156))) (q (q (w 0x424156807f0de9 0x5860ad825304da 0x720b3c46701d1 0x59c055808b8116) (w 0xce12985b30066 0x305c019801902c1 0x1e4c01388ed110e 0x165c3b4884b079a)) (q (w 0x124022826f01fa 0xf9437a401984a6 0xbdc02740338582 0xc0418581e281fb) (w 0x25bc168814d025a 0x1a20b0c2150316 0x150c06e812d017e 0x7dc2e785710226)))))) (q (q (q (q (q (w 0x19f4493864b0c6a 0x44434d869d0d3e 0xfc0bd816102a2 0x221c60b82390a4a) (w 0xf343c9802711da 0x71407e85971096 0x9bc00c81a30306 0xcc12980450b66)) (q (w 0x20c200cc2810092 0x1bd427e8b3114de 0x222413f807f0fb6 0x3e0db8141001e) (w 0x188415b81b314bd 0x2ddc0a8871f10f2 0x2134479879506f6 0x1a614087db1112))) (q (q (w 0x244c1368a63071d 0x2ddc0a2871f042a 0x7e206ec8890962 0x1f6c03480dd0502) (w 0x94c00788ef04fe 0x22a007c84d11e6 0x5840c1408b8502 0x6fc079818f02b6)) (q (w 0x1c6c33886370c6a 0x2ddc0a2871f0e3a 0x22242588795007e 0x23bc3ed823911e6) (w 0x114019827f0116 0x16cc426800f04a6 0x340ab80190502 0xf8c06281e6801b)))) (q (q (q (w 0x142c09184d906d2 0x17400e80430406 0x2a42db80170096 0x1694148828b0006) (w 0x2e1c006c00d001f 0xf9421380988033 0x64437800c8067 0x11b425b400d801e)) (q (w 0x10c0b9400f826a 0x11659281628033 0xba2006c00d1839 0x1fc205408b813e) (w 0x66432187248153 0xc0c10240c5801a 0x1341d582af064a 0xb3417f82ad021e))) (q (q (w 0x1ea079c2bd04aa 0xe3203dc1690672 0xf4436440fd92b2 0x4bc04d802e821f) (w 0x102422180188223 0x6615e82430656 0x262089c18b0371 0x12441fc8bc10b12)) (q (w 0x4dc0598091072a 0xdac21383e30316 0x53c5464091801a 0x116022802e8167) (w 0x341b080fd09a1 0x84c001888681fb 0x5062cb898e825b 0x1120a7cb25005d))))) (q (q (q (q (w 0x2fc4022c01f087a 0x3416d8001075a 0x23b40b2804482af 0x11616d800302ae) (w 0x187c28481e90c51 0x1a1434487290cc2 0x2f40abc42f05f2 0x2f60068199020a)) (q (w 0xa2c05e839d14f5 0xb42cb8075008a 0xb616d8141067a 0x167c47e859702c9) (w 0x2e720adc2db0006 0x1c142cb892509a6 0xb42a5815b02de 0x340a0833d09da))) (q (q (w 0xf1c5948644805b 0x119c0a98023021e 0x43e00685510aa6 0x4144e183430c8d) (w 0x9b40ea8401013e 0xf8c5588701005e 0xe6c16c800302da 0x232404a8163029e)) (q (w 0x23b4052801f087a 0x165c1cd805f076e 0xcf40a0800305b2 0x43c26940a5805a) (w 0x253c4db86e70056 0x13b4333866f124a 0x173a015c00d08ce 0x18a411181ef018a)))) (q (q (q (w 0x1d40cc802b0c0a 0xb2c2cb805f076e 0x119c19e8141014a 0x412015c00d005a) (w 0x54c55480710116 0xc2cb839b102a 0xb4233833d0282 0xdba038c00d0056)) (q (w 0xf3c038808b8596 0x13b401684670056 0xa240068141067a 0xb62cb83be8057) (w 0xb640018165029d 0x1941a0873280e3 0x25403d807903b2 0x3416c801f087a))) (q (q (w 0x1a14330850880cb 0x194082842f0586 0x2540b181c500e2 0xb64476801f087a) (w 0x1c600680f70006 0x77404d84030065 0x109c0038589005e 0xb3412a826d016a)) (q (w 0x1e6006836b07c6 0x1e40868099028d 0x6c05a80070b12 0xac1b5842707c6) (w 0x954136802d035a 0x23b4139800d059a 0xa2c05e8b691192 0xedc03a8071048a))))))) (q (q (q (q (q (q (w 0x34015802d0b2e 0x4b43c040718512 0x1ee00688510ea2 0x19c414586290f25) (w 0x149411885710e22 0x1ec0cc84e70a96 0x11c0194095801a 0x14575812b0b12)) (q (w 0xc1b584270036 0x23241748c1d001a 0xe6c554813d020a 0x66401580950006) (w 0xb4038859700f6 0xa242cb8b9d001a 0xb614387da8057 0x1e5441881530239))) (q (q (w 0x1144448033801a 0x6b40fe80010332 0x16e438f86710c42 0x116016800d09d6) (w 0x166c47e80570121 0x1942c1806107b6 0x6ac21e85fd02c6 0xb6404b804511de)) (q (w 0xb41058543035a 0x23f2022c00d0056 0xcc2cd8255041e 0x19c400681991062) (w 0x16e40fe871f0c42 0x6b444484e90002 0x99a023c00d005a 0x1c3403c810d0132)))) (q (q (q (w 0xb34598826d016a 0x109c09b836b053a 0x55a02bc00d07c6 0x340cc88311312) (w 0x109c1f1839700ae 0x1e540d6859b11fa 0x2da446588ef0056 0xb402280470f2a)) (q (w 0xb24006802b1112 0x116144802b102e 0xac00680390059 0xe60158817008a) (w 0xae01c802b0451 0x23ba01cc21f1839 0x2142c1404585ca 0xb6404b843d02c6))) (q (q (w 0x26dc11180e4808f 0xfc344868b0c3e 0xd42284057801a 0x19bc0be89b7007a) (w 0x26ec13b86630cce 0x23f406c815300ae 0x13441880470b36 0x150c0cc88cb057a)) (q (w 0x2da4022886f0416 0x23bc3ca800d1112 0x8c402980b0808b 0x18a412a82ad0712) (w 0x22243ca88310066 0x16e438f86710c42 0x40fe800d09d6 0xcf40d68199008a))))) (q (q (q (q (w 0xce00685970056 0x1160648a2913b1 0xa12016c5970059 0x165c019836b0072) (w 0x205c006802d0056 0x28c2016c2890b2e 0x88c18280d500de 0x1bac05f8671084a)) (q (w 0x21ac1b58323093e 0xf8c01582bd007e 0xb44438b691192 0x1e4c0718033801a) (w 0xb9447683cf067a 0xb401582d5110e 0xa2c4764047983a 0xb6c1458164809b))) (q (q (w 0x10040174053805a 0x5b40038ab104da 0xb41b582d9003e 0x3401582bd0096) (w 0xf401a82f4800f 0x19bc0be865d136e 0x26c433186670cd2 0x15c07981051376)) (q (w 0x12c4648b61000e 0x119c1f780470056 0xcf45b4821d00be 0xb403a8153048a) (w 0xb4026800d00a6 0x11e016898e800f 0xb400180330735 0x11c1e78053067a)))) (q (q (q (w 0x11c1e7808b000e 0x14c233800709ce 0x1e139800d067a 0x1c145802d11e5) (w 0x2da401c88c8800f 0xac1b58793110e 0x34003802d077e 0x11b422940078516)) (q (w 0xb40038b9c8057 0xd02003c27d0512 0x42c2c083df00c6 0x35c033811f0086) (w 0x122016c00d003e 0x1c4268033800e 0x16dc1a3802c8073 0x29c2016c007002e))) (q (q (w 0x205c15b82ef0272 0x34186827f04da 0x1261088bc4808f 0x275438f82250c42) (w 0xb1444484e90b72 0x57c4378047042a 0x1c00681ad002e 0x2f8452f402d805a)) (q (w 0x244c3108a330366 0x22243ed8b770e3e 0xb400b85b706f6 0x1c0fc80330072) (w 0x246c15b8a5e808f 0x13ac5ea822d042a 0x7e40af85b70fb6 0x136003800d002e)))))) (q (q (q (q (q (w 0x11a029c4eb17a9 0xcc01c802d009a 0xe42016c00703f2 0x205c1ec82ef0eba) (w 0x9fc00381f9061a 0x1c5438f8913036e 0xcc44484e90b72 0x1c01c8017005a)) (q (w 0xc341c8402d801a 0x1dc5198be0808f 0x5c0fc85b706f6 0x1b3c1c8404d800e) (w 0x6cc0268a631062 0x188401988890fb6 0x179c2dc871f1226 0x5c01c830d005a))) (q (q (w 0x29e4003800d03f2 0x28a016c007002e 0x5c026c0930b2e 0x1c00b8a79000e) (w 0x165c2a7883080af 0x8541c8826d056e 0xe460e830d046a 0xb40fc80170102)) (q (w 0x186003800d00ae 0xb402dc05b002d 0x3743ed4063800e 0x307418680630066) (w 0x5c02b80610072 0x222202bc00703f2 0x9fc17488170422 0x18845248ae91062)))) (q (q (q (w 0x1c5438f894f1226 0x16e40068c1d10de 0xb404084e30066 0x7e401c8151002e) (w 0x186003800d00ae 0x8ba02dc00700b5 0x16c2a5803300d2 0x5c2db8c1d00c2)) (q (w 0xce003800d005a 0x50c12084eb1235 0x275a02dc007001a 0x544162805b09c6) (w 0xb402b80330072 0x1c006801703f2 0xce00383ba805b 0xe617982bf0349))) (q (q (w 0x29c1f2835d0301 0x10c09182150216 0x15e003802d0066 0x2f1c3ed827f0311) (w 0x244c31280330642 0xc3427485b90e3e 0x222402dc00d0066 0x854019815f0b2e)) (q (w 0x165c3ca4061809a 0x33a030c06100c7 0x39405085270c82 0x2a4c1b6826f00a2) (w 0x1f6c14c803f166e 0x24942cb886f0eda 0x81c33886210e2a 0x244c0ac832113aa))))) (q (q (q (q (w 0xcc27485b90e3e 0xb840c98007001a 0x244c0ac802d0642 0x222427485b90e3e) (w 0x3401980610b2e 0xaf411588c680a3 0x8241088ae3036e 0x4a40028bc5055a)) (q (w 0x9b4418809f0382 0x188402882b70576 0x13a42dc871f1226 0x564016886f1112) (w 0x1840198597061a 0x14c0064005801a 0x14e374800c80a3 0xc14523826308a5))) (q (q (w 0xf944c38439057a 0xb4156837d0136 0x324123842280cb 0x10ec223848f056a) (w 0x115407581730956 0xab431586dd00ca 0x9b45e281090082 0xb141868159005a)) (q (w 0xcc41382e10eda 0x18843738049000e 0x88411282331226 0x16e44ea871f0e3a) (w 0x16dc437888909d2 0x1f6c08582c502b2 0x14402981430b2e 0x340198061000a)))) (q (q (q (w 0xd7c022400580c6 0xe6402c4041902e 0x1aac4df8bdb06ee 0x1c7435186710c6e) (w 0x16c2dc82270e3e 0x8b41b084e90eda 0x116006803f0066 0x19c418e82e10715)) (q (w 0x3418689130c42 0x9fc02287da8093 0x20c446583610082 0xb4418785971112) (w 0x8540c5804d008e 0x34019800507de 0xcc016813a808b 0x205c1c08040809b))) (q (q (w 0xcc022815104fe 0xdac10f88cb06c2 0x142cb8889005a 0xb9c0264041801a) (w 0x7fc1bb404d805a 0x244c31b8a5717b6 0x89c38f871d046e 0xd8427485b91236)) (q (w 0x1460068879007e 0x1af45ed8349005d 0x20c415d805080a7 0x1043ed81ab009a) (w 0x1db41b5821f1196 0x54401685971112 0x340198005008a 0x4600886c08083))))))))) (q (q (q (q (q (q (q (w 0x138c0a24051815a 0xec0084059801a 0x2b407280e1019a 0x67436886210d1a) (w 0x32409e84170336 0xd843b6886f102e 0x87c13f88891196 0x544002802d06d6)) (q (w 0x3401980450b2e 0x16e142800c8023 0xed4184830700e5 0x2fc0c7819704f6) (w 0xa402a83990262 0x2f6c1bb838d082e 0x12435e86d10dee 0x232c1b0805b0572))) (q (q (w 0xdac444821f007e 0x443ed84eb045a 0xc34002802d00b2 0x11402082c502a2) (w 0x18c00685970066 0x6dc4764005983a 0xa600180050023 0x1464130847d01f9)) (q (w 0x8fc11e856d0a46 0x13941d18b4d096a 0x119c44380290ad6 0x23cc60b886b0ed2) (w 0xc3460e834f02a2 0x6b41e6839b0066 0x3400380050006 0xa8c1c081048053)))) (q (q (q (w 0xb41b5821f1192 0xd3c0a883cd11e6 0x6b4019830d183a 0x34002839b0006) (w 0x59c00840298052 0x30741bd88f3182e 0xa40fa80330736 0x1c0018005110e)) (q (w 0x10c1b9832c8023 0x2da440a82b9061a 0x7d41b5821f1192 0x307400888870052) (w 0x14001839b0066 0x2a2020c00d005a 0x70402081210742 0xcc0028c1d0006))) (q (q (w 0xbcc06d40418022 0x1bc0558373009e 0xae4186801f0082 0x87c4648b69102a) (w 0x221c01481f506d6 0xe6c0198c1d0022 0x1c01680050006 0xd408b401f801a)) (q (w 0x274c492864b02ee 0x252411c86990d3a 0x41403e801f11da 0xd845b48815009a) (w 0x221c10f803f1192 0x544013801106d6 0x305c014837b03ea 0x1da44358c1d11e6))))) (q (q (q (q (w 0xcc01680030736 0xe003800d000a 0x15c088824906f9 0xc3410a80050216) (w 0x13940bd40118066 0x23b44438c170a4a 0xc002801111e6 0x24d2008c00d0066)) (q (w 0x4fc0f0401f857a 0x8404e80d300d6 0x86019830d0006 0x394175805115c5) (w 0x1cbc1e886230c42 0x145c07787270e4a 0x120c0108175003a 0x7c46483610192))) (q (q (w 0x110c223805d07fa 0xc34136810900ca 0xb14435876902be 0x6b41e681eb06d6) (w 0x4441f2802d0582 0x119c1ad810b110e 0x1401980030022 0x1cba00fc007001a)) (q (w 0xaf407788c90996 0x6c00e8a470a2e 0xb041f2801f013e 0x119c1ad810b0222) (w 0x440018033005a 0x23cc00281ad079a 0x23c012401f800a 0x270c11181250ab2)))) (q (q (q (w 0x192c33586e7007a 0x1a743508185030e 0x119c30189e913a6 0xc11682c502be) (w 0x86006803f0066 0x7c0fa8bf511e6 0x144358011110e 0x29fc08a4011801a)) (q (w 0x91401f8b3713d2 0x8c163800500be 0x19ac4df815f0c96 0xc01986030d3a) (w 0x7c0b78264803f 0xfbc301869f0c6a 0x7d41498003024e 0x12c0028033051e))) (q (q (w 0xf0a00fc00d0022 0x1a7422a869115ea 0xfc0af832701d2 0x1894011c00d079e) (w 0x49c00f82c91112 0x1410a828f03ea 0xcc18683ef0006 0x91200fc0110096)) (q (w 0x20c02f82930042 0x7c025800308ce 0x14008828f03ea 0x2222010c00d0066) (w 0xb141f782830046 0x12c0018127003e 0xcc002828f03ea 0x2222011c0110042)))))) (q (q (q (q (q (w 0x252434e864b166e 0x84011809f0506 0x7c162828f03ea 0xcc00180050022) (w 0xbec00a81068023 0x1e241b08af50782 0x173c22a8459163e 0x249449386910386)) (q (w 0x1c143838709042a 0xb1c2928a010e4e 0xcc001823507de 0x1e4c3c084e5079e) (w 0x34002801100ea 0x4660e80110f2a 0x7407685790635 0x3e408d87010972))) (q (q (w 0x7ac188835301f6 0xb416081350056 0xf94008846d04da 0x14476810b0222) (w 0x52c06f4015800e 0x540848101054e 0xac1e6800304da 0x4401682c1026a)) (q (w 0x23b4085811107ca 0x40a00ac007000a 0x100400780890266 0xac00a821500ba) (w 0xb041f2813508da 0xf3408582d70222 0xc444768033061a 0x1c008802d000a)))) (q (q (q (w 0x3ec0d380de801f 0x97401582fd03a6 0xe4c16083e5026a 0xb415c8003000a) (w 0x165200ac00d0022 0xb4205804306e6 0x11ec46d401d800a 0x26c1ba80390d66)) (q (w 0x54097802f0692 0xcc0088005008e 0x56006802d06c2 0x441f2846d0815) (w 0x7c097806c803f 0x12435e8bdb0692 0x23b4163801502a2 0x8b401381ad0622))) (q (q (w 0xae401f80330006 0xd840078b69102a 0x441b5821f1192 0x340168005110e) (w 0x1240978052802b 0x5410a81510156 0xfc5b488150572 0x23b40078027045a)) (q (w 0xcc1868003058e 0xdac10f88c906c2 0x14443802d0022 0x1a64578400f801a) (w 0x5600180330c46 0x187432580ad0c11 0xc9c01d80370d3a 0x4140a6815113d2))))) (q (q (q (q (w 0x66c00a82ed05c6 0xb5c09e823f04da 0x1da418682c7079a 0xdac10f88c910d6) (w 0xc11a802d0022 0x221c00784e50066 0x2d6a00ac00d000a 0x1acc35a83c902ba)) (q (w 0x10341a4837507e6 0xb1c0c5801d01a2 0x8d41b0886b061a 0x139400185250066) (w 0x205415c800f007e 0x87c464801516d2 0x14443801106d6 0x1b0200ec00d005a))) (q (q (w 0x6140c3854d0476 0x1bdc38880c70186 0x54402489e913a6 0x2da440a82b9003a) (w 0x1da41638015007e 0x87c464836110d6 0x8d4016801106d6 0x139400185250066)) (q (w 0x340028887001e 0x31c01b8548802b 0x2cc073857108ba 0x94426780e1015a) (w 0x1a7c493864b0c6a 0x544193869b0d3a 0x27c00d821502ea 0x8d429284e5002a)))) (q (q (q (w 0x221c10f88c9001e 0xb43b4886b06d6 0xcc1638011000a 0xe12001c00d0006) (w 0xe0018011005a 0x4400283850f25 0x23ca001c003005a 0xb41c28003000a)) (q (w 0x62001cc1d0022 0xfbc4648b610856 0x160038003002e 0xa007c28d0005) (w 0xd4c082401192e2 0x3fc42580110ec6 0x560038003001a 0x14a200cc2810005))) (q (q (w 0xdac5df800511f6 0x147429581f10232 0x19ac37380ef0376 0x1a8448e865d124e) (w 0x56434c869b0d3a 0x66400a82a508ce 0x9c1168019102a 0x1da44358c170022)) (q (w 0x2ec2cb884b01fe 0x160038003001a 0x28a00dc2910005 0x7600d80050126) (w 0x20c200fc00f0fb5 0x6c002800106a6 0x1400c8817001a 0x2dc1aa40218036))))))) (q (q (q (q (q (w 0x1c0068003109a 0x1400e80bb0042 0x1447980030036 0xef440b401d8036) (w 0x23cc05d828105d2 0xc006801b000a 0x7442684eb17aa 0x3400d800511e6)) (q (w 0x6c002801f000e 0x760078154800b 0x247417480310225 0x2e8c4d881051196) (w 0xa045c882ef0002 0x213400e80bb0036 0xc00285971112 0x152000c007001a))) (q (q (w 0x4140cc81c70c62 0x6c14082e91722 0x7e001800d0176 0x93454480130195) (w 0x1bdc346867104ea 0x82c0cc851300aa 0x6f4006822d09d6 0x410f88cb003e)) (q (w 0x1db4437836b1112 0x740028597109a 0x6003800d0006 0x86403580f50a1d) (w 0x1032009cab30352 0x3c4219809b010e 0x9b200ec003000a 0x2ac438081dd0212)))) (q (q (q (w 0x10cc05c81371462 0x3c400b83a901fe 0x2ec0078019000a 0x3400380010036) (w 0x76c18a401f8006 0xd940ee831f066a 0xbc2ff809b05e6 0x10cc00f858b0182)) (q (w 0xc4400780190752 0x6c476812f002e 0x1405d80f10002 0x86001800d000e) (w 0x1d2c23d80bf0831 0x4240ef82a70636 0x6440a819901fe 0x23241b083110022))) (q (q (w 0x24443836b043e 0x2c1b282f30172 0x10cc01083e7015e 0x2ec078812f0752) (w 0x5c00d88ed000a 0xc003800d0002 0x2ec010825904da 0x4c38040098006)) (q (w 0x10cc09b801f0406 0x15ac00280f101fe 0x1cfc0828255002a 0x23cc42580110012) (w 0x2ec0078019102a 0xc00680010036 0x77404d400b800e 0x3c400b83a9005e))))) (q (q (q (w 0x2439f8105000a 0x2054479884b0022 0x6c05d800f0032 0x34005807f0002) (w 0x7200bc0070006 0x2c03f80170026 0x15ac00280f101fe 0x1cfc0828255002a)) (q (w 0x23cc42580110012 0x2ec0078019102a 0xc00680010036 0x2a240a4400b800e) (w 0x1cbc4898671064e 0x2c04680af0496 0x24292823f002a 0x9c11688150332))) (q (w 0x305c07f80110032 0x212c3b4886b11e6 0x6c00284330002 0x3074003800d0006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  intro h44 h58 h64 h66 h82 h90 h92 h100 h113 h116 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4037,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1125 u82 82),Z2158,(R Z3313 u126 126)⟩,⟨⟨(R u7 Z344 7),(R Z4108 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 (R u90 Z1423 90) 92),Z2388,Z3550⟩,⟨Z644,Z1581,Z2700,Z3823⟩,⟨(R u65 Z851 65),(R u37 (R Z1888 u5 5) 37),(R Z2907 u116 116),(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,Z1182,Z2220,Z3339⟩,⟨⟨Z441,Z4124,Z441,Z441⟩,(R (R Z1472 u25 25) u61 61),Z2432,Z3618⟩,⟨Z702,(R (R Z1629 u28 28) u64 64),Z2766,Z3866⟩,⟨Z956,(R u37 Z1912 37),(R u58 (R u57 Z2954 57) 58),Z3965⟩⟩,⟨⟨⟨Z164,Z4071,Z164,Z164⟩,Z1210,(R u37 Z2291 37),Z3425⟩,⟨⟨Z496,Z4140,Z496,Z496⟩,Z1509,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3665⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),(R Z2804 u126 126),Z3900⟩,⟨(R Z996 u28 28),(R u101 (R u71 Z1999 71) 101),(R (R Z3099 u116 116) u122 122),Z3984⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4092,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1279 121),Z2342,Z3477⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4156 u126 126),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1553,(R Z2646 u113 113),Z3759⟩,⟨Z778,Z1773,Z2841,Z3928⟩,⟨(R Z1072 u69 69),(R Z2060 u100 100),Z3259,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),(R Z2167 u122 122),Z3319⟩,⟨⟨(R u71 Z369 71),(R (R Z4112 u100 100) u126 126),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 (R u90 Z1432 90) 92),Z2401,Z3577⟩,⟨Z652,Z1591,(R (R Z2722 u49 49) u61 61),Z3828⟩,⟨Z877,(R u101 Z1892 101),(R u121 Z2935 121),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1189,Z2252,Z3382⟩,⟨⟨Z455,(R Z4128 u126 126),Z455,Z455⟩,Z1483,(R (R Z2456 u44 44) u64 64),Z3633⟩,⟨(R u7 Z714 7),(R u92 Z1633 92),Z2772,Z3875⟩,⟨Z968,(R u101 Z1936 101),(R u121 Z3029 121),Z3971⟩⟩,⟨⟨⟨Z259,Z4075,Z259,Z259⟩,Z1222,(R u101 Z2313 101),Z3433⟩,⟨⟨Z503,Z4144,Z503,Z503⟩,Z1516,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3708⟩,⟨Z761,Z1712,Z2810,Z3909⟩,⟨Z1028,Z2023,(R u121 Z3149 121),Z3988⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4096,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u90 Z1320 90),Z2349,Z3509⟩,⟨⟨Z573,(R Z4160 u126 126),Z573,Z573⟩,Z1557,Z2655,Z3763⟩,⟨Z794,(R Z1813 u100 100),Z2858,Z3933⟩,⟨Z1077,(R u121 Z2102 121),Z3263,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1149 7),Z2188,Z3325⟩,⟨⟨(R u1 Z392 1),Z4116,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R u90 Z1436 90) 92),Z2409,Z3591⟩,⟨Z664,Z1597,(R u101 Z2740 101),Z3832⟩,⟨Z919,(R u101 Z1899 101),(R u121 Z2941 121),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4063 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1195,Z2261,Z3388⟩,⟨⟨(R u90 Z472 90),Z4132,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1497,Z2464,Z3651⟩,⟨(R u7 Z723 7),(R u92 Z1643 92),Z2780,Z3880⟩,⟨Z976,(R u101 Z1940 101),(R u121 Z3039 121),Z3975⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4079 u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1229,(R u101 Z2322 101),Z3439⟩,⟨⟨Z540,Z4148,Z540,Z540⟩,Z1529,(R (R Z2615 u49 49) u59 59),Z3724⟩,⟨Z770,Z1733,Z2817,(R Z3915 u100 100)⟩,⟨(R Z1049 u5 5),Z2029,Z3211,Z3992⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4100 u126 126),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1358,Z2362,Z3515⟩,⟨⟨Z605,Z4164,Z605,Z605⟩,Z1562,Z2660,Z3787⟩,⟨Z804,(R Z1839 u44 44),(R Z2881 u64 64),Z3938⟩,⟨Z1095,Z2135,Z3298,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4049,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1172 71),(R (R Z2195 u44 44) u59 59),Z3330⟩,⟨⟨(R u65 Z424 65),Z4120,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1445 92),Z2418,Z3614⟩,⟨Z678,Z1605,Z2755,Z3861⟩,⟨Z926,(R u37 Z1906 37),(R u58 (R u57 Z2948 57) 58),Z3960⟩⟩,⟨⟨⟨Z158,(R Z4067 u100 100),Z158,Z158⟩,Z1200,(R Z2274 u100 100),Z3410⟩,⟨⟨Z479,Z4136,Z479,Z479⟩,Z1502,Z2485,Z3656⟩,⟨(R u71 Z742 71),(R u92 Z1649 92),Z2792,Z3885⟩,⟨(R Z991 u28 28),(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3979⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4087,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u121 (R u90 Z1271 90) 121),Z2332,Z3449⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,(R u90 Z1537 90),(R (R Z2641 u113 113) u116 116),Z3754⟩,⟨Z774,Z1755,Z2833,Z3924⟩,⟨Z1058,Z2035,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3996⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4104 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1366 u28 28) u59 59),(R Z2379 u126 126),Z3525⟩,⟨Z629,Z1566,Z2665,Z3795⟩,⟨(R u1 Z817 1),(R Z1844 u44 44),Z2888,Z3943⟩,⟨Z1102,Z2148,Z3308,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4038 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1127 u82 82),Z2161,(R Z3314 u126 126)⟩,⟨⟨Z360,(R Z4109 u100 100),Z360,Z360⟩,(R u92 (R u90 Z1424 90) 92),Z2389,Z3572⟩,⟨(R Z647 u69 69),Z1582,(R u37 Z2703 37),Z3824⟩,⟨(R (R Z859 u82 82) u113 113),(R u101 Z1889 101),Z2909,Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1183,Z2221,Z3341⟩,⟨⟨Z444,Z4125,Z444,Z444⟩,(R (R Z1473 u25 25) u61 61),Z2434,Z3619⟩,⟨Z704,(R Z1630 u64 64),Z2767,Z3868⟩,⟨Z958,(R u101 Z1932 101),(R u121 Z3026 121),Z3967⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4072,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1215,(R u101 Z2304 101),Z3427⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,Z1510,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3668⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),Z2806,Z3905⟩,⟨(R (R Z1019 u82 82) u116 116),(R u101 (R u71 Z2000 71) 101),(R u121 Z3142 121),Z3985⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4093,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1280 121),Z2343,Z3488⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4157,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1554,Z2652,Z3760⟩,⟨Z779,Z1787,Z2843,Z3930⟩,⟨(R Z1073 u69 69),(R u121 Z2093 121),Z3260,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1141 7),(R Z2168 u122 122),Z3321⟩,⟨⟨Z386,(R Z4113 u100 100),Z386,Z386⟩,(R u92 (R u90 Z1433 90) 92),Z2404,Z3578⟩,⟨Z653,Z1592,(R u101 Z2729 101),Z3829⟩,⟨Z880,(R u101 Z1895 101),(R u121 Z2937 121),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4060,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1191,Z2253,Z3384⟩,⟨⟨(R Z463 u26 26),(R Z4129 u126 126),(R Z463 u26 26),(R Z463 u26 26)⟩,Z1494,(R (R Z2458 u44 44) u64 64),Z3635⟩,⟨(R u7 Z716 7),(R u92 Z1637 92),Z2773,Z3877⟩,⟨Z969,(R u101 Z1937 101),(R u121 Z3036 121),Z3972⟩⟩,⟨⟨⟨Z260,Z4076,Z260,Z260⟩,Z1223,(R u101 Z2316 101),Z3434⟩,⟨⟨Z509,(R Z4145 u126 126),Z509,Z509⟩,Z1520,Z2594,Z3716⟩,⟨Z764,Z1723,Z2811,Z3910⟩,⟨Z1032,Z2025,(R u121 Z3150 121),Z3989⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4097,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u90 Z1326 90) 92),Z2354,Z3510⟩,⟨⟨Z594,Z4161,Z594,Z594⟩,Z1558,Z2656,Z3764⟩,⟨Z797,(R Z1814 u100 100),Z2859,Z3934⟩,⟨Z1080,(R u121 Z2106 121),Z3295,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1167 71),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3327⟩,⟨⟨(R u1 Z398 1),Z4117,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1438 92),Z2411,Z3593⟩,⟨Z670,Z1598,(R u101 Z2742 101),Z3854⟩,⟨Z921,(R u101 Z1901 101),(R u121 Z2944 121),Z3957⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,Z1196,Z2262,Z3390⟩,⟨⟨Z473,Z4133,Z473,Z473⟩,Z1498,Z2482,Z3652⟩,⟨(R u71 Z733 71),(R u92 Z1644 92),Z2783,Z3881⟩,⟨Z977,(R u101 Z1941 101),(R u121 Z3040 121),Z3976⟩⟩,⟨⟨⟨Z287,(R Z4080 u100 100),Z287,Z287⟩,(R u121 (R u90 Z1265 90) 121),Z2325,Z3443⟩,⟨⟨Z544,Z4149,Z544,Z544⟩,(R u90 Z1531 90),(R (R Z2616 u49 49) u59 59),Z3743⟩,⟨Z771,Z1734,Z2824,(R Z3916 u100 100)⟩,⟨Z1051,Z2030,Z3231,Z3993⟩⟩,⟨⟨⟨Z334,Z4101,Z334,Z334⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2366,Z3517⟩,⟨⟨Z609,(R Z4165 u126 126),Z609,Z609⟩,Z1563,Z2662,Z3789⟩,⟨Z805,Z1841,(R Z2884 u64 64),Z3939⟩,⟨Z1097,(R (R Z2139 u41 41) u44 44),Z3299,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1174 71),Z2217,Z3333⟩,⟨⟨(R u65 Z427 65),Z4121,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1447,Z2420,Z3615⟩,⟨Z681,Z1606,Z2757,Z3862⟩,⟨Z932,(R u37 Z1907 37),(R u58 (R u57 Z2949 57) 58),Z3961⟩⟩,⟨⟨⟨Z159,Z4068,Z159,Z159⟩,Z1201,Z2276,Z3413⟩,⟨⟨(R u90 Z482 90),Z4137,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1503,Z2487,Z3658⟩,⟨(R u71 Z745 71),(R u92 Z1651 92),Z2795,Z3886⟩,⟨(R Z992 u28 28),(R u37 (R u7 Z1974 7) 37),(R u92 Z3085 92),Z3980⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4088,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 Z1274 121),Z2333,Z3451⟩,⟨⟨Z557,Z4153,Z557,Z557⟩,(R u90 Z1538 90),(R (R Z2642 u113 113) u116 116),Z3756⟩,⟨Z775,(R (R Z1760 u66 66) u100 100),Z2834,Z3925⟩,⟨Z1062,Z2051,Z3239,(R Z3997 u126 126)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4105 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1393,Z2382,Z3527⟩,⟨Z632,Z1568,Z2666,Z3806⟩,⟨(R u1 Z823 1),(R u37 Z1875 37),Z2889,Z3944⟩,⟨Z1118,Z2152,Z3309,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1128 u82 82),(R Z2164 u122 122),(R Z3316 u126 126)⟩,⟨⟨(R u71 Z364 71),(R Z4110 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1427 92),Z2392,Z3574⟩,⟨(R Z649 u69 69),Z1583,(R u37 Z2710 37),Z3826⟩,⟨Z865,(R u101 Z1890 101),(R Z2910 u116 116),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4057,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1184,Z2222,Z3351⟩,⟨⟨Z451,Z4126,Z451,Z451⟩,Z1475,Z2435,Z3620⟩,⟨(R u7 Z710 7),(R (R Z1631 u28 28) u64 64),Z2768,Z3873⟩,⟨Z964,(R u101 Z1934 101),(R u121 Z3027 121),(R Z3968 u100 100)⟩⟩,⟨⟨⟨Z247,Z4073,Z247,Z247⟩,Z1217,(R u101 Z2310 101),Z3430⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,Z1514,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3670⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),Z2807,Z3906⟩,⟨Z1023,Z2011,(R u121 Z3143 121),Z3986⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4094,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R u90 Z1315 90) 92),Z2344,Z3501⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4158,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1555,Z2653,Z3761⟩,⟨Z780,Z1788,Z2850,Z3931⟩,⟨(R Z1074 u69 69),(R u121 Z2096 121),Z3261,(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),(R Z2169 u122 122),Z3322⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,(R u92 (R u90 Z1434 90) 92),Z2406,Z3579⟩,⟨Z657,Z1594,(R u101 Z2734 101),Z3830⟩,⟨(R Z889 u26 26),(R u101 Z1896 101),(R u121 Z2938 121),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4061,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1193,Z2255,Z3385⟩,⟨⟨(R Z465 u26 26),Z4130,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1495,(R (R Z2460 u44 44) u64 64),Z3644⟩,⟨(R u7 Z720 7),(R u92 Z1638 92),Z2775,Z3878⟩,⟨Z970,(R u101 Z1938 101),(R u121 Z3037 121),Z3973⟩⟩,⟨⟨⟨Z261,(R Z4077 u126 126),Z261,Z261⟩,Z1227,(R u101 Z2317 101),Z3436⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,(R u90 Z1527 90),Z2601,Z3719⟩,⟨Z768,Z1726,Z2813,Z3913⟩,⟨(R Z1044 u5 5),Z2026,(R Z3155 u126 126),Z3990⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4098,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2356,Z3512⟩,⟨⟨Z599,Z4162,Z599,Z599⟩,Z1559,Z2657,Z3776⟩,⟨Z798,Z1817,Z2863,(R Z3935 u126 126)⟩,⟨Z1087,(R u121 Z2109 121),Z3296,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1169 71),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3328⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4118,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u92 Z1439 92),Z2412,Z3596⟩,⟨Z671,Z1600,(R Z2748 u113 113),Z3858⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z155,Z4065,Z155,Z155⟩,Z1197,Z2265,Z3395⟩,⟨⟨(R u90 Z476 90),Z4134,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1499,Z2483,Z3653⟩,⟨(R u71 Z736 71),(R u92 Z1645 92),Z2786,Z3883⟩,⟨Z980,(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121),Z3977⟩⟩,⟨⟨⟨Z293,Z4084,Z293,Z293⟩,(R u121 (R u90 Z1268 90) 121),Z2329,Z3445⟩,⟨⟨Z546,Z4150,Z546,Z546⟩,(R u90 Z1532 90),(R (R Z2618 u49 49) u59 59),Z3752⟩,⟨Z772,Z1735,Z2829,Z3920⟩,⟨Z1054,Z2031,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3994⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4102,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2368,Z3519⟩,⟨⟨(R Z621 u5 5),Z4166,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1564,Z2663,Z3791⟩,⟨Z811,(R Z1842 u44 44),(R Z2885 u64 64),Z3940⟩,⟨Z1098,Z2145,Z3300,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1175 71),Z2218,Z3334⟩,⟨⟨Z436,Z4122,Z436,Z436⟩,(R (R Z1469 u25 25) u61 61),Z2427,Z3616⟩,⟨Z688,(R Z1627 u28 28),Z2762,Z3863⟩,⟨Z935,(R u37 Z1908 37),(R u58 (R u57 Z2951 57) 58),Z3963⟩⟩,⟨⟨⟨Z160,Z4069,Z160,Z160⟩,Z1202,(R u37 Z2278 37),Z3417⟩,⟨⟨(R u90 Z485 90),(R Z4138 u126 126),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1504,Z2541,Z3660⟩,⟨(R u71 Z746 71),Z1656,Z2798,Z3896⟩,⟨(R Z994 u28 28),(R u101 (R u71 Z1988 71) 101),(R u92 Z3088 92),Z3982⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4090,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1276 121),Z2339,Z3452⟩,⟨⟨(R Z567 u28 28),Z4154,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u90 Z1543 90),(R (R Z2643 u113 113) u116 116),Z3757⟩,⟨Z776,(R (R Z1761 u66 66) u100 100),Z2837,Z3926⟩,⟨Z1067,Z2057,Z3240,Z3998⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4106 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u92 (R u90 Z1421 90) 92),Z2383,Z3528⟩,⟨Z635,Z1571,Z2667,Z3811⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1876 37),Z2901,Z3945⟩,⟨(R Z1123 u82 82),Z2154,Z3310,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1137 7),(R Z2166 u122 122),Z3317⟩,⟨⟨(R u71 Z365 71),(R Z4111 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 (R u90 Z1431 90) 92),Z2394,Z3575⟩,⟨(R Z651 u69 69),Z1590,(R u37 Z2716 37),Z3827⟩,⟨Z876,(R u101 Z1891 101),(R Z2911 u116 116),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1187,Z2250,Z3373⟩,⟨⟨Z453,Z4127,Z453,Z453⟩,Z1481,Z2444,Z3632⟩,⟨(R u7 Z713 7),(R (R Z1632 u28 28) u64 64),Z2771,Z3874⟩,⟨Z966,(R u101 Z1935 101),(R u121 Z3028 121),Z3970⟩⟩,⟨⟨⟨Z258,Z4074,Z258,Z258⟩,Z1221,(R u101 Z2311 101),Z3432⟩,⟨⟨Z500,Z4143,Z500,Z500⟩,Z1515,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3689⟩,⟨Z759,(R u101 (R u65 Z1703 65) 101),Z2808,Z3908⟩,⟨Z1025,Z2022,(R u121 Z3144 121),(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4095,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 (R u90 Z1317 90) 92),Z2345,Z3508⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4159,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1556,Z2654,Z3762⟩,⟨Z787,Z1791,Z2856,Z3932⟩,⟨Z1076,(R u121 Z2100 121),Z3262,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4044,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u7 Z1148 7),Z2170,Z3323⟩,⟨⟨(R u1 Z389 1),Z4115,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 (R u90 Z1435 90) 92),Z2408,Z3589⟩,⟨Z659,Z1595,(R u101 Z2736 101),Z3831⟩,⟨Z917,(R u101 Z1898 101),(R u121 Z2940 121),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4062,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1194,Z2259,Z3386⟩,⟨⟨Z470,Z4131,Z470,Z470⟩,Z1496,(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨(R u7 Z722 7),(R u92 Z1639 92),Z2779,Z3879⟩,⟨Z974,(R u101 Z1939 101),(R u121 Z3038 121),Z3974⟩⟩,⟨⟨⟨Z264,Z4078,Z264,Z264⟩,Z1228,(R u101 Z2320 101),Z3437⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,Z1528,Z2613,Z3722⟩,⟨Z769,Z1727,Z2815,Z3914⟩,⟨(R Z1046 u5 5),Z2028,(R (R Z3182 u61 61) u64 64),Z3991⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4099 u126 126),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1341,Z2359,Z3514⟩,⟨⟨Z602,(R Z4163 u126 126),Z602,Z602⟩,Z1560,Z2659,Z3784⟩,⟨Z800,Z1831,Z2869,(R Z3936 u126 126)⟩,⟨Z1089,Z2117,Z3297,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4048 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1171 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3329⟩,⟨⟨(R u65 Z415 65),Z4119,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 Z1440 92),Z2414,Z3613⟩,⟨Z675,Z1604,Z2753,Z3860⟩,⟨Z924,Z1905,(R u58 (R u57 Z2947 57) 58),Z3959⟩⟩,⟨⟨⟨Z156,Z4066,Z156,Z156⟩,Z1199,(R Z2271 u100 100),Z3397⟩,⟨⟨(R u90 Z478 90),Z4135,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1500,Z2484,Z3654⟩,⟨(R u71 Z740 71),Z1648,Z2791,Z3884⟩,⟨Z982,(R u37 (R u7 Z1971 7) 37),Z3052,(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4086,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u121 (R u90 Z1270 90) 121),Z2330,Z3446⟩,⟨⟨Z547,(R Z4151 u126 126),Z547,Z547⟩,Z1534,(R Z2619 u59 59),Z3753⟩,⟨Z773,Z1737,Z2830,Z3922⟩,⟨Z1056,Z2034,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4103 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2373,Z3524⟩,⟨⟨Z628,(R Z4167 u126 126),Z628,Z628⟩,Z1565,Z2664,Z3792⟩,⟨(R u1 Z814 1),(R Z1843 u44 44),Z2887,Z3941⟩,⟨Z1100,Z2147,Z3307,(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4053 u100 100),Z61,Z61⟩,Z1177,Z2219,Z3335⟩,⟨⟨Z440,Z4123,Z440,Z440⟩,(R (R Z1470 u25 25) u61 61),Z2430,Z3617⟩,⟨Z701,(R (R Z1628 u28 28) u64 64),Z2764,Z3864⟩,⟨Z943,(R u37 Z1910 37),(R u58 (R u57 Z2952 57) 58),Z3964⟩⟩,⟨⟨⟨Z161,Z4070,Z161,Z161⟩,Z1206,(R u37 Z2285 37),Z3424⟩,⟨⟨Z493,Z4139,Z493,Z493⟩,Z1508,(R Z2564 u49 49),Z3663⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R Z2803 u126 126),Z3898⟩,⟨(R Z995 u28 28),(R u101 (R u71 Z1997 71) 101),(R u92 Z3097 92),Z3983⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4091,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1277 121),Z2341,Z3469⟩,⟨⟨(R Z568 u44 44),Z4155,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1550 u126 126),(R (R Z2644 u113 113) u116 116),Z3758⟩,⟨Z777,Z1765,Z2839,Z3927⟩,⟨(R Z1070 u69 69),(R Z2059 u100 100),Z3258,Z4000⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4107 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 (R u90 Z1422 90) 92),Z2385,Z3534⟩,⟨Z641,Z1572,Z2668,Z3820⟩,⟨(R u65 Z849 65),(R u37 Z1885 37),(R Z2906 u116 116),Z3947⟩,⟨(R Z1124 u82 82),Z2156,(R Z3312 u126 126),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
