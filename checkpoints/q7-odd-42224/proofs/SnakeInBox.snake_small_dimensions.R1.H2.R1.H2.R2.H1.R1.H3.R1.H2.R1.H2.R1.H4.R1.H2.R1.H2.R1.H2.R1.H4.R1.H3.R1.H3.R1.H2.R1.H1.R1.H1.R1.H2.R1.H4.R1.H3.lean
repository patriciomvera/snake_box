import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2479497 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 132503030833321) (lf 121510330736797) (lf 16175079617)) (node (lf 1728659) (lf 35738356211743) (lf 9076870068535266164902) (lf 3187075)) (node (lf 10671579287) (lf 876623) (lf 1957999) (lf 138548935098396)) (node (lf 8486285992611741450374) (lf 52232775720983) (lf 8523800663) (lf 117660629778496))) (node (node (lf 1630343) (lf 34638307581975) (lf 140202833862871) (lf 3293455)) (node (lf 100615985504407) (lf 140200551866551) (lf 132506789404841) (lf 1105999)) (node (lf 87046200935750735069642768) (lf 6241755149) (lf 9372026984762365821102) (lf 138549740404776)) (node (lf 102816082665643) (lf 5973401625) (lf 852056) (lf 15302418532))) (node (node (lf 385041) (lf 106115288719529) (lf 15101321377) (lf 3326257)) (node (lf 12416393367) (lf 581699) (lf 1941613) (lf 17046757502)) (node (lf 8265006124671624773776) (lf 1958095) (lf 974931) (lf 139649520484396)) (node (lf 3288719399) (lf 1794139) (lf 16846250171) (lf 15435874383))) (node (node (lf 2214731785) (lf 16980074653) (lf 59380406698052) (lf 3211609)) (node (lf 50579682598924) (lf 1630279) (lf 130307900350637) (lf 131951596797976)) (node (lf 15302230184) (lf 14430134419) (lf 2056403) (lf 13087752250)) (node (lf 35737416622121) (lf 53332555767837) (lf 572022031244836926) (lf 125358687682646)))) (node (node (node (lf 1335443) (lf 132504104607913) (lf 9298167940976811278492) (lf 139654084690112)) (node (lf 14295474323) (lf 69823216705591) (lf 7047274597) (lf 10470088732)) (node (lf 8191210140627843104918) (lf 1794253) (lf 110621361578709332567638062) (lf 102265856147496)) (node (lf 26391030841352) (lf 135804653068487) (lf 7986667575) (lf 131954281152576))) (node (node (lf 9739988966106397196292) (lf 531454995955236886) (lf 140202699579551) (lf 3277079)) (node (lf 118209782210711) (lf 1581121) (lf 15638241449) (lf 14362001415)) (node (lf 106113677910169) (lf 15906513101) (lf 62129722695729) (lf 105564659515436)) (node (lf 129205167022243) (lf 6510288921) (lf 8389615707) (lf 16107724912))) (node (node (lf 9961593105864873607174) (lf 105565532897432) (lf 6913040483) (lf 3178821)) (node (lf 14564139161) (lf 1630403) (lf 68727060930661) (lf 100065759117336)) (node (lf 1400995) (lf 16174948557) (lf 1007667) (lf 12214460470)) (node (lf 4228243495) (lf 14967087323) (lf 8389607532) (lf 16912449615))) (node (node (lf 5436219409) (lf 16979959965) (lf 9003074085041039229124) (lf 3277151)) (node (lf 14832345229) (lf 14027382981) (lf 132507057823917) (lf 94568469331996)) (node (lf 56628540203047) (lf 51133264076869) (lf 1728691) (lf 117660227125306)) (node (lf 26941055115281) (lf 51132995575837) (lf 140204578824415) (lf 139652339056726)))) (node (node (node (lf 4630585349) (lf 483379) (lf 69825498701911) (lf 3350935)) (node (lf 14228357272) (lf 69823216672799) (lf 62129454227497) (lf 11543830572)) (node (lf 53330676293663) (lf 1794243) (lf 140203907735783) (lf 11274936360)) (node (lf 11879653543) (lf 9076798002144061571222) (lf 16577781975) (lf 1695939))) (node (node (lf 11342585993) (lf 100617327796375) (lf 1843297) (lf 3277089)) (node (lf 48930482233367) (lf 35738289045536) (lf 7315742819) (lf 15301640199)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 16175194349) (lf 13892943916)) (node (lf 59376849494028) (lf 119311441764505) (lf 8523833403) (lf 14227767375))) (node (node (lf 1695889) (lf 549473243359494170) (lf 15772475619) (lf 3195211)) (node (lf 50031738724379) (lf 55531042021381) (lf 68726792429645) (lf 13087473688)) (node (lf 12013854883) (lf 132506252353681) (lf 2007267) (lf 123157516910646)) (node (lf 11745452199) (lf 16846119067) (lf 16980484317) (lf 117661971955796))) (node (node (lf 14027071633) (lf 138550948757660) (lf 4353927054535982596166) (lf 3228009)) (node (lf 4228128799) (lf 1044953874766020804) (lf 139104127590605) (lf 13087506460)) (node (lf 100617059377319) (lf 50583441154116) (lf 16443547861) (lf 131953878499386)) (node (lf 35737416572945) (lf 123709890978005) (lf 17114833121) (lf 138553498501216)))) (node (node (node (lf 581639) (lf 12282388627) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 84023517438318590189256710) (lf 106115691372703) (lf 132506789404901) (lf 12483354682)) (node (lf 53330676293661) (lf 1679437) (lf 131407411994799) (lf 123156577386536)) (node (lf 12416589993) (lf 1777753) (lf 7919698008) (lf 14362894422))) (node (node (lf 95118293082253) (lf 9076653869361651925142) (lf 436900847076114464) (lf 3326251)) (node (lf 48380659310614) (lf 1581241) (lf 16040960235) (lf 16107044871)) (node (lf 106113677861009) (lf 909391) (lf 16175177905) (lf 125355869110316)) (node (lf 11879686285) (lf 15101272277) (lf 16980598971) (lf 15033172047))) (node (node (lf 1695919) (lf 12953542813) (lf 59930430972003) (lf 3342667)) (node (lf 120409073868947) (lf 15369609413) (lf 132507057873125) (lf 117657945423896)) (node (lf 15369347235) (lf 14430150867) (lf 2023651) (lf 138550679928886)) (node (lf 8781505959783715651750) (lf 68725718605909) (lf 572024230805094494) (lf 131955623329876))) (node (node (lf 1812127763) (lf 35738356244527) (lf 9076870068535266394310) (lf 3285391)) (node (lf 4228112407) (lf 1044953874766020744) (lf 9298240007368016167116) (lf 123155772080156)) (node (lf 127005338427555) (lf 14832804037) (lf 974951) (lf 13087801408)) (node (lf 132503030849709) (lf 123709890928845) (lf 17114603713) (lf 138553766936676))))) (node (node (node (node (node (lf 286739) (lf 138554572243056) (lf 286739) (lf 286739)) (lf 132504104607917) (lf 139103053717661) (lf 139654890127584)) (node (lf 12013723795) (lf 69823350956087) (lf 9076870067985174806694) (lf 3219847)) (node (lf 12819095703) (lf 12175328519692063703106) (lf 69826572574823) (lf 139648446742556)) (node (lf 1384489) (lf 4353854988144777773126) (lf 8523800631) (lf 123158187999296))) (node (node (lf 1122313) (lf 279253416822489110) (lf 123710025162911) (lf 3326223)) (node (lf 118208171548823) (lf 140200551833775) (lf 15638257833) (lf 1695879)) (node (lf 88521357631641) (lf 7315496973) (lf 9372022478413690945710) (lf 139649252048936)) (node (lf 102815948431523) (lf 6510288981) (lf 2056315) (lf 15435874371))) (node (node (lf 647185) (lf 106115288719513) (lf 15101305041) (lf 3277119)) (node (lf 14563877015) (lf 680003) (lf 68727060930667) (lf 85772107743256)) (node (lf 1335331) (lf 1712209) (lf 974899) (lf 102266795671606)) (node (lf 4228259887) (lf 6376104027) (lf 16846119099) (lf 15436734566))) (node (node (lf 3288473609) (lf 12953428125) (lf 59380608049220) (lf 3227993)) (node (lf 1286299) (lf 12027664488512300269574) (lf 139104127639725) (lf 138548666662936)) (node (lf 1368103) (lf 14698569875) (lf 2056371) (lf 12482895930)) (node (lf 62125695688745) (lf 68725987057741) (lf 17114718431) (lf 126458199326806)))) (node (node (node (lf 1597587) (lf 132503030800529) (lf 9298154428528259072156) (lf 138554573062336)) (node (lf 14295474329) (lf 69823216705583) (lf 7584161895) (lf 11274616839)) (node (lf 1318945) (lf 1925325) (lf 110621361574202983892762670) (lf 105564391079976)) (node (lf 57177826205734) (lf 122609976533143) (lf 17114783975) (lf 138551351017536))) (node (node (lf 9740061023700435124228) (lf 531458844581478422) (lf 8265145767599913156766) (lf 3195163)) (node (lf 6715326495144419672198) (lf 35738356162593) (lf 16175145129) (lf 14362402902)) (node (lf 123705863954585) (lf 14832738501) (lf 508967238281003088) (lf 11543273516)) (node (lf 1053937981860438178) (lf 12691792317210438565912) (lf 8389615675) (lf 16912449603))) (node (node (lf 1187975) (lf 105565532782744) (lf 15504023779) (lf 3342661)) (node (lf 7969822190145161576584) (lf 1728707) (lf 62129722662957) (lf 102264782405656)) (node (lf 1466531) (lf 16175079633) (lf 549504032302579762) (lf 13893025846)) (node (lf 7449468967) (lf 14832853203) (lf 8389607516) (lf 16913129596))) (node (node (lf 9731940489) (lf 105565599924380) (lf 1892455) (lf 3293535)) (node (lf 1302559) (lf 13356277897) (lf 139104396091597) (lf 100066027552796)) (node (lf 88859811084653856798556166) (lf 50583441154130) (lf 9224480056518695862450) (lf 123157785346106)) (node (lf 62125695672361) (lf 68725718556701) (lf 140204578693311) (lf 125359358771296)))) (node (node (node (lf 73735) (lf 3959873587) (lf 69825498701855) (lf 3178761)) (node (lf 1237015) (lf 96114251522628260181950494) (lf 7047258153) (lf 12214255623)) (node (lf 35736342732825) (lf 1925315) (lf 132507192058031) (lf 13892911144)) (node (lf 12416524455) (lf 9076770979996205891734) (lf 16577781943) (lf 14227767363))) (node (node (lf 11342651529) (lf 105015642742935) (lf 53332690051161) (lf 3227943)) (node (lf 48929945346057) (lf 4362469408) (lf 8255283307) (lf 15301927012)) (node (lf 106113677893777) (lf 663631) (lf 16175194321) (lf 116559775957036)) (node (lf 11879686315) (lf 15101272279) (lf 17114833147) (lf 14228774996))) (node (node (lf 1302663) (lf 549471593488007194) (lf 15504007331) (lf 3244363)) (node (lf 10404368998033204142098) (lf 11953868503918561476612) (lf 68726792429613) (lf 10201194520)) (node (lf 15235080355) (lf 8855446076609906966672) (lf 2007251) (lf 125356540198966)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 2072813) (lf 123159530176596))) (node (node (lf 14027202705) (lf 138551351410844) (lf 4353900032388126785574) (lf 3178861)) (node (lf 6375612447) (lf 972891882010476680) (lf 139104127590573) (lf 13892812828)) (node (lf 127005338443943) (lf 14832804051) (lf 138554908639444) (lf 138550948364346)) (node (lf 62126769446953) (lf 123709890977949) (lf 17114833089) (lf 139653010145376)))) (node (node (node (lf 1122439) (lf 12550824099) (lf 105785658223678075989245982) (lf 3211535)) (node (lf 84023517546408279781031942) (lf 140200686117047) (lf 15638257893) (lf 12886007872)) (node (lf 35736342700049) (lf 6241755205) (lf 140203773452463) (lf 125355600674856)) (node (lf 15637815465) (lf 53332287348821) (lf 966760) (lf 15033172035))) (node (node (lf 94568470151309) (lf 9076626847213796245654) (lf 436900846807679008) (lf 3178801)) (node (lf 48380189523976) (lf 1581233) (lf 16846282987) (lf 16107233392)) (node (lf 123705863905425) (lf 1712335) (lf 8892402629997261095088) (lf 126455380754476)) (node (lf 1417357) (lf 123709622493337) (lf 17114816747) (lf 15034081376))) (node (node (lf 927837191354318982) (lf 16980123835) (lf 59930430971973) (lf 3178833)) (node (lf 981871590655615122) (lf 15369674949) (lf 139104396091627) (lf 123155503644696)) (node (lf 15369347241) (lf 14698586323) (lf 2023635) (lf 139650191573046)) (node (lf 1450033) (lf 68725718605853) (lf 572024230805094462) (lf 138552693194836))) (node (node (lf 1237139) (lf 35738356244511) (lf 9076870068535266394278) (lf 3309935)) (node (lf 10805829783) (lf 1044953874766004360) (lf 8855504637150434525356) (lf 125354795368476)) (node (lf 127005875298467) (lf 16443416773) (lf 974935) (lf 12885549120)) (node (lf 106114751783081) (lf 139103322218709) (lf 16980517089) (lf 139653278580836))))) (node (node (node (node (node (lf 1204359) (lf 139654083887216) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 9298167940976811344076) (lf 139654890127552)) (node (lf 10537345171) (lf 69823350956079) (lf 1908841) (lf 10200743943)) (node (lf 14966579351) (lf 1695949) (lf 69826438291503) (lf 94569274638376)) (node (lf 57727649128487) (lf 4353854988144777773078) (lf 7986798679) (lf 125357211287616))) (node (node (lf 22541666164741) (lf 531458844581576742) (lf 140202833862815) (lf 3211543)) (node (lf 118209782161559) (lf 140200551833759) (lf 16175145189) (lf 14227767303)) (node (lf 106113677910173) (lf 14027432133) (lf 1974385) (lf 100067101294636)) (node (lf 129205167038635) (lf 53332287332377) (lf 8523849851) (lf 15436636262))) (node (node (lf 647199) (lf 101717107875993) (lf 8302034753247350751392) (lf 3326271)) (node (lf 101715631349911) (lf 811075) (lf 68726792478821) (lf 92369177608216)) (node (lf 2886000675) (lf 12396644407632502292496) (lf 1007715) (lf 105565330604086)) (node (lf 7449485359) (lf 6241869851) (lf 2072701) (lf 16107044943))) (node (node (lf 3288604689) (lf 16980123821) (lf 15369789637) (lf 3277149)) (node (lf 14832345243) (lf 15503909063) (lf 139104396091621) (lf 139648178307096)) (node (lf 30239724216359) (lf 1744981) (lf 1859795) (lf 13893058618)) (node (lf 62126769446959) (lf 68725987057693) (lf 17114718399) (lf 131955757547606)))) (node (node (node (lf 1597603) (lf 7084346957107568115856) (lf 9298167940976408625308) (lf 3187075)) (node (lf 10470228114) (lf 69823216705567) (lf 7047274537) (lf 11275395112)) (node (lf 35736342749213) (lf 1794255) (lf 132507192090855) (lf 11274838056)) (node (lf 57177356419080) (lf 9076798002144061571270) (lf 17114783959) (lf 139650862661696))) (node (node (lf 92919001391241) (lf 135802505339063) (lf 9371954918371161129118) (lf 3326235)) (node (lf 1253401) (lf 4362584112) (lf 1925227) (lf 15033171975)) (node (lf 88521223381137) (lf 15906480325) (lf 508967238280806448) (lf 13087637548)) (node (lf 1417261) (lf 123709622509781) (lf 8523833451) (lf 16913031292))) (node (node (lf 1302673) (lf 1531963) (lf 15772459235) (lf 3342663)) (node (lf 1269787) (lf 1859779) (lf 68727060930637) (lf 105563317338136)) (node (lf 1859747) (lf 15101206673) (lf 2023669) (lf 116560447045686)) (node (lf 7449600047) (lf 16846151899) (lf 8389492828) (lf 17046683727))) (node (node (lf 10805715081) (lf 138551351525548) (lf 61029942616163) (lf 3318163)) (node (lf 2214846491) (lf 14564335813) (lf 139104396091565) (lf 102265050841116)) (node (lf 100616656707747) (lf 48384216547396) (lf 16980549861) (lf 125356808634426)) (node (lf 35737416605713) (lf 68725718491165) (lf 9408965512754617893054) (lf 126458870415456)))) (node (node (node (lf 188423) (lf 12550856883) (lf 69825364451415) (lf 3227913)) (node (lf 47832447000599) (lf 106115691405495) (lf 7584161833) (lf 12214919222)) (node (lf 53328528777241) (lf 1925339) (lf 140203907735727) (lf 116559507521576)) (node (lf 11342766217) (lf 9076798002144061472918) (lf 16577650871) (lf 14228676692))) (node (node (lf 756688309946753158) (lf 7010591510958326464662) (lf 53332555800609) (lf 3309863)) (node (lf 48930482233353) (lf 12953575601) (lf 7315742763) (lf 15435874311)) (node (lf 123705863938193) (lf 647239) (lf 16175194289) (lf 117659287601196)) (node (lf 1417387) (lf 123709622509721) (lf 16980599019) (lf 14362001487))) (node (node (lf 1433735) (lf 9224227823600260169882) (lf 15772442787) (lf 3260747)) (node (lf 102815008792731) (lf 11953940561512599404548) (lf 68726792233005) (lf 13892780056)) (node (lf 11611218083) (lf 5839167571) (lf 2007219) (lf 126456051843126)) (node (lf 16040452263) (lf 1810525) (lf 2072797) (lf 125358553464916))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 4353927053985891008550) (lf 3309933)) (node (lf 2080595991) (lf 1044949476048404616) (lf 130307497500845) (lf 116558702215196)) (node (lf 127005875314855) (lf 14295916741) (lf 2023543) (lf 139650460008506)) (node (lf 62126769446929) (lf 139103053766869) (lf 17114734817) (lf 126459138850916)))) (node (node (node (lf 1237127) (lf 12550824083) (lf 123710025195735) (lf 3244303)) (node (lf 100615582834835) (lf 105015911309487) (lf 128108608659625) (lf 1105987)) (node (lf 53330676293657) (lf 7315497029) (lf 9372026984762366017742) (lf 126455112319016)) (node (lf 8560118009301034123400) (lf 5973401685) (lf 966744) (lf 15033983072))) (node (node (lf 112161730035853) (lf 9076653869361651826838) (lf 123710025212113) (lf 3211569)) (node (lf 48380659310600) (lf 1597507) (lf 16040943787) (lf 16912449543)) (node (lf 123708011454617) (lf 1695943) (lf 1007735) (lf 131952938975276)) (node (lf 1941677) (lf 14564368537) (lf 17114816731) (lf 15301640271))) (node (node (lf 1187857) (lf 12550774941) (lf 59380608049250) (lf 3227987)) (node (lf 1286173) (lf 125908377247941) (lf 132507057873069) (lf 125354526933016)) (node (lf 11544101026) (lf 14295916691) (lf 2023603) (lf 105565599039546)) (node (lf 26941189365801) (lf 53332555767885) (lf 572024230804963390) (lf 139652204838996))) (node (node (lf 1269907) (lf 69823350956091) (lf 8781695141208057757862) (lf 3342703)) (node (lf 12819112095) (lf 647245) (lf 9298240007368015970476) (lf 126454307012636)) (node (lf 127005875364007) (lf 9003002018649834406084) (lf 974903) (lf 13893107776)) (node (lf 132503030849705) (lf 123709890928797) (lf 16980517057) (lf 131956831289446))))) (node (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 9298167940976811344028) (lf 139654889996480)) (node (lf 14295441555) (lf 69823350956063) (lf 62129454243941) (lf 10201653272)) (node (lf 14966841503) (lf 1679555) (lf 110620845065368920025317422) (lf 100066832859176)) (node (lf 57727649128457) (lf 122609976631447) (lf 7986798647) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 531458844581576726) (lf 140202699612375) (lf 3227927)) (node (lf 118209782145171) (lf 9371810785588751483038) (lf 132506789388457) (lf 14228185172)) (node (lf 123705863954589) (lf 14832771277) (lf 62129856913457) (lf 102266124582956)) (node (lf 129205167055019) (lf 5973385241) (lf 8389615723) (lf 16107044931))) (node (node (lf 647215) (lf 106115288604825) (lf 1859683) (lf 3350935)) (node (lf 10805780617) (lf 1614019) (lf 68726792478765) (lf 94568200896536)) (node (lf 1368227) (lf 15101206733) (lf 1007699) (lf 13087719478)) (node (lf 7449468971) (lf 6376087579) (lf 68727664902236) (lf 16107823216))) (node (node (lf 5436088337) (lf 16980123805) (lf 15906676933) (lf 3211615)) (node (lf 1810589) (lf 8486466157489704943750) (lf 132507057823949) (lf 92369446043676)) (node (lf 56628540153895) (lf 51133264076883) (lf 1859763) (lf 116560715481146)) (node (lf 35737416605737) (lf 68725718556749) (lf 17114587327) (lf 138552827412566)))) (node (node (node (lf 106663500726406) (lf 450611) (lf 1826911) (lf 3285391)) (node (lf 14228357266) (lf 69823216672815) (lf 7584161893) (lf 11543085063)) (node (lf 35736342749209) (lf 1925327) (lf 140203907735787) (lf 13087604776)) (node (lf 57177826205704) (lf 8191327264458147414166) (lf 17114783927) (lf 1597519))) (node (node (lf 10268844169) (lf 101717107859607) (lf 9371950412022486253726) (lf 3178785)) (node (lf 18143619768329) (lf 4362584096) (lf 7449976939) (lf 15033491552)) (node (lf 106113677893785) (lf 15906611405) (lf 508967238012370992) (lf 11543371820)) (node (lf 59376849494058) (lf 14564384981) (lf 8523833435) (lf 17047249022))) (node (node (lf 1433745) (lf 549473243359494186) (lf 15369789603) (lf 3162443)) (node (lf 32437673631771) (lf 1613893) (lf 68727060930605) (lf 10201096216)) (node (lf 11476983971) (lf 16174948497) (lf 2056437) (lf 117659958689846)) (node (lf 16040468655) (lf 14698569883) (lf 2072827) (lf 17047347326))) (node (node (lf 14026940553) (lf 138551351525532) (lf 61029942616103) (lf 3342687)) (node (lf 2214846487) (lf 15638077637) (lf 132507057627309) (lf 105563585773596)) (node (lf 127004935774371) (lf 50583239802948) (lf 16980549845) (lf 126456320278586)) (node (lf 62126769446957) (lf 105180088500219139439820828) (lf 17114833137) (lf 131956428636256)))) (node (node (node (lf 319495) (lf 12282388643) (lf 69825364418591) (lf 3326221)) (node (lf 47832447049751) (lf 106115691372719) (lf 13282160193960349040680) (lf 12482723847)) (node (lf 35736342732817) (lf 1053962173398220994) (lf 140203773485287) (lf 117659019165736)) (node (lf 15637749927) (lf 9076798001593970114710) (lf 7986815065) (lf 14362001475))) (node (node (lf 9887797121270329483268) (lf 9076653869361651925158) (lf 436900847076180000) (lf 3326247)) (node (lf 17593863946248) (lf 1581247) (lf 7449960491) (lf 15436144742)) (node (lf 123708011454621) (lf 778319) (lf 16175177961) (lf 123156845821996)) (node (lf 1450157) (lf 14564384921) (lf 16980599003) (lf 14362992726))) (node (node (lf 1433759) (lf 12953542829) (lf 1876069) (lf 3293515)) (node (lf 120409073885339) (lf 14295867589) (lf 110016382146554406048989228) (lf 116558433779736)) (node (lf 15369314467) (lf 102157552558725185994768402) (lf 2056439) (lf 131953610063926)) (node (lf 16040583343) (lf 68725987057755) (lf 2089087) (lf 126458065109076))) (node (node (lf 1204243) (lf 35738356244535) (lf 131407143297191) (lf 3211631)) (node (lf 6375596059) (lf 1044953874094915720) (lf 139104127393965) (lf 117658213859356)) (node (lf 100617059360931) (lf 14832836821) (lf 1040503) (lf 12885450816)) (node (lf 91882494582086001678942224) (lf 121510733455517) (lf 17114734785) (lf 131956697071716)))) (node (node (node (lf 1368199) (lf 1499191) (lf 123710025195679) (lf 3260687)) (node (lf 118207768879251) (lf 105015911309471) (lf 16175145191) (lf 1597575)) (node (lf 53330676293649) (lf 7315628109) (lf 8855513644349823500462) (lf 131952670539816)) (node (lf 10994736874783114616866) (lf 6510288983) (lf 7919698008) (lf 15301640259))) (node (node (lf 253969) (lf 9076653868811560468630) (lf 15101321425) (lf 3260721)) (node (lf 10268893321) (lf 565315) (lf 9224444023324234498218) (lf 16912539772)) (node (lf 7084274890716363292816) (lf 1827023) (lf 974947) (lf 138550008840236)) (node (lf 3288719403) (lf 15101272217) (lf 17114816699) (lf 15302516836))) (node (node (lf 2214731789) (lf 16980074669) (lf 57181383442500) (lf 3178841)) (node (lf 50579682598938) (lf 1026937276964839618) (lf 139104127639781) (lf 126454038577176)) (node (lf 15302230178) (lf 14698602707) (lf 2056419) (lf 12482797626)) (node (lf 35737416622125) (lf 68725987057749) (lf 572024230268092478) (lf 123159664394326))) (node (node (lf 1466515) (lf 35738356211759) (lf 9076843046387410583718) (lf 3252619)) (node (lf 14966595743) (lf 745551) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 6715398561535624495238) (lf 1761367) (lf 8523800679) (lf 116561118134336)) (node (lf 97318390276241) (lf 139103053717709) (lf 16980385985) (lf 138553901154406))))))
set_option maxRecDepth 524288 in
private def p2479497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2414062838b0de61bfc24586fd05ca231437b46f391fa24140628854871723f448280c50de623f448280c507162156480859c871723f424286ff091e125437d86e708960e2c23f8175118e1baa379c6fd0af216721c5c5750b390e262bb859c818b1be424286f30de20e6406283890dee0b942c8838b0dfe0d2c17882f9105a215418b887d8a1a114423c485585ae0b6437a86fb074e124c36180330dcd20b620e859786be0e321c5c59105ca0e6424286f30de21a2424784950df61b9c225847f02de05cc1c586f5074e1b0c01982f9069a016c007842306c20e321c5c359106e15c416d837d087a0bc21c4c6f10d120e841ce86c30dea0e2437f848f092a21f21c4c39d0dea0e8436180c50b2e0e6437c84850de61bc434483890df6124c373838b08a621521c5c6890de21bcc1ce86f50df20e843618033071617d4381882d0dd6164c122883b08f6067411d85130416028402d482d8df21804377889f050620b244fc8f70df121ee08582ae905b17741c08441841e089a1c5c6f10d1205bc42a4389889615c416d846909ce1364416831703330d6c1be40c587321be424286f30de21a2437e848b09121bfc37d834b018a1bdc173839d05e20b6c37a40c58df2122c37f84890df6123437385970732121437986f10d12243437a83a70d8603141b0887a818b121437c834b00660bec16c82f90de21bcc3448389033215342b68701018a103c210838b0e0611042d280cb0c02091437786eb05061772062c34b0d120e4405180c5088a23dc25dc3d50b950316019813b018a227a1c4c559089e11340078317013e10741c84199890a1be41a5803305f60b6417c86f30de21a244878157001e027c48a841d07120c5c26c84410196066403f853b097615aa48bc1fd00b524561a58445072217d4300810b0b2a1c0c37786eb12270a0c157491188de176a487c3d50df20d2c01982fb059e1bc4379890d0dea243c44d8700921f17ec37c490d86b215c416d837d105a242e26c8907889a11a2482c905120e1bfa482c8fd090a123c24a848b0df61b9c37e844b120a16742ba857b0afa1bdc37582e5121305d423f490589161bf41cc83a307520e7c37a86c3120a1bda483c8fd0de21a24480859d07320e8c1d4839f0dea1b0c37b89050dfa1234244887d90fa1b9a482c359090a1bc434482e50b22229404f800f08a6051c23f4901890a15d42bb85790af615f438186fd0dee1bac28882e508f2120422581750df6124c373487d90fa1bea47ec90111fa1be2480c59b11fe1c0c2ba85790af615f437e86f70dd610842d0839912021b0c052890385ca0e52480c399074e1bd4172883691ff15dc2cd48fd91fa16841d486c291fb166c2d085750af215ec2be839907461bf437b86eb0dea0d6447dc0a505ca0e4a47cc4a305cd23de2fd85f50e02169438148f58b4a17222f0c2e5114a159423f45df8bc214f42ef48f38b62093a478c5430a921772477c7d90bf61f4a476c12f02621e0a475c5830512089a474c42300b5239e16d84688a57140c29548e585ca0e5a471c65106052386109827704a1237e172859108fd23762c7823891b715042ce48d9891e1e2246bc3a30b39235620885dc91a71c94460872891a30a8411c48cf82e20a7411a48cd81161c52465c57d10d92326377808b0efd231e2be859c918b15ec2ce48c3828e0672460c295047122fe0b6823a917b05c402d48bb8992173245cc085001d22de1df8131019522d62108394916715f42cd48b1889611a2457c5790af61c741728716915b130429d48ab8af215ec36f82e50db122a612f8770913f0d2c17c833d00b607f40ce81d5113d229e2df8254914b0b942c8839291471694450c4d30b91227e1a5853b08ce0bea44ec5ab0b95226e1b785470b95226623b85ec912f1e1c4478784912b05b410b823a9127003c448c2c705920bda447c4490912117a446c171110b221414b888b8aba08f2444c16d042e08d2443c0fd00b5221614b8234910707ec0b8819c91030cec19e82f890ff07ec02d487d810e21ee0ab800e90f306740a3815e90ef0be417b832505bd21d6242859a90e7113c42a487185ca0be2437c58d072121b61cf859c90d7123c2cd462b85ca11fa312c6250d0618aa434c159001d219e363815b0db92196396869110a9218e39c86b30f421f540aa88548f2b1e54007486186960be242fc39d0b392176245859a90b71a9c3d9805a90b31c2c38c86010e3d215e1cc859c90ab021c00747618ec21a6400748538be21e0a428c3bf027a032a427c2090339213622a856a90970a242ee484980920c0c30d86830ca1211e14182ac908b0d641c9484387c2046421b48418896127423d483f82260aca41ec40f0bb120ee0a58219001d20e61ac8390906f0d641c6483589821722419c3eb0b9520c609d805a8c47083c2c3402b809200ac30c86810c25184602486110c4500e601c80748b0f161c0b38224905f082c016819c905b0fc41fc831690570474157482986c615aa413c3a30b3d2096224845c90470c5420548218912166a40fc5ab0b91207602481f70c321a0431d481b826a049c02d4819894205d40ce43138626003a40bc39f07521b6240ac7d1073e1f4a409c75509161d5a408c399073e1f44407c2db06f9203640687f509161fda406c48f09121ff2405c753091e1d5a404c1ef0559) (ReplayFast.packedGroup 6 0x1d744e787830b56194434d877d03662764152878d0aee10344eec40f0bb92766027804d0bea0a9a4e7c3df139d2436328825d0dde0fac486836512f20e641d1839d0f061e0405289810f1a10841c88361011d25ee1d3859c8ca31d1432886ef07d615f42ce85cb0b9a226c2cd83a30b4a116c3c1878d0f0a17d43c4815b13121c2a328c7450ca21b3445cc3a7118d194632887448cf308140fc805a8ca309743ae86510f12231c44e875d0b56083c2be83670a96166c4c485c908b219de45c870a8ca326fc47688c7137e1e0c2be81b3073a1e04206840f08421e34144896c807300bc01c463f869a111228fc3030a0e19443418676881b0efc1a58444872b18fc33c8630836710341ca897b0d8e10340d9839501ce1714138851f0e6a234e2bd885e8a3f08543948243043e165405288d2872b039c28f839493830e741d386d8936f1654054823893230e9c46d4823803a007c360858f047d147e2e28365136e101a1cac3d5072a105c366439587aa06cc073890d13b217141b289c11046101c4c0878d132222744bc875d07320e7410a85bf0f02108405285ed072a08fc17281d50a3d276e2cd84930f0924362c7890c93b3039c2e2826f03660f54150890c93af02941c7497d8eca25f24eac49511fd20ee2ba883a916f0e743c08033014a22da4e9c4950b4127462bc848b0b31273e1d1897882a305442b549cd82b61c7a317c15b0fe9105e1d38978882b176420b841510910f2e02486190d0218ba0d9c40d03660f2c1ea89b70b9616942fc87409397028c211838e936f095c2fc89b693932624383438f871e156c1ca49c7800a023a4dbc3d5113a26da481c59112052706182830d08150f2e20689c10b8a0d941e581b28c3f19e430f49c58bda146c02d49338aee24ca4e1c3a3074e1b6a4e0c7250e6e26fe2be88d6937b0cbc20249bb87460e743ef49b98af615f43a74039869e00e24dbc5cb0b4a1dd216fc2c705bd26d61ea89789367121445949ab87aa260221ec57d0926167a1e5c263080d06ce2068729087a1c2c3a288b309261e1424a8789091a1e1c242857d0d361df43bc83650b8a26ac0d983cb079216741cc839d0f0216444d8c2e5071926ae21e870b0e8a22cc2498785091a1e1c225840d0e5212543c484e9090a1a6c1ea832b064e11a40ac854d1356144448649ab8a7611ec0fc817e8367112c2748405062e0d2c286853b03f221a4004817f08f6155c0d984be887b1d1421e88b29317027c1c8443d8e8a15f42ce8485081a1ca434d877d0ef20e8c1ce83a70f061e043668033087a1e1c24488b982b61e12206c3d512f610344d888b9121b26043c648bd847208dc05088bc91d3260c2cf48b98b8a0d9445c85750aee15ec2be891d0f9e1ebc36086e50fd21d6c24f83b713560b94052843d048624341ca802f02fa23a245cc3d51172260437248b986ca17142cd859d090a0e8c1ce86010fbe26ac3f6848d1172091c38c48b9880e262c35787190956082445c49b1881a0f544cf89af930220124d6c2750a02176a4d5c3b70b220b944d48405132f0f2c1e4838c929705d448086dc923b15dc48e45198066032a21ec3bf0b220b9441689a905f2252c18b843d069a14644cb839493530cac19382f0934f1644172844b08f20e544d2c5011079268e1aa839d06d5268614c829700b5267e1ea8992933b1d3c1ce893a916b163445a499b8bea1e2243fc20710fd0a9615182a500b526661aa836a932b0294065483b848a1a6c3bc857b0af21e0441d8786881b10341ea89910bf226524cbc0a300b526563c48993899e1732438c03310e126462fa840c931f00b403a48238616208a4c6c4d3099e1fda4c5c307062210124c4c4950b35261e2258478930b1294234440d8b8a0d940738407881a0c24203483b814a05d441d49838a820daa4c0c5a50b9525fe225896492fb1a6402d497b874e0f5446dc8db06d525e62ce853d0b9525de049840f072125d62a6855102e625ce289847a92e3082c4b7c031033908ce119819c921315342a8890892db16942ee49158af624524b5c39f118925a60ba89678066067230ac67f0c2925962c5851108f1258e2c584530ad52236120888c92c30e4c1ca835f0859257e2d5895d87ca172a32cc6590605256e248818e92b30e9405e495782c608fa4aac20f0451254e2ad837c910f08ec11c81d3110d254613a823e917300cc46188b8929f00cc17b494d87be0daa4a5c2e5105a11e422883169293024c2078396928f02542c48226928b13242e4461b8c3601224a1c3a90b4125061cc85a0927f022c3ee493d82ea08da49dc57b0b3d24e62cf89378a7e117a49ac0a7047524ce2be875a8ca7194c181493182260aba497c3e106d524b6052839292570e9408e80b89253079c159492783de0aca492c0a50471248e391815b0e810dc61678370924307cc159491f891e168248ec5791001246e0528245047124661328740922b123c2cf490f8af215f4400875b014a2292332c16d046d1956332860f8606183c32a4831825620c2486c0a5107720ec11d4905814a08ea480c44b0b220b9424d847e91fb133c40f48f7802a005c114489f8b2616543eb839d0fc5215622e865b8a8a1722306c16703150d16033818b0392012430c860d0cb60d12321c0490526187c33c86428de70b741be438b8846028c1c840c591fa)) (q (ReplayFast.packedGroup 6 0x280a520c4ed148129561d385a0949b1cf42728738817702ec5264a4f87121dd2526c6cb147229324abc27512ad293636583a70eea17bc4e98770817702ec5268577149e1b842fd8a5393861672528c119055d293e4ea8a4d8dca17c42f789c313a61b82525c27d13e129262f985ff0fe5214e429878c948f291440285fb0fe529162f885ef0fdd290627987f683c70b2c166856a8393078c0e4818a88770ccc19b843a941b17fc2fe87ee84f3164424d8a0c817728e41d38a410176009c08d80bc81770e9c2d0859d1306124c24a85410af615f41b6831b148a09e432480bb144b043c13d82ae8c931ee42fd87c48177289430c861f0c9218a416a8001004a026c05d427983c209e41564a45823a2564521c187056529062d08495147b28f43c68a3f8bde1e2251ec5f30bfa201251dc66705c528e61d38388945f03c407985dc858b0ce419b85d885870b0c162854a882716c42098a2e946b1c4c51a4a3784fa177251ac00d001619c2519c71914461c8a518c2670dcd28be14685dc930b0b644c24a2d85b2126c2344a2b87660e32514c27d126128063be8a00944f09f41574a25802a004c05d4a2384fa20aa50cca190725288608e82b2943f16c413e8580943b047408986f894371d2c006800b0d4d2866054842d0719285e0e98180942b16c42c04a138b62140a508c47908fe07542904a0f859e117a506c2e508962404505c479141307540a3817e940f09f415648d583e60ab22c0c58111a9140e2bf85030bb528161f084369407002c3404a01801a002c35149fb871e0e4c2f189fa93ff01244fec67b0a0d27ee2b2847893f3002c006866c93ef034c312809893eb0b9423c89f38aca0e324f8c1e7055927be006800b0ec11d1e006874693db160c11249eb8b16145c23c49e98fd6124c38c49e78aea20e44dc49e583ca130c424466f8c2219ba4f1c51708a212fa4efc7bb07521b523d7c7af0f75269e36883a10d2123ae37283a90fe5238e38783a90da1229e40b87df07421b6a448c5c307a5203e3f9839f0fd11ebe1cf87b68f5b15c43d4c44d0ad51e9610a82a1114d1e86222834b0c091e7610e821b062101d6017834f00e91e662b8880e8f2b0b5c1a383f906611e462bb891d02f619fa3c7c5cd0b920f6c1f685a70ca51de6107822488fb11f42ac848081b30364188474780161a7a1a2c0f106891cb61db8890801f1aec007470f8d5e1e3a378c6bf0ef11b4634386d08d4f1a543a346a38d361cb234fc6a70f291a46355870e8d131adc37846838d121a0a340c6b30d0119fe360867e8ce31a34338466d8d2219b2335c33d11d50c5e35183168c8f1a8432342c980420b2215ec69d05790b9e19e82e685831a8c3354019866a0b0400c43178d3e0c5a006c00d062d002e0058316801f1ea4007478f8f3a003a3bcc7ad001d1b46368800e8e8f1d1c007472d8ef2003a387c799001d1bc63d2800e8d071bc400746818f42003a33fc7af001d19c6387800e8cdb1cb4007466b8f22003a323c78f001d0c46188800e85930b2400742bd857a003a165c2cb001d0c1e183800e858f0b1c00742cd859a003a322c6470c89190632386408c73191c31c46378c8e18da316c6470c59185e3238616860719b418140498cda0122331c66d0cd50d5e33f83568cbb19fc33846578cfe198a319c67f0c65189e33f86268c431a0c47146198d0218621abc65d06ad0c0e32b83028093188402446198c32012230ec61d00910d161998344921f126c4d348bd848a22f228fc3390a3d22462bb890e90e70b344394877912221da015c013005520461d1881092770e7c49d45e18b2217824ecc57910b925d62bc882092e312ac4b848f989122092475c2c911f1233e10a88ce9107084c475450b8482220a0b5c01702d50d5e16183568a130ce428442d5857e0b52283c3390a0d106e19c850a88330cdc20d42e3866e1062169c2bf05a500a6009802880330064171409b802a026a04cc015013121a625089748cef0a8433b4035803600d21a9c33b06a502ae00e80aa8303007c0c0417f803e05fa40ac9bb102910b619f842c8a3b0d0428e452186821482217c33f085d10ae19f842a85cf0b2417345238682148a258c4b110d227644ef83a3018a0fac44e876b0bf21dd44f0c5a51065277e33980c493b3095c258494f8b220b9423c490d85ca253a30fc61f009122de28085ec90d3098c25846778b1e16fc2f6465185ca1da2327c493092a1fda2e3c5a50b8d12c625886cd074e194434d87790cee1bbc327825d0eba16ac2d0859d090a15d42a0857b0af21e043c385c906da1304167845b0f0a056c225846910d2092c2aa883b814e08e233bc3a70ce70fac4bc464f89621b341d386510d361df412e875d0b56273c2d0859d0f0615042bb878d0c9e17241b6878908b6125433b464f93b20a92258c90d0eba12c44e788ed0c9d12c6486875d0962193e377863f87d62272258c90d0eba273c3c18651035a18fc45b889d0b5608443bd877707b20f9c2ce83670a96166c2e484b108b20c0c32786810ce6135c4c4883a916f15d42bb857b0af21e343c08787014a0ed4210886f071e15a42b08899913208fa31fc90d139e1e0c328869b0efa06cc2e289df0f1218fc152860490771c2c12288b68c7f013c02682a710760e642f3863e907716842ce849510761c2a4efc275121a) (ReplayFast.packedGroup 6 0x1c24019848f0ee212243b7848505521d9434c8917160a0504581834f0af6194417c4b0586962a1c41882cf0a2622b42304b0385521dac0a0834f10e21672580c3bd025603fc3b5859d073e1da41728591106d2bfe08582b285a7117c22e831d05a52bd62cd857915e9283e507837c95fb10842c6838c95f705d42c98245046d1166224876f08b2128c57d870888b311243b7853f088e11643b58afb0e1216741cc83a3073e0ea43b387690d961644172847f108a05bc04f876095f714fc57b445995f611643b84afb8a7e21aa22cc4590bf61dca57cc70915ef124c2cd487187320e7c1d4876910e21b2a22cc54510661d9c2e4845908922bd6573876e95e71264578c44b026715b4234412582660492542c50d08a2253a4a4c59108fa11fc28085110aca1dd41418a851292177a577c50d08a211ea533c49514ce05d43844aed832a0bd2575c9010ed1299e2478a66824b049402d462d88962404316894e92ff12644bf4ae985ca029445a4ae78b3615dc3ba857d0e8615ec3b485a1073215d41ac8ae70ed610844d84ae787320ea43658ae585ca2a02473c57111cd2b8e2bc8ae1891a166a56fc57d0b3d02be05782ae93cb133c47a463b84fe0a0430886190c7627941eb83e3158a19640fb8add8b4e131c2e449e58c3218ec2e585cd0b4e16a44f2884909aa07da56dc28312d9279626689e4815704140554ad985ae27ba4fdc2e513f52b5e1ac8aae95ab0a0c2c18778938b271428f4ad38b0611fc0b1877895a3172c2e4831f07ae194a554c2ad05662a3c13f811f109107c60f88aa8959f044c05e4acd84ea0aba565c1db056520961ef8980890f121c4124ac9898223d2563c3d7158716a42e544c389862b0a562c1e513ca2124561c5a70b912b062f281d7054d2afe1ac8798957b24843844abb872208ec0e98107054d2ae626488f4955712445554ab78aca15644964ab587be1732559c2170b2605ec11f4aaf87262abc1c64ab186560b7a557c10500f602aa556c38f072625842b48107136d2a962d68aa4955707cc0c5438386aa0e0a554c11f05652a9e1ac837c954b16bc4244aa388a215aa550c23b153f086410b82c8952f083c54b4a9d812a02e254dc11908712a66045826a93330f844cc4a978506161a54ac11905652a4e225847e9523095412c80da951f0a0408882ae951b032c096808e92b304744ac433186920cc2545c1d11515004605e801106d92a262c18a889517053c0d549178416245a544c20f0506089a460c215118110de05c8977086d2a1e1a582fa871715a42ae838a950b15f41418227150715242ed4a818b2a02944224a7f842e08641634a7b884220da53ac4d308b918b60ea817e896b094403c824f04a212d4069862d0cb1293e26785c893bb098c37c494d814e0d8445247a183e620fa1d2c3a5129902d605d80b5092a1e843b386cb0ee20e9c52785f5139e1daa3d0c0b5092a1234249848501761e8436b87d50fae1f642258a7b0fa617d453b86010fba29ec3e985ab0b8a1dfc53a827d0732277253dc3a914f60e243ee4a7b8752259417288c50fa129d62ce83890af61f7453687d08f43125453d86e114fa1b6c30087a094d70e641c447a1892a1b8424684930dba29f436d85ab0b8a1b345358a750dca0e2413e839914ca1e8253ec5ab14e529ee249848d092a121453d841714fa0e9c535859c882f0f7c20b4a6b890a15dc5358a770fe529ae2bd848514d529f61d3838914c129ee1d385ab118e1fdc3fe83890eae112c4bc859d100a164c1ef85410af61fbc1b687e50b920b3c1d982e5084213041c68a798aa611a253bc5750aee15ec48e89330d821f3c3f4844b06960ecc48082e502f611e441682f10a1a0b1c16c800a93bb27743d04a758bea1b6c539c3df0b9529c628085d894df0b943ef4a6d85ca2592535c5f514d31f7c3f682e512fd299e480876c94cb103c4b640ed84f60abc076825094c71f9448087fc938b078414282ac9157127c32ac59308a605ec23d40b5816a1b5c36a86870b42166c1cc89c3138215d42bb857d0af21b9436486df115610841c68445071e15841a680a9054a271205ac0bb14aa195405a8a630fb102d63bf85a107421f441cc89430fa6171429280b50c0a1f544c485750af21f5c210844b05ca126c222882d13d60d1c3a34a638b42166c1d485770fa617d43ee46758512176a26bc4d7060619d2530c7f70fd617d43fd46558b4223fc1d487dd0bf21f4a1f7c65507dd237614d88dc81eb03d41284a3391ee1a4a511c7bd0f3e1ac442440bb81761c24511871514661b1252fc11b056528ce1d3872114661c2c2f983890e4528ce3908a5f0bf617bc5194a5f890a0e9c390871f091e122c38d871d0ada112c2ce85410aee0db439182cf0be211a438c84f3023a0acc0f7870494bb0d7c2b54a2394461c52472c59111c9288e52a86c4817702ec3ed86e314461214249848d092a1fe43ff844b074e0e2440183a7100e259417288c50fcd296e08d861c944702ec3718a550fb5256e3e5800d00161bc205dc0bb14461b5a05ac1f312b60acc05a85a094471d9c52d84950fb223bc2fe85ef0efe288c3ee4a5b94b623fc3ee4a5b8be217bc3e987d914b30ea44e947478f661d1a27bc4930b4113ae52b84ea89db13b427b8a0294af13942788a038f8e0034005800e89d71fdc3df84eb001a))) (q (q (ReplayFast.packedGroup 6 0x166c2bc84ee96e70a0c5b94b7b93e6120a5bcc57716e717d43e74b71823e18422abc33d0682157c2ab848296bb0cf419f8591076220da4c3c33d067e0e641d083a716e514de19e833f07322dc2271c7c70a6e138a27fc5770bde1f3a277c49f0f85138e5ae89870f7e060c26087c7067a0c3402c84ff09c613bc5bc87cf12ea1f0c4b28ac508a605fc5ba85c896f32d744c387bf16cb124c47f44ff8f7e124c187830509fe17bc47f87ce930f2d7426087c7067a0c341a084e914921cc43e58b650efa079c5bc87cf108e2b8c3a587c30b26261a5bcc33d12fe2b8c3e14b77903e1d925b8c9d70f5d2d8e0f3884696bb1f1c5b184e90f7e1c4c5b88b5d12ea1f0a5bac30d061e0cfc18283410b5616944f786770f9d2dce3db87b30b2a20da5b8c7c70a6e1c4c5b38b6309d21efc5b8874b02ea20843e14b7196ce058c2ce8b6b0c0217d43be8ad50f9d2d9e2bc857d16cd2d8e38984c10f8e0c3c18285370ba61f2c27f8b6316df0cf42bb85790f9e25fc3e14b638b3a2dac2fa8b6296db0e644404b6b8732277c440c03311012da60f6884896cf1f0c0ba874a95e709d413b8af30bd92d962fb8b6391ea1f3a5b0c62103be07b430d4b5f85b60bc22bfc57f10412d762508ac495870e645614b5b8aca0e5a4f6c21313d92d6613a82ac96af193c38f422b91fe2002111c22b0a86088a5aac1b30efd2d4e2c9817b1566030411b4b518e2a124c3ea497792ee17720e7c1cf0a412d3e1fe8444969b16942c04b4b841e251a200c2d708020df25a4c53d0b9127b614489ec968f0fd41ff8a1a839b17740e685d8968b012433d4b43829a05724c5c36113152d061d48388967f1fec1418752967b0f8c2e64b3b89ce13644ad4b29848608e21e5c3cb024113be27784dd12b50e6e0d284dd0a1a12fa1aac3e106aa0e6c1b540d781ae224253cc56514f123ee2ca88fa95e716fc2dd85bd13dd2b1619e834108f92a160fa8ac4934b16444d241c9892207220fdc24103f527ee2c589fa9433165450c48879626221a47dc3b711f518b624d862c94af15c4594492d8b2a24b2516c44b1459261627389848f231e4449949358b2a24d2526c49f150913b62728af287170ed41c544e389c613b2524c4df14ad214e52488529483290452649e38b76278a4f5c45113d527e639889f893df1d944f7466b804219aa173c02105cd2ce61df8a86966f01ec0654b3585b62cce17882f700de00d2598c1570cfd2cbe27288e683d707ac0c54b2d89821732548c7cf001a002c33f410184aa04045484b2b80ce01942964b2382ea164c5494aff852a085411b41fb8946164c0ba82e515fe11fc10381fb16452bfe0ba84a30c56159c2ac817509462bfa594c2db120f12a44834a93893a2a4a45ac49d116928c651887209647159c5914b278ffe099c37e4b258fc2056c39a4b23934226dc02d4b2182f60b2a58fc07b05992c76264845c9637099c3754b1988a605bc23d4b1781121b42568c69715a1040e11d8103046d2c561348728890f132c2434b13803a007c11d4665842e1992588c4bd04a92c3e260846895ff2bfc11b819d006226824d2c2e5129e26941c645058afe0a1428285da961b09843614b0b87d60daa584c78103de1cd2583c77f03de1cca582c78703de1cea580c15b0fd52bfe00d801f03392bd612e86c295cf13242434ac3860a0cec19e8ac295b3085c0bd823a959f051c3384ac385be0bc2540c6e3129316944ae4935843224d245ac44b02ae0b2423f488b8ace114c0f14235911608d2240c59109460b9424043d386c601f41e947758016023234bc5a7098a1722321c4890b3d03ee321877301f61d7434b85770be61dd211ec247040e07ec4d0805b014208f234bc6970b3521c605285950762211234bc6430ee603ec3ae848f0bfa1dc2321c6430ed60f9434b88bb0ee11a5e07d875d0c861a5c3b5475f87ca0ea44bc469787ca1a5a34cc3a90b391a5e2e585a50bee1dd2321c0fb0eba17fc07d875d0ee6190c24786010ee1190e2cd853d0af220cc3b78ae70ecd11661ed8ac281f703ec4ba876e81f703ec3b384590e12124c2d0839907460e741d3876b0ed21b2c17288b30b361d0c2bb80a5116a1dd222cc0fb0ece116436583a70b3a128c2ba857b0afa15dc4c187690e861dd41f082e502ea1dac23f83b3084227ca22cc4a308b215d42bd857d0ed21d0c17283b702ea2adc23f44598066128c07d876711ae1dac1df859d0b360e7424787690ee20b94430441585ca29ea07dcaf508b2037434b8763090a1224247876f0ee203ec3658113082a1dac1d482af05660e242ce80b9159e070c2be80f900c6190a20ac4150ed219462bd84258742167220ac34b07721d941728a850b220bc44168ad881f7123c3b884890ede124c38484850eca1a6434b875f0ec60ef401980fb0ca2109448b88710ed60d2c54382f9059e0b942308769098214ec2fd85f50a02144c3b9877500b6169426884c50bb60a1402e841490e319441de886d0b3a1da443882e5069e2a044be874302e62522212c65100660ef434c89e70e86021c449816f084a1dac436876901461782212c3bd150e0de4206840f084a17ec3ba8adb0ee5279e12280a1019519461de857b0afa1da4572874281f7124c3848033077a123c3b884890ede194457f80fb01fe2c040ed89e71607091440c46518926) (ReplayFast.packedGroup 6 0xe342138a77006f1c6c2d0848f0bde1c7a012ca5d0af200943c387ed0752009c27b87f4804f04741d783590aea1df41ea8436804b15f44408a5d075e0d642b78365015a14fc2ba82e5114a20dc049842714ee2c5411889430fd61edc1ea8403143a1be405b8027004a0b4c070845d0c960c8c30b883f03ce00da118c56f0b6615d43c287450f6e0ffc500851708a2120c118856a962b17bc3274a7785ca0d643be849b07fe100c4f5877494bb02b42bc857b114e1f8c52e84f70fc1297616d84ed13a61f92440c0ad049615dc3918a5d0aee22043ee83a70b4213dc24284950ff629dc40248818aea15dc2bd87e9123a0b941d9882d0a7a2c544038b5b100a22044a28703130e1fea5adc3b305ca293436a82d715212c562bd87e906b20ecc2b783fb0f321fec24987b694bb15dc05687f311d62c542bb857b0fd224744998575075e1f7420b88070b9e13dc3fd8a5d13a6201252eca4d0d8215b4276844b130a2a4453f8a5c962b15dc2bd87e9123a24cc2ba82e5162a258258ec4f70ff52c5604985770f1a1fcc2bd87e9123a24cc2ba86090c0e127c2e78b1512561f7258ac2e50ade0d64182856b046211fa573c01d00420e4a562cac50fe50b060ea82c08c4b1e2c312877e958b15dc40386250fb92ab600e801f04692906288847a805703e40e1802a941f1bfc134873c815702ac1c649ef823a249a4efc2790ff522062bb88810f19268629e895c930f0ff40fdc3590ef9014602881fa90ff014443f423d80a208f23bac0510ee925860288aac824b0144092491780a2245a005c05100150036028800c924301444d042a580a20a9245ec051117919e60288678910f0144443491b80a22582418c0511061016e028805a9037014440d4909889613a447348818f4220123e7c5bf0436258a3e5c4a305ca24223e3c26701191f0e13086ea80e701bc039819c8f7f098437347bb85ca2aba1cdc4510b820e6a3dbc53f141d1ece27187e08efb0ebc3cc474b8a7e124458e47318f162c54377462587be260a069c53f0996124422e406d80f2034c312809a806b01b401a47139592239a36ac49f06960bc2117c901045e240a29bca410e7e13a440144e38a7a2512169c53f05a50cf6049833b842a08ea182c4530aca0ebc4528059803a2c7a028c051060a1f2c02c85770afa27bc3e7874b090a17c4490405186761ecc02888d70f75014619d87b300a20cf4245848f0f861efc562885f0f6d0cf619d87b3067a1b5419fc3a70b3d0cf619d87b300b201441df888109521efc27f85990e960e7429b433b860a1f2c19d85f10f9e138c47f433b8676277c389433b8e62014419e833f06761edc41b8b5d0b1a1f0c56187ce86771cc402887bb073e245419d87be8e630e64389c4e30b31155e13b82ac89c70144245848f0f861c4c3df43418b2a085448d430589c61cc43e783050efa016419f83410aea2d9c2bc857d0f861d2c2ab87c689c7138c39887cf00a227442cc87c3091e162c4c387be89c71cc43e783050efa17e4271498780b20cf41a08986958b016419e83410b22261e225849d08f10cee02c833d067612a45af4765891e23fa389c059093a2b1419e833b05b62bb202cc0590e2513fe24788b2860b014418287650b5613fc4a287be89ff13fc3e180590e260cf41a0849d089611e42c5898689ff2b9c27f830516ed13fe27f87be95cf2b9c02844ff80b21c4c02884cf09fd2b0e24588fe860b0c144c3c7cf0e63169402880590e26172426484cf0f7e13fe0ad8730860b0cfc1a086770e9615f41a0833f0cee1d2c182877902c613fa182c051060a1d2a27fc0510b36121424584fe860b0c142c587c3061f122c4594253899a17320cfc19f04a501660288059061d24865be85a080b301645ba8051128a1efc4c4833d068215d42bc87c30896126c23c47c7853617b229bc5370f6d1ebe26684ef87da1732187c30d0e95016602c877d0f96014424a88ff0be61f3a02cc7cb061e1d2c02c827509de1f3c2bb898900a114de19e833f13ad13be19f83410b66163c2f644e38f5e16345b6430f80a20c3624a88b28583051c0c042bb823224820bfc35d0595053e0a7817e80b32354028c2c106820cec27187c709de14ec18689df00a2277c100830f0e25014615d805900a20aa410689ef0b390c3616086d506820cec27187c709de14ec0ed860116f21df42ce89870e962dcc15642c18f8e13bc18682c116f21672160c3410676138c3e386010a760cf402c8051067e0e6429b87b315860e743db8881071e027c160820c8a6f0e6429b88810e2514de1cc833b0f8e2de419e82f105b62bdc3df430d86820cec27187c709de14ec29b874b061a2d6c15dc2bb0ef92db63dd833d067e2dba5adc57d00b20144154820d16da1672186c7c709de138c19d83410a760c3429b874b03b6080c100877d0c0e2d6c3894b6f87321ebc1d188370f652d6e15683050b161f0c579c48d11650c1619f830506822bca29bc53716b616725b5c09d04752d6e19e833f068215d42bc857b0f861edc23c80a516b527be2bc8b6709ff2b143e1430f8b3a16845b784930f7d0c361a0833b09c61f1c277853b0bfa13fc2f785fb0f9e1df40ed830d00b201441878305140e27bc12f820d16d61672492c59512492e0613b8a50858305641604b7f8052185430e4b7d8a6e277a277c4850f8e)) (q (ReplayFast.packedGroup 6 0x47401281830aee14f42a18a21055e17242e589a115a21a5c0e1831f09a60f5c31386590c72190432281f7007e018c14980b7013601b4001819e880305d424040d7884e035a1d2c359075e1eea057c5770af61fa4360891d126600940288577123a009405688eb0f1a1fcc05787fb074a1f7420b88070b9e247c40284a10af61fa449981750d8215d417284810f9611fc28985650ace114c20088e5047e103c0838843054e098438144018aea029c0f143a58aee1fcc05688eb015e1fec2bd87e9004a247449981750aea247c40284a1060b0c1431540d386b20ebc20040af8aee24742ba8025126605d4549878d023a2a7c0578acd047d02be2bb857b0fd215d448e8933004a05d405388b4804b15dc01280af0e4617e42bb80af0e46009438c83a901a61c541d2871b123e17dc38f40d3815e1c644e780d2874b02bc2bc871d0af61c5c056883481a702bc01285770e4617cc39040af804a02bc2fc83a501a602bc2bb87fb104615dc2bd87e9074a1fec249891d01a602bc3ee83a707660b943a58939100a0b3c36a48238aee15ec3f4891d0aea0eb441182e51059208e2bb857b0fd224743a58b5b10090e9605780250bf20e923d0c3ad05ba2a9a1d2c0d3015e00942bb8601100a12541d2843712391df60be805a874b29543ee40d3815e00942fc8025015e0e942bb891d100e1fec2bd84930fd214fc3ee83a712720b941d982cf0daa201406989188a7f0fec2b78359075a1eda1d2c5f907491056005800d0d210e962bb82d3923a15ec3f48933076624044a68790824b0fec1ac83ad0ad629fc55340af8a8204941d380af05a60e9458586f885a7105416943238016003438742d3815e04941d385770a821fcc4978702815f009409282d306460e9c29f85f7015d14fe09289cf05a50c8e2e283a706ca15dc56242d385a604941d3802504ce1df2169c0250aee099c40341258afa15ec2bc80250aee02b419182d30ac6153c2d985bf0b7616f429f87d30fa21f5c3a687db0e8e0ea43af829b0dea208c2d08b51120228b40be89bd024a02d229fc32305a616cc2bc80250a7e1ecc53b897f0f4203143af85f70fdd1ece52187fe8a7f2c5419180250a7e25fc3d987eb13d229d4131873692ff2c5419182d30b6625fa58ac32305a616f42dd855f0af229dc3f683a90b42121424a88e70ffa139c2748abf801a057253bc32305a616cc2bd8437015a20d43f342d38646009416987d3075217dc4e987d894b3240400f83610595290e3f6875f0df91e8629e8a59128a1faa169c2d30f420c8c012853d14861fac2fb8a6d928a1fba521c2d30f660c8a515c57b0bee1f92169c5710afa15ec2bc857505a61e841918579004a296421b85f70ff90b7616e89b1862e002c00682c692ff1fc453687f89103002c00686888f6700942fb864f12851e861918415804a10543f883a90efb17dc4e98802882b17cc01242d38fda1f7c3a8844b05a50f7616d844b093613b447387e514920d641fa877c864715dc3ee85770af61fa405688eb123a20d458e40258a822204012857b06461c5c21083dd0e2a0e9c20a85a1090a0db45a482cf08b6130438d8a790af61c5c2ba88af145510561918025110217c439043dd86460094440857b0e2e10841d68575115e20da191c57b0af20094440857507ba0e641d383230f0e1e0420a877e8647220401283dd13620e9c1cc857d0af615e42ba87b312fe15d427187a114861f5c19187f4948710841728903106e0e3400e874d0faa15a42a9856106c224040bd81e28f6715ec2bc87d10fc6290c21b87b293630e9c1cc857b0af215d42f887db0ffe10543f348d1842a23421eec57b0af2009444085770a8215d453b89d307ba13dc2d0848506da2d2416784c1086217d453087e50ffa29e421083b3136129de012888113a6290e2ba85790af625fe2fa87e50fb2192c3fe43dd93a600941ee88808c970ee420a445d87660fec55f43dd8be217d44014323930e1bf201bc07b0119009644080250af215ec01b87d30e320e9c27b85a10fd6121424a8a690fdd02be4e987ee806f00941d480370efe1c2c31283a9064615e43c383a90a820db416784ed13a61e2201bc3a9004a220422e8715082e1c8401b8541023a0ea4008868b0e22115c4c1895907ba0acc03180ae88bb0ea401288810c9611745a885a08c970ea42bd857913a6117416ac2d50fad117608e83a912b2290c2d042d58fa21f6405ec2e512fd02be495836d05aa192c05782b3038603e430840259102009405e87210e3215e42bd857d07521c7438b870708ba1c6c48f871f0a220ebc455894d0ce111762bc84370e3902f622e80bd0f0a1e0c536c3a909ed02f622e857d0af615e401288810a7a15d405e87f10fd61fb43a887df13d225141ac87ef0a2216845378399093e22ac4228ae7163e253a4b2c49f12c9061e24289650c9d02f608e83a90b4202f40c38a2094bb127c536445d8af2009422e87f1086e1fb222ec57b0af202b422e8787106a1e024dac5bf0c2d20d616d849b075e0b94599445d8752047422e4617842a15aa22ec57b0af211743ff87e30a6f0d644da877c88bb115c24d844b11ce10dc15981f303ce14da21bc53d0936112c41a88e6864713dc3c242d386b215ac118c21701c308643874025910202b42ba80250e3215e42bd88af07521c7438b8359075e) (ReplayFast.packedGroup 6 0xc372857b0fd20edc499857700061b943c882430af61fa405286c101960db43918a3f005a24821b6c57700061b944998791048615ec3f480a50196008c360836d071625043fd8493031a058c4428822928324cc2bb80030dca15ec3f48791014a090c1b6838b01961b044de438b84860a641c589b686db15dc00186e50af61fa449980a50aea090c1b647918aee15ec3f480030dca14861db85770a42201400186e50af61fa449980a50aee15ec3f48933093e25343c885e08e5b0e8c27b453f92fe21c2290c5770af61fa400186e5076e25042bb878d148615dc3fd89ef091e149400186e50af61fa449980a50d8215d427188070a7e1cb4172894d1206159408385210f22120a290c1d700b61484017834d06160b7c17949ef8aee000c372857b0fd224cc05285750fe627bc0f98a2109ed290e4a082750aee000c372857b0fd224cc052857514861c8c52ac24502ea2a845494a438aee23543c649ef8e4609140ba8aa112c125062bb80030dca15ec3f48933014a28fc3918495128227ba51fc24502ea08d2510c57700061b9454a83a3127e1c0a4f7c9330aee000c372857b0fd20294559857700061b942bb857b0fd21b04499872d129a0b2a4f1c175047a06724dec44b093624044a7802f03aa016a4c1c5bd084e17b24bfc087059104a609c812900b5256605288c092af12644a74951893a0edc1728033120227ec17b816f013e0b1a49cc00b0da124be13f81e5055904b6096805a9033002c0068680834b06944f1451b81161f62248c9171031081628d8644839304c429e834d0976111201cc205025a00e20c7c49103e6063c00182b311aa018407881c916fd24ae0ed82ac916f22dc296491982f611fa475c53d14e5222e58982a511790506027814090871eb416e4823805e016a2b1c0030ac61b8a3ddc2790ea51ece04586ea8e970d6447d443f887e14ea335c50108ee25442ef464b855a255c0c445e9810a1a8a2b1c6dd09c61b821b6c2e512c104961598119004b022c37b401182ea158a001c011000624742fa8011000624742bc85f10ffe00943fa84e30ff9009600885790006247401281250ffe2d240ad873b099e17d43fe41258022000c2f8891c8023000c01285410aea004449981250afa26e43a683a706da0b3c1d984a305ca20b44f582f1068e286a092c0111266000c2ba864b1371004600881250bd200940ba80030aea02bc2bd8025015a15042ba87e70fa227042d0836d1692116c3f0884102b6144439a84cf0fc91916241866b08f517a60928011004a000c2ba85e90af60b4c3f34625894214de288847c85a715ec21b82938fc2138c2fa87e4824b004401281750aee1504403857b0fd204943ee83a70b420db45a4845b12021fea092c5770af61fa40128175000615d41d686c109460b9414985e0815f1084013c3b309460b944f9847e8023000c2f885cf0aee000c00885770af61fa436080030aea0fec2b783ad024a2a9c229894d058d00463ee83a70862291c2d0848f05a61fea001c0030af2004401387d70fda0e9c4c183df07c22c9a013c0110afa15ec0578025004e1f7c3a881750536090411a801d00a1009e008857d00060ea4013874d13060f7c1f080b996361d62013c3a9002215ec00180af004a15d40ba829b048208d411b801d043217dc01380b913060f7c02887e6817315d43ec891f116a1f52013c0af0be600462be857b0af2000c057802500221fb43ef87510fa605d41d380270057144424040278fde168424789010fd500462bc8003004e1f5c0088786804f00ac1d4857b000602bc0128175004e189400887d1120212043ea8511123e1f62013c027005715f4001874500221d32013c0af0bde0ea42bd802502ea009c00887810f12168424789010f0900462a083a9004a060c08e895912560acc008843b055e018c0154027804a05d405785ef0752000c2d087d90af61f4424789010fa9000e057853d0006009c2bc87ed0a6e1fd405c87ff0f66098c450873a817300942be85790eaa09042ba829b0cca0ea405c4537804e15e43f683a9000615f43aa83a5015e191429b87fe8c8b009412085750536199405cc2670dfa045405c80930472086434443a58af215ec3f14027804e02bc05685750c8a0e9231cc56702ea2a7c23f4563813608da013c003015e009405685750af626e445381750536090411b85550ac615a40368a2b123e1f82001c0af004a15d42bc857b0afa000c3c387810bd21d12001c0270af218e43f683a90e9615ec2bc87e30f821e8c2be853700061fd23a5c57b0af21f8c48f85370fe918e605685750c720e9431c80af0c8b0094320c5750bd305d41ac83af0f96253417284a309022b9c1c6847f0bd2222a31cc0270afa15ec05688a70f6a1e5c3ef84370fc2247c0014027815e009c3c58a3f004e15d401285790f0e15f43a2857b0f020d64057878b0b6615bc03687850f06105e1d4891e80db112c04d856a804f15e4057802700da17bc3ff406d815e15f403685ef0eb101b601280af00da1006288840080db15ec2f787e6804f15e403684170fda0ea4013880d0b4118ae54f856a8a870ffc1914417815a15d41d2802502ea0d642ba83af05ca128c57388a5052711fc2298b1e833f0a8410a823e813705d454f8a9280db15ec05688a70fbe1f94012857b0b42123c4f78b248007)))) (q (q (q (ReplayFast.packedGroup 6 0x176413a8501046e159c3224437821a045c30e438b904a1c02169c08b05a50db62c98ad8839f11fc23e8451039d07360e6851f0bb10dae0d6815c868b021437842d3810a1a7a160c11912510a4e26988548393164c0be829d047d03d607a84b4815f16d4551402588a62462001c0250af202bc3f6891d0aea000c36f83a5076a15f43aa80a508420e3c01085f10ffe0e441ac87d70ac215a429e88330dfa072415288bd0bda0b0411f40af804a0e942bc857d0eaa000c36f80a5123a15d4057829b1652086410b8688815f00941d2857900061b7c1db80250af20a4c2ba83a500061b7c2be8755015e063c3eb83a3123a0294122854106d616841f084850dfa02140198877151a2a7c4454293804a15e414987fd0aea0e9400186df0afa1d54057818f068a1f5a149c579004a0e9400186df076e15e401283a500061b7c2be8755015e029412287870066032c08582b302b62c120c7c245014a21c40438a9f117e1a22057c579004a1c7405787f5031e1cb43eb418f804a15e43c3818f0ffa000c36f82d30ffe268414940af8af200943c380af0fae063c3fe834585a623ac3ff42d3804a17bc48e40af804a15e40c787fd0e3a000c36f83a50aea0ec41ac80af0ae22b9c0f382db094a1cec43984e908d1063e01285790e3a000c36f81f3031e00ac3eb429381161bf20c7c0250af21c7424a818e815f15e401280030dbe00ae0458a950df900962be838b0aea00940ba802b05a602bc1b64025805600941b6857b00061b1438b80a508420ed4481412582ae1a9a015c57d071604940ba82d30aea00ac0528245052504961698125004a1c8438c802500061b14475843685a700941b6857b000615d436c8717048a0d1414d82d2868b15ec012871700061b641a28780824b15f4092838b8aea0db44dc80030d92009438383b705ca00cc251890d13d60be41928a1b084e165a092c36d0be600ac2ba838b014a0494122817505270a4c11d44e3859221c2092c36d071600ac012871909c61c7c28881250e2a063c24288af076e2adc4a744e3804a158c38d848f031e10de3a58714871700ac012857b0f021c5c1a2c34504ea05d41228033094624ac0ce43458af6009438b82450aea0b4e51f8665013a1a42015c003004a1b140ba857b0db20db416986d71386240436e85a1091e00ac37042d380060db401286c50af6190436c40bd87fe062a012c02506da17e405e802506da15f416987510eb223ac3a684370ea6138c2fb875685a70d14012836d0aea0a6c169802506da28ac24a838b102a16821c5c57b017a1f9c29e802506da28ac4a284370fc10d1605e802506da000c37184f7068a1b74271838a89ef12541c5c5f70dc10d1600184370f210b4e0528b29052715a447d418b801a24e205ec36d0be600960c580bd004a0edc0128399000613dc36e418b817a00941db836d017a00941cc80030b42112c2428495129e144437040bd804a15ec00186d9077e00942bd80030db214841de87d0804b0db42be857b0716009405e878115d21d1205ec02507160db42be80bd0526062c3ac875309c617d43ab418b86da2ba40c542d1814a240a149c57d071602f4012818b05261d642be836d0a7a15d42e484c108420b9424d882d071a27ac53c82d914350a4e2f5818b86da15ec3f382930af60b443e8853d08620db42bd85750b960f9c169844b0936062a169c57b0d520db428085110fca07cc24a88d505660d14297418b88f6058c2fa87e503e612540c542d185a60db205ec0250be20db2012c38b0a7a00943c180bd0f16172c1ef83e5119102f605e80250f0a124c3c1857d0e8a15ec3c0838b06da04943bf818f87461682092c5b306b221c42b7808705922a7c4b14025824a009405e838b0afa063c3a9872d0ea1063e0c1836d0af61edc4f487b90d5a1fac49b82d114de2adc4b2818f0fdd1ede1d1836d05ca2adc0c385a0824b009405e838b0afa04943db874d0ea21d644d08835811603123dbc36d05ca21c455b87d50fb6138c4b287d8824b009405e838b06da15f4092874d0ea2022c0628a9503e617bc3ab4125814a0b944818871156e1f541b685750bde178c3ec848302c62aaa012c0bd071615ec3f08025102a13da012c57b0fbe04943f389a1004904961b6857b01161bdc54a81f3024902f605e85210f6e060c13c47b7817a14841c585eb91f62534480801f164114862bd89bb0fbe148447587e68a430db42bd89d3024b17bc3f240bd87160db42be857b0aea02f43c087450a421dfa05ec38b024a02f42be874d0ac723ec480817b14b102f61c5857d0aea0db4290875101161bac15d80bd0ead14861ac8571089602944388391153e15ac2f58ab312fd04962bd87d1024a0f7421b87e6824b0e2c0f9857b0fbe15ec092438b86da0e2c29085f10bea158a290c00307161b7424985210f231b5c4e185a08a43000c36d838b0afa1b242bd86d906da0d6429086e10f22029c28888ab0da11e46001857b114a1b62290c0030af61b641ac86cd0dba124c29281f30ac62a542b786c308061eda1c5c0030afa1b242bd86d90716029c480817b0da10e2e001857b0db20db41c5842112050e2e22580030af61b641b6838b0dae270c4e986e10a22255a1c5c0030af61b640c1883486db15dc49980030dca1b042bd87e9014a0db42908243025205f4442436d8aee) (ReplayFast.packedGroup 6 0x110404988a50c452a3622988238436208a478c8a505ca23c2541c96b0fcd29de56d859d0866260251bc96b0e2d1eee3dd8a3708e529d60458472946f04b451b8a4392d61d3a3e1c7c30e851ece51b87b2947f124c4594a378506294441a47b38eb225243d947bb88e604b404587bb0e0e24d437347bb88e604b404587bb12af0a0c4ab47bb95c6166c3aa84930f7528ae2e5878a8c47188c3c34169841e152c56a8169154928864a48758943f097c3744829843a20a2505c25d0e4928162d885dc93ff07040e28a8304490ac60f682b093770b9448188f1812623c2239c473110925860e5822488e711cc096859d07462b8c3eb827916a2166a478c5910446089c0b1854911e2176c207850116f524e609688eb0e99150e1fa8542926f04445b8493585062942407c015002e088a321ca0b08fd019e03383ca8bd70ce44ff447391d61c5219ec28304fa1d0a096c12d067a11cc3f982e10a7b25ac3f44473825a0cf442b847315ca13de407859c88e704b4391812d15c6200219ec12d0fba04b40ebc8d70fe5054e042867e82830554232412d82a6091442b812d0d5e0cf42c98175126a075c1c4859b102a022c0a0809d014226f424887ef091e1faa0a0c1410195075e0ba85930d5e09140168473013a0284387805b03ae1992239c59306da0386070823a867b04b43c1815310ae1fb42ce833d08e60b9c01989ef10421faa239c2450b2a029444a8465810e1c3a1bdc1570e1d0cf61228815014a00cc065810b144e1dac566834085c309142ca80a5112a14fa096c12d05c20dec09689bb05c3054c12288570b2a02942f58939112a25fc46b853c825b054c122885709ee04b449a8781073e0cf2096c15310ae1e1c17082e70f020e7c019812d0dde0d543bf89ef08c904b61cf812c88cb190c3c242e18f0e091442b8595014a24e437780330196042c17085530ade0e443bf840f07462812170c2450b2a029442b8033019605040b185eb05c21194239878489ef24dc4b084f6937b05d42c988b492c3215c0a9893512c625820ebc45303ad258e1cf838892c305d412286f70232166c24280331596067249bc85702a613dc4dd893582ea164c12280a50bd624d44b044f789ee15b42b789bd126d24e6042896289ef25ac27b89390b2a20843f14a17806627ba27bc9390b2a0b9c0a9885709ee00cc4db89ef85b612a417b4941810e1a4227bc9390b2a13da49cc93913de25d44a044f792d613da239c449091211ca4f7c153048a029449c88950a7e26f641087b682830cec0a082349377022c45f493982a609144578857127226ec17389b700e300cc12284a902ae0be417b889314fe02740658071110d26ee1228857014a2254232853f126f235c3ea4465848a00cc05280cb137205042328087126d26e612280a50e5a08e2232c4a9048a00cc05280cb042a16e4443807105f6023c23280810ad524e60a98245115e215c042893912c626de4b587e092cb09843b64963848a02942f58961912a0b2249cc033010a12a448dc157112522be00e801f00a60154556833b054d19ae13086fc8bd702944b045418cd61c620a9c54102a61fb442b85eb0fe222bc3e9859b090a27a42258712915f164c35783891376253417288fb014a246c1c7810715660b2a2f5c5410e32054c3f685eb0cd7166c24289e9092a112c59787ee8bd715040a987ed10ae1f4c1c4859b137617ac4f445418a82054c335878710ae2b943c8c86d0f0119ae2a088d70efd15062a081530e3a23ac38a808b010e1b9c3388119042e2b345a9454182a6215c3c888af11d625ac2ce859b090a150404580c5023224e4396866a915f0854475896b0b3a166c242854101160314335c08b12c622bc0438595014a21141ac82c90722103c335865492c725243ff4541902a15043eb479182a61e4445f894112d6166c249849507ba1f824a0c96b0fc51ede46b87d68f23054c42b8595014a1e440458087108a0d6439682c90f6e25044abca510189250613a827d16a61dba3dbc82308a6113c57b87f48f23054c42b88eb0fae166c2a0c5eb16a1054e0a984b595c61c620a9c87702a61edc3c888570a822b8c25a4939944e1da22a0c595014a0d643968abb0471054e3db808b0f2211ac42b893902a60dee4b588ae82a708542ca80a506b20cec58982390a820e440a98177053e10b402d84110b86032c2b5807106f621d417d49398f6e021c0458791126e25ac38b86f7023224a412f8734926f16e42b782150b2a02941ac833b1626078c0a9882292330b6c25282f0915f1f9c4a486f68f6f22bc3db88eb87460e22464c48d0b4122be2358791115e22fe40a8388917b097438248af8b2a02942a081470675221640a859c8f231e4443bcae30e151e4646b87910f6f2b8c3848715144e022c08c86e68f23085446b8ae30e2a030404580870dce19c44b587170b2a1e443db48238b7215bc2b547b7828e08fa3c8c11915991cb62b48a9f125919060428688828303f40a082a68bd30abc156806503be0f2a2cbc0850e1d04b62cc84890f0a055c2f44123824604b22c0c5b1146d150610a833b142e08e229ec6f50a5f25243ed452187121fca030c061079513de46b87d0896b1c2450f87168823006c41141d783ae19121c2c1170c210cf63c0841102ea164c25a85470b620e1419e875c896b10440ba85930b02)) (q (ReplayFast.packedGroup 6 0xefc1228033068224f453b4a1f821624a2508c739010e0554340467d82aa003a31bc25d0dfd141e22684d911cd12de10989ed11e6176c0e584b703ea141c31b867c940b00cc1df89f693eb1f9c05286e28cdf164c0ba823e8123037404845498aee25ec03040f3801a078a030c00300c1036e3b78aeb0ed90186337806112ee10c429280db01e618120f2c549079503ce062880904d20ab40f280f28cdf149430280db00c227d22a4c0ef145e152411341f5842616c455189ec80c3149406d82ad055e04340f281f500c225dc218852501b6150447f85270bbe176c2a485af11160e741718a330cdd03ce2a087270d1e03ca4fac80913c7098450f47bf881e14044fa40f381e62812030cae500c2149406d82a9055a076c47f848509161f0c0ad87be80c3149403080db055a07cc38485b10bb6149c2cd40f3855e0ab403280f291e3077c47849b9876e26e2199c593066501b62b8806c9397164c52a46398b1e18e2486c4a3121925662ca89588f77000c3dd4437800610da4dcc595137122662c78898866709044f140678666019a036c59300d902d60c180b49117000c2ce4639848a222a2aec55d0c711e862b887a0804f1644013490d876e24320c7c595031d255600189548137157404d4959848625624dac58f1369272610b8b529213126448449838006235a220c00308811de6001877892d3000c4c44957876a272a468c59512ad13de21884f68a870fec2a141c9842a0722405c58d1305067e2c7819e8cd7163c46840258b2600920e8c4e51675053e0e8814e80c3166c06d8605055219ac03082ad0916121412f87be8f870914242896910191efe0ed824512d22c12335c495156508be24a86c481b7181413e828301b61f0c335827d045d19ae3df80db04ea181410a859b09162c34122893d0cd51efe13e822f0c0a036c2cd84950f7d036e14180db0d92272434a89770b36234c2ce84851016204c3a7839915a1272614189c881b709f406d822f8b36234c245876914ce1dba06dcae504ea085406d834104ea2b94122893d0b36234c24587e281b7037413a82150c0a16e44bb85d706ca166c469859d090a1254245848f0e2e0e6438e889f0e36249447d844b045e0b944a6894f06be108c50880db16212b964c486c50b360186245848f00c2167256dc01d0152016a56cc11705652b46019890105ca0be40b989cb137518162eb82a90c092b36566885f0fc92b3613a827d05061dc41a087568023164c008494b8b2608da030c6df12962702009c01300c124162ca89049597056c3634ac582b61cfa55dc1ef107d2ace12f88090e092aae27889f8917b22f43734aa584ba1cea52dc72513c2097437540f381e60f2a087c10f14b52a8e1278145828a05aa54bc1630311094e1f38252951b278412e86f693eb16444fa4a7785ce27da521c0cb02e220c2503c83101950ac608b82b093ef12ac43049df876a275a4e2c3d90b9501f603e8254927b164c49e49bb869a016a4bbc5d706ca0aa429e495786c2029c1c848ad8a0222b249cc66f05c52446280853a91e32b745b4435786ae152a45fc261107e1be229ec0790a7a1b5c5a087d28a7b01e452944f78752270c36b41d7951e075a239c31d1135075e5b08aa88283134c2e6412d810e2cc2060c87311cd01e609680790eb61e343f9814103ae1f74239885709ee1c0c08c86c106b200cc15988b303b61214043889311860304452880112ea055c3fd447380f224fc0ebc07903ad050603c87f3025a14f4391875b15c622cc400849313bd01e6239807902821fc43c1812d0ea2215c3d987ed050611044b68093117e1f7c1c0859c917f0d6445247b38b4a1192239c079025a1d443c181410fe2167440a83990b4a0a0c4b6840f13761fb4232c8b3086f0a0c4888ad4828304b403c87510f0610dc23988b308ca1fac244808b0df2050414186ad0f72060c39b8ad5055a0abc0e081ed021a18740af8633028605aa232c15708c910de03c8783025a1d4442b8283086e1dac2d889b311660e2440a8a8901262b542ed816308de1eca21bc079025a10da3d9c5e10fd910de3a887d30f060a0c35687b9015a0e241ce82610df22a24157810d15aa0ab40e084370c4e023c03b80988f2307bc503462381da17a203cc0790f6625dc3d9879100f20ec41ac812d0f661d1423980870d46166c45f82890eba0d640ab814d0f0a208c2448622917f23c43c3848902ae1e123d9c079025a22fc3d940ff81fe10b245fc0790116255c03c8473025a290c1ac808b0dd6294419e859b010e1a9c092875309122a343aa4079825a23ac3a6877f00f229dc3ed407991ae16741cf877f127202b449a86f504c201e43b3441382ae1a7a03cc5b1041e0a0c54482510826177403c83c713ed150619c83370bbd11ce23987830e3204b43a882830f3615043f885a5152e2b6c47a89810bb612bc18f83c311aa27122a0c8bf08e61c6457185410fd92a862d2828315b627c42e588f50786166c4c485db07ce12bc53ac49309ad22fe239812d0ea228ac45f8473025a1c6457182790fd928ae4f488b292ef1e2c2d2808b0dde0f9451547bb92ee110222ac455104511ce3dd8a7508e61bbc4a4878a88e71eec23987908c4716443c3447388e60d6409687bb0e161d1442b862305121d7404386a315c61e1c546c5911519188e096874506b2) (ReplayFast.packedGroup 6 0x290a092c125046716940d4c5770589049658f843101ca03ac30281c5094e06a409281e58b4a20cc40781e4824b049404289e10dd506a658d83bf006608cc01089f681cb2c7c075860504fa0a0c07282750eb22c6c3b940e58c0a2784141827d04ea03ac2bb81c5163e0e241ce81a901ca1bac1a086f683531d0c4dc876881cb04c41cc85a5094e0d2c0198b3913ee0b640108b1b0e9e021435380e5087e1112072c21b07e600342e081a901ca095221fc4a7081e107421185d9001a245c28084d90a75073e108862281d71df42a486e10aee071458f859d0732270407586c515c61b7c2c882e5149a20b436a82d9031503ae0e28acb039e03ac4f886c481d72c7c2a486e10aee1b8c0e7834b0b361214343843f01d6245c456c5a511ea22b42ed443f963e10c452d86d30d0a17a40e7ca5b0d861b8c2a486e10aee071458f827d050e1b2c12e86c7039e1b141c48399073a27041a584a70b4a1a1c36986cf086223d44c08add087e130426a83d507b218842228667024e0b8c48b87b39222176221fc4a7081e107421185d9122e140421f84e709b2062a1cac1570595073e14386e30b4a1b3c2bb8549163e10c447f848d0b3a23d44c08add073a13541ec80de838b07140e78715072a1f5435287b10dae22f458f84310aee175c15487650fb21ecc0f2874c8f67166c2ce84890fae00cc3d94395838a1b5c45e8b1f039e1f541ca87650bf61f623d9c399048a227c457883109210e5638a87d50aee0e5439987650fb208042cd84890fae00cc58185410e9915ce1a584ab0a750e563ed88a30fa9073e0e28b650fa9071658f8549039e07143a987f70ae61c6c1ca85490fee1b742bb859d07320e743f0803313ee0b943d987f48ae707142a487f7163e17ec0e285770f7a073c3a9879f15421fe21cac5fb0ff107161ca81c50bf62c7a1cac8bd039e2d942a4871f13ea15cc58f857f0ffa0efc2518a891116024c1ce87e515aa058c2f041c5917a073c5b28573163e181453b85770c0a0714390859b0b3a122452a41c5886215dc2d28549055a0abc45180650bb628bc0e2839494ef23fc244857713c21c843ff83bf006627dc172885f0fcd29563ff8399073a00cc57387e68a8315044078577055a0abc08b810d13fe20724fac8bd039e15cc5908b1e8ae71b2458f85730a9228ea2b9c6d30d0a10c437189e103c9073e58f8573039e15242fd87f6839f27d42b985770a922c7c2eb859b0b3a12241ce889f0bf6073a0f1c8fb0aa6078a0e7c48516ae20343f287c302ea0b940e749f58ae61df62a48b1c8ae715dc58f8b2713ea1df435986fb026215cc2cd859d090a0e641ce87e1014a078c3fa8ae30a321c6a0f1c59511f6253417285690ac200940f1477d93ea2c9c3028b1f055215dc2eb859b0b3a0314242848909260e641ce889f14aa1c84451877c94ab121412288af069600cc41882f9010a29dc164477d8d1a1c7438287170072029417285e112ae1df21cac1f7072a04824facb27163e27d44f087f893eb295407d89e1144e222c0858399073a2d944fa87210a33091428c4a558c0a08544f086bf077e2d943908a55095608ca593c5770c0a2c7c36e859b0b3a1214244839913821b7c4a682e506960be436a802500360b1a592c0050da1296e4f086e2917b22f413a82830e9a1b5c13e87670faa2c7c2bb8a5a917b0a0c58f85d7117a1b2459f8b218a921d5c2bb83bf0b3616742448493073a1d54383874f00662b9e17289f6917b152445e827d163e2b9c2fd877095cf2c7c13a8b210aee152410a8ae70fee0efc1a58a550e36166c2ce8ae3090a0e743fa82d10fc12b9e58f8ae716412bee13086fe95cf0efc10a85770a9209d457d834b14aa166c2ce84850912124c1ce871d0e2e0b4657382d095f708542bb859b16ae2bec4064b218a9222f458ecb1f147717ec37048bd963e22f41ea8283147626043ac4a3b963e22f41ea8a3b13021fe251dcb1f117a0f5413e8a3b13021dca51dc5770c0a28ec58f88bd04ea085452a89ab163928ee13e86d70dba1b2c51d86e295eb2bd43634b1f8aee175c154807912ee1b5a45ec28304fa09d445e86dd0ff21f543a9876d0c0a08541a58a5513c21bec098840d0e3609f43b682830ea61b742bb88ff090a12343fa8ae710be1f82573c3bf014a108c17281c908220be245ecae7050609f413a8577117a1d9c3a68a5b8b3608542478b5114aa1f6245ec283117a0cf43ac88a314b522f62bb860504fa09d45908b1f04fa22f439388ff090a1224249876f0e1205d4122820112cd22f613a821514aa278447f849311792c862bb860504fa09d44518b1f8ee6085452a8b1d95ee1c8258dc21514a92b9e36b86e304fa1b2c51dc8a30d8e278457a40df858a188451d81cc819b033406f4a25855e0ab4512811b15722b9a58ac1ed05652c4e1be89b185ae26c2588c35d001d2c360d682a916170374139404d809a10ba582c3d7098d2bae47a898115ba2ba618f83ee898f135426386588f5b17043d64ae7903a07142ed4ae589ce11a2568c5c30ad514f6001853c95670ff4551c37d01120b1a53bc4ab122e230a418c12b13cd05de0bb82348467091414f829d122e20c402d802d0466032a46ac5a5000623d42e584590bb60c7c25788d513e2135a533c44b093211a401282c683cb000c42382af0ef201940e081e494ab))) (q (q (ReplayFast.packedGroup 6 0x16bc3c4426f8a4a17ec3c18b41147906de04480870d9a020403d800304e6056c3c2859b0b3a122428441b58006153c2b8856f0f0a1e2c334828b0d46057c0438089036e06d40de86cd0dde09bc326875f00fa1e243c182750bea1e342d285db0a0215ca145c6690ae21e142b7855102aa0a2c325878c8cd3000c2b8878515ee1c2a326c4c908e90a2e3c5814702aa1ca426988f90f0e18cc23a8788838f0a2c12781c70bb5192e39488a30f1518ce25086258b162902311c2db0aca0d6c53c898509b22802305c4f509c2002a2d7c0030b361674245850987320e843c388a50f0112f6001886a88eb123c42a4425875a2a9a102c3fb06f905ce0b9820487e7162c32142218d2e2b7439c41af8d121224340414587521b7a069c13b025201e200cc0270032000c26d87510bea16741d0874f0b1a0fcc17288130b35006600c80d30afa043e212873481a700642be85af0bea06ba00cc0270afa006406986990e6d034e2c685f507e61cf4172830f0e75006601383590b1a15f415480ad0c46182c2928249118e0e641d487b90d5a12ac10784eb04fe0b442df859b044218942b38019143a02c4155810f045218cc06987eb09a612240a240d381a60d643d681fb07ee03ca00cc2b303da0062110c5510ae21fac2448a5d097900662c683590b7e1894223828104fe1ab43dc837f0bae1844326801905662b740ed8509044212f43e7805913f508862be847502c608840ce8023016d18962b5821d04361c3a284c339168a1422311c5f5118e13ac1d68359084221bc2c683f30c4a0acc089864b099e042c13b858d075a108406284ff07fa2d3c1a186230b7e16f42dd87a10ed9192e2be86ff05ca261c406859a8c4b15f40f782e50b3620340ab807b001d188e13a82ab116d16be2be80ad0a8f229c2ce44eb855e02c422044bd897a1fb20d7c42505521aa43f28b090f6a1e5c0d741df84fe077c1564027850a1f6c01387d309b70ea44454027850a13ac3a685f509b60a143ec84210006009c2cd44eb850a1ccc3c986a50f620aa425e87d30bea1f6458381af925e202414081ae804f122c3eb8175004d136e32887d0897b0ea4463446587ca173203ec21d00f910fe10c883a8873106421c42dd85ba2b9221dc1750c4910de10c866c86430f540fd423383da18ea0d7c4cf0b9a17241198321036105160a281ae87e70eb453d42a38b1e05c4151823e87d30d7c213839087cf231c3a84383918e1d5a1b7ca4909d6136c3fb42f580620bd219ec2a1046d0b463b582770ea10b1613b875881e70c5c00580f2853b047421d4285874e222a119c5a90b4e08ca0f1c7b503c508ce4248a8514bd07962bd838283c71e5c354884883530f9c0d441cf897a2a2a0d4c4d50b9905a62d489c4824b0b142d287c8822f072c2ed40e5881e073206dcb1f038a03ac00980db0bf6152407287710b6209f41df857715c61ff4445849b073a176c2ee87bf0fc903962a48b1f038a03ac00980db0bf615dc0c1859b0b3a2b8c242839d0ffa298c3f2827905ca007c0be89571376049206dc0db0026152458f85fb01ca1dc42a487c50d7210c41c4839d0b6209f42bb8211144e045c086825111e6177415680d1037e24e2072c0eb0a922c7c00985fb0e3e00cc1df80e50a921f1435c80db01d615dc0e28b1f0862175c1548389073a1f942cd81690eae2a2415780ef022e2b5415681630382298c30f81e508de19a42d782e30bbd05a61228341014a1654457829d140d03962a485771599036e0098549163e036c2fd8a0e81b72c7c2a4801301b610c406285fb0d721f1413087710b62073a06dc27d0bf61dc42fd8afa802715dc0e28b1f0c0a036c00987210b3a2b8c1cc839d0ffe1f9c2c882e5149a20b436a82d912b5004e4f086050026260458f80eb018a04c40724125877e0b42072c57707aa2994206401393c20a0c13e8275002603ac58f81c50c0a12941df80db07120e740728125067a1da439680a50b2a08fc00f81e315c61dba092c283094a0efc09280c502d2240400f81e3141505a60628ae315490496546873481cb1c1c07287088027036c58f8431002627844f887110b4a15dc3458622802703ac58f83bf01b610c413e8287050a004c19e87090ec627841c4839d15c61da444f80a50e5a05a2009c5a5035227841c4839d050a0a1c14180db038a2c7c21881250e0e1d3c0f38ae312521d540098a97120104961c4839d050a0a1c13a8605038a129406d80eb163e10c410a80e5024a02942ca816983ce24a4009864a824b079c1ce8285050e03ac0e28b1f08621aa4571889f0fc624a422583cb002601743258189003a02840b1897300b5039610a86e70e2e02942ca8085159e08fa06dc1c502d22b140b480e50c0a071425380eb08ae2c7c1a583f307120494119839d0b4a060c2a485770b3610dc56a84b702c6036a119c5770e4a080445641e58aee11920b4c1e50aee181458f80eb077e00cc4fb82330eb20e241ce87e705ca1ffc0e284a716720b3c35e87ab0f9203942cd843f055e045c08684370a8a151c1b783e902d110fe3028b1f01d60efc01981e5038a129c35f8701010a246a119c43f0c09079658f860501ca10c411981e5163e10c421f82330d2616942bb88330c470abc51785e8887f03ac0e28b1f07e7091425383bf006627dc41881570042245c449819d013a) (ReplayFast.packedGroup 6 0x1ff400180c113121c72060c02b0ffa000c06081bb0ffe063c25b83f507fe2204119c4df14ad06ee0c783d500561ff40dd802b0ffa063c1ea815b046519061de8a16831f063c25bc9830fad10361db8994846722ec3fa41bb93261cea0c7c02b0ffa000c445839f0fc607ec060c86b0fe900ae00180c100562bdc38e402b831e1d540c180c100561e1c29280030bfa17dc3ff88010b4a228c39d81a304ae1dba0d1c289096d063e0158787031e17dc400418f831e2d0436f418f8d6e00ac3c385f71002090410480c108ae00cc25588c30a1604a42fe87ff031e01d402d89e7077a10320c7c1bb02bd05160ab86408183030437e81450fae00ac3c382670ffe096453e876e828b030437e808b10d103063fa886900061edc25286b7028a13940604145894a0b6c35b87ff07ca03362b88873165a11a2015c0cd0eaa000c46b859d12d61f5c1d487e30dbe063c38e87010e76079c01540cd819a0aa421880030bae05142ce40cd900217bc4c187d70f821e8c35a87ff10961bf454a811914a203344948232819b1ffc3d586fd023209d43af86df07ca1dbc2df873b010e1a2410d81a3019a0952425c84b10d3136c36f484b9306022c3eb4849894a239a41ec493140a1c7241dc5b1109520c61a583b9123120b62fc8800904725142e583210fe9206e06d87d69027021c0ac8688901f0d9414280db0f7f17d440047ab8f821e8c35a87a58afa1e562cd859d086b09dc109857d044a089c2d585c90b960c7c2ab82af038214a40c28065016203bc21a881d079611644784145923a1fb403c8144865f0cbc234477d8c021e1a3bbc3650e870a1406d47018e3a1adc46b859b0fae121424987f509d20302375c5cb160a172236ac6750fe91a9e29284950e3a056c406445d87520e843f6845d0fc5188e14287d70c461bf4514876f12620a0c3aa8389042a02b41d087e30b2a0d640fd87ad07f219be1f887748c470a143eb80030b3a0e844c387e2881b20943eb43d987b21e0c3c589cf0efe222c1d4808b0d990f661ec82850f1619bc33a878500061dfc2b889890f1209bc24283b90c461e621ecc3d90d9907961ce81e487b319d43c2826f090a123424a878b0f1210c4476866f0bea1e342d2840d081e1e1c22580030eee26042ec88f5095e0c7c26081cd11ce0f643bf4675892609ba337c1b307fa1dfa213c00306be0e34416842700f11576250855d127919a61b0809f0725192e12d87668b5f115c0b040998452089407c8098807700ec36f4573898611643d78849150a2b622a8c54d12a5150650b815705910e561dc85fb072a17c440283fb0ade12f43fd87990aca14f426f84f1062d14f6001887511cd14c61d085a0887b269c445439587f60ee4218835b0f32291c2f88377897a1fea18bc317001a002c16382cb06f90dce2d8867485d70e8421e424981c614f43c6418b8b8215aa06cc009011900ee2bb859b01d60c1401d839907f615cc343817f0dba123c51d403b8dc6169425d80eb060a23fc2b9848506e6164c01d86c3162e2c6428086e30b4a0e642bb868702fe1b7424786e10a260d2c40d883d169d00ee07583050dc623fc2b9837302ea121417586dd00760aa41cc80dd091e1b84124818b06b60d2c2d285770d0e23d426088a30d8e080429d88ad0a02176413e840f0d9622440aa80d886e715dc2cd86c907320c14075868706e61b641bb839482ff1e640ab817e872b083c37182830aee089c1c0896c86ef0fec2b9837706ba17ec370848f072a1b721bbc3fb0f321b7427f8a3a86e70e642c882e515ae03aa182c0eb06e60c141c48399114e164456b43058db603ac1bb84a302ea0c1407e43778b260dcc2bb80eb0bae1b141c48399114e20dc1ac8a19079207ec57b86dc86e71b6c17280fc860b164c18242eb81ba03ac29886db05d60ddc1b9808d00f6229407e42eb8db60bac075453181d603742d78389073202341ae879885d707ec07ec96b0db100ee07583b9091e1b841a585af090a03740c1868705ae2a1c046803100fe0d7403d837d0aa21534434847b00b614c43ca803b035a0bac364866f01fa041c22242eb85061502124caef0a1a15342ad859308fa0df4124808d05d600240ce820102bd16be07583d507f6260437145738d8a1214249822f0dba1b8422588e707721364273879906b6062a075c0eb0dad0cf610a894a851b163c19e40f7851a094407b85dc817b0fd405e450988b20ab4157810d1509100612286db048a25d44b586df08021b620dac58f046e25c415240e3800606d438589db036a1c2c00180e313aa1e242cd8485091a1e1c22582db11ce13b426088f50f15038e0da870b0006038c043808b0d46056413989891479038e3c686cd0a12022407380e30d4605640a4814b0b5e1e242f7826d0b7e1e9412a874504ea083c4a385728b5f039c0da870b000612542cf83a10ae707ec3c045098d9a1e340da870b011a01ec04085090b5e28f2284c6ef00061e2c3af898913361e0a0dac1b505171214137c0030b3506de1d4859e836b06dc0a68155000606d4137808b0d321b32137c4310012000c046827304d601e42ce839f0f020d642c68822836b06dc0ab814d02aa051c0da8783001209bc04582730f0a000c2fd88d90b3509be00186cd011a039c2ce83a10f02109416788df112d06de35180870d9a020403d81b704de)) (q (ReplayFast.packedGroup 6 0x16440154397894200aa1cac49d00550cee251802a85cf164c01542b5893600aa153c49f0055060623581808497120c015422d88fa00aa0ddc47b005506be23f802a80ab11e4015405388d61472025c46b101900fe288802a80431144015401f889600aa00ec46b05cd006e2358522802712640154007891a2b7a002c005118e004a002c01300a60084003801d000a0e6400f801b0e1e0e7c3558359108a0e3c452858d085a0f240fd81af1165006e00f801b04de0e6401f401b8732008400d868d04de121424a822c803f004c2be8007000a1a7c00f859a807f1214010801b05ee0b6c4fb86b3091e1aea00fc4850732008400f801b003a0e741d186ab0d5e0be42f0834b0056122c35d40138d2a015401f824d0026163c029804b054e2ab43608007000a164c015859507122b8c0dd89a68097012c12586950026164c015801d003e08d413a803f0b1e1b042d885950d56117428186bb056a15d42cf42b58d2a004c2c9802b003e006c242848d109e1a32125c6950026007400f804b046a164c01585950aea006c0038005134e167c242848d0d1a0ad40ce404b8d2a004c2c9802b0b2a15d400380050482090c34689a70455004e0258695000e004c19d824304962c9219dc02104961a1c43886ab08ba222a125c021000e007400280ad11160e6442289a68027012c1cb801280971a5400380050d46012c1c4818f0732001c00285d7115e15dc010801d108a10944d3404b80261a5402a80530096007c00e824b0476000c19d885b0b3a008400e8399108a1aac1cf83950d5d0cee34a8003050a1a1c2ce8399073a1cb4355424b800e001433f86950042092c357843d0d3e0a14343888b073a0cec355443d84961abc1ca80128497001c002824b13061a7a125c431000e001434a824b0d1a0914471888a8497060c1258695004221c44b586aa872f099c4e3422b891a167a009c6bf04561a6c0098695003e007421e823504ea0a6c36086ab003600741cb8b4d10a21aba22ec01b003a0e641cf80cb027a1aba21ec695000e0014121843c8457004c1158397800e001421e422b8006004c3558007000a08ac436870e84571a5435f803f0552004c355805500a6012c34e86a1000e0014469885b04561b04457827d048a022c3468683047f2d9446a422b8096015402980130d56007c34a801d11a6216c11f868d048a08d413a822a847f000c010801f0b362b8c4c484850d6e14dc35d41bb848a1a32009c03f0d7e16ac34a8021000e00140dd869f047e1a8c1428687002619fc53986af067710844ef423f80061a54010801f003a0cec3438243047d0cee003800503760a1434f423f847608d42b4827505360e5c53286c083771a540108007003a00144228871075a2c9426d870e807f1a5402a80530096007c00e897d042a067c360803f047e0a540dd8007000a1a8c0c78021003a29ac42241bb803a007c0cf86c1042a08fc14a8577067606ec212c079048a1a342bb80210036166c2ce89d5090a0e64116c8610d7506ee00e801f033e1b040038005084900fe34a801d003e014c025805512fa067c2ca803f04ea0a5411681ba884b269c1c441bb8d82001c00286a30d5606ec4b5870e8377001c00281bb087a08ae00d801d077621ec06541bb800e00140c7c7430d3d00fe34a8053009601544be85950d5600fc00e801f033e1b0406dc3a1071100fe5568593005615d4343824515c21a32015c02b0fda036c3c385ff00561fb406d8787007e18043fe403f8a4a063c3eb80db0f0e00fc01587ed000625a42cd871d101a091c320803302ae0b9c428809f0d11063e3ff818f0ffa036c258873b099e00ac3f680db0f0e23d4416418f80561fb406d877c828b0e6444540db807e02b406d81451002022c40d4145828a00ac2fa87ec828b1ff406d826f092a1c744068145007d036e15480db04e61bf40c781bb045610920ddc1bb0fad109638e83650c5e036c3ff803f015a00ac3f680030f821e8c22c86970b36167441e82e706fe0eac33086570c4213443c7422b807e204c36a418f831e1ff20fbc3eb1345063e06d82a9031e09ca06dc02b0fda17c42fd80db101a08aa06dc0db007e021c344844f0ba614f206dc7d7007e02b406d8801005617c43f641bb8056203c3f6418f8d4e09ba01fc6df000600fc4bd87d6807f063c2b8818f007e1c744b487fd00561fb4137848510620b6c173842507f20fc42838880831f00fc36a871c807f11743ff803f031e19343fa418f896e11740c7815b00561fb40dd87e3130e09ca0ddc6510dbd00fe01587ed096e1e1c36f87fd007e188c3fa403f8ffa11743ff802b0fda00fc2d287be807f1ff40dd876f096e1e1c22e87ff00561fb40c186df00061f043d186b509a2134c262873b04ba1bf408982af056611642ce81c30c420e8431e81f70bea00fc06f88008d6b11742e487fe837712dc3c3845d0ffe063c2d586b503761ff438088a10fe91c0636f802b0fda188e31187be8d6b11743ff85ab031e1ad40dd87fc8d6b060c25b878708ba1ffc01587ed0f7e16ac36f802b0fda000c3e086b50c4609f451287f488bb063c001859b08ba1672190c3211139117636f802b0fda11742fd880c896f063c01587ed0bfe18042fc87ff0ffa20042d281bb8dbe222c1d088230fc5063e3eb82850dbd030601980a5081a2234094402b8056) (ReplayFast.packedGroup 6 0x123c3f5835b07ea05143cc406b8a421cdc13d86f10fe201ac0f5823d0e322b8c17580210b5e1fac26f82b511cd0bae11e87190ea21e0c2b7854306461f2c3f582eb059e118c50642eb8db60bac3ef83af154d1f2e2b787bf89e2126a11ec7510f06283411e854309fe1fac445877d873205fa11ec003047a16721cac4df072a18ba11ec77d090e08f23bec8a706b20e64118454786b208c617283c9155d07ae39b8783000607ac38c8547141a000c42e805083d708c40f542b98ade150c58941eb8f061df415c87bf092a07ac4ea81630fe6163c11b47bf8306000c3f787bf114e165421f87c68efb0a6c3f989d5141901ae290827b0fe21bc4035877d0fde058452484a50f831aac47347bf8e32167c24689e905b612823bec06b0e77000c39d406b80d61df439b47b785ce05d4036c06d06ba144a3bec7830bfa1fbc167846305b61faa231c48f0996118a035c5d500d508f611987ea80d71e0c39b856f141a08f43a8877d0ab60d741de85410fd61c3c0358487067508f62b7877d06ba22cc24787eb00df0ef42a0406b848e05b4332823d052e1abc461812900d601bc4c747ab8252032a3bec3bd06f9148613d878304ca1fc2272c43d05ce085c2b5427b8fe209ec38c84e500061df2272c7190f561cdc3db81e70552000c2eb807914961b6c45f876a84f71bc43f8827b0a420aa400184e50bde01e2272c52509ca291a3dbc5ef0fe513961c488a712ea1fac27281fb14ae150a3d5c25f04d21be4292876b148a1e8e15480030fe601e451486da8a431fc413d86f1072e0aa43d587b70f4614823dbc52500061edc2a184b7114e291403c47b7873215bc00185ef00f2229c55384b713611eae29282a9000617bc523807907120d6c1cc88a708ee0f24172807b155e009438747a38a4a291213dc6f104f61fc23c3c59d0f0e0e640bf87ea84f71e7400187a3072a007c13d88e68f471fac00187868f430ef40bf427b8b3a1e1c1cc87eb09be150c0bf410d84f60434157479d800621743f7478f8fa60a1436d87ef0f0e21742ce849d0fd51e1e43587ee8efb26243f7471d828e11e2174c2e914f20e42378c7f10de21e0c4298a0d13aa1f4c001871914a61fc43788783141a214c561871c8edf028411a4005848e00121b9c00306e51d56001886b0fd51c76137848f0fd6222c24ec7d307320e7440a849d079211e4334816f0e1d1bc63e980030fe20a144bb86db0fe6291c378871d0fd609bc24a87190ac6234c3ef474b848a1a1a39dc9890e311c763e987f1000625dc380c86b148d1bc637887f08dfb028402d46f18fa6000c4bb89d9148d1b7e4d68236840f081c4c746d586b20f242b540c187fe0fd45014005800a0302066c0050199034e00280d282ff00140bf4123800a048a0dac00503691b060028aa28d1b00143464071800a01c22b1c0050ac504a60028128892300142484333800a0cca028c00500a11afe002887e847b001411e46bb800a29fa35bc005122d1ad6002879c858f001416342cd800a0b32188c00506211ace00288928627001418942cb800a0b2a183c005060d1abe0028920854b00141524679800a19e2355c00510e5016e002805a8d4f1e243b8825b1006096437f84c10bf211943f7418183aa051c0c0469d80060cf6025859a840b0ebc1c6418f800a02ac36882a9060e0c4418985d70aee01e40c7856f0d3902ae05582050de10af61d78b3481570af40558978857b02ac05686a1130219fa055c00501560a1434f80ad06220c4c1ea888b11c6269c3d086810d2e0af2055c5a90b96000c142869f015a0f54445839911c60cf4340859b0156124c33842bd815a191c15e83a90d4219fc04688f501ba2ba2055c00500060a1434f80ad060e0c44189859d0b360e6447189a709120c5c2c980aa8d43001416582c90732238c57e89a68d3b10c41dd8543062d0816056820511150bd6255834f05e90cf600282cb0ae20cf2055c00505960b241d680ab0a9a0cf6559808c815702ac1c94205800a1b4416382cb07320e9c471869f0ade0812015c33d00550fce1f9802a82e705cc0154305860a00aa2aec55d005518ce319802a8c4b1894015443b887600aa34dcb0300551a5643e802a8d1b299c0154689963200aa343c93d00551a0e591802a8cc326f401546438c8600aa32bc74b005507260e4802a86db0db401540af815e00aa2b1c951005511ae2b1802a874b11ac1d24655908200aa04dc09b00550f761ee802a8023004401541a5834a00aa248c4910055191652c802a8c7b2264015462f916200aa036c06d00550096012802a8c5b24340154333866600aa311c9cb0055061e0c3802a8bc3191401545938f9600aa2c8c9c90055162e481802a8aeb1f3c0154569921200aa028c05100550e6e1cd802a8a6f23940154523934a00aa28ec8fb00551206240802a8a2f2a4c0154513916a00aa288cad3005514364a7802a8a0f2bc401544ed8c5a00aa25bca4d0055128e577802a894313b4015449f929a00aa24eca6f0055126e516802a893322ac01544838caa00aa23fc9eb005509e613c802a88fb243c015447b8bc200aa23cc901005511de452802a82f305e4015417d82fa00aa22ec477005505be0b7802a82f705ec01542e585ca00aa229c5130055114628b802a88971434015443d88a600aa0bac175005510962c5802a8793))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac2b4800680d701ac3f780a780c61cea035c7d3024602b40a6806b0f062c7c3f9806304de12144f488d314d101ae03580a6829b018c25a41238fa60a1436d406b8fa601ac1f5852500c61c6400381ad0f721e6c419889b0b9a05a42d3831d14ea09ba053c9dd000d018e03187ef014e1d52031c12300c6147a091c0071602063429287f300d605343b5818303261d442c185ab024623fa0c9c18d0fe6018c3c188ff091200620c6c7f30fde01ac0038ab916010536003806304ae1e0a091c4890345018e03580630fde001c3268b0080c7001c0ad8062816f091408b406380060aa403186db00f2001c3f580b7048a1d440aa819311661c3c11e81230b3902de00182a900c61b6c03c80b7000e055438781170ea222cc244859d0732109413d8123810e205208bc09d0cd502de035876b0b56018c36d82a9000e1ee43cd86ad02aa056c38787eb000601e405b859b0f2a12243a8842502ea100407cc21916d502de536806a80c7001c0568063014e1fac0aa870f01f2000c05b859d0b360e644538489093d03e612e8006816f1d4400182d1016313ac2ce406380c625d43f580a782b6001a031c6f900d6287414287d3015a060c00381ad0f721e6c35680a70ea20f9c4988399114e0a0413f835908ee0acc2b98093103a018c05b40a7800e05d4058876b02aa03e438780a70ca21f7a07cc0ad033e1fcc44588ff0732229c242847a81631be4001806b015a1e8c44e888b07aa0e644538117093e02c438740d7803e2122059c2e715fd02c621e816f0c6501d6280824a80470cec29140078e6e01ac03a87f3000e228c3f540078e6e001c01180750ea21fcc00180790162090c05980d701f103fe16d81fb07aa0332059c02300ea1fcc03585a50012021c3e98597016503e61b6870e816301ac04e80b111461fac06bc37b096902c606b80b101c30cec07040d7814a01ac2d280d70b910386019833281af0ad400f80030982239c44240758046001c3a8873700ea035c04e80a101c21c644b487ef007e126438740e181c219843f540e180d6134c42a8245091e1fbc019849081af01d400387510b1e008c06b80e9048a05d444a80e081d327a413740d780ea01ac00387510046188c38c89690fde00fc2fb85c50026120c2cb827280eb008c003875100ea035c4ba87ea81af0edc052858f00d61e74252826f091a1c641228029112a19ac3e9876b0b2e16ac059c8330df101d639b806b028a161c3f5801d000e1d442c7802300e212d2011c0070ea21cdc44589c3114e1f4c011871912d21fbc05881fb00ea13045a18848816301ac3f589e90525008e03580230fde133c24e4023914e270c3e9806b00461fac0fd83d513021fcc596839913861f4c45381fb095616544248a570ace0534350807b11a20fa415184290646016c018809880eb0594035402380d6134c47c82e50876228c3f9401982ea09044b886af0ab9001e4638475000e1c6401184a7016209d410f806b00060e6400c87d3102a270c019807501d20bec06b80b306d226043f985331015035e01984a705f60d2419184d9089a241c06b81570a9a01e43878247013e262c07f80ca81d300cc253821f000601ac16782d901660c8c26c844d01ae1fcc03c85a50412091c41988c30b2e1be206bc2750b1a143c2dd85ed097e10a42fb86b70f0614ec168834f034e016a059c21f00d6000c05986f907d6226a059c0330166082412388c30b2d02ce1af878300f2035c16840758fa609d4001806b0b8a06cc20382a900f2163404c840510160fa428a85350146016c09180e900e90266195832705f50066011839908ea001c38c84a700521b6c45381fb08ea001c38c821f00d617141ea89810fe6006428f40298066055c04386b280471cdc058847500061fac2ce806b09a61ee43cd86ad15ba172445181410a8a16a43f9846106360da42fb865907de1e0c140827f11e20e141594007830628ac001859d0e6e02c423a80230fa615c41cc89b3000e007c0358849130a130426c832306b605943cc40239366001c035852500061e6c1ce8a690fe616941488add035205a406f4007841e000c3dc86ad091a059c003860d031a08a40f481dd004603e405986190c3e184c32f862907560e74000c029000202621d5c3990fa60b6c1d582f706fe007223ac47500d61cdc3f784cf12d21c6424ec64d0fd601ac36d80030b9a25ec2ce83d50efa1f4a23ac06b0e6e1fbc267849d08ea1faa24ec7ef13b21cdc4b487190006150c2ce839902fe12722a1c99f00d505961ea85cc822f1e1c3c740b180d61cdc001820f044e1de40b281170b0e1fac0b187b90f361ab405887830a8616722c3c4d311f1150e4ec87ef094e01ac4ec87ef0412148445389c30fa607ec1ea89810bee1fca290c24712cd045e0b1806b0006045c26785cd0b3616741ea848f07321fac23c817f1029045e035879b0fde14843f985a50006045c077452180d61ee43cd86ad0162147e2fb878282cb1de40b1820f00d61cdc001879b0e32161c4b481650fde03bc3f984ef13d2166a277c013003e1892077c0030b4a25b42ed8add130223d41e1831f0a3d02c600182ad055e077c2ce8add00ca03bc05886110bd2116432c84c709dd118e00f856a85d70fac2e6427b85ca19a211ec489007e12020f5c3af08ed01ae3f886f104f601ac3c18a0d04de) (ReplayFast.packedGroup 6 0x10d61d3818308762b8c21a443b8fba2d4447f4435800626241d083a907fa23fc249864f040a1f821fec7e9100a08161ac83c905ca081415383fc88630d1c47383b309b22a421b8c5bb0f5107961e4835903c904ce1b88132885b123447f4025804a1e52215c0250dd510a601287a48847009421a4421804a15ca20fc0250a11107601284c688130094575423f804a08fa203c0251039075e01281d6880b009449b43cb804a0f2a200c02515510fbe012863a81eb009407a43d1804a135a1e7c02507dd0c0e012830286c30094307434f804a188219bc0250c210cd6012861a809300940244301804a194a17fc0250c390576004815c85fb05d432a424b8d5e2ca20f1c743034f1c544ea87d883272804005800d031d06361a78006830f0f3c1e8856a829b0a143634125872a0e3205ec2e5072a0bc2023c34b05e101161b082ca80870edc1b4805b08220d3417c4025817a1ec418082ff05fa011c022804311160e741d381e30da600940928a23029a11ac0c34125817a1ec444583a3004a0ccc1254025804a1dec05e81a70f99009605e87b111160e8c092802505a2064a0c3c2e50ac60ad400f83f2824b15e41808043008e011417e82ff0af6078c172857d0e9202f43d88395031a275c0c340bd800602f43da886d024902f61d783350aca053405e4335866a1ef412583010086011c02282fd05fe0494445839f03c60534153850d066e00fc3e6433585b6053415a801f024a0c0417f82fd008e0114021859d073e0ea40f186d3047a1434316846b1411049609287cd06660cd2092c0250aee04921fec34b04620ed417284b713620bc219bc0250249063618082ff05fa011c02280430aee15ec0c687cc866b1f1401287c906020bfc17e8047008a010c118826f092a123c3888a2302fe0f540ad89930e5d0a4615a801f11cd07961728204804b0534012418d8692078a0c3c2850da5009618082ff05fa011c022804307fa1dec012818d06ca0a140f286d303c60f2417283b704f6109c0c381c50a92115c2b682790f8a0dbc346418787fa063414286d30602010c023804505fa0bfc0f281e3076e0f2417284270f9a061c51182b5053a11fc148418780060094388818d050a1b4c1808043008e011417e82ff03ca078c3e68187147e1d220c3c3b705ca11ac55b81870b35079619b833503c90ff6001818d11ae0a8a0fac28903e9071e2d881c681ef16c407b43fb855212c216ec30905b900a61de8028857308c415c427b876e09ea103c139040d09262c1883a81a708c4124404f809e034a035c5fd00d50fe6218860287e310c430343e7886210221dfc4310c110d4e2188352877710c421643b9886210aa003c445000d04ee09d8006824f049c003412b8256001a1dac41d000d0ece1f88006827b04f400343ad875a001a1d5c3b5000d0e561d98006870b0efc003437b8886001a1a8c351000d0d361a6800686970d2c00343698846001a1a7c41f000d0d262108006868f0fe40034339868e001a199c5f5000d0cae1fe8006826304c40034135826a001a193c601000d0c8e1dd8006863b0fec003431b8bf6001a182c5f1000d0b462fc8006826f04dc00342a38bfe001a118c3b9000d0776172847e831b06343d8406b8bde17ec035418d800621d40a6818d004207a40ee87bc83d3137c473418d804a1c44001818d15ee1ef20eec003004a2bdc388418d8ade0094388814d003e0a7416d88e70522128427985b706b61f140ae849509ca22cc3a44025800606340f480250f62215c0bf402583ba0534001833b11ae001c4458025046217e43e641e9829a06340ee800307aa07a43d885f30f9a2644369823111ae001a14ec56d0f7d07a62b682db07fe0fd40ab839503d107760c6856d029a000c3bd829d000e077436982a311ae1ec41de82db0a820ffc1fa839500150a8e3bd829d000e0774369818d0f42260c3d8429d831a17c43e681a707f60ee40bf4291801a07a60058646831b07a4148818d053a1d240f480070f7a053419d800310d61f142f782090f9a27b45a081630a421b4a14ec7bd029a0a7400c824a853b07a4148c7bd000601ac43585ef0f89092e25e87c48463053419d80330666091c3a4885104b6024c4418762804b0e6436983a707421ec43da83c905ca0d64422823100f6009432341e983d21ef421887650c9109262b085b50b6e0ae211ec3c905ca06ba0f4c5f10f99068e260881e832704943e6414d8006053442e87c4829b05345718710829b053422481a30f79053600181930f7a12240a6419383261f14001848b0299064e0c981a30e2107761d4829c8347129c00181a30da6077400388d70b3a1ec41cc802883bb068c36984a7077e00a42fa87cd034e18043bd41a78e861ec20d1c00303461a6400341a3815a129c0d3857103460b6c41883b907f22a9c00e41a7800625ec3d841a38ae20b6c418890b003a07ec4c3866e8327000c246814c831b096c3b1414d866a0ce42384123960e1f6205ec43d00b211da053c2e5132d01e61ad831680d7092400384db00061674001807900d61b8c3728b1f000e205c05381fb017a137c074c44d0a79029e091830480d7000c03c806b0492029c3728305163e222c074812392ea1b72074c007102e039c0fd40a789b6001a035c007000601e406280638ebe2524372400780c603a40a680a70fde)) (q (ReplayFast.packedGroup 6 0x102c302880508461dc404c8757050a1b84239866b01920602239c4230ee202643ab873d0816200c14286e1014a11ca0c0c4230ee202643ab873d081618144028803050a1b840c084738fca07dc31b41818cd609140cf86770b7e085415089d7030218f2211c4730846003a239c40b100616ac41986ff050a021437044238816000c46b8605100a02643ab858f050a1b844458399073a1f941a480a50b162b8c38f82451129102e001877711ae291a0eac1d5076e0ebc37082850fb10756242804b16ae0fcc0ea84770126016411e816312a907561f98044813f12140258b5707e60b941e48477071a041402c823d0a1a075402d803105f20d3400783a9013e1b821f9c43d02de08f204cc73d0afa0fcc3f2859d0b36026446b83a90fb21b841df804b16ae0f2413d867c877f05642d340998afa16741cc859b07e61f9439e809905062a2456a809302c611ec1df85df081e102a1dfc163090a140423783c9077d102e1f489cc813315f42ce83990b360fcc3f288050b1a0d2404c84230816291c4014423890a012c17289f30631102e35c857d0b3a166c3d384230ee20fcc3f2873d08ae07ec3ec816904ba031441983eb05d612cc23983d086330c6411e43e98fca12343278a630633162c0d2c16301cf024c4aa409987e61f9440283490afa16741cc859b0e7a1e9c35c821f07aa291c40184230b9a172c3b884c10b4612cc2d480990e3e2d5c2468493034a0f4427680a70632003204cc7e50b1a12141cc820f0afa0264049822704ea17b40ad804b08a2029c17289a9140502662c68485073221bc1f483590fb20a1437080330132039c205447b890a012c1ca847a87e725ac39e857d043e16742cd8399073a0e843ec86e10a3620141f985b5090a1c7c5ab848d0ae2111416d801f05ee16bc23445b58e7a15f42ce839d0fb20e842a286e087e71214019871f16ae12342b8844505b61aac23483f30b5f056430582c88b4f021c0074597890a00a40254545810e19f228dc73d0afa0a0c5448389070225b412488a91005072e1418b4b0dc215f40e580c50b3a0e7428d41cb8d7222cc141857d1116110404b83810ef217742ef82b10b5a11bc0e585ea88c30e74463445b95ea1b2a1ecc3d90ddd02ce120817501650ff60ab8152877f007c0dd41f180d60efa031c1f108b61d041fe87dd071e1c8c03181550cfd116e26981f087fb000c1f5889b08b6166a031c64d0006166c2ce8489010e1b9403183a107f907c642a84930e4612144ba864d100a000c17585c90b9a16743ee854507ca0e64102846106961fa416781f105f5160e499859a8ae712ac1a582fa8ac71034052804f110d15861cb8175094515764e7880683e300cc1d086e483c32a3c0f882ff03c209fc156454d83062d4402684ef0fb9150e4c487148a8312f43ea40b1800602c229ac623013a1982299c96b0fa114862558046878f08fc36b4135826a016a171c41d167907d610985b103ea094431a83c70cc60b8a28fc3490719029e1e480a68a1f15dc4b6450989ee222a275c28309d51366154818689af0d2c17c44c784b21d9a257c5e50a750f0632d846085fb0b9c17e4255863e12bc1e8423f87421f420c3c5770b360136246818316a2007c24a87d9009a261426387470efe121411f831b0fb623d4260846909ae09d4141827d0e9a1d9c17382150b86061c2b5825506c60f0226bc485092a1f6411f834b06361f6c3bf8577125622b2263c4950fb21dfc246818316a21214026823f0696112c26c853b03b60ab413e849d0ecd12d62eb8434847f12543ec877f047e12340c18b51003e01344c2838912d60e643e884b705ca0f242138746809b12343bf85d70a9a154c026823f071225ac1cc87d105ca11dc213838d01460eea11fc5d7086a03aa026c77f03062d442b687db0a9a123400f84850f26175c21a86d7009a04ac098813b0dea016c11f8453050606ec0be874c893b007c225890b09b2170425f839b02ba0f060a482c6809b10c40c18485091a0e14235838f064e05e400f89ab071e15dc2468495070a0d2c3c9849d090a060c4c083850696001c37a85a511ea0c7c026420d88a614ea026c4c1081e15343bf87930bba1764141827d0a0212bc3a68767037614ec0e6825d02fa0f04026820c893b169447a845913020c7c1ea8007081e176425781cc8863060c242848d02f20e14235838f0862120e1ce838888631d0c193878082f305e4021c38500850e3e21a81830dca110c03c8431000609bc242848d092a20141c2859d08d61f741ce87e90087029423c82e5071e05f4021446b803e15c416d846a88ff1fa41ce893e88eb0294121813d01961cb401786af124910c633a87fa80f32b8c4998989100a110c21a86e5054e0e1449981830b3a166c24987fb003e05e43f4839d0fba0b6c2b884311216261403c879882f30a9c1c2834b096e0f2417280bd08f213b417c82d902f20034208899702560632221c4350dca000c2ce839f0fd22b8c2cd83c904f6124c3fd871d0cfd10d6445835f87320ea41d383a1086a110c3ee87d113aa23fc57187d9090a0f24172834b096e02f416c874706be0ed41c64443886a0e841d48399015a060c571844313aa23fc2428471803e15c416d8b3505ca1f94235c569130a242c55f844586b60ecc3cc444392d20ff221dc2db03f6242c1a383b31521) (ReplayFast.packedGroup 6 0x55c0aa819d01c212ac15180c301fe014c3f240c3807a0e7406140b1819e09140cd809d00ee052435f819d06260344255800f05a202c2068c077048a052435f84a90339033e1cc80c380ee09140a486bf033a026624280e10af2166203bc09900ee0384052801d02da0274163819705ed02660618077856e091404c88dd00ed02661228191032e05b401e83650ace155410c82150d76023c3b08263028a207c587887880ef05c4094824501960e6401e8077048a24940b680e10132034437b80cf028617f437f40d182a620940a240cf87161c0a04cc24502e204a40b5407796521564122892502e204a40c880cb0732065c01e816b07c201dc1fc82650ba604cc43c40778bfa15741f0898113321f9a01ec245007a142c09481d501321a7c03b8219013a032c46e80850dea081c3ee83990d4a03842bc82750d5e0a5402e8767042216c428187d904a203440678327142a176c0e3859908da0d5c17f42078732091446e80e1124a1f440b587dd02861f642fe852e83ab09140a388c30d7e052614c876e8133021c2858129048a0ef44f386b30d7e230a01ec0e10af212140cb8005095612a400e8273077a021c01e82f3068607540a48099060e1a4204cc0e102aa081c13a829505ae0bbc1a280e10af202642cf43458af2132c39a8307873e1662177c7fb0fee284c3b642d791f21fec29587f6840f091433283f90baa15420eac0e1000a00741de82f3048a021c1a683390d5e0dec2a88665046e0c4c1888555062d066e12281d48293091414d858f0cca08dc1898311060e155418b85f301160f9a01ec087077a12a42558005032e066c24282c705de0b5c0a48155007a001407085790b3202641cf87e100a7121c39a403d81c204f44f383790116001c01e82d1085e081c18a86af00b6014c0ec4273800a12ac25487d10fb21f54158824501c212ac254813d02d6027434f815504e50ac61cf891484e71f643ea84870e65075644687aa839709140ca802d0d5e08d20b5c033070a032a0a2c2670689050e24585850b31043607d86ec81ff1fe43b68739131a207a058c68106220c1c0af867f157209944ad4099873e00143f240258132200c07f80250fb20434370808701621d5c001800f042e050c1f4859a82870c8c22b84450d560dbc29e410d81621d5c01287d90132200c07f831d0ade222c1cc83a10fca07ec06983590d3a139424f800e8163051413b810d01621b82086c1450422027c13b89f10e3e1ae445980250fb2000c04585a70dfe050c112810d055a0ac40e080490c6a05ac0ab804a828b027c01287d90132200c07f877104e61bfc52381450506072c49889f111661f94370871f03aa055c2d3414581fe026440187710b7200943ec814504e60c742b78757042a0dd43f28359154e1654205808d11a20ed4421849f12ea1fda205c56f063a0d642ca8aa7014a169c1c88455076a26c21bac7710eae085401287d9028a0dd4001888b07421b842cd84850f820fa65ab804b0f861d2c1dfc1db16b10dd604c8803004a1f6407f83750fee11141b7437584e6026440185b9013e06b401287d901fe15bc001845712ea166c2428b5706ea1d5c10a82e702ea0efc27d830906720b5c15c82fb06ba00cc04643bf804212e436a85e086eb115c00180250fb2026440180ff013e166c5ab84850b3a25d40d6856f03aa1f941d081cb0dc220140438033084a003c2ba868906ea12e417d833909f509ce04c82611005027e001859b04e61b841df80250fb203fc00182310b3a0e8404f43bf8e7a00943ec8099100603fc134825f0dfe1dc45238a290dc2021c0ac818e81ff0efc01287d90132200c001859b0b3a25ac24283a90fca1b840fd80c10d5607a204cc0ff01320efe01287d90006166c2ce896b0732027e3f28359013d03fe04c80250fb2000c26d859b12d61b8424280ff0fc906064b587e4813302645718181004a1f641df86ff0e3e15c4195823102ae0fa20c0c69d013302640c043e996221b0204cc0250fb20264370800308150efe04c86e1004a1f6400183bf0e3e0fa4205c59b0b3a0e641d087e506b20f24172809f13de065428b43e9877e1c7c06e80990dc200943ec800312ea1fdc2b8859d07320e843f2844505b607ec1ea83470b9a1dd42608906877f2b8c0c181818302026437080250fb2000c2cd859d090a0e641d08470868304ec095805a813300943ec808b004a1f6400180990eae09cc0d683410e3e06042b882db0b362b8c242801f0c5e0574260881f11ea1dc440282a1136a16441654341804a1f6412282e90fee26344518587103e20140ba8771054200aa174c2e10c82007429a4273804a1f6439e8545004a1f641df818180062d5c2cd413186ba0b2a04cc09905521714064c1ad04e5009600182850dc2102c4018605100a06042cd859d07320e743f2858d0692262c01286ff07d622743b883410eae0fa40ea80c90e3d00962058605100a0604001859d073a1f941a4858d0732166c14286e1004a1dc41a0875707d2075438f898b0193055c0074025850a1b840c0813108161814402880300061ae43d380c90b3a0e743f283490b1a0e642cd8485004a227440f875707aa13044c680a513ae0ba40034341814a0a842c5834115c61c7a0c0c40b139e200a064c73d08461dc4064863708161814402880303ee260c1a487e48193))) (q (q (ReplayFast.packedGroup 6 0x72442489070e7a262438241c987aa057c596873e832301ec0af89830e6615c444583a9073e1b1c39a82db03f61aac137808b090a0cbc1f3407b80321c942be859d0322260c399835b03921cf41cc83a9073e1b1c39a84a50f32029c014807b04dd06460c8888a839708c422241918732072439e819106ca04ea0e4c3150612057c00c8725055215f429284fd0b3a166c42e8399090a007c4738733029a181446987410e6a10941728426833f09fc4b0415f82be067c2a48741060a260c0af41b58502089a0afc15f033f01ac39e415f8e66067c00c872502be06d436388b3090a122c24a801f0e0a239c2e887a0836b006439289310506222c3a081ab87520c120afc15f13c61c9a0cfc0190e4a13fc39c4191888a1cca0afc0190e4a057c39f872b0d1e10a20afc0190e4a09dc0c88b810dd2067c157811d02bd067e00c8725032215f446b87328323064418d873c83370a140e24191860a1d040c880190e4a22cc2938372833308c40bf4197873a167a0c8c0190aae1c920c5c44f043615aa0bdc45303b1042e00c87250afa122c2478739072a11f2057c40f000d01ee24687048033222c03d801907320e9c1d180ae81871254382407b80f60adc00c407d82ea0cec061407b82f601ec3a0807d00321cf400286c716820c9a070c359075e038203ec733000601ec0bd873d0e0a166c085874107120e642428705086a2b8c363846b0cae01f20bdc07b0e82000c00c859b13aa2174247870505ce05d439c8241013608da03dc07b003200143638173911605b61d482d080f701ec39e89690e0901f6436873480f717dc00cc07b0e7a006403e87330e5201ac39f83df02771d0c199874080fb01ec39e807d0e5201ec00c87330e7a1d0c4bc8741022f0e8c199401980f61cf400c807d80d61cfa038c571094a0b6c1de879912161aac1ad82dd13f100662e28b0b00321b1c04586e8803301ec39e80710e72006400182850e66060c2cd859d15c612141cc83a908d501ee0018989003101c633a80198032222a01ec34b0a75006601e86c7029a006439c8071097a1cf2038c3a10e6a1ccc1d4806192ea081200cc03d029a1ccc3638019042a01841cc83a907421cd41ac8595027501861c4803d029a1ccc2b886c70032085438287410b1e0a842df815701560d741b8807d151601ec0cf403d80321c14122803d02da01c4030874080e31ca4382803d02da21943a1873280c3045c336403d8e0a01c439c84a900e21ce438282450032018401e809d02e100f6467803d04690186382824500e21ce400c8215051a1d040568729105e055c39e866d00c2021c399417182ae19b2038c705048a006410a8729006625d40ba833b0e960efc0ce40198e0a1ca400c87330e861d04038814d009e0e7401981710b4101c600c87330e0a0534027837f0e521d0c3a0858f0e7214d400e807112d60e120b8c48f09121cf404c820b0d35006600c8a990d8d057e04586c6803309b426d815f111615bc1cc83a10e6a0d6406989750031057e13684db063a1ce444583a1029307ec39a414582f610f4153823c82870cec1f9413b888a07ec3d6834713f1042e2498738815f0e7436384750e69006627282e700320ffc1fa89f9086e02ba00cc4e502661ba4173837d0d7619b408580af010e01ec39c86c7003207240d5807d04ea0a5449887288033000c24f87350742167c249848f0e0a1cf400c826a8267100c360410b8ada118a070c2e508ee038441b41078042062a081c01f0c85038608283ba81a3137c5554095812a2552067c3f50331032e05283b110e216541ac8391153e2494482856303a6041c20840c7887a0b32061c24105321abc35f896e817f12ac039402d87320e7c01640b1854e189204cc17505ce013c1bf82450c720a942b3823502e61bf2039c033070a135a027c04f076e09140278595014a2254039892d0cd20b2a039c04f048a02c448281750132165405280c700e62254164898b0b2a15e42f3856281631cb40274099809e029428c4077809e1654052824507561cb4016888702d500b6016813b019501ce4dc804f81321f8403982cf111e01dc10b816d009e0914146858f02061994002843d1582178203bc09900ee06b40af407780e60b3c04c87e1009e163c122873500ee086404e80f90c7208e40ba81ff089202c41968325032e12bc3e1845e8163021c16f4077858e01ce145804f00e602c431c4073817e1f9401980990fc2091403b817500e60bec1cc891e80ef00cc00e807705ed02fe0278245016218e40da82f5003a05d2058c219042e1a4204cc04f0a6a055c00e80990fca02c417a863904321a42058c04f0b1e14d400e8071048a12a40ab86bb05da1a4431c809d041608e423384ae8133013c2c78535003a01c403bc39913a1013e00287810fd2014c02782e90fc1013e3f48a6b000a1e043f48577009e21ac012404f800a1e043f48053048a00cc0278769144e09bc085848913ce1242027c04f014208540028781048a250405f816d051a1fa403b84910a6a00943b287e080ef25d403b404f848a19ac46787e90aee2504444829f00b600b402780cb048a19ac53587e880ef055c3f040538e861f4201ec29f00b5001600280bf039500160028077048a052435f819d007a014c1d1809880a7091403b81490d7e033c0cd809d007a0d94058808f04b2) (ReplayFast.packedGroup 6 0xa2c01b8757051a05ac06c826f02b604c410540d9851600140b980d882d70a2c1688805051a0f5418e8981100500de3b8828b006e1b84123813d02d500de14a8805111602b4146817307421f941ac8349006e08e214ac771051a0a244f688831696024c3f283ad06b211dc137846f06e50a363ec828d137e0a2c14a82a310050a563b881730dfe18fc3ec428d8fb21d5c145800504ff0a14370415b8482012c0ad426b84be1f9211cc3ad10dd05ce145826b04fe1b8426d828d0fb205cc402827f0dc20cac09387d91116228c1d082390fed0a360b9827f0dc228e44024173851609fc0b986e084ff09fc123828b804a1e2213fc08b0fb2260c0128789000a1d5c09782590ee205ae0b58093110609ce168880484db0fec00c426b84ce200a0d0c1a1003109a604382c684cb09941d1874d07521b241348707005225d43a94029895200a2134cae304cb0ea4364839f0e9e0f2413d8003018e099415382b50eae21ac3a9426587320ea4364839f0e9e097c1e4826385ca190a12fc3c904bb09ec019833b02861aca0aac1550031032e02787150e2e0294065872d11b9095e3a2804f0e1509463f381fb0fb5093e3ea808b0df508e60fd87e4846f1fdc18d87f8846b163c036407593da176c0b1807480db01b436682350bfa1b8211ac235000608bc2cd423580da1b340df82350dba000c436859b0db21224028423580da1b3403586e1045b09044ec801080db06fc036850884272c5c361406d8006084c137803b0dca16cc11686e10916123c0ba806d0db908b601d85ef0dc9084e01d86e50b3608bc2f786e0837f0c1415186e500fb00ec366401180fa0042067c56f019d03b610982770b560abc2ab8065049e03b40df840684370a9c286420b84621e62075c20b06a214ea01dc3890076086c03586e0807700ec075842d0d8903ae37185a5046a1b7401d821b0dc203ac16d8571073208b425d8aa6846b15fc01d422d8732007440b852084372b0c01d420789d200620eec27f050210820d7c6b50ad5064626d86e4830b02243404167892606440b3864f12d606141938784830b124c0b381af0ff6061442340b1846220644d880b0835f059c3278191118e061e1cf833282cf064424a81af02ce12140c381dd08c21f620eec02503ba01c440241dd803e239c0d186a6835f059c0c8848502c6060c10381af0a9a25ac0ee41af82ce007c0b184850c4a06bc2418190840f06444658326835f087c03c4187832212540c38803004a1e244b582a2830f059c00f8163090a18940c8818300d6201c4b5832703ba061c3a1878a832312540b38163040e0694531819108f201ac3f341a58926121436e87e104060edc1e4823d0cd210f4340419182ce12540b18a63092606440d28207035e1b642be848500e21f442ce83a30861085e1d78546840f058c0b38493092a064421a420389260b943f041dd846211aa0ecc269003105660ac801883ab003400582c883a7097400c41c9850a1b720d7c16702c611e20c8c48503221f8432782e5007e08b20d2c7e908f21fea0c8c4ef14c5062656e842b0b520b8c2004001800206220b8c6d9050a1f420b6c1a5035d057e1aa87da82b701f4343413382b6006204dc2fd05ce05d404d86de81a715bc18e8aa701a60d641c68845155e0ed401b86bb05722134099414d840600620a4c3e5153504ee12b8018826b097c00c40bd86960a9c05e412784c60062088c2650031042e02788710e2d0386088811f0669034646686e680df08c4195817e8047049c09a401980de1ca400c87250afa008c399820f01a2038439f888b130616941cc839d0e6a22cc242898106ce0c9c2a5873d088e122c0858523070e0c62070c06f0e52008c399888b07460a8a068c74100461ccc037872913060b42058c34706f9011e16d82b50c5d008e0118741008e1cfc03785f30e51011e0118741008e1ce403787290c9a17dc39e40479116008c3a080190e4a01bc394857d05b6166c242804707aa05b406686c6808f0e640fd87990e6a15941ae866d073e05c40a380470e0a02c44b4873c8047008c39f826f090a01bc394813b01a21ce424780e081a30b6c28380d103960fd44b58148827701bc394848b01c317f439e40c387920382011c0190e4a22cc011873900de1ca424280710916123439e870500521b1c26d832680e3007c3894047890a122c00e873d05b608c402340238b4a0064392857d00e21cd41ac826f090a12242498705075e11dc1f98059004501c64b5826f00de1ca424783270e7901be00c87250afa057c39f806f0e72222c1cc80c30e820a0c2d280711166122409d844112da0e0439a413b86b2043e1e487ba818701bc39c80190e4a15f4061833310d61cf2061c88b00de1ce400c87250afa1a641cf86c70e6a22cc247873d0b1a1214244849304f600fc38286890cd901ee410820480e30064392806f0e7213fc39e8733130604ea037c06f029a1ccc36380190e4a15f40e481fb021d01be03d815f00321c942be806f0e66222c1ce873503a61cf4302874100e2030c4fc407180de1ccc445839d0e6a06440e9873d00321c942be833905b221d403841d380de1ccc0c8813a8187030c42e81dc818700644d9872480e30064392857d10ba02f2037c1c9010e01c4137806f01861cf20e4c2db0ae2064403d80190e4a15f41a389f9089a)) (q (ReplayFast.packedGroup 6 0xaa41458183064611aa0a2c05300c6125424987f7167e25ac18d87f90f3e15dc4f88103853e2602029c0630926123415481450206059c1418053057a04841ac81eb0126088a15ec063091a007c0a2810300a60f24242818304c5014e24a8493091a1f8402987e516c608020a2c063092a124c2468485028a1f943f0801f057a1f9c02982db11ce130419685711216139c20a81cb0712119440883f701890cb616d8553130a0d6c4858414857b018c2468493028a1f8424a82a907ba01320a2c063091a125424982a9057a04843fb83af028a127c34042bd80c61234242818303ea0d64172851d057907d6154804d8e860132081c493091a12140c1874f0ea60f24172810280eb156c2b285b100e9071e12180a506da14fa07bc289110627b407b81c706e609241c0846f03e90c962b883470de505fe0bf871686271e640fd815906ba1a42181c3a107520a1405687670eda1da40e581fb07aa0c7419583470ee603140d68113089a2cb44248a57157a1dc217fc4bd05150bd6154828b092a123c179c1550e350bae2ce859b0742123c3f04199892a123c39081990ff1094e00e80be847f0e9c11f4169907e0312090c78503361f5208bc489091a1c6a078c99d0e99003614287148017003400581ad146a0b2405f404186ca1d0c031800300821b8408b859c80831b8c0f786cf055a0acc07884cf06ca1d0c26185cd04a605a4175836106060f7c318867b0242010459589d908350bbe001878110be1dfa176cb550f150ba61ec870a85bf123c138831b05bd0b8e199806285bf1c8424782710666228c03142cb8306056a163c9e10f150a364a4883483bb0f9441a419182621b02096c0c500f324bc3d784210502107a039c1dd126101be09380c480c701bc03186e5051a0b8c402406f80c61b9414287fb00e601bc10f8079124501ce3ee80630dca0a344028073100e25a42678723000617342ce83d50ef901ce3ee807300c61b94146880500060c742cd859d092a0e640bf872280e70644031c063071e1c8a031c00300c61fec16580630ff604b43ee807307fa0312096c063025a1fea039c2c7030609c416f8807000616741cc83eb113600cc167857280c70b1c16f880700c603140c1800305d209c425580730b36167424482e508fd0ba616f864d100d0b7e1638a4705be0dda171c4ff00dd0b7e0c1806b04e2000c165c12d0fba217c2ce89d905950b361db825e858f000c16687fb058e16720dbc033036d0b5e01984ab036d0b36037821f0006160c2ce886d09120b2e1cc825f0fd10b1e1d180290fb90b0e0e980c484b30964062406f85861b9426d806e858701bc1c787230eb608b6001807790da013a037c38f0e461d6c037822d0b9e01dc37282c30f6e0a143ee401184820042161c0770dca08b4037838f0e4612a414287dd063a08cc0fd82db039608c4105801d05e206b41948a7880ef1d6c1c7872300ee0dfc1168535003a276413884a700e50ae604280c4845b1fec03780030e01022e13080c480df0e3c04586e5051a09c440387230eb619343fd806f057208b43c642b9818a1b9432687fb02a72aec099406f871e1c8c403808b0dca0a34138864d0ff60a1403787dc8117201c1c787230eb6000c03b81530ff6018c062808b10be1f720a9c38f0e461d6c03b880705d2055c3ee81f702a6031215bc26701890a960ec80c4826f04dc062429f91ea16942ed850f0786095214cc35903d50a561cb8175105e0262146c88b07520e841d387e90fba0a54252828c852b0ea41d387dd07421fa410289750ff50a362b8843a840f07b41f741b5840e1aac2344097812e06d2139c1e71252077c0c4c4050311084610880030b560b0c2e4889d15ba2b8c221859d09aa0f5c21981cc84e3003c38f41ad801a06b2135c379156108e63a682850d9107260e487d4835b002c05586d081ff06b407f4027835a009a091c1ad024508860d68abe82bb06b40ae401987360062100c569003107fe0d6822083f3182c00c41cf835a073a01cc039003106f62588018837319e400c41b7835a21e20b9c1b9003105b60fc801882d7138400c416189ea00620adc1ad02c1052e0d68270822b137400c40d989e60062060c1bd003102ce0ff8018806f080400c400f801e030401b86e1004a1e24059875701b222e43ec40d9806e1b8400780c1004a1e240598757118e22cc1cc83a1090a1f94172814307920d6423b805902d900de0128789006e200c06c82d1022a03041cc839f04d504560128789000a0e0a06cc80511ea09bc24281730dfe169441987d9018201c44c685450031030601287890182200c12d800e8183030437081730dfe00943c480d90b2e1f641f589cf05a226ba06cc0c10dc200943c4800511661d5a060c00f004a1e2401b880301821fdc09d898d11f103060128789006e200c0b986ff0ebe09cc14287d90af2166c01b880302e61bfc3af848500ff0b6c4c088f507aa130453c820a806f003c012825b0f11003e0b986ff05160aa401b800f0eae0014370875f168228f4401400f8006003c01b828d02e61bfc03f80d9075204543af8b41153a200c40287e50ade16cc1ac858d036e15ac025844d018207ea06cc28d00fe1b842cb826e80ff00dc03f84db0dc101fe01b828d077a097c0c0400f829601fc0074037851600dc3ab800502e6036410c808c81b3) (ReplayFast.packedGroup 6 0x4260118063084a00b4084801f016e067435a856b06c6144a0cec02300c6109401681090a26054e3b380830fa202dc016801f0046018c21287930d4a0d8c2b5821902a61d32084c02300c61144016801f01061f4405b84250f261a9422e816f02ea1a7c3a681090e8e0d8c2b5821d0ece054e21487db023725ac1824109856a126c16c832915d9020e01682b5016e007c0118063084a0dfc28682d512d21c540a1869f0c8a15ac04185e30a6d03ae1b6869e816f008c03185bf005a173c3ed85bb0b7a1d1c3b3854f0346126a04cc133005b00b43ea82a90a820a2c04c8b51016e0a4c3ed40998faa25d404c874d005a008c03180eb004e1b5c3ea87db09a615f4154854105160f04167859d059a00cc1cc85330ae503ae1548541051602de011809b8bde018a04cc2a90a820a2c016802300c6026402786d70bde009a04cc02d0552150414588c50046018c04d804f0132091414a409b8046018c36b84f70636009a04cc37f07420e7c00e80bf0dad00b60168b5104dd01c64d0859a8073074c3b3402d8faa01c436b809901360aa401c828b01d6008c0318245009e086404e8639005a222a01cc4890046018c459874d043202dc31c87670bde0ccc3ed85ab12ba00e4062409980e21b5c04c87d481d713fc3a640b3884a09140ba80f90137055434f40998046018c019833b01361d341228175013202cc0ce409b8552026c27f828a8137008c0318333059a14ca038c7d50046018c04d87db0bde0aa4145848f0fb6008c03189430609008e0388023038a026e06f87d48047026c25a802302120a0c4ec80eb071104260118071013612d42d285770a06054c2ce40eb87420682011c0eb0136136c01140eb80e2026c25a85a50aee167427583a10a0a0682011c2a905161e4c038809b096a1c5422b88ff01de1d3408d81330d4a1e4c038809b096a1c5425385a50aee042413a827d050e1d9c19b88f50b961674260841d078608fc22c85d906960314280853b01d6008a084c071013612d438a84a70aee0ab40ed80d5869622b2011c1fd0d6e2b6c01180d506d2042208dc09b023612d438a8b150265026e01d88ff00e2169415481d10516175c02387150f26115c077874d009e0dfc122857712d6094c04d40ef8b4a15dc14185cb053e16942bb82830bb6083c3bc819f08de03ba0e8c5770b3601c42d28577092a122c38a85350e9a0a0c42385270bb5054e1d084eb034101c603887db03a21d9c154813500d6048a038c7db0aee0aa447f80710faa071424780ad05160c6c045c4f70b3901c63ed88ff09b21c540e88767055201c418d828b0916211c3a68535037e054c04540718fb607443b3826100e20aca0e8c2a90fb6175c0f887db063607440f5818303c507ae38a81eb038907463ed824d11de15dc0e8871503d621ac3ea41eb91de09f4404813283a31f6c3b3827d055a20ac0f988ee839b15c40e5823105b60d2c25289191216075416e85650649037e001869901be0a1444583a10399037e00182a909b6222c1d081d10982134c26884c9098a0a2c1a5859b090a124c24481f5066600dc03185a5115a26040f582870786037a0fac717040a00320f5c34b066614ec538806283a3136c0e8864d004907462e485a505c5073600182bf0f261e5c43587a7111e08120d2c34900c5068638a87d10e9a0b9434141798b5205e406283db0b9505e613785a90a4a05e40c2c98d0b9105e605681c905ea06120a8c00313b205420b6c0dd0f3e130c14285ab09b6172c40f831f079d0546175834903c9053e4c68003156a1f542cd886d00961f840a3c3bd04bd051619387f6824f22cc327821f0d621e7c4f88b3f0bde0ccc13987f8818704843ea80c30ff20c6c13383a3018a0f8446d40c38faa2094193812080e304640624059829e12fa023c485091a124c24a8059008e01c41b2801f05b6239c05e81cb018612844b587e704a20ebc05340c38396200c4b583dc817b0dbc0e8880280e31214031848d00b201c4023c05900c615dc24a848d008e1214061877f11ae00d63c4818306360d2c176812705de0b941ca8179017a0be416c803514020ed400341278f1212dc17740c3890a123424a80590186040c09380630aee060c1c4835f10be1b843f2804304f1049e061832682070c9c3ec40c3891a016403185770306030c08187db02220dac0a3847910da1f42081c8eb00c5030e03184950b4a29cc0318949018a049c10884c680b3125424980470fee1e141938063092615dc02c886d0fc10166031849301861fe42d28577091a121446b87d500c60d641d781eb0a4610f402c40c392d6123424987e10792018c2bb88d716821f5436e81a506b215bc061827b0b6e031c0a88680808f018c2468493092a15dc0298145008e1fdc08187f910da0c6a081c06312c6018c3cf87f705520484118834b02061db40b6817b106a10d436e417b8b4a15dc4d581ff0b92260422c831f039a103c50f800682db1fdc1a582a900c6048411885a50f3e15dc0e980c5086a26ac2e4898108b200ec14f825504ea17642078007068205f40b681a102f5040e031879f009b292c13e85770205011e24a82a90516018c029804d03ea12342b8804703a225ac0e5404d80c60aa40268063091a088a15ec21515a1088e2b88ac9008d05160318053028a10d401d896b092a12341548485009a)))) (q (q (q (ReplayFast.packedGroup 6 0xa84031411b8bee018a089c5f300c504362128062821316ec03141078b1a018a07ac58f00c503a62df806281c30ebc41c40cb8486032a06fc28f13fd03562b881b481a7129423540bd8026127204bc589012d02de24982de80870ad402140b18222014a056c5c3105102a62468202813f11340f4409988ae02f2046c2e70ac102161e4827a80f7165421f4073801e2d5a02fc19b0045015e3a1802280a7008c3bf403d925e006c0f7880903620acc140805f03120f2a012c20f000609dc2d5889d11c2207c11383c5099a03d200dc0030b3a006c1428023015a0aa41cc83a907420734012809900a600f4267896902ca008c0fd817e80a7072c18e87990aca14f418284df09e2064c031403d87520a14011801b039a00940568399074202640f78251065605a200dc2850046006c06f84bd004a136c18d888b074201843f3401b80061a640018857010a1494530805700a6076c042831b0ff21e7c00d82850006169447f8485081223d44c083c309821764280803c80a70ab4042831b0ff21e7c02b801b050a008c001859d0b360e84039848500a61f840318b3f0e360d2c1ac840911ea26042d2807b0786130435b87b2810b000c3fb808506fe0baa042c0570fee021400d80c5050a1f844b287f913ca02dc031408580ae006c0628285004602b4001888b07320ea41d0832b0fc201cc03184eb0b361d4c2ca80850fee012c4f2819905ca034a042c05711160e641d483a10fc20a14011835900e6018c275875300f6292c38d85250d6e023411b407b8b2a02a41b4839080e70e843f083a907320a1405b405780061a641428023015a015c03980851115015e00d80c500c6015c03d81d901be0a140118003071212f42cd83a1004a1224070407b9682018a02bc0631682018c00d80c500e61fe425a807b0e361fdc01b8057011b018c001827d0b36121406a407b803603140bc816d00af074c3b6401b850a008c056807b011a03a4031838909d60e641d483a10fc2015c00d8525158602c404f83cd03c9006e358879f00c601cc3fc84b50e360a1401187e102261fdc1a584ab040a00dc00d40e980f602341428023015a000c03987f90ebe02142ce408d961a023403181ab1115023658685c500f603740568389168213ac1cc83a10ea608dc3f089d9093e023205bc02306b20ccc05b89d90fed038610287e680f7222c1d083a901be0a140118003097a009418d807b0fcd01ce056808280af1f8403987f70ade1fe43af83ad0f3e1ac4089834b040a0ccc03184b50e3600dc255801b8566018c08982af050e12d42d280dd015a000c15481c3080e017447a8459130226ac260831f04aa0f4429d85d9095a006c2078057027e001a039c56f0ff21d7c3cf86b100e61d4c445856f015a2764042859300c612d438d409f813e0264070835b076603a404683d30eca0ed43f040e981d21b02070c09f0132038405880c5032203a617a826e816328a43b287e10ea61db41ac8595042a2b0c08380b081c30cac1a380c5035a28a43b280e115860082070c7e10ea61db41ac85950c2d02660e580b301c20c4a042c3a10732021404c8313039603861a380e9035902661998151013d02161d08399010a037c3f3835912ea02da042c085013202ce0b0816b035902661d0839900061f841ac80b706660cf2042c309062a072c19984f88107076409a806b010600ec3708063046a1b24459848f10ce08ba041c0c509b60c140318a29021a0c0c1c44047860a018a000c001008e22ca000c001084a083c2be88b30926059c114859d12d6024c1cc87e104062112000c20f0afa087c27781630402079c159811d023e28cc0f0896b0c2a189c000406781ba052a00bc57106160b7200ac015002e255434940399306008a016c5770b01009e47b822503820382011c03909b61b5c011802d010a02cc20987148047019c3a6802300c600e401387930d4a0aa4062811915e627641458083056607b452883ef0bde1f6a041c0670e9a009c57980990e29019e041806681672b8c013408380721424116803881030c3c3a64067804e2b8c38a4039804e008c03182a906662764145402780061674016802300c60aa4013828b030e0b52013c067018a009c01680810ada1f6c01180630f261a944b4871501061d342148038810702cc2c983c680cf020c1548067051600b40138081000615b43ed85530046018c3c986a512d2167438a839902aa02dc11f86d7016604243a640b7884a0b9428f40838552019c145802d0102000c2b687db0046018c21282bb0ebe1c5436b896b0b3a1f441cc825c80cf00b401180630a4a020c16a4027805a02042b6802300c6109405b8715004e1b5c033827b02861a7a033c02d010202dc38a856d0046018c01386d70a6a1d3410780030fb610943c986a505521f4429983330516048c08d86550a02025c26780790566077c033852c823705bc084c2d3025902de016801f0046018c1548969051600fc10d80b6810725ac19940818046018c15480810516020c05bc533066502060018543005a0ad405b801f0046018c212819d01021d1c08486890d3e0d8c0d781528103008c03180830fa2046c01682b50046018c21284510d121a7c17e874d0f261a943ed84290ece08740408106833b020c01682b50046018c14e849b05b2058419480270dae00cc17d85330709) (ReplayFast.packedGroup 6 0x3dc07740ff81861d4c02681450e3503be09d876c809b01a43fc80030f3e1e142cd804d108e14a447a40c381fe030c077802300d21fe400d86dd009e0dfc0fb87d5010e04d408e87f7017e007401f84990d01047603487f900361b7412289d902ea23f43b6802b823a00aa09ac0c301de006c36e80690ff2008c02781f710c5030e3a980ff00d21fe4011879f0d62030a077c71b12d22982061c07914c1008e06180ef0326008c09a8785000a065a09ac17d004704d419380690ff203bc2d281850045064e0778193032a065e5a086dc832b01a43fc80ef0326209412741938e3604d40a2c969028904d60778785026a0482077c0ef0006064c34c86dc8327093c4c180ef827e1e1409a87d501de030c00181c910be013a077c13f0f0a006c36e824f00361b7438d80c3000616741cc839d0b361f8405481a513ad030e07780c309b61b72077c0ef0046030c36e801b0f0a0646193812780d21fe44c688f4818720d4011875301de049c12c876d018601a43fc802311fa1fda093c0690ff21e7c3c289e5009903be07786dd09b61b7400d80ff827e1e12077c83501dd039e001859b12d62b8c0b387e101ce0a62077c02300061f5407782a901fe049c2cd871b11a61f8416682e3009503fe4c187d481df1f544c18785028a01a401187850a4a096407f404d81de22ca011c19100361b7441a8191009a01a43fc802307be0b0c44e876c809b064400d86dd106a0b0c3b681910552008c090804d14c21d4c4b4801b0dba1c6c469804e809b0aa4090802300d21fe43cf821f004a01320c8c06f0f0901a603580690fed05f601c813586ca006c12786dc80d301a43c2817d00720d9400d86dd049e04d4034878502fa063e0f78a94826b01a43c2801b0dba0a940be806b0fee0aec38d81350eda2e04116875282fb171403487850092011a034c5fd02260a8c3fb8b410dba25ac3f089d50e36260c03487d482a300cc1c28b37011d04561ca80b7834a0c62057c20905ad02364db806993b2051a026c7530afa1fdc46b82e2805b01a420781490585006600c87850006112c2cd848509261c2c25b878112d60c6c046878a8033000c024801b0b36167403e804d15ee00b41cc801b00fa171425b86a902a20062016c003009a2bdc024859d0732166c242844b12d602343458019890a112c292834b005a023438380b701da0064384408d8696228c08a80370a7500b6242800305ce023425180b702fa00641a08af9005a26ac057404d800601242ce83990b36121402f85250f3e03bc3a982e7011a1a5438d80a912d60d2c41a817b009a00643b641898af615f40278758830f006c371416f858a1dca0b6c10504dd058e32b8a82812b1c843fc84a9020a007c04a823d0fce15ec0b18029032e1f6a0b1c01f0e4212a411e87e7020a14c437140958ff21c840b181750eb205b43f3816f012a1b8a0b7c1750eb200a423087da82db05d43ac87f9020a0b34371816d075e22e43ed416d82ea1d6416686e305ca15f40c4833f0fb5041624584950e4204140c386e302da058c0b781750eb202543f38395008a039c23b4189832a27ba0c3c48f0ff2125439080290fb6122c16687e7073a14d4463875882db122c24787f9003e121411e87e70ca21b8a082c4950e42123c3fc80650052037e4c187da812f006c3c5406589b61b8a024c1050ff223fc0c3877300361b8c24984890e42012413a82830eb208543a5404989261c8424482a9091e0a2c00d86e3059a1f9c01984850d7a15dc2ce896b06960abc15681db00ca1a6c3ac80490bb61774280816d0a75012610785ad0aee025c11380df070201244fe85de830f006c3718577055209f42d883890b362bdc2428489091e1c8414582cd0fce0e7c1a5802d0bb605b4280892b0a7505b60b68399081e21ec003417f906a01f2082c577055200ec18d828b020a166c02f831b0552006c03e8087031e04d402584bd03de0aa400d807d1012211c13a85910ea50416154831b0516041425e87910ed90416154831b0516017c0828083010e2754179818e820b0aa418d8765051500ee082801b0075041602f810502fe061c1ac89750a39061e41a8119122615dc132859c82ff20d44b5817f126a1d3a0bfc96b0aee013c0bf4105936e017c1de836505520dfc127810515c61c6c02789350ea5041608282e50792109a0bfc97515ee25ac32b8716814f029c0824179864e1e2a0b6c31b0a4a0b8c0b6817901321fe4193878b00be05fc03e857f040a036c3f3417f82f20c6c171816d0a4a02643fc83270f16017c5b28721095608c41a5803304d60bea009c0130e1505e617184c107aa171a0b6c2e306360ecc02b832705d905ae01d82850045049e3a981270f0905a65798a3482cb205c2ce4161848e06da082c299020a079206bc78906361e2a01ac40f012614da009c00312d21e240b0878b0026273c029803501ae276a01ac96902c21e2c00983d907ca2cb2009c00313b625a43c4801301c600d4137416180d61e22018c2f705e200c41a9415381d20474031414b906a014a097c393020b04140a5411f82aa1a8a06ec2b90d45016e08f805a806b1254246803481930374064408f81ba023a062c12f0189022604480c482a3175c1f8414b8bae0eea031c5ed00c504fe1688062825b114403141238536018a08fc51500c500fe01f8062823b)) (q (ReplayFast.packedGroup 6 0x433a826f00c61c2a025c0230092044401b8007002a28840008975002a001c4b580370046000409d80fb0b620a2402583590762043a025c037000e257c3f34049800e005402e80230222001c00a803700922a0201bc037002a0064029817f009300545a080068033001c1b2809b00a2001e003802300320124037805280930054024800700be008c0de4049802a001c02f80490032008c398401980320126137832700e1006600a800700be014c00089e10eca035a003c04b000d002e40f8708800f01a405c82a900c208c4138834b0046005400080a90912006405f8007037204ac0c689b1001614e40b98330800f09c405c8015055202c400080a90912006405f8061046201240038834817f0ecc1a3800a800f09c41a5870d0002122424280150aee16944c088f50d2e11641f684c10a76114c1a0800681732164058c2710046018419180330ae605541344061802a02c403e801b04e202c400a806100fa036c3c0406180c20002058c32704e102a647f8014809309c400a8049064e035a051c27113061c5404d896b0fa2014c1238023029a00542558033076e230c34f8949018a2cda04dc023130602c43ed4075932e04bc1c6405187be260400a403780de008e0348022800f0394003403585ca0a24124888300ea00d2011c023006e005402480d702b60136193800e806f00dc02880150146013402e85fd16821b8a026c0a3009a026a051c0150aee01c42cd404d802a15dc2cd8001090a124c2fe804d0e41026e00a85770b36000424484930135018e24482cc806f008c1658271006e0c6c00a804902f100de01b827100c617f40324063802a017626d807c806f09c400a8049006e0c6c0bc4037806e09c404d805d0bfa02e44df806281370054024870b12d6031a02ec005146101464a48014809b08240b040238002228c00ac00100460134028801500ba0f9409d889d01f5023612c86ca809b000433a808d009a1b8c02680150e4200143ac811b00e222ca010c10d004204b40dd408d89b6008a02ec05100de0052028c001006e008c026805109260a4c25e8803007e16841d4839f054e1b8c05187e680a3000425e8015023609c2027c3b9039e054a026c113002900de4ba8000802b013c00a80a90046000401b804d082e1b32026c487091e0134029814705621e02026c183009a209a01bc04f006e030a027c051002a02a40118001031e003c01b808d009d00de01b80a880a3000402880a9030602fa028c0150152008c0008069001e014404d804f830e013c070897500b9038600d86c880bb00fc0ba800300b9013e00d86cf0d0a013a04dc02300a202a400a8001011b00e40468975059a2a0a046c1dd02810146011805100ef136c36640518f16052c4e78022809f05041f183d70d2e075a00ac0a9002a01a401bc09b001d009e1228050802b030c00d80a90046000400a86e30312009c01b80770eb100de01b8489116500de37181471505009e04680c2802b030c05480230002038401c826f001e122401f8037002a1b3c001804f01ce122401f848508ca130426284d10a760d0c013404f802a003c244803f0006013c073c6c902ea01762408164809f1a1402e4015801e00dc00a8834804f15f42ce839f158e0d3c3338149151e106200ac04f00060f940078489007e121410f820f08ca130426284d10a760d0c2ce839f002a2a3c56380e7069e100433380270871013e001896b0b3a013c13240e7828e1e5a013c2ab004d03863268000818702a4011800109b61b34061800f04de1214244803f014625ac3c040c7859a1e02061c64d0f1502a602580a9000202fe25e809b04e102be07a806c81570e8c1f088e8815302ac04b80a8815702a400d80ae8113022405540af8152008c3af82e88153008c02580010d8a000c2cd8485091201c401f8a370147143404280c6811b00e401140739306014a011c13f004501c6000848f00e501a625e800080c720d43ed405d830603b422d405b850a014a028c17501f2047a026c57b0afa095a025c675000100b60df86e280470b8c17f8001804601a43fc804b129200b4000804b00d21fe4011875f0dba091c02880af029d00b600080690ff2008c02583e50f0a006c36e802d009e0e7c4bc402d8f0a012c358879f00d21fe4011800103061d4c0168a95040e2942016c753009601a43c287f9009a1fdc4b587e1020e008c4af876d01d21ac43cf803900361b74000818314a22a541f7827500ba00b407080630146016a026c04b0072006c36e808d0003000403487f90046012c1f2875f0dba01343a9807112f2019c1cf89590fc101c6000805180d21fe402580230276257c3b6404d8e36012c4c180e70fa9000600180690ff2008c025871b0f0a21b43f0803900361b740008871015201c2000c04b0f0a1c6c01182bb0fee00e43a988b3022e0002025c0bf064e1fdc02680ef017e001436e800304de012c02882ea817f03bc02680c30f0a048400d86dd048a00cc17080f7017e0074173817509222a7c050823a81ef03dc09380c281ef03bc3c2801b0dba030c508812081df1c6c0a280690ff2030c2d2802300061e7c3c2812100362b8c47f82310dba25a4242864f11ea26044d58459069613040bd82550bb2103c003812b068206e4106404d81861d4c026819101861d4c026820f000603fc0c188b3118e) (ReplayFast.packedGroup 6 0x1543c5404d800216940268057064e004a026c833007d00f602c8706800f000402b801d007a1e2c0c18007009900f600080250b4a00f44198052807b00f400789e5002901e63a782cd0d9100f600e8326804b0074012803d01160b8c145896900f1022e01e801d027d01e6000803f017e007c383888b073a045438b403f807e1c5201ec025000200f4037c057002500f60128003003a01bc01e807900ff0c9c07d4079870a0004039832713ca169413887571166059c46989550fca024c06140738e2a25a4081403d804a007401e8073064e09fa039c96907120e9c362403d84b200f2028c9d50083234c38b403d817e0004028874c804b060c00e807300f200f402082cd05c60a2c003800100a60094469874e804b0004029807f11a61e5c012876880ff234c3c040418002014c0208014807b060c03f82cd05860b8c14580070002014c00182ef007a217c3a7403d899e222c1ce86a90f2e00f203fc00100a60b0c020c28500821b32022c10d034a0b94022812480f3007409f807380e6000402b8079059a0bba03cc00100a601f445c823880e7000400e807904b201cc11c4079826e0cec123838500662cdc03186b280e7013419d80510306001c033c5a5149e09b2028c001003e1d9c36b828916961f441e482e50a21007600e800100e5008e4c18715061a1f6200ec983003a0004011804f8e2a046c01fc9690fb1008e00188d7004500ae003800e80470004299800109b60b3436b401d8aee235c0008533003a0b3400540218002142200ec5770002022a00bc0ab0fb5002e1e4800a800302f400b8001004200dc1de80bf018a027c06782208017007c05f8262800300040058021019220d2005c001017a0074005828b12d2039404d80d3016219c2005c001003a0a2c04c816c800300fc09f803f0002046c01081c70016200c082893b0fcd002e01f8001002e008c08d8021038e02f400581808047048c01081c70486043400f8215004603a401588c1013a02840278100800300040338050801725a4267800a80cf0084033883480030254028803f000202f409f8013051601e403f875880f300844b4870d0d161c1c03c8834812b014401f8021012a02643ac878b00fe05bc4f880ad80321c8203fc00101da200a000c10d003e02f403f8000812b00fc04c87590afa046c0874051807e014203fc02706b602b404a831080a300540868021003e02fc321809b12fd00fe00f807f05ce00fc05980bd002603043908a4b0ee6008c0578001804e007c153800100a1030606080f913ca0a2a060c02101ca077426085c6817b006401040b3807e03fc00e80af81820a2a04cc021006e02fc0ee80b8807f008403f800501fe1c8401f805593aa0c9c401403f82c600860108099007e02bc00d80550b9e03dc0094055807e008408885cf01ee05743e3403f8006026401082e7003e02f405980cd0d8a2624370803f054e015407c80030b3a0b9440b40cd8dc6026401080d701ee00fc07486e111fa1b2a059c0bd0dc60084173801f01ca13040598023103e1b2a05ec0990042006c00b80bd0f16004c06b80f7007e03a400788fd0eb902f626d813f0133008408582e700da2d040704051817a0882010c0cd004201440234021819a03f401086e3021a007c07280bf01a6026400381830c860b943f383a113a503f601080cd022e03f408285a081fb1b8c00d878b0236200a076c1051165033603f80cd01c30c7401380e501a608c40628069062d033610b8b4101f900862e2807f0042014406680e10e8a03b408440cd800604fc0768013003622cc2ce822f07320332076c063026203e4076899f001d0086028807f017e034c01041098e0e046c02cc9690ead014600181170b39008604d8015021a007c0138643059202c402889b1021204b402c8020822f0e642a38816819b033414540a780c61a8a03fc10b00fe029c06080f91005043e40181050b35029e4b587e70762029c051407f821e042c03f875712d20064383407f822e01fc4594117851a042a087c10b051a03e2085c0ff01f603fc3718b4101f101fe242807e81ff23d426080e481f7200c060c10511fd02562e180e6802f03040724007800e0252000c017000103e60e68000816702cc00040998132000207bc7b70001035606a800081eb08cc00040ef8d56000206cc0d9000103b6105800080ff01fc00040e783160002072c2910001036e190800081af0bf400040d383960002021c043000103360698000817b02f400040cb8a6a000204fc09f0001031614e8000818711f4000401f803e000205fc2b5000102e60668000816307e400040a98a7a0002051c1fb0001026e0ac800080e32924000406989be0002031c15700010186252800080bf13c4000405188d20002025c007092d01262268000807715b4000403785b60002014c4a90001009e2b88000804700042b8835b0579007610080008023004400040198052000200ac1330001001e22b80018002001c01d8014800300640248007002a00045b284bd0145006600089750032012402582e70046009c00940198096012401b8019003a00042448007002a15dc183801500022d940854019802a15dc00c800106fe0ec433a80ca806f01240258005000e000433a80370e4217f40e3807112761c5a01bc037002a2524003404b800e012c4b587810092))) (q (q (ReplayFast.packedGroup 5 0x9e03080d48023004c0038027002200b60008ae30057260c38a40278002021c00c894915c6041c1ac80270ce2036c38480e901cd009646487208027004c0008817074a1672009c065000e0084009800707ca09043af80630da201ec4c08122804300043af8ae30d89004e003801100021d7c3648af30d89004600383e50022003c4c980148023001c4a4811a800f004c0038010803f018c1094011800215e4193885d04e1001e0038983002100761218595014a10341db802f0e5a092a008c01100272b8c000401180220034138401181a2018400c82470066082446182b90d3d00364ec8000800f14240008007001a1b8c3908579075208aa006c88b0752205c06d808c8017157c2b3804901e5001e031888b0752084a000c00d000e0044065800b0002004c01c8057008d003600380110016003406580010222057404740118022001c173800b00da000402d40118016044c003800b00020b9c03680110bfa0a140d3400d856e002e00380010016003402980cb003a004c01c82e30516032c021896900810076003800b01960034000806e801b002c003800d023600740b68802803b04fc08d89cf00390036006807f000223ac3ed400d8016001c0068043064e007c010896911a61f92010c06704e1007e193801d800a0072006c00b139e001c1218001001a029404280ea801b0004299400b80020094005802105c60a2c00f8969001a1b1200fc00100a6007c4698170804b002c010813e803b000401f400b800205ac00e800b058e014a005c01d0016001c01280010fb628e40164025802227840008072803b000400e8053050a01f200ec00b026e001c0088259003a000405d816b036602d414286c4803b00043ed8715135602d2005c00100162094032400b89b61b5a003c01d000e002c023401f82860112005c001003a001c18d800b00a60a2c2a4801300020c6c029828b0a921714142888b005a0e74063400b803a001c00f831b0002002c012831b0002069c12d805104e21f943b889ed073a059c56f402581e21c1c24a8756803f007400382b7003e04f4123800102a1007e00e8007037e000c4bd800100061d34445823f006a192a003c01d0002007c0018025000e00ac171803d10061f6c3ac872113a60e641ce87e7017e02da01ec2e3007a012c171804f03ee0132027c04b03ee007c4c4867311661c5c1cc8485016d013600f87e5017e0452025c001009e014a015c007004a00740c1804b05c600aa025c01d009600043a681f7050a01e2025c183009a00541f588b311362b7422c89930352012c15f865d06010136000813f00a5001e012801d000e0134000872100ae) (ReplayFast.packedGroup 4 0x1e24008800f801e0b8a008c00500ed003e0008005001e2b0c145400f800a01f402d80f9000a0172006c00501c5002e0028096800f026c044400580220034005800f000e00140164007877a03bc0038037019e004a007c017001e260c0408000801f00643ab800f0045005e000800b000e00dc1de80ef0032033c012848b015222cc02f80691435004e03880a88017002c008c2a3000d002e00381130016024415b80068017001c00c8011001600040098b410dc1002e2e7803b06b2028c2ca83af07ea0ffc03a800b0c55004600c8011002e0602008c011000e028c013804900d202a2013c00107fe0fd40b48b46804b00041388af30ead00662fe80068023001c2fe800f0022005e0008013902e2742008c0f5005200dc05183af07ea0ffc0ea8030800f004c003801901f5001e009800113b216940088017000d00660088326800f0044003832710661f6200bc00101f210b41384013827e004600b80110fce001c0af8001002e00443f3839f00260064012401d806e009a00bc00100220e9400b8ae10001005e0088013002e00ac003801507ca004400e89930236003a00ec5a5106614ca00bc019146d004600980110002001c0178005048600742ca80a50e4204a409c8887091a0a5c0bb821909c6005a017c0df0eb2000400c8af30e41)) (q (ReplayFast.packedGroup 3 0x2e00089d9000a0054006896900150036005800d00220b04007400b801e004c0068119124e002c00380d901de02a2009c005051601ac005c007001602b2008c007000a0074145400f906a001a005c001000e15e441a83e50b36121400380370171001e00089d9000a00440038039001e0a2a003c0050002001c4ec8014800f001c00880170016004c08c8927000a0066035828a802f001400385c50192004e0008579002e004c00b801e800f00044ec8006802f006c0084007800a001c00ac0f90515001e00880070106002a003c007002a0082005c00b0dc5001e0008579000e0054009cae10d89004600089d9000a) (q (ReplayFast.packedGroup 1 0xa2c171800d000a001c00489e101b9004e0068005139e1e2a007c0050016003c008c0390516015c171400f8002001443b8005014d0036005800500a5) (ReplayFast.packedGroup 0 0xc002859b09160002002c005003200140058011000a1e2c0098005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479497 : (runProg 6 (evenMask 217) (s2479497,get4 s2479497 0) p2479497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2479497 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4161,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1221,Z2373,(R u128 Z3310 128)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1559,Z2645,Z3866⟩,⟨(R u71 Z742 71),(R u37 Z1880 37),Z2806,Z3978⟩,⟨Z966,Z2177,(R u57 Z3011 57),Z4071⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1358,Z2414,Z3388⟩,⟨Z525,Z1592,Z2680,Z3919⟩,⟨Z780,(R u37 Z1914 37),Z2856,Z3997⟩,⟨Z1051,(R u60 Z2233 60),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),Z4092⟩⟩,⟨⟨(R u7 Z305 7),Z1425,(R u128 Z2471 128),Z3551⟩,⟨(R u74 Z575 74),(R u37 (R u1 Z1672 1) 37),Z2753,Z3938⟩,⟨Z808,(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),Z4016⟩,⟨(R u7 Z1135 7),Z2276,(R u121 Z3149 121),Z4122⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1536 94),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3726⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1765,Z2786,Z3956⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u121 Z2106 121),(R u121 Z2940 121),Z4052⟩,⟨Z1187,Z2342,(R (R Z3236 u64 64) u191 191),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1226,Z2379,(R u128 (R Z3315 u124 124) 128)⟩,⟨(R u74 Z473 74),Z1566,(R u60 Z2649 60),Z3898⟩,⟨Z754,(R u101 Z1891 101),Z2830,Z3983⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2213,(R u57 Z3015 57),Z4075⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1365 u28 28) u155 155),Z2427,Z3427⟩,⟨Z538,Z1606,(R u100 Z2689 100),Z3923⟩,⟨Z790,(R u101 Z1934 101),Z2872,Z4002⟩,⟨Z1067,(R u60 Z2242 60),(R u57 Z3111 57),Z4096⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1443 u90 90) u124 124),(R u57 Z2490 57),Z3632⟩,⟨(R u74 Z588 74),(R u101 (R u65 Z1698 65) 101),Z2764,Z3943⟩,⟨(R u82 (R u65 Z843 65) 82),(R u100 Z2049 100),(R u57 Z2925 57),Z4039⟩,⟨(R u7 Z1146 7),(R u101 Z2304 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4128⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1546 94),Z2588,Z3754⟩,⟨(R u94 Z698 94),(R u100 Z1845 100),Z2792,Z3961⟩,⟨Z935,Z2128,(R u121 Z2944 121),Z4057⟩,⟨Z1194,Z2347,Z3251,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u26 Z1242 26) 57),Z2388,Z3328⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1572,Z2660,Z3902⟩,⟨Z768,(R u101 Z1898 101),Z2837,Z3988⟩,⟨(R u82 Z997 82),Z2219,(R u121 Z3039 121),Z4084⟩⟩,⟨⟨(R u100 Z186 100),Z1381,Z2435,Z3472⟩,⟨Z553,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2706 37),Z3927⟩,⟨Z797,Z1957,(R u128 Z2887 128),Z4007⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2253,(R u57 Z3118 57),Z4114⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1470 u30 30) u157 157),(R u121 Z2525 121),Z3663⟩,⟨Z609,Z1732,Z2770,Z3947⟩,⟨(R u65 Z851 65),Z2057,(R u121 Z2932 121),Z4043⟩,⟨(R u71 Z1167 71),(R u101 Z2322 101),(R u128 Z3198 128),Z4132⟩⟩,⟨⟨(R u71 Z369 71),(R u94 (R Z1551 u90 90) 94),(R Z2615 u179 179),Z3795⟩,⟨(R u7 Z713 7),(R u100 Z1865 100),Z2796,Z3967⟩,⟨Z948,(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2980 121),Z4061⟩,⟨Z1199,Z2356,(R u128 Z3293 128),Z4151⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1277 121),Z2404,Z3382⟩,⟨Z515,Z1585,Z2674,Z3908⟩,⟨Z774,Z1905,Z2845,Z3992⟩,⟨(R u82 Z1007 82),Z2223,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z4088⟩⟩,⟨⟨Z287,Z1390,(R (R Z2459 u64 64) u176 176),Z3525⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u128 (R u94 Z1645 94) 128),(R u101 Z2729 101),Z3931⟩,⟨Z801,(R u37 (R u7 Z1974 7) 37),(R u128 Z2900 128),Z4011⟩,⟨(R u94 Z1116 94),(R u100 Z2260 100),(R u121 Z3138 121),Z4118⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1529 94),Z2542,Z3670⟩,⟨Z644,(R u100 Z1750 100),Z2780,Z3952⟩,⟨(R u82 Z897 82),(R u121 Z2093 121),(R u121 Z2936 121),Z4048⟩,⟨Z1177,Z2335,(R (R Z3232 u64 64) u191 191),Z4136⟩⟩,⟨⟨(R u1 Z398 1),Z1555,Z2641,Z3823⟩,⟨(R u7 Z722 7),(R u100 Z1869 100),Z2800,Z3973⟩,⟨Z956,(R u74 Z2161 74),(R u60 (R u57 Z3001 57) 60),Z4066⟩,⟨Z1212,Z2366,(R u128 Z3300 128),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4163,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1223,Z2374,(R u128 (R Z3311 u124 124) 128)⟩,⟨(R u65 Z427 65),Z1560,Z2646,Z3868⟩,⟨(R u71 Z748 71),(R u37 (R Z1888 u5 5) 37),Z2811,Z3979⟩,⟨Z970,(R Z2191 u171 171),(R u57 Z3012 57),Z4072⟩⟩,⟨⟨Z141,(R (R Z1362 u28 28) u155 155),Z2415,Z3390⟩,⟨Z526,Z1597,(R u100 Z2683 100),Z3920⟩,⟨Z785,(R u37 Z1915 37),Z2858,Z3998⟩,⟨Z1054,(R u60 Z2235 60),Z3105,Z4093⟩⟩,⟨⟨(R u7 Z306 7),Z1426,(R u128 Z2475 128),Z3610⟩,⟨(R u74 Z576 74),(R u37 (R u1 Z1677 1) 37),Z2755,Z3939⟩,⟨Z811,Z2011,(R u57 Z2922 57),Z4034⟩,⟨(R u7 Z1137 7),(R u37 Z2278 37),(R u121 Z3150 121),Z4123⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1540 94),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3727⟩,⟨(R u94 (R u74 Z684 74) 94),(R Z1787 u36 36),Z2788,Z3958⟩,⟨Z917,(R u121 Z2109 121),(R u121 Z2941 121),Z4054⟩,⟨Z1189,Z2343,(R u128 Z3245 128),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1227,Z2380,(R u128 (R Z3316 u124 124) 128)⟩,⟨(R u74 Z479 74),Z1568,(R u60 Z2652 60),Z3899⟩,⟨Z758,(R u101 Z1892 101),Z2832,Z3984⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2214,(R u121 Z3036 121),Z4077⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1366 u28 28) u155 155),Z2430,Z3443⟩,⟨Z540,Z1614,(R u100 Z2692 100),Z3924⟩,⟨Z791,(R u101 Z1936 101),(R (R Z2880 u64 64) u184 184),Z4003⟩,⟨(R Z1072 u69 69),(R Z2245 u36 36),(R u57 Z3112 57),Z4099⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1446 u90 90) u124 124),(R u121 Z2516 121),Z3641⟩,⟨Z597,(R u101 (R u65 Z1703 65) 101),Z2766,Z3944⟩,⟨(R u82 (R u65 Z845 65) 82),(R u100 Z2054 100),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4040⟩,⟨(R u7 Z1148 7),(R u101 Z2307 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4129⟩⟩,⟨⟨(R u71 Z361 71),(R u94 (R Z1547 u90 90) 94),Z2594,Z3755⟩,⟨Z705,(R u100 Z1848 100),Z2793,Z3963⟩,⟨Z940,(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z2945 121),Z4058⟩,⟨Z1195,Z2348,Z3253,Z4147⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1248 57),Z2392,Z3351⟩,⟨Z493,Z1579,(R u60 Z2662 60),Z3905⟩,⟨Z770,(R u101 Z1899 101),Z2839,Z3989⟩,⟨(R u82 Z998 82),Z2220,(R u121 Z3040 121),Z4085⟩⟩,⟨⟨(R u100 Z187 100),Z1384,Z2436,Z3501⟩,⟨Z555,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2708 37),Z3928⟩,⟨Z798,(R u37 (R u7 Z1962 7) 37),(R u128 Z2893 128),Z4008⟩,⟨(R u82 Z1103 82),(R u100 Z2254 100),(R u121 Z3132 121),Z4115⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1472 u30 30) u157 157),(R u121 Z2529 121),Z3665⟩,⟨(R Z621 u5 5),(R Z1734 u36 36),Z2771,Z3949⟩,⟨(R u65 Z853 65),Z2061,(R u121 Z2933 121),Z4044⟩,⟨(R u71 Z1172 71),Z2325,(R u128 (R u94 Z3199 94) 128),Z4133⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R Z1552 u90 90) 94),(R Z2618 u179 179),Z3810⟩,⟨(R u7 Z714 7),(R u100 Z1866 100),Z2797,Z3970⟩,⟨Z950,(R u74 Z2150 74),(R (R Z2998 u90 90) u124 124),Z4063⟩,⟨Z1200,Z2359,(R u128 Z3294 128),Z4152⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1279 121),Z2408,Z3384⟩,⟨Z519,Z1586,(R u100 Z2676 100),Z3910⟩,⟨Z775,(R u37 Z1910 37),Z2850,Z3993⟩,⟨(R u82 Z1009 82),Z2224,(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4089⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1391,(R (R Z2460 u64 64) u176 176),Z3545⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u128 (R u94 Z1647 94) 128),(R u101 Z2740 101),Z3932⟩,⟨Z802,(R u101 (R u71 Z1988 71) 101),Z2908,Z4012⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2262,(R u121 Z3142 121),Z4119⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1530 94),Z2553,Z3689⟩,⟨(R Z647 u69 69),(R u100 Z1752 100),Z2781,Z3953⟩,⟨(R u82 Z903 82),(R u121 Z2096 121),(R u121 Z2937 121),Z4049⟩,⟨Z1182,Z2339,(R (R Z3233 u64 64) u191 191),Z4138⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1556,Z2642,Z3824⟩,⟨(R u71 Z736 71),(R u100 Z1870 100),Z2802,Z3974⟩,⟨Z958,(R u74 Z2163 74),(R u60 (R u57 Z3002 57) 60),Z4068⟩,⟨Z1213,Z2367,(R u128 Z3304 128),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,Z2376,(R u128 (R Z3312 u124 124) 128)⟩,⟨(R u74 Z467 74),Z1562,Z2647,Z3895⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),Z2824,Z3980⟩,⟨Z977,(R Z2193 u171 171),(R u57 Z3013 57),Z4073⟩⟩,⟨⟨Z155,(R (R Z1363 u28 28) u155 155),Z2418,Z3424⟩,⟨Z529,Z1598,(R u100 Z2685 100),Z3921⟩,⟨Z787,(R u101 Z1932 101),Z2859,Z4000⟩,⟨Z1058,Z2236,(R u57 Z3106 57),Z4094⟩⟩,⟨⟨(R u7 Z315 7),Z1428,Z2483,Z3612⟩,⟨Z578,(R u37 (R u1 Z1678 1) 37),Z2758,Z3940⟩,⟨(R u1 Z823 1),(R Z2033 u36 36),(R u57 Z2923 57),Z4035⟩,⟨(R u7 Z1139 7),(R u37 Z2285 37),Z3158,Z4124⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1541 94),(R u82 Z2577 82),Z3746⟩,⟨(R u94 Z688 94),(R u100 Z1799 100),Z2790,Z3959⟩,⟨Z922,Z2117,(R u121 Z2942 121),Z4055⟩,⟨Z1191,Z2345,(R u128 Z3246 128),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1229,Z2381,Z3318⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1569,(R u60 Z2656 60),Z3900⟩,⟨Z761,(R u101 Z1895 101),Z2833,Z3985⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2217,(R u121 Z3037 121),Z4078⟩⟩,⟨⟨Z184,Z1374,Z2432,Z3449⟩,⟨Z546,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2700,Z3925⟩,⟨Z795,(R u101 Z1937 101),(R (R Z2883 u64 64) u184 184),Z4004⟩,⟨Z1076,Z2250,(R u57 Z3116 57),Z4100⟩⟩,⟨⟨(R u71 Z320 71),Z1447,(R u121 Z2519 121),Z3651⟩,⟨Z599,(R u101 (R u65 Z1704 65) 101),Z2767,Z3945⟩,⟨(R u82 (R u65 Z847 65) 82),(R u100 Z2055 100),(R u121 Z2930 121),Z4041⟩,⟨(R u7 Z1149 7),(R u101 Z2316 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4130⟩⟩,⟨⟨(R u71 Z365 71),(R u94 (R Z1548 u90 90) 94),Z2595,Z3756⟩,⟨(R u7 Z707 7),(R u100 Z1855 100),Z2794,Z3964⟩,⟨Z945,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2977 121),Z4059⟩,⟨Z1196,Z2349,Z3263,Z4148⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1274 121),Z2394,Z3353⟩,⟨Z503,Z1580,(R u60 Z2665 60),Z3906⟩,⟨Z771,(R u101 Z1901 101),Z2841,Z3990⟩,⟨(R u82 Z999 82),Z2221,(R u121 Z3041 121),Z4086⟩⟩,⟨⟨(R Z188 u66 66),Z1388,Z2448,Z3505⟩,⟨Z564,(R u94 Z1634 94),(R u37 Z2710 37),Z3929⟩,⟨Z799,(R u37 (R u7 Z1971 7) 37),(R u128 Z2894 128),Z4009⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2256,(R u121 Z3136 121),Z4116⟩⟩,⟨⟨(R u71 Z328 71),Z1499,(R u121 Z2532 121),Z3666⟩,⟨Z628,(R Z1735 u36 36),Z2773,Z3950⟩,⟨(R u82 Z891 82),(R u57 Z2067 57),(R u121 Z2934 121),Z4045⟩,⟨(R u71 Z1174 71),Z2329,(R u128 (R u94 Z3200 94) 128),Z4134⟩⟩,⟨⟨Z386,Z1553,(R Z2620 u179 179),Z3816⟩,⟨(R u7 Z716 7),(R u100 Z1867 100),Z2798,Z3971⟩,⟨Z952,(R u74 Z2152 74),Z2999,Z4064⟩,⟨Z1202,Z2361,(R u128 Z3298 128),Z4153⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1280 121),Z2409,Z3385⟩,⟨Z522,Z1590,Z2677,Z3913⟩,⟨Z777,(R u37 Z1911 37),Z2853,Z3994⟩,⟨Z1021,(R u60 Z2226 60),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z4090⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1392,Z2463,Z3546⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1659,(R u101 Z2742 101),Z3935⟩,⟨Z803,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),Z4013⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u100 Z2264 100),(R u121 Z3143 121),Z4120⟩⟩,⟨⟨Z334,(R u94 Z1534 94),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3701⟩,⟨Z652,Z1755,Z2783,Z3954⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u121 Z2100 121),(R u121 Z2938 121),Z4050⟩,⟨Z1183,Z2340,(R (R Z3234 u64 64) u191 191),Z4139⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1557,Z2643,Z3825⟩,⟨(R u71 Z739 71),(R u37 Z1873 37),Z2803,Z3975⟩,⟨Z961,Z2164,(R u60 (R u57 Z3003 57) 60),Z4069⟩,⟨Z1215,Z2368,(R u128 Z3305 128),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1225,Z2378,(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u74 Z470 74),Z1563,Z2648,Z3896⟩,⟨(R u71 Z751 71),(R u101 Z1890 101),Z2829,Z3982⟩,⟨Z989,Z2209,(R u57 Z3014 57),Z4074⟩⟩,⟨⟨Z158,(R (R Z1364 u28 28) u155 155),Z2420,Z3425⟩,⟨Z535,Z1603,Z2686,Z3922⟩,⟨Z788,(R u101 Z1933 101),Z2866,Z4001⟩,⟨Z1064,(R u60 Z2239 60),(R u57 Z3110 57),Z4095⟩⟩,⟨⟨(R u7 Z316 7),Z1437,Z2488,Z3613⟩,⟨(R u74 Z583 74),(R u101 (R u65 Z1692 65) 101),Z2762,Z3941⟩,⟨(R u82 (R u65 Z840 65) 82),(R u100 Z2048 100),(R u57 Z2924 57),Z4037⟩,⟨(R u7 Z1145 7),(R u37 Z2291 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4125⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1542 94),(R u82 Z2586 82),Z3752⟩,⟨(R u94 (R u74 Z697 74) 94),Z1817,Z2791,Z3960⟩,⟨Z926,Z2118,(R u121 Z2943 121),Z4056⟩,⟨Z1193,Z2346,(R u128 Z3247 128),Z4145⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u57 (R u26 Z1239 26) 57),Z2382,Z3324⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1571,(R u60 Z2658 60),Z3901⟩,⟨Z764,(R u101 Z1896 101),Z2834,Z3986⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2218,(R u121 Z3038 121),Z4083⟩⟩,⟨⟨(R u100 Z185 100),Z1375,Z2434,Z3469⟩,⟨Z551,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2703 37),Z3926⟩,⟨Z796,(R u101 Z1939 101),(R (R Z2884 u64 64) u184 184),Z4006⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R u100 Z2251 100),(R u57 Z3117 57),Z4102⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1469 u30 30) u157 157),(R u121 Z2523 121),Z3661⟩,⟨Z602,Z1712,Z2768,Z3946⟩,⟨(R u65 Z849 65),(R u100 Z2056 100),(R u121 Z2931 121),Z4042⟩,⟨(R u71 Z1165 71),(R u101 Z2320 101),(R u128 (R u94 Z3188 94) 128),Z4131⟩⟩,⟨⟨(R u71 Z367 71),(R u94 (R Z1549 u90 90) 94),Z2601,Z3757⟩,⟨(R u7 Z710 7),(R u100 Z1856 100),Z2795,Z3965⟩,⟨Z947,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2978 121),Z4060⟩,⟨Z1197,Z2351,(R u128 Z3292 128),Z4149⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1276 121),Z2401,Z3380⟩,⟨Z512,Z1584,(R Z2670 u36 36),Z3907⟩,⟨Z772,(R u101 (R Z1904 u69 69) 101),Z2843,Z3991⟩,⟨(R u82 Z1000 82),Z2222,(R u60 Z3060 60),Z4087⟩⟩,⟨⟨(R Z270 u5 5),Z1389,(R (R Z2458 u64 64) u176 176),Z3506⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u128 (R u94 Z1636 94) 128),(R u37 Z2716 37),Z3930⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),(R u128 Z2896 128),Z4010⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u100 Z2258 100),(R u121 Z3137 121),Z4117⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1528 94),Z2541,Z3668⟩,⟨Z635,(R u100 Z1749 100),Z2776,Z3951⟩,⟨(R u82 Z894 82),Z2086,(R u121 Z2935 121),Z4046⟩,⟨(R u71 Z1175 71),Z2332,Z3211,Z4135⟩⟩,⟨⟨Z387,Z1554,Z2639,Z3820⟩,⟨(R u7 Z720 7),(R u100 Z1868 100),Z2799,Z3972⟩,⟨Z954,(R u74 Z2156 74),(R u60 (R u57 Z3000 57) 60),Z4065⟩,⟨Z1205,Z2362,(R u128 Z3299 128),Z4154⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1341,Z2412,Z3386⟩,⟨Z523,Z1591,(R u100 Z2679 100),Z3914⟩,⟨Z778,(R u37 Z1913 37),Z2855,Z3995⟩,⟨(R Z1046 u5 5),(R u60 Z2229 60),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z4091⟩⟩,⟨⟨(R u7 Z304 7),Z1393,(R u128 Z2469 128),Z3548⟩,⟨(R u74 Z574 74),(R u37 (R u1 Z1666 1) 37),Z2748,Z3936⟩,⟨Z805,(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57),Z4015⟩,⟨(R u7 Z1132 7),(R u100 Z2267 100),(R u121 Z3144 121),Z4121⟩⟩,⟨⟨(R u7 Z336 7),(R u94 Z1535 94),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3725⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R Z1763 u66 66),Z2784,Z3955⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u121 Z2102 121),(R u121 Z2939 121),Z4051⟩,⟨Z1184,Z2341,(R (R Z3235 u64 64) u191 191),Z4140⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1558,Z2644,Z3854⟩,⟨(R u71 Z740 71),(R u37 Z1879 37),Z2804,Z3976⟩,⟨Z964,Z2170,(R u57 Z3010 57),Z4070⟩,⟨Z1220,Z2372,(R u128 Z3306 128),Z4160⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479497 ok2479497)
