import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471449 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 69823216705591) (lf 128108608659625)) (node (node (lf 1187857) (lf 1695900) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 4899528713) (lf 130857723298000)) (node (node (lf 2214797321) (lf 12482838586) (lf 2214797321) (lf 2214797321)) (lf 7084346957107568115856) (lf 1108003719927611542) (lf 14020088513050138345532)) (node (node (lf 35736342700049) (lf 139653278580836) (lf 35736342700049) (lf 35736342700049)) (lf 864792845495992472) (lf 1843297) (lf 3457325))) (node (node (node (lf 11074084997) (lf 12080021511) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 105015911309471) (lf 16040943787)) (node (node (lf 1812111379) (lf 13892911144) (lf 1812111379) (lf 1812111379)) (lf 8707655931444491223180) (lf 1053962173398220994) (lf 2023603)) (node (node (lf 32437673615379) (lf 125357211287616) (lf 32437673615379) (lf 32437673615379)) (lf 12550824083) (lf 14967087323) (lf 140203773386943)) (node (lf 123705863905425) (lf 9224218816401005428890) (lf 15772459235) (lf 3440955))) (node (node (node (lf 1122313) (lf 15301927012) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 106115691421881) (lf 139104127639725)) (node (node (lf 12147925139) (lf 123156845821996) (lf 12147925139) (lf 12147925139)) (lf 16040468655) (lf 778319) (lf 7986798679)) (node (node (lf 121506572230805) (lf 16913031292) (lf 121506572230805) (lf 121506572230805)) (lf 1499191) (lf 123709890977949) (lf 8657838145)) (node (lf 8338730055520019054755) (lf 139101174472891) (lf 1062977070778040516) (lf 3277145))) (node (node (node (lf 918828891648401540) (lf 13892780056) (lf 918828891648401540) (lf 918828891648401540)) (lf 1400875) (lf 1728707) (lf 17114718443)) (node (node (lf 100615582834835) (lf 139650057355316) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 14430134419) (lf 8389615675)) (node (node (lf 2080595991) (lf 15302516836) (lf 2080595991) (lf 2080595991)) (lf 9076653869361651925158) (lf 69825498701915) (lf 3244303)) (node (lf 125905692565667) (lf 139100905906333) (lf 8781695141208057757862) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 69823216672799) (lf 1925227)) (node (node (lf 9731940489) (lf 15436316774) (lf 9731940489) (lf 9731940489)) (lf 59926672416805) (lf 876623) (lf 130857454665904)) (node (node (lf 88520954929289) (lf 123157785346106) (lf 88520954929289) (lf 88520954929289)) (lf 3557187619) (lf 794711) (lf 139105000063196)) (node (lf 106113677910173) (lf 94905178124558541550665770) (lf 106390194929471084095471648) (lf 3391797))) (node (node (node (lf 13221601413) (lf 12483354682) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 140200551833775) (lf 68726792478821)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 14027432133) (lf 1859795)) (node (node (lf 102814874558611) (lf 589891) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674136125460) (lf 14967070931) (lf 1148555359906676926)) (node (lf 8265006124671624773776) (lf 35738222026797) (lf 15772442787) (lf 3375425))) (node (node (node (lf 92919001325701) (lf 17046757502) (lf 92919001325701) (lf 92919001325701)) (lf 128105521160359) (lf 7121298999747529801888) (lf 16980484301)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 12819226791) (lf 1827023) (lf 17114783959)) (node (node (lf 103914654638229) (lf 1695816) (lf 103914654638229) (lf 103914654638229)) (lf 11437512784544503578646) (lf 15101305037) (lf 3260675)) (node (lf 55528894275619) (lf 103916399599773) (lf 1062977070777794724) (lf 3318163))) (node (node (node (lf 647215) (lf 126454038577176) (lf 647215) (lf 647215)) (lf 10994736874783114616866) (lf 55530236715013) (lf 17114718383)) (node (node (lf 118209782161559) (lf 13087719478) (lf 118209782161559) (lf 118209782161559)) (lf 11879702697) (lf 14765670548) (lf 16980599003)) (node (node (lf 10805829783) (lf 17046683727) (lf 10805829783) (lf 10805829783)) (lf 9076653868811560468630) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 125905692598437) (lf 9298010295745849426076) (lf 1908841) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 100616656707747) (lf 106115691405471) (lf 8255299691)) (node (node (lf 11879456905) (lf 98967321215016) (lf 11879456905) (lf 11879456905)) (lf 130304007577771) (lf 1679555) (lf 974899)) (node (node (lf 101715094446217) (lf 139650460008506) (lf 101715094446217) (lf 101715094446217)) (lf 12282405043) (lf 794649) (lf 139104060407996)) (node (lf 123708011454623) (lf 105015911211163) (lf 123709958095008) (lf 3522869))) (node (node (node (lf 73735) (lf 1105992) (lf 73735) (lf 73735)) (lf 10920688686960707141640) (lf 9371810785588483047582) (lf 59930162339885)) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 14832738501) (lf 2023543)) (node (node (lf 837756402579759250) (lf 14362001475) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447589) (lf 16846119067) (lf 70927023841377)) (node (lf 11208532131) (lf 68723570860077) (lf 13134568226422340206628) (lf 3547567))) (node (node (node (lf 86321394720901) (lf 98966247473176) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160357) (lf 869299194036617376) (lf 139104127590573)) (node (node (lf 10537312389) (lf 13087703092) (lf 10537312389) (lf 10537312389)) (lf 1450033) (lf 14027432081) (lf 16577650871)) (node (node (lf 8117288054694580748428) (lf 15435874376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107957927) (lf 123709890863261) (lf 3350935)) (node (lf 55528894308389) (lf 106115557138589) (lf 108203214782563847118798886) (lf 3391845))) (node (node (node (lf 1433745) (lf 11544002604) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 1026932878448541828) (lf 9372022478413690945710)) (node (node (lf 6715326495144419672198) (lf 117659958689846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879686313) (lf 1761367) (lf 17114816699)) (node (node (lf 12819095707) (lf 126458199326806) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 140202833862871) (lf 3227943)) (node (lf 99517413499013) (lf 69823350956091) (lf 7047274569) (lf 3391859)))) (node (node (node (node (lf 2483200005) (lf 1278087) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 140200686117047) (lf 16846266603)) (node (node (lf 14027202705) (lf 11274838056) (lf 14027202705) (lf 14027202705)) (lf 130304812884139) (lf 1925327) (lf 13651140118577370775602)) (node (node (lf 828746454143238280) (lf 12885549120) (lf 828746454143238280) (lf 828746454143238280)) (lf 12550856883) (lf 6376104027) (lf 115457138711704186634616894)) (node (lf 106113677893777) (lf 7010609527555859234970) (lf 1859683) (lf 3473719))) (node (node (node (lf 1122439) (lf 14362402902) (lf 1122439) (lf 1122439)) (lf 10920940892388331913224) (lf 11806208975238779502624) (lf 16980484331)) (node (node (lf 99516071190675) (lf 11543314476) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 14832738445) (lf 974903)) (node (node (lf 88521223397525) (lf 15301640259) (lf 88521223397525) (lf 88521223397525)) (lf 846777897163571348) (lf 68725987057741) (lf 70927023611969)) (node (lf 11476983971) (lf 68723570810925) (lf 128108474425541) (lf 3244363))) (node (node (node (lf 112711552868493) (lf 10201096216) (lf 112711552868493) (lf 112711552868493)) (lf 8560081976655523119240) (lf 680003) (lf 1957999)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 26941055115281) (lf 1761491) (lf 2056315)) (node (node (lf 8117414157133615890572) (lf 14362992726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015642841239) (lf 16980353181) (lf 3547567)) (node (lf 95119098552483) (lf 139101174472861) (lf 128108608413863) (lf 3359079))) (node (node (node (lf 1433759) (lf 1278019) (lf 1433759) (lf 1433759)) (lf 837765199746654370) (lf 963883583311200390) (lf 16040927409)) (node (node (lf 1677910037) (lf 138550679928886) (lf 1677910037) (lf 1677910037)) (lf 106114751733905) (lf 5839052823) (lf 2072701)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 140202699579551) (lf 3424553)) (node (lf 6641602578041397330052) (lf 69823350956079) (lf 7047258153) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 8412526040113757855876) (lf 69823216705583) (lf 15638257833)) (node (node (lf 2214731785) (lf 14362574934) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 4899512329) (lf 130857723297968)) (node (node (lf 88520954929301) (lf 12482895930) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 1108007568553853078) (lf 14020102025498287898684)) (node (node (lf 53330676293649) (lf 139653412798566) (lf 53330676293649) (lf 53330676293649)) (lf 833265998702641304) (lf 6510338141) (lf 3178801))) (node (node (node (lf 13221568645) (lf 12080701492) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 140200551866551) (lf 15772442795)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486540) (lf 1679437) (lf 2056419)) (node (node (lf 1270064574955216914) (lf 126456722931776) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 6863008549520194945170) (lf 14832853203) (lf 1148555360443678942)) (node (lf 123708011454617) (lf 9224227823600260169882) (lf 15369789603) (lf 3522875))) (node (node (node (lf 79791760533807327459983364) (lf 15436144742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121824393) (lf 106115691421873) (lf 16980484325)) (node (node (lf 86321931657349) (lf 125355869110316) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 909391) (lf 7986798647)) (node (node (lf 121506572230797) (lf 17046683715) (lf 121506572230797) (lf 121506572230797)) (lf 34638307680295) (lf 16980353243) (lf 3162371)) (node (lf 1351717) (lf 103916399665325) (lf 1062977070778040484) (lf 3277149))) (node (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438747504683) (lf 1859779) (lf 16040943791)) (node (node (lf 118207768879251) (lf 102266795671606) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 14698569875) (lf 8523833403)) (node (node (lf 6375596059) (lf 15436734566) (lf 6375596059) (lf 6375596059)) (lf 9076653869361651925142) (lf 69825498701911) (lf 3260687)) (node (lf 125906229436579) (lf 7084401006900703232156) (lf 9076843046387410583718) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 96114251527134608856825886) (lf 7449976939)) (node (node (lf 10805715085) (lf 16912711804) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651620) (lf 876635) (lf 129757943038128)) (node (node (lf 101715631349911) (lf 125356808634426) (lf 101715631349911) (lf 101715631349911)) (lf 3557187603) (lf 712777) (lf 139105000063164)) (node (lf 123705863954589) (lf 94905178124558541550665754) (lf 123710025212113) (lf 3424565))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (lf 57727112241189) (lf 140200551833759) (lf 68726792478765)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 14832771277) (lf 1859763)) (node (node (lf 120409073885339) (lf 1597512) (lf 120409073885339) (lf 120409073885339)) (lf 1387137825643986964) (lf 16846151899) (lf 1148553160883421374)) (node (lf 8265006124671624741008) (lf 68723839311931) (lf 1876069) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 10470227992) (lf 92919001391241) (lf 92919001391241)) (lf 101716705222821) (lf 869299194305118384) (lf 16980484269)) (node (node (lf 10268876933) (lf 102266661453876) (lf 10268876933) (lf 10268876933)) (lf 16040452263) (lf 1958095) (lf 17114783927)) (node (node (lf 121508719763613) (lf 14362001480) (lf 121508719763613) (lf 121508719763613)) (lf 11437512780695877238806) (lf 16980386013) (lf 3285391)) (node (lf 29140078370853) (lf 139100906021037) (lf 1892455) (lf 3490145))) (node (node (node (lf 9961593105864873607174) (lf 138548666662936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082665643) (lf 15369609413) (lf 140203773485287)) (node (node (lf 100615985488019) (lf 12214403126) (lf 100615985488019) (lf 100615985488019)) (lf 12953460911) (lf 14094467220) (lf 16980598971)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 123710025195735) (lf 3277083)) (node (lf 99517145063557) (lf 1564735) (lf 7047274597) (lf 3309935)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 127004935774371) (lf 140200686117051) (lf 7449960491)) (node (node (lf 14026940553) (lf 100066832859176) (lf 14026940553) (lf 14026940553)) (lf 103915460059301) (lf 1794253) (lf 1007715)) (node (node (lf 6789122479188201341064) (lf 12885450816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550840499) (lf 598041) (lf 2089087)) (node (lf 88521223381137) (lf 138001528610971) (lf 1013431976714698912) (lf 3359031))) (node (node (node (lf 188423) (lf 1105999) (lf 188423) (lf 188423)) (lf 10920940892388331929636) (lf 9371806279240076607646) (lf 68726792233005)) (node (node (lf 29138736029701) (lf 102266124582956) (lf 29138736029701) (lf 29138736029701)) (lf 7449468971) (lf 15906480325) (lf 1040503)) (node (node (lf 981871590655615122) (lf 14362894422) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916265447573) (lf 9224371956933029675162) (lf 70927023841345)) (node (lf 11476967587) (lf 35738221977645) (lf 13134550210374361710628) (lf 3227975))) (node (node (node (lf 95117487743109) (lf 100065759117336) (lf 95117487743109) (lf 95117487743109)) (lf 128104447385737) (lf 869298094524989600) (lf 130307497500845)) (node (node (lf 12147990677) (lf 12080185396) (lf 12147990677) (lf 12147990677)) (lf 26941189365801) (lf 15101206673) (lf 1056887)) (node (node (lf 8117414157133615939732) (lf 16912449608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015777091751) (lf 139103322218653) (lf 3416479)) (node (lf 29140078338053) (lf 139101174472885) (lf 108203214755541699262988326) (lf 3424613))) (node (node (node (lf 1695889) (lf 12215091254) (lf 1695889) (lf 1695889)) (lf 102816082649251) (lf 1630279) (lf 16040960209)) (node (node (lf 7895918115861830975622) (lf 123157516910646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766673) (lf 5839151175) (lf 16846250171)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 106115288719513) (lf 123710025162911) (lf 3309863)) (node (lf 125906229502117) (lf 35738356211759) (lf 7047274537) (lf 3424627)))) (node (node (node (node (lf 4630683653) (lf 11274616839) (lf 4630683653) (lf 4630683653)) (lf 127005338427555) (lf 140200686117039) (lf 15906726059)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739076749) (lf 1794243) (lf 2056439)) (node (node (lf 828750302635278472) (lf 13893107776) (lf 828750302635278472) (lf 828750302635278472)) (lf 12282388643) (lf 6241869851) (lf 115457101795695841518534718)) (node (lf 123705863938193) (lf 9224227824150620029098) (lf 6913040483) (lf 3522871))) (node (node (node (lf 1237127) (lf 15033171975) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 11806492703664705601584) (lf 15906726061)) (node (node (lf 10268876947) (lf 11543371820) (lf 10268876947) (lf 10268876947)) (lf 11879702699) (lf 15906480269) (lf 8523800679)) (node (node (lf 88521223397517) (lf 15302418532) (lf 88521223397517) (lf 88521223397517)) (lf 828761849185206420) (lf 1567305453124927564) (lf 8658067553)) (node (lf 12013854883) (lf 106115557187765) (lf 125909316706469) (lf 3260747))) (node (node (node (lf 95118293049477) (lf 13087473688) (lf 95118293049477) (lf 95118293049477)) (lf 8560118005452542083208) (lf 811075) (lf 13503516619794991923246)) (node (node (lf 30238650343447) (lf 123157382692916) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 1794259) (lf 8523849851)) (node (node (lf 2214846491) (lf 15033172047) (lf 2214846491) (lf 2214846491)) (lf 100617327796375) (lf 139103053652125) (lf 3227913)) (node (lf 99517145063587) (lf 103915996946589) (lf 131407143297191) (lf 3408231))) (node (node (node (lf 1695903) (lf 1597596) (lf 1695903) (lf 1695903)) (lf 1053937981860438178) (lf 1035941177349128326) (lf 16040730801)) (node (node (lf 2214797335) (lf 139650191573046) (lf 2214797335) (lf 2214797335)) (lf 12953460905) (lf 1108007568553951430) (lf 70926889492541)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 8265145767599913156766) (lf 3457321)) (node (lf 8412526040113757855906) (lf 69823350956063) (lf 57731139051561) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 69823216705567) (lf 15638241449)) (node (node (lf 3288473609) (lf 15033663584) (lf 3288473609) (lf 3288473609)) (lf 59926672416811) (lf 647245) (lf 1071986469257216176)) (node (node (lf 84122774184073) (lf 13893058618) (lf 84122774184073) (lf 84122774184073)) (lf 3691421747) (lf 9076798001593970114710) (lf 139105067180221)) (node (node (lf 10625756950164884619280) (lf 139654889193596) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 864792845361676440) (lf 6510338081) (lf 3309873))) (node (node (node (lf 10000375941) (lf 12214255623) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 140200551866543) (lf 9224444023324234498218)) (node (node (lf 5570224147) (lf 123156577386536) (lf 5570224147) (lf 5570224147)) (lf 8707709974640019669132) (lf 6241755205) (lf 2056403)) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 16846135515) (lf 1148555360443678910)) (node (lf 123708011454609) (lf 1548349) (lf 15772475619) (lf 3277119))) (node (node (node (lf 84122371432581) (lf 16912539772) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 106115691389105) (lf 15906676941)) (node (node (lf 99516339658901) (lf 138550008840236) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 1712335) (lf 7986667575)) (node (node (lf 121508719730843) (lf 17047249022) (lf 121508719730843) (lf 121508719730843)) (lf 11437260579116744491030) (lf 14832853149) (lf 3227907)) (node (lf 29139809902627) (lf 103916399665309) (lf 1044961022799544484) (lf 3211615))) (node (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (lf 32438613270563) (lf 1613893) (lf 17114718439)) (node (node (lf 100615985504407) (lf 105565330604086) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 14832672917) (lf 17114833147)) (node (node (lf 4228112407) (lf 16912449615) (lf 4228112407) (lf 4228112407)) (lf 9076626847213796245654) (lf 69825364451415) (lf 3293455)) (node (lf 99517413531813) (lf 9298023808194401697964) (lf 9076870068535266164902) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 106115691405495) (lf 7315742763)) (node (node (lf 14026940557) (lf 17046929534) (lf 14026940557) (lf 14026940557)) (lf 97318390292645) (lf 12175328519692063703106) (lf 1007735)) (node (node (lf 88520954912905) (lf 126456320278586) (lf 88520954912905) (lf 88520954912905)) (lf 3959873587) (lf 712729) (lf 139104999932092)) (node (lf 106113677910169) (lf 105016045559979) (lf 123710025212065) (lf 3473717))) (node (node (node (lf 13221666949) (lf 1597575) (lf 13221666949) (lf 13221666949)) (lf 57727649128487) (lf 7084410014100092207262) (lf 68726792429645)) (node (node (lf 12013723795) (lf 139649252048936) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 15906513101) (lf 1728691)) (node (node (lf 120407194820755) (lf 1597519) (lf 120407194820755) (lf 120407194820755)) (lf 11363464594523139899412) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 2617548835) (lf 33539064504365) (lf 59930430971941) (lf 3440961))) (node (node (node (lf 684626317392527492) (lf 92369177608216) (lf 684626317392527492) (lf 684626317392527492)) (lf 97318121808009) (lf 869299194305118368) (lf 15906480301)) (node (node (lf 12147957909) (lf 105565196386356) (lf 12147957909) (lf 12147957909)) (lf 16040583343) (lf 1712209) (lf 16577781975)) (node (node (lf 121506572181645) (lf 15033172040) (lf 121506572181645) (lf 121506572181645)) (lf 11437512784544503480342) (lf 15101304989) (lf 3293443)) (node (lf 55528357437477) (lf 139100906021021) (lf 61029942616103) (lf 3514795))) (node (node (node (lf 1187975) (lf 139648178307096) (lf 1187975) (lf 1187975)) (lf 102815948431523) (lf 13758931077) (lf 140203773485231)) (node (node (lf 118209782145171) (lf 12214460470) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 120960373522580) (lf 17114816747)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 140202833862875) (lf 3326235)) (node (lf 125906229469349) (lf 35738356244535) (lf 57731273498697) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 106115691372719) (lf 16040960235)) (node (node (lf 11879587985) (lf 102265856147496) (lf 11879587985) (lf 11879587985)) (lf 95119232770189) (lf 1925325) (lf 1007667)) (node (node (lf 720660063086346376) (lf 13087801408) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170915) (lf 1549291054145536024) (lf 115457138711704186634747998)) (node (lf 106113677893785) (lf 102816351084699) (lf 123709957996704) (lf 3408183))) (node (node (node (lf 319495) (lf 1695879) (lf 319495) (lf 319495)) (lf 10920940888539839889416) (lf 1581121) (lf 13429720636300764741676)) (node (node (lf 1243006692703223812) (lf 105564659515436) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 4228243495) (lf 13758931085) (lf 974951)) (node (node (lf 981886983952629915) (lf 15033172035) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996881045) (lf 1810525) (lf 8658083937)) (node (lf 12013838499) (lf 68723839311925) (lf 13134568224772871192612) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 565315) (lf 139104127393965)) (node (node (lf 12147925125) (lf 12080242740) (lf 12147925125) (lf 12147925125)) (lf 35737416622125) (lf 1008921229322190992) (lf 1056873)) (node (node (lf 8117414157133615939724) (lf 17046683720) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015777091735) (lf 16980353229) (lf 3449251)) (node (lf 55528894341157) (lf 106115557073053) (lf 108203214782563847118569510) (lf 3457381))) (node (node (node (lf 1302663) (lf 12483526714) (lf 1302663) (lf 1302663)) (lf 129204361715875) (lf 56630687899719) (lf 16040960177)) (node (node (lf 7896026205551422750854) (lf 125356540198966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953460909) (lf 5839151127) (lf 16846119099)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 101717107875993) (lf 140202833862815) (lf 3375401)) (node (lf 125905692565637) (lf 35738356211743) (lf 57731273269289) (lf 3252619)))) (node (node (node (node (lf 4630814725) (lf 11275395112) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 140200686117023) (lf 16040943843)) (node (node (lf 1204243) (lf 11274879016) (lf 1204243) (lf 1204243)) (lf 6936768500368374268044) (lf 1925315) (lf 2023651)) (node (node (lf 828750302635262088) (lf 117660629778496) (lf 828750302635262088) (lf 828750302635262088)) (lf 12282388627) (lf 6376087579) (lf 140204578824415)) (node (lf 123708011454621) (lf 9224227824150620029082) (lf 6913024035) (lf 3359035))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 11806492703664705601568) (lf 139104127639781)) (node (node (lf 99516339626131) (lf 13892943916) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 8707854109071898083468) (lf 8523800663)) (node (node (lf 121506840682651) (lf 15436636262) (lf 121506840682651) (lf 121506840682651)) (lf 846776247694688404) (lf 15101305051) (lf 8658067521)) (node (lf 12013887651) (lf 106115557187757) (lf 128108474179749) (lf 3342667))) (node (node (node (lf 112711552966797) (lf 10201137176) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 1614019) (lf 13503584176538449985582)) (node (node (lf 47832447000599) (lf 125356405981236) (lf 47832447000599) (lf 47832447000599)) (lf 11215841098488869093392) (lf 1728659) (lf 8389615723)) (node (node (lf 2214846487) (lf 15034081376) (lf 2214846487) (lf 2214846487)) (lf 105015642742935) (lf 9298167940976811278492) (lf 3162383)) (node (lf 125905424130211) (lf 139100905971885) (lf 9076870068535266394310) (lf 3424615))) (node (node (node (lf 1695919) (lf 1278024) (lf 1695919) (lf 1695919)) (lf 1053944579064430763) (lf 4899528773) (lf 15906709713)) (node (node (lf 1677910025) (lf 105565599039546) (lf 1677910025) (lf 1677910025)) (lf 11879653521) (lf 999917328870719638) (lf 14020102025499227553852)) (node (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (lf 106115288604825) (lf 9371954918371161129118) (lf 3522857)) (node (lf 8412490009117514285188) (lf 34638576148527) (lf 7047028777) (lf 3375485))))) (node (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 69823216672815) (lf 128108541542568)) (node (node (lf 3288604689) (lf 15302099044) (lf 3288604689) (lf 3288604689)) (lf 59926403964965) (lf 745551) (lf 130857723101360)) (node (node (lf 101715094462613) (lf 117660227125306) (lf 101715094462613) (lf 101715094462613)) (lf 3959857203) (lf 6510272585) (lf 139105067049149)) (node (lf 88521357631641) (lf 1531963) (lf 6510321697) (lf 3375413))) (node (node (node (lf 11074117765) (lf 12214919222) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 140200551866527) (lf 1941613)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488437388) (lf 7315628109) (lf 2056371)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136125476) (lf 14832853147) (lf 1148555360443547838)) (node (lf 7084274890716363292816) (lf 35738222026805) (lf 15504007331) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 17046683655) (lf 92918464454789) (lf 92918464454789)) (lf 101716168335497) (lf 106115691323553) (lf 15906676909)) (node (node (lf 10537345173) (lf 139649520484396) (lf 10537345173) (lf 10537345173)) (lf 16040452267) (lf 1695943) (lf 17114783975)) (node (node (lf 88521223348365) (lf 647240) (lf 88521223348365) (lf 88521223348365)) (lf 11437512784544503578662) (lf 139103053766813) (lf 3252619)) (node (lf 29140078338083) (lf 139100906021045) (lf 1062975421309026468) (lf 3293535))) (node (node (node (lf 647199) (lf 125354526933016) (lf 647199) (lf 647199)) (lf 58827831877675) (lf 55530505183301) (lf 16040911023)) (node (node (lf 118208171548823) (lf 12214362166) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 14765670596) (lf 16980599019)) (node (node (lf 10805829787) (lf 16913129596) (lf 10805829787) (lf 10805829787)) (lf 9076653869361651826838) (lf 105784551419033653416149022) (lf 3178773)) (node (lf 95119098552453) (lf 9298023808194401632412) (lf 9076870067985174806694) (lf 3260783)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 96218610196643) (lf 106115691405487) (lf 7449960547)) (node (node (lf 10805715081) (lf 94569274638376) (lf 10805715081) (lf 10805715081)) (lf 97318390292621) (lf 1695949) (lf 974947)) (node (node (lf 101715631349909) (lf 138550948364346) (lf 101715631349909) (lf 101715631349909)) (lf 3691405331) (lf 794697) (lf 1139548160517701820)) (node (lf 123705863954585) (lf 105015911276699) (lf 123709958095056) (lf 3506485))) (node (node (node (lf 13221798021) (lf 589831) (lf 13221798021) (lf 13221798021)) (lf 57727649128485) (lf 9371810785588751483038) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 14027432077) (lf 1126035161941164210)) (node (node (lf 120409073868947) (lf 1695939) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674136010772) (lf 14698569883) (lf 8658083965)) (node (lf 2886000675) (lf 68723570860085) (lf 13134568226422340206660) (lf 3522881))) (node (node (node (lf 756683911430455428) (lf 94568200896536) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104984289445) (lf 869299194305052832) (lf 139104127590605)) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715651750) (lf 15101206733) (lf 16577781943)) (node (node (lf 6936696433977169445004) (lf 15301640264) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015777091763) (lf 139103322218701) (lf 3326211)) (node (lf 29139809902597) (lf 106115557138605) (lf 108203214782563847118798918) (lf 3375461))) (node (node (node (lf 1302673) (lf 11275567144) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 15369543813) (lf 140203773452463)) (node (node (lf 118209782210711) (lf 13893025846) (lf 118209782210711) (lf 118209782210711)) (lf 97318390276241) (lf 14765555860) (lf 17114816731)) (node (node (lf 10671579287) (lf 125358687682646) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 123710025195679) (lf 3178785)) (node (lf 125905424130181) (lf 35738356244511) (lf 57731273498665) (lf 3359091)))) (node (node (node (node (lf 1409359877) (lf 1277959) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 106115691372703) (lf 15906726115)) (node (node (lf 14027071633) (lf 105564391079976) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 1794255) (lf 811059)) (node (node (lf 828750302635278484) (lf 12885491776) (lf 828750302635278484) (lf 828750302635278484)) (lf 12148170899) (lf 1794139) (lf 115457138711704186634747966)) (node (lf 123705863938201) (lf 138001260044443) (lf 123709823778976) (lf 3424567))) (node (node (node (lf 581639) (lf 14362001415) (lf 581639) (lf 581639)) (lf 10920940892388331929608) (lf 35738356162593) (lf 15906726117)) (node (node (lf 86321931657363) (lf 13087637548) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 15906611405) (lf 974935)) (node (node (lf 981886983952621714) (lf 15033983072) (lf 981886983952621714) (lf 981886983952621714)) (lf 846777897163571364) (lf 68725987057755) (lf 8658083905)) (node (lf 15235063971) (lf 68723839311917) (lf 13134568226422339960868) (lf 3195211))) (node (node (node (lf 112710479126669) (lf 105563317338136) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123428) (lf 581699) (lf 9298226494919463764140)) (node (node (lf 6641530511650192507012) (lf 13893009460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416605737) (lf 12470404365078690807826) (lf 8590901352)) (node (node (lf 8117414155484147122316) (lf 14362001487) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015642841255) (lf 14832738461) (lf 3482023)) (node (lf 55528894275589) (lf 139101174472877) (lf 131407277777095) (lf 3539301))) (node (node (node (lf 1433735) (lf 12886179904) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 98530627489893313900199942) (lf 16040927441)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 11879686289) (lf 6376054807) (lf 9372081034554964132026)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 140202699612375) (lf 3408169)) (node (lf 125906229436549) (lf 69823350956087) (lf 7047258185) (lf 3449251)))) (node (node (node (node (lf 10000343173) (lf 11543830572) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 105015911309487) (lf 16846282987)) (node (node (lf 1543675923) (lf 11274936360) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 1925339) (lf 2023635)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 6107586587) (lf 140204578693311)) (node (lf 106113677861009) (lf 9224227824150619963546) (lf 15504023779) (lf 3391803))) (node (node (node (lf 1630343) (lf 15301640199) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 11806492703664571285536) (lf 130307900350637)) (node (node (lf 10537312403) (lf 117659287601196) (lf 10537312403) (lf 10537312403)) (lf 12819243183) (lf 647239) (lf 8523800631)) (node (node (lf 86322065875085) (lf 16912449603) (lf 86322065875085) (lf 86322065875085)) (lf 846777897163456660) (lf 139103322218715) (lf 70926889394241)) (node (lf 15235113123) (lf 106115557187741) (lf 130307497435301) (lf 3195219))) (node (node (node (lf 918820095555379332) (lf 10201194520) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034107016) (lf 1630403) (lf 16040943847)) (node (node (lf 84023517438318590189256710) (lf 138550545711156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215908654132681342992) (lf 14698602707) (lf 8389615707)) (node (node (lf 4228128799) (lf 15301640271) (lf 4228128799) (lf 4228128799)) (lf 7010591510958326464662) (lf 1826911) (lf 3211535)) (node (lf 99517413499043) (lf 139100905971869) (lf 9076870068535266394278) (lf 3457383))) (node (node (node (lf 927837191354318982) (lf 1278031) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944578930204834) (lf 40136939708425) (lf 15638077617)) (node (node (lf 2214797333) (lf 13087752250) (lf 2214797333) (lf 2214797333)) (lf 12953460881) (lf 1108007568553951382) (lf 14020102025499227422780)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 864792845495992488) (lf 9371950412022486253726) (lf 3309867)) (node (lf 8412526037914533249156) (lf 34638576148511) (lf 15638257893) (lf 3391869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x261e478850911e5 0x14244c4c50f1295 0x142428888629317 0x263e285894c931b) (w 0x264e4c5899192da 0x26562a3855b0941 0x8242e88697068d 0x127624e8014932f)) (q (w 0x2666301821904b9 0x266e0ed81eb0029 0x26761ea819d089d 0x267e0cd818b00fd) (w 0x268637686ef0941 0x268e1e483910545 0x1e0a4d2c0c710f9 0x1ac16e875d0ff2))) (q (q (w 0x1e0e400878885bb 0x1fa4d3c73d0dad 0x17ac36b49a989a6 0x26b60d285949357) (w 0x1d3e00087510e9d 0x1a223a8c6b10dad 0x1bf24d7c4d305fa 0x1d543c549b18dc2)) (q (w 0x97c0d882249367 0x134c4d649b584ba 0x26de1e9870a935b 0x1ee24dcc54b0e11) (w 0x424687450fea 0x1bc038842c9377 0x14fc2a784a0937b 0x150c2aa84a0937f)))) (q (q (q (w 0x1ebe3ac87ae9383 0x1f524e1c3050651 0x271e3c689c58fda 0x1d1600087470e89) (w 0xc14480842311d5 0x24c3454747860e 0x272630282fd04be 0x1ea43c9c80b0f25)) (q (w 0x1f624e6c3471397 0x273e3e787d99016 0x73410485b10ba2 0x1aba4e8c6c30b36) (w 0xddc22549d389c6 0x1ad436b49d587a6 0x164a4ecc73d13af 0x20043ff49db89a6))) (q (q (w 0x10f44eec7ab0fff 0x14f42a484a093bf 0x278e183832893c3 0xc9a4f2c9b31005) (w 0x7cc2e149e783a2 0x12c4da49e98c8e 0x26d620e82fb00fe 0xe2437e82850875)) (q (w 0x26d61be89b493d7 0x27b617d837d04ad 0x27be0c881a500fd 0xc9a4f8c04b10b9) (w 0x27d61dc89f383aa 0xa9a4fbc1cb064d 0x18144a749f980aa 0x27f6069833c93f7))))) (q (q (q (q (w 0x27fe17d818d08a1 0x19d411981c30b85 0x1a62500c2d10cf2 0x10644da47ef8fde) (w 0x280e2f98950936b 0x1fa502c4d909f5 0x13742744a078342 0x10643934a098176)) (q (w 0x283631386fc9417 0x1e42507c6730b25 0x14344a547918eb2 0x15442a084a09423) (w 0x284e10485d08a83 0x1c3a3cbc7f70f2d 0x2ac0784a158ab2 0x18042ef4a1782de))) (q (q (w 0x1fdc4074a198b3e 0x287640588089437 0x1f723acc7590f35 0x30419c479b8fee) (w 0x136428047dd862e 0x1f2e3e687ca943f 0x1f361fb89cd0875 0x1c2a4e6c54b09d1)) (q (w 0x15643864a218dca 0x28962a684e89447 0xd841b2817501e5 0x1d7c3fd87b6944f) (w 0x1c62514c06b091a 0x1a8419c4a2b8802 0x16a43574a2d819a 0x28c617d8688945f)))) (q (q (q (w 0x28ce1bc837b112d 0x1a0a4fdc9fb1139 0x20a400a4a3585f6 0x1fdc3e94a3791fe) (w 0x24ac418899a8fa7 0x28e626e80ae9337 0x1b5a51dc0bb0029 0x28fe2f58a3d8e82)) (q (w 0x1eaa520c6a90b89 0x19443854a438f06 0x7941bb8254948b 0x2e419c4a4785da) (w 0x28e2525c3171493 0x1b2427f4a4d8182 0x168c51d84ea949f 0x1b9c4e04a3b8d52))) (q (q (w 0x13a2528c70b0e22 0x192c3854a5389b6 0x295e18a833694ab 0xcda52cc4130739) (w 0x6c41004a5b83b6 0x1f42100c25f04ba 0xb9c03f47d19002 0x1e063f6878094bb)) (q (w 0x97252fc7570f19 0xd7a530c2e7042a 0x5ac03f4a63882a 0xd9a533c2bf14cb) (w 0x298c20a8a698d42 0x1fa535c21514c7 0x12ec02f4a6d8822 0x16ca537c29d053e)))))) (q (q (q (q (q (w 0x29ce1958a71938e 0x29d620c86cb0e49 0x29de2cd85eb0b65 0xd9253cc3050655) (w 0x201253dc2110636 0x1b8437f4a7d8fda 0x1b6c31786fc94ff 0xe8e37883a29503)) (q (w 0x1c9221cc3ed0871 0x1b943844a838cca 0x12cc2588708950b 0x1b2c2158362950f) (w 0x2a2e32185c29513 0xcf2328c6510b85 0x167c2e04a8d83be 0x2a4635c86d6951f))) (q (q (w 0x52549c2c500fd 0x231254ac321063e 0x21aa54bc3b3076a 0x85403f4a99876a) (w 0x2a7620683629537 0x2a7e12e81b104bd 0x2a8620d841d00fd 0x2a8e1d983a71165)) (q (w 0x2a962ac83d90e19 0x1b9c553c6e90941 0x2aae35484e89553 0x1fa556c42306c5) (w 0x5ac5494aaf85c2 0x1b5a549c39d0742 0x158c38c4ab18bd2 0x29b62078a6c8ac7)))) (q (q (q (w 0x2ace37586f11309 0x156455ac4d909d1 0xe8255cc0c7156f 0x1a9427f4abb84da) (w 0x2afe2008926957b 0x2b062b886c90e4d 0x2b0e212842700fd 0x2b1647183ad1161)) (q (w 0x1232563c41f0735 0x168c2e14ac98f6e 0x2b361ec884a9597 0xe72563c26b158d) (w 0x1fc567c1270842 0x10041a44ac7958e 0x65c48f4ad18d7e 0x271c1934ad3832a))) (q (q (w 0xe2256bc5b315ab 0x14b42be4ad98dc6 0x19245534adb82e6 0x2a9e388870d0c72) (w 0x1bf256ec7f71005 0x166c2d84adf8db6 0xc1c1d3832695c3 0x2b96287887c95c7)) (q (w 0x13fa573c51310f9 0x2b9c42580e909b2 0x133c2a4858e95d3 0x10744d6807e95d7) (w 0x268439187270cd2 0x220443d881915d6 0x163c0b589a8935b 0x19a433089bf0b22))))) (q (q (q (q (w 0x222c37287230e4e 0x20644d688770e7a 0x1b242b8888110f6 0x26b632484a09353) (w 0x26a4575cae51109 0x1c2431c89ac9353 0xbac03f49ad8a96 0x142c43e4aed85fe)) (q (w 0x26a636b89a91106 0x16440d18ae71095 0x1b9c2504ae78a96 0x139c4d685970952) (w 0x152c26c856b0346 0x142c28988831096 0x21f4573888110f6 0x1cbc43b88851116))) (q (q (w 0x26a444687370e6a 0x15c457449a98dae 0x220c359888d0d62 0x26a435c88730d6e) (w 0x26b63728a829353 0x1c924d4c9a915d5 0x2b9e2ee8a838d46 0x2ba633282190bbd)) (q (w 0x1702575c0cb09d5 0x163a577c6370b42 0x1fa578c4a10ad6 0x6843458af385d2) (w 0x2024405878695eb 0x2bde0ee85c29013 0x10f257cc3f70875 0x15b43914afb82f6)))) (q (q (q (w 0x2bfe072807e95fb 0x2c062b584df09f5 0x2c0e32f85a50bb9 0x1b94582c6430e11) (w 0x10742ba872a960f 0x1994363868915da 0x19144f08af09613 0x2bc6344868b0cbe)) (q (w 0x15cc585c0e709fd 0xbf41748b0d80fe 0x212c26c86cd15e2 0x206428585131106) (w 0x1c8a578c88110f6 0x17a45784b0f8ae2 0x17f44378ae5110a 0x17c444485f7110e))) (q (q (w 0x1642578c9a910fa 0x278403f856b031e 0x278632f86670942 0x27842ef82171619) (w 0x220c42584d90d9a 0x133c269850b0a26 0x220443d881915e2 0x21bc57288850bd2)) (q (w 0x17dc443859f0bfa 0x26a443e85f11112 0x7bc23785c4910f 0x27861e9870c9353) (w 0x139a572c4db09d9 0x78400a4af188d6 0x1fe43b34b0d83ea 0x2d600080b50e86))))))) (q (q (q (q (q (q (w 0x1d0e3b187e90f49 0x67c17c837d08a1 0x2a429381328ecf 0x2c461dc83268f4b) (w 0x7ee0fd80070405 0x2aa2101c54315c9 0x2b96553870b0962 0x2c4e10485f50469)) (q (w 0x1f3618283b30f99 0x2c562f782090465 0x16c458bc6930df9 0xcc01a834a9633) (w 0x2c7630082569637 0x2c7e3618209068d 0x281a590c0e906c9 0x180457b4a07831e))) (q (q (w 0xc1c4fb4b238b3e 0x1a4c2d84b25875a 0x1d5c40187d50e02 0x1d563c5878d0eaa) (w 0x1a8c2d089bf0e11 0x2c9e0b78136937f 0x2ca616181b90501 0x2cae10383fd068d)) (q (w 0x1eea596c05d054d 0x1d2e3e1848d0e96 0x171a1d4c3a90875 0x195438847bb88d6) (w 0xeb444688c7132a 0x1f0e4b58945074a 0x2b8a4cac10904a9 0x18042e14b2f94e2)))) (q (q (q (w 0x2cce1f087109663 0x2a9a59ac6b51305 0xd8a553c94512d6 0x2ac5934b3781d2) (w 0x2ce60748500964f 0x23ea3dcc7b90919 0x3b41b24b3b8d72 0x2cfe062888c967b)) (q (w 0x1de25a0c5ff0b85 0x8641b047798fee 0x2d1607180ae9687 0x1dea5a3c36111f5) (w 0xfb45a34b498eae 0x2d1e353869b07d6 0x139a5a5c173026d 0x1a942cb8b4d8952))) (q (q (w 0x2d462878954969f 0x5ec5a78b5392fa 0x25ac55486e71382 0x17025aac6e5128a) (w 0x17a42fb89810c92 0x25144b58aa90d46 0x143c4be4b578dca 0x2d5c235898096b3)) (q (w 0x25144b58aa90bee 0x34c19c4b578dca 0x2d7606384e896b7 0x2d7e1e980cd0671) (w 0x25144e080cd09d1 0x1b94352896b0dce 0x2d8e35284e896c3 0x281c21e820f168d))))) (q (q (q (q (w 0x1d4c5a787ab021e 0x54287878912fa 0x2c406580bb0652 0x25ac424894516c6) (w 0x11ec280410f860e 0x63c57a857f0c06 0x2d3c2c784e90206 0x1a6c3a0897d099e)) (q (w 0x2aa442486e90d4a 0x25ac37389451382 0x2d544e0810f0dca 0x2d8447087c312aa) (w 0x24444a2896b1552 0x43e37286e70dd6 0x27040878705154d 0x1b94373894512d6))) (q (q (w 0x139c2328b2e821f 0x74435286d70d1e 0x14042eb8982841f 0x15fc53b868b0d0e) (w 0x63c23283e305ca 0x13a40a48103140e 0x133c5a7858f09ce 0x2a9c3a0870512fa)) (q (w 0x1e343ab87d5041e 0x1a9434d81d115c6 0x1bac48888490dd2 0x1b9c4a289c11552) (w 0x43c456843512d6 0x2d84470895516ae 0x2c341f1410f8dca 0x13b42e380c70176)))) (q (q (q (w 0x1a8c327846b14a2 0x2aa442486eb0d4a 0x25ac37389451382 0x2602107cb610dca) (w 0x1b9421a820f021e 0x83e0d18b4e821f 0x2554087892716b2 0x1b9c4a289c11552)) (q (w 0x21b2087c6e512d6 0x1d7c03547538a22 0x2554289886c8eaf 0x43e372810f0ebf) (w 0x1f523c4c0c71119 0xb8c03f47c394fa 0x11d42e947d585e6 0x374362834888eb))) (q (q (w 0x1b161088a2681bb 0x278a3bdca5f0ef5 0x74453c4983875e 0x278e1828b109383) (w 0x1c04513c7c30b61 0xcfa528c6950d2e 0x1ab42754a5f87a2 0xeac4d84a7d8676)) (q (w 0x29fe1d78a7e954f 0xd941b182c914c9 0xd8c123836894cb 0x2bd62ac84e89553) (w 0xca2586c3050695 0xda25a3c307074e 0xf0c19e4b55840a 0x1ef424643c38626)))))) (q (q (q (q (q (w 0x2d5e1da89268f7b 0x1325acc377067d 0x2d86047801f021a 0x140428184df0af9) (w 0x29ae1b88a6a96cb 0x2d9e34d86490e11 0x2da636386650bb9 0x5623adc7f50eb5)) (q (w 0xcb25b5c0550326 0x7025b6c307075e 0x9b414e4b6f84da 0x188413d4b7183b2) (w 0x1e2c50d871496e7 0x157c27f4a1b8abe 0x2b7437f4b7581b2 0x23fc4d0478b8f16))) (q (q (w 0x20a403f49a18de2 0x2dde17d845095bb 0x13fa5bcc59f16d1 0x167c2ee4b7b81b2) (w 0x2dfe020823496fb 0x2e0610b866f0bbd 0x2e0e26584c50d11 0x1ca6395869b0e51)) (q (w 0x1fa395c04b0135 0x2972215c4290856 0x17f44184a5d85f2 0x15d43944b85903a) (w 0x280c44e4b879542 0x21342fe885c9407 0x17f42f888a89713 0x1a943914a039406)))) (q (q (q (w 0x2e3618289f69717 0x2e3e0ea81cb114d 0x2e465288755064d 0x1ca45c9c3eb163d) (w 0x132447788a112c6 0xefc4394b958996 0x105c20a807e972f 0x2cd63598b349733)) (q (w 0x2e6e291852109f5 0x2a6a3c5c6db0f15 0x2a6e1b1836101ca 0x13fa5cec6470d15) (w 0x1dec1194b9f81c6 0x2e8613786248ef7 0x113a55ecabd0e4d 0x2e8e550807f05c6))) (q (q (w 0x1a1a5d2c37d08a5 0x2ea63308ba78c76 0x150647f854110e9 0xef443ac413089d) (w 0x2eae36d871891ff 0x2eb635b86b911e1 0x2ebe29285270739 0x2ebc0a7805b1529)) (q (w 0xc1458f4a958a4e 0xbd41ea844e975f 0x2ece0e888c29763 0xe6259dc6b31675) (w 0x2b9a1ccc39f0d4e 0x1fa43b1439f8cca 0x102c3a1806a8ec7 0x10602081148817))))) (q (q (q (q (w 0x140a3a1c6db0dfd 0x165227ec4fd0d3e 0x1c92281c4c9098a 0x1bc2194ae78cd6) (w 0x7a42e44bb580e2 0x1fe43b74bb78c8e 0x17dc44e475d8eba 0x1d763ae806a8edf)) (q (w 0x17225dcc6650d05 0x2dcc3924bbb8c8e 0xe641ce86a1063e 0xefc1758aed024e) (w 0x1a1a5dec6f10826 0x2c9c08a4bbf8c4e 0x2f0e20987289783 0x21d20ddc1bb0d5d))) (q (q (w 0x1a1a43ac3bf177a 0x219a5dec4ab096e 0xe6a5e2c84d03a2 0xc645e3c6f304e2) (w 0x2f1e1e48bc69793 0x13f256ec90515b9 0x1b2c1b44bcb81d2 0x2f3601d803d1092)) (q (w 0x2f3e25b84b90545 0x2f4629285210e4d 0x2f4e36880ef06c5 0x47425c802500c5) (w 0x177a031c04b0e56 0x1f9225cc4ff0d52 0x123432d87b70ff6 0x1ede26985968e57)))) (q (q (q (w 0xe6a3f2c6f30735 0xb9403f4bd584da 0x202c3f74bd785ee 0x2f6633d87288fdf) (w 0x1ed43fc87e30c69 0x133c2cb448d891a 0x1ed632682a28c6b 0x7023f1c6a30bbd)) (q (w 0x25453347f98b46 0x1e76405879c94cf 0x2f6e1c5880b8f0e 0x1e8a5eec5f90dad) (w 0x17e454847a38f62 0x2f86313829e97bf 0x1cb25f1c04704a9 0x1aa5f2c6cb0de2))) (q (q (w 0x15c42c847638ec6 0x2fa620c845097cf 0x285a2e8c59b0ba1 0x132456d4a178076) (w 0x5060a087a495b7 0x2dca3d2c03916c1 0x117c23d42c7858e 0x19c6265867088f7)) (q (w 0x15ea23cc45f08f1 0x13242bf457b8992 0x11c622e84708aff 0x8922bec4c90af9) (w 0xf41104225807a 0x88e01e82228443 0x3d2078c03b01e1 0xec07940f58076)))))))) (q (q (q (q (q (q (q (w 0x135626284d481e7 0x13a026c0390099 0x108c5f2404f8072 0x37e01980de96c3) (w 0x10a23bc03708ed 0x13042b340438062 0x15a626085688acf 0x197232dc4c30cb5)) (q (w 0x116426b465d8986 0x83601a820c89af 0x2b42530c37114c1 0x17ac5704ad1861a) (w 0x1506482854096e7 0x23fa5c0c6c71701 0xdf44ff4be585ea 0x28fe35a8a3e93ff))) (q (q (w 0x2d3a4dfc463137d 0x15241074b4f8a92 0x27462f789d0841f 0x2b9251dc4631475) (w 0x130c3954ae588ba 0x2b1e18c8ac68e57 0x2a6a3e6c6bf0f99 0x2f9443a4a9b86ea)) (q (w 0x2a5624d8a9490eb 0x23a4c7490001 0x1d8403540018e9a 0x1ae3b2806a8e9b) (w 0x1a6226bc7bf09ad 0x1fcc34c47618fe2 0x1d963f687de8d33 0x1d823cfc8010f3d)))) (q (q (q (w 0x1fdc34c47619002 0x1df63d8877c8d33 0x135a3d8c7fb1591 0x1fd43d944d78ff6) (w 0x1dc63fa87708f67 0x1d223dfc7e90fcd 0x1f243e347498fd2 0x63e480008f8f)) (q (w 0x1db2035c7c900d5 0x118c00a476d8f4e 0x117622e801488c7 0x52248c4910029) (w 0x117c00a446188c2 0x126e24d801488bf 0x523d3c92d0029 0x24ac00a47c9925e))) (q (q (w 0x1f9e45b80148fbf 0x523f4c89b0029 0x24ec00a47ed928a 0x1fce43d80148fe3) (w 0x523fac93d0029 0x234400a47f79266 0x200648a80148ff7 0x5243dc8e90029)) (q (w 0x250400a485b90b6 0x5649b80149137 0x1282008c0110941 0x4c25040098012) (w 0x128641684a08027 0x115e25f845708ed 0x11ea23bc8350f91 0x131c23c447b898e))))) (q (q (q (q (w 0x117e01f845e88f3 0x12823d3c8330f4d 0x20c43ef44a1906a 0x1f7e40f87e68f93) (w 0x1fb23f3c81d0fd1 0x21043f847e99092 0x1fc640c87f28fdb 0x1fda3f9c8430fe9)) (q (w 0x208c3fd47f59072 0x1fee41588008fef 0x216a400c82710f5 0x211444d4819902a) (w 0x5641e8014905b 0x2a52419c3c9158d 0x106c4da48358792 0x216e00887fa9083))) (q (q (w 0x191c009800903fd 0x21ee151829d0c76 0x13b244dc02900bd 0x4bc24d48b788ba) (w 0x178434e85e491a3 0x179618283468bc3 0x13b2474c3050691 0x1a9427549158d5a)) (q (w 0x24b618f83a09257 0x29b403f81270731 0xef417182f3125f 0x24de3788a589267) (w 0xe6a49dc0470135 0xc64211893d8de2 0x49c21083989283 0x1bd4468839c928b)))) (q (q (q (w 0x2cd410e87e8936b 0x12cc2764a598d66 0xc2c3a24a95896e 0x2ec5a24ac78612) (w 0xc8418f849a9593 0xc6421183a2968b 0x2f962d086ae8747 0x13f427f86cd08f5)) (q (w 0x2fb6287885c97d7 0x144c4a64bef8a22 0x2fce5f78bf190ca 0x2fd6285851310c5) (w 0x28465fa8a1110b9 0x2fd6475851310a5 0x14ca5fbc50912b1 0x1e0c3ca4bf98dea))) (q (q (w 0xc14474832917f7 0x25b4286886497fb 0x144440c498d931a 0x14444294bff802a) (w 0x1fd2601c8f31803 0x2572602c8190a1a 0x2572603c9490a1e 0x14444304bf797ee)) (q (w 0xbd42274c0992ba 0x9b43f280129817 0xe6c13682228fcb 0xd7c1b1869b0d9e) (w 0xdf42244c0d8632 0x3946064c0f85da 0x303c22482e30faa 0x303620683bd06e6)))))) (q (q (q (q (q (w 0x304633585a50c49 0x45a609c3c913f1 0x36460ac115048e 0x95a60bc2050696) (w 0xa7260cc2590222 0x3d260dc3c900aa 0x2292055c16f0156 0xd1a0b7c9770bf2)) (q (w 0x99c3954c1d8d7e 0x4c00887f0983f 0x4c0088a369843 0x1b9c37486551847) (w 0x2062612c70d0e22 0xea2613c0130022 0x4c3ef43a985ae 0x19540044c298022))) (q (q (w 0x1c3438886e70dd2 0x43bf82689857 0x4c23040018c26 0x13fc01f84df09c2) (w 0x2f419c426989fa 0x30ac6124613862e 0x1eac3c189f68eff 0x1dfe482877e984b)) (q (w 0x246c615801310b5 0x1ba438886550c82 0x243fd485b8e1a 0x1fda615c0130022) (w 0x30b600980110012 0x1c3431c86490dd2 0x1fb2617c8d70e22 0x246144c318022)))) (q (q (q (w 0x30ce45e86491853 0xf5c61ac64b0e21 0x308e0048c22986f 0x174a61cc1b70d5d) (w 0x1af42b14c3b8b36 0x2400888008ac7 0x16c235ec8ef0026 0x235c6164c3d839a)) (q (w 0x1b8c1f88562985b 0x166c2f785b0987f 0x310e3b2878c9883 0x30825d9c1cb1765) (w 0x246c6154c218012 0x31161ef870c9857 0x311e373863d0e1d 0x2bb2624c3eb0891))) (q (q (w 0x443f34c4b882e 0x1c62626c0090026 0x19642ef4c4f87e2 0x31364508c4c98a3) (w 0x314e22c845b0fdd 0x130626184c10e29 0x1aba62ac7c50acd 0x21c262bc46108c6)) (q (w 0xce262cc3dd07be 0xea262dc31106d6 0x33c40c43a987e2 0x1ba46134c5d817a) (w 0x2d52613c8610dce 0x1ae44644b5587d6 0x216e42d88b498bf 0x318637386e91859))))) (q (q (q (q (w 0x253a631c6431185 0x319e2fc8c658bfa 0x221a634c64311b9 0x246184c6b87b2) (w 0x30c64b086490026 0x30c2636c6491855 0x1ba46154c318c86 0x19243884c6f8dce)) (q (w 0x21840048c2698e3 0x1b5a613c6e90dce 0x157c38c4c738d66 0x444164c758b22) (w 0x31de4b380130012 0x171a63cc17d0879 0x6043a64c7b8b46 0x114c625844c8303))) (q (q (w 0x137c3574c4b86d6 0x24e441f8a2898fb 0x2c6c4124c7f92be 0x320e18b88009903) (w 0x21c2642c1610715 0x14ea643c3d1079e 0x1e1416f453b8e96 0x1d2e200871685bf)) (q (w 0x23323c2c30d163d 0x177a644c3ab075e 0x322e36785a7043a 0x205e40b88791451) (w 0x21e633086ed0e45 0xe2a595c30d1655 0x56e1f7843d02b6 0x2a821f7ca9110a5)))) (q (q (q (w 0x3236226845305e6 0x27e2647c55f1755 0x167c4f449f985e6 0x324e1e888869923) (w 0xff61ff83fd0e99 0x1f221ffc60f0fdd 0x2002307c87d019e 0x3232067c873019e)) (q (w 0x1db43de4c8d879e 0xe241c5860d0246 0x32561c580a30edb 0x30f264bc2cb0441) (w 0xf3c2294c3d8c5e 0x201437e4c9985ea 0x201661e862f138a 0x72c3c68b491625))) (q (q (w 0x19b43924c9b93ee 0x327635484ea8cdb 0x117264fc5711409 0x702650c31b063a) (w 0x87c57f4ca384ee 0xdcc5cc836106c6 0x32962b6859095ff 0x152431a4ca78a7a)) (q (w 0x32ae01684709953 0x32be2738cad89d2 0x1754658c7650f31 0x2d72659c209163e) (w 0x5ec2c84b5d8a9a 0x2a7618c8a9c996b 0x9ea579c2fd15e5 0x4a41ce4cb78372))))))) (q (q (q (q (q (q (w 0xc7c5ea4cb98642 0x32ee65c882d17ab 0x232a65bc2c3196d 0x37a65ec3b50756) (w 0xd1c3a481650ed2 0x5fc21e40df8696 0x1a6440143f587ea 0x238c37088f88d33)) (q (w 0x1da6237845c8e93 0x308a545c6051515 0x43c5824cbf8aaa 0x330e35684e89983) (w 0x331606c855f17d5 0x1da2663c59f0bc5 0xcec53e8317062a 0x7840fa849c8ed3))) (q (q (w 0x7ac0ed8a369993 0x333625885c89997 0x1c2c57286a30b81 0x150c65f4ae58c86) (w 0xdb43624cbf920a 0x1b9c65f46c5862a 0x1c32667c70b0e22 0x190465f4cd18dd2)) (q (w 0x15fa669cccf0efe 0x2fec1a54cd582da 0x335e373870a97f7 0x33660cc82f908a5) (w 0x192465f8cd11845 0x32fe4828ccf0c72 0x333e37485430e19 0x31024f3c30513cd)))) (q (q (q (w 0xb043384c4183a2 0x13a2160c68b0d02 0x8c08c4cdb8a86 0x1aba66ec0cb09d6) (w 0x13642734cdf8b4a 0x1ab40bc8bd299c3 0x2f4e27e850116ca 0x13ec0bb80a701e1)) (q (w 0x2a0c2f34ce38a02 0xda2541c6c70cca 0x339618d86cf043a 0x277a673c3b70875) (w 0x1bfa674cadf07ee 0x186c1404ceb8a6a 0x16c30dc2a7053a 0xbc12d4ced83ce))) (q (q (w 0xac12d4cef8046 0x15244d04cf1803e 0xc9c0598ac699e7 0x14d427440b3865e) (w 0x60c5144cf58162 0x10ec21f83f507e6 0x2c4c23f85d287e7 0xc9a67bc6c30412)) (q (w 0x1ee2114c3470452 0x1bfc37e84a70a6e 0x14dc36f86fe8f73 0x33ee34f84ea99f3) (w 0x33f60ca80c7022d 0x10ea67fc0c709dd 0x1ebc3c887590452 0x34c5124229860a))))) (q (q (q (q (w 0x3c40ba87269a03 0x13ec27e86a509c2 0x11942734d038ae2 0xca467a86fe9a0b) (w 0x2be63998af899eb 0x18ae36e862b0df9 0xc9a36ec2f10d05 0x19e45c34d07860a)) (q (w 0x28125c3c2ff15da 0x3426364857108f6 0x3424483850b1201 0x242439789110b96) (w 0x2152684c8290e76 0x268410789070a1a 0x241439487250ae2 0x241a107c6c70cca))) (q (q (w 0x1c8a4d0c5710a16 0x24044d089db19e6 0x83c20d8aa113de 0x342448686650d8e) (w 0x1cec48489051052 0x1cbc488873d11fa 0x134c2ba807e841f 0x1b5a414c6870e52)) (q (w 0x1c92486c6b50be6 0x1994363872302f2 0x2de62ff8b789343 0x170a5d2c1951749) (w 0x33ce2cf864703d2 0x177a684c18900fd 0x95a685c65f0b4a 0x3422686c2fb06ee)))) (q (q (q (w 0x19243874d098332 0x17fc6484d0f8ab6 0x34460e885b69923 0x26b2689c5ff151d) (w 0x1b2427d49ad8d8e 0x1dc63b8874c9a2b 0x2c42328a71065d 0x462538c4e909ce)) (q (w 0x266268bc11d02d2 0x39408d4d1986ea 0x334c4594d1b86ea 0x34763308a7499a7) (w 0x2a0257fc6cf15fd 0x1b4450f4d1f944e 0x3941b34d2181d2 0xbe41738b9900fe))) (q (q (w 0xf6c4fe436786fa 0x12841918c569a47 0x224a692c0110012 0x35a693c8b10396) (w 0x3492694c0110012 0x15c468a4d258026 0x4c230845f0fea 0x21a2695c4a10022)) (q (w 0x2922696cb1f01ba 0x295a524c31706f2 0x2e2c2824a5783c6 0x131c26484cb0d92) (w 0x1bbc3648c7c9717 0x1ec03e843298fb 0xb1416481c09a5f 0x1bac37a8c769a63)))))) (q (q (q (q (q (w 0x1b845ed8b109a67 0x152c6574d35860e 0x29a41af4d3789b2 0x22064408c2086bf) (w 0x7bc0ee845f0bc5 0xc7459e4a698b3e 0x95c048825a967b 0x1400781fe8123)) (q (w 0x308618d845e83ff 0x46a69cc0070445 0x46a69dc117003e 0x8741b24d3d809e) (w 0x1bbc3934d3f8636 0x13243914d418ada 0xf6c19f4d438996 0x106c33487249a8b))) (q (q (w 0x3526162827a9a8f 0x13a427380c108b9 0x316e1e88c5a9a97 0xce26a6c3b71501) (w 0xc5452d4d4f878a 0x76c0f587e894b7 0x354e0f7825e9aa3 0x26a406886a909d9)) (q (w 0x355e0f3825e9aab 0x972023c2ef008e 0xd926acc2570042 0x11c26adc03b007a) (w 0x357627584e90962 0x14d42d787c30e05 0x1f0e27584e908ca 0x16842ab85450011)))) (q (q (q (w 0x35564d4846f1aaa 0x357e0ed81eb08c1 0x13746af86ad0675 0x1c8c0bc857a9ac3) (w 0x7541964d638e4a 0x108c392432d8772 0x25c26a4d658de2 0x359e3418689095a)) (q (w 0x21ac42883b510ad 0xd940ba83609ad3 0x119c23489ba9ad7 0x17b42cd847488cf) (w 0xf24094815688d3 0x26ee2f68c3a88eb 0x30ee2d382130bbd 0x112c22682e71a11))) (q (q (w 0x35be35684fa9adb 0x35c61ec855b0e21 0x13a401680a708c5 0x13412d4d7389ce) (w 0xfc23c40918122 0x18f631e870a88f3 0x2e62663c601198d 0x2f8a66ccd6d19b2)) (q (w 0x1b3c6634be383ce 0x1a742e14d6d8432 0x26d46a483a09aeb 0xc840078005093e) (w 0x6cc13d412f825e 0x15f24dac40f0742 0x4ca6a4c1790a52 0xe7404d84bd027a))))) (q (q (q (q (w 0x84149828d052e 0x14e0298005005e 0xa361f086410e21 0xa4e2cd85ed0b61) (w 0x1fa214bc69f16b9 0x12f64b580130022 0x2d7629e85490025 0x1c2a6bbc9e50e05)) (q (w 0x9c41d04d798c82 0x35f6047804e9af7 0xcea6bfcd1701e9 0x360e0648d8183d6) (w 0x361612f82bd0449 0x2b926c3c1971119 0x2425e4d8987a6 0x4a43f444bd92d6))) (q (q (w 0xf240ac815300b6 0x11ee01f847a9b17 0x34ca44dc4b51135 0x24146114d338de6) (w 0x30a645e8c289847 0x318a608c6ed1821 0x31462e4c638c96 0x344e3218d1298bb)) (q (w 0x2cea59ec6d11679 0x192c6194a5994b2 0x2b262708ac89867 0x27e261fc739187d) (w 0xc7c65149f987aa 0x2d062cf8b409947 0x2c3a59cc6d11671 0xbbc5f14b0f8d92)))) (q (q (q (w 0x4be37a812e97c7 0x29a21cfc6c7073d 0x356c5324a698c02 0x1f9618f87e494cb) (w 0x205a497c3bf125d 0xf2465d481790fe 0x1b1600786c49977 0x33ca676c00719d9)) (q (w 0xdc466c4d8d8bfe 0x35ce3548d7299b3 0x265a659c6c31965 0x1ccc67449978d86) (w 0x119e22a846699d3 0x33da64dc3051935 0x132c2f04cf78bea 0x1bbc6114d8f898e))) (q (q (w 0x328a6c8c6f10dda 0x13644e64ca38b52 0x4be005812e939b 0x44a362c00d0d89) (w 0x1c226c9c37d0096 0x17026cac10f0a86 0x4ac5fc4d97993a 0x18ec32f86249b33)) (q (w 0x4ac0ab4d9b84e2 0x193431d8c769b3b 0x31461028c509b3f 0x8244e08c430ba5) (w 0x36862f7859b0d86 0x2d243b28cf70b65 0xd2c3ca87990fa2 0x166c18286c30412))))))))) (q (q (q (q (q (q (q (q (w 0x7645b74cf783a2 0x6125b7c31f0b4e 0xdcc1b141858eba 0x191431b8c768ebb) (w 0x353e0628d4e9b47 0x2e7a059c3b50165 0x36962b88b9f89c2 0x1af26d3c6390e15)) (q (w 0x1c2c68785470c72 0x151c3864d0f93c2 0x1bac32486390d7a 0x1bd4095839c9b53) (w 0x2db44f287009b57 0x18dc2e14b6d8dc2 0x24b6379892c9b5b 0xee431781d516d9))) (q (q (w 0x36be39d88f296db 0x3002601c0c71805 0x36c60ce88f3032a 0x23cc6d9c50f11d5) (w 0x1c9a6dbc54d1b6b 0xbfc5504db98d46 0x1faa6ddc453089a 0xae438a47eb80d6)) (q (w 0xc5464142b98e32 0x36f633287289907 0x13ba6dfc6390e21 0x36dc0ac80610052) (w 0x370e16686869b83 0x5646e084b509dd 0x164c6014dc19b6e 0x5540128061095e)))) (q (q (q (w 0x2bb4226817102f2 0x23bc4138dc11b6e 0xcb6183832c9b8b 0x24ba6e2cdc508a5) (w 0xb44175828b04c2 0xcbc3c68781089e 0x18bc53683b903aa 0xa2c06988c88517)) (q (w 0xa2e47788270162 0x1e066db8da90e21 0x9ec2d181b30b8d 0x18424a84b50976) (w 0x49c4978155004a 0x23d42278aed05d6 0x29b43c088f90516 0x22c46db882711de))) (q (q (w 0x2f41c1428b9b82 0x30c1c140bd816e 0x2f605e8801019e 0xbec06980c70705) (w 0x33e6e08dc5089e 0x370c33886030705 0x12ec25786870d16 0x47c0aa8061092a)) (q (w 0x260c3c3879d0716 0x31c06888c9060e 0x37040588db701a6 0x1b8c6e2844507d6) (w 0x209c0678aa111f6 0x238c45883b111de 0x2cec36b44458516 0x9403047818e5e))))) (q (q (q (q (w 0x1e741c5811f02aa 0xc1c0ea832b0f0e 0x1ba468788c9158a 0x190c32488f50d7a) (w 0x111447c87111b7e 0xfac55088fb0dc6 0x2c414588e3019e 0x36dc41388ef1b82)) (q (w 0x1cd436b40259162 0x192466886bc819f 0xa2e6db87111b7e 0x19942f48ae111ed) (w 0x23aa222c6870d16 0x1294514812108ce 0x185434485e90b6e 0x2db428d84450cae))) (q (q (w 0x209447385ab0c5e 0x48647c88b111da 0x36ba222c4db0a65 0x119e37784450ada) (w 0x185631b86610d0d 0x1112233c4670df9 0x119c31386870e42 0x111630a86bd0dde)) (q (w 0x111447a81d50241 0x47c0aa8057011a 0xe2c133826304ca 0x1e744e288030712) (w 0x260c3c3878d1366 0x238c3a483eb060e 0x209c4778875089e 0x9417f80811b6e)))) (q (q (q (w 0x23e445883b90162 0x1cbc54041218516 0x75419789b31006 0x1cbc47d42638772) (w 0x2f413b892c84cb 0x1a2c2ff86050ce2 0x181412c40bd8d0e 0xe8419781b91a4e)) (q (w 0x2d143c88801136a 0x1af4403812f0dea 0x2f4313863715be 0x23413188f504ca) (w 0x15c028813f0112 0xee40588071104e 0x23ec14588f91162 0x9417f844f176a))) (q (q (w 0x702028c8c90242 0xe0c2d181dd048e 0x44400f88f51002 0x2c417f809b04c6) (w 0x74c56340bd9192 0x1ffc19783290f72 0xee4408880d0f22 0x1c5c35886ae8223)) (q (w 0x1684312865909b2 0x2a0437e88f50c4e 0x1b6c398856311e2 0x349c5d28c00825f) (w 0x4bc4038791065e 0x23cc30487310222 0x2f426884d30d7a 0x4ac1c88393071e)))))) (q (q (q (q (q (w 0x2ed402881550152 0x2094473844f07d6 0x9417f8db711da 0x1b6c45883b90162) (w 0x23e4464812111f6 0xbfc22980d30516 0x13644c34051804a 0x165c0288db709d2)) (q (w 0x36dc0288159011a 0x27145b94025804a 0x154069815880a3 0x2f63978bdc811b) (w 0x320c47a81f31a45 0x34c0ac805b017a 0x2345d188fb1676 0x23e441388ef02e2))) (q (q (w 0x224c0128db7186e 0x2ec4012408d86ee 0x2340698152817b 0x9464c8db7017a) (w 0x2f61f58bb0811b 0x1cbc2278aa111f5 0x47c05e838a8223 0x2f63c3879d02aa)) (q (w 0x2cec601872f18e9 0x113c1f58aa111f6 0x1e1c50e80bd00aa 0x209c47780b11306) (w 0xebc183874905ea 0x30dc47c808d1192 0x2f64718db7004a 0xc9c37e81c317c1)))) (q (q (q (w 0x1e7416289b30ffa 0x5c41c5807f0f42 0x47c1d7830707d6 0xbd441388ef1762) (w 0x23e404688c90e92 0x56402a88e3186e 0x36dc05e8153004a 0x2f40ac80550222)) (q (w 0x23e417a882711de 0x2366db8025186e 0x4ac326863b0d79 0x29b402a81551346) (w 0xbd46db882711de 0x94605808d004a 0x12b434140259b62 0x1a9c6a3408d8d12))) (q (q (w 0x4462078398817b 0x2aea090c4131279 0xf2409586f5168a 0x4fe1898338825f) (w 0x182123c4011839 0x98e0a981570116 0x99638584b70e19 0x348a13bc6530025)) (q (w 0x193443d428b83be 0x1904009438f8546 0x5c403f44458caa 0x4c2d4892d1a62) (w 0x7645b88c1b00ba 0x1c09783c9063e 0x1892233c26d001a 0x10c469882cd0536))))) (q (q (q (q (w 0x24b437981711066 0x4c5368ac30b52 0xf2418f805d00aa 0x9b40068007025e) (w 0x9de31f82768537 0x55449685570025 0x34003812f0792 0x194c3dd456384da)) (q (w 0x119c1c745a983c2 0x1c0978bd708cf 0xe840b8829b001a 0xc7c13683c90736) (w 0x78413b82a48c13 0x19063758a2284ef 0xc7c1458a6708cd 0x1c097826d0536))) (q (q (w 0x1822233c3c9001a 0xa6c23385630726 0x2aba1c9c31f0516 0x119e0068b7105de) (w 0x119c18f828b071d 0x1741368399024e 0x1c09783930fca 0x49c5eb83c9001a)) (q (w 0x341e483930732 0x84c5b7428b84da 0x17414d87e48727 0x34003812f0792) (w 0x119e1da88e48537 0x17e42b1c7371521 0x25fc55988f9124a 0x77c37586088e93)))) (q (q (q (w 0x9b414d83c9054a 0x18244a287488f73 0x24cc3dc88ab17ae 0xa9415181df03b2) (w 0x4bc136829b04ee 0x9de1e4800d000e 0x4bc13b84451b3d 0x1c6213bc00d000e)) (q (w 0x42c079444596ea 0x8740078ce506c2 0xa6c1c740f38d9e 0xe4c0068007025e) (w 0x8740e081df0792 0x2f5c18f826d0b4e 0xf24006826d128a 0x27144018b188217))) (q (q (w 0xd12097c78d1366 0x2b7a14dc34d0d22 0x2f5c3da43458e66 0xe4e52189c2869b) (w 0xedc67389dd1501 0x1d261bb8a5a8c13 0x1ed60ce85530b25 0x1ee62ad85470025)) (q (w 0x179c2f486b1134d 0x1eee26384cb1b1e 0x31023f2c73d1219 0x276243dc1d115aa) (w 0x1e7c3ca48b18bd6 0x24be4e38ae2925b 0x258a49ec1d11882 0x191c4b087bb1162))))))) (q (q (q (q (q (q (w 0x4342ae84ee8f77 0x1342298ba50346 0x1cc247825508e2 0x1ca44b5404d892e) (w 0x1e8c1c483eb0802 0xc1c37084c90996 0x14d42c7410d875e 0x201c3808c091163)) (q (w 0xdc41be88ef021a 0xebc43d88a1009a 0x189c26284c9060e 0x1364b389610dc2) (w 0x2d6452387a51931 0x1cbc36b410d86ee 0x2e2c2868958928b 0x3c435a894512d6))) (q (q (w 0xcdc1bc836b10c2 0x43445085ef00f6 0x191c4b0804d11ae 0x142c4ac404d92ce) (w 0x179c3668949021b 0x1eec48d804d12c6 0x6e40df82910532 0x3c00381bd0366)) (q (w 0x132c482828104fa 0x984263807d0932 0x1ae44a2404d92ce 0x350a140c5f9037b) (w 0xa044b586f10d8e 0x134477896312ce 0x228430186888503 0x16ac32b82910502)))) (q (q (q (w 0x1264262848f0996 0x32dc6c7428192c6 0xa6624c86470bfe 0x363c10c8bdd1141) (w 0x2d844b586b30e5e 0x1acc55884cb0992 0xa045b0896b0e5e 0x25844b384c90996)) (q (w 0xa064b18299009a 0x1aec14cc5e9134d 0x25ac35d89448f77 0x17a426484cb16c2) (w 0x13242658bc2930f 0x27662f48944936b 0x23bc4da896b0d86 0x269c48d4a47930e))) (q (q (w 0x261c47786c3148e 0x259c02682810bd2 0x291e2f589a6930f 0xa4614889871705) (w 0x261e30282fb1705 0x261c557c90d1141 0x2aee4da896b0e5e 0x277657c89dd15bd)) (q (w 0x1b5c562c5f11291 0x246c570c73d0d6a 0xa0414886571576 0x12642478967009a) (w 0xa0635a89aa809b 0x363a148c5e913ad 0xa044b18abb8c06 0x132c3a885e696db))))) (q (q (q (q (w 0x258a3a8c5e9098e 0x1d463a88aaf955e 0x2db43a88d8f155d 0x1ed63da88808ea3) (w 0x25ac557c73512ba 0x132424784cb1786 0x2db624b8499098a 0x25ac4ae8b0f0219)) (q (w 0x2db448d87370e82 0x1d444a486eb0996 0x9f413d8cb7037e 0x1264026864b1862) (w 0x25aa026c49700fa 0x1b5c47787371282 0x16c43eb87911a0e 0x1c320dfc1d50766))) (q (q (w 0x9ee03d833d0282 0xce412582511705 0x9ec0f584770152 0x6fc46b83130742) (w 0x1bac2cd86b50bd6 0x1cdc36b40a99236 0x1aec125c5eb037f 0x13242658b6112d6)) (q (w 0x123c1e6888084a3 0x23ba3a8c4970932 0x1e441d98d0704a2 0x7542f585b10fae) (w 0x2abc4eb42518b36 0x94448d8bc312d6 0x132424784cb0bd6 0x94624b8499098a)))) (q (q (q (w 0xe8413d81db0151 0x1bac12888d70626 0xddc0a083388153 0xc4c1d080a913c2) (w 0x1bac3a8825111ae 0x2182054c62700f6 0x7ac23b8a490a26 0x5063a48377066e)) (q (w 0xeb4128cad50b61 0x166c13dc30703aa 0xc446a18d2e8ea3 0x235c4ea81410d42) (w 0x5064a489050ea2 0xd9423bc0a708ed 0xcdc19c8d2f03d6 0x1d263a4837713aa))) (q (q (w 0x1b943a4827b11ad 0x166c0a086a70d36 0xf64440427b920a 0x28c417d85e904f6) (w 0x1264262848f0996 0x2aec4b18627092e 0x17ac49785b084f7 0x25aa3a4c59b03aa)) (q (w 0xd0421687290ac6 0x1f403d84c90996 0x4322b1c5eb1236 0x1c4c21783610da2) (w 0x350a086c07d00f6 0x4344a447518d96 0xdb4188875112d6 0x1d2446b856311de)))))) (q (q (q (q (q (w 0x2aec4b186270e0a 0x436482827b1236 0x1ac4365824b12d5 0xd9401584768e0b) (w 0xc4419c8a5b066e 0x1b946a1447786da 0x146028878c925f 0x1d2446b49d5864e)) (q (w 0x258c313870508ee 0x241413d891b1576 0x158c477410d821a 0x30c4054827b021a) (w 0x258c02684970932 0x1cf44ee410d9576 0x11de570896284f7 0x259c4c3891b1576))) (q (q (w 0x43424c848f0cae 0xfdc60e410d917a 0xf7c4404705860a 0x123c3508749866e) (w 0x275e11d84970932 0xc4418a85dd0449 0x131c03e84cb0d56 0x2e0c11d89d70e92)) (q (w 0x275e24b8499091e 0x158c47783110e91 0x180c11f89630152 0x10d424b8499091e) (w 0xb443e6456393ae 0x180c10c8b8311de 0x1acc39b89ab12c6 0x2a44b14749840a)))) (q (q (q (w 0x1ca43a886c7085a 0x132c4b5810f125e 0x1ee03e807b0992 0x90612482411705) (w 0x1ec2b1874911ad 0x126424785ab0cae 0x1ee21a8241117a 0x23bc10c8ac512c5)) (q (w 0x1cf435989dd134e 0x25ac5bc84768493 0x2e0c16884c70492 0x30c46d183b70c0a) (w 0x125c24c807b12c2 0x43445e804d0c4e 0xcdc353814080f7 0xeb44ea414187a6))) (q (q (w 0x50446b81d5060e 0x8fc4b180a9120a 0x258432b85e90c06 0x246c17d89870d12) (w 0x123c265824100f6 0x1343138499098a 0x23ba03dc10d117a 0x1da2054c9630432)) (q (w 0x2de44b1410d819a 0x131c35986b512d6 0x1ee03d88a08283 0x2a2124c09f0695) (w 0x29ba054c6b50d72 0x2d6464c829d028e 0x1b5c39e891b079e 0x1f40398225000e))))) (q (q (q (q (w 0x180c2f482410152 0x132c2628689047e 0x1b44502414785e2 0x51c285833792b2) (w 0x51e4a484c70992 0x1d942d7847d1375 0x166c3ca87990fa2 0x308c1de844a88ef)) (q (w 0x25ac3dd82471236 0x11dc2f283eb0e52 0x132424788ef060a 0x2a410284970932) (w 0x180c4b185e90482 0x132c26286891292 0x1064394424185e2 0x1cbc48d896b08ef))) (q (q (w 0x158e26484cb0e7a 0x132c2628ab10d11 0x51c46b82410ac6 0xbc402686270152) (w 0x125c3258d9f1142 0x13603d864712c2 0x1ad4054c5630dad 0x258455d89630bd6)) (q (w 0x15342c941478c8e 0x257426284c9033a 0x126424788810e76 0x17ac35a86d7092e) (w 0x191c4b08abb12c6 0x1d2639e8a908483 0x258c2f582411236 0x23bc32389611576)))) (q (q (q (w 0x367c02688a1028e 0x13603d84970c96 0x8d203dc3b50689 0xedc13d414783a2) (w 0x17cc4a2424185ae 0x1eee0d18502868b 0x21823e6cbcb17ed 0x25642868bf70f76)) (q (w 0x258c2cf85dd0d9a 0x50426384cb068a 0x1cec281895c868b 0x1ca42f984470dae) (w 0x25ac5bc89630d12 0x131426484cb068a 0x258a0a0c141098e 0xd162638b790fca))) (q (q (w 0x23bc4b186cf16f9 0xd144b589dd0fca 0x246c16b83b70e7a 0x190c45e89670282) (w 0x189c26384cb0c8e 0x17e46394141809a 0x1340a08961068b 0x256435b86d69143)) (q (w 0x1cb4110835d0a0a 0x1b1c35186a90b4e 0xa044b18b691b1e 0x132426588a112d6) (w 0x17e411384c700fa 0x1416026814112c2 0x1a244b3864b0601 0x132c48d85050e7a)))))))) (q (q (q (q (q (q (q (w 0x89c03e8073098a 0x152c2c74073809a 0x301c03ec4c50992 0x132c34482f50cae) (w 0x1cc24c84c5091e 0x132c23b40738282 0x1acc05441418992 0x2a62f4814112d6)) (q (w 0x26d45ca830d1209 0x1b24681414191de 0x218428689590603 0x1cec4b5895d0f76) (w 0x23bc35c86d70e5e 0x17a426389670152 0x1ed460340a980e6 0x1314264848f0152))) (q (q (w 0x25aa054c4970932 0x141635886b3125e 0x1f603e8a3d12b9 0x123c14186570a0a) (w 0x179a450c5e90932 0x1d445c586a306ba 0x258c47789590e52 0x1ad435c86b712d6)) (q (w 0x132426586b10d66 0xa646cf4751898e 0x1cc3a884970c96 0x22f246bc0a91236) (w 0x2a448d88d71142 0x1d444d340a980e6 0x235e3a886d69143 0xec43ff88b10e01)))) (q (q (q (w 0x50448287950dc2 0x158c4b5895d136a 0x132446b872f0e76 0x259c450891b098a) (w 0x191c32185ff117a 0x89c03985e90152 0x316a026c627009a 0x13243e64073818a)) (q (w 0x259a054c7bb098e 0x143419b41418f6a 0x316a19bc4c70992 0xcdc43044c781a6) (w 0x1b5a054c91b0152 0x1ae42f483378e76 0x91a2b1c0a911de 0x17a40674247861a))) (q (q (w 0x110c51047b58d72 0x132c34384c90e52 0x25aa3ddc4c5009a 0x158c4b387bb0f6a) (w 0x158e05488ef1236 0x140a3dac6b913b1 0x1ed44b58729088e 0x50447784c90996)) (q (w 0x2a42b1895d0d0e 0x1314264848f0996 0x246c02684970932 0x5060f28b588153) (w 0xa62223c2090535 0xf0a247c0a90ea2 0x1d6c3a641f383e6 0xf3438840438086))))) (q (q (q (q (w 0x17a403e43c38aa6 0x2a424789670a0a 0x2a63688b3680fb 0x123e188836f0671) (w 0x13426284cb0d01 0x3841b2404d80fa 0x125e2f98a9080fb 0x1266188836f0675)) (q (w 0x882262c1ed1515 0x31452f41b98372 0x132e064833e8993 0x1d0a281c4dd08c1) (w 0x7ac26545058a6a 0x115e3d984568ac7 0x1c3a3a8c3ed0875 0xf0438543cb8796))) (q (q (w 0x1ece18c83648eb7 0x15642a185551101 0x155c2a28c768f6b 0x127c2a187bb9116) (w 0x2c42328a728f9b 0x16943798d9a90c3 0x1e2e3c583269143 0x1a44273886109d1)) (q (w 0x14ac35748618d1e 0x24c04c825c9163 0x29a44d48090917b 0x2a1c65548d78b3e) (w 0x13a2477c4e709d2 0x1902016c4e7005a 0x180446b4641879a 0x2416011847091af)))) (q (q (q (w 0x261248dca691639 0xed443b492f96ae 0x11b427749499116 0xee445a495981a2) (w 0x5624aeca97124a 0x17414e8bcf0056 0x258e56d84fe92c3 0x53c0ac8527026d)) (q (w 0x231c1dc898492cf 0x119e23388f892d7 0x1fa4c3c04d133d 0x134420407f809a) (w 0x267e0268a6c9083 0x2a4a419c04d1065 0x13458449ab809a 0x26ee02689ee936b))) (q (q (w 0x26fa4eac04d140d 0x13457649bf809a 0x27660268b6493af 0x2f5a4eec04d14c9) (w 0x13454d49ef809a 0x21d60268874940f 0x2b0a510c04d1541 0x1342154a31809a)) (q (w 0x297e0268a668857 0x3032532c04d1731 0x1340094a67809a 0x24ce02689328027) (w 0x1f52134c04d04d1 0x13400847d5809a 0x2602680088023 0x2bca534c04d1895)))))) (q (q (q (q (q (w 0x13457f4a6d809a 0x2a2e0268ae494e7 0x3422549c04d1919 0x1344144a9b809a) (w 0x2a860268b869053 0x3362557c04d17a5 0x1346aa4abb809a 0x2b160268d249587)) (q (w 0x34a256ac04d1a55 0x1341b34ae1809a 0xa2e026828a86cf 0x2d7213bc04d04ed) (w 0x1346dd4ae5809a 0xe3e026838e95db 0x2972579c04d1b11 0x1340854a5d809a))) (q (q (w 0xd36026834c8217 0x170a026c04d0f71 0x523dcc6a90c4e 0x2ecc4474aff8642) (w 0x36450f4b09971e 0x1e0c3ff8cf4966f 0x177a5abc68d0d22 0x6c41104b5d8cca)) (q (w 0x254c52288b896c3 0x25f42a9888c948b 0x2db60878a2296cb 0x2dbe01d803d06bd) (w 0x13ea57dcafb0b29 0x19a403f4b7188f6 0xec01f850096eb 0x2e0e3598b5296fb)))) (q (q (q (w 0x2e1e07b86b30ebd 0x31b25c5c0f717e5 0xc643574b8f8c72 0xe9c233890f1566) (w 0x4c3e44b95876a 0x2e8e28888a49733 0x25325d9c4231359 0x29c06b4bc38bfa)) (q (w 0x11e45bc8970979f 0x29c0a480d697a7 0x293c016870d0b22 0x15c426c854b139a) (w 0x4bc19349cd8dca 0x2ab618c8aac825f 0xc944a989cd1295 0x2f5e28986b701ee))) (q (q (w 0x2d5c26987ab15f5 0x199439483eb0856 0x23ac26c857116fa 0x2f5c1da894b12a2) (w 0x1ad45c58b870d62 0x1b4c28986b90d6e 0x2c3a369c513122e 0x155c4ac4afb8cca)) (q (w 0x11ac32985c892b3 0x2d5e2d186ae8b93 0x29d25ebc66b14e9 0x4c22e4be18cca) (w 0x11bc23584a10022 0x3006287895097ef 0x7e2601cbe11759 0x4c00a4c078012))))) (q (q (q (q (w 0x1fd2604c0110012 0x303600480110026 0x106453a8d410cd6 0x1ad43588bad12e2) (w 0x13644304c1b8d6e 0x25c2430c9750a96 0xefc09b4c1d9806 0x2b12611c15902a2)) (q (w 0x2f9c6538be50a92 0x106c07889bb015a 0x2b0420c841d0826 0x3c62b88a4f16fa) (w 0x1adc35a8ac11839 0x3c626c80f0983b 0x1b4c5c58c1d170d 0x26ec4ed807e983b))) (q (q (w 0x106c5d688270ae2 0x2e1c60e8419083a 0x307635c86d31716 0x307407885491835) (w 0x2e1c07b83250d62 0x2f4a078c6d31716 0x1adc5c38bd38d6a 0x1bb45fb8ce09837)) (q (w 0x2e1c60d80f10dde 0x2fdc57084ea9837 0xc9460d85490a9a 0x1bb43528b8b01ee) (w 0x3c65c380f10dde 0x26ea5ebc6ed17ad 0x15c45a78b710cde 0x2a845df4b4f8d4a)))) (q (q (q (w 0x27145e689b50b62 0x1e343538665099e 0x1a3c348832b1806 0x2f5c60685f903a2) (w 0x350435a8971175a 0x20a2195c6b70d62 0x2f3454a8aa1043e 0x1a94332839f1506)) (q (w 0x2c423c8c030d4e 0x25bc5eb8c0d0656 0x35043598bad12e2 0xcae35b86b50d62) (w 0x2d8c0ce8b4f15c1 0x1ca43768be716fa 0xcac2b88ac109b2 0x1ac46a080f7064a))) (q (q (w 0x20a62b88dbc873f 0x2e2c078839f170d 0x276c510439f8da6 0x2eb441385711376) (w 0xe7c20c841b0d72 0xe7e3698b8b170e 0x24008845f1409 0x1bb44dac54915ca)) (q (w 0x350419585711582 0x19ac391432b8d62 0x14f44ddc9b50dda 0x10645d688f70ae2) (w 0xe7c35a86b90656 0x1ac45c580f1170e 0x20a45d180f18da6 0x22a445188930832))))))) (q (q (q (q (q (q (w 0x22b435a86b70d72 0x3c635986d301e2 0x1aba195c31d1841 0x2fdc2e2439f89c2) (w 0x22a610a807e8da7 0x276e10c832b198d 0x2a86211831906d1 0x3022570c12b1811)) (q (w 0x11e42f04ae58aaa 0x2dc62898952969f 0x167c4d489db0d5d 0x19945a749db8c02) (w 0x1bb45f24b4f8c06 0x178c6ac832a9747 0x2f825dfc6ab0432 0x1adc4b84bcd8d4e))) (q (q (w 0xf6455d4bd78d6a 0x151c2ad86bc9577 0x30761d3890e9837 0x2e544928c8911f9) (w 0x1a8c35286e50de2 0xebc4834b95864a 0x944394c2192e6 0x21cc1ec8024986f)) (q (w 0x3074492402591f2 0x32241da88fc983b 0x2c3a60ec325183a 0x19942f047e38fc6) (w 0x14f44da4c4b8c06 0x322c2d28d73136b 0x180c26c8b7d0bbe 0x2e2c07882190d62)))) (q (q (q (w 0x15c426c8a4f0cca 0x3c410c8b8b169e 0x180c3f140f1970e 0x1ae45fa47e38cca) (w 0x2812078c0f101ee 0x2f5c2b886b108f6 0x3c60788b8b166a 0x215a59acb6b1065)) (q (w 0x2d541184a999532 0xac12a42318876 0x12469d811914be 0x33c452f811296ab) (w 0x8641af8365177e 0x1cb25b5c04906ea 0x11408e4b878af6 0x1a3c3488ad698b7))) (q (q (w 0x356c2158a0695af 0x31d610e85e298db 0x2cd637883c91669 0x1a0a641c6ef17ed) (w 0x32363408c898132 0x13fa655c55919fd 0x1a9c35283630e3e 0x2b560048ad499a3)) (q (w 0x366266cc54517ed 0x4c3f64835906a 0x1fa678c0090022 0x12c03f4cff8326) (w 0x340e08b811d01ce 0x1942684c0111031 0x85c03f465183d2 0x348e04c84d49a1f))))) (q (q (q (q (w 0x1c8a04cc09900fd 0x1b72692c6ef0aee 0x3a454e46dd8c06 0x34ae0118d5c9a53) (w 0x34be0cf818d00fd 0x171a6a1c0bb08bd 0x1cb26aac46f03ea 0x1bf26b9c6ef0aee)) (q (w 0x1bb45734a27944e 0x13a45e88bf695cf 0x8641b34d8989d6 0x1a9c0728a8886cf) (w 0x1ca26c7cbe113ae 0x366e22889d70af2 0xd7a575c46f15d5 0xd926d4c3750432))) (q (q (w 0x36c65578daf8656 0x1fa26d7cdaf198d 0x36de59e83650636 0x36ba6ddc6b316a1) (w 0x36be1ba821916d6 0x1a0c10f80990d01 0x12f432f8d0b0c6e 0x13fc2b9856b1952)) (q (w 0x17fc074884909b2 0x2cec3588dbb12fa 0x3c443686b712ea 0x2dac6d840998d66) (w 0x1adc4304db18c06 0x26040e885f91706 0x13ba430c6b30132 0x200c37f85350f12)))) (q (q (q (w 0xc9c39e84651366 0x2184497898515ae 0x1a3434885f903a2 0x260449380f110da) (w 0x36da04cc6b30132 0xdd410c860316d6 0x22b2430c0e91092 0x2cec35888610132)) (q (w 0x1adc4ba80f110da 0x29641b240998d66 0x1ac469080bb0656 0x1adc4ba8b3b01d2) (w 0x3a469d81170d66 0x2641b986b712ea 0x1acc078886d1676 0x2646c38b828133))) (q (q (w 0x26635980f110da 0xdcc697821f14c5 0x1ca41ae8cd090c3 0x19942ff8b0f0bbe) (w 0x1ac42cf8bf30ae2 0x89c19283850132 0x1ae442986b710c6 0x2ecc42a438581e2)) (q (w 0x1e441938ae31532 0x214c42b80990d22 0x29c252cc0f10d72 0x2a6439e86ff0a6a) (w 0x2fcc4e684d910d6 0x2f142fc8a59100e 0x215c431838510ce 0x3c4192868f0d1a)))))) (q (q (q (q (q (w 0xe1611380990d6e 0x273604c86b717a5 0x1c7c6c48ce51a85 0x13fc19586af0dda) (w 0x2bac2cf80e91a42 0x1ac404c8db509b2 0x1c7e4e683850d72 0x30c02281930229)) (q (w 0x108c65d883314b3 0x30744a4895d108a 0x2dae35c8db294c7 0x247c5c1c50f122d) (w 0x143c55c887c9767 0x2ae44424bc5870a 0x2f164c98385178a 0x2cd25e9cab9110d))) (q (q (w 0x31c2118bc90f76 0x252460e895d108a 0x2cd61d283b508ce 0x11944018ceb09dd) (w 0x7441938ad71366 0x1a34348894f12a6 0x1d04063850f18ce 0x31c4434bc9910e)) (q (w 0x334629a84ef1977 0x26cc23288030dfe 0x1cf40e8832715ae 0x2f240b7897b12ee) (w 0x2cd4113868d0d22 0xe1404c86b9178a 0xed4531471f8e3e 0x1c7c5d94a63972a)))) (q (q (q (w 0x350432a8c0c8e3f 0x154c14684230786 0x2eb444188bf120e 0x1dfa32ac6b70d62) (w 0xe942118aa30a82 0x15063728ac1074e 0x21cc60d89d50b21 0x19ac3378541104e)) (q (w 0xe9c32a85710e46 0x1b9435c86b10766 0x74412845418132 0x189c4e6896f0bf2) (w 0x1adc34786911372 0x1c7c2a080990dca 0x241344541870a 0xfc4ea8be70a9e))) (q (q (w 0x15c452784fd09be 0x14fc2a786bc84d3 0xec07489d517ce 0x1c8c335866f04d2) (w 0x1ac437285410ae2 0x1c7c1c280990d72 0x8142d385e684d3 0x32c05d82350fea)) (q (w 0x11e44a584ef0906 0x2d2440186ff0a6a 0x1e344d984650cca 0x17e40e8832715ae) (w 0x1a4435889cd12de 0xed404c86b70d1a 0x150635b89730e7a 0x119e23380e914c5))))) (q (q (q (q (w 0x3a452786a515f5 0x2642a086558ae2 0x1ca452f85908eff 0x14d433285ff0d06) (w 0x200c37e86ff0c4e 0x1a3434883271366 0x1ae441380990ae2 0x1bbc00948738e7a)) (q (w 0x16a457d89b98dda 0x369426c8aeb1002 0x349c2cf86b10132 0x23e411386b910e6) (w 0x1c7c2a084670efe 0x1ae404c838504d2 0x163a439c6b10d66 0x1af429a89cd899e))) (q (q (w 0x200c69286ed0dfe 0xc9c4d9866515f6 0x23e447a873d03a2 0x15c423388730efe) (w 0x1a4435882690a82 0x26435c86b30d1a 0x2392134c71f070a 0x1c7c134891d0caa)) (q (w 0x26435c86b7070a 0x1cf43a0897a84d3 0x240098d08870b 0x15065b588f288cf) (w 0x1a460788bed10c9 0x1af61348c030131 0x124423680cb1255 0xd8460680e1043a)))) (q (q (q (w 0x1a9c37686ef0eba 0x2dbc35b86b10d7a 0x9a420c869106e6 0xf5444546bd8132) (w 0x2f343ae471f918a 0x1ac420c86bd01d2 0x150434882690132 0x1cec43545418d72)) (q (w 0x363c22846bd90ca 0x1dfe1b98b6f0346 0x68c5f38ca71375 0x1ac45d688530ae2) (w 0x2642a086b901e2 0x20a4431487384d2 0x150443984190efe 0x26435b80f104d2))) (q (q (w 0x15062aa846684d3 0x117a3bfc5f710b9 0x20a60748d2119ba 0x2cf41b286ad0636) (w 0x8645a7809890e7 0x26ee35b82691146 0x9a44eac50f1139 0x21ca52fc269114a)) (q (w 0x1ac434880e906ea 0x36d452f82191376 0x195445146918d72 0x26435b80f1109a) (w 0x1f8a32ac69104d2 0x1a4432a89bb0432 0x1fa32ac6b10132 0x1ca435282c91616)))))))))) (q (q (q (q (w 0x180c57d87e3135e 0x224c41385710cca 0x1a4432a8bad10a6 0x3c4358809904d2) (w 0x11ec69040998d72 0x3c44348bd704d3 0x1ad435c809911ee 0x3c60698ab68133)) (q (w 0x337a32ac5a718e9 0x258c05746918dce 0x1ac618e84e101da 0x54a439cc851929) (w 0x107c1b448f7809a 0xea24b1c6cf043e 0xea60e58ae31486 0x26ee05b80c30fe9))) (q (q (w 0xae615c872b0e29 0x13a521c6eb0e15 0x1bc0b581130042 0x32f460e88de94bf) (w 0x237c1db88ae94c7 0x1b3c69f4a97952e 0x2b5e31c8c329547 0xa8a57dc2d7087d)) (q (w 0xb5c21d4b0b93de 0x151c0a94b358766 0x1bac31e804c969f 0x15c009463d879a) (w 0x18f40ac8c4700af 0x7ec0db86af09be 0x5620dbc3cd0dd6 0x23dc026812b00ae)))) (q (q (q (w 0x107c03f81b71946 0x2b3c00686d106a6 0x30b2026c3cd0dd6 0x20c0c240578c92) (w 0x6de0c3814e8107 0x7ee0fb81e30029 0xd7a1a9c6e3189d 0x33fa31ecb6f1152)) (q (w 0x64c08948a9830e 0x118445b48f78096 0x44c0c3807e916f 0x2dae02480c311ee) (w 0x2e560ed81eb0fe9 0x525d9ca6d04a9 0x9525e2c1db03d6 0xbbc03f4bc9842a))) (q (w 0x2f360ec825505c2 0x4541b48d39009d 0x1e403781871a92 0x2ce44ec84fd0d5a) (w 0x61e07486d108f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2251510887994791519974630409420804),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(18,106115086909494),(22,14765670533),(32,720660063086346249),(33,1582206226354241226135316910358532),(35,8560118007651766509701),(38,189336717151523202832636781688873266266031283271606420),(39,92368641532036),(40,1391671665398423588),(41,22838394147670992534588661047346903572227323732101),(43,9335119983066211582004),(49,36724142580370994075939993579588624529),(53,14942214005766452543494),(57,869295345544437913),(61,14020097521898660306997),(62,74355727132375418844422291),(63,95668115996806),(65,237708063293524588112805699590),(70,130857454641328),(72,70124486700667224745771140),(76,974901),(84,7932955736791659724953),(85,117659959255191),(89,8052879221495280078494403244793862),(90,19948530510336330769154052),(94,1148553157863170223),(103,69826908061793),(110,11437373172956055093273),(111,3456776133339972999802994985281808532812906500),(120,139102650802333),(121,571992982691782074273155522718),(122,963870386419851410),(133,8523238035801056239773),(134,8449437547607220232326),(135,16980598910),(136,7121289991997915218074),(144,9408708775686597656746),(151,2596457946922069666592843519901732),(159,846779546632364180),(160,7121289988699246108820),(163,89464348029142592689324040),(173,6491148538203333280464840870477855),(183,1026943871617933408),(192,980472087565787576298069237766),(194,237708063293524588112805756934),(195,5152301559453374385231085637410964),(219,56825380293652825009979532),(220,819750801170038951),(221,9224480046622017118371),(222,69827377823799),(223,69826908061761),(249,1031427131153162388),(253,8449617691592382103648),(255,1026919682362613907),(256,4706083584322330994628697533776004),(257,139102919360660),(262,10847144907794660253730),(263,102263239450682),(272,819750800968704162),(273,1035923583082487970),(274,1035927981531652258),(276,8782600306696940385536842815414313),(280,29233333591775699647546002088990824835150340456456),(288,38388006945207401260097577),(291,1396185707433091110),(292,93696104699460626340290579),(293,572022030775132225),(296,267426484283635808378470940708),(305,544755279439118144216222564484),(306,139104999809212),(308,126458267099289),(315,842268249014116476),(317,38388006945207401595723824),(320,8590778469),(325,102815948365981),(326,1139539913106366621),(328,15637413991),(329,13134568225872584187940),(331,135804786811033),(332,128101494210625),(333,1396149973036613654),(348,519972726879294643526573485491114769743938),(352,9372008967614943248592),(355,131403183644834),(366,193133457167108237248782532614),(367,14905257468874591666192),(384,9408852905718818717848),(405,109413689352324),(406,93091900251240875354857492),(411,68727396434017),(418,70377267830825),(422,61964385010237664622903430),(425,115457138711701986000511035),(431,855785096552431766),(435,609136321915757308587025834118),(450,138553498542145),(455,539798683283568282616250826892),(457,1445688469426184212),(460,855787295844155546),(463,9224480046622352752787),(465,1148520721598988442),(468,38690311993429270745948201),(481,1139540463197839517),(485,9335178530961013301421),(503,819738703655927832),(505,29231460138606606613491561500529595240716333088774),(506,96718788372538105631531039),(510,119686534117683002794442758),(511,124826092412250233525387314),(517,2555776748051376657561661292544006),(533,1148522920622030982),(540,96716463916148333144834080),(546,63475626803869921463262871490948218903),(547,11437445230550092947478),(555,218258830065735),(558,887298196832829572),(559,109412279795844),(560,950348591616016516),(561,1022406185653944452),(563,1053962173263577112),(564,108203214751036999385817126),(568,125358017388676),(570,66497819940297229112336524),(571,1148548761762930871),(572,1753287),(573,1884359),(582,269902968788186869195566759980),(583,846777347407552660),(584,923326993851793540),(587,70375656841257),(588,824258248618221716),(589,986377388634980484),(590,1058434982672908420),(592,128657491853447),(604,609138438975003869461639118998),(606,1144042962843959422),(608,14093889002893577470031),(610,1139536614974202025),(611,106115154485405),(612,7121271974300132548761),(613,6936804533563036999813),(618,123159329734800),(619,1769964137351897106),(638,122060220711062),(641,116009349464196),(642,14020520861914176135228),(669,32040076413534073967444034),(672,9335106465120503660568),(689,6936804533563372544133),(691,12913153249393756520478),(692,12913288357382577635358),(701,1008928926708973726),(702,1144037465621479582),(703,1144036915530088606),(724,1031448573240516771),(740,1044961021390069924),(744,108203214782563847118823462),(752,1071984270166769830),(754,11437512784544503603238),(772,316951038063971032578514092077),(775,815240602996326472),(777,846777897163399315),(778,1148547112965374128),(781,465521676315952699018382164108),(789,14020102025498220527661),(794,123709823754400),(798,57430765657765662059315344),(800,16980074653),(808,9335097462319832473769),(810,9076843046385531412643),(813,1648378493627318318),(814,1648386740300103726),(822,9408965512754416304303),(824,1144045712696983726),(840,9335160516013486391474),(844,14056968488198980911154),(856,76775866352537744006348947),(862,1135030261601280024),(866,74356833937021490886369432),(873,8634121187518869880996),(878,1071986469189820585),(898,11437553318590417379366),(911,1135013221654036524),(916,140203706269886),(917,33551602663466231138893870),(929,14020102026598940377148),(930,14647012050793696116740),(931,1148522913172201523),(932,68726456590391),(933,945824880326280696911855312951),(934,14610172612439680614406),(935,15089733908562725355524),(936,96718788228420168709496880),(937,139648178307169),(938,765084727195193116863389728804),(939,14462598659850004201478),(940,3547447),(941,1139548160517480635),(942,74356059205296692592320662),(943,17046896766),(944,15385134061506068627506),(945,14794640053176776130566),(946,3481959),(947,869299193029795985),(948,8449437547607220191366),(950,28683330126454147512456834814838543505086860214290),(951,92366023991336),(952,10883930309550351187974),(956,3449129),(957,11400556238304780271652),(958,3547433),(959,83569930969112),(960,1144014369434083432),(961,3416373),(962,11437445230550361497641),(964,139648245604478),(965,316951038063930497432484724772),(968,3547445),(969,3383607),(971,3449143),(973,3449191),(974,3383611),(975,3416379),(977,3547451),(978,10805747849),(979,89070240825423),(983,3547457),(984,14499618272979467206722),(985,9076640358562769715350),(986,16980459741),(987,123709823385745),(988,1044961021792649325),(989,138554170384508),(990,15053020595190753755202),(991,3285359),(993,4259672485708717661722795028791356),(995,3318111),(996,89070240825416),(997,3514721),(998,14832853116),(1000,3416421),(1001,3449189),(1002,869292046472691846),(1004,3383655),(1006,103366442524819),(1007,774708206148550700),(1009,77078097838972098397413542),(1010,68726389481513),(1011,756693807639068712),(1012,1144003375592931454),(1013,13540261456164526620678),(1014,1026909785281298532),(1015,15237560108916392214578),(1016,89070912028804),(1017,1035916984536039526),(1018,963859390498111574),(1019,810737003167514676),(1020,8449410519962276364451),(1021,864780198695960640),(1023,3416445),(1024,819744202422255670),(1026,2596457951153310035264936822022185),(1028,3137845),(1029,2580789),(1035,47152018080079915230937104),(1036,729666712316706840),(1044,64987511265560223775137938),(1046,1134996176338190460),(1049,75564763632451740893315206),(1050,36890519250726862565056394988616843398),(1056,631419546219453162339865665670),(1069,9335043398780787884076),(1072,69822587350204539489927302),(1081,3501383072076922303766703468608220642710798359),(1082,9408708775135029731462),(1084,140204243247326),(1085,32644797613770723155132457),(1088,128657491853468),(1091,156),(1101,108312365498509),(1104,129208119943341),(1108,783714856385847430),(1112,9076816020391130185906),(1115,8117297056945496178820),(1118,8560230603689764896913),(1128,8080516166485946712196),(1131,609136323243927381095493075090),(1140,11437512784544503603222),(1143,1139548159980830930),(1147,55616823408919120069165201),(1151,9408708775136103604384),(1154,125358017388681),(1158,8590778409),(1162,120959433859220),(1165,609136323243927384943985213586),(1173,16845930644),(1174,2580791),(1175,9372081002112122069045),(1177,58337570675921678262050950),(1179,9408708775686597656730),(1181,62870636635070970534658181),(1182,32644797613773472336879657),(1184,1148521271623344298),(1186,69827377938536),(1188,1135012669683114037),(1196,13758603397),(1198,1135012670756855861),(1200,507612242114560930430376452229),(1201,8523238035801391882390),(1203,465521675725584822268471689356),(1205,9372080991117005791285),(1217,1387177408666705940),(1219,1013405584475791494),(1220,14362091606),(1221,1753185),(1222,15034138776),(1223,15033172055),(1224,15034138720),(1225,1835222),(1226,455615133428830169469295992983),(1227,886458763938104537795170590761),(1228,8523224525002375504008),(1229,815244452360765512),(1230,8301904132362797949085),(1231,869299743993495686),(1232,140204511649951),(1233,584365431650461100515561529484),(1234,10268876872),(1235,68727396433985),(1236,1044961022799323269),(1237,619026846056096037842839535750),(1238,140204712976574),(1239,1071984269763879057),(1240,14020102025498287636539),(1241,3449141),(1242,9076852050287862194391),(1243,1139548160517480629),(1244,140204578537635),(1245,7895936133009253769302),(1246,864796144299327633),(1247,1139540463466602721),(1248,11363649243207575085076),(1249,1387141674270367764),(1250,3481957),(1251,2924853),(1252,8707894628271988703377),(1253,2629943),(1254,123709958095053),(1255,2941285),(1256,33249445000048514215288873),(1257,9224480046622621188243),(1258,11275083816),(1259,106114751643782),(1260,76775866352537745013063830),(1261,75566940564456010616856745),(1262,74355727132375418508853392),(1263,14056995480657270898720),(1264,1139548159443738805),(1265,11363757329598632009764),(1266,3121461),(1267,11363649245956488470569),(1268,1044961022799421613),(1269,4237577201325272490634119473788694376672018477),(1270,8560158537849188417689),(1271,97318390186118),(1272,761188060813131800),(1273,11363649245956354228269),(1274,11363757354887399489581),(1275,11363464594523139973161),(1276,8707732492637753811089),(1277,128099816112168),(1278,846776247694688413),(1279,869299193029845145),(1280,732932745024293793421989322790),(1281,15436415081),(1282,135254830145734),(1283,609123930057148854766536884358),(1284,14765203603),(1285,9408965512753543913655),(1286,14020592919508079820860),(1287,8818611144054810575008),(1288,1753240),(1289,886400735498763035597200613417),(1290,1139548160517439645),(1291,100065961246871),(1292,9076870067985375895718),(1293,93397747389617557686108270),(1294,3383679),(1295,135254360244374),(1296,1148524020670529670),(1297,139104999669917),(1298,123709152272532),(1299,2596457951153457622729977198247972),(1300,2150158270771006118235229424582662),(1301,945824880326280696910781571127),(1302,1112492474403037337),(1303,9224480051569819533475),(1304,1148522920890466438),(1305,833265447134036008),(1306,1071986469257093289),(1307,837758600931737658),(1308,801725406134829203),(1309,8449631210636796018820),(1310,64878166155329),(1311,56631627620417),(1312,1044961021792911524),(1313,139104060145851),(1314,9224403464531858751532),(1315,563014831520391233),(1316,869298094323474579),(1317,846777897163366547),(1318,815249399424925843),(1319,1148539965200285846),(1320,309517654655852345188011106340),(1321,14765744276),(1322,139104999669933),(1323,1031427681110368419),(1324,707149264204210309),(1325,846777897163497635),(1326,869292046204256390),(1327,472948711793566728079870705812),(1328,8560158545546373832840),(1329,9298023806544730660925),(1330,869299743725060230),(1331,58337570702943275355152518),(1332,7121289989799294533766),(1333,869295345141883030),(1334,97318121750662),(1335,465518653890705178656339263620),(1336,544757089728474773761334616100),(1337,69822587350213885338714246),(1338,1148555359906439351),(1339,1603338098971279396),(1340,1387138925356941332),(1341,9076626847213192241302),(1342,882806694182420628),(1343,14020102025497213886517),(1344,114852675801898520173576237),(1345,1148544911861596326),(1346,140204713017564),(1347,139104999809221),(1348,9408668240540568117398),(1349,139103792046268),(1350,6936791021115491508372),(1351,1062977070912282820),(1352,8590786615),(1353,77076142272406910624071814),(1354,130306222432404),(1355,1135006073687121981),(1356,9298023787845046935576),(1357,869290396399935622),(1358,9076667381809868628118),(1359,8560118009301034098824),(1360,9408947465916823945366),(1361,1040432681274597526),(1362,139104999710877),(1363,14020102025498287677499),(1364,74355948493304303560343689),(1365,15235514516),(1366,9408947465916891193494),(1367,628947897159989207148763996310),(1368,15637414006),(1369,138001259675772),(1370,14765711508),(1371,139102650605716),(1372,139102650605721),(1373,9334921796641772249222),(1374,9408947485160425111702),(1375,9371810715761507786807),(1376,1148555359034204350),(1377,1044961018974019717),(1378,619044377214654560521313239220),(1379,14647012061241271173124),(1380,968371786755547283),(1381,1062977070777532579),(1382,1139516821281636376),(1383,75564800543959785789448349),(1384,1396185707433091094),(1385,725165861937872960),(1386,9408893443614365548630),(1387,139104127500332),(1388,94905362591999278646181930),(1389,139653010940059),(1390,837765198806908986),(1391,14020102026598940508220),(1392,70730425507637967457575008),(1393,1387144423317872676),(1394,9335106466769972969568),(1395,1148553160682168510),(1396,77078097843478997297979561),(1397,125908175495301),(1398,9408708775686396182662),(1399,129208187396292),(1400,125908847050957),(1401,1139538264443068597),(1402,139102315061396),(1403,8707908163813707686051),(1404,96718751605150747778801712),(1405,96718788228420167769858080),(1406,9408965512754617917659),(1407,8264983616569360810080),(1408,1108009218089869510),(1409,1108014716520554694),(1410,139105000005852),(1411,140204712960220),(1412,1026915284315185189),(1413,71333560112251040726876294),(1414,11437512780696078565398),(1415,1148555359906701527),(1416,11363757328498919055396),(1417,89464311009554755215458312),(1418,89464311135655545251635236),(1419,14020102025498287956028),(1420,7708197101385844351988185782779940),(1421,1396180759362289671),(1422,69823915520289693616095396),(1423,11437445230550093021225),(1424,74356870835014338048475289),(1425,1062976521021759651),(1426,1387141124380270633),(1427,119859250946199),(1428,128655344099495),(1429,11437512782895236112425),(1430,71334187369106840803901597),(1431,257522057164172485525500239908),(1432,8707903660214080315556),(1433,1139540462862180509),(1434,96718788228421267818389545),(1435,135254360244247),(1436,968389381894627481),(1437,17047142519),(1438,968375087236694163),(1439,1144013821423296638),(1440,129757876101284),(1441,74357461157846844609806505),(1442,986391134744920196),(1443,1387144423317872660),(1444,3481897),(1445,1004422576154566802),(1446,120960373629133),(1447,76472638611294281497002132),(1448,17046683745),(1449,17047486590),(1450,472948711830464716528180838533),(1451,9224480048271284650147),(1452,7121289988698977632404),(1453,846777897163571357),(1454,9408947490659057287334),(1455,9334921797192333541529),(1456,819750800968704165),(1457,16846127252),(1458,1144053408405110880),(1459,139104798605517),(1460,1148545463832297670),(1461,455614528965879823710009999493),(1462,139100838666366),(1463,104465954168967),(1464,16912449561),(1465,1603340847884836900),(1466,1148549307223376006),(1467,869299194036560032),(1468,140203236565190),(1469,1108007568553951255),(1470,135254360342663),(1471,10921089541962360733732),(1472,9408884439714182324393),(1473,12885696576),(1474,11275395177),(1475,5172633493308538213648956292317342),(1476,92369178140696),(1477,1835033),(1478,11363464595622852927529),(1479,1139541012483932224),(1480,309517654655852345188011122724),(1481,11437841569857289994281),(1482,7896021708000048857174),(1483,869298644482179126),(1484,8634058123374821933128),(1485,1108007019066613958),(1486,1044961021591421101),(1487,1108007568553484435),(1488,75566645439072129009426595),(1489,9408947492308190380210),(1490,7121289985950198505625),(1491,1071985917890527405),(1492,1148547111555825837),(1493,115457138711705835902058558),(1494,14362787959),(1495,11437445230550093045801),(1496,869299193298288797),(1497,55616823449457564566225030),(1498,1144019321196298385),(1499,1044961020786090153),(1500,1148547662922703024),(1501,1044961020786090148),(1502,130856716443824),(1503,609136625549169268745078964393),(1504,65893320078453872773988488),(1505,123152349528105),(1506,8264956589474239889504),(1507,8670825501388973645981),(1508,55617340003333672759754888),(1509,999917328065290393),(1510,455614226734465457947457683590),(1511,6641530511650326749316),(1512,1148553159742546110),(1513,16980304025),(1514,9224227824150619988131),(1516,1148539964797468849),(1517,93394020850040255082283034),(1518,70376663851049),(1519,70375522623529),(1520,1148555359436677303),(1521,6789181034780523896965),(1522,9224480051571094864050),(1523,1148541614803312800),(1524,9408708773487305949344),(1525,999917328870326406),(1526,10201341976),(1527,1245281),(1528,15033630816),(1529,1835160),(1530,12215058486),(1531,128658230165701),(1532,8191345281055680061594),(1533,11400619292548458135574),(1534,35665599345142918407176212),(1535,1008895387174584452),(1536,15435874401),(1538,963859390900879492),(1539,579421832369809290518511001762),(1540,1053965472738410592),(1541,869299194305028256),(1542,1053962173935091798),(1543,58337681405925716353351833),(1544,1148547663124029610),(1545,71333523232275341860118673),(1546,6235751686022798426260),(1547,6287965451343852906103033670590514),(1548,70124191552762045392953493),(1550,1135012671696379957),(1551,2251600032976984778332598683672619),(1552,9298122885730224545845),(1553,4462669912997070385232758757802124),(1554,11843079940439588315177),(1555,1139548708125474840),(1556,1053962173263740972),(1557,1053962173263904832),(1558,1053962173263806516),(1559,1139531664621731892),(1560,1139541013557887076),(1562,139102986404013),(1563,106115490037814),(1564,9224480037823776596131),(1565,9076870068535265927331),(1566,107599010100150317097525289),(1567,14093884482798926438459),(1568,13134568225872584024105),(1569,2941237),(1570,1139548159443640477),(1572,7121289990348714803263),(1573,1148544911861424294),(1574,1053962173263708200),(1575,945824880326280696910781620283),(1576,9076843046387409870887),(1577,1860053724232704050),(1578,14462679751585358856222),(1579,75566940325728392431321220),(1580,139100905971756),(1581,6789122479188067098757),(1582,815240603533221912),(1583,100067638698036),(1584,1139548708125704244),(1585,139104126533676),(1586,125351372816425),(1587,15301681193),(1588,1139541009933041716),(1589,16980123837),(1590,631423775762676315617599103120),(1591,1139548708125802560),(1592,139102986543292),(1593,8590975080),(1595,1135035763589218428),(1596,96718788228421268288036889),(1597,1062975419295498403),(1598,1148542164492017842),(1599,564532698138107373520033136656),(1600,1396215947962236935),(1601,1148555909394112709),(1603,106115557138476),(1604,1071986469257224337),(1605,1071984270166646947),(1606,130857723297937),(1607,115460643597584540325822526),(1608,127008962420909),(1609,12953559221),(1611,1076460377775333538),(1612,869295895300382880),(1613,255037713202853319576387919880),(1614,15235317908),(1615,1148553160010948806),(1616,887309743919513732),(1618,1148541614803345568),(1620,15101173920),(1621,139101375537305),(1622,1026941675414061253),(1623,125359091237068),(1624,2941239),(1625,272378244514438206082985115689),(1626,123709958094881),(1627,128654404575399),(1628,9224227824150619857043),(1629,1253525),(1631,139100838903866),(1632,139103590645886),(1633,14765416596),(1634,968389377598939159),(1635,9076838541686392299686),(1636,8671001134076987064454),(1637,6863004039872313966650),(1638,8707908163813372436644),(1639,16980336828),(1640,13154590813),(1641,1139514072300470316),(1642,1144036915530088609),(1643,139104060530876),(1644,1053968221718749341),(1645,139102919475348),(1647,9224480051571229081778),(1648,14765711556),(1649,74356870952116174965637269),(1650,1040435979809480854),(1651,96718788498638895332065325),(1652,38388006945207401595723808),(1654,465521676315952699018717667461),(1655,8560176560494236450949),(1656,1053967671761666148),(1657,1044962122512310441),(1658,7708078283925163014617222324068402),(1659,257522661737785269782520864790),(1660,14020102025497549692988),(1661,16577495188),(1662,869295893689606294),(1664,123709152469149),(1665,532369833900643925107808567430),(1666,14765670469),(1667,1387141674270367780),(1669,1108014716520554662),(1670,8560158544446459527332),(1671,8523156962210663760006),(1672,107598382910851808959569961),(1673,139103724937412),(1674,1148539965200285894),(1675,828749752879448200),(1676,8523220017553987543176),(1677,6752269527286323290248),(1678,1148555359705112759),(1679,21270224108095972384457102751944777764),(1680,118210789040281),(1681,123159329734833),(1682,1148553160883396823),(1684,74356870875548934120857753),(1685,1026936176983048329),(1686,767592343199765657278839406633),(1687,869290396399902854),(1688,8338788606713825362083),(1689,138002401026172),(1690,309503750385424125840228384794),(1691,1139536065151557836),(1693,828750302635278469),(1694,55616786528941771532140676),(1698,6789217065776431997076),(1699,1148555360443310255),(1701,8117513247870625562756),(1702,114852675801898520173617197),(1703,6899911045416557453465),(1704,9371761233896812986494),(1705,70126146975193350909526149),(1706,1062975421308838021),(1707,70124486732196270763475077),(1708,8560118009301034123397),(1709,1107986675685277831),(1710,125358419640452),(1711,7785341243557791547526),(1712,7785354760954011877510),(1713,77078245480485829914345686),(1714,1148553160883134647),(1715,1071984269696827553),(1716,9298023803244316696600),(1717,9076626847213796245663),(1718,1040457421293019305),(1719,1108007568553853107),(1720,1139540461855711389),(1721,9408947493956786774206),(1722,1112518865903722660),(1723,11400664367031531569212),(1724,1139548160450330797),(1725,75566534542408513138040986),(1726,92369782382724),(1727,529893954117149007195187331208),(1728,6789217068525546537093),(1729,6789217068525546578053),(1730,4706088536082561891598145462485128),(1733,5152276789468475225108085965226110),(1734,127008962355369),(1736,140204578537530),(1737,58336906516562834594365585),(1738,139104060399742),(1739,1062977070777794708),(1740,8191345281055680061597),(1741,631421359054780261523592052870),(1742,66499000599488434212601996),(1743,1135037412856406140),(1744,31133566412661804620914708),(1745,1135037413594972284),(1747,139105000054972),(1748,8523251546599669833878),(1749,8080529691580627828893),(1750,1058473471150669988),(1751,4990047236500454856520821634154630),(1752,2832529516448441512833582218197769554177998982),(1753,12214607926),(1756,1148553160145223870),(1759,139103993299132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471449,get4 s2471449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce25ebc3b315f5 0x10f2195c6ad0656 0x5ec0204b398b0a 0xb5c0e58bd70462) (w 0x8c639c890c8083 0x142445185cb030d 0x2f5e118886f0462 0x8c45eb80c710dd)) (q (w 0xf845b1870e97af 0x1cd4486470f8ab2 0x27725ebcbd7112e 0x3a408c8117011e) (w 0x17bc61e408f8da2 0x11ec5574c038b36 0x229260dc6d101d2 0x2432619c737121a))) (q (q (w 0x3144424c3d8e6e 0x2f5c619891e988f 0x339413b804c97af 0x64c08a804508be) (w 0x27644b1803f00fe 0x1b4407486b1030e 0xc643758acf0df2 0x49c0db4045879a)) (q (w 0x16c52c807f009b 0xed40858845105a 0xc644b183a5152e 0x1df43d78040830f) (w 0x9a44b840418766 0xc64022808e836f 0x141427440459326 0x22e4020880704d3)))) (q (q (q (w 0x17f436784d912a6 0x1364575404181d2 0x1040858c670f92 0xc6407486b1030e) (w 0x1144c985fd0d9e 0x1ce40db88870dae 0x17f4469404597ae 0x142439c80450dae)) (q (w 0x2d040f0845e808b 0x1364633864715d6 0x3a43588041143e 0x353c44340418d9e) (w 0x11618c804506de 0xcaa085cab7110d 0x234c633804115d6 0x42c53186d709b2))) (q (q (w 0x1145eb84f1036e 0x252a020c7390a1e 0x10628780410a12 0x1161b7808f1315) (w 0x32ec4ea80410622 0x2f0c36b40419706 0x10448f8737114a 0x1a5434982508083)) (q (w 0x61e40387428217 0x1dc5b787b3085d 0x6de01d803d00ea 0x2bd2128c3751835) (w 0x3a46d84277818e 0x141610c86cf06ea 0x10234ac5091239 0x264a128c99304a2))))) (q (q (q (q (w 0x94436781b70a0a 0x462020c04106ea 0x13aa0dbc0b901c2 0xec0ed8d5f08ba) (w 0x33408c833b1b06 0x7b42818d5c84a3 0xe4066833b03b6 0xc2c05a45038092)) (q (w 0x1045a943098612 0x357401784ea8083 0x7dc0f187e68617 0x258e25d80608a0b) (w 0x178c2ee81b1192d 0x29660958b4e93b3 0x10c2531c2d719cd 0x309459a443182d6))) (q (q (w 0x1bac3864a978766 0x8a61da8228956f 0x2b9257ac02908e1 0x1a846b74ae58a86) (w 0x8a41da8186966b 0x1ab45bd8348830f 0x91a5a7c6a10606 0x8242e84b7b8412)) (q (w 0x4a46bd80108ba3 0xc844e94bd78642 0x306e07384fc93a7 0x30d2612c1710265) (w 0x196425c4c3387c2 0x179438b80d9040a 0x12e63ca880d11d2 0x254a63ac5f9134d)))) (q (q (q (w 0x14d40c38c858a1e 0x32ec1fb873909d2 0x2f4c4ea84d91b66 0x25ca0c3c98b0082) (w 0x150c5fb4c958a12 0x328e28788d2992f 0x197c3408d230d05 0x1b5c4a885e90c6e)) (q (w 0x8c439c8bf70a1e 0x13a42a284eb0962 0x1b5a118c0cd09b2 0x1ce41188ca798ce) (w 0x2eaa118cca3110e 0x1e4c50e8349198a 0x27540c38230997b 0xc5422e41879326))) (q (q (w 0xe6c61283a08463 0x24fc36d8c52984b 0x2564138800898a7 0x136c26e84610736) (w 0xa2c1e486ad0d4a 0x61e0c38b8299bb 0x23a2662ccc50e31 0x11163c98a1d088a)) (q (w 0x1caa5bfc1c316fd 0xecc4fb4ce58552 0x33fe5e18a9099d7 0x229402088f30e6e) (w 0x30220c3c187123e 0x7744004d098c72 0x76c0f588009a47 0x13840718bea9003)))))) (q (q (q (q (q (w 0x34e60f48d749a4f 0x2962691c1ef1a45 0x158c3fd4a59879a 0x221a2b1ca5b1496) (w 0x2ce45d54d3f818a 0x1ff44038a1d0f5e 0x2f4c4c94b398e72 0x32b66568ce09a83)) (q (w 0x12428180e30461 0x33408e81170072 0x2c693423186f6 0xdec28182509a4f) (w 0x140e1da8c8484a3 0x143c4a98b3904d1 0xfdc39c8887018e 0x35046d9850309b2))) (q (q (w 0x140e4c98ca30082 0x7ac3508b7d08b9 0xcfc19c87dd14b6 0x11a39cc4d909d6) (w 0x6a423d8be30bb2 0x13fc1f3845f01ce 0x1a841898315166a 0x15742908d2704a2)) (q (w 0x8c425887390296 0x33426c84eb09d2 0x140c0d4c99306f6 0x2bda118c1871a82) (w 0x136c66d42518b46 0x27d44f28a808a07 0x8c61188b828bb3 0x2e618b80b90675)))) (q (q (q (w 0x2f1419f4739802a 0x221455c89929673 0x17c44a64be38462 0x32f266dc7331522) (w 0x13dc4b64d2789b2 0x28744748bab1a4e 0x1ccc1fb883d0f26 0x33cc460483d860a)) (q (w 0x17a42d6828912ee 0x341c57c8a9100f6 0x20f43c387a90ffa 0xed43998cdb12f2) (w 0x247c02088f3030e 0x1061188be312f6 0x1ccc40687ff04d1 0x20f63178ce884d3))) (q (q (w 0x2f8c02081a911b5 0x12f2020c1870462 0x132c3f441a98c72 0xdec52d8a4b1aa2) (w 0x132e2fe89548463 0x292e4fa862f1aed 0x3512020c04116a5 0x18e423340c5818a)) (q (w 0x2f8e2d085c296a7 0x336e2ad854708cd 0xbde41982f71825 0x3172358c6d10d61) (w 0x24e2419c3df14b6 0x115622d84550b6a 0x304e188836d0671 0x22125d9cd6b1765))))) (q (q (q (q (w 0xa2c62e4cf387be 0x349e3bf886698bb 0x350627080ed09fd 0x1c5a565c1e31595) (w 0x1e4c50e824718a2 0x33ce679897a98a3 0x223c0f881df0fcd 0x76c0f587de83bf)) (q (w 0x2d0a0efc1df03ca 0x7b428247e78d9e 0x3160f280c48a0b 0x1a8c2d38d8318ad) (w 0x190c4df85c09687 0x12c08e49bf8c0a 0x33be6c28cee9a87 0x2ba6a2c54f0e11))) (q (q (w 0x42075c0eb024a 0x32e2092cbd70de6 0x6bc1064bd78dea 0x602106c389035f) (w 0x154c599417d82fa 0x440048b988303 0x352637486491973 0x20a590c6d11641)) (q (w 0xdec06240318062 0xec077807e8107 0x353e0258254818b 0x2bd20dcc2c30371) (w 0x190c6d144b5896a 0x35463258d9e95eb 0x502264c3790991 0x1b3c32a4141879e)))) (q (q (q (w 0x2b9e3638ae68cab 0x2a82556c6cb1559 0x1b246924aa18d96 0x35be3648d729a4b) (w 0x3502572c54b15c9 0x2642f24d418da2 0x23a604c88e88bcb 0x364a2d4c5a30b51)) (q (w 0x1ccc6a64d73833e 0x34a61b98d289a9b 0x360a6bbc6e50e19 0xf240924d7b86f6) (w 0x6de1b781b6824b 0x2b3a234c6c108d1 0xc7407546c18632 0x2b3e2fa8cf681d7))) (q (q (w 0x1f8a079c31b01e5 0x1a845df47e38d92 0xd9e3678366977f 0x2f32636c37518d9) (w 0x17bc2e84bcd801a 0x2dae0018b6a8ba3 0x2ff22b1c37b0ac5 0x1b445574bfd8132)) (q (w 0x33de1d88d34955f 0x182269ac28b1b15 0x18046d746098e66 0x20a626c88289b07) (w 0x2d524edc6cf13b5 0x5d452f4b558006 0x292e1dc8a4a94bf 0x2eca114c0990451))))))) (q (q (q (q (q (q (w 0x1a745a14bb39ab6 0x14e03780529687 0x12e2222c0990889 0x12b438844b98d9a) (w 0x1b945524d858956 0x34a63688d289b0f 0x1742636c6cb18d9 0x1b3c6c145d18d86)) (q (w 0x2d0e1bd8b428d87 0x12e2029c49300a5 0x83412344b98d7e 0x315a106c30d0dc6) (w 0x6fa62bc0090026 0x17ac4a74d838d66 0x1cdc5ee4d898be2 0x31944d34d8b8d66))) (q (q (w 0xcea632c6b31b16 0x20626c5c0c903ee 0x35726c7c0d50182 0x7cc4274d938092) (w 0x7ce1d583b710aa 0x367e2ab85450249 0x368e05f80d11031 0x33d403d81c30f71)) (q (w 0x1ccc3c387fd1a0e 0x1ee618286db076a 0x54262dc0cb18b5 0x2fdc2734cf5896a) (w 0x1a9437986f51b4b 0x60632581809b5f 0x19546d8c02f08b9 0x167c2ff8b410b82)))) (q (q (q (w 0x11bc06584ee9b6b 0xf2e37583ca9b6f 0x347a6d6c5a11b59 0xedc41e4d1f8c5e) (w 0x287464784b8907b 0x1b6c04c87870f06 0x323e25a81588973 0x139c01680bf08b9)) (q (w 0x36f60168d4a9b77 0x2b426e0c4b509dd 0x28743c986e3198a 0x2fc0688014998b) (w 0x371626e8d5c9b87 0x201c3a687910165 0x56216dcd4d05b6 0x36ec2744dc781a2))) (q (q (w 0x314635f8c509b77 0x1aba6e4c6f517ed 0x19142e04dcb8dea 0x373e5fb8c091b9b) (w 0x1e4421f80b302f9 0x75440382db0f5e 0xfec1da87331a9a 0x75468f40b387f2)) (q (w 0xb6c3d78c7882fb 0x754304880705aa 0xb561da87331a9a 0x14ea16dc6f317c9) (w 0x2b7c3a1862b094e 0x1ccc65e87b887f3 0xfee18286bf07ee 0x30d2304c32108bd))))) (q (q (q (q (w 0x1ba46d2473387ba 0x36f23dcc6a50dce 0xb52354c6a90b4e 0x1a5c2da40b38166) (w 0xc441b780a885ab 0x31e62fb86d6986b 0x13043d88c550571 0x347e5ee884c98ab)) (q (w 0x369600580031031 0x374636b85f712a5 0x2c426e9c5ad15bd 0x2b1e3a28ac7038e) (w 0x18dc6eac6630d05 0x1ba429f8b049baf 0x213c62e88549bb3 0x7cc1db83ab1096))) (q (q (w 0x7ce21a886b1ad2 0x11d623a805d0249 0x1c2a15bc2b70e2d 0x1b6c4b24c5d8c86) (w 0x188465b44c18982 0x24c441b8a288c43 0x1c942ba8b749453 0x255c5144b758e4e)) (q (w 0x35a66d580089453 0x5ce0b9852d0af5 0x376e37286f1121d 0x25ea0d5c1ab12cd) (w 0x221a2a8c88b0aa2 0x4462b488b87be 0x156c5424c578942 0x14c5964ddd8c92)))) (q (q (q (w 0x36ac6a889ef09a2 0x49c1cd826b00fe 0x193c5474dab873a 0x151c0d4464f950e) (w 0x31320d4c2650e16 0xdb440e4a87921a 0xd82626c3111ab6 0x1bb46164ddf8846)) (q (w 0x5ae0b5842c9bc3 0x378e182830711c5 0x30426a2c6491a89 0x10ac5ba4c118c72) (w 0x17dc4a64b758d96 0x379e2fb894a9bcb 0x37a626f857709fd 0x54a2bcc5790e59))) (q (q (w 0x23a2045c1570116 0x27aa4e5c43d1396 0x1e4c3cf87ff0f52 0x27ae37083b70f2a) (w 0x30226f5c57717ed 0x95a6f6c5570a8a 0x27944c14def83ba 0x86462549e594fe)) (q (w 0x37365fb8dcc9897 0x2f8a2b4c5690b11 0x336427445898c7e 0x15146ce4be389d6) (w 0x77e3ee81de99b3 0x11ec2698d0f0fc5 0x26d45f3858f02d2 0x1b245be8c9f10f2)))))) (q (q (q (q (q (w 0x1f8e2b884d9149e 0xe4a5bec0f71421 0xe4e4e5843d01f2 0xe4c07d80ff17f9) (w 0x130c3f5865c81ff 0x197626c8d008727 0x1fae188836b06c1 0x272e0d881b506c1)) (q (w 0x4da5f3c60504bd 0x26a5fec4dd09b6 0x6c40fe823b047a 0xd8c1b28d5b0856) (w 0x56459383db0662 0xcc6365831102a2 0x13a2680c6ef0a65 0x304c626814b1ac2))) (q (q (w 0x34c365822706da 0x1abc30e872c989b 0x28e400883550dda 0x337a1aac6cb0622) (w 0x25c3424cdf8dda 0x188c4a08967012a 0x1abc30386170c3a 0x2401386ed19be)) (q (w 0x27f42ab85450d96 0x343e0698c130622 0x343a61cc9b91871 0x343e26c800500de) (w 0x343c21585790355 0x1abc30e86231282 0x153436584c709b2 0xc00280d3091e)))) (q (q (q (w 0x1bb418889fd004e 0x6ae2ab85450012 0x1534069848f1319 0x302428884668af3) (w 0x155c2a2854d0dda 0x2f940d58bfe8c3b 0x15142a6861d18ae 0x136461c80d3091e)) (q (w 0x1b2c2ab89fd0af2 0x188c58541ab8622 0x1abc0fe81430c2e 0x3b43768be51472) (w 0x1400580eb0022 0x15e426c8c390356 0xc4406989fd1826 0x50e2ab85450d96))) (q (q (w 0x16642f5862f0f85 0x2f9435789231242 0x30ac39d86ed19be 0x6ae492891f116a) (w 0x15ea2bcc0d30615 0x3ac51c835501da 0x15142a6831101a6 0x3ae0a181450aae)) (q (w 0x1ad44bc851110d1 0x15e419d836f0dae 0xe941ed81ab070a 0x1b2c2a285570286) (w 0x15340698311098e 0x117449540ed8ab2 0x315c00484a10026 0x155c0768cdf0022))))) (q (q (q (q (w 0x34c18886cb0a8a 0x1a8c22f8b6881db 0x4462b80090026 0x1fca0a1c5e919be) (w 0x26e40048cf10bd6 0x17ac3f641458dda 0xdb46c041ab8fe6 0xd560698a030622)) (q (w 0x5140d58a2f18ad 0x15e419d41458286 0x50c1aa814501d6 0x1b2c2a2855701da) (w 0x2f8a075c0d30622 0xc4406980eb1746 0x15344c940eb8d96 0x2632075c0eb09b2))) (q (q (w 0x34c27440ed86de 0x3b607684d901d6 0x50e36b868f1009 0xdbc50841458bf2) (w 0x1182076c0ed0cba 0x1cf453141ab83c6 0x2e8c64186ae86ab 0x22a45f9457989da)) (q (w 0x7f44e58429130e 0x124c2548331189a 0x356c07584b508e2 0xce41ed83c50d96) (w 0xc44076833b005e 0x13742bc433181a6 0xcc40f185bb1b62 0x356c069833b01d6)))) (q (q (q (w 0x3b6365831101da 0x13ba0d5c1f70355 0x3ae06980eb01da 0x462076c3ed0f09) (w 0x18bc58c43319afe 0x15ee0118cee8af3 0x16ee365860315d1 0x2f3230bc6051739)) (q (w 0x18fc008461d8422 0x1b1c5ae46238ca6 0x245a32ec6030ca7 0x245a3f9c8570a26) (w 0x1c5a402c91d0a16 0xace20183890566 0x152c201c7b91609 0x24ae2ac8b329247))) (q (q (w 0x1e443e982d5064d 0x18bc54088071006 0x2a6c135811085ab 0x24cc15141118792) (w 0xeb4193494184e2 0x2bf21d6c30703aa 0x150c2a049878dde 0x26361e08a428a83)) (q (w 0x10141c581630e31 0x8243bd8b1082c7 0x377a202c1cb060a 0x248c43547198d96) (w 0x21742fb886707f6 0x214c5f9881509b2 0x374c19343fb8bd2 0x28424e5c7870ffa)))))))) (q (q (q (q (q (q (q (w 0x1cdc35986d707f6 0x1dfc262886687f7 0x20542a586a91712 0x15ac65a4a2f97e6) (w 0x19142338ce90a7a 0x7b45a08dad0c4e 0x217450885fd109a 0x21ac0f985e917e6)) (q (w 0x290e2a6884a83e7 0x214451781f31a4d 0x1cdc35986d707f6 0xc546de41f390a6) (w 0xfee36684d90d5e 0x36bc6c6827d0381 0x276c32f866703ba 0x28442fb84d910ce))) (q (q (w 0xc6c2d38c3b10ba 0x8642f486cf1b46 0x212c0f98d831712 0x13644ed8866945f) (w 0x2d8c42e8a110bee 0x7cc6c18b89145e 0x23a0f9cbf31486 0x13643e149db8622)) (q (w 0x28be01183308f87 0x2a32521c6f31b91 0x11fc2d94a8d862a 0x7442cd8da11626) (w 0x1e344e28b490bf6 0x15c443c447f9382 0x17661dc85d88b67 0x33122fdc6e30e95)))) (q (q (q (w 0x1a5c513474b8802 0x11c2085c12f0216 0x1b9c2768a950012 0x315a097c6a50dd2) (w 0x11842734a278d3e 0x4c004801108ba 0x1bb43364ae98942 0x2bf66f183268cdb)) (q (w 0x2328c6050ca1 0x2b6438b809f035a 0x642008ad1048e 0x7cc43440018566) (w 0x34bc1668d6683e7 0xa4a582c44b08a6 0x28ba149c469139e 0x11a66ae84eb000a))) (q (q (w 0x34f24e7c4ab09a9 0x67c4cf4a2f9a76 0x1402585c4530896 0x1f9a589c4e101c6) (w 0x1fba3f3c603177e 0x2c6604c83070dc6 0x1402296c52d1695 0x15dc0204107820e)) (q (w 0x26426f84fb1602 0x2c062cf8b3089bf 0x17e4598c0990dad 0x2d2e285891c9667) (w 0x276a512c4d91449 0x1b1c66f49db86de 0x2e26289895096bb 0x1ffc3e881cd0af1))))) (q (q (q (q (w 0x57c15a8030973b 0x1ebc21d82330472 0x4440aa40318efa 0x16c6e3415f8792) (w 0x8b43b881ae856b 0xe240ad82ad010e 0x1e8c3a8843d068e 0xc3435c87af0eb2)) (q (w 0x161c0c241af87da 0xab404380fb02ba 0x1cf437f8751087a 0xd1c1a486e10756) (w 0x3ee1f6830d0d72 0x584051851b0ed9 0x3ec3d4879d0716 0x129c1f6830d0692))) (q (q (w 0x6bc40386fd0dfe 0xeac39e86b9134e 0x23dc63641858dc2 0x1dc61ba80e1063a) (w 0xc6c1088d4f18d9 0x33404748f786ea 0x113420b8a5c9747 0x1b243924be388a6)) (q (w 0x30e634e8db89827 0x28aa626c3130241 0xc5c5264a2b8dc6 0x21a65c48868949b) (w 0xa8a5c4c11f1471 0x2a6c088826b0276 0x320e1088dee8547 0x135265ac0491aa5)))) (q (q (q (w 0x185c0f484a91392 0x2c141f48647176e 0x31b230bc60505f6 0x1b2c3b38d2f017a) (w 0x2f61b882fb17d2 0x1b5a4e4cd9f02a5 0x267a4e5c0991396 0x19246b84b0585fe)) (q (w 0x11345828452976f 0xc1c1d78326960b 0x1134179899e99d3 0x4e40884cef88a6) (w 0x98e09582628273 0x35e2687c3e11429 0x1b8c0004d2787ae 0x1b2c3728a0a9a7b))) (q (q (w 0x283e50787289417 0x27da6a7c09918e9 0x2946317875514a2 0x2544512850b12e1) (w 0x30044bc8869018e 0x75416a48699112 0x222604c8c7885ab 0x1fc24a8c5f7134d)) (q (w 0xc0058815052e 0xa5e41c850d001a 0x20e414b85090029 0x34001800b0da2) (w 0xc6024297904e 0x1b5a4b8c00d0016 0x25c41ba86b3170a 0x10343fd87370f66)))))) (q (q (q (q (q (w 0x2c001831906d2 0xf45508849001a 0xfc50f43698076 0x2b7414b83690076) (w 0x209c03b807500da 0xda61ba881c852f 0x103608a81970fe1 0xc00581950fe1)) (q (w 0x31c3f847b3801a 0x25c43d9811a92f3 0x20c23d9c0390076 0x20c24b8cda50a26) (w 0x287c512c8390a16 0x1eca550c03f0076 0xdcc4138aa10da2 0x34001800b180a))) (q (q (w 0x1ece4138aa10da2 0x1b4448683691809 0x1fec39b86cf10d2 0x2124006800b0006) (w 0x1d43d9842f16de 0xa5c1c38aa10d96 0x287a14bc82700ee 0x17c441c88430d9a)) (q (w 0xfc01d88310a16 0x10321b4c8231662 0xe401d8369019a 0x25c4001800b001a) (w 0x25e455a4369801a 0x13f4364857d0a42 0x2ffc2848839143e 0xec0058369002a)))) (q (q (q (w 0x1d401f800d0006 0x103617d844e86d3 0x54c02e812b0941 0xbb41c147b382b2) (w 0x1eca413c44f089a 0x192425047b38792 0x1cf44228a590786 0x12bc2cb483186d2)) (q (w 0x20ac1df815900c2 0x12be03680031062 0x20c63638665130d 0x1282421c37d04a9) (w 0x1cbc3f48635194a 0x34001800b06d2 0x1c444b189669093 0x2c424884507b2))) (q (q (w 0x12bc03a806d0006 0x2b0408a8c049093 0x1cf43f488450dca 0x21243fd842d0e6e) (w 0xc01d800b095e 0x1dc03a8039001a 0xe61b482970682 0xda439e8c331089)) (q (w 0x54c29685908077 0x1ecc01d882b07aa 0x4da01cc00b0072 0xf5460581530826) (w 0x308a01dc0750016 0x20ac3f4803b00c2 0xc005873d0e5e 0xda403a806d001a))))) (q (q (q (q (w 0xee01c849f092a 0x5640a883cd026d 0xec422828d00c2 0x2c01c8495093e) (w 0xe603a806d0006 0xee006819712e1 0x20e406e80c71029 0x43c3c38ac10f26)) (q (w 0x1cdc1f68b470fd2 0xf7c3fd842d1046 0xd0403b807507b2 0xec01c80b106d2) (w 0xc0058a37061a 0xe206ec297001a 0x3012257c03b018e 0x1cbc3f484af0602))) (q (q (w 0xc00580dd108a 0xa5c1a0803f001a 0x1cf442240dd86d2 0x3741df83cd0ff6) (w 0xda400680030016 0x1014069882281bb 0xbec434881d0be6 0x104c2278a8305a2)) (q (w 0x1cf4397882b0fd2 0xf400680030016 0xe41b48297007e 0xe640f80dd0076) (w 0xe601c86411089 0x192425086e91549 0xf606e87111b7e 0x36fc324856d0941)))) (q (q (q (w 0x10b439b87e9141e 0x2c388803d0ff6 0x1dc03a800d0006 0xec1b482970682) (w 0x128201ec03901ba 0x329201fc03b0c6a 0x1cbc03bc7e90076 0x211400680030016)) (q (w 0x18201ec369007a 0x4dc01f8155092a 0xc0058039007a 0x37401d807500da) (w 0x19845878a248073 0x211439787e90dda 0x34001800b051a 0xee01f803906d2))) (q (q (w 0xda439781811089 0xc006803900ee 0x1a0201cc00b0076 0x153401c403b8c6e) (w 0x1cec6c388448073 0x1d0441587350fd2 0x2c01c801506d2 0x343f8800d0006)) (q (w 0x142001c0030016 0x2e18289f303aa 0x3618983bb126d 0xe620986f11825) (w 0x21a201ec5ff10d1 0x172c23d403f9332 0x1862e5867080a3 0x21a2036c59f10d1))))))) (q (q (q (q (q (q (w 0x199443440758b4a 0x3762ee886880ef 0x21a2146c5e310d1 0x178443442978bbe) (w 0xda62f388688603 0x88a112c5cb0449 0x1b3c43442238b96 0x12862e5860688f7)) (q (w 0x21a2257c60110d1 0x172c420459f8c06 0x177636688688b4b 0x21a22efc6c710d1) (w 0x86443445d78bae 0x169e2d388688433 0x21a22f0c65f10d1 0x19bc43445e38cd6))) (q (q (w 0x17fe33388688bcf 0x21a210ec21d10d1 0x176c43442138426 0x85e10b88688bb7) (w 0x21a210fc21f10d1 0x2c74434421b8436 0x180e59188688c03 0x21a2303cb6910d1)) (q (w 0x172c50146359702 0x199664588688cbf 0x21a2333cbb910d1 0x2de4434466b94e6) (w 0x19c64d088688cdf 0x21a2363cd1310d1 0x2d0443446cd935a 0x1ece68588688d9f)))) (q (q (q (w 0xb023f8cd8d10d1 0x324443442c18b96 0x20762e58d2c902b 0x21a240fccc710d1) (w 0x235c43448239142 0x20e648d88689057 0x21a2079c0f310d1 0x195443446c38d86)) (q (w 0x21065f088688cab 0x21a2422ca8f10d1 0x2184434484995ce 0x22866d4886890c3) (w 0x21a236ec6dd10d1 0x286443448d7977e 0xd9e1b388689237 0x21a2348c69110d1))) (q (q (w 0x276443449379546 0x259e6b6886892c7 0x21a24b8cb4310d1 0x36d443449799876) (w 0x12e625c8868930f 0x21a24cccb0310d1 0x346443446a98d52 0x26b662888689343)) (q (w 0x21a2327c64f10d1 0x304443449d99896 0x15ee2e5857a9407 0x21a22e5c65310d1) (w 0x1974434465399be 0x16ee2dd88688cbb 0x21a23f3c7e710d1 0xfec4344a0f96ba))))) (q (q (q (q (w 0x2866580886887f7 0x1ca2418c83110d1 0x2512434c6690836 0x8641464a258d66) (w 0x29665728ae8946f 0xf1c55b4a738b02 0x2a3e28987c89507 0x1c4c3598a730081)) (q (w 0x10d4248849b093a 0x29ce0018a8f1032 0x1fa550cc3711c9 0x9ac1cb839500a6) (w 0x1f544b082a71346 0x12dc02d8127027a 0x14e00183c90956 0xc0209ec73716d9))) (q (q (w 0xc03f43978426 0x169600185a480ff 0x267a4d1c0031475 0xc4d5499f8006) (w 0x275e00189d69357 0x281a4f7c00313dd 0xc43a4a078006 0x28860018a2090eb)) (q (w 0x10aa518c0031461 0xc532442b8006 0x29960018a669477 0x1242533c00317d5) (w 0xc49944918006 0x118600184609267 0x126a24ec0030939 0xc231449b8006)))) (q (q (q (w 0x1176001845c88c7 0x2d123eac0030fa9 0xc4684aa38006 0x29a60018a6891a3) (w 0x29b23b4c0030ed1 0xc3354a6d8006 0x2a4e0018a928cd7 0x328255bc0031991)) (q (w 0xc54d4ac18006 0x2b760018d4a9537 0x2bb2573c0031abd 0xc52e4aed8006) (w 0x436001810c94bb 0x1b0a1a6c0030699 0xc6cd46c38006 0x218600188609603))) (q (q (w 0x34ba581c0031a05 0xc41a4b0f8006 0xd9e0018366906b 0x358245bc003116d) (w 0xc65e4b1d8006 0x2d060018cdc9647 0x25c217bc00305ed 0xc6de49718006)) (q (w 0x261e00189869687 0x3312354c0030d51 0xc6dd4b458006 0x2d760018b74968f) (w 0x2c2a5b4c0031b55 0xc6d84b0b8006 0x1d2e001874a96df 0xfea454c0031151)))))) (q (q (q (q (q (w 0xc08843fb8006 0x6ae00181aa8223 0x57a4a0c0031281 0xc151415f8006) (w 0x185e00186168547 0x2c1205ec0030179 0xc6774b058006 0x4e6001813896eb)) (q (w 0x2f8a55dc0031575 0x177435740038006 0xde45af4b7989b2 0x9b41458c2496bf) (w 0x2140214b81801e 0x59458a8147055e 0xc1404c834b175e 0x25403f40438412))) (q (q (w 0xabe22682bd02d2 0x287a58ac0cd1569 0x39403f4b8580a2 0x2bfe18f8afe9773) (w 0x28ea5dfc0e506bd 0x2f86226845305fe 0xdcc5f44be386e6 0x2f620c80bc97d3)) (q (w 0x28ea5f5ca3b08a1 0x2c3a3f3c7e70096 0x2ffe5f1844b082a 0x10b2600c99f0739) (w 0x5e451882bf0856 0x1c943918683191a 0x2fca602c0770b3e 0x169c32e8c0b8082)))) (q (q (q (w 0x2d1c21a80990426 0x342426d863915ca 0x3012608c8850c92 0x2fcc2ee80410dca) (w 0x10d404c8c111326 0x17ac5984c0592f6 0x1a8c32889771823 0x192c1f08d0f027a)) (q (w 0x17ac538413d910a 0x25dc26d859b03aa 0x2a145838ddd1a12 0x1cdc60846518ab2) (w 0x22143288c0a9827 0x301409e88c10766 0x4f621a809912f6 0x1bac44283cd1429))) (q (q (w 0xf3639b83a91212 0x1dea50ac6cb1ac9 0x28544798b8d0412 0x1c2c57283e30cc2) (w 0x25f43728a850ca2 0xecc16b81cb079a 0x17cc21a83251182 0x194449588848ca3)) (q (w 0x2cc42d4816e8ca3 0x1b9c604870f1b86 0x1cdc4428d0f0dd2 0xf2c4118ae48e1f) (w 0xd3c1ac811a8797 0x24c4de809717e6 0x1364343865309aa 0x358c4f78ae50aaa))))) (q (q (q (q (w 0x1b343388a851b2a 0x25f437285df00ee 0x194421a83cb0e1e 0xe34501434f914a) (w 0x1c2c572855907c6 0x25f437286cd150a 0x19441a788c1079a 0xd3e4528435064a)) (q (w 0x1a5c68889c719d5 0xecc2738a7108ca 0x5bc5848ae509b6 0x192468488c112ee) (w 0x189c32586430c72 0x25ec09e88a5069e 0xd3e0288d20827b 0x1a0a1accb0f0235))) (q (q (w 0x167c17d86390bc2 0xf2e6b88884871b 0x1b9c03a85e10c49 0x19465528884879b) (w 0x1b9c60486490795 0x25ec09e891f0ca2 0x194e68285b68797 0xf2c48f86e90ca1)) (q (w 0x342209ec97b027a 0x35dc38582650a86 0xc021e5c97b12fa 0x184c59c46518b3e) (w 0x4f446d83df1066 0x3dc1bd888512f6 0x184e09e88db17e2 0x362a366c0770e45)))) (q (q (q (w 0x1b3a387c36f0622 0x33cc46d477b8c86 0x1b9438983cb027a 0x61c5f943cb92f6) (w 0x10d41e5897d0d66 0x34c44241878c26 0x1ba468443cb91b6 0xf4c638870d0e22)) (q (w 0x247c4bd813d11b6 0xf45794613830e 0x2ffc0c689d69067 0x30246848cd69257) (w 0x184c442855b0a8e 0x236c0c3891f07a6 0x302209ec97b027a 0x520c3cc7d141e))) (q (q (w 0x30d22adc315062e 0xebc4d8461387d6 0x26f60728a2e92f7 0x1f54147812702bd) (w 0x1b4357428f9266 0x6404f8ac69267 0x271e1dc8afd0652 0x1e741c580a30245)) (q (w 0x1d343b589c70f0e 0x256c49a883b0ec6 0x4f448486e10772 0x199c04686568247) (w 0x167c03b891b00ea 0x82c45285df0cba 0x81409e86f9040e 0x271c28d8bda8417))))))))) (q (q (q (q (q (q (q (q (w 0x24d441d874d0246 0x242437083b912b6 0x12c4214123827a 0x33dc0e181cb114a) (w 0x48c06d81610d7a 0xd242f282050416 0xc141a080991182 0x25f437c8385123e)) (q (w 0x204484813d0e5e 0x1104044825e81b7 0x22140cc808b02a2 0x2294058811f0c0a) (w 0xca41c581c312ee 0x1e7c57e89f313ee 0x14d406d87950f06 0xd0446083b907d6))) (q (q (w 0x10744eb8a21060a 0x25f420989090dc2 0x1be41c2891f0e5e 0x294c6044089827a) (w 0x1ef425186051b5a 0x1c043a785350a36 0xe2c14382670142 0x24d441d86e10712)) (q (w 0x25dc3ff879f12b6 0x71c0e981c313e6 0x2c44fb88a51622 0xc143ca87830652) (w 0x28609e88c10772 0x1c9206dcab51325 0x36a091c5df00ee 0xee418283290162)))) (q (q (q (w 0x36e29a813d1182 0x11446b382cb161d 0x95c12f804b133e 0x13ba0e3c2fb06fa) (w 0x74e6048bf70aae 0x74c249854504c5 0xefc3028dad1586 0xca40e9c0b1110a)) (q (w 0x2c440e189f312ee 0x1e543c189f7114a 0xc1409e88c10772 0x1c0a050c0a11212) (w 0xe1421d828901b6 0x2c443ff83b90df2 0x247c18287950f06 0x1ea4460813d0142))) (q (q (w 0x129c39540a18f26 0x18ac3a18adf0a32 0x1b6c3978bab0e2e 0x172a06dc3b90132) (w 0x194a105c03d00da 0x14d439282638d4a 0x18bc36b87550112 0x1dc105897702de)) (q (w 0x200c06d897d0bbe 0x1e344d98a1d138a 0x2e3458f82070f0e 0x26449a88a50396) (w 0xc1409e88c10772 0x22605085e5040a 0x1e344e28de50b61 0x166431781d513ea))))) (q (q (q (q (w 0x4f4105865d12ee 0xadc06d4207860a 0x1b6c04c8803101e 0x27b402040db8e5e) (w 0xca40e180f910ca 0x25f406d89b31622 0x26449a859f040e 0x814182813d0772)) (q (w 0x3645c2899281b7 0x1b24512897c81f3 0x4f44a689930be2 0x2a07cc0f9040f) (w 0x3022133c3b90c5e 0xa263368669011a 0x179404480f901b5 0x26418280a10692))) (q (q (w 0x168c23140899182 0x14d435284e68143 0x16dc528812308ca 0x27140e5862f04ce) (w 0x2e34512897d0f1a 0xd2a06dc13d0772 0x1444c98207166e 0x25dc01e80f98412)) (q (w 0xc1404c85e901b6 0xee45c687870f26 0x81c5c242b7827a 0x26407c42cb9326) (w 0x2e343c38793060a 0x373a07cc13d0772 0x25f403b88491a4a 0x25344c985fd144a)))) (q (q (q (w 0xadc07c806d027a 0x3e6460808907d6 0x3e44bb816f01b5 0x230404483eb044e) (w 0x14d4131812281b7 0x4f4512875512fa 0x14ea07cc78d138a 0x1a4c36f85b5094a)) (q (w 0x1b5431586fd1496 0x1e344e2895b126a 0x99c07c89b31006 0x18bc0ea830513ea) (w 0x25dc09e83b907d6 0x74a131c8c10112 0xee44f183290386 0x23041318305027a))) (q (q (w 0xfdc48f84011212 0x74e06d88a50112 0x180c5b78a0917e5 0x189c29a8a19108a) (w 0x26cc40186fd0dfe 0xee436d872f03a6 0x22941318605027a 0x15720e9c8c101b6)) (q (w 0x13ac60a84b11152 0x282405d80e31ade 0x5426e8bf31326 0x177c31a89791352) (w 0x74c4be80770416 0xfac09e86f900da 0x229413186050112 0x1cbc3c541d381b6)))))) (q (q (q (q (q (w 0x11063978742856f 0x247c1be81c70c2d 0x117459881dd0e7a 0x139c55a8a09018e) (w 0x181409e83250df2 0x1fa0e3c4d915d6 0xbec4ff87670512 0x25f448f820717a2)) (q (w 0x4f4598872f0e7a 0x71c4a685f117e6 0x25345f989930be2 0x98c302808907d6) (w 0x2260e980db114a 0x2fcc0288d211325 0x71e04488f301b7 0x2641b989a7123d))) (q (q (w 0x106448f41d3827a 0x2cc44f9873d01f2 0x74c5568909060e 0x18bc0ea894d0bee) (w 0x3e6074813d0772 0x247c20c88611601 0x2cc40e9873d00ee 0x1b0c4a688a50bfa)) (q (w 0x4f407480f912ee 0x74e23c89d881f3 0x23040e380f91325 0x3e65f9808911e6) (w 0x22940e3c5fd1449 0x22940b78142840f 0x50e4bb813d0772 0x5f2131c0e91321)))) (q (q (q (w 0x1cbc1dc85eb0b36 0x144557899282fb 0x264020826306e6 0x1b0c103428991e6) (w 0x98c09e894d0512 0x2432103c8f312fa 0x3e410342898e5e 0xcb2103c08917e6)) (q (w 0x28ec4848d730162 0x11ec4508791153a 0x50c540817d100e 0xdcc131820712ee) (w 0x25f402086db0e5e 0x2244798bf301f2 0x230409e80990772 0x2b4c1e88a688113))) (q (q (w 0x3e604488db086a 0x22120a1c19f0cd5 0x127c5c340f981f2 0x1c9a103ccb70c42) (w 0x39410383a302e6 0x108c5568719186a 0x1b8402089090d96 0xdbc09e868d0db2)) (q (w 0x3e404488db0622 0x25b43098a62840f 0x1b5c40386b70f5e 0xe1446083b70dfa) (w 0x236c103813d0df2 0x98e07c891f0112 0x1de41f587ad06a9 0x70c070823306c6))))) (q (q (q (q (w 0x1b401e85c3002a 0x189c31789770e1e 0xc441b7813d04c6 0x230416b808911b6) (w 0x8745e180f9123e 0x243445282050d96 0x3e448f8385114a 0x1ce2131c13d0df2)) (q (w 0xcb61b7870f03da 0x174c2d7847d1299 0x1f4c2f5859b0d6a 0x1bf43fe88030fb2) (w 0x84419689770c5e 0xedc10282630432 0x3e448f83851182 0x22446d813d0df2))) (q (q (w 0xf9c19c4207840e 0x81c38c80cd01d6 0x1be407c831106de 0x81e04488db027a) (w 0x81c4be86b30081 0xf4444240f981f2 0xde41e88b5a840f 0x3e447986b90082)) (q (w 0x2512131c08911b6 0x2212196c13d02de 0x1324442426384c6 0x98c18b832d03f6) (w 0x23cc35c804112fa 0x7ee04488db01f2 0x7ec26487dd1789 0x10444283d106f2)))) (q (q (q (w 0x236c07c88f30d72 0xf4457640418112 0x236c0208379032a 0x33fc45241fb8112) (w 0x247c09e86f9070a 0x7ee07c88f303f6 0x170c131c2bd16c1 0xaf6105806d0cce)) (q (w 0x1ca45878a0108a1 0x2212196cc3910d2 0xeec58541fb83f6 0x112c0cf8a208747) (w 0xbec10383d195da 0xe146f28a90840f 0x23cc09e86f9123e 0x67c6a143e781f2))) (q (q (w 0xdec10383e688fb 0x22446d81fb0082 0x15ec3388a6c840f 0x12430285c504be) (w 0x1aac35383150ab6 0x10407c81ed0676 0x22446d81fb06f6 0x10410389768083)) (q (w 0x10604488db188e 0xc540ed83770675 0x136426d8d628113 0x17ac4a240f98d4a) (w 0x167c68641fb8d66 0x2fca103c1db0426 0xdb419d40418082 0x6f409e43e78622))))))) (q (q (q (q (q (q (w 0x18fc15244a392fa 0xc7403e42a584e2 0x129659482a080fb 0x2cc2258c0e11559) (w 0x156e09e86f9070a 0x1be41c28de51661 0x1fc22bdc977027a 0x156c020894d0be2)) (q (w 0x20c442455b8af6 0x2194020855b11b6 0x26ac0a9455b9716 0x2874000408b8116) (w 0x1e2c3fe87930f3a 0x1b8404c8a7f13ca 0x2e92000c307075e 0x156c48f83d505da))) (q (q (w 0x2b822adcbf10082 0xa8c088864d0c76 0x2722151c04107aa 0x156c442457b8252) (w 0x174e3f3803e8ab7 0x2c3c10a899514d5 0xbbc170807e8c27 0xf3c1bc83d08c2f)) (q (w 0x4f439e891f05ea 0x17cc0de43d18082 0x188604c89a6837b 0x2a6c3ea840f0895) (w 0x18d61de8b750312 0xdac18883cf0671 0x21941e8897c8ca7 0x4f4289890d144a)))) (q (q (q (w 0x156c45289770bde 0x36456743d1929a 0x229406d82cb11e6 0xf4446d894d0ab6) (w 0x2b6c53340db92ee 0x2ec35086c91472 0xb2e26c8b1301c6 0x34944dc8ba117ed)) (q (w 0xf462d481e118f6 0xf4450286611bd5 0x7843238c7b0d92 0xb2c00a84a30b46) (w 0x10469088f315d6 0x263c4b684d901b6 0x22942f98bf300a2 0x71c4be40158ab6))) (q (q (w 0x156c452813d0cde 0xe2a06dc015129a 0x2b4420080d91712 0x36c23c818712fa) (w 0x2dbc26e846b00da 0x1b840f0803d108a 0x1e743c98307075e 0x1b3c0e18ce90f0e)) (q (w 0x5440a88db0c8e 0x2dba06dc13d0082 0x78401e88450d62 0x10400a86470d9e) (w 0x142c4b64187830e 0x544a6806d16f2 0x2fdc29284e88597 0x2dbc26e84791332))))) (q (q (q (q (w 0x211434d86cf03c2 0x1043238015007a 0x242406d88f3030e 0x26b206dc2cb1486) (w 0x1b8447984010e5e 0x2bfc4848ce90f0e 0x205446d81c303ea 0x21145b7831d027a)) (q (w 0x1b3c01e806d03c2 0x10400a86a10c8e 0x61c15e897c830f 0x21145b7855b063a) (w 0x191c36781e1007a 0x36a0c3c041002a 0x2dbc26e846b00da 0x1b3c0f0803d108a))) (q (q (w 0x61c02080150c8e 0x61e289886481b7 0x7845b780db0176 0xf43678845129a) (w 0x36e00a80410c8e 0x10431d864d1811 0x11c42ae8ce0857b 0xb2e06d813d0df2)) (q (w 0x1a1c1658bbd1699 0x349406380cb057a 0x247c17a899317e6 0x3e40208099134e) (w 0x28944be85df00ee 0x4f42ad80db02de 0x2e9a07cc3cb002a 0xaf60208ded139e)))) (q (q (q (w 0x12d40ab8bfd09d1 0x6242ff82bd09de 0x5454d81990546 0xf5417a80db01f2) (w 0x2ff418542a38082 0x5c431d882313f2 0x5640a78ded057a 0xbd407c80db002a)) (q (w 0x1041518bb107aa 0x12d415e84ee8597 0x3e406d82cb00aa 0x13ba15ec04105ea) (w 0xaf42f08ded191e 0xf5407c80db002a 0x5644282a30082 0x264c47989db11b5))) (q (q (w 0x3e436b8a910132 0xe142ad80db02de 0x5448f813d0df2 0x13b200ac94d030e) (w 0x1a94699855708da 0x10044d6404181a2 0x7442f7810a81b7 0xa2c5a08b4681f3)) (q (w 0x12fc26185ce827b 0x2c1c2a9887e82df 0x1cdc4b2801512d2 0x61e486873d0e82) (w 0x10044b2898d1205 0x1b244b442a38e5e 0xd2c06c82a3143e 0x23b41828cb30412)))))) (q (q (q (q (q (w 0x12fc04c80511a42 0x61c48c85f30986 0x255c28589468547 0x26436b82a3057b) (w 0xbfc5ae42a38be6 0x23b40d18be91b22 0x72c4f1801512d2 0x22ec39d872f164a)) (q (w 0x190c323864512ca 0x1b5c0c389190546 0x251a165c5f30132 0xf2e42f83858a26) (w 0x1f843c887590596 0xb2e04c85f302de 0x25a4512892312c9 0x17c428589570fc6))) (q (q (w 0x17c44a343d1928e 0x19a4587446d8dae 0x169432184510d06 0x25944b482fb06fa) (w 0x1d0439d87351232 0x217c1e8801508da 0xe163028099070a 0xf464b2872f0981)) (q (w 0xb2c236c385113d 0x128e28589568597 0x43c25fcaa510fd 0x26743db8a208983) (w 0x21fc17a819d0a9a 0x18bc0ea85b08987 0x1cec00a84c31176 0x1f444b484c112ca)))) (q (q (q (w 0x17ac04c816f0fb6 0x21fa260c2cb12be 0x2dcc48186270786 0x1f843c881d5075a) (w 0x2640b787db0fa2 0xeb6165895f0bd6 0xeb445d818110fd 0x13041e88735002a)) (q (w 0x17ac0b7879b101e 0x60604c82cb12be 0x35144a38d370945 0x1cdc4b28015021e) (w 0x60448c89a70e82 0x264165895f0bd6 0xb2c4af85eb0dae 0x243423641818132))) (q (q (w 0x166c4af89650e5e 0xe144af42cb8302 0x1c421c2c1810b36 0xf2a1d6c6430a96) (w 0x27dc3c387930546 0xeb41d283d71176 0x246436b8735002a 0xe1444f85f3030e)) (q (w 0xb2c34b80990c86 0x6060c0859b12be 0x142c4ab86c9193d 0x6044b48051128e) (w 0x61e28789468303 0xd2a0c0c181002a 0x1742151c5d51962 0x21fa165c9e71886))))) (q (q (q (q (w 0x26d44e6438584ee 0x15c441885b315aa 0x34da1d6c9570bba 0x68c2a58ca90806) (w 0x1cdc397891912ca 0xf0c1d689688787 0x142c00a89570dae 0x217c2fe81810a1e)) (q (w 0x2fda1d6c0990a26 0xe121e1c9bf1bb2 0x28243d3438589b2 0x17dc4af8aeb0c06) (w 0x1bf436b85350c4e 0xed440687ff0e86 0xe144b283d10db6 0x60404c89190e6e))) (q (q (w 0xe1626c83ad113e 0x70c4af8c170c01 0xc9c4e587590162 0x12e459188111386) (w 0x2644b283d10e5e 0xeb444f81810b3e 0xf0c69b446d860a 0xfac1d2846d071a)) (q (w 0x11442298ca911da 0xbec1be81a30ba6 0x217c4ab84d9070a 0x143c00a85130a16) (w 0xe160c083ad113e 0x1a8c10b867100fd 0x1f8c23c86070602 0xe144b48077135e)))) (q (q (q (w 0xeb444f81810b3e 0x1e9a1c2c50f002a 0xeb600980110012 0x5ca1e1c4b71999) (w 0x66460086690072 0x1bc46a386a1077e 0x21d40ce8a9b10d2 0x5ce0ce80148073)) (q (w 0x520cec54b0029 0x66c00a446d8aa6 0x65e0cb80148337 0x52260c54d0029) (w 0x152400a44c38a9e 0x133e26780148a4b 0x522a4c5710029 0x15bc00a454b8ada))) (q (q (w 0x153e2ba80148a9b 0x522a9c5730029 0x163400a455b8b16 0x134e26980148abb) (w 0x520d1c1a30029 0x14fc00a453d8a7a 0x15ae2b580148a7f 0x520c8c1910029)) (q (w 0x62c00a418f831e 0x6960d280148317 0x520d0c1a10029 0x163c00a456d8b2e) (w 0x15c62c880148adf 0x522b9c5930029 0x16042be40158b2a 0x13562c084d48aeb)))))))) (q (q (q (q (q (q (q (w 0x28aa001c3710005 0x1afc2fd457d8d7e 0x11f61be847c8b03 0x174a2c5c3731255) (w 0xdf4309458d86fa 0x16462498dcc8b1f 0xaca0b1c6e302c5 0xee416a42b38dc6)) (q (w 0x836200820c85ab 0x34f22c9c6bf1689 0x17fc34445958d7e 0x6942cbc07f13ae) (w 0x16962b7856d02da 0xeb22d4c19d0e19 0x15c429586e71b0a 0x14ae1e989e10ada))) (q (q (w 0x31c22d8c5490e45 0x16ce37483ad0986 0x6722e7c3df102d 0x33455a85030aea) (w 0x11ec0dc83008ba7 0x2fdc4cc85e1079a 0x190c26286c7007a 0x1b44a3838511aa)) (q (w 0x13162ee84a2879b 0x1a422f7c8331231 0x29cc5fb831709c2 0x1b1c3bd802f03c6) (w 0x17744a3838511aa 0x19c63f83cd08f2 0x1940348485090e 0xe1446a85ef0912)))) (q (q (q (w 0x121c0338c7f128e 0x12240328069090a 0x19c3bd8c7e879b 0x1940348485090e) (w 0x131435745ef8912 0x78c24d84e3062e 0xf3437485ef03ee 0x19c0328c7f00da)) (q (w 0x1224243848500d2 0xf364a3838511aa 0x251c1e685f718e5 0x68c0ce852a879b) (w 0xe1446a851310be 0xf3439b87351232 0x18e41d643cd928e 0x994385870d0a86))) (q (q (w 0x173c1e689690dca 0x121c4a3838511aa 0x1940348067090a 0x1a7c39143cd8912) (w 0x15bc321867311de 0x2ae440b44c5833a 0x19c032851110be 0x1224243848500d2)) (q (w 0x1b9c2d944e3857a 0x60446a83d3097e 0x69a25fc4e3079a 0x136407884e9019a) (w 0x25c02884fd02d2 0x60446a85710ade 0x138c25f82bd079a 0x23542e983ca81e3))))) (q (q (q (q (w 0x15242a983cd0302 0x3c627182bd01e2 0x5a6364854910f1 0x3c6271819d01e1) (w 0x25e2b880970add 0x60626785250add 0xeb443c8a2512d1 0x60407889650a7a)) (q (w 0x12fe26c8cac879b 0x142c51485dd079a 0x1214034806700ca 0x17dc0c08489090e) (w 0x34521e6c94712be 0x142c0288a2909b2 0x203c1e88969128e 0x1ad42f5816f0f36))) (q (q (w 0x1214034806700ca 0x166c0788489090e 0x251a0b7c95f079a 0xdec1e543cd8bfa) (w 0x259451283cd113e 0x9cc09043cb81e2 0x59c09881a700fe 0xc5406680d30666)) (q (w 0x13a404b8533001e 0x136c29e85711686 0x1b2425141218dde 0x25a409083ad10f2) (w 0x4864a381810796 0x43407181e30f4d 0x217c26c8a6715d6 0x19428585131452)))) (q (q (q (w 0x121c242806900ce 0x251c1c288d50912 0x251c1c288d50242 0x144c42f406582de) (w 0x7b43b480cd00cf 0x19a034c38511aa 0x1a41c288d506f6 0x3c4512896480cf)) (q (w 0x25a42a484a280d3 0x19c44f85fd00d2 0x45a033c94700ca 0x1a44b440f18346) (w 0x19603282bd0a92 0x257c03285f7128d 0x2e2032c18700ce 0x153c394406783da))) (q (q (w 0xbe44f8825e80d3 0x14bc29886ae8243 0x5be29488b08263 0x113422984170fa9) (w 0x9ce02a899e830f 0x1c4215ec58b17c5 0x4c60342f98c86 0xe1638387b88667)) (q (w 0x15540ce8735150d 0x1ba4087838505f2 0x30c42e0803d0dce 0x1ba45fb86a30b56) (w 0x30c42e086050dce 0x1ba45fb86a30b56 0x2453943858dce 0xeb661580110026)))))) (q (q (q (q (q (w 0xac004855509d9 0xf2e37486e70d4a 0x11e21e6c1a51475 0xf464b38219167a) (w 0x1216002800f03f1 0x1d32243c4cf0ad9 0x194035448980ca 0x128e032875680d7)) (q (w 0x14ea271c0650f61 0x194246452980ca 0xff603283fc891b 0x1db2205c0650815) (w 0x194439452b80ca 0xfce03283f28a5f 0xfe216ec06505b9 0x19405943f980ca))) (q (q (w 0x61603281848167 0x6ba018c0650061 0x19402141af80ca 0x19603280fa8087) (w 0x3ee03880610d0d 0x2ba229dc7450911 0x1aa41fd458b8a96 0x16ce2ef86cc87f7)) (q (w 0x1aba01dc5e10075 0x28922e7c31108f6 0x3dc3af85d398ce 0x17ee260888c8bdf) (w 0x1806292853d0979 0x3dc2f98a250ebd 0x22e40f086ce8c0f 0x200c56f83f90c4e)))) (q (q (q (w 0x24041d789831366 0x29c06b87c91b32 0x24a428b856b14ce 0x221a053c0b111a6) (w 0x1ecc0d880d7968e 0x33840538bf71b5a 0x17a439784e9005a 0x29e2ee84d9144a)) (q (w 0x29c1fcc4c1110d 0x36b436940a781ee 0x191628883f88c27 0x13a432ec0d3110d) (w 0x284426c80a70c8a 0x144407b86070ebe 0x165a053c5ef0a26 0x12fa2cbc1a50322))) (q (q (w 0x12fa2f7c56d099e 0x29f2303c4cf0ab6 0xde4185811d1a56 0x181c2b84667819a) (w 0x15b2303c1a30bf6 0x68c303866b8bf6 0x181e4aa850b12ea 0xf42b6803b0c01)) (q (w 0x2adc0d881f88cdb 0x12f43098b9f0f66 0x1b42ee853d0ab6 0x133c26c8aeb007a) (w 0x1fc10d87b28cdf 0x15ac2a987e917ee 0x17742b88a0919c2 0x134c26c8aeb007a))))) (q (q (q (q (w 0x78c22f46718cda 0x19bc3098a05173e 0x19b4338853d0ab6 0x181c036803d15d6) (w 0x25d40d185dd09b2 0x17f44d3850b124e 0x29c436822712aa 0x1fa303cb3b16a2)) (q (w 0x18dc07389d71baa 0x14f42ad84bd14ce 0x19b626984cf09b2 0x2fdc4eb8dd700fd) (w 0x15c4670856b0aa6 0x19b60d184d30cda 0x12f44eb86370d15 0x54292853d0aa6))) (q (q (w 0x19b60d1866d0ada 0x19ae49381a30cd5 0x1fa434d81b30c49 0x156c05d84bd140a) (w 0x338427585c70a7a 0x19be26c8aeb1346 0x1fa403f82750c49 0x281407180e70d36)) (q (w 0x14f42ad84bd14ce 0x41c228468d89b2 0x1894353869b1a62 0x1fa425e807f04ea) (w 0x282455a856b0aa6 0x16e42de868d0ae2 0x19dc269867f0cde 0x19b4335867d099e)))) (q (q (q (w 0x142c4ba84d915d6 0x249c0d1895500a2 0x2cec30385f3134e 0x41e5a880a710da) (w 0x9d60668379022d 0x287c08a8d2b19f5 0x2b3c23f80d90162 0x25d426c866711c2)) (q (w 0x26044aa80510a16 0x269c49381a3020e 0x23ec59d86070be6 0x41e5a880a710da) (w 0x45c69d80bb0fd1 0x11fe1b981a3126e 0x26447080cd13b5 0x14423f8927134e))) (q (q (w 0x142c4ba80e91a42 0x2d44053886d12aa 0x1bc4de447f820e 0x11fe265847e8b73) (w 0x208c24281b316dd 0x2bbc31b86f30c4a 0x6ce03685e11b5a 0x132e29f84c30759)) (q (w 0x22e37a812b0115 0x1236253860b0919 0x27144018b170b69 0x16d6683878d1366) (w 0x181e36485490e4d 0x3172333c07109a9 0x52335c3d3070a 0x7544f1466d89a6))))))) (q (q (q (q (q (w 0x19f62c185288cdf 0x19fe39b83f701fd 0x1a360c881a500fd 0x13ea348c6b31755) (w 0x161c29446978a92 0x10f4253851b0c1a 0x1ea437f83890716 0x1e543c988070f3e)) (q (w 0xfb436b8185035e 0xc34370873d0756 0x1cbc38b41858d72 0x14743e385668a53) (w 0x1b8c106838b0ee6 0xec44d8420d861a 0x159e39d82808a3b 0x1a22c3c6b5037d))) (q (q (w 0x16ca034c9d70886 0xf1c385460d8a96 0x1ac633d80148d53 0x1c220cdc19b00fd) (w 0x2d9466046b7833a 0x1d0439e86bd930a 0x67426c88ee8d7f 0x1afc4aa850b12ea)) (q (w 0x1cf44c2810f0e82 0x30c05b87e88d7f 0x19e1bd80668187 0x6e00e801b065d) (w 0x1aac18a89a90fd1 0x7b41bd80cd0676 0xbec493401d80ce 0x76257801c8d87)))) (q (q (q (w 0x1c3c12d82e90449 0xdec0038049196a 0x2cfc19d400783da 0x7b400387e9062a) (w 0xdec302801d00ce 0x4742ae8b34803b 0x14428784e908d2 0x1fa44aa804907ce)) (q (w 0xcec58e80b9062a 0x167c00e837b019a 0x10e40bd811c88d3 0xfb41a387930f52) (w 0x2cec16882050d86 0x124234825f04b6 0xc5447d89110fd2 0xcec1f383030626))) (q (q (w 0xe94066837b0172 0x2c7418540b98462 0x7405c80cd06f6 0x21b428885fa803b) (w 0x13644ba40b9803a 0x2234069850d09d2 0x7600e80b910da 0x57c2a285570979)) (q (w 0x12f20bdc9270173 0x4a409587e912c2 0x1f541de817b0722 0x1542078a9b0822) (w 0x8c61458927133e 0x6a2208c63b1281 0x6a60878c4507be 0x17dc21cc6bf0dad))))) (q (q (q (w 0x2db41ec89270132 0x23844aa86431302 0x156438441a98352 0x2c320d4c1a9021e) (w 0x1b414b44698132 0x15760ea810a8a1b 0x9c43f48bd70979 0x2cb4153829f00b6)) (q (w 0x14c3f445fb8516 0x4ac25e828b0252 0xe6414a80b880a7 0x10d41188053077a) (w 0x267c17a85fa8173 0x2e61de80b913f2 0x14c21a814d02f5 0x20d4139814e829b))) (q (q (w 0x12f42918521029a 0x14c08880b9096e 0xd3425e4053877a 0x2a6c09d812b04d6) (w 0xef469a811102ce 0x26c03f40b980a6 0x7c153826b095a 0x49c3f4802b12c2)) (q (w 0xa2c02e81550252 0x16c5518c00803f 0x1bd4095815f00aa 0x2e409c801f097a) (w 0x7e1de8053051e 0x4943f4805b0821 0xa2c00f8495093e 0x1f877a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21270224108091135279036919809000701958),(1,869298094457823392),(3,70126146961678702662951015),(4,128657491853445),(5,32644797613770723289374765),(6,1148524020402397338),(8,128657491853459),(9,128657491853475),(10,122059750637664),(13,1387146622408237061),(14,139650124816510),(15,9371815286988483043454),(18,106115086909494),(22,14765670533),(24,589390329264606280287106192309975546863640),(28,140200686084253),(29,1058473471150522470),(30,15638241382),(31,6789226074625289551974),(32,1130506321344372860),(33,28319894875150207070679122471971175489453024133124),(34,6752323580377053692001),(35,8560118007651766509701),(38,56826413320329801267052684),(39,92368641532036),(40,1630311),(43,9335119983066211582004),(48,1144045712696524903),(49,36724142580370994075939993579588624529),(50,940931155360002490648741994502),(51,1031423831812808851),(52,9408911440418742607968),(53,1823983139865886726),(54,15369789542),(57,869295345544437913),(58,15772442726),(59,17114718310),(61,14020097521898660306997),(62,9076626847212990832787),(63,11678236816),(65,815246651652546713),(68,869294245227552916),(69,66499000599488435621961876),(70,130857454641328),(71,7932928714643803938964),(72,70124486700667224745771140),(75,122060555821152),(76,974901),(80,125909316288644),(83,139646365671449),(84,7932955736791659724953),(85,117659959255191),(89,2576175535201395697160257873846278),(90,19948530510336330769154052),(94,1148524020133863577),(97,9371675658906017898622),(98,968374536876777616),(103,69826908061793),(107,14765670562),(109,68626385329631267509746511711729836087),(110,9076870068534930620518),(111,3456776133339972999802994985281808532812906500),(117,140200014946461),(118,11437445232199628939305),(120,7121271958906030162016),(121,64684541936379023288680550),(122,963870386419851410),(124,316950432973880953748131848233),(125,76775497462688417328537703),(127,38688024583653881769533465),(131,1144014369366974505),(133,316950432973885457347759218724),(134,1031425481885647001),(135,16980598910),(144,574462515688375871042698674200),(145,140204511314022),(151,9335183035110933627028),(152,1108009767845380251),(158,990896384176922781),(159,846779546632364180),(160,869294245496037524),(161,7121267469051036377190),(162,38690238463181244881805353),(163,89464348029142592689324040),(173,6491148538203333280464840870477855),(177,7748657933629921552881087796363295),(180,140203504885856),(181,7084410014100092207265),(183,1108009768114151602),(185,106113677893728),(190,4686036001307274682413),(192,14899847264),(194,309517956813362631720034557958),(195,7121289990349184671904),(197,88521357631584),(199,88521357598816),(200,106113677910112),(203,88521223381088),(205,783714856452989024),(206,16980353120),(208,88520954880096),(209,106113677860960),(210,106113677795424),(212,139654956556414),(213,1031440325292630162),(215,71947061722376946686559051478896926726),(217,71032952223036796331950182),(219,824258247879975048),(220,100067035119783),(221,9224480046622017118371),(222,572025879065452585),(223,69826908061761),(227,69827377569833),(233,1148535565005955174),(239,6936804533563103215656),(249,684616969194315800),(253,69827377815653),(255,1026919682362613907),(256,4706083584322330994628697533776004),(257,139102919360660),(259,869294245227552870),(261,140203101831270),(262,234991013240874057862871503236141138340979123733987358),(263,102263239450682),(265,92919941062758),(267,96218610196582),(268,100616656707686),(269,96218475946086),(270,100616522457190),(271,100617059360870),(272,819750800968704162),(273,783718705347706983),(274,819750800901554279),(276,1072094764259345772687951044649),(288,38388006945207401260097577),(291,1396185707433091110),(292,93696104699460626340290579),(293,572022030775132225),(296,1062977070777573539),(305,819752450236145829),(306,139104999809212),(307,4612149944718035689517),(308,115762395527214273718132796),(314,869294244623491222),(315,139102315061401),(317,38388006945207401595723824),(320,8590778469),(324,69827377815593),(325,102815948365981),(326,9076843043636752203878),(328,15637413991),(329,32644797613785567904186404),(331,9076870068534930358374),(332,128101494210625),(333,1396149973036613654),(337,2393596711475411548228010010525718),(338,71032841357924768882655372),(343,58337681405931764204232855),(345,7748657933629921552881087796363311),(346,8117414164280642871429),(347,38388006873147058308923428),(348,519972726879294643526573485491114769743938),(350,106115490046105),(352,9372008967614943068263),(355,131403183644834),(357,33249260523578037876727849),(362,38690312263668339139059757),(365,9076856556085707235506),(366,14811038588914364519153670),(367,14905257468874591666192),(379,75566571431390861570900125),(380,139103590645948),(384,1071984267951915110),(388,19949231608209971139887108),(389,125358419779732),(405,968374537212338308),(406,402936696221978287885440967875554118541350),(408,64684320570941040716038280),(409,70730204146705235658997925),(411,68727396434017),(418,70377267830825),(423,118209782161511),(425,115457138711701986000511035),(426,11806479192865823367209),(428,7121271970451103596680),(431,855785096552431766),(435,7121267468501817434214),(436,9076870065234516426854),(450,16980599013),(454,1139539911294394470),(455,539798683283568282616250826892),(457,38085258972452033805811718),(459,8781695123062290407526),(460,855787295844155546),(463,9224480046622352752787),(465,7121285486749423108249),(468,38690311993429270745948201),(470,9335106463470297022591),(481,1044961022464073892),(485,1139548707588710533),(486,869299743725199456),(488,8449437548707067355238),(499,824258248953856148),(503,819738703655927832),(505,3568293473951001783872876796633421469012328454),(506,96718788372538105631531039),(508,1810528),(509,1126020867551567974),(510,14610105065593773359110),(511,124826092412250233525387314),(513,16980418780),(514,309516445692932055387276156969),(517,311980235037580650697946431494),(518,869299194304995488),(533,140200551833744),(536,9371810785588483047585),(540,1143983582504353857),(544,1711437685778513980),(546,68626385287536470470765123845776400437),(547,11437445230550092947478),(554,1603406818917769252),(555,218258830065735),(558,108312768168068),(559,109412279795844),(560,116009349562500),(561,124805442584708),(563,1053962173263577112),(564,1396146124611698710),(566,139103053258848),(568,125358017388676),(570,66498963701488990584733843),(571,1148548761762930871),(572,1753287),(573,16577388646),(574,869287647083921553),(575,139646433468457),(578,810742502202318995),(579,120960037683296),(580,1783450743219552262),(582,33551713334925124348428332),(583,846777347407552660),(584,112710814679172),(587,70375656841257),(588,824258248618221716),(589,120407396073604),(590,129203489095812),(592,128108406833255),(593,1765436344710070278),(594,584378427566128469632441680012),(599,128108473950310),(600,9408681751889541537939),(602,15302434957),(604,51346137388573329983425090560742318133),(607,125359091278028),(608,14832345184),(609,139103053652064),(610,9408979025752456151136),(611,106115154485405),(612,869294244891959449),(613,9335106465118758625376),(615,14027432032),(617,14026940512),(618,114912656490593),(619,1769964137351897106),(623,74357018548586763449999413),(625,1769972933713297474),(638,122060220711062),(641,16980336788),(642,1031423831544315944),(646,9076870068535131684966),(654,14020102025498287628333),(658,14832738400),(660,115457101809208839960903742),(661,3501383072076922298811920849334702630886424594),(662,122608030015634),(663,427414925790639929054189556803552567246871),(669,163421989087109479419942584324),(670,14832853088),(671,139103053766752),(672,1139539363417489432),(676,140202699579488),(677,140202699612256),(678,122610244640864),(679,140202699120736),(680,1135028615890567264),(681,122609976205408),(685,122610379268192),(686,316950432973885457347759218733),(689,7084396500551558438976),(691,68726389776481),(692,479175728945957366103030450852910527152158),(693,122610245099616),(694,120960239009888),(695,122060556337248),(696,122060555944032),(697,999920077515260000),(698,1144036915529629793),(700,7708197101385844333972135254269988),(701,56826413383381845586116755),(702,14093889002891697938487),(703,1144036915530088606),(704,14093889002892771680311),(707,69825968529473),(708,1058473471150235812),(709,9408893442514988138592),(710,7121267467952061620326),(711,58337423097463289532391577),(712,1053969871523299533),(713,1022603459960737434918281764919),(714,285875021662149686770662569758172027278066406828187654),(715,8560226105037402456160),(719,15637749862),(722,8560280156481415594080),(723,15235047526),(724,139104999669856),(728,9408965512754617835616),(729,140204511576166),(730,2596457946921958837509613693607972),(732,6789226070226639249561),(733,1148542162075721830),(740,1044961021390069924),(741,1148545463496261734),(743,9224389965831564861542),(744,13208364209366676987945),(745,125352849416233),(747,131407277514854),(748,38690312263668338132402221),(749,131404995551334),(750,16577650790),(751,17114783846),(752,16040943718),(753,140203773485158),(754,1396149973036736550),(755,140203772993638),(759,1026941675749245024),(767,16040452198),(768,1144042963044647008),(769,1062975417483550822),(771,1148555358362910816),(772,896319142197739652),(774,1148555358630625376),(775,815240602996326472),(777,1044961022799724708),(778,1148547112965374128),(779,97318390276254),(781,465521676315952699018382164108),(782,55617339989819574940057736),(784,68726456590389),(785,1067479020399337619),(789,14020102025498220527661),(794,869297544769151133),(798,57430765657765662059315344),(800,16980074653),(802,1810457),(807,9335178528762594173030),(808,1071965574308085862),(809,869295345544568980),(810,1044943977483362406),(813,1648378493627318318),(814,1482901),(815,11275149415),(818,1071984266945257574),(819,114912656744545),(821,139103590424757),(822,122056529289312),(823,11363757354887533731885),(824,5152299082364369891264866816933984),(830,3911137636724356251714),(831,4685765761687045447705),(838,106114550341728),(840,14093889002893778599998),(842,117660629868608),(843,9408947481311798935648),(844,14056968488198980911154),(852,1139548160517431477),(856,1076482368611811424),(859,139105000063072),(862,1144040207890219104),(863,139646634803265),(864,9224218816401340883101),(866,74356833937021490886369432),(867,139103590449254),(871,129757741351014),(878,1071986465297473638),(898,11437553318590417379366),(903,1031424932129742981),(908,9408681751889541742758),(911,1135013221654036524),(916,140203706269886),(921,139102986346669),(929,14020102026598940377148),(931,1148522913172201523),(932,68726456590391),(933,1022603459960737434922039861303),(936,96718788228420168709496880),(937,139648178307169),(940,3547447),(941,1139548160517480635),(942,74356059205296692592320662),(943,17046896766),(944,15385134061506068627506),(946,3481959),(947,869299193029795985),(948,1031425481885646996),(951,92366023991336),(952,77075773269958246540673171),(957,139103590187110),(958,3547433),(959,83569930969112),(960,1144014369434083432),(961,3416373),(962,11437445230550361497641),(964,139648245604478),(965,316951038063930497432484724772),(968,3547445),(969,3383607),(971,3449143),(974,3383611),(975,3416379),(977,3547451),(978,10805747849),(983,3547457),(985,1108014716520022118),(986,16980459741),(989,138554170384508),(991,3285359),(993,4361084533726976013842531285221436),(996,89070240825416),(997,3514721),(998,14832853116),(1000,3416421),(1001,3449189),(1002,106114751766686),(1004,3383655),(1006,103366442524819),(1007,774708206148550700),(1010,68726389481513),(1013,9076667383459068944550),(1014,1026909785281298532),(1015,15237560108916392214578),(1016,125905692598374),(1017,12886147136),(1018,963859390498111574),(1019,810737003167514676),(1020,8449410519962276364451),(1021,864780198695960640),(1023,3416445),(1024,6715430087282637553718),(1026,14362869824),(1028,3137845),(1029,2580789),(1034,125906229502054),(1036,729666712316706840),(1038,767568767338502252786396577833),(1039,9076829517442761146470),(1041,129205167038566),(1043,477902286077384006811490975896),(1044,7932928714642730197138),(1045,609135717120743051502428504166),(1046,1134996176338190460),(1052,609135717120774578350027063398),(1054,38388006913682203868504096),(1056,1148555356886458470),(1058,1062977070777794662),(1069,9335043398780787884076),(1076,140202632290479),(1084,140204243247326),(1085,32644797613770723155132457),(1088,128657491853468),(1091,156),(1092,70375522770997),(1093,16980091061),(1101,108312365498509),(1104,7010586999660439847014),(1115,990880988396667012),(1118,8560230603689764896913),(1128,986391133604241540),(1131,70124486763724767159984230),(1140,1396149973036736534),(1143,1139548159980830930),(1147,77075773301490041740353689),(1151,9408708775136103604384),(1154,125358017388681),(1158,8590778409),(1162,120959433859220),(1174,2580791),(1175,9372081002112122069045),(1177,9224480048271284650086),(1179,828762947690086502),(1181,62870636635070970534658181),(1182,32644797613773472336879657),(1188,1135012669683114037),(1192,563014831385944129),(1196,13758603397),(1198,1135012670756855861),(1201,609136625364764877852272533606),(1203,1031433178601300070),(1205,9372080991117005791285),(1208,68613218786218541195608166),(1212,9076870068531105128550),(1213,14020102025498287628341),(1217,1387177408666705940),(1219,8707894635969509474406),(1220,14362091606),(1221,1753185),(1222,139104060186811),(1227,886458763938104537795170590761),(1228,1108014716520284262),(1229,815244452360765512),(1231,106115691405456),(1232,6752301057431114416230),(1233,1031449122392187012),(1234,10268876872),(1235,68727396433985),(1236,1044961022799323269),(1241,3449141),(1243,1139548160517480629),(1244,140204578537635),(1245,7895936133009253769302),(1248,11363649243207575085076),(1249,1387141674270367764),(1250,3481957),(1253,1020101282683417014855480549426),(1256,33249445000048514215288873),(1257,9224480046622621261971),(1258,11275083816),(1259,12953460894),(1262,74355727132375418508853392),(1263,14056995480657270898720),(1264,1139548159443738805),(1265,11363757329598632009764),(1267,11363649245956488470569),(1268,1044961022799421613),(1269,770037394673712985612833144877),(1271,11879686302),(1273,11363649245956354228269),(1275,11363464594523139973161),(1277,128099816112168),(1278,846776247694688413),(1282,135254830145734),(1283,74355948493304303560368272),(1284,14765203603),(1285,1148557008100139191),(1286,14020592919508079820860),(1288,1753240),(1289,886400735498763035597200613417),(1291,100065961246871),(1292,1062975417483559014),(1293,93397747389617557686108270),(1294,3383679),(1295,135254360244374),(1296,140200686117008),(1297,139104999669917),(1298,8523849832),(1299,9224425999028509573298),(1302,1112492474403037337),(1303,6789158511833712345232),(1304,140200551866512),(1305,833265447134036008),(1306,1071986469257093289),(1307,74357498213472275195568230),(1308,801725406134829203),(1309,106115691372688),(1310,64878166155329),(1311,56631627620417),(1312,1044961021792911524),(1313,138004078829755),(1314,9224403464531858751532),(1315,563014831520391233),(1316,869298094323474579),(1317,38690238368600704434978861),(1318,99516138307731),(1319,1148539965200285846),(1321,14765744276),(1322,139104999669933),(1323,1031427681110368419),(1324,1139539363216588896),(1325,846777897163497635),(1326,106114751733918),(1327,57732997045113125986312340),(1328,8560158545546373832840),(1329,96718788498638895332040745),(1330,7121285486199130292377),(1331,122060220809366),(1332,869298094457921696),(1333,869295345141883030),(1334,11879653534),(1335,465518653890705178656339263620),(1338,1148555359906439351),(1339,1603338098971279396),(1340,1387138925356941332),(1341,9076626847213192241302),(1342,882806694182420628),(1343,14020102025497213886517),(1344,114852675801898520173576237),(1345,139102986395829),(1346,140204713017564),(1348,9408668240540568117398),(1349,139103792046268),(1350,846776247359135892),(1351,89070240825369),(1352,8590786615),(1353,9408708773487171707040),(1354,130306222432404),(1355,38688024583650033143226409),(1356,9298023787845046935576),(1359,8560118009301034098824),(1360,103366307348534),(1362,139104999710877),(1363,14020102025498287677499),(1364,74355948493304303560343689),(1365,15235514516),(1368,15637414006),(1369,138001259675772),(1370,14765711508),(1371,1058471818124632210),(1372,139102650605721),(1373,1139516820879122589),(1374,9408947485160425111702),(1375,9371810715761507786807),(1376,108314177724548),(1378,619044377214654560521313239220),(1380,968371786755547283),(1381,1062977070777671843),(1382,1139516821281636376),(1384,1396185707433091094),(1387,139104127500332),(1388,94905362591999278646181930),(1390,990907378890457220),(1391,14020102026598940508220),(1393,1387144423317872676),(1395,950359038520238226),(1396,128657626185932),(1397,125908175495301),(1398,1148524020469530784),(1400,125908847050957),(1402,130307497607292),(1403,8707908163813707686051),(1404,96718751605150747778801712),(1405,96718788228420167769858080),(1406,11364032118995359801380),(1409,64986551989824697889136788),(1410,869298094726381728),(1415,106114550341785),(1417,1108003719121936531),(1418,120960708944025),(1420,15237582615918338859061),(1421,1396180759362289671),(1422,950360688593019028),(1423,11437445230550093021225),(1424,7932928714643804045465),(1426,1387141124380270633),(1427,119859250946199),(1429,11437512782895236112425),(1431,257522057164172485525500239908),(1432,8590786613),(1433,70375522607145),(1434,122060220711091),(1443,120960373244061),(1444,3481897),(1445,117660629672000),(1447,93699942342874822175342647),(1448,17046683745),(1449,9335119974269178806296),(1450,57732997049617274966818949),(1451,9224480048271284650147),(1452,7121289988698977632404),(1455,1139516820744978585),(1456,819750800968704165),(1457,16846127252),(1459,139104798605517),(1460,41542533232721410962531291272490033276),(1461,55617007930405251917725829),(1463,108312969625746),(1464,16912449561),(1465,1603340847884836900),(1467,869299194036560032),(1468,1126024166086426726),(1469,11437553339481406758953),(1470,1753113),(1471,10921215660898096848934),(1472,75565907353110007013286051),(1473,12885696576),(1478,11363464595622852927529),(1479,1139541012483932224),(1480,309517654655852345188011122724),(1481,11437841569857289994281),(1482,7896021708000048857174),(1483,869298644482179126),(1484,8634058123374821933128),(1485,1108007019066613958),(1486,1032480683002389265717458739241),(1487,1108007568553484435),(1489,7932928714644005470361),(1490,7121289985950198505625),(1492,1148547111555825837),(1494,14362787959),(1495,11437445230550093045801),(1496,869299193298288797),(1497,609122116668419432823647404168),(1498,1144019321196298385),(1499,139101979811997),(1500,824254399589310608),(1501,1044961020786090148),(1503,7010591510957521100953),(1504,65893320078453872773988488),(1507,8670825501388973645981),(1508,55617340003333672759754888),(1509,999917328065290393),(1510,55616971036922052972101768),(1511,6641530511650326749316),(1512,1148553159742546110),(1513,16980304025),(1514,9224227824150619988131),(1516,1148539964797468849),(1518,70376663851049),(1519,70375522623529),(1520,869298094525046944),(1522,9224480051571094864050),(1523,8449437544858776797320),(1525,7121271975400449507472),(1526,10201341976),(1527,1245281),(1530,12215058486),(1531,128658230165701),(1532,8191345281055680061594),(1533,11400619292548458135574),(1537,13134644787066249257001),(1542,1053962173935091798),(1543,58337681405925716353351833),(1544,70375657218101),(1545,572013784303411253),(1547,6287965451343852906103033670590514),(1548,70124191552762045392953493),(1549,999917328065093785),(1550,1135012671696379957),(1551,2251600032976984778332598683672619),(1552,9298122885730224545845),(1555,1139548708125474840),(1556,1053962173263740972),(1558,1053962173263806516),(1559,1139531664621731892),(1561,139102986281117),(1566,69825901109289),(1567,14093884482798926438459),(1568,13134568225872584024105),(1572,7121289990348714803263),(1574,9408708775686597681322),(1575,945824880326280696910781620283),(1577,15238145581817094758450),(1578,34894779011851728648353300423902981272930318041118),(1579,9224480051020600803506),(1580,139100905971756),(1581,828750302635237509),(1582,139105000005820),(1583,100067638698036),(1584,1139548708125704244),(1585,139104126533676),(1586,1026890542417977385),(1587,15301681193),(1588,1139541009933041716),(1589,16980123837),(1590,9408663734191557648528),(1591,1139548708125802560),(1592,139102986543292),(1593,8590975080),(1594,563014831385878569),(1595,1135035763589218428),(1596,70376663851081),(1600,1396215947962236935),(1601,70126146975197199670255779),(1602,16912449633),(1603,106115557138476),(1604,1071986469257224337),(1609,12953559221),(1610,138552827412577),(1611,1139539363954925765),(1612,869295895300382880),(1613,255037713202853319576387919880),(1614,15235317908),(1617,12080390196),(1619,125352916467753),(1621,139101375537305),(1623,125359091237068),(1625,272378244514438206082985115689),(1626,70126146975193350909665413),(1628,128657491853384),(1629,1253525),(1631,139100838903866),(1633,14765416596),(1637,6863004039872313966650),(1639,16980336828),(1640,13154590813),(1641,1139514072300470316),(1642,1144036915530088609),(1644,8080520683829603762316),(1645,9335106465116410019864),(1648,14765711556),(1649,74356870952116174965637269),(1650,52894600262762031548563522),(1651,96718788498638895332065325),(1652,1387177408666705956),(1654,465521676315952699018717667461),(1656,1053967671761666148),(1658,68916889172723393220526228),(1660,14020102025497549692988),(1662,869295893689606294),(1664,9408839397670125191322),(1667,1387141674270367780),(1675,828749752879448200),(1677,6752269527286323290248),(1678,1148555359705112759),(1679,6198790626286433509400),(1680,118210789040281),(1681,8449428533810962776118),(1682,140203706245335),(1683,1139548160450371757),(1684,968380035307593881),(1692,9113754549483296104617),(1693,828750302635278469),(1695,12147957909),(1696,122060220588179),(1697,6789163015433339699345),(1700,1139548710340739144),(1702,14020097521898190544941),(1703,563005483121025065),(1704,130306759041148),(1706,1062975421308838021),(1707,70124486732196270763475077),(1708,8560118009301034123397),(1710,125358419640452),(1716,579417600612967842296559280261),(1717,9076626847213796245663),(1722,1112518865903722660),(1723,140204712886460),(1725,815249400431583365),(1726,92369782382724),(1729,8523677761),(1730,139102248345788),(1732,15301681255),(1735,815240603197677592),(1736,140204578537530),(1737,8412661146452304756873),(1739,1062977070777794708),(1743,995398333597196435),(1747,139105000054972),(1750,129208187396260),(1751,138004079018171),(1753,12214607926),(1755,125908846583941),(1759,139103993299132),(1760,125359090729101),(1762,125354258882692),(1765,9076816018191502762162),(1768,1134977483164008549),(1773,140204577882170),(1776,9408970000958800429108),(1777,102266795630643),(1779,117654791430230),(1780,1148553159608295574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471449 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c2e382f31135 0xef431f85a1054a 0xc5c1cf405384e2 0x244400f888c8173) (w 0x7e37c83af12d6 0x1142088c62f0ab9 0xf4c47e41258346 0xc4c5af4139878e)) (q (w 0x536305865a8277 0x21320afc06d0b85 0x5ee519885706ee 0x21aa118c2e7161d) (w 0x2d846ba42738a22 0xa3e036830101ba 0x16a214ac19d1411 0x14b40a942a58dd6))) (q (q (w 0x13040638a090ae2 0xd36285895285e7 0xe7e42883af10d5 0x14321e3c08705b9) (w 0x17a432c85cd0bba 0xb340b54411840a 0x69a0b5c42b1462 0x68403f449f8292)) (q (w 0x12f614183e2895b 0x1c8c04b816b0ae1 0x11820b5c6c90c0e 0x63c03f446189ba) (w 0x1b2434b450d8342 0x12c5f5452389b2 0xdd412a858f0abb 0xd9e1b3858c8bf7)))) (q (q (q (w 0x21f22c6c0cb1059 0x8c42c7463f816e 0xd743b3807e8463 0x110c5df458f81ca) (w 0xc1ba85fb14ba 0x8542c740038462 0x90c5f5458f8006 0xc11883750096)) (q (w 0x8c42c7811a8007 0x1fd2001c00306ea 0xd7a118c0bb0196 0xdd411e804b1476) (w 0x2c3c089458f8006 0xd622fdc37514d6 0xac3e4435994d6 0xf2c552887c8cb7))) (q (q (w 0x79c45c817d12a6 0x2f44aa894f005e 0x21f21e5c00306ce 0x22e40be89531576) (w 0x1f41e587c903b2 0x253c001823f06ea 0xf2e1b380bd12aa 0xf2c34f89a50615)) (q (w 0x2ec2fd43cb8006 0xf2c46945fb81c2 0xc0ee81db0797 0x7ac0f783ca8d2f) (w 0xc2fd86970f92 0x1a5e0d1811c8797 0x1a5a361c50b11b1 0xc1ba802b0a1e))))) (q (q (q (q (w 0x19b451d46cd8796 0x220a369c1a3024a 0x25bc0be89731576 0x23640ec81dd117e) (w 0xc28587f5172a 0xd9c0288d210796 0x25d20bec6cd0bf6 0x144690850b017a)) (q (w 0x2f61e5817d06ce 0x1d9a0bec37506b1 0x297403f825d06ba 0x2c3c1ba817d1a36) (w 0x105c5df417d94c2 0x2f605e817c86b3 0x15b20bec0271275 0x148451d835d89a6))) (q (q (w 0xd9e36981250afe 0xdd42c781090ab9 0xe00180bd049a 0xd7c2108dad04f9) (w 0xaec53682f101ca 0x8440ee87f91906 0x2ba05ec3750636 0x35ac0b8869f0176)) (q (w 0xc741ba8a6d0486 0x85403f40af81c2 0xdd4057817104ae 0x4b430940af8096) (w 0x2bc554863d0d3a 0x12c1ba80bb1472 0x2f43e480e1063a 0x202c57140af8092)))) (q (q (q (w 0x240418386e30716 0x47c0b8807f083e 0xecc1f580bb1472 0x7a411e88b906be) (w 0x31b44aa80af0386 0x19c18e80e111a6 0xdd4024804b0f92 0x2be05e8003122e)) (q (w 0xdd40b8c0bb0231 0x38431f8118847b 0x253c1ba85e9015e 0x21f2121c5f10bd6) (w 0x29b417480e516d6 0x2f412187c9196a 0x17a42f885eb129e 0x1246ab40bd86ea))) (q (q (w 0x2f435a8a3c8487 0x2552126c003122e 0x253c18d8c6d0496 0x9746ac80af0f92) (w 0xdd4536807f042a 0x2be00189170d6a 0x2bc072818f022d 0x5f2057c375049a)) (q (w 0x5f617e81a109a6 0x1f240f7894f147e 0x12c17e825f153e 0x31b42c389548497) (w 0x92c02487c90636 0xdd405e8003122e 0x97c54f865a8577 0x3940c7811a85d3)))))) (q (q (q (q (q (w 0x93415d82e914da 0x245c1ba824b015e 0xdd419d40af8006 0x63e4cd80cd0622) (w 0x134c2b6846d00c5 0x1afc4a98c6d0342 0x304439b87410e7a 0xc6c001891706ea)) (q (w 0x14240d0811c80c7 0xdd4590894b18da 0x93660989548497 0x161a031c1d900c5) (w 0xc48b82bb817a 0x92c356830a85d3 0x1f2401582e912aa 0x93c11f825300c6))) (q (q (w 0x2bc302822713f6 0x1ada031c18f11a6 0x189c4a9824b821e 0x27145b989a7147e) (w 0x1c4c35a89f30f1a 0x316a127c1d50766 0x2a44a585090342 0x93c181874718da)) (q (w 0xc48b80bd06ea 0x345c256811c849f 0x252a129c5090196 0x1241ba8253069e) (w 0x22e41788255042a 0x93e1ba8049049e 0x22e44a985591865 0x94e1d983b510fa)))) (q (q (q (w 0x1ad412781bf12a9 0x89c05789fb017a 0xc48b818f11a6 0xbf463641bf80c6) (w 0x934127c31b11ee 0x234c03181bf0f92 0x89c05789fb031e 0x31b2031c003122e)) (q (w 0xb845e440af8636 0x18c070823c831f 0x31b415d8954837f 0x18c18e81bf0096) (w 0x5c2031c003122e 0x5c607083750096 0xc740b88c6d0871 0x13120b8c0bd0d6a))) (q (q (w 0x67432486390b16 0x25cc0dfc6e50d6e 0x8f659887410e7a 0x12402580af0fe9) (w 0x24746c18974815f 0x1b5a126cde70006 0x25bc23c8967017a 0x25d43598737049a)) (q (w 0x2f9a126c003123a 0x7bc024837505fa 0x181435589a88577 0xaee15d824d18da) (w 0x1fd2170c9bb0ee1 0x247415d82e982e2 0x259c12687130006 0x2bc5d942bb88f2))))) (q (q (q (q (w 0x3c18d821103ba 0x93436583750576 0xd7e2df868a8577 0x934001823d1239) (w 0x252c2f6831111b2 0x1aac51b82bb12de 0xf2e23c824d0d96 0x30420e9c1d30499)) (q (w 0x25bc001891d0e82 0x5f446c841f8576 0xdd4536825f172a 0x2a7a0bec04b00de) (w 0x31b4025837505fa 0x6dc1004421849a 0x29b402583750fea 0x6de1268c6d00de))) (q (q (w 0x10840db800502f9 0x74c1268c6d0576 0x187402382e882fb 0x1bc02581d302fa) (w 0x24741ba83cb18da 0x11e12687130006 0x167a0dbc2e10499 0x13ba100c0470522)) (q (w 0x25cc441819d1376 0x2e5411e88d88523 0x1cf4148800f049e 0xc48e82010e82) (w 0x11e02385e9049a 0x33b20ecc1d9049d 0x220c0c782f707c2 0x192c0b880af0fea)))) (q (q (q (w 0xdd439e89730dca 0xbc43898003123a 0x1ad436b824d03b2 0xdd4178803f017a) (w 0x2dbc45f824d015e 0x164252403f808e 0x11c202cc4950966 0x8fc34540bd800a)) (q (w 0x2f425984a900b2 0x12c403e8c6d05de 0xdd445f803f063a 0x11c15d824d0d96) (w 0x4d405d8a38807f 0x6dc54480bd0926 0xdd418e80e10962 0x16602382bb049a))) (q (q (w 0x220c0cb84d30135 0x35ec46c409b883e 0x31b40be82450136 0x2bc10c803f0506) (w 0x16422e8029049a 0x2dac4414029808e 0x16422e802906b6 0xa60238375042a)) (q (w 0x19e421586a70e49 0x95436582fd1766 0x1f40578b6f04b6 0x93436583750052) (w 0x2cbc46c4029808e 0x17ac5d981c3172a 0x1c6448381d30b36 0x3c18d8211015e))))))) (q (q (q (q (q (q (w 0x25bc02384650052 0xc48e83750576 0x3032007c24d0d96 0x143c0314029896e) (w 0xfe00780e91142 0x34ec2a981a10c79 0x1ab401f832b09fe 0x1b4407483750152)) (q (w 0xd5c4ee403f801e 0xdd469d8b550342 0x3c01f86d101d2 0x12c0d0811a808f) (w 0x5e40288bca80b3 0x85410c805900fe 0xdd4023832b1642 0x11e01f800f01d2))) (q (q (w 0xdd41ab8b550655 0xfe01f800f01d2 0xfc590834f0431 0x18a007c375001e) (w 0x1424007403f8a16 0x26e28588d280fb 0x17cc2e540a9801e 0x5cc1f440af8bd2)) (q (w 0x13a205ec4510896 0x114208dc02d179e 0x1c8433641718d1a 0x19a434681711442) (w 0x65c260857082e3 0x63e35d86d682fb 0x22fc0d0c50b1171 0xdbc066808f036f)))) (q (q (q (w 0x136c47741d38622 0x17ba0ecc5430dd2 0x22e2100c1730982 0x144c427423d8a26) (w 0x8fc0e988ae847f 0x152c56b41d39172 0x3a126c727048b 0x223c11e884f0342)) (q (w 0x8f611e884e8343 0x932127c4c110e1 0x1afc35b86cb0846 0x93637587370e82) (w 0x22e212dc46d1509 0x17f436b42918bfa 0x74c04c82bb8342 0x24f430642e19172))) (q (q (w 0x22cc3138c6315ae 0x2314372824d0d6e 0x1cf439b87410d7e 0x22d40e981a105c2) (w 0x1b9412286b68343 0x30a42aa870883a7 0x142445f424595ae 0x74c122824d8aee)) (q (w 0x1b945058a750cc2 0x9342a541d38342 0x1b2c20c86ef0e4e 0x181c0db42458342) (w 0x9363768d1c836f 0x1a8c2dd8b33111d 0xb860d08c111082 0x2643518ab10b21))))) (q (q (q (q (w 0x1b5c2f888b885d3 0xb8446182e90246 0x93461484190132 0x10640db41238342) (w 0x275c34341b78342 0x15ca170c71d0a9e 0x139a174c8690d1a 0xba435282e10966)) (q (w 0x1cec0db8525099e 0x9141268c290246 0x48e0d081d3118a 0x223a0dbc31b16ad) (w 0x231c39786d70522 0x8f20e9c1230132 0x74e0d081d30006 0x8f60d08abb10e1))) (q (q (w 0x68422583d910e1 0x6840c685b8848b 0x68412289d7047e 0x8fa11ec8b9047a) (w 0x68445c823d06e6 0xd720e9c1d3118a 0x1a3439788c5033a 0x28ec45c82bb0e6a)) (q (w 0x48c46381d3082a 0x21c2091c1a10132 0x68409188af098e 0x6860c889d68247) (w 0x74e1b182af0895 0x68622681a10895 0x8f635c85f31425 0x8d211fc30f0491)))) (q (q (q (w 0x30a200bc0170032 0x21e403b81811a4a 0x281402886c90a92 0x22fc28785490d92) (w 0x143c12742458a16 0x8ee11d86828493 0x180c126c6751831 0x1f7c0ee89790426)) (q (w 0x17745758ab51412 0x17dc2f8888f1186 0x144c42785e90bfa 0x92428588bf09b2) (w 0x9143c088c6849f 0xf8a091c24f0246 0x1bac388856d0346 0x12fc47784b30952))) (q (q (w 0x2ad467080cd0806 0x92409188c504ee 0x143c45f884f09b2 0x181a091c50b0a26) (w 0x2fe2122c4d31442 0x136c2b58a67142e 0x168c18f86ae8493 0x48e09188b8849f)) (q (w 0x4da13bc5e30e59 0x17dc3a44291800a 0x146c253852a855f 0x1bf437f81610146) (w 0x1cf437083ab0716 0xd243d587ff0f3a 0xfb418687a90f26 0x18441ff40a38d72)))))) (q (q (q (q (q (w 0x13642ee844482c3 0x137426c80f48577 0x2fc296815481eb 0x361454a84bb0ae6) (w 0x119a170c5590e22 0x1b9c37482e10a26 0x16a415282f30d4a 0x31c463742a582e6)) (q (w 0xa961528a230ab2 0xa92174c6e301b5 0x4bc55242a58a1e 0x4be2ac82f90e22) (w 0x9520dbc6d1036d 0x141c48e4255842e 0x144c42b42ef9572 0x1ada177c3d905de))) (q (q (w 0x31c2818b63171e 0xf64177851310ae 0x32aa152c559054a 0x65c14a852d19ea) (w 0xa56063855902fa 0x31c177c51110b9 0xb845cc42f3825e 0x1b9c37480d1017e)) (q (w 0x16a4320812f0d4a 0xa9448b82f302e6 0x4bc1ec8916825f 0xb8643b812f854a) (w 0x46608b8d7d0231 0x15b2179cc8909a9 0x62c0cd42f78a1a 0x213455c886e8337)))) (q (q (q (w 0xfd217cc8ab1146 0x60c25142fd8e82 0x3484426417f82fe 0x18bc28e41839146) (w 0x1ba41d6810e861f 0x243a1a4c6b70dce 0x22321a7c3bd07ae 0x13643a541a98352)) (q (w 0x1c3469387b486af 0x114c20e8a5c86b7 0xf5c091435d889a 0x9e4161829686c7) (w 0xb9c2254279858e 0xdf41ae8b0f0836 0xb9e4e881228587 0xe3a1aec4570911))) (q (q (w 0x14fc616438f93de 0x6340bb8a2e8797 0x143433643e380de 0x48a1fac4251462) (w 0x18e402b43ff877a 0x107e17a812280af 0x462210c7851195 0x864415442381b2)) (q (w 0x2eec09143d187a2 0x10e628988d28857 0x1116186840115b1 0x122646e85f711a5) (w 0x19cc2ff850d0029 0x2bac3fb860312f2 0x17f446e889109b2 0x234c28785f10bee))))) (q (q (q (q (w 0x1b5c2f488d9173e 0x234a252c43910a2 0x1b5c25285dd0be2 0x1fda252c73d11b2) (w 0x184c13481dd0176 0x1b457583f70d22 0x15ac46e889111c2 0x17c42fb85fd0a92)) (q (w 0x157c26c88d30a1e 0x17a421c8851094a 0xedc39e86b90dae 0x129604d88d9119a) (w 0x12b663b846d1101 0x12b625684c30aa1 0x24c112ca9f0449 0x23426a88bd00e2))) (q (q (w 0x7a409144b18d12 0x118e2d3846283d3 0x82e2fe820b129d 0x234c259c9e90245) (w 0x1ebc1148ce7096f 0x17a420887171022 0x1b436d83f7045a 0x4422f422d8412)) (q (w 0x48a25dc0130012 0x11e418044c583c2 0x140e3d985e10bba 0x29244228b6f02bd) (w 0x14e429745079596 0xebc53f897b15a2 0xc1439886db0802 0x200c3c3879d0f26)))) (q (q (q (w 0x15344eb451b9366 0x14ae2cb868b0ae6 0xec4568892d0715 0x14e636d830d0802) (w 0x33a400085370a35 0x100c64b86c68a37 0x17743d989530a6f 0x17a42aec94b0aa3)) (q (w 0x82c0538c670bfa 0x161e10282090bf2 0x17fc58783791609 0xa2c6aa845e8b17) (w 0x278c2c7c12310fa 0x160c2538c548b2f 0x18ac15b8adf0a32 0x160e39786db0772))) (q (q (w 0x165c4d988030b1e 0x163e494806d0d72 0x163e2c78675089d 0x48c4d988030b05) (w 0x163c1d283bd064e 0x162a2c1c9290d72 0x160c469858b8776 0x10241a1855f173e)) (q (w 0x1c5c38a890107d6 0x1ae41158a1d01b6 0x82c4aa872f0db6 0x2c3c14684110bf2) (w 0x1b42ee82970bfe 0x824102885d0bd2 0x108a06dc5fd0b0e 0x57c568833503ee)))))))) (q (q (q (q (q (q (q (w 0x204431387590a0e 0x162c48085810a3a 0x1b41bc89e90246 0x21f42bd8596866b) (w 0x48c05883a50c8e 0x278c53c83271202 0xcd4469830519d2 0x2c3c06d87870ffa)) (q (w 0xa5c48b885d0bfe 0x89c2ee8411051a 0x1cbc2c3822b0bd2 0x1b42fc820b12aa) (w 0x252c10485fd040a 0x8b44a540db8bfa 0x255439786b901b6 0x8242fe85f90416))) (q (q (w 0x814633855d040a 0x36e2fe85e90412 0x11e418085e10a6d 0x17f42f4820512a6) (w 0x82e10480db09e2 0x1ebc1148355096d 0x1ae41fb85291022 0x3c2116c72f0db6)) (q (w 0x24040668ad101b2 0x29c42e858b06f2 0x8b448b88110eb2 0x2554284806d0cb2) (w 0x19d456582c6866b 0x24041dd844f0736 0xcd4294858107d6 0x1cbc36d86b913d2)))) (q (q (q (w 0x196411689170d1a 0x255428485ff00da 0xadc29a8570858f 0x113a19ac3050772) (w 0xcd21a1c2f5077a 0x1b6c35c89e31436 0x4b429943358e5e 0x1fc3e4853d0a9a)) (q (w 0x355426981e117ee 0x191c345815f108a 0x234c19a812305ea 0x8b448b868d058e) (w 0x1784350869f0d36 0xa3428486590bfe 0x8ac23c89550602 0x82c06d84f10bfa))) (q (q (w 0x1b410285e90b96 0x34e206dcc670412 0x2a4464412d8c0a 0x5ae2a4816a83c3) (w 0x2172105c6470245 0x1cdc35986d70be2 0x1ccc091422b83e6 0x133c25f8a10858f)) (q (w 0x19241d643bd8ada 0x369c66d44118c72 0x3ac42544239aee 0x1acc436809910a2) (w 0x141e2a485b281d7 0x147650886e50a1e 0x142c287854910c5 0x215a2aec5b30a67))))) (q (q (q (q (w 0x11de0758477134e 0x11dc28785491421 0x1a8c2dd884d0bfa 0x1dc28e886b0aba) (w 0x14cc5028a1088ef 0x11de365847700a2 0x1e743cb87fd00c9 0xaac16e40658f42)) (q (w 0x21c032838902b6 0x1b84051843d0ea2 0xc341f6873d0756 0x18e40ec846680cb) (w 0x212a051c6490c86 0x1b9435b43ab88da 0x11de23b885c88cf 0x16a2051c0a308cd))) (q (q (w 0xeac3888649184e 0x21b41158857159a 0x28ec22540a38146 0x1b941ef84228757) (w 0x108e115886d1096 0x119e115847710d9 0x1aba23bc12f1095 0x11da28ec461063a)) (q (w 0x8ac42b446788ce 0x1e7450e85948a67 0x2edc613455d8f26 0x10d423b45839096) (w 0x161e102830088ef 0x160c1328b530e15 0x151c425458b87a6 0x162e2c5858313c2)))) (q (q (q (w 0x21b22c7c0510a45 0x17cc508858f144a 0x1ae419b858b10d6 0xcde2c5886b0be6) (w 0x1d2206fc23f01bd 0xcdc42b858b8be6 0x1654211886a8b2b 0x28a19bc33710ae)) (q (w 0x1cec486442397da 0x48c31a884a8b2b 0x2a641cf83b910aa 0x21441a082270706) (w 0xfac40e439f90d6 0x1e1c05e88630f26 0x10144fb82d10b1e 0x5cc57683d50246))) (q (q (w 0x1cf443688570072 0x17cc425890d0e5e 0xc141a082270706 0x108c1cf886b10a2) (w 0x248205ecbed066e 0x2c7c2e883eb0342 0x242a19bc7930fb2 0x29c44389210072)) (q (w 0x1bec19b87cf1882 0xed41d7890d0e76 0x253a01cc305074a 0xe416583378a26) (w 0x89c1a083250706 0x166c19b4039817a 0x108e0b98886873f 0x163e58f83eb089e)))))) (q (q (q (q (q (w 0x6445ea88d10265 0x104c1a186f1001a 0xcf410780d50182 0x163c181830d13fa) (w 0x1cec07e82350386 0xf3c2f98209014e 0x1f44601812305ea 0x1a341358c4c801b)) (q (w 0xfac186844f041e 0xbd4006829b0696 0x29c39d82090d72 0x1f446018123079e) (w 0x1d643be8337122e 0x144c21c87e10fb6 0x125c39e839f047a 0x8f2006c0bd0072))) (q (q (w 0xe605e87d9073e 0x10e409183dd0e21 0x16bc4e081cd0c4e 0x2ad423280b114ee) (w 0x166c2f9819d19c2 0x1f3c3c38a1116e2 0x2f42888513129e 0x100a006c039001a)) (q (w 0x144c4a98039833a 0xb7a006c0bd001a 0x148c508406b80d6 0x2f400680a700a2) (w 0x3f633582e0801b 0x3605e85110019 0xe941eb89f70245 0x29f40d584ea817b)))) (q (q (q (w 0x10a099c379019a 0x17444a74017802e 0xe1405e8c5c8087 0x345e989528357) (w 0x252c24b873b0a1e 0x25ba107c50f0a12 0x189c321864b05ce 0xa6c12d88828537)) (q (w 0x83c125425b841e 0x142c4e8894e8497 0x192c09186430c4e 0x2602125c25b0496) (w 0x189c321864b05ce 0x83c08786b704b7 0x142c4a7424b8496 0x2362173c96f05bf))) (q (q (w 0xe4173409b8136 0x4ec48042e7841e 0x241a09dc50b122e 0xa6e14d891d131a) (w 0x1cdc006809b0276 0x1f843ac82470dae 0x17cc35c82e70ba2 0x125a09dc24b0412)) (q (w 0x6ac4b742e78e6e 0x6ac48b4343923a 0x17441a1850b129e 0x1e543cc87830eca) (w 0xf042d44343860a 0x245c480839f8dd6 0xd0c123829b0a16 0x824125813b05ce))))) (q (q (q (q (w 0x1434243413b841e 0xa6e1a689728497 0x1d643be80171381 0x17440e887e10f22) (w 0x4ec14d40178412 0xa6e5d8887c8277 0x1f6423484f90ba9 0x27dc3c382e78f26)) (q (w 0x17cc10482e68687 0x32746aa42e78d72 0x2fda011c04f0046 0x542b68ba90a42) (w 0x153c07a84e8869b 0xfac14d43c18ab6 0xa6e006820f0346 0xd341ea84d300bd))) (q (q (w 0x171c150829f08d6 0xe242cc82611aaa 0x1e54279879f0ec2 0x70c14d8baf1966) (w 0x24043708ce9075e 0x1e1c512810711fe 0x245c0d182f505ce 0x5c4a786470fca)) (q (w 0xc1407b8341105e 0x83c35c85f30a16 0xee41a1405f801a 0x17cc35c805f0246) (w 0x115a02fc3050412 0x59420583fd0902 0x2ebc2ea8235144a 0x1e4c3ec8b4908d2)))) (q (q (q (w 0xb5c16c87870f1a 0x10140e589f705a6 0x8242f986b90772 0x9bc5744261860a) (w 0x1ca427282310a96 0x226c33b81150542 0x204235834d009e 0x70c03585c70b86)) (q (w 0x120411a82371aaa 0x23fc4838b2b1296 0x24740d182f51762 0x2d244d38a25020e) (w 0x89c35c83410f1a 0x1ae0918647106e 0xc9c4e181cf01bd 0x68c5d84081860a))) (q (q (w 0x2041da891d1106 0x16642ce896f00d6 0x175406c816507d6 0x11a45d7823d0ba2) (w 0x17cc35c87930fb2 0x83c00680f70412 0x20dc13081231262 0x452035c13b00be)) (q (w 0x288402787290782 0x170c1a684d30cee 0x8f42cc8d550b8e 0x20432387990eca) (w 0x70c0e280b112de 0x308457e89830596 0x68c17a88ff120e 0x269c5128107123a))))))) (q (q (q (q (q (q (w 0x984091806b0f0e 0xd0402f8931106e 0x8242f982270d72 0x1be4107800d01ee) (w 0x1484014405f8276 0x542b686870c2a 0x11440b88a2109a6 0x110c2a7832c8053)) (q (w 0xde4576802913ae 0x2894083891d0346 0x1ae41a08775134e 0x1a42a786b08053) (w 0x6844eb81bd12ea 0xfac0d1837908a2 0xa43c987d9132e 0x17cc104800d041e))) (q (q (w 0xa44d3891c8053 0x48a014c5f30d72 0x300c0d183791932 0x1f6c39e87d1123a) (w 0xa44b785d1092e 0x4ec107800d11b2 0x300c4a7402980be 0x48c28587db0fa2)) (q (w 0x340d183791932 0xa42858043041e 0x10e02f809b0276 0xbfc26985bd06bd) (w 0x7dc230804f09d6 0x3343b4869703c6 0x341bc820f044e 0x10e02f809b0086)))) (q (q (q (w 0x4ec285858b122d 0x4f2014c0430052 0x71419340438982 0x326a02fc3050102) (w 0xf5c09189550902 0x1f642ea8107130a 0x113c1d2805f0f0e 0x1ae41a08b1f07d6)) (q (w 0x13c407b82090be6 0x83c0d183050052 0x17e4a18847001a 0x2bd408780bd0e15) (w 0x1e543c18107130a 0x154c2b589d700be 0xc14014820f0682 0x41c0d5898480bf))) (q (q (w 0x3641a587950f06 0x260402f805109fa 0xa410486b90682 0x5a462b405f860a) (w 0x13ec5cd86a500d3 0x1d942ea8473166a 0x152436485f30f32 0x3641f58abc80d7)) (q (w 0x12ac035834b163e 0x1b242a48571002a 0xc1401482090d72 0x1ae006820f0346) (w 0x8d4042848106b9 0x1f645a485d50466 0x72c5c687870f1a 0x1ae41d2834f0246))))) (q (q (q (q (w 0xa427882090be6 0x154c02884fc8103 0x101c040844f13ae 0x2dec06c816507d6) (w 0xd04640834b163e 0xc1401482090d72 0x1cbc006820f0346 0x2042274085892e)) (q (w 0x275c1f584070812 0xa42af85530e36 0x1e5c407800d0346 0x175401b823d0d26) (w 0x82404287990eca 0x125c39786b90be6 0x2e340914037841e 0x243a040c3a5069e))) (q (q (w 0x204227840f197e 0x134c073807f13ae 0xa401b801509fa 0x1cbc006820f0346) (w 0x11cc3ca8783092e 0x2143cc87650baa 0xde35c85f30412 0x14f40e18d51053d)) (q (w 0x83c1048481046a 0xe1452240818be6 0x1cbc0408953129e 0x125c0d185711692) (w 0x157c27e80e70faa 0x8f434984010e36 0x17542398797101e 0x17cc10487990eca)))) (q (q (q (w 0xa4006820f0d72 0x1e0c01b8b250246 0x1ac02f80850f2a 0x26e05e871e8103) (w 0xd0421982c50102 0xe1c24b872f060a 0x39c3ca8783164a 0x100438d855f09fa)) (q (w 0x203c11e8693006e 0x1d942ea84730f2e 0x1ac02f80850f32 0x3435c85f30412) (w 0x26c22740818052 0x13f407387d50102 0x2c9438d81230abe 0x1a4c23980370802))) (q (q (w 0x1d94407823d0baa 0x1e543cc87970f06 0x1ac02f872f010a 0x8242f986b90346) (w 0xc14006820f0052 0x11b443b4037892e 0x5f443b405f8806 0x249439789270a92)) (q (w 0xa401b892100be 0x17e24b800d041e 0x51c53b8483002d 0x1d643be87d11902) (w 0x17440e887e10fb6 0x8242f986b90682 0x5e182800d01ee 0x3b41f58ddb0c0d)))))) (q (q (q (q (q (w 0x12b40b5406b963e 0x11cc27d84df0d4a 0x1ac3cc87650baa 0x1afc364854902d2) (w 0xdc02f87370e7a 0x1ae41828497002e 0x83c01482090be6 0x130c1e54017801a)) (q (w 0x238446f81690806 0xa424b87370e7a 0x378201bc017041e 0x17e364860717a2) (w 0x17c1f584130841 0x15242b880150956 0x31a41c2875a80bf 0x1cbc5bd88df1196))) (q (q (w 0xa424b805f11c2 0x2334006820f0346 0xde00b88dd006e 0x1ae397803911bd) (w 0x11cc035852311c1 0x1e6424b87650baa 0x17cc35c88dd006e 0x5c10780290412)) (q (w 0x17e0d1805e806f 0x237c6ed819d02d5 0x17c466873d01da 0x5c006820f0052) (w 0x17443f08759092e 0xe7c465405f806e 0x1cbc5bd88cd11be 0x1d6402f88e10e6e)))) (q (q (q (w 0xdc2e884970fc2 0x28ba00bc017041e 0xfac5da844701b2 0x89c1a081250746) (w 0x28ba01bc3790346 0xbfc4eb805f81ce 0xde40d18227006e 0x5c014820f001a)) (q (w 0x1ae2648886806f 0x20616882330386 0x204042cc9308a5 0xde401b87991692) (w 0x83c10485f30346 0x2afa01bc017001a 0x11fc35e408187da 0x26e2cd820f1302))) (q (q (w 0x1cbc49080fd1249 0x5c2cd809b0e6e 0x1d9411e8037092e 0xc340408b1f0f32) (w 0x96c3544081806e 0x125c39e89851566 0xdc00b89271222 0x369c265409b8102)) (q (w 0x249409c8a830dd6 0x125c39b872f11fa 0x83c01b80810136 0xfd43034037802e) (w 0x152400688fd0de2 0x2061078029006e 0x15c42558d910489 0x3404081a3002a))))) (q (q (q (q (w 0x83c01480370a92 0xa1c14282328103 0x1ffc5a483890e02 0x2c7c3ca87990f3e) (w 0xec4370830d0412 0xfac5ec81248137 0x15c409185350136 0x68c1bc8a93002a)) (q (w 0x11cc151409b8a92 0x1b2452784fb01b2 0x10b42398c1a817b 0x1c8c1f582cd1966) (w 0x26c05e86a50c0e 0x8241a08387061a 0x20204dc5490d92 0x17cc35c809b134e))) (q (q (w 0xa401b8017001a 0x37a40344017841e 0x1b242238b4f01b2 0x1a2040c4ab0a92) (w 0x17542398b351736 0x204034c7990eca 0xfac10485f30d72 0x14342b880150956)) (q (w 0x181c3648723059a 0xdc2a480171bb6 0x5e107800d0052 0x8242f986b900d1) (w 0x14342b880150956 0x181c3648723059a 0x3401480370a92 0x1a943038b93041e)))) (q (q (q (w 0x1ae400b830d017a 0xdc2a482090be6 0xe4a006c20f0052 0x6a44c2401785b2) (w 0x4cc237845c8053 0xde1bc8a4914ae 0x2dba034c43910a1 0x9d43b480e303c6)) (q (w 0x136427581a306f2 0x10c0914081819a 0x1be400f892e8087 0x26e14e8122803f) (w 0x3384504802d08b9 0x9ac09140bd89b2 0x1e40c68b0281bf 0x297462440ed86fa))) (q (q (w 0x39e06c80e711d2 0x1da207ec6ab12e1 0x1b242d8410783da 0x4e614183e48267) (w 0x48a09dc3db0245 0xf54091413d8792 0x5a60f28122828f 0x48a0b5c2f10245)) (q (w 0x7c4091417183ea 0x6360f3812282fb 0x48a0d5c64b0245 0x18ec09141bd8c9a) (w 0x73e14183e8838b 0x9fa0f2c2a70245 0x17409141e78506 0x7c6141827c80bb))))))))) (q (q (q (q (q (q (q (q (w 0x7f20fac28303f1 0xbb409141f98506 0x83e1f0812283fb 0x48a118c26d0245) (w 0xa0c32b405b80b6 0x8d613881228467 0x48a11bc2e30245 0x154091423d85ca)) (q (w 0x916537812280ab 0x48a12dc9ef0245 0x1f54091426194ca 0x9b6607812284d7) (w 0x48a137cab70245 0x354409142718c36 0x5060a0812284eb 0x48a13ec28b0245))) (q (q (w 0x1724091427f8fe2 0xa1e141895c850b 0x48a145cbcd0245 0x162409140838106) (w 0xa7652a81228537 0x48a14fcd9f0245 0x2a3409142a196d2 0xa9e31181228547)) (q (w 0x48a15ac2b50245 0x1b7409142cb904e 0xb4e40a812285a3 0x48a171c8230245) (w 0xa0c24242e5978e 0xbb6141833285cf 0x48a178c57b0245 0x185c0914187830e)))) (q (q (q (w 0xcb65c0812285eb 0x48a199c6530245 0x3554091434388ea 0x14e02981228697) (w 0x9e21a6c35b0245 0x90c09142798506 0xa0e1c781228487 0x48a096c12d0245)) (q (w 0x22c1a140238046 0xb1415f809a8117 0x5f60be84608247 0x363a15fc4611ab9) (w 0x2a3c40c42c5819a 0xcf21a7c0110012 0x13b40bec2a302fa 0x18146d642a3922a))) (q (q (w 0xd3e009834e867b 0x1712112c22504b9 0x275c1b3425d88ba 0x268a1adc1a30b72) (w 0x10ac2e08d970056 0x694582402b8416 0x33542b641a5933e 0x11c424984cf0302)) (q (w 0x21ba1aec4e7005a 0x2a82152c435054a 0x10d41828de3172e 0xd9e32c858686bf) (w 0xe1e39e83b715f5 0x22b41c7c47f0051 0x199c342401d803a 0x1b9c3da82c68727))))) (q (q (q (q (w 0x6ae0d58c590e16 0x50e13083190285 0x2a2a130c3b71739 0x12412242c78c0a) (w 0x67c58780df04aa 0x67e1be81fd04da 0x472122c4e11265 0x363a064c0c90092)) (q (w 0x33406080d5151e 0x9b610586ce81ab 0x14a434885190919 0xf9a1cfcadf0db6) (w 0xc3a1d1c0cd02d2 0x6940d0430f8e7a 0xec62d68a24834b 0xf063978ce912f6))) (q (q (w 0x10d41be8a331121 0x1ce03988868793 0x3d6027806f01e9 0x2ee21e5c147110d) (w 0x143408e81170096 0x11c2858954879f 0x11e1c788ad11f6 0x13a20cbc197110d)) (q (w 0x11c3af43d587f2 0x23ec03e8752808f 0x11e023838f115a 0x45a097c12f110d) (w 0x1e4c47480d90f12 0x7447080470f0e 0xf2a1c7c3eb06fa 0x2614023838f0cde)))) (q (q (q (w 0x114c00e88e10352 0xe3e1be82fb08a2 0xb240ba899f0865 0x2c412b811708fa) (w 0xd0419389c30386 0x261400f8047060a 0xdf400e88e10352 0x77406181ce803f)) (q (w 0x45c12b899f03d2 0x179406c820500b2 0x7c3c3879311d2 0xfac1c789810c0a) (w 0xdf417d845308a2 0x2d44023801d11c2 0x178411d401f8352 0x18043d98637067a))) (q (q (w 0x26044ba86710bba 0x17a42fb85f10a16 0x744708099134e 0x249c0d4898516a2) (w 0x2d440cb8955003e 0x7423f88ac803b 0x7e1d9812e803b 0x763af801d0051)) (q (w 0x13bc0cd802f0245 0x1184068805b056a 0x9f409e8043168e 0x11845a340298982) (w 0x279c4754043910e 0x12422f4047913a 0x24c2bf801480b3 0x13a4027853d00de)))))) (q (q (q (q (q (w 0x2522027c1a30d2e 0x72014cc1d0052 0x141419d40c38c1a 0x4be4eb81248247) (w 0x34c27489d50981 0x277a0bac4d9110e 0x14d426086ff0b0a 0x142c44e419b89d2)) (q (w 0x5d40e7c8a30353 0x8ee1b78ba282eb 0x2132045c29f0115 0x1cd4639429f8a22) (w 0xf5e04c8c5e871f 0xf6e46484a511bd 0xbd617a818d0135 0x83c44343dd8506))) (q (q (w 0xf863248a58841f 0x31ac37c84ad0e21 0xf2409243e187c2 0x11b41ec8dbe87cb) (w 0x1dba1ecc3e1110e 0x18e41a443e18bf2 0x3ec0d343e9892a 0x121c2b7816d14da)) (q (w 0x19240df801d0996 0x6fc1ae40fb899e 0x69c58a80fa834f 0x1284265871107be) (w 0x1adc35284cf0582 0x741f483ad0c92 0x46a07dc3d9037e 0x287c24381490206)))) (q (q (q (w 0x3ec1ae8103956a 0x2d9c38886b70d4a 0xfa41d684cb0c92 0x6fc00e83d900a2) (w 0x177423c40fb8072 0x5264bc83970237 0x10440ce888b0e21 0x69e0df801d07b2)) (q (w 0x92c0d381031421 0x1a2c34385d70bfe 0xd245b384cf01f6 0x67438886b70d4a) (w 0x6fc00e83d90822 0x674243834881f7 0x6fc00e83d90822 0x8f406684bc8207))) (q (q (w 0xe414a850d16c6 0x1adc375819d0e22 0x6fc00e83d90822 0x127a01cc10301f6) (w 0xe42b78b6302da 0x133c07d8103012a 0x6741a486b70e22 0x6fc00e83d90822)) (q (w 0x2560c588868073 0xe429f840303b1 0x40e552888681f7 0x17fc10f81e7059d) (w 0x15ac2b840f381e6 0x2c41fc8ab482db 0x6761df88868317 0x4ce37685e30265))))) (q (q (q (q (w 0x288434685e70e51 0x32e20d3c0970ae2 0x4cc0d3853d0a4a 0x2df42a4852300a2) (w 0xca2099c5130a22 0x10042c941a78316 0xd5c33288ea837f 0x2cc430f87870bd2)) (q (w 0x1a42b58cb91306 0x5cc5a380d30ae2 0x24044a9872f110e 0x12fc0588daf070a) (w 0x144407b864516c6 0x7435984d90a26 0x80444341738266 0x5cc29284e708d6))) (q (q (w 0x2bc20b9c4d90a22 0x28d432f41e78a4a 0x187c3978b310bd2 0xe145fb89530c32) (w 0x144502856b0402 0x1364273869b0a26 0x13045b180d300d2 0x4cc00e80f70a22)) (q (w 0x260c0df878681a7 0x5cc06988868403 0xc1c50e89ca81a7 0x1b6c39b86b3189e) (w 0x8f613e888682e7 0x24a407b80690166 0x20bc28881e7129e 0x25641a184908497)))) (q (q (q (w 0x1e4419788870162 0xa561da84931022 0x1c5432c82990d09 0x1b6c39b86b3052a) (w 0x1ea14ac0b3037a 0x1c5440687ff0762 0xa5455886850cb2 0x6f448084cf0496)) (q (w 0xed4059817304b6 0x1494494882f064a 0x157c26c81e7129e 0x1b6c39b86b30aa6) (w 0x3dc5088549003a 0x197455a40b38a22 0x1494059817380d2 0x2ce28880f71422))) (q (q (w 0x124c059803912a5 0x108c2b640398a22 0x2ce2888525099e 0x245c01c85110301) (w 0x144407d40398166 0x284426c80d68167 0x34444340d781ee 0xe42d584be8303)) (q (w 0x22720dec0f71422 0x25ec053862715ee 0x2cc44d985e91006 0x62c52189011306) (w 0x253c2d181b709ce 0x284426c8511037a 0x1cbc38980d701ee 0x28440b980b312a6))))))) (q (q (q (q (q (q (w 0x14428341b781ee 0x6dc00e85231372 0x3dc508851101ae 0xed407f40d78072) (w 0x9dc1fd83eb00d2 0x1cf46808cb90dda 0x293c48b8051142e 0x4cc36485490a46)) (q (w 0xe450884d90a22 0x35c5fa80b312a6 0xed433f40ff81ee 0x13640c582008267) (w 0x2f944a7418b8e5e 0x2d1c13e831f0bb2 0x1cbc26c85dd110e 0x92465c80d3060a))) (q (q (w 0x4cc48b818b1202 0x254c5fa80ff003a 0x35c07b8a110166 0x2892069c0390a22) (w 0x1a3419a41b79b12 0x4b40e186590cc6 0x197c31b833d146a 0x2ad46718b310bd2)) (q (w 0x32e40698051036e 0x245c0c589010492 0x284426c85110266 0x3dc06b8bf50072) (w 0x254c07f801d0e5e 0x3dc50881730166 0x252a01cc51107f2 0xee45c640b389ee)))) (q (q (q (w 0x2411a83dc81a7 0x256402d804d19b2 0x9f406382f10f92 0xebc4438901032a) (w 0xb8a026c8d3074a 0x90a029c053036e 0x253c02382fb06fa 0x11bc52040d78bd2)) (q (w 0x35e2f480d715d6 0x149c2848ac91295 0xa142748cb90a7a 0xdf4090899e81ff) (w 0x253c0db8047033e 0x2c42f4805301fe 0xc8423083ff1386 0xc9c0e180d70f92))) (q (q (w 0x11e42e8341060a 0x1f24023819505e1 0x70c06b89c30162 0x21741a08305064e) (w 0x253a023c23d07fe 0x2b7c1e086270b86 0x15743fe40538e5e 0x429a8aab00a6)) (q (w 0x24a441780471202 0x270c05885e90e5e 0x11e18283270386 0x15f427b85cd0419) (w 0x91c0b182b30b02 0x692029c40115a2 0x264029890107fe 0x35e44e837d060a))))) (q (q (q (q (w 0x252c0a380e719f9 0x1e4c06b8509110e 0x11c3c38a1d0f3a 0x22741be8a250e5e) (w 0x221a06bc03910ba 0x13143e440e7832a 0x17cc6db8a0902be 0x189c07380d718ce)) (q (w 0x200c2208adf0a6a 0x217402680471366 0x28942f4872f0072 0x2cc15c404791a6) (w 0xbb418f851716f2 0x6cc6d787c908d6 0x36dc504815f108a 0x1b446980991252))) (q (q (w 0x18ac48086270c66 0x14d4123846915be 0x1e2c3c98a1d1006 0x2e340e587871366) (w 0x217411385f301b6 0xee42f486db0072 0xc1439785d9129e 0x9443e4404d91a6)) (q (w 0x189c17d8cb51412 0x17a42208adf0a6a 0x17644a783b9144a 0xe442e837d0e5e) (w 0x2aac52986128167 0x1424533894a81af 0x14f426d85210212 0x97c12b8cb9182e)))) (q (q (q (w 0xf0c1be82fb1b5a 0x28942f4809901ae 0x1e4c39785d9129e 0x70c4e180b10ffa) (w 0x2cc4038791064e 0xe442e83050772 0x2894023804d113a 0x4d4564404791a6)) (q (w 0xcac0b783e31052 0x2bac533893719fa 0x11ec26c8d2901d2 0xd6a026c37300da) (w 0xdcc026894b0a12 0x11c63385f311d6 0x1c4c1928227144a 0x2ce05d87c8809b))) (q (q (w 0x12da06bc5fd11d5 0x217206dc253076e 0xadc0538535017a 0x2de45218901060e) (w 0x21141a581c31582 0x82c13684c511a6 0x1b406d801d0966 0x164437a8cb881ff)) (q (w 0xc640d98b790213 0x89c19283a91202 0x422090c06d0e6e 0x8ec0f9410985b6) (w 0x4844698311014e 0x17f42f4895301fe 0x17f44a7801d0be6 0x2b0412240ff8bf2)))))) (q (q (q (q (q (w 0x1dec0d8802f16de 0x253c1c285510d8e 0x17f42f480ff0df2 0xbe2f9847b0bf2) (w 0x252a07fc545110d 0x252a017c5fd005e 0x12e468341218bfa 0x12cc13688d30386)) (q (w 0x4ce03683f70e6e 0x5340af82a916c1 0x1efc09982410c4e 0x29c14b85150f82) (w 0x254c06d822d0cb2 0x177400e822701f6 0x66c348413380da 0x144411580c704d2))) (q (q (w 0x1cdc36d80db110e 0xe4a063c06d07ee 0x258c1318b610bb6 0x1b1c321877b08d6) (w 0x4cc06389530aa2 0x1b42ee801d044e 0x4842fe85e909b2 0x253c2f9802f01ae)) (q (w 0x1d0a017c5f90bfa 0x17cc16940c7873e 0x8a41aa88d301af 0x17f439b88110f5e) (w 0x201c063413387ee 0x234c1828229152e 0x1acc39b892901b6 0x17f42f483f700da)))) (q (q (q (w 0x31e09985f90be6 0x182c3198ce5051d 0x24a423c82410c4e 0x159432c80c701ae) (w 0x1b6c09986910a52 0x17f439b85e9044e 0x319c27886b30be6 0x31e00e83f7005e)) (q (w 0x17f406bc0fb12a5 0xbc28480c70267 0x372a063c5fd11d6 0x32c05941358632) (w 0x14a405382690456 0x136c09a890107e2 0x266432c85911972 0x11e406d865501ba))) (q (q (w 0x13c435985fd0bd2 0x1b4063847b005e 0x2ce00e86db0be6 0x11e44a989990a6d) (w 0x11ec27885fd0bd2 0xbc06380b30be6 0xbe2fe85f9129e 0x221a059c547110d)) (q (w 0x13442e40c7898e 0x462026c01d014e 0x21744a5837901c6 0x1f2406080390a12) (w 0x17f448b81f703c6 0x36e6338227005e 0x2174086c3790219 0x319c48b80db0072))))) (q (q (q (q (w 0x283206dc02f0bfa 0x51e13686cf0772 0x36c026c04d11a5 0x36e01785fd122e) (w 0x13a084c10916f1 0x29c42e83790102 0x78c23087c90182 0x17f448b80db03ee)) (q (w 0x13e6338227005e 0x13c08680a710b9 0x17f4633802f122e 0xbc2fe8917009a) (w 0x1784179803a805f 0x1b1c321853708d6 0x319c01789530266 0xbe2f485fd0be6))) (q (q (w 0x2d8201dc1b90c49 0x15c2026c2630726 0x14ac269807f0a9a 0x17843468bf70a7a) (w 0x3502027c8450bfe 0xf340d0408182de 0x221a053c36b14d2 0x2ac08a40c182b2)) (q (w 0x136c29e84e88157 0x13a4661817c81b7 0x5361798680821b 0x7c32083a719a5) (w 0x319c4d34159874a 0x5ce4bf86b902c7 0x3ec0bec50f129d 0x720b9c1730317)))) (q (q (q (w 0xbec5d241958586 0x152400e419b910e 0x1b6c3f789ca833f 0x1a6437e41a58132) (w 0xe628980388363 0x14ea0dbc5110455 0x640ae82ad035a 0x23a42f28087013e)) (q (w 0x2be421e89c31a0e 0x1cdc3d787910eb2 0x146433e401987ee 0x14a434884a70c16) (w 0x201c408807b0dfe 0x1cdc35983f70032 0x167c121409f8db6 0x20c443415d82d6))) (q (q (w 0xcbc18483268107 0x1de03b801c835b 0x221a0dcc3c5110d 0xab40bf413d827a) (w 0xd1a0bfcb1b068e 0x11a441241bd87da 0xa5a01ac033006a 0x79e01e85a10bc2)) (q (w 0x1faa0f9c4950b21 0x74e1b5831103a6 0x80615082e51ad1 0x2fe06880bf1059) (w 0xa0a045c3210115 0x16c0ab816719b2 0x22c41682b5064a 0x9f41da83a5017e)))))))) (q (q (q (q (q (q (w 0x221c1d98435183a 0xe541c8820081a3 0x2fc045882d0082 0xbd4068420184fa) (w 0xad40ab81670402 0x2fc045882d00b6 0x307413e83b5074a 0x3461d98887086a)) (q (w 0x16c66c832507b9 0x9f405f808b105a 0x1eec11a8887074a 0x10d460e83b501a2) (w 0x28c421841678766 0x49c3608399029e 0x8d40b3807900de 0x16c02080d10f76))) (q (q (w 0xe9405f808b105a 0x10d460e827d076a 0x221a020c8870766 0x25fa020c04102b2) (w 0x1e639e874101f6 0x1b44077855309fd 0x2fe2a5801c8117 0x11e2068c559110d)) (q (w 0x3be007896709e2 0x56634f855b195d 0x221a0b3c0fb1249 0xdcc1ac413b8276) (w 0x4b6105812c8403 0x341a106c46115b9 0x1cdc34842298082 0xbe057802e8457)))) (q (q (q (w 0x322057c31f0659 0x1cdc1a940c986f6 0x8d637a89d2845b 0x14a2088c3b90221) (w 0x1814003423b8db6 0x8f61b1834c800f 0x6f2120c375079d 0xf40d941bd861a)) (q (w 0x90e07783d08367 0xa200bc2b1002d 0x1cbc4e54029850e 0x91e02085b4848b) (w 0x72040c31d0101 0x1b2c00e42498de2 0x946364801c8497 0x72129c6ed0039))) (q (q (w 0x177c00e42578dde 0x9a6390801c84c7 0x7213bc6610039 0x106400e427d8cd2) (w 0xa16209801c8507 0x72147c5770039 0x106c00e42958852 0xa8620e801c8533)) (q (w 0x72156c4270039 0x178c00e42b5884a 0xb062a7801c8573 0x72161c7290039) (w 0x1c8c00e42cf8e4a 0x1863898060803b 0x1bda16dc7130ae9 0x1c4c21742e58e26))))) (q (q (q (q (w 0x4a6094888685e3 0x221a093c127110d 0x155c443412b8256 0x17602e888685e7) (w 0x221a05bc0b7110d 0x66444341938326 0x16e02d88868333 0x221a0a5c14b110d)) (q (w 0x624443405580aa 0x54e0a988868313 0x221a0abc157110d 0x554443415182a2) (w 0x53e0a7888682ab 0xb3a17ac19f1009 0x25403f430984fa 0xb6a04ac571012e))) (q (q (w 0xe8204bc50102ee 0x4f411880af0256 0x32ec1fc84ee815f 0x5de07f8a528257) (w 0x72118ccbb1569 0x1cec131807705ea 0x17e40e8810b144a 0xf52085c2e1124a)) (q (w 0x2e0c35281d19976 0x2fdc23c899885eb 0x4ac0bb869f09b2 0x2e0c01e81d11976) (w 0x1409e852c8633 0x12d423880c102a2 0x121c2b8810b0c5e 0x249465d812b07f2)))) (q (q (q (w 0xb845c1819705ea 0x42e3f983191242 0x299a0aac05502a9 0x1942170c4d9033e) (w 0x7fc09b42f580ee 0x114a18cc14f03ca 0x11da18ec37d01ce 0x31ac15285130336)) (q (w 0x193c2f0814c854b 0xe1429b8643007a 0x3524386432d81f6 0xe3463580d10e22) (w 0xcb465382a5113a 0xa9607d87350132 0x150c63080570e15 0x1c42197cc2f0aaa))) (q (q (w 0x22da19acc6b01a2 0x2400980d10cba 0xcd432486390022 0x333c1528c6b065e) (w 0x169c0dd42a598d6 0x192426886868377 0x1c2c31c8ac4866b 0x1fc19a8c6b199e)) (q (w 0xa1414189d70532 0x43c03b82cf0542 0x8821a1c2a504c6 0x118c06e83690b3e) (w 0x2425d80110026 0x27844db85210c72 0x275c03f83350686 0x7415082990506)))))) (q (q (q (q (q (w 0x98c0878077059e 0x12ec06e4013854a 0x1a8c12b82530443 0x297c19f433584c6) (w 0x324c05343439a7e 0x114c1a189d6814f 0x6860d18c930342 0x8821a1c06d0b9d)) (q (w 0x88619a80c304c6 0xd1e150829900fd 0xd1a042c4230109 0xb3403082250096) (w 0x18617d80848097 0x2dc4435408586ee 0x6841bc8060844b 0x682166c37900c3))) (q (q (w 0x94450241a186f2 0x94400e4349833e 0xa54167434d833e 0x5cc49043538496) (w 0x42c44b417391ea 0xd5602388ea8217 0x167c328811b0f65 0xdcc100812e8237)) (q (w 0xd660028dc486af 0x77445581330dad 0x2cc21adc7370d66 0x12d4060435d8e6e) (w 0x4ec1fc810c86c7 0x2b9c0e7410d8cba 0x73e1ac830b09b2 0x2d8c38481d90821)))) (q (q (q (w 0xe429980d11976 0xd8c09541d9886a 0x7646e8897e86b3 0x3020ecc7370d66) (w 0x37c1cd43699b82 0xdae03b82ce81bf 0x1fda17fc2ff08a1 0x55a18fc321063e)) (q (w 0x7141ca800901fe 0x5ac0f2809b152a 0x16c0c086ad031a 0x55e445870c8137) (w 0x6064a986b918f1 0x6364bf874911e9 0xdaa0e2c2c11835 0x98c03b8347066a))) (q (q (w 0xd2c28e826e83cb 0xb3a137c5a1098a 0x1b0a190c2770496 0xdae46982c3033e) (w 0x1b5c492873501f5 0x15403f438d944a 0x4f4093839c8723 0x92415a80de824f)) (q (w 0x924156812681bf 0xab619b8866824f 0x6bc0c28807154d 0x20fc370818d092e) (w 0x23d437c80791272 0x3240a58cc280f3 0x1fb41bd81eb067e 0xe44338315062e))))) (q (q (q (q (w 0x5cc45340c98cba 0x32621a83110192 0x25ba0a5c29506c1 0xdbc064808f0a16) (w 0x253c21a865d02e6 0xb7c007418d914e 0xdec0e7833a85bf 0x32432e818d044e)) (q (w 0x19b403f40c9855a 0x8dc346418d8a1a 0xeaa11bc44b089a 0x61c0c4819904d6) (w 0xa0c12581d2830f 0x23426981e48313 0x4fa0e9c0770d12 0x16c3f643378cba))) (q (q (w 0xbcc02e80c080b7 0xfe41b182a280bb 0x3403b42a38cba 0xb0409743618cb2) (w 0x9a42b943638586 0x114c15089d684d3 0x324c1c9c0e7089a 0xfe42b6439586f2)) (q (w 0xde40be8060872f 0x324490803910ce 0x32623c896280c3 0xd620cacc6b0329) (w 0xab41acc3f91976 0xe6649084230796 0x54c060812900b5 0x19202dc0af027a)))) (q (w 0x24e441f834100f2 0x2d8c02d890b0082 0x65c1fc8cbb1986 0x23741cc803910ce) (w 0x1e60c5897f00c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,21270224108091135279036919809000701958),(1,106115154387097),(3,8449424030210529992807),(4,128657491853445),(5,32644797613770723289374765),(6,60480052191273),(7,100616656592982),(8,128657491853459),(9,16980123750),(10,122059750637664),(11,311994441502340579984106831878),(12,8782597832932518906100840374116358),(13,1387146622408237061),(14,1126035162746568830),(15,139092314988589),(17,71335072722734991205802028),(18,106115086909494),(20,1135012665656582197),(21,1044961020785926188),(22,14765670533),(23,124255954870313),(24,589390329264606280287106192309975546863640),(26,170436516552711),(27,1031430430157873305),(28,25),(29,619041959436878880845826687143),(30,15638241382),(31,824251650809847895),(32,4362575925),(33,14765277316),(34,6752323580377053692001),(35,7121253930212191174711),(37,325348827401290810495617364372725725077607),(38,4827797863492864889367266189418593),(39,72242025630137904681238624),(40,1630311),(41,34896853230242881686000655088299340596160999342120),(42,9731940396),(43,1139541012483833908),(44,7342565338744137859209),(45,5071166968068651702209043338395692),(46,923341288442593324),(47,64986551962798152255479952),(48,15302303844),(49,824251650809847880),(50,309504959495711182305943158790),(51,1031423831812808851),(52,12080840756),(53,106115020128409),(54,15369789542),(57,106115154485401),(58,15772442726),(59,16040050790),(60,1026875697064763436),(61,14020097521898660306997),(62,100616656592993),(63,11678236816),(64,9076816018191838273683),(65,99517144965164),(66,106115020169312),(68,869294245227552916),(69,968389380887797856),(70,130857454641328),(71,7932928714643803938964),(72,70124486700667224745771140),(74,122060556058720),(75,609133904986599416346117660769),(76,974901),(77,6936818043262742863916),(79,314474551345612531680567271430),(80,125909316288644),(81,139098422247448),(83,106115154485344),(84,824257699197952052),(85,64684246684886653922869384),(89,16980353243),(90,19948530510336330769154052),(91,10268876947),(92,9224480046622352777363),(94,120960708788377),(95,122610244370528),(96,990895282853150860),(97,1126020311822418016),(98,968374536876777616),(99,12953510069),(100,609136625364836935446310461542),(103,69826908061793),(104,2072797),(105,11363757329598632009769),(106,12148031637),(107,8322285640),(109,14698053728),(110,9076870068534930620518),(111,6936818042713389645868),(115,12953329817),(117,100615515463704),(118,7932969239342593810580),(119,1031424931324436582),(120,7121271958906030162016),(121,318539856141004042004600640908924348579885),(122,7785345746606723506308),(124,316950432973880953748131848233),(125,2072672),(126,8375637053915691892838),(127,1810651),(129,16980590785),(131,1031425481885687956),(132,40878466956459060513888625751227154504),(133,7084306385121254539317),(134,12147490860),(135,16980598910),(136,4722929490004449599533),(140,6789158507985220305028),(141,1071985915273199718),(144,117654791307305),(145,69217792390006044389163048),(146,7121298997547969486944),(147,842270997524496428),(148,12550627475),(149,13154590816),(150,135805055344684),(151,7121298997546761527392),(152,1108009767845380251),(153,68176768139305),(154,9076816018191502762167),(156,9298023808194401697837),(157,12685058092),(158,12685107244),(159,846779546632364180),(160,869294245227429932),(161,7121285486197787639852),(162,38690238463181244881805353),(163,940903646911170532100287545397),(164,1071984266005733478),(165,74355727132375419448508542),(166,1071986469257183329),(167,846764701211852940),(168,990879889287708812),(169,990895282853200020),(170,8117414157133414539308),(171,139104999932085),(172,9113718515737132892256),(173,6491148538203333280464840870477855),(174,6789163011583706447916),(175,1062977070777532518),(176,15237542090670196015154),(177,1026889442436587561),(179,105561438552128),(180,99517145063468),(181,11879653420),(182,990912328974467168),(183,1108009768114151602),(184,125905155432492),(185,1026926280371372073),(186,12148080680),(187,1794196),(189,833265441161150488),(190,15301640289),(191,65138459632621177910949352234379780129),(192,1134977483163869239),(193,7305734904285539663896),(194,309517956813362631720034557958),(195,869298094525046828),(196,869298094457921662),(197,16980410468),(198,999894785392320608),(199,70377267855463),(200,106113677910112),(201,10805780625),(202,1139516819939467390),(203,10805780576),(204,12953329809),(205,106115489931417),(206,12953559227),(207,122609975935072),(208,869294245160362080),(209,106113677860960),(210,2596462903820050847512971067170866),(211,11364162676105553551410),(212,11275001896),(213,16980025388),(214,762591013689665890137459965956),(215,71947061722376946686559051478896926726),(216,2596457951153826575624199557578802),(217,8671001141774575272038),(219,83571407331393),(220,12685107381),(221,9224480037823038382182),(222,11437512786194039496742),(223,124829523920988456410898487),(226,7932991751842769649760),(227,69827377569833),(231,1026920231916961832),(232,14094114912),(233,8560158541694794252384),(236,125352849408065),(239,6936804533563103215656),(240,810740851927334964),(242,8560208090637752320102),(243,1108014716318695526),(244,125905424130092),(248,1053944579064422445),(249,127558718603469),(250,6641584561993418833965),(252,8412471993069535789101),(253,69827377815653),(254,106114751733804),(255,1026919682362613907),(256,869295344537821337),(257,139102919360660),(259,869294245227552870),(261,15906676780),(262,120958427086980),(263,16980090924),(265,92919941062758),(267,96218610196582),(268,100616656707686),(269,96218475946086),(270,100616522457190),(271,100617059360870),(272,589330189420595642534363709536),(273,783718705347706983),(274,16912679036),(276,1387144423049437220),(277,14093884498192558989374),(278,14093884494344268292155),(280,14765711513),(281,9298226494919463764013),(282,1108009767845453971),(283,7121298999747529146412),(285,14093884498194169970750),(286,139104999710764),(287,11437512780695071793171),(288,6752292050231859773536),(289,9076829509747119300710),(290,124524045456307010006327346),(291,2596457946921958837512362472677412),(292,16845856894),(293,16577388670),(294,591806976193274387989112496277),(295,9224480048271284723875),(296,16577650814),(297,16846250110),(298,55617081744409742328004710),(299,16846119038),(301,11879563308),(302,70126147164337937719640196),(304,1032480683002389265717794283561),(305,16576921702),(306,139104999809212),(307,4612149944718035689517),(308,72241435226220261983371360),(309,106114751643692),(310,125905088069676),(311,619044377288518111753510625324),(312,465521676315952694070445441068),(313,138548666663009),(314,130306758639660),(315,16040943742),(316,609136625364710828609026965549),(317,38388006945207401595723824),(318,16040452222),(319,125905423613996),(320,8590778469),(321,106115691372670),(322,106115691405438),(323,1135012663307706413),(324,69827377815593),(325,55616823449457014810411052),(326,9076843043636752203878),(327,122610245099646),(328,981886983952621701),(329,32644797613785567904186404),(330,105015642808446),(331,9076870068534930358374),(332,106115691307134),(333,1058473471150161964),(334,139104999669804),(335,92369178075176),(336,106115691176062),(337,8412562073858041708588),(338,139101173964902),(339,1067479020399124524),(342,15302066276),(343,563005483657994295),(345,7748657933629921552881087796363311),(346,105015911243902),(347,38388006873147058308923428),(348,131407411134566),(349,8377167519215344848766511014666293),(350,106115490046105),(351,125355198414980),(352,122606217838688),(353,130856783429758),(354,99516675170328),(355,139103590383785),(357,477902286077384006810618495020),(358,106115020038240),(359,1126035162746306686),(360,1071986465028489260),(361,125906228920364),(362,38690312263668339139059757),(365,1004422574275289185),(366,14811038588914364519153670),(367,1026921331697066084),(368,118207567347808),(369,129205166456876),(370,9298289545313575714943),(371,810740302977589293),(372,8377244302933504334685852137906231),(374,70730204146705235390537773),(375,10201342024),(376,7084410014099555205247),(377,1810637),(378,891805646093008998),(379,990906278908993632),(380,756672912890855448),(382,11806353092076122857503),(383,869299194036486289),(384,1071984267951915110),(388,1126035159524958334),(389,125358419779732),(391,14020088501502380302381),(396,21559691732340915120475669909812479067969406730284),(398,869298093988061337),(399,842272098378350644),(400,1126029112211071102),(405,968374537212338308),(406,16980418662),(407,139100838854708),(408,64684320570941040716038280),(409,869295345544364076),(410,9261337509270549151846),(411,103366643876021),(414,129207985578148),(417,9224403476630446973030),(418,70377267830825),(419,106115691053182),(420,118210788573280),(421,1062975421308510252),(422,1126030763155767392),(423,128657491853464),(425,1126030761008685182),(426,7121262966548638703688),(427,7121298996997542584416),(428,1026924079872155744),(429,623990996891164296960134611009),(430,69825968218165),(431,106115086327859),(432,131400095686697),(433,71938207566067982320779360),(435,1044943972651024423),(436,1026941673937305748),(437,8781505961979449966644),(450,16980599013),(451,11806479192864682483744),(454,864760955363196992),(455,8523677793),(456,95668115972140),(457,869298094524801150),(458,106115020038270),(459,13959954528),(460,1026875697064837164),(465,824258248953765932),(478,1026941672058191968),(483,14811038588914364720594950),(484,869296443176157224),(485,12953559084),(490,14094073952),(491,12215287927),(493,9298023804345707298861),(496,11275149413),(498,58337681351871520808796200),(499,824258248953856148),(503,819738703655927832),(505,3568293473951001783872876796633421469012328454),(508,1810528),(513,16980418780),(514,309516445692932055387276156969),(518,869299194304995488),(527,12953460780),(529,12953329760),(546,11585127268431583174698),(554,1603406818917769252),(558,108312768168068),(559,109412279795844),(560,14161297540),(563,139100503080984),(568,125358017388676),(572,1753287),(573,16577388646),(574,869287647083921553),(579,120960037683296),(580,125356406022196),(583,846777347407552660),(587,70375656841257),(588,824258248618221716),(589,120407396073604),(590,129203489095812),(593,1765436344710070278),(599,128108473950310),(600,589329583186600230369777999969),(602,15302434957),(605,128657491853511),(607,125359091278028),(610,125905155678252),(617,14026940512),(618,114912656490593),(619,1769964137351897106),(625,1769972933713297474),(641,129208186880102),(642,1031423831544315944),(653,174245675893494959606263300878082741927942),(662,122608030015634),(663,427414925790639929054189556803552567246871),(665,105563317854232),(668,38388006724525521289560086),(672,1139539363417489432),(678,122610244640864),(685,122610379268192),(689,7084396500551558438976),(691,68726389776481),(692,479175728945957366103030450852910527152158),(693,122610245099616),(694,120960239009888),(696,122060555944032),(697,999920077515260000),(700,7708197101385844333972135254269988),(702,14093889002891697938487),(704,14093889002892771680311),(705,1139548707387277336),(710,9297888680411887976572),(714,68726389743657),(719,15637749862),(722,8560280156481415594080),(745,125352849416233),(749,131404995551334),(750,16577650790),(752,16040943718),(767,16040452198),(769,1062975417483550822),(772,896319142197739652),(775,815240602996326472),(777,1044961022799724708),(784,68726456590389),(810,1044943977483362406),(814,1482901),(815,11275149415),(818,1071984266945257574),(821,139103590424757),(838,106114550341728),(842,117660629868608),(843,7121271958905895845984),(866,74356833937021490886369432),(871,129757741351014),(898,11437553318590417379366),(903,1031424932129742981),(932,68726456590391),(942,74356059205296692592320662),(959,83569930969112),(965,316951038063930497432484724772),(968,3547445),(969,3383607),(974,3383611),(977,3547451),(978,10805747849),(983,3547457),(993,4361084533726976013842531285221436),(997,3514721),(998,14832853116),(1001,3449189),(1006,103366442524819),(1010,68726389481513),(1017,12886147136),(1019,810737003167514676),(1021,864780198695960640),(1024,6715430087282637553718),(1028,3137845),(1036,729666712316706840),(1039,9076829517442761146470),(1046,1134996176338190460),(1052,609135717120774578350027063398),(1054,38388006913682203868504096),(1069,9335043398780787884076),(1085,32644797613770723155132457),(1092,70375522770997),(1093,16980091061),(1131,70124486763724767159984230),(1140,1396149973036736534),(1154,125358017388681),(1158,8590778409),(1162,120959433859220),(1179,828762947690086502),(1192,563014831385944129),(1201,609136625364764877852272533606),(1212,9076870068531105128550),(1217,1387177408666705940),(1219,8707894635969509474406),(1220,14362091606),(1221,1753185),(1228,1108014716520284262),(1232,6752301057431114416230),(1235,68727396433985),(1236,1044961022799323269),(1241,3449141),(1243,1139548160517480629),(1249,1387141674270367764),(1258,11275083816),(1259,12953460894),(1264,1139548159443738805),(1265,11363757329598632009764),(1269,770037394673712985612833144877),(1273,11363649245956354228269),(1277,128099816112168),(1283,74355948493304303560368272),(1284,14765203603),(1288,1753240),(1292,1062975417483559014),(1294,3383679),(1298,8523849832),(1299,9224425999028509573298),(1302,1112492474403037337),(1305,833265447134036008),(1308,801725406134829203),(1309,106115691372688),(1315,563014831520391233),(1316,869298094323474579),(1317,38690238368600704434978861),(1318,99516138307731),(1321,14765744276),(1323,1031427681110368419),(1325,846777897163497635),(1326,106114751733918),(1329,96718788498638895332040745),(1341,9076626847213192241302),(1344,114852675801898520173576237),(1352,8590786615),(1360,103366307348534),(1363,14020102025498287677499),(1365,15235514516),(1370,14765711508),(1376,108314177724548),(1378,619044377214654560521313239220),(1391,14020102026598940508220),(1397,125908175495301),(1402,130307497607292),(1409,64986551989824697889136788),(1415,106114550341785),(1417,1108003719121936531),(1420,15237582615918338859061),(1422,950360688593019028),(1427,119859250946199),(1432,8590786613),(1433,70375522607145),(1444,3481897),(1445,117660629672000),(1449,9335119974269178806296),(1452,7121289988698977632404),(1456,819750800968704165),(1457,16846127252),(1463,108312969625746),(1467,869299194036560032),(1468,1126024166086426726),(1469,11437553339481406758953),(1471,10921215660898096848934),(1473,12885696576),(1480,309517654655852345188011122724),(1485,1108007019066613958),(1487,1108007568553484435),(1494,14362787959),(1495,11437445230550093045801),(1504,65893320078453872773988488),(1518,70376663851049),(1519,70375522623529),(1520,869298094525046944),(1526,10201341976),(1527,1245281),(1530,12215058486),(1531,128658230165701),(1533,11400619292548458135574),(1551,2251600032976984778332598683672619),(1558,1053962173263806516),(1566,69825901109289),(1567,14093884482798926438459),(1577,15238145581817094758450),(1586,1026890542417977385),(1589,16980123837),(1594,563014831385878569),(1595,1135035763589218428),(1602,16912449633),(1603,106115557138476),(1609,12953559221),(1610,138552827412577),(1614,15235317908),(1617,12080390196),(1629,1253525),(1633,14765416596),(1637,6863004039872313966650),(1640,13154590813),(1656,1053967671761666148),(1660,14020102025497549692988),(1679,6198790626286433509400),(1680,118210789040281),(1681,8449428533810962776118),(1695,12147957909),(1697,6789163015433339699345),(1702,14020097521898190544941),(1703,563005483121025065),(1717,9076626847213796245663),(1722,1112518865903722660),(1729,8523677761),(1737,8412661146452304756873),(1750,129208187396260),(1751,138004079018171),(1753,12214607926),(1755,125908846583941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471449 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1540498bc102a1 0x65c05f829500fe 0x56c1e340af82f2 0x1e8c017843d0876) (w 0x204415482c90f5e 0x2bc11682f10dae 0xfac0bc807911ea 0x10421a8099107e)) (q (w 0x157c555856d0e7a 0x242c37083070ae2 0x32ec6618b6300b6 0xe4433819707f2) (w 0x25fc03088dd0732 0xc84678402f8316 0x8bc16e40af817e 0x56c1c480870556))) (q (q (w 0x1e8c21e843b064e 0x1b5c40887af0f22 0x23d405783f1045a 0xc1c370802f00f2) (w 0x157c254805b1216 0x15c42b68cc316c6 0x65c1fc8cbb0256 0xe4020873d10ce)) (q (w 0x25fc04c883f0732 0xbe03088dd0316 0x16e1ba8d43140d 0x113403cc2a104d5) (w 0xbe0be802e810f 0xb3a057c041013d 0x134c13b8159068e 0x15c425480bf19e2)))) (q (q (q (w 0xfe4095856d16c6 0x5f40adc0e71976 0x54402480aa82f3 0x15c425a8471033e) (w 0x4ac0b988a7090e 0x5e465d819707f2 0x674206404982fa 0xbec2cf81d28157)) (q (w 0x12602482ac82e7 0x62c4bf85d3114d 0x20fc057892082f3 0x23740c5897f1272) (w 0x47c0a841d380c2 0x13bc06c84b50a72 0x242c65d83f901e2 0x74c1be819b033a))) (q (q (w 0x62c4bf802f02f2 0xab40cb804911ea 0x2640b1402f82fa 0x2374453818b12fe) (w 0xab2024c92100c2 0x16a024c04902b6 0x32ec6618241052a 0xe41fc8867032e)) (q (w 0x5f4017824b0092 0x62c2e9897e8093 0x219a024c8a70092 0x124017803905be) (w 0x92415a8308805f 0x1ebc018843e8093 0x37c1c880c08063 0xa440a8405b824e))))) (q (q (q (q (w 0x11c416080bf027a 0x121c2b88359096a 0x4ac65d83f9032e 0x1f5c403857880c3) (w 0xedc0e682d70062 0x2fe0ba88908063 0x14b206cc0fb1155 0x54403f80050092)) (q (w 0x134c160815908e2 0x15b42b88487096a 0x65c1fc8cbb0256 0x564024807e81e3) (w 0x15b42b884d30582 0x3c43f9411f890e 0x28e051886a82b3 0x56e0178d4f00d1))) (q (q (w 0x56c0b1c0390145 0x4360788159021a 0x1ddc1c381010471 0x1cf401882610f56) (w 0x58c16b85f9039a 0x3c4017810d02b2 0x40601c884c8063 0xd32018c0f10062)) (q (w 0x9dc1a640f18d4a 0x1f0c5d6410d84a6 0x28cc19f415b8d1e 0x86417a41799a7e) (w 0x92c10a814a82fb 0x49c06f807e8297 0x167c34440df827a 0x18c0be412780ee)))) (q (q (q (w 0x17ac0d7406388f2 0xc3c3a486e1100e 0xedc475882f1202 0x4e41ac417d8e7a) (w 0x47e0cb83f9023e 0xdec0668b1d07a9 0x1820c5c0310273 0x2172030c18b023e)) (q (w 0x21ac0178159055e 0x222442e411f80c2 0x24c00a418b8e7a 0x67c062828b0f4a) (w 0x84453d86c51ad6 0xc441f3814b01aa 0x62c428816906da 0x1dfc08840158496))) (q (q (w 0x47c42980150e7a 0xc40ac806110d6 0x73c1f34015805e 0x5442882270cba) (w 0x18408f88530062 0xc60dc8336802b 0x5607d80390029 0x18600a842306b1)) (q (w 0xe0c165807908a5 0x108c1e582a300c2 0x12a44824061802a 0xdcc095856d0d2e) (w 0x1e61fc84231976 0x55405b852d0129 0x18204ac0550182 0x134c1cb40618682)))))) (q (q (q (q (q (w 0x3160d180b7868e 0x2de00a8423016d 0x1e44069836106d5 0x4ac23285b70fae) (w 0x7342fc862f0342 0xef206ac015005e 0x108c05b80d507f2 0x228a06ac061002a)) (q (w 0x227408fc19f0a16 0x99c03b80c50586 0x35442681a11122 0x1860308015005e) (w 0x67c06ac50b12e5 0x3141b082c312a6 0x18405180151156 0x10d41418aa080c3))) (q (q (w 0x8dc1b98aa08297 0x5421a83cb0296 0x108c1e5844e8297 0x214c1418155883e) (w 0x52e03080150296 0x804111831b0eb9 0x31400a40e581ca 0x62e0d088c882b3)) (q (w 0x6be478850b11d5 0x67c0d78373025d 0x2e4429a85710582 0x540d1862f0772) (w 0x73e01781cd0bf2 0x1dc469829311b1 0xbfc1b1820500be 0x11346498357025e)))) (q (q (q (w 0x1840e7818b06e6 0x73400a81a30c5e 0x17e0ac802f0296 0xd8c160867b0ae5) (w 0x1e4449412f825e 0x17e030801500be 0x1e62b8819f1421 0x67c183887b01e5)) (q (w 0xd4c161885504a6 0x1a344eb827d0092 0x2e4429a80790322 0x7342fc862f0772) (w 0x12642682830496 0x1244288c930311 0x54017805f10a6 0x4ba024c14b00c2))) (q (q (w 0xa0c1b9845107f2 0x12405188f90346 0x12601c801500c2 0x17e02883491421) (w 0x54024837d02e6 0x184211845080c3 0x2dc024801505f6 0x1265c1801581f6)) (q (w 0x1b5a030c19301bd 0x1cfc598407987ae 0x328c06fc5f9016f 0x3ce0248015005e) (w 0x18bc1db815b134d 0x2a44475412f8bf2 0x5439f85f90a1e 0x1120a5c049005e))))) (q (q (q (q (w 0x52c1888015019a 0x3ac36b404581e6 0x1cfc0a580450bf2 0x1160248015005e) (w 0x237c04c874117b9 0x23e2079c015005e 0x1d0401785f91522 0x23c64a414b802a)) (q (w 0x3340a5831106de 0x54022886b01e6 0x11600a89d50092 0x114079c5110029) (w 0x16e030805a808b 0x34465d8ab50d29 0x11400a885700c3 0x566107829c8297))) (q (q (w 0x214402b8cbb02ed 0x1d040688b330e12 0x52c022810f002a 0x3440ab4057805e) (w 0x14440228057021e 0x142417c4057802a 0x15c02280150df2 0x330c02d40458072)) (q (w 0x78202bc13d1976 0x214a0a5c0831522 0x55e32e83e70e92 0x5fa075c0eb10a5) (w 0x26c18f415b886e 0x32ec465813d00b6 0x21440b4815680b7 0x2dc39f814a8137)))) (q (q (q (w 0x96204dc0b70136 0x8fc10282f500b2 0x98c03b8979013a 0x16449480b480b3) (w 0x8a40e181d70392 0x1e4c3c880351386 0x10404c87fd100e 0x119466840598682)) (q (w 0x240204ec73f048e 0x1c0c02bc53500ae 0x5ac39f8059154e 0x3c6d940b58082) (w 0x2d605a80b78a12 0xfcc3e2815b0ad1 0x24a40c2805709c6 0x1eb401a82fd0a12))) (q (q (w 0x1e3c4d987930f96 0x1641148cf90f0e 0x26439f8341060a 0x133431686290082) (w 0x1dc05a86270d0a 0x2d42d680b702d6 0x15e2fb85eb0bd2 0xbcc07f82e31859)) (q (w 0x233c032805b1196 0x20c02b882103c2 0x17dc42e85eb044e 0x11400a802f0136) (w 0x3cc00a8c850092 0x15c087815880af 0x245451384ec80af 0x2a41ed40598406))))))) (q (q (q (q (q (q (w 0x1960dc813e80b7 0x1d04182809d1495 0x26e05b862f03aa 0x16c04d87410301) (w 0x27403e88f8813b 0x3a03ec05b0136 0x18e475806309e2 0xdec03282af02f9)) (q (w 0x15c024807d1a7e 0xd04022802f002a 0x5428780628093 0x52022c049008a) (w 0x545f78045190a 0x11c45298008808b 0x1c24324863900b2 0x1140688cbb021e))) (q (q (w 0x7414788628013 0xa0413180770a12 0x18e41a787410072 0x34408787090c92) (w 0x54004802f008a 0x1172004c0090fe6 0x189c3854045862a 0x7c17c887b0093)) (q (w 0x54017835f0a12 0x24635810f0df2 0x16639d811080af 0x2c3c17f80e500fd) (w 0x1961b982830496 0x1f66c9830b04bd 0x275204dc2eb08a1 0x2760048015032a)))) (q (q (q (w 0x89c07b82bd00ad 0x274651800918d6 0x99c0314057802a 0x2754651850f12a6) (w 0x1cec1dc80f880c7 0x328c0318c850c5e 0xe5400a802f00ae 0x324c0bc40578012)) (q (w 0x1240054063886a 0x10d42338aa1003e 0x1a42888c6b021e 0x240178057002a) (w 0x1262b38272803f 0x15c00a802f003e 0x2760cc8346803f 0x278431c85110a81))) (q (q (w 0x2400a810f136e 0x114a00fc01f00ae 0x12204ec44b013a 0x540178057003e) (w 0x23423e84d4803f 0x167c03b82fb024e 0x12600f8009002a 0x15e00f80130011)) (q (w 0x12644e8cbb0091 0xe941dc819b1155 0x542878048816b 0x3962fb82ee8093) (w 0x54072805904e5 0x1260248057005e 0x1242fc80591909 0x328c02b802f002a))))) (q (q (q (q (w 0x9545874049802a 0x364c076811d14ba 0x2e424e40598616 0x1d412f847903d6) (w 0x79419a80931332 0x1a0c04686890466 0x81c03b859f05f6 0x241bb801f04c6)) (q (w 0x1240ba80570092 0x241ca804880af 0x7c0048013044a 0x23639d8bde803f) (w 0x10d464981891541 0x124004808d0127 0x5400f802f00ae 0x53c2938b26803f))) (q (q (w 0x8401381130182 0x4fc19f831503f2 0x324c0738d3f0672 0x15418c402186f2) (w 0xa14150834704d6 0x9e00f80090796 0x1261e581fd0639 0x7c004810f0479)) (q (w 0x1f3413a802680af 0x113c1a380550182 0x12407383cb083e 0x9e004801f1976) (w 0x98c03a82b9052d 0x9c139801480eb 0x7c0d5402780ae 0x274073808680af)))) (q (q (q (w 0xde46438392810f 0x7c013805710d6 0x9e00a85110012 0x21c04e81fd1099) (w 0xdf444e40578796 0x2401785f710ba 0x2459883c8810f 0x23600a80270e76)) (q (w 0x23405ccb3110a1 0x54013873b010e 0x15e00f800900ae 0x17e4004837300f1) (w 0x15c00a80270e76 0x32c3fb4079805e 0x1e405c40878176 0x17e400a80270e76))) (q (q (w 0x27202bc057005e 0x15c03cc3cb083e 0x54288801f0012 0x321c0ef806280af) (w 0x213432e814080c7 0x18e21a817b00c6 0x2421a817b00f1 0x24a00fc01f00ae)) (q (w 0x9c39d80091522 0xbc00f85f9002a 0x1ae4075400980ae 0x7e1bb829e802b) (w 0x3ea004c0f30011 0x240ec892500c2 0x23e46358aa0804f 0x22ac6358be080af)))))) (q (q (q (q (q (w 0x186073800306e6 0xbc2f5838f0011 0xe2c28f852e80f3 0x2c643c9879d11d2) (w 0x1e1c31883eb0dc6 0x27cc0058125121e 0x2d417d837d033a 0x3ec49f88ab0336)) (q (w 0x1841af805700f2 0x764017859b004e 0x7645c1400b8012 0x136403e40278012) (w 0xdf42cf89731976 0xa94455850905f6 0x2e0058009004e 0x142c24384bf12e5))) (q (q (w 0x65c07d83f912a6 0x1e40b1400b8016 0x144429940278016 0x9ca030c00900af) (w 0x2c0048061054a 0x2e0058163004e 0x9e00487350689 0x142964061805e)) (q (w 0x67425a847102a2 0xd640958571090e 0x160cb83f91976 0x764005806102ce) (w 0x2c03081630012 0x6b4007881a8017 0xb5400d85091b66 0x1154403879113c6)))) (q (q (q (w 0x144431781d50fa6 0xee43978a811006 0x144442e8009005e 0x512030c00b0a1e) (w 0x119409540798772 0xbc004872f05aa 0xb5400d81ac80fb 0x1f4c22a88070f22)) (q (w 0x243978a811006 0xbc31781d50772 0x18403e80391026 0x2c36d872f00f2) (w 0xcba005c009005e 0x76446f88cd18d6 0x289200dc00b0012 0x6c00580090912))) (q (q (w 0x158c5ee88968017 0x2c49285331116 0x76439a86b3005e 0x66c010401b8012) (w 0x186005801b1926 0x9944db80b316a5 0x184435858313c2 0x1444005801b1926)) (q (w 0xbc0fd80088037 0x240461f800e80c3 0x28740dc891702fa 0xe94540850f0ffa) (w 0x1e60048735005e 0x1f60ba8c751705 0xbc03e807900ad 0x200203cc0090d66))))) (q (q (q (q (w 0x1ff407e8ccb05d2 0x4fc3ee8a2d067e 0x167c2b1837b1a9a 0x1f62478009005e) (w 0x20f41fb85850455 0x4bc3fe8893143a 0x123c03e8b831a9a 0x19740048735005e)) (q (w 0x2402b807900c2 0x13aa00dc01b0016 0x76c58e87dd16de 0x324c02bc37716b2) (w 0x8468f40618cba 0x2439a86b300c2 0x1444005801b005e 0x15841598c1e8037))) (q (q (w 0x15f418684450b02 0x18624b81748043 0x28a03cca250011 0x7640b3800b059a) (w 0x2a03ec0090036 0xe403e408d810a 0x6c09c800a80fb 0x24c1f08a248127)) (q (w 0xbc03e80090a66 0x23600d808d0127 0x6c04981a10015 0x29c1f7409d811a) (w 0x21342fc80090e5e 0xbc03e808d013a 0xe4005801b0126 0x2e6c04b84fa8017)))) (q (q (q (w 0x22ac02481628037 0x2c00481d902ce 0x17dc03c407d81f6 0x1f4017803910ba) (w 0x2340058048811b 0x24e01c85328093 0x3a04bc0490012 0x41415f403f807e)) (q (w 0x57432a88d706ca 0x167c23d89a10432 0x2c0b58479007e 0x25c00784f106ea) (w 0x17dc03c807c807f 0x1260178049122e 0x2761d2819706b1 0x243598a47005d))) (q (q (w 0x1acc24489a68147 0x17dc51240b38012 0x2d6004802f11d6 0xfdc18282bb0489) (w 0xbc05180b3016a 0x2404e872f0db6 0x1c141b3823a8173 0xc141228793143a)) (q (w 0x167c05980b507ee 0xbc05c84790146 0x4e404e80090d66 0xfc04b807d0092) (w 0xfc0028896807f 0x254444e4049811a 0x1acc03e8049005e 0x58a01fc03f0012)))))))) (q (q (q (q (q (q (q (w 0xfc01785f900f2 0x7640b34005800a 0xba002c0050012 0x14397803f068a) (w 0x3ec46f40058012 0x2439a8bde807f 0x12024c02f000a 0x2c0a013c02f004e)) (q (w 0x225408d837d042e 0x425d82e30bc2 0xda429a80ff0036 0x2439a84d90bba) (w 0xf2c65d805d000a 0x14244c4800b01ce 0x136402c4001800a 0x22441e488d900b3))) (q (q (w 0xdf402c405d9976 0x17400082f912e6 0x2c03180050a12 0xf2c21a8aa11976) (w 0x12000c00b004e 0x20ba000c00117da 0x4c00280010a1e 0x24dc0ff82708003)) (q (w 0x53c07f8b27026e 0x28ec20b80550182 0xccc20f8449082a 0xdcc0018cbb0286) (w 0x9e00583cb01ce 0x15643585d30011 0x1544268371030d 0x400583cb004e)))) (q (q (q (w 0x1cd40c740018026 0xbc2f580050027 0x22000c0010012 0x4e2f580050026) (w 0x4013c5110009 0x1428789288003 0x12602488e680ab 0x2492000c0550001)) (q (w 0x122202ac00903b2 0x2fc36b800b0106 0x2400287350d66 0x8a4404823a80b3) (w 0x245c47586b307ee 0x2400582d10cb2 0x17dc2d6889d00aa 0x16436b802f0c4e))) (q (q (w 0x1cd435980270a66 0x1760008009000a 0x1e4c01a8019016d 0x10403d87fd100e) (w 0x145c180050012 0x9c299805900aa 0x18e02e80090002 0x10403d8019100d)) (q (w 0x18c44b88931036 0x174013853300b2 0x2f7400080550012 0x1439a86b3005e) (w 0x4e01780130012 0x83c06881d910b5 0x2400980198df2 0x782009c0010016))))) (q (q (q (q (w 0x6dc00240278746 0x2e0c00240598012 0x2dc44e405d8002 0x172031c341000a) (w 0xd04013405980b2 0x9c63280be804f 0x164005801300ba 0x9e004800100aa)) (q (w 0x37c2fb80630a65 0x9c02e8d830072 0x14004802f00aa 0x2400c80130002) (w 0x2262009c0010016 0x4ec24780830092 0x16465d80130016 0x226418280b68017))) (q (q (w 0x233c02080df034a 0x244c0ec80590016 0x1cd4009845908b6 0x14004802f0002) (w 0x2de2002c5ab0003 0x26000806d1b5e 0x2d8423c828f0c25 0xa5c06e801d00e2)) (q (w 0x98c03b81e5066a 0x4036803d03e6 0x107c02786828017 0x4e000803d0416) (w 0x42200cc2d30001 0xf403689010626 0x7600085dd09b2 0x882013c2050a05)))) (q (q (q (w 0xf40f980771332 0xbe000826300da 0x126000803d1b59 0xcd406e8b7908f1) (w 0x1b401e807703e6 0x30b2027c00104c6 0x20e202ac25704a6 0x2c0c52e80e3042e)) (q (w 0x32ec07380ed022e 0x16600085dd06fa 0x118423c8213103d 0x26a40e880590d3e) (w 0x166000806d095e 0x30b423c803d1331 0x36c118869f08d6 0x32ec1fc81d10256))) (q (q (w 0x2a02ecca30002 0x13414b406382e6 0x82c03b826d03e6 0x4131806d007a) (w 0xe402e8850809b 0x206418b833a80bb 0xddc0488213058a 0x1b425789a903da)) (q (w 0x17f454840718002 0x21740388079909a 0x97203dc8530e5e 0x26a40f680670112) (w 0x4066806d095e 0x324c01b800080fb 0xde02e803900f6 0x2a038c0710015)))))) (q (q (q (q (q (w 0xe401b807100fa 0x27ac0de400b80ba 0xc4c102885507da 0x1dc02782970606) (w 0x98c39e8019007a 0x14cc42b8853002a 0xcea00ac00100da 0xb4c02e4037808a)) (q (w 0xdc2e240718002 0x26a41bd81ed00ce 0x4066806d095e 0x484010801c806f) (w 0x143c319879d143a 0x298c13d87a90dae 0x1acc1fb83b705ae 0x27545c185090e5e))) (q (q (w 0x83200ecdb3006e 0x184c0fb81e307f2 0x33406d806d007a 0x1c400e80218002) (w 0x17401c800b002a 0xc54575845e803b 0x13c06e86ad062e 0x98c036803d00ee)) (q (w 0x5400e80718002 0x2e01c805d0016 0x21ac4a9850f0041 0x2e01c800b11be) (w 0x423d83710485 0x7626d8134802b 0x38451c81310021 0x261c56089990176)))) (q (q (q (w 0x82c2e084790696 0x11ec036803d03e6 0x71c46940118002 0x2de2010c0a91122) (w 0x3a4575811906a2 0xa5c043847909b2 0x1dc02a866501ba 0x11ec036803d03e6)) (q (w 0x1a405480210002 0x2010c00b11be 0x1814000405583da 0x1a6105800080bb) (w 0x203dc5a30001 0x170400040838b86 0x2262378000810f 0x2046c5bd0001))) (q (q (w 0x11ac00040978b7e 0x28e0f18000813b 0x2054c1f70001 0x77400040b383de) (w 0x2de2e28000816b 0x2002c00513f5 0x100c00040b99352 0x30652b8000817f)) (q (w 0x2065cd750001 0x2fdc00040df95ea 0x3ae575800081cb 0x2076c5050001) (w 0x36dc00040f39a46 0x3e614d800081ef 0x207ec2a70001 0x1b3c0004105930e))))) (q (q (q (q (w 0x43e13f80008213 0x201ec03d0001 0x1b400041118c06 0x44e50c800080db) (w 0x208dc70f0001 0x57c000411d8366 0x19e03380008243 0x2092c6130001)) (q (w 0x19ac0004007800e 0x4be1c28000824f 0x2098c24f0001 0xd2c0004135898a) (w 0x4b60968000826f 0x209cc1e90001 0x5c40004107820e 0x8e01180008277))) (q (q (w 0x2015c02b0001 0x48c000413d858e 0x4fe13680008247 0x20a0c33d0001) (w 0x79c00040ef81de 0x5160f980008287 0x20a3c1470001 0xd0c000414b84de)) (q (w 0x2860508000829f 0x20a8c32d0001 0x384526400186b6 0x38608d85310936) (w 0x31e00580c70041 0x55e04480a9016d 0x4942ff801d03e1 0x87433281c10092)))) (q (q (q (w 0xc4423d806d0146 0xb9200cc019007a 0x38423c89990062 0x53c066836f011e) (w 0x55c00c84610126 0xc4423d806d007a 0x840638311009e 0x146c42a400b8016)) (q (w 0xf2c55085111026 0x39200cc731086a 0x70c00c811d046a 0x2dbc192810f0026) (w 0xf40368069010e 0x284200cc13f026a 0x4c13980190bba 0x17a451240198016))) (q (q (w 0x4c2010c0b7003b 0x143c0d340318dea 0x2fd40238791060a 0xc9456f88071422) (w 0x422027c72f0772 0x64005804f0c4e 0x213421180aa809f 0x17f428783eb10aa)) (q (w 0x11c26c82bb037e 0x289401c8a1117ea 0xc941af83270f0e 0x70c1dc872f0db6) (w 0x89400c800b009e 0x14d405e898a8033 0x8a027c72f0f16 0x5dc08a82db00de))))))) (q (q (q (q (q (q (w 0x2ec2ee80e3173e 0x39407f81528047 0x8c48382e30252 0x39c1e5804f075e) (w 0x4c22e85090176 0x4dc04381c3026a 0x1b4034813f021e 0x36a009c305007a)) (q (w 0x11c4e1850f0162 0x4940a388070f22 0xf436d832500da 0x228a011c3b90e5e) (w 0x2d40da88950012 0x143c2fe845d00a6 0x142c04380f71412 0x2b7c5128627008e))) (q (q (w 0x1e4c3ce8a1d1006 0x1e2c3c389b30a6a 0xee401181c313c6 0xc9403683050026) (w 0x4e397803d0132 0x32ec1fc8ab5035d 0x6400580131b66 0x1fc10d83008047)) (q (w 0x392029c54d08f2 0x11a037c0b701f2 0x11840e840478a1e 0x163203fc1350276) (w 0x15c4269867300a6 0x36c2d28a0902da 0xf4084812507f2 0x322029c1a300da)))) (q (q (q (w 0x4ac118869f011a 0x1b402c81d107f2 0x640118c8500a6 0x1ba011c0930033) (w 0x32ec0368177003a 0x2e0c020804e80a7 0xc1402981c3026a 0x124072404f8016)) (q (w 0x1b40108cbb02ee 0xd404f891c8043 0x1e1c29a87930462 0x840e189e3056e) (w 0xc14284804f050e 0x36cc011800b0032 0x12603f813e8043 0x270c05880db0249))) (q (q (w 0x189c56f88070f22 0x74397806d0242 0x42c08887fa803b 0xd456f80af0c4e) (w 0x1e4c40180f71412 0xadc3c389b30a6a 0x12400e81c313c6 0x2200ec72f060a)) (q (w 0xca447888e30606 0x1e44058850b1306 0xfe4092880701b6 0x1b4475803d028e) (w 0x2600e872f0db6 0x23423c80f312c5 0x4ac118869f09ba 0x2403681d107f2))))) (q (q (q (q (w 0x640108029003a 0x522004c0230016 0x28242c68213049a 0x48409283f901b6) (w 0x9c63b401d80da 0x2ec3c980db0e0a 0x4114882d0f0e 0x22ac05c801d0386)) (q (w 0x17a40a28c850266 0x2447c892506ba 0x2c03680190046 0xae401d80748003) (w 0x3f404380e504a6 0x98c036896308be 0x2609d81350272 0x665f7800100c5))) (q (q (w 0xb8419a80ad0d5d 0x117401784790bb6 0x2dc109809d08c2 0x1b42cf80b90122) (w 0x1e442e401d84c6 0x8608580390e7a 0xee400c8381003a 0x40058325027e)) (q (w 0x30a00ccbf517de 0x51403b8009066a 0x4004c06d007a 0x11e200cc01917de) (w 0x1dc0178221021a 0x167c00ec06d028a 0x2fd41dc80630042 0x2c000801917de)))) (q (q (q (w 0xe442c40198df2 0x2409f40198032 0x54400c82248013 0x8604080e48033) (w 0x21c09a85e116de 0xf40a2813f029a 0x492011c47b00da 0x11e2013c11d05da)) (q (w 0x11ec03680870042 0x21340e3885c8043 0xe44358533002a 0x34405f40158032) (w 0x7200ac0150033 0x5600a803d17de 0x5403e8013119d 0x24a2009c93f11ce))) (q (q (w 0x7644c8a250bfa 0x44a009c93f0026 0x1e1c31382290386 0xc140208c530362) (w 0x116400a8037119e 0x7449f86db08b6 0x1acc39780131226 0x600088e7127e)) (q (w 0x4e08482e70209 0x8a00ec8cf0015 0x400a801100d2 0x2f42ad868a8047) (w 0x22c09a84ff04b6 0x1a409f80e909b2 0x5423d803d0022 0x24c2008c0010046)))))) (q (q (q (q (q (w 0xc44494808f0a16 0x2c00e836f019a 0x3bc00a400b802a 0x7d410e81428047) (w 0xcac0b781250976 0x3a426c84ff01d6 0x8c23d80151a42 0xa601e806d028a)) (q (w 0xbe00583251316 0x87c33983f905ed 0x11e414680dd0026 0x11ec036803d0052) (w 0xc9401780150046 0x514013400b8016 0x42009c06d007a 0x2de2000c0010016))) (q (q (w 0x43c026400b8c12 0x3ac24d40118002 0x8e26d82350062 0x2600080110011) (w 0x4600a80710039 0x2fec4f1401d8002 0x2c23c40278132 0x1b406e80b912f2)) (q (w 0x2c01180128017 0x540368077007a 0x44192824904c6 0x2b1404b86248017) (w 0x2e7c275828f024a 0x6ec13c83230176 0xcd423c84d916f2 0xf40a280dd052e)))) (q (q (q (w 0x98c00a806d00ee 0x400883250016 0x8422f40098012 0x37419a81370296) (w 0x514034813f0cca 0x98c0368077007a 0x11e2005c0090002 0x1dc01e80dd0052)) (q (w 0x74192826300da 0x54400080090016 0xcc407a81188003 0x20b2004c0f709d2) (w 0x34fc060833f0152 0x192005c3791492 0xa0c1b980030136 0x4bc08140118002))) (q (q (w 0x560238db28027 0x32c07180b516dd 0x13ac00d811701be 0x325426c823102ee) (w 0x14400a805d1976 0x2fbc00080e706fa 0x1aec32f80ce802b 0x5600080150037)) (q (w 0x6c00a8c6b0279 0xc5f740158002 0x4d40414015802a 0x5400d401d80f6) (w 0x1cec24b40158002 0x12c413b804a8037 0xdf402e82fb08a2 0x6c44e40218002))))) (q (q (q (q (w 0x842878db312a6 0x2fbc00a800101ce 0x6c07380108037 0x4e009801517de) (w 0x1ec00ac0b50249 0xb42b880430ad6 0x17421184d907f2 0x8c2010c8910037)) (q (w 0x8446c402387f2 0x144c42640218026 0x4c00d81008053 0x1cbc598401b9422) (w 0x8c4a589730be2 0x8400980fb0036 0x13c4508401b8002 0xb628580d68043))) (q (q (w 0xd52010c0210035 0xb40d480030a16 0xa24009801b0042 0x4c0b140038002) (w 0x8c4b9401b8006 0xc06b80fb0a16 0x9a2001c0130036 0xd1c269868907f2)) (q (w 0x17c000401b85f6 0xb600980030043 0x17417d801b07c9 0xb0a017c1a3044e) (w 0x142c46c819f018a 0x234c017889106c2 0x6c5bb402f9192 0x6e0d1805d06fa)))) (q (q (q (w 0xd1c14c83f90129 0x68c1e58155050a 0xd60e2818c8063 0xd201bc11f0585) (w 0x9f428588a3033e 0x4028889d006e 0x13d405284d6806b 0x5c251848b02c2)) (q (w 0x1e4c0198baf02ca 0x1e1c15882d9004e 0x1014104800d0396 0x418286b501a6) (w 0x314000865f006a 0x5e017801b0062 0x6bc00080510691 0x4c0168003002e))) (q (q (w 0x9e07d8972802f 0x67c12880f109f5 0x3432c850b004e 0x3ec47c400d8002) (w 0x35c00d80d9001a 0xc00b800100a2 0x68c0088013005a 0xe0098003005a)) (q (w 0x15c52d87dd0c1d 0x460018c9306ee 0x1f74076865d067d 0xc00f80031926) (w 0x5d406681068027 0x6e001801786f2 0x4e00180170025 0x10d455084970001))))))))) (q (q (q (q (q (w 0x1cc400980031926 0x46008889c8027 0x4c00180850051 0x15c0ba40118022) (w 0xc64980111a7e 0x46000872f121a 0x4e00181270449 0x5e001812712a5)) (q (w 0x2a009c0110025 0x1a5a005c003024e 0x2d24066806b16fe 0x18439a8b7b0f32) (w 0x17d4104822706f2 0xc1e983bb121e 0x4c00d800b0002 0x2e0088017004a))) (q (q (w 0x460058bef0041 0x4400583950005 0x2c03980028017 0x29c005401197de) (w 0x24c001c0110006 0x4da005cbef0042 0x1172008c089193a 0x5dc27580a1002a)) (q (w 0x94426c80eb1626 0x4e000800b00a2 0xc005805b1121 0x4b4589845c802b) (w 0x252c44e802b003a 0x1a4284850f000a 0x44000800b00a2 0xc48b400580d2)))) (q (q (q (w 0x36cc05780128023 0x3c494882f1296 0x2c287850900ba 0x143c0088015113a) (w 0x42ca80050df2 0x2da002c00b1976 0xdec0508123008a 0x19c003805500ba)) (q (w 0x12003c0010016 0x14066800702ea 0xc5c140058016 0x3c3f28000801f) (w 0x644a94005800a 0x502002c0050a1e 0x3dc072845d016a 0x7441fc812b09ba))) (q (q (w 0xc00280db112e 0x39464e400f8016 0x1406d8141024a 0x32ec007401180ba) (w 0x1374004400f8016 0x1401181d107f2 0x89c1a080098016 0x3c113834106fe)) (q (w 0x34845a5400f8006 0x14448b800f11ca 0x32ec000800b0006 0x11841ea400f8016) (w 0x1400880b50166 0xd041bf80088023 0x142c0c140098006 0x4444e80091126))))) (q (q (q (w 0x26000803900a2 0x3c35a89a7007d 0x400280090be6 0x42f986208023) (w 0x4c06a80d68027 0x240078ab50022 0x3ec00283f9000a 0x260058cbb000a)) (q (w 0x24066800702e9 0x1ad41c640078016 0x3e00080030be6 0x14400783491695) (w 0x40018005122e 0x1c61e8003800e 0x1f94003400f8002 0x28c02140118002))) (q (w 0x23e408d849907f2 0x4402880d7001a 0x3340028003001e 0x400580070012) (w 0x501f6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h60 h100 h106 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471449 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z915,Z1566,Z2677⟩,⟨⟨Z334,(R Z3970 u14 14),Z334,Z334⟩,(R Z1075 u69 69),(R u44 Z1827 44),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u44 Z564 44),(R Z4053 u100 100),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1229,(R Z2220 u108 108),(R Z3183 u58 58)⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,(R Z1443 u124 124),Z2435,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3903,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,Z1591,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z392 1),Z3989,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1125,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨⟨Z611,Z4073,Z611,Z611⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3257⟩,⟨Z802,Z1498,(R u121 Z2519 121),Z3593⟩⟩,⟨⟨⟨Z141,Z3928,Z141,Z141⟩,Z1001,Z1633,Z2788⟩,⟨⟨(R u106 Z476 106),Z4010,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u71 Z1165 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z685,Z4100,Z685,Z685⟩,Z1341,Z2359,(R u60 Z3283 60)⟩,⟨Z859,Z1530,(R Z2588 u122 122),Z3729⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1023,(R u101 (R u65 Z1703 65) 101),(R u120 Z2834 120)⟩,⟨⟨Z522,Z4033,Z522,Z522⟩,Z1209,(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z716 7),Z4121,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1389,Z2385,Z3385⟩,⟨Z897,Z1546,Z2643,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,Z1572,Z2700⟩,⟨⟨(R u71 Z361 71),(R Z3975 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1089,(R u37 Z1880 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,(R u57 Z1244 57),(R u60 (R u44 Z2229 44) 60),(R (R Z3205 u122 122) u128 128)⟩,⟨Z787,Z1469,Z2459,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,Z1597,Z2758⟩,⟨⟨(R u65 Z418 65),Z3994,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1129,(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨Z631,(R Z4079 u100 100),Z631,Z631⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),(R Z3261 u128 128)⟩,⟨Z808,Z1502,(R u121 Z2532 121),Z3614⟩⟩,⟨⟨⟨Z181,Z3938,Z181,Z181⟩,Z1005,Z1653,(R u120 Z2793 120)⟩,⟨⟨Z480,Z4017,Z480,Z480⟩,(R u71 Z1172 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3037 121)⟩,⟨⟨Z690,(R Z4104 u100 100),Z690,Z690⟩,(R Z1364 u28 28),(R u106 Z2366 106),Z3323⟩,⟨Z873,Z1534,(R Z2593 u122 122),Z3756⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3955,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1046 u5 5),Z1728,(R u120 Z2841 120)⟩,⟨⟨Z529,Z4037,Z529,Z529⟩,(R u120 Z1215 120),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z736 71),Z4130,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1393,Z2408,Z3427⟩,⟨Z903,Z1551,Z2647,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,Z1582,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z366 71),Z3981,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1106,(R u101 Z1890 101),(R u57 Z2922 57)⟩,⟨⟨Z586,Z4064,Z586,Z586⟩,(R u121 Z1265 121),(R u60 (R u44 Z2242 44) 60),(R (R Z3210 u122 122) u128 128)⟩,⟨Z794,Z1487,(R (R Z2484 u108 108) u128 128),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3916 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z991 u28 28),Z1604,Z2772⟩,⟨⟨Z440,Z4000,Z440,Z440⟩,(R u7 Z1139 7),(R u101 Z1936 101),Z2999⟩,⟨⟨(R Z646 u69 69),Z4087,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1325,(R u101 Z2322 101),Z3267⟩,⟨(R u65 Z840 65),Z1509,(R Z2563 u58 58),Z3620⟩⟩,⟨⟨⟨Z284,Z3942,Z284,Z284⟩,Z1011,(R Z1657 u128 128),Z2797⟩,⟨⟨(R u106 Z484 106),Z4021,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1182,(R u120 Z2053 120),(R u121 Z3041 121)⟩,⟨⟨Z700,(R Z4109 u100 100),Z700,Z700⟩,Z1369,Z2370,Z3328⟩,⟨Z879,Z1538,Z2616,Z3776⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3961 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,(R Z1761 u100 100),Z2858⟩,⟨⟨Z540,Z4042,Z540,Z540⟩,(R u120 Z1221 120),Z2170,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z745 71),Z4142,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1425,Z2414,Z3501⟩,⟨Z907,Z1557,(R u60 Z2655 60),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3898 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z952,Z1586,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z370 71),Z3985,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1111,(R u101 Z1896 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z596 u108 108),Z4068,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3234⟩,⟨Z798,Z1494,Z2488,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3924,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z996 u28 28),(R Z1627 u28 28),(R u120 Z2781 120)⟩,⟨⟨Z469,(R Z4005 u100 100),Z469,Z469⟩,(R u7 Z1149 7),(R u101 Z1940 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z679,Z4091,Z679,Z679⟩,(R Z1337 u122 122),Z2343,Z3274⟩,⟨(R u65 Z849 65),Z1518,Z2570,Z3665⟩⟩,⟨⟨⟨Z289,Z3946,Z289,Z289⟩,Z1019,(R u37 (R u1 Z1677 1) 37),Z2806⟩,⟨⟨Z493,Z4026,Z493,Z493⟩,Z1194,(R u121 (R u106 Z2093 106) 121),Z3105⟩,⟨⟨Z704,Z4117,Z704,Z704⟩,Z1379,(R u106 Z2374 106),Z3339⟩,⟨Z891,Z1542,Z2630,Z3784⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3966 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1070 u69 69),(R Z1813 u100 100),(R u120 Z2892 120)⟩,⟨⟨(R u44 Z550 44),Z4048,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1225,(R u44 Z2179 44),Z3158⟩,⟨⟨(R u71 Z751 71),Z4148,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1432,Z2427,Z3510⟩,⟨Z911,Z1562,(R u60 Z2662 60),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,Z916,Z1568,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z339 7),(R Z3972 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,(R u44 Z1833 44),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z573,Z4054,Z573,Z573⟩,Z1235,(R Z2221 u108 108),(R Z3184 u58 58)⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,(R Z1444 u124 124),(R u44 Z2436 44),Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3904,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,Z1592,(R u101 Z2745 101)⟩,⟨⟨(R u1 Z398 1),Z3991,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1126,Z1905,(R u121 Z2939 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4074,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1282,(R u101 Z2307 101),(R Z3258 u128 128)⟩,⟨Z803,Z1499,(R u121 Z2523 121),Z3596⟩⟩,⟨⟨⟨Z163,Z3930,Z163,Z163⟩,Z1002,Z1634,(R u120 Z2790 120)⟩,⟨⟨Z477,Z4011,Z477,Z477⟩,(R u71 Z1167 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3014 57)⟩,⟨⟨Z687,Z4101,Z687,Z687⟩,Z1352,(R u106 Z2361 106),Z3317⟩,⟨Z864,Z1531,(R Z2589 u122 122),Z3746⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1025,(R u101 (R u65 Z1704 65) 101),(R u120 Z2836 120)⟩,⟨⟨Z523,Z4034,Z523,Z523⟩,Z1210,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z720 7),Z4123,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1390,Z2388,Z3386⟩,⟨Z899,Z1547,Z2644,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1577,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z362 71),(R Z3978 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1098,(R u37 Z1885 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z578,Z4059,Z578,Z578⟩,(R u57 Z1245 57),(R u60 (R u44 Z2231 44) 60),(R (R Z3206 u122 122) u128 128)⟩,⟨Z788,Z1470,Z2463,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3910,(R u65 Z69 65),(R u65 Z69 65)⟩,Z974,Z1598,Z2762⟩,⟨⟨(R u65 Z424 65),Z3997,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1132 7),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z635,(R Z4080 u100 100),Z635,Z635⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2316 101),(R Z3262 u128 128)⟩,⟨Z809,Z1504,Z2541,Z3615⟩⟩,⟨⟨⟨Z184,(R Z3939 u14 14),Z184,Z184⟩,Z1007,(R Z1654 u128 128),(R u120 Z2794 120)⟩,⟨⟨(R u106 Z481 106),Z4018,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u71 Z1174 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z3038 121)⟩,⟨⟨Z694,(R Z4106 u100 100),Z694,Z694⟩,(R Z1365 u28 28),(R u106 Z2367 106),Z3324⟩,⟨Z875,Z1535,Z2594,Z3762⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3958,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1051,(R u106 Z1755 106),Z2843⟩,⟨⟨Z531,(R Z4038 u100 100),Z531,Z531⟩,(R u120 Z1217 120),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1421,Z2409,Z3446⟩,⟨Z904,Z1553,(R u60 Z2649 60),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,Z1583,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z367 71),Z3982,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1107,(R u101 Z1891 101),(R u57 Z2923 57)⟩,⟨⟨Z593,Z4065,Z593,Z593⟩,(R u121 Z1268 121),(R u60 (R u44 Z2243 44) 60),Z3211⟩,⟨Z795,Z1489,(R Z2485 u128 128),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z992 u28 28),Z1605,Z2773⟩,⟨⟨Z454,Z4001,Z454,Z454⟩,(R u7 Z1145 7),(R u101 Z1937 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z647 u69 69),Z4088,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1326,Z2325,Z3268⟩,⟨(R u65 Z843 65),Z1511,(R Z2565 u58 58),Z3645⟩⟩,⟨⟨⟨Z285,Z3943,Z285,Z285⟩,Z1012,(R Z1658 u128 128),Z2798⟩,⟨⟨(R u106 Z485 106),(R Z4022 u100 100),(R u106 Z485 106),(R u106 Z485 106)⟩,Z1183,(R u120 Z2057 120),(R u60 (R u44 Z3058 44) 60)⟩,⟨⟨Z701,(R Z4112 u100 100),Z701,Z701⟩,Z1372,Z2371,Z3331⟩,⟨Z881,Z1539,Z2618,Z3778⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3963 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1060,Z1765,(R u120 Z2888 120)⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,Z1222,(R u44 Z2172 44),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z746 71),Z4145,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1426,Z2415,Z3505⟩,⟨Z908,Z1558,(R u60 Z2656 60),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3899,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,Z1588,(R u101 Z2736 101)⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,Z1121,(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨(R Z597 u108 108),Z4069,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u121 Z1276 121),(R u37 Z2285 37),Z3237⟩,⟨Z799,Z1495,(R u57 Z2490 57),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3925,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z997,(R Z1628 u28 28),(R u120 Z2783 120)⟩,⟨⟨(R u106 Z470 106),Z4006,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u71 Z1158 71),(R u101 Z1941 101),(R u57 Z3010 57)⟩,⟨⟨Z680,Z4092,Z680,Z680⟩,(R Z1338 u122 122),(R (R Z2351 u14 14) u42 42),(R u60 Z3276 60)⟩,⟨(R u65 Z851 65),Z1527,Z2577,Z3666⟩⟩,⟨⟨⟨Z290,Z3947,Z290,Z290⟩,Z1020,(R u37 (R u1 Z1678 1) 37),(R Z2829 u56 56)⟩,⟨⟨Z499,Z4027,Z499,Z499⟩,Z1196,(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z707 7),Z4118,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1381,Z2375,Z3353⟩,⟨Z892,Z1543,Z2639,Z3786⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3967 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1072 u69 69),(R Z1814 u100 100),(R u120 Z2895 120)⟩,⟨⟨(R u44 Z553 44),Z4049,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u120 Z1226 120),(R Z2217 u108 108),Z3173⟩,⟨⟨Z758,Z4151,Z758,Z758⟩,Z1434,Z2430,Z3512⟩,⟨Z912,Z1563,Z2663,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,Z1569,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z340 7),(R Z3973 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1080,(R u37 Z1873 37),(R u120 Z2908 120)⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,(R u57 Z1239 57),Z2222,Z3193⟩,⟨⟨(R Z780 u14 14),Z4167,(R Z780 u14 14),(R Z780 u14 14)⟩,(R Z1446 u124 124),(R u44 Z2442 44),Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3905,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,Z1594,Z2748⟩,⟨⟨(R u1 Z402 1),Z3992,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1127,(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨Z626,Z4077,Z626,Z626⟩,Z1288,(R u101 Z2310 101),(R Z3259 u128 128)⟩,⟨Z804,Z1500,(R u121 Z2525 121),Z3610⟩⟩,⟨⟨⟨Z178,Z3936,Z178,Z178⟩,Z1003,Z1637,(R u120 Z2791 120)⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,(R u71 Z1169 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z688,Z4102,Z688,Z688⟩,(R Z1362 u28 28),(R u106 Z2362 106),Z3321⟩,⟨Z866,Z1532,(R Z2591 u122 122),Z3752⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3953,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1028,Z1712,(R u120 Z2837 120)⟩,⟨⟨Z525,Z4035,Z525,Z525⟩,(R u120 Z1212 120),(R u106 Z2161 106),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z722 7),Z4128,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1391,Z2394,Z3388⟩,⟨Z901,Z1548,Z2645,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,Z1580,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z364 71),(R Z3979 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1103,(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57)⟩,⟨⟨Z583,Z4060,Z583,Z583⟩,(R u57 Z1248 57),(R u60 (R u44 Z2233 44) 60),(R (R Z3207 u122 122) u128 128)⟩,⟨Z790,Z1475,Z2465,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,(R u65 Z70 65),(R u65 Z70 65)⟩,Z977,Z1600,Z2770⟩,⟨⟨(R u65 Z427 65),Z3998,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1135 7),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨Z638,Z4083,Z638,Z638⟩,(R Z1313 u58 58),(R u101 Z2317 101),Z3263⟩,⟨(R u1 Z814 1),Z1505,Z2554,Z3616⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3940,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1008,(R Z1655 u128 128),(R u120 Z2795 120)⟩,⟨⟨(R u106 Z482 106),Z4019,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u71 Z1175 71),Z2011,(R u121 Z3039 121)⟩,⟨⟨Z696,(R Z4107 u100 100),Z696,Z696⟩,(R Z1366 u28 28),(R u106 Z2368 106),Z3325⟩,⟨Z877,Z1536,Z2601,Z3763⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3959,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1054,(R u106 Z1756 106),Z2847⟩,⟨⟨Z535,Z4039,Z535,Z535⟩,Z1219,(R (R u106 Z2168 106) u122 122),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z740 71),Z4140,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1422,Z2411,Z3449⟩,⟨Z905,Z1554,Z2650,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,Z1584,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z3983,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1108,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨(R Z594 u108 108),Z4066,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u121 Z1270 121),(R u44 (R Z2245 u42 42) 44),Z3232⟩,⟨Z796,Z1490,(R (R Z2486 u108 108) u128 128),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z994 u28 28),Z1606,(R Z2776 u56 56)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4002,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u7 Z1146 7),(R u101 Z1938 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z649 u69 69),Z4089,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1331,Z2329,(R u60 Z3270 60)⟩,⟨(R u65 Z845 65),Z1513,(R Z2566 u58 58),Z3661⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,Z1017,(R u37 (R u1 Z1666 1) 37),Z2799⟩,⟨⟨(R u106 Z486 106),Z4023,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1184,(R Z2059 u100 100),(R u60 (R u44 Z3069 44) 60)⟩,⟨⟨Z702,(R Z4113 u100 100),Z702,Z702⟩,Z1373,(R u106 Z2372 106),Z3333⟩,⟨Z882,Z1540,Z2619,Z3780⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3964 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1062,Z1773,(R u120 Z2889 120)⟩,⟨⟨Z545,Z4044,Z545,Z545⟩,(R u120 Z1223 120),(R u44 Z2174 44),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z748 71),Z4146,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1428,Z2418,Z3508⟩,⟨Z909,Z1559,Z2657,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3900,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,Z1589,(R u101 Z2738 101)⟩,⟨⟨Z387,(R Z3987 u100 100),Z387,Z387⟩,Z1123,(R u101 Z1899 101),(R u121 Z2936 121)⟩,⟨⟨(R Z598 u108 108),Z4071,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u121 Z1277 121),(R u37 Z2291 37),Z3251⟩,⟨Z800,Z1496,(R u57 Z2503 57),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3926,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R Z1629 u28 28),Z2784⟩,⟨⟨Z472,Z4007,Z472,Z472⟩,(R u71 Z1161 71),Z1957,(R u57 Z3011 57)⟩,⟨⟨Z682,Z4094,Z682,Z682⟩,(R Z1339 u122 122),(R u106 Z2356 106),(R u60 Z3277 60)⟩,⟨(R u65 Z854 65),Z1528,Z2583,Z3670⟩⟩,⟨⟨⟨Z293,(R Z3948 u100 100),Z293,Z293⟩,Z1021,(R u101 (R u65 Z1692 65) 101),(R Z2830 u56 56)⟩,⟨⟨Z503,Z4028,Z503,Z503⟩,(R Z1205 u56 56),(R u121 (R u106 Z2100 106) 121),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z710 7),Z4119,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1384,Z2379,Z3382⟩,⟨Z894,Z1544,Z2641,Z3787⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z3968 u14 14) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1073 u69 69),(R u44 Z1820 44),(R u120 Z2897 120)⟩,⟨⟨(R u44 Z555 44),Z4050,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u120 Z1227 120),(R Z2218 u108 108),(R Z3180 u58 58)⟩,⟨⟨Z764,Z4152,Z764,Z764⟩,Z1437,Z2432,Z3515⟩,⟨Z913,Z1564,(R u60 Z2667 60),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,Z1571,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R u7 Z342 7),(R Z3974 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1083,(R u37 Z1879 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,(R u57 Z1242 57),(R u44 Z2228 44),Z3194⟩,⟨Z785,Z1447,(R u44 Z2448 44),Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3906,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,Z1595,Z2753⟩,⟨⟨(R u65 Z415 65),Z3993,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1128,(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨Z628,Z4078,Z628,Z628⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),(R Z3260 u128 128)⟩,⟨Z805,Z1501,(R u121 Z2529 121),Z3613⟩⟩,⟨⟨⟨Z179,Z3937,Z179,Z179⟩,Z1004,Z1640,(R u120 Z2792 120)⟩,⟨⟨(R u106 Z479 106),Z4016,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u71 Z1171 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z3036 121)⟩,⟨⟨Z689,(R Z4103 u100 100),Z689,Z689⟩,(R Z1363 u28 28),Z2365,Z3322⟩,⟨Z869,Z1533,(R Z2592 u122 122),Z3755⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3954,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1032,Z1724,(R u120 Z2839 120)⟩,⟨⟨Z526,Z4036,Z526,Z526⟩,Z1213,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z733 71),Z4129,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1392,Z2404,Z3412⟩,⟨Z902,Z1550,Z2646,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,Z1581,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z365 71),Z3980,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1105,(R u101 Z1889 101),(R u57 Z2920 57)⟩,⟨⟨Z584,Z4063,Z584,Z584⟩,(R u57 Z1251 57),(R u60 (R u44 Z2240 44) 60),(R Z3209 u122 122)⟩,⟨Z791,Z1485,(R (R Z2482 u108 108) u128 128),Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3915 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,Z1603,Z2771⟩,⟨⟨Z436,Z3999,Z436,Z436⟩,(R u7 Z1137 7),(R u101 Z1935 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z644,Z4084,Z644,Z644⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2320 101),(R u60 Z3265 60)⟩,⟨(R u1 Z823 1),Z1507,(R Z2562 u58 58),Z3619⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3941,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1009,(R Z1656 u128 128),Z2796⟩,⟨⟨Z483,Z4020,Z483,Z483⟩,Z1177,(R u120 Z2051 120),(R u121 Z3040 121)⟩,⟨⟨Z699,(R Z4108 u100 100),Z699,Z699⟩,Z1368,Z2369,Z3327⟩,⟨Z878,Z1537,Z2615,Z3775⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3960 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,(R u106 Z1758 106),Z2850⟩,⟨⟨Z538,Z4040,Z538,Z538⟩,Z1220,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z742 71),Z4141,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1423,Z2412,Z3469⟩,⟨Z906,Z1556,Z2651,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3897 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z950,Z1585,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z369 71),Z3984,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨(R Z595 u108 108),(R Z4067 u100 100),(R Z595 u108 108),(R Z595 u108 108)⟩,(R u121 Z1271 121),Z2276,Z3233⟩,⟨Z797,Z1493,(R (R Z2487 u108 108) u128 128),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3923,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z995 u28 28),Z1614,(R u120 Z2780 120)⟩,⟨⟨Z467,Z4004,Z467,Z467⟩,(R u7 Z1148 7),(R u101 Z1939 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z651 u69 69),Z4090,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1336 u122 122),Z2332,(R u60 Z3271 60)⟩,⟨(R u65 Z847 65),Z1515,(R Z2567 u58 58),Z3663⟩⟩,⟨⟨⟨Z288,Z3945,Z288,Z288⟩,Z1018,(R u37 (R u1 Z1672 1) 37),Z2804⟩,⟨⟨Z487,Z4024,Z487,Z487⟩,Z1193,(R Z2086 u42 42),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z703,Z4116,Z703,Z703⟩,Z1378,(R u106 Z2373 106),Z3335⟩,⟨Z884,Z1541,Z2626,Z3783⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3965 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1067,Z1787,(R u120 Z2891 120)⟩,⟨⟨Z546,Z4045,Z546,Z546⟩,(R u120 Z1224 120),(R u44 Z2177 44),Z3155⟩,⟨⟨(R u71 Z749 71),Z4147,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1431,Z2420,Z3509⟩,⟨Z910,Z1560,(R u60 Z2661 60),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3902,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,Z1590,(R u101 Z2740 101)⟩,⟨⟨(R u1 Z389 1),Z3988,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1124,(R u101 Z1901 101),(R u121 Z2937 121)⟩,⟨⟨Z599,Z4072,Z599,Z599⟩,(R u121 Z1279 121),(R u37 Z2294 37),Z3253⟩,⟨Z801,Z1497,(R u121 Z2516 121),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3927,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R Z1632 u28 28),Z2786⟩,⟨⟨(R u106 Z473 106),Z4009,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u71 Z1163 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3012 57)⟩,⟨⟨Z683,Z4099,Z683,Z683⟩,(R Z1340 u122 122),Z2358,Z3280⟩,⟨(R u65 Z856 65),Z1529,Z2586,Z3699⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3949,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1022,(R u101 (R u65 Z1698 65) 101),(R u120 Z2833 120)⟩,⟨⟨Z515,Z4032,Z515,Z515⟩,(R Z1206 u56 56),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z713 7),Z4120,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1388,Z2382,Z3384⟩,⟨Z895,Z1545,Z2642,Z3789⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3969 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1074 u69 69),Z1822,(R u120 Z2904 120)⟩,⟨⟨(R u44 Z559 44),Z4052,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u120 Z1228 120),(R Z2219 u108 108),(R Z3181 u58 58)⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,(R Z1442 u124 124),Z2434,Z3524⟩,⟨Z914,Z1565,(R u120 Z2674 120),Z3874⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
