import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2397741 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1966147) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503646887) (lf 9076770979996205891734) (lf 8523604031)) (node (lf 1302663) (lf 1098979476296319140) (lf 15101305037) (lf 3244349)) (node (lf 47832447049751) (lf 12752191648) (lf 108203214782563847118798886) (lf 3416479)) (node (lf 10671579287) (lf 12249052440094493409292) (lf 974899) (lf 139648446742556))) (node (node (node (lf 78582687194285503361908741) (lf 15034081376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102815948431523) (lf 5973385289) (lf 3293443)) (node (lf 14027071633) (lf 1515703) (lf 140202833862871) (lf 3473749)) (node (lf 101715094462613) (lf 55531042021381) (lf 15638257893) (lf 1597575)) (node (lf 10805813401) (lf 1827023) (lf 2056419) (lf 100067638165556))) (node (node (node (lf 1237127) (lf 125358687682646) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 1008925627771322520) (lf 3293455)) (node (lf 46732801122323) (lf 1126004372998013082) (lf 1013431976714698912) (lf 3490145)) (node (lf 87421711769747) (lf 7896134315035445444742) (lf 16175161517) (lf 85772107743256)) (node (lf 15235063971) (lf 6107603027) (lf 974935) (lf 13087719478))) (node (node (lf 24740957888517) (lf 12148170899) (lf 1810525) (lf 3309861)) (node (lf 86321931657349) (lf 17114325179) (lf 57731139264581) (lf 3211631)) (node (lf 86322065875085) (lf 8560262142083443769480) (lf 132507192090855) (lf 139648178307096)) (node (lf 11611185285) (lf 134704738771093) (lf 8523833451) (lf 117660227125306)))) (node (node (node (node (lf 1597573) (lf 13422420040) (lf 1597573) (lf 1597573)) (lf 15637880999) (lf 53332287348821) (lf 1148555360443678942)) (node (lf 1695919) (lf 1499191) (lf 14832803997) (lf 3211591)) (node (lf 118209782161559) (lf 680003) (lf 9076870068535266394310) (lf 3342721)) (node (lf 14966579351) (lf 14027432077) (lf 811059) (lf 11543273516))) (node (node (node (lf 10000375941) (lf 15436734566) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 6510288921) (lf 3416479)) (node (lf 10134659219) (lf 12416622745) (lf 140202699612319) (lf 3408215)) (node (lf 6789122479188201341064) (lf 117111478853765) (lf 16175145189) (lf 14227767303)) (node (lf 15100813469) (lf 53331750363153) (lf 1859763) (lf 109963242962996))) (node (node (node (lf 40133852209157) (lf 125359358771296) (lf 40133852209157) (lf 40133852209157)) (lf 1466419) (lf 6376087579) (lf 3293463)) (node (lf 46730922074117) (lf 33539064438813) (lf 6913040483) (lf 3391845)) (node (lf 120407060603027) (lf 40136939708425) (lf 16175112397) (lf 102264782405656)) (node (lf 1351717) (lf 14430150867) (lf 7986798647) (lf 116560447045686))) (node (node (lf 112710479126669) (lf 12550824099) (lf 53332555767837) (lf 3457325)) (node (lf 99516339626117) (lf 17114325167) (lf 13134550210374361710628) (lf 3359091)) (node (lf 8117288054694580748428) (lf 876623) (lf 140203907735727) (lf 102265050841116)) (node (lf 125906229436549) (lf 9002984002601856041108) (lf 8255135803) (lf 16107651130)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (lf 127554490237064) (lf 6510288983) (lf 1148553160883421374)) (node (lf 2214731785) (lf 7010591510958326464662) (lf 69825498701915) (lf 3490121)) (node (lf 7896026205551422750854) (lf 1728707) (lf 9076870068535266164902) (lf 10470088732)) (node (lf 18143888220177) (lf 1810637) (lf 2056437) (lf 13892943916))) (node (node (node (lf 13221666949) (lf 17047347326) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 119311441764505) (lf 3178761)) (node (lf 10403111059) (lf 67624059232283) (lf 9371950412022486253726) (lf 3359067)) (node (lf 7969822190145161560200) (lf 7822338331541218279556) (lf 7181459499) (lf 15301640199)) (node (lf 15100813457) (lf 123709085556881) (lf 2007253) (lf 117659824472116))) (node (node (node (lf 13490004101) (lf 126459138850916) (lf 13490004101) (lf 13490004101)) (lf 3959873587) (lf 14832853203) (lf 3522841)) (node (lf 46732801187861) (lf 34638576148527) (lf 106993846205060452603936802) (lf 3539301)) (node (lf 981871590655615122) (lf 99135754527527676485877768) (lf 16174915757) (lf 10201194520)) (node (lf 55528894341157) (lf 14430134419) (lf 17114783927) (lf 126456051843126))) (node (node (lf 918828892453707908) (lf 33538661720085) (lf 15101305051) (lf 3473717)) (node (lf 6641530511650192507012) (lf 140200551866543) (lf 9003056068993060733092) (lf 3375481)) (node (lf 990879889489035404) (lf 1925325) (lf 8855513644349823500462) (lf 10469629980)) (node (lf 56628540137507) (lf 52232641470487) (lf 2056379) (lf 1695939)))) (node (node (node (node (lf 2483101701) (lf 139651399532616) (lf 2483101701) (lf 2483101701)) (lf 32438747504683) (lf 5973401625) (lf 3195139)) (node (lf 10805715085) (lf 9076653869361651826838) (lf 105785658223678075989245982) (lf 3342667)) (node (lf 10330573011789929414664) (lf 55531042054213) (lf 57731273498697) (lf 12080701492)) (node (lf 123705863954589) (lf 778319) (lf 2056439) (lf 125355869110316))) (node (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 7449468967) (lf 123709622493337) (lf 3162383)) (node (lf 29138736029715) (lf 94905178124557991190806554) (lf 123710025179297) (lf 3277151)) (node (lf 50031738724379) (lf 56630687899719) (lf 1925291) (lf 1966087)) (node (lf 87650737709102135901454371) (lf 132506252353681) (lf 16443416757) (lf 16107601972))) (node (node (node (lf 13490135177) (lf 139653412798566) (lf 13490135177) (lf 13490135177)) (lf 3959840787) (lf 16846151899) (lf 3490077)) (node (lf 117108257235091) (lf 69823216672799) (lf 15772475619) (lf 3457383)) (node (lf 51131384569883) (lf 8560262142083443769540) (lf 1080992568731861164) (lf 123155503644696)) (node (lf 12148056227) (lf 12544200349672429731860) (lf 1144050110474928310) (lf 109963645616186))) (node (node (lf 9961593105864873607174) (lf 11363464594523139899412) (lf 14832853149) (lf 3408183)) (node (lf 1237015) (lf 12819308705) (lf 61029942616103) (lf 3506553)) (node (lf 4228112407) (lf 1925315) (lf 16175194321) (lf 123155772080156)) (node (lf 12282290339) (lf 103367511432038939215052822) (lf 16846250171) (lf 15033983072))))) (node (node (node (node (node (lf 1106053) (lf 1966275) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 9076798002144061472918) (lf 69826438225983)) (node (lf 1433735) (lf 1098979476296319124) (lf 15101304989) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 1507488) (lf 108203214755541699262988326) (lf 3359103)) (node (lf 12819095707) (lf 14027432133) (lf 1007715) (lf 98967589650476))) (node (node (node (lf 10000343173) (lf 15301640271) (lf 10000343173) (lf 10000343173)) (lf 129205167055019) (lf 48933972287513) (lf 3318163)) (node (lf 936836693155217544) (lf 12416639129) (lf 123710025162911) (lf 3490133)) (node (lf 88520954912905) (lf 97926681079912863791333380) (lf 132506789404873) (lf 13422878792)) (node (lf 123705863938201) (lf 1958095) (lf 2056403) (lf 102266661453876))) (node (node (node (lf 1368199) (lf 126458199326806) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 1794139) (lf 3326223)) (node (lf 15944596496389) (lf 1126002723126591642) (lf 1013431976446263456) (lf 3514795)) (node (lf 102815008792731) (lf 8486430125394151096454) (lf 1925349) (lf 94568200896536)) (node (lf 11476983971) (lf 5704933395) (lf 974903) (lf 109963377180726))) (node (node (lf 42334217805837) (lf 12550856883) (lf 53332555817045) (lf 3211559)) (node (lf 99516339658901) (lf 12819292335) (lf 55531981545509) (lf 3285391)) (node (lf 121506572230805) (lf 8560262142083443753096) (lf 140203907735787) (lf 94568469331996)) (node (lf 12148056197) (lf 9003002018649834406084) (lf 8523833435) (lf 123157785346106)))) (node (node (node (node (lf 1204359) (lf 13893173320) (lf 1204359) (lf 1204359)) (lf 15637880969) (lf 48934106603593) (lf 1148555360443678910)) (node (lf 927837191354318982) (lf 11437512784544503578662) (lf 14832738461) (lf 3227975)) (node (lf 118209782145171) (lf 811075) (lf 9076870068535266394278) (lf 10200743943)) (node (lf 14966841503) (lf 14832738501) (lf 679987) (lf 13087637548))) (node (node (node (lf 11074117765) (lf 1966159) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 5973286937) (lf 3514795)) (node (lf 10403094675) (lf 12416622745) (lf 140202699579551) (lf 3473751)) (node (lf 7969714099905612644488) (lf 125907571875973) (lf 15638241481) (lf 14228185172)) (node (lf 10805780625) (lf 123709085556937) (lf 1728691) (lf 12080242740))) (node (node (node (lf 9740205138888510980100) (lf 126458870415456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3691421747) (lf 6107586587) (lf 3375385)) (node (lf 46732801155093) (lf 33538661785629) (lf 7181475939) (lf 3424613)) (node (lf 120409073885339) (lf 57729259986953) (lf 16175112365) (lf 10201096216)) (node (lf 55528357404707) (lf 14698586323) (lf 7986667575) (lf 117659958689846))) (node (node (lf 95118293049477) (lf 12550824083) (lf 51132995575837) (lf 3522861)) (node (lf 117108525670533) (lf 17114325151) (lf 1603336999258325028) (lf 3391859)) (node (lf 990879889489084564) (lf 12175328519692063703106) (lf 140203773485287) (lf 10469531676)) (node (lf 8412526040113556504708) (lf 9003002017000365523092) (lf 2089211) (lf 139650460008506)))) (node (node (node (node (lf 1597603) (lf 125357748158536) (lf 1597603) (lf 1597603)) (lf 1044936279761125512) (lf 53332287348761) (lf 1040481)) (node (lf 3288473609) (lf 9076653869361651925158) (lf 53332690034719) (lf 3195211)) (node (lf 1253401) (lf 1859779) (lf 9076870067985174806694) (lf 11543085063)) (node (lf 53328528777241) (lf 1679501) (lf 2007267) (lf 116559775957036))) (node (node (node (lf 13221798021) (lf 117661971955796) (lf 13221798021) (lf 13221798021)) (lf 95119165653132) (lf 123709622509769) (lf 3211529)) (node (lf 12013723795) (lf 94905178124558541550665770) (lf 1843297) (lf 3277149)) (node (lf 1269787) (lf 8412634141899923931268) (lf 13355992209000575549482) (lf 15301927012)) (node (lf 8264866511433774596240) (lf 132506252353737) (lf 2007221) (lf 123157382692916))) (node (node (node (lf 10268844169) (lf 16107995236) (lf 10268844169) (lf 10268844169)) (lf 3691405347) (lf 16846135515) (lf 3195163)) (node (lf 46732801122309) (lf 34638576148511) (lf 15504023779) (lf 3359079)) (node (lf 981886983952621714) (lf 99135754527527676485861384) (lf 1876173) (lf 13892780056)) (node (lf 55528357404677) (lf 1744981) (lf 16577781975) (lf 16107618358))) (node (node (lf 647185) (lf 1387141674136125476) (lf 123709890977949) (lf 3506485)) (node (lf 7822122132367603810436) (lf 140200551833775) (lf 1892455) (lf 3408249)) (node (lf 2214846491) (lf 1794255) (lf 9372026984762365821102) (lf 13892812828)) (node (lf 56628540203047) (lf 103367511432038939215151174) (lf 17114816747) (lf 14227767363)))) (node (node (node (node (lf 4630585349) (lf 14227767375) (lf 4630585349) (lf 4630585349)) (lf 32438613270563) (lf 53332287332425) (lf 3227907)) (node (lf 14026940557) (lf 9076653868811560468630) (lf 123710025195735) (lf 3440973)) (node (lf 10330573015638421454856) (lf 55530236715013) (lf 7047274569) (lf 12214255623)) (node (lf 10805829785) (lf 909391) (lf 2023651) (lf 126455380754476))) (node (node (node (lf 319495) (lf 16107864148) (lf 319495) (lf 319495)) (lf 7449600047) (lf 119311307448473) (lf 3211535)) (node (lf 46730922074131) (lf 855786745484361882) (lf 123709622460577) (lf 3293535)) (node (lf 10404368998033204142098) (lf 98530627489893313900199942) (lf 16040943787) (lf 1966215)) (node (lf 11208532131) (lf 8855378520966094717072) (lf 2023543) (lf 139650057355316))) (node (node (node (lf 7379382255801213173892) (lf 17047617662) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282405043) (lf 14967070875) (lf 3522845)) (node (lf 99516339626131) (lf 12819325111) (lf 15504007331) (lf 3506535)) (node (lf 85837127663781805736280084) (lf 7969930299079227113608) (lf 1957999) (lf 125354526933016)) (node (lf 15369281699) (lf 12544182333624451366932) (lf 860249) (lf 12482895930))) (node (node (lf 1187975) (lf 1387141674136010772) (lf 123709890928845) (lf 3506487)) (node (lf 30238247673875) (lf 1556664) (lf 57731273252903) (lf 3539321)) (node (lf 10805829783) (lf 1925339) (lf 16175145169) (lf 125354795368476)) (node (lf 15503515811) (lf 9076798002144061571270) (lf 16846119099) (lf 15301640259))))) (node (node (node (node (node (lf 1204357) (lf 17046683715) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 9076798001593970114710) (lf 115457101795695841518534718)) (node (lf 1433759) (lf 1098977826827436180) (lf 14832804045) (lf 3547567)) (node (lf 84023517546408279781031942) (lf 565315) (lf 131407143526567) (lf 3383707)) (node (lf 14966579355) (lf 14832771277) (lf 1007699) (lf 100067101294636))) (node (node (node (lf 11074084997) (lf 15302516836) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 5973385241) (lf 3326211)) (node (lf 1812127763) (lf 12416639129) (lf 140202833862815) (lf 3539285)) (node (lf 119307280490633) (lf 117111747322053) (lf 16175145191) (lf 1105999)) (node (lf 10805813393) (lf 1712209) (lf 2056371) (lf 12080144436))) (node (node (node (lf 1630343) (lf 16107880534) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 6376104027) (lf 3358995)) (node (lf 29139004497941) (lf 33539064504365) (lf 1013430876934635680) (lf 3228003)) (node (lf 120407194837147) (lf 8486466157489704943750) (lf 1925293) (lf 98966247473176)) (node (lf 12013854883) (lf 6107619411) (lf 8523800631) (lf 12214460470))) (node (node (lf 9887797121270329483268) (lf 12282388643) (lf 51133398294557) (lf 3227943)) (node (lf 117108525703317) (lf 12819292319) (lf 1603338648727339076) (lf 3309935)) (node (lf 121506840682645) (lf 647245) (lf 140203907735783) (lf 98966515908636)) (node (lf 15369412773) (lf 8117540287063797563540) (lf 8523833403) (lf 125356808634426)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 101166211170440) (lf 5973401685) (lf 1148555360443547838)) (node (lf 1187857) (lf 11437512784544503578646) (lf 8265136760400524181660) (lf 3408201)) (node (lf 6715326495144419672198) (lf 1614019) (lf 8781695141208057757862) (lf 10201653272)) (node (lf 1318945) (lf 1679557) (lf 13651140118577370775602) (lf 109962706092076))) (node (node (node (lf 13221601413) (lf 1966287) (lf 13221601413) (lf 13221601413)) (lf 11068316686594672508940) (lf 123709622509781) (lf 3522821)) (node (lf 12013707411) (lf 1515673) (lf 8265145767599913156766) (lf 3490135)) (node (lf 7969822186296669536392) (lf 125908377247941) (lf 16175145161) (lf 14362402902)) (node (lf 123705863905425) (lf 132505178579145) (lf 9224480056518695862450) (lf 13893009460))) (node (node (node (lf 9731907717) (lf 16107962464) (lf 9731907717) (lf 9731907717)) (lf 3959857203) (lf 104576584825608357357961242) (lf 3408153)) (node (lf 29139004465157) (lf 1423171021246398492) (lf 6778806307) (lf 3457381)) (node (lf 120409073868947) (lf 57729259970569) (lf 1974477) (lf 13087473688)) (node (lf 55528894275619) (lf 14295916691) (lf 17114783975) (lf 123157516910646))) (node (node (lf 112711552966797) (lf 6863008549520194945170) (lf 12839366271999406604316) (lf 3375413)) (node (lf 117110136348821) (lf 105015911309487) (lf 1603338648727093284) (lf 3539315)) (node (lf 990879889489084556) (lf 1695949) (lf 140203773485231) (lf 13087506460)) (node (lf 1368103) (lf 9003002018649834291348) (lf 2056427) (lf 13423370312)))) (node (node (node (node (lf 873787397950718084) (lf 126457259802696) (lf 873787397950718084) (lf 873787397950718084)) (lf 127555698213000) (lf 5973401673) (lf 25770836064)) (node (lf 5435957257) (lf 9076653869361651925142) (lf 69825498701855) (lf 3244363)) (node (lf 13745439023113) (lf 1613893) (lf 1908841) (lf 11543830572)) (node (lf 10625756950164884652048) (lf 663631) (lf 2007251) (lf 117659287601196))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (lf 3154468903) (lf 119311441666201) (lf 3227913)) (node (lf 12013756563) (lf 94905178124558541550665754) (lf 53332690051105) (lf 3211615)) (node (lf 32437673631771) (lf 8412670172895966150788) (lf 1958123) (lf 15435874311)) (node (lf 2617548835) (lf 123709085524113) (lf 16443547861) (lf 125356405981236))) (node (node (node (lf 110511187435657) (lf 139653278580836) (lf 110511187435657) (lf 110511187435657)) (lf 3691405331) (lf 14832853147) (lf 3244315)) (node (lf 86321931657363) (lf 69823216705591) (lf 15772459235) (lf 3408231)) (node (lf 1286173) (lf 128107668906183) (lf 1876141) (lf 116558433779736)) (node (lf 55528894275589) (lf 51132995625029) (lf 16577781943) (lf 139650191573046))) (node (node (lf 647199) (lf 1387141674136125460) (lf 14832853205) (lf 3522869)) (node (lf 7822230218758660702340) (lf 140200551833759) (lf 57731273482311) (lf 3449251)) (node (lf 4228128799) (lf 1925327) (lf 9372022478413690945710) (lf 116558702215196)) (node (lf 10847144907794593103878) (lf 103367511432038939215151126) (lf 17114816731) (lf 14228676692)))) (node (node (node (node (lf 2483200005) (lf 14228774996) (lf 2483200005) (lf 2483200005)) (lf 58827831877675) (lf 6510288981) (lf 3252619)) (node (lf 10805715081) (lf 12416639157) (lf 140202833862875) (lf 3375445)) (node (lf 10330573015638421438472) (lf 55531042086981) (lf 7047258185) (lf 12214919222)) (node (lf 15100813471) (lf 1712335) (lf 2023635) (lf 16107536428))) (node (node (node (lf 581639) (lf 139652204838996) (lf 581639) (lf 581639)) (lf 11745452199) (lf 123709622395033) (lf 3244303)) (node (lf 29139004465171) (lf 1126004372998078634) (lf 1013431976714764496) (lf 3318163)) (node (lf 10404369013426501156891) (lf 98531217785703672605851654) (lf 16175161573) (lf 17046683655)) (node (lf 11476967587) (lf 1728595) (lf 1040503) (lf 102266795671606))) (node (node (lf 1155085) (lf 12550840499) (lf 16846119067) (lf 3178785)) (node (lf 117108525670547) (lf 12819325103) (lf 8634112179769926238370) (lf 3359083)) (node (lf 85837127663781805736230924) (lf 8560226109437932765320) (lf 13503516619794991923246) (lf 126454038577176)) (node (lf 125906229436579) (lf 12544200349672429617172) (lf 206716105719896) (lf 13893058618))) (node (node (lf 1302673) (lf 99517816152213) (lf 15101305045) (lf 3522871)) (node (lf 30238650343447) (lf 12752191648) (lf 56631493189671) (lf 3187075)) (node (lf 12819112095) (lf 1053962173398220994) (lf 132507124957392) (lf 126454307012636)) (node (lf 12282355879) (lf 8191327264458147414166) (lf 16779215068) (lf 15302418532))))) (node (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (lf 15637733541) (lf 1777753) (lf 140204310388927)) (node (lf 1695903) (lf 1098979476296204436) (lf 121510330736797) (lf 3227973)) (node (lf 118207768879251) (lf 581699) (lf 131407143297191) (lf 3277185)) (node (lf 12819095703) (lf 1712333) (lf 811091) (lf 102266124582956))) (node (node (node (lf 13221568645) (lf 15435874383) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430763) (lf 6510288969) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 1515701) (lf 140202699612375) (lf 3359063)) (node (lf 119309428007061) (lf 125908377215173) (lf 15638257865) (lf 1695879)) (node (lf 123705863938193) (lf 53331750395977) (lf 1859795) (lf 13087703092))) (node (node (node (lf 1122313) (lf 139652339056726) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 8255168603) (lf 3162391)) (node (lf 46731190542357) (lf 33539064504349) (lf 1859683) (lf 3375461)) (node (lf 102814874558611) (lf 1646665) (lf 1974501) (lf 100065759117336)) (node (lf 15235113123) (lf 5839151123) (lf 7986798679) (lf 13893025846))) (node (node (lf 95118293082253) (lf 12282388627) (lf 53332555767885) (lf 3309863)) (node (lf 99516071190661) (lf 17114325175) (lf 1603338648727339044) (lf 3482023)) (node (lf 720662262378037388) (lf 745551) (lf 132507192058031) (lf 100066027552796)) (node (lf 15369281669) (lf 9003002018649834406036) (lf 8255266875) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 117661166649416) (lf 1335443) (lf 1335443)) (lf 127555698213028) (lf 48934106603545) (lf 1148555359906676926)) (node (lf 1140957193) (lf 11437512780695877238806) (lf 1826911) (lf 3457353)) (node (lf 7895918115861830975622) (lf 1630403) (lf 9076843046387410583718) (lf 10469212167)) (node (lf 18144022470681) (lf 13758931085) (lf 2023669) (lf 11543371820))) (node (node (node (lf 11074183301) (lf 17046683727) (lf 11074183301) (lf 11074183301)) (lf 11068316684945203691532) (lf 119311441764553) (lf 3547567)) (node (lf 14161191059) (lf 1531963) (lf 9371954918371161129118) (lf 3539287)) (node (lf 7969822190145161576584) (lf 125908377182341) (lf 1925227) (lf 15033491552)) (node (lf 15100813465) (lf 132506252353741) (lf 2007269) (lf 116560312827956))) (node (node (node (lf 10268778629) (lf 139653010145376) (lf 10268778629) (lf 10268778629)) (lf 3557187603) (lf 14967087323) (lf 3490073)) (node (lf 46731190509573) (lf 1564735) (lf 6913024035) (lf 3506533)) (node (lf 837756402579759250) (lf 99135754527527676485877828) (lf 1974445) (lf 109961363914776)) (node (lf 29140078338053) (lf 14698602707) (lf 17114783959) (lf 125356540198966))) (node (node (lf 918828891648401540) (lf 1482805) (lf 123709890978005) (lf 3391797)) (node (lf 117110136283269) (lf 140200551866551) (lf 15369543845) (lf 3252619)) (node (lf 990878240020267148) (lf 1794253) (lf 140203773452463) (lf 109961632350236)) (node (lf 30239724199971) (lf 1761367) (lf 2056411) (lf 1597519)))) (node (node (node (node (lf 1089541) (lf 16107765832) (lf 1089541) (lf 1089541)) (lf 127555698196616) (lf 48934106505241) (lf 3162371)) (node (lf 9731940489) (lf 9076626847213796245654) (lf 105784551419033653416149022) (lf 3260747)) (node (lf 10330573015638421454868) (lf 55530505183301) (lf 7047274597) (lf 12080021511)) (node (lf 10805829789) (lf 647239) (lf 2007219) (lf 123156845821996))) (node (node (node (lf 73735) (lf 125358553464916) (lf 73735) (lf 73735)) (lf 4228243495) (lf 123709622493385) (lf 3244301)) (node (lf 1220629) (lf 94905178115550791936065562) (lf 106389051217826615441096736) (lf 3244383)) (node (lf 32437539397651) (lf 1630279) (lf 1925347) (lf 15436144742)) (node (lf 2886000675) (lf 132505178546321) (lf 16443547829) (lf 126455917625396))) (node (node (node (lf 13490069641) (lf 16108011622) (lf 13490069641) (lf 13490069641)) (lf 3959840803) (lf 14967070931) (lf 3326235)) (node (lf 99516071190675) (lf 69823216672815) (lf 15369789603) (lf 3424615)) (node (lf 15944730714125) (lf 128107668971721) (lf 1679533) (lf 117657945423896)) (node (lf 10773132750418740527108) (lf 12544200349672429731908) (lf 16577650871) (lf 13087752250))) (node (node (lf 647215) (lf 1387137825643986964) (lf 121510733455517) (lf 3359031)) (node (lf 7822230220957683957892) (lf 9371806279240076607646) (lf 57731273482279) (lf 3473785)) (node (lf 2080595991) (lf 1794243) (lf 16175194345) (lf 117658213859356)) (node (lf 11745419427) (lf 103367511405016791359471638) (lf 17114816699) (lf 14362894422)))) (node (node (node (node (lf 4630814725) (lf 14362001487) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 53332287332377) (lf 3285391)) (node (lf 14026940553) (lf 12416639157) (lf 123710025195679) (lf 3391829)) (node (lf 88520954929301) (lf 46734412128261) (lf 132506789404901) (lf 12483354682)) (node (lf 88521223381137) (lf 1695943) (lf 2023603) (lf 139649520484396))) (node (node (node (lf 1122439) (lf 123159664394326) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 977398781112287384) (lf 3260687)) (node (lf 46731190509587) (lf 1126004372998078618) (lf 1013431976714764448) (lf 3408225)) (node (lf 10404369013426501148690) (lf 127008023060679) (lf 1974507) (lf 17046757502)) (node (lf 12013838499) (lf 5839167571) (lf 974951) (lf 12214362166))) (node (node (lf 24740957921293) (lf 12148170915) (lf 9224371956933029675162) (lf 3359011)) (node (lf 117110136283283) (lf 12819325087) (lf 1876069) (lf 3441003)) (node (lf 88521223397525) (lf 8560262138234951729288) (lf 13503584176538449985582) (lf 16107372568)) (node (lf 12148121765) (lf 121510599237781) (lf 2056315) (lf 116560715481146))) (node (node (lf 1433745) (lf 828761849185206420) (lf 123709890928797) (lf 3359035)) (node (lf 47832447000599) (lf 1556640) (lf 108203214782563847118798918) (lf 3219847)) (node (lf 14966595743) (lf 6241755205) (lf 974931) (lf 16107405340)) (node (lf 15503581351) (lf 9076798002144061571222) (lf 2089087) (lf 15436636262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214c42ec51710ad 0x218619383e290bf 0x8521bcc3790029 0xbfa431c5250402) (w 0x66404548658352 0x17d41be4199834e 0x1c0433748678be6 0x22a435c6f310d3)) (q (w 0x1c04379486d85d6 0x21c6156830290df 0x189600086270c49 0x812439c3b90af9) (w 0x21d610a82170376 0x21de1dc81b10985 0x1a5243cc1ab0605 0x41b5861b0dde))) (q (q (w 0x11c4240837c90f7 0x21fe380869e90fb 0x220623a848506f9 0x1012441c24b04e9) (w 0x1b9c3664885879e 0x186a444c671110f 0x1876000861b8c3a 0x1e430c86ff0c75)) (q (w 0x70426e488b8002 0x19de38286768383 0x1b1c369c7050da5 0x223e15382fa911b) (w 0x2246237847b06f9 0x1832351c62b0d45 0x14c43a489385ce 0x21d615682eb0116)))) (q (q (q (w 0x19d42ee862f0df5 0x225e0d8808a912b 0x7441394899833a 0x227603380a29137) (w 0x189e03c86270c85 0xa12321c09d0605 0x1bf4318489f81da 0x228603c804b0c72)) (q (w 0x1632451c19b0601 0xb9c43a46e98dd2 0x3641e683e690eb 0x229e3518672914b) (w 0x19bc454c7010c99 0xfea455c1190cdf 0x18bc33a48ad8792 0x203e20c880e915f))) (q (q (w 0x22c60c080b10219 0x22ce26985210a15 0x19f2381c7050e05 0x1bd436b467d8c5e) (w 0x98406f82828daf 0x22de1e48400916b 0xf9a360c6c30d81 0x12242fe48b988fa)) (q (w 0x18ec37f86929177 0x54245ec07906d6 0x1bf432348bf830a 0x230620e83dc8c8f) (w 0x230e3eb871f0029 0x22a365c6f50d95 0x13a237ac72b103a 0x52462c4c90a2e))))) (q (q (q (q (w 0x21fc37947f58fea 0x2326156820c918f 0x4b2460c4691181 0x83206cc43b01b2) (w 0x1772096c1df054e 0x35c14148cb918e 0xa0a467c261119b 0x1bfc32948d18b66)) (q (w 0x234e19f850e8ca7 0xf6a46ac5cf07fd 0x236620688d7877e 0xcd246dc1af0255) (w 0x23761b0835f0706 0xf9a311c6230c91 0xb8430646498796 0x238612f828091bf))) (q (q (w 0xa02471c2e1057d 0x6ec0f548e583b2 0x2302473c217042a 0x1b22465c41d1196) (w 0x21bc36448e98e02 0x19a6373866890df 0x85232dc62f0cb5 0xb8c14848eb83fa)) (q (w 0xa662cf829891db 0x23b60fe88ed05c6 0x1b3636686e70d41 0xa2a477c2df0115) (w 0x13a2478c5c30496 0xc3c1af48f39112 0x174430548f5861a 0x92c13b48f785ce)))) (q (q (q (w 0x23ee457827691f3 0x13c20fbc1f70421 0x85a47ec5b5064e 0x166415f48ff83be) (w 0xcfc2e984009203 0x24162b2860a9207 0x22a483c5b30501 0x229c13c4909847e)) (q (w 0x243645383da9217 0x6ee10a81bb042d 0x1312436c2e910d9 0x68c487c3b3087a) (w 0x16c445d49118906 0x17b42f7837c9227 0xb0c0be8908922b 0xb744774909857e))) (q (q (w 0x245e2e7860c91df 0xb143c249198942 0x174414a491b8f7a 0x18ae3158658923b) (w 0x101232cc69306d5 0xa9c47f491f867e 0x2486121821491ff 0xa32491c1af0605)) (q (w 0x852492c5c505aa 0x22241394927848a 0x24a62f282b29113 0x108c13a858b07b5) (w 0xefc1fa492b8196 0x61422d84ae925b 0x240c2d3850e925f 0x90415e4931867e)))))) (q (q (q (q (q (w 0x24ce29a8573048e 0x139a49ac183029d 0x10943ba49378992 0x12f40d7847b0e82) (w 0x24e620383af0986 0x15a417588770115 0x24e443386090c1a 0x101c3b9876d0e22)) (q (w 0x21de2e784a10efe 0x117c49cc54d06f9 0x158c17089351102 0xffc304860d020e) (w 0xf242e787730eda 0xe341f141078bd6 0x22062d8888106fa 0x220249ac3b70115))) (q (q (w 0xf2408384a70a7e 0x10a43ba877f0e82 0x1db443b8779083a 0x24e2083c4070ee6) (w 0xb41ad48778a7e 0x28c2918071068a 0x1db438880550afa 0xab418048818ee6)) (q (w 0x220404582e91273 0x158c3b987110a82 0x6bc262847b1122 0x12943b9876d0766) (w 0x10643a084070efe 0x10343ba84150ede 0x41c3bb84110ef2 0x6bc26148818bba)))) (q (q (q (w 0x22043bf88918766 0x10543bc87410ede 0x41c3bb84110832 0x1dba083c5dd080e) (w 0x109421087411122 0x10ac3b74881880e 0x12f40d783b30e82 0x22043ba847d097e)) (q (w 0x126c43b4881880e 0x1db420a88778eee 0x21f2448c8810ee6 0x1db40d784c50a7e) (w 0x1dbc1d984070ee6 0x106443b48919122 0x1dfc44088910e82 0x41c3c086130ef2))) (q (q (w 0x41e3b9876d0bba 0xb9c43bc5eb1209 0x1e043be87670efe 0x16ec2de85bf0b86) (w 0xb9c3054107820e 0x1dec28e876e9103 0x22c2be8547076e 0x1dcc38882e905d6)) (q (w 0x151c3bd48918a2a 0x24ee3be8517120b 0x2246448860b0b9a 0x224644885651275) (w 0x224449dc6130f01 0x17ac49d4891820e 0x168430548919122 0x2246448877e9277))))) (q (q (q (q (w 0x225a49ec53f0efd 0x21f425e84c502fe 0x1dcc3b687110ace 0x14543bf83b30afa) (w 0x24f408388910ef2 0x24fe482877e912f 0x41c44b877d0a2e 0xd742838210912f)) (q (w 0x28c038802d0056 0x127c25c808b00ae 0x13024a0c7730e22 0x15341be89411132) (w 0x1df42a7857d0ace 0x21f428a87110a2e 0x24141d9876d0ee6 0x22443bc88970efe))) (q (q (w 0x182a43ec93d020e 0x15942be489185d6 0x24162a3877e912f 0x21f43b7851d127d) (w 0xcbc2784107820e 0x84a43ec5b503ce 0x974140493d83ce 0x24e60d58938927f)) (q (w 0x2ac4a0c45502a1 0xe4429c837c9287 0x98c16d82be928b 0x1a9e38286a6928f) (w 0x9ca4a4c0cb04f5 0x165c143494b90d6 0x109c2ee427f84fe 0x9c19842878b86)))) (q (q (q (w 0x79c10984f1071a 0xcac278433190fa 0x193e361864e8657 0x253611e81c30451) (w 0x187e1b5861f0d2d 0x216a0fcc1f90525 0x201c41889150a9a 0x146c2ee46978bd6)) (q (w 0x253e2df8421122b 0x21624a8c0cb07b5 0xc641ee49538b7e 0x235e18c88d692ab) (w 0x255e234841b12a9 0x12d408b495981a2 0x256e26484e4896b 0xdaa454c8a90d3d))) (q (q (w 0x170c3ea46958d2a 0x257e085829692bb 0x1bcc31486c909d9 0x79415382808c53) (w 0x177446383d88d93 0xa4a4b0c5c1077e 0x6140a949638402 0x252e4a585dc92cb)) (q (w 0x132427f496783a2 0x25ae337811c92d3 0x194231dc63b00f1 0xce4281462f8c5e) (w 0x3fc2e5828c8ca3 0x25be2c583d892db 0x222a4adc31912b5 0x1b224b8c0fd01f6))))))) (q (q (q (q (q (q (w 0x16141ec46c98b6e 0x25d602c835e92e7 0xf961f2859507d9 0x117a1f6c0cb0239) (w 0xb1c13a497788ea 0x92c1474979818a 0x474337827492f7 0x25fe20f80cb12fb)) (q (w 0x9fa34cc69906d5 0x229c1ec4981854e 0x48c02d498384ea 0x23b2091c09d0046) (w 0x11444a248ed8542 0x168c18885950bfa 0x17342b28508928b 0x18d63778634930b))) (q (q (w 0xa2a4c3c0fb0231 0x1bbc3434989859e 0x1bf430b80008d0f 0x262e02b82148c2f) (w 0x164c0ff85670a15 0x14ec112498d8b1e 0x17dc3eb8866931f 0x219e38f808a8faf)) (q (w 0xffa4c8c4d31309 0x15fc4c1499381f2 0xa8417d49958b02 0x24f24ccc2db132f) (w 0x684438493d80a2 0x26761df83f69337 0x267e1d1839d0af9 0x183e30885990c1d)))) (q (q (q (w 0xdf2308c1af10e1 0xbd404549a19006 0xb9c18042f585e6 0xc3418783589347) (w 0xb94171808a934b 0xe2c1c2835885cb 0xe2e2de8952870b 0x15f41c8853506f9)) (q (w 0x269e1df83d892a7 0xbfa4d4c0570145 0x148c44b49ab831a 0x26b617082fe912f) (w 0x254a19ac30d0669 0xedc44e4953934a 0x17042e187ca913b 0x114c22a82be934b))) (q (q (w 0x26c619b835c935f 0x1d624d9c1c90421 0x25724dac41d084a 0x69444e495d8b7a) (w 0xb042d282ba913b 0x159449d89848577 0x18fe371863e8583 0xff61fe859d0805)) (q (w 0xd6a201c56b0c15 0x1f417b420b8416 0x174c459435b80fe 0x18e437e865c8dc7) (w 0x108420e88108c73 0x18e631c80788cbb 0xaf237ec2e10c1d 0x14c09448b38b3e))))) (q (q (q (q (w 0x26de28e85dc9277 0x14d429c88b30c15 0xa8418148b38bf2 0x219e3ee88669373) (w 0x4a24ddc2a30605 0x104001803f01ee 0x169414940f78016 0x25be4b78274937b)) (q (w 0x1a1438086750d3e 0x183233ac6fb0de6 0x2112229c453089e 0x1bfc370469f877e) (w 0xdae1b5855d0d26 0x4ec000861b0ca9 0x186e2fc82bc8abb 0x1ba2110c2210579))) (q (q (w 0x162427346558e0a 0x19fe382867e8d27 0x1ba615a82730cda 0x24dfc04d0419) (w 0x18fc03c46198c32 0x25d619f89748c7f 0x27061df80ff07e9 0x270e2e9833f0a11)) (q (w 0x22c24e2c4c90a01 0xe8449748b18082 0x58e0b18942925f 0x263a091c03f0245) (w 0xc3c1a149438482 0x15d61d185748687 0xd121a0c30f0681 0xe842564345861e)))) (q (q (q (w 0x12c61d084b0895b 0x70226ec31309b9 0xe8c2b941c18626 0xcce18683328ae7) (w 0x812257c3a1095d 0xe8c2b842058086 0x436020810c8ae3 0x43a088c0410221)) (q (w 0xe741dd410f8082 0x16e01f805a8777 0x263245ac5b91169 0xe4081498d8a4a) (w 0x41601c81048207 0xcf219dc03d0675 0xdc025433d807a 0x125e1cc84968097))) (q (q (w 0xc8a24cc3990931 0xe6c2af4323860a 0x134618584d08abf 0x23aa0fac03b03e9) (w 0x94449248eb8542 0x24de28b8936924b 0x243a4bbc3cb12ed 0x14b44c5490f835e)) (q (w 0x228e15688a2931f 0xfb2498c5d31261 0x103c4e043ed884a 0x228601b88a09383) (w 0x24ca46ec8f511b9 0x10344b048f58746 0xdae1cd836a9267 0x25c2198c0090661)))))) (q (q (q (q (q (w 0x267c4a949618072 0x6310800092a7 0x1e2010c62d0041 0x190403c46218c7a) (w 0x29e32280a680f3 0xe020dcc65f0371 0x1ac422643818d36 0x134636284d0889b)) (q (w 0x14ca316c6dd0a65 0x1bac2c645338dbe 0x1636376858c8c7b 0x6e2053c705014d) (w 0x1c1422641b98e0a 0x18b6382862c889b 0x1b62320c6e70d1d 0x1b0c34846458dce))) (q (q (w 0x1a3e36186ac8cbf 0x19aa31ec7010c79 0x1a14010466b8d0a 0x186637f86188043) (w 0x1a2a32cc6ff0cb1 0x1bbc33246858dde 0x134637784d08ccb 0x2345c6bd0d75)) (q (w 0x1af403c40018d7a 0x195e341865680f3 0x52189c3130029 0xc4400a430d861a) (w 0xc3e18780148623 0x521bbc3770029 0x1fc400a46838fde 0x1a6e3f680148d23)))) (q (q (q (w 0x52356c78b0029 0x1ff400a46b1900e 0x1af63b680148d77 0x52361c7ff0029) (w 0x1e9c00a46c58fee 0x1b763e080148db3 0x5236fc74d0029 0x200c00a46e78ff2)) (q (w 0x46008837c802b 0xdf2004c00906f9 0x1c841be40138026 0xcee183833a86fb) (w 0xcea183c3070679 0xe5c183433b872e 0xcf63938690860f 0xd021a1c39f0685))) (q (q (w 0xe7c1a24341873e 0xc3e022830e868b 0xdf2341c7250d05 0x17bc4bb437d8e4e) (w 0x1a6e391869a8d23 0x1ac2356c7150d59 0x1ccc35d46b18e7e 0x1af638886bc8d77)) (q (w 0x1b12361c7370d85 0x1cac3fa46c58e5a 0x1b6638c86d88dd7 0x1b7a36ec71d0db9) (w 0x1cbc37346df8e1a 0x5639d80148dcf 0x21d2376c5cb1381 0xc341f546ef85d2))))) (q (q (q (q (w 0x1c0600886ea8dff 0x1442382c14d06ed 0xa32286c50d0b36 0x16ac1f547118496) (w 0x167c48047218b2e 0x1cae26586548e4f 0xaf23a6c5f711c5 0x98c177876d8bee)) (q (w 0x17ec38282be85df 0xe441c683ea8e0b 0x52c2fd89468f17 0x1f062da88608f4f) (w 0x1fb6135826906ed 0xff41ff85d30685 0x105421587568fdf 0x1fc4407874e8fe3))) (q (q (w 0x1d8421588188fe3 0x1fde2fd845e8feb 0x1c4413a88690cf1 0x10a436f47f98496) (w 0x106436247fd8dce 0x164415f47ff8dbe 0xf941f180ab1007 0x1422403c3cd04d6)) (q (w 0xa2a407c5cd0ad6 0x1a3c1fb45c58b8a 0x86444548618cf6 0xb3c247860c90eb) (w 0x1c02445c96d0dda 0x4435e47018026 0x4446148e38026 0x17bc2ab88c38026)))) (q (q (q (w 0x1b7a480c5fd0bda 0xa024b8c0130022 0x4c35649778392 0x155c00449c18022) (w 0x271e2fe85ed0bde 0xa0a4e4c0f91249 0x24024e5c26101b6 0x32c13a4901938e)) (q (w 0x24063ee8900938f 0x4c00880090db1 0x14fc2a685ef139b 0xf624e7c7ad0bfa) (w 0x4435d49d18786 0x270600489c093a7 0x27563c8879d0a9a 0x29e1e180fb014d))) (q (q (w 0x6e610d84cf0371 0x124624884951179 0xf6224ac0091185 0x140a25ac6ed096a) (w 0x1a8c25a44cf8992 0x19b433986a70c9e 0x12d607f83bf083e 0xc1e3108685060d)) (q (w 0x142428782450ae5 0x31c23483d88ae7 0x1a9c325441f883e 0x2400886dc8d0b) (w 0x15c2461c7c70026 0x3e408c49d78a6a 0x27363d689cc93b3 0x1a324edc6d109d1)))))))) (q (q (q (q (q (q (q (w 0xdc08c49dd91d2 0x2447140378072 0x238e1df841e8073 0x210a4d8c9b107e5) (w 0xada471c84b11c6 0x2438049df826e 0xf0423183d88e03 0x278605580f488c7)) (q (w 0xf620cac6390329 0xf6a222c3c1088a 0x125a31cc309060a 0x111422649e3888a) (w 0x4e61e0813908ca 0x11b2226c6190cc5 0xf6a236c61f0d66 0x16b21bfc3d906fe))) (q (q (w 0xc8a331c3110626 0x155442946b38d0e 0x96c14e828293cb 0x11b61bf846c93cf) (w 0x25c2222c44507b2 0x25c63a985ed0bde 0x27a612d829d0501 0x1e624f5c24d138d)) (q (w 0x13024f6c79d0a8e 0x170449649ef8766 0x27962a789e4925b 0x1534009800913a5) (w 0x26824e9c853104a 0x151c2a989a1905a 0x153c2ab89a093e3 0x274e4f889d293e7)))) (q (q (q (w 0x25c24fac5ed0bde 0x17bc2f687530012 0x1c0640e870092e3 0x1a624fbc2d30519) (w 0x16142f385e906fe 0x27ee14e830293f3 0x17f248fc5d3123d 0xf3c2d649fd8b66)) (q (w 0x2806173891893ff 0x208c3fd87311179 0xdc31c88bc9407 0x281e13086dc940b) (w 0x1de406d80e90dcd 0x2476173891c9413 0x1872505c42b1019 0x27da506c695099a))) (q (q (w 0x13924fbc25101fa 0x36c3754a0f8996 0x10cc2624a1181d2 0x20644238a138766) (w 0xb443104a15909e 0xd5c25f42d385a6 0x103c4d343578982 0x2866347867a942f)) (q (w 0xfa22b6c56d0c15 0xc9c27885930b4e 0x95430c4a1b8b6a 0x99c186425384a6) (w 0xebc2624a1d84ca 0xc419943af88f6 0xf8c510c3e7143f 0x28961d983629447))))) (q (q (q (q (w 0x9da513c17b0219 0xbc079490d921a 0x21a443f892a805f 0x24fe0ef893e9257) (w 0x1bb2514c1c30449 0xafa50cc96d1432 0x8820a3c26b028e 0x6c486422184d2)) (q (w 0x75413b490d8032 0x8f611e8a289457 0x140c30c86890675 0x28a62bf83bf0786) (w 0x1252516c1e51301 0x134c2874a2f890a 0x28ce34786da9463 0x28ba51ac193022d))) (q (q (w 0x45a517c7dd08ea 0x28ba1fac3f50d0a 0x12c2342c9010a8a 0x1b341eb4a2f82fe) (w 0x1fe251bc4e50d9b 0x1a8c33d4a398196 0x28f60d283029477 0x1e1a51fc2e90ae1)) (q (w 0x12d44e34a419202 0xf9a521c24b0196 0x161c27f4a4588ea 0x29261e483e2948f) (w 0x241a525c3bf07e5 0x2a40864a4d83be 0x293e20083fb0312 0x8a2528c31509c9)))) (q (q (q (w 0x78403582330a72 0x8a623083d883c3 0x9ea529c69304e5 0x21fc1eb496b92d6) (w 0x13944ee834e94ab 0x295e0e8878693bb 0xfda52cc4a70929 0x61c3064a5b8b16)) (q (w 0xff42d183d1021a 0x43252ec4a107f6 0x22ac4e34a5f8312 0x103c07f824b0196) (w 0x298612582729157 0x24dc531c86f0bb9 0x15a4296857c94cb 0x29a6153830294cf))) (q (q (w 0x22462b285cd1121 0x182228fc51f1321 0x26462278453147e 0x1a1251fc2e705f5) (w 0x153c3f446858b62 0x29b6309869694d7 0x223c44b83b710d9 0xb2c30987a30fd6)) (q (w 0x11c43f387690fc6 0x1f9424a851708f2 0x1f7438f85470a7e 0x1fa41c88a6b0f0e) (w 0x29c62d785fc94df 0x24d644b88911269 0xc0c0c582a105ed 0x1f8c44c89ef05fe)))))) (q (q (q (q (q (w 0x263449a87eb0c26 0x145c2f787e70bfa 0x14fc2a687e5092a 0x1c7c53787e90a8e) (w 0x151c3f44a6f8fba 0x1f62539c51d0fca 0x15f2537ca7314de 0x21b43054a738766)) (q (w 0x22a3ebc5cd0fae 0x13642854a75832e 0xa9c1074a778ac2 0x158426c89c294f3) (w 0x29d60d28a7494f7 0x21da53ec1cd0c39 0x19943104a7f8b9a 0xc54479827a8ccb))) (q (q (w 0x23ce1f383e3016e 0x182a540c5b108fa 0x139a2b7c56f05d2 0x1a143c34a8390de) (w 0xba449a46858596 0x21de2f585cd10ee 0x1ef43f586971401 0x17042e185bd0fc2)) (q (w 0x22bc34982769403 0x1a4e37988e90df6 0x1a4c0e88a6b0f0d 0x1a4e3088749018a) (w 0x131406884370fbd 0x125444c827b08e2 0x159c2a682cb03a2 0x153c53987870ac2)))) (q (q (q (w 0x1f643f387e90766 0x1a4c28a851d0a2e 0x1bec45787dd0e3e 0x1c401689b08d27) (w 0x15c33680a30d4e 0x1f7c045827b077e 0x10dc247849f018a 0x13144f787490fc2)) (q (w 0x744238890f1426 0x159c3c384951132 0x29cc2a7854d0a7e 0x1f9c3f48a6f0766) (w 0x147428b85db0fb2 0x5543ee871f0a2a 0x10543f049b19402 0x12fc1d9849b0fb2))) (q (q (w 0x1f62535c407098a 0x159c3a48a730856 0x11c45358899035e 0x14942a6853f092a) (w 0x15ba535c7dd0e3e 0x29ac3f4456f8b9a 0x2a02535ca010bba 0x1a141e4890114ae)) (q (w 0x1f7c3f085b108fa 0x177420384250832 0x1a1650086931362 0x132434286110e91) (w 0x1a4c4d88a6b0fce 0xe1c1db87d68d0b 0x2832349c8970aca 0x29641a047d78996))))) (q (q (q (q (w 0x2614304854d0a7e 0x14942e686930aca 0x1c7c26384c90fce 0xb2c4b344c78fba) (w 0x1e1c44bc5c30496 0x22042a7851d0f7a 0x173434985650fb2 0x1fac34b87dd0e3e)) (q (w 0x1a143f187e90c26 0x153c52b84e69103 0x131c2ee86f311d2 0x184c34b87e90fd6) (w 0x145c2df86850fc6 0x219a263c8810fce 0x228c2e7860b0ad2 0x14b434986ef1272))) (q (q (w 0x10443ec87490fc2 0x1fac26384270852 0x1f8c30986970fd2 0x131e3ee871f0d0a) (w 0x16042c48a830bb9 0xf6c2c384e48b13 0x1a4e2dc889e8d0b 0x21b2377c0d11265)) (q (w 0xc012802b0146 0xdf413686628e3f 0x252a3ecc0110012 0x1f623f0c24b0b86) (w 0x173c44247d98026 0xddc362830f0082 0x98415488cc9103 0x16dc0ee88e0910b)))) (q (q (q (w 0x17d42e789fe8b6f 0x21c04482f6913f 0x149c19f85109147 0x11f451145118ba6) (w 0x23361e4842d0b62 0xe2148c2990521 0x25643dd40398ee6 0xa6642a8819107a)) (q (w 0x79c0ed830f0a1d 0x99c4af477389a6 0x2406132830e91c3 0x1832013c0270669) (w 0x22e24acc49d0bea 0x60408748b9885a 0x257e02b82168303 0x259e1d183a10c11))) (q (q (w 0x26c617485690c15 0xbea4ffc5390449 0x10c10a4a0185b6 0xe3419a4a0d807e) (w 0x1aec06d877a9447 0x239612f88e494af 0x29660ec81e30d61 0xa4c10a805705c9)) (q (w 0x2c40c04a0d941a 0x60610082968163 0x21f407585a707d5 0x7e613281f894d7) (w 0x29be10780250429 0x16142818a3307ed 0xa4a2c1c5c70b06 0xa5a179c1fd05e6))))))) (q (q (q (q (q (q (w 0x22519c0410086 0x29ac26a848708ee 0xc4223bc87d065e 0x43a535c1d903c6) (w 0xba453a4a8184ce 0x14ca542c30305f6 0x3a452b4533843a 0xc6c43d4a578ef6)) (q (w 0xea41a94a87862e 0x1464264865086a7 0x18b610e862c8753 0x142a267c519099d) (w 0x255a0fdc4db03f6 0x8c10b4651818e 0x13602682169513 0x98c0fe82ed0525))) (q (q (w 0x1fc02d88ea85db 0xd0602283409517 0x7f45458025041d 0x1484518402591d6) (w 0xbec51e82e49463 0x3ac06e86d89517 0x8042938a0c951b 0x24f22cdc5a90b36)) (q (w 0x166c469493d8a56 0xffa2cdc2010a4e 0x166a1aac40506aa 0x98c149459b8baa) (w 0x175451848d385b6 0x291c1fb4a0d8402 0x892523c6a70da6 0x1c9c547c2c305ba)))) (q (q (q (w 0x17c454787049523 0x9ac007800506f6 0x6f4112414d829a 0x139a382c2dd0586) (w 0xeea549c4c90a32 0x443584a958706 0x28d254bc8310026 0xfa2209c0ff0826)) (q (w 0x1b344ad4327864e 0x16642c785fd08c2 0x113c2584a998632 0x2a7610f82bc9537) (w 0x16364b6867d0b19 0x2a5e4188009152d 0xd121a1c0450685 0x1f7424a4345808a))) (q (q (w 0x27063c889c0892b 0x27b2407c4d9101d 0x150c4f849e593ca 0x27ce2a289f2953f) (w 0x29ea508c0ed1421 0x175c4704a7b8a46 0x27564f989d491c3 0xbca496c40d1259)) (q (w 0x16c445c42f38ba2 0x256e28c895a9173 0x29a0a6c00b0299 0x95c0dc40a784aa) (w 0x95612689788373 0x92160c5cd0581 0x16d423b40258542 0x1dce290877288ef))))) (q (q (q (q (w 0x782198c93d0661 0xa8454541e1800e 0x166e150859a927b 0x12424bcc5c7148d) (w 0x17a409c44918732 0x2436069890c8273 0x2a1a4c8c37b1321 0x167c5484305860a)) (q (w 0x28a62c38a28948f 0x1432222c3990889 0x14321cfc39f0746 0x22e2543c043008a) (w 0x2ec05348b98792 0x26462fa8990814f 0x28a2523c599148d 0x18e422243098612))) (q (q (w 0x24ee156893a888b 0x260a514c14b0fed 0x11a406883bf0812 0xa5615182949517) (w 0x11e4548c53f1185 0x2a8e4fe8aa18a9a 0x17f42cb8a8f057d 0x14fc46184790296)) (q (w 0x1c2a785f10a9a 0x17bc23c89fc951f 0x14fc48d88c30f42 0x2a3c2a78aa58a9a) (w 0x186e29c861a954f 0x2aa615381e304fd 0x2aae2fd814b057d 0xaf2556c6130f99)))) (q (q (q (w 0x1b92111c2dd0446 0x97c50346e580f2 0x5ac0c182fe940f 0x9343744aaf9542) (w 0x2a8c3e787a103a2 0x2a9c2f2845d0a8e 0x23bc3ea87bd02a6 0x2abc17f82cf10da)) (q (w 0x1c743e3806f000a 0x5ac09981710f0a 0x2a840b883931542 0x1c7447782fe88bb) (w 0x52c0b646e98f8e 0x5b4014806e954f 0x19b433f82b50266 0x246c12681d104ee))) (q (q (w 0x230c2f78aa30f42 0x14fc2a3854d0f9e 0xb3c43687d50bca 0x2dc37487bd05fe) (w 0x2a8438e87c708ba 0x23ec37d41338f0a 0x5344cd80f488bb 0xbfc2ff835b151e)) (q (w 0x17f42d88aa30266 0x14fc2a688c30bde 0x108434246e99542 0x2a3e28e88fb8632) (w 0x24dc3e888770f86 0x19cc33886a3110e 0x1f544d6891b04f6 0x16c40e887c90dd2)))))) (q (q (q (q (q (w 0x17bc55185fd0f42 0x151c2a687cf1186 0x2a8438e87c70a7e 0xd6a374c0b70f0a) (w 0x14fc17f88c30296 0x5c4034816b0bfe 0x2abe0998aa10dd2 0x1f44558c887126d)) (q (w 0x9cc2b286711567 0x74448d824d0c12 0x1f3c22d87a10b1e 0x151c4618aa30bfa) (w 0x1e14550853f0d2e 0x1f544d687bd0faa 0x5c40b58069155e 0x4ce55081330dd2))) (q (q (w 0x4ca374c2cf05fd 0x153446141338a9e 0x2a8e0a5891b8a7e 0x26c2557c3870af9) (w 0x6a45564ab58bee 0x1c9c55a8aad8faa 0x1f1c0998a751546 0x26345594aa38e3a)) (q (w 0x17bc13985fd0ce2 0x15343e788c303a2 0x1e84126853f0a8e 0x2a8c17d82a70f7a) (w 0x4cc38e87c714ea 0x2a8c1158aa51542 0x2a842a787849543 0x2a844368aac9543)))) (q (q (q (w 0x1f1c09981a50e3a 0x120c34b85fc8267 0x2a8e16e82ba9543 0x1f4a3b6c2e10ed9) (w 0x2ec4e841338266 0x171616a85c493a3 0x5ac0b7809900dd 0x2ab61c885fc954b)) (q (w 0x121e192848707c5 0x244a559c24b12d9 0x21bc4624ab58be2 0x2ae60e484e6956f) (w 0xd0230bc6170c61 0x19bc08b4abb8942 0x5e60bc8116957b 0x2afe51e88ef05f5))) (q (q (w 0x2b0615385b311c9 0x2b0e0d484830981 0x267a1cfc525073d 0x29843e34ac58a52) (w 0xe40a882cb128e 0x20843688ac3115e 0x20c40e88613126e 0xe8c56086fd0f5a)) (q (w 0xdd41ce83a106da 0x3c2f88373010e 0x89411e839f1052 0x27cc4ea89d3044e) (w 0x20b41b9808906ea 0x89e55886708113 0xb6c06888f90f8d 0x165c2d882bd103a))))) (q (q (q (q (w 0x10844aa47c78be2 0x118423e881d01a2 0x2b0c01c87c70bfa 0x20c440586131042) (w 0x1a8c2be86fd0a5a 0x139c36886cf115e 0xe841b683a30a2e 0x13241b98375073a)) (q (w 0xa0a1b6c1d10be2 0xb0c4fe82a702c6 0xdb43d6825d0b66 0x2552043c0870be2) (w 0x1a8c3a9881d0856 0xcf43678885116a 0x7240f180b709ce 0x2b0415382810506))) (q (q (w 0xb1444484e686db 0x13241d0c24d03a2 0x96c4b388a28dfb 0x1eb4447836d0b3e) (w 0x13242fe84610dfa 0xcf21b6c80b0fba 0x228c0f182970152 0xa9c44782810506)) (q (w 0xe843d6433d9582 0x16942cc85eb067a 0xcf63ee84c906da 0xcf42d986fd0f59) (w 0x15f428a852d0fba 0xe7c414839d0746 0xe861138272867b 0xdd44e980870679)))) (q (q (q (w 0xe7c414808906e6 0x267a19ec791105a 0x16941b642098412 0xe821b6c5b30502) (w 0x1eb40e8824d058a 0x20a404387dd06da 0x1454292852d040e 0x824562857d104a)) (q (w 0x224416839d0746 0x27ca043c33d0f22 0x256a043c08706e6 0x173c52e408991d2) (w 0xc6431485dc8413 0xbc4f3433d8842 0x1712017c5b313d2 0x77c4c0436d84a2))) (q (q (w 0xdd6073827e86e7 0xfca1cec705057d 0x19840eb439f8672 0x3fc51c40018002) (w 0xe860f1837483af 0xd721d1c2cb1105 0x96c36445c5862a 0x198618c89508c53)) (q (w 0x122423a84850071 0x1c1621787c08dfb 0x83a3a9c4590b59 0xe3450f47738ee6) (w 0xf9a3c8c3e307ce 0x19823d6c3e30062 0x14843b94661914e 0x108c33089c68ee7))))))))) (q (q (q (q (q (q (q (q (w 0x5c422a81528847 0x21c0cc416782ce 0x22e043808a8333 0x2422330c08711dd) (w 0x21c44c47c7810e 0x202e04389448fbb 0xbd240ec08710d9 0x21c17242f5810e)) (q (w 0x4e043801285cb 0x22008c0870021 0x21c43b4009810e 0x20960438a749043) (w 0x24f2414c0871269 0x21c23b482d810e 0x1f6604387d888ef 0x2a1238fc0870e3d))) (q (q (w 0x21c2cd4831810e 0x21e0438abe8b37 0xfea382c3c90e09 0x113c304486d94be) (w 0x20d4241877490ef 0x226634b88ba9113 0x228e02080430521 0x22a0a1c1430959)) (q (w 0x4c34d48bb8ad2 0x242605480f091df 0x16c42f5847d0bf9 0x4c00486c2926b) (w 0x159447b493d8022 0x44009830c928b 0xcb44b3c37d12ab 0x2514422432d865e)))) (q (q (q (w 0x1b9a197c5c1134a 0x267e00880090026 0x1b1250fc4830bf9 0x1b1600480110026) (w 0xb9c47b89590ad6 0x16fc2dd89a51086 0x2d40a74a5d8b82 0xf3c44f845f016b)) (q (w 0x134c2b588c308e2 0xb9c17582e10fa2 0x297425089190c12 0x16ec2d78a1f0aa6) (w 0x822461c5c30b7e 0x4400a4209867e 0x2406133890094bb 0x297e2428475152d))) (q (q (w 0x121e1e4842f090d 0x216a530c4790bf9 0x190c02d4a758b7a 0x29d4292821514de) (w 0x166c15082010226 0x1704423838b12ba 0xcb427846438b7a 0x8044808a3094eb)) (q (w 0x214c28e88169463 0x2afe242899e950b 0x134c43e8a310b59 0x16941974ac38a42) (w 0x80417382a10526 0x2b1632185bb134a 0x8042878a6f1201 0xa8451f49018b52))))) (q (q (q (q (w 0x1f62564c643158f 0x14fc30482e1094e 0x14942b28a7f155e 0x2b242f585b10fa6) (w 0x2b14321826f0b76 0x17044214ac58b86 0x2b243e84acb8b7e 0x2b1656285bf0b86)) (q (w 0x1f4a566cac70fa1 0x1d9a567c5c314fe 0x1ef416381338266 0x190c5638acf05c2) (w 0x11a40994acf8b86 0x2b243e480cb132a 0x170c5628429159e 0x265456387cc932b))) (q (q (w 0x1b0a4cac5c30c86 0x2b32562c00b0006 0x190c2df85c3132a 0x5b40f089e08c87) (w 0xec404d855902e2 0x2a840cc85af0982 0x1364289409b8906 0x109450541998ad6)) (q (w 0x26562f586088763 0xb9c15089bd0c19 0x129454049bd8402 0xa844de82910526) (w 0x8224f0c20105ce 0x1f744d142098866 0x23843b94a0b85e6 0x1e02550c2a10402)))) (q (q (q (w 0x2b1e39f82c7105a 0x20642bf85810845 0x166c5638aa110aa 0x234c3f585c1108e) (w 0xa842dd838b0402 0x130a550c5bd12ba 0x218c537805b013e 0x943ee82a10402)) (q (w 0x2a5a563c59b0a4a 0x1f7456383af0936 0x216c2928a77004a 0x166c550883d085a) (w 0x25741c588470402 0x16f408985bb0e7e 0x2692550c5c10c86 0x1d9a4f0c5bb13c2))) (q (q (w 0x20743de809b058e 0x15bc2b5856505c2 0x9bc2f589951232 0x12844de89350e3a) (w 0x1f2421187ce8137 0x16042f589351186 0x26f410487c30afe 0x2a844f0809b0942)) (q (w 0x44c2de86430b86 0x2b14505409b8b76 0xa8430681f90b4a 0x2b2c3e884a105ce) (w 0x16fc2e18aa10136 0xcc204dc5bb0c86 0x240414b42098a42 0x4c2198c2a50402)))))) (q (q (q (q (q (w 0x183a02ac055033e 0x67e167855b091e 0x1aea101c2030a1d 0x108e00480110026) (w 0x18222bfc0110dbd 0x22a2c0c5f5094e 0x51a0cdc1ab0336 0x12ac04541478bee)) (q (w 0x100e2f984028957 0xa9615282010521 0x216c08485250661 0x26c3b0895d0b76) (w 0xcc62de85c1108e 0x190e2f985f50025 0x15fe00480130afd 0x230e3a389450ebd))) (q (q (w 0xa9249ac4850afd 0x82451842a58212 0x8262cb85a90402 0x230c19782e70549) (w 0xcc42f585c30136 0x2abc2c08a90854b 0x1832197c5650a4a 0x230e49c84ab8956)) (q (w 0xa944d2832f0fa5 0xa9619885c30b76 0x228c2d288ed1185 0x16ec17382a3052a) (w 0x26c3ae81090716 0x2b2c2df85c30fa2 0x3bc331409b854a 0x136c101410981be)))) (q (q (q (w 0xa561cb83068407 0x1f92070c0e10db1 0x3444d342a5898e 0x15344e6430788d2) (w 0xcc62458a96865f 0x25ba1c5c4690ddd 0x13a2476c86910fe 0x13a626483190d9a)) (q (w 0x1baa366c3110dfd 0x1b9a37fc1d903c6 0x13c249cc1d903c6 0x16d419349458b5e) (w 0x25761de83f2864f 0x24b41fc83391019 0x190632086f692df 0x2ada37bc1d104f5))) (q (q (w 0x1e324cac94f0632 0x23424d2c7990632 0x17c42fe49a784ba 0x27860688882937b) (w 0x1c02505c475157d 0x2ab423c8a318a7e 0x60c0a84a918bfa 0xdd2550c2bd0586)) (q (w 0x239446786eb0dfe 0x34c5154ab78556 0x28ac45383dc9457 0x7d255fc0d30642) (w 0x145c4b441b5836a 0x28865108a4892d3 0x29162d883cb1489 0x1ac2562c8cf0dcd))))) (q (q (q (q (w 0x23944678a5906ea 0x26d43aa42ab8556 0xc741ee43758852 0x2a9e23c8aa6958f) (w 0x4ee1e083c30275 0x842548c5f11521 0x8dc2804ac9808e 0x17f42f88a409597)) (q (w 0x2b3613086ac9483 0x2b3e0f181d90029 0xffa236c46d12e5 0x241a085c3d10216) (w 0x78c356490784ba 0x4fa568c1df03b2 0x258a09fc44b0786 0x10341ec444b8baa))) (q (q (w 0x78c35e4963877e 0x7740f4801495a7 0x35606a80e083bb 0x386296895f0115) (w 0x14b407081fd041d 0x12401089da81c3 0xd12010c06103a6 0x15d2024c35d0866)) (q (w 0x7f40f4c57d0a7e 0x7d60db81f492bf 0x17bc01c49db8566 0x244774ad58bda) (w 0x154c4e04ad78022 0x2b6e12589c695b3 0x235a26ec53709b9 0x102e2058883114e)))) (q (q (q (w 0x17842f1858508d9 0x14de07c899c88db 0x9d2129c2530519 0x306060824f849e) (w 0x80a2f1c25b140d 0x17340cc42038baa 0x100e2e684028333 0x282a2c0c5cf0b01)) (q (w 0x12cc1ba48a788fa 0x42e2eb810a86eb 0x1c4206ac0e301a9 0x6ac49d40e38136) (w 0x22662d888988e23 0xafa104c59f0411 0x17ac2fe48d78be2 0xea62e383a89277))) (q (q (w 0x28e214ac03d0529 0x172c0eb4a078136 0x25d621a897483af 0x2a42480c59f1201) (w 0x26c4a54a0b956a 0x1fe604d87f89297 0x42251cc1e71511 0x175456141098b72)) (q (w 0xc2e18587d69523 0x1e423ebc5c712dd 0x173c46147918b62 0x8618d80209187) (w 0x163218dc20112bd 0x17ac489458d8b96 0x25be293897492bf 0x2a42183c409060d))))))) (q (q (q (q (q (q (w 0x147419e44098b6a 0x13a628c84e8867b 0xc6a010c0c30041 0x146454c40c3840e) (w 0xc6e18f83dc840f 0x9442f289db06d9 0x199c3118102863f 0x16bc2d987b48207)) (q (w 0x2400986628c47 0x18d631a804a92eb 0x60614f85d50301 0xee01e803b0a05) (w 0xf628d85171025 0xc3214fc54d12e1 0x97c50849db8066 0x52508c27f0502))) (q (q (w 0x25b206fc0ef01be 0x3143fc4a5b94b6 0x19dc3538a5a9523 0x14e41614a5b81fe) (w 0x2e405281169533 0xf8c1928966814b 0x7c44b049678f5a 0x2b0e145828d03e6)) (q (w 0x2b7600580030dbd 0x9c619e82710d09 0x241a56fc47112a5 0x9ea570c76915a6) (w 0x2a62069c0d3039e 0x14fc01c41cf8bf2 0x95c10d89289533 0x2b8e24786ec84af)))) (q (q (q (w 0x22fa064c0c90635 0x129445d431b88b6 0x285a45dc60d0c16 0x190c52e48bf9152) (w 0x190e2f985f50012 0x103c52ec0ff1579 0x5e2572c0cb15b6 0x116c256417582ea)) (q (w 0x11a40ad4179830a 0x25d60088974830b 0x173c55684530919 0xf041ec49199232) (w 0x25d61be897495cf 0x14ee29d82410ae1 0x114c556853512e9 0x17f24bac60b0bfa))) (q (q (w 0x16244a549199232 0x177443788fa95d3 0x9344c1486f8a3a 0x2bb6568828095d7) (w 0x2bbe3db81d70fa1 0x1832359c6b30d6d 0x172c52d44a98952 0x274c29f88528b97)) (q (w 0x14fc4264a5b953e 0x123c50c499f933e 0x92c12687bc953f 0x2bc628a85dc8f7b) (w 0xd0a233c467158d 0x22ea1aac40506aa 0xdf217ac5d105ea 0x27410a48bb88e2))))) (q (q (q (q (w 0x256420189a0958f 0x22fe45f84128807 0x1712577caef1085 0x16cc3db45c5866e) (w 0x2bd622b84b095e7 0x2a3a57bc4590961 0x1774379887f11d2 0x24ac3794a8f8a3a)) (q (w 0x109428e83190bba 0x129c1ff492b8136 0x7c40004af9879e 0x275429f879c8003) (w 0x2640b54afb93e6 0x36c358409982de 0x75453e40db81d2 0x5be52e888281d3))) (q (q (w 0x1a4252ecabd1105 0x1fc0f04691894e 0x17f423a89f283c3 0xe6c372855e94fb) (w 0x96c14e82928dcb 0xce428d8502957b 0x169417945038b82 0x268c0d887dd05ea)) (q (w 0x794294821685eb 0xf341e58152842f 0x43e0bd810e95fb 0x2bfe36185170d75) (w 0x2c0628e842b1295 0x2922581c47d07c5 0xdec2ac4b05885a 0x10ac4db4b0786de)))) (q (q (q (w 0x2c2621485dc936f 0x104a585c8690de6 0x87c5514b0d818e 0xb141394aa3904a) (w 0x24d2139c24d03a2 0xb7454e493588ea 0x16b254ec5910b2e 0xedc2be45f98bf2)) (q (w 0xaf429d860a961f 0x2ac15f4b118bee 0x25e40cf83f89627 0x67e07f86a70b96) (w 0xcc10882450409 0xce2be8a23000e 0xcca511c0c50825 0x17b41f5878b0012))) (q (q (w 0x3c258ac5a30bde 0x38402c81eb001e 0x17f2473c52d11ce 0x11f434b8b178b62) (w 0xc3418883e29633 0xdf400980090022 0x2a4607f8a909637 0x25522b6c5f30ad9)) (q (w 0x289a2f9c329064a 0xd6208fc11f0152 0x50c306420b8416 0x165c2c7874d1556) (w 0x2a4a0a1c2e1137a 0x21d21d4c3a9111a 0xad44948135026e 0x6ac330474d8bca)))))) (q (q (q (q (q (w 0x112a43ac30305f6 0x1952446c5251202 0x255604d824d0bca 0x1e419c86670369) (w 0x8dc00c80911142 0x9dc08c811702ea 0x18bc559828f133a 0x1a9433b86a7115e)) (q (w 0x32c125809b0d3a 0xe3c19a401981fe 0x116c4b2402d805a 0x49c090840080f3) (w 0x2e605c824e8243 0x16fc28d8339033d 0x97c0ec869282eb 0x6d614a83f8833f))) (q (q (w 0x212a11bcaa302d9 0xd14524847b0c26 0x93e19283ad06b2 0x215a14ac66503e9) (w 0x14fc42b43358a9a 0x27ec17187dc871f 0x2164309884b05f6 0xeb614e8737147e)) (q (w 0x182a332c0ef04fd 0x22a4586469d8b9e 0x22a6259884311c6 0x221447283a10d85) (w 0x1b0e1378af30eba 0x24f2471c1a90605 0x25962408471071e 0x17bc2f683351279)))) (q (q (q (w 0x212c4b2833593fa 0x58c0e7839c92cb 0x9744d3890705be 0x227c309885882c7) (w 0x20e445482810382 0x7061d687d10efa 0xba440e8205131d 0x70412f861310b2)) (q (w 0x20e40638a8f102a 0x156423c84750efa 0x170c26f8737127a 0x259421483ad0fa2) (w 0x9bc5798aad0d86 0x29b41c782fb0456 0x215a0e0c33512ca 0x17b449e43358a9e))) (q (q (w 0xcd43cd438f8bde 0x14fc49e41c18382 0xeb6238893c866b 0x704361c54710a1) (w 0x1f7418041c190ae 0x3f40c78116913f 0x259609b80a69153 0x6ca513c69d1085)) (q (w 0x702536c07f010a 0x151c42b41c1854e 0x11e424583349547 0xf2421883e6866b) (w 0x2bce16387e68863 0xedc03f852d03d1 0x184c51f8858963b 0x7445804b1f8542))))) (q (q (q (q (w 0x6ac40e4b21849a 0x1cdc15682fb0606 0x2b1a591c61310b2 0x23c458481ed0a2a) (w 0x19b443486770de6 0xb3c40e80c51106 0x20c417d83030efa 0x7043db809b0e6e)) (q (w 0x184c42c8b1f0fa2 0x24f2592cb230eba 0x18342b184a70a9a 0x5bc42185cf0d3a) (w 0x1edc0d2877d018a 0x216458f87d10382 0x1d7421486130d2e 0x210a593c18d1646))) (q (q (w 0x6cc0b7817f122e 0x7043db8155018a 0x289a48bc18d0eba 0x209441c85691486) (w 0x2c9c48b877d1132 0x1edc259873705f2 0x216458f87d10382 0x1d7421486130d2e)) (q (w 0xa5248bcb251646 0x1e6c0e8822f0432 0x19a444e805d11e2 0x15c1db89a90cee) (w 0x2054336867101fa 0x20e449589c7140e 0x92c41387351132 0x1f9c16781c10f6e)))) (q (q (q (w 0xbfc40e808d05c2 0x1c202ec73710b2 0x26a438f854f0a9a 0x145440a8211076e) (w 0x23c458489b703da 0x21a402386770de6 0x64c12a897d0cda 0x1f9c02e877d018a)) (q (w 0xbfc16782e1103a 0x1b0c04d8737122e 0x1f440e087b70496 0x10a43098859163e) (w 0x12aa02ecb230eba 0x1e6a14ac5cf103a 0x1df416584ab8a9e 0x7043db88250cd3))) (q (q (w 0x24f238fc73700ba 0xaf41118241155e 0xcd44de42239556 0x88e2f882230b2e) (w 0x1f9c19ac2c50955 0x1c7c53682230957 0x12cc0e087b705f2 0x88e156852d00ba)) (q (w 0xb2c38fc47515f5 0x17c42d8877d0bfa 0x1cd60e087b7156a 0x23ea413c2ad10e9) (w 0x1d7439a88390196 0x1bcc474887f104e 0x1f44361851d050e 0x1edc39b8b1f00ba)))))))) (q (q (q (q (q (q (q (w 0x7043db84ab0382 0xcd43db44ab80ba 0x198219ac05d0382 0x88c17f89ad163a) (w 0x1f9c2558815010e 0x1743348737066a 0xe3a02ec1c10f6e 0xb143cd42238a9a)) (q (w 0x26f41c787e70aae 0xcd60e087b70bfa 0x1a021c7c5af1379 0x10d409844ab81d2) (w 0x19a60d082ad00b2 0x22ca02ec05d10ad 0x17ac44946c385c2 0xeb42fe47358ba2))) (q (q (w 0xb6c176889e875b 0x2b6c4f587d10fce 0x212c0e087b70e6e 0x7aa176c75d00ba) (w 0x23ac0fc80e100a2 0x2c742ba82e5010a 0x212c0e0873705ea 0x249a028c52d00ba)) (q (w 0x6343ee83ed008e 0x284c1678aee83f3 0x11c402881f90602 0x14fc339893d0c9e) (w 0xbb42a7857d0a9a 0x205442b83b30a5a 0x7043db87371256 0x21443ae805d1096)))) (q (q (q (w 0x1df416e8af280a3 0xbec18188e30fba 0x212c0e087b70e6e 0x14602882dd80ba) (w 0x212c2a285570759 0x91c0f442ed80ba 0x29cc0fc83010c0e 0x177428a885d0766)) (q (w 0x19cc434864f0de6 0xbb43cd81d11292 0x174425809b0e6e 0x1442cc858f084a) (w 0x214416e892b102a 0x2a8c0e087b70eba 0x11f44de40519072 0x17442585b103f3))) (q (q (w 0x2c6442542dd80a2 0x239c3e842ed80ba 0x24f453782d5148a 0x156c29a82450c0a) (w 0x93c25e8a73091e 0x205421b83b30a5a 0x26c42881d11602 0x1cdc3ee819d049a)) (q (w 0x1e6c2d8866d0e06 0xbb42f2847d0a9e 0x6a43be825510ae 0x1edc02e884b0606) (w 0x1f9c028875d0382 0x93e42b854705ba 0x93c2d8847d0669 0x146028805d1096))))) (q (q (q (q (w 0x284c2608ae31085 0x93e02e884b0766 0x11c01980491449 0x11c4127818d07da) (w 0x1f4429f854d127a 0x26dc40a82a10766 0xf4c028854710a2 0x19b4353805d1096)) (q (w 0x177428a86730c9e 0x109404d88690de6 0x215c0e087b70eba 0x21ec0ac80a68067) (w 0xf5431e85e108da 0xa843e8404990fe 0x153c3cd81d111f2 0x32c028885110ae))) (q (q (w 0xcc3ae81c10f6e 0x231c4db40339546 0x91c2ba405190de 0x17423e884a82b3) (w 0x17f20e0c0331072 0x20e40e085b10446 0xafa019c8570066 0x70600782690636)) (q (w 0xaf415d826b0635 0x182c30681c11286 0x248c42541c18bee 0xce01982ad00ba) (w 0x1c7202ec89513c1 0x184c37342238542 0xb7615088a2849f 0x20c43382db0e3a)))) (q (q (q (w 0xbb638e808100f6 0xc2f1829d1465 0x6bc39742f58e3a 0x1042038411025e) (w 0xb9c16e4335807e 0x16942fe42dd8d62 0x10c0208223052e 0xeb623e85b10e3a)) (q (w 0xeb4373861305b9 0x1c7400680030016 0x1ccc5478722875b 0xa8410a85290a5a) (w 0x10c01f80cb084a 0x3400580030dd6 0x1cec17a87190b7a 0x287a236c71d075a))) (q (q (w 0x6bc14b80f70b2e 0xbd4236870d0546 0xeb438e80430082 0xbd62a6837c81ef) (w 0x23dc173856312b2 0x34001800b0d62 0x3de38e873b01ee 0x17b41be854d0e75)) (q (w 0xc12780f70bde 0x1c7416e800d0016 0x3de00680030016 0xdf2127c48506f9) (w 0x145410a42dd88f2 0x21a437985dd075b 0x2c56e87ff04aa 0x16ec01f800d0006)))))) (q (q (q (q (q (w 0xbb402182230bae 0xeb2176c71d01ee 0x17721d6c043007e 0x1cb419a83ad0b76) (w 0xcd638e80f70bae 0x7243998a930e45 0x85410685290a5a 0x1754019873b007e)) (q (w 0xbb419a86f311d2 0x1c74021822301ee 0x1cbc29f88ba8447 0x1cec30989fd155a) (w 0x174439f85990b1e 0x88c38c871d01ee 0xc005800d0d7a 0xdf429f873a8447))) (q (q (w 0x163c2fe8aad08f2 0x3de11180f70b32 0x2dc111c2a7134d 0xfc296821085db) (w 0x173c20243358086 0x17c42e788de875b 0x1b40a5837c88db 0x2322036c17102d6)) (q (w 0x4a22ddc043007e 0x10438c80d50552 0x3560d0803f001a 0xef41df83ad0e59) (w 0xeea094c0450082 0xb1c4f043898712 0x1c3421c88da875b 0x10406880c50dea)))) (q (q (q (w 0x20c040807b007e 0xe4c0374083816e 0xeee03d800302e2 0xe2411883570421) (w 0x1ec021803f0a9e 0x1b403c84c102ce 0xeec0b580810016 0x206037817080db)) (q (w 0xc03683710a8a 0x244439d406d80f6 0x1ccc0e8833d0e46 0x1bac07a85af0e32) (w 0x17c455a89bd13fa 0x170c00680030016 0x1c540d4806d01ee 0x74419e872280db))) (q (q (w 0x1e438c86eb13de 0x17bc0b689fd1226 0x151c1be806f0e66 0x2c39d853f0a9a) (w 0x170c03d800d0006 0x1b438a81a901ee 0x1b6241873b0a9e 0x1ee57f8565150d)) (q (w 0x1ac439d85150a8e 0x2c03686e70c26 0xb720b3c00d0006 0x144c2c9893b155a) (w 0x10c0cc85cd0aca 0x122c1be4199808a 0x74447c423188f2 0x1c5439987190196))))) (q (q (q (q (w 0x3dc2a7854713fa 0x2c001895f0dd6 0x14fc11842dd801a 0x177437d88af05ba) (w 0x1a5c39d80f70b86 0x1ac44af86eb083a 0x2c03686e70c26 0x8c60b3800d0006)) (q (w 0x1ccc16ec1d1126d 0x23a42a785470e2a 0x1c3406a85dd0de6 0x59c0cc80330462) (w 0x257c34b86eb083a 0x1b9c309873b0d62 0x34001800b00da 0x2b72036c0f70b86))) (q (q (w 0xcd42dd8723136e 0xb2c44d88690de6 0x1c6438a81eb0496 0x3dc2e189fd0a9e) (w 0x2c006806d0d7a 0x151c39985eb0006 0x7ac10840d58e76 0xfc006800309be)) (q (w 0x1cca01fc5150086 0xbd2021c03f0a8e 0xdf20b3c9fd0bde 0x1041fe854d0936) (w 0x243c3914041808a 0x10439687ff082a 0x34001800b080e 0x1cfc39d86130e5e)))) (q (q (q (w 0x10c2ee404181aa 0x220c43486f30082 0x59c38c80830596 0x1cec397854f0e2a) (w 0x170c06a873f0c26 0x3403686bd01ee 0x93a020c0030016 0xe44020404388ea)) (q (w 0x1c6401f86ee808b 0x2c006806d0d7a 0xc2c55c403f8006 0xf5c154831d04fe) (w 0x33c43f88e90e1a 0x1bcc05b80bf018e 0x1c9401a85dd1266 0x1b435e80f70b86))) (q (q (w 0xd6001800b001a 0xc005851500f5 0x1ccc01f8035001a 0x2204094854f0a8e) (w 0x1b9c309841d0d62 0xdf42218471089e 0x10c3758461008a 0x3400580030082)) (q (w 0xe39d853f0e76 0x92c44d81d1044d 0xb842fb869c8017 0xd627985d8801b) (w 0xd0a01fc8630065 0x13cc2ba404189e6 0x11627983448087 0xca036c4d30065))))))) (q (q (q (q (q (q (w 0x1414019407b89b2 0x3562b280328107 0xca07bc4f310bd 0x143c01941298a12) (w 0x666285803282cf 0x812113c50d0065 0x13cc2b8420589e6 0x93e29180328463)) (q (w 0xca17ac5d50065 0x1484019430b8a4e 0xd0e2928032866b 0xca1a2c5d30065) (w 0x80401943578b9a 0xdc626d80328403 0xca1bec5610065 0x159c01943898ad6))) (q (q (w 0xcfe19f80328777 0xca1fec5070065 0x240c01941ff83fe 0x1366498803289a7) (w 0xca26dc9850065 0x203c0194505931a 0x142628f80328a0f 0xca285c8210065)) (q (w 0x29fc019450d9122 0x144e53b80328a1f 0xca28fca7b0065 0xb0401945218ae6) (w 0x148e4e180328583 0x2642292c8290065 0x15bc019452789e6 0x144628880328ac3)))) (q (q (q (w 0xca2b2c91f0065 0x1dcc01945678b36 0x15be4b780328ad7 0xca101c2030065) (w 0x240401944098812 0x82610480328ae3 0xca2b9ca0d0065 0x604019444b8896)) (q (w 0x137627984dc8303 0x7a20fdc1fb0065 0x1b8c01941e989e6 0x100e20180328aeb) (w 0x275a1aac4f306a9 0x2234019459b89e6 0x16ee2798b108067 0x2c7229dc4f30a75))) (q (q (w 0x13cc0ac45cd89e6 0x15a4174860e82b3 0x1bac2d88b0289e7 0xc4420384250ffa) (w 0x174e00186df061a 0x10022eac48f0c09 0x8040b345d990da 0x198a303c34305ea)) (q (w 0xc36e85e30ba2 0x26c2e186d90b66 0x31451a45e38bd6 0xfee21783fa8c7b) (w 0x244a34ec2c51641 0x10942ee46dd93ea 0x16c423e8b048dbf 0x1ee412d87d28dc7))))) (q (q (q (q (w 0x285a375c09b0b86 0x1d7c3dc80c70032 0x20ac39c82ad054e 0x1c36164874c8deb) (w 0x174411e82a111a5 0xbbe17782630c36 0x1c5600187dd1359 0x8ac39a845b13a9)) (q (w 0x17dc30d894705de 0x105448a426384c6 0x70425389f285df 0x11b617085cf08da) (w 0x163c20185570381 0x21341c789bd01ee 0x258c18385dd08c2 0x1bcc2368845081a))) (q (q (w 0x278433988690d46 0x3440aa85c305c2 0x213454e87148807 0x1bd42308469137a) (w 0x11b4422840d05f6 0x55420182cb0f3a 0x100e17082630fa6 0x52c23c806b046d)) (q (w 0xc11089f3002a 0x17dc432814280d7 0x11e44d0414385c2 0x48407a42218722) (w 0x209419f82fd02e2 0xcf41208007102e 0xe4c3b685bb1286 0x163c2ca800d03a2)))) (q (q (q (w 0x50c42985590b2e 0x1e74110838f137a 0x20ec2fb88b300d6 0x51c3e9826f0b86) (w 0x100c3bf800305c2 0x1ae41d82e104c6 0x27f41c889af1341 0x1ac3dc825d0c36)) (q (w 0x2682035c2e10bee 0x26f2090c39108a6 0x1c9c15f81210b2e 0x48617088b30bee) (w 0x173c4f988990381 0x48422d85ff02f2 0xbfa0a1c2e100d6 0x50e17081430972))) (q (q (w 0xf9418d815f05fd 0xe441c68143100e 0x484459845b1342 0xd5a090c2e100d6) (w 0x484307860d0a76 0x2682090c2e10bee 0xc6c22d80eb0f16 0x9a4135860d002a)) (q (w 0xaec2cb859f0b56 0x17dc45981210eda 0x22a090c06b05c2 0xc330408b8006) (w 0x51e00187c68287 0x20720afc0030fb9 0xc17242218006 0x90600187ee846f)))))) (q (q (q (q (q (w 0xde2131c0030621 0xc1bb42698006 0xbf6001831285cb 0x1fb2186c0030619) (w 0xc33143118006 0xdde0018a1c8627 0x20921bcc0030a15 0xc292438f8006)) (q (w 0x114e001882c8807 0x20c2236c00314d5 0xc04344b98006 0x4260018108810f) (w 0x66a285c0031185 0xc366419b8006 0x38600180e08a4b 0x276a29dc00310e9))) (q (q (w 0xc2f945578006 0xa5600182948be7 0x1fa2001c003104d 0x11d44d046618242) (w 0x7e44264485890a 0x216c30981f98b62 0x52331c7e90cc2 0x268a366c0e7110a)) (q (w 0xb2c37b46f58546 0x1c562a388488def 0x85402c88110a3a 0xa2c2ee81ed0a2a) (w 0x19b443486770de6 0xb1c29d87e28e33 0x16429682148a77 0xb3c12187190cba)))) (q (q (q (w 0x20d418182fb0336 0x26c12589e1055a 0x266c3bc853b106a 0x8dc180453b855a) (w 0xbec171819a8cbb 0x1f3438cc2ad1376 0x7244a5453b8a76 0x85410684070a2a)) (q (w 0x8840cd8053025e 0xa2c07c81ed05d2 0xab404d82cf0ff2 0x1d6429d884c8337) (w 0x1c7610082908a77 0x267436f84fb06ad 0x1a9c379888b051e 0x109433688690cee))) (q (q (w 0x16044cf44fb81fe 0x1c52391c0d5155e 0x145439187158a2e 0x13ec379883f0dbe) (w 0x1e5a27dc5eb10d2 0x151c42481d10a9e 0x26c27d872391f2 0x1c8a27dc24b0196)) (q (w 0xafa391c6fb115e 0x11ac06442bf8286 0x156c2ea85648193 0x3e441f8511079e) (w 0xdb449281d703da 0x26c2f282d5058a 0x1c9611e82c28bab 0x17f42c9859702ce))))) (q (q (q (q (w 0x1cb62f7892f089e 0x4340c3817b05fd 0xcfc3968564830f 0x1bb2396c345079e) (w 0x1cb441f896d0c02 0x17543f1814d030e 0x19b433b86a70e06 0x145c0e8881111f2)) (q (w 0x267c4248797136e 0x151c29f854d0a9e 0x213c39186df0a2a 0x26c144824b09f6) (w 0x276227dc0cb0226 0x15c401f8297008e 0x145438a820105ea 0x21a432786f30dbe))) (q (q (w 0x28043f182550ce6 0x1f3422982a10ef2 0x32c04d884d09f6 0x13ee29d8835084a) (w 0x47408c819112c1 0x267c2a6884c8a77 0x175612b870c8ae3 0x1c362d888a712cd)) (q (w 0x2c5a38ac51714b5 0x22a391c4750bde 0x15c2254c2210952 0x199227dc4fb0e46) (w 0x15c645a86e71272 0xa0c13f82611271 0x13ec3d982a70b66 0x15144a682328dcf)))) (q (q (q (w 0x16cc0738ac48467 0xd0a396c4fb0f66 0x24e402689bf040a 0x5542b8802f01e6) (w 0x2b04373872d1412 0x13627d87b3054e 0x8144ca898f1021 0x3540a682f68e5f)) (q (w 0xd0c2be854d133e 0x22c42682fb0e5e 0x20fc1df82068e5f 0x30c40888e1052e) (w 0x1cbc51f803f0b9a 0x2a452682810392 0x85c424804d04c2 0x5f4045809d0142))) (q (q (w 0x213453482fb14da 0x28240aa872d136a 0x2b042b888350dce 0x13ec3d985b3054e) (w 0x30e21784d2809b 0x16b2103c0d50c11 0x8dc019421780da 0xce10082a1131e)) (q (w 0xc0c17d81ab0441 0xa5e295832a8357 0x260414085b901e5 0xa9c12f8007001e) (w 0x13ee0f68a788657 0x5aa2b8c2f511a5 0x293a04cc099028e 0xbea0a3c345067e)))))))))) (q (q (q (q (q (w 0x17d425446e785c2 0x6ae15681aa8953 0x3c6007800701e1 0xe6e1cb839b09fd) (w 0x24522fac415073d 0x151c415472d8856 0x1cce165889a8e5f 0xb7239ac54f0f1d)) (q (w 0x26c1cd86d511d2 0x1cd439788230a2e 0x151c41142dd9056 0x20ac16e84c90e6b) (w 0x1cde32085dc85bb 0x11f440f895d07c5 0xe641cb84390dc6 0x184c026473b8b62))) (q (q (w 0xd3a39dc09b0e76 0x208c28e83190e6e 0xe5c1ca809b0e5e 0x26c2ee4737884e) (w 0x9cc3c7473f884e 0x143c17087db0a9e 0x1cfc37d88af05ba 0x143e415851d105e)) (q (w 0x15241a085810021 0x20ac28480d50a7a 0x21f427881db0d06 0x208c19a806d0b6a) (w 0xb7439b881b0a1e 0xd3a278c82f068e 0xe5c1ca873f0c82 0x13c62788315084e)))) (q (q (q (w 0x13c4284c51d0e69 0x1772278c6131056 0x45413b45098a12 0xfcc1fc81d10b16) (w 0x153c3a8881f0f1e 0xc6440d873b0dc6 0x14741a8834f062a 0xe5c1ca85471046)) (q (w 0x1bec45786a70732 0x142437886f90cbe 0x20ac04d84f1009a 0xebc2a388cc822b) (w 0x1d4440f881b035e 0x101c21584150842 0x13c40268347022a 0x2aec30741159056))) (q (q (w 0x21cc11080d50582 0xd0c08a882f01aa 0x1341a382dd1056 0x17bc386411589e2) (w 0x1a0a160c5a30bda 0x1eb40a380a90406 0xcfc1e488b9116e 0x207c2d8847d068a)) (q (w 0x1d4421284191036 0x20241858611080e 0x17f2101c2dd022a 0x20242d8847d0582) (w 0x207a1a8c4b3022a 0x297457280f909b2 0xebe08a880905ba 0xaec4de826b1281))))) (q (w 0x2a742f88143057a 0xb1c3c787db043e 0xd4440d83af0596 0x6a40ff8771018a) (w 0x6340ce81b102be 0xb7408a88090616 0x2bf 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17115149220953754854420456051950272516),(1,1532057),(4,128657491853445),(5,3800484175735572308013),(6,140203706212539),(8,128657491853459),(9,128657491853475),(10,131952268165252),(12,6916519578589406715916121169666054),(16,257522057164194992526507319301),(18,1044945076995088536),(19,1026937276964839561),(22,125358554259597),(23,7822243745500931227794),(25,132504641527910),(26,1144050109400924263),(27,1261056275853246471),(28,1053962173263609884),(29,13208400238713586335751),(30,125357748199527),(31,1085468677548081254),(32,13423403111),(33,1144045712696524903),(34,14362927207),(36,6329616183304937013886112710892687783852669808923894455125234154962139161300519927812),(37,1188989885118226436),(38,1835104),(40,35667038317297951335194644),(42,65289410679056260041703569),(45,900803498022609028),(46,292185284589669521164983509021),(53,140203840405691),(54,15369789542),(60,122608030015634),(61,15772442726),(64,544755278848768290661585780868),(65,131406874599526),(67,12550865053),(68,1878057676241018953),(69,11678236816),(76,75565981135577753012355220),(77,974901),(82,84628054238689389359341587),(83,15237393441090730926099),(88,117658147291287),(90,837767947586076827),(92,1387141674135920659),(96,1387155418501259283),(97,7933059333877948137574),(100,102761941677048754201632773),(105,11363577188362316259333),(106,140203907735654),(108,64382716314343088936083592),(109,9371761230047985442942),(111,1080981020705308821),(112,8892235968220457369758),(113,1396149973036736534),(116,119989614136321549866778630),(120,810737553594581141),(123,131956697014375),(129,10883966329550874533906),(130,10256777044239291965458),(131,25234210844),(132,75566940483364826897465493),(133,999917878961954963),(134,819742003801809042),(135,963858841145106578),(136,963870386419851410),(138,5302198325),(143,100066363891861),(144,17114726587),(145,109961968525449),(148,9076870068534930620518),(150,99517413507208),(153,12214255644),(156,1022641234502095135462077472788),(157,10404346509172259651611),(159,10404346509174138716187),(161,12819325072),(163,534855084482626399623435165798),(166,120409074008211),(172,1144045712696664167),(175,557138305612928265616124977177),(177,75566018047085248555425964),(179,9076843043636752203878),(183,217903743264660562530653118484),(186,1022615545271150183461595570201),(188,123160269340827),(192,824258249557721190),(194,703179261901438377002587602964),(195,100065759912082),(202,237708063293524588113074192390),(204,9076870068534930358374),(205,6288178384283906235895162436206612),(207,117110136397981),(213,2089113),(218,465525886129820184426455918130229971959824),(220,124825391170226766032961571),(221,127555698188424),(224,9408947467566359871644),(231,129205167079578),(235,26297272802366881110859801),(238,1080989816798355602),(240,837764648983994501),(244,9372031484511957401703),(250,1324114368627302439),(251,1044931331824574600),(252,131955691053152),(253,1108016365787439206),(255,11745419366),(256,12282290278),(257,123701031460917),(258,819750800901554279),(259,9408965512754819219558),(260,1031425482019987558),(261,7969930299079227113657),(267,75566940623002805772632166),(272,17114325136),(273,12550840468),(275,1071984267951915110),(276,12544781314024360525844),(280,1080995317913337959),(281,837764649655238796),(283,12819292304),(286,128654404575399),(288,8191327264458147430550),(295,132506789159014),(297,7971754532725210340484412470247428),(298,1387141124380139545),(299,94905362591999278646140963),(305,116009349562500),(308,129203489095812),(312,484618585078819086184136276978319124570165),(313,1387164214527172653),(319,101167217803412),(323,1693410641006108727),(328,855785096552431766),(330,1148555358362779792),(331,9003042556543233196165),(332,6896648207698118955661719977599005),(335,138004883767320),(338,1026922973514604573),(341,1144048457918652542),(349,104466155389082),(351,1126002723126460560),(352,1130522268021629024),(361,119686534117683002794442758),(366,6912860213),(370,120407396073604),(374,12550840341),(375,1693418337990271049),(377,1148519072331612335),(378,16577388646),(382,124805442584708),(386,2150185509078721673959301611405318),(387,12544222867120810532893),(388,59485062437015105915108400262820184068),(389,15638012006),(390,108312768168068),(391,109412279795844),(392,120409074065540),(393,75566940622974765004636292),(397,122606016749714),(399,52178487109482210287297264083838361646),(401,11953940561512800755716),(403,8449581680390569533588),(405,815241703447560344),(406,1053968221517553861),(407,1085496167687946292),(408,9371999953267922804862),(409,1026932878649892996),(410,15638241382),(413,179226167279687),(414,531480287071772708),(415,118210990497894),(416,14362935495),(417,16175145062),(418,16577650790),(425,812120101421584147895967424520),(426,74357535088955371765809255),(427,17114783846),(429,1144019321196298385),(437,33551602663466231138893870),(438,1396185707433091110),(440,15235047526),(441,12148121748),(442,116558433886297),(443,108314177724548),(444,140203907424358),(446,132507192090726),(447,12544182333624451440660),(448,15495679397067374493708),(450,8560284664479895593158),(452,140203773485158),(453,3837359664329902170141),(455,11678261405),(461,13208400238713586335823),(462,75566497644411817886523546),(463,846786653983331405525146026057),(464,101167217713285),(465,11363442076524667445268),(468,3800484190580187119652),(470,11363577187812694728733),(472,116561655046169),(477,132507191599206),(498,990910679573102740),(502,10330559516384881221640),(506,2393557092557860895820887300947988),(509,74357129229059453252870342),(510,131404995551334),(513,9408965510003355402342),(516,9224403478281526370406),(517,250090185208498722006635028500),(521,84628386433217747979804692),(527,12544222866021097381913),(529,1053967671761666148),(536,9003002018100078125204),(546,6896281737547621393248951015276564),(549,855785096552530022),(550,10883876259756947587076),(553,1499293),(558,1697886199932551188),(561,12544222869320035377172),(563,102762421346443917250895892),(566,116010624786578),(571,1044961021926809733),(578,131957100617941),(579,9002979499001893167261),(584,2576128492272046993798200480104454),(586,1053962173263855674),(587,12913153249393756520478),(588,12913288357382577635358),(596,1148553159607959696),(597,95811097744028966372655110),(598,1008928926708973726),(599,1144037465621479582),(600,1144036915530088606),(602,93393098625440303915671572),(604,17114267805),(611,837725059920863261),(615,108203214751036998446268454),(616,14647192232167689969698),(617,7969961829224621981798),(620,70125667499472766603804774),(621,9408924972660584661094),(622,125359560605799),(628,255046176864330879080394727460),(633,140203907596463),(637,127555496869927),(641,13208332681419566948390),(642,134706349072486),(643,1148547113166618726),(645,9408965495708966043801),(646,1148555360107487334),(648,1071974922304405606),(649,9076883580983482564710),(655,1085496717242605670),(656,628947897750370604594906054758),(657,8781695138458540515430),(658,73752592523240602864861316),(659,9408947495056432652391),(665,126941712560544837934735405),(667,103368729025234195102474310),(669,3122224120148755144278218659919299570659557380),(683,108312969625746),(686,1825580282690812405835944039596036),(687,1648386740300103726),(688,140204511191142),(690,8191322758109136601190),(691,118210990366822),(693,9076829509745978261606),(694,1148553160681832623),(695,968384433957838950),(696,842274297670320230),(697,125907370434662),(698,1071982619825324134),(703,1053962173263577112),(704,140203706245335),(705,304564685535939171768556896278),(708,468429892489732132),(710,302086991478316143573624832025),(717,131957435777127),(731,125906430894243),(733,77078097879485251711287399),(738,8560226109433770991685),(741,124824837894019089818902553),(742,1144046809993322599),(745,729666712316706905),(746,28683385836118142332272794581310229677458281512964),(748,609131789255712101706524459154),(753,1148506975220301943),(761,1053962173867958469),(762,103367511472574634396368969),(764,74357940975877835846017202),(771,1085491768299282534),(775,140203706269886),(776,1843353),(779,9777071615334374490116),(780,14499438098204019703812),(781,129205368479922),(782,14647012050793696116740),(783,14794766178158820032578),(784,14610172612439680614406),(785,16442490932),(786,15089733908562725355524),(787,15089787958356128956422),(788,15369429173),(789,3514653),(790,124826092376219236878999597),(791,3547417),(794,1787968635558502404),(796,1531272257522393108),(797,14462598659850004201478),(798,84628386437720248095547414),(799,14794640053176776130566),(801,140204578832588),(802,3481959),(803,3186967),(804,9003002020299303198868),(807,3514649),(808,102762421346442267177754649),(809,3219739),(810,15237560108916392214578),(811,3350811),(812,14499618272979467206722),(813,3547421),(814,101167351988368),(815,3514697),(816,17114726458),(817,16107872314),(818,959367887847719045),(820,968384431340593300),(821,3547437),(823,2531609),(826,113944653095951862753304596),(827,3383607),(830,3547447),(831,3383611),(833,89070240825423),(834,881516070503235678486194061332),(835,3252549),(837,3318111),(839,3514711),(840,1148538315932868762),(841,959366238378950813),(842,14610298737421724516418),(843,2056318),(844,15053020595190753755202),(845,900808995714924616),(846,3726571098101277630489),(847,131955757326419),(849,3514709),(851,3383639),(854,774708206148550700),(856,1144003375592931454),(857,12950064741493116542980),(861,1026909785281298532),(862,729668911339962396),(864,3514721),(865,17114685627),(866,1053962173935091798),(868,15369412786),(869,3449189),(870,9003092071397505310869),(873,3383655),(875,3449191),(876,810737003167514676),(878,14295474276),(879,1693418338057363481),(882,38085258972452033805811718),(883,17114292408),(884,1310783),(885,16107593847),(886,12617996332616766644249),(887,3837337146331765317661),(890,140200014774425),(891,11363649242107526488084),(894,128657693253660),(895,954862637879017556),(896,1053962173800874068),(897,3383679),(898,1031445275377049801),(902,70730204200766575679709280),(904,84122707067025),(906,14630592615),(908,1499289),(910,855785096552300646),(911,14832803884),(912,990909029164671124),(913,1794261),(914,75566497644411817886539930),(915,135802438246554),(917,124826092412248034099478578),(918,1693418337990156313),(919,1876047),(921,11363649242107862163485),(927,1693410641006108725),(937,74357940935343790536409266),(965,1098995421161300116),(968,8412706208291128754376),(979,120409074098333),(982,9003002018649834406021),(990,102266795630643),(992,8449599696438547857609),(1003,846815067318801235305653002262),(1004,5071211541165355067697820354396340),(1008,3837319117087835594788),(1016,117661167190105),(1018,1144024266716463193),(1019,8191345281055680061594),(1020,2287666511357753344020),(1025,1103486374861226138),(1029,1728683),(1072,93998336303003415255498774),(1076,3416373),(1077,3088693),(1079,102763048553756821885100052),(1080,1310873),(1083,9408965512754617884891),(1084,12349284497),(1085,2150158270771006118228631549427716),(1086,1044961022799683717),(1087,3416405),(1089,1387141674270367764),(1090,134152566546579),(1091,3481957),(1092,995412072324562972),(1093,56830784998207272559928974162472091673),(1095,1556661),(1099,31435797948630255207292957),(1100,14295474302),(1104,23576710020813959689478148),(1106,9003002018649833939091),(1108,84628054247696038992486420),(1109,26297272793356932942602248),(1110,9076798002144061595846),(1111,3547445),(1112,100065961246871),(1113,140203504681147),(1114,117110337872019),(1115,9076770979996407218326),(1118,2150158270771006118235229424582662),(1119,240188176125331214833752940564),(1120,12544222866020157857812),(1122,1603338098971279396),(1125,35667149038294789903327252),(1127,1098979476296114323),(1128,101167217918100),(1130,9408839395470833500310),(1131,104466155454618),(1132,1531271707766587412),(1134,574473094970082794893887996036),(1135,1148555360443547835),(1136,968375087236694163),(1138,134152768102563),(1140,3416421),(1141,127555631177864),(1142,126033911292098154500366356),(1143,70730204146716229030150216),(1144,1396149973036736550),(1145,332152148266247925844697762570082508513316),(1146,9372072021308730728626),(1148,1387138925356941332),(1149,107606942200102011332534292),(1150,8560320698775009566884),(1151,127555496943752),(1154,15369207836),(1155,102816686710948),(1156,6641530511650326749316),(1157,12580949703387970306068),(1158,26599504347338682325344261),(1161,16778961053),(1164,77078245471465985470349468),(1165,132505782370358),(1166,1148519072331612310),(1168,1044940129259872392),(1170,1396185707433091094),(1172,94905362591999278646181930),(1173,3726625148993857298457),(1174,1540282755446382614),(1178,1053963823134998552),(1179,195719982784548),(1181,17114759388),(1183,1098981125765111981),(1186,1044961022799544484),(1188,11363577188362316185625),(1189,3837319117087701352484),(1191,206715098931273),(1192,102761941677051505598177305),(1193,72846340916446987921522889),(1194,15237582615918338859061),(1195,102762421346442267177754644),(1197,1603338098971418697),(1199,17114505373),(1200,1582191373794443236556237485244420),(1201,1531274456680013844),(1202,124824727087445609443172371),(1204,13208400242012121243718),(1205,217895582757038166813528195080),(1206,11437373172956055093273),(1208,138002400739352),(1209,12544339963460102823956),(1210,9408965512755020284082),(1211,1098979476296319013),(1212,1022571721747150195846537592854),(1213,11437512780696078565398),(1214,217895582757101217208311382024),(1215,240186059508878591315727818760),(1216,12148048020),(1217,227807566732857313112256561172),(1219,84628054247692739853574152),(1220,11437841578103627202598),(1221,1044945626817937553),(1225,9076798002144061571095),(1227,1556663),(1228,1532087),(1229,1286297),(1230,103367511405016791560798230),(1232,131957100593356),(1234,8412616112100734443564),(1236,936859234150260876),(1237,1556513),(1238,17114292384),(1239,995415926924337330),(1240,1148555360443703471),(1241,127554490007589),(1243,1693418337855938585),(1244,1499296),(1246,16376365243),(1248,1053962173263740972),(1250,108203214782563847118823462),(1251,11363577188362316300313),(1252,1396198906136059959),(1253,1098979476296147091),(1254,1053962173263806516),(1255,1099010814994972724),(1256,12544200349672429264915),(1257,15705260132),(1258,15705260076),(1262,257522057164262565765324521540),(1263,777463219122592087540249108499),(1264,11363577188362450542621),(1265,7099685189522523655457626275430420),(1266,819244),(1267,134152700993684),(1268,134152700993700),(1270,11543543852),(1272,15705350362),(1275,11437512782895235981337),(1276,8276064954694311554513083642109972),(1277,12282405024),(1278,16779018421),(1279,95669055742114),(1281,564532698138107373520033136656),(1282,31060032041904160473561125012703293039438213578768),(1285,1099010812780191828),(1287,1603340298196131908),(1288,9002839869818506813524),(1290,628946385854892998704788848712),(1291,12544200349122673451028),(1292,28412966877252667945926681),(1293,70126147119328882098208916),(1296,4949472510447811757483962417119432),(1297,84628386433217749590450201),(1300,8191345281055680061597),(1301,11363649259700249575429),(1302,15369412756),(1303,1144036915530088609),(1304,1085487371192467540),(1307,257522057164280584562685919300),(1308,1044961019980587141),(1309,2793783),(1310,12349317265),(1311,17114267831),(1312,134155183013932),(1313,29319661241962540315353113),(1314,120411020501140),(1315,9113745517541204443290),(1316,9003002018649968648388),(1317,103367511432038939215175750),(1318,101167217918125),(1320,1603389776219381858),(1321,107605761608481292243345444),(1322,15384998937023700680772),(1323,8412530538214551486492),(1324,1144013822228578430),(1325,1785956),(1326,217895582830901704302031716372),(1327,1144042963045359742),(1328,137455329829021),(1329,196270745256024),(1330,4353900032388328259620),(1331,1148550410090913967),(1332,1482912),(1335,127555698212997),(1336,16779092188),(1338,604185469892033728732838142116),(1340,127555496886436),(1342,137455329779885),(1344,7896030720696392024215),(1345,1697914240902119460),(1346,131956697792617),(1348,1044936279626784901),(1349,29319661241962540181110813),(1350,7859123712404174839860),(1351,4353886513342035075092),(1352,26296424243129542303260697),(1354,1080978822957408400),(1355,1144042962843959422),(1356,1085487370655203356),(1357,1144036915731415198),(1358,134702725193901),(1359,67400824559824458830200857),(1360,75565907348601459046580370),(1362,66498447125092136012382340),(1363,986391133470040204),(1364,12147916933),(1365,986392784549593245),(1366,16779215053),(1368,233653133942820),(1369,11437373172956055117849),(1370,14295720093),(1371,1098994869458903124),(1374,1107989974220185766),(1375,30528771542542449228791813),(1376,1482915),(1377,421969743184182849975524084990973204103172),(1379,1044936279761100945),(1380,127554490236937),(1381,886400735498763035597200678959),(1382,6678527593585029709868),(1383,131953543389330),(1384,99516876472364),(1385,6678464537692285845532),(1386,138002400772124),(1387,1053962173263970376),(1388,1053968221517217836),(1389,11363577188362450542617),(1391,72846340934463035698446537),(1392,55617266153296536233525276),(1393,12618577296968697438233),(1394,26297272793356932942659609),(1395,12544200351321898524692),(1396,3837377679276489744420),(1397,227807566732857313112659238932),(1398,9002839869819446247468),(1400,206723823353944),(1402,1144036915261628574),(1403,1144052309028421790),(1404,9408947483511224983702),(1405,1785900),(1406,959382731590189211),(1408,30528070440149266311970841),(1411,131956697948332),(1412,1693418338057461785),(1413,1391677163023638553),(1414,84628386433234242399084569),(1415,1085498367650898065),(1417,9224227823600259997843),(1418,75869098218867626589356180),(1419,16779018453),(1421,73753109063630655013429452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2397741,get4 s2397741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2397741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac1d98adf0989 0x202418587c502be 0x1d4410182dd022a 0xcc415415f8c22) (w 0x87e08a880905ba 0xefc16789ab07e9 0x206c07f80cb1432 0x92c2198437103e)) (q (w 0x1d4410f87c502be 0x20241cc809b0c22 0x20ba0afc203022a 0x80e41583790c26) (w 0x13416e81151012 0x24341415f82be 0x153410fc0130022 0x15a4006817886a3))) (q (q (w 0x26c42cf81a5057e 0x6a41c784f30bee 0x10dc026400d935a 0x6a60d4804c82f3) (w 0x1321d7c47d0099 0x120c02643f38872 0x69e0d3804c87eb 0x1320d1c1a30099)) (q (w 0xeac026443788fe 0x10e6240804c8757 0x13223dc47b0099 0x1274026447d8942) (w 0x120624f804c88ff 0x132241c4a50099 0xecc026449d8946 0xed61da804c8767)))) (q (q (q (w 0x1321dcc3b90099 0x10f4026449f8976 0x10ce219804c887b 0x132216c42d0099) (w 0x11bc02641af835e 0x11c6238804c88df 0x132239c4730099 0x674026449b8936)) (q (w 0x6c60d8804c833b 0x1320d6c1ad0099 0x12f402644a1898a 0x129625f804c8947) (w 0x13225dc4c10099 0x12cc256404d8986 0x12be25984ae895b 0x6ca246c4b30919))) (q (q (w 0x12cc22041b38966 0x12ce1d788888883 0xbba160c1790581 0x171c1cf42ef8b8e) (w 0x12f60bc870c873f 0xc7a0bac41702e9 0x1724561431f85aa 0x12fe16485d4882f)) (q (w 0x130621e81af0941 0x22c261c3bb0af9 0x13c61d785fc898b 0xe1c10f42c18582) (w 0x128425284590bda 0x14fc415445993fa 0x2ab4238821e8a13 0x1534415450f8bfa))))) (q (q (q (q (w 0xd462f783508b93 0x80c415853f0a1e 0x57e0af87ab0b66 0x1d4039872f1405) (w 0xda41b3836500ee 0x6bc1d784588407 0x10ac21087511036 0x116608a87ab080e)) (q (w 0xebc29f83510bf9 0x197c1a783191036 0x20ac22c85dd0df2 0x80c2de851d0c26) (w 0x1eac2d98397072a 0x80e0af8809022a 0x116623a8509043d 0x2774346858714a9))) (q (q (w 0x208c28e8319069e 0x116440d84210e5e 0xe5455685fd08c2 0x4543d585b3072e) (w 0x20bc2f5815f1012 0x6bc18141158406 0x45416e87ab0552 0x17bc2e4821e82bf)) (q (w 0x1eac1d789fd0bda 0x280a101c11505ba 0xe5628b834f8a8e 0x1a9c378882b0dbe) (w 0x1064101881b1496 0xe641cb815f0ea2 0xd9403b807500e6 0x207c2e3836906ce)))) (q (q (q (w 0x1cc1ca415f822a 0xd9c1b2807700ea 0xd3a101c11506d2 0x1cc101839b0992) (w 0xd9c1b2807700ea 0x292c355864506d2 0x207c2e3815f0822 0x20ac1cb8399022a)) (q (w 0x24ec556845880e7 0x16cc309882f0d2e 0x57c08a82dd0f56 0x1602039c0731036) (w 0x81410f8ac70aee 0x26c4181853f052a 0x20ac2e78a3f155a 0xa9c309882f0d2e))) (q (q (w 0xb743d585b31582 0x143a039c073022a 0xb743d585b30a7e 0xd42039c073022a) (w 0x1ce41580730bda 0x88203ac53f0979 0x288203bc60f0772 0x17cc1ac41158792)) (q (w 0x5e424d833f0a3e 0xdf40fd415f8766 0xf341e582630be6 0xd620fdc3290b3a) (w 0x128a101c33f0866 0x6c4026421f88fa 0x6bc18042dd876a 0xd460ce808a869f)))))) (q (q (q (q (q (w 0x19541fb84fd051d 0x170c21283bf01fe 0x1d4a147c6a70cee 0x73c008436588ae) (w 0xe4c07a80ad029a 0x27c20b0c1610052 0x1d020e7c5ef0bda 0x8da1b3c775138e)) (q (w 0x23841a043698362 0x1b7a1bec5730402 0x22821cac0cb08ba 0x1cc4b0439780e6) (w 0xe6e03986208733 0x18ea208c0730d29 0x1cc31f445780e6 0x1176039862688b3))) (q (q (w 0x196225ec0730d31 0x1cc30f44fd80e6 0x143e0398a048a13 0x65228fc0731179) (w 0x1cc169419580e6 0x167603989f885a7 0x105a182c0730609 0x1cc43d441780e6)) (q (w 0x6603980188b93 0x14ea024c0730091 0x1cc25f453b80e6 0xb44048819480e7) (w 0x12d44b68ae51156 0x9d4336867713ee 0x27f20cac09b049a 0x2144ff44b58bd6)))) (q (q (q (w 0x81a042c1511542 0x14fc52f415186ae 0xfec127815e840f 0x57e1e48345067e) (w 0xfee23d846f152d 0x175638284bf8a7a 0x11be1e5846f0f81 0x18462da853d14e9)) (q (w 0x13160d8819d0989 0x12841b08385004d 0x10cc19f84c50406 0x1312013c3b3049e) (w 0x12fc25043858766 0x187e2388700897f 0x2662fd814b0131 0x50a2fdc4191065))) (q (q (w 0x188618182fb0362 0x1832313c0570421 0x1da31dc5cf08fa 0x11cc25d40778af2) (w 0x127c32e44738352 0x6a417f463f8772 0x19161d983608c83 0x187a32cc5b3156d)) (q (w 0x20ec2fe8aad0a7e 0x19762a68a308c3f 0x22a32fc49b0945 0x128a341c19d0362) (w 0xdd410f46958866 0x1a662a7883a843f 0xbea10fc407043d 0x1a2c24b46ab853a))))) (q (q (q (q (w 0xc7c15a86670892 0x1bfa18fc2510bca 0x26e2224ca111396 0xc0a333c2370362) (w 0x27f2345c2210362 0x1b8e34c85f102c6 0x5d4386c6590ea9 0x5d63e482ef0de2)) (q (w 0x172c4bc86030fad 0x3fc4db86f10d4e 0x10541a385170b7e 0x5d441e870d0672) (w 0x1aaa0bac8370f92 0x184c177c9fb06d2 0x14cc182436982ea 0x1f7c1d484e50396))) (q (q (w 0x183430785f70ab6 0xfdc24783c5078e 0x1b5c474868f0fae 0x140c2c186d50db6) (w 0xb9c07c8abd03da 0x20f42e8829d123a 0xce40ba825b06d2 0x1a643c98729082a)) (q (w 0x20dc28b84c90b7e 0x2bc2004175868e 0xbbc22086ff0152 0x16cc4f489e70e32) (w 0x20cc2eb83470082 0x23420b417582ea 0x1f7c0d98251053b 0xb3c371817d0042)))) (q (q (q (w 0x29a422482fb0eea 0x132434c87930fe6 0x1bc433b82a70a2e 0x1d542df8837136e) (w 0x1972010c1750f92 0x840bac61f0bde 0x8632c85b31076 0x223a182c6131079)) (q (w 0xecc2be853502b2 0x20ec010880d0a5a 0xbec0be81b282b3 0xa9c2d98a690892) (w 0x20f4309815886d3 0x24dc0e484fa82b3 0x1bcc36988e90a02 0x145c26485bf0de2))) (q (q (w 0xb7425489528753 0x20cc23e85cf043e 0x2c242ee84070832 0x15f4533855b0752) (w 0x1d5441b85170b7e 0x84406852d0cb2 0xeca0acc1591076 0x20ec0ac83b706d2)) (q (w 0x8632c8021101a 0x5660ce849d0099 0x87e23884390e01 0xfc2be80d505ed) (w 0x1f404e80a10dc6 0xda453482fb00fe 0x20ec0108343054e 0x16cc41d81750226))))))) (q (q (q (q (q (q (w 0xb7c17f40218e1a 0x1434256403f832e 0x1584201419782a2 0x862a3802085bf) (w 0x20ea15ec1430579 0x7443f043698042 0xd0c10085128753 0xf1e2d989e8876f)) (q (w 0x12f2155c5b30555 0xf5c312846508d6 0x161c266801d017e 0x139447d84ed141e) (w 0x76210851d0632 0x9fa1ebc1ff0429 0x272c4728a5901b6 0x6a418140db854e))) (q (q (w 0x58c1ad81b287ef 0xbec238840182fa 0x14fc2a78a9714d2 0x36c15382ab10b6) (w 0x1a5c2d98aad13fa 0x100e2a3885a81b7 0x10dc3c0444190aa 0x296433286b088d7)) (q (w 0xa9c2dc88b511ca 0x107c55886a08953 0x13742d644cd877e 0xbbc26688470bae) (w 0x1a5c05780a90302 0xbc42a81c913ce 0x18a41e38ac1107a 0xaac3b085b30952)))) (q (q (q (w 0x114c3c080db04b6 0x14ac47e40db81b6 0x5e41fd84a08557 0xf1e33a86de85df) (w 0x10bc3ea8a23108d 0x145c42d88190066 0x193c37985dd136e 0x26c203867310d2)) (q (w 0x151452f89bc8953 0x9543f586f70f3e 0x16c420188550952 0x11e41984403818a) (w 0x7b44c482fe8663 0xcfc0b38677071e 0x211c33685150a0a 0x2b6c4a5800b1032))) (q (q (w 0x1d842148b011486 0x1f544cd85930b1e 0x244c229883d0bfa 0x7443f5824d058a) (w 0x1eec04d854710aa 0x12a6198869713fa 0x26417c8161154d 0x165c46b8003010e)) (q (w 0x12a455a89bd0296 0xcc434b89fd0f3e 0x21c2a68a96810f 0x49410640878a9e) (w 0x6f425080f5024e 0x8941dc81a7000e 0x62c11e823f0116 0x2645558a290586))))) (q (q (q (q (w 0x153454b814b029a 0x2ad44de85970b2a 0x36c04383310d2e 0x68c21e84a0800f) (w 0x1f545718a14824b 0x1d8422981a908e6 0x206435383b3024a 0x2a5c139833d0cda)) (q (w 0x26c44c883d0a9a 0x151c42a81d1010e 0x1fac06d87bb0662 0x153c3cf822b000e) (w 0x21e1d98124800f 0x1eea003c53f000d 0x9842ec412581b6 0x26c4bd41278b56))) (q (q (w 0x1b603681988347 0xd020d3c14305fd 0xeec0ff82270aea 0x13140ce83b30116) (w 0x15c20dec3350362 0xbea112c2a10402 0x4c2113c2a10cce 0x1d1211fc0590876)) (q (w 0x79c14b43318006 0xeee0568b12852f 0x12a60b5802902d9 0x21600880130109) (w 0x184c266c1af10e1 0x2b4c073898089db 0x16cc4678ac10d7a 0xbb44b144fb8552)))) (q (q (q (w 0x17c42fe84610966 0x1bcc43f86130b66 0x1bc433b89250ed2 0x13b43a080ff020e) (w 0xd24048839685db 0x23e408c8117003e 0xefc4a880cb133a 0x24620c80ff0b86)) (q (w 0xd262f884b3162d 0xb6416b80910eea 0x1da4176876501c6 0x22bc317887f124a) (w 0x1bec37986770d4e 0x1d0407f81070de2 0xd0a048c61309da 0x70c1b28211006a))) (q (q (w 0xc441ce82c3038e 0x3ac033809705ca 0x52c0b5816d01ba 0x12ec2588af706f6) (w 0xbfc01f81430772 0x26201ac4370352 0x12ec25084b107c2 0xfc0a185970772)) (q (w 0x10dc0d482ff006a 0x129403c816a806b 0x10dc1f980e5114a 0x5e41d984a08387) (w 0x12941d9843e838f 0x10cc26c42c38976 0xb6628a80f7150a 0x156c27c834500d9)))))) (q (q (q (q (q (w 0x2682036c1ed0a2a 0x22a176c43908e2 0x16c42784311876a 0x76c0f3801486cb) (w 0x98e1e6826283cf 0x12842518203145d 0xf861b783ab064a 0x229421882a30221)) (q (w 0x27c2da81310256 0xe0c54a833300fa 0x184c42d409f87ca 0xc601883768223) (w 0x4ae02c843d025d 0xa8e0d783f30261 0x89a18bc31713b9 0x11410043338c26))) (q (q (w 0x14c0d6812e86ef 0x16421e864480a7 0x10c619b8536835b 0x8da0d6c52d0359) (w 0x16a259c2a11316 0x3c0f5820d01c2 0x43c0d8817b000a 0x3e15082910602)) (q (w 0x3863d6890907cd 0xc02087c1b10601 0x8da087c10f06a2 0xf2c3c8417b8b9a) (w 0xe0c25041eb88ea 0x6a421b8a49022a 0xe0e2a18ad886a3 0x13660e785fd08f2)))) (q (q (q (w 0x13b645a80ef0d59 0x17e20c4c189095d 0x184c3cf44af80f6 0x134c0c488ac89e3) (w 0x16bc10b4189867e 0x5e43248afa842f 0x1c7c49d4501875e 0x14362a3879c8a07)) (q (w 0x802295c42d1491 0x140a299c1ed138a 0x1a0c17f45378b62 0x13cc34184ba8a8b) (w 0x15c62d88aac89e7 0x15d60d48437038d 0x6261e4842f0311 0x160e24d84190f29))) (q (q (w 0x12ce100830b0965 0x6c22e5c2f3021d 0xb9c3cf82370c26 0x279a2fcc2fb1372) (w 0x73c53846038b66 0x17e615085f88c1f 0x45230fc2a90605 0x12d43cf4115871a)) (q (w 0x2bea312c613071b 0x1e7c30983f303d6 0xd1c2d885470a06 0x27c25041eb8f3a) (w 0x191612f8acc813f 0x126c12088b10fed 0xd421e5c3cb085a 0x184c4b68795085a))))) (q (q (q (q (w 0x17e43c2825105aa 0xd444af879e86a3 0x19dc1a382550ec6 0x26dc37d88af0de2) (w 0x7ac3a185c30f32 0xd462d885f90f0a 0x16c4295842d0229 0x3fc492838c822b)) (q (w 0x4521c6c5f90f0a 0x1e0c1c687950c4a 0x1bc433b834706a2 0x170c2868799136e) (w 0x17e43c281eb0e86 0x155a08ac5b11482 0x67c15389811396 0x1e7a0cfc0ed0b72))) (q (q (w 0xd4615686130972 0x1e321c6c5af09b1 0x20221dc43b03d6 0x1e34194832500aa) (w 0x39421d81eb07ca 0x15615684890342 0x2312040c9c90f0d 0x183a072c51714c6)) (q (w 0x11ba0f5c38308e2 0x10b41f3432582f2 0x4543c643838792 0x184c1d7443b8e3e) (w 0x2dc309850088df 0x16c42fc87851106 0x2bec2c1874289b3 0x71c1d981af0946)))) (q (q (q (w 0x1774309879d080e 0x14062fc87850b86 0x140437d88af09b1 0x62221dc46f0876) (w 0x145c4f64189868a 0xebc1c281c688df 0x11bc3ce8613038f 0x14744f643858a2a)) (q (w 0xe1621d83850f1a 0x10ee28b83790f39 0xe161c285370f3d 0x129425084830621) (w 0x3bc1f443118d06 0x1914077c5b90652 0x29140c4446f8b56 0x1ab20c4c3c9028e))) (q (q (w 0x120e56082a7116a 0x136630985030f3d 0xe143c185b902f2 0x16e445a8aec8a03) (w 0x1e0c28082a708de 0xebc08a446f870a 0x1362237c46f0f1a 0xe143c1846f0b72)) (q (w 0xa040738644870b 0x2b4415485b304fe 0x11be2d980e7910a 0x39e2d980e70e85) (w 0xa3414580fb0001 0x72400f82810492 0x23a4167893709ca 0x1bcc153888f0cee)))))))) (q (q (q (q (q (q (q (w 0x145c26486df0de2 0x9bc2e187890e26 0x1622000c5f90f0a 0x19dc146824912ee) (w 0x10942e186df0de2 0xecc2628a68803f 0x1e64000830b0f3a 0x1d8a000c5b303d6)) (q (w 0x6340d48117018e 0x43c944d9884a 0xfd42d289fc8003 0x7405b8763050a) (w 0x1bcc43f88e910de 0x1e3419e89b70392 0x1c4c0f587990002 0x1e142d985c30f12))) (q (q (w 0x63c984250bf2 0x27f4142c5ef15f5 0x140e23c8afa8a03 0x147446545018a02) (w 0x1e142e1878d134a 0x18da286c4df0bf2 0x57404780650c6a 0xc84317865b023a)) (q (w 0x1b7c46586fb063a 0x11a40c980c7084a 0x17f420082fa80cb 0xde42f782a714d2) (w 0x19428b879d15f6 0xd1c08985b30b86 0x14043b180c70a1a 0x17e43c280e70002)))) (q (q (q (w 0x1964f283850f26 0x11f431d82dd0441 0x19a43a140e78866 0x2dc06880cb0ec6) (w 0x1943c183850f26 0x177428b89e485bb 0x21a43ce86f306f2 0x107416e88830803)) (q (w 0xe143c985c301ce 0x17e43c280650f06 0xa1c28e89e48a6f 0x155e4cd8742850f) (w 0x160e4f08adb0ec6 0x1e4c14386fb115e 0x1e140328783070a 0x27843b142878bf2))) (q (q (w 0x1e6449587428b73 0xe143c9838d1336 0x1e72312c0650f06 0x21a4379894f02a2) (w 0x11f4312876313c2 0x1a5c29b878d050e 0x1943c183850f26 0xa1e3cf85f90f0a)) (q (w 0x1e0c068840b13d9 0x1e4c2fc878500ca 0x18943b1440b870a 0x102e14387950816) (w 0x75c52182cf0c81 0x17e43c2899b0e86 0xa1c3ca80650f06 0x278229bc3850f26))))) (q (q (q (q (w 0x1e3429b87630802 0xa1c3ca840d0816 0xe143c985c30f3e 0x17e43c280650f06) (w 0x189445785b8850f 0x14b42ee878d0df6 0xe143c985c30a2a 0x1943c185f90f0a)) (q (w 0x1743b144018f3a 0x1e4c2e186250a3a 0x17e43c289ed070a 0x1e4a02ec0650f06) (w 0x17e43c283850b06 0x1d0a205c0650f06 0x12ec21e848f0dda 0x2bec26284710942))) (q (q (w 0x184c01383b30f2a 0x1a9c37985dd0a2e 0x1e34205866d10d2 0x137c3ce840100ba) (w 0xe143c985c313da 0x17614385f90f0a 0xab400180810255 0x1e3414385f90f0a)) (q (w 0x10943a181af0842 0xe143c9805d083a 0x220a040c66d0cee 0x1e543c6808105ba) (w 0x1e4c02e840d0842 0x1e140328783070a 0x1c7c4de405d8bf2 0x120a040c5b100cb)))) (q (q (q (w 0x1e1c163878301de 0x1d8c1e4805d0102 0x17bc24389c08103 0x20448985b10bda) (w 0x140548aa48103 0x3be2fc88b1030e 0xffc3cf86130935 0xdbc08980ef15f2)) (q (w 0xd4404340ef879e 0x17f42c780ef0e86 0xe3423c8b07050a 0x11bc3c1408795f6) (w 0x1740018787058e 0x51a077c0870ec6 0xa041418ad107a2 0xd142d982a7024e))) (q (q (w 0x202c5504127867e 0x17c42d583cf07a2 0xafc02b88dc828f 0x1764458800504d6) (w 0x1e1c2f8814709a6 0xc2c0938783058e 0x1742fc8345067e 0x1d8c07789ed09be)) (q (w 0x264a002c081010e 0x12342cf8117089e 0x27f455682810326 0x10942d982a70002) (w 0x49e3c98763018e 0x1e7429d852d1591 0x1c4c18481ed03e6 0x31c21283470f12)))))) (q (q (q (q (q (w 0x1bec31786f10da6 0x17e43c285c30dbe 0x1194024879e828f 0x51c20f83d901ce) (w 0x49c3c1824b039a 0x109402e87890e26 0x1bec31786f1018e 0x1394190831d10fe)) (q (w 0x1bcc47484e70392 0x17e43c285c30dbe 0x27b400284c90a2e 0x21c3b180ef0e86) (w 0x12614280810f26 0xef42d182290bf9 0x1bcc43f80490b2a 0x27b400285170dbe))) (q (q (w 0x3bc3a18425018e 0x1e142e180870ec6 0x1604087930bf2 0x12657d84a709e1) (w 0x2b9c4e884670b91 0xe5437981cd10fe 0x20655f80cb0dbe 0xac405281730279)) (q (w 0x172425e80a70cae 0x1e7c46f8786810f 0x163c04385e10bce 0xf5432a85df0bfa) (w 0x1c4c230868509c6 0x1bc4065805d0f12 0x92c1ca81cd03aa 0x23a443f86fb0c5e)))) (q (q (q (w 0x1e142e186df0de6 0x8d41cc40878bf2 0x23c414682b9011a 0x92c30682cf0442) (w 0x184c3cf85cf0d2e 0x1a0416689f70aba 0x21c4e8897301d2 0x19fc43f846708c6)) (q (w 0x1bcc0ea81cd0cee 0x1c4c36f83950de2 0x92c02e85c30f12 0x21e06585f90f0a) (w 0x124043843b09e1 0x1d0c219838d0f32 0x101c2178793086a 0x702024c155000a))) (q (q (w 0x184c3cf85cf05c2 0x1243b182c70f0e 0x126002843300ba 0xc841bc8677082d) (w 0x232c58382510de2 0x123404687870dbe 0x88417084df0876 0x24644f68aad059e)) (q (w 0x170c3c485eb096a 0x16cc2fc87850866 0x1d8c06380490f06 0x10bc3c984350e86) (w 0x1421984f1000a 0x1602487830a02 0x140423088bf0ec5 0x4309879f096a))))) (q (q (q (q (w 0x11bc27687430f26 0x1e1405b8ac1054e 0x12600287950bf2 0x2604141826115a1) (w 0x124043c5b3054e 0x29e2d882c08093 0xb1c4e086c30f0d 0x17f4556876308ea)) (q (w 0x184c3cf85eb12be 0x1e0c02e85b1014e 0x1c9c30640e98092 0x1154227878705c2) (w 0x1743b1848d058e 0x1e0c2fe8aad0a06 0x1e7c07486970092 0x1a9c445855681df))) (q (q (w 0x19dc34b858f0496 0x170c20685dd0de2 0x1e6421d838b0ec6 0x1e543cf80ef0b5e) (w 0x1e140248783000a 0x3be07487930bf2 0x182430582eb0959 0x2c1c1d984f2824f)) (q (w 0x1e7c238847f0c1e 0x15b44e0413d81de 0x128418883ab05d2 0x222c3a1843d035e) (w 0x143ca85fd0b1e 0x1e1402487830496 0x3a43c986970bf2 0x19dc09e80ef0f3e)))) (q (q (q (w 0x1bbc3b1413d8d4e 0x4f40a3c46107ea 0x1e0c2e185dd0de2 0x10342fc87850092) (w 0x143ca80e90f26 0x7ac3cc413d81de 0x1e7c077813d0876 0x1d0c54f82c281df)) (q (w 0x2bec16782ad08e2 0xecc26282ff0606 0x92c28a85170f3a 0x3a43c980490f06) (w 0x3bc30981eb0f32 0x143ca85f90f0a 0x3fc26c86e8827b 0x18bc37886771566))) (q (q (w 0x170c20685dd0df6 0x1d0a0b9c5f90f0a 0x1e0c1d981730982 0x184c07487930092) (w 0x4f4002879501de 0x184c09e81470f3a 0x1e0c074879301de 0x1600287950092)) (q (w 0x2b0415384ed010d 0xb1c03287868093 0x16c402e80490f06 0x2a3c3cc40498ec6) (w 0x17e43c285c303d6 0x196002878d0842 0x194043c50d13c9 0x1e4c3b1800501a2))))))) (q (q (q (q (q (q (w 0x21c00040658092 0x1e0c2378743018e 0x14024879300ca 0x122408a40018ec6) (w 0x19628087828093 0x21fc21580cb10dd 0x9c2043c9b70de6 0x177437988e910fe)) (q (w 0x1e644d284210a3a 0x17e43c285c3071a 0x11bc3c1878d00ba 0x1400080550f26) (w 0x21c3cc40558e86 0x17e43c285c3071a 0x15400080050f1a 0x154024879280ab))) (q (q (w 0x194002878d0002 0x1e40b640018002 0x1e2c1c984bb01ba 0x1624485b1070e) (w 0x108c2bf869d1519 0x44004852501da 0x17bc00284950026 0xd240e185a30bda)) (q (w 0x5540d483650c1e 0x1a4a024c5b10912 0xfac39083cd08da 0x124000405581da) (w 0xabc50586628093 0x184c3f5405d8b62 0x21a4379873e80cb 0x174032851d04e6)))) (q (q (q (w 0x12400086dd12be 0x183c58a89128093 0x3b402ec5b10912 0x1962d88489139e) (w 0x12243dc819f00a9 0x1241a380650b62 0x20f430983f68093 0x15617d8a3d0442)) (q (w 0x20ea032c48f0975 0x9dc05b80990cba 0x1bec4de88af0b2e 0x74434e89b70fbe) (w 0x92c04d860f106e 0x1e602a82ad0eaa 0xfd441d800d0609 0x1a743ef40e980f2))) (q (q (w 0x1c042a1883701d2 0x1d5403c84790916 0x1f2202ac055055a 0x15602a807988a6) (w 0x1ebc2d982a70891 0x126000804900aa 0x5b40a6802901e9 0x62c22d82f702d6)) (q (w 0xbfc28284bb0cba 0xfd40d481750766 0x184c4cd83790042 0x20341bc883d0512) (w 0x343ef405580f2 0x184c457883d04e6 0x1ebc0e889370da2 0x20ec2a388370042))))) (q (q (q (q (w 0x12842038a64801b 0x341fa81a90766 0x26c0e880550a2e 0x151c01088370f5e) (w 0x12440680011076 0x29c3098898801b 0x184c3b04021801a 0x257c309881880ab)) (q (w 0x37400288ee80f3 0x168c2f685ef01d6 0x6a41b28ab500ba 0x34024802100f2) (w 0x1b8424984fc800b 0x8e4248855f0dca 0x132401d84cf09fe 0x8611d8aca801b))) (q (q (w 0xf1432a8447073d 0xcc43d1403b8d4e 0xa8451f885a8093 0x1454585825480bb) (w 0xb8c11b80a103d2 0x1c4dc82fb0f02 0x1fac3dd809b00ba 0x28fc38c80db0ec2)) (q (w 0x1764cc82270542 0x80a03cc2550549 0x882050c3b3049e 0xbec47f812300ae) (w 0x2512053c30306e6 0x16a41308a39061a 0x2b040f286c9145a 0x26c41028a7881bb)))) (q (q (q (w 0xf7c45b8559032e 0x3cc1878269075e 0xe4456085eb05ca 0x9842cf81ab096a) (w 0x29c13e8a8904fa 0x47c25a816501ba 0x21da074c303147e 0x8142d6848d0106)) (q (w 0xba405781b1158e 0x25d408483130442 0x17ac51f83911582 0x78c18184b502ca) (w 0x20e2d980e90502 0x8841748205158d 0xc0c51f8ac1111e 0x9a426d855881d3))) (q (q (w 0x78c2d48261061e 0xd5c04189810506 0x12d41c880dd01d2 0x20e2d98ac1014e) (w 0x21143bf8a8b1075 0x3a62a88000814f 0x15aa075c53f065d 0x1d2076c37d0402)) (q (w 0xf243dc83b30cbe 0x1ebc21587a9075e 0x10a420c87b1084a 0xb544944075880e) (w 0xab41a740ef84a2 0x10e41fa80388213 0x47e0dd8204822b 0x48e12682c71515)))))) (q (q (q (q (q (w 0xc3a09ec37105f9 0x51e00980090022 0x1ae44aa83f1092d 0xdac28484d10c0a) (w 0x13020a6c7030822 0x103c43041658766 0x5ce1df80ff12da 0x5d607f840f0231)) (q (w 0x16dc0ee86cd04fd 0x61e2d782a9110a 0x65e1ab85eb042d 0x2120cfc5bf12d1) (w 0x26f42cf872708ea 0xb842b881c11166 0x23c2042c5f10b62 0x20ddc2d103de))) (q (q (w 0x5e43e041c18a96 0x11c421c857e8387 0x11fc03b41dd8a7e 0x13cc2a6853f0afe) (w 0x153429f857f08fe 0xa7c4fe41e583ba 0xe74392862683d7 0x116c04582f70e9e)) (q (w 0xbfc25d818b067a 0xd0c1138505098a 0x74429f857f0136 0x153c000860f0eb6) (w 0x165c0f281eb0e8a 0x25c42fe83650eaa 0x1d020f7c1dd0a9a 0x1ccc05b87490132)))) (q (q (q (w 0x1d1c12588f904e6 0x1b44457822703a2 0x14fc2bf81ef126e 0x4307875b03a2) (w 0x165c0f587450a9e 0x7742a689710bfa 0xecc19e874e8133 0x7441b287550132)) (q (w 0x183c2a6875b12e2 0x1d1404d854f0002 0x12ca04cc1dd03d6 0x93c262417b82f6) (w 0x6740a741dd8766 0xf3c085845f094a 0x2643af410b8936 0x53e345888e8133))) (q (q (w 0x6762f5859b0c15 0x2641508a3f00a9 0x7ae1d3831680ab 0x1d840f7c6130131) (w 0x2ab424642038bd6 0xa9c041421793fa 0x7bc3b086090aee 0x80c4fe844f0ebe)) (q (w 0x15fc29f875e83df 0x7bc10185b3155a 0x2114382881683df 0x190a101c3af0a8e) (w 0xda43d7422988f6 0x4bc05481308473 0x61e0c38852825f 0x260203ac0750e89))))) (q (q (q (q (w 0x2b0445a80df159e 0x9a62f78a608477 0x9c647288cf0029 0x129213ec1ab0221) (w 0x2bea13fc42d08fa 0x142d8822b04d2 0x1984088426987a6 0xa1615786410507)) (q (w 0x19c2198b070961 0xed405184a10976 0x214c043881700ae 0x50c08883f50c1e) (w 0xfc14282f905c2 0x1ee404d899b0ebe 0xfe134883b054e 0x3d40a981e1160d))) (q (q (w 0x183c0b681710156 0xe2419f812681eb 0x2a1407b83570a0e 0x150c42980810a2a) (w 0x122c23c89a10a5e 0x200439c846107ea 0x2062f584250136 0x2c28a85231089)) (q (w 0xb141d48535032a 0x21c0008559102e 0x214c2c9806700d2 0x20430785fd01ea) (w 0x1ce42f5822105d6 0x1f4c125809b02aa 0x20ec06584250542 0x1ee44cd875f04d2)))) (q (q (q (w 0x19e01f87e9054e 0x28642c684cb0889 0x32c12583bf0032 0xb1400585108033) (w 0x22c57d8243048e 0x10cc252849d0936 0x21c40b8019108a 0x17941fa860f10a6)) (q (w 0x19c42d835b0222 0x1f4c0aa8739059e 0xa9c3dc809b0542 0x1d7c134883b084a) (w 0xbfc01f87e91336 0x129c37688448033 0x7444ea848f0d4e 0xe542b6860d0de2))) (q (q (w 0x214c07b858f0bba 0x2042b0860f0bfa 0xe3c0d481110bd6 0x20ec212801905f2) (w 0x1f4c04d824b04d2 0x1d7c15382a10f72 0x44425c80199336 0x235200cc01907ee)) (q (w 0xe84138403f885a 0x3dc259844a80cf 0x1ee2034c2a1150a 0xb241638001149a) (w 0x442040c0190efe 0x1b7a07ac2a1147e 0x172a093c25510d6 0x165c0a9c2a105ce))))))))) (q (q (q (q (q (q (q (q (w 0x49c2d987b882e3 0x3d40b8885b0b7a 0x1d7c00c877f00d2 0x16bc3f485970e32) (w 0x63402383ec81eb 0xa84087830111d6 0x216c2de81270a2a 0x1ee412a86730c9e)) (q (w 0x1dfc3f481530c52 0x5c638c875f0032 0x4d403980c90a1d 0xad4046821d0432) (w 0x5c416782370566 0x19fc32786a30272 0x93412a866d0ce6 0x155431480010f72))) (q (q (w 0x1ce40a9885b0bca 0x1d7c06384251002 0x20400c877f0e32 0x205a039c7e90542) (w 0x6740cb41718a36 0xef42eb82e705e6 0x184c57580a710b6 0x11a431487b9049a)) (q (w 0xa843f4808100e6 0x1c643af80c7084a 0x20ec3e980190efe 0x49c14b817080e7) (w 0x1bac10487b9002a 0x16a412d826504ce 0x1fa400c877f00e6 0x3d438c875f0542)))) (q (q (q (w 0x2112039c83b0fa6 0x159c14881670862 0x3dc35382010966 0x49c33688170a2a) (w 0x1ee416382551256 0x16a42cf825b0dd6 0xa843f480190efe 0x214c38c875f084a)) (q (w 0x3d604d8126814f 0x223a093c33310b5 0x3d43dc812705ce 0x1d7c03980a700d2) (w 0x1fa441d87d30e32 0x53a039c0190efe 0x24341cb40a7854e 0x22ac0c8818f05a2))) (q (q (w 0x944163816f1522 0x2112093c3bf018e 0x146c40b812701ce 0x109405387b901ea) (w 0x1dfc34b81ab0ebe 0x1cc41d87e90032 0x1a1c16941278bfe 0x17c0318323082e)) (q (w 0x64c1f6815d0036 0x193433c894f04a2 0x177428b862b11da 0x170c20e84690cea) (w 0x278433986a31182 0x12620a7c0d1058e 0x18c03081350d66 0x1860ae815b096e))))) (q (q (q (q (w 0x4c40978a39061d 0xd8c1d28061031a 0xab402c843506be 0x426b814f0ebe) (w 0x16bc2aa83150b5a 0x3dc28b88c10d2e 0x1a8c2e788170a2a 0x253c2ee86bf0c56)) (q (w 0x19cc1de83c1108a 0x2bac091867511da 0x1ce416380d113c2 0x1fa403985c31002) (w 0x643bf84690bfe 0x18641d8127083a 0x1b245268b07042d 0xa9c2ff86970b66))) (q (q (w 0x6409380610f72 0x27f4293821680c3 0x18341238230825f 0x150c52d84a70b02) (w 0x177442280f70a2e 0xb1c06886750246 0x11a420e812f0f72 0x20ec3f480190efe)) (q (w 0x167c2cb80730b86 0x18609380610b4a 0x163437884f50bb9 0x10342e18173051e) (w 0xeb43dc4127877e 0x195445784c9030e 0x1dfc2ee86f10df6 0xefc20685c30032)))) (q (q (q (w 0x179416a81270ebe 0x1fa4128806110b6 0x205a097c83b00e6 0x4bc07c851b0256) (w 0x1dfc16380d10ff2 0x1d7c15681af0032 0x216c2f282d5024e 0x1cc3f4825100c2)) (q (w 0x16cc033412f9076 0xab409787b900cf 0x94441d81270ebe 0x18442d82d50bca) (w 0x13f2093c7e900e6 0x1adc35a861d0192 0x13e410e860513c6 0x23c4077813904ae))) (q (q (w 0x19fc38186a30002 0x19b433985550cee 0x95407e80fb01ee 0x1ce416387f901ea) (w 0xb542f285c31002 0x1d7c21280c7024e 0x643bf8073099a 0x20ec030885b0fd2)) (q (w 0xc7419085c88193 0x21fc12b83c107ba 0x1bc4379867f0caa 0x132416486df01f6) (w 0x296c57d80f7003e 0x11c4176852f0a86 0xa9c2d989fd08c2 0x109406380c90f72)))))) (q (q (q (q (q (w 0x200439c84cd0ebe 0x170c41d80190efe 0x216c16a85e504a2 0x7e3f4807300c2) (w 0x132436f81c91505 0x73c42980f70502 0x1ee42d28591054e 0x1334064801f0ebe)) (q (w 0x7e03985c31076 0x7a033c2ad00cd 0x7e030885b0c26 0x8c01482330259) (w 0x97c1b981df002a 0xb24040800104c2 0xa9c3f480190efe 0x214c54788168047))) (q (q (w 0x1d7c19a830b018e 0x643bf80670106 0xa642d82a70b86 0x1cc41d841d0c26) (w 0x10940284061803e 0x14600c877f018e 0x211450b8a3b12d9 0xbb403d85350a46)) (q (w 0x5cc422407b88c2 0x17b42908337067e 0x1ec4fe85a10b32 0x170c053802905aa) (w 0x109403087e904a2 0x643bf883b018e 0xc2c03980670ebe 0x214c0288817003e)))) (q (q (q (w 0x19c3af883b0b86 0xcd406e402980e6 0xa600f82a70052 0x1462f5819b0c75) (w 0x7d409a81370205 0x249407782b5046a 0x216c2f282d506da 0x19dc00f83ef00a2)) (q (w 0xb1c13a866d0cfe 0x94400c877f01a2 0x1ee441d87e900e6 0x532028c75f0052) (w 0x6dc08084e10a62 0x24940778955046a 0x19dc2f282d506da 0x66c08740618cfe))) (q (q (w 0x18442d86970ac2 0x236409c85dd06fe 0x144422840d077e 0x19dc00f85c31002) (w 0x1bcc33986a30cda 0x344163827510d2 0x1cc12880190efe 0xa43dc883b0fd2)) (q (w 0x142a028c75f055a 0x1a5c42285610336 0x144309812310b6 0x19b433b801f0ebe) (w 0x1dfc06882c704ea 0x1fa403982510032 0x14601487b91076 0xe5c02581bb0c2d))))) (q (q (q (q (w 0x5741a6801b011e 0x11a4460819312fe 0x3d433986a30c56 0x19dc2e189f712ca) (w 0x34416382750cda 0xdfc284406184a2 0x18542c285e70e0e 0xa2c11a80ef0566)) (q (w 0xa52033c25105a2 0x1c1c4228459011a 0x18541ab85611116 0x20639c885b0d2e) (w 0xc7c16c806d0c09 0x2a440f680f9108a 0x179416a836d124a 0x4e403080670102))) (q (q (w 0x14421280f513ee 0x19fc35387030d46 0x9d433686730cee 0xa43dc82c701a2) (w 0x1cc2e18251003e 0x1dfc40087391076 0x90200fc7e90032 0x1b43828605091e)) (q (w 0x1c0c2ee82d9075e 0x9d443486f30cda 0xa61e4842d03da 0x214c1f184c914a1) (w 0x176c10185b1075e 0x14642283c9085a 0xa4215881709a6 0x3e4422842d0792)))) (q (q (q (w 0xb541b689251522 0x19dc2e1801f0bca 0x9d433888870cda 0x94400c877f058e) (w 0x11ec07040298fd2 0x39c01f85910c86 0x205c42283c908fa 0x64203842b0832)) (q (w 0x9fa030c113003e 0xb3c0c6863b0452 0xfc07c87f914ba 0x185201fc3c908fa) (w 0xb4422e40678e12 0x25b40b7819100ce 0x216c030803f108a 0x7c39c89f70052))) (q (q (w 0x19b433b826f0b86 0x643bf82c704ea 0x422014c7e904a2 0x9d433686770336) (w 0x62c2958af4807f 0x128454a83e30602 0x4ac2d883af094a 0x216c49280f900a6)) (q (w 0xfcc15681af007e 0x19b433b80290ebe 0xb1c128801f04ea 0xa63f480190efe) (w 0x6bc1f983af013d 0xab411f82a3009e 0x1dfc062875f035e 0x7c01480b70032))))))) (q (q (q (q (q (q (w 0xfe153823a8053 0x7c014804f8f72 0x14e1d7801e8053 0x1c6400c8ac101e1) (w 0x2114028856680c3 0xd1c00f85dd0832 0x19c4443885b0b7a 0x1fa412a88690de6)) (q (w 0x1c643af80190efe 0x98a028c0290fa6 0x1a40e185a710fa 0x37c3dc80510a2a) (w 0x7c0a9805300c2 0xf8a029c0290fa6 0x165c2d58031075e 0x1f4c00f817900a6))) (q (q (w 0x102442940318052 0x21a437989b70e5a 0x96c37587b904aa 0x643bf85a50b56) (w 0x1c643af801f0fd2 0x214c17a80ec80a7 0x21a437989b70e5a 0x1d7c00c877f04aa)) (q (w 0x1fa415088170e32 0x1ee2030c85b0b7a 0x14c0a980610476 0xa8400f8031102e) (w 0x1ee2018c0290fa6 0xc41a380610c06 0x18601487d302a6 0xa43e980310c05)))) (q (q (q (w 0x286c1e681e680cf 0x14428a8069064e 0x205c0bc80670f72 0x54c018801f00c2) (w 0xfa2028c0290fa6 0x5440b832902f2 0x16ac132826700a6 0x1f4c01880510b2e)) (q (w 0x1c72014c01f0052 0x45c2ee80f901ee 0x44432786f305ce 0x31414b867310d2) (w 0x205c214819304aa 0x14c3af87b9002a 0xa8412d826504ce 0x1fa400c877f0e32))) (q (q (w 0x1bac2cb85a90052 0x7c01f826c802b 0x2bc41094031802a 0x25f443480470de6) (w 0x10a40c98255018a 0x1641064051858e 0x92401480510ebe 0x643bf81c50dd6)) (q (w 0x6fc12f87b90fd2 0x30c07b85dc80a3 0x21a407c88450de6 0x9540628a5d02de) (w 0xab43af84290326 0x1ee415582c700a2 0x643bf825f037e 0x16a4014801f0fd2))))) (q (q (q (q (w 0x543e986eb0b56 0x177419380f680a3 0x211437980c3085e 0x954062816f10d2) (w 0xa400f84290326 0x2cc05686eb0b56 0x1fa400c877f058e 0x14401882610f72)) (q (w 0x362029c0150fa6 0x14c3af82ad00b2 0x7c02880310166 0x14613e80288063) (w 0x1dfc16380230f71 0x2d2011c7e90032 0x268414a869100fa 0x214c2a185610aa6))) (q (q (w 0x1bcc42289b70e5a 0x184c434816f10b6 0x169400f8255018a 0x1f4c028875f0326) (w 0xc440b8427002a 0x1fa437580290046 0x7c02780190efe 0xc601f801e802b)) (q (w 0xf2406181971509 0x1bcc42280f90bba 0x314434816f14ba 0x1dfc214819304aa) (w 0xa400f87e90032 0x1ee404d80150046 0x6ac3af403f8062 0xa4088803f009f)))) (q (q (q (w 0xa40278110807f 0x13542428704809f 0x1cb42d680f7102e 0x17ac1e485cf1612) (w 0x216c42285b10de6 0x314309816f10d2 0x13c214819304aa 0x1fa400c877f007e)) (q (w 0x540118029003e 0x7e01887b90136 0x1744179819d0895 0xa84309885b05ce) (w 0xa400a801f0fa6 0x7e165800a802b 0x26f42388a5b15f6 0x216c30986208047))) (q (q (w 0x1dfa014c0150dce 0x26643e980190046 0xa9c3dc8613002a 0xa740a140238052) (w 0x2a7434182ff059e 0x92c51586f70002 0x1f4c33b88af0c26 0x1b7c4cc86f10df6)) (q (w 0x1ee442980f7018e 0x16c42d985af1076 0x643bf88010046 0x16ea011c5bf002a) (w 0x216c2cb858f05c2 0x1ac53e80848053 0x216c00a85f10032 0x8e00a80230052)))))) (q (q (q (q (q (w 0x1d7c014c0030029 0x48400a40238046 0x260c2b2869e8063 0xb2c458831b102e) (w 0xaec2d5826b151e 0x14e430d8a5b15f6 0x170c23082ed08e2 0x92c00c877f018a)) (q (w 0x109401182250fa6 0x1d7c00a81f91076 0x7fc2a2403f8052 0x21c40b830b0332) (w 0x165c2c7885311ea 0xfc2fe860f0b26 0x8943e985c30be2 0x1ee4014875f0046))) (q (q (w 0xfe00a81f91076 0x4a4422833702e5 0x21c40b830b0a46 0x165c2c7885311ea) (w 0x17c42fe860f0b26 0x92c014875f0b86 0x5401182250fa6 0x205c28a807a809f)) (q (w 0x2bec54782cb0752 0x170c027847114b6 0x92c00c877f018a 0x109401182250fa6) (w 0x1d7c00a81f91076 0xc401f82cf0052 0x5415782830f72 0x26f40b1888e8033)))) (q (q (q (w 0x97415385b3149a 0x5600a85f10032 0x200cc0bb130d 0x150400040238a9e) (w 0xc6115806e8053 0x201fc22b00e1 0x8ac11e4001927e 0x1461158a46809f)) (q (w 0x58a029c22b0739 0x8ac0b040618456 0x3e115800e80cf 0xf62002c22b0009) (w 0x1c6a034c3c3017e 0x1d6a035c70b0e32 0x852036c8411486 0x1c643e5406f823e))) (q (q (w 0x1ce125813280e3 0x1ee06285750f01 0x1fd42148425107a 0xa8431040818226) (w 0x20e44180790faa 0xc5419b820b041d 0x24dc272819f0392 0x15f4045855b048a)) (q (w 0x1b4c443852d0b9a 0x1e04041866d0ce2 0xecc20381590aea 0x57c42a84c90a2e) (w 0x109441e8419108e 0x20408987f50852 0x1fd4423883d0baa 0x44c2148419084a))))) (q (q (q (q (w 0x14f42a48a968103 0x11ac1f24083864a 0x2a5a042c0b7018a 0x25ac0e880e90052) (w 0x2041b18047010a 0x20c42a81790766 0x21e17a83b6810b 0x3140fd846b07cd)) (q (w 0x21c3ea816f016e 0x5e404080850be6 0x7440144085908e 0xd6418a85f301ca) (w 0xecc040809b008a 0xa6041885502f2 0x116040807b02dd 0x144c02282010fa9))) (q (q (w 0xfec1f08a96808b 0xa4042858f008a 0xbba014c84702f2 0xecc2ee851703ba) (w 0x842022c08310aa 0x724023836106ee 0x5bc3ea827b023a 0x18bc45788470102)) (q (w 0x26c02286fb00f6 0xdec0bc83b30102 0x156c2be40298052 0x1864344833b09fe) (w 0x2e452981cd03aa 0x1bcc36988af11d2 0x13242ee86f10df6 0xa41f7815f0a2e)))) (q (q (q (w 0xecc04188550a5a 0x26c402873d068e 0x10428240298102 0x220c11387d4808b) (w 0x14740e88ae880f7 0xa440c80810046 0x20c0e088548107 0x1e043d38034810b)) (q (w 0xd605b80c50706 0x1f541e5816f108d 0x9408740878226 0x21c16d85290542) (w 0x14f41fd8a97006a 0xa404081130a92 0xd604188550b6a 0x7da043c53d0659))) (q (q (w 0xee40ed808b00b6 0x116c0a484730d62 0x11dc57e83eb010e 0x21e2da84370a52) (w 0x1ac426b81db0c21 0x11dc04381450282 0xd2c2ee40878a52 0x1a3c378811b07f2)) (q (w 0x68c33d86770c9e 0x8443ea81ed01fe 0xfac02184ef0812 0x123c57a8af70a7a) (w 0xee404b84bb0afa 0x5a4018807f00fa 0x11dc1c18847010e 0x3143c084370352)))))))) (q (q (q (q (q (w 0x16d404d8113016e 0x10e40c85290a92 0xd040b785730fa9 0x7fc289407f908e) (w 0x127424d808b152e 0xd1425f82410772 0x6f403f842d0792 0x1bcc08b872d01f2)) (q (w 0x9d433988690c9e 0x93429485490086 0x215404280350fd6 0x26c01488190106) (w 0x2b943ea40298102 0x10e065807a806b 0x9c0198035108d 0x21a437985dd0a2e))) (q (q (w 0x215449588190086 0x20f4040809b0a8e 0x104c42340278052 0x206401987d50312) (w 0x26c08989b70a2e 0x1c3c08403018a 0xd62a388548053 0x193c37985dd0052)) (q (w 0xa604d867310d2 0x220c3f589990fa9 0x412021c0c504aa 0x1864323813f0376) (w 0xe5c31986310ca6 0x6c0ae808f0096 0xc1c0528177069a 0x107c46085dd08d2)))) (q (q (q (w 0x20f431e83ed030a 0x193c31586a30de6 0x19cc43480290cee 0x201439e80430cda) (w 0x31401380810136 0x8a013c0070f02 0x9c00387810596 0x1a5c1b24027824a)) (q (w 0x9c00387810326 0x24ac0eb8a148053 0x36c3dd80230596 0xbfc16782270faa) (w 0x64c014883d031a 0xa601380070f02 0x11c421c853f152d 0x1c3c081930052))) (q (q (w 0x10fa013c035004e 0xa625084bb0936 0x241a01ac5971005 0x9cc0114043854e) (w 0x1d9408386fb115e 0x81203dc76909f6 0xa9c53c82fb0486 0x1dbc3b2832b0a5a)) (q (w 0x24dc4ad82730392 0x1dfc03d87690046 0x23a437d88af0ef6 0x2b5203fc1070de6) (w 0x184c02e40818a9a 0x18203fc07f044e 0x14fc01c89af054e 0x26f412e8aad0046))))) (q (q (q (w 0x1fc2f8877f0b66 0x1860e880228073 0x26643a08073072a 0x1fc01c87650006) (w 0x16fc3bd85170efe 0x1c641b34039920a 0xf4c08386fb115e 0x2a62039c2c5049a)) (q (w 0x54449d8aad089e 0x1fe01c85eb0efe 0x279c01780a90301 0x1c6401c83d304b6) (w 0xbc0398764805f 0xbe3bf80230ed2 0x30410c844d03e9 0xdb4077825701a6))) (q (q (w 0x1bec33b867f115e 0x1c3c16281070de2 0x1ce16a80390ed6 0x16c0be81b303b9) (w 0x85453482fb013a 0x1ec1a182a714de 0xdb40f685470ef6 0x1d9408386f10cee)) (w 0x8c017876700e6 0x1dfc3b4807f0f02 0x2f8072 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1098981125765111852),(1,1532057),(2,10536779821),(3,139654151250046),(4,128657491853445),(5,3800484175735572308013),(6,32702415023542671729334193538237551685551069347856),(7,40047618292305990794977370387151323181),(8,128657491853459),(9,128657491853475),(10,240),(12,84628054382817221684649992),(14,881516070392483148202286227462),(15,3800484172986658955293),(16,108203214755541699262930991),(17,1974316),(18,1044945076995088536),(19,139654150995993),(20,544759813796547567840174211168),(22,125358554259597),(23,1098980574129463324),(24,918813498284212269),(25,132504641527910),(26,134702926618778),(27,1261056275853246471),(28,85768819875868),(29,8376927351290867061626189736648754),(30,125357748199527),(31,918820095353978925),(32,13423403111),(33,12550840484),(34,1103514413280321711),(36,98959939239960),(37,1188989885118226436),(38,999917878492004448),(39,128654337433645),(40,9113745517540533289005),(41,75566497644411817416671277),(42,12282167320),(45,900803498022609028),(46,12281954407),(48,132497929576485),(50,990906277969002591),(51,524943100580603235720966021165),(52,12544200349672429297683),(53,3624075271),(54,4624919273912265930484177793638453),(55,8560118012599904305255),(56,117658012532790),(58,98966247776308),(59,1148550411030503520),(60,11364221272378262659097),(64,138004883800092),(68,1878057676241018953),(69,11678236816),(72,702631366697082908),(76,10201333784),(77,974901),(80,8892299027961961300064),(83,17114243168),(88,117658147291287),(106,140203907735654),(109,17047134334),(113,1396149973036736534),(117,132505782353972),(131,25234210844),(133,5071147160726861759024745025863776),(134,819742003801809042),(136,17047617633),(138,1053963823470084124),(145,3579060210200438284317),(148,9076870068534930620518),(153,12214255644),(157,10404346509172259651611),(158,124804368728166),(161,12819325072),(163,128657491853511),(178,1085488469965480032),(183,217903743264660562530653118484),(186,84628017489329074265554952),(189,1144046809993699511),(204,9076870068534930358374),(207,1612349146651205702),(211,12550668432),(212,10805813344),(213,2089113),(214,1085478024403689568),(215,10805780576),(216,10805715040),(218,465525886129820184426455918130229971959824),(220,124825391170226766032961571),(227,8892375595753031909472),(238,1085478021920243808),(242,1148550406331957272),(244,9372031484511957401703),(245,257522057164303102560285827142),(247,135252078166040),(258,819750800901554279),(259,1144046811336056958),(271,1053963823067430996),(273,12550840468),(274,12550856806),(275,1499232),(283,12819292304),(284,14227767348),(288,8191327264458147430550),(295,132506789159014),(297,7971754532725210340484412470247428),(313,1387164214527172653),(328,855785096552431766),(332,6896648207698118955661719977599005),(350,1126002723126591632),(353,596754202436073183732005273696),(367,1148555360107831398),(382,124805442584708),(390,108312768168068),(391,109412279795844),(407,1085496167687946292),(414,531480287071772708),(416,14362935495),(417,16175145062),(418,16577650790),(425,812120101421584147895967424520),(426,74357535088955371765809255),(427,17114783846),(429,1144019321196298385),(434,16778960992),(435,762635143024302555813766381596),(436,14228562004),(442,116558433886297),(448,15495679397067374493708),(458,35667148984234000980934681),(459,2656538328690782707716),(461,1783450743219552262),(465,11363442076524667445268),(468,31435797948633004120645677),(471,14832803936),(472,116561655046169),(473,132505178546272),(476,132505178087520),(477,1126004372997841043),(483,2393581852567609330055355801214996),(491,1044936280364875878),(505,119311307055200),(510,131404995551334),(523,6287802012729674287392267459231748),(542,119310501748832),(544,17046683748),(555,1765436344710070278),(558,1841997538375368710),(561,12544222869320035377172),(568,14832853088),(574,140202699579488),(575,140202699612256),(576,122610244640864),(588,12913288357382577635358),(589,122610245099616),(591,119311038685280),(592,990910679237263456),(593,999920078052524128),(596,990879889489084549),(597,95811097744028966372655110),(599,74357940975869038209417318),(605,999920077515260000),(609,1085495067505188966),(610,8892375593001568485472),(611,837725059920863261),(614,1253472),(621,9408924972660584661094),(622,125359560605799),(628,255046176864330879080394727460),(633,9408924967162623950944),(642,134706349072486),(655,262470491963644309505084358662),(665,108205613116006305171832933),(695,968384433957838950),(703,1053962173263577112),(708,468429892489732132),(718,1010261835289832953430967541780),(738,8560226109433770991685),(740,262470491963644302907209203716),(745,729666712316706905),(753,1148506975220301943),(762,103367511472574634396368969),(765,963886874463207449),(771,1085491768299282534),(780,14499438098204019703812),(782,14647012050793696116740),(783,12148015257),(785,16442490932),(787,1044945625609961617),(790,124826092376219236878999597),(791,3547417),(796,1531272257522393108),(799,8892308039558457909344),(807,3514649),(808,102762421346442267177754649),(809,3219739),(810,15237560108916392214578),(814,132505782616148),(821,3547437),(823,2531609),(826,113944653095951862753304596),(827,3383607),(830,3547447),(831,3383611),(833,11678261344),(842,8191345278856522702944),(843,2056318),(845,900808995714924616),(849,3514709),(851,3383639),(853,12752183477),(861,1026909785281298532),(864,3514721),(866,1053962173935091798),(869,3449189),(873,3383655),(876,810737003167514676),(886,12617996332616766644249),(890,140200014774425),(891,11363649242107526488084),(894,128657693253660),(904,84122707067025),(906,14630592615),(908,1499289),(913,1794261),(917,124826092412248034099478578),(918,1693418337990156313),(990,102266795630643),(1004,5071211541165355067697820354396340),(1016,117661167190105),(1020,2287666511357753344020),(1076,3416373),(1077,3088693),(1084,12349284497),(1087,3416405),(1089,1387141674270367764),(1091,3481957),(1099,31435797948630255207292957),(1108,84628054247696038992486420),(1111,3547445),(1112,100065961246871),(1120,12544222866020157857812),(1128,101167217918100),(1132,1531271707766587412),(1140,3416421),(1144,1396149973036736550),(1145,332152148266247925844697762570082508513316),(1149,107606942200102011332534292),(1157,12580949703387970306068),(1165,132505782370358),(1168,1044940129259872392),(1174,1540282755446382614),(1178,1053963823134998552),(1179,195719982784548),(1188,11363577188362316185625),(1192,102761941677051505598177305),(1195,102762421346442267177754644),(1197,1603338098971418697),(1201,1531274456680013844),(1216,12148048020),(1227,1556663),(1228,1532087),(1236,936859234150260876),(1241,127554490007589),(1246,16376365243),(1254,1053962173263806516),(1255,1099010814994972724),(1257,15705260132),(1263,777463219122592087540249108499),(1264,11363577188362450542621),(1266,819244),(1278,16779018421),(1307,257522057164280584562685919300),(1317,103367511432038939215175750),(1323,8412530538214551486492),(1325,1785956),(1330,4353900032388328259620),(1332,1482912),(1340,127555496886436),(1344,7896030720696392024215),(1352,26296424243129542303260697),(1357,1144036915731415198),(1364,12147916933),(1366,16779215053),(1376,1482915),(1387,1053962173263970376),(1389,11363577188362450542617),(1392,55617266153296536233525276),(1396,3837377679276489744420),(1412,1693418338057461785),(1414,84628386433234242399084569),(1415,1085498367650898065),(1421,73753109063630655013429452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2397741 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1dfa039c5e70e55 0x1bec45782730046 0x1d942d7877b020e 0xbe3b4802f0b66) (w 0x12bc04883450eed 0x2ac17080530f02 0x457083bb015e 0x88c02182a71582)) (q (w 0x17c415785b304ba 0x32c38887408003 0x1843bd4043816e 0x10c13b877f0a8e) (w 0xb3c0a180e301f2 0x1bec45786f10cee 0x10e125802f020e 0x45c16680fb0955))) (q (q (w 0xbfc3bd818d03a2 0x32c13b877f0a8e 0x1c3c3a08367084a 0x22bc15783d30ed6) (w 0x92c08386fb0c5e 0xbc00087650086 0xc542b740018072 0xbc00180008087)) (q (w 0x411287668003 0x13ca000c039005e 0x14b4587402f80ee 0x17f429f86fc8073) (w 0x43ba85b10102 0x9c00a40018efe 0x1f5438c80278ec2 0xb2c002800080a7)))) (q (q (q (w 0x16c410385fc800b 0x2302030c1110d2e 0x1a8c28b82990086 0x278433a86730bba) (w 0x1fac09182c7108e 0x406884690006 0x36c3dd809b000e 0x20f420e84df00a6)) (q (w 0x1334220801500c2 0x10e28e83a8800f 0x132003c007004d 0x1bda013c4a11536) (w 0x21ac37b404d81a2 0x161c27083da80a7 0x1de020840480c3 0x145c03dc5bf14c9))) (q (q (w 0x31c16583c680ff 0x20405389cc8103 0xebc10f811508c2 0x4c00480110bc6) (w 0x145c26d408188e2 0x7942e980810a2a 0x4417e830f0356 0x11c44e980130012)) (q (w 0x206011854d0a7e 0x147428b82df15ad 0x20e2a685eb13a6 0x12017c081005d) (w 0x2ba42c48085872a 0x21e0e885c10832 0x1054021833d0009 0x59437a8ad71236))))) (q (q (q (q (w 0x7440438099035e 0x274c07580830b82 0xbc23e847f0d8a 0x1534011808113fa) (w 0x2c6a017c5eb0a7e 0x10e1d783f30b62 0xecc127843d06b1 0x74419e807b15ae)) (q (w 0x8c01780070b7a 0x44186830f13a6 0x10c32e80130012 0x187c4e640818a9a) (w 0x2060d7854d0102 0x20421081ad15ad 0x4418780430cba 0x10e2a680130012))) (q (q (w 0x16940d4836501e5 0x16cc140898114d2 0x7240e889cd054e 0x174c4e9802300f6) (w 0x2400980110086 0xbf4303407b8a9a 0x240098011061e 0x2141d440818a9a)) (q (w 0x6c402d83d68107 0xa9c53481dd0d06 0x92c041405b8686 0x246c02d80eb03a2) (w 0x2642e9807b0102 0x4c00480110086 0x16f42a6802313a6 0x23ca021c02f000e)))) (q (q (q (w 0x16c41e484c903a2 0x101c1d887f11026 0x21a437985dd0e5a 0x1e62de809900f2) (w 0x1c54021c53f0085 0x20628e8ad680f7 0x32c13b866f02e9 0x1b62041c1d10496)) (q (w 0x264023808300b6 0x6b4362891b06ba 0x1a6c05086070766 0x4f418780230a3a) (w 0x4c0048011061a 0x14fc2a689d30cba 0x4e021851500f6 0x71c2a6808113a5))) (q (q (w 0x4c02185150a7e 0x72009c0430e2a 0x172200ec87f11d2 0x130a021c21b043a) (w 0xd9202dc5150a2e 0xc203dc0130bde 0x1bca018c16d0952 0x103428e85dd003a)) (q (w 0x1ed411c87b10f52 0x1012040c7a50e2e 0xb0c17b810d008a 0x52c0a28149046e) (w 0xee401882ff08b6 0x8c1b7802f0052 0x163c0d484cd00f6 0x11c42f785fd0b2a)))))) (q (q (q (q (q (w 0x89c1ad40458026 0x5ac0b682ff00ce 0xecc25d845b0062 0x8c1b781a9008a) (w 0x17bc23889fd00f6 0xc601784cd0026 0x11606380c50f5d 0x19e41980ff0f91)) (q (w 0x292c4a880570b89 0x16c35386a30116 0x134043866d0ce6 0xefc07f87a10f9e) (w 0xff410840838a5a 0xb401f835d0056 0x16c04589a900ae 0x210416588970016))) (q (q (w 0x19c04187b10f96 0x63425d848f0902 0x151c1b7811d0232 0x402285bd0046) (w 0x1c26680990062 0x11c44fe807b005e 0xecc2be80130bde 0xac313402d8a5a)) (q (w 0x26a41ae803f07fa 0x1204275808b062a 0x1a8c44384bb00c2 0x16c339867103ba) (w 0x225c4f081d10016 0x1ec43e588410596 0x114011854706de 0x133404c80310002)))) (q (q (q (w 0x17bc23889fd00f6 0x14b41d9857d0026 0x18cc16b82528057 0x236400d804b072e) (w 0x1aa433e887f0c72 0x12ec24786ed0d5e 0x22a408b818d0322 0x6e01b85bd01fe)) (q (w 0x123c24080831259 0x19b40ee86a70976 0x1f3c02680870a2e 0x151c015801b0f42) (w 0x402285bd0046 0x1c26680990062 0x11c44fe807b005e 0xecc1a380130bde))) (q (q (w 0x6d200dc02d008e 0x64430082d70d4e 0x22a40b78a910cda 0x14033800b0dee) (w 0x1ebc41b88330f92 0x16f401185470036 0x2640188001008a 0x1ec0178007099a)) (q (w 0x4c2f7847113fa 0x14441401b868e 0x192015c7af0f92 0x1ec428b86ed03ba) (w 0x8c2a383a30f6a 0x2640188001008a 0x11c44fe807b099a 0xb61d980130bde))))) (q (q (q (q (w 0xb43d086f70f9d 0x21a437c85dd0056 0x192c326864f0d4e 0x16f401185470036) (w 0x2640188001008a 0x1ec0178007099a 0x4c2f7847113fa 0xb621285fa8037)) (q (w 0x5ec0f481fd001d 0x151c017852d0066 0x17bc23889fd0046 0x6c1d984cd0026) (w 0x1ec2668099005a 0x3c24d8694801f 0x3e00984710766 0x6e3da88fb0f51))) (q (q (w 0x151c28a803d0989 0x11c403d84cd0052 0x17f2016c00f0026 0x22c420280338b1e) (w 0x117c2628041004a 0x1a0c1e785ef0936 0x11c403d84cd0052 0xd52012c00f0026)) (q (w 0x18bc08b80f90066 0x27f402285dd0df6 0x16f404c83430762 0xc4000802f000e) (w 0x6341e785ef0936 0x11c403d84cd0052 0x94016800f0026 0x42c150863e804b)))) (q (q (q (w 0x4c23885ef0062 0x662014c999004a 0x60c17b824300ee 0x17f417f85930b1e) (w 0x8e404487a8805b 0x177403c86f30f6a 0x2641d885bd007a 0x127c0d3802c8067)) (q (w 0x15e401488b10482 0x117c01283b90af6 0x17bc238849b079e 0x3c01784cd0026) (w 0xee40d88026804b 0x9421f802f00fa 0x9e03d800f099a 0xa604082cb0065))) (q (q (w 0x12842bd85790252 0x16f44fe80230a8e 0xc4000802f000e 0xd0403d84cd087e) (w 0x163c2c9800f004a 0x4c23885ef0bfa 0x8c2a38028805b 0x13342f789fd00f6)) (q (w 0x401780070b7a 0x11c4012800f0062 0xb434185050026 0x4c2f784710bfa) (w 0xb2c4d989488053 0xac08e801b008e 0x22bc317887f11d2 0xf42ee86fb0de6))))))) (q (q (q (q (q (q (w 0x6342bd85790252 0x13c16184a30536 0xd415e845b0162 0x17f42c985970b1e) (w 0xd0401380290286 0x3c1d88025087e 0x16f40188001008a 0x1ec011854706f6)) (q (w 0x4c2f7847113fa 0xbc00384cd0132 0x4e23c8000801f 0x187410e825913bd) (w 0x3a00dc39b0a3e 0x6ac00340258c26 0xa60078014804f 0x17d2015c09306a5))) (q (q (w 0x179c316402d8b82 0xc62e3803a805f 0x1a006c5190019 0x174400340338bee) (w 0xee2e78006806f 0x1a020c357000d 0x158c003404d81aa 0x16e2b48006809f)) (q (w 0x1a030c2e7000d 0x129c003406585c2 0x1de174800680cf 0x1a03cc2eb000d) (w 0x182c003407b85e2 0x206306800680fb 0x2003c609000d 0x68400040838296)))) (q (q (q (w 0x60d28000810b 0x1f201fc155007d 0xd0c094408780b6 0x23e1278b0e8113) (w 0x21615680850605 0x3444ab82cb1215 0x11d4075409183a2 0x1f62049c5b1139e)) (q (w 0x25e2d887230a7e 0x51c008813d0111 0x1042a6853f0012 0x222004c025009a) (w 0x19c2fe83410b26 0x23c0038009089e 0x1f403c80770116 0x9402680410d2e))) (q (q (w 0xdc03080808013 0x1e403b808a8023 0x18401b807c8083 0x78c0ec86ba809b) (w 0x226000808a80f3 0x102045c0610d55 0x1e453c408f90f2 0x1c02d8577040a)) (q (w 0x97c130859f0012 0x27f452d844f04b6 0x210202dc0250b4a 0x2dc2d689630076) (w 0xa9c56088d109ba 0x118423a8451106e 0x9434b89fd14b6 0x188c429800900b6))))) (q (q (q (q (w 0x2c34420409984de 0x16b406b803b0eb6 0xa0426e883700f2 0x2b0423a845111a2) (w 0x27f43e78a5b054e 0x9bc31186970116 0x2404c86a50c5e 0x16e429802500b6)) (q (w 0x1aea03ccac114ad 0xa9c55488d104c2 0x16e02d80791582 0x16c03cc00f10a5) (w 0x96012885280b7 0xd204cc1f10371 0x4c4de80650106 0x279416287e514b6))) (q (q (w 0x279201ac05b0f6a 0x16c3da80350596 0xad401f813a806b 0x167432980a30caa) (w 0x117422b801705f2 0x13dc0f9841700de 0x1f94046805701fa 0x1dc2bc87f911e2)) (q (w 0xf416780650082 0x2c2404080070a2a 0x1bcc004854d00ce 0x296c33b867f0d46) (w 0x19cc434803b10a6 0x92c56d806d0cda 0x26c3fd87310512 0xd403c84290d2e)))) (q (q (q (w 0x16c3da80cb13ca 0x265a003c0270eb6 0x1e00387cf00c2 0x1c41b872314b5) (w 0x1ec0434007804a 0x131c3d140178066 0xa4c5408290804b 0xd620d84e8804f)) (q (w 0x1ba01ec7190f85 0x2642e4403f9242 0x195435185e900d2 0x24dc36386cf00e6) (w 0x28dc190831d04a2 0x12da02bc4c90a2e 0x1ad40258499012a 0x55c15b404b8c66))) (q (q (w 0xe9c1c0405b845e 0xac00d406380c6 0x4d401081cb045a 0xadc159805b02ae) (w 0x255c06780630086 0xf0c33f866b0d46 0x1b3c36585850782 0x256c51b86c70da2)) (q (w 0x6e18c84690992 0x1c64296803f05f5 0x8600a8059055a 0x11a4048858b0069) (w 0x7c01e402b83a2 0x1c6404b401f8f52 0xd634b854d0006 0x16142f3800d0059)))))) (q (q (q (q (q (w 0x10c117805b00be 0x1c419c803103d6 0x33405e80350076 0x1b4c457866b04f2) (w 0x1b1c368867f0d4e 0x7442df84c909ce 0x1efc089806b0596 0xac21388970f92)) (q (w 0x145c0428025003e 0x1ef400380290042 0xe38c80150006 0x7436a868d0035) (w 0xb2421385bf0a2e 0x24c3d7400d84a2 0x12438c87a1001a 0x7c00187170f4a))) (q (q (w 0x44c0148015010a 0xbea001c0070042 0xe00182a9011e 0xbfc040817f0111) (w 0x360198065002e 0x2c002841d00fd 0x160e880550266 0x744002842900fd)) (q (w 0x273c00980ea800b 0xd7402380188027 0x67c01783370b92 0x1b4c264855b0af2) (w 0x177437d862f0de2 0x10200bc5bf0a2e 0x110c00b807d0072 0xc743d4852d01d6)))) (q (q (q (w 0x256c0e581d3062a 0x1c5c264893709ca 0x23a402e87a10f4a 0x16fc28b85dd0de6) (w 0x4c2c780930472 0x163c00687a30d2e 0x1d43a280150026 0x2c3a34005800a)) (q (w 0x1772005c2cb00aa 0x2c21480c500a6 0x12a005c5bf0a2e 0x118c08e88a90c32) (w 0x11a43288b0d00d2 0x74c0498239008a 0x1e9438b89370396 0x1bec317819300ea))) (q (q (w 0x1b0437988e910fe 0x1d1428b8b090df2 0x1400587a10b7e 0x3600380290006) (w 0x14cc0138067065d 0xc042ad804f02fe 0x184150804d0022 0x1bc4369800d006e)) (q (w 0x1a5c2df85171612 0xc002800b0e8a 0x1600a80070052 0x29a417d80010081) (w 0x15c3a44001854e 0x1d5c02881c9077e 0xdd41b484550502 0x15fc560859f0076))))) (q (q (w 0x7bc3a382a7126a 0x16cc556874b0e16 0x22c34b89fd08c2 0x72403f400b8b7e) (w 0x1dc04e8205041a 0x2b0453482fb0082 0x2c214808b054e 0xc00a853f0002)) (q (w 0x600280070052 0x600080090029 0x184c00080230029 0x542a38015001e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h84 h88 h94 h96 h118 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2397741 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4095 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z952 84),Z2220,(R u64 Z3221 64)⟩,⟨(R u71 Z327 71),(R Z1336 u94 94),(R u126 Z2369 126),Z3601⟩,⟨Z512,(R (R u96 (R Z1657 u88 88) 96) u128 128),Z2616,Z3875⟩,⟨(R u71 Z742 71),(R Z1931 u54 54),(R u57 Z2922 57),Z3979⟩⟩,⟨⟨⟨Z61,Z4119,Z61,Z61⟩,Z1054,(R u60 Z2237 60),Z3325⟩,⟨(R u71 Z369 71),(R u96 (R u84 Z1425 84) 96),Z2414,Z3712⟩,⟨Z575,Z1732,(R u84 Z2677 84),Z3914⟩,⟨(R u96 Z796 96),(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121),Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4141,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1171 71),(R Z2275 u124 124),Z3388⟩,⟨Z450,(R Z1497 u94 94),(R Z2485 u128 128),Z3762⟩,⟨Z626,Z1813,(R u118 Z2783 118),Z3939⟩,⟨(R u65 Z847 65),(R u57 Z2070 57),(R u60 (R u57 Z3002 57) 60),Z4037⟩⟩,⟨⟨Z264,(R u121 Z1271 121),Z2329,Z3495⟩,⟨Z477,(R u96 Z1583 96),Z2544,Z3820⟩,⟨Z683,Z1869,Z2833,Z3959⟩,⟨(R u84 Z902 84),Z2159,(R u57 Z3116 57),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1005 84),Z2224,(R Z3258 u128 128)⟩,⟨(R u71 Z332 71),Z1341,(R u126 Z2374 126),Z3644⟩,⟨Z529,(R u37 (R u1 Z1677 1) 37),Z2641,Z3892⟩,⟨(R u71 Z749 71),(R u101 Z1935 101),(R u57 Z2927 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),(R u60 Z2242 60),Z3331⟩,⟨(R u65 Z415 65),(R u96 Z1432 96),Z2424,Z3718⟩,⟨Z593,Z1753,(R u84 Z2686 84),Z3921⟩,⟨(R u96 Z800 96),Z2029,(R u121 Z2943 121),Z4022⟩⟩,⟨⟨⟨Z156,Z4147,Z156,Z156⟩,Z1235,(R u37 Z2291 37),Z3428⟩,⟨Z455,Z1508,(R u57 Z2490 57),Z3776⟩,⟨Z632,Z1822,(R u118 Z2791 118),Z3944⟩,⟨Z864,(R u121 Z2093 121),(R u57 Z3014 57),Z4041⟩⟩,⟨⟨Z288,(R u121 Z1279 121),Z2342,Z3531⟩,⟨Z483,(R u96 Z1588 96),(R Z2565 u58 58),Z3833⟩,⟨Z700,(R u37 Z1880 37),Z2841,Z3964⟩,⟨Z910,Z2167,(R u57 Z3124 57),(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4107,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u84 Z1019 84) u88 88),(R u60 Z2229 60),(R Z3262 u128 128)⟩,⟨(R u7 Z339 7),Z1388,Z2385,Z3658⟩,⟨Z545,(R u101 (R u65 Z1703 65) 101),Z2645,Z3898⟩,⟨Z769,(R u118 (R u101 Z1939 101) 118),(R u121 Z2931 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4131,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u118 Z1121 118),Z2253,Z3351⟩,⟨(R u65 Z424 65),Z1457,Z2434,Z3733⟩,⟨Z598,Z1760,(R u37 Z2719 37),Z3927⟩,⟨(R u96 Z804 96),Z2052,(R u126 (R u121 Z2978 121) 126),Z4026⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4153,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u57 Z1248 57),(R u101 Z2307 101),Z3439⟩,⟨Z459,Z1564,Z2511,Z3783⟩,⟨(R Z647 u69 69),Z1843,(R u118 Z2795 118),Z3949⟩,⟨Z882,(R u121 Z2106 121),(R u121 Z3038 121),Z4045⟩⟩,⟨⟨(R Z298 u69 69),Z1305,(R u126 Z2358 126),Z3568⟩,⟨Z487,Z1594,Z2591,Z3858⟩,⟨(R Z704 u94 94),(R u101 Z1892 101),Z2855,Z3969⟩,⟨Z932,Z2183,(R u126 (R u121 Z3138 121) 126),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,(R u60 Z2233 60),Z3319⟩,⟨(R u71 Z362 71),Z1392,Z2408,Z3670⟩,⟨(R Z570 u28 28),Z1726,Z2650,Z3904⟩,⟨Z788,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4135,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1148 7),Z2262,Z3382⟩,⟨Z443,Z1473,Z2468,Z3754⟩,⟨Z609,Z1773,(R u118 (R u101 Z2736 101) 118),(R Z3931 u56 56)⟩,⟨Z833,Z2057,(R u121 Z2982 121),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4161,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u57 Z1254 57),(R u101 Z2316 101),Z3456⟩,⟨Z470,Z1572,(R u121 Z2525 121),Z3789⟩,⟨Z662,Z1865,(R u118 Z2802 118),Z3953⟩,⟨(R u84 Z892 84),(R Z2140 u58 58),(R Z3050 u124 124),Z4053⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1313 u58 58),(R u126 Z2365 126),Z3574⟩,⟨Z493,(R u96 Z1638 96),Z2601,Z3863⟩,⟨(R u7 Z722 7),(R u101 Z1899 101),(R u118 Z2888 118),Z3973⟩,⟨(R u84 Z945 84),Z2195,(R u121 Z3149 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4096 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,Z2221,Z3231⟩,⟨(R u71 Z328 71),(R Z1337 u94 94),(R u126 Z2371 126),Z3613⟩,⟨Z515,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),Z2618,Z3880⟩,⟨(R u71 Z745 71),(R u101 Z1932 101),(R u57 Z2923 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4120,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1064,Z2238,Z3326⟩,⟨(R Z386 u88 88),(R u96 Z1426 96),Z2415,Z3713⟩,⟨Z583,Z1735,Z2679,Z3916⟩,⟨Z797,(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4142,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1172 71),Z2276,Z3390⟩,⟨Z451,(R Z1498 u94 94),(R Z2486 u128 128),Z3763⟩,⟨Z628,Z1814,(R u126 (R u118 Z2784 118) 126),Z3941⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),(R u60 (R u57 Z3003 57) 60),Z4038⟩⟩,⟨⟨Z267,(R u121 Z1274 121),Z2330,Z3500⟩,⟨Z478,(R u96 Z1584 96),Z2551,Z3823⟩,⟨Z685,Z1870,Z2834,Z3961⟩,⟨(R u84 Z904 84),Z2164,(R u57 Z3117 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1016 84),Z2225,(R Z3259 u128 128)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1363 u28 28),(R u126 Z2375 126),Z3645⟩,⟨Z535,(R u37 (R u1 Z1678 1) 37),Z2642,Z3895⟩,⟨(R u71 Z751 71),(R u101 Z1936 101),(R u57 Z2928 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u60 Z2243 60),Z3337⟩,⟨(R u65 Z418 65),(R u84 Z1434 84),Z2427,Z3721⟩,⟨Z594,Z1754,(R u84 Z2689 84),Z3922⟩,⟨(R u96 Z801 96),Z2048,(R u121 Z2944 121),Z4023⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4148,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u57 Z1239 57),(R u37 Z2294 37),Z3432⟩,⟨Z456,Z1517,(R u57 Z2493 57),Z3778⟩,⟨Z635,Z1828,(R u118 Z2792 118),Z3946⟩,⟨Z871,(R u121 Z2096 121),(R u57 Z3015 57),Z4042⟩⟩,⟨⟨Z290,(R u121 Z1280 121),Z2347,Z3534⟩,⟨Z484,(R u96 Z1589 96),(R (R Z2566 u54 54) u58 58),Z3835⟩,⟨(R Z701 u94 94),(R u37 (R Z1888 u5 5) 37),Z2843,Z3966⟩,⟨Z915,Z2168,(R u126 (R u121 Z3132 121) 126),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1020 84),Z2230,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u7 Z340 7),Z1389,Z2386,Z3663⟩,⟨Z546,(R u101 (R u65 Z1704 65) 101),Z2646,Z3901⟩,⟨Z771,(R u118 (R u101 Z1941 101) 118),(R u121 Z2932 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1123 u88 88) u94 94),Z2254,Z3352⟩,⟨(R u65 Z427 65),Z1469,Z2435,Z3746⟩,⟨Z599,Z1761,(R Z2722 u54 54),Z3928⟩,⟨Z806,Z2054,(R u126 (R u121 Z2979 121) 126),Z4027⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4154 u56 56),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1250 57),(R u101 Z2310 101),Z3443⟩,⟨Z460,Z1565,(R u121 Z2516 121),Z3784⟩,⟨(R Z651 u69 69),Z1844,(R u126 (R u118 Z2796 118) 126),Z3950⟩,⟨Z883,Z2117,(R u121 Z3039 121),(R Z4046 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1310 u28 28) u58 58),Z2359,Z3569⟩,⟨Z488,Z1597,Z2594,Z3859⟩,⟨(R u7 Z707 7),(R u101 Z1895 101),Z2856,Z3970⟩,⟨Z935,Z2191,(R u121 Z3142 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,Z2234,Z3321⟩,⟨(R u71 Z364 71),Z1393,Z2409,Z3674⟩,⟨(R Z571 u28 28),Z1728,(R u60 Z2655 60),Z3905⟩,⟨(R u96 Z790 96),(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4136 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),Z2264,Z3384⟩,⟨Z444,(R Z1494 u94 94),Z2479,Z3755⟩,⟨(R Z621 u5 5),Z1787,(R u101 Z2742 101),(R Z3932 u56 56)⟩,⟨(R u65 Z840 65),Z2060,Z2999,Z4033⟩⟩,⟨⟨⟨Z189,(R Z4164 u56 56),Z189,Z189⟩,(R u121 Z1265 121),(R u101 Z2317 101),Z3458⟩,⟨Z472,(R u96 Z1580 96),(R u121 Z2529 121),Z3791⟩,⟨Z675,Z1866,Z2806,Z3954⟩,⟨(R u84 Z894 84),(R Z2141 u58 58),(R u64 (R u60 Z3069 60) 64),Z4054⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1314 u28 28) u58 58),Z2366,Z3578⟩,⟨Z496,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z2604,Z3864⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),(R u118 Z2897 118),Z3974⟩,⟨(R u84 Z947 84),Z2217,(R u121 Z3150 121),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4101,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,Z2222,Z3237⟩,⟨(R u71 Z330 71),(R Z1339 u94 94),(R u126 Z2372 126),Z3620⟩,⟨Z519,(R u37 (R u1 Z1666 1) 37),Z2633,Z3881⟩,⟨(R u71 Z746 71),(R u101 Z1933 101),(R u57 Z2924 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4121,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),(R u60 Z2239 60),Z3327⟩,⟨(R u1 Z398 1),(R u84 Z1428 84),Z2418,Z3715⟩,⟨Z587,Z1749,(R u84 Z2680 84),Z3919⟩,⟨(R u96 Z798 96),Z2011,(R u121 Z2941 121),Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4143 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),(R u37 Z2278 37),Z3401⟩,⟨Z452,Z1505,(R Z2487 u128 128),Z3769⟩,⟨Z629,Z1817,(R u126 (R u118 Z2788 118) 126),Z3942⟩,⟨(R u65 Z851 65),(R u57 Z2076 57),(R u57 Z3012 57),Z4039⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1276 121),Z2336,Z3501⟩,⟨Z479,(R u96 Z1585 96),(R (R Z2562 u54 54) u58 58),Z3824⟩,⟨Z691,(R u37 Z1873 37),Z2837,Z3962⟩,⟨(R u84 Z905 84),Z2165,(R u57 Z3118 57),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u84 Z1017 84) u88 88),(R u60 Z2226 60),(R Z3260 u128 128)⟩,⟨Z334,(R Z1364 u28 28),Z2377,Z3653⟩,⟨Z540,(R u101 (R u65 Z1692 65) 101),Z2643,Z3896⟩,⟨Z758,(R u118 (R u101 Z1937 101) 118),(R (R u57 Z2929 57) u58 58),Z4005⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4125 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1100 u54 54),Z2250,Z3338⟩,⟨(R u65 Z421 65),(R u96 (R u84 Z1437 84) 96),Z2430,Z3722⟩,⟨Z596,Z1755,(R u84 Z2692 84),Z3924⟩,⟨Z802,Z2049,(R u121 Z2945 121),Z4024⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4149 u56 56),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u57 Z1242 57),Z2299,Z3433⟩,⟨Z457,(R (R Z1524 u32 32) u62 62),(R u57 Z2497 57),Z3780⟩,⟨Z644,Z1834,(R u126 (R u118 Z2793 118) 126),Z3947⟩,⟨Z873,(R u121 Z2100 121),(R u121 Z3036 121),Z4043⟩⟩,⟨⟨Z293,Z1282,(R Z2353 u62 62),Z3563⟩,⟨Z485,Z1590,(R (R Z2567 u54 54) u58 58),Z3841⟩,⟨(R Z702 u94 94),(R u101 Z1889 101),Z2847,Z3967⟩,⟨Z917,Z2169,(R u126 (R u121 Z3136 121) 126),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4109,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u84 Z1021 84) u88 88),(R u60 Z2231 60),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64)⟩,⟨(R u7 Z341 7),Z1390,Z2392,Z3665⟩,⟨Z548,Z1712,Z2647,Z3902⟩,⟨(R Z782 u32 32),(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121),Z4009⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R u7 Z1141 7),Z2258,Z3353⟩,⟨(R u65 Z430 65),Z1470,Z2439,Z3752⟩,⟨Z602,Z1763,(R u118 (R u101 Z2729 101) 118),Z3929⟩,⟨(R u1 Z814 1),Z2055,(R u121 Z2980 121),Z4028⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3445⟩,⟨Z467,Z1566,(R u121 Z2519 121),Z3786⟩,⟨Z652,Z1852,(R u126 (R u118 Z2797 118) 126),Z3951⟩,⟨Z884,Z2122,(R u121 Z3040 121),Z4049⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1311 u28 28) u58 58),(R u126 Z2361 126),Z3570⟩,⟨Z490,Z1598,Z2597,Z3861⟩,⟨(R u7 Z713 7),(R u101 Z1896 101),Z2858,Z3971⟩,⟨(R Z940 u20 20),Z2193,(R u121 Z3143 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1032,(R u60 Z2235 60),Z3322⟩,⟨(R u71 Z365 71),(R u96 Z1421 96),Z2411,Z3707⟩,⟨(R Z572 u28 28),Z1729,(R u60 Z2661 60),Z3906⟩,⟨(R u96 Z794 96),(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121),(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4139,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1167 71),Z2267,Z3385⟩,⟨Z446,(R Z1495 u94 94),(R Z2482 u128 128),Z3756⟩,⟨(R Z623 u5 5),Z1788,(R u118 Z2780 118),Z3937⟩,⟨(R u65 Z843 65),Z2064,(R u60 (R u57 Z3000 57) 60),Z4034⟩⟩,⟨⟨Z247,(R u121 Z1268 121),(R u101 Z2322 101),Z3469⟩,⟨Z473,(R u96 Z1581 96),Z2537,Z3801⟩,⟨Z678,Z1867,(R Z2829 u56 56),Z3955⟩,⟨Z899,(R Z2143 u58 58),(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4055⟩⟩,⟨⟨(R u71 Z320 71),Z1322,(R u126 Z2367 126),Z3579⟩,⟨Z499,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2610,Z3866⟩,⟨(R u71 Z739 71),(R u101 (R Z1904 u69 69) 101),(R (R Z2910 u88 88) u128 128),Z3975⟩,⟨(R u84 Z948 84),Z2218,(R (R u126 (R Z3207 u94 94) 126) u128 128),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1000 84),Z2223,Z3255⟩,⟨(R u71 Z331 71),(R Z1340 u94 94),Z2373,Z3635⟩,⟨Z523,(R u37 (R u1 Z1672 1) 37),Z2639,Z3890⟩,⟨(R u71 Z748 71),(R u118 (R u101 Z1934 101) 118),(R u57 Z2926 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1073 u69 69),(R u60 Z2240 60),Z3328⟩,⟨Z410,(R u96 (R u84 Z1431 84) 96),Z2420,Z3716⟩,⟨Z588,Z1752,(R u84 Z2683 84),Z3920⟩,⟨Z799,Z2022,(R u121 Z2942 121),Z4021⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u71 Z1175 71),(R u37 Z2290 37),Z3422⟩,⟨Z453,Z1506,Z2488,Z3775⟩,⟨Z631,Z1818,(R u126 (R u118 Z2790 118) 126),Z3943⟩,⟨(R u65 Z856 65),(R u57 Z2080 57),(R u57 Z3013 57),Z4040⟩⟩,⟨⟨Z287,(R u121 Z1277 121),Z2340,Z3505⟩,⟨Z480,(R u96 Z1586 96),(R (R Z2563 u54 54) u58 58),Z3830⟩,⟨(R Z699 u94 94),(R u37 Z1879 37),Z2839,Z3963⟩,⟨(R u84 Z906 84),Z2166,(R u57 Z3123 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u84 Z1018 84) u88 88),Z2227,(R Z3261 u128 128)⟩,⟨(R u7 Z335 7),(R Z1365 u28 28),Z2382,Z3656⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),Z2644,Z3897⟩,⟨Z759,(R u101 Z1938 101),(R u121 Z2930 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1101 u54 54),Z2251,Z3339⟩,⟨(R u65 Z422 65),Z1447,Z2432,Z3724⟩,⟨Z597,Z1758,Z2700,Z3926⟩,⟨(R u96 Z803 96),Z2051,(R u126 (R u121 Z2977 121) 126),Z4025⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4152,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3437⟩,⟨Z458,Z1553,(R u57 Z2503 57),Z3782⟩,⟨(R Z646 u69 69),Z1839,(R u126 (R u118 Z2794 118) 126),Z3948⟩,⟨Z881,(R u121 Z2102 121),(R u121 Z3037 121),Z4044⟩⟩,⟨⟨(R Z296 u69 69),Z1288,Z2356,Z3564⟩,⟨Z486,Z1592,(R u118 Z2586 118),Z3854⟩,⟨(R Z703 u94 94),(R u101 Z1891 101),Z2850,Z3968⟩,⟨Z928,Z2170,(R u126 (R u121 Z3137 121) 126),Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4110 u56 56),Z35,Z35⟩,(R (R u84 Z1022 84) u88 88),Z2232,Z3317⟩,⟨(R u71 Z361 71),Z1391,Z2404,Z3666⟩,⟨(R Z569 u28 28),Z1724,(R u60 Z2649 60),Z3903⟩,⟨(R u96 Z787 96),(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4134,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1146 7),Z2260,Z3375⟩,⟨Z440,Z1472,Z2457,Z3753⟩,⟨Z605,Z1765,(R u118 (R u101 Z2732 101) 118),Z3930⟩,⟨(R u1 Z823 1),Z2056,(R u121 Z2981 121),Z4029⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4158 u56 56),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u57 Z1253 57),(R u101 Z2313 101),Z3449⟩,⟨Z469,Z1571,(R u121 Z2523 121),Z3787⟩,⟨Z657,Z1861,(R u126 (R u118 Z2799 118) 126),Z3952⟩,⟨(R Z885 u20 20),(R Z2138 u58 58),(R u121 Z3041 121),Z4052⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1312 u28 28) u58 58),Z2362,Z3572⟩,⟨Z491,Z1605,Z2598,Z3862⟩,⟨(R u7 Z716 7),(R u101 Z1898 101),(R u118 Z2886 118),Z3972⟩,⟨(R u84 Z944 84),Z2194,(R u121 Z3144 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,Z2236,Z3324⟩,⟨(R u71 Z367 71),(R u84 Z1422 84),Z2412,Z3708⟩,⟨Z573,Z1730,Z2674,Z3908⟩,⟨Z795,(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121),Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4140,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1169 71),(R Z2273 u124 124),Z3386⟩,⟨Z447,(R Z1496 u94 94),(R Z2484 u128 128),Z3759⟩,⟨(R Z625 u5 5),Z1799,(R u126 (R u118 Z2781 118) 126),Z3938⟩,⟨(R u65 Z845 65),(R u57 Z2067 57),(R u60 (R u57 Z3001 57) 60),Z4036⟩⟩,⟨⟨Z261,(R u121 Z1270 121),Z2325,Z3477⟩,⟨Z476,(R u96 Z1582 96),Z2541,Z3805⟩,⟨Z679,Z1868,(R Z2830 u56 56),(R Z3956 u56 56)⟩,⟨(R u84 Z901 84),Z2156,Z3105,Z4056⟩⟩,⟨⟨(R u71 Z321 71),(R Z1335 u94 94),Z2368,Z3589⟩,⟨Z503,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),Z2615,Z3868⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),(R u57 Z2921 57),(R Z3976 u56 56)⟩,⟨(R u84 Z950 84),Z2219,Z3211,Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
