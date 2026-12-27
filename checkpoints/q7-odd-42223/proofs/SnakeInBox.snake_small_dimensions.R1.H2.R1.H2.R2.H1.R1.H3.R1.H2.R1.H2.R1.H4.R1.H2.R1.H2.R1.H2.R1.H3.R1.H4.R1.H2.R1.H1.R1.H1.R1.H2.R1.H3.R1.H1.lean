import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2480901 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 56628540137507) (lf 121510330785989) (lf 1007675)) (node (lf 10403094675) (lf 1369121227842879504) (lf 6241820749) (lf 3424565)) (node (lf 84122774184073) (lf 7010609527555859234970) (lf 1892455) (lf 3449251)) (node (lf 10805829785) (lf 15436792007) (lf 1067481769849749676) (lf 10805829785))) (node (node (lf 11074117765) (lf 10920940892388331929636) (lf 48934106587159) (lf 137455464202430)) (node (lf 46731190509573) (lf 12282388627) (lf 14967070879) (lf 3211591)) (node (lf 1269787) (lf 103916399665325) (lf 7047274597) (lf 100066832859176)) (node (lf 8338730055520019054755) (lf 181426532859980) (lf 974947) (lf 8338730055520019054755))) (node (node (lf 110512261243017) (lf 129204361732267) (lf 5973401685) (lf 3449251)) (node (lf 117110136316053) (lf 9002857885867424759956) (lf 122060287901856) (lf 3473749)) (node (lf 121506840682651) (lf 12819292335) (lf 15638241481) (lf 1753174)) (node (lf 55528357404677) (lf 1712209) (lf 2023651) (lf 55528357404677))) (node (node (lf 3288473609) (lf 1062952877763625100) (lf 119311307448473) (lf 3408153)) (node (lf 100615582834835) (lf 9076653869361651925158) (lf 59930162520101) (lf 3359079)) (node (lf 6375858207) (lf 117111478853765) (lf 1941613) (lf 6375858207)) (node (lf 125905424130181) (lf 12470404365078758055954) (lf 974935) (lf 125905424130181)))) (node (node (node (lf 10872832132) (lf 100616656707747) (lf 134704738771093) (lf 2056379)) (node (lf 7748434236364146507923) (lf 3557187619) (lf 14832853205) (lf 3359031)) (node (lf 101715631349911) (lf 9224218816401005428890) (lf 108203214782563847118798918) (lf 3187075)) (node (lf 10805780625) (lf 99135754527523827993837576) (lf 1958123) (lf 10805780625))) (node (node (lf 13221798021) (lf 101716168335497) (lf 103367511432038939215151126) (lf 1126035162746568894)) (node (lf 83418980732527781374738436) (lf 33538661720085) (lf 14967038111) (lf 3457353)) (node (lf 102815008792731) (lf 103916332548268) (lf 7047274537) (lf 125355600674856)) (node (lf 55528088969251) (lf 15705260236) (lf 1007699) (lf 55528088969251))) (node (node (lf 95118293082253) (lf 129204361715875) (lf 5973401625) (lf 3227913)) (node (lf 117110136283269) (lf 1499191) (lf 7181475939) (lf 3490135)) (node (lf 103914654638229) (lf 46734412161093) (lf 1049465172316979368) (lf 117661166649416)) (node (lf 88255274414894044026257412) (lf 14027432081) (lf 2056403) (lf 88255274414894044026257412))) (node (node (lf 5436219409) (lf 7449485359) (lf 14967087323) (lf 3522845)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 13134550210374361710628) (lf 3178861)) (node (lf 10671579287) (lf 125908377182341) (lf 7315693645) (lf 10671579287)) (node (lf 125906229436549) (lf 14698602707) (lf 7986667575) (lf 125906229436549)))) (node (node (node (lf 4630585349) (lf 100617059360931) (lf 134704470204565) (lf 893021)) (node (lf 46730922074131) (lf 3691405331) (lf 14832803997) (lf 3522871)) (node (lf 101715094446217) (lf 33539064504349) (lf 131407143297191) (lf 3441021)) (node (lf 11208532131) (lf 128107668906183) (lf 16040943791) (lf 11208532131))) (node (node (lf 40133852274697) (lf 8560118005452542083208) (lf 9076798002144061571270) (lf 3227907)) (node (lf 99516339626131) (lf 11363464594523139899412) (lf 14967054545) (lf 3244363)) (node (lf 120407194820755) (lf 1564735) (lf 57731139051561) (lf 1490998)) (node (lf 29140078370853) (lf 14832771277) (lf 679987) (lf 29140078370853))) (node (node (lf 918828891648401540) (lf 1417261) (lf 5973286937) (lf 3260687)) (node (lf 30238247673875) (lf 11437512784544503578646) (lf 15504023779) (lf 3318163)) (node (lf 8117288054694580748428) (lf 55530236715013) (lf 7449960547) (lf 126458199326806)) (node (lf 99517413499043) (lf 14027399313) (lf 1728691) (lf 99517413499043))) (node (node (lf 10805715081) (lf 11745452199) (lf 14967070875) (lf 3211559)) (node (lf 963857191877664914) (lf 101716973658265) (lf 130307497681093) (lf 3482023)) (node (lf 14966579351) (lf 1630279) (lf 13429720636300764741676) (lf 14966579351)) (node (lf 8412526040113556504708) (lf 1744981) (lf 16577781975) (lf 8412526040113556504708)))) (node (node (node (lf 10000343173) (lf 1035923583082487970) (lf 9002984002601856041108) (lf 1711434935858593852)) (node (lf 29139004497941) (lf 12148170915) (lf 1826911) (lf 3277119)) (node (lf 7969822190145161576596) (lf 33538661785629) (lf 9076843046387410583718) (lf 109961363914776)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 15973843176) (lf 11476983971))) (node (node (lf 110512261111941) (lf 58827831877675) (lf 9076798002144061472918) (lf 3293443)) (node (lf 99516339658901) (lf 134702591025317) (lf 122060556402896) (lf 3195219)) (node (lf 1286173) (lf 105015911309487) (lf 128108608659625) (lf 126456051843126)) (node (lf 55528894308389) (lf 13758931085) (lf 2007267) (lf 55528894308389))) (node (node (lf 1433745) (lf 846771849111306380) (lf 14564384969) (lf 3277077)) (node (lf 47832447049751) (lf 105015642841255) (lf 15504007331) (lf 3424613)) (node (lf 2214846487) (lf 11953940565911115702276) (lf 16846266603) (lf 2214846487)) (node (lf 95119098552453) (lf 6107603027) (lf 16443416757) (lf 95119098552453))) (node (node (lf 1543675923) (lf 16040583343) (lf 1810525) (lf 3309867)) (node (lf 10330573011789929414664) (lf 1531963) (lf 8707908163813707907236) (lf 3252619)) (node (lf 18144022470681) (lf 179227241136199) (lf 15906676941) (lf 18144022470681)) (node (lf 56627600613411) (lf 12544200349672429731860) (lf 206716105719896) (lf 56627600613411))))) (node (node (node (node (lf 1204357) (lf 56628540203047) (lf 121510330785941) (lf 8255266875)) (node (lf 14161191059) (lf 1466419) (lf 51132995575837) (lf 3473717)) (node (lf 101715094462613) (lf 9224227824150620029098) (lf 57731273482311) (lf 3473785)) (node (lf 88521223381137) (lf 1646665) (lf 1957999) (lf 88521223381137))) (node (node (lf 13221601413) (lf 10920940888539839889416) (lf 48934106488855) (lf 137455464071358)) (node (lf 46732801187861) (lf 12550824099) (lf 1827031) (lf 3227975)) (node (lf 32437673631771) (lf 103916399665309) (lf 57731273498697) (lf 1376296)) (node (lf 1351717) (lf 1794253) (lf 974931) (lf 1351717))) (node (node (lf 756688309946753156) (lf 102815948431523) (lf 48934106603545) (lf 3482023)) (node (lf 99516339626117) (lf 9002839869819446395028) (lf 120960776274080) (lf 3490133)) (node (lf 103914386186389) (lf 12819292319) (lf 15638241449) (lf 1867876)) (node (lf 55528894275589) (lf 184723389906960) (lf 2023635) (lf 55528894275589))) (node (node (lf 5435957257) (lf 1433647) (lf 14564270233) (lf 3490073)) (node (lf 118207768879251) (lf 9076653869361651925142) (lf 59930430971973) (lf 3408231)) (node (lf 10805829783) (lf 125907571875973) (lf 7315742821) (lf 10805829783)) (node (lf 99517413499013) (lf 14430150867) (lf 974903) (lf 99517413499013)))) (node (node (node (lf 1089541) (lf 100617059377319) (lf 134705007206597) (lf 16846250171)) (node (lf 1220629) (lf 3557187603) (lf 14832853149) (lf 3408183)) (node (lf 119307280507017) (lf 9224227823600260169882) (lf 108203214782563847118798886) (lf 3219847)) (node (lf 725166411895472272) (lf 99135754527527676485877768) (lf 1958119) (lf 725166411895472272))) (node (node (lf 1122313) (lf 828755251310133384) (lf 103367511405016791359471638) (lf 3162371)) (node (lf 86321931657363) (lf 1387141674136125476) (lf 14967087321) (lf 3490121)) (node (lf 102814874558611) (lf 103916332548252) (lf 57731273269289) (lf 126455112319016)) (node (lf 29140078338083) (lf 6241755205) (lf 1007667) (lf 29140078338083))) (node (node (lf 112711552868493) (lf 837765199746654370) (lf 5973385289) (lf 3162383)) (node (lf 6641530511650192507012) (lf 30239992635415) (lf 6778806307) (lf 3539287)) (node (lf 103914386137229) (lf 55530505183301) (lf 1925227) (lf 125357748158536)) (node (lf 95119098552483) (lf 14027432081) (lf 2056371) (lf 95119098552483))) (node (node (lf 9731940489) (lf 4228243499) (lf 14832853203) (lf 3178785)) (node (lf 118209782145171) (lf 101717107974313) (lf 13134568224772871192612) (lf 3260783)) (node (lf 12819095707) (lf 954875284611965060) (lf 7315693613) (lf 12819095707)) (node (lf 6641602578041397330052) (lf 14430134419) (lf 2023655) (lf 6641602578041397330052)))) (node (node (node (lf 2483200005) (lf 127005875298467) (lf 9003002018649834406084) (lf 892989)) (node (lf 46731190509587) (lf 3959840787) (lf 14832738461) (lf 3359035)) (node (lf 119307280490633) (lf 4094124085) (lf 9076870068535266394310) (lf 3473789)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 16040960233) (lf 11476967587))) (node (node (lf 40134926082057) (lf 1044936279962468488) (lf 8191327264458147414166) (lf 3252619)) (node (lf 117108525670547) (lf 1387141674136010772) (lf 14967054497) (lf 3260747)) (node (lf 120409073868947) (lf 34638576148527) (lf 7047028777) (lf 109963377180726)) (node (lf 24741763391493) (lf 15906513101) (lf 13651140118577370775602) (lf 24741763391493))) (node (node (lf 918828892453707908) (lf 59926672416811) (lf 14564384981) (lf 3293455)) (node (lf 47830433718291) (lf 11437512780695877238806) (lf 15772459235) (lf 3514795)) (node (lf 8117414157133615939732) (lf 55531042021381) (lf 8255299691) (lf 8117414157133615939732)) (node (lf 125905692565667) (lf 1712273) (lf 9224480056518695862450) (lf 125905692565667))) (node (node (lf 14026940553) (lf 12819226795) (lf 14698569883) (lf 3375401)) (node (lf 963870386419851410) (lf 101717040857256) (lf 134706081079493) (lf 3359091)) (node (lf 14966841503) (lf 56630687899719) (lf 15906726117) (lf 14966841503)) (node (lf 8412526040113757855876) (lf 51132995624981) (lf 16577781943) (lf 8412526040113757855876)))) (node (node (node (lf 11074084997) (lf 1035927981531660455) (lf 9003002017000365523092) (lf 16577847487)) (node (lf 46731190542357) (lf 12148170899) (lf 192420910940190) (lf 3547567)) (node (lf 7969822186296669536392) (lf 4094074925) (lf 9076870068535266164902) (lf 117657945423896)) (node (lf 12013854883) (lf 8560262142083443769480) (lf 15973843152) (lf 12013854883))) (node (node (lf 92919001391241) (lf 10994736874783114616866) (lf 9076798001593970114710) (lf 3326211)) (node (lf 117108525703317) (lf 103915996881045) (lf 999920078052524192) (lf 3375445)) (node (lf 85837127663781805736280084) (lf 12819325111) (lf 15638257865) (lf 1523770)) (node (lf 55528088969221) (lf 15906611405) (lf 2007251) (lf 55528088969221))) (node (node (lf 1433759) (lf 1062952877763674276) (lf 14564384921) (lf 3211543)) (node (lf 10256632915856673923090) (lf 100617327796375) (lf 15772442787) (lf 3457381)) (node (lf 4228128799) (lf 117111747322053) (lf 16040943787) (lf 4228128799)) (node (lf 125905692598437) (lf 5704933395) (lf 134705476960436) (lf 125905692598437))) (node (node (lf 1812111379) (lf 1071961176664260774) (lf 6241869909) (lf 3309873)) (node (lf 10330573015638421454856) (lf 94905178124558541550665770) (lf 9003056068993060733092) (lf 3375481)) (node (lf 18143888220177) (lf 127008023060679) (lf 15906676909) (lf 18143888220177)) (node (lf 30239724216359) (lf 12544182333624451366932) (lf 2056315) (lf 30239724216359))))) (node (node (node (node (lf 1335429) (lf 10847144912193109418018) (lf 134705007239381) (lf 2056427)) (node (lf 10403111059) (lf 3691421747) (lf 6241820701) (lf 3506485)) (node (lf 119307280507029) (lf 9224227824150620029082) (lf 61029808365639) (lf 3506553)) (node (lf 10805813401) (lf 40136939708425) (lf 201218077835310) (lf 10805813401))) (node (node (lf 11074183301) (lf 10920940892388331929608) (lf 52232641372183) (lf 137454927200446)) (node (lf 46732801122309) (lf 12550824083) (lf 14967038111) (lf 3342663)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 57731273498665) (lf 109962437656616)) (node (lf 24741763391523) (lf 1925325) (lf 974899) (lf 24741763391523))) (node (node (lf 900812294115631236) (lf 129204227498147) (lf 5973401673) (lf 3514795)) (node (lf 117108525670533) (lf 9002857884217955877012) (lf 1859683) (lf 3359063)) (node (lf 121506572230797) (lf 860289795624386718) (lf 128108474212521) (lf 1884262)) (node (lf 88253503491431971867082756) (lf 14027432137) (lf 2023603) (lf 88253503491431971867082756))) (node (node (lf 3288604689) (lf 3288719399) (lf 977398781112287384) (lf 3522841)) (node (lf 100615985504407) (lf 9076626847213796245654) (lf 13134568226422340206660) (lf 3457383)) (node (lf 12819112095) (lf 125908377247941) (lf 59930565189677) (lf 12819112095)) (node (lf 125906229502117) (lf 14698586323) (lf 7986798679) (lf 125906229502117)))) (node (node (node (lf 1409359877) (lf 127005338443943) (lf 121510330671253) (lf 16846119099)) (node (lf 15944596496403) (lf 3959873587) (lf 121510733455517) (lf 3473719)) (node (lf 88520954912905) (lf 1548349) (lf 108203214755541699262988326) (lf 3391869)) (node (lf 1335331) (lf 99135754527527676485861384) (lf 16040911023) (lf 1335331))) (node (node (lf 22541666164741) (lf 1044936279962468516) (lf 103367511432038939215052822) (lf 3187075)) (node (lf 99516071190675) (lf 1387141674136125460) (lf 14967087313) (lf 3162443)) (node (lf 120407060603027) (lf 103916332482716) (lf 7047258185) (lf 1409068)) (node (lf 55528357404707) (lf 7315497029) (lf 811091) (lf 55528357404707))) (node (node (lf 95118293049477) (lf 1053937981860438178) (lf 48933972287513) (lf 3211535)) (node (lf 7822230220957683957892) (lf 11437260579116744491030) (lf 7181492323) (lf 3211615)) (node (lf 121508719730837) (lf 55531042054213) (lf 7449976939) (lf 126457259802696)) (node (lf 99517145063587) (lf 1712329) (lf 1859795) (lf 99517145063587))) (node (node (lf 10805715085) (lf 7449468967) (lf 16846135515) (lf 3244321)) (node (lf 118209782210711) (lf 101717107974297) (lf 13134568226422339960868) (lf 3285391)) (node (lf 14966579355) (lf 1026932878649892996) (lf 59930162339885) (lf 14966579355)) (node (lf 8412526040113757855906) (lf 14698569875) (lf 2023639) (lf 8412526040113757855906)))) (node (node (node (lf 4630683653) (lf 127005875364007) (lf 8117540287063797563540) (lf 761917)) (node (lf 46732801122323) (lf 12282405043) (lf 121510330736797) (lf 3391803)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 9076870068535266394278) (lf 3383707)) (node (lf 12013838499) (lf 7969930299079227113608) (lf 16040960209) (lf 12013838499))) (node (node (lf 9740205143287027277828) (lf 1044936279962452104) (lf 9076798002144061571222) (lf 3260675)) (node (lf 117110136283283) (lf 99517816152213) (lf 14832836817) (lf 3342667)) (node (lf 981871590655615122) (lf 34638576148511) (lf 15638257893) (lf 117659958689846)) (node (lf 55528357437477) (lf 14832738501) (lf 2023669) (lf 55528357437477))) (node (node (lf 148437157003280) (lf 59926403964965) (lf 119311441764553) (lf 3326223)) (node (lf 30238650343447) (lf 11437512784544503480342) (lf 15369789603) (lf 3375461)) (node (lf 8117414157133615939724) (lf 11953868503918762827780) (lf 7181459499) (lf 8117414157133615939724)) (node (lf 125906229436579) (lf 1728595) (lf 16443547861) (lf 125906229436579))) (node (node (lf 14027071633) (lf 16040452267) (lf 16846119067) (lf 3457321)) (node (lf 1253401) (lf 101717040758936) (lf 9003074085041039229124) (lf 3391859)) (node (lf 8191210140627843104918) (lf 179226167279687) (lf 15906726061) (lf 8191210140627843104918)) (node (lf 1368103) (lf 46734814781461) (lf 16577650871) (lf 1368103)))) (node (node (node (lf 13221568645) (lf 1035927981531652258) (lf 9003002018649834291348) (lf 16040845503)) (node (lf 46730922074117) (lf 12550856883) (lf 14967070935) (lf 3178821)) (node (lf 7969822190145161576584) (lf 4094074909) (lf 9076870067985174806694) (lf 126454038577176)) (node (lf 15235080355) (lf 8560262142083443753096) (lf 15973810384) (lf 15235080355))) (node (node (lf 110511187435657) (lf 96218878664867) (lf 1777753) (lf 3350935)) (node (lf 99516071190661) (lf 6936804533563976614036) (lf 122060556402848) (lf 3391829)) (node (lf 88521223397525) (lf 12819325103) (lf 15638257833) (lf 1638472)) (node (lf 29140078338053) (lf 14832738445) (lf 2007219) (lf 29140078338053))) (node (node (lf 11678236816) (lf 1062944631225090188) (lf 14564368585) (lf 3227927)) (node (lf 10256777031044749778962) (lf 105015642742935) (lf 1053968771944571042) (lf 3506533)) (node (lf 4228112407) (lf 125907840344261) (lf 15772442795) (lf 4228112407)) (node (lf 99517145063557) (lf 6107619411) (lf 2023543) (lf 99517145063557))) (node (node (lf 5570224147) (lf 26941189365801) (lf 51133398294557) (lf 3375413)) (node (lf 10330573015638421438472) (lf 94905178124558541550665754) (lf 9003074083391570215076) (lf 3408249)) (node (lf 1297054836638056464) (lf 14362935495) (lf 15906480301) (lf 1297054836638056464)) (node (lf 56628003282983) (lf 12544200349672429617172) (lf 1007723) (lf 56628003282983))))) (node (node (node (node (lf 1335443) (lf 96218610196643) (lf 134704738771141) (lf 2056411)) (node (lf 14161240211) (lf 3959857203) (lf 6241755165) (lf 3522869)) (node (lf 88520954929289) (lf 9224227824150619963546) (lf 56631493189671) (lf 3539321)) (node (lf 10805813393) (lf 99135754527527676485877828) (lf 16040943847) (lf 10805813393))) (node (node (lf 13221666949) (lf 10920940892388331913224) (lf 103367511432038939215151174) (lf 135255903944894)) (node (lf 83417800140907063963435012) (lf 1482805) (lf 1826975) (lf 3408201)) (node (lf 87421711769747) (lf 103915996946589) (lf 7047274569) (lf 117659019165736)) (node (lf 29139809902627) (lf 1925339) (lf 1007715) (lf 29139809902627))) (node (node (lf 95117487743109) (lf 129205167038635) (lf 48934106505241) (lf 3547567)) (node (lf 117110136348821) (lf 9002857885867424645268) (lf 6913040483) (lf 3473751)) (node (lf 121508719730843) (lf 1613893) (lf 15638012073) (lf 116561655005256)) (node (lf 88255274378863047984037892) (lf 1712333) (lf 2056419) (lf 88255274378863047984037892))) (node (node (lf 5436088337) (lf 4228259887) (lf 1794139) (lf 3277083)) (node (lf 118208171548823) (lf 9076653869361651826838) (lf 13134568226422340206628) (lf 3539303)) (node (lf 14966595743) (lf 117111747289221) (lf 7315742765) (lf 14966595743)) (node (lf 125905692565637) (lf 14295916691) (lf 7986798647) (lf 125905692565637)))) (node (node (node (lf 2483101701) (lf 127005875314855) (lf 134705007206549) (lf 1007725)) (node (lf 29138736029715) (lf 3691405347) (lf 14832804045) (lf 3506487)) (node (lf 101715631349909) (lf 33539064504365) (lf 108203214782563847118569510) (lf 3416479)) (node (lf 2617548835) (lf 114912455614661) (lf 1958063) (lf 2617548835))) (node (node (lf 22541666230281) (lf 1044928033423917192) (lf 119311441649815) (lf 3195139)) (node (lf 117108257235091) (lf 1387137825643986964) (lf 14967087265) (lf 3195211)) (node (lf 120409073885339) (lf 103915929829532) (lf 7047258153) (lf 1474612)) (node (lf 55528894275619) (lf 14027432133) (lf 811059) (lf 55528894275619))) (node (node (lf 112711552966797) (lf 1053944579064422562) (lf 5973385241) (lf 3244303)) (node (lf 1237015) (lf 11437512784544503578662) (lf 6913024035) (lf 3244383)) (node (lf 6936696433977169445004) (lf 46734143692805) (lf 7315742763) (lf 125358553464916)) (node (lf 125905424130211) (lf 14027399313) (lf 1859763) (lf 125905424130211))) (node (node (lf 14026940557) (lf 7449600047) (lf 14832853147) (lf 3178789)) (node (lf 819742003801809042) (lf 101717107875993) (lf 128108474425509) (lf 3309935)) (node (lf 12819095703) (lf 1026937276964839556) (lf 7315497005) (lf 12819095703)) (node (lf 8412526037914533249156) (lf 981902380739747986) (lf 2023607) (lf 8412526037914533249156)))) (node (node (node (lf 4630814725) (lf 819750800968704162) (lf 9003002018649834406036) (lf 7315628093)) (node (lf 15944596496389) (lf 12550840499) (lf 995415378645057692) (lf 3211583)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 8781695141208057757862) (lf 1245208)) (node (lf 15235063971) (lf 8560226109437932765320) (lf 130857723298000) (lf 15235063971))) (node (node (lf 92919001325701) (lf 1400875) (lf 9076770979996205891734) (lf 3285391)) (node (lf 86321931657349) (lf 134702859493557) (lf 14564335777) (lf 3244369)) (node (lf 981886983952621714) (lf 1432179320012783646) (lf 128108608659657) (lf 125356540198966)) (node (lf 29139809902597) (lf 15906480325) (lf 2056437) (lf 29139809902597))) (node (node (lf 1302673) (lf 103915460059301) (lf 119311441764505) (lf 3178773)) (node (lf 47832447000599) (lf 105015777091751) (lf 15772475619) (lf 3391845)) (node (lf 8117414157133615890572) (lf 11953940561512800755716) (lf 16040960235) (lf 8117414157133615890572)) (node (lf 99517413531813) (lf 5839167571) (lf 16443547829) (lf 99517413531813))) (node (node (lf 936836693155217544) (lf 12819226791) (lf 9224371956933029675162) (lf 3522857)) (node (lf 10330573015638421454868) (lf 101716906541208) (lf 9003074085041039229092) (lf 3539315)) (node (lf 1318945) (lf 179227241021511) (lf 130307900350637) (lf 1318945)) (node (lf 30239321546787) (lf 12544200349672429731908) (lf 974937) (lf 30239321546787)))) (node (node (node (lf 10000375941) (lf 1384489) (lf 1761367) (lf 137455464202462)) (node (lf 46732801155093) (lf 12282388643) (lf 1827035) (lf 3342661)) (node (lf 7969822190145161560200) (lf 4094009373) (lf 1908841) (lf 1277980)) (node (lf 15235113123) (lf 876635) (lf 15839592656) (lf 15235113123))) (node (node (lf 110512261177481) (lf 102816082665643) (lf 48934106603593) (lf 3416479)) (node (lf 117108257235077) (lf 9002857885867424759972) (lf 122060556337312) (lf 3424597)) (node (lf 88521223397517) (lf 12819325087) (lf 128108608430249) (lf 1736788)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 2056439) (lf 55528894341157))) (node (node (lf 1187857) (lf 1062952877763674252) (lf 14564368537) (lf 3375385)) (node (lf 87421443301523) (lf 7010591510958326464662) (lf 1876069) (lf 3539301)) (node (lf 6375596055) (lf 125908377215173) (lf 9224444023324234498218) (lf 6375596055)) (node (lf 125906229469349) (lf 5839151123) (lf 974951) (lf 125906229469349))) (node (node (lf 10134659219) (lf 26941055115281) (lf 6241869853) (lf 3391797)) (node (lf 88520954929301) (lf 94905178115550791936065562) (lf 9003074085041038983332) (lf 3424633)) (node (lf 10805829789) (lf 15436677319) (lf 130307497500845) (lf 10805829789)) (node (lf 56628540153895) (lf 119311307530437) (lf 1007707) (lf 56628540153895))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb423a9c35f0825 0xb3a3aac4290b62 0x1d5e0ff850b0b5e 0x1d6629e820f0465) (w 0x1d6e30286070751 0x1bf43aec70f0cfd 0x1d8638786fc8ebf 0x18ee000863d0c75)) (q (w 0x125a3b1c6410d01 0x1bf42fc4765874e 0x18c437c86b08ecf 0x1af23b4c0010742) (w 0xa14156476b8e1e 0xfa61f4843a8edb 0x18c23b7c6f10db5 0x1932318c0010c66))) (q (q (w 0x402a862f0e16 0x1dc60cb84dc8c67 0x1b82344c7150d11 0xfb42e947738e2a) (w 0x1dde34486fa8eeb 0x1c323bcc3d3097d 0x64c127470d8e1e 0xab23bdc26104be)) (q (w 0x1914361477d850e 0x1dfe3b187108c8b 0x13da3c0c1b90555 0x8723c1c57b03ca) (w 0x6fc155421d8332 0xaaa3c3c31b0f0b 0x18f432a47898362 0x1956352863d80aa)))) (q (q (q (w 0x179c28585af05a5 0x1bce37985b28f17 0x1723a6c5290e99 0xf9c20b478d8312) (w 0x1914342478f815e 0x19fc38786608f23 0x1e561f184308f27 0x1d223cbc6470d0d)) (q (w 0x122c1d447498892 0x142a3cdc4930f33 0x5ac23b479d83fe 0x1e861f184348f3f) (w 0x1bea3d1c2a10011 0x1c0437f47a58ee6 0x1a4632386908dff 0x13ea3d3c3e3086d))) (q (q (w 0x3c21ffc5cd07fe 0x1ea617082e502de 0x1b623d5c2f10e45 0x2bc00446d98e02) (w 0x1ebe1e684c28f5b 0x1ec6263852109d1 0x1cba3d9c3cd0735 0x1dac37e47b585e2)) (q (w 0x17e23dcc3fb0f6f 0x2b416047bb8f6e 0x17b421a47bd8536 0x13543d684188f7f) (w 0x105a3d6c5d50b9a 0xa6415f47c187ca 0x1f160e682be8f87 0x1b5a3e3c70f0dad))))) (q (q (q (q (w 0x191c33447618ec2 0x1f2632186828cd3 0xb9a3e5c16500b9 0x1bc436047cd8b8a) (w 0xa1416747cf8db6 0xaba3e9c5e30fa3 0x1e5c15747d5850a 0x82414f82e48faf)) (q (w 0x17541af84fa8fb3 0x1f763d887428fb7 0x22389c6f10e25 0x182418547df8412) (w 0x1f8e32187028fc3 0xb123f2c1d70469 0x9cc02e47e783a2 0xa9415180088fd3))) (q (q (w 0x1fb6121825a8fd7 0x130a3f7c20b00b9 0x1fce1e687f188c6 0x1fa23fac5cd082d) (w 0x1fa6182830902ca 0x1e8a3fbc2430611 0x17b431147a3853e 0xc6c39647f98946)) (q (w 0x1ff619f805c8ff7 0x77c16147ff867a 0xce619c83029003 0xe82401c3210609) (w 0x135427b46af8d5e 0x201e1af84f4900b 0x10d219cc23f0671 0x1c0435f480987aa)))) (q (q (q (w 0x1672405c7110d7f 0x16c41fd480d8b1e 0x203e04f844d055a 0x18e1c48063070d) (w 0x1392408c3d70851 0x18ba2a6c54d0aa2 0x131c27348138e16 0x18b435683a0902b)) (q (w 0x15cc26984f48c5b 0x161c26b8512902f 0x206e2c5859c9033 0xdf240ec4a30c3d) (w 0x144c30f881f8946 0x20862c585eb0eb6 0x17540f0836909f5 0xd7c29b84fa9047))) (q (q (w 0x1c2432b482589a2 0x2a600080a90c56 0x194632886ed0d31 0x7ca32bc31b0555) (w 0x1b120f6c1ed000a 0x27c15941f38e2a 0x209e3af82aa8d33 0x20a629281ff0441)) (q (w 0xaf615e85bd058d 0xb1e2f381ff059d 0x1e8a415c0e905c9 0xb9408c811d0032) (w 0x6043c6482d81d2 0xc3c14387888303 0x18642d384e68f1b 0x190c38886db105f)))))) (q (q (q (q (q (w 0x190634086830c82 0xb3a331c6d30cc5 0x1aca199c1fb0666 0x89a31bc3a10c6e) (w 0x151c2cf46b38366 0x20ce29385f89063 0xfea41ac5df0896 0xcc07e4837813e)) (q (w 0xb8a41dc44d1073 0x16b41fd483d81d2 0x131c272483f89d2 0x1af436b883e9083) (w 0x1ac635883a08daf 0x168c27487cf07f5 0x18fc37e85f90b42 0x14d427b463f8dae))) (q (q (w 0x210e0f282c48daf 0xf5c2fc87b707f1 0x83c17047b78bc2 0x190e3218674908b) (w 0x4da3f1c7e30ce9 0x209c2fc413782da 0x209e263850882db 0x1992326c64d00a9)) (q (w 0x1c4c36d46478c8e 0x1c4e1b9850c8ccb 0x211e06b85e905a1 0x8923d4c2090f51) (w 0x202c1fc484983ea 0x1f2433a480b8c32 0x1f262d883f88ceb 0xd34420484b855e)))) (q (q (q (w 0x1df6189877c9083 0x18ca3eac1b90fa9 0x195a426c0d501a2 0x16a41fc484f850a) (w 0x1334267876890a3 0x186433284e6899b 0xb82332c5ab0b5e 0x16ec20e48538b7e)) (q (w 0x27c07e4415882a 0xb0c2e88418883b 0x9dc3e548558bb2 0xb4a3e5c2e505c6) (w 0x1e4c1564857850a 0xc84162485981fa 0x155c2ce485b852e 0x1ad635a83a090bb))) (q (q (w 0x217e156879107f1 0x1c400c810d0085 0x17ac26c85d2821b 0x17ac2c5851290c3) (w 0x21961b8842690c7 0x3e2324c6f90c91 0x18ac000486781ae 0x142c3a2462b8e12)) (q (w 0x1452434c5830b16 0x16e4435c58b0a76 0xc4c158486d8b6a 0x163428a486f850e) (w 0x21c62da85b9041a 0xe72439c57b04c1 0xff40158875868e 0x1b4c33086c3083a))))) (q (q (q (q (w 0x27c33f86850e1e 0x17bc19d8622883b 0x21de39d87310c12 0x1a14156877d050a) (w 0xf5c1fc86c30da6 0x11e422c84ab0e82 0x107243cc09f089e 0xf3443c84c102ee)) (q (w 0x1c3c37e85f90a3e 0x1d042d184a30cfe 0x1b4c36183f907ae 0x113c23c809f0d0a) (w 0x20841e38596883b 0x149c3a284d10b16 0x15ac3a1841d0e7a 0x17e430c851f0ac2))) (q (q (w 0x1b0c1fc85a30b52 0x1c0436986fd0e22 0x19fc34086850e1e 0x11e418d844f013e) (w 0x188c256859e90f3 0x150c30485ef0676 0x1cc43a187230ac2 0x6fc0d8873b1016)) (q (w 0x1df42d585b1050a 0x27c43c82ad0566 0x21e623c831b089e 0x187a431c4d110c5) (w 0x10c41bf875b0b16 0x17b41e683c7096a 0x16942d1885e90f7 0x21fe2a084f490fb)))) (q (q (q (w 0x13e2440c3d70855 0x187a27fc4ff0b72 0x165c27b84ad0b6a 0x1d0c2a1857309a6) (w 0xa1442787870346 0x122c1d485890eb6 0x149c3a247878926 0x165c1e6873d1042)) (q (w 0x147c2c4857309a6 0x118c43a84ea9043 0x1cf42d383cd0082 0x6fc2b5852d0c32) (w 0xc6c28f88210e86 0x208625184c089d7 0x110439e8741079a 0x13ac2fc843d0896))) (q (q (w 0x1bc437e87110db6 0x1a04341870f0e02 0x6141d487870cfe 0x1c5c23c84930916) (w 0x1d92275c5e310f2 0x116c41043a5874a 0xf5c40687410302 0x1b6e2fc83f90a3e)) (q (w 0x20343b2c1810981 0x1cf43a085470946 0x1b6c21e844b0882 0x21ec1eb87408db7) (w 0x125c225846b07f2 0xf341e384ad0e7a 0x1b4c37e86c30db6 0xab433f86850e1e))))))) (q (q (q (q (q (q (w 0xa14275871f0146 0xfc438b87310bc6 0x13ae43c831b08f2 0x16fe31385bf0c49) (w 0x1bea312c03b00ed 0x83c416462783e6 0x17842ef87410e8a 0x17443e5478785de)) (q (w 0x3a408e84350312 0x1cf43a080410946 0x17bc21e844b0882 0xd04311480d85de) (w 0xf4c1e3805d0eb6 0x1b1421484990982 0xf5c1fc86bb0e2a 0x33c07480e50e82))) (q (q (w 0x17bc08f811d0116 0xd041a1805c8d8b 0xb8407087de9043 0xdc3d1882105c6) (w 0x1f7e17785ef0076 0x172c02e80e505c5 0x20842df86230b1e 0xb74115482d8bde)) (q (w 0x14c00f8021022a 0x187c2c483a90916 0x18941de875b0c46 0x1b1425a84ab105a) (w 0x1f7c17785ef08f2 0x12bc0c4882c8043 0x203417782510042 0x10d42e882e48043)))) (q (q (q (w 0x116c25180e9041e 0x17842ef87410e8a 0x1c5c17785ef0042 0x1c5a010c87909d6) (w 0x20d439e44b590f2 0x13ae29a85410e8a 0x18642b5874309ea 0x1c3c38086fd0e22)) (q (w 0xeec3c6867f0d02 0x18243ad873b076a 0x11e42e385b70bf6 0x17ee01087230636) (w 0x14a438f80a30f6d 0x162c1d487450926 0x1d0422084790b12 0x188c31084a308d2))) (q (q (w 0x17ec39185ef0fbf 0x162c3a2482d8042 0x14a443dc59710eb 0x177c0b648838a3e) (w 0x162c2608745087a 0x13ac2cb48858c3a 0x1d0c1e98883110a 0x1c4430c85610ad6)) (q (w 0x1a0438787010dfa 0xa1c300878d0cfe 0xcec41081810e76 0xc6c23c882d0682) (w 0x8425a87230362 0x187c13c8180896b 0x17b425186230982 0x110439e8741079a))))) (q (q (q (q (w 0xea2275c43d0896 0xeec2b9882d88d2 0x17ac2c588830c3e 0x1d0c39e8745079a) (w 0x5b429785330a52 0x6c42f1828509d6 0x1c5c39187310bf6 0x12d401088790636)) (q (w 0x12d628f859c8043 0x1caa275c74d0e49 0x13ae27585330a4e 0x1ca22fdc2850f11) (w 0xea2395c1bf0362 0x167c3a6c3bb0aae 0x38408a48798b3a 0xb8407287ee910f))) (q (q (w 0xf5c1fc488985c6 0x76c26884f89117 0x1bf436186da89f3 0x107438786d30e2e) (w 0x28c156867f0d0a 0x21e4245871f063a 0x10d236dc479079a 0xfd427440e381c6)) (q (w 0x1fac18443f58b5a 0x1b6a0a2c04d028a 0x151c39882850bc6 0x1b84434859a8db7) (w 0x131c157867d0e2a 0x1d0c3a281b903fe 0x21a614285410a76 0x167a33ac6750441)))) (q (q (q (w 0x21a62f183cd10d2 0xc7438f85750f31 0x1d0c0dc82af0c82 0x21a42b083bb0af6) (w 0xa14010872d08f2 0x1e662c4859a855f 0xf341d488698aea 0x28c38f84930916)) (q (w 0xabe010872d055e 0x1d0c2bd83cd1105 0x1b6c39182af0a5e 0xabe010872d0e62) (w 0x178c29781b902d9 0x138c30c46db850a 0x17e41fc83fd0b52 0x1b4c37e87110d86))) (q (q (w 0x1a04342870f0e02 0xa142f182ad0cfe 0x125a271c31d0146 0xef43bd488d8272) (w 0x14ec40d488f8afa 0xef402484969123 0x15f42cd43bd80ee 0x17842f18734892f)) (q (w 0x224e14282c68e6b 0xc0618385cb0601 0xc1e19b865100a9 0x10ce21985c30871) (w 0x10e62bd81db09fd 0x15432587090cd5 0x19462c585988c97 0x182c12f83250289)))))) (q (q (q (q (q (w 0x15d4192879b048e 0x1a4c17d41458f36 0x1bec2af8715046e 0x187c2fc83310b82) (w 0x1664256851f0b7e 0xc4c2c4857510d2 0x1d6c0a2873b0c02 0xa142f184930f36)) (q (w 0xd1c27c8722828b 0xff428f85330e8a 0x1bf436185f9106a 0x1a142bd870f0da6) (w 0x138c15687430cfe 0x51438f831d0146 0x1cf42f182850896 0x51615784790e62))) (q (q (w 0x20d2157c3d310d1 0x14b42fc44e38dfa 0x840a2872c89f3 0x19ae2bd84fe828b) (w 0x21a61d883bb0b35 0x5143cd82af1041 0x22562c48620855f 0x124c0a285ef0eb6)) (q (w 0x1d02157c2af0f36 0x17742f0878708b6 0x1e6e020811e8f0f 0x51244bc0e90865) (w 0x13843a148998676 0x1a142a1850910de 0x1c54369859f0dc2 0x202c35d86c30ac2)))) (q (q (q (w 0xf5c1b9858307f2 0x1cf43a0861f0a4e 0x12ac231845b08da 0x1d6436283bd0e8a) (w 0x28c18e847907a6 0x1e1c17786010e3e 0x51440685ef0076 0xef639d83f1055e)) (q (w 0x1aee0a288211132 0x1d1428f85610ca1 0x1c4441a85f90c32 0x1c3c380873d0dfa) (w 0xab433f8681083a 0xa1c23c844f10fa 0xd040c0441d8c02 0x220c0d188848ca3))) (q (q (w 0x8dc2b0859b04b6 0x1c441e982fb0c32 0x1c5438088210d26 0x1c8c156867d0d02) (w 0x107438b86510d76 0x1cec19582870c02 0x51423c82a71132 0xabc38f80a3063a)) (q (w 0x12b431146518662 0x82400480470c4a 0x182417182e101c2 0xef4177829d0bde) (w 0x962023c1450ca2 0xb6c1278115003e 0x76401b822b0416 0xa7414f87a30656))))) (q (q (q (q (w 0xa9c17780471112 0x17bc32883f1074a 0x1eda00fc145055e 0x12b43a088790a3e) (w 0x182431187f908d2 0x17bc227841d0e76 0x51438f831d0146 0x764115404788f2)) (q (w 0x222417387a3020e 0x7c0c081890416 0x1944023871705de 0x7e0a282af0bde) (w 0x18243ad832b111d 0xeec2c7859a808f 0x1f7c3ad80470762 0x19441f883a5054e))) (q (q (w 0x1c8c0a282af0bde 0x1f24156401f803e 0x1c3c34386bd008f 0x41e38386fd0d36) (w 0x3b417141158bf2 0x7c39641458bea 0x9140d0401f8042 0x37c1f680888043)) (q (w 0x37e12183028113 0x12e2157c7150de5 0x128c1e682db88b2 0xe9629985f885cf) (w 0x1ab438486e90ae1 0x16bc27343a18742 0xef62e385148763 0x1a4a1f6c4d50341)))) (q (q (q (w 0x1dbc276441d8e2a 0x91412d45718e06 0x18960ff8222848b 0x2328c34d0711) (w 0x6dc318462f8c5e 0x18a233fc28b0512 0x196a340c5ef0c12 0x10a2343c0011026)) (q (w 0x144a349c3d701ae 0x12f2356c5f106f6 0x131c28546bb8946 0x876138821c8d7b) (w 0x1a02361c5d51049 0x14f443846818676 0x1b862eb87828d8b 0x205219cc29d0671))) (q (q (w 0x110c34946e98a42 0x1bce22087b68d27 0x2380c2ef1111 0x18e400046358c6a) (w 0x18e632780548003 0xf8202ac65300a9 0x1bd42d943e18d72 0x16ce37b85b28c9f)) (q (w 0x1b92329c6f10d51 0x1b4c35546a98de2 0x1ae636986c88d57 0x193a34ac70f0d29) (w 0x1a6c33b464f8e1e 0x18be385862e8cef 0xf8234dc70b0d5d 0x1be435143e18e16)))))))) (q (q (q (q (q (q (q (w 0x197637c865c8d47 0x18d2357c6ed0dd5 0x1b4400046358dda 0x15636880548003) (w 0xea2349c5e90d25 0x15d41d44247848e 0x71a368c25f0d93 0x18c433786b10ad2)) (q (w 0x4cc00441c78c56 0x145c2e0851a8267 0x4cc15283088a2f 0xb4228dc60d0012) (w 0x174420d46d3850a 0x172420c46e58b7a 0xa8c18446eb8b6e 0x146e237860d0a36))) (q (q (w 0x106a376c5d509f9 0x18c2378c3bb076e 0x1d4a37ac2890516 0xf4403b46f78baa) (w 0xcec3f04077807a 0x134c2e946f9853a 0x17c41bf47098baa 0x1c6a385c433086a)) (q (w 0x1c62387c44508a2 0x1a2a387c70f0e92 0x16e43fa47158eba 0x45c11481188e33) (w 0x7d416980cf0453 0x8bc088822c8e37 0x16dc2e484168223 0x5a404280f28e93)))) (q (q (q (w 0x13dc1db836a8ea7 0x694111475989f6 0x1ae4215478383ee 0x7dc426468f8d1e) (w 0x173421846b983f6 0x433c823a8f0f 0x8ee29886508003 0x194614c81d1057d)) (q (w 0x174a33cc09f0559 0x131c28647b7832e 0x1f262f381ff0a4a 0x1f7e31c86a306ed) (w 0xff23f0c2770431 0x33c07c47f58ed6 0x204e0da84e6901b 0x13a440ac7c70d4d))) (q (q (w 0x149427348258712 0x1aa43414871898e 0x21fe1ae887e90fb 0x5f2441c1e30579) (w 0xeac1fd464b8c96 0xa5417a488587f2 0x1432444c2c5057a 0xcc111488f899e)) (q (w 0x88400782249133 0x226e0d484e6801f 0x204244ec2870cf1 0x7d428548118bc2) (w 0x9fc113489f85d2 0xcd619a82d09143 0x128c3bc88210b7d 0x228e26a84fc8ef3))))) (q (q (q (q (w 0x22960d281f70441 0x2294318802d0d65 0x229601880fc8d67 0x1d1a44dc4cb1135) (w 0xf641fb48a788a2 0x22ae03280fc9153 0x1cba140c67b0501 0x6ec41f467b8626)) (q (w 0x20fe3e3876b06a6 0x17cc26c82130a29 0x18c2457c53b115b 0x187a458c6b10996) (w 0x1432459c5890c0a 0x35419a48b58b5a 0xa341994335851a 0x22de26484e48667))) (q (q (w 0x3e245cc3cd1121 0x9a4110415982b2 0xf6c32748bb84da 0x1a7c1ab42938526) (w 0x22f6264881286af 0x1d1245fc3db07f5 0x16ec27a48b99172 0x48c0bc813a9183)) (q (w 0x4ee2a882ae8247 0x1b022a8c4431115 0x1354370488b8ca6 0x13942d683f69187) (w 0x231e0f2866a918b 0x1422464c56b1025 0x13d42cb84c50b06 0xe241c583470782)))) (q (q (q (w 0x232e29583730bca 0x23362dc85cd0831 0x117c3cac4a30f29 0x233427d48cf8bda) (w 0x216a468c5d506be 0x125a469c5d90182 0xa4431744978796 0xf7c3b4428f851e)) (q (w 0xbb417248d587ba 0x159445e48d7852a 0x26418882ac917b 0xb404b80fc91b3) (w 0x1bac1da874891b7 0x23761e384c28dd7 0x9c1b648df891e 0x238e20988e1882e))) (q (q (w 0x143c472c6a90d19 0xdd2473c1ff058e 0x142c28481fd0caa 0x1d743b5880e8cab) (w 0x9360cc824c901f 0x93206fc2a301bd 0xf141df424d84e2 0x18bc350837491d3)) (q (w 0x1e463c882ac91d7 0x105a476c3690011 0xa6447648ef8ba2 0x215616188550536) (w 0x23b614c82eb0f51 0xfda478c2af0cf9 0xb4a3e7c4e50f9e 0xa143c048f38e2a)))))) (q (q (q (q (q (w 0x23d61b985088f03 0x1422438c1b910e1 0x16b428448f78ee6 0x23ee1f1841291f3) (w 0x105a47ec3d7084d 0xed41b748ff8182 0x5c403f80ee86df 0x36a21bc4370862)) (q (w 0x222c1c640db80f2 0xacc33f82ac9117 0x24061d882aa8cff 0xfda360c6a90d81) (w 0x241637189038ed6 0x20562728815070d 0x3e4048809d0c5d 0x35c1b98880920f))) (q (q (w 0x6a43b449098bce 0x16c421541a98ac6 0xb4c2d7850c9217 0x1b2c36386910d52) (w 0x239428646a98bce 0x10ac2d885ad05a6 0x35c22383730d52 0xebc1b546a98bce)) (q (w 0x7ec0fb86328d8f 0x1b2e366849a8c67 0x1862366c3730859 0x1c343b583f70b52) (w 0x243e3e38766921b 0x1ba2488c7a50a1d 0x24560da8913921e 0x218a403c5d5100d)))) (q (q (q (w 0x135c35648638a6a 0x6e427646ad8b0e 0x24660df816c922f 0x13a248dc1af0c61) (w 0x46a48ec2ab0b5e 0x139a48fc11f02c6 0x1a741aa44e78ec2 0x1f8c2fc43558c56)) (q (w 0x1e9a3f1c2210d3b 0x248607485f508ae 0x2462264c4c91161 0x22c62f182850632) (w 0x16942d784e70bf1 0xfec2d684e489cf 0x9162ba82449233 0x1bca3d7c45d0f5d))) (q (q (w 0x178c0b649238146 0x7543e14925850a 0x9dc0d047c38bae 0x1f3416f492784e6) (w 0x1f3614b880285bf 0x200e001800703dd 0xac22a8c4850aa1 0x6408e43b18762)) (q (w 0x84c17249298232 0x161c28e492b853e 0x5a4078492d89ae 0x24be01f823481e3) (w 0x22498c0410469 0x220cdc19b0536 0x24d620b8933816a 0x167a3e2c2990f89))))) (q (q (q (q (w 0x78411a4937876e 0x3c201cc0391273 0x6ac31840f1810a 0x24f610782e49277) (w 0x8d245ac8b50855 0xa7c3d441d983b2 0x105c1da836c8f53 0x77400443b58832)) (q (w 0x1744161493f839a 0x23124a0c3e7127e 0x186438886bf0db2 0x121404d880a8d7f) (w 0x9c1b5494387ae 0xd2c1a88768928b 0x148c2638712928f 0x252638686188e27))) (q (q (w 0xfda3d4c0070f51 0x1fc004488b9116 0x1fe2098417004e 0xe4621d83910869) (w 0x252e2e085b509ed 0x7cc3b988f90855 0x253629586a891f3 0xd461a881c309d1)) (q (w 0x12244a7c48f0751 0x25360ff894c92a3 0x9bc1898061060d 0xaac110822301b2) (w 0x19dc16987d10a16 0x1b7c34487730f2e 0xa140dc84e90daa 0x36629284c703fe)))) (q (q (q (w 0x3ca3e8c0710089 0x774161491f923e 0x1d624aac0bd12a7 0x16ca2e0c5b50b82) (w 0x255e42385b38d22 0x1ab24acc1990431 0x110440846ad8a76 0x21fe2bc887e9023)) (q (w 0x207236bc4d10dad 0x151401c495b8bda 0x210629188408073 0x242246cc28711b1) (w 0x175442a4909887e 0x23b600388ec90ab 0x1fa49ac5d91269 0x179447c407f8b9a))) (q (q (w 0x239e2f388e691f3 0x1d523abc5e70ead 0x16e403f47558bd2 0x23062e688c080ff) (w 0x1862071c3eb01c5 0x1dfe300886f0efe 0x212a437c57309ed 0x181444a484b8ed6)) (q (w 0x15ac1a686be912b 0x1bbe02a86ee8d7f 0x1c1a4aec02f01f5 0x112c48c47d78fae) (w 0x257e2968919869a 0x1ba240dc5351035 0xecc2cc49618ede 0x19c410243b38b3a))))))) (q (q (q (q (q (q (w 0x27441f42058c5e 0x18343f587f68ce3 0xb023fbc325025e 0x15fc1d4483f852e) (w 0x97c2be86d08aff 0x258e02487fe8da3 0x15fa4b2c285108d 0x17a406c457f8aee)) (q (w 0x90c4b186d081b3 0x1619280050fee 0x37a368c7610f61 0x1619280050c12) (w 0x29404a868701b5 0x16bc2d082ce81b7 0x1e4e3c980f68d0f 0xb323d8c01f0e7d))) (q (q (w 0xb4a166c2d50b4a 0xafa068c29101a2 0x258434142d585d6 0x258603c82d28fef) (w 0x10ea4b1c1b90445 0x15c42fc4967819e 0x16022b8c44b069a 0x7fc166496984a2)) (q (w 0x175c0f2885a92d7 0xd4324863892db 0x19262fa883c806b 0x20f614a82ed0581) (w 0xb0a4b7c1b10565 0x85a4b8c29505da 0x2f415e41998332 0x25ce1f38008842f)))) (q (q (q (w 0xe524bac1d503d2 0x175c421410d821a 0x25de1b984269087 0x1a9210bc1dd042d) (w 0xa41b649798c76 0x20de1a6883692f7 0x1bda4bec3710711 0x9c20b497f88aa)) (q (w 0xc7438f49818826 0x26161b384149307 0xa8c4304987818a 0xf8c4bf48618c12) (w 0x20de226883692ff 0x167a4c4c58b0a29 0x57407d498b8782 0x263e2c7805c931b))) (q (q (w 0x208431186210952 0x26461b084148953 0xf244c9c48f0971 0x181430388210752) (w 0x114c2c5895b0b7e 0x178c39885df0e8a 0xf262f087410946 0x12e431183cf1041)) (q (w 0xdec22c84310b92 0x1cc42ef87450bba 0x17843a084a30bc6 0x26561e4873f003e) (w 0x1cec0bb867b10b1 0xcc2c586810ef2 0x27c00f89950e7a 0x1cc425183c90e7e))))) (q (q (q (q (w 0xa9c2d287450e82 0x17dc2f185e10bbe 0x17de2c5895a8793 0x261a1e4c3c90e45) (w 0x13542e94495892a 0x1de63b084e88d03 0x1d2a1b2c3650751 0x203242cc5330a5e)) (q (w 0xd9427d480d8066 0x14e4268898889f7 0x177c2f087508a73 0x19ee33d873a8ea3) (w 0x1d024c3c2a70c12 0xa9c33d49958bc2 0x19ec19d87f88cf7 0x1cc24c3c987132a))) (q (q (w 0x261e4c389978bc6 0x14fc1bd87870a31 0xef44ad453f88b2 0x1e1e0458414877b) (w 0x22b426b895100fd 0x177429e84530a2a 0x162c2f08741041e 0x128c22983e30f7e)) (q (w 0x1fe2f083c90e82 0x229a1dec53d0779 0x14e43a14515889e 0x14fc322873d106e) (w 0x1d0433c84a30d0a 0x83c2f0807f0e7e 0xf242d185a50bba 0x162c1de407f930e)))) (q (q (q (w 0x1fe03f8996877b 0x1fe03f85df0e89 0x8aa1e4c0ab0011 0x14e601b811b004a) (w 0xd9201ec03d00b9 0x624260453f8e12 0x10d42e484a9079a 0x116c251843306fe)) (q (w 0xec02e44a981d2 0x1c2608c811f01ce 0x1662106c20d00b9 0x79c37648378a7a) (w 0x15dc37648a786d2 0x261e03f8716915b 0x3a43df85c90bed 0x261c3a087310946))) (q (q (w 0x1c5a4c3c5e30bc2 0x1fc4c3899508b6 0x178c2548738930f 0x177403f871d0ea2) (w 0x2203fc9870bbe 0xed2254c0b50192 0x7762ec82c303ba 0x222eec5f31255)) (q (w 0x2238ec0ad017a 0x256239cc1d503d2 0x1dac023475184e2 0x1f8446b40478eba) (w 0xb7e3f782de8fc3 0x1f2a1aac3ad06a9 0x1fbe08d811900e2 0xe4a495c5f501d2)))))) (q (q (q (q (q (w 0x23224acc35f0a82 0xfba4c3c4c70a4a 0x15141cc43ef88e6 0x224cac04106be) (w 0x38408d4997817e 0x7340044999815a 0x3042ec82c312aa 0x194e329870292ab)) (q (w 0x25cc1da43898712 0x176416181cd03be 0x73602080370182 0xbbc0e6899912a9) (w 0xd3436841cd852a 0x1ce416246d1906a 0xd4c27447038bae 0x25e64bc837686a7))) (q (q (w 0xdb21e4c0b70791 0xd9420d499b8046 0x267e0ff8712933b 0x1fb21a9c1bb06a5) (w 0x7fc35e47ed83a2 0x1dd615287748d7b 0x220a073c0e70865 0x5ac09a4433817a)) (q (w 0xf5c1ed80dc826b 0xc0c09a830882d7 0xc0c24a8246826b 0x17241f283e70012) (w 0x125600283250ba2 0x25f2441c0af132d 0x8c611885190056 0x2245fc095117d)))) (q (q (q (w 0x85e3e287bd042e 0x23ea3e2c521104d 0x77c0ee482791c2 0x25541f381dd8586) (w 0x17644a048e18182 0xa6c05682c29283 0x2543c888be92ab 0x25f605f87ac8f23)) (q (w 0xd7c36189750831 0x1834305899c92eb 0x1d7442549978b92 0x267626984f69097) (w 0x26861ec83db0249 0x268e0fa802b045d 0x10d213ac2750ef5 0x167a075c3eb01d6))) (q (q (w 0x8c1b543eb8af6 0x1dee0ea880486d7 0xc2a402c5f31089 0x10fc4bb48458102) (w 0x151c3d9443f87ae 0x1723d9c4630082 0x8b2497c547125e 0x26962a3892f0416)) (q (w 0x216a4d3c0330449 0xa1433c49a983c6 0x20ae2fa882a9357 0x1724d6c5d71111) (w 0xa2c15640ed81da 0x66204ac095135f 0xee44cd419984e2 0x1dee2eb877a84e3))))) (q (q (q (q (w 0x1b4a075c5f501d5 0x17541ff46d380fe 0x1fb619087ec87ff 0x1c4a4ccc2ed1331) (w 0x179421f47138bca 0x1dfe189877e887f 0x267a1dec5ed0779 0x149435e499b8bd2)) (q (w 0x85e17882168d7b 0x5b23c8c28b0f21 0xbc4470416d80fe 0x25d62ea897491c3) (w 0x77248ac5251229 0x17a44ab41dd8bb2 0x1af62f386bc92af 0x2452470c5d911c1))) (q (q (w 0x14b42b849158bbe 0x267e01e83948ae3 0x216a043c08707dd 0x67c26e43ef83ae) (w 0x17cc49e419f8aba 0xbac402455d85d6 0x24f62b484e4900b 0x1d2e29385210e95)) (q (w 0x26c605e81e90585 0xed602080370769 0x16ce26385b3058d 0x1c563c087151125) (w 0x10524d9c0290011 0x26424dac369017e 0x25f44684991817e 0x1f6e1af85450fb6)))) (q (q (q (w 0x22437c4d310dd 0x211a4bec9810166 0x15f42cf490b9216 0x26de06281569303) (w 0x242a4bec97d082d 0x242e06b868903e6 0x13fa4dcc60d06c9 0x6446849bb8af2)) (q (w 0xe4c03980430036 0xbd200cc35f0732 0x23dc37d401b83ae 0xa54176864880e7) (w 0x234602087e48733 0x16723bcc5af0ef1 0x11ec45448f78a8e 0xbc42a388d09153))) (q (q (w 0x26ee1ae89ba91a3 0x18c437a81ab0cad 0x2940de82b28deb 0xa1c478877c937b) (w 0xdae1dc836a91e3 0x13921dcc61707f9 0x22a426484e90352 0x26fe17589a48353)) (q (w 0x1d622adc55b0499 0x7a416249c18bae 0x1e4e06b87929387 0x1bf21e5c3cb1301) (w 0xf641fc47f58fea 0xb1400d82c09303 0x2716273816c8037 0x14b42fc87611231))))))))) (q (q (q (q (q (q (q (q (w 0xa540eb82d48ec3 0x15e42a0859685ab 0x126e0af849a938f 0xe5a478c60111e1) (w 0x5941a249c9807e 0x242e2f4890a9397 0xe4621d839106fd 0x1542418c3d11061)) (q (w 0x1e942fc45518136 0x1b0636085508f4b 0xd342fc880f0df9 0x203e03f844f0a5a) (w 0x211a4e6c0d712d5 0x246a4e7c5f90eee 0x1e4c3b6491b8386 0x1e5622987948f27))) (q (q (w 0x25f421b886106fd 0x25fc2f683e3082e 0x21864d182d2886f 0x62a4bfc1cf0459) (w 0xd7c33549a380ea 0x1aea4e8c54703b6 0xa9442246bb88a6 0x26762bb899c908b)) (q (w 0x173c15088230011 0x274e2bc859e9047 0xdfc1e9820d0779 0x1aec17384b902c6) (w 0x17b43ca88b312a2 0x114c25183e30f7e 0x12e40b189a2841b 0x128c1f187bf0d76)))) (q (q (q (w 0x1bbc2c2416388a6 0x177c3d28712877b 0x56c4c646bb888a 0x89e0dc822682b7) (w 0x17841b985270a19 0x6440ca82e08ddf 0x77c2a182348f2b 0x268e2b58914931b)) (q (w 0x1eda361c7390d85 0xbac4a947b78eb6 0x162c28e4953852a 0x1cb40da87228b17) (w 0x247c08d49d58e86 0x162e2f5858a923f 0x14b43a288630e85 0xb9c3a048638a4e))) (q (q (w 0x218a4ecc73d13af 0xfaa431c73d06fa 0x11440b643eb8a86 0x216a4eec52d13b7) (w 0x1ba24efc5d9016a 0x2d449f49e18ad6 0xe8c1d3858093c7 0xe9e1be858a8747)) (q (w 0x1d141d385eb10d5 0x1c8c38b8449122a 0xe9e3a087430ad6 0x182c09a416382c6) (w 0x162e228873c8b03 0x1d142d086ad0bf2 0x1b6437f86e91192 0x18041d386190e22))))) (q (q (q (q (w 0x12244a885810e76 0xc7c297816308f2 0x1c8c38f87170ad6 0x2d406380c10e86) (w 0x7440c981970e5a 0x278c00481d50322 0x68c15d82b5016a 0x74c0044163804a)) (q (w 0x944c187fb0166 0x260a15ac1630e5e 0x940e580090166 0x1d0215dc1630e5e) (w 0x11442228717119e 0xaca2c0c5f9074f 0x1c1c36cc797056a 0x14d439e837f0b02))) (q (q (w 0x22c0d1851f0a82 0x16060b1872f00fe 0x1cbc04581a30db1 0x26241bf46d982c6) (w 0x13540c888cf0bda 0x1c5c3a080af0012 0x1c1c2fc8451088a 0x9439e85330db2)) (q (w 0x58c397858100fe 0x146c3bf873a8db3 0xea41f286f708f2 0x201c0c985610ae6) (w 0x11843d6800910fe 0x9404581a3015e 0xd7c2c081630e5e 0x21fc2b983a88dd3)))) (q (q (q (w 0xd7c2e683e51182 0x1cec0c9851a8dff 0x15cc3bf81eb0752 0x21fc40385610af6) (w 0x1cbc012808b0346 0x146e23c858102c6 0x14a4284858312b5 0x171c26887450702)) (q (w 0xdc437b851b098a 0x19f43b9845d0032 0x22c0d182b50566 0x1ba40b1872f00fe) (w 0x160439186d90dfe 0x146e2448878856b 0x218c22e86f7079a 0x8343a084490bf2))) (q (q (w 0xacc3ae86fd00fe 0x2cc38b871f0632 0x1cb40048083015e 0x160415a81db039e) (w 0x1cbc012808b0346 0x17ac4c4408382c6 0x27843a2853d056b 0xacc2c0c6830ede)) (q (w 0x65c39683190db3 0x2438f81910396 0x22c0d180af0176 0x1cbc0418743004a) (w 0x22e443146e982c6 0x1d0422485f90a42 0x1d7437e820d841a 0x68c15d86ff8566)))))) (q (q (q (q (q (w 0x20c3a1807f0116 0x1ba438b81630e5e 0x1b663fd86d88577 0x1cb40f88191032e) (w 0x9404581a30576 0x58c39780830e86 0x112424889d6832f 0x14bc4ee85f90e7a)) (q (w 0x1c5c39d828700fe 0x1d7437e80bb000a 0x237a0f8c08b0566 0x128c3db843501fe) (w 0xaee0ca83e30bda 0x1fcc46f84030f6d 0x1c543a24403832a 0x9ec44887310662))) (q (q (w 0x624087858f0f96 0x1cbc20180ff0302 0x6540c9819102c6 0x108c16940ff879a) (w 0xa143e481ff021f 0x17bc2f587310e8a 0x1d04222873d01fe 0x14bc2fc843d0576)) (q (w 0x1dcc37e81f10196 0xacc33e875d0d12 0x1fc012808b0346 0x19ea07fc1630e5e) (w 0x3fc0f8c983000a 0x1d0c07fc1630e5e 0x940f781ed0e46 0x58c04181971006)))) (q (q (q (w 0xacc2c0872c8107 0x244c181910396 0x22c0d180af0176 0x16e40b1872f004a) (w 0x65e04185d50e86 0x6440e586d90e59 0x260c37f427b8346 0x68c13d80090166)) (q (w 0x1cbc03f80250116 0x17543a185b902c6 0x65e0cb87170106 0xaee228844913b1) (w 0x21b43d783810219 0x103c20483cd05ce 0x17dc1bf410d8822 0x1cf42228741119e))) (q (q (w 0x17e415d8717021a 0x1c8c297840f0b6e 0xaca086c5d50e86 0x434383879703e2) (w 0x65c0f681ef0322 0x22c0d180830baa 0x58c397807f004a 0xacc3af810c8107)) (q (w 0x22c0d181ef0322 0x58c397807f004a 0x4362ea8083061a 0x58c397808b04f5) (w 0x4342ea87430b72 0x2bc37f8716832f 0x1d0c08681970012 0x9404581a30baa))))) (q (q (q (q (w 0xc340b1872f00fe 0x8343a1410d8106 0x1c5c03f832f03b6 0x1d7437e80b3015e) (w 0x20c18681a30566 0x240b1872f0116 0x114427c4197804a 0x7c43d7873c83e3)) (q (w 0x534159875d0dfa 0x22c38b80cb0292 0x1cbc3a1830d00fe 0x52405d832e8293) (w 0x20c01281a3000e 0x58c0cb81cf0396 0xf4c40d87448293 0x1cc419887ff1126))) (q (q (w 0xcac30486f9108a 0x7ac12b80810e5e 0x1a2401280cb000e 0x52439182b30cfa) (w 0xc340b1872f0346 0x10da040c08b0106 0xa14423874108a6 0x1be418587310662)) (q (w 0x64c0ca83290c12 0x5340a1800903a6 0x9438b80810166 0xacc33e8689021a) (w 0xc340b1872f0346 0xcba040c08b0106 0x2bc05d800903a6 0x20c0b180250102)))) (q (q (q (w 0x200c07f87228103 0x2043a181ed03de 0x940b1810d0292 0x20604d8122804b) (w 0x20e14a82eb1001 0xa140ff86750cad 0xf442ce40cb8362 0x68c42d89d481ff)) (q (w 0x50e30589b8821b 0x1f9a0a4c3230e3d 0x14ac4d3414d8532 0x65629785f882c7) (w 0xddc01789070d41 0x7fc0fd81610fbe 0x1a24169884703ee 0x10ac34987070c8e))) (q (q (w 0x35c1eb86fb03e6 0x72e24c86cc832f 0x24520f5c601055d 0x1c5c3a287430892) (w 0xea20f7c7410e46 0x2d40ee41fb86b6 0x57406e41dd8536 0x24f206ec2d3059e)) (q (w 0xf7c1ee88d5128e 0x4de2388136841b 0x54c026812b0011 0xf24192800502ae) (w 0x95e33d87fb000a 0x265a047c08f135d 0x1c34417427b8baa 0x34c4bc42bb8f8e))))))) (q (q (q (q (q (q (w 0x228a173c429084e 0x1344db43238afe 0x3843f082e28653 0xcae1768295000e) (w 0x2572056c0ad110d 0x1504403432f82f6 0xf2619882d086ef 0xbfa1eec56b0ae1)) (q (w 0x115c20b43df850e 0x8244bf440387c6 0x109e01b89388813 0x10a629684e713b9) (w 0x10de33286410f11 0xc4e14383130555 0x265222bc91b0d61 0x1214023447188c2))) (q (q (w 0xee43b04047863a 0x203c1a686fd0ed6 0x113c04f807f03e2 0x13e605f89848773) (w 0xe9221bc56b086d 0x134c456457f8896 0xcc312458183ca 0x1f8c03082228bef)) (q (w 0x189623d89808c17 0x195e0d885291249 0xa143c281bf0fed 0x14d629a87448ceb) (w 0xe021bfc50106fd 0x13443a243818a02 0x135e26b874489a3 0x1dc226ec50109b9)))) (q (q (q (w 0x144c3a246cd8a02 0x146628c87448a27 0x1d1228bc5170e89 0x140410c451d8a3a) (w 0x86e280821a8433 0x1d1210ec5010439 0x14dc3a2453b8a76 0x17ce2f987448a6f)) (q (w 0x1d122a4c5010a91 0x17c43a2453d8a7a 0x17ae2f587448be3 0x1d12107c20f0e89) (w 0x161c3a244d989b2 0x16362c687448b0f 0x1d121bdc37b0e89 0x14443a242138426))) (q (q (w 0x85610a87448a23 0x1d12275c50109d5 0x22bc3a246c58d8a 0x1b5e36b87448db3) (w 0x1d12356c6ad0e89 0x14043a846e9925a 0x1bfe41b87448df3 0x1d122eec5dd0e89)) (q (w 0x25d43a242318462 0x1dc640287448ea3 0x1d122aec55d0e89 0x14041c8477f9032) (w 0xad615a87448723 0x7ba361c6c30e89 0x14040cf41ef8a02 0xcae280832a833f))))) (q (q (q (q (w 0x14062d585b11015 0x1c442d5c8510c31 0xac434287630c8a 0x1214051831d0a02) (w 0x1a1618e876c8c8b 0x83c28c47118132 0x27223a2c53d0be6 0x10c21e8c54707a2)) (q (w 0x14cc4ed476388aa 0xc3e18782870362 0x223a3c4c31912dd 0x113c2fc47ad86ea) (w 0x1f7e0da85708f6f 0xba23f0c4451065 0x1409a42e98be6 0xd209ac0070486))) (q (q (w 0x20a44b1826700c2 0x1fc169889302ba 0x22d201ac1ff050a 0x100a030c1f30ee6) (w 0x34c07c47e38182 0x22fc05284c88fcf 0x396072805c814b 0xaaa28cc37d0a31)) (q (w 0x2132188c2870622 0x1fde07e80f902f6 0x187a28bc53d0a2d 0x1ee42fc480190ea) (w 0xbb414a89b08f73 0x2f605e89c29007 0x1d42082c10511ad 0xffa361c6c3016a)))) (q (q (q (w 0x1afa1ffc3e70e72 0x19041584751890a 0xc6c2b586748563 0xfce1f986188c83) (w 0x217a33ac4d50011 0x1062402c0a3090a 0xe0400483e3015e 0x1f6c23881cf03c2)) (q (w 0x7aa20cc35f0baa 0xbc31c41eb851a 0x16aa112c6b3044a 0x1c343b5831f090a) (w 0xa5417582c288e3 0xdde26883768d67 0xac23edc5471261 0x3244d442b18cca))) (q (q (w 0x115c1d048078bb2 0x1424a897c8743 0x1256222897688af 0x1e12405c4511065) (w 0x189c3f043198632 0x23941694495892a 0x21f435e46278a1e 0x194c2fc47858f02)) (q (w 0x14cc22880330716 0x203e23089908ca7 0x271a21cc5430871 0x148c35d43c5878a) (w 0x1f862f287e08d77 0x23c220cc4610831 0x14ac2fb481980fe 0x201618e88048bef)))))) (q (q (q (q (q (w 0x10da24ac5e50929 0x179c2d944378362 0x179e1e6859e8b67 0x206e2f684a31165) (w 0x20a625e80750971 0x264a361c45d0d85 0xf8c413482f878e 0x1ab40fd8392904f)) (q (w 0xf3422e849d06f6 0x20ce0ef89548d5b 0xe4a41bc61107ed 0x1bec3db4845879a) (w 0x230a42dc77310a3 0x141c16948638a86 0xf5c06b82af0856 0x7cc34485e3089e))) (q (q (w 0x11cc23a85d28a0f 0x19442482e488e7 0xbc07c80fd019e 0xe52172c6770c8e) (w 0xb2c28643cf879e 0x64410c42cb8b5e 0x27c3eb87b68323 0x100c3c7891e8433)) (q (w 0x11d62f588008807 0xdec3b1853b0d59 0x1bda2f8c3e30be2 0x13ea356c3e50912) (w 0xb4a27dc5d510de 0x64c4d946f78842 0x1e4e18e87928ec7 0x179a3ebc03f045d)))) (q (q (q (w 0xf4c2cd45e78a8e 0x1b262be86c89003 0x2132424c1b1109d 0x1e0c0d9827d04fe) (w 0x7fc01985f702c6 0x21b61e984c090d7 0x1bec34487730f15 0x21f622480d70bf2)) (q (w 0xb120cfc19f0ba5 0x9d412f487f8b6e 0x9d61e3859a84bf 0x8b2443c4a30861) (w 0x75c175820f0a7a 0x1aee0ff86ba911f 0x22460fa84c50a39 0x165a456c49f08e9))) (q (q (w 0x1721d7c4f5075e 0xdcc03944f5830e 0x2492039c5270fc2 0x151c42248af837e) (w 0x175c1788832908b 0x5c00a82b29067 0x22ce1788426802f 0x2156060845f10a9)) (q (w 0x22d63b587c71189 0x2841fa81ad0ed1 0xfdc1fe83d907b6 0x1ad20d6c76b0f8e) (w 0xfdc31d847d0906 0x16b426580130126 0x139448c84ed116e 0x120e225852d069a))))) (q (q (q (q (w 0x1ad62a383cd0739 0x57c136854d0779 0x2204389850900c6 0x1dcc3e386ab087e) (w 0x1bec37e870503e6 0x18e1b984c7069a 0x21ba2a6c3cd0b39 0x41c3db471383be)) (q (w 0xc7403f8485089e 0x6143f841078132 0x1fc42b47f1879a 0x3ec0bc863290af) (w 0x7dc3fb86b9011a 0x1bc035839683ef 0x213435187ac80d7 0xe5e06b80d50c72))) (q (q (w 0x18ce0df856b0851 0x11860208461023d 0x165a35cc1490e75 0x118c3cd4597879a) (w 0x12f41e684648f37 0x14cc0b647ad897e 0x1a2444947f78362 0x1ffc13c89ca9173)) (q (w 0x221a410c4bd1042 0x221e22983e30bda 0x22fe02084630239 0x1cf2204c2ef0811) (w 0xdc0ec48c38a4e 0x23162ec895283b3 0xb7a359c5d90d65 0x10d449484a50312)))) (q (q (q (w 0x19242e8845b0f46 0x1d042fa80e905de 0x62416c87ca85bf 0x3a417789290a72) (w 0x1d0422d82df0bea 0x4760c4811c85b3 0xdfc44b44a58076 0x1f2c02e88bf02e6)) (q (w 0x20ac105820f094a 0xbbc22d82d90f46 0xb7c3a085f501d2 0xb7e14a855c85b3) (w 0x1c02252c69b0d95 0x1fba29cc5d10b86 0x4722aec2ed052a 0xb7413b805d007a))) (q (q (w 0xa5422d892a807b 0xdf428e411d85da 0xad443a853b05bb 0x11ce2398476856b) (w 0x250a0b4c16908ed 0xe822fac4430ad6 0x1e9a1d0c5630ad2 0x151411a464988a6)) (q (w 0xeae1d586188a8b 0x10541f387630605 0x2562365c4170e92 0xf3422e86c30702) (w 0x1d8e1e684b88d87 0xb0c06087a90951 0x176414a82eb127e 0x1e9e1f183e70b86)))))))) (q (q (q (q (q (q (q (w 0xa24145801706a9 0x5e155891d1202 0x1a021aac45311f5 0x14cc44c47a9853e) (w 0x178c294879c8f97 0x178c29487a50f3b 0xa4614889608f4b 0x3600680130445)) (q (w 0xf6c3f7c93d0351 0x17b432448998b5a 0x22fe24483a88c93 0x23ba467c4990929) (w 0x25ec16248d58b7a 0x7da378c41b0de2 0xccc169864b012e 0x1bec344828d066a))) (q (q (w 0x1c1c32380fb01f2 0xbc40208544812f 0x304178846083ef 0x118606084148667) (w 0x1ab209dc5530275 0x114c20b454588ba 0x22fc25c455387c6 0x128c40d864b905e)) (q (w 0x235e22a86ad879a 0xdda106c5ad0419 0xea44ac85790702 0x150440b88d7079a) (w 0x17541af845d0a8a 0xf9c1f180f286bf 0x15160df84ec81e7 0x1bf43cb87c70761)))) (q (q (q (w 0x1b6416e43b18e0e 0xb7626c82130be6 0x46e08c87d10235 0x37226cc0250835) (w 0xf3436340dd8cb6 0x15fe03f857e8cb7 0x1b1e1e685410b3d 0x13d236cc57f0e7a)) (q (w 0x11f41fb44f582fe 0xd340d643d987b2 0x6b62b685650a5a 0xc41c5806701f5) (w 0x1c1435587070c8e 0x19e46c873a8063 0x1cb21c5c52902d9 0x120426443cb8796))) (q (q (w 0x22641fb447d8122 0x1f1c33888988acb 0x222c1c686a70ed6 0xcc298844d069a) (w 0x1f1c33885648adb 0x14c4226834d0ed6 0x1596335872c8a63 0x1cb20edc1db0e59)) (q (w 0x74c396466b8dc2 0x211c221868e83a7 0x3e2347c3d701ae 0x1302370c0d70886) (w 0xf343b247d188d2 0x1f162ef87c48ecb 0xb023ebc1f50fad 0xb062ec82bf004a))))) (q (q (q (q (w 0x167c40bc57b0e59 0x1c3c1c088449117 0x16043964845887a 0x7960f2872c8b03) (w 0xeba24bc4970e59 0x11641c043af8af2 0x1dac2714899873a 0x235e2a0801889c7)) (q (w 0x237e3b986bd0e85 0x237c36a88710e85 0x1e143a148df8c26 0x3c475478591be) (w 0x131c3a1400f82c6 0x239641788be91bf 0x1ab63a086ad0e79 0x1144224844f0e7e))) (q (q (w 0x1c5c26387a5087a 0x178c34e48eb8e86 0x154140469d8a52 0xd641d683aa80ab) (w 0x19bc0e4809f0552 0x3431d862b0d3e 0x1940348839071a 0x17dc43580550066)) (q (w 0x19dc32381ff0a52 0x22aa02ac26701aa 0x18bc31e802d001a 0x1541ba86a10d4a) (w 0x3c13380d50c8e 0x15629481ff0cee 0x14541e685410735 0x19243874065887a)))) (q (q (q (w 0x17c021806511ae 0x1a94317863d0016 0x10f422883750d42 0xdc4007826700aa) (w 0x33c06a85a7099e 0x1e2c3ce850f0eae 0x19dc38686ab01a2 0x1bf438286890ee6)) (q (w 0x87c2f186fb0e0e 0x23ac26f81ff0a52 0x10f4356400f8e2e 0x1edc2fc880b0e7e) (w 0x1c5c29485e3001e 0x14a42f1887c801f 0x3e38b800f03fe 0xd2021c3230e59))) (q (q (w 0x110439f4055801a 0x1f82032c4c70f4a 0x2372034c3731222 0x1543ea41c98302) (w 0x1b9c3cb86910cee 0x1560ff86bd0372 0x7c38f87f10e79 0xa0618d865684cf)) (q (w 0x1a4007880504cd 0x1e942d6828503fe 0x1d1a154c5e30a52 0x1cb42bd82a90d8e) (w 0x14a40ff80690502 0x6c444542818bc6 0x15041cd802b0446 0x10f42208747079a)))))) (q (q (q (q (q (w 0x14a40ff80690502 0x110415442818bc6 0x143a140c2810e9e 0x1a243b988570846) (w 0x1e9426382808553 0xaa433943238d3a 0x3d419180550502 0x14a40ff8069001e)) (q (w 0x25643c240558bc6 0x1cf40078463079a 0x178c29481ff00d2 0x1561c0874100aa) (w 0x120426642818e5e 0x1dac14883f71152 0x3437d86fd0d12 0x1a742fc87a50f72))) (q (q (w 0x14a42f1844107ae 0xe4c1a3873f03fe 0xe041e685410d86 0x1cf2006c2810e82) (w 0x178c29481ff00d2 0xa04231800c8503 0x91a006c741001e 0x1b2c1818133091e)) (q (w 0xc8440387cd03a2 0x176414b860911a6 0x1bdc32741338182 0xf3a123c28d0c02) (w 0x88c3ff83470056 0x1cec08681330fba 0x1f1c4c3872d048e 0x1b9c37186910cee)))) (q (q (q (w 0x118c2ec80c10f4a 0x1cf403284c70d7a 0x3c10f87430e5e 0x178c29481ff00d2) (w 0xe0402a8741001a 0x1562488456801b 0xcf43ff818110d9 0x116c39d86090ff2)) (q (w 0x19600684a3001e 0x186412a82530441 0x1a54386864305f6 0x7fc163868b0d1a) (w 0x1a618a8601051a 0x10c406783710c4d 0x39a086c5ed0f7e 0x9e4473834506e2))) (q (q (w 0x17243fc861f0662 0xb2417c828d021a 0x128c2f6845b03fe 0x3c29485e300ca) (w 0x9fc1de400d801a 0x15602a872c801f 0x19639882d90e45 0x1cb2086c2590e59)) (q (w 0x9240d04133847e 0x1ac20d0c4db040e 0x2a437a847b0902 0x8e412a807b0c32) (w 0xab430082fb05fa 0x1ee15581ab037a 0x1eda010c4db0041 0x140c2fc40a98ebe))))) (q (q (q (q (w 0x1a3c28389570df6 0x6ae1eb84410bc6 0x1fd20dec7ed0e59 0x56c31c4207869a) (w 0x25ac13f827d0c62 0x21ac0b187830366 0x56e0ff80330bee 0xdd43498161066d)) (q (w 0x1a842d7828d0a1a 0x8920b1c26f0d2e 0xb4c06a884d04fe 0x6cc317826f02c6) (w 0x3560d281ff01a2 0xb3428680d706e9 0x18bc35080d50d0e 0x7fc06881b3034a))) (q (q (w 0xb4c147816281ab 0x22ec016839712d6 0x56c06a82230c16 0x1dcc0f9800d089e) (w 0x34438386770c8e 0x14a43db86fb0d12 0x2282016c5e303fe 0xc9c396402f805e)) (q (w 0x356192872c81a3 0x1cb20adc1d70e59 0x78c396416383ce 0x6ce0e8872c834b) (w 0x1cb20e8c3210e59 0x15d439641d78afa 0x79e128832c83c7 0x1cb2110c2610e59)))) (q (q (q (w 0x9440f6422384b6 0x12e025872c83db 0x1cb2027c04f0e59 0x944125422584ba) (w 0x14612880508473 0x1cb211fc2430e59 0x15dc396404d809a 0x14e12880528487)) (q (w 0x1cb211ec23d0e59 0x12439642418482 0x91e3f2872c8093 0x1cb2124c3390e59) (w 0x944126424b918e 0x94e3e6872c849b 0x1cb2122c2450e59 0x210c39640df81be))) (q (q (w 0x9664b6872c84ab 0x1fea002c0050e59 0x21cc396425b84a2 0x986468872c84bb) (w 0x1cb2137c2510ab5 0x10e4396427d93a2 0xa3e4ce872c8503 0x1cb2154c2d50e59)) (q (w 0x9444ea401b8036 0x5360a6872c85ab 0x1cb217cc9df0e59 0x8439642fb87d6) (w 0x94612883a28043 0x1cb218ac3290e59 0x4d439643218ca2 0xc8e431872c826b))))))) (q (q (q (q (q (q (w 0x1cb2192c8070e59 0x223c39643278866 0xcb6453872c8653 0x1cb212fc25f0e59) (w 0xfbc39643378d92 0x7660ec872c8673 0xd661db83bb0825 0x4321bac1b31365)) (q (w 0x6944b9439784e6 0xa6c0d280088737 0x5341cd82c48747 0xc9409a89728737) (w 0x25ca1d5c5c903a2 0x106a1d6c1a50366 0x1cea1dec6e50736 0x24c1fc41d183a2))) (q (q (w 0x112c0d4409387b6 0x1c5a0d4c52f069a 0x273a1e7c07f03e2 0x150c43743eb8bc6) (w 0xabc2aa83de87df 0xf7e143807f083a 0x64637c81910449 0x23d2211c0990f25)) (q (w 0x7e439044318a56 0x15ac32244338402 0x115e18f85f48873 0x5e3cb87c7002d) (w 0x3da23dc3c713a5 0x1192069c0d3011a 0x136e26184bf093a 0x1f9a021c1d30085)))) (q (q (q (w 0xc7c15d408d811a 0x129215dc1b50ad6 0xa240b644a582be 0xbb405641a7834e) (w 0xa26252842a815b 0x1a021d5c3e50755 0x151c07f442b8532 0x1cec0dc831081ff)) (q (w 0x11402b80f28623 0x3ce2b587de80af 0xc7424280a30561 0x84411e83ec8563) (w 0x46401d80e48423 0x1c7a072c181023e 0x14b4457423d8922 0x460088962894b))) (q (q (w 0x105427a8029072d 0x25cc062804d062a 0x1406a805512fa 0x2ec38f40058922) (w 0x19ec002898280ab 0x2ee0c2871e800b 0x61626284c70e89 0x10e20cac07f0329)) (q (w 0x1ce41614315837e 0x6b424143978bae 0x10e61b98060835b 0x1cba063c0c70e3d) (w 0x140442f44838f62 0x110e04f844307ae 0x131c291834d1029 0x14842ef89128923))))) (q (q (q (q (w 0x1db43af88348a07 0x116c38445078146 0x4743a0450f8302 0x1dac3e381ac8a2b) (w 0x117c0e441ad8896 0x167428882328393 0x14f41e687b30082 0x1286250879e8467)) (q (w 0xb6a054c0a90d31 0x15242c642db893a 0xad224ec59f0b36 0x1f4c38a81f509ae) (w 0x19f434488950662 0x4401a42b58f02 0x14944cd81ff01b2 0x1dcc32182b50bd6))) (q (q (w 0x1e0433e86830d12 0x9042af40118372 0x26411e8552806b 0x5c37e40d98116) (w 0x123438f40178e0e 0x6660cc855e8483 0x1c7a121c2430659 0x249c1a2415782ae)) (q (w 0x12362e5887e856b 0xf9422f8489082d 0x105c46a839a8a23 0x17441cd45238bb2) (w 0x172c429439b8bb2 0x35606a871e8a4b 0xaaa295c21d0449 0xaae4de80951276)))) (q (q (q (w 0x1c7a2aac3c7126d 0x16d447f44f589ea 0x1eac161455b8b86 0x11822bac5b50b8a) (w 0x1844481446188be 0xdcc24883870d4e 0xf5c3a58441069a 0x12463a087430e7a)) (q (w 0x16d425684b111c5 0x1bac45f45778b86 0xd1c35a457b8e92 0x163614a87708afb) (w 0x200a041c5d70105 0x32446245d18bae 0x17de2ec87e28beb 0x26ea1d5c2970755))) (q (q (w 0x134c121460b8a82 0x18464b989348487 0x1c4a05ec5d70179 0x77c0fb46278a86) (w 0x10262a1840883ef 0x84209ac2a30269 0x175c215421183a6 0x183630687748857)) (q (w 0x77214fc29f1045 0x28c02341dd87ce 0x18ae2ef880a808f 0xb2a317c4511071) (w 0x150c45942cb8b4a 0x18f623187648b4b 0x3921dec5d90779 0x179421840e585de)))))) (q (q (q (q (q (w 0x95e12b89828863 0x10da214c4510851 0x179403944378636 0x1862f2806080e7) (w 0x3a01ec2d70079 0x96c002400f84d2 0x10e62f28438800b 0x3ca1efc60307bd)) (q (w 0x11241f540f38bc6 0x180e225876087d7 0x18a321c31f0ea1 0x176437840638bca) (w 0x65e2f481968bcb 0x1c7a22ac4550f41 0x4b438f412b8256 0x4fe09f871e825b))) (q (q (w 0x1c7a093c1270e3d 0x51c38f41298252 0x5060a0871e828f 0x1c7a097c12f0e3d) (w 0x2e438f404f809e 0x2c6058871e8173 0x1c7a059c0b30e3d 0x60c38f40ab8156)) (q (w 0x52e0a5871e8307 0x1c7a09ec13d0e3d 0x31438f40c38186 0x2de05b871e818b) (w 0x1c7a026c04d0e3d 0x122c38f40498092 0x124e249871e8917 0x1c7a0c3c1870e3d)))) (q (q (q (w 0x34438f417f82fe 0x54e0a9871e81a3 0x1c7a0a8c1510e3d 0x53c38f415582aa) (w 0x14e09c8052829f 0x62a066c1390199 0x4e40f3418b8272 0x1ee143807a8273)) (q (w 0x1cf429483cd10f5 0x61c3f441e78a66 0x1cf431987168bd3 0xc6c21e845d08be) (w 0x192603987408c8b 0x128c26386518b06 0xf1c417853d0b36 0x179c39e836d0aaa))) (q (q (w 0x152443a46738e86 0xf1c2cd85550d03 0x21740fd468d86da 0xf342a384b9093e) (w 0x1cc41a080e48d1f 0xc6c31984a50e2e 0x155c0f184450c42 0x127c25183a90e82)) (q (w 0x12e2319c5b70b6a 0x16dc2da861f0b2a 0x1a3c319873c8d23 0x17543a185d90e5e) (w 0x101c34883b70822 0xcec39d44118816 0x1e5c00883130e62 0x245c4e286df0892))))) (q (q (q (q (w 0x6fc20887230a5e 0x155c0f186210636 0x127c25183a90e82 0x16d42b083b70d22) (w 0x1d0c2ec872f0b6e 0x102c20383470baa 0x9cc400805c8823 0x16e42c4855f0c42)) (q (w 0x1a32139c5b70b6a 0x9cc0fd83a906ce 0x1754208849f094e 0x20a441086228c67) (w 0x1a362db85b50c3e 0x9cc1d483670ce5 0x1a3424f84a70c66 0x1754203840b0822))) (q (q (w 0x166c036898e86cf 0xea41e388dd077e 0x101e253849f04e6 0x21d40e488450a05) (w 0xd040e4440b8b1e 0x1cf432083cf0e62 0x147c2a3853d0762 0x6fc20586210766)) (q (w 0x16dc2da81d70636 0x17543a185d90e5e 0x1cc20e4c56106ce 0x1cbc36283410c82) (w 0xec62ea87430bb2 0x130c21481810e2d 0x17407f83d30e7a 0xc6c0df86450762)))) (q (q (q (w 0x16d42ab81e30c42 0x1d0c2ec872f0b6e 0x1e1a07fc5610baa 0xea40eb81c90c8a) (w 0x1d0c2ec872f01fe 0x128c24f83670baa 0x131c03940ff894e 0x102e2c188750393)) (q (w 0x101c39e84b10b36 0x17543a180ff0bce 0x3fe251874106ce 0x12c42cd86810b3d) (w 0x1e641d4441188ba 0x101c24784ad0963 0x101e2ea849f0822 0xe2c1e9843d0c95))) (q (q (w 0x1cec33d805d050e 0x34398833b0686 0x160c2c7858910ea 0x16dc2da861f0c46) (w 0x1d0c2ec872f0372 0xd9c203438b8baa 0x1882203c7230716 0x60449386338b1e)) (q (w 0x2bc05f87af0012 0x111420a87170e7a 0x10dc4e284790892 0x16e418d81ed0c8a) (w 0xd9c2db85b50b7a 0x176439781b90a5e 0x128c3a085d50e86 0x101c2b087230716)))))))))) (q (q (q (q (q (w 0x7b60f183a8815f 0x127c20380af066d 0x1d02057c7230716 0x160c43a873d0392) (w 0x1a3430f845d08a6 0x16dc2da8489093e 0x1cf20e4c5d50e86 0x20bc22e84530c92)) (q (w 0x162443a83a9098e 0x16dc2da861f0b06 0xd9e0e485d50e86 0x1cc421480e50e2d) (w 0x6fc32083b10e7a 0x15840f185470a7a 0x1624310859b0b3a 0x123c256831d0752))) (q (q (w 0x3fc2078405047a 0x1d0c05781c906ce 0x16d42ec85d50e5e 0x1eec1fb40af8b6e) (w 0x1784296834d01ff 0x21e20e4c3d70882 0x78c2cd438b8a76 0x1ecc4d187228763)) (q (w 0x1cf4220838b0702 0x127c2eb87430392 0x128c3a084790906 0x12b41d880af0e7e) (w 0x7cc432438b8b12 0x17e429d86fb0efe 0x23dc39181ef0a5e 0x1cf41d8856b0716)))) (q (q (q (w 0x12b42eb87430392 0x12642da84790906 0x1d041eb84410bc2 0x1624057873f0946) (w 0xe2e29d859c8393 0x1e343a185d70e5d 0x1e5c3e3873b130e 0x1cc438386fd0676)) (q (w 0xe2c294802d0bf2 0x1cfc22085e10e2e 0x16d42c48621015e 0x101639183cd0b6e) (w 0x1cec39880690a75 0xcf41a084850b3a 0x1d0c0c080bb0a5e 0x118c13984c30ae6))) (q (q (w 0x23dc1d88723080a 0x129c057873f079a 0x188419884a30e82 0x7242db85b50b12) (w 0x1d041eb88ce8393 0xb541ee42738946 0x1d0c1e983b107bb 0x9dc29e853500ba)) (q (w 0xdf413986e90a26 0x162431081c90e7a 0x129c2db85b50b72 0x1cfc25187410bc2) (w 0xf7424b41c9815e 0x14f429a805d0e86 0x1474289862104ee 0x16dc2da85b910ea))))) (q (q (q (w 0x1cfc3a085e1094e 0x127c0e483a9015e 0x1254251837d0e7a 0x1d041eb84990e7a) (w 0x9ce057873f0946 0xf762a3855507a1 0x15e4241806b11d1 0x261c3a185d706ba)) (q (w 0xf7439180af0796 0xea413984a30702 0x882035c49f0392 0x64417082b70572) (w 0x1d0c2ed89870096 0x16f403585410b26 0x1cc430e80af0b6a 0x1741ee8723001a))) (q (w 0x9cc25183810b1e 0x129c24f81c90752 0x1c8c294890f0b06 0x129c2c7805d07ba) (w 0x1cfc3a084410bc2 0x127c0e483a9015e 0x1ae251838104e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32038231518424479794610180),(2,1098997070628888629),(6,60480052191273),(7,4095654592865076846622),(8,4766896125723543641369690769793048),(11,933438225419107352476956139556),(12,574473397201542202150809305240),(13,604171565400217553951551291436),(15,14831755317),(16,8670771446647633502252),(18,14295539861),(22,3800412115392084123673),(23,89464347776934416151158801),(24,933438224939442465862746030097),(26,75566645439072129009442860),(28,1031434827935850629),(30,65289410710595752024064153),(33,9003042552144851132460),(35,1878049428829806621),(36,79724055724060),(37,112709673787436),(38,77524495597596),(39,112709404557340),(40,918813498284212269),(41,918811848412078109),(42,117108257234972),(43,527426234952074045781106040964),(48,1022569908321459731210048946198),(49,933438225492970898763364868169),(50,84118411329576),(51,1387210943368503321),(52,257522661405694339059005366313),(53,134706215247975),(57,495452590436966473),(59,905311496300535948),(61,63144699238988855351317261253527961624),(63,974901),(64,703177750744163873559660437529),(65,1031424932129874068),(67,117661972979867),(68,66195256380948201331654803),(70,84628054391810127288229896),(71,1387141674135920659),(73,12544200349672429297683),(74,1387155418501259283),(75,62642262843592672007094687092080508936),(82,56494238589368225273581047047965286421),(84,35667148984237849472958489),(85,84122639949852),(86,6752323570481449033864),(87,2007253),(88,99515802738716),(89,117107988783132),(91,84122639835164),(92,99516071190556),(93,10805780508),(94,8449455562006669238405),(97,99515802624028),(98,117107988668444),(99,117110136283164),(101,31435871586986662495100969),(102,7822230217109191819293),(104,103915995889692),(105,84628054391811776824156179),(106,103916398542876),(108,9002979498991691178005),(109,210466129132587454921537937429),(110,7951472123122296508295468504252434),(111,9224227824150619906092),(113,9076798002144061104275),(114,7969817694243189366932),(115,8191327264457341788313),(117,999917878961954963),(118,968374536876777616),(120,117658147291287),(121,3726625148993521688617),(127,35667149015778442175201348),(130,74356944617485932942270613),(131,468421094047719449),(134,846770199441014828),(135,767558490952526699322346455078),(136,8560050449808729776277),(138,292185284737256998297772924948),(141,534850550051423518200377278596),(142,968374537346556052),(145,703177749821822150881258446868),(147,87421577486364),(148,102815008776220),(149,102814740275228),(150,120406926319644),(151,120409073868828),(153,102816082649132),(154,9224353924940186279980),(155,122608030015634),(156,103916331442205),(157,15237542090670196015154),(158,88521089130524),(159,88521089064988),(160,121506840666140),(161,1130529414847176891),(162,7932955736791659724959),(163,121508719714332),(164,103916399665180),(165,103913849200668),(166,9002857884216949112876),(167,6936696432327499284508),(168,8117288053044910587932),(169,8117414157133414563868),(170,8117414157133414498332),(171,8117414157133011845148),(172,84628054148616846921859080),(173,99517145063468),(177,125905155432492),(180,75566055071195379098968215),(181,10256772556582583205911),(182,3837319117087701352484),(191,10805829660),(192,11678261401),(193,88520954880028),(194,891813342875525219),(195,10805714972),(197,725166411626971165),(202,1693408991134523433),(203,7646686324320866824156624250544153),(204,619041959436878880845826687143),(205,99517816168580),(207,619044377583634481289775898727),(208,8670771451595771379875),(210,99516876365868),(211,3837319117087701278755),(212,7221379648655221963587776753582084),(213,302088502635604172658975326233),(214,126034243351505880654127133),(217,99516876611628),(222,1062952328544673836),(227,2211045117288815011800500217724932),(228,16443597023),(229,846818388839539144148914872342),(230,7969952807180618244249),(232,103915996004396),(233,125905155678252),(235,15906480172),(236,8560118005451669413932),(237,125905424130092),(238,65289853472986468395065491),(241,15906725932),(242,125906229436460),(243,129757942194217),(245,15237542083521692524599),(246,130306759295020),(247,68916667681185718176899117),(248,1693418337855938585),(249,3383639),(251,1031434827734524057),(253,1053962173867958469),(258,30829600855720030204215300),(259,113944985155361238980042772),(262,7220800293624121115685550156955652),(263,100616656707686),(264,8449433042359063699500),(265,100616522457190),(266,100617059360870),(267,1098981675319500953),(268,35667148984234000980934681),(269,819750800968704103),(270,100067035111527),(272,1062952877159448620),(273,1062952877562298412),(274,1062942981554798636),(275,89464348029142593159110664),(276,65288230010875998232559764),(280,29963526872762520015715606913110836930485542264900),(281,905324691513876582),(284,837765199679471661),(285,812119194395164532798566768648),(286,14832803868),(287,102815814148140),(288,121510733455388),(289,1058471820808724524),(290,1058449277532266540),(291,8560118012049812946988),(292,9224218816401341014060),(293,1044961020786155564),(294,128654337433645),(296,130307430506541),(297,9224227823600461365292),(298,8449455562006669197356),(299,990879889219887157),(300,1031427131152957484),(301,4094074925),(302,1031427679767855148),(303,72242025639122563478159404),(304,905323042246434860),(307,689097477064138780),(311,131403116503085),(312,125357748953229),(313,16443498696),(314,15973843149),(317,9261296970277437530260),(318,1031441426146467884),(320,125907236102188),(324,56826890406610388101274541193337339974),(327,9003069581441411350572),(328,11437512780695071793171),(329,126035018231857714397929491),(335,8560320691626170540201),(340,9002857885317668872236),(341,119997251173940307905888301),(343,15237560108916392214578),(344,32644834507272614469468189),(346,559606630827887031217173061790),(349,126034354072506565969387549),(350,846777897163456660),(352,959370087072440498),(355,11437445230550093021225),(357,108202698242185890940477463),(358,1396149973036613654),(362,125355600224293),(364,100616656592982),(365,990912328974860489),(366,1071974371340607590),(367,824258248953741414),(370,589409937000352311808978711283472214949905),(371,465525886129820184426455963180520165285892),(372,7010587004609114587238),(380,7859155248047396642860),(381,125908041408556),(384,855787295844155546),(387,283758665448800272),(391,2693490376279687766041),(392,11364032074464669016093),(393,169328750534692),(394,3726638666389339349021),(396,11363649242107862163485),(400,9002857885867424636972),(401,1031423831812890668),(402,959369537114906668),(403,6936804533562298638380),(404,824258248953348140),(405,74355690229874573739974759),(406,8707894651364685422636),(407,84628054184644544429211665),(409,7859218298442515480729),(410,11437512782895235981337),(411,15906586668),(412,9002853380617724395564),(424,107598235323386771469148165),(425,107598235323386772274356229),(426,1098999269787607236),(427,15052993565896005427204),(428,9003078579843499704525),(431,15369674953),(434,1053968221517553861),(435,16443490517),(437,116561655931021),(439,1026942225304035460),(442,887308643468460076),(443,1062975420436652134),(445,118210990497894),(447,13423403111),(448,14362927207),(452,113945095817803035383988232),(453,130855843995750),(456,74357535088955371765809255),(459,8449437547608159715474),(460,968378385771700377),(461,7859263338287885090860),(464,32946955232154640814743570),(465,815249949919035436),(466,1693418336983523369),(467,117111276642377),(469,959382731657486380),(470,959382731254702124),(471,9003083092240293970125),(472,130857655992364),(473,15973810381),(474,4949472509238775234862699766775945),(476,454910296507981849),(478,66498779274588898083373100),(482,130857253314761),(484,11437841578103627202582),(487,1693437029553610805),(488,905332389907341457),(492,12544195846072802246685),(494,923348437818482833),(495,124825538847770394885529626),(496,14499546213186808733714),(500,9076798003793328914582),(501,3837314614587719827481),(502,8449410519962276364451),(503,1099007517063979172),(505,114852454355379251298402325),(506,107598235323379625314517013),(511,8560320693827207323829),(513,4949452702198146551691857894736008),(516,1031424931324518553),(517,131398418227273),(520,8707890146116059701416),(522,990910679573102740),(524,8449568162991865798759),(526,3383611),(529,26599578012717786016751641),(531,8560320675682312200325),(532,32644723700693638750437401),(533,9224480048271284674723),(536,108202919603130170765549609),(537,819747498070695971),(539,3837377681475043172393),(540,1022569908321459731210250272790),(543,12618036868861838139465),(545,32644391722364451126943769),(554,9076798001594171465878),(555,36875964132408979003514905),(560,990909029164687513),(568,126034501587908512199188500),(569,5071211541165059937815837818896562),(570,16779034726),(573,15571132621),(574,250093812281182046009059090436),(577,14832795828),(581,14832853020),(582,1130506872711053460),(584,8412679177889888510032),(585,14832738332),(586,463922444504809545),(587,130855642210348),(589,192420910940183),(590,8707890137868581331112),(592,9224362949183414984863),(594,30528623901022121380716589),(596,117110136389781),(600,129757003514060),(602,15973613673),(612,3726688208735562776580),(614,3800475185030400983044),(616,15369789542),(619,15772442726),(620,9003002017000365523109),(621,66499000707586373027365016),(622,1053967672365301863),(625,187473645445193),(627,3984965149813752881188),(629,109962437927015),(634,11678261276),(636,8117540287063461666949),(637,8560320698775345209508),(639,1062977070777794724),(640,32644391726868050754297876),(641,486445391383560228),(643,31132976130364993710759965),(647,7932928709695397634196),(648,1098998719897084052),(649,9076870068534930620518),(650,824258247879983190),(651,1071965574308085862),(652,74357498213481072429416550),(653,127558181626064),(654,9076870065234516426854),(657,66498890031614534005981228),(658,1130507972424163494),(661,71333338724297258704887852),(664,126034243351505880654094361),(666,15638241382),(667,128108474212454),(668,7785381783651287769232),(669,15638012006),(670,15637749862),(671,619044377030187124733630783666),(674,107598382910851808959569965),(676,1049464070926041191),(678,15973810377),(680,1531271707766267929),(681,1098999269787607188),(682,15570936005),(685,9113682483092091478169),(686,74356907723997784650727572),(690,1044961020786016300),(694,30528771529028902909714457),(696,4353918045686252249124),(698,9113506814115294904360),(699,74659582080920792013045960),(701,1130532163827703956),(702,972888031773130821),(703,1693400194034868265),(704,8671001156069300281388),(707,16040943718),(709,13422501913),(710,855784546662424678),(715,130857723297993),(722,1031423831812808837),(725,940937192536467351874382037012),(729,302088503152099495923960660009),(735,15973728446),(736,74659729681894429093560452),(744,1031424932129742981),(750,828762947690086502),(754,39383004309275765649627078342993133716),(755,15839338665),(756,75564800543957035869487132),(757,2023526),(760,118211795820646),(761,16577388646),(762,959367338091946117),(763,990910129817165977),(765,11363464595622852927529),(769,102763048585289166102274068),(773,125907840344228),(774,9076897086833690108051),(776,8117540287061851127940),(786,1531273906991308820),(787,1099007517064077481),(789,206715098832921),(790,213862125879372),(791,10330505466592283009044),(792,218255339962372),(793,137455463809199),(794,220454363217924),(795,220459195646028),(796,217706389553168),(797,224852409729028),(798,122059280990361),(799,31435797948646748888268820),(800,463926290647785517),(801,302088805383581433824610197533),(803,3547417),(806,215507366297616),(807,15385134061506068627506),(808,1076477965598736457),(809,4353791929502516191257),(810,487303957775044286251988678992109318160400),(811,31133086752279891898900521),(813,116562259910788),(814,3252503),(817,3514649),(818,32644834507276463230050340),(820,3547421),(821,1044961022799421484),(824,1032473428561955796012945842181),(826,125909316288644),(827,3547433),(828,11363577188362316300313),(829,12482748469),(831,14648101936199520034836),(834,1387138925356883988),(835,1396170314471628838),(836,3383607),(839,71636972352453841794932905),(841,12617996332616766644249),(844,11363577188362316185625),(845,216061149134924),(849,3252551),(852,31435871731112846156939289),(853,3514697),(855,3285359),(857,7859137233649222844564),(858,972888033585340552),(860,103915996004380),(861,3800484190580187258921),(863,2474711493702446693361194245783597),(864,1616840100686307353),(867,15839568073),(870,1053967672365326439),(872,463926292661215268),(873,1396149973036736534),(875,1099008066819752038),(876,13873014518841428320297),(877,3726638652645578285097),(880,84628017489329074265554952),(882,990909029164671124),(884,1108014714238320742),(886,8707894651364685938852),(887,13208332681419566948390),(889,468424944620576788),(895,130857722781798),(896,74355948493304303560368272),(897,8449455562006669197458),(901,8191327264458147430550),(902,3416445),(904,1387138925356883993),(908,1022438076189417620),(909,51511966255614090670908775577913057330),(910,99516675203221),(917,1026913077574344741),(922,14362787959),(924,125906229436562),(932,1130524467246309524),(933,125357748199527),(934,131407546130650),(937,117659959255191),(938,846844682090604492249562013718),(940,604184865318429938479321612420),(941,2056396),(942,3416373),(945,122060556402889),(947,228706338275416),(948,3911115109376611991556),(949,3416405),(950,1387141674270367764),(951,3481957),(953,3383655),(955,3088695),(956,13909313461468149473316),(957,1062977070777671843),(958,169328750534676),(959,1108014716520284262),(960,11363649245956488470569),(964,11363433064927097757716),(967,9003002018649833939091),(968,3247009800328629886995),(970,9076653869361651818659),(971,3547445),(973,7416419872882147139732),(977,12282388612),(979,959382731389051049),(980,75566940623002805772673187),(981,101716973527080),(982,8191345278307034988696),(983,120960574890144),(985,110514207531161),(986,101716168220724),(987,1693418338057363481),(988,35667148997762394196836372),(990,9002857885867424555155),(992,9003002020299303198868),(993,1031427681110368419),(994,1612349146651205702),(995,3416421),(996,13208332683067693391913),(997,10920801276951391404057),(999,2190757759251544686370865824809028),(1000,995415928669339808),(1003,8560194566646073008167),(1004,9076626847213192241302),(1005,905324691513966745),(1008,206715098947657),(1013,12550824068),(1015,484618584794857923186082814047685739429892),(1017,120959769247897),(1018,13909259411126936436756),(1019,26599061526401721494249513),(1022,105015911235728),(1024,15973843089),(1028,9076798002144061079635),(1030,84630378686091204648706068),(1031,990909029500002437),(1032,1540282755446382614),(1033,107598382910851810972770345),(1035,15906676780),(1036,441397847418904596),(1037,1925335),(1038,137455464202455),(1039,14966915271),(1042,2109620692289638907222691686940680),(1043,604183656060523896177241456840),(1044,122060556402833),(1045,7932928714643804045465),(1046,128657827537100),(1047,122060287942861),(1048,129755862343825),(1049,1031423831812808851),(1050,206715098931273),(1051,12544276910866095030340),(1053,84627943648301887787311124),(1054,9002857885317668741268),(1055,9002857887516893552788),(1056,13134568225872584286281),(1059,11437373172956055093273),(1060,1387138925357015081),(1061,126033911292098154030465044),(1063,1387138925357015076),(1064,1855547924642701337),(1066,8449568153646822359193),(1068,125357748199465),(1069,1616857144392065049),(1072,6288121432393413190100456411676681),(1075,84628054391824420939399176),(1076,15973720269),(1078,122060287508625),(1079,1099007517265797284),(1080,13134568225872584024105),(1082,1957990),(1083,14898642998),(1084,127558181667024),(1088,103367511405016791560798230),(1089,117108861247637),(1090,12544182333624451440660),(1091,14430150854),(1092,73751411787507996986376340),(1094,995415378645057565),(1096,9076870049834910638119),(1097,11437445230550093045801),(1099,8191327264457341984921),(1100,70125372288516094969315431),(1101,13134568226422339739683),(1102,11363577188362718978073),(1103,487325227045765230393573587198333812531298),(1105,9003074083389556687011),(1106,84628054328761381772492817),(1108,1531273906991308868),(1110,16779010150),(1112,31435797948630255207292957),(1114,1032474637598514425730978979908),(1115,13134568228071808999492),(1116,15237474509734260678697),(1118,13134563722822712401961),(1119,128657693253836),(1120,1062977070777917636),(1121,13422633063),(1124,13134550210374361522217),(1125,3992279881548622908178746468090202937794830344),(1126,1022435876964696212),(1127,1004359347591594057),(1130,990910679572963476),(1132,1387141124380139545),(1133,84628054184646193965113349),(1134,120960776249504),(1135,15301664867),(1136,65289853472984818926297241),(1137,604183656060523895077528502472),(1138,1053964373428207829),(1142,74356833937021490886369432),(1145,11400619292548458135574),(1147,130855843995817),(1148,1022571721747150195846537592854),(1150,103367511432038939215175750),(1154,13245176624473392693316),(1156,103366957998189880329822233),(1157,124824837894019089818902553),(1158,126034501605924562660786236),(1162,3984960646214125461545),(1166,881506399096678750456002289700),(1167,534854781291855219797137703048),(1168,968391031162069145),(1169,3837337146331765317661),(1170,3837319117087835594788),(1173,65289927187904619238072468),(1175,7416419875631530279070),(1177,959366237305086084),(1183,99517145063570),(1184,7859263336088862007444),(1186,954875284611965077),(1187,32040260867454665727688722),(1188,1878068122071302204),(1189,1112518865903722660),(1190,3800421132487614603289),(1191,128657693294805),(1192,15705284821),(1194,9002839869818506780819),(1197,16779165911),(1199,107606942218116409842016276),(1202,11437373172956055117849),(1203,9076798001593970114583),(1204,1067481769849749549),(1208,9002835366218879410324),(1209,117112149655684),(1219,1603338098971090985),(1221,15839592529),(1222,1031425481885687944),(1223,16040312976),(1228,7969817698090406273160),(1231,534852968530387177594783252633),(1232,10404346509172259651611),(1233,463926292862312489),(1234,7416419880579332604062),(1237,11363577188362450542617),(1238,69217939963953137581228180),(1241,108312969625746),(1242,8449599696438547390597),(1247,7416415375880193605790),(1248,574473397570472579474476269700),(1250,32644834507274264206811172),(1254,93695551441260201340379161),(1262,30528070440149266311970841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480901,get4 s2480901 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480901 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110402e89a3092d 0x1c8c1e287430e82 0x6461d483c711ee 0x1cc4300828d0b65) (w 0x64419e83410e76 0x23dc19887430e46 0x16d40358621078a 0x1d041eb84a70b6e)) (q (w 0xf1c057873f0946 0x9cc24f81c90752 0x14ec43a859c80d7 0xea41e3827300d6) (w 0x202035c49f0392 0xc340688639090a 0x7f40fc825f0c62 0xa4c28581d70096))) (q (q (w 0x176c2638671130e 0x1f1c2c1873f0e86 0x12e02f873b0c02 0x19a402585790d8d) (w 0x1c1c37e805d0ee6 0x17e419d83430df6 0x188c294800d0e62 0x21d42ef85890b06)) (q (w 0x163c31e8717089e 0x16d42db806b0c3e 0x2262025c0af0e7e 0x1741ee803f0aaa) (w 0x1d02040c547079a 0xa3430084590356 0x594398873b0982 0x6461988343067e)))) (q (q (q (w 0x64402580810e45 0xf342c7863d0e2e 0x16dc311861f10ea 0x2bc39f806b0b6a) (w 0x61c24584be8097 0xfe42d686548357 0x1cec2a883170246 0xcec3b986690ed6)) (q (w 0x1cc437d87070dfa 0x1c8c294800d0bf2 0x26c242844f0bbe 0x26fc07741238e2e) (w 0x13cc1b780030052 0x10d425c839d0906 0xf342dd85b508b2 0x131c3e740298a8e))) (q (q (w 0xd1c27987430a42 0x1d041c083d707a2 0x20c401f85610052 0xea40d584850246) (w 0x64402e805f0096 0xf3431e8717089e 0x188c057873f0706 0x21d42c4858f0b06)) (q (w 0x16d42db806b0c3e 0x61c36087c48053 0x5942eb805d0e86 0x119425c84c10906) (w 0x2bc39f841f06e6 0x21d42c785830c46 0x16d42db806b0c3e 0x12e07a80290e7a))))) (q (q (q (q (w 0xd3402fc4e307f9 0x41c39785d70e86 0x1cfc22584850136 0xa439e8527015e) (w 0x16dc035861f10ea 0x124c1d440ef8b6a 0x61c0d584bf0247 0x10ec0b7805d01de)) (q (w 0x188c2dd804b0e82 0xa41bf85890b1e 0x16dc035861f10ea 0xd34482404b8b6a) (w 0xf5c1b987430f8a 0x11e424187410bae 0x60426084bf08b6 0x163c2c1804b0e2e))) (q (q (w 0x16dc035861f10ea 0xa439e844b0b6a 0x1242025c0af0e7e 0x128421d84830bae) (w 0xf4c1d4805d02de 0xdfc02583c1078e 0x163c2c488750052 0x1cfc035861f0c46)) (q (w 0x16ec2db85b5015e 0x12e0bf805c8053 0x172035c4bd1052 0x16d42de87010682) (w 0x2dc055800881df 0x128c21f87408157 0x2c400441658932 0x164430f416f8186)))) (q (q (q (w 0x187c40f851c8393 0x20ea0fcc4d70b0e 0x566226803302b2 0x18a20fec5830b7d) (w 0x219a12fc6090676 0x4bc1844273888e 0x4be06a823f026a 0x4d602a823d0829)) (q (w 0x22149c33b0c41 0x1d02059c0b3018a 0x110425e82b78946 0x14ec2a642b9887a) (w 0x11141b7c73d06bb 0x21d430f84a30e82 0x14bc0dc89c50bd6 0x15cc45683a8873b))) (q (q (w 0x15841ce87430af2 0x1d0c2978436873b 0x12241d481e30ae6 0xa9c23c84830776) (w 0x1cfc15880ba878b 0x271421e835911ba 0x15e439587430a5e 0x87c30383a903ae)) (q (w 0x17242db83c50ac2 0xea2158c39d0ab2 0x21d4303860504ea 0x35409b42758562) (w 0x248a1acc1510006 0x9dc374439d890a 0xf1c1be805d0752 0x128c2cd83cd07a6)))))) (q (q (q (q (q (w 0x187c3108173115a 0xac413a85eb10ea 0x9d62f8874082e7 0x162c22784490e7e) (w 0x1c5c29781b9138a 0xdec00c42b182e6 0x112429b873f0e82 0x1c5c21e858b089e)) (q (w 0xfec44283568033 0x19e40db85b10c76 0x23e047809f0d32 0x7d42f985350a31) (w 0xacc3e5873101b2 0x5cc38b81b10bf6 0x3662ea873d09a2 0x15cc1d486071159))) (q (q (w 0x158415887430af2 0x79e28f81e6836f 0x17cc172804702f9 0x1cc4336883b02b2) (w 0x26ac33f808f0506 0x1e5c323876b0cf2 0x69c2fc87070dfa 0x1fc39f809f03ce)) (q (w 0x6dc15382f70e2e 0x87c0b9801909be 0x50c306853e811f 0x1bb42f9800912e6) (w 0x68c39882830bba 0xacc3b682ad019e 0x50e2ea84d101f2 0x2409585e902a5)))) (q (q (q (w 0x35413d87eb025e 0x50c0458099047a 0x1b5a0a1c4d1065a 0x1cec2ea83130346) (w 0x191c33b80d90286 0x1fc1d287070f2e 0x23c1bb873d0066 0xa9c17b81b70032)) (q (w 0x660b98717043e 0x1f2c1a882650409 0xa2c33b87c7044e 0x1bf436d81a70b5e) (w 0x11444ee80330e0e 0x14bc0b98717079e 0x23e00c87430372 0x5c2fc844904e9))) (q (q (w 0x5e39e807f07e2 0x23c00b80a90e7d 0x643a1852f0372 0x5e03f81730e2e) (w 0x21d400cc53b0b2d 0x128c22a870a811f 0x3661f184530bda 0x1cfc39e845d1051)) (q (w 0x1d542a881f10932 0x1a240f9876b0e0a 0x178c32f86610cc6 0x145a0a1c44901ae) (w 0xb341b981f510ea 0x1bec39186891216 0x1cf41be81f10066 0x1d0422480d70bc6))))) (q (q (q (q (w 0x15ac0f7853a82b3 0x18741d5859d11ee 0x56422e8829082e 0x22c04d873f0bb2) (w 0x1cbc0a180f701f6 0x1d0406b84490846 0x1d40bb87310662 0x1740c48717030e)) (q (w 0x1d0c19d833f067a 0x26c242820680eb 0x1d2c39f873d0bf2 0x21d421e845308b2) (w 0x17b4251861f1052 0x1cc42f1860900ea 0x1740c48717030e 0x1d0c19d833f067a))) (q (q (w 0x1f64080822a80eb 0x82417780250bde 0x14f42cf41019106 0xea409880888287) (w 0x4c60b881688113 0x117c0a3846f1119 0x4e20a3c4c102ea 0xcac00441698676)) (q (w 0x94445685d10856 0x5ce2f7846d08d6 0x25c40ce81050981 0x1b3426e85950302) (w 0x188c2e9861f0682 0xa5401485ef115a 0x5d62f7861e820b 0x17ac30f84ad0b39)))) (q (q (q (w 0x25a40ad417d8a7a 0x19d44e0418983be 0x1f6c4aa803710aa 0x22320cec5d7046a) (w 0x30405c81130fa2 0x131c34387368227 0x1bec34487730a16 0xcc443a874b0bf2)) (q (w 0x130421e810b028e 0x42e2ca85830776 0x42c25581710451 0x44c15e850f0e6a) (w 0x91c130803b00ba 0x155c2c983bb0312 0x7d40c088170b2a 0xec10d88748077))) (q (q (w 0x1c9c03187248077 0x210439b410b8e52 0x1f1c085800d0e66 0x21d427585f90dfa) (w 0x116c231873f0e6a 0x42e2c1843d08be 0x1584085882d0981 0x205c2ca85570776)) (q (w 0x44e0c4822c8217 0xeec0c0803b0216 0xee2c785570b26 0x1c8c085c00d10e9) (w 0x5c62c18731028f 0x131c290885b0a15 0x178c2c1871710ea 0x122439f87310e86))))))) (q (q (q (q (q (q (w 0x5c408981f50752 0x155c2c983bb0076 0x18044a4403b902e 0x1edc39d86fd062e) (w 0x188c2ef85210676 0x1d0c38b85ef10ea 0x11b4244848b0e7e 0x158423c83a908d2)) (q (w 0x4120dbc5570776 0xea4234846d08d6 0xec0db85570776 0x6240ce403b902e) (w 0x51a082c5570b26 0x5cc39841478b06 0x25a4082888d028e 0xfc41dd85570076))) (q (q (w 0x51e24583a8820b 0x4161dd8557020a 0x4140b9c8bf0e7d 0x22fa082c5570776) (w 0xafa0cec5570776 0x66c0c8830b0272 0x44c4978039049a 0x14a439e87230312)) (q (w 0x11c437e87b7106a 0x16542c985610136 0x163c2ab89690bae 0xe638b88750bbe) (w 0xec01c844f0e2d 0x122c237846d08d2 0x1cfc1dd85570752 0x16aa01cc105033a)))) (q (q (q (w 0x17201dc76b0e1a 0xcc40c882cf0fae 0x218437041058bbe 0x188c2f6874101ae) (w 0x6241758731020a 0x20d4294873d0e46 0x1a2c33086fd0f6e 0x177c2b085010076)) (q (w 0xee39f8717089e 0xa5c184861b033d 0xc5c40b873b04a6 0xa401d830d063e) (w 0x163c43a87170136 0x11ac244848b0e7e 0xea4234846d08de 0x155c2c983bb08f2))) (q (q (w 0x5c201dc0390b2a 0xec01c82f105da 0xee14683ea8073 0xa4a082c5410b39) (w 0x207439341138bde 0x12520b8c17d0bd6 0x11141b9834b0512 0x17fc39e81898bc2)) (q (w 0x1c3427286190b52 0x1bec37e81f30f8e 0x646263854b0ac2 0x1d2c0c887e10e79) (w 0xc7c1dd896908f2 0x6440be87228323 0xeec4b485590aae 0x221c3a04191847a))))) (q (q (q (q (w 0x6440b8819b86fe 0xeec4b485570ab2 0x17fc0c441718e86 0x1bec0f985a90bfa) (w 0x178429684450bf2 0xeec0b881ec8313 0xeec0f641718912 0x111439e41918912)) (q (w 0x1d0c15d86fd0bf2 0x5c442c84790bc2 0x187a0b8c191047a 0x155c2ac85eb056e) (w 0x5c40cd83bb12d2 0xf5c07f41718322 0xd343e740ff8bc2 0x6462d085a30e7e))) (q (q (w 0x158423c88b50e7d 0x66c1a6873e8337 0x11e40c885f90dfa 0x112c39f419b8ac2) (w 0x5c639e81710336 0x21d43ad817d0e49 0x5c43a5852d10b2 0x120a0b8c7430776)) (q (w 0xeec0b9803907e2 0xea20bec1710ae6 0x15cc0b9419b8776 0x1bba0b9c3bb02e2) (w 0x1da43a087310402 0x24c30c84cd0bfa 0x1dac386834f0692 0x1bec37e890d0ee6)))) (q (q (q (w 0xc7c39e88350896 0x122c456817512b6 0x11e4233846908da 0x5f40b888170ac2) (w 0x15cc1dd83a902e6 0xf34082417182e2 0xd04310410582e2 0x10cc28541738bde)) (q (w 0x1abc31a8585099e 0xbcc15380a70cb2 0x33c03c811902e6 0x1dcc4cf881104c6) (w 0x5437d834703e6 0x129c2fc80ff0116 0x130422086f30932 0x11e411e80bb0e7e))) (q (q (w 0x3d41c085e1079a 0x1c8a00ac17108c6 0x18642d387431192 0x1bf43e3870d063e) (w 0x199408740a78bf2 0x1cc418f81ff0f92 0x204c36a86890ee6 0x43e2f08743036a)) (q (w 0x267c03b802300a5 0x5cc25784a700ba 0x237c391810f02ea 0x11e42318015014e) (w 0x4141e683bb0ac2 0x78c2ac854b0bc2 0xe042a3851f0336 0x151c0f781710a76)))))) (q (q (q (q (q (w 0x4140b885610a76 0xf342ce819b03c6 0x12d200ac74102e2 0xa3439d4053879a) (w 0x18f4391833d058e 0xcc439887170f66 0x1bcc37d809b0d12 0x1cfc22080530bf2)) (q (w 0x5d41c085df0e82 0x122424588ad0b7e 0x11e400a846908da 0x1d6c4ad401582e2) (w 0x561dd801500a7 0xe424140778e9a 0x5600a80770912 0x1d9a01cc0170e45))) (q (q (w 0x1de296844b035a 0x54260861d0b35 0x4162068944814f 0x55a087c12b02a5) (w 0x8f4291411984e2 0x4d20bec0c701a2 0x4cc181419b8232 0x13405b8156833b)) (q (w 0x144c4ad837c816f 0x18140cc851c833f 0x21d20ccc5eb0b0e 0x16fc1b885830f8a) (w 0x39a0d6c4a3110e 0x14fa073c45b094e 0x6de20083690f46 0xc120f3c04900b9)))) (q (q (q (w 0x20f2094c0d50252 0xcf40ce41ed8bb2 0xcfc094419d8c12 0x127402e41298c12) (w 0x81613782e08403 0xb8a103c34105c1 0x1e52104c5ef0676 0x118422f89b30ab6)) (q (w 0x3042ec897105da 0x89e19886228437 0x8a60c0886d00b9 0x10b447c849903f9) (w 0x1ddc16941fd8662 0x178c22480d70bf2 0x128c41788268457 0x117408c422d88a6))) (q (q (w 0x31c0be823d077a 0x8d614b819c8233 0x130a085c5830215 0x1fc05440a7814e) (w 0x4be151812e8153 0x8f422f80550335 0x1b944d9810c8337 0xa940a0813f027a)) (q (w 0x37c099819d0602 0x342c3410d8c12 0xe3c25d41338b06 0x4fe2518896827b) (w 0xb8406781f50871 0x17bc14e833b0412 0x36e0af80da8283 0x3620afc44b008d))))) (q (q (q (q (w 0x7ec4cf40e981d2 0x163c2c484a7093e 0x182419d81130c46 0x91e1e684630bde) (w 0x1ad2126c4a70c79 0x10400a82518d1e 0xcf431942538bce 0x9e43fe42638c12)) (q (w 0x1b4412b801684cb 0x166200bc1b9003e 0xea42a4858903c6 0x12f446e8039093e) (w 0x1cfc11e845f04ae 0x2ec391873d002e 0x8f439f401f8e86 0x118c1e682670986))) (q (q (w 0x7e05d801f0706 0xaf407081b30011 0xbb42f7855d064e 0x1e41e4862084df) (w 0x17ac2d784c9091a 0x210427281a30376 0xd3429785710c06 0x1f1c3b586fb0d12)) (q (w 0x112c2f183a50dfa 0xf6c1a987ee84eb 0x9e63e3876b0b5a 0xfdc240861704e9) (w 0x1bf43b588a904f2 0x14bc2f1810b074a 0x15c213dc44b069a 0x68c2f080ff0c2e)))) (q (q (q (w 0xbb408e82bd0e82 0xd34297827b0e62 0x120413a427b8896 0x1bf43b5890d1152) (w 0xd342f1810b074a 0x17842b842758896 0x47415e87410346 0x9ec13a873105da)) (q (w 0x45c251875284eb 0x9e441b427b897a 0x178c1d286fd0ed6 0x112c1a687230a5e) (w 0x12402242898e7a 0x2423c80ad02ae 0xaf43a081b301fe 0x1cc4176811d064e))) (q (q (w 0xd3422582750512 0x1c8c29780bb0e7a 0x166a022c0d10172 0x130c39880150216) (w 0x11423183cd04de 0x2e406881190e7e 0x2ec3a1801f0e5e 0x2e428a401f8e46)) (q (w 0x15c4398872f0bc2 0x15ac05d80f3002e 0x110448a8018802f 0x128c1d487410b12) (w 0x13042458493002a 0x1cf423183cd0986 0x1d0c2b580bb002e 0x662c48172802f)))))))) (q (q (q (q (q (q (q (w 0x741d4805d04f6 0xdb4253849f07a6 0x54446e84bd0986 0x8f43a480bb04e2) (w 0x1ebc22f813500aa 0xb5400b873f047a 0x5e05d8723003e 0x4a40ce81e702ad)) (q (w 0x8d4094805c803b 0x116304812e803f 0x44a00fc0d1003d 0x19bc0e240ad8c12) (w 0x4c26580a50c5a 0x257c27684e5116e 0x4e225834d0a5a 0x66c138835906d9))) (q (q (w 0x2ec3d788dd097a 0x117c09a8055047a 0x17ac30281f8814b 0x15fc3bc816c81e7) (w 0x6e4297834d0896 0x4762f282008227 0x1bf427386171095 0x113c05487b70432)) (q (w 0x1d02054c07f013e 0x256c198873112ca 0x1a243048621015a 0x1bec33d85eb10ea) (w 0x162c1e784290a06 0xea20b6c7170e7a 0x7162cd81b383ae 0x127c2c781e78762)))) (q (q (q (w 0x61c25c805d03f3 0x1ebc1e6845d02fe 0x98c02e4201847a 0x12f41e984a70aee) (w 0x11d210cc8dd0986 0x12fc1e0865306e6 0x86422984110e82 0x43402e42198c12)) (q (w 0x8640bf818700ea 0x1e5c189873b01aa 0x5b41e785610e0e 0x1cfc11e82010e7a) (w 0x14bc03f81b90152 0x43600b87170e86 0x1cf410cc3cd0b35 0x256c3a080ff069a))) (q (q (w 0x541d486050b12 0x113c23c848b0926 0x854174426f8e2e 0x21400d805d0682) (w 0x534004829b024e 0x54c0148049009a 0x16fa00dc0d102ae 0x1cc425180858682)) (q (w 0x49e2f085e30e82 0x15a43b587c70351 0x49c3db85710dfa 0x6c0bf818700ba) (w 0x21d40458091013a 0x113c1a686d10c7e 0x6e297826f0e2e 0x14bc281889b05cd))))) (q (q (q (q (w 0x131c44f409d8bc2 0x166c04785830c3a 0xa542f7809d0ac2 0x1a4c4088731019e) (w 0x7cc3b987c70ce2 0xf5c3db86fb0dfa 0x116424c87410bc2 0x1c5c22784c3097e)) (q (w 0x1cf41e6852f04de 0x140c29d409d8036 0x163c2cd859d0ac2 0x2740bf818700ba) (w 0x113c00d873d079a 0xf1c1d4401b8e2e 0x8425f8607013b 0xb7410984a312b6))) (q (q (w 0x9e437e402190ea 0x842ef862b0f72 0x5bc14c832105ea 0x34401488890116) (w 0x14bc1378717089e 0x54e1a6801b0346 0x20ec24080790351 0x1dac3e3853101f6)) (q (w 0x1edc38386fd0c8e 0x61c02e858f024e 0xcc0a9817702fe 0x6ec38b844f0a5e) (w 0x13c0aa40798036 0x11412281370752 0x127c444816f0162 0x13e06884bf0052)))) (q (q (q (w 0x1d04398828d032d 0xea4303895b02e6 0xec439d87b703ae 0x163c11a81270b36) (w 0x13c0bf818700ba 0x68c03c873d079a 0x14bc227826f0036 0x47200dc0d10e2e)) (q (w 0x12dc0bf81870746 0x4641cd814d1112 0x31c2ec85230402 0x34400d873f047a) (w 0x5c3a1810d0e5e 0x1a8c35b83c28037 0x1aac1bc802f071a 0x1b7441284810cee))) (q (q (w 0x16842f081910dbe 0xcc1a6857109da 0x113c48a852f036a 0x245443a836f0ad6) (w 0xbe2b5873f089e 0x1f1c3e588911025 0x7c438386fd0cee 0x154c3a0837d0bc2)) (q (w 0x17ac43a80c70bb2 0x162c0b689150e5e 0x15ac29781b50e7a 0x13e38b802f047a) (w 0x128c2c781ef0715 0x5fc0c384b900ba 0x13c1e687af08ba 0x6c2b5802f047a)))))) (q (q (q (q (q (w 0x1c8c00b87170e86 0x60425680a6802f 0x17bc00c81750c42 0x256c3a080110e62) (w 0x117c1d486050b12 0x1cbc2418489091e 0x116c3b1401181ea 0x44c3a0873d0946)) (q (w 0xc74008852f073a 0x91c39e401b8e5e 0x1e043f0802f8e62 0x1bf43a083810622) (w 0x1b7c3e385530f2e 0x10541a384e90052 0x4426381b90a5e 0x1cfc22f872f063a))) (q (q (w 0xa14017404f8036 0x206415784450e76 0xd541ea87410702 0xd1c014860f0826) (w 0x1bf443884e9032a 0x19f4341875d0ede 0x117c027808b0566 0x14bc008801b0e7e)) (q (w 0x131c18e81b900fe 0x122425840118e5e 0x1d042518355105e 0x10f42c58449079a) (w 0x6542b083470052 0x1dbc37e887109d2 0xacc39f86830eba 0x4438b80990152)))) (q (q (q (w 0x14bc18e8039098e 0x2232008c72f0372 0x42c4ad860710d2 0xf41bf401b802e) (w 0x225c38e83430426 0xbb4415892b0732 0x116c00d8731052a 0x1d0c00b80110946)) (q (w 0xbe02d824c8037 0x163c43a8381133d 0x541e6802f0b36 0xd1c1a6873d08c6) (w 0x6c3a0844101fe 0x1cfc24287430a5e 0x163c029401b802e 0x12e425e8181078e))) (q (q (w 0x60201cc4a308b6 0xf343f984b903f2 0xd3415d873d08c6 0x11042fc80ff0dfa) (w 0x6c01c87410bc2 0x1cfc24287430a5e 0x4cc4ad401b802e 0x1cc424783a90c0a)) (q (w 0x176428880e90bee 0x135c0cc40398182 0x1d0439e837d0d76 0xf62c482190e62) (w 0x188425684af014d 0x162401e85ef02ea 0x123c45f8605002a 0x4400d803908be))))) (q (q (q (q (w 0x3ca01ec743002e 0x203c27c83a90b66 0x1844300828d04ee 0xeac15a81d1068a) (w 0x235428883750a46 0x105c1ea878f0e32 0xcc430f84a70bb2 0x1184398810b0c42)) (q (w 0x117c2ad80c10e92 0x14ec26381ea809f 0x1ebc03a859d0e76 0x17e4222873d079a) (w 0x13b436a87c70dfa 0x188402781b50ad6 0x156c29787310216 0x176420b83d50e92))) (q (q (w 0x1d042f08461068e 0x1d0c22f80c10072 0x86c0b483ac8073 0x1e3c01c81ed12e2) (w 0x30422f803d082e 0x5c008801b0bb2 0x5dc317401b8e86 0x14c41e086610982)) (q (w 0x33c40440398ada 0x191c3b580f707f2 0x23a01ec7070dfa 0x5dc01e87b70bbe) (w 0xe439e83cd0982 0x14bc22786f30e82 0x10ec2e4895a8073 0x18ac067837110ea)))) (q (q (q (w 0x1a9c37e80f90476 0x113c01985310cc2 0xe2027c4a30bda 0xf3422c84b9002a) (w 0x128c2f6804f0e7a 0x26c29786f30e82 0x12b41d84039890a 0xcc44e6404f8b12)) (q (w 0x5d42df85eb0e62 0x18142c4804f0c3e 0x1c5c24784890752 0x1cec0e8883e80a7) (w 0xcc13980970116 0x1c1c32384490bc2 0x127c0f3407581ae 0x1cf422e83cd0972))) (q (q (w 0x35c085832f00ea 0x11242ec873105ea 0x14c38386470e2e 0x188203ac6fb0d12) (w 0xb0c43a851d05ae 0x1c641ea83ad092a 0xa542ec8749082e 0xf5424a40798bde)) (q (w 0x5dc46e802111c6 0x2d4064862f0012 0x176403c808b004a 0x17842fc87070c8e) (w 0xa543a1852f0892 0x109407d40218e7a 0x12f41e081770ca6 0x191c01084990972))))))) (q (q (q (q (q (q (w 0x11242f085f90e0e 0x1cf401987430a5e 0x127c19b84108043 0x181c30281c480f3) (w 0x181404e408f82ea 0x102c0ba808f0c0e 0x1cf41be802100f2 0x1d437d868900a6)) (q (w 0x14bc22485e10bf2 0x1c5c01c873f0e82 0x5c3a180110036 0xec424b83a88023) (w 0x7ec1c083948043 0x1c4010858910ea 0x12e40b3849f0316 0x4422e83cd0f5e))) (q (q (w 0x1bf434482bb00a6 0x178422485f90df6 0xe439f852f0e82 0x1d0c00b801b0e2e) (w 0x12f4414818a80a7 0xea430384890262 0xf8c229882f1036 0x251a038c4a301b2)) (q (w 0x22f404684ed1136 0x4401981b50ad6 0x191c029847f0e7a 0x17e437e87c70e0e) (w 0x1c43a084490bc2 0x1c5c00b80390e7e 0x463a1852f0036 0xea40fd81d7077d)))) (q (q (q (w 0x127c03680210b12 0x1ebc1e681670316 0x1b422e84b880db 0x34c46d84c91192) (w 0x441e687af02ee 0x1c1c37e86470f8e 0x11e4243847f0bf2 0x1d0402985e10892)) (q (w 0xe439f852f00e2 0x1d0c00b801b0e2e 0x1afc2d387ce8023 0x21200bc56b069a) (w 0xe631e801b8b1e 0x2b419d82050615 0x2b2029c5ef0c12 0x127c04740758b06))) (q (q (w 0xd0c02e83d30042 0x4439140218682 0x2e43d5879a8023 0x243203cc21f0176) (w 0x22a43e380130902 0x24741d0834d0ed6 0x1e5c3b587c71152 0x17e43c887070dfa)) (q (w 0x95c15c852d069a 0x21603f80bb04ce 0x127c0d5804b097d 0x78c0eb858f0752) (w 0xf342f3859d0097 0x1c5c1dc873d0a8e 0x87c3978483010a 0x1eac15e40858e7e))))) (q (q (q (q (w 0x1204009408d8172 0x1dac3e388b51152 0x642009c34d0a5a 0x4c37e87b70c2a) (w 0x1c5c309852d089e 0x87c0ad80d1011a 0xca4398408f8e7e 0x25e3db862b0bc6)) (q (w 0x1ee200fc297003d 0xbfc4d081250122 0x113c2f1828d066a 0x1cc401482a88123) (w 0x7c39d86010122 0x88433382370092 0x158c2b486370446 0x1dac00988a90ac2))) (q (q (w 0x1bec37e8689083a 0x14b41a6808f012e 0x3440468717089e 0x7e39f821f02b6) (w 0x179c2ce80150095 0x7c39e8547079a 0x7e0088743010a 0x452025c8750dfd)) (q (w 0x21603f852d0896 0x127c083863d0e2d 0x163c43a83a90a42 0x179c2ce81e303ae) (w 0x21439e83cd0a8e 0x443a1831d0146 0x21639f801f090a 0x71c34d818f01b9)))) (q (q (q (w 0x15a42d880a107ea 0xff41ec80930ac6 0x1dac3e3801307ee 0x17e437d86fd0d12) (w 0x3fc07a80650bc6 0x14b4242844b069a 0x26c3fa80968027 0xd3422580130e2e)) (q (w 0x4e242821f0a5a 0x1bcc25c84590e81 0xea404d8521093e 0x78c0eb871710ea) (w 0x179c130859d002a 0x4c39e8547079a 0x7c24280110e86 0x4e042872f0e7e))) (q (q (w 0x7e2f085e300c9 0x55a032c0a50025 0x1240c38009018a 0x4a4182805d0256) (w 0x8f4124833b053a 0x126304812f01aa 0x21625183670459 0x7d42df81cb0a2d)) (q (w 0x8ac06b808d8662 0x23e03f8285108e 0x8341a38563116d 0x193c0d7808b0836) (w 0xc4c3be80290b92 0xd4431082870c02 0x1240c280210e76 0x102c04787310bde)))))) (q (q (q (q (q (w 0x1f1c042874106fa 0x1bf434481f30f2e 0x14b40f886fb0e0e 0x1c5c100873d0b16) (w 0x1fc3a1801100ca 0x86009823d0e5e 0x1cf2024c20b040d 0x148429688750a9a)) (q (w 0x239411640658a3e 0x1392047c4a31036 0x186402585a70312 0x144a025c479002a) (w 0xd1c27284c70a7a 0x105c20a87190b86 0x193a025c40b0096 0x158c30784e1041a))) (q (q (w 0x70c342808b0096 0xc741428925035e 0x1c343e387070f2e 0x1fc22285f90dfa) (w 0xd0429281728097 0xbbc08080e50416 0xdf4205804b0e62 0x117c1c1808f0e82)) (q (w 0x4403280290026 0x12e3a1872f0042 0x4402582530e79 0x1cf2025c01308be) (w 0x129c24f83a90102 0x188c2c4840b10ea 0x17bc056833b04c6 0x19c38886090e62)))) (q (q (q (w 0x11242fc87070f2e 0x1c5c03880650e82 0x1cbc03f80210096 0x8600987430022) (w 0x12cc296822707d5 0x1cf439882830b8a 0x46424687170e82 0x114c22e86b3058a)) (q (w 0x5f406380d108be 0x56c00985d90e86 0x247a025c0110042 0x23541da89511036) (w 0x7344aa82c31282 0x87c22f87ab0182 0x562033c5d90022 0x22c06f82730662))) (q (q (w 0xc9419c82f90012 0x176439d81d10c12 0x23e1c1874102b6 0xa34423808d0455) (w 0x7cc34480d7011e 0x17e438386470df6 0x1d0420585e10892 0x24ca046c38306fa)) (q (w 0x17d435985ef11da 0x5403684b8811f 0x1cf422e83cd0bce 0x1940478731011a) (w 0x1d0c033871700e2 0x44010815b0026 0x72428740138096 0x172c48f89510946))))) (q (q (q (q (w 0x250416183b5082e 0x3044aa81cd0aea 0x862ec821f08be 0x132411881f50521) (w 0x12042ba853d098a 0x180c454884109ca 0x1f1c45a86ab0172 0x1cbc3da86890ed6)) (q (w 0x70437d86fd0e0a 0x15c42fc81a3037e 0x7c296834d0896 0x12e3a1856b043e) (w 0x19e03c82670e5d 0x179a025c04b0e7a 0x23dc2aa858912d2 0x1042a383cd0d6a))) (q (q (w 0x121403b873d08c6 0x7c00987430096 0x1cc439f8011043e 0x102c10785168097) (w 0xdf429685f900c6 0x110420f87430e7a 0xe0c033873e80c7 0xbc49f89a480cf)) (q (w 0x19c18a872f1332 0x1d0c03184630082 0xbbc10f801f0026 0x4402582d90882) (w 0xecc1d4402f8e7e 0x17ac29e88750efe 0x190c2d480168097 0x188a00bc485063e)))) (q (q (q (w 0x17b4304895b04ca 0x8f404240678946 0x3cc2bd406d805e 0x1b4c38d83310c46) (w 0x1b418c867d0d12 0x1ed40818109050a 0x4410f801f0026 0x128c2f6874308be)) (q (w 0x364067888706fe 0xcc40d6401f805e 0x19f434487730da6 0x33c39782850632) (w 0x8203bc74101b2 0x860178011127e 0x7c036807980ee 0x1d042f684a301c6))) (q (q (w 0x1cc4017845f0026 0x1294397401f8e86 0x66c46a830d11c2 0x1d0c11e80bb00aa) (w 0x82036c73d08be 0x22c439787b503ba 0x14b400f844500da 0x4c00887430e7a)) (q (w 0x7e398802f08be 0x8f405d813d0269 0x1eac03b402188be 0x38c0108079043e) (w 0x1d042f684a3110e 0x117c00880130e86 0x8600f8731005e 0x544028806f0985))))))))) (q (q (q (q (q (q (q (q (w 0x203c08b835b0ea6 0x8f405d8055026a 0x1512036c04108be 0x10422f856b0afa) (w 0xa1418c86830ede 0x8420f806d0e62 0x1ed4009802f003e 0x23da037c7430022)) (q (w 0x148403bc3cd10ea 0x443a1806f00f3 0x1904119406f803e 0x16442df40858e62) (w 0x6044a884af067a 0xccc10b84030272 0x21439785d90182 0x1bc036804108be))) (q (q (w 0x1d0c00f8021083e 0x7e01780110026 0x235408f84af0c45 0x14943808539076a) (w 0x16c105834101de 0xbbc08080e500b2 0xbc22f801f0bde 0x70423e401f8022)) (q (w 0x15c430188b509ca 0x14b4227856b1152 0x1bf43e3876b069a 0x122c43c402183e2) (w 0x151c1e684b9005f 0x166251804188b2 0x1a4c0f9806510a1 0x23da02dc5e30932)))) (q (q (q (w 0x1eb40bf8187131e 0x151c1e6805b005e 0x8439e80590e82 0x1c5c39885e30e7e) (w 0x1d0c0088013003e 0x1bf403c87b680b3 0x15ac02c809b08e2 0x1cfc010873d089e)) (q (w 0x7c38b87310bc6 0x1663a180110026 0x6fc320807702d9 0xdcc025405b8ad6) (w 0x12e24c849f085a 0xb341b981f50a2d 0x12c2df83311216 0x102c37d868903e6))) (q (q (w 0x178c39e837d03e2 0x12e3a080d70892 0x7ec02e81a10c21 0x61c1f3893f06c2) (w 0x105c20a88d502fe 0x12c22e87af0f82 0x1cbc2ec80c70aa6 0x4c008874300b6)) (q (w 0x8f400f87310e2e 0x944418405b80b2 0x12e4253818b007e 0x151c1e6851b0f5e) (w 0x1d0c038804b08ba 0x7c39887170022 0x1eb201fc05b00b2 0x25a2025c17f094e))))) (q (q (q (q (w 0x16242c788750102 0xbc02588f70bce 0x17840318547079a 0x7c00980110e82) (w 0x1aa017c73f007e 0x11e428b842f0682 0x83c16f858d10ea 0xee42ef81910e5e)) (q (w 0x1cfc227852d0042 0x1cf2010c4a30ad6 0xbc25180210082 0x1c5c00980110e86) (w 0x122010c03f003e 0xd0c0a2402f8bde 0x5b428180768083 0x50a024c56b037e))) (q (q (w 0xdb428183c7076e 0x105c20d81a308ba 0x31c2fa87a7011e 0x1124024872f0bb2) (w 0x7c38b80110e82 0x15ac010823d007e 0x1aa024c7430026 0x12425184530036)) (q (w 0x86010823d007e 0x12602980f10411 0x1d0422b86010e76 0x113c18a872f052a) (w 0x3ac49f404b8e2e 0x5c39e8459137e 0x12c251804100ca 0xc54397829505d6)))) (q (q (q (w 0x1d0c39f8717089e 0xfc00f80130022 0x1944e240178042 0xc7c3a1856b037e) (w 0x4e2020c0130042 0xa5417582c10092 0x1d0422480410e5e 0x7c38b80130022)) (q (w 0x1c400b8021007e 0x4600b8021003e 0x354094819d00b9 0x5e27a84be8027) (w 0x4e00e81830025 0x2200ec0b91079 0x11406a8221009a 0x8603a8138803f))) (q (q (w 0x95a01fc2990011 0x30c16240418176 0xf942394045834a 0x1754303849f0912) (w 0x175c00840498022 0x1660ef80108097 0x4202dc5430021 0x19ac0084063902e)) (q (w 0x1ae269801080cb 0x42036c4d50021 0x13fc008406f89de 0x1de27e801080eb) (w 0x4203cc4f70021 0x13c4008408186d2 0x2362bc8010810b 0x42048c3630021)))))) (q (q (q (q (q (w 0x75400840938a82 0x2760f48010812f 0x42050c1e10021 0x15cc00840a3839e) (w 0x29e3768010814b 0x42054c5650021 0x92c00840b59196 0x3263e18010818b)) (q (w 0x42069c94b0021 0x170400840d99182 0x37e12c801081bb 0x42071c3650021) (w 0x97400840e98eb2 0x3be381801081d7 0x42078c77b0021 0x26d400840f3935a))) (q (q (w 0x40e437801081f7 0x42084c27d0021 0xa7c008410d8502 0x45614780108227) (w 0x4208bc8a30021 0x2634008411985f6 0x20e0418010823b 0x4208fc7390021)) (q (w 0xfb400840438086 0x49e29a8010824b 0x42094c4d10021 0x2f4008412f8ba2) (w 0x4c620c8010817b 0x42099c4270021 0xffc00841358646 0x4f64198010826f)))) (q (q (q (w 0x420a1c6270021 0x1694008414589f6 0x54e1d78010829b 0x420aac1f70021) (w 0x1ea400841578812 0x56e2c0801082b3 0x420b3c1d30021 0x1b1c0084169865a)) (q (w 0x5ce0f2801082db 0x420bec2550021 0x58c008417f83b6 0x60e108801082c7) (w 0x420c2c47b0021 0xfbc0084187872e 0x62e36c80108313 0x420c7c35f0021))) (q (q (w 0x182c00841918486 0x65e33a8010832b 0xe22008c1b70021 0x6661d285330066) (w 0x1fe03f88f3109d 0x105c48f80570235 0x88202bc0fb015e 0x67a054c0a906d6)) (q (w 0x3ee2f5812910ea 0x4a443a81530eb5 0x167a07dc0fb0b6e 0x3ea08dc3cd00c6) (w 0x3ee43a812706ba 0x5ba087c0b1021d 0x12c17a88890192 0xa6c058817c824f))))) (q (q (q (q (w 0x124c08280428163 0x34409340438916 0x58c03a410582e6 0x126c44041278122) (w 0x4e06a80128253 0x3843de82090271 0x54e17682950096 0x25c42ae80e1023d)) (q (w 0x5a40c881b282c7 0x106c2e683e512e6 0x49c0044169815e 0x5f6031809301e2) (w 0x173c03680450011 0x46a022c0b10096 0x59c08b411b8126 0x1b40b380788323))) (q (q (w 0x59e0bd88a480db 0x16bc056858300e5 0x16b446785be82f7 0xb2c16786ef0662) (w 0x1bec03086890ee6 0x177c3f08373088a 0xd2030c0fb0a4e 0x1743ad83a900d6)) (q (w 0x18c2cd83d3078e 0x160c2df849f094e 0x8a201ac0fb001a 0xf82073c45b01ce) (w 0x1974210807d02d6 0x193431c839f0276 0x1a24449815d001e 0x19f4134827f00fe)))) (q (q (q (w 0x7fc00681b10cae 0xc6c2ef88490196 0x23f2007c0fb050a 0x584183407d8252) (w 0x242c21680310406 0x7f2018c0d70d52 0x177c1b9803b01ae 0xee07d81f30a4e)) (q (w 0x1fe0c880b302d1 0x19603280d10089 0x904096849f08ed 0x38c2e385cd032e) (w 0x43408a80790102 0x2bc031805b02fe 0x163c06a824e8103 0xdac2cc80a9044a))) (q (q (w 0x2042f3811500da 0x18c02d817f021a 0x6641a3807e80db 0x1cf4443874106e6) (w 0x63c11e837f0b16 0x1c8c03185df0e2e 0xf4c033407f81f6 0x20ec0bb87ad097e)) (q (w 0x1df439e873b02ca 0x1cbc241809f0236 0x191c3cb86fb03e6 0x1c5c39f87b70e0e) (w 0x19e07d85df0a52 0x60c32d8165002d 0x30c03b873d0086 0x114049829502de))))))) (q (q (q (q (q (q (w 0x344032810501e6 0x1bec0f9806702e6 0x14a403f873f0f6e 0x1c5c014806d0e46) (w 0x5e07d80630bbe 0x131444386510b31 0x42403c837f0e7a 0x5fc02d8063015e)) (q (w 0x50439d404381f6 0x1cbc17b88d900cb 0x1c8c4a687310a52 0x1cf2033c0fb0e2e) (w 0x26c2f3848500be 0x10c1a3873f089e 0x5c0318717021a 0x25440b4404381f6))) (q (q (w 0x56c0b981170952 0x6643cb834700ce 0x17e41b986fb0e0e 0x1c42c5873d0e82) (w 0x177c38b80af031e 0x3ec391852900c6 0xe44406873c80bf 0x17b425180c50126)) (q (w 0x1cbc3a0834707aa 0x41c2a883fd07f2 0x1bf4323876b090a 0x113c04d87b70e0e) (w 0x1c8c294805f0e7e 0x177c38b80170086 0x64c11c401781f6 0x177c01d80308087)))) (q (q (q (w 0x1bec0f983730a4e 0x1d2018c0fb0c56 0xee05780d909b2 0xec1a3898b070d) (w 0x221c3a083730a4e 0x8f40c7873d06fe 0x21420d403b81f6 0x44c0ac85d30166)) (q (w 0x2941d4860707ca 0x2bc02d803b011a 0x17bc38b818f0b16 0xc3c032403b847a) (w 0x149c38b872f05ee 0x187a02fc0fb0e46 0x47c24c80770b26 0x17241f38137092a))) (q (q (w 0x106c20a85cd07aa 0x6641a3805f018e 0x177c11e803b0e46 0x1aac1b986fb015e) (w 0x1cc42f7862b0e0a 0xdfc44387410062 0x5c0c7858b0e7a 0x1cea01dc0fb0e2e)) (q (w 0x26446c82ad02f6 0x3ec31587070f2e 0x19602c808e80bf 0x12a4218802101e5) (w 0x2bc0538117098a 0x18144a7402181f6 0x1244b985d30836 0x940378097013a))))) (q (q (q (q (w 0x162c05780b50042 0xcc14a85ef0e82 0xdfc44380650e46 0x3ec38b818f0e7a) (w 0x564254841a8043 0x2941d4860707ca 0xd1c0108171011a 0x1cbc03287230332)) (q (w 0x17bc01d831f00be 0x1dcc35580310e62 0x1d0437d870506e6 0x162c39e88870c56) (w 0x1c5c057818f06fe 0x8607d80170bbe 0x127c16d84f50f59 0x167405283a90b1e))) (q (q (w 0xc61e6859f030a 0x5943b6889d10ed 0x1bec38381f30f2e 0x27c018873d106a) (w 0x1c5c397848304b6 0x51a019c0fb0e7e 0x1d02018c031032a 0x1cc14682d112ce)) (q (w 0xb142c187310d72 0x5bc30f83310106 0x171c2e685cf0c46 0x1e406980f1098a) (w 0x1a2402c804b0bbe 0x3ec39f88350df6 0x165427a84da8077 0x1d02024c1710b1e)))) (q (q (q (w 0x5d44ad87311212 0x2341d486070092 0x1bec0f981650076 0xc439e837f106a) (w 0xcc025814300b2 0x1cfc00b871700b6 0x13d2018c0fb0042 0x127c0ba84bf0b1e)) (q (w 0x23405283a90c0e 0xce1e6816d002a 0xee2c4860502e9 0xea2024c48b0245) (w 0xf4c1e380ed07d2 0xec02484bf0f5a 0xdfc0b2801b09ea 0x17bc0f980330e7a))) (q (q (w 0xb42fc87310df6 0x177c01887230a52 0x1cfc38b844f002e 0x1d02018c0fb0042) (w 0x2941d4844305b6 0x120c2cf81850ac2 0x1cfc24287170e5e 0x1cc2019c3cd0126)) (q (w 0xac06b811d05d6 0x1d040bb80fd01ee 0x11c416d84bf0cc2 0x127c2f38561002a) (w 0x50c02c81950752 0x26c22780330096 0xf3418f87170e7e 0xf40bb84c08057)))))) (q (q (q (q (q (w 0x1d042f784a308b2 0xb42fc86f30e62 0xf3401587230a52 0x1c5c04d844f0bbe) (w 0xae07d873f090a 0x1424286826d0c99 0x3e407b838502f2 0x16b434d843b019e)) (q (w 0xfe42b7856707aa 0x128c0b383fd0c4a 0x191c3b584710bda 0x1c1c37e87410ee6) (w 0x149c41a86f30df6 0x1214015873d06fe 0x1cfc22780310136 0x177c38b80170042))) (q (q (w 0x8607a801781f6 0x3ec39181310e79 0xfc0c3402b802e 0x5c09e814d05e2) (w 0x51407188cc805b 0x2bc288845f0312 0xe9c4924031802e 0x4c41bf802b0a4e)) (q (w 0x117c39181a3000a 0xce07d8017015e 0x1e8c07282ef005d 0x1c8c05080330e62) (w 0xc2017c01708be 0x1cbc391802f00b6 0x1bf43f08740805f 0x1cc4342875d110e)))) (q (q (q (w 0xbc04580550202 0x4c41bf802b0e5e 0xae00b80fb0e46 0x2bc3c7855300ad) (w 0x1d02017c01708be 0xea440d803180c2 0xbcc2c1802f091e 0x87c164800d03fe)) (q (w 0x1cf405785110056 0xbe00b80fb031e 0xf5424a84990075 0x117c20a841701c6) (w 0x5c07d80af0a22 0x13c02180a68067 0x2b400c80110abe 0x18142c4803b00d6))) (q (q (w 0x5424783a90bde 0x1cc449087410066 0x63c1bf873d005e 0x3ec00b80af0a22) (w 0x160c44380308023 0x6607d800d03fe 0x143411f81f50249 0x1e243be85af0e76)) (q (w 0x1c1c3b98797055a 0x1d041b987e10df6 0x6439889210f46 0x140c7837f0e7a) (w 0x1cbc2ef845f015e 0x154045802b0a52 0x440128883017e 0x1c8a002c01701f6))))) (q (q (q (q (w 0x5c00280c1005a 0x7fc08580608023 0x17bc0b1401981f6 0x221c3a080190e62) (w 0x2bc00280c108be 0x5c0c7873d06fe 0x1cfc002c01101f6 0x8c295822e8023)) (q (w 0x5c07d817f006e 0x9632d81188047 0x18c02d810d0046 0x24c0934023800a) (w 0xcc445c402b80c6 0x1cc40c580350df6 0x3ec031872f0e46 0x8e011802d8022))) (q (q (w 0xbbc0ab81d90011 0xf7a017c01700b6 0x9ac000854f07e6 0x18043be82fd05fe) (w 0x354090873b050e 0x2dc0a881a7012a 0x57c05d804d04ae 0x2c015873d0896)) (q (w 0x1c1c3cb86fb083a 0x14a40c586fd0e1a 0x3ec00b801100c6 0xdcc06d88808003) (w 0x39c3be8741087e 0x1cf400981650e76 0xae43f9804706fe 0x1e8c0c681830302)))) (q (q (q (w 0x7cc3cb80010012 0x62c37d87070dfa 0x177c241872f0e46 0x8c01782c900c6) (w 0x5c07d80210022 0x18c00f4001800a 0x5c22d813e8017 0x118c04886b48027)) (q (w 0x1f200fc017006e 0xea43a0846706e6 0x12f436783c708b6 0x1e5c0b282ab097e) (w 0x1bec38380bb03e6 0x1cf422588350a0e 0x2840148103003e 0x4439882850bbe))) (q (q (w 0xe0200fc01701f6 0x118c3d984b90946 0xae00b80fb079a 0x28c015802901d1) (w 0x16c00f81970012 0x3a017c0050002 0x1cc401787230a52 0x4397825b0906)) (q (w 0xbe00280fb0042 0xae015801502d9 0xbbc0ab81330011 0xce00b803180b6) (w 0x99c251839d0e81 0x5c00883830072 0x1cec2c1825e806f 0xa1c3b984990a12)))))))) (q (q (q (q (w 0xf5c24a83730b5e 0x15fc3a087f70df6 0xdfc39e80130896 0x14a401cc5ef006e) (w 0x1cbc12d80330e46 0x3ec01780010bbe 0x52c11240018022 0x9c10e80cd0446)) (q (w 0x18c0bf810d0222 0x9e00b80fb000a 0x33437e883504cd 0x96c3b6801f0eba) (w 0x4045805b004e 0x3ec39787310906 0x7e00280170022 0x1c8c294800f0059))) (q (q (w 0x843978731003e 0x5c018801f81f6 0x2c0af873c804f 0x1cec15981a30236) (w 0x2e008808b0efa 0xb600b831d0081 0x1c1c37e87970015 0x2e00880630316)) (q (w 0x1d7439e86fd0afd 0x2c0d882b3006e 0x9c3918529005a 0x22c241872f003e) (w 0x1407d80110002 0x14012810c8003 0xf1c044805c8017 0x12fc2c7801f87a6)))) (q (w 0x5942e385cf0c3e 0x7cc06e80e90312 0x2ec05586fb0346 0x141c41a8029124a) (w 0xac39e85270896 0x400380030e62 0x4400b805b0e5e 0x12c00501f6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474706),(2,213),(5,11342479404),(6,60480052191273),(7,3837170494451170484248),(8,84),(9,14430027959),(10,1941725),(11,152),(12,47833655205929),(13,14899667119),(14,9002857885317668741148),(15,70729871988215018765320339),(16,25),(17,12215287852),(18,990891985660616764),(22,14764449845),(26,104457295986729),(28,3711973142753398759425723121115177),(29,15772401847),(34,1022420481653178396),(36,15705284636),(37,2007221),(40,918813498284212269),(41,6899911046516069056557),(44,12148088997),(45,1908905),(49,1941548),(52,257522661405694339059005366313),(59,1099008066618687652),(61,63144699238988855351317261253527961624),(67,117661972979867),(73,1908937),(75,12148056227),(85,89070710726684),(88,846776245613330460),(92,99516071190556),(93,10805780508),(94,846776247694598277),(100,103366442524835),(104,103915995889692),(111,102816485113900),(116,73753035303672658330419332),(117,103365100011564),(119,846776247694557330),(125,102),(127,3837337146881655611460),(135,66497856896848966259466268),(141,1646636),(149,102814740275228),(151,100617461899397),(154,99517145047084),(156,103916331442205),(158,99517144965267),(164,103916399665180),(166,99517144965253),(167,6936696432327499284508),(169,6752323566632754847773),(170,110513066680473),(175,1878047778757058589),(178,1540353675020116041),(185,12148056108),(190,110513066491948),(197,1693483207968071721),(203,15234908292),(222,1062952328544673836),(245,15237542083521692524599),(249,3383639),(260,842274297670418582),(348,120957017202773),(355,11437445230550093021225),(364,100616656592982),(405,74355690229874573739974759),(437,116561655931021),(447,13423403111),(448,14362927207),(460,968378385771700377),(462,468422195707027485),(466,1693418336983523369),(526,3383611),(577,14832795828),(585,14832738332),(735,15973728446),(836,3383607),(889,468424944620576788),(902,3416445),(910,99516675203221),(971,3547445),(985,110514207531161),(1024,15973843089),(1037,1925335),(1121,13422633063),(1150,103367511432038939215175750),(1197,16779165911),(1208,9002835366218879410324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480901 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xb8c39d833100f5 0x82420e87970e1a 0x1bec38386fd0bde 0x11042ef839d0bf2) (w 0x2c07d80110042 0x107c1c087b31186 0x38415082d905de 0x4001802d004a)) (q (w 0x3ec00b872f0906 0x3c0114003800a 0x1c8c294872f0e62 0x2e07d80210006) (w 0xec00d801f097d 0x57c0b280bb0156 0x1bf40f9811b0e7a 0x1c031818b0df6))) (q (q (w 0x3ec00880170542 0xb4294800b0072 0x120c39780030e46 0x4407d80010bbe) (w 0x14a407d4001800a 0x1e17680168007 0x3ea005c4850021 0xdfc07d400f83fe)) (q (w 0x7e22580108037 0x3ea010c5df01f5 0x110400840238a0a 0x9e1eb8010804b) (w 0x42014c2c701f5 0x14074402b8de6 0xbe47e8010805b 0x5a018c005010d)))) (q (q (q (w 0xe0407d40338732 0x5c19580fa806f 0xee09780168073 0x5a01ec0bd002d) (w 0x4f400b403f88c6 0x10e0a680168083 0x5a002c00506d5 0x55400b40478e3a)) (q (w 0x13e03480fa809b 0x5a006c00d01f5 0x2ec00b405592e2 0x17605c801680af) (w 0x4202fc2b90021 0x54c00b401181fe 0x5e00e801680c3 0x5f403b800501d5))) (q (q (w 0x34402280b100c6 0x1600081730096 0x10409a80430011 0x6f4023401d8002) (w 0xcc4014404581be 0x1bec344828d006a 0x46c39e801f074a 0x403180450e76)) (q (w 0x7e00e87230042 0x4c045802b0e81 0x6c00f873100aa 0x5cc025800b0236) (w 0x743918003000a 0x13401640058002 0x16402d8043032e 0x4e000804b0082))))) (q (q (q (w 0x124c2c1880100a1 0x43c006814f002a 0x5c07787310256 0x12c14b8149007a) (w 0x15c000805d000a 0xbc01181ea802b 0x12642518741004e 0x7cc16783310b7e)) (q (w 0x842fc86fb0d12 0x12200bc583051a 0x9402f87411036 0xc006800f002e) (w 0x3e00a873b00ae 0x25c00485ef0071 0x3c398803b00aa 0x174009804b0e46))) (q (q (w 0xfc1c9400f8002 0x1cf41a38093079a 0x1d0401280190022 0x1cea008c003006e) (w 0x16fc3048331009e 0x160c00884a312b6 0xe0018005001a 0x14c01980310ba5)) (q (w 0x32409c833b0c12 0x1842f78009032e 0x1cc400382950076 0x12c391800b0006) (w 0x3c00980050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h88 h96 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u112 := (R (R (R Z4072 u32 32) u48 48) u96 96)
  have u127 := (R (R (R Z4078 u32 32) u63 63) u96 96)
  have good : Claims4 f s2480901 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z932,Z2148,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z418 65),(R (R Z1206 u32 32) u56 56),(R u62 Z2346 62),Z3566⟩,⟨Z574,Z1494,Z2594,Z3861⟩,⟨(R u112 Z791 112),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2804 u126 126),(R u112 Z791 112)⟩⟩,⟨⟨(R u65 Z67 65),(R Z992 u28 28),Z2174,(R (R u127 Z3259 127) u128 128)⟩,⟨Z458,(R u121 Z1277 121),(R u112 Z2412 112),Z3644⟩,⟨Z599,Z1531,(R u60 Z2649 60),Z3982⟩,⟨Z859,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2920 57),Z859⟩⟩,⟨⟨Z187,Z1053,(R u60 Z2226 60),Z3333⟩,⟨Z482,Z1337,(R (R u112 Z2486 112) u128 128),Z3712⟩,⟨Z682,(R u127 Z1597 127),(R u120 Z2685 120),(R (R Z4071 u32 32) u96 96)⟩,⟨Z883,Z2011,(R u121 Z2936 121),Z883⟩⟩,⟨⟨(R u7 Z340 7),(R Z1128 u88 88),Z2264,Z3433⟩,⟨Z522,Z1389,Z2548,Z3784⟩,⟨(R u7 Z725 7),Z1753,Z2753,(R u7 Z725 7)⟩,⟨Z906,(R Z2086 u33 33),(R u60 (R u57 Z3002 57) 60),Z906⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z945,Z2159,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z436,(R u57 Z1244 57),(R u112 Z2356 112),Z3572⟩,⟨Z578,Z1498,Z2615,Z3866⟩,⟨(R u112 Z802 112),Z1842,(R u127 (R u120 Z2834 120) 127),(R u112 Z802 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1004,Z2193,(R u127 Z3263 127)⟩,⟨Z462,Z1305,(R u127 Z2427 127),Z3656⟩,⟨Z628,(R (R Z1548 u96 96) u126 126),(R u60 Z2656 60),Z3993⟩,⟨Z868,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2924 57),Z868⟩⟩,⟨⟨Z287,Z1062,(R u60 Z2233 60),Z3353⟩,⟨Z486,Z1341,(R u57 Z2493 57),Z3722⟩,⟨Z690,Z1723,(R Z2697 u124 124),Z4106⟩,⟨Z889,(R u112 Z2052 112),(R u121 Z2940 121),Z889⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1139 7),(R u101 Z2304 101),Z3458⟩,⟨Z529,Z1393,(R Z2565 u58 58),Z3810⟩,⟨(R u71 Z742 71),Z1758,(R u62 Z2770 62),(R u71 Z742 71)⟩,⟨Z910,(R u121 Z2102 121),(R u57 Z3015 57),Z910⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z954,Z2163,(R u64 (R u62 Z3172 62) 64)⟩,⟨Z444,(R u57 Z1251 57),(R u112 Z2368 112),Z3579⟩,⟨Z586,Z1506,Z2639,Z3876⟩,⟨(R u65 Z840 65),Z1852,(R u127 Z2847 127),(R u65 Z840 65)⟩⟩,⟨⟨Z159,Z1020,Z2217,Z3321⟩,⟨Z472,(R Z1313 u58 58),(R u112 Z2466 112),Z3665⟩,⟨Z638,Z1553,Z2663,(R (R Z4035 u32 32) u96 96)⟩,⟨Z875,(R u101 Z1933 101),(R u57 Z2928 57),Z875⟩⟩,⟨⟨(R Z296 u69 69),Z1076,(R u60 Z2243 60),Z3386⟩,⟨Z496,(R Z1364 u28 28),(R u121 Z2516 121),Z3756⟩,⟨Z700,Z1728,(R u37 Z2712 37),Z4142⟩,⟨Z895,(R u120 Z2056 120),(R u121 Z2944 121),Z895⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1167 71),(R u101 Z2317 101),Z3500⟩,⟨(R Z541 u67 67),Z1434,Z2573,Z3830⟩,⟨(R u71 Z749 71),Z1765,(R Z2776 u56 56),(R u71 Z749 71)⟩,⟨Z915,Z2117,(R u121 Z3039 121),Z915⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z966 u67 67),Z2167,(R u62 (R Z3183 u58 58) 62)⟩,⟨Z452,(R u121 Z1270 121),Z2382,Z3610⟩,⟨Z595,Z1517,Z2644,Z3948⟩,⟨(R u65 Z849 65),Z1868,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R u65 Z849 65)⟩⟩,⟨⟨Z183,Z1032,Z2221,Z3325⟩,⟨Z478,Z1329,(R (R u112 Z2482 112) u128 128),Z3699⟩,⟨Z652,Z1590,Z2677,Z4045⟩,⟨Z879,(R u101 Z1938 101),(R u121 Z2932 121),Z879⟩⟩,⟨⟨(R u71 Z321 71),(R Z1123 u88 88),(R u112 Z2254 112),Z3417⟩,⟨Z512,Z1378,(R u121 Z2529 121),Z3778⟩,⟨(R u7 Z710 7),(R Z1737 u33 33),(R u101 Z2734 101),(R u7 Z710 7)⟩,⟨Z902,(R u57 Z2070 57),(R u121 Z2982 121),Z902⟩⟩,⟨⟨(R u1 Z389 1),(R u71 Z1175 71),Z2329,Z3524⟩,⟨(R Z570 u28 28),Z1447,Z2590,Z3854⟩,⟨Z759,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2791 120),Z759⟩,⟨Z921,(R Z2140 u58 58),(R u60 (R (R Z3076 u28 28) u58 58) 60),Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z935,Z2150,(R u57 Z3123 57)⟩,⟨(R u65 Z422 65),Z1235,Z2347,Z3568⟩,⟨Z575,Z1495,Z2597,Z3862⟩,⟨Z795,Z1818,Z2806,Z795⟩⟩,⟨⟨(R u65 Z68 65),(R Z994 u28 28),Z2179,(R (R u127 Z3260 127) u128 128)⟩,⟨Z459,(R u121 Z1279 121),(R u127 (R u112 Z2414 112) 127),Z3645⟩,⟨Z602,Z1532,Z2650,(R (R Z3984 u32 32) u96 96)⟩,⟨Z864,(R u101 Z1891 101),(R u57 Z2921 57),Z864⟩⟩,⟨⟨(R Z188 u67 67),Z1054,Z2227,Z3335⟩,⟨Z483,Z1338,(R (R u112 Z2487 112) u128 128),Z3713⟩,⟨Z684,(R u127 Z1598 127),(R u120 Z2686 120),(R (R Z4073 u32 32) u96 96)⟩,⟨Z884,(R (R (R Z2035 u39 39) u48 48) u56 56),(R u121 Z2937 121),Z884⟩⟩,⟨⟨(R u7 Z341 7),Z1129,(R u112 Z2267 112),Z3437⟩,⟨Z523,Z1390,Z2553,Z3786⟩,⟨(R u71 Z736 71),Z1754,(R u62 Z2758 62),(R u71 Z736 71)⟩,⟨Z907,(R u121 Z2093 121),(R u60 (R u57 Z3003 57) 60),Z907⟩⟩⟩,⟨⟨⟨Z35,Z948,Z2160,(R u121 Z3149 121)⟩,⟨Z440,(R u57 Z1245 57),(R u112 Z2359 112),Z3574⟩,⟨Z581,Z1499,Z2616,Z3868⟩,⟨(R Z805 u96 96),Z1843,(R u127 (R u120 Z2837 120) 127),(R Z805 u96 96)⟩⟩,⟨⟨Z141,(R Z1017 u88 88),Z2194,Z3317⟩,⟨Z467,(R (R Z1310 u28 28) u58 58),(R u112 Z2462 112),Z3658⟩,⟨Z631,(R (R Z1549 u96 96) u126 126),Z2657,Z3994⟩,⟨Z869,(R u37 Z1910 37),(R u57 Z2925 57),Z869⟩⟩,⟨⟨Z289,(R Z1070 u69 69),(R u60 Z2237 60),Z3382⟩,⟨Z487,Z1355,(R u57 Z2497 57),Z3724⟩,⟨Z695,Z1724,Z2700,Z4108⟩,⟨Z891,(R u120 Z2053 120),(R u121 Z2941 121),Z891⟩⟩,⟨⟨(R u71 Z361 71),(R u7 Z1143 7),(R u101 Z2307 101),Z3469⟩,⟨Z535,Z1422,(R Z2566 u58 58),Z3822⟩,⟨(R u71 Z745 71),(R Z1760 u97 97),(R u62 Z2771 62),(R u71 Z745 71)⟩,⟨Z911,(R u121 Z2106 121),(R u127 (R u121 Z3036 121) 127),Z911⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z958,Z2164,(R u64 (R u62 Z3173 62) 64)⟩,⟨Z447,(R u57 Z1254 57),(R u112 Z2370 112),Z3589⟩,⟨Z587,(R u62 Z1507 62),Z2641,Z3877⟩,⟨(R u65 Z843 65),Z1865,(R u120 Z2886 120),(R u65 Z843 65)⟩⟩,⟨⟨Z161,(R Z1021 u88 88),Z2218,Z3322⟩,⟨Z473,(R (R Z1314 u28 28) u58 58),(R u112 Z2468 112),Z3666⟩,⟨Z644,Z1564,(R u60 Z2667 60),Z4038⟩,⟨Z876,(R u101 Z1934 101),(R (R u57 Z2929 57) u58 58),Z876⟩⟩,⟨⟨(R Z298 u69 69),Z1080,(R u112 Z2250 112),Z3388⟩,⟨Z497,(R Z1365 u28 28),(R u121 Z2519 121),Z3763⟩,⟨Z701,Z1732,(R u37 Z2714 37),Z701⟩,⟨Z897,(R u120 (R u112 Z2057 112) 120),(R u121 Z2945 121),Z897⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1169 71),(R u101 Z2320 101),Z3508⟩,⟨(R Z545 u67 67),(R (R Z1442 u96 96) u124 124),Z2584,Z3833⟩,⟨(R u71 Z751 71),Z1773,(R u120 Z2780 120),(R u71 Z751 71)⟩,⟨Z916,Z2124,(R u121 Z3040 121),Z916⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z968 u67 67),Z2168,(R u127 Z3255 127)⟩,⟨Z453,(R u121 Z1271 121),(R (R (R Z2406 u39 39) u48 48) u63 63),Z3620⟩,⟨Z596,(R u62 Z1518 62),Z2645,Z3952⟩,⟨(R u65 Z851 65),Z1869,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R u65 Z851 65)⟩⟩,⟨⟨Z184,(R Z1046 u5 5),Z2222,Z3327⟩,⟨Z479,Z1331,(R u112 Z2483 112),Z3707⟩,⟨Z675,(R u127 Z1592 127),(R u120 Z2679 120),(R (R Z4050 u32 32) u96 96)⟩,⟨Z880,(R u101 Z1939 101),(R u121 Z2933 121),Z880⟩⟩,⟨⟨(R u71 Z330 71),(R Z1124 u88 88),(R u112 Z2256 112),Z3424⟩,⟨(R Z514 u3 3),Z1381,(R u121 Z2532 121),Z3780⟩,⟨(R u7 Z713 7),Z1749,(R u101 Z2742 101),(R u7 Z713 7)⟩,⟨Z903,(R u57 Z2074 57),(R (R Z2998 u124 124) u126 126),Z903⟩⟩,⟨⟨(R u1 Z392 1),(R Z1177 u88 88),(R u62 Z2335 62),Z3550⟩,⟨(R Z571 u28 28),Z1469,Z2591,Z3858⟩,⟨Z769,Z1799,(R u120 Z2792 120),Z769⟩,⟨Z922,(R Z2141 u58 58),Z3105,Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z943 u3 3),Z2155,(R u127 (R u121 Z3142 121) 127)⟩,⟨(R u65 Z424 65),(R u57 Z1239 57),(R u62 Z2348 62),Z3569⟩,⟨Z576,Z1496,Z2606,Z3863⟩,⟨(R u112 Z797 112),Z1822,(R (R (R Z2830 u39 39) u56 56) u63 63),(R u112 Z797 112)⟩⟩,⟨⟨(R u65 Z69 65),(R Z995 u28 28),Z2188,(R (R u127 Z3261 127) u128 128)⟩,⟨Z460,(R u121 Z1280 121),(R u112 Z2415 112),Z3651⟩,⟨(R Z621 u5 5),Z1534,Z2651,Z3987⟩,⟨Z865,(R u101 Z1892 101),(R u57 Z2922 57),Z865⟩⟩,⟨⟨(R Z190 u67 67),Z1056,(R u60 Z2231 60),Z3337⟩,⟨Z484,Z1339,Z2488,Z3716⟩,⟨Z687,(R Z1600 u96 96),Z2689,(R (R Z4074 u32 32) u96 96)⟩,⟨Z885,(R u120 Z2049 120),(R u121 Z2938 121),Z885⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1135 7),(R Z2273 u124 124),Z3439⟩,⟨Z525,Z1391,(R Z2562 u58 58),Z3789⟩,⟨(R u71 Z739 71),Z1755,Z2760,(R u71 Z739 71)⟩,⟨Z908,(R u121 Z2096 121),(R u57 Z3013 57),Z908⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z950,Z2161,(R u121 Z3150 121)⟩,⟨Z441,(R u57 Z1248 57),Z2362,Z3577⟩,⟨Z583,Z1500,Z2618,Z3874⟩,⟨Z811,Z1844,(R u120 Z2839 120),Z811⟩⟩,⟨⟨Z155,(R Z1018 u88 88),Z2195,Z3318⟩,⟨Z469,(R (R Z1311 u28 28) u58 58),(R u112 Z2463 112),Z3661⟩,⟨Z632,(R (R Z1550 u96 96) u126 126),(R u60 Z2661 60),(R (R Z4002 u32 32) u96 96)⟩,⟨Z871,(R u37 Z1911 37),(R u57 Z2926 57),Z871⟩⟩,⟨⟨Z290,(R Z1072 u69 69),Z2238,Z3384⟩,⟨Z491,(R Z1362 u28 28),(R u57 Z2499 57),Z3752⟩,⟨Z697,Z1726,(R u37 Z2703 37),Z4109⟩,⟨Z892,(R u120 (R u112 Z2054 112) 120),(R u121 Z2942 121),Z892⟩⟩,⟨⟨(R u71 Z362 71),(R u7 Z1148 7),(R u101 Z2310 101),Z3471⟩,⟨Z538,Z1423,(R Z2567 u58 58),Z3823⟩,⟨(R u71 Z746 71),(R Z1761 u97 97),Z2772,(R u71 Z746 71)⟩,⟨Z912,(R u121 Z2109 121),(R u127 (R u121 Z3037 121) 127),Z912⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z961,Z2165,(R u64 (R u62 Z3174 62) 64)⟩,⟨Z450,(R u121 Z1265 121),Z2373,Z3591⟩,⟨Z593,(R u62 Z1509 62),Z2642,Z3881⟩,⟨(R u65 Z845 65),Z1866,(R u120 Z2888 120),(R u65 Z845 65)⟩⟩,⟨⟨(R Z163 u3 3),(R Z1022 u88 88),Z2219,Z3323⟩,⟨Z476,Z1322,(R u112 Z2472 112),Z3670⟩,⟨(R Z647 u69 69),Z1565,(R u120 Z2674 120),Z4042⟩,⟨Z877,(R u101 Z1936 101),(R u121 Z2930 121),Z877⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1083,Z2251,Z3390⟩,⟨Z499,(R Z1366 u28 28),(R u121 Z2523 121),Z3775⟩,⟨Z702,(R Z1734 u33 33),(R u37 Z2719 37),Z702⟩,⟨Z899,Z2064,(R u121 Z2980 121),Z899⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z1171 71),(R u101 Z2322 101),Z3512⟩,⟨Z546,(R (R Z1445 u96 96) u124 124),Z2588,Z3835⟩,⟨Z754,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2783 120),Z754⟩,⟨Z917,Z2126,(R u121 Z3041 121),Z917⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z969 u67 67),Z2169,(R u127 Z3257 127)⟩,⟨Z455,(R u121 Z1274 121),(R u112 Z2409 112),Z3632⟩,⟨Z597,(R u62 Z1519 62),Z2646,Z3955⟩,⟨(R u65 Z853 65),Z1870,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R u65 Z853 65)⟩⟩,⟨⟨Z185,Z1050,Z2223,Z3328⟩,⟨Z480,Z1335,(R (R u112 Z2484 112) u128 128),Z3708⟩,⟨Z679,(R u127 Z1594 127),(R u120 Z2680 120),(R (R Z4067 u32 32) u96 96)⟩,⟨Z881,(R u101 Z1940 101),(R u121 Z2934 121),Z881⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1125 u88 88),(R u112 Z2260 112),Z3425⟩,⟨(R Z515 u3 3),Z1384,(R Z2537 u97 97),Z3782⟩,⟨(R u7 Z722 7),Z1750,(R u101 Z2745 101),(R u7 Z722 7)⟩,⟨Z904,(R u57 Z2076 57),Z2999,Z904⟩⟩,⟨⟨(R u1 Z402 1),Z1183,Z2336,Z3563⟩,⟨(R Z572 u28 28),Z1470,Z2592,Z3859⟩,⟨(R (R Z782 u32 32) u48 48),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2795 120),(R (R Z782 u32 32) u48 48)⟩,⟨Z924,(R Z2143 u58 58),(R u62 (R u57 Z3110 57) 62),Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z944,Z2157,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u65 Z431 65),(R u57 Z1242 57),(R u62 Z2349 62),Z3570⟩,⟨Z577,Z1497,Z2610,Z3864⟩,⟨(R u112 Z799 112),Z1839,(R u120 Z2833 120),(R u112 Z799 112)⟩⟩,⟨⟨(R u65 Z70 65),(R Z996 u28 28),Z2191,(R (R u127 Z3262 127) u128 128)⟩,⟨Z461,Z1288,(R u127 (R u112 Z2418 112) 127),Z3653⟩,⟨Z626,Z1543,(R u60 Z2655 60),Z3991⟩,⟨Z866,(R u101 Z1901 101),(R u57 Z2923 57),Z866⟩⟩,⟨⟨Z285,Z1058,Z2232,Z3339⟩,⟨Z485,Z1340,(R u57 Z2490 57),Z3721⟩,⟨Z688,Z1712,(R u120 Z2692 120),Z4105⟩,⟨Z887,(R u120 (R u112 Z2051 112) 120),(R u121 Z2939 121),Z887⟩⟩,⟨⟨(R u7 Z343 7),(R u7 Z1137 7),Z2276,Z3446⟩,⟨Z526,Z1392,(R Z2563 u58 58),Z3792⟩,⟨(R u71 Z740 71),Z1756,(R u62 Z2762 62),(R u71 Z740 71)⟩,⟨Z909,(R u121 Z2100 121),(R u57 Z3014 57),Z909⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z952,Z2162,(R u64 (R u62 Z3160 62) 64)⟩,⟨Z443,(R u57 Z1250 57),(R u112 Z2366 112),Z3578⟩,⟨Z584,Z1505,Z2619,Z3875⟩,⟨(R u1 Z814 1),Z1845,(R u127 (R u120 Z2841 120) 127),(R u1 Z814 1)⟩⟩,⟨⟨Z158,(R Z1019 u88 88),Z2205,Z3319⟩,⟨Z470,(R (R Z1312 u28 28) u58 58),(R u112 Z2465 112),Z3663⟩,⟨Z635,(R (R Z1552 u96 96) u126 126),(R u60 Z2662 60),(R (R Z4019 u32 32) u96 96)⟩,⟨Z873,(R u101 Z1932 101),(R u57 Z2927 57),Z873⟩⟩,⟨⟨Z293,(R Z1075 u69 69),(R u60 Z2239 60),Z3385⟩,⟨Z493,(R Z1363 u28 28),(R u57 Z2503 57),Z3753⟩,⟨Z699,Z1727,(R u37 Z2710 37),Z4134⟩,⟨Z894,(R u112 Z2055 112),(R u121 Z2943 121),Z894⟩⟩,⟨⟨(R u71 Z364 71),(R u7 Z1149 7),(R u101 Z2311 101),Z3488⟩,⟨(R Z540 u67 67),Z1428,Z2571,Z3824⟩,⟨(R u71 Z748 71),(R Z1763 u97 97),(R u62 Z2773 62),(R u71 Z748 71)⟩,⟨Z914,(R Z2112 u97 97),(R u127 (R u121 Z3038 121) 127),Z914⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z964 u67 67),Z2166,(R u62 Z3178 62)⟩,⟨Z451,(R u121 Z1268 121),(R Z2380 u126 126),Z3608⟩,⟨Z594,(R u62 Z1510 62),Z2643,(R (R Z3945 u32 32) u96 96)⟩,⟨(R u65 Z847 65),Z1867,(R (R u120 Z2906 120) u128 128),(R u65 Z847 65)⟩⟩,⟨⟨Z181,Z1023,Z2220,Z3324⟩,⟨Z477,Z1327,(R u112 Z2479 112),Z3691⟩,⟨(R Z651 u69 69),(R (R Z1577 u32 32) u63 63),Z2676,Z4044⟩,⟨Z878,(R u101 Z1937 101),(R u121 Z2931 121),Z878⟩⟩,⟨⟨(R u71 Z320 71),Z1107,Z2253,Z3412⟩,⟨Z503,Z1372,(R u121 Z2525 121),Z3776⟩,⟨Z704,(R Z1735 u33 33),(R u101 Z2729 101),Z704⟩,⟨Z901,(R u57 Z2067 57),(R u121 Z2981 121),Z901⟩⟩,⟨⟨(R Z386 u88 88),(R u71 Z1172 71),Z2325,Z3515⟩,⟨(R Z569 u28 28),(R (R Z1446 u96 96) u124 124),Z2589,Z3841⟩,⟨Z758,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2786,Z758⟩,⟨Z919,(R Z2138 u58 58),(R u64 (R u60 Z3058 60) 64),Z919⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z970,Z2170,(R (R u127 Z3258 127) u128 128)⟩,⟨Z456,(R u121 Z1276 121),(R u127 (R u112 Z2411 112) 127),Z3641⟩,⟨Z598,(R u62 Z1520 62),Z2647,(R (R Z3965 u32 32) u96 96)⟩,⟨(R u65 Z856 65),(R u37 Z1885 37),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R u65 Z856 65)⟩⟩,⟨⟨Z186,Z1051,Z2225,Z3331⟩,⟨Z481,Z1336,(R (R u112 Z2485 112) u128 128),Z3710⟩,⟨Z680,(R u127 Z1595 127),Z2683,(R (R Z4070 u32 32) u96 96)⟩,⟨Z882,Z1957,(R u121 Z2935 121),Z882⟩⟩,⟨⟨Z334,(R Z1126 u88 88),(R u112 Z2262 112),Z3432⟩,⟨Z520,Z1388,Z2541,Z3783⟩,⟨(R u7 Z723 7),Z1752,Z2748,(R u7 Z723 7)⟩,⟨Z905,(R u57 Z2080 57),(R u60 (R u57 Z3001 57) 60),Z905⟩⟩,⟨⟨(R u65 Z415 65),Z1194,(R u62 Z2339 62),Z3564⟩,⟨Z573,Z1472,Z2593,Z3860⟩,⟨(R u112 Z788 112),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2798,(R u112 Z788 112)⟩,⟨Z926,Z2145,(R u62 (R u57 Z3111 57) 62),Z926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
