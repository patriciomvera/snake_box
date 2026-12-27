import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2480439 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (lf 15369281699) (lf 98531217821735768159698950) (lf 132506789404873)) (node (node (lf 112711552966797) (lf 10469629980) (lf 112711552966797) (lf 112711552966797)) (lf 59927477723173) (lf 132506252353741) (lf 974931)) (node (node (lf 117110136283269) (lf 647232) (lf 117110136283269) (lf 117110136283269)) (lf 11363464594523139899412) (lf 6510288969) (lf 2007229)) (node (node (lf 10478020867438799962132) (lf 16108011622) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 103916399599773) (lf 140202699579551) (lf 3424565))) (node (node (node (lf 2483101701) (lf 11543830572) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 128107132035271) (lf 16846282987)) (node (node (lf 2214731785) (lf 13892943916) (lf 2214731785) (lf 2214731785)) (lf 3154468903) (lf 14698586323) (lf 2023603)) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (lf 11437512784544503578662) (lf 977398781112287384) (lf 3162371)) (node (lf 10805829783) (lf 69823216705591) (lf 7181492323) (lf 3227975))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 12416508041) (lf 1794255) (lf 132507057823949)) (node (node (lf 82814444134824463330082835) (lf 117659824472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605713) (lf 9002984002601856041108) (lf 974951)) (node (node (lf 10330573015638421438472) (lf 139651399532616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12416639129) (lf 15101288661) (lf 3211529)) (node (lf 53328528777233) (lf 581699) (lf 13134550210374361710628) (lf 3490133))) (node (node (node (lf 13490004101) (lf 10201194520) (lf 13490004101) (lf 13490004101)) (lf 58827831877675) (lf 1941709) (lf 132507192058031)) (node (node (lf 46732801155093) (lf 16107618358) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 1777753) (lf 8523833403)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029082) (lf 53332690034775) (lf 3522841)) (node (lf 11476967587) (lf 112713432342661) (lf 108203214755541699262988326) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (lf 12148121765) (lf 8486466157489704943750) (lf 16175145189)) (node (node (lf 9961593105864873607174) (lf 123155772080156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292645) (lf 132505178546321) (lf 811091)) (node (node (lf 7822230220957885309060) (lf 15033172032) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996995733) (lf 123709622509781) (lf 140204578693311)) (node (lf 10805813403) (lf 12685058221) (lf 1843297) (lf 3359031))) (node (node (node (lf 78582687194285503361908741) (lf 524295) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12282290339) (lf 114912455598217) (lf 9224444023324234498218)) (node (node (lf 10805715085) (lf 125355869110316) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 14698569875) (lf 1859795)) (node (node (lf 118208171548823) (lf 1966147) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841255) (lf 6376087635) (lf 3252619)) (node (lf 12819095707) (lf 140200551866551) (lf 15772459235) (lf 3490121))) (node (node (node (lf 1237127) (lf 1966215) (lf 1237127) (lf 1237127)) (lf 15637815461) (lf 1925339) (lf 132507057627309)) (node (node (lf 10403111059) (lf 16107601972) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 103367511432038939215151126) (lf 7986798647)) (node (node (lf 101715631349911) (lf 14362992726) (lf 101715631349911) (lf 101715631349911)) (lf 34638576115739) (lf 1794205) (lf 3211535)) (node (lf 88521357631641) (lf 1630403) (lf 130307497435301) (lf 3490135))) (node (node (node (lf 13490135177) (lf 125354526933016) (lf 13490135177) (lf 13490135177)) (lf 129205167038635) (lf 647239) (lf 140203773452463)) (node (node (lf 86321931657363) (lf 109963645616186) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 48934106603545) (lf 2056427)) (node (node (lf 87421711769747) (lf 123159664394326) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026805) (lf 69825364451415) (lf 3522845)) (node (lf 12013887651) (lf 125908377247941) (lf 9076870068535266394278) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 15369412773) (lf 57729259970569) (lf 1925227)) (node (node (lf 1302663) (lf 139648446742556) (lf 1302663) (lf 1302663)) (lf 130303739076749) (lf 8855378520966094717072) (lf 2023669)) (node (node (lf 30238650343447) (lf 17046683712) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759972) (lf 123709622509721) (lf 1148555360443678910)) (node (lf 1302559) (lf 1564735) (lf 15101321377) (lf 3440955))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 10000375941) (lf 10000375941)) (lf 15503646887) (lf 8560262138234951729288) (lf 1639370194860736556)) (node (node (lf 14026940553) (lf 100067638165556) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 48933972254741) (lf 2007269)) (node (node (lf 118209782210711) (lf 13422420040) (lf 118209782210711) (lf 118209782210711)) (lf 7010591510958326464662) (lf 1794259) (lf 3416479)) (node (lf 14966841503) (lf 140200551833759) (lf 15772442787) (lf 3342667))) (node (node (node (lf 40133315338245) (lf 94568200896536) (lf 40133315338245) (lf 40133315338245)) (lf 1044936280432230564) (lf 5167947789) (lf 15906480301)) (node (node (lf 15944596496403) (lf 13087719478) (lf 15944596496403) (lf 15944596496403)) (lf 1080961229026328720) (lf 135804653068487) (lf 17114783927)) (node (node (lf 119307280490633) (lf 15302516836) (lf 119307280490633) (lf 119307280490633)) (lf 94905178124558541550665770) (lf 1843405) (lf 3326223)) (node (lf 123705863905425) (lf 55530505183301) (lf 8707908163813707907236) (lf 3277151))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (lf 1053937981860438178) (lf 1695943) (lf 132507192074417)) (node (node (lf 117110136283283) (lf 123157785346106) (lf 117110136283283) (lf 117110136283283)) (lf 12550824099) (lf 48934106505241) (lf 17114816731)) (node (node (lf 102815008776339) (lf 139652339056726) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504349) (lf 123710025195735) (lf 3457315)) (node (lf 55528357404707) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 125906229436549) (lf 99135754527527676485877768) (lf 16040960235)) (node (node (lf 1695919) (lf 11543248940) (lf 1695919) (lf 1695919)) (lf 8707709974640019669132) (lf 5704933395) (lf 2007219)) (node (node (lf 47832447049751) (lf 14227767363) (lf 47832447049751) (lf 47832447049751)) (lf 9002857885867424645268) (lf 119311307448473) (lf 9408965512754617893054)) (node (lf 4228112407) (lf 35738356211759) (lf 1013431976446263456) (lf 3440961))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 13221666949) (lf 13221666949)) (lf 11879637157) (lf 1695949) (lf 15906726117)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 1531270608053633044) (lf 16443547829)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 9076653869361651826838) (lf 16846151899) (lf 3522821)) (node (lf 53328528793629) (lf 4362592317) (lf 57731139018789) (lf 3375445))) (node (node (node (lf 9740205138888510980100) (lf 10201071640) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1044936280432214152) (lf 15906513101) (lf 132507192090855)) (node (node (lf 15944596496389) (lf 117659958689846) (lf 15944596496389) (lf 15944596496389)) (lf 3557187619) (lf 9076798002144061571222) (lf 974953)) (node (node (lf 7969822186296669536392) (lf 17046683727) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559987) (lf 1745053) (lf 3375385)) (node (lf 1335331) (lf 55531042021381) (lf 1892455) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 10469507100) (lf 95118293082253) (lf 95118293082253)) (lf 59926672416811) (lf 53331750395977) (lf 1085498367919390896)) (node (node (lf 99516071190661) (lf 139650460008506) (lf 99516071190661) (lf 99516071190661)) (lf 33538661720085) (lf 53332287332377) (lf 2056429)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 123710025162911) (lf 3309867)) (node (lf 55528894275589) (lf 1630279) (lf 7047274569) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (lf 99517413499043) (lf 127008023060679) (lf 16175145191)) (node (node (lf 918820095555379332) (lf 13892812828) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926403915789) (lf 132505178579089) (lf 974899)) (node (node (lf 6641530511650192507012) (lf 1695808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 53332287234073) (lf 1941693)) (node (node (lf 10478020867438799962124) (lf 139653412798566) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 12685107373) (lf 8265145767599913156766) (lf 3473717))) (node (node (node (lf 4630585349) (lf 12080701492) (lf 4630585349) (lf 4630585349)) (lf 10846928735012479320070) (lf 114912455614601) (lf 16040943787)) (node (node (lf 3288473609) (lf 116559775957036) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 14295916691) (lf 2056419)) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (lf 11437512784544503578646) (lf 1008925627905540248) (lf 3187075)) (node (lf 12819112095) (lf 69823216705583) (lf 6913024035) (lf 3342663))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (lf 15637880999) (lf 1925327) (lf 132507057823917)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 1761367) (lf 974935)) (node (node (lf 88520954929301) (lf 14227767375) (lf 88520954929301) (lf 88520954929301)) (lf 12416622745) (lf 1843419) (lf 3227913)) (node (lf 35736342700049) (lf 680003) (lf 13134568226422339960868) (lf 3539285))) (node (node (node (lf 10268844169) (lf 116558433779736) (lf 10268844169) (lf 10268844169)) (lf 10994736874783114616866) (lf 1679501) (lf 140203907735727)) (node (node (lf 46731190509573) (lf 139650191573046) (lf 46731190509573) (lf 46731190509573)) (lf 12282405043) (lf 53332287348821) (lf 8255266875)) (node (node (lf 32437539397651) (lf 126458065109076) (lf 32437539397651) (lf 32437539397651)) (lf 9224218816401005428890) (lf 69825498701915) (lf 3244315)) (node (lf 15235063971) (lf 125908377215173) (lf 108203214782563297027211302) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 11611185285) (lf 1646665) (lf 15638241481)) (node (node (lf 1187975) (lf 125354795368476) (lf 1187975) (lf 1187975)) (lf 103915728511147) (lf 132506252353681) (lf 811059)) (node (node (lf 1237015) (lf 15301640256) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 119311441764553) (lf 140204310388959)) (node (lf 10537361557) (lf 12685058205) (lf 12986944728738332016672) (lf 3408183))) (node (node (node (lf 10000343173) (lf 1105984) (lf 10000343173) (lf 10000343173)) (lf 15503515811) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 14026940557) (lf 126455380754476) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 118209782161559) (lf 1966275) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841239) (lf 6376087579) (lf 3293443)) (node (lf 14966579355) (lf 140200551866543) (lf 15369789603) (lf 3162443))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (lf 15637880997) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 16174686381) (lf 103367511405016791359471638) (lf 7986667575)) (node (node (lf 119307280507017) (lf 15033172047) (lf 119307280507017) (lf 119307280507017)) (lf 34638576050203) (lf 15101239501) (lf 3244303)) (node (lf 123705863954585) (lf 1728707) (lf 134705543946405) (lf 3539287))) (node (node (node (lf 7379382255801213173892) (lf 126454038577176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 778319) (lf 8855513644349823500462)) (node (node (lf 99516071190675) (lf 13893058618) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 6510288983) (lf 2056411)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026797) (lf 52232909938719) (lf 3490079)) (node (lf 15235113123) (lf 125907840311429) (lf 8781695141208057757862) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 15369281669) (lf 99135754527527676485877828) (lf 7449976939)) (node (node (lf 1433735) (lf 98967589650476) (lf 1433735) (lf 1433735)) (lf 6936768500368374268044) (lf 1728595) (lf 2056437)) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (lf 9002857885867424759956) (lf 119311441666201) (lf 1148555360443547838)) (node (lf 4228128799) (lf 35738356244535) (lf 123710025179345) (lf 3522875))) (node (node (node (lf 11074117765) (lf 1105999) (lf 11074117765) (lf 11074117765)) (lf 127005875298467) (lf 8560262142083443769480) (lf 132507057873125)) (node (node (lf 11879587985) (lf 102266661453876) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 1531272257522516036) (lf 2007253)) (node (node (lf 6715326495144419672198) (lf 13893173320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653869361651925158) (lf 2056411) (lf 3449251)) (node (lf 1318945) (lf 860289795624386718) (lf 8634112179769926238370) (lf 3440973))) (node (node (node (lf 40133852209157) (lf 98966247473176) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881714614408) (lf 12249124497688531337228) (lf 8855504637150434525356)) (node (node (lf 46730922074131) (lf 109963377180726) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 122609976533143) (lf 16577781975)) (node (node (lf 6789122479188201341064) (lf 15436734566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124558541550665754) (lf 15101173917) (lf 3522835)) (node (lf 1008894837821505688) (lf 55531042054213) (lf 9003056068993060733092) (lf 3318163))) (node (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064430763) (lf 1827023) (lf 132507191877809)) (node (node (lf 86321931657349) (lf 125356808634426) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 5973401625) (lf 17114816699)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064438813) (lf 140202833862875) (lf 3178789)) (node (lf 55528894275619) (lf 8412634141899923931268) (lf 1908841) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 10469212167) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113556504708) (lf 99135754527527676485861384) (lf 15906726115)) (node (node (lf 927837191354318982) (lf 11543273516) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488437388) (lf 6107619411) (lf 2056439)) (node (node (lf 84022336846697872777953286) (lf 14228676692) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 123709622395033) (lf 1040481)) (node (lf 6375596055) (lf 35738356211743) (lf 1859683) (lf 3522881))) (node (node (node (lf 13221798021) (lf 14362001415) (lf 13221798021) (lf 13221798021)) (lf 15637733541) (lf 1679555) (lf 130307900350637)) (node (node (lf 1204243) (lf 12080242740) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 1531272257522401300) (lf 16443416757)) (node (node (lf 10330573015638421454868) (lf 125357748158536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 9076653868811560468630) (lf 14967070875) (lf 3547567)) (node (lf 35736342732825) (lf 4362592289) (lf 59930162274341) (lf 3391829))) (node (node (node (lf 84122371432581) (lf 10201096216) (lf 84122371432581) (lf 84122371432581)) (lf 1400875) (lf 14027432077) (lf 140203907735787)) (node (node (lf 29139004497941) (lf 123157516910646) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 9076770979996205891734) (lf 860249)) (node (node (lf 7969822190145161576584) (lf 17047347326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 1679517) (lf 3408153)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 57731273252903) (lf 3375461))) (node (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 59926403964965) (lf 53331750363153) (lf 1085498367650955440)) (node (node (lf 117108257235077) (lf 548928) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136125476) (lf 5973385289) (lf 2056381)) (node (node (lf 18143888236565) (lf 126459138850916) (lf 18143888236565) (lf 18143888236565)) (lf 33538661785629) (lf 140202833862815) (lf 3522861)) (node (lf 10773348923200854310916) (lf 56630687899719) (lf 7047258185) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (lf 125905692565667) (lf 7896134315035445444742) (lf 15638257865)) (node (node (lf 918828892453707908) (lf 116558702215196) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307651596) (lf 132506252353737) (lf 1007699)) (node (node (lf 7822230220957885309074) (lf 14227767360) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103916265447603) (lf 6510288921) (lf 137455329968316)) (node (node (lf 10478020865789331144716) (lf 17047617662) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12685107357) (lf 9371954918371161129118) (lf 3506485))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (lf 10847144907794593103878) (lf 128107668906183) (lf 15772442795)) (node (node (lf 5435957257) (lf 117659287601196) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 14698602707) (lf 2056403)) (node (node (lf 118207768879251) (lf 15302418532) (lf 118207768879251) (lf 118207768879251)) (lf 11437512780695877238806) (lf 1008925627771322520) (lf 3195139)) (node (lf 14966595743) (lf 105015911309487) (lf 7181459491) (lf 3408201))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 12416589989) (lf 1794243) (lf 16175177933)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 52232641372183) (lf 974903)) (node (node (lf 84122774184073) (lf 14228774996) (lf 84122774184073) (lf 84122774184073)) (lf 101717040857240) (lf 15101288605) (lf 3244301)) (node (lf 53328528744465) (lf 811075) (lf 125909316706469) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 15906480269) (lf 140203773485287)) (node (node (lf 46732801187861) (lf 12482773050) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 48934106603593) (lf 8255135803)) (node (node (lf 50031738724379) (lf 16107864148) (lf 50031738724379) (lf 50031738724379)) (lf 9224227823600260169882) (lf 53332690034719) (lf 3391773)) (node (lf 11476983971) (lf 117111478853765) (lf 135805189808295) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 15369347237) (lf 40136939708425) (lf 16175145161)) (node (node (lf 1302673) (lf 126454307012636) (lf 1302673) (lf 1302673)) (lf 103915460059301) (lf 8855446076609906966728) (lf 679987)) (node (node (lf 30238247673875) (lf 15435874368) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 119311441764505) (lf 140203773386943)) (node (lf 12684894365) (lf 12684992669) (lf 15101321433) (lf 3506487))) (node (node (node (lf 11074084997) (lf 1597575) (lf 11074084997) (lf 11074084997)) (lf 12282355879) (lf 7969930299079227113608) (lf 59930565189677)) (node (node (lf 10805715081) (lf 16107536428) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 1744981) (lf 1728691)) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (lf 100617327796375) (lf 12765696389844703002650) (lf 3326211)) (node (lf 12819095703) (lf 140200551866527) (lf 15772475619) (lf 3195211))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (lf 15637717129) (lf 7315529805) (lf 15906676909)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 103367511432038939215052822) (lf 17114783975)) (node (node (lf 88520954912905) (lf 15034081376) (lf 88520954912905) (lf 88520954912905)) (lf 67624193450011) (lf 1843413) (lf 3260687)) (node (lf 88521223381137) (lf 1859779) (lf 9003074085041039229124) (lf 3359067))) (node (node (node (lf 24740957921293) (lf 16107372568) (lf 24740957921293) (lf 24740957921293)) (lf 129205167022243) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 53332287348761) (lf 2056379)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026781) (lf 105785658228184424664121374) (lf 3359011)) (node (lf 8338730055520019054755) (lf 125908377182341) (lf 9076843046387410583718) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 99135164195684672269221896) (lf 7449960547)) (node (node (lf 1433759) (lf 100067101294636) (lf 1433759) (lf 1433759)) (lf 8707655931444491223180) (lf 5839167571) (lf 2007267)) (node (node (lf 47832447000599) (lf 1597519) (lf 47832447000599) (lf 47832447000599)) (lf 9002839869819446395028) (lf 123709622493385) (lf 1148555359906676926)) (node (lf 2080595991) (lf 35738356244527) (lf 123710025113761) (lf 3375425))) (node (node (node (lf 13221601413) (lf 1695879) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 8560262142083443753096) (lf 16175177963)) (node (node (lf 14027071633) (lf 12080119860) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 1531272257522515988) (lf 2007221)) (node (node (lf 7895918115861830975622) (lf 116561655005256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653869361651925142) (lf 1794203) (lf 3490053)) (node (lf 18144022470681) (lf 1144019321196232862) (lf 1876069) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 100065759117336) (lf 40133852274697) (lf 40133852274697)) (lf 1044936279761125512) (lf 14027432133) (lf 1957999)) (node (node (lf 46731190509587) (lf 13893025846) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 9076798002144061571270) (lf 16577781943)) (node (node (lf 7969714099905612644488) (lf 1966159) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550600218) (lf 1843357) (lf 3211543)) (node (lf 1008894837821505680) (lf 55530236715013) (lf 9003074083391570215076) (lf 3440993))) (node (node (node (lf 86321394720901) (lf 100066027552796) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064422562) (lf 1958095) (lf 1085498367919587536)) (node (node (lf 99516339658901) (lf 126456320278586) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 53332287332425) (lf 16846250171)) (node (node (lf 981886983952629915) (lf 126458870415456) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977645) (lf 123710025195679) (lf 3211559)) (node (lf 55528894341157) (lf 8412670170696942895236) (lf 7047274597) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 114912455614661) (lf 15906726059)) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 5839151123) (lf 2023651)) (node (node (lf 84023517438318590189256710) (lf 14362001475) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307581975) (lf 1008925627905638600) (lf 1040449)) (node (lf 6375858207) (lf 34638576148527) (lf 6913040483) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 14362402902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12416589991) (lf 1794253) (lf 15906726061)) (node (node (lf 1543675923) (lf 13893009460) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14295916741) (lf 2023543)) (node (node (lf 10330573011789929414664) (lf 126457259802696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12416639157) (lf 14698569883) (lf 3383707)) (node (lf 53328528777241) (lf 11806208975238779502624) (lf 13134568226422340206660) (lf 3424597))) (node (node (node (lf 9731907717) (lf 13087473688) (lf 9731907717) (lf 9731907717)) (lf 32438747504683) (lf 1679557) (lf 132507192090799)) (node (node (lf 46731190542357) (lf 125356540198966) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 9076798002144061472918) (lf 206716105719896)) (node (node (lf 7969822190145161560200) (lf 117661971955796) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 1008926177527169180) (lf 3424537)) (node (lf 87650737709102135901454371) (lf 97926681079912863791333380) (lf 108203214782563847118798918) (lf 3391845))) (node (node (node (lf 112711552868493) (lf 13087506460) (lf 112711552868493) (lf 112711552868493)) (lf 26941055082509) (lf 12396644407632502292496) (lf 1085497268139327664)) (node (node (lf 117110136316053) (lf 1597504) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136125460) (lf 48933972287513) (lf 2007277)) (node (node (lf 33537051025429) (lf 16107995236) (lf 33537051025429) (lf 33537051025429)) (lf 103916399665325) (lf 140202699612375) (lf 3375413)) (node (lf 11611185315) (lf 98530627489893313900199942) (lf 132506789404901) (lf 3506547))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436579) (lf 8486430125394151096454) (lf 132506789388489)) (node (node (lf 385055) (lf 117658213859356) (lf 385055) (lf 385055)) (lf 90673421238059478307602444) (lf 123709085524113) (lf 1007667)) (node (node (lf 7822230220957683957892) (lf 14362001472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995749) (lf 5973286937) (lf 2089087)) (node (lf 10478020867438799912972) (lf 103915996946589) (lf 9371950412022486253726) (lf 3522869))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (lf 11745419427) (lf 119311039013061) (lf 16846250155)) (node (node (lf 5436219409) (lf 123156845821996) (lf 5436219409) (lf 5436219409)) (lf 7449600047) (lf 14430134419) (lf 2056371)) (node (node (lf 100615985504407) (lf 15436636262) (lf 100615985504407) (lf 100615985504407)) (lf 11437512784544503480342) (lf 1794139) (lf 3227907)) (node (lf 10671579287) (lf 105015911309471) (lf 15504023779) (lf 3457353))) (node (node (node (lf 1122439) (lf 1966087) (lf 1122439) (lf 1122439)) (lf 11879620745) (lf 1925315) (lf 16175177901)) (node (node (lf 12013707411) (lf 126455917625396) (lf 12013707411) (lf 12013707411)) (lf 16174686383) (lf 103367511432038939215151174) (lf 7986798679)) (node (node (lf 119307280507029) (lf 14362001487) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 1794261) (lf 3162383)) (node (lf 53330676293657) (lf 1614019) (lf 128108474179749) (lf 3408215))) (node (node (node (lf 13490069641) (lf 123155503644696) (lf 13490069641) (lf 13490069641)) (lf 102815948431523) (lf 663631) (lf 140203773485231)) (node (node (lf 46732801122309) (lf 13087752250) (lf 46732801122309) (lf 46732801122309)) (lf 12148170915) (lf 5973401685) (lf 2089211)) (node (node (lf 10404368998033204142098) (lf 139652204838996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548349) (lf 69825498701855) (lf 3490077)) (node (lf 15235080355) (lf 125907571875973) (lf 9076870068535266394310) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 12148056197) (lf 57729259986953) (lf 1080992019110461640)) (node (node (lf 1433745) (lf 16107405340) (lf 1433745) (lf 1433745)) (lf 130304812884133) (lf 8265082710607389065360) (lf 13651140118577370775602)) (node (node (lf 47830433718291) (lf 1966144) (lf 47830433718291) (lf 47830433718291)) (lf 6936804533563976614036) (lf 123709622509769) (lf 1148555360443678942)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 15101321425) (lf 3359035))) (node (node (node (lf 13221568645) (lf 13422362631) (lf 13221568645) (lf 13221568645)) (lf 15503581351) (lf 8560226109437932765320) (lf 59930162339885)) (node (node (lf 11879456905) (lf 139649520484396) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 46734814781461) (lf 9224480056518695862450)) (node (node (lf 118209782145171) (lf 17047249022) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 1827035) (lf 3350935)) (node (lf 14966579351) (lf 140200551833775) (lf 15504007331) (lf 3244363))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 828759099600830600) (lf 7315497029) (lf 130307497500845)) (node (node (lf 1220629) (lf 12214337590) (lf 1220629) (lf 1220629)) (lf 16174686353) (lf 122609976631495) (lf 17114783959)) (node (node (lf 119307817394325) (lf 15301640271) (lf 119307817394325) (lf 119307817394325)) (lf 94902964506261946789871642) (lf 15101239453) (lf 3293455)) (node (lf 123705863938201) (lf 1613893) (lf 9003074085041039229092) (lf 3211615))) (node (node (node (lf 24740957888517) (lf 139648178307096) (lf 24740957888517) (lf 24740957888517)) (lf 837765199746654370) (lf 1712335) (lf 132507192074449)) (node (node (lf 99516339626131) (lf 117660227125306) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 5973401673) (lf 17114816747)) (node (node (lf 120409073885339) (lf 16107880534) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504365) (lf 105785658223678075989245982) (lf 3391779)) (node (lf 1351717) (lf 8412670172896167502018) (lf 9076870068535266164902) (lf 3244397)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 99135754527523827993837576) (lf 7449960491)) (node (node (lf 1695903) (lf 102266124582956) (lf 1695903) (lf 1695903)) (lf 8707709976289488486540) (lf 6107603027) (lf 2007251)) (node (node (lf 47832446984211) (lf 1695939) (lf 47832446984211) (lf 47832446984211)) (lf 9002857884217955877012) (lf 123709622493337) (lf 1148553160883421374)) (node (lf 6375596059) (lf 35738356244511) (lf 15101272273) (lf 3408193))) (node (node (node (lf 11074183301) (lf 14227767303) (lf 11074183301) (lf 11074183301)) (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 132507057873069)) (node (node (lf 14027202705) (lf 13087703092) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 12544182333624451366932) (lf 16443547861)) (node (node (lf 7896026205551422750854) (lf 117661166649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076626847213796245654) (lf 14967070931) (lf 3514795)) (node (lf 35736342749213) (lf 1144019320927797406) (lf 57731139264581) (lf 3244369))) (node (node (node (lf 9739988966106397196292) (lf 102264782405656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1044936280432230536) (lf 1712333) (lf 13503584176538449985582)) (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 8191327264458147414166) (lf 16577650871)) (node (node (lf 7969822190145161576596) (lf 1966287) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124557991190806554) (lf 1745101) (lf 3277079)) (node (lf 1008894837687255184) (lf 55531042086981) (lf 9003074085041038983332) (lf 3490145))) (node (node (node (lf 95117487743109) (lf 102265050841116) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 1712209) (lf 1085498367919587504)) (node (node (lf 117108525703317) (lf 16107651130) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 6510288981) (lf 16846119099)) (node (node (lf 981886983952621714) (lf 16107962464) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977629) (lf 140202833862871) (lf 3309863)) (node (lf 55528357404677) (lf 8412670172895966150788) (lf 57731273498697) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 11543085063) (lf 872488965) (lf 872488965)) (lf 56628540137507) (lf 119311039013063) (lf 16040943843)) (node (node (lf 1140957193) (lf 109962706092076) (lf 1140957193) (lf 1140957193)) (lf 3288719399) (lf 14430150867) (lf 2023635)) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579116744491030) (lf 1008925627905638552) (lf 794689)) (node (lf 86441664369572614550798358) (lf 34638576148511) (lf 6778806307) (lf 3178821))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (lf 15637815463) (lf 1925325) (lf 16175177957)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 14295802005) (lf 1040503)) (node (node (lf 10330573015638421454856) (lf 16107765832) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 101717107974297) (lf 16846119067) (lf 3178761)) (node (lf 35736342732817) (lf 565315) (lf 13134568226422340206628) (lf 3473749))) (node (node (node (lf 10268778629) (lf 109961363914776) (lf 10268778629) (lf 10268778629)) (lf 32438613270563) (lf 15906480325) (lf 140203907735783)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 3959840803) (lf 9076798001593970114710) (lf 2056315)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 9224227824150620029098) (lf 1826911) (lf 3490073)) (node (lf 11208532131) (lf 125907840344261) (lf 108203214782563847118798886) (lf 3424613))) (node (node (node (lf 95118293049477) (lf 109961632350236) (lf 95118293049477) (lf 95118293049477)) (lf 59926672416805) (lf 132505178579145) (lf 974947)) (node (node (lf 99516339626117) (lf 13422362688) (lf 99516339626117) (lf 99516339626117)) (lf 1387137825643986964) (lf 5973385241) (lf 16443613373)) (node (node (lf 85835946946058649289785356) (lf 139653278580836) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12685107381) (lf 122610245099679) (lf 3391797)) (node (lf 12148056227) (lf 98531217785703672605851654) (lf 15638257893) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x261e4be85f51301 0x26264ae84eb12bd 0x262e275850510c9 0x26364b484ef1271) (w 0x26342758501126d 0x111e223801a931b 0x263e301823104ad 0x26460ff820f0035)) (q (w 0x264e2fa82311279 0x265637786f10895 0x196c314869d0e1d 0x2ac104829a932f) (w 0xdf404d82cd0cf2 0xb5447488b9075a 0x2666418893305ba 0x17cc4cdc2cb0ced))) (q (q (w 0x139c2a68934933b 0x267e49b86dd131a 0x22e449a80e505f9 0xd9c1c4854d10fe) (w 0x1c7c49c8705071a 0x268e409877e9343 0x267c4d089a59006 0x1b3c35e899911fe)) (q (w 0x1a4436888d30e2a 0x112a4ccc70f133a 0x24e4240899f8a86 0x23fc49989130e3e) (w 0xb141598679132e 0x200a4ccc7151332 0x191c4cc49a19026 0x1c397872c9333)))) (q (q (q (w 0x122c167867a8e5b 0x1cce3998780934f 0xc523c0c8030db9 0x454067885f0686) (w 0x1e243dd8323096a 0x1cf439882dd03c2 0x200c474838f04de 0x1b74159835b1002)) (q (w 0x112c2738495132e 0x15342a18551126a 0x24cc48987050aaa 0x1c541c886bd0d42) (w 0x234c4cc86cf126e 0x1cf638786910da2 0x10dc39387ff0f5d 0x19144cf4997800e))) (q (q (w 0x24cc489873d0c6a 0x23404783b28e7b 0x1cf438f89389333 0x1534247473d91fe) (w 0x84c22a82cf07e2 0x173c2e686770cea 0x17cc2fa893b0c7e 0x1a74366893d0e7a)) (q (w 0x24cc489870f0d22 0x150c2a8844a8e7b 0x26a640987ba933f 0x24e44d5c71f11fd) (w 0x26be1d4838e935b 0x1cf432d899f1359 0x1e6a39ec9131266 0xb5417e479b8e76))))) (q (q (q (q (w 0x26b63fb87e09267 0x1ca439349b18f06 0x58c3a28727800e 0x1ce0c3818100e6) (w 0xb5447483a911a5 0x20443a4472985ae 0x1d1600380890e4a 0x26ce40288070f31)) (q (w 0x19f24dac1e30b65 0x182416782590162 0x26e640a8788936f 0x20543f349bb8f2a) (w 0x26f64dc88008fcf 0xa6c14b81e104e9 0x1f0639b87c0937f 0x2706167806304ad))) (q (q (w 0xbea4e1c1e5046d 0x1cbc3a849c583ea 0x1e414d472f8112 0x1d1c407873e8ea3) (w 0x1a3a39fc08900b2 0x74404d47f98ff2 0x24d42738936938f 0x272e3e087849393)) (q (w 0x1dfc4e6c8130eb5 0x273e24f84d48eff 0xbf44e8c73b0f0d 0x275625086ae93a7) (w 0x20024ebc49f09b1 0x17fc2f449d98fce 0x201c40249db8b4e 0x2776304893e900b)))) (q (q (q (w 0x277e17480f10625 0x1f5a4f0c49f09b5 0x1b9c38247d78fb2 0xcdc0d6813493c7) (w 0x20443d649e58666 0x1d2604484370e92 0x1e263c488150eb1 0x6ac0b949e78276)) (q (w 0xd0c108825493d3 0x14640ac49eb8c16 0x277449d49ed81fa 0x27be27b84ba93bb) (w 0x239e47388270035 0x26423efc8070fbd 0x3324c8c9131062 0x17d42e049f18946))) (q (q (w 0x121421949f38b3a 0x246e48d801a93eb 0x12dc4fbc9a91005 0x1464076815893f3) (w 0x1ac4326870493f7 0x2264165890e93fb 0x28064fb86dc93ff 0x3ac1894a038976)) (q (w 0x3c44f84a0585d2 0x282636784d8940f 0x139c505c495096d 0x10c422a83f6941b) (w 0x191c3824a0f8866 0x284e0ff83109423 0x96412b81df0435 0x13dc50089ee942b)))))) (q (q (q (q (q (w 0x285e40987dc9403 0x1da24d0c9a10fb9 0x68c04d47698e76 0xce250dc2ad1433) (w 0x1fdc3df43398d42 0xb5419047e18fc2 0x26c42e04a1d8d8a 0xf1c1e48430943f)) (q (w 0xbfa511c01b1443 0x274417f4a2585aa 0x8a41768336944f 0x28ae4f9890a9453) (w 0x28b619a869b06c1 0x28be20186d309b5 0xef2518c6f306c9 0x197c3884a338726))) (q (q (w 0x28de1c188f0946b 0x1ad451cc3890621 0x28f611882549477 0x28fe36883b10669) (w 0x290610482cb04b1 0x290e16586470cf9 0x1d92522c63f0b9d 0x80c51c47659026)) (q (w 0x19342e742038d6a 0x291e10082549473 0x2926165820d04b1 0x12da525c2c704ad) (w 0x8b404d4a4d9396 0x95c0ef8258949f 0xdd41b4889694a3 0x295638f897694a7)))) (q (q (q (w 0x295e37486eb0895 0x296611683a50661 0x224252dc3a90669 0xe9c5164a5d8e3a) (w 0xd8a516c2eb02d6 0xe844884a5f84ce 0x15dc367871294c3 0x299631f890e94c7)) (q (w 0xeb404d4a679216 0x1cdc3b34a698756 0x1d9e1d2835e8e6f 0x137a3d6c7ad086d) (w 0x1b5c19a4a6b8806 0x1d9e132876694db 0x29be0b583a706c1 0x1ef2538c7670136))) (q (q (w 0xb1c33d47bd900e 0x26c417d4a738cc6 0x1b841a849b18b82 0xbf434684b694eb) (w 0x29e607084fd14ef 0x29ee20b80a50825 0x16f253ec4950991 0x75a309c6130c2a)) (q (w 0x10120e9c1d3011a 0x1c920ebc4090c0a 0x87c3a246159022 0xc8c19081170442) (w 0x29fe2ce85be822f 0x2a0616b836905f5 0x2a0e095840309b5 0x1c8e39187ab086d))))) (q (q (q (q (w 0x1b9c387865b133d 0x223c3d5c88310fa 0x26a542c6cf0aee 0x1c7c43c4a878912) (w 0x2a14545c8891513 0x139c2a68884950b 0x2a1444384eb1112 0x183433e4a858dba)) (q (w 0x224438e8878951b 0x1c3a542ca85151f 0x2a4e32f8a918dce 0x224435e8577111e) (w 0x221c360888d0d7e 0x28d2542ca850d86 0x2a145454a358dce 0x2a2e1e78a0c950b))) (q (q (w 0x2a5632f82310bd1 0x17b254bc0fb0981 0x16a42e64a998462 0x26a54ec6331537) (w 0x18d433a4a9f858e 0x267c551c65b1543 0x121443c871d1122 0x22242f9888310fa)) (q (w 0x2a964478a851512 0x1c3a553c12909b1 0x10144ca8aa98aee 0x1b3433a85e70c82) (w 0x21e438e88910cbe 0x17cc441887d103a 0x169c4478a891112 0x17e444685fb1116)))) (q (q (q (w 0x2aae5428aa510fe 0x179c38785770809 0x2a3c32f86cd132a 0x222c2d38aab0902) (w 0x223c2fc888d0bf6 0x2a244448aa510fe 0x21f44418a850be6 0xfb42e94995903a)) (q (w 0x26a542c6b70426 0x952547c1a50166 0x14d40b94aa58426 0x20543e24aab818a) (w 0x2ab607083028f8b 0x295a557c9a505f5 0xc62558c70508ba 0x267a187c30f0d32))) (q (q (w 0xcda18cc7050dd2 0x72c4e34ab38256 0x117c01783f0938f 0x84c12a85cf0ba6) (w 0x9a414c4ab5950a 0xf9c2e94ab78706 0x267e2d4899e9573 0x202c3afc7d90ebd)) (q (w 0xac40f282749577 0x2afe040829a957b 0x25e2560c2290665 0x7d44bf4ac38e3e) (w 0x4ac1a08334958b 0x2b262fc86dc958f 0x2a02565c6c109f6 0x38425b4acd943e))))))) (q (q (q (q (q (q (w 0x2b462ff85ce959f 0x12ea569c6c11305 0x4ac19a4ad5879e 0x2b661e984ba95af) (w 0x2b6256dc3d31415 0x1a2425b4add89ea 0x39456e4adf8b82 0x2b8e09584da95c3)) (q (w 0x12ca572c59d0b79 0x27343dd4ae7892a 0x1eec3ee8ade939b 0x260c30189848fbb) (w 0x1ebe3d7843695bf 0x238a574c6890965 0x4bc19b4aeb8d8a 0x17043f084b695db))) (q (q (w 0x200c36e867f0d02 0x2612398c7dd0e62 0x17f42e747dd8c12 0x1b744fb84b495df) (w 0x2bc636189f7892a 0xcca18cc3191585 0x1bec18c4af38462 0x295c34989850c8a)) (q (w 0x1b9c488892f12b6 0x1bee38f89108633 0x1b7252bc8010db9 0x194455f4af5937a) (w 0x2be637d897895ef 0x7d4557caaf0db9 0x2bf62ce85dc95f7 0x1d8257fc77f0281)))) (q (q (q (w 0x20340a0873b8e76 0x1d76403875c8ec3 0xc8a580c3fb0bc1 0x2792581c1150d96) (w 0x1a3425a49e58452 0x2b92583c2ff160b 0x87419b4ae587a6 0x44408687449613)) (q (w 0x2c3634284b49617 0xb741de89bb1605 0x168c4cb49bb8726 0x3840a045a18b42) (w 0xcd415b8a18961f 0x11ec20c4a19866e 0x36c1b882fc88f7 0x2c4e31a89849623))) (q (q (w 0x2c5616b836905f9 0x2c5e0a0877f05f9 0x13024e6c9cd0969 0x1ec421b4b19893e) (w 0x1ec64e584b4886f 0x16bc3574b1b85fa 0x197c2f34b1d8d9a 0x1ffc3a14b1f8d9a)) (q (w 0x2c8608584ca8e87 0x2c8e118806904ad 0x2c964078721000d 0x1a5432f86010bd1) (w 0x1a5454c4b278d22 0x19c12b4a998d22 0x99c0f64b29859e 0x1ac410985ce9657))))) (q (q (q (q (w 0x2cbe3118270965b 0x26a598c6d70d5d 0x42c26c4827904e 0x1a0c3408b1a9667) (w 0x2cde5658938966b 0x17a2030c0611549 0x132a552c22f0cd2 0x1a0425a4b39892a)) (q (w 0x175c34a85d09677 0x11d4237867a8ba3 0x2cf6348870e8baf 0x1c5638b869b0e29) (w 0x112a38bc0630171 0x1f144004b3f9256 0x2d0e095815a9683 0x26a5a2c4870b31))) (q (q (w 0x93a5a3c3af0762 0x8c43354b49865e 0x11d435386210666 0x188636887150e26) (w 0x2d2e1e383c90855 0x2d3622e84570855 0x1352569c6bf15a5 0x41a298c5310a5e)) (q (w 0x18642254107806e 0x2d3e33d867d08c2 0x293a5a8c12302a5 0x293e19a8333024e) (w 0x13625a9c4950969 0x12bc2e04b55824a 0x100c26a44af8d12 0x196c31b867896af)))) (q (q (q (w 0x2d660728b1a8c6f 0x19ea5adc5f50db9 0xfda5aec6010cbe 0x2d2c5a743f7878e) (w 0x2d3e32486789697 0x2d7e36186c511b1 0x2d86299853506c1 0x2d8e27b84e712d1)) (q (w 0x1d32575c6bf15d5 0x1a7c26e474d8fe6 0x199438844d789ae 0x190c10685d089bb) (w 0x13ec27b89388fe7 0x2d9e32f867696cb 0x12ca5b4c6091159 0x200c5654b6b895e))) (q (q (w 0x2dbe2fd86dc96db 0x54a5b8c6430ba1 0x118433c4b7380be 0x196c3884b7588ae) (w 0x1bd4134835e96ef 0x2de25bdc2eb16f3 0x18a25bec2eb0702 0x5725bfc6a90d4a)) (q (w 0x23ac4134b8180d2 0x1240258330904f 0x2e0e413809b05d6 0xcea5c2c12b09ad) (w 0x124025884d0da2 0x11842318296970f 0x2c1658282fc9713 0x1e7440987870f76)))))) (q (q (q (q (q (w 0x1c4a3c3c80d1006 0x1b72299c5330a5e 0x4c419a47bb8f0e 0x13fc4324b8b8dae) (w 0xc40424b8d89ce 0x18c38b815d08c6 0x2e3e37a835e8e2f 0x26a5c8c26706bd)) (q (w 0x1fe2162c2cd058a 0x203c3b947f9902a 0x7ee00381fb0e42 0x16fa390c12f0669) (w 0x1a8c2f447738d16 0x2e562d581ec9727 0x1e3a059c0b31435 0x1e743c9478f902a))) (q (q (w 0x20244d685c28f27 0x286e02e824e8b87 0x1c62392c725000d 0x95a5cbc6d10de6) (w 0x18543aa4b998be6 0x1d340444615800e 0x125408a84c88e9b 0x1b4c20185e69737)) (q (w 0x2e7e2ce85de973b 0x2cba0c5c18b1555 0xf242034aab856a 0x19b623a866c880f) (w 0x1022202c3c90809 0x11cc2c144098792 0x161e23985868b07 0x26d22d9c3cd0b65)))) (q (q (q (w 0xf1c1fa49b5879a 0xfce1e383f287eb 0x12aa1f7c3c707dd 0x11cc2c244ab8796) (w 0x26265b189888b0b 0x19aa11bc04b046d 0xac44e1466b88ea 0x4ce02481329387)) (q (w 0x4d209bc049026d 0x11bc24641358092 0x123e237848e891b 0x1aa248c46f0921) (w 0xf1c1f8406b808e 0x277e35d89de87e3 0x2a3a101c2e70405 0xea45cb4a8f88e6))) (q (q (w 0x476020811c965f 0x11f208fc041023d 0x1141fe447d88ce 0xffe02283fe87fb) (w 0x15a200c0450801 0xfc02c4057807e 0xf6e1df83da80b3 0x15ba2b6c46b0ad9)) (q (w 0xefc1ee456f88d6 0x195e236865687bb 0x46a112c0430449 0x10c111411b8082) (w 0x264e2fd89928447 0x29224f5c06913d5 0xbac52c4a498c12 0x1d9e175876694b3))))) (q (q (q (q (w 0x29fa0ebc3c903ad 0x18f455b4a7f8bea 0x2a963668aa4956f 0x267a594c60d1651) (w 0x13fc587499f879a 0x2e5e2748b9a961f 0x283a39fc03f0e7d 0xf1c5584a0f9442)) (q (w 0x2ac62738af09443 0x29c22d0c3c50b41 0x3c55a4a7185d6 0x2bc60208b0a956b) (w 0x293a585c5d71695 0x1b1c08b4a4f8682 0x1e3958006822f 0xa2395c7350051))) (q (q (w 0x1d2c04440298e72 0x1ce63a380888e6b 0x302044c74f0111 0x1dac0cf40c18ea6) (w 0x1d1e3b781dc833f 0x7723a5c77103b9 0x1ecc22941dd8eda 0x14b63e6852c88a7)) (q (w 0x1a3a3a7c7fb0d1d 0x20540ee468f8ffa 0x14b640a852c83bb 0x1faa3a9c7f70f4d) (w 0x1fdc3a5476b8fee 0x1db63ec87a88e97 0x1caa3b7c7d90f91 0x1f640cf472b8fb2)))) (q (q (q (w 0x1d1e4098746833f 0x1dea3a7c8070e9d 0x1e7401447718f3a 0x3063ce80c08053) (w 0x1c9239cc80f0e71 0x20443d647259022 0x1e763ff87a08ef7 0x222003c7d3000d)) (q (w 0xf3400d40898fa6 0xf1e1e3801a879b 0x6a21dc43b0035 0xf2400d43cb8796) (w 0x1116222801a8793 0x6a3d0c9150035 0x244c00d47a7922e 0x1eb644e801a8f53))) (q (q (w 0x6a3d9c92f0035 0x21f400d47c9924a 0x1f4e493801a8f9b 0x6a3ecc91f0035) (w 0x23f400d47eb916e 0x1fee468801a8fef 0x6a3fec85d0035 0x24ac00d47ff9246)) (q (w 0x5e00b844a8037 0x112a007c00f0895 0x20b422540198032 0xff61e083fc8897) (w 0x10021ffc3c107fd 0x11a41fe44018782 0xffe23483fe87fb 0x1e9a200c4690801)))))))) (q (q (q (q (q (q (q (w 0x11c420347a7906a 0x10162388404880f 0x270a204c4710811 0x1341e448078096) (w 0x1e8641987a08793 0x75a225c8350895 0x20c43d441d788e2 0x1eb641087ac8f53)) (q (w 0x1f223d9c84d0f65 0x20743e647c99086 0x1f4e42287d28f9b 0x246a3ecc83d0fb1) (w 0x208c3f5480f9072 0x1fde41587f68fd7 0x1ff23fdc8250ff5 0x21043ff47fd9032))) (q (q (w 0x6e424801a8fff 0x29c2408c6cb172d 0x5c40748138702 0x17ac34e85ee902b) (w 0x207616a83228bd7 0x332410c2f106c5 0x128c090817182e2 0x167c3fc482d85e6)) (q (w 0x20c602e80b88b3f 0xbac1d486f306bd 0xbcc17884449067 0xbac1d48a30906b) (w 0x1adc2d486ae9073 0x1414280885e90bb 0x219c283893890fb 0x268c3c5487d90fa)))) (q (q (q (w 0x1e2e16a881d05fa 0x262c4b484f310cd 0xbcc5bc8016913b 0x99c5c78018916f) (w 0xb241618b8291a3 0x19942d6862891fb 0x1d461c087509227 0x1d1248ac48b0cf9)) (q (w 0x245e490894b107e 0x179e36686650bcd 0x246e1b68379112d 0x174c2e7845f07e1) (w 0x21c41b58876923f 0x18ac2df491b9236 0x249612e87449247 0x1f3240ac0191029))) (q (q (w 0x239a493c019002e 0x1eb2495c019002e 0x98a497c0170032 0xc4a131c0070ef2) (w 0xbf23bcc2e901de 0x3c3fb498b81c2 0x1faa4e1c019002e 0x28c600c8017001e)) (q (w 0x1f22538c4990969 0x3c4974b4b802e 0x22844568645125f 0x97c2d181dc96f3) (w 0x158c2b3874883bb 0x159e007892a8ac7 0x1ec2495c59d0bc1 0xffa27cc49509f2))))) (q (q (q (q (w 0x1d621ffc7350f3a 0x5c3fd479d8f8a 0x1ec646a8019001e 0x2e0e0e381bb1111) (w 0x28c25cbc10b0279 0x19142b34a31917a 0x2e863f285c09737 0x249a5d1ca170f49)) (q (w 0x6ec4474927801e 0x270e48189c2974b 0x2e9e10e810b0675 0x17a240ac00f1029) (w 0x125c25a4ba9843a 0x2eb6085813a9757 0xc3a5d7c5f30cf9 0x38458a4215842a))) (q (q (w 0xb7c2cf83dc9763 0x10dc391872d0f3e 0xf2c1e686ae87bb 0xe241c588708b3f) (w 0x2ece1c588788e47 0x3be07780ff0ff9 0x222a07fc10b0669 0x29f25dac88f0c7e)) (q (w 0x3c5a54bb78d86 0x25f44a886450032 0x2cfe4ab8b3e92a3 0x2cfa5a5c63f0c96) (w 0x243a5dcc6470ca2 0x25425ddc9c30c8a 0x251440a49519696 0x2ef61cf8322902b)))) (q (q (q (w 0x29aa5dfc60707e1 0x1b443894a6b8da6 0xf0c1df84b29783 0x2f1617487fa9787) (w 0x2f1e425892d0e91 0x17a25e4c4970965 0x2f2e36a85af0466 0x2f3632d86ef0e1d)) (q (w 0x2ef25e7c6890bc1 0x12da5dec2dd0222 0x100c4b44bd18932 0x1a5c2e64bd39272) (w 0xe7c1ce873497ab 0x2f5e2748b52873f 0x28ba505c4e91415 0x1e325ecc12f094e))) (q (q (w 0x2ba42de4bdb8ede 0x2f7632a85dc95d3 0x2dda5efc6670e21 0x2dde37a83a90da2) (w 0x2d3e1668483169d 0x1d16089810f0e89 0x15ae3d7856b0e69 0x1cd617682ef078d)) (q (w 0x133424e87270ad5 0x12744cb456b8996 0xcfc19b47af8936 0x121421a4be185c6) (w 0x2f960d0813297c7 0x29e25f3ca4d05fd 0x2a7a53cc9a31352 0x7941384a9f859e)))))) (q (q (q (q (q (w 0x2c0c5ed881097d3 0xbcc0b6836097b7 0x2e461788b9097d7 0x86010802317cd) (w 0x2b3a011c1f905fd 0x268c4d482ff004e 0x37c01081410eb6 0x37e1588be88043)) (q (w 0xac615b82b90e21 0x17b217fc6091489 0x85c2234a458b4e 0x2f743874205840a) (w 0x83c0ff88e6842f 0x2f9e22e85d097bb 0x1c1451086a30b99 0x6f409d4a218c7e))) (q (q (w 0xb9c19e89e497d3 0x13243ce813a97db 0x2fbe4e58aac8f3b 0x12ca5f8c7f90ef9) (w 0x2fce2de87e18fc2 0x1f1a5fac0e10f15 0x12d426387c79352 0x2c0844bf7892a)) (q (w 0xec1f84105820a 0x19d4157866c8213 0x1f9c2ee4bf98cfa 0xf961f28a9697f7) (w 0x3ec260802f02b1 0x2ffe2d686ae97fb 0xc4a600c6890bb9 0x13c20c4c0381ea)))) (q (q (q (w 0x301e24a84c6980b 0x1732584c2d31611 0x82451d41098212 0x302622e83f69477) (w 0x46a4f3c9e71039 0x187413a411b817a 0x82c03f829b0526 0xbc01d82548527)) (q (w 0xac01b82549817 0x1dce3b982fa981b 0x85a57fcaff0605 0x42c19b42178abe) (w 0x1dae3b587be981f 0x104a608c9a90965 0x2ce25d1c5bd1746 0xfec59c4c138f8a))) (q (q (w 0x132a60ac6c9022a 0x6b43894c178d1a 0x135c35284a70266 0x136a60cc57709aa) (w 0xc942f0810b07f2 0xbea60dc9b90fce 0xac0354c1d85aa 0x2004565406b862a)) (q (w 0x3086033842e983f 0x29fc611c9a10db9 0x1c3c0d88710984b 0x30a632f86cd184f) (w 0x2a1a615c55b0acd 0x2882543cb5d1852 0x15246154a218d62 0xfe46034c2b91d6))))) (q (q (q (q (w 0x19642d685e8985b 0x19642d68b9c985f 0x23c432f8aa89863 0x1c7438f88f90632) (w 0x1ac42e64c338da6 0x283261bc5a7186b 0x17f461b4c3987a6 0x30f60f987269877)) (q (w 0x1b0c47a8c3311dd 0x1702619c6dd0d82 0x2e6a61fc2fb0d16 0x2a8c38786750ae6) (w 0x23e418c865f0d9a 0x1b3451a4b9b91d6 0x310638f88f0946b 0x2d9a621c603163d))) (q (q (w 0x23e430186470596 0x28225b3c71d11ee 0x23d2622c3370d5a 0x2d9e0fa889716ce) (w 0x200c4e889a914ed 0x3941e984fb101a 0x23c253bc3771596 0x23b4623c71f0a9a)) (q (w 0x23a45b38a771893 0x23a427d8c4894ef 0x30ce61988f696cf 0xc0c072854d11d9) (w 0x2d9c619880d13a2 0x17ec1bb871f11e2 0x56253bca7711d2 0x263a0d0c15d0342)))) (q (q (q (w 0x49c0ad4b678682 0xd0451e4c498682 0x23dc2428b9a947b 0x181438f88f10e3a) (w 0x1a442b4b9b94ee 0xf3c27084ff17c6 0x26b440189f31866 0x7d418187831346)) (q (w 0x17d43068a43112e 0x1c7c47888f7090a 0x23b40728b9b11ea 0x29de1bb8a77188e) (w 0xf6a5cdc9a10b7d 0x1cc21edcb250f3e 0x27823cfc3d309f6 0x278609586d70a1a))) (q (q (w 0x2bea592c12313f5 0x2bee36282d506f6 0x1b7253bca7711c9 0x2e6e341868b1736) (w 0x30ce25b86890b79 0x167a623c0e51561 0x5c007844b05ea 0xb543628aae85eb)) (q (w 0x5c00781029897 0xbd600c82f4989b 0x137c26a85110265 0xf243ec85770d9e) (w 0x112c00b80190796 0x313e1b983528267 0x314615982b703d9 0x1b4c30284030bdd))))))) (q (q (q (q (q (q (w 0xcc619c83308bdf 0x249a19cc3671635 0x36c17e48839106 0x8041e485ec924f) (w 0x2bb2629c5a70426 0x36c4314aed85de 0x2bc12a4c5581ca 0xbb41e44c5784a2)) (q (w 0x316e01783f698b3 0xae0ab802b02b5 0x15cc62ec6f10e25 0x4d60d3813498bf) (w 0x9620d3c06704b1 0x18643364c6180d2 0x11d4239870e98c7 0xe1e1c3830e98cb))) (q (q (w 0x1c42633c4510e91 0x122433e4c698cc6 0x31b61ec873e98d7 0xd82637c45f07ed) (w 0x31c637682e506fe 0x284a639c4490ab9 0x83c3d94a1385ce 0x84c12c4c7583fe)) (q (w 0x4d6064813498ef 0x132a63cc231066d 0xbb45604bcf979e 0x31ee10582589583) (w 0x279263ec2c900ba 0xb412b49e585da 0xebc1994c7f84a2 0x12c19b4c81845a)))) (q (q (q (w 0x11741f94c838092 0x83c1e54c858982 0x1ab418a4c8783fe 0x160a644c4a3190e) (w 0x322e388870f0362 0x1aba646c075031d 0x10fc6394c8f8956 0x132c3b7868e98e7)) (q (w 0x17843a387e88d1f 0x1b2410f825f03e2 0x1c423a3c2dd0b3a 0x19ea648c6f30752) (w 0xcca631c67d18c6 0x952649c337035a 0xf544cb406b80d6 0x16745804c9587a2))) (q (q (w 0x4bc26f4b018bee 0x315c0354c97894e 0x279600a89e480d7 0x17a2495c5f71255) (w 0x2b7264cc5af0456 0x1ab426a4c9b81ba 0x8b41d28332993b 0x13420243a585d6)) (q (w 0x1ab419684de880b 0x328631c8704993f 0x2a6a522c5ff1489 0x328e1f18a9b8c16) (w 0x182652c60b0b99 0x109426c40618c16 0x82c50d442589be 0x8c436a8a449437))))) (q (q (q (q (w 0x1a7434885ce994f 0x1f9c60084ca9953 0x6240b94c018f8a 0xa3414483610172) (w 0x62603b800b005a 0x256c00c80170f65 0xf540fc85c08513 0x15042a58018851b)) (q (w 0x18c09b815a9957 0x13b45f44cad811a 0x9a41b144ed822a 0x32c60d08136995f) (w 0x3e4659c20f0629 0x9641558236996b 0x1a4434e891e996f 0x13c0678158923f))) (q (q (w 0x132c20b84b70216 0x1f8c3e2876d0f82 0x17dc1e985c10fb6 0x13941fd84950b3a) (w 0x17843b584b6882f 0x12541fd84e507a6 0x2b542e644b78b3a 0x256c00782888ed7)) (q (w 0xacc15d86288513 0x101a34dc69b0d3a 0x1342044407809a 0x75e02681d68813) (w 0x159a416c0ed1059 0x2284497456791d6 0x179e2d685e691d7 0x2d2a489c6ef1225)))) (q (q (q (w 0x18f45dc492f8c72 0x3be07a80ee9773 0x30c261dc63f1875 0x1b5c64b4c318c02) (w 0x2bb636b8aec992f 0x2eda5bccbb916f1 0x1ac417f4bb789ce 0x2bbe2d38aee85ff)) (q (w 0x2aa2571c6d715c5 0x1b446404aa98d9e 0x2b962fb8ae49903 0x328a64fc6a1193d) (w 0xb2450d4ca38d6e 0x77616f81dc9437 0x3052588c2d71621 0x4c4f24c1589ca))) (q (q (w 0x314e2ff8c5293cb 0x2ad2541c5131505 0x320c50c406180c2 0x234617888d09433) (w 0x1eba55ac959178d 0x545f647af8786 0xa4e0068292978f 0x30021edc3bf07b5)) (q (w 0x11ac2b14bed8d8e 0x1d1602087448ac7 0x105a600c3bf1929 0xefc1ee44178d8e) (w 0x11c423a85ea877f 0x12c02685ea87bb 0x2a0e36b8a8288e3 0x2f525e3c013178d)))))) (q (q (q (q (q (w 0x138c58d4bd58d52 0xd8264ac0e5092a 0x7f45954cb98702 0xc8a595c2f10b5e) (w 0x1d5c08f47898f12 0x129c5aa47578e9a 0x32ee31a870496ab 0x2e3a65ec6350f61)) (q (w 0x5bc1b04b8f8c3a 0x18cc2e74cbf8dee 0x208637a88209983 0x17542e7845d177d) (w 0x2c1e4d48b06977f 0x330e36e85f30ced 0x1fd2662c6a30e25 0xb9c5e247f58112))) (q (q (w 0x331e03f829a978b 0x2032664c65b0e29 0x196c33c4a27944e 0x26b453f4ccb8c66) (w 0x19ec22c8676999b 0x333e24984b488b3 0x12d2069c0d314e1 0x20d452f4a7181c2)) (q (w 0x1bde1c0816f0dee 0x6241ac4610e09 0x18a252fc6510c7a 0xedc62882bb0522) (w 0x208437a81a91026 0x1e400c8a690b62 0x1bdc1c082f10102 0xa461338013001a)))) (q (q (q (w 0x27ca1dbc2d51605 0x8ac59546f59342 0x20414888d09043 0x4c00686f70702) (w 0x35c30a811a8103 0x13840ae411b81ce 0x2040fe82988523 0x1bdc52f838104ce)) (q (w 0x4ea040c013001a 0x1a0c18f42998efe 0x192414b431f864e 0x66409d4297858a) (w 0x324c1d2809a864f 0x156c2a480188c2b 0xf7630183dc8def 0x1c54468c71d12b5))) (q (q (w 0x2686239847506b6 0x33c07283171179 0x15544a288831562 0x2aa434889490a9a) (w 0x1c7c4ad894d18ca 0x240c4d085f50e3a 0x7a40f083dd12a6 0x9cc13880df0dda)) (q (w 0x10e423a8bb912a2 0x255c22080990886 0x1c74419895a87bb 0x1f944e88c1d11aa) (w 0x26860fa83750b7e 0x1ad404b818b062d 0x91412585d68317 0x83c3d380c50626))))) (q (q (q (q (w 0xb9435a83630316 0x16742fa89a1117a 0x2342125c9030dda 0xc5e2398475165e) (w 0x235460e8ccd0f05 0x240c45e81f5062e 0x175e315836706fe 0xdd460e831711a9)) (q (w 0x17d42df87e513a2 0xc5e481859d03ea 0xd8c0c581ff0495 0x1bb418b88bd05ca) (w 0x26ea0c5c62b0bae 0x1b44632424b8376 0x175e3738c64862f 0x1b341d9818b12a5))) (q (q (w 0xc642eb8715062e 0x25c239847512b6 0x2544450871d0132 0x255c1ee84410886) (w 0x11045dc418b9206 0x1b3c60c418b8316 0xf4c2e186dc862f 0x82c66343dd89f6)) (q (w 0x1e9e1bf83128b87 0xcd2450c6d10bad 0x253246ac33b0486 0x220a4a6c9030e3e) (w 0xdfc1c288bd188e 0x25241d989450e0a 0x2aa438a854d0d22 0x11d44ad83190bae)))) (q (q (q (w 0x25c22184730872 0x1c740c584410132 0x25c45088d0812f 0x25e481894d0be6) (w 0x19d204cc6d715ad 0x62c4ab846f08ea 0x48c19b4097812e 0x10e610882fe8317)) (q (w 0xf2a220c0f9061d 0xfec26344438946 0x11ce08a8bf488df 0x110223ac10b16e5) (w 0xbac56345d7841e 0x39458a48a18dae 0x23461e98ace917b 0x240e30084850855))) (q (q (w 0x262a4a2c36705f5 0x14e435749499396 0x18142018a988a73 0x3c225859e929b) (w 0x254e04b8b61002e 0x5de0c7853502ed 0x63e2a4863d0511 0x204a04dc0970135)) (q (w 0x25c4e34535812e 0x255e04b899e9027 0xb124adc0971431 0x25c52742c5812e) (w 0x268604b8a68933f 0x2ca4ddc097168d 0x25c00c40b3812e 0x23f604b88fc8033))))))))) (q (q (q (q (q (q (q (q (w 0x5a45bc097116d 0x25c0074017812e 0x271e04b8a9e801f 0x2a1a50cc0971441) (w 0x25c17a4a21812e 0x4ce04b813285eb 0x202527c0971899 0x25c6554081812e)) (q (w 0xa5e04b829694bf 0x1bda30ac0970c29 0x189c0f64097812e 0x1aa425e85d48c4f) (w 0x29a62ab89c28def 0x17a227ec4fd11a1 0x1b2446d4a878cbe 0x15544484a9f92ea))) (q (q (w 0x2212567c979158f 0x25ca56bc95f0aaa 0x257c4a4895f09fa 0x13f24a4c6810d06) (w 0x12c1984b2b9396 0x30660708b34968f 0x24125a3c049168d 0x198c04d4c199832)) (q (w 0x1c4c3888581189b 0x11fc33a4c519376 0x18d45dd4c658c8a 0x27444a24bbb921e) (w 0x32ae17586ae928b 0x32aa663c0190f51 0x180458f4cab8de6 0x197c3008674999b)))) (q (q (q (w 0x18fc19c870499a3 0x1a0434186e70d62 0x2d5e2878b568673 0x296a668c48519a1) (w 0x197c5544a5b85d6 0xfa432785d099a7 0x6400787d299ab 0x641e34cd7802e)) (q (w 0xfb41f4844b002e 0x3c00c87fe99b3 0x643ec4cdb802e 0x166266ec00f002e) (w 0x293c2604cdf8a1e 0x5c1e489ce949f 0x152c2848a5f001e 0x273e1778c588a13))) (q (q (w 0x2be252fc4a70d5d 0x4d419d4af98d7e 0x33861c2836098b3 0x3382671c22d0135) (w 0x23bc1d482eb18b2 0x1b9c1bb8369110e 0x8c44e78a4498b3 0xea4175833a99cb)) (q (w 0x25f42fd893e99cf 0x33ae2ab8cda99d3 0x2d7c4b6823118b1 0x316636186c10d7a) (w 0x1014676c9c71441 0x28d42f58c29075e 0x11c45af82310dce 0x94a677c6030cbe))))) (q (q (q (q (w 0x2c4323800f0436 0x15f433d867708b2 0x33c6628870f059e 0x30bc2f486a30b4e) (w 0xbdc35e82311796 0x33bc301865f08e2 0x1c7c46d4cf395f2 0x33ce3628cf319eb)) (q (w 0x33cc67bc71f12e9 0x1aba679c6c114aa 0x17fc2d38a8519ca 0x2f2e5e58cf0950b) (w 0x180c32f8c2f08e2 0x1b9c3598a85121e 0x241c467849f0462 0xbdc35e8cf3121a))) (q (q (w 0x1b1436186c115f2 0x17b463f89ce88e3 0x25b2542c6ab0462 0x1752678c6c10d86) (w 0x19443a84cf38c72 0x31644834cf98592 0x1c7c4874c598d86 0x23941b8887899f7)) (q (w 0x2be451a8cfa99fb 0x24141b488ec99ff 0xce46178bca9a03 0x1af467d86030cbe) (w 0x4e462c850505ee 0xea468080e10462 0xce62388af919fe 0x4c3fb836911cd)))) (q (q (q (w 0xea419c80110012 0x233a19cccff15f2 0xce636283390e3e 0x82c1648af7001d) (w 0xd843e9853502de 0xbac5bd8beb170e 0x22ac47a80810752 0xddc1ba8369111a)) (q (w 0x1b9c19c890d11be 0x1b0457c86bf06ce 0x1c7c48243398d8a 0x11c438f8c1895ef) (w 0x243219cc3390a0a 0x33e40074bcb8e3e 0x1ffc0b785350416 0x20841b08b7b170e))) (q (q (w 0x23c41d482eb17d6 0xdd41b48889114e 0x24241b386e706ee 0x169c4a4482191b6) (w 0x197c2f785e91272 0x8c441089770c06 0xce44ba896911b6 0x11c457c86bf0d7a)) (q (w 0xce636286c30d82 0x2444238c377159d 0xda443b49498b12 0x306667e8af986ee) (w 0x316453183a90aaa 0x1afc09c89490dce 0x155443a49498672 0xce436288cf06ee)))))) (q (q (q (q (q (w 0x13fc59a49499292 0x15344b38b3581c2 0x30be35f89490672 0x17c262cc54d0671) (w 0x25ba67cc6650b5a 0x2592677c6c319de 0x15dc387865f166a 0x30bc3738c5919de)) (q (w 0x30be4a483390d7a 0x17aa5c9cb931551 0x142262cc6030cbe 0x75c2f445098a82) (w 0x180c5c941d78be2 0x2cd44b14b938cbe 0x1b0419c89490a9a 0x63c4574339985e))) (q (q (w 0x63e41a87051122 0x93a4a4c02f07e1 0xac0ac80b3006e 0x17fc0304b3580be) (w 0x30340598152985f 0x8c41988337150a 0x12ca542c05f0682 0x1a0634083d309ea)) (q (w 0x26a032c0650135 0xccc19a8235024e 0x57211acc831376 0x1a0c4d8405b80b6) (w 0x1b1c43546838cfe 0x157c38a49b190ca 0x33be1c88655181b 0xf267dc85d19b1)))) (q (q (q (w 0x291a67ec21300ea 0x26ec4cf4a478452 0x26ec5c5499f9906 0x8cc2f64cff8136) (w 0x340e05b86768467 0x204c5a24d058cea 0x19a633481d69a0f 0x1362684c9c7131d)) (q (w 0x1a9c35283350e12 0x4ce00781328e13 0x1f22685c3830e09 0x1f2600780170032) (w 0x26a686c1cd0135 0x55c0ae812900c6 0x344600b87fc9a1f 0x28e6358820d1471))) (q (q (w 0x1c3a05bc0b7091d 0x266a689c6f10afa 0x1bbc26e499b8c06 0x1e603c817689bb) (w 0x2d720bbc127147d 0x8c41984b5d8912 0x273c19b4d158682 0xbb43d94a45948a)) (q (w 0x291268bcaed066e 0x29161a08231150a 0x8c43018a851a2d 0x2614095884d0682) (w 0xce44378aeb0d7a 0x345e35f86c312e2 0x344600780191a21 0x339268cc0390ba5))))) (q (q (q (q (w 0x1a643558231185e 0x27845fe83c8985f 0x229a5fec12b0a1a 0x26ec3418a1b03ea) (w 0x1ffc4b9800907a6 0x1afc410895f1272 0x1a0e1188d170d8a 0x2086433871f10b1)) (q (w 0x241c672c71f12d1 0x243018a849a37 0x1a0c38f87f7121e 0xbb46178a8317fa) (w 0xcdc57686990d5a 0x4ac1a082311a2a 0x1b6436186bd1a36 0x19da341c3391042))) (q (q (w 0x271c22c8d13197a 0x1b9c32f86031852 0x1a0c5af88e1104a 0x1a0e68b86c50d7a) (w 0x267a36cc16d0199 0x180c0eb89a70d56 0x25bc1a082310cbe 0x1b0c19c86bd10ca)) (q (w 0x21b2410c6831a2e 0x20841188b930672 0x2a0e35e8d170d06 0x4ac1a085111889) (w 0x8c441085771506 0x20863418d170d7a 0x1a9415b8aa70135 0x334c5c989a70e2a)))) (q (q (q (w 0x14442bb865f0c06 0x215441288e11507 0x345c341882116be 0x1a0e36283390d7a) (w 0x208634186c11795 0x298c15d8d071375 0x1a9426b804d1522 0x15dc095851109b2)) (q (w 0x4ac2bb84d7080e 0x33c428886c511be 0x2b4c35e833910d6 0x1a0c360882112ea) (w 0x3c4080859e809b 0xb401d842e8673 0x8ce2d78232805b 0x1aec18a820f1909))) (q (q (w 0x20864e583028d07 0x272e07480f30fb1 0x2bba3d3c6b50f4d 0x30ec31f83f10076) (w 0x26a45b58adc954f 0x224a56ec3d3142e 0x294e52988b306d6 0x2a9a5b5c3c909bd)) (q (w 0x11a41ff4aa788ba 0x2e4e07987ea87ff 0x25e25feca7711e5 0x311638f8c2f8e3a) (w 0x242465ec71b1221 0x3945a94c45988a 0x3ac07c859e96a7 0x3ac07c87f69a0f))))))) (q (q (q (q (q (q (w 0x34761bb88709a2f 0x173a68fcc191165 0x192690c63f0c0e 0x1142664065808e) (w 0xfec43f4d238082 0x268c4d48b049a4b 0x342e3768d0a960b 0x18d4693c54919b5)) (q (w 0x1c1441a8d2992ee 0x2fc65f88a809a57 0x16741e987e10b81 0x2d1c67183308fc3) (w 0x34360e48d0c99c7 0x7340a94d2d82a6 0x191c4384d2f80c6 0x3cc6964d31911e))) (q (q (w 0x3e418a4d2d80be 0x7fc10787d89a67 0x7fc107880e9a6b 0x84435c83149a6f) (w 0x7fc10787f69a73 0x1c943ba82229a77 0x1c6c38e89088447 0x7fc10787fe8eeb)) (q (w 0x34fe116824e9a7b 0x17c69682c30416 0xddc4434d418012 0xda44394d439182) (w 0xb2404d4d4586da 0x351e0fe824f0586 0x2f624e80bd0995 0x2b8a6a4c6b10ba5)))) (q (q (q (w 0x1aba4e7c6ad139e 0xf6a6a5c6ed0d66 0x2b44ad4d4d889e 0x1b5c095815902ae) (w 0x1ad41bf831082af 0xf8c303842a9a9f 0x347e1b68d1e9aa3 0x29a26a9c53d0955)) (q (w 0x12242194a698a8e 0x355e1c188929aab 0x2fc26acc5a90c51 0x2d44ad4bf185ae) (w 0x288c39a812302b6 0x291c219843107ce 0x356e03483410c16 0x24d26aec60d1aa9))) (q (q (w 0x357e5db84cd07f6 0x28f26b0c0cf1561 0x8c436a85ff18a6 0x27ec07d83c8947b) (w 0x49c4ad8c4893f7 0x31261a089c7059e 0x314e075812302b1 0x7fc64383c70981)) (q (w 0x56418a8cb50092 0x32126b1c0fd0d76 0xc540ff82110886 0x17c02380fd0d76) (w 0x1c6c484404780d2 0x35960fa83028887 0x359e642803b0981 0x27ca36cc4a70db1))))) (q (q (q (q (w 0xf4c37a4d6987a6 0xf4c44f46f59596 0x19346854d6b9152 0x1b6609286d88c9b) (w 0x1b626b6c2e50f4d 0x10c18f46d985e6 0x3944994d6f8082 0x1bb468387a69ae3)) (q (w 0x151c67547a785ca 0x1b6607486d899d7 0xc8a64ec6a11939 0x1a8416986ad1666) (w 0x341e24c8b1a9667 0xbcc0b68caf002d 0x35ce31a8814995f 0x35d641a87050a92))) (q (q (w 0x5ca10ac0f90429 0x3e400d4d778352 0x35ee3dc84b29af3 0x33626bec3e70ba1) (w 0x2dc33b4d7f8a8e 0x352e1788d4a816f 0x35de1af8d7706c5 0x2f426c0c5b11a95)) (q (w 0xd0c6014bd181ae 0xbfc4874c038d6a 0x28142eb87f69b07 0x34dc2204d859426) (w 0xd0c5098a05101e 0x8e07380229b0f 0x8a683c0d71a0d 0x293607383d9149a)))) (q (q (q (w 0x1a0a6c4c5f515f9 0x128c341c3150422 0x358e07e80471ac6 0x184a644c6bb1911) (w 0x18e45964d8b8bf6 0x16a46794d8d8b52 0xfc659683f099e7 0xc52596ca050ffd)) (q (w 0xc3a6c7c2e901d6 0x287c60e4d919a7a 0x3ac07c87b29b27 0x365e31a82889b2b) (w 0x281463a84410f65 0xe1a220c3431426 0x76c578438781ea 0x366e32389769b33))) (q (q (w 0x162683c2db1a0d 0xb6c46887250e82 0x2c1a468c68d05b2 0x16a42e74b079346) (w 0x367e1eb84ba9b3b 0x111a6d0cb610ab9 0x336c6578ab700fe 0x1fe37680811082)) (q (w 0x368255bcccf0d5d 0x2a9c61d4caf906a 0x1bb41c28d74954f 0x14d41668750999f) (w 0x156c2a489c28ea3 0x368632889c29aeb 0x3ba151c2a30bbd 0x3be35a838b1426)))))) (q (q (q (q (q (w 0x368e171833d1475 0x105420d85f90801 0x3fe19e80fe8803 0x105664989c7049d) (w 0x369610781ff0035 0x118c5ba82b5137d 0x4bc26c42b59712 0x190c33e49bf894e)) (q (w 0x10602087568c87 0xcd23abc2e51a9d 0xb8c0918a050d22 0x79422281729713) (w 0xccc1b0835f024e 0x1a4c07a80f9066a 0xb8c188830f0d22 0x1eb2222cb89168e))) (q (q (w 0x353e10481ff041e 0x12d2579c6d515e5 0x1f326d3c49509ce 0x3141b24da9841e) (w 0x12de2fb84b6818b 0x11ba6d5c95705fd 0x17726d6c49509ca 0xe1a1e2c3c1078a)) (q (w 0x2e1449b43878412 0x18344fa4daf880e 0x36c634e862893eb 0x1a8c2d78cb50b3d) (w 0x146c5a24db38d2a 0x2e4e0748b92968b 0x16744958b090ff1 0x255c2e64b098fce)))) (q (q (q (w 0x36d635886090c7e 0x36aa605ccb71815 0x8a41284cb78422 0x271c0d3809a9b6f) (w 0x5a406641a78c1a 0x8b4128412d825a 0x5a630689c7034e 0x7dc02980291741)) (q (w 0xde4475402980de 0x20d431c85431106 0x150c4414ba18e0a 0x5c0078cc69b73) (w 0x1bb42aa8ba0998f 0xb544c54ba186ce 0x1f145908b089b77 0x125456d87b907f6))) (q (q (w 0x186e30d85b295b7 0x19f2584c6471a15 0x1b5c5594b21848a 0x11145c48d4e9567) (w 0xe1e1a18386888b 0x2e260dd80dd0275 0x35e06b82db05f9 0x93a6abc37f1aad)) (q (w 0x169c51c4dbd80c6 0x261c5918ce89b7f 0x35b2591c3410be6 0xb8c5e24d6d81de) (w 0x8ce36a8232978b 0x137267cc6cd19f1 0x1b4452d44dd8d9a 0x339e3688ce694b7))))) (q (q (q (q (w 0x33ca689c6cf1a25 0x15346754cf38d62 0x26fe36b89be99d7 0x19325c9c0f51725) (w 0x13440e464d8d62 0x32ae3688caa903b 0x338237bc6970ded 0xd0c65a4ce18dda)) (q (w 0x347e0bc8d1e996b 0x2c02629c33f18a5 0x1ac46904b018d8e 0x19e0338d5c9a43) (w 0x29ba1f2c51907c9 0x1141ff4a6f85d6 0x35763638dac87ff 0x4b25a2c1d11689))) (q (q (w 0x1345fa412d85de 0x12de36384b697eb 0x11ca125c36d0495 0x17467e44738d96) (w 0x1c26368870880bb 0x267a11ac6d50469 0xd0c023499f8682 0x33f60098d46808f)) (q (w 0x333a696c0091a59 0xd0c6c24ccf8ab2 0x2abe0268aae9a8f 0x279a3c5c04d0f15) (w 0x320c30a49e7809a 0xce635d83388c2b 0x2a12522c5ff1489 0x1b3c5414a858012)))) (q (q (q (w 0x31463688c509507 0x1e9a59ac0091669 0x1b1c6af47a78d6a 0x358e1a18d629abf) (w 0x2fc2326c64d1741 0x1aec3414ba1809a 0x105664184148d07 0xa25f8c69d1b65)) (q (w 0x35bc08b402987aa 0x6260468188822f 0x267a01fc03f11a1 0x138c5a948d18da2) (w 0x1856175861489c7 0x2a124cfc6d51489 0x1aec6b14a458daa 0x1936358864c950b))) (q (q (w 0x1f821eec5fb07b9 0x13d456e47e18bee 0x2d4e1a18bf095bb 0x622014c0d90051) (w 0x17fc6df4189887a 0x3941bb893297e3 0x35be60c88729ac7 0x23126c2ca130f99)) (q (w 0x300a6d6c6b10d6a 0xc3a6d9c38505ca 0x353c1874bdd97ba 0x300c07a834305d2) (w 0x36fe032842c9807 0x370600780190b3d 0x61a065c0cb1aa5 0x101a228c4bb08a2)))))))) (q (q (q (q (q (q (q (w 0x1e245c44d538a1e 0x29b619e8a6c8f13 0x7ae31281eb0b65 0x2d1c09780370b3d) (w 0x1b5c18883131426 0x31e2189c33d14da 0x2bca312c33d0daa 0x2fc0204b47867a)) (q (w 0x8c419d4041832a 0x10c2f040bf8daa 0x17d449d4045808a 0x86418a4c798bf2) (w 0xe24508421981f2 0x16e07d805a9b87 0x29426e2c03b078d 0x33026e3c60d138e))) (q (q (w 0x305c5814cc18b52 0x3726324867c982f 0x4544dc87c5182d 0x40407887fe982f) (w 0x1ce43da847c9b97 0x6ec06d89e68e73 0x12545958bb08f6b 0x28c15f873e9657)) (q (w 0x4ec1de81131b9b 0x87c5784aff95fe 0x373e19083230442 0x29025fdcbfb1001) (w 0x15544394a4180d2 0x27d620189f49ba3 0x9fe572827f1ad1 0xc3a6dcc6351b71)))) (q (q (q (w 0xe241018a051af2 0x80e35a83430412 0x1d5a6bcc5431615 0x2f723abc8771b52) (w 0x284c3ab8db301ea 0x3d635a8343140a 0x1d5e1a1860d1481 0x290635a838b1b0d)) (q (w 0x255c6da860907e1 0x4242e743f18c7e 0x2f7619e81688213 0x7b26d4c6351105) (w 0x15546dc4db3844e 0x36d63768705106a 0x9fe051827f18d9 0x97e16f825f14e9))) (q (q (w 0x221a636c55510ed 0x2224447888d19a6 0x188c06f4db99122 0x27a629d89e881bf) (w 0x1c4c388857b1899 0x374e08a879c989b 0x36ec27481150531 0x6643ce4dd581c2)) (q (w 0x103c1fe4dd78326 0x245a1fec5e30bbe 0xff434485a30042 0x2c5c09d831d021a) (w 0x1f9c16a80e1009a 0x36ec3c2875f0efa 0x20fc4a5872f0f46 0x1d242d287448043))))) (q (q (q (q (w 0x30e43e38d5c863b 0x64e0c9832687fb 0x2fa0cec19d1bad 0x6243ff432785d6) (w 0xa5c3248beb157e 0x21040408381059a 0x372203dc07b0906 0x33720c4c483059a)) (q (w 0x1c1431a82978a86 0x23bc35a837f106a 0x1b9c53188c112de 0x15f432d8cda859b) (w 0x103e3898711106a 0x1c7c36786b506fe 0x178e38f88c28b4b 0x1b9c62083910b4a))) (q (q (w 0x33722d2c391059a 0x20d43828b610c6a 0x23bc35a837f05ca 0xe442d286e71182) (w 0xb361c882cd14aa 0x1c7418c8a6319e9 0x5a459b89748b4b 0x1d7c4058a550e3e)) (q (w 0x83c18a80cf0276 0x42c098812f0b3e 0x29b45a3833d1582 0x1ad418c8a630d9e) (w 0x4be171871d170e 0x298c367840f12ed 0x103e00b8dc08263 0x156c38885330cb6)))) (q (q (q (w 0x24bc5dc86528c93 0xe4c09785a48ca7 0xe2c098412f8722 0x298c09781c71706) (w 0x1ad41c8871d0632 0xc6453185e2825f 0xb3409783910e3a 0x4c635a8648825f)) (q (w 0x169662f855119b9 0xc64388865b1a36 0x23644b7871d0da2 0xb341c98391025e) (w 0x54647412f89fe 0xe244fe42cd83ce 0x103e225840e8c93 0xd7c29d88350c46))) (q (q (w 0x1ad41728c7106fe 0x196c2a887b08e5f 0x1cec5c4474591c2 0x45440888770f96) (w 0x1d143e3c4e90726 0x1c4462f855f0e5e 0x155418c83910e26 0x17cc55149fd8e3a)) (q (w 0x1ec42c78abf9562 0x1d1647087450e2a 0x374560c5510a86 0x27345c44b3790ea) (w 0x1ad41bf8db501ba 0x159c2af8cc8939b 0xe442a889cd0f8e 0xe4c2aa84e9092a)))))) (q (q (q (q (q (w 0x187432947c7822a 0xdfc1af88350e0a 0xc641c887c711ee 0xe4c35086b50e3a) (w 0x15541c88b370a86 0xe4c620465393fa 0x1c4c388872f19ea 0x1cbe38e83190722)) (q (w 0x25c2c18aab0e29 0x31c41af8b8f02d6 0x152435a838b0e0a 0x23dc31a8c2a812f) (w 0x1c142a48bb9012e 0x32ba04bc6b50716 0x12b462086b506fe 0xe4c04b871d0632))) (q (q (w 0x194c39786a119ea 0x1c7418c84c30722 0x2e1c0988a54812f 0xc6404b86d105c6) (w 0x4c638e85550722 0x20d43828619081d 0xb8c1c880fe8ca7 0x3744ca40ff8da2)) (q (w 0xeec3e2879d1002 0x1c4c2af80ff14fa 0x1b0c18c84e9092a 0x4c41c8871d0da2) (w 0x2e246e84097812e 0x20443e580ff8e76 0xc6427487130abe 0x369a098c1150e3a)))) (q (q (q (w 0x1cbe5c4875b1352 0x13a42aa887301ba 0x25c08a85e30f8f 0x15445184811825e) (w 0x317c38888c90cb6 0x1b4438e83190722 0x4bc04b88111162 0x25e09780970bc6)) (q (w 0x236a097c2e30625 0x2ac2189c8f10726 0xeec14c481181ba 0xee427f80e11b76) (w 0x26c04e80208533 0x160432a866312ea 0x29543898711146a 0xc6453188410d9e))) (q (q (w 0xe6c1cc83910e3a 0x298c46d83b9012e 0x861c8871d0632 0xcec121823d0cf9) (w 0x2c143ad4243866a 0x118c16280b893fb 0x20d42ad838f03a6 0x42c121869905d6)) (q (w 0x27f4587813b009e 0x196c66d86450906 0x1c44628857d0b02 0xbdc09c8a550e26) (w 0x2104367809701c2 0xe4438e831914c6 0x336c03d8976858b 0x14d45be82eb197e))))) (q (q (q (q (w 0x222445388f114de 0xd9c1bb837506d2 0x25c4208021058a 0xe4438e831914c6) (w 0x2a8c66e40218e3e 0x24dc24285510a86 0x28d42f9896d1596 0x346c401896f0dba)) (q (w 0x1ee0268dbb1346 0x1c444b7865b0b49 0x1ec46c86d11a36 0x1c7418c80970722) (w 0x13fc1dd83b90042 0x10bc2c984308043 0xb165cd8aae80f7 0x3841c88ac111b5))) (q (q (w 0x1bfc4194483812e 0x191c32280df081e 0x14d6175865b0da2 0x37a2d2c9151899) (w 0x336a37fc8390706 0x14d412185a508ae 0xbac46a87110cb6 0x296c673823d0da2)) (q (w 0x14ec37f83608a6b 0xbac6738b870a6a 0x14d636887110e26 0x1f4c16b85f5155d) (w 0x3c00b856703ea 0x24543228b7912a2 0x23546268229047a 0x1b445c383350676)))) (q (q (q (w 0xb4c58d423d946a 0x13a424a80e10acf 0x11fc6ae89388b4b 0x19143be82430f8a) (w 0x23c44ba8cdb1762 0x1c4432d85a5047a 0x1e740858535146a 0x13a436887130abe)) (q (w 0xc640708495009a 0x1b44389852f0e3a 0x24fa11ec71d0632 0xfdc4be807b096e) (w 0x5cc655800b0d62 0x188c41c85550196 0x8b4335843f0c3e 0x10244c08241043a))) (q (q (w 0xc9c52d8ce711aa 0x317c26184ad05d6 0x24fa065c57b0da2 0x10341e785f300f6) (w 0x301c50586dd07f2 0x1f143e08803009e 0x1df43c289a3162e 0x32c47b8bb105ae)) (q (w 0x1e74085823d14aa 0x1b4438987110abe 0xe446ea871f0906 0xc6404b80e1009a) (w 0x8427484950e3a 0x30da010c3bb0772 0xe3a03dc45d0c96 0x156c66d40978aaa))))))) (q (q (q (q (q (q (w 0x2e3c14441738cb6 0xdfc41a87050a86 0x184455a424185ca 0xa2424b8071013e) (w 0x150c4578b1b030e 0x15544488d0b0aa2 0x25045358982864f 0x15c425285fb0bea)) (q (w 0x191431f828912fe 0x261436e83270c6a 0x13fc14c8b170216 0x6ec1cd839915d6) (w 0x200c3c2873701ba 0xddc16a898b1346 0xe4418c82411196 0xe4c47c85551122))) (q (q (w 0x2b0c010871d11c6 0xc9e38e802112e2 0x25044c1850f13e9 0x1b7402785fb0bea) (w 0xeec4018b17130a 0x8438e8dbb1346 0xe6616a80e109fe 0x841cc8377158d)) (q (w 0x232c4bf8ac30e3a 0xc9c35a86b115d6 0x8438e897111c6 0x61c04f8040864f) (w 0x1cec3b48b890302 0x2f8a020c0dd0376 0x17cc4a089850a1e 0x12ec36e83cf0822)))) (q (q (q (w 0x13c02087c3101a 0x8438e897112b2 0xe6627f80dd0636 0x2eac038806d1569) (w 0x1d6c3b289a9030e 0xe643e18b3a8737 0x18441cd81410082 0x15442a188af0512)) (q (w 0xc6c4ac87050712 0x6ec1cb8395064e 0xc6412088f906da 0x155444880dd0722) (w 0x90627f80210e3a 0x25c41208703025d 0x1c741c88319064e 0x1040a0412f8042))) (q (q (w 0x2b0a020c0dd0e76 0x4be38e8021025e 0xd9c1b5836d031d 0x264c1f8897e831f) (w 0x906121833b090a 0x1cdc3e084510ef5 0x262c58d8785092e 0x47c3aa824105a6)) (q (w 0x64c5c489850216 0xa2436e875b0c22 0x1e1c6838b050376 0x12b42a88acf0a86) (w 0xc6c49689590722 0x1344b883270dae 0x13fc09788cb01c2 0x47e38e802112f2))))) (q (q (q (q (w 0x18d432285430511 0x25e408f8193930a 0x47e38f80210e3a 0x2e4431e82eb12a5) (w 0x20d438288af11f2 0x47c1b3837506d2 0xc641c8812f1196 0x1c744b883270dae)) (q (w 0x42c05f411f8042 0x120412140bf9306 0x26145d6812f8482 0x2c140dd86dd0eb6) (w 0x12b44bc8acf0f0e 0x38402684ff0722 0x906010871d1196 0x1a6436b871f0dfa))) (q (q (w 0x156c14442438d6a 0x22bc47c8b7d197e 0xddc1ba83691122 0x1ad4465824306ce) (w 0xe44193811f0d32 0x47e010871d12e2 0x90e0dd80dd0301 0x1c142a48b130511)) (q (w 0x841c58319106a 0x8438e88910e3a 0xe5e2a18d96864f 0x20d438f8979130a) (w 0x1c7401083190e0a 0x1c418e87f88733 0x5941a4801f013e 0x5041218187069a)))) (q (q (q (w 0x1f0c39d87691712 0x25644258bd70f72 0x6ec38e8021125a 0x13a436180dd033a) (w 0x22bc1ca811f092a 0xe641bf838911f2 0x27e010871d064e 0x8438e871f159d)) (q (w 0x22bc6548ac4833b 0x2ab4685812f03de 0x2e244e888f90216 0x1d6c3e182d305ae) (w 0x2c145388b1b0be6 0x12541c884ad188e 0x1c7c4bc80e109d2 0x6ec4c28dd511c6))) (q (q (w 0x47c04f88cb033a 0x2fa097c0210e3a 0x1d7c4d68b8914fe 0x7d455687850f06) (w 0xe3c4bf82eb017f 0x18ac323863f115e 0x238c1cc8985025e 0x6740bc81bb1baa)) (q (w 0x841c8809f1196 0x27e08f84e90e3a 0x232c08f81150531 0x4be010871d0d6a) (w 0x261432380bf115d 0x13a41c8862b033a 0x1ad44658699023e 0x4bc47186b112fe)))))) (q (q (q (q (q (w 0x90438e8021013e 0x1ad409788e30e3e 0x8404f86990d22 0x4ca010c3b90e3a) (w 0x27e2a285530cb6 0x269a05fc60d134d 0xcf4641411f8be6 0x353c188412f85c6)) (q (w 0x9061d48332833b 0x14e02a80531b9d 0x90e463847311bd 0xa66242857719bd) (w 0x16842ef86170e95 0x273416e88768623 0x8424a81151606 0x265440089b909fe))) (q (q (w 0x15dc3d5431d8aaa 0xc7444386cf064f 0x1554447855510ea 0x222c4ab8ab6863b) (w 0x143c1678d788693 0x18342428a7319fe 0xd346d38886869b 0xb8c368833d025e)) (q (w 0xc641a48ad910fe 0x26a427f871d0aaa 0x221a097c2e30da2 0xf4c2594349864e) (w 0x200c4d48cb71116 0x13fc1a48495132a 0x2a4a1a4c6d10aaa 0x220c446834d8ae6)))) (q (q (q (w 0xe56315864514fe 0x19f42048247085d 0x83c604839519a2 0xc544458aa303de) (w 0xb8c19e8cb70c1a 0x21fc3688327090a 0x12b409780cf0692 0x15544ca8803142e)) (q (w 0x4be2aa831d111e 0x305a123c1a30765 0x18d44be431d8d96 0x25da193c92f12a2) (w 0x1c7c1a4ccdb0c6a 0x1c7418c88350e0a 0x4bc1c58549072b 0xe6e38f88888733))) (q (q (w 0x3744097c12f0732 0x2332097c12f0bc6 0xeca1ccc2d505ae 0x11cc4b743b98576) (w 0x26944ca43bb91c2 0x1b72206c8751b76 0xab466144118be6 0x2f3438885810766)) (q (w 0xbdc36782f50cb6 0x125467242f5809a 0x1c0c1cc8b1b05ea 0x15243c38395070a) (w 0x155427f8a550ab6 0x38438e8319081a 0x11cc4b442f5825e 0x13fc3c38994872b))))) (q (q (q (q (w 0x11462aa812f01c2 0x31440b98d031545 0x25dc66d83490be6 0x156c38f86dd1082) (w 0xec42c144838a92 0x336c0b98bcd0e22 0x1e1c241871f12ee 0xc6427f855b0a92)) (q (w 0x4bc070804d0e3a 0xe6c22882f50da2 0x42c3c4412f88a2 0x84249868d09be) (w 0x14e029814085eb 0xbd4228cd5309b1 0x1cec02942f58926 0x2b2c400880d1372))) (q (q (w 0x4ca029c6c509fe 0x298c26183ad0a86 0x120e3678577179a 0x129420744b78aa2) (w 0x6b420384df0d5a 0x12dc12383b30532 0xaec5e68cd30aa2 0x298c2bb86cf1522)) (q (w 0x15c616a8b1a89d3 0xdfc35788c90926 0x186430f870506b2 0x150c2a8813286b3) (w 0x2a4426183ad06b2 0x238453185770d9e 0x200c4c386dc8267 0x108420e89a917aa)))) (q (q (q (w 0xc5c2cc8a09096a 0x14c30c893f0a1e 0x4e44c0866b05ea 0x13fc06e81bb0042) (w 0x15dc3678a910576 0x1b144aa892914c6 0x1c7418c84e911c2 0x15442a18b3e85eb)) (q (w 0x6b417a83178cca 0x23dc12383b305ba 0xaec27488e10266 0x15dc18c8a631522) (w 0x4bc06e871d0d9e 0x1834551413389fe 0x24dc242829705eb 0x251c48e896d00a6))) (q (q (w 0x6ec0108789022a 0x154427f812f01ba 0x15cc6e98cdc80a7 0x4544e642978abe) (w 0xb543468cdd1462 0x230408a87c686b3 0x18d42a18358883b 0xb5420e837f0e0a)) (q (w 0xc642a884ff00a6 0xd6c48943598e3a 0x107651a86350e0a 0xa5e14b849519b9) (w 0x197c5488573083a 0x3740dd83590d9a 0xc642a884ff025e 0x122c55f43598e3a)))))))))) (q (q (q (q (q (w 0x15443d887451342 0xf6457f441d904a 0x23642a1841c8843 0x4bc5af80dd06b2) (w 0x1b744d983bc86b3 0x2a8c33c85f3057a 0x1b7220ec65b0c6a 0xc74405831f0bb6)) (q (w 0x2e243ac875f1372 0xb7447a88ef022a 0x13fc097802100a6 0x168631a891280a7) (w 0xecc2b982b3052e 0x1b3432f8c291522 0x13fc06e8053146a 0x2d7c38e83190aa2))) (q (q (w 0x2ac2029c12f0376 0x107424288d30bf2 0xa5c2a187b0852f 0x4bc06e81bb0042) (w 0x1ec214bc55109fe 0xecc2b982b30b42 0x1b3432f8c290e1e 0x236414b88df146a)) (q (w 0xc642a8835900a6 0x1cba029c71d16be 0x23844b78297822a 0x37427f813300a6) (w 0x10942034053825e 0xa741a8413389be 0x137a14ec78f0082 0xa74406435988a2)))) (q (q (q (w 0x2c340dd80211002 0x313214ec4b50d1a 0x2daa212c6d11376 0x6400786ad0656) (w 0x2f342a1840f002e 0x1544368857714c6 0x112c2c7841c8657 0x112a228c5510ae6)) (q (w 0x11445e685a58a86 0x11462a886d1084a 0x125417185671461 0x159e3688cdd081e) (w 0x1144245841d0a86 0x3740dd802119e2 0xc64195855109fe 0x107609780530e3a))) (q (q (w 0xa2c19482cd04dd 0x163c20286790be2 0x16b42d0870519a2 0x1c3c2b985670c6a) (w 0x28d432f83af0752 0x12b42a8832b083a 0x14c368812f01ba 0xb3638e831909fe)) (q (w 0xef415f83891159 0x1e1c3cd80411192 0x3740dd8021101a 0x8041e3404192aa) (w 0x173c54d8d8d137e 0x24fc2f989870a1e 0x1c140208acb0dba 0x19ac36086190c3e))))) (q (q (q (q (w 0x13fc18d812f1302 0x15dc38784c31092 0xc6453183af0da2 0x15dc38783170e3a) (w 0x10638e83190da2 0x44c00f8dcd1159 0x2e240a081871472 0x1cec3b485a9077a)) (q (w 0x17cc2fc89870f36 0x369c5588b3f0f86 0x844c085510a86 0x13fc09780dd0376) (w 0x7e020896f12aa 0x95a18bc2e30c49 0x2fda056c0b3015a 0x179c38783f90abe))) (q (q (w 0x2ac459f85f30cca 0x1b0c00f85510a86 0xc64166804112de 0x4bc06e871d09fe) (w 0x19f200fc0530da2 0x137c0998525083e 0x1d8436e40419412 0x19f405c85f3009e)) (q (w 0x157404d845708c6 0x1c4c29986630b02 0x25a2029c6cf0e22 0x12b40298133852e) (w 0x4e40e980dd0376 0x210438e831902f2 0x30cc088827e852f 0x26a450b8b890282)))) (q (w 0x1b7440688030e76 0x229c4b982bf0bea 0x6ec31586470c7e 0x1572166c94b01ba) (w 0xcae386852f16ea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,131952268165252),(15,77078024024897229913817113),(16,46733606772761),(17,11363649259700249575429),(20,257522057164194992526507319301),(21,7969822190145161576581),(22,8560226109437932511365),(31,462800802300985609750341996835952331399172),(32,23295425664692103128686842792507171559952929194134),(34,13208400238713586335751),(35,7969952806080905158793),(38,974901),(41,104913471210199976572886325418239212639376168045269875762183479316),(43,1188963496839159812),(44,1188989885118226436),(45,65289853400915678338359429),(46,8449491577607535337605),(48,73753035317191152720199813),(50,905319193217540233),(51,1085486270942593169),(53,4949482407922316197690666588078232),(57,25942501580785586235662040977341916589098669228036),(60,3813553571473073569255707299168401),(61,127558852845773),(63,4543799554737256219150092088877152),(64,102815948365981),(68,14942214005766452543494),(75,1013413832490909868),(76,7932955736791659724953),(77,95668115996806),(79,631422266634732798821816049750),(86,70124745022638250888667270),(89,105015240040582),(91,596759038729728524001060946120),(94,103367511405016790553763859),(95,1085498367181136017),(96,130869245464505973024653331),(98,75564874330933331311632531),(101,2843671723600149019884600645850246906110451732),(105,1531272257522049043),(107,1387155418501259283),(111,131403183644839),(119,828761847775797272),(122,846776246016098332),(127,8782840485803760607149856099868694),(130,954862087519273109),(131,7822230225905956069522),(132,604186074354943536047022768328),(139,421967250557172199599835663569579493425156),(141,14124386227962115924295612256487645190),(142,10256777031044749778962),(143,1085498367180677225),(150,7748456757111532191891),(151,77078023394382286629863449),(152,347128892584240251337160180508944872407065),(153,37222724555343912945841113767019225108),(154,117658147291287),(155,963870386419851410),(171,65289927187904619238072468),(180,72845197051661986773057670),(184,63475505413779753958277267),(185,77077913407559608766275680),(187,9408668240540568117401),(196,1085495067303846033),(197,74355727132375418844422291),(199,76776014016513390043177019),(201,139653883371646),(206,73751411801025943633543212),(207,129660762420795607546544150),(208,7969822189595405746312),(211,72845197051657038970732678),(233,123156108116120),(235,9076870067985174937766),(238,124825391170226766032961571),(245,126459139874987),(253,247607956756579826726766428164),(257,131953543454873),(258,8671001134076987064454),(266,6936804533563640979589),(267,59488125444868289422899942028556886086),(268,73752924434039987816833157),(273,163424407381511107640194809860),(274,1324114368627269666),(281,1044962120432017571),(282,77077544224957612397109392),(283,1035927981531652258),(286,2843673076587243053784587825646120805702303769),(288,77078097640791172657332390),(289,4665404873419609486237181673963545),(291,860289795624386721),(293,26296534919090384597655577),(303,94905362591999278646140963),(305,2150098839976533167854894152990724),(319,484579206354595946115805658833258627186697),(324,1144042962843959422),(326,107598235323386771469148165),(328,6789122479188067024985),(329,56826376503412194704334981),(331,190835670270127839725988122491570053370354695615520793),(332,9408924968811555791008),(334,282135949935303346564557754626083190710413939441868820),(337,886400735498763035597200678959),(344,1148555360443162791),(346,596758434192910123408943349933),(354,32644834507274264206811172),(358,22016511355515360047709865810882418685345014194201),(378,1148550411902910665),(383,132506520928420),(391,846777897163456660),(392,21344340522237092422849295925469253771396302818384534919233540),(393,8264979114614571147327),(395,127005875413142),(396,2056318),(398,124824837894019089818902553),(399,1396149973036613654),(403,15906586724),(405,631422266081321485906163925148),(408,855785096552431766),(412,619044376439724661944037318790),(420,1067476271620522080),(422,9408947495606859604187),(428,74357424422005577017344150),(451,99517413433497),(458,4543789618572144214221637867184153),(459,9372031487261877567614),(460,102266795630643),(461,123155771826204),(463,119686534117683002794442758),(466,1107988325019869359),(475,11437373172956055117849),(476,1076465326785740958),(477,594275903103329597499917115417),(479,309054435489316316998789229652241035658715513474826244),(482,13208400242012188368963),(483,887298196832829572),(484,109412279795844),(485,950348591616016516),(486,1022406185653944452),(493,207996898847158477818741964804),(494,4353918045686252249124),(498,9002970490153102155909),(503,1026937276964864197),(504,8892362091551958597832),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(510,31133566520765790011596820),(511,3763460089245669244944),(512,812187196472522363137763606536),(514,14362935495),(515,15436677319),(516,15436792007),(518,55011880559455582061559833),(519,75566940623005555088785586),(520,206723823353944),(522,609139343898264952382745247880),(523,4381456082568430915963916080717860),(528,1078513057077475781941348331924159774081586794851411458274337805770772),(530,77078245457960682199842950),(539,15053020595190753755202),(540,132506520928437),(541,923326993851793540),(544,9372044971119771590782),(545,15033425984),(546,470474041341877438549148770348),(547,1058434982672908420),(549,128657491853447),(553,15495751454661412421644),(556,1085498367650930864),(567,846786653983331405525146026057),(568,9371513495778421612597),(569,26297272802366881110859801),(570,6789122479188067000343),(573,812120101421584147896101642248),(574,1513262256791060496),(577,631424986791613926177326457014),(582,1080987069898653896),(583,1008921229187940496),(584,1080978823225868432),(597,981902380739747986),(599,107598235323379625314517013),(603,77078245457960684347678902),(619,999917878962077846),(622,140203505017022),(625,12544222867120810532893),(628,77078245471480279994130614),(630,84628386433217747979804692),(636,11400524734550818103316),(638,102762421292397422382063641),(644,9076852050287862145237),(662,15237560095721782919194),(664,1108005919353659590),(665,140204243116222),(666,5172633491795609885047161745293408),(668,74357940935343790536409266),(689,2576128492272046993798200480104454),(693,2096542207670886640602117310564065585510080379310240219140),(694,12913288357932669026334),(695,12913288357382577635358),(696,26599504347342530951946260),(705,1008928926708973726),(706,1144037465621479582),(707,1144036915530088606),(719,619044377583409274917980520580),(722,128657961615495),(729,1053968771944571042),(737,8707709976289488380037),(744,1062977070777794724),(747,846777897163366533),(753,123157382438964),(755,1148547113166889158),(757,1071984270166769830),(759,1071983719337238694),(777,13134581738870691110980),(778,9076640358562769715344),(781,1067479570826682530),(784,77077876437491573702713518),(786,1040432131384688790),(787,75868766168444007664091299),(795,9408924974308643963053),(801,8892375604549595300013),(804,137454322884781),(806,1031448022275858493),(809,75566940623008303867723954),(811,1648386740300103726),(820,77078097838972648086167718),(822,1144045712696983726),(832,12544321954009999646793),(833,534854480019712089810678464660),(839,2474746155116704740840080767598614),(845,1112518866104737967),(876,968376734759198867),(890,463926292661215268),(891,1062975420436734116),(893,17046683745),(900,77078282238853341443973270),(906,140203706269886),(907,4381515513062185260660959420293265),(912,74356870862036485904154771),(913,103915995889692),(914,14499438098204019703812),(915,14647012050793696116740),(916,9408740302525538148403),(917,129659803073003585993244677),(918,15089733908562725355524),(920,31435797948646748888268820),(921,3449141),(922,887309743919513732),(923,3514653),(924,237708971168674583382570696710),(925,3547417),(926,9408965510004764901448),(927,23576710020813959689478148),(929,3252489),(931,257522661737771761182796259363),(932,2150158270771006118235229424582662),(934,14794640053176776130566),(935,15532708014095745040434),(936,5071199159345376423079853451092102),(937,3481929),(939,1085478023263002777),(942,3449113),(943,3514649),(947,9224218816401341014189),(948,3547421),(949,6896623451315922887678104137539604),(950,3514697),(951,3514711),(952,3547437),(953,881506399244266231986502672420),(954,1835135),(956,9002857885867424587923),(957,14499618272979467206722),(959,2531609),(960,228706338275416),(963,13909241395077481668628),(965,2287666511357753344020),(967,3383611),(969,3547451),(973,3547457),(974,2393557092557860895820887300947988),(975,3837377677628094578708),(976,89070240825423),(979,74355837817345109728108678),(980,900808995714924616),(982,774708206148550700),(983,262469585527588075253608267780),(984,1053962173263822902),(985,1144003375592931454),(986,217897094246439658364829114390),(989,35667148997762392720318484),(990,3449173),(992,3514709),(994,3383639),(996,1053967671761666148),(998,729668911339962396),(1003,3514721),(1004,963859390498111574),(1006,139653614968958),(1007,3449189),(1008,31133566493743092534419492),(1011,3383655),(1013,810737003167514676),(1017,1085495068914647213),(1018,13540261456164526620678),(1019,89070240825408),(1020,15237560108916392214578),(1021,819744202422255670),(1022,729666712316706840),(1023,1008895386771816544),(1026,3449209),(1027,126456052408487),(1031,954852191243370580),(1032,468422195706830873),(1033,1013405584475758726),(1034,1053962173800874068),(1038,1396149973036736534),(1040,1535760461839237140),(1043,837765198806908986),(1046,959369535638675603),(1048,7674638256168252833925),(1050,137455329714364),(1070,75566940582470409327886514),(1086,123158725328985),(1089,1053962173263609884),(1102,123159664853081),(1104,968378386040152217),(1115,65893984296366659362726035),(1118,11363577191111498047517),(1128,1148518522240049296),(1130,9076847527444163739798),(1139,837758600931737658),(1141,1053962173263740972),(1150,57430765657770061112524858),(1153,72846304040972138493558980),(1161,1148547663124029610),(1163,554626153516774707917492453380),(1165,837764099160416317),(1167,74659729681894429093560452),(1169,13135149190774271000612),(1170,106179065807071620372715647736749119029252),(1171,11363464594523139842073),(1173,108203214751036998446268454),(1175,15906676954),(1177,1387141674270367764),(1186,1950162546057429028),(1188,954875284611965065),(1190,1103508916728832183),(1195,15369789665),(1197,74355727132375418508853392),(1219,131956832239721),(1220,123159665344601),(1221,11363577188362316300313),(1222,123159665246297),(1223,8892371076209278582920),(1224,900819442350571592),(1226,25234210844),(1227,2150158270771006118228631549427716),(1228,105015844192401),(1229,1085498367919579309),(1230,1085498367919104105),(1231,8523427186984063516806),(1232,1148522920890466438),(1233,3416373),(1234,3088693),(1235,1085498367651094673),(1236,3416405),(1237,13422567496),(1238,3481957),(1239,77076068507949713904205980),(1240,1035945572240908312),(1242,1053968771944571045),(1243,8892393618946494070929),(1244,3383607),(1245,1148522920622030982),(1246,3088695),(1248,8892375579807764914321),(1249,128657491853376),(1250,11363649245956354228269),(1251,132503030710406),(1252,963886881912332360),(1253,7895936133009253769302),(1255,7969961814379738636420),(1256,3547445),(1257,1950091627557437460),(1258,75566940623001157109457074),(1259,9076798002144061595798),(1260,3088743),(1261,1108016365720871078),(1262,128106527227976),(1263,959370087072440467),(1264,968391031162069145),(1265,140204109037756),(1266,9076761955752708694168),(1267,217896187293811511616619069460),(1268,122606016749714),(1269,1031434827734499481),(1270,64382716314358482300223624),(1271,1531277205324726292),(1272,7859114700806403817619),(1273,1603338098971279396),(1275,4353900024141051502612),(1276,13909241395078958186516),(1277,4320650957624447180485462869581960),(1279,11878793260),(1280,4353900029088719470612),(1281,4353900024140917145620),(1282,9002857885867424555155),(1283,7859128224799693914259),(1285,12544177830023884120084),(1286,1531271707766587412),(1287,574473094970082794893887996036),(1288,1126034063435989165),(1289,1098981675520925859),(1290,574473093789347045242760659076),(1291,3416421),(1292,132506722279612),(1293,828757450333233285),(1294,1396149973036736550),(1295,11400556267445663858724),(1296,631424986791640940076630130822),(1297,574469467638996418572978274436),(1298,1387138925356941332),(1299,1697886199932551188),(1300,1107986675685154966),(1301,13135108657825653981220),(1302,56826413432934086005203094),(1303,8523368657784919367830),(1304,1053962173263806516),(1305,96716463916148333144834080),(1306,140203907670206),(1307,1008910231990435898),(1309,101167217918125),(1310,8523427186984063484040),(1311,9408668240540568117398),(1312,954862637342203988),(1313,132506722107565),(1314,8560329682330737361029),(1315,8560320675683251806344),(1316,1085493416627118216),(1317,8892375579808369000584),(1318,30528623955077411402825733),(1319,332154474455812797205619935741225945235608),(1320,1044936280432205960),(1321,837768498280669245),(1322,16107962433),(1323,226507315019864),(1324,842274297670394006),(1325,1148520721666203798),(1326,139648446242844),(1327,75566940623001156840734867),(1328,1143949493952536631),(1329,1148555359034204350),(1330,15906676800),(1331,15905620032),(1332,15705219136),(1334,7932955736241769693334),(1336,12544182333624451244057),(1337,1148550411701584047),(1338,94905362591999278646181930),(1339,837725059920863261),(1340,126033652970117782307250201),(1341,99135754527523827993837585),(1342,103367511432038939215175702),(1343,1603340847884836900),(1344,1387144423317872676),(1345,77077913371531361301766278),(1346,7969952816526467154073),(1347,77078097884011944036024486),(1348,10469777436),(1349,1531332181040472084),(1350,1085497266528657584),(1351,1004400035360940166),(1352,140204243271902),(1354,77078097884011944036024503),(1355,73752444949314404688797829),(1356,1103509467558363319),(1357,9003074086690306465988),(1358,9003096604688644874436),(1359,1035951071812313184),(1360,1085498367852478672),(1361,1148550411903107280),(1362,1148545463832297647),(1363,9003096602489420153032),(1364,1148555359906701527),(1365,131403183644834),(1366,11363577188362316185625),(1367,3837319117087701352484),(1368,57180443811860),(1369,7932928714643804045465),(1372,73753035317191153861034117),(1373,3088665),(1374,128655344099495),(1380,1693418337990279241),(1381,206715098931273),(1382,257522057164172485525500239908),(1383,139646433230876),(1384,9003074084491283415204),(1385,17047535735),(1386,1531332181107580948),(1387,116554675683356),(1388,12544240882069075992596),(1389,2743242137649885606854581325556615383649689620),(1390,126034354072509317433073700),(1391,139653614125158),(1392,102762421346442267177951261),(1393,7969961829224420925593),(1394,13134568225872584286281),(1395,1531272257656758340),(1396,881516070650823149021779632196),(1397,17047142519),(1398,968375087236694163),(1399,9003096605238333579428),(1400,1582191373794443236556237485244420),(1401,1040435979876753586),(1402,170981977817176),(1403,14227873876),(1404,837755296960454709),(1405,31435797948630255207292957),(1406,108203214782563847118823494),(1408,13208332683068834390054),(1409,11437373172956055093273),(1410,15384980920974245797908),(1411,15384980920973775896596),(1412,134156593356973),(1413,72846340902935088990855344),(1414,1531291499177353236),(1415,10330559516384881221640),(1416,1387141124380139545),(1418,1387144423317872660),(1419,217895582757101217208311382024),(1420,9002984003701568995476),(1421,26599504347342530817703956),(1422,77078245471474781429055651),(1423,9408924972660920434886),(1424,8892393620597372297381),(1425,8855464076712751603817),(1426,64382716314359581811826824),(1427,9408942992007232037030),(1428,1085478023464272017),(1429,250090185208498724755682533401),(1430,4949462597254910172753583712272480),(1431,1148548761762881719),(1432,75566866754954021060403378),(1433,767589927709886194533274206263),(1434,65289041744179733653012613),(1436,103367511405016791560798230),(1438,1148555360376570078),(1439,131957100593356),(1440,3088727),(1441,65289927187904618030112904),(1442,1013431975439179921),(1443,1040435979809628338),(1444,57732997112673168046350472),(1445,130307833241818),(1446,1044953874564718790),(1447,1085498365838729361),(1448,55617339931263982684496008),(1449,69823841719803698333499526),(1450,9076798002144061104275),(1451,74357461315493724436447433),(1452,26599504347342530817703965),(1453,1693418337990385752),(1454,9408924972109150945425),(1455,14362787959),(1457,123159664336981),(1458,123158724812885),(1459,8892371075659052818568),(1460,128108473974828),(1462,228705331486793),(1463,1693418337856061513),(1464,8892375604548789969060),(1465,6789122479188201341061),(1467,1148550411902738615),(1468,130307833151532),(1469,8670825501939333521581),(1471,1071986469458567338),(1472,7969898764533436194964),(1473,1008892082800304153),(1474,8191327264457341984921),(1475,855784546460819582),(1476,84628054382822719511273494),(1477,7932955736791659724959),(1478,117657945448533),(1481,729669461565677620),(1482,8449410519962276364451),(1483,10330856773201271357448),(1484,828759099600601193),(1486,8781695141208057897161),(1487,108203214782563847118823462),(1488,36875853429415544432795684),(1489,2190757759251544668352068463411268),(1490,1080949676838232089),(1491,9076653868811559428119),(1492,9076870068535266394151),(1493,1531273906991308820),(1495,1085497266528452713),(1496,11363577191111498047513),(1497,103915996053532),(1498,130302597693468),(1499,1540282755446382614),(1500,15906586797),(1501,15906586688),(1502,11437512782895235981337),(1503,604187585659792006923167236228),(1504,1148555358832672951),(1505,186922882998339),(1506,99517815881782),(1507,9076761955202818662552),(1508,1531273906991308868),(1509,15435874401),(1510,1148553161084854494),(1511,59489889687644719326815724927050891286),(1512,12544182333623511719955),(1513,8523404677778193956936),(1515,1531271707766235156),(1516,8523368657784315240595),(1517,28412966877252667945926681),(1518,72845197047157287634059398),(1519,9408965512754416304303),(1520,9076622342513851834518),(1522,819743653069250706),(1523,1062977070777868452),(1524,84628386437707053687554068),(1526,1022571721747150195846537592854),(1527,12581062297227146592281),(1528,15504023725),(1529,267426484283635823773781475396),(1530,25691961333322227715874838),(1532,76775681939150651088748752),(1533,113945612425733335698653254),(1534,1026922973514604573),(1535,75566940623006105717063858),(1536,2150185509078721673959301611405318),(1537,846776246285312044),(1538,99136972084698533870510150),(1539,103367511432038939215175750),(1540,125358554259588),(1541,4706088540011644650867130872430725),(1542,140203706007647),(1543,9076626847213796245527),(1544,1878049428830044228),(1545,124825944703176459411832854),(1546,103366957998189880329822233),(1548,102265050865717),(1549,4605438757239141006403171110384577788753887270),(1550,1387141674270367780),(1551,226506308231241),(1552,8560226109437932765329),(1553,196270745256024),(1554,35667296643782474791059492),(1555,1148555360443678879),(1556,1148555360108077215),(1558,103370499912668569821438037),(1559,139653009899585),(1560,1085496718316462281),(1561,7221379650771543236786418746949652),(1562,1062977070778040516),(1564,12544240881519320178708),(1565,132506655170756),(1566,982954919004746136508650536964),(1567,881506399096678750456002289700),(1568,123157785092154),(1569,1148550411634622662),(1570,2080992),(1571,468422195707027485),(1572,4990069514885993046842529044037766),(1573,3837319117087835594788),(1574,631424986976153430005078163590),(1575,777463219196379063835288641562),(1576,77078245457955184641704070),(1577,7969817698090406273160),(1578,954846687443263509),(1579,1044936279761125521),(1580,1148550411634393254),(1581,1026937276964839561),(1582,1148553159809654974),(1583,1148553160010981566),(1584,8560194574893215678617),(1585,76775681921134051944956078),(1586,1085498367650930889),(1587,17614096554153966500398673845125488646),(1588,9408965512754818957487),(1589,8892393620596902461585),(1590,123707540848668),(1591,1067478470241067140),(1593,129207650386076),(1594,1144013822228578430),(1595,8560320675682781823109),(1596,125357748199527),(1597,8560118009301302313093),(1598,1044936280230731909),(1599,1044936280432230533),(1600,1148519072331612335),(1602,604183655912936430039030988932),(1603,950359038251647110),(1604,7859263336088861835398),(1605,77078245480485829914345686),(1606,56825417187140972093513861),(1608,1148553160883134647),(1609,9076626847213796245663),(1610,29319661241962540181110813),(1611,999917328065290387),(1612,1108016365787996323),(1613,102762421346442267177754649),(1614,999917878962077875),(1615,8191322751510859112615),(1616,1126034063033671868),(1617,1062978720045375689),(1618,9003074083391570256068),(1619,127008962560183),(1620,1112518865903722660),(1622,534854781291855223645763944593),(1624,4381530368342877960579801465110664),(1625,9002839869819446263941),(1626,1098977826827346053),(1627,132506520920245),(1628,75564874330933331513024666),(1629,1126034063436374204),(1630,17046446144),(1631,8080529691580627828893),(1632,9003096604688644874404),(1634,1148553160145223870),(1635,1053962173263970376),(1637,9408924974310053511344),(1638,9408924972110828871878),(1639,1099010812780191828),(1640,9408924974859943682249),(1641,9408965510005369086167),(1642,8560320691627646886052),(1643,1053968771273293926),(1644,1053968221517553861),(1645,1053965472738410592),(1646,1053962173935091798),(1648,855786745484255386),(1649,7010591510956984156304),(1651,1148520721598955670),(1652,131956697792617),(1653,15705219168),(1654,631424986791640940076495782022),(1655,140195182403647),(1656,15436791927),(1657,129207985799332),(1659,126458870415425),(1660,1148547113099509926),(1661,619044377030187124733630783666),(1662,6789181033131055235208),(1664,954865381221572661),(1665,8892402629997261103249),(1666,1085498367919587473),(1668,72846303856306408943321222),(1669,134156257812653),(1670,783714856385847430),(1671,534855083523274098506038673542),(1672,1053962173263577112),(1673,140203706245335),(1674,1040435979809398934),(1675,815240603264786496),(1676,73753035317191151377883269),(1678,6346382558636177530924),(1679,837768491099987997),(1680,1085493419445919908),(1681,12618104422856315822087),(1682,7379400247656378327068),(1683,1053965471798501472),(1684,1067476270680612960),(1685,9224471038321774272608),(1686,6789185531782209126533),(1687,6789108968389319229585),(1688,130302597234716),(1689,73751264213560904868110469),(1690,963869837133758550),(1691,954862637879017556),(1692,1031425481885761684),(1693,99516876472384),(1694,1008905833407463520),(1695,6789226074625692434568),(1696,55617339989812977199136901),(1697,7896017197248293642301),(1698,810733699196231739),(1699,1098981675319369792),(1700,1044961022799544484),(1701,9076816014892967878819),(1702,269896318663066720822047588356),(1703,99516876472364),(1704,72846230213461798211363014),(1706,72846340893919642727358600),(1707,103916398608428),(1708,9224444023324234522794),(1709,609135718301478805002182140038),(1710,12618036868861838139465),(1711,846815067318801235305653002262),(1712,81920596303957),(1713,11363577191111229612061),(1714,11363649245956354187284),(1715,604183655912936430039031128212),(1716,13134545706773861965860),(1717,8412616112100734443564),(1718,842274297536028696),(1719,837768497206894620),(1720,11363577188362450542621),(1721,8892398116500686864468),(1722,15704760384),(1723,619035913036677177452637946002),(1725,1855531430693191748),(1726,8707908163812029923461),(1727,128658230124741),(1728,9076856547289614213283),(1729,125909249327168),(1730,604171565474004518151358808092),(1731,9002965974457504702548),(1732,13208400242012121243718),(1733,13134581738870489555012),(1734,129208187396229),(1735,9002839869818506780819),(1736,67706782702952795746746464),(1737,257522057164172482776452735012),(1738,9371761230047717007486),(1740,12961311734124079178390182511727738884),(1741,130307161694304),(1742,9003074086690508021924),(1743,12544240882069076025364),(1744,1067481769178406976),(1745,12282405037),(1746,131953543389330),(1747,186922815889428),(1748,8892398116500149600284),(1749,132506520920228),(1750,16442490932),(1751,569519521424157798756376035400),(1752,9224484556820459643050),(1753,8338730058269066559651),(1754,9003096599188133601308),(1755,8560118013149794566307),(1756,75563619677574955384094748),(1757,11363577188362450542617),(1758,6789194543930004414609),(1759,534852968530387177594783252633),(1761,1126034063435931821),(1762,887299847174111366),(1763,72845197051650991253946502),(1765,8265100711259184210016),(1767,421969743184182849975524084990973204103172),(1768,123707138146332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480439,get4 s2480439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c40184110cf9 0x129425a855d1352 0x230a20ec4ad0926 0x6b43da83b306fe) (w 0x198c20e80410216 0x8409c86cf0e1e 0x1c7418c84ff01ba 0x5e419588db153e)) (q (w 0x1c1414b8133095a 0x2a7c4ba88db059a 0xef415e871f14aa 0x13fc06e81bb0042) (w 0x1c74097801f0632 0x18fc56a85d08083 0x25cc10889770267 0x36ec2f985f51186))) (q (q (w 0x2a7c4ba88db0dba 0x268c4d488050e3e 0x37402087970f32 0xa5e097801f09fe) (w 0x15745588457175d 0x12b4029853312d2 0x17cc63540539082 0x1b0456586dd1272)) (q (w 0x26a46d3829c859b 0x26ec47882cd1006 0x3740dd80530752 0xc640bc813903a6) (w 0x1b4418d871d025e 0x1b04420894b057a 0x9fc0ca817e80a7 0x50453f8c3304fa)))) (q (q (q (w 0x1da44d48a171712 0x1b7440688030e76 0x229c4b982bf0bea 0x14c31586470c7e) (w 0x1c7c4a589750d82 0x3740dd8021077a 0x2c144614053825e 0x17d44b981330422)) (q (w 0x25d436086dd0be6 0x1e6438f89a9100a 0x4bc06e80530f2e 0x197c195870e80a7) (w 0x10451a86cd02ff 0x1c7418c8179095a 0xef415e801f14aa 0x106010812f0376))) (q (q (w 0x1b44029817f1469 0x12b41de82bd0082 0xc640dd81790042 0x7c27f8a550e3a) (w 0x11641a44041825e 0x17cc68989c70cee 0x1b1408a86dd12d2 0xa5c46d865f1852)) (q (w 0x201452a871d0632 0x1d745c4871f1082 0x13fc09780410f32 0xc5c461417f803e) (w 0x28d41d488f11762 0x2e24085817f00a6 0x1e6438f89a30eba 0x13fc52a80410f2e))))) (q (q (q (q (w 0x2a3200fc12f003e 0x2c842e840418912 0x157431f845d08ae 0x4be1ca88c280a7) (w 0x236a0bfc24312d9 0x276436e412f825e 0x1a5c3488b56832b 0x154c2a287c883a7)) (q (w 0x1ad400f42439116 0x1a5c348835884fb 0x1b7407f880c84ff 0x1ac436088c50bea) (w 0x237207fc4ff118e 0x1dfc5d842978d62 0x1ac412188f31712 0x2f3427f82970752))) (q (q (w 0x9fc08586910e26 0x90e2bb869319a6 0x103436e8abb1711 0x13fc46f809f0bea) (w 0x84070878b009a 0x4f40fc803e813f 0x26a41e2898b155a 0x200c3f389d10e76)) (q (w 0x17d436e8801101a 0x4f6070804d09fe 0x1d7c5c485551b71 0x4f447a8bb10f0a) (w 0x1e2c121809f0752 0x26c04e80ff01c2 0x198c0d6810b0092 0x2aa4389827f0caa)))) (q (q (q (w 0x1c742c4857719a6 0x7c34986910042 0x27e27f827d0986 0x3fe04f827d0bc5) (w 0x4f604d89a118d1 0x13fc4ba85f50f75 0x7c358897301c2 0x3fc026871f013e)) (q (w 0x180c5d48a1c8487 0x1a546dd877d1372 0x2e7449c429d8d22 0x200c36e85f30bf6) (w 0xea46208bb11346 0x197c51a829d11b6 0x1c7c35889730486 0x13fc04f80ff009a))) (q (q (w 0x27e00f86950042 0x262c34684fd0e51 0x203440189d11352 0x13427f8ce90dba) (w 0x74c4c387ba81ff 0x1a4c2bb8a6301fe 0x1ac44be80e1009a 0x7c13e84ff1192)) (q (w 0x27c38f8977013e 0x25ac23988dc813f 0x13245d385de81ff 0x1a4434c87c50fce) (w 0x1c4c388855f0caa 0x23020e9c6930d22 0x2ca44d042438d6a 0xb7410e88b91166)))))) (q (q (q (q (q (w 0x1f14581831f182a 0x17d436e88011372 0x9f608a882309fe 0x22cc36e811f1341) (w 0x2f6c3e282dd1002 0x197c548855f0992 0x454098827d118e 0x1ad441183451162)) (q (w 0x13fc34880210272 0x36b4121849516be 0x9f635a88c88263 0xa7604f801f0262) (w 0x1c7c01086b5025d 0x25b45938936825f 0x25bc10e85f50bf6 0x26e44018a1d0dba))) (q (q (w 0x1ac43be89a301fe 0x13fc01088d91b76 0x27c097829d16be 0x87459440ff803e) (w 0x1b7440087e70bbe 0xff42fa859d11a6 0x31342af865511be 0x1a443898711146a)) (q (w 0xd1407084ff0d26 0x209414b813905ee 0x8414e80ff08e6 0x27c5af801f025e) (w 0xeac1d681a6859b 0x30e41cc872903de 0x27444d4898b155a 0xd14070880d1006)))) (q (q (q (w 0x209414b813905ee 0x4bc14e80ff08e6 0xb34010801f013e 0x30a45528cec859b) (w 0x17d42fd817f11a6 0x1a5416686dd0be6 0xa5c17b84ff0d26 0xa7407f8473104a)) (q (w 0x2d7c00f812f0042 0x4bc14e83bb013e 0x3fe04f801f0042 0x4be04f8243003d) (w 0x27da0bfcdad003d 0x1b0c27f817f0bea 0x1ad46e84297825e 0x7c14b829d81ba))) (q (q (w 0xb3635a88c6852f 0x30e41fc8ccd1171 0x200c3e289a9180e 0x109408f86dd1002) (w 0x1b0c34a86b51046 0x1a4c32f870f0abe 0x1f14616411f8d22 0xa7408f4317999a)) (q (w 0x13fc00f8297059a 0x47e0bf812f01fe 0x7c08f86b51185 0x47e00f827d0e3e) (w 0xfc1d48b970a69 0x2ab45d881f911de 0x274439d89a91316 0x13fc38e880d1006))))) (q (q (q (q (w 0x109404e891d01c2 0x25a441e869301fe 0x1ac44b5811f0e3e 0x2fa01fc09f003e) (w 0x17ec4b689370cbe 0x25ac01f86dd0bea 0x7c34984250d62 0x25a441e80ff09fe)) (q (w 0x47c026871f013e 0x1f2201fc09f12de 0x317c388865b0aa2 0x7c34986b10d22) (w 0x17cc610893a817f 0x283436e8acb079e 0x1e144d187c11006 0x2fc1d488f31762))) (q (q (w 0x1ac442184250916 0x7c34985d90812 0x13407f84ff013e 0x4be01f811f01c2) (w 0xc9c40184110ce9 0x1c3c5d885731346 0x26ec32f88f30916 0x2fc421897b0752)) (q (w 0x1a4c348812f0d62 0x13407f84ff003e 0x1ac44b940bf823e 0x2fe38f801f017e) (w 0x2ec4097ca7718d9 0x20340e989d10752 0x17d42ce86dd1002 0x125402680ff09fe)))) (q (q (q (w 0x7c08f80bf007e 0x6ec2aa888c82ff 0x1c7c07f8a35047a 0x5fe0bf811f007e) (w 0x2fc0bf83a9025d 0x2e82097c0ff023e 0x1b742db85b9161a 0x268c3e08803141a)) (q (w 0x4bc0bfcbb10f0a 0x47c02680e109fe 0x4be05f803f092a 0x27441d48bb11881) (w 0x1b74400880d03a6 0x3fc27f85f50b3a 0x2fc01f8495009a 0x8f6097801f023e))) (q (q (w 0x2cac3be83171271 0xea42af8c411762 0x25d432f8a350e1e 0x1a5405f812f047a) (w 0x13fc00f86930d22 0x47c026871f01fe 0x2ec447b40bf807e 0x20340e989d10752)) (q (w 0x17d42ce86dd1002 0x1ac44be849509fe 0x47c026803f017e 0x2e92097c01f01fe) (w 0x42c09a879d19c2 0x157c24a81390196 0xfe42f98a988197 0x1f144018c070dba))))))) (q (q (q (q (q (q (w 0x23dc5d8877d1346 0x1c442af89810196 0x1a4c34886990e26 0x38401f80bf09fe) (w 0x27c07f811f009a 0x23da04fc12f003e 0x13fc04f83a902fe 0xfc358897d092a)) (q (w 0x7c07f804d01c2 0x2fc4bb80bf023e 0xbc1e3401f8e3e 0x2f6448184330466) (w 0x1804242850f0806 0x200c4d48ad8807f 0x25e204fc5fb0dba 0x2fe38e871f0326))) (q (q (w 0x1e644c1880516b5 0x23e41448a330cb2 0x19f41bf8543057a 0x183405f86750e0a) (w 0x2bac04f8941090a 0xc642a884ff11c6 0x6ec4c28cb712fe 0x25e42aa889101ba)) (q (w 0x2fe00f871d0e3e 0x7bc118860300d5 0xf4c04f873115a6 0xcf417189410bf6) (w 0x15441cb870480d7 0x3fe381867c8197 0x18944c18ad316b5 0x1d744028b890216)))) (q (q (q (w 0x3fc15e83bd0f32 0x1ac242860d0196 0x6ec06e80bf05c6 0x32dc2aa897f1122) (w 0x4e438f8979130a 0x7c18c84ff0042 0x181c3b5406b8e3a 0x319a05fc63f12ae)) (q (w 0x61c30880a3053e 0xa2424b8b0f077a 0x150c53884bb0376 0x1f043cc8a1d159e) (w 0x1ccc4dc875f0e6e 0x2fd4088877d0f0a 0x256442580211b76 0x154407084ff125a))) (q (q (w 0x1ac465871f12f2 0x25e2065c71d003e 0x1c7438f80ff8aaa 0x2fa097c01f023f) (w 0x36ac1f881ef17de 0x2fe2a880e1095a 0x4d64b884211415 0x1b742fa8983007e)) (q (w 0x1d7c3e087991006 0x2ab43c287331346 0x183452188af03ea 0x25fc04f8941090a) (w 0x21344ac8021017e 0x1c7c4bc80e109fe 0x261403588cb009a 0x22440dd80cb11c6))))) (q (q (q (q (w 0xfe00f871d025e 0x1b7410e82bd1731 0x200c0278a1d077a 0x268c58b89b90f32) (w 0x36ec16a877d0e66 0x8409c88e3068a 0x232c070804d09fe 0x7c38e803f0d6a)) (q (w 0x1b7453c880280d7 0x13427f85fb07a6 0x260c4a68134817f 0x1e6440186dd0bea) (w 0x1ccc4d1875f0f82 0x22bc0fa8aad0f0a 0x2564035860d1486 0x22440dd80e109fe))) (q (q (w 0x2504242802101fe 0x25e4358897f017e 0x1ad4465804d0e3e 0x261438e801f007e) (w 0x136200fc71d003e 0x22b201fc4a50afa 0x1ae5dc8b790c6a 0x2c0a05fc57704fd)) (q (w 0x2fa065c6dd137a 0x42c08a888719a6 0x155438f8d2a817f 0xc6400f83670d6a) (w 0xdd451840ff8e3a 0x1524382806b0c6a 0x230a097c3670ab6 0x4d62aa88a706ea)))) (q (q (q (w 0xc642aa812f12ed 0x9a432d8628825f 0x191c2ad854919b6 0x4bc34a855512ee) (w 0x7c07f871f026a 0x223a097c71d0632 0x1ac1bc81359b6a 0xd9c382854306ce)) (q (w 0x4bc38e8319003e 0xde4453417f8d6a 0x64e00f871f1112 0xd9c0c98a1114a9) (w 0x4bc38e8319003e 0x21ca0bfc17f0d6a 0x224a0c9c37906ea 0x279a0e9c1931a3a))) (q (q (w 0x223c6e880bf01c2 0x1c142a18bb8817f 0x232424181308467 0x4bc0e982330aa2) (w 0x7c1b3871d0632 0xddc05f88748263 0xd9c01082330262 0x74c38e831909fe)) (q (w 0x2fe00f812f02fe 0x287451280231b31 0x222c40e82d501c2 0x21ec440887510e6) (w 0x23241bb888e8263 0xe6c1bb85e28467 0x2fc00f812f02fe 0x4d635a8134817f)))))) (q (q (q (q (q (w 0xedc50e82211b71 0x274409a88730262 0x1934400880d1372 0x71c5c1899510ea) (w 0x4bc05f81bb0386 0xc6400f83670042 0x368c43840218e3a 0x32446a8188817f)) (q (w 0x6ac4f4809b116e 0xd8436887130a76 0x8cc3b382eb0752 0xea45c3812f03a6) (w 0x84175801f06ce 0x860bf871d0632 0x1c7c47883691185 0x3fc010801f0aaa))) (q (q (w 0x3fe6d188968193 0x7c47b836d111d 0xc641b386b51422 0x84064891b0e3a) (w 0x347c6b7412f803e 0x7c01080c9025e 0x2612064c11f0043 0x22bc37683671422)) (q (w 0x32444886b506f2 0x32638e8021003e 0x23e418c86b5031d 0x1c74010801f0192) (w 0x47e0fc8c3c8193 0x7c465871f08e1 0x7e064871d0042 0x132c26685290ad9)))) (q (q (q (w 0x3260ed81fa8043 0x942097c1f51839 0x8ec57641318402 0x5fe1188c58826b) (w 0x183410683e316e1 0x23c16482928313 0x70e1778720831f 0x312119c3df081d)) (q (w 0x18ec6ce40c585e6 0x2bcc35585ec847b 0x151c5dc427d8462 0x2f34284427f9a16) (w 0x2c0a14bc5770d9e 0x132a14ec2dd0726 0x195a179c3c10786 0x101218bc46d0fea))) (q (q (w 0x5fc4dd8aed1652 0xc7e1748b470462 0x13bc36081951601 0xfec2fc85e0832b) (w 0x744622432b8d86 0xe563038d5486b3 0x2ffa1cbc5c50d5d 0xcf465943998dde)) (q (w 0xede35d839b85c6 0x5621ddc22f0cd1 0xbc60543c19962 0xb1c158824e8787) (w 0x1b7456e88028563 0xf1602684f50bf6 0xfc636886031529 0x33f21fec6090c85))))) (q (q (q (q (w 0x13bc36e440d8452 0x10460788d3a881f 0x243a20ec609121d 0x1534484441f9432) (w 0x107e20e841e8843 0x1c12228c6cd150d 0x116653f862b0632 0x2434231c60308a1)) (q (w 0x311222cc70708b2 0x1e0c4d684590a9a 0x78c44c837b0606 0x1fdc43c81df03fa) (w 0x33c0f780ed01ee 0x107c485890f006e 0x110a22cc411116a 0xc6450844438a9a))) (q (q (w 0x2432221c443121e 0x11c62f985f508a2 0x86c00a85590205 0x107c01b84590886) (w 0x266a081c6b30822 0x17d4486890f0cbe 0x1c6c28289110dba 0xa3c485854d1212)) (q (w 0x3b442c804d041a 0x7bc18189a31006 0x22d4067810306ce 0x2a6c534428f8822) (w 0x243c1f1841f8c7e 0x243425f8c3a8887 0x141c36e85f9121e 0xa3c10d844311fe)))) (q (q (q (w 0x3b442c86b3009a 0x268c40180370fee 0x104445a81ef0606 0x86e067810306ce) (w 0x243a147c50716dd 0x352a221c6dd08e2 0x13ac483849f0d9e 0x1341c78c450886)) (q (w 0x244222cc589116a 0x216438d85050886 0x268c401845901ee 0x33c0f784210606) (w 0x77c0818367009a 0x80448581e303fa 0x3de20888b50436 0x9ba081c5050db9))) (q (q (w 0x21e20efc35b0566 0x38406d89050ab2 0x86e3ba831883c7 0x1b441998b291375) (w 0x7d41b782fa8823 0x1b44120442185ae 0x110e13981ec8483 0xf0222cc4890cf5)) (q (w 0x287c180402f805e 0x2fb467784cc8783 0xc7608a87c5063a 0x11c63be87c5180d) (w 0x2bc047848918c5 0x1c4c0d58360815f 0x35d209ec9a1027a 0x3682239c8790c6a)))))))) (q (q (q (q (q (q (q (w 0x71409f44838c7a 0x18ec4e141c580aa 0x120c44c44bf8c9e 0x13261ba8d648907) (w 0x2f9227ec6ef17bd 0x1a0a0a1c1430186 0x2efa284c2e901e2 0x472103c00d040e)) (q (w 0x47619283210332 0x3214260800b005d 0x5840b18924805f 0x666370835314ea) (w 0x136e253812509b5 0x562294c60b1af9 0x4ac4f08a2913f6 0x1a428683410dae))) (q (q (w 0x14d62d38ad08a67 0x1516034860504a9 0x1b042fc83fb0639 0x15062a08a4e863b) (w 0x154e3198641001d 0x260a2b3c71d1305 0x1c744b6893d0532 0x23422b6c4e709f6)) (q (w 0xd0409182ef1a5e 0x8a46de88d08b43 0x24322dbc34105da 0x1c7448645678ace) (w 0x171631a89808b73 0x176e5e5854d12e9 0x19e22f1c0eb16a1 0x335c31a865b138e)))) (q (q (q (w 0x1094245808d0a86 0x211437389810aa2 0x10962b38bcb12ea 0x1c42187c101061d) (w 0x1ba466b45678d9e 0x1a7466246178dd6 0x4440da813a8c33 0x121428a8d508223)) (q (w 0xffc3e88020836b 0x328466b40218e9a 0xffe2a885430c2e 0x281a30bc1ab0b05) (w 0x163c665462385d2 0x77c13787150552 0x16a432d82070c52 0x335c1c487031302))) (q (q (w 0xc642a8854307fe 0xbdc16685b91306 0xffe5e589750a9a 0xf4c49e848505e9) (w 0x16e640189a90966 0x17ec55184851279 0x335c2dc86dd0be6 0x25b427384950a86)) (q (w 0xc644c084e90aa2 0xffc4bd871d1306 0x2f2c4ba854d12c6 0x109446f82cd0d8a) (w 0xc621ffc2f7121a 0x15344b144258e3a 0x16e62d4843889d3 0xb340bc8db51301))))) (q (q (q (q (w 0x18ce1ff837f05ee 0x155c66b85c50e09 0xdfc17b82cd0a8e 0x28122e2c3ff0dda) (w 0x335c30e8d770686 0x18cc41a87050a86 0xdfc17b82cd05ca 0x7c43583ff0dda)) (q (w 0x33dc48685c512c6 0xea445042cd921a 0x32fc450861687ff 0x1b441c28ce10e26) (w 0x17161d486f305d6 0x31da098c2290261 0x1a4409e461780be 0x2d0a30ec6f30d32))) (q (q (w 0x7c48646338a26 0x18ee2ed896310d6 0x25b4320c6631551 0x21142b684e71026) (w 0x15b631d8bcb12ea 0x1204321c54319ad 0x267432d82cb0cfa 0x1342b686dd0be6)) (q (w 0x191c2a68963118e 0xb345e589750dce 0x2c544d188030c9b 0x22342a6896301ca) (w 0x22ac16688c70aaa 0x1c744c18bcb12ea 0x25c382464f9302 0x18d43228642812f)))) (q (q (q (w 0x190e4c08bcb12ea 0xb345e5809712e9 0x109447a864f04ee 0x13ec27446698d62) (w 0x2f2c4ba85fb155e 0x25ec0fa836905ae 0x231c47a864f0cd2 0x2a8c66b44e9859a)) (q (w 0x1b742f985510a86 0x200c026856d090a 0x19a44bd84211346 0xb3446388f50c9e) (w 0x15344b183191306 0x2f2c4ba84e9127a 0x13a632189810e3a 0x190e5e5855512e9))) (q (q (w 0xb544b6849516b1 0x335a327c2cd118e 0x25d45bb85430aa2 0x12dc32746699796) (w 0x190c446866911be 0x260c27486ed0ada 0x231c1ba89630e3a 0x12de5e58975059a)) (q (w 0x298c2bb8b451341 0x13ec273893d12da 0x25d4376863b108a 0x12dc4c0456d9796) (w 0x3943c344b78bb6 0x26042aa864d111a 0x231c38e89830ada 0x22ac5e58975059a)))))) (q (q (q (q (q (w 0x176c4b184e9096e 0x231c321888d06ee 0x1fda166c90d059a 0x4400484b78e3a) (w 0x15b642684e98026 0x209c024804b19ce 0x2094048808b0126 0x18ee38f882a8bb7)) (q (w 0x442a686438ffe 0x18da326c0130012 0x1c1404b828b0b1e 0x196c31a8bcd0c52) (w 0x23442a886ab0b4a 0x1ecc2ed83470116 0x13a43fb801f1032 0x193440788251092))) (q (q (w 0x25e00980110012 0x22c04b869911a1 0x1fdc00f88190f66 0x1934407882509d2) (w 0x2f8400980110012 0x1243fb801f1032 0x193440788250096 0x22e00980110012)) (q (w 0x1a9c37383b50675 0x24402580490116 0x176c1a388250126 0x1ffc38f87f68093) (w 0x4c00480110092 0x124368856c8093 0x1b341a64049904a 0x13fc18e8c1e8097)))) (q (q (q (w 0x3840fa8a248117 0x442aa8642812f 0x112a1a6c0130012 0x4432185430aa2) (w 0x2d621dac0130012 0x1c42225c2d506ee 0xdfc1d9826f1b62 0x208c35a8dc30e0a)) (q (w 0x20f427384950896 0x212432d86351552 0x203c3fb871d0f66 0x24431d88410a9a) (w 0x1f34024831b0126 0x240088013069a 0xb32004c3b50dd2 0x263c16640118bfa))) (q (q (w 0x1262ec84068027 0x19b2048c5d90c1d 0x176420440938bb2 0xed62d382cc869b) (w 0x16ca203c5ad0599 0x17644da44098bb2 0x15b632f82cc89d3 0xb322d2c5d9130d)) (q (w 0x17a416645a78bda 0x16ce2f582cc8b5b 0x8da2edc5f10599 0x176440342378bb2) (w 0x17ae30082cc8bd3 0xb322f6c6d50599 0x17fc16645f18c0a 0x17fe30182cc8bfb))))) (q (q (q (q (w 0xb32300c6d30599 0x179416646038d9a 0x8c611882cc8bcb 0xb322d7c5af0599) (w 0x199416646058cb2 0x18ee33082cc8c1f 0xb32201c4030599 0x8bc166422b8456)) (q (w 0x190e51782cc845f 0xb32326cb1f0599 0x2a94166464f963a 0x179e2f382cc8cb3) (w 0xb3232fc9130599 0x30a4166466197a6 0x19a661d82cc8ccb 0xb32335ca350599))) (q (q (w 0x30c4166466d95de 0x1b365ce82cc8d97 0x2fe2369ca210599 0x17bc16646d58bb2) (w 0x75e0eb82cc8bdf 0xb3237ec99f0599 0x2a0c16646ff948a 0x1cbe67c82cc8e43)) (q (w 0xb32399ccd10599 0x345416644dd89ba 0x1d1668482cc8e6f 0xb323a5c99b0599) (w 0x17644d8474d96ba 0x1d764ed82cc8eb3 0xb323afc5d919e1 0x28f41664235846a)))) (q (q (q (w 0x1d9655382cc8ec3 0xb323b3c5d91b5d 0x329c166476b97e2 0x1dfe57982cc8eeb) (w 0xb32312c6250599 0x176430d478996a6 0x1e5e64c82cc8c37 0xb323cecb670599)) (q (w 0x5fc166407b80f6 0x9f613e82cc82ff 0xb321e1c5d90785 0xe64166445188a2) (w 0x118e23182cc8733 0xb321f8c3f10599 0x1514166431f863e 0x14d629a82cc8a8b))) (q (q (w 0xb321ddc3bb0599 0x176405747ab9886 0x7ae2ec81ea815f 0x169a025c04b0599) (w 0x122461042cd8462 0x162467545d98c1a 0x16242238cea8f6b 0x243fe801f101e)) (q (w 0x1f4638f87fe8f8f 0x1b442cf47c78f8e 0x1f4e00487fb178a 0x2422387b50fa1) (w 0x1f4606d8be88f6b 0x1b723fac22b0b65 0xdcc0cc47fb89fe 0x1ff62778ac88333))))))) (q (q (q (q (q (q (w 0x204a04dc0090135 0x2454748078012 0x206600489a09027 0x2ca411c0091375) (w 0x2421d40b38012 0xf2e00483ca8877 0x288a223c009088d 0x241e648258012)) (q (w 0xf1e00483c6879b 0x271a2cfc0090b3d 0x2410248278012 0x1cd60048734840b) (w 0x321a369c0090da5 0x2419c482b8012 0x1bf600486fc8673 0x3142390c0090e41))) (q (q (w 0x243a248338012 0x20e60048d0e8e8b 0x356a3d3c0090f4d 0x24624483d8012) (w 0x210e0048c889083 0x1e223a8c0090ea1 0x240b447898012 0x69e00481a682d3)) (q (w 0x2f72422c0091b8d 0x2405648498012 0x21360048dc4815b 0xc7a208c0090821) (w 0x24686431f8012 0x4f6004813c90d7 0x2cfa004c0090c39 0x35da30ec5570a8e)))) (q (q (q (w 0x220600a82670102 0x9ae178826b1b65 0x22363e287e7179d 0xc0223dc05508f5) (w 0x23403c430186e2 0x168464088d110d6 0x49c04d40798682 0x170c1618d2d1157)) (q (w 0x1e417687ff031e 0x151203cc5a10682 0x1dfa0c7c3410462 0xdec6b245c38682) (w 0x22c658388028eff 0x206415688230765 0x1c3c33b8d050362 0x32343ff48b78e22))) (q (q (w 0x18a436c835d04da 0x196c0e687111916 0x1944693413d827a 0x2624603435d8c7a) (w 0x336c68983f90cc2 0x1b4c15b85b30c6a 0x199438788270abe 0x25dc322856d0cd6)) (q (w 0x26b453f85f10c06 0x1df43c189390f8a 0x25e40fa842107ba 0x18ac4af804d0e3a) (w 0x34a432289768ca3 0x19864af80e51112 0x17cc2fa8603116d 0x12c44f986ca8da7))))) (q (q (q (q (w 0x1b4c36e898916ca 0x26b4401897702e6 0x7d421087831346 0x25e42ad854919b6) (w 0x23c402689090e3a 0x222410d8705070a 0x9ba462c95f01ca 0x19dc1008629058e)) (q (w 0xe1430482ff02e6 0x152466d85a90e0a 0x25cc4bb88c78ab6 0x1c744bc821b118a) (w 0x257c07288891212 0x17fc45b48c5914e 0x171446d48cd8ada 0xdd4540812f11e2))) (q (q (w 0x12c436e45c583ea 0x268c4d6880313e6 0x23342fa85c50f06 0x1ac44b981f512ee) (w 0x86c45388c50d22 0x1c744bc801f10ce 0x394444804d1212 0xacc1d944b192be)) (q (w 0x1c4431481b100f2 0x1e632d8bcd027a 0x25da09ec20b0ffd 0x15242ad8cdb00f2) (w 0x1c1434a86990d22 0x222433084b1071a 0x219c10d80cf01ca 0x242438e8979003e)))) (q (q (q (w 0x4f403f407992be 0x2042a4855b0db2 0x12542b8407f8706 0x1b444b4898911b6) (w 0x26da040c95f0d9e 0xc0c1a088d103de 0xb4c16a89d111b6 0x12546d38b1b0f86)) (q (w 0x236c1ff88f0827b 0x5a1ffc2d505ae 0x1ffc23f8b550a5e 0xf3c1098201086a) (w 0x1e143e084bb0266 0x25a428983ff05fa 0x22dc4b9865b027a 0x24e42f985f500d2))) (q (q (w 0x219c3c38acb0dba 0x1c744bc88cd003e 0x562099c04d1212 0x1c3429780c500a6) (w 0x9c45aa8125071e 0x83410087ff118e 0x242400f88670426 0x22dc331865b12be)) (q (w 0x14bc66d405392f2 0x16ac1e6845d16aa 0x14c69085290ba2 0x242400f886700d2) (w 0x183445b865b12be 0x5cc2ae405392f2 0x17741fc8531169a 0x14c4b985f50b3a)))))) (q (q (q (q (q (w 0x22dc3be86550fce 0x2d941ff860d05fa 0xbdc09984e11312 0x204466801f10ce) (w 0x1c744bc897706ce 0x86c4af804d1212 0x10c41f08cda80a7 0x17741fc8531141e)) (q (w 0x183445b86550cb6 0x1b7449c84e100d2 0x268c3f388031596 0x219c1ff82fd0efa) (w 0x25cc2ce85f5003e 0x242438e8979119a 0x229a062c95f009a 0x27440fa8b15146e))) (q (q (w 0x262436e880d1162 0x1ac44b985f5018a 0xd9c04088cd00a6 0x242438e89790436) (w 0x14e4bb895f009a 0x2224478807f114d 0x3141bb836906ea 0x25cc2fa8ab112d2)) (q (w 0x1c1434886b1119a 0x219c10d897700a6 0x242438e8979003e 0xd74453405392be) (w 0x24241bb83751112 0x15b203fc07900a6 0x25cc68981f514fe 0x25dc31f86450692)))) (q (q (q (w 0x1e0c4d68d9b114e 0x7c43383ff05fa 0x18ac4af871d12f2 0x2064413874c8103) (w 0x17d449c866b0cca 0x7d447882c507ba 0x18fc45389730ca2 0x13438e89790c8e)) (q (w 0x262452a862b12be 0x1e4029807f0102 0x33aa029c9090436 0x180c46640798c6a) (w 0x33ac3748c2f00ff 0x1b9c03f407980f2 0x25dc03c80528103 0x159c4f0899880f3))) (q (q (w 0x1b441d98714818b 0xa3a099cc8b0b06 0x3144338b11134a 0x123c047808d0266) (w 0x18344b989390092 0x18dc32d86770c12 0x1b9c2a38ceb0aae 0x191c02688f1185e)) (q (w 0x9fc2ac88890596 0x328c05b40c58d66 0x155c6758aa30cb6 0x2de4bc863f0c12) (w 0x33ac099c65b116d 0x24e444e860d0d9e 0x29fc14786dd0c56 0x1e0c4d189ad1006))))) (q (q (q (q (w 0x25cc0fa85f50992 0x36c38e8979016e 0x314453804d10ce 0xf941368824827b) (w 0x1a7434f882d0c52 0x1a433b88b7104e 0x5ce32d860d0a32 0x26343688c4b11b5)) (q (w 0x1ffa10dc5670e22 0x13844c684db152e 0x312c34e85b1079e 0x236c3148b7f1b26) (w 0x12410d89af06b6 0x18d432d870502e6 0x1bb41ba86b305ee 0x31445381f50b3a))) (q (q (w 0x1c1c05b89730bea 0x1bb409e8ceb188a 0x32ec675413d82f2 0x4f41c78c2f0dce) (w 0x31435982f702f2 0x3142ac8888818b 0x14e029897700f2 0x278203cc6d11921)) (q (w 0x2422062c5330092 0x1814314405380a6 0xc3a09ec6e9080e 0x5ce4ef87ff1a7a) (w 0x230c35a80f91659 0x4d4645421b80a6 0x186c224865b116e 0x1b9c36886af09d2)))) (q (q (q (w 0x84469e8843185e 0x5cc4bb86b5061a 0x2424433801f12be 0x9b602988c305c6) (w 0x1ffc136831f185d 0x1ad4171839b062a 0x7c4af8dcb12ee 0x14c461890910ce)) (q (w 0x33ac381813284db 0x21f444e860d0d9e 0x2424433801f12be 0x188c0af834e8267) (w 0xef453f810b04f2 0x1e3c3cd8a170646 0x200440688031372 0xb7436285f50dba))) (q (q (w 0xc3e381808082bf 0x25e418c813302be 0x84469e89730e3a 0x23c41b3897703de) (w 0x2e0c1c488a706fe 0x219c00f895f0716 0xc7e02988c31212 0x19ac33286590765)) (q (w 0xb041de435d8bfe 0x20344dc879b1b9e 0xd742fa86dd1002 0x7438e89790266) (w 0xba421c87ff12e6 0xc7c18a86ab0d4e 0x236c18986c505ba 0x229c5c18dcb04da))))))))) (q (q (q (q (q (q (q (q (w 0xdfc1c4838b11e2 0x24844a5817306ce 0x257c02988c30d6a 0x25dc4848867003e) (w 0x227457a829c82e7 0x9b6362886712d2 0x1b3c35785b119d5 0x230c17386b5093e)) (q (w 0xd7218fc6e700a6 0x236c13685f50b5e 0x2dc4b986e711e2 0x219c00f895f0e0e) (w 0x1b445e343ff9212 0x7c4af831f07fe 0xdfc4bb890910ce 0x230c35a81731426))) (q (q (w 0x16ac21c417380a6 0x24240b98c2e87ff 0x1c7418f897882e7 0x219c484801f12be) (w 0x7c2ac895e863f 0xd22258c90910ce 0xd2638288350a8e 0x257c35a86a7060a)) (q (w 0x14c4618909003e 0x230c35a83488a67 0x1c7418c834980a6 0x219c484801f12be) (w 0x17d428586428ae3 0xa3c36e810b1272 0x1e644dc88050646 0x171624f86c50f2a)))) (q (q (q (w 0x24e42fa86cb19d5 0x24e2311c28f0dba 0x17d42fd856d0bde 0x7c449180808c6f) (w 0x24844a589171b9e 0x892086c323021a 0x40fb87ff02be 0x1ddc31b810d003a)) (q (w 0x2ef41908089043a 0x200440189b9142e 0xef416082bf0c46 0x25cc357859b0b8a) (w 0x25e405b86cf0266 0x25dc35a883f1296 0x257c18f849f0d8a 0x12c42998b83003e))) (q (q (w 0x2424189836710ce 0x23c416e8389114e 0xcf446d857106fe 0x1c7402988c302e6) (w 0x1b9c61740019212 0x16ca000c9090002 0x157c0cf40898bfe 0x180c010870f02c2)) (q (w 0x17d42fd876f0ada 0x9b43c682c1057e 0x22245c1829d0496 0xe2c4788313114e) (w 0x1b9c1a4837f0712 0x20fc4a5871d12f2 0x25dc484801f12be 0x25a408a889d0d8a))))) (q (q (q (q (w 0x5cc19e88db0002 0x643380531186 0x8443048cc119d5 0x1ad44bb800112e6) (w 0x7c4af80531186 0x3642000c90910ce 0x1ad41c580ef0ef2 0x3642010c0531186)) (q (w 0x1ad45098a050436 0x2de02988c30686 0x9544138671184d 0xac41ae8237049e) (w 0x1ffc02f8c4512ee 0x1a8435382e305ce 0x363c05b837f0d56 0x230c00083430d6a))) (q (q (w 0x19cc38740ef80a6 0x69c21a858114a2 0x24e42708b630c1a 0x4361588acb0dba) (w 0x8740f68c7304e5 0x43440089b90642 0x1b1418980210562 0xd742fa8c0905ba)) (q (w 0x1c744bc895f0632 0x25dc1ff89730272 0xe2446d831501fa 0x242405b837f11e2) (w 0x363c0778cb50ffe 0x230c00083430d6a 0x2d9404f410d80a6 0x262436e41339272)))) (q (q (q (w 0x4344dc86cf1002 0x8740f385f50642 0x1a442282550cca 0xffc4b981330c1a) (w 0xc4c36282dd12ee 0x2dc1bf88f111b6 0x363c65a87ff019e 0x242438e831912f2)) (q (w 0x3bc18a80fd12be 0x14c46186b50686 0x21044bb410d8002 0x28a42db8063028e) (w 0x25e408686d111a2 0xc5465a87ff0e3a 0x242435a8d8f01de 0x14c46180010686))) (q (q (w 0x1abc254801681df 0x2a8c33e84e90c8a 0x8ec0a980b512ee 0x23445f080630472) (w 0x189462286e70da2 0xc341a186b50246 0x405b83071a7a 0x14c46180ef0422)) (q (w 0xf640b08916821b 0xb0413c895f069e 0x1e3c05d83bd02be 0x16742df880d0f36) (w 0x8844018a1713e6 0x20044dc8321043e 0xb7436285f50dba 0x1a41ea89388267)))))) (q (q (q (q (q (w 0x6dc0df8153122e 0x87c08581330366 0xc8419189f30442 0x200440189b9142e) (w 0x2ec1a185f50dba 0x123a099c2dd0d8a 0x29cc12b85b30846 0x26641d98827056e)) (q (w 0x19ac2b686650c8a 0x25dc37380810bfe 0x1a45b2895e82bf 0x19a023c4e1008e) (w 0x4940ea898d069a 0x11c0ac815d0342 0x25dc0af813309c2 0x4e41a180211112))) (q (q (w 0xe2445388f106ce 0xc1c69e830d03de 0xc4c077821112e6 0x14c46180b706fe) (w 0x43446d8c451212 0x15b438740018002 0x11e4fc86dc8043 0x14e19f82e30431)) (q (w 0x136a05bc63f0cd9 0x15b438840ef8806 0xed4228410d8c06 0x16ac1e641338022) (w 0x5ce100884c82bf 0x5fc3a280690809 0x1434542419f8682 0x79e3058ab8836f)))) (q (q (q (w 0x7b6171833d0629 0xa520c5c2ef0315 0x18346304219957a 0x92e0918a5a8437) (w 0x2af4129426d8682 0x2ae05580b1052a 0x2c616482c30135 0x32e213cc6030e25)) (q (w 0x11b42ee429d82de 0x13bc23742b188d2 0x127c2a78540857f 0x6d428a8a9d069a) (w 0x2b220dac6b707c6 0x7c48043138a0e 0x152c0da431f9286 0x182417b81b5863e))) (q (q (w 0x13418989310272 0xc7e38f89008627 0xc4e18983498002 0x121453988070531) (w 0x108e38e890086bb 0xd341ae846d92b2 0x146c03484850866 0x15344a1435d8c12)) (q (w 0x24c4258cacb0953 0xd24189886106ba 0xd740da88608627 0x24c430482f70692) (w 0x20043f382b10bf2 0x6d64aa804d0626 0x251a1a4c37b1389 0x153414c894309ce))))) (q (q (q (q (w 0xa664ac84b11262 0x21844a38641100d 0xa64254801f09ce 0x1b7400089590632) (w 0x2004480871f0e3a 0x253c2fa82b10fce 0x6d64aa804d036a 0x20340f789451431)) (q (w 0x166c18982ff0c12 0x6d42ce894f0d16 0x2d043fe41b592aa 0x7c4a14299857e) (w 0xac634482b08627 0xd763e287e7098e 0x1c8414b831310c1 0x8bc332809a852f))) (q (q (w 0x101432685b30d46 0x15b44d38901052e 0x25542ff842312b2 0xc7c000840b036a) (w 0x180420185a6836b 0x5c00787a0852f 0x181455043138032 0x18d432283128953)) (q (w 0x25644aa87330096 0x12e18f80010e3a 0x2258c46117cd 0x153400045078a2a) (w 0x145e28b80008a2b 0x2299c58d0001 0x73c00045418aaa 0x152e2a88000839f)))) (q (q (q (w 0x2240c4810001 0x15cc000454d8aee 0x15462ba80008a9f 0x22aac57b0001) (w 0x163c00045718af2 0x15d62c880008ae7 0x2242c4850001 0x16540004487890e)) (q (w 0x122e24580008aef 0x22bcc5970001 0x146c000457b8b26 0x143e28780008a37) (w 0x2288c5110001 0x72c00045438a86 0x7460e880008397 0x160a000c5990001))) (q (q (w 0x16242c245838b12 0x12362c4848c8b0b 0x148a247c589091d 0x16242ae45238b12) (w 0x7562c481d48abb 0x149228fc5890a3d 0x162428e45258b12 0x162628a8ad68a3b)) (q (w 0x4ba2c6c6090fe5 0x144c077412f86ea 0x71628181c481df 0x1ff20cac5f70329) (w 0x1b1c237458f8d8e 0x11ee281847a88df 0x88a222c33f0889 0x1b1c14c40438086))))))) (q (q (q (q (q (q (w 0xa66278831c8447 0x373a18ec6c715b5 0x1418844f18d92 0xc462a6870e800b) (w 0xc4a281c63512a9 0x115400745918a86 0xa5a2c9c4330862 0x240214bc5af0456)) (q (w 0x15345c2404b8096 0x151c28183128b2b 0xc4c3b289548627 0x256437388350e0a) (w 0x6d445d86b50846 0x3042281c04b1262 0x104c5d187a50d12 0x140c4a785fb07a6))) (q (q (w 0x18ac189894309f6 0x11a423388350e0a 0x24c40da88bb0d6a 0x108c4ac86e70096) (w 0x108c18789588097 0x145a025c9550096 0x6d62a384c10b06 0x11ba187c71f0a99)) (q (w 0x11ac3e287e70562 0x20042c742b18d8e 0xac627782b10627 0x251a211c04b0bf2) (w 0xac602585f90562 0x209c233c4850cf9 0x17cc2fa8955064e 0x1b1c36e45038096)))) (q (q (q (w 0x14544a145978096 0x11a41ae459989ce 0x165a1aec6c708d6 0x140c2cc835d1002) (w 0x12c4a382b11262 0xac6236854f0aaa 0x42a181cb0a05 0x24c424286dd0a36)) (q (w 0x1f1440089550846 0x12542738861098e 0x11a428a8943003e 0x240402586c708d6) (w 0x12e18f89470562 0xac618f854b0b21 0xd76367854d1799 0x2554158871d12b2))) (q (q (w 0x12e480831f0096 0x3302158c7e70625 0x8446c743138422 0x5240a18314863f) (w 0x214400f88988287 0x14f429f86ae8293 0x11a629b85388847 0x11ae37586e91695)) (q (w 0x11b630486e90c39 0x5c00c800f096d 0x11b437c8c34896f 0x1ba43758cd90d46) (w 0xc6438e8d8288db 0x8c43ae44c78d46 0xf7e1ef8ca48a07 0x1fea29bc4fb0db9))))) (q (q (q (q (w 0x1cfa29cc0e1144e 0x12c08b453d8096 0x14fe0258af0822f 0x1dea21bc04b086d) (w 0x12c1df45918096 0x165e0258748877f 0x15aa1cfc04b073d 0x12c3d7456b8096)) (q (w 0x169e0258c008b33 0x1ce2278c04b09e1 0x12c4cb45ab8096 0x1602580048b7f) (w 0x2aba025c04b0331 0xdbc16b84fb0bf2 0xf7c44c88b511fe 0x1a8c358820d0422))) (q (q (w 0x12dc23584c703de 0x239437486eb0632 0x109423689050dda 0x17f422e8c348333) (w 0x1bac18c84b70d46 0x6660cc846b0dd2 0xf3c0f788210975 0xf7e3588c350b9e)) (q (w 0x82235cb3d0e09 0x113431840218c06 0x58c068818088db 0x161629d8584898f) (w 0x12da2e2c5431029 0x140a2fec5430a96 0x209c33d45038bda 0x1c4a30ec5550e1a)))) (q (q (q (w 0x119a311c6cf0a9a 0x301412744678c1a 0x654405821d0eda 0x18c627783fb0b1e) (w 0xa540d682b30135 0x1a945a7845b09be 0x344c3878bcd102a 0x116e38a86790d9e)) (q (w 0x2f345a786f11029 0x1c5436888230e1e 0x28c05083bc8c6f 0x1b9c235811706ce) (w 0x22fc16a881d0232 0x104c20c8343004e 0xa643cd876d10c6 0x2004406880b1372))) (q (q (w 0x18dc46b86310b1e 0x116c4ae84ef07f6 0x7bc48c87150722 0x12433c84770be6) (w 0x258430689350e96 0x28616586770c12 0x221220ccbcd1029 0x18d433b445b999e)) (q (w 0x122c04d88150cba 0x121421946318902 0x190630686768c6f 0x1c1441a86350b89) (w 0x19146b9464392ca 0x192618c86488c9b 0x2592328c6b51421 0x259232cc6b51612)))))) (q (q (q (q (q (w 0xb2c15a46618c8e 0x1bac40a865912ca 0x198435a87050dd2 0xe244f146598712) (w 0x19b62a684d48cc3 0x19ce0b181650b7d 0x22140df82c11465 0xc8c08c8a41022e)) (q (w 0x24641b582dd0726 0xf542e041178d82 0x23b408b811983ee 0x241435a8d8706fe) (w 0xa643cd8a1710c6 0x200440688031372 0x167432c88a30b1e 0x45e4b088d70bea))) (q (q (w 0x259c0dfc71d1209 0xc5a08bc1170533 0xd4c1a8819704c2 0x274152868d0d0a) (w 0x17741b58d5f0996 0x23b408583911046 0xccc3c787c50fce 0x8744008241066e)) (q (w 0x1b0441b81950b1e 0x13bc20585f50b3a 0xcf44b386d107f6 0xb8c4b086591146) (w 0x45e4828117037e 0x14c426f812b0a49 0x1b5c2a1852f094a 0x205438f854a832f)))) (q (q (q (w 0x259c0cb830f179a 0x102c0248965037e 0x241408b895d0dae 0x98610e8ab2832f) (w 0xe4c51982c109e1 0x23b40dd802905ba 0xd9c1c5837f110a 0x26e42fa859d1232)) (q (w 0xa3c406879b1002 0x115c00042c18d82 0x135c69b88150286 0x136c2988bcd193a) (w 0x1c7c36785110a9a 0x12438e896712ca 0x45c4ae81970816 0x1c7c32141178d6a))) (q (q (w 0x218c35a82c1084a 0x258432c88a3022e 0x45e482819711ae 0xab41548db109f9) (w 0x152c17a88148287 0x121428d80010a5e 0x259c4b28117126a 0x29ca0cbc9050e3a)) (q (w 0x72c0e8809b0c1a 0x241438e8967032e 0x45c49a8965090a 0x5de1718176832f) (w 0x23b20cbcaf7032d 0xb061b5837908b6 0x6ee0e381bb0b11 0x44ae80b30c45))))) (q (q (q (q (w 0x235a0e3c4e109e6 0xef451983911782 0x71c36e880d0f36 0x1554321837f11da) (w 0xb040dd871f090a 0x209c48286b50632 0x259432c88a3057a 0x24d44b085f50d82)) (q (w 0x1c1c0cb8863022e 0x1c0c32141978532 0x259408b893508ce 0x1c1c18c86b5032e) (w 0x45e482871f0532 0x65e2a1854b1029 0x18c20ddc54b0831 0x19942a7861d104e))) (q (q (w 0x17fc373866b0042 0x259408b8299038f 0x71c4b3411795ee 0xdfc38241c78e3a) (w 0x171214cc6b90332 0x182466084b10e3e 0x241408b86b90422 0xa6631f8298822f)) (q (w 0x1b3c2a1854d0375 0x81c0ef87108377 0xb062d4865b0c52 0x54a08bc11712c9) (w 0x13bc557430f824e 0x6ec2b9895d0142 0x119c49a8117117e 0xb5c16586470cf2)))) (q (q (q (w 0x23b408b88bf06d2 0x24d42fc871d12ce 0x191c38f82cb08ce 0xfec5fd40a192ca) (w 0x196c0cb41bb8b1e 0x1c744b380a1066f 0x6ea050c9650e3e 0x15cc38741bb8bf2)) (q (w 0xe3a1a9c9670dce 0xf5634886430a82 0x1b9c38f811706a6 0xd4e050871d12ce) (w 0x1b9c38f811707a9 0x286050871d12ce 0x19341eac8270cf1 0xd4c387854f0aaa))) (q (q (w 0x259c373871f12ca 0x259c19b80a10e3a 0x2864b2871f0e3a 0x1d820e3c71f038d) (w 0x259219bc6fd0246 0x982050c0a1038e 0x23e42f0834105d6 0x364c56687e711c6)) (q (w 0xdd44f9859d0fb6 0x22bc1e783f90806 0x1a452184350866 0x25044b884850c1a) (w 0x7c27d84e710de 0x1c7c026851512ce 0x56a0e3c6db09c2 0x209c12281250396)))))))) (q (q (q (q (q (q (w 0x12140348b0b0f66 0x330443789410402 0x7c27d89711b1a 0x150c4b38c470512) (w 0x18242a58515159e 0x1b6c270871f0d62 0x13ec28a8966848b 0xb2c32384671282)) (q (w 0x25fc0e381f5115e 0x1cc20e3c71f048a 0x19ec072863b0bea 0x73c413809b1122) (w 0x552122c1cb06b2 0xfdc4138039035e 0x42a585431616 0x22bc1e781f5048a))) (q (q (w 0x18340348a43086a 0x6be4b385b5090a 0x91656780e50975 0x9860fa8375187d) (w 0x1b7440189a90489 0x259c02685fb07a6 0x91638f81c70a2a 0x9144a0851b035d)) (q (w 0x14544b3801f10de 0xf7a0d7c1c70e3e 0x259c07282890b52 0x1454567854306ce) (w 0x18fc30487050a96 0x71c0d7897f0d62 0x1eca0d7c71f0632 0x26120e3c0f301d2)))) (q (q (q (w 0xd0c18f4245904e 0x9418142898d72 0x4b404d4025804e 0x9e09180e91a5e) (w 0x84435c80b71309 0x17441e187b2816f 0x4b6108863f07fe 0xffc09680530f65)) (q (w 0xa2435c8343130a 0x8da05bc7dd016e 0x185c0298255058e 0x1ae41a1800d00be) (w 0x15d464e40538422 0x1c7c28b802f02ba 0x2dc4888adf0092 0x1ecc1f2805f03da))) (q (q (w 0x210c6c7831505ce 0xbe35d80fd0686 0x28cc36e81b30521 0xc844dc87951002) (w 0x8742fd89110726 0x96412a8aeb057a 0xf9402f8941005e 0xb9c47188f90f66)) (q (w 0xc540f682d305ca 0x210c05b897f1b1e 0x11041b380fd0686 0x75428a402f8d76) (w 0x4840ae818d06b2 0xd0c03489ed0a32 0x31d435d844101fa 0x1c7c28b4121805e))))) (q (q (q (q (w 0x24440908d67025b 0x1aec07e83431086 0x16fa017c0b7005e 0x38c257812183e2) (w 0x12cc25d84970932 0x2aca0c6c9a9142e 0x2bac118897105c6 0x8de1a186c10d86)) (q (w 0x17ec017853712cd 0xc0e11b80b712fe 0x13ec2fd83d315d1 0x18bc316818c863f) (w 0x22bc4488353863e 0x1ad422083890716 0xc0c40189a9142e 0x212c1e985fb09f6))) (q (q (w 0x259c05b897f125a 0x18b40904303805e 0x1d5c4c241218c5e 0x12bc0718121115e) (w 0x12cc25d84970932 0xbc4b3892d1096 0x11021ffc0b712fe 0xffa20cc6b50716)) (q (w 0x8dc20c88911846 0x2ba411b8c2287ff 0x2dc4bf802f12ce 0xffe181894107fe) (w 0xb8c1188c930e89 0x144c573897088b7 0x8be1178a4a892f 0x31d441380eb0341)))) (q (q (q (w 0x1a41a1854504ae 0x25fc4c285f50be6 0xd6404d44a5816e 0x8ac6ca81a102ba) (w 0x17d44c2822f094a 0x1a42f980b712fe 0xffc24b822b8686 0xc0c4a0802f12ce)) (q (w 0x125e37d851a87ff 0x256a252c3031282 0x13f6319812b06b2 0x10d2292c4990b7d) (w 0x26142e0c60d090a 0xffc1e784a50df6 0xffe181894100d2 0x125c11b822b0db9))) (q (q (w 0x25041ff89a91006 0x10fc36a422b8606 0x13f21ffcc6f07ee 0x3401d83c305c6) (w 0x1214219840307fe 0x25c44c2860d0b82 0x8ac27084e709ee 0xd0c181894100d2)) (q (w 0x360178967016e 0x18342e0848507fd 0xbc05b89850df6 0x343508691196a) (w 0x684122422b80d2 0x17942a28257061a 0xd0c11585f1141e 0x1a8465a80b7005e)))))) (q (q (q (q (w 0x1a400686910882 0x184c18b422b892e 0x177453d819b054a 0x1db46ae8b391602) (w 0x202c3e287e7142e 0x16741e988011006 0x285c1a9424587f6 0x22bc36e88031352)) (q (w 0x13ec20c8a3b1122 0x8ac4a083d30bf6 0x259c11b800d0d42 0xd0c05b897f005e) (w 0x2442006c92d1096 0x36006886f003e 0x259c017c71f0a29 0x2612006c911001a))) (q (q (w 0x1e1c3fd40b7835e 0x8ae05b88ca835f 0x8aa11bc71f0a81 0x422115c911001a) (w 0xba452f43038c12 0x19f4232808485d3 0x21624580630172 0xd4e034851902b9)) (q (w 0x3d44278d6d10ad 0xffe1bf88e48787 0x173a20cc34310b1 0x84c0f34441876a) (w 0x119628d8b8083cf 0x125e2a0844b1329 0x14544b284e7092a 0x12964d188030e3e)))) (q (q (w 0x1774652859d12f9 0x125c25c86db079e 0x13641fc86970926 0x2b2c288893f09ae) (w 0x394307861f10da 0x265459f806b003e 0x15042a5854312ca 0x195440e810b0a2a)) (q (w 0x1534311870f0722 0x1c7c18c89850d9e 0x1f9c4dc86c50e3a 0x200c3c287c10efa) (w 0x125e252896f1346 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,999917878492004448),(2,318055458698229378802318810305425890917779585531691012),(3,14942159955973048942596),(4,9408942992004346241168),(6,17047134334),(7,128657491853445),(8,132506789388390),(9,8892159406476566265958),(11,128657491853459),(12,128657491853475),(13,131952268165252),(15,5704785945),(16,1148555360108003430),(17,11363649259700249575429),(18,1387146622408237061),(19,63475394755841556644831379),(20,257522057164194992526507319301),(21,7969822190145161576581),(22,8560226109437932511365),(23,1744961),(31,9408947483511224983702),(32,1085497266058690705),(33,19949268479188367631859716),(34,13208400238713586335751),(35,35667148997762394196836372),(36,13423403111),(37,3501389870579092290673567386909221339546042372),(38,974901),(41,72846340952455439746900071),(43,1188963496839159812),(44,1188989885118226436),(45,65289853400915678338359429),(46,8449491577607535337605),(48,73753035317191152720199813),(50,905319193217540233),(51,1085486270942593169),(53,15906586668),(57,25942501580785586235662040977341916589098669228036),(60,140203705983159),(61,127558718431334),(63,1148555360108118118),(64,140203907711078),(66,40047699327855521401123578523545534560),(68,1085498365368909926),(69,77072821421571695779962905),(72,1080992018976014439),(73,1144045712696524903),(75,93091014735465544235196441),(76,7932955736791659724953),(77,11678236816),(79,4353886513342035075092),(80,116560715481153),(85,4787228092525588892457806144503953),(86,8560149538896270860433),(87,76775681921118104798175335),(88,11879686302),(89,12819243169),(91,139646432976949),(94,103367511405016790553763859),(95,824258248080457756),(96,130869245464505973024653331),(98,968391030155190375),(100,247607956756588835575288610820),(101,292185284589678529463749853209),(105,1531272257522049043),(107,1387155418501259283),(111,131403183644839),(119,9076766468696171503718),(122,846776246016098332),(123,117109062541376),(127,837770148152033324),(129,1693418338057461785),(130,954862087519273109),(131,7822230225905956069522),(132,604186074354943536047022768328),(134,1148555360107741286),(136,84628054247696038992486420),(139,14228562004),(140,107598235323386771469082629),(141,14124386227962115924295612256487645190),(142,6288235307460345269194200354848786),(143,119989614136321549866778630),(144,2211032737889233837254991509766148),(150,119311307055169),(151,11363649248705267540013),(152,8560320675683251912867),(153,1148550411499913318),(154,8597151113435887739027),(155,963870386419851410),(158,1085497268340342886),(161,77078245444455934121615535),(164,94568201232428),(171,65289927187904619238072468),(175,125909316288644),(180,8892235968220457369758),(184,63475505413779753958277267),(185,125907303178386),(187,9408668240540769443993),(191,1148550409419677798),(196,1085493418573504685),(197,9076626847212990832787),(198,4649849670899222089395720289248164417368203270),(199,905324141422518374),(201,810733699196231725),(202,463926292795432998),(203,128657088315476),(204,2056421),(206,73751411801025943633543212),(207,77077913294947074067079270),(208,7969822189595405746312),(211,8892235968219853389982),(215,292185284589669521164849061908),(218,4949460129233919471267479930740884),(219,7933059328379048050841),(221,4353927053985891147849),(223,14228119636),(225,9076766462650938220691),(226,10330613570575056158737),(227,9371675658906017898622),(229,88521357598816),(231,88521223381088),(232,88520954880096),(233,810742501396193341),(234,725166411895406689),(235,9076870065235590168678),(238,124825391170226766032961571),(239,860291444220715170),(241,35187929063445),(243,1099004218328031365),(245,125359560679527),(246,1098978926540390548),(253,247607956756579826726766428164),(257,131953543454873),(258,1058471818124632210),(259,604187585659792006923167375523),(266,6936804533563640979589),(267,59488125444868289422899942028556886086),(268,584378427566128469632441680012),(269,8892235968219987607705),(273,463922444504809545),(274,1324114368627269666),(277,2080894),(279,8892375579808368754790),(280,12282290278),(281,5071211541165355117245113843622066),(282,77075810226508333615022182),(283,1286209),(286,9003069581441411424420),(288,9408681751889541742758),(289,134704536404020),(290,513166747051290671220402105835452795265030),(291,860289795624386721),(293,9408681751889541537939),(303,94905362591999278646140963),(304,881506399096678750456337834029),(305,2150098839976533167854894152990724),(309,1017916331868324003),(310,1148520721598849171),(316,1148555358832672870),(318,74357498087367087649906790),(319,134154714308781),(324,125906229338259),(326,107598235323386771469148165),(327,1693418337855938585),(328,6789122479188067024985),(329,56826376503412194704334981),(331,1044953324540158054),(332,132506520608949),(334,75565944255605353687130269),(337,886400735498763035597200678959),(344,197369250111561),(346,596758434192910123408943349933),(351,103367511472574634396368969),(352,2843685336058285764097155783657319234918588588),(354,32644834507274264206811172),(358,9076843043636752343142),(372,75566940623001156840759443),(377,12618104419557713666070),(378,1148550411902910665),(383,132506520928420),(384,93089465064845414636953620),(385,604187585659792006923167563976),(391,55617339931267281554931848),(392,9408965512754617835616),(393,9003096604688644874421),(395,38085258972452033805811718),(396,2056318),(398,334868425006089547084445215388860987023380),(399,13135613063734913310793),(403,15906586724),(405,13208332681419566948390),(408,855785096552431766),(411,1031424930250555494),(412,75566940483364826897465493),(420,11363649242107862163485),(422,14362927207),(425,7859218300091178885268),(428,139648782508177),(430,1148550411902967904),(451,99517413433497),(458,72846230213455200470048904),(459,619044377583638984890678395045),(460,77078097897524390775898214),(461,1098978926540259461),(463,14610105065593773359110),(466,1107988325019869359),(474,15369789542),(475,959367338091774085),(476,1076465326785740958),(477,9408947487359381135462),(479,37726371519691933227391262780672832271979590500356),(480,2109620692288900978903601092263956),(481,6936804533555922436120),(482,3726679198787327926308),(483,108312768168068),(484,109412279795844),(485,116009349562500),(486,124805442584708),(490,1085498367919390878),(493,207996898847158477818741964804),(494,4353918045686252249124),(495,4787223139859364134121441946148884),(498,9002970490153102155909),(503,1026937276964864197),(504,1148550411298725990),(505,1026932878649892996),(506,1026937276696404100),(507,1026937276964839556),(510,1085493418237755565),(511,103915996053562),(512,812187196472522363137763606536),(513,118210990497894),(514,14362935495),(515,15772442726),(516,1053967672365301863),(518,6789226072975619637384),(519,1693418338057379913),(520,77077913236400830345003174),(522,609139343898264952382745247880),(523,4381456082568430915963916080717860),(524,101716972797976),(526,15638241344),(527,73753367358577333807644736),(528,1387164214527172653),(529,9076897086833690034331),(530,2056257),(539,1837526928123854914),(540,132506520928437),(541,112710814679172),(544,9003074085041038721126),(545,4746643452373866307779312733159587),(546,57430913249740348370133036),(547,129203489095812),(549,26599504347345279731015709),(552,9408924972660584398950),(553,15495751454661412421644),(556,8892402627796157202577),(557,74357830065706171146240102),(561,1148550411298586726),(562,7416419867933875011680),(563,1085497266058690656),(564,9076897086833958805682),(565,9408965508356437164220),(566,1639370194860777516),(567,103366958029716727928602697),(568,93393873420218248523849798),(569,132507056472092),(570,6789122479188067000343),(573,99135754568056224639819793),(574,1513262256791060496),(576,132505178579040),(577,130306758148140),(578,132505178546272),(579,114912455172192),(581,132505178087520),(582,1080978823225868385),(583,941364485729419361),(584,1080978823225868432),(587,11401168737200891142188),(596,1085496718383513702),(597,981902380739747986),(599,107598235323379625314517013),(600,127558718431396),(603,128657491853439),(607,1067479020399337536),(611,85835947067657488697597971),(612,11363649248705133256724),(619,999917878962077846),(621,9076770979995400216723),(622,140203504681062),(625,12544222867120810532893),(628,1053967672365326439),(630,84628386433217747979804692),(632,6287802012729674287392267459231748),(636,11400524734550818103316),(638,5152341170814031918944750272716936),(641,130857253134438),(643,119311307448416),(644,65289853518031260963217555),(647,119311441666144),(648,119311441272928),(650,1744992),(651,119311307055200),(653,119310501748832),(654,977398781112287329),(655,977398781111894113),(657,977398780306587745),(658,2150158272886884602024854072377348),(660,1062975419631042693),(662,15237560095721782919194),(664,1108005919353659590),(665,14967054432),(666,1099008066819752038),(667,1693418338057363529),(668,35667148984234000980934681),(670,2656538328690782707716),(671,163424709612943488351884935172),(672,1286240),(673,1794144),(674,7416419871233148133478),(677,1679456),(678,140202699579488),(679,140202699612256),(680,122610244640864),(681,1085497817693896837),(682,140202699120736),(686,981901280690798689),(689,2576128492272046993798200480104454),(691,1148555359906619582),(693,255925562459825029370335068586517598784872419952738308),(694,140203907735654),(695,12913288357382577635358),(696,122609976205408),(697,14966988896),(698,14966595680),(699,122609573568608),(700,14564335712),(701,122610110832736),(705,1004422578033639521),(706,1144036911503073377),(707,1144036915530088606),(708,6443139100),(710,132506520682669),(711,206715098947657),(712,1769972933713297474),(713,579426064126848921316006887557),(714,77076990962255236231798880),(715,262470491963644309505084358662),(716,32039744327097051387052036),(719,75566940622974765004636292),(720,9408663722645611774099),(722,131956697014375),(723,262473817026188621641226010630),(725,29017208385589903601303558),(726,9076870068534930358374),(727,15235047526),(729,1071984267951915110),(731,9408663733091710558361),(732,132506923606197),(735,262470491963644302907209203716),(736,8892303531561588949088),(737,855784546460967014),(744,1062977070777794724),(747,846777897163366533),(748,1085478024404041873),(749,9076870065234516426854),(753,55617340025843423485517960),(755,1148547113166618726),(756,100067035111527),(757,132506789159014),(758,16577388646),(759,1071974922304405606),(760,15638012006),(766,15704514656),(767,16175145062),(768,16577650790),(769,17114783846),(770,132507192090726),(775,140203773485158),(777,13134581738870691110980),(778,9076640358562769715344),(779,8560320675682781962373),(780,140202968072382),(781,1067478471247413351),(784,77077876437491573702713518),(785,1148555358362910816),(786,824258249557721190),(787,75868766168444007664091299),(793,64987179224166896868991112),(795,72846340893919642727284832),(797,132507191599206),(800,1085498367919333552),(804,125906229502078),(807,77078245471463234409357414),(808,1126032410611720365),(809,75566940623008303867723954),(811,1648386740300103726),(815,1148547663123529830),(816,1148552061237239981),(818,1148555360107487334),(820,132506520682598),(821,140203907334246),(822,77078097771412606093410400),(825,2150123604822501335320604474130436),(832,12544321954009999646793),(833,534854480019712089810678464660),(839,2474746155116704740840080767598614),(845,1112518866104737967),(869,1085496717242605670),(870,8781695138458540515430),(873,77078245457967832581873765),(874,76775681939150651088568423),(890,463926292661215268),(891,1062975420436734116),(895,8560113493055747694694),(900,77078282238853341443973270),(906,140203706269886),(907,4381515513062185260660959420293265),(913,103915995889692),(914,14499438098204019703812),(915,14647012050793696116740),(916,9408740302525538148403),(917,129659803073003585993244677),(918,15089733908562725355524),(919,1148547110884655206),(922,108314177724548),(923,855784544783220838),(925,3547417),(926,9408965510004764901448),(929,3252489),(930,8892159406475358306406),(931,257522661737771761182796259363),(933,1085498367919104102),(935,15532708014095745040434),(936,619042866131027395395489923229),(937,3481929),(940,963853891127795736),(943,14362271847),(946,9003096601388767576166),(947,549710666816489904365827178568),(948,3547421),(949,15369347174),(950,3514697),(951,3514711),(952,3547437),(953,881506399244266231986502672420),(954,125907370434662),(959,11363649242107526488084),(960,228706338275416),(963,13909241395077481668628),(964,8375637058863494217830),(965,2287666511357753344020),(967,3383611),(969,3547451),(971,1108016365787439206),(973,3547457),(974,8892154899027104694374),(975,3837377677628094578708),(979,9076640358562635464857),(980,900808995714924616),(981,1148550411298848870),(982,774708206148550700),(984,1053962173263822902),(986,959355790870741057),(989,35667148997762392720318484),(990,3449173),(992,3514709),(994,3383639),(995,729666712316706881),(996,1053967671761666148),(998,729668911339962396),(1000,84628386437720248095547414),(1001,631424986902096203095028564022),(1003,3514721),(1004,963859390498111574),(1007,3449189),(1008,31133566493743092534419492),(1011,3383655),(1013,810737003167514676),(1018,1071984267951890534),(1019,89070240825408),(1020,15237560108916392214578),(1021,1693418338057363481),(1026,3449209),(1031,954852191243370580),(1032,468422195706830873),(1033,122607426191521),(1034,1053962173800874068),(1036,140200551866512),(1041,140200551833744),(1042,70125667436400930001584260),(1043,16174686366),(1045,116010624786578),(1048,7674638256168252833925),(1049,9408965510004295000208),(1050,137455329714364),(1052,65289927187899670227787924),(1054,74357387487973486938742937),(1056,609139345078856573100894658696),(1057,959382731456159892),(1058,8892235968219115143304),(1060,8892235967670567338142),(1062,108312969625746),(1070,75566940582470409327886514),(1077,95668317429913),(1088,75565907353110007013286051),(1089,1053962173263609884),(1094,8376927351593282970459234346778646),(1104,968378386040152217),(1109,824254399589310608),(1112,13909241395077011767316),(1115,77078245480487480121458920),(1118,11363577191111498047517),(1128,1148518522240049296),(1139,837758600931737658),(1141,1053962173263740972),(1150,57430765657770061112524858),(1165,837764099160416317),(1167,74659729681894429093560452),(1171,11363464594523139842073),(1173,108203214751036998446268454),(1175,15906676954),(1177,1387141674270367764),(1188,954875284611965065),(1197,74355727132375418508853392),(1224,900819442350571592),(1226,25234210844),(1228,105015844192401),(1233,3416373),(1234,3088693),(1236,3416405),(1237,13422567496),(1238,3481957),(1239,77076068507949713904205980),(1244,3383607),(1246,3088695),(1248,8892375579807764914321),(1249,128657491853376),(1250,11363649245956354228269),(1252,963886881912332360),(1253,7895936133009253769302),(1255,7969961814379738636420),(1256,3547445),(1257,1950091627557437460),(1258,75566940623001157109457074),(1259,9076798002144061595798),(1262,128106527227976),(1266,9076761955752708694168),(1269,1031434827734499481),(1270,64382716314358482300223624),(1271,1531277205324726292),(1272,7859114700806403817619),(1273,1603338098971279396),(1279,11878793260),(1280,4353900029088719470612),(1281,4353900024140917145620),(1282,9002857885867424555155),(1289,1098981675520925859),(1290,574473093789347045242760659076),(1291,3416421),(1292,132506722279612),(1293,828757450333233285),(1294,1396149973036736550),(1298,1387138925356941332),(1300,1107986675685154966),(1301,13135108657825653981220),(1302,56826413432934086005203094),(1304,1053962173263806516),(1305,96716463916148333144834080),(1311,9408668240540568117398),(1315,8560320675683251806344),(1316,1085493416627118216),(1318,30528623955077411402825733),(1320,1044936280432205960),(1321,837768498280669245),(1323,226507315019864),(1324,842274297670394006),(1325,1148520721666203798),(1326,139648446242844),(1328,1143949493952536631),(1330,15906676800),(1331,15905620032),(1332,15705219136),(1334,7932955736241769693334),(1336,12544182333624451244057),(1338,94905362591999278646181930),(1341,99135754527523827993837585),(1342,103367511432038939215175702),(1343,1603340847884836900),(1344,1387144423317872676),(1348,10469777436),(1349,1531332181040472084),(1360,1085498367852478672),(1361,1148550411903107280),(1365,131403183644834),(1366,11363577188362316185625),(1367,3837319117087701352484),(1368,57180443811860),(1369,7932928714643804045465),(1374,128655344099495),(1381,206715098931273),(1382,257522057164172485525500239908),(1392,102762421346442267177951261),(1393,7969961829224420925593),(1394,13134568225872584286281),(1398,968375087236694163),(1404,837755296960454709),(1405,31435797948630255207292957),(1406,108203214782563847118823494),(1408,13208332683068834390054),(1410,15384980920974245797908),(1412,134156593356973),(1416,1387141124380139545),(1418,1387144423317872660),(1420,9002984003701568995476),(1425,8855464076712751603817),(1426,64382716314359581811826824),(1431,1148548761762881719),(1432,75566866754954021060403378),(1433,767589927709886194533274206263),(1434,65289041744179733653012613),(1436,103367511405016791560798230),(1439,131957100593356),(1444,57732997112673168046350472),(1450,9076798002144061104275),(1460,128108473974828),(1462,228705331486793),(1465,6789122479188201341061),(1469,8670825501939333521581),(1474,8191327264457341984921),(1477,7932955736791659724959),(1478,117657945448533),(1481,729669461565677620),(1482,8449410519962276364451),(1487,108203214782563847118823462),(1489,2190757759251544668352068463411268),(1493,1531273906991308820),(1497,103915996053532),(1498,130302597693468),(1499,1540282755446382614),(1501,15906586688),(1502,11437512782895235981337),(1503,604187585659792006923167236228),(1505,186922882998339),(1507,9076761955202818662552),(1508,1531273906991308868),(1510,1148553161084854494),(1512,12544182333623511719955),(1515,1531271707766235156),(1517,28412966877252667945926681),(1520,9076622342513851834518),(1526,1022571721747150195846537592854),(1529,267426484283635823773781475396),(1534,1026922973514604573),(1537,846776246285312044),(1538,99136972084698533870510150),(1540,125358554259588),(1542,140203706007647),(1543,9076626847213796245527),(1544,1878049428830044228),(1545,124825944703176459411832854),(1548,102265050865717),(1549,4605438757239141006403171110384577788753887270),(1550,1387141674270367780),(1553,196270745256024),(1554,35667296643782474791059492),(1562,1062977070778040516),(1564,12544240881519320178708),(1567,881506399096678750456002289700),(1571,468422195707027485),(1573,3837319117087835594788),(1575,777463219196379063835288641562),(1577,7969817698090406273160),(1578,954846687443263509),(1579,1044936279761125521),(1581,1026937276964839561),(1582,1148553159809654974),(1586,1085498367650930889),(1591,1067478470241067140),(1596,125357748199527),(1597,8560118009301302313093),(1598,1044936280230731909),(1599,1044936280432230533),(1600,1148519072331612335),(1609,9076626847213796245663),(1610,29319661241962540181110813),(1611,999917328065290387),(1613,102762421346442267177754649),(1615,8191322751510859112615),(1620,1112518865903722660),(1622,534854781291855223645763944593),(1626,1098977826827346053),(1630,17046446144),(1632,9003096604688644874404),(1635,1053962173263970376),(1637,9408924974310053511344),(1642,8560320691627646886052),(1646,1053962173935091798),(1649,7010591510956984156304),(1652,131956697792617),(1657,129207985799332),(1661,619044377030187124733630783666),(1664,954865381221572661),(1665,8892402629997261103249),(1669,134156257812653),(1672,1053962173263577112),(1673,140203706245335),(1675,815240603264786496),(1676,73753035317191151377883269),(1680,1085493419445919908),(1681,12618104422856315822087),(1682,7379400247656378327068),(1686,6789185531782209126533),(1687,6789108968389319229585),(1688,130302597234716),(1689,73751264213560904868110469),(1690,963869837133758550),(1692,1031425481885761684),(1693,99516876472384),(1695,6789226074625692434568),(1696,55617339989812977199136901),(1697,7896017197248293642301),(1698,810733699196231739),(1699,1098981675319369792),(1700,1044961022799544484),(1702,269896318663066720822047588356),(1703,99516876472364),(1707,103916398608428),(1708,9224444023324234522794),(1710,12618036868861838139465),(1712,81920596303957),(1713,11363577191111229612061),(1715,604183655912936430039031128212),(1716,13134545706773861965860),(1717,8412616112100734443564),(1719,837768497206894620),(1720,11363577188362450542621),(1723,619035913036677177452637946002),(1725,1855531430693191748),(1727,128658230124741),(1728,9076856547289614213283),(1730,604171565474004518151358808092),(1732,13208400242012121243718),(1733,13134581738870489555012),(1735,9002839869818506780819),(1743,12544240882069076025364),(1745,12282405037),(1746,131953543389330),(1747,186922815889428),(1748,8892398116500149600284),(1755,8560118013149794566307),(1759,534852968530387177594783252633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480439 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1296436801f12c9 0x1c7418c82791309 0x9e41dc870e84f3 0x1c744c283190c06) (w 0x358c2a0888e84f3 0x125c38f851512ca 0x16a4119893e8773 0x174465485f90d56)) (q (w 0x66449784410b9e 0x150a119c5f30d62 0x17cc3dd44418e3e 0x24fc08484fb092f) (w 0xf7a25cc965009a 0x12e224bc04d092e 0x150444780e50c16 0x259438283670b52))) (q (q (w 0x24bc2a58b3f0a2a 0x1c7c38e83190d62 0x5cc61a45c58882 0x15345aa85c50b9e) (w 0x125c273896f0d9e 0x39443684b90a36 0x259444785a9003e 0x14542a08367167e)) (q (w 0x110449787050a96 0x261418c871f0d62 0x141c25241738e3a 0x13845578ce90a36) (w 0x2592220c1730e3e 0x12e627384a58a2a 0x13744b785a50dba 0x2bf2283c04d0c46)))) (q (q (q (w 0x135c32a860f07f2 0x25bc367854d0e1e 0x12e602686db0972 0x101c301860f0b59) (w 0x12e455785f30b4a 0xc84220810b043a 0x26bc47082d50f16 0x200c11b85070722)) (q (w 0x1df44d189b90fce 0xbdc45681f50992 0x261418c871f009a 0xd9c0b9897d0e3a) (w 0x8c420181d68883 0x33a42f384070c1e 0x75e36885f30b4a 0x101e0e884870001))) (q (q (w 0x153420388230c45 0x21b44b7893f090f 0x259400f84e709f6 0x75c36e84e10a2a) (w 0x238458a89a31006 0x9dc1c183b911ee 0xc6438f804d0882 0xe0e0b9871d130a)) (q (w 0x11062a58543167d 0xaec12344b98e3e 0x1c3c38988231032 0xe0e1c184b889af) (w 0x1c7c44780e50949 0xe0e38f85410706 0x25ba25cc1d10135 0x11046d385e70806))))) (q (q (q (q (w 0x194a283c5f30b4a 0x2ccc01f84d90d2e 0xaec04d88e10252 0x101c38783911046) (w 0x25bc367854d0c46 0x13428386dd09ce 0x24fc6748536807f 0x26e43e08803007e)) (q (w 0x13243be87851346 0x261418c871f009a 0xe0c0b9897d0e3a 0x21b411b888f01ca) (w 0x1a344e9403f803e 0xf4c36e8047101a 0x13449f8ce909f6 0x1343dd404792fa))) (q (q (w 0x4a40eb84408253 0x11c243896f09ce 0x21b401f83b911c2 0xc6438f801f01ca) (w 0xddc0b9871d130a 0x200a01fc237111e 0xf4c36e84951822 0x144449f8ce912de)) (q (w 0xfc43684e10a36 0x25f428a8965003e 0xfe026871f02e6 0x26a023c277071d) (w 0x160a094c1d10396 0x115c24641738a5e 0x247a018c0311062 0x146c0ad41d79a32)))) (q (q (q (w 0x1a740eb438380d2 0x97c02541d78d22 0x56c38d85108097 0x3b407d87d88773) (w 0xc0616b8300880f 0x1a3a22bc0370f51 0x2e8a243c6e50936 0x20c2246c3d10c5e)) (q (w 0x330413940338066 0x324c1988691074e 0xaa441382cb024e 0x8a41008b950262) (w 0x23fa098c34105da 0x23444a082738e3a 0x17c09887a905de 0x4b40ac44c980c6))) (q (q (w 0x54c38f81d0825b 0x1c7c0e880848a0f 0x2344413850701d2 0x48c38e8941147e) (w 0x292447f800b05de 0x24ec1a085f30992 0x2162fc893f0bea 0x154c2a8882318b9)) (q (w 0x1c742e8871f1282 0x75e07d81d70072 0x75c0a9871f0395 0x185c1678827024e) (w 0x132404287a90426 0x24fc47f893b0262 0xd042f985f90bea 0x75e02f8c7a810b)))))) (q (q (q (q (q (w 0x2344264c71d1281 0x14de3d482ed0a0f 0x209c04d822d18fe 0x14da2a8c8ff0682) (w 0x72c0a9853780be 0xd044d58551024e 0x122c019455191fe 0x1c7c019c2cf03a2)) (q (w 0xb3c12c8a510f52 0x23fc29b855380c6 0x294422b45378682 0xb4c17e445784b2) (w 0x20344a089d1147e 0xdd427086dd0e3a 0x49c0e5889f02b6 0x14dc22b88270596))) (q (q (w 0x154c2a880cf1356 0x23fc04286c10682 0x8a40ff825488af 0x1c74468800c8a6f) (w 0x1ea41078259059e 0xb8c47f83410a6e 0x141e0318506841f 0x115c45c82e3041e)) (q (w 0x141c47f420f91fe 0x1ad418a445785c6 0x105229bc2e30682 0x1ea400682290da2) (w 0xd0429b80f90e3a 0x264422b82e311fe 0x51c2a0871688af 0x234451481d10916)))) (q (q (q (w 0x1c7438f80b70da2 0x51e17688ff0682 0x1c7c55781d10521 0x1b4446883330e52) (w 0x1324148c34111fe 0x7f444f8375028e 0x7bc47f808505da 0x2b8c6b389c8828f)) (q (w 0x1a643568aaf09c2 0x9cc4a0829105a6 0x82c01b889f06ea 0x8ec12681470f52) (w 0x21402481ef0492 0x115c45c820f0c12 0x15344e4414791fe 0x1c7c18c873d0a2a))) (q (q (w 0x7d41ba8707155e 0x2edc2af873c84e7 0x139c36e88010f8a 0x274450b82608523) (w 0x18bc406880307b6 0x7d41ba82c50dba 0x13ac0e8805a84c3 0xa4449a826109c2)) (q (w 0xcd437989370216 0x1ca446888e90132 0xb4c16c82d705b6 0x214360834104e6) (w 0x1b4400e88ff105e 0x68425c815c80b7 0x139c275893501f6 0x13dc49a426189c2))))) (q (q (q (q (w 0x24dc3b380c50a9a 0x17c1a084e104c2 0x21fc45e88e884c3 0x24d4148cd2d14b6) (w 0x23fc1a080c50256 0x23fc1a08290858b 0xcbc6068a7c8523 0xa4611682910216)) (q (w 0x1c6459786ef1579 0x1acc23445378da2 0x11a42c1851488d3 0x18ac14a81eb0a6e) (w 0x1dc01e83cf0b7a 0x49c196832f0136 0x195444f86d10b3a 0x24d407d812d01f6))) (q (q (w 0x200c50b87c50522 0x20043f385df0caa 0xb1449b821d0b3a 0x98436e880d13a2) (w 0x93c11686c1010a 0x17c02d889f0596 0x182426488ff0682 0x115c45c820f13ba)) (q (w 0x234202dc14711fe 0x4b617685b7059e 0x51c02d87a90992 0x234202dc93f11fe) (w 0xb0c69f414785da 0x3e435c839a83d7 0x122c31f867c841f 0x24fc4ee871f059e)))) (q (q (q (w 0xbbc38e894111a2 0x9ca130c8ff0b6a 0x54c07588b90e52 0xcd438f81d1127e) (w 0x1c744a086d111a2 0x2141a082611276 0x16c09182ef11fe 0x16c17788ff0a0e)) (q (w 0x19e4386873c84c3 0x1b9c165848b066a 0x24fc36888d10c8e 0x22e438e871f016e) (w 0x48c130889f1b46 0xd0447f805b05de 0x28457c87ba80b7 0x33c07680e909c2))) (q (q (w 0x1c7c0e8815302b6 0x18c09183410496 0x1e1c5654261816e 0x1b04130427389f6) (w 0x168c0fd4261810a 0x9a0fdc32b1602 0xd0455984a7045a 0x234405b429185de)) (q (w 0x26a05bc2ef04c2 0x76c5574261874e 0x132c15280430d1a 0x1f14360888d17da) (w 0x2b2c28a895c8087 0xbf44d1871f1006 0x1b7428085148587 0x57411684b8858b))))))) (q (q (q (q (q (q (w 0x4b43ec805f049e 0x1f6217ec341104e 0x51e02f8063028e 0xbf628b82fd007d) (w 0x257203cc65500f1 0x1f9c4008acb058a 0x90410e80790bbe 0xb4c34582d711de)) (q (w 0xbf203cc6c10682 0x51c1a085170342 0x274417d81ef0e3e 0x3944ae82c5101a) (w 0x21436082c3019e 0x1c1c05b837700b6 0x1e602d808500f2 0x1e438f85110b29))) (q (q (w 0x18c04d40798092 0xbf6304803e858b 0xcae483871d12e1 0x23041958079120d) (w 0x1e4443439b841e 0x241c20383ed00ba 0x230420287750656 0xb3c01f405d841e)) (q (w 0x15ec5a48620880f 0x101c12c88310c12 0xcac48383410a3a 0x83c460821300be) (w 0x221c03a808f10d6 0x57420287750736 0x221c43589cb1a5e 0xd04047805d0736)))) (q (q (q (w 0x17602f84050eea 0x184155832d1a59 0x1a6435583410c2e 0x241c03c888705fa) (w 0x83c46084050eea 0x17602e832b11a2 0x230203ac9cb0b41 0x1f64144820f816e)) (q (w 0xcac383890700ba 0x25ba02ec4050eea 0x8a41008147082a 0xd0402e801505da) (w 0x19f202ec32b0da2 0x23416781a70b92 0x1cd421388d11902 0x20f41a0860b07ce))) (q (q (w 0x1b440348337069a 0x79c3ec42ab8656 0x2344355869905de 0xd344b782ab0bb2) (w 0x1a43058337148e 0x176195834100ba 0x10c40f3c71f0a35 0x241c35583f1069a)) (q (w 0x8c2155c0690656 0x234420885d9069a 0x25bc19583410556 0x1384260895c8557) (w 0xb0c55786f5019e 0x1a64169890703ea 0x17dc17188c10d5a 0x1744b582ab126e))))) (q (q (q (q (w 0x75c165896e8587 0x208c13e82c3114a 0x101419586d10682 0xbbc17687d90556) (w 0x229416182cc83af 0xbb43ec81d718fa 0x1b441a086ab05de 0x75e15584050656)) (q (w 0x2340cfc19f12dd 0x241a13ec32b11a2 0x96401982c38e3e 0x2341a0896f104e) (w 0xb3c4b7403380c6 0x2344031834114a2 0x108c0ba42cd8656 0x19f44f886bb0c36))) (q (q (w 0x54c0e880b50a3a 0x92c62980eb0b42 0xd043ec8a150246 0x25bc41380630da2) (w 0xcc19588d1011a 0xcac468805d059a 0x824107403384fa 0xb2463e82590fb2)) (q (w 0x18c13e8033081a 0xaac0eb88d1011a 0xcac38389070682 0x1d603a832a83af) (w 0x324c50d840d0fb1 0x1b440c5814711a2 0x7b2107c32b0682 0x34cc3e9427d8d76)))) (q (q (q (w 0x230412182e31b1e 0x1b9c18d81ef03ea 0x7442f187d88557 0xb8c4688cb500c6) (w 0xcac1a088c10486 0x1e437a85888487 0x241c1a082ab0486 0x1622155c9370656)) (q (w 0x2304566807907a6 0x9040f78d3511de 0x541768229025a 0x241c1a0871f0556) (w 0x17fc2ce85f30656 0x183449b805d12d6 0x4b2155c1d712de 0xe3414941fd83fa))) (q (q (w 0x1f6444381eb0ea2 0x191c05b8079028e 0xd0438f82430dce 0x7f41658707120e) (w 0x62c3ec40b78656 0x7f405b823b0416 0x17fc30682ab114a 0x1b441a081d712de)) (q (w 0x86c05b41d78656 0x25bc1a082cb0026 0x2134452832b028e 0x1f410c401383ae) (w 0xfda03ec43f08be 0x2de00583f3164a 0x19f44608b231599 0x1f40f7823b0412)))))) (q (q (q (q (q (w 0x167405b845f08aa 0x23bc11880630592 0xbbc125818b11a2 0x241c1a088a50026) (w 0x1744b5832b0da2 0x25ba009c1d7079e 0x117c11d82390cfa 0x234403180b708aa)) (q (w 0xd0402e832b05de 0x3b44f841eb83ae 0x8660b4896e83fb 0x5d40f581fd07ea) (w 0x28fc03180b7087a 0x48c125807511a2 0xcac1a0800b05de 0x32d203ac1d700ba))) (q (q (w 0xd0410c40b78d6a 0x2340eb8075109a 0x2e20f5c32b11a2 0xb0c44381cf0916) (w 0x1e6195890700f2 0x25bc03c80b71181 0x23440f58033047e 0x51c118801304ee)) (q (w 0x1d41e380350656 0x17d4566403383ae 0xbac46088ef03ea 0x8c42ce803305c6) (w 0xf3c02e896b120e 0x1c42009c01303ae 0x105433888230d4e 0x95412786d1059e)))) (q (q (q (w 0x62c0a3884d12de 0xcac36883410026 0x324c0cf401383ae 0x8a419583410da2) (w 0x2302019c01305da 0x10540f78d35159a 0xcc2ce85f512de 0x8a40a3824111de)) (q (w 0xf3c009801505da 0xd0402e896b03ae 0x4e19586d1120e 0x83c477836b1149) (w 0xd0417682290482 0xce009832b120e 0x230444383871149 0xd61b4836d06d6))) (q (q (w 0xa6c14e846119b9 0x23f403b820b1a86 0xd9c452844516f6 0xbac46886f30752) (w 0x49c019826d0fb2 0x4c01a88ef14b6 0x1761958341120e 0x1741ba87a71181)) (q (w 0x4c019803511de 0xd04483832b0da2 0x2e4c697809a8027 0x294c0e983a5145a) (w 0x9dc1ba837901ea 0xd0436b812b1452 0x1c740e3403386ce 0xd0436b812b1452))))) (q (q (q (q (w 0x296c1ac815314ba 0xe9c1d2809b00c6 0x1b5c1a0812b1142 0xddc38e88ca806b) (w 0xd040958a5b006a 0xa446a088e6806b 0xd44598a5315f2 0xd0436b812b1452)) (q (w 0x3452d80fe806b 0xd0401980350e3a 0x300c05f400d8256 0xa446a087ea8067) (w 0xdac0198d4514a6 0x341a3836906da 0xd0436b812b1452 0x35043fb400d86ce))) (q (q (w 0xdbc60c88990522 0x1b5c0958a29068e 0xee2019c00d0682 0x244404d806306b2) (w 0x228452d83a5074e 0xd0445a803311ca 0xce00686d70256 0x3401986b51a8d)) (q (w 0x296c0ba400d86ce 0x325c0d4853b0b0a 0x4ac2538027019a 0x9e1a081570a22) (w 0x12401380b70fed 0x345c11681570a26 0xb8c3128be114da 0xd0436b812b1452)))) (q (q (q (w 0x226403e83ee8067 0xf040f781f5007a 0x23fc485859d07a6 0xd647282d7120a) (w 0xd601a841d0c2d 0xd64054808514b6 0x2644ad82310166 0x54c00686d71566)) (q (w 0xcc45a80e50a26 0x17c0ac850d120a 0x270a01ec12b0682 0x1c1441a80910c6a) (w 0x2b412789af0426 0x17c1a083291436 0x1761ac86a70d32 0x15f402e80350661))) (q (q (w 0x204c04d83590152 0x12404284df034a 0x144c0a9800d0dae 0x241401988b501ca) (w 0x1ab402f81590a1a 0x34b443c803d05d6 0x243a01ac3410256 0xd401ec6ff0bfe)) (q (w 0xebc65e40358256 0xd4047809519c6 0xd0402f81590a22 0x12401340358256) (w 0x55c11682310a26 0x1fdc1778aed0386 0x1b5c0958a29006a 0x15c20040278682)))))))) (q (q (q (q (q (q (q (w 0x1fbc3d1874108da 0x7cc08f872d0e4a 0x16f4146861303ea 0x1d4c4d685df13e6) (w 0x16743dc87bf0fce 0xd602683d315c2 0x292438289af1221 0xd044878a670e36)) (q (w 0x17648581990d62 0x26c042809d006a 0x138428881510362 0x23fc0248ae309be) (w 0x23ec414812b0272 0x1b5c0e184a70176 0x2bb4118822d043a 0x241407488790682))) (q (q (w 0xcc45a802701da 0x172c1cb40758026 0x1e63058259086a 0x7d40fc81f300e5) (w 0x1da44d483011b3e 0x17843f687e913a2 0x1e448585f50b3a 0x2d41fc88e509ee)) (q (w 0x1c2452d809d03a2 0x6cc4ad80b309b6 0x1a4319851309fa 0x8c443c890500ea) (w 0x70c07480ed043a 0xd041778aed094e 0x20a400686d70256 0xcc45a804d11f6)))) (q (q (q (w 0x1ce0098027019e 0xd04059821b121d 0x6940b4890e80eb 0x1d404c86ad09b2) (w 0x144c01b86d70256 0xd0402f8633004e 0x1ab40248ae280eb 0x4ac1a080990e6e)) (q (w 0x1740b1803480f3 0x12d43e187690302 0x296c27a849311ca 0x2741ac81d115c6) (w 0x96404d80490be6 0x68c10e822d0462 0x6cc03c8b350166 0x20a4006813902b6))) (q (q (w 0xdc02f80cf11f6 0x3ec48280f310f2 0x23fc01988b5004e 0x28a403987f700ea) (w 0x4c1a086d70256 0x23fc1e98a00801b 0x22d40268075010a 0x1fdc07d89050066)) (q (w 0x1b5c0958a2900e6 0x144401380cf0682 0x17c02e8013001a 0x3cc00685110066) (w 0x4ac51480730fee 0x4c01383410dae 0x1c6c2b38910806b 0x1ee43f385df0caa))))) (q (q (q (q (w 0x1760268ae10b3a 0x192c671857f1385 0xbfc2ea823f0062 0x1744858cf31a92) (w 0x1a643538c9f043a 0xd404c83310d56 0x53c01e8049010a 0x1d447f800d0a22)) (q (w 0xe407d8879120a 0x1cc3fb80f3006e 0x28a401988b5004e 0x4c1a086d70256) (w 0x744671400d8e3e 0x273c26c802b0ae2 0x264356800d0a22 0x4c36b812b0682))) (q (q (w 0x744194895a804f 0x4ac1a0802b166a 0x4c28880270dae 0xc60e8815a8057) (w 0x1245c2403380c6 0x256c04d83830362 0x2acc11682310066 0xd04288802b139e)) (q (w 0x9c00986d70256 0x1a1c1aa400d801a 0x5842cb4013869e 0xec0d3402782ca) (w 0x146c31b402b8bb2 0x2f4021403380d2 0x203c0858b15003a 0xbb419888ed1a02)))) (q (q (q (w 0x1b4446888230c2a 0xd0418d891912ce 0x274440087c5001a 0x7602686dd101a) (w 0x1aac19883bb1155 0x130c1a088d11046 0xd611885ed001a 0x13044008c130039)) (q (w 0x52c277858f07f6 0x21402d810b028a 0x1a6435687350662 0x234441180350316) (w 0x341a087070da2 0x18c02f8069009a 0x26c0328030803b 0x303a018c32f056e))) (q (q (w 0xfe41a68b390bda 0x17ac20285da806f 0x110a01cc4510ada 0xb201dc5af0e5e) (w 0x1834019402d8912 0x26c0168a14807b 0xb63068827034e 0x10e00085150a41)) (q (w 0x16e2d886270d5d 0x12a02ec6110b7d 0x1bc036804b85ba 0x5cc28a84aa80cb) (w 0x193c0f2872f099e 0x6c40ef81e9002a 0x1374307865f0e1e 0x1c0c37484490c06)))))) (q (q (q (q (q (w 0x150c2a588ea80e7 0x5ca03ac70500e6 0x1c7444c40798362 0x145438f889880fb) (w 0x266502819c8123 0x48c28e812902a5 0xcfc6a7830d18a6 0x1eb409688ac8153)) (q (w 0x18c04c80a91b1e 0x320446886b5016e 0x34261871d115e 0xcfc25682e31132) (w 0x22b204cc8930292 0x22bc0bb80a99092 0x52419f88990e3a 0xcfc19a81231a9e))) (q (q (w 0xb8c38e88af0da2 0x2a2056c8990292 0xcfc0c581771a9e 0x1c7445786d10292) (w 0x146c01840a99132 0x5dc05680a90e3e 0xcfc04c871d115e 0xc644988990292)) (q (w 0x22ba04cc5f1052d 0x24445140a98e3a 0xce2018c031015b 0x20ac18a80fd13ca) (w 0x1a7c35d82e3067a 0x2e6352849f0946 0x1e7205dc0c903f5 0x17d44568035059e)))) (q (q (q (w 0x35c07380ba817b 0x20343f389d1162a 0x2142c78aaf1002 0x207c44f84050eea) (w 0xbdc44c8a531136 0x130c018889705ae 0x228c0a4800d09ce 0x20f205dc8a90122)) (q (w 0x1a419b834d03ce 0x22bc36888a90176 0x3426188990e3a 0x2ee04888a30292) (w 0x1b8c21b83d70965 0x167439687f90dca 0x27444d4818f01ae 0x203440181ef03e6))) (q (q (w 0x2f436e8aaf1002 0x13444d881f00d2 0xc416b8495149a 0x2f60a4800d09ce) (w 0x1b74122817f1159 0x2f444f84050bf6 0x3426184e70176 0x228c38e8149115e)) (q (w 0x207c44b8a530122 0x2264018804d05ee 0x2ee12080a88123 0x2f61a082eb0462) (w 0x2f40ca821d0175 0xd0404882eb1132 0xb445640bb801a 0xbdc4688c81011a))))) (q (q (q (q (w 0xd0404882eb0062 0x2ec44f80690b6a 0x2f600684c3069a 0xb6416d80251a99) (w 0x9617d8c3f0ee6 0x2a644c80bd0151 0x185405ec9c11159 0x2a42f682310be2)) (q (w 0xd0404880bb113e 0x291c10987ac8153 0x62c30a806318ae 0xd0405e40bb8682) (w 0x29641308330817b 0x1eb4100826a817f 0x2fc09381230136 0x1a743488061017a))) (q (q (w 0x22a41a080910176 0x2a44548b690152 0x226417e803080c3 0x185a018c0a91152) (w 0x92c46887ad059e 0xc4456807d115e 0x2a445480610452 0xc604882eb0682)) (q (w 0xc601881490159 0x18610e8b9f0461 0x1f6227844d0835 0x88a048c2450b1d) (w 0x308c4f940a98abe 0x112c44940ad8bea 0x229435a84e7092a 0x23ac035835d0e0a)))) (q (q (q (w 0x150443885430a96 0x228c45683190e3e 0x225438e88af005e 0x183444f40bb8062) (w 0x157c2b982231542 0x2f62a5854311d6 0x5ec400878f0025 0x22a43698ab10dba)) (q (w 0x18a412d81df040e 0x2f45e687150d3a 0x196c45284e7092a 0x1d4438838f06ba) (w 0x1c0c2a0870111d6 0xd1c36285430a96 0x228c01888950726 0x2ec1b383bd06ce))) (q (q (w 0xc6445688af005e 0x22541c9871f0e3a 0x76c13140bb8062 0x126407184af06a2) (w 0x12cc25d829f0d0a 0x1e3c4d48a170642 0x1b7440088031372 0x207c4548d6b0bf6)) (q (w 0x225416e86c51136 0x2f644f84fb0062 0x8446798949049d 0x26e4190821d0686) (w 0x1d41c78acb1002 0x2f431c86b10e0a 0xe4c16e86c5113e 0x21c415e8031112a))))))) (q (q (q (q (q (q (w 0x22bc0a486e90c22 0x228c1a3891b0e3a 0x196c2428678817b 0x22bc05e88ad00d6) (w 0x14542a088eb0e3a 0x2ec15e85430a96 0xd0c1a940bb8e3e 0xc4c47540bd81fa)) (q (w 0x15042a1854b071e 0x22a435886091432 0x2cc00040bf915a 0x1534311848508ce) (w 0x139c27d88a5113e 0x32627085151146 0x1b74064854300d5 0x22b445780bf0bea))) (q (q (w 0x1b1438f871d0632 0x2ec3cc8805068e 0x1d205fc031112a 0x153c01c806b0d2a) (w 0x22bc30180210a9a 0x87438f871d0632 0x1b143ca89b90642 0x225405d839305ba)) (q (w 0xe605f88ad0062 0x229444985f3188d 0xd7434886b5116e 0x1ac47587050cb6) (w 0x150443885430a96 0x1c7437688ad115e 0x1d601c88970e3e 0x369c475835d1149)))) (q (q (q (w 0x1e143e085430a96 0xd9c6ab8d7101ca 0x22542a0887100ea 0x1c7445788ad0062) (w 0xc638f8039112e 0x1c7c01885151145 0x2b942cd87aa8063 0x112403540398b7a)) (q (w 0xc6018889880eb 0x160a05dc9ff0c81 0x17205fc53b0356 0x10742e7405d83e6) (w 0x3263598a690b52 0x1814066cd03091d 0x84445a40e78952 0xd9c2fc80f59896))) (q (q (w 0x243a07dc1ef11fe 0x3242e380fb01ce 0x155c47f85150a02 0x17cc07a40c994d2) (w 0x3242ea8c3503de 0x14542808a690b52 0x32647f83670d66 0xf8c35b841f121d)) (q (w 0x3d453280c881eb 0xa0c33981848193 0x2b940fb81f10c5e 0x1efc3b489ad1ad2) (w 0xf4c27d84bb0f86 0x313c12f867281eb 0x22da07dc3730dc2 0x236207fc6030ada))))) (q (q (q (q (w 0x632093c6d10d9e 0x26a42fd83d31786 0x16420a2c62f0c5a 0x195c18b87f10aca) (w 0x24ac2ee82a50ac6 0xa8a0a3c59d008a 0x66c15f4149854e 0x17ec08c414b8996)) (q (w 0x11438e82448233 0x53e2ce88010fce 0x133424d81130b2d 0x16aa089c3fb08de) (w 0x362c31785990296 0x1142ee85bd0826 0x1f143f38a170eda 0x17ec40088031016))) (q (q (w 0xfec277859d0d82 0x7c4277871f0dba 0x1b042ce85dd054a 0x11658083fb0bf6) (w 0x29ec3b6880b0b1d 0xfec27785fb008a 0x13bc36080ad0562 0x1140fb80ac808b)) (q (w 0xd5a022c4ef0d82 0x2ff2056ca7502fa 0x31c083414b9622 0x56c0aa86af0616) (w 0xe5426884d3099e 0x181c04680af0b0e 0xcc2b8834c815f 0x16a400080af0136)))) (q (q (q (w 0x4a4660865b0952 0x150c2a582af1386 0x145433e86750a82 0x66428d8a19090a) (w 0x1c42019c6070d62 0x342c01840af855a 0x1f9c10b8d5c818f 0x41e36383fb0f8a)) (q (w 0x54616e83a114e9 0x18a415982690765 0x55e34986950c7a 0xf20b0c1290001) (w 0x15044414175869a 0x12fc37b41778a96 0x834018417b8942 0x6063648c1a82fb))) (q (q (w 0x1d920c2c37b1929 0x62e33486b11afe 0x36220b0c48502c1 0xa84009418f8d82) (w 0xe744dc878f143a 0x18d432284b68027 0x21bc360817e833b 0x140c434419f8d7e)) (q (w 0x67c201885f0bf6 0x1afc43786c10ada 0x67e43686c310ca 0x820d2c5eb0d99) (w 0x18ac03f41a78a9a 0x1a043df89ad0b7a 0x102c3b2886907a6 0x69c25686b50cfe)))))) (q (q (q (q (q (w 0x1b9c36086c310ca 0x13442986bf10de 0x6a63228d10834f 0x1b9c2f586cb01fe) (w 0x34420d5c56d1a26 0x218c24f83990aae 0x344c0d5885f034e 0xb8c436856d0d6a)) (q (w 0x67c429886f10ca 0x13435f86c10d86 0x18d40d4419f8d7a 0x69e2b68d130102) (w 0x5fa0d4c54b1a21 0x5fe20581a7080a 0x15c20d807d08f9 0x1c9404e87b70e82))) (q (q (w 0x2f4401c8833023e 0x26a450b876d10ca 0x7cc401880b048a 0x13ec37a8acb03f2) (w 0x205c42d851510c6 0x1242fc8707033e 0x1c7c373840b02fe 0x1454431403990b2)) (q (w 0x1c7c01c804987a6 0x3154139403990b2 0x1c14427886306ce 0x18fc35885410a2a) (w 0x1b9c0bf803910d2 0x344201cc8590e3e 0x150c2a587050582 0x1c1c31f86490a2a)))) (q (q (q (w 0x219202bc6b50dce 0x152c0228d1106ba 0x1ad433080310a86 0x19142a18d1080fb) (w 0x21a40bf807d0c6a 0x1c7c01c885300ae 0x21a402486d110b2 0x1c7c01c885300ae)) (q (w 0x6a201cc6d110b2 0x1bcc32840498a86 0x2a8c024405786fa 0x1fa03ec86f090a) (w 0xd74024409d9596 0x1f42f986dd171a 0x21bc373809d10be 0x1824434407d90c6))) (q (q (w 0x19843828073048a 0x112c03e88530d6a 0x12543738707102e 0x217c42c86c309ca) (w 0x18d41ae88650c1a 0x213c28a88630092 0x2152039c5f30a82 0x183442f80730072)) (q (w 0x1ce24083d48073 0x4242fc809110d1 0x2f34272869d0d22 0x1d64242857310be) (w 0xd7455180ff10ca 0x145402488630c6a 0x1c1c37380390a96 0x26a45b64039902e))))) (q (q (q (q (w 0x1c7442c40498976 0x1f6436803910de 0x1232048c3890061 0x2ecc439409d88f2) (w 0x7c53884b501ba 0x5fe1f08c0881ff 0x332a0cfc117117d 0x77c15487150ae6)) (q (w 0xa64324820704de 0xc6432d86290d62 0x30c0ae41a78b52 0xe4c53040c382b6) (w 0x57600688ce82b7 0x132a0d4c2650061 0x34424e80c10f96 0x3202060c2e102c6))) (q (q (w 0x281400d416385c6 0xfc46441ab9426 0x8dc48741c3921e 0x6b41c18490838f) (w 0xaec26b809b0002 0x188c38789990a96 0x3428886cf0a9a 0x17cc52b41cf92de)) (q (w 0x2541688a511372 0x4dc656801b0646 0xe0c06180f90216 0x238401f88c908ca) (w 0x25628d8069121e 0x1b742af85a504f1 0x26e43b78801176e 0x4dc19182890f1a)))) (q (q (q (w 0x21b401f88c90216 0x139c36184c3003e 0x23dc470839305ba 0x10b42bb87148187) (w 0xd3415782ad1812 0x89c2a2824f13d6 0x3e4075830d0036 0x4a40e580c302b2)) (q (w 0x80c034851b012a 0x1b0c261803f1192 0x238416e839309ce 0x7c4368425039e) (w 0x2594487871d130a 0x1e2204ac8f70a2a 0x30e30183bb0d56 0xaf418a814d049d))) (q (q (w 0xc8451986a1043a 0x157c4dc879b09ae 0x163c1118801101a 0x223c1b68da50186) (w 0x130c01f88c9038e 0x243c1c982dd0d86 0x15d413c40c38366 0x363c4be81ef0dea)) (q (w 0x7440e580c30512 0x232435a88f70252 0x10940e78495007e 0x243c470801f10da) (w 0xf740a288028187 0x25f467481ef0dba 0x223c42382891b1e 0x80c01886b5038e))))))))) (q (q (q (q (q (q (q (q (w 0x11d400d40eb927e 0xc544dc82e70646 0x27c36e80cf1002 0x24fc35a897d19d2) (w 0x6a04fc0eb1b4a 0x6e173830916e6 0x6c18a80cf0969 0x26e44d483230216)) (q (w 0x7c43688011006 0x125427386c30d6a 0x36941c982dd12ca 0x8ca00dc03f1192) (w 0x27c00d86dd0a86 0x24fc06180eb1b4a 0x238416e8393012a 0x139c361803f1192))) (q (q (w 0x1c744c28425039e 0x243c00f886d11ee 0x16a00dc51512ca 0x8a42a184410956) (w 0xc6c35a8da50fa6 0x178c17180b70da2 0x58c468812900c6 0x73c261801b05c6)) (q (w 0x1c744368985084a 0x232428a8965003e 0x129200dc90f007e 0x6c1a1886d003e) (w 0x6e487803f1192 0x21b41a185d70355 0x1ad428a8965003e 0x6c02dc03f1192)))) (q (q (q (w 0x6e487871f121e 0xc5204ac9a50ff5 0x1c7c02d409f9ac2 0x243c01f88c906fe) (w 0x1bb41af401b8036 0x16e3678310807f 0xc2061c3810061 0xb2c01840eb8412)) (q (w 0x4de164803081f3 0xc20a6c20b0061 0xa6c01841598c8e 0x71e14a80308357) (w 0x9c20e5c27704dd 0xe3401841cf84ee 0x74e133803083a3 0xc20ebc28b0061))) (q (q (w 0x2dec018407780ee 0x77e13b8aaa83b7 0xc20f2c2771235 0x335401841e7840a) (w 0x7ae3b5803083d3 0xc206fc27701bd 0x163401841898312 0x7f611e803083f7)) (q (w 0xc2101c27f0061 0x1d2c018420587fa 0x2ae0558030840f 0xc2058c0b10061) (w 0x85401842099102 0x83658480308417 0xea107c2b50061 0x9dc016403b84ee))))) (q (q (q (q (w 0x55e0ab8030805b 0xc20bdc17b0061 0x41c6bd403180ae 0x15e24a859d07a6) (w 0x85600b800f0f8d 0x215203ac07514d1 0x85e46788d7003e 0x86624c80d50969)) (q (w 0x86e026828f10b1 0x32a113c5431385 0x182466040cb8d8a 0x85600c82148467) (w 0x1042ec802b18dd 0x9d40e3402b811a 0x217c00f8934838f 0x151c2ab8214846f))) (q (q (w 0x8ee07c84668473 0x964e88a170049 0x34608780d10275 0xc6425b80f9041d) (w 0x1ad438286e90dd6 0x223a048c1590122 0x46c25a420f807a 0x41c59c819b0b46)) (q (w 0x21fc69280850446 0x1094360887b1036 0x26a440087c50da2 0x139c44889951006) (w 0x213c43a800d092a 0xd341078879003e 0x7c427800d0986 0x1c7c43c871d10ea)))) (q (q (q (w 0x4b4447408590f2 0x4b619f85e28237 0x4b43e981ff0235 0x58c468812900c6) (w 0xb8c35a8425016e 0x21e400f884f067e 0x2144398a8910ea 0x18e43c871d1122)) (q (w 0x150c0bb8233111d 0x274460e86b103de 0x2160318995101a 0x119c273814f10fd) (w 0x6c1ae80f9110e 0x34c42a1854b1106 0x17d438e88910d82 0xb54042888b138a))) (q (q (w 0x18c4ca880d13a2 0xf443f406390f2 0xd3436984e7029e 0xd7432d888b110e) (w 0x152c441888f034e 0x213c36087050a86 0x22444ca8425003e 0x1ad443c84ad0e3a)) (q (w 0x220a031c06310e6 0x18c31a86450a86 0x2161bf83c280c7 0x212031c063111d) (w 0x1c7c03140858686 0xbe425d406390f2 0x21fc27d86f507a6 0x56407c80090082)))))) (q (q (q (q (q (w 0x26a4031819306ce 0x21443989951006 0x1ac4445884f068e 0x21e400f871d1122) (w 0x28741c8803e8013 0x223a01fc21d0bd2 0x83444740098012 0xd1c04281930012)) (q (w 0x18c43c801f109e 0x363c1058d848013 0x35bc07586b50686 0x18c1b3800903ca) (w 0x2643c801f109e 0x1c1441a852f1b51 0x1c74448888f0042 0x18e43c8009084a))) (q (q (w 0x7600e8137049d 0x3ae118834111a2 0xc8410e8463111d 0x7bc07588750726) (w 0x26e44e884211502 0x22444ca8801101a 0x21e400f871d109e 0x21cc445804d05ae)) (q (w 0x1a5434c86b50d62 0x18e43b800900c6 0xa840b386e506a1 0xc8411280870026) (w 0x26e416b804d0726 0x7401a40138f1e 0x4c43a82310682 0x47c00387630eee)))) (q (q (q (w 0x2a0406b81ef03e6 0x200440689d10046 0x1c744278891132a 0x206c43c8047003e) (w 0xbdc1b3800910f6 0x1e031887705ae 0x1c445804703d5 0x1e031800905ee)) (q (w 0x1f3401b81ff0075 0x4ac09184e70d86 0x1894118800d196a 0xb8c19f8235011e) (w 0x213c39186b50012 0x2ecc38e8891003e 0x1f14031800710e6 0x21fa009c9951002))) (q (q (w 0x18ac03481ef07ba 0x17fc03f822f04a2 0xab4099888b0686 0x19941d98009021a) (w 0xc84447821d021a 0x21d4362839305ba 0x265440089b90026 0x213c21288770012)) (q (w 0x2ecc38e8891003e 0x1e031800710e6 0x2244447815900fd 0x1bb4004812f0e3a) (w 0x21cc4ca880d13a2 0x1c1a3884f010a 0x14d2009c879003e 0xdd417d81ef176a))))) (q (q (q (q (w 0x4c44586b103d6 0x213c042887305aa 0xd1c0048879003e 0x265440689d1000e) (w 0xea4335888e8027 0x21d4004871d1122 0x1e43c80070026 0x1a404c80ef1049)) (q (w 0xbc44240098be2 0x1162003c879000e 0x83404840138c1a 0x22011c6b5003b) (w 0x150400340098c02 0x242988592805f 0x183436586010806 0xba004c51300d2))) (q (q (w 0x1e7a017c22b0e36 0xd60fa88ff0bf6 0x146c2e08a8b120d 0x1b742fa871b0012) (w 0x1e144d187c11006 0xd402680690efe 0x1dfa01bc71d01ca 0xf3c1e0403b934a)) (q (w 0xb5421a85f50b3a 0x57430680690012 0x13dc2738485120e 0xdec01a803709c2) (w 0x1c74487802f01ca 0x1ee2017c1f50456 0xc7461c86df020e 0x17d4273822b0da2)))) (q (q (q (w 0x51418f40358b3a 0x10cc0bf8c5a806f 0xfac08440638856 0x1fe34c86ab0b9a) (w 0x1384273866d0fb1 0x2b92042c3cb0792 0x11ac0d3896b028a 0x20ec38384ad0c6a)) (q (w 0x7450b802100b6 0x21e373870f0d22 0x2462a1854b19b9 0x1c0438d631181) (w 0x200c4e885410122 0x1c3c0938acb101a 0x21e373805b0042 0x2662aa857307a9))) (q (q (w 0x191403940d78c6a 0x1b9c02d80d719ba 0x242039c54f0aaa 0x121417a86e700b6) (w 0x1cc043890681af 0x16c06b893709f6 0x3d448540738dce 0xd9c47d882907fe)) (q (w 0x11c1a1809e810f 0x75c0e5854103c2 0x2cc314804306b6 0x11ac34e86a10d22) (w 0x102c02d870f0e2a 0x50c55185f300e6 0x10e37386350cf2 0x16e31a865b0131))))))) (q (q (q (q (q (q (w 0x23fa04cc0a11209 0xe410b801f0116 0x26403986d10042 0x1c3c34e862906b6) (w 0x145402d871508d6 0xe632d86e70c6a 0x33c3b68c0502a9 0x17e436e8ab11016)) (q (w 0xecc0d6835d0ebe 0x1cf41fd84e508ee 0x91c00084850072 0x264039869b0da2) (w 0x1c3c34e862906b6 0x18d428a871508d6 0x1b9c02d80210cb6 0x1161e980448073))) (q (q (w 0x1cf2039c23711fd 0x2a8c04c80430c1a 0x18a41ad80390af2 0x1c3c38a846b0d3a) (w 0x196c31a851500b6 0x152c11340398dce 0x2efa02dc0390087 0x53c3e483270422)) (q (w 0xf343f586b50dba 0x3c00b85f9188e 0x152c0bb80910032 0x144439e875f0a86) (w 0x16c00f807d0a36 0x842708039095a 0x145404c408b8dce 0x65a045c8190116)))) (q (q (q (w 0x65a04cc0390472 0x26601c80990a2e 0xc41bf81cf1aed 0x1ec42258a3105ca) (w 0x5c00c86e70752 0x27e35883028063 0x1b4402b87c9064e 0x17e41e680311332)) (q (w 0x640078017092a 0x15042a581770122 0x146c288873d0a86 0x264256801f00fa) (w 0x1b9c01084e10072 0xe4021808b011e 0x10e42ce87c8803f 0x112c39e8a310376))) (q (q (w 0x1ec410a84950a36 0x5dc28a8091102a 0x138401c85430a96 0x16c37380210ebe) (w 0x1c5430c86d10caa 0x1b9c00f86230e26 0xc602287c8803f 0x1eaa00fc533003d)) (q (w 0x3c00b83cd0792 0x1b9c010854f0032 0x3092022c6450072 0x150c3e4405b8d82) (w 0x22e322863f0072 0x22c02dc5f500b5 0x1f6204cc0450c56 0x5c27380850d9e))))) (q (q (q (q (w 0x150c0cb8019001e 0x28632280390a2a 0x5c10a83c90079 0x150c01ec019001e) (w 0x2b9439e40b38072 0x1b9c2a78547033e 0x1ed4572880e81af 0x640078017198e)) (q (w 0x200c50b80b301ae 0xe404c81f50dba 0x17d40ac86450c56 0x11436080a10116) (w 0x1f22021c0390086 0x17e402b866f186a 0x5840948cc70002 0x21426a86630122))) (q (q (w 0x270c10a801f0e1e 0xf241e683c70796 0x20540078019002e 0xe42a180430a2a) (w 0xc2022c6e70042 0x3c00b83cd0872 0x112c518801d0032 0x20542738177092a)) (q (w 0xc401e8cc68063 0x1b4436787b10122 0x270c01080450d22 0xe42a186e70a2a) (w 0x155438583d48043 0xc601085730086 0xf633180af0cf1 0x153466e84950151)))) (q (q (q (w 0x36fc6638515102a 0x1b9c0218031007a 0xf2401085550ae6 0x5c00c800f078e) (w 0x150c00f89c3042a 0x152c02180810072 0x3741bd81ae801f 0x313c12e8026802f)) (q (w 0x384458401986a2 0x12a200fc4ff0ff6 0xefa010c4850bd6 0x9e1e983d707b2) (w 0x18d421f85a9013d 0x24cc4d28aca8063 0x2f24292403981ca 0x5443c887bd0e9e))) (q (q (w 0x2b940f8827b0c5e 0x13ec35f8d690232 0xf4c2ce82dd0dc2 0x38c028872a807b) (w 0x9ec31780fb0032 0x3d200cc3d30dc2 0x29c229404381c6 0xa1c021804b01f6)) (q (w 0x544032801907a6 0x242a00cc2dd0742 0x7c03e40438e3a 0x8ac35f802f03ea) (w 0x4a42888838805f 0x1c0728a02808b 0x13ec1e986bf0a82 0x14b2025c00f0456)))))) (q (q (q (q (q (w 0x15e33980518ad2 0x7c431781210f72 0x12543f08bf30966 0x20637083d30b3a) (w 0x19400c827b08a5 0x1dc423b80ad01f6 0x1f8c3ef86790f1e 0xb1c32e87db0fca)) (q (w 0x1140ad82dd007a 0x1064040890702ba 0x37407180d500fa 0x2ecc04386e1019e) (w 0x74382836707fe 0x13ec02588b50d6a 0x23ec41488ff07a6 0x145402181bf0e3a))) (q (q (w 0x31e430886350dd2 0x8ac2fe800f0456 0xbc45a4019801e 0xbe11580430e3a) (w 0x183436a403d837e 0x8ac25b8645008b 0x12e00c8485001e 0x12c31a823b0031)) (q (w 0x145402185f5007a 0x48201ec00f0456 0x17d451585bd03ee 0x12e41488fb0b3a) (w 0xb1c413857102c1 0x1f40ba851b08ce 0xf6402b802680cb 0x9e24a86e107ae)))) (q (q (q (w 0x9c025816500a1 0x1fe44d682e105be 0x12545eb87b90f7e 0x20a447d859d0d7e) (w 0x165a013c0dd0dc2 0x1bc34680fb0746 0x3fc5d5807100da 0x1e4c3b489a9030e)) (q (w 0x6cc2ee87ed0fd2 0x15c4031800107f2 0x209c33a81910caa 0x3c11584670c1a) (w 0x1c141b38541090a 0x9c483850f01ba 0xffc5d9806509fe 0x1afc30886e90e0a))) (q (q (w 0x16742fa86b5003a 0x1c7441488fb0086 0x114007822b022e 0x3c115871d1776) (w 0x145401e8019090a 0x8ac2dc85fc8003 0x125a00cc001001e 0xc200ec07d09fe)) (q (w 0x22d4072801d0066 0x15040038515120a 0x3c11585fd0b52 0x1ac40cc870506ce) (w 0x400c871d0c7e 0x422000c00f0456 0x152c28a85fd0042 0x1ac431f83b50022))))) (q (q (q (q (w 0x66000800f0456 0x1e5c3fa86010809 0x75c017837f0396 0x181409e86770552) (w 0x1c7402188ff0bf6 0x8ac0008021037e 0xda00ec019001e 0x9e27d89a9142e)) (q (w 0x1ba438285ff0039 0xbc103401d8002 0x17ec302801d0d6a 0x6fc38e88ff0086) (w 0x8ac00c80010042 0x3c11585fd001e 0x3c115819d0a2a 0x17ec20740018a86))) (q (q (w 0x6604a8aac801f 0x7640680251005 0x16ca010c549000d 0x19d2012c63b056e) (w 0x1c6c000402f819a 0x400d40338036 0x6c38f8000806f 0x10e0618006807b)) (q (w 0x2c403b814d0355 0x6f40c34045811a 0x44be405181ba 0x18e46ac40578e3e) (w 0x1c601e890480cb 0xeda03bc2130a51 0x1ba4032407d8202 0x106167804080cb)))) (q (q (q (w 0x78a040c0f90409 0x17fc1174085807a 0x22e3048130810f 0x4a048c2f10411) (w 0x1acc1014013859e 0x2662518508812b 0x14a04fc33d08b5 0x210c34140538c12)) (q (w 0x29e36381ba8143 0x32a054c10f0181 0x1acc0da40ad89e6 0x2ae09b80aa815f) (w 0xfa00bc4ff002d 0xb3c015403f8636 0x7e026801e8057 0x12058c2f30ad5))) (q (q (w 0x17dc0a340038006 0x2ce6918112800b 0x8aa060c50b13ad 0x1b4411540c38de6) (w 0x336367822a8197 0x8aa06ac6030455 0x15b411540d78752 0x3ae32d822a81c7)) (q (w 0x8aa077c6630455 0x15f411540f58b02 0x3fe1d8822a81f7 0x8aa083c3af0455) (w 0xeac115410d875a 0x44e333822a821f 0x8aa08bc7150455 0x1c4c11541198e22)))))))) (q (q (q (q (q (w 0x47e387822a8237 0x1a049c7070125 0x5ac003412182da 0x4a60b78006824f) (w 0x1a095c55b000d 0xe2c00340e981d2 0x4c61c28006825f 0x1a099c559000d)) (q (w 0x3cc0034137839a 0x4f60e4800681e7 0x412003c1d1000d 0x5e4041410582f2) (w 0x50e0bc855c8107 0x11a0a2c17903a9 0x3bc08c404782f2 0x3cc07487f6828f))) (q (q (w 0x3ce01089c281d3 0x3ca0a6c55f0235 0x108447240f38256 0x241a095c0070262) (w 0x1d4382414f9632 0xd9c493812a80eb 0x2fe05f811a8257 0x74c048812906c5)) (q (w 0x79c0bd40918086 0x35c08c41518946 0x56e289834c82ab 0x2220b0c03911fd) (w 0x40e1408981c6 0x4403d80e682c7 0x46000818b0c7e 0x2cc203dc2151385)))) (q (q (q (w 0xb7405640e785c6 0x5560658154815b 0x46202bc0571215 0x1e020b2c0cb020e) (w 0x9e2fd84fb004e 0xd7a0b3c1ff1b6d 0x38c08c416b8352 0x77c159811882db)) (q (w 0xb9435386a10396 0x3ac314416f85ce 0x19cc3728c4e82eb 0x1cd467d41778b7e) (w 0xd820bcc4bd07da 0x5aa093c043024e 0x49a0b5c0c3021e 0xcca093c0c3021a))) (q (q (w 0x41c19940df81be 0x32c06b833482f7 0x464075840882ff 0x26f419241878d5e) (w 0x1b1427981150dba 0x6602680188317 0x2420c8c21f03b9 0x35c0ed409185e2)) (q (w 0x30c08781468327 0x2460618090828f 0x5920aac0c302a9 0x37c1b241138226) (w 0x32c061815501ae 0x37e07f809a8187 0x2220cbc0e3040d 0x1b140ae40898462))))) (q (q (q (q (w 0x8b40bd419b8d86 0x2f1c07887f682f7 0x3c603e827d0196 0x2e2a0bdc0cb02f5) (w 0x5ac04d419d81fe 0x182021c043024e 0x4a41b041278caa 0x243c23987048253)) (q (w 0x5ae5d986b50632 0x53a03ac6b300e9 0x5ca0a7c4e109d6 0x3ac08c811f01fe) (w 0x13a44ea417394d2 0x67e48786351776 0x46408f80ff0b05 0x8403541a781d6))) (q (q (w 0x55a035c0070e0a 0x55e08c811f0362 0x692094c0d70251 0x17ac63241a581c6) (w 0x3540b641a981c6 0x5b403c811e82db 0x3ec03d407981c6 0x1c142a38bba81f7)) (q (w 0x11421d41ab8d66 0x4f404d40458242 0x7e44f94121826e 0x11403d413787b2) (w 0x64c02183610906 0x24417580d70252 0x55a021c0070632 0x1ac34880f301d6)))) (q (q (w 0xfc12940458632 0x2394034860d0d32 0x7bc4dc88ff0e0a 0x20041e9836706e2) (w 0x1b7450087871162 0x17d402684f701ca 0x45c06685828123 0x123c04689990232)) (q (w 0x29a407580bb0cf2 0x1c404a85470aae 0xc6418d80450122 0x65c01188b513fe) (w 0x48c01b02b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1974368),(1,38825129235623703467079932898611558949924265811972),(2,3991994021428528507722167613644032620240584720),(3,12683935772),(4,1085485721186410598),(6,12282175574),(7,1693418337856053321),(8,132506520715366),(9,132507124703377),(11,35667148984234000645333017),(12,3837305606288819126297),(13,240),(14,7646725942633327431491224695242758),(15,468421094047776793),(16,1794076),(17,16174719020),(18,8892375587506024210534),(19,35667038303780553504301062),(20,257522057164194992526507319301),(21,596756015529596146006288089233),(22,40047618260121967662090205043992100909),(23,72846562344937562622722145),(24,1085496718182219976),(25,127),(26,3732416491211249609238307312050196),(27,96),(28,31132976130364993710759965),(29,13909299924279444611092),(30,65),(31,767579650770341674125846044725),(32,132506990485649),(33,56524034259931308501598236),(34,8892150367933713186844),(35,851282596234371101),(36,3800425642685519921172),(37,7221102350691475307071520190603282),(38,974901),(40,85837312243827926678839308),(41,8892362067358742782055),(43,1867876),(44,1188989885118226436),(45,486445391383560228),(46,39048121122404051682412207356361359364),(48,108205613116006305171832933),(49,70126110225840185393356998),(50,130857656164522),(51,1085486270942593169),(53,137455328395292),(56,1736788),(57,116561655562312),(58,1126017017447972908),(59,129757741654149),(60,75566940609483754915545185),(61,128657491853464),(62,117110270763141),(63,71335183677954198863241349),(64,132506520780844),(65,918813498284212253),(66,3556974613),(67,1085468677011210342),(68,1085476374129393766),(69,1085493416559927449),(72,46246061634683033713303596),(73,1076488965479981159),(75,93091014735465544235196441),(76,7969952816526668505235),(77,11678236816),(78,2109620692289971016173861495947309),(79,9076883552392757444710),(80,65289853472986468395139220),(83,495452590436966473),(84,292180448849430019954954149907),(85,584378429263377550348047753260),(86,3837314614587988303897),(87,552185942911887824350616952980),(88,31240913386209110030558480051327212757677613563908),(89,31240913386211602475057159694135163161317279473680),(91,99517748945029),(92,117112149827765),(93,8892402629995179540524),(94,959377233696522393),(95,75566940487873372783362145),(96,9076798001594171465878),(97,56524071293059637711978541),(98,968391030155190375),(99,134156257812524),(100,1031441425340301367),(101,16577388670),(102,16577650814),(104,84628054391811776824156179),(105,1531272257522049043),(106,16576921702),(107,105015911309438),(111,860288145819828350),(113,132507191197798),(115,75566866754954021060403381),(116,729667262273290268),(117,132507192090750),(119,132507191599230),(120,529902718866360809340783280192),(121,15703998492),(122,122609976205438),(123,117109062541376),(124,16174686252),(125,8634080647424165216382),(127,105015642677374),(129,1693418338057461785),(130,954862087250812957),(131,105015642808446),(132,604186074354943536047022768328),(134,105015911112830),(135,105015911243902),(136,84628054247696038992486420),(137,1126029111741243518),(139,130856783429758),(140,1126035162746306686),(141,1126035161672564862),(142,6288235307460345269194200354848786),(143,1126035162746568830),(144,95668317397020),(147,108207679223427093251293285),(149,93094261434485058956574745),(150,6752323570481449033864),(151,12685058076),(152,12685107228),(153,1744924),(154,8597151113435887739027),(155,13134545706773861801989),(161,981901280690315293),(162,725166411089715229),(163,1108018012035080318),(164,108203214755541699262930991),(165,11364221272378262659097),(166,1126035159524556895),(167,73752334192254677261426752),(168,8671001156070305955884),(170,130854434562174),(172,16175177772),(173,977391633413906535),(174,84118411411510),(175,125909316288644),(176,495207148690241942556714115101),(177,1474656),(178,1126030761008685182),(179,8560118013150130208931),(180,8892235968220457369758),(181,99514258554908),(182,1126032410745487462),(183,815249950321393709),(184,63475505413779753958277267),(185,5071211540257922810694353055129664),(186,75566756119536571266711678),(187,28683151675571298825359822148215188136410019315716),(188,75566940555442764249604279),(189,828762948696924286),(190,15369281580),(191,6899911046516069023870),(192,562187348295793579882683085095202246246438),(194,29319661241958691689046045),(195,340323245631313548932929742561120101580903),(196,1085493418573504556),(197,3837314610739093487641),(198,4649849670899222089395720289248164417368203270),(199,1612349146651205702),(200,124825391170232264060862499),(202,463926292795432998),(203,1085497261024919596),(204,2056421),(205,10268631104),(206,7932928714643803988094),(207,41543364945227495777920664786745221184),(208,7969822189595405746312),(210,8892348575254779510886),(211,5071211540258697596480493248823393),(212,1085480223628050534),(213,137453249200192),(219,7933059328379048050841),(225,1966260),(226,10330613570575056158737),(227,4787228078621724427730912468369452),(229,837765199679471661),(238,124825391170226766032961571),(243,1058471817587605548),(244,8560320691627646812204),(246,1098978926540390548),(253,132506520682540),(254,9003069581441411350572),(262,134156593356844),(268,1531272257522081811),(269,13872636146103179804725),(273,463922444504809545),(281,1099010816002007204),(285,1085497266058035244),(324,125906229338259),(327,1693418337855938585),(354,95668116070537),(372,75566940623001156840759443),(391,55617339931267281554931848),(396,2056318),(412,75566940483364826897465493),(420,11363649242107862163485),(422,14362927207),(463,14610105065593773359110),(474,15369789542),(482,3726679198787327926308),(483,108312768168068),(490,1085498367919390878),(493,207996898847158477818741964804),(495,4787223139859364134121441946148884),(498,9002970490153102155909),(505,1026932878649892996),(511,103915996053562),(514,14362935495),(523,4381456082568430915963916080717860),(528,1387164214527172653),(540,132506520928437),(547,129203489095812),(568,93393873420218248523849798),(573,99135754568056224639819793),(579,2393566996984906459601096933785622),(583,941364485729419361),(587,584376917884197112089835642900),(600,127558718431396),(611,85835947067657488697597971),(625,12544222867120810532893),(630,84628386433217747979804692),(632,6287802012729674287392267459231748),(636,11400524734550818103316),(654,977398781112287329),(655,977398781111894113),(657,977398780306587745),(668,35667148984234000980934681),(670,2656538328690782707716),(671,163424709612943488351884935172),(695,12913288357382577635358),(712,1769972933713297474),(715,262470491963644309505084358662),(716,32039744327097051387052036),(719,75566940622974765004636292),(723,262473817026188621641226010630),(735,262470491963644302907209203716),(737,855784546460967014),(744,1062977070777794724),(759,1071974922304405606),(767,16175145062),(779,8560320675682781962373),(781,1067478471247413351),(869,1085496717242605670),(914,14499438098204019703812),(915,14647012050793696116740),(925,3547417),(929,3252489),(930,8892159406475358306406),(931,257522661737771761182796259363),(948,3547421),(950,3514697),(952,3547437),(967,3383611),(971,1108016365787439206),(979,9076640358562635464857),(990,3449173),(994,3383639),(1000,84628386437720248095547414),(1003,3514721),(1011,3383655),(1019,89070240825408),(1032,468422195706830873),(1043,16174686366),(1056,609139345078856573100894658696),(1057,959382731456159892),(1058,8892235968219115143304),(1070,75566940582470409327886514),(1197,74355727132375418508853392),(1228,105015844192401),(1236,3416405),(1238,3481957),(1244,3383607),(1256,3547445),(1270,64382716314358482300223624),(1271,1531277205324726292),(1279,11878793260),(1280,4353900029088719470612),(1291,3416421),(1298,1387138925356941332),(1301,13135108657825653981220),(1331,15905620032),(1332,15705219136),(1343,1603340847884836900),(1405,31435797948630255207292957),(1408,13208332683068834390054),(1410,15384980920974245797908),(1416,1387141124380139545),(1450,9076798002144061104275),(1493,1531273906991308820),(1501,15906586688),(1502,11437512782895235981337),(1517,28412966877252667945926681),(1562,1062977070778040516),(1571,468422195707027485),(1573,3837319117087835594788),(1609,9076626847213796245663),(1613,102762421346442267177754649),(1620,1112518865903722660),(1657,129207985799332),(1675,815240603264786496),(1680,1085493419445919908),(1692,1031425481885761684),(1693,99516876472384),(1699,1098981675319369792),(1716,13134545706773861965860),(1728,9076856547289614213283),(1743,12544240882069076025364),(1747,186922815889428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480439 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc640798021034d 0x49c12b40218196 0x23fc034860d0176 0x3943dc80350fce) (w 0x65c2fa804d09c6 0x5cc03840358682 0x32c2618021006a 0xc6404888cf02ba)) (q (w 0x8c45a815913fe 0xfc12740218036 0x289434c804f03de 0x36c0a587050282) (w 0xd14022812b037a 0x27fc18c831b05aa 0x274440089b90a0a 0x134081880d0e76))) (q (q (w 0x65c2fa8023116a 0x8442c801b02b2 0x17201ac03700ae 0x4dc5d58d9f01a6) (w 0x21407982d70a72 0x10c03a88e500e2 0x23ec4148319000e 0x200c50b89a90a0a)) (q (w 0x21642fa804d0206 0x1954030833a800f 0xbac06b81550216 0x32c003814b0fa2) (w 0x274439d8035119e 0x40c400880d0fce 0x17d401088590a0a 0x56445a8197009a)))) (q (q (q (w 0xdc02b801b0046 0x462003c0370e3e 0x51c075809b021a 0x1c1447280f30d22) (w 0x18ac1b3836f0082 0xc642fa805b1896 0x11c4210402183ea 0x43c01288e507f2)) (q (w 0x241c2af81b10136 0x5b40048013023e 0x183401080d501c6 0x66c18c83c511fe) (w 0x2112012c4f703ea 0xd611482ed1926 0xfe0b680ff0e89 0x1c07f81070059))) (q (q (w 0x484187802c8087 0xd34021811901de 0x1a401a80e9007e 0x32c01e8319000e) (w 0x105c044402d8682 0xb447f84050a3a 0x233c0ae83410986 0x22d40fa8037004a)) (q (w 0x1c402b8007007a 0x96099803d121e 0x9435a812f1a8d 0x1b2c07d4025807a) (w 0x38c0d48907023e 0x25c01084f901aa 0x23fc07085050632 0x8642c81f5078a))))) (q (q (q (q (w 0x37a00fc5f5003d 0x38c0b6801302ca 0x23fc01088cf003e 0x21640fa8319078a) (w 0x7c0998070803f 0xf40038057121e 0x22d200fc037004a 0x7e01e801f02d6)) (q (w 0x8621a815b085d 0x54a012c0410289 0x61a016c1ad0346 0x1ad418c81ff060e) (w 0x5ec07f82c4807f 0xd0c171809f0b86 0x3b4223404381aa 0xf3c534814f1b02))) (q (q (w 0x127c515804707ca 0x26b435981ab019a 0x13ac3c18071120e 0xb5457d834909ee) (w 0x7c2fa831903ea 0xdc003803d116a 0x7436e404580ae 0x1140ae84eb188e)) (q (w 0x66c2058829006e 0x1c45a837b03ea 0xf402b85f5003e 0x3540048078808b) (w 0x6c01b8319008a 0xf9442283c68013 0x127c0d0814f024a 0x1c448380fd13da)))) (q (q (q (w 0x1a427084f709d6 0x8840ee40458686 0x50c29385970b7e 0x16ec1ec802108fe) (w 0x18bc316818d079e 0x6e425688031002 0xe7c190404d8382 0x7dc12a8727043a)) (q (w 0x13453f81ef03e2 0x26e4034860d0382 0x26a410c8a171002 0xb742fa86dd1006) (w 0x474262858a809b 0x1d5423b85e1064a 0x9543928021043a 0x7bc0f881f7079e))) (q (q (w 0x1a409c8a7f0b7a 0x20043f389b90b3a 0x202c3eb8803142e 0x16fa02dc5f50dba) (w 0x11fc0a185270322 0xf3c2dd83d90042 0x16c317862d031a 0x1a430682dd009a)) (q (w 0x26a410c84ad1002 0x862fa86dd1006 0xac091895b0259 0x2dc0bd834d0b3e) (w 0x32c17180350986 0x12b401088cf02ba 0x20a400f800700ae 0xd0c0cd806911f6)))))) (q (q (q (q (q (w 0x1146a383ff0632 0x8601b803d0d6a 0x151c0d08bbb0049 0x6c07e80bd0a32) (w 0x1c2012c34300d2 0x7c01e80250042 0x8600d8009006e 0x1e9c0b6802d0765)) (q (w 0x1e5c68b80d50632 0x3540718043010e 0x1a400483430042 0x2600d860d007a) (w 0xdec36e80190039 0x6636085f503ea 0x1642b780a50b15 0xa00ec7410f9e))) (q (q (w 0x1c942c881f1043e 0x12d45d5868d003a 0x1f5c0a081110432 0xf643f3873b1352) (w 0x200c405880907ae 0x28044678801101a 0xcf4001c6dd1022 0x1b042fa81bd11f6)) (q (w 0x20a42828019116a 0x20a4001401d81ba 0x17d40de850511f6 0xe42c80dd0d82) (w 0x34ec020861b05d1 0x209c0b4809b02ce 0xc64306803d033a 0xb8c0bd80cb0d6a)))) (q (q (q (w 0x162c07f814c8043 0x1ef423b809b0faa 0xd346d3806300ce 0x5ec01089070a3e) (w 0x7400180cb05c6 0x6f430684ad01ba 0x141400c88b50632 0x102c0048859006e)) (q (w 0x15c003801f1052 0x209a001c01b007a 0x46408f86770362 0x1abc53487030c3e) (w 0xc6430680cd093e 0xa1431783da803b 0x162c295834b0096 0x141441480570306))) (q (q (w 0x20343b88769037a 0x202c3eb8803142e 0x14f403680a3014a 0x4fc0a480d9043e) (w 0x2b4276818b01a2 0xb742ce81bd022a 0x2ef4406873b0fce 0x17d436e88011372)) (q (w 0x9636080570a0a 0xae35a83050039 0x4fc07a810b0181 0x954128804f104e) (w 0x72016c0cd0c1a 0x874015802d060e 0x33424f850b0302 0x203439d8025120e))))) (q (q (q (q (w 0x233c16e86dd1002 0x1b042fa859d037a 0x6ac1ff83670d6a 0x6c18c800300e2) (w 0xdc2828019116a 0x20a4205800910b2 0xf402b8007003e 0xfc02080de803b)) (q (w 0x2e4078819f02f6 0x32c171833d0042 0xc03881ab003a 0x22d400d83190d6a) (w 0x216401b85050032 0x7c414840b0012 0xe01e8057000e 0xb744838bdb00e1))) (q (q (w 0x233c47285ef0a8e 0x41c08782b71776 0x157c413809b0cee 0x4c08f83910362) (w 0x354306831902da 0x2164001801b01c6 0xf1a001c03d0012 0x9c02b400985ce)) (q (w 0x23fc414801f000e 0x4e01e819b0006 0xbac06b80bf0185 0x233c0658341018a) (w 0x22d402381f51896 0x1c0c0ba401986ce 0x76355816f14d2 0xc52010c319036e)))) (q (q (q (w 0xc6453f81ef003a 0x200c007401d8d66 0x3f40cd801d142e 0x5bc314400f8686) (w 0x266408b40258d56 0x23405a80af025a 0x9241268679091e 0x2dc18a83f31a76)) (q (w 0x29a4075802f004a 0x241c007862b0aae 0x3f41bf88430042 0x1acc0d580190686) (w 0x1c18c801300e2 0x140402b85fb003e 0xdc01e800311fe 0x14bc5dd400f8036))) (q (q (w 0x47c0d888270cee 0x3542ff80e30027 0xf418c800f02da 0xec10d400f8036) (w 0x14200cc85901b6 0x35a42de82830502 0x1f0c3df8769135a 0x862ce8c9b07a6)) (q (w 0x184408c839102ed 0x1abc534861f098e 0xc6447d8829060a 0x3341ff83670d6a) (w 0x5242784027893e 0x50409d80550a7e 0x1da4013801d019e 0x26e43c787e70e76))))))) (q (q (q (q (q (q (w 0xb7436e8801101a 0xffc01486c111f6 0x16f41e88a7f03e2 0x29a200ec5fb0b3a) (w 0x39c0f683390b62 0x7bc00e88cf05c6 0xc640d586b514fe 0x7624f80cd0036)) (q (w 0x7450b8803051d 0x6445a86c110b2 0x16642b08222803b 0x29fc2de81f10b4e) (w 0x241c1fd809d1052 0x9e28085fb0b3a 0x11ec15280050165 0x1f9c3b68b01031e))) (q (q (w 0x9c3ed87e30f8a 0x2a404e8a690c22 0x23ec00e890707f6 0xffc2ce8029037a) (w 0x216401080710356 0x17ec28086c10632 0x3c00c88b5006e 0x1c00f800311fe)) (q (w 0x167a002c03d00ae 0xcf403e81ed026a 0xf5419c848f1332 0x47c35781b10b62) (w 0xdfc066849f0232 0x3ac01780250356 0x1ad418c855714d2 0x840388019116a)))) (q (q (q (w 0x14315800f10b2 0x7c00188ff0bf6 0xf402b8037000e 0x714058401d8036) (w 0x4543a387c50e76 0x233c400880d054a 0xcf436e80a7032a 0x167428085fb1052)) (q (w 0x16fa013c3fb0d82 0x76408a82dd090e 0x40407887f7119e 0x9c050809901ee) (w 0x241c29183fb0152 0x29a40758025003a 0x14315862f0c5a 0x8403881ab07fe))) (q (q (w 0x167436080290632 0x14042fd88fb1052 0x22d442c801b006e 0xc47f800f0032) (w 0xf402b8007003e 0xc64009816c8007 0x6c07185ff01aa 0x13c2001c03d0006)) (q (w 0xa002c2dd073e 0x16d4001c0370e36 0x3e35b8002800f 0xa009c6b10005) (w 0x84400140198d72 0x7e31f8002803b 0xa010c6090005 0x174400140258b52))))) (q (q (q (q (w 0xa62ea8002804f 0xa015c3e90005 0x174c001402d8402 0xd642e8002805f) (w 0xa003c00714cd 0x32a4001403b8872 0xfe6798002807b 0xa021cd210005)) (q (w 0x62400140458212 0x1360fd80028097 0xa027c1fd0005 0x1dc00140558102) (w 0x16e61a800280af 0xa02ec3b50005 0x185c00140618962 0x19e1ef800280c7))) (q (q (w 0xa034c4970005 0x14c00140758512 0x1de0cc800280a7 0xa03ec0c90005) (w 0x7a400140818116 0x21e0f38002810b 0xa044c17d0005 0x8cc001408b9a72)) (q (w 0x1960328002811b 0xa03fc07f0005 0x57c00140318062 0x4600880028123) (w 0xa04ac1510005 0x8400d400382f2 0x1f603e88ce8043 0x1e2008c0110035)))) (q (q (q (w 0x35402e801b034a 0x1a2008c01100ee 0x39427b837b000e 0xdc38d8010800f) (w 0xbbc04380288023 0x4c03540298d32 0xae4049405d80ee 0x11422e805a80d3)) (q (w 0x1a400840458026 0x1dc03e81aa80b7 0x123c047809280d3 0x12c015808d0cee) (w 0x154026808901f2 0x44010800f02b2 0x94c214848e8057 0x1154049805b011e))) (q (q (w 0x13407c80550cee 0x12e008802102b2 0x214027854700f5 0x13e0448021001e) (w 0x274445a8b1111c9 0x1f0c0098023018e 0x8e06e815913de 0x8c11d804900e5)) (q (w 0xf3c03884ff01ba 0x56442c804d009e 0x8e008805d121e 0x9404a80290069) (w 0x151c0658a690006 0xa60ac807700d2 0x55403281e10395 0xc0758113007e)))))) (q (q (q (q (q (w 0x151c03e8a690196 0xe48780770356 0x19a01ac0230066 0x1c140798367004a) (w 0x3840098077003e 0x5ac27f890f116a 0x5c4048403f8042 0x10402b809b0216)) (q (w 0x1d6c47f81470fa2 0x1aa435585f9008e 0x7c3828b050d3a 0x1c00b801300ee) (w 0x1b0445a810506f6 0xfc06e84ff121e 0x1c401988590046 0x1200bc011006a))) (q (q (w 0x3fc02c88cf0e86 0x10404d806f00da 0x23fc077814100a2 0x46c4dc873b0ed2) (w 0x1ee43e185f9023e 0x50c4f78a010a5e 0x1841b383ff079e 0x743828027007a)) (q (w 0x23ec01080170032 0x6f427f86c11052 0xfc00f807701ba 0x2164011803500e2) (w 0xdc008890f0066 0xba002c0370e3e 0xd0c048808b0012 0x1d4029801d0042)))) (q (q (q (w 0x3c00880050036 0xac014400981fa 0xa007c1c30e3e 0x2438f800f0e36) (w 0x140048163000a 0x10a004c0710007 0x15c04887f7005a 0xe4079400f803e)) (q (w 0xd9c007803111fe 0x4c03b801f0e0a 0x5e00180110012 0x18c03f869d1081) (w 0x1fdc022851d00be 0xd04040800f0986 0x7c0008021001a 0x5c4678003000a))) (q (q (w 0x6c000871f116a 0x3bc04181c68007 0x117433b80ab0096 0x22407c8055011a) (w 0x7c0008021009a 0x83403b801300d6 0x6c00180150016 0xb1c0e5400b8026)) (q (w 0x9407581750cee 0x7c382813101e6 0x26a006c01300ee 0x1042898b5501ea) (w 0x1a740a38161000a 0x6140038047120e 0x233c16a871b001a 0x1c141b38003002a))))) (q (q (w 0x7c000871f116a 0x2c00980770036 0x1e00880090042 0xcc006817f008d) (w 0x1c09182ef0682 0x1c1400180150042 0x6c00f80010e3e 0x14005801300ee)) (q (w 0xe03a80048003 0x1600280530021 0xc00280910075 0x1b0002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h84 h96 h110 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480439 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z894 84),Z1791,Z2679⟩,⟨⟨Z293,Z3969,Z293,Z293⟩,Z1094,Z2051,(R u57 Z2921 57)⟩,⟨⟨Z486,(R Z4068 u96 96),Z486,Z486⟩,(R Z1313 u58 58),(R u60 Z2240 60),(R u126 (R u110 Z3203 110) 126)⟩,⟨⟨(R Z675 u46 46),(R Z4158 u56 56),(R Z675 u46 46),(R Z675 u46 46)⟩,Z1534,Z2427,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3902,(R u1 Z38 1),(R u1 Z38 1)⟩,Z935,Z1850,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z339 7),Z4007,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1141 7),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨Z520,Z4089,Z520,Z520⟩,(R Z1363 u28 28),(R Z2273 u124 124),Z3317⟩,⟨(R u71 Z736 71),Z1566,(R u57 Z2499 57),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1004 84),(R u101 Z1895 101),Z2791⟩,⟨⟨Z410,Z4026,Z410,Z410⟩,Z1196,Z2167,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z572 u28 28),Z4113,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u84 Z1428 84),(R u110 Z2356 110),Z3352⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3713⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3949,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1032,(R u110 (R u101 Z1939 101) 110),Z2839⟩,⟨⟨Z456,(R Z4046 u56 56),Z456,Z456⟩,(R u57 Z1254 57),Z2223,(R u57 Z3118 57)⟩,⟨⟨Z602,Z4134,Z602,Z602⟩,Z1496,Z2383,Z3439⟩,⟨(R u65 Z843 65),Z1751,Z2618,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z901 84),Z1817,(R u84 Z2686 84)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3973,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1103,Z2056,(R u57 Z2926 57)⟩,⟨⟨Z492,(R Z4072 u96 96),Z492,Z492⟩,Z1320,Z2250,Z3253⟩,⟨(R u110 Z682 110),(R u126 Z1544 126),Z2435,Z3572⟩⟩,⟨⟨⟨Z61,(R Z3909 u96 96),Z61,Z61⟩,(R u84 Z945 84),Z1857,Z2748⟩,⟨⟨(R u71 Z362 71),Z4011,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z526,(R Z4095 u56 56),Z526,Z526⟩,Z1378,(R u37 Z2287 37),Z3322⟩,⟨(R u71 Z745 71),Z1592,(R u121 Z2519 121),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3932 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1009 84),(R u101 Z1901 101),Z2795⟩,⟨⟨(R u65 Z424 65),(R Z4030 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1220 84),Z2193,(R u57 Z3014 57)⟩,⟨⟨Z578,Z4117,Z578,Z578⟩,Z1459,(R u126 (R u110 Z2365 110) 126),Z3384⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),Z2586,Z3722⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3954,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1058,(R u37 (R u7 Z1971 7) 37),Z2850⟩,⟨⟨Z467,Z4053,Z467,Z467⟩,(R u121 Z1271 121),Z2227,(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨Z626,Z4140,Z626,Z626⟩,Z1501,Z2394,Z3458⟩,⟨(R u65 Z854 65),Z1755,Z2642,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z905 84),Z1834,Z2700⟩,⟨⟨(R u71 Z327 71),Z3979,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1121,Z2060,(R u121 Z2930 121)⟩,⟨⟨Z499,(R Z4078 u96 96),Z499,Z499⟩,Z1336,Z2256,(R Z3259 u128 128)⟩,⟨Z705,Z1553,(R u110 Z2465 110),Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z952 84),Z1868,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u71 Z367 71),Z4017,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),Z2132,(R u126 (R u121 Z2977 121) 126)⟩,⟨⟨Z538,Z4103,Z538,Z538⟩,Z1388,(R u110 (R u101 Z2307 101) 110),Z3331⟩,⟨(R u71 Z751 71),Z1598,(R u121 Z2532 121),Z3670⟩⟩,⟨⟨⟨Z154,Z3941,Z154,Z154⟩,(R u84 Z1018 84),(R u37 Z1912 37),(R u126 Z2799 126)⟩,⟨⟨Z441,Z4037,Z441,Z441⟩,(R Z1232 u96 96),Z2213,(R u121 Z3038 121)⟩,⟨⟨Z587,Z4121,Z587,Z587⟩,Z1469,(R u126 (R u110 Z2369 110) 126),Z3390⟩,⟨Z802,Z1724,Z2590,Z3754⟩⟩,⟨⟨⟨Z267,Z3961,Z267,Z267⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),Z2892⟩,⟨⟨Z476,Z4058,Z476,Z476⟩,(R u121 Z1279 121),Z2232,(R u121 Z3143 121)⟩,⟨⟨Z637,Z4146,Z637,Z637⟩,Z1506,Z2409,Z3483⟩,⟨Z871,Z1760,Z2646,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,Z910,Z1843,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z332 71),(R Z4002 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1127,(R u57 Z2074 57),(R u121 Z2934 121)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1340,Z2264,Z3263⟩,⟨(R u7 Z722 7),Z1558,(R Z2486 u128 128),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z997 84),(R u101 Z1889 101),(R u126 Z2784 126)⟩,⟨⟨Z386,Z4022,Z386,Z386⟩,(R u71 Z1174 71),(R (R Z2142 u46 46) u58 58),(R u121 Z2981 121)⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,Z1392,(R u101 Z2316 101),Z3338⟩,⟨Z762,(R u64 Z1610 64),Z2557,Z3707⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3945 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1022 84),(R u101 Z1934 101),Z2833⟩,⟨⟨Z451,Z4042,Z451,Z451⟩,(R u57 Z1244 57),Z2219,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z596,Z4130,Z596,Z596⟩,Z1474,(R u126 (R u110 Z2374 110) 126),Z3432⟩,⟨Z811,Z1732,Z2594,Z3763⟩⟩,⟨⟨⟨Z287,(R Z3965 u96 96),Z287,Z287⟩,Z1080,Z2022,(R Z2909 u128 128)⟩,⟨⟨Z480,Z4064,Z480,Z480⟩,Z1305,Z2236,(R u126 (R u110 Z3192 110) 126)⟩,⟨⟨Z652,Z4152,Z652,Z652⟩,Z1514,Z2415,Z3524⟩,⟨Z884,Z1765,(R u60 Z2655 60),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,Z895,Z1799,(R u84 Z2680 84)⟩,⟨⟨(R Z295 u69 69),Z3970,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1095,Z2053,(R u57 Z2922 57)⟩,⟨⟨Z487,(R Z4069 u96 96),Z487,Z487⟩,(R (R Z1314 u28 28) u58 58),Z2241,(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨(R Z676 u46 46),Z4161,(R Z676 u46 46),(R Z676 u46 46)⟩,(R u126 Z1535 126),Z2430,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z938 u20 20),Z1851,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z340 7),Z4008,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,(R Z1364 u28 28),(R Z2274 u124 124),Z3318⟩,⟨(R u71 Z739 71),Z1568,(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3928,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1005 84),(R u101 Z1896 101),Z2792⟩,⟨⟨(R u65 Z415 65),Z4027,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1209 84),Z2170,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z573,Z4114,Z573,Z573⟩,(R u84 Z1434 84),(R u126 (R u110 Z2358 110) 126),Z3353⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3715⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3951,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1046 u5 5),(R u110 (R u101 Z1940 101) 110),Z2841⟩,⟨⟨Z458,Z4049,Z458,Z458⟩,(R u121 Z1265 121),Z2224,(R u57 Z3123 57)⟩,⟨⟨Z605,Z4135,Z605,Z605⟩,Z1498,Z2385,Z3445⟩,⟨(R u65 Z847 65),Z1752,Z2620,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z902 84),Z1818,(R u84 Z2689 84)⟩,⟨⟨(R u71 Z319 71),Z3974,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1104,Z2057,(R u57 Z2927 57)⟩,⟨⟨Z493,(R Z4073 u96 96),Z493,Z493⟩,Z1325,Z2251,Z3254⟩,⟨(R u110 Z685 110),(R u126 Z1545 126),(R Z2457 u46 46),Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3910 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z947 84),Z1865,Z2753⟩,⟨⟨(R u71 Z364 71),Z4012,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),Z2112,(R u121 Z2943 121)⟩,⟨⟨Z529,(R Z4096 u56 56),Z529,Z529⟩,Z1379,(R u37 Z2291 37),Z3325⟩,⟨(R u71 Z746 71),Z1594,(R u121 Z2523 121),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1011 84),(R u101 (R Z1904 u69 69) 101),(R u126 Z2796 126)⟩,⟨⟨(R u65 Z431 65),Z4033,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u84 Z1221 84),Z2194,(R u57 Z3015 57)⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,Z1461,(R u110 Z2366 110),Z3385⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),Z2587,Z3724⟩⟩,⟨⟨⟨Z189,Z3955,Z189,Z189⟩,Z1060,(R u37 (R u7 Z1973 7) 37),Z2855⟩,⟨⟨Z469,Z4055,Z469,Z469⟩,(R u121 Z1274 121),(R u60 Z2229 60),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,Z1502,Z2395,Z3465⟩,⟨(R u65 Z856 65),Z1757,Z2643,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z906 84),Z1839,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z328 71),Z3999,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1123,Z2064,(R u121 Z2931 121)⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,Z1337,Z2258,(R Z3260 u128 128)⟩,⟨(R u7 Z713 7),Z1554,Z2466,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3919,(R u65 Z67 65),(R u65 Z67 65)⟩,Z958,Z1869,Z2780⟩,⟨⟨(R u71 Z368 71),Z4018,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),(R (R Z2138 u46 46) u58 58),(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z540,Z4104,Z540,Z540⟩,Z1389,(R u110 (R u101 Z2310 101) 110),Z3333⟩,⟨Z758,(R Z1600 u96 96),Z2537,Z3674⟩⟩,⟨⟨⟨Z156,Z3942,Z156,Z156⟩,(R u84 Z1019 84),(R Z1931 u46 46),Z2802⟩,⟨⟨Z444,Z4038,Z444,Z444⟩,Z1235,Z2214,(R u121 Z3039 121)⟩,⟨⟨Z593,Z4123,Z593,Z593⟩,Z1470,(R u110 Z2370 110),Z3410⟩,⟨(R Z807 u96 96),Z1726,Z2591,Z3756⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3962,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),Z2895⟩,⟨⟨Z477,Z4059,Z477,Z477⟩,(R u121 Z1280 121),(R u60 Z2233 60),(R u121 Z3144 121)⟩,⟨⟨(R Z647 u69 69),Z4147,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1508,Z2411,Z3488⟩,⟨Z873,Z1761,Z2647,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z915,Z1844,(R u101 Z2732 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4003,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1128,(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨Z514,Z4086,Z514,Z514⟩,Z1341,Z2267,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u7 Z723 7),Z1559,Z2488,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1000 84),(R u101 Z1890 101),Z2786⟩,⟨⟨Z387,Z4023,Z387,Z387⟩,(R u71 Z1175 71),(R (R Z2143 u46 46) u58 58),(R u121 Z2982 121)⟩,⟨⟨(R Z569 u28 28),Z4108,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1393,(R u101 Z2317 101),Z3339⟩,⟨Z770,(R u64 Z1616 64),Z2560,Z3708⟩⟩,⟨⟨⟨Z178,Z3946,Z178,Z178⟩,Z1023,(R u101 Z1935 101),Z2834⟩,⟨⟨Z452,Z4043,Z452,Z452⟩,(R u57 Z1245 57),Z2220,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,Z1475,(R u126 (R u110 Z2375 110) 126),Z3433⟩,⟨(R u1 Z814 1),Z1734,Z2604,Z3775⟩⟩,⟨⟨⟨Z288,Z3966,Z288,Z288⟩,Z1083,Z2029,(R Z2910 u128 128)⟩,⟨⟨Z481,(R Z4065 u96 96),Z481,Z481⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2237 60),(R u126 (R u110 Z3194 110) 126)⟩,⟨⟨Z653,Z4153,Z653,Z653⟩,Z1517,Z2418,Z3534⟩,⟨(R Z887 u20 20),Z1773,(R u60 Z2661 60),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,Z897,Z1813,(R u84 Z2683 84)⟩,⟨⟨(R Z298 u69 69),Z3971,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1100,Z2054,(R u57 Z2924 57)⟩,⟨⟨Z489,(R Z4070 u96 96),Z489,Z489⟩,Z1315,(R u60 Z2242 60),(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R Z677 u46 46),(R Z4164 u56 56),(R Z677 u46 46),(R Z677 u46 46)⟩,(R u126 Z1536 126),Z2432,Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z940 u20 20),Z1852,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z341 7),Z4009,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨Z523,Z4092,Z523,Z523⟩,(R Z1365 u28 28),(R Z2275 u124 124),Z3319⟩,⟨(R u71 Z740 71),Z1590,(R u57 Z2506 57),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1007 84),(R u101 Z1898 101),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z418 65),Z4028,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1212,Z2188,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z574,Z4115,Z574,Z574⟩,(R (R Z1443 u96 96) u124 124),(R u110 Z2359 110),Z3375⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),Z2577,Z3716⟩⟩,⟨⟨⟨Z185,Z3952,Z185,Z185⟩,Z1051,(R u101 Z1941 101),Z2843⟩,⟨⟨Z459,(R Z4050 u96 96),Z459,Z459⟩,(R u121 Z1268 121),Z2225,(R u57 Z3124 57)⟩,⟨⟨Z609,(R Z4136 u56 56),Z609,Z609⟩,Z1499,Z2386,Z3452⟩,⟨(R u65 Z849 65),Z1753,Z2640,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z903 84),Z1822,(R u84 Z2692 84)⟩,⟨⟨(R u71 Z320 71),Z3975,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1107,Z2058,(R u57 Z2928 57)⟩,⟨⟨Z496,(R Z4074 u96 96),Z496,Z496⟩,Z1331,Z2253,Z3257⟩,⟨(R u110 Z694 110),(R u126 Z1546 126),(R u110 Z2462 110),Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z948 84),Z1866,Z2760⟩,⟨⟨(R u71 Z365 71),(R Z4013 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2117,(R u121 Z2944 121)⟩,⟨⟨Z531,Z4101,Z531,Z531⟩,Z1381,(R Z2299 u46 46),Z3327⟩,⟨(R u71 Z748 71),Z1595,(R u121 Z2525 121),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3938,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1012 84),(R u37 Z1908 37),(R u126 Z2797 126)⟩,⟨⟨Z436,Z4034,Z436,Z436⟩,Z1224,Z2195,(R u121 Z3036 121)⟩,⟨⟨Z583,Z4119,Z583,Z583⟩,Z1463,(R u126 (R u110 Z2367 110) 126),Z3386⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),Z2588,Z3733⟩⟩,⟨⟨⟨Z261,(R Z3956 u56 56),Z261,Z261⟩,Z1067,(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨Z470,Z4056,Z470,Z470⟩,(R u121 Z1276 121),Z2230,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z631,Z4142,Z631,Z631⟩,Z1503,Z2406,Z3477⟩,⟨Z859,Z1758,Z2644,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z907,Z1840,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z330 71),Z4000,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1125,(R u57 Z2067 57),(R u121 Z2932 121)⟩,⟨⟨Z503,Z4083,Z503,Z503⟩,Z1338,Z2260,(R Z3261 u128 128)⟩,⟨(R u7 Z716 7),Z1555,Z2470,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,Z961,Z1870,(R u126 Z2781 126)⟩,⟨⟨(R u71 Z369 71),(R Z4019 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),(R (R Z2140 u46 46) u58 58),(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨Z541,Z4105,Z541,Z541⟩,Z1390,(R u110 (R u101 Z2311 101) 110),Z3336⟩,⟨Z759,(R Z1603 u96 96),Z2541,Z3689⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,(R u84 Z1020 84),(R u101 Z1932 101),Z2806⟩,⟨⟨Z447,Z4040,Z447,Z447⟩,(R u57 Z1239 57),Z2217,(R u121 Z3040 121)⟩,⟨⟨Z594,(R Z4124 u56 56),Z594,Z594⟩,Z1471,(R u126 (R u110 Z2371 110) 126),Z3424⟩,⟨(R Z808 u96 96),Z1728,Z2592,Z3760⟩⟩,⟨⟨⟨Z284,Z3963,Z284,Z284⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),(R Z2906 u128 128)⟩,⟨⟨Z478,Z4060,Z478,Z478⟩,Z1282,Z2234,(R u121 Z3149 121)⟩,⟨⟨(R Z649 u69 69),Z4148,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1511,Z2412,Z3500⟩,⟨Z882,Z1762,(R u60 Z2649 60),Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,Z917,Z1845,(R u101 Z2736 101)⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,(R u7 Z1132 7),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨⟨Z515,Z4087,Z515,Z515⟩,Z1358,(R Z2270 u124 124),(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u7 Z725 7),Z1564,(R u57 Z2490 57),Z3620⟩⟩,⟨⟨⟨Z87,Z3924,Z87,Z87⟩,(R u84 Z1001 84),(R u101 Z1891 101),(R u126 Z2788 126)⟩,⟨⟨(R u1 Z389 1),Z4024,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R u110 Z2148 110),Z2999⟩,⟨⟨(R Z570 u28 28),Z4109,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u84 Z1422 84),(R u101 Z2320 101),Z3341⟩,⟨Z771,(R Z1627 u28 28),(R Z2562 u58 58),Z3710⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3947,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1025,(R u110 (R u101 Z1936 101) 110),Z2836⟩,⟨⟨Z453,Z4044,Z453,Z453⟩,(R u57 Z1248 57),Z2221,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z598,Z4132,Z598,Z598⟩,Z1487,(R u110 Z2377 110),Z3434⟩,⟨Z833,Z1735,Z2615,Z3776⟩⟩,⟨⟨⟨Z289,Z3967,Z289,Z289⟩,Z1088,(R Z2035 u56 56),(R Z2911 u128 128)⟩,⟨⟨Z482,(R Z4066 u96 96),Z482,Z482⟩,(R (R Z1311 u28 28) u58 58),Z2238,(R u126 (R u110 Z3201 110) 126)⟩,⟨⟨Z658,(R Z4154 u56 56),Z658,Z658⟩,Z1531,Z2420,Z3563⟩,⟨(R u84 Z891 84),Z1787,Z2674,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1814,Z2685⟩,⟨⟨(R u7 Z314 7),Z3972,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1102,Z2055,(R u57 Z2925 57)⟩,⟨⟨Z491,(R Z4071 u96 96),Z491,Z491⟩,Z1319,(R u60 Z2243 60),Z3211⟩,⟨(R Z678 u46 46),Z1543,Z2434,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z944 84),Z1855,(R u101 Z2746 101)⟩,⟨⟨(R u7 Z344 7),Z4010,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1149 7),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,(R Z1366 u28 28),Z2276,Z3321⟩,⟨(R u71 Z742 71),Z1591,(R u121 Z2516 121),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3931 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1008 84),(R u101 Z1899 101),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z421 65),Z4029,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1215 84),Z2191,(R u57 Z3013 57)⟩,⟨⟨Z576,Z4116,Z576,Z576⟩,Z1447,(R u126 (R u110 Z2361 110) 126),Z3382⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2583,Z3718⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3953,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1054,(R u37 (R u7 Z1962 7) 37),Z2847⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,(R u121 Z1270 121),(R u60 Z2226 60),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R Z621 u5 5),Z4139,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1500,Z2392,Z3456⟩,⟨(R u65 Z853 65),Z1754,Z2641,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z904 84),Z1828,(R Z2694 u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z3976 u56 56),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1120,Z2059,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z497,(R (R Z4075 u56 56) u96 96),Z497,Z497⟩,Z1335,Z2254,(R Z3258 u128 128)⟩,⟨Z699,(R Z1547 u96 96),(R u110 Z2463 110),Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z950 84),Z1867,Z2772⟩,⟨⟨(R u71 Z366 71),Z4016,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2126,(R u121 Z2945 121)⟩,⟨⟨Z535,Z4102,Z535,Z535⟩,Z1384,(R u110 (R u101 Z2304 101) 110),Z3328⟩,⟨(R u71 Z749 71),Z1597,(R u121 Z2529 121),Z3665⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,(R u84 Z1017 84),(R u37 Z1911 37),Z2798⟩,⟨⟨Z440,(R Z4035 u96 96),Z440,Z440⟩,(R u84 Z1227 84),Z2207,(R u121 Z3037 121)⟩,⟨⟨Z585,Z4120,Z585,Z585⟩,Z1468,(R u110 Z2368 110),Z3388⟩,⟨Z797,Z1712,Z2589,Z3752⟩⟩,⟨⟨⟨Z264,Z3959,Z264,Z264⟩,(R Z1070 u69 69),(R u101 (R u71 Z1988 71) 101),Z2891⟩,⟨⟨Z472,Z4057,Z472,Z472⟩,(R u121 Z1277 121),(R u60 Z2231 60),(R u121 Z3142 121)⟩,⟨⟨Z635,(R Z4143 u56 56),Z635,Z635⟩,Z1505,Z2408,Z3479⟩,⟨Z864,Z1759,Z2645,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,Z1842,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z331 71),Z4001,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1126,(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨⟨Z509,Z4084,Z509,Z509⟩,Z1339,Z2262,(R Z3262 u128 128)⟩,⟨(R u7 Z720 7),Z1556,(R u110 Z2472 110),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3921,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R u37 (R Z1888 u5 5) 37),Z2783⟩,⟨⟨(R u71 Z370 71),Z4021,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),(R Z2141 u58 58),(R u121 Z2980 121)⟩,⟨⟨Z545,Z4106,Z545,Z545⟩,Z1391,(R u101 Z2313 101),Z3337⟩,⟨Z761,(R Z1604 u96 96),Z2544,Z3691⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3944,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1021 84),(R u110 (R u101 Z1933 101) 110),(R Z2830 u56 56)⟩,⟨⟨Z450,Z4041,Z450,Z450⟩,(R u57 Z1242 57),Z2218,(R u121 Z3041 121)⟩,⟨⟨Z595,(R Z4125 u56 56),Z595,Z595⟩,Z1473,(R u126 (R u110 Z2372 110) 126),Z3427⟩,⟨(R Z810 u96 96),Z1729,Z2593,Z3762⟩⟩,⟨⟨⟨Z285,Z3964,Z285,Z285⟩,Z1076,Z2011,(R Z2907 u128 128)⟩,⟨⟨Z479,(R Z4061 u56 56),Z479,Z479⟩,Z1288,(R u60 Z2235 60),(R u121 Z3150 121)⟩,⟨⟨(R Z651 u69 69),(R Z4149 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1512,Z2414,Z3505⟩,⟨Z883,Z1763,Z2650,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3901,(R u1 Z36 1),(R u1 Z36 1)⟩,Z932,Z1849,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z335 7),Z4005,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,(R Z1362 u28 28),(R Z2272 u124 124),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z728,Z1565,(R u57 Z2497 57),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1003 84),(R u101 Z1892 101),(R u126 Z2790 126)⟩,⟨⟨(R u1 Z398 1),Z4025,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R u110 Z2161 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z571 u28 28),(R Z4110 u56 56),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1423,(R u101 Z2322 101),Z3351⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3712⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3948,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1028,(R u101 Z1937 101),Z2837⟩,⟨⟨Z454,Z4045,Z454,Z454⟩,(R u57 Z1253 57),Z2222,Z3105⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,Z1495,Z2382,Z3437⟩,⟨(R u65 Z840 65),Z1750,Z2616,Z3778⟩⟩,⟨⟨⟨Z290,Z3968,Z290,Z290⟩,Z1089,Z2049,(R u57 Z2920 57)⟩,⟨⟨Z483,(R Z4067 u96 96),Z483,Z483⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2239 60),(R u126 Z3202 126)⟩,⟨⟨Z673,Z4157,Z673,Z673⟩,(R u126 Z1533 126),Z2421,Z3564⟩,⟨(R u84 Z892 84),Z1788,(R u84 Z2677 84),Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
