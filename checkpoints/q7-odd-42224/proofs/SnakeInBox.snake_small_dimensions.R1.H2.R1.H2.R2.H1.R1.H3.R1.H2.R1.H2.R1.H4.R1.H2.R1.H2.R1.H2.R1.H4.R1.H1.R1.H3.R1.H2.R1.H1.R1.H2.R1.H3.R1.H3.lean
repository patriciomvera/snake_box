import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128457) (lf 119311039013063) (lf 15638241481)) (node (node (lf 5435957257) (lf 2031623) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 5839151123) (lf 15906709713)) (node (node (lf 7969714099905612644488) (lf 11543371820) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559963) (lf 9150593986187708924056) (lf 3350935)) (node (node (lf 53330676293657) (lf 13422362691) (lf 53330676293657) (lf 53330676293657)) (lf 106115691372703) (lf 140202699579551) (lf 3473717))) (node (node (node (lf 1368199) (lf 3244399) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 1679437) (lf 1941739)) (node (node (lf 1220629) (lf 13892780056) (lf 1220629) (lf 1220629)) (lf 12953460881) (lf 1761367) (lf 16712016089)) (node (node (lf 85837127663781805736280084) (lf 13893009460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064438813) (lf 51133398294557) (lf 3244303)) (node (node (lf 8265006124671624773784) (lf 16644636744) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 4362592289) (lf 123710025179345) (lf 3178821))) (node (node (node (lf 900812294652502150) (lf 3539325) (lf 900812294652502150) (lf 900812294652502150)) (lf 90673421238059478307651596) (lf 13758931085) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 10469629980) (lf 99516339658901) (lf 99516339658901)) (lf 12148056213) (lf 48934106603545) (lf 16980476092)) (node (node (lf 2214846487) (lf 14362787926) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 121510733455517) (lf 3195163)) (node (node (lf 29140078338083) (lf 16913129596) (lf 29140078338083) (lf 29140078338083)) (lf 55531042054213) (lf 1603340847951945796) (lf 3260747))) (node (node (node (lf 1187975) (lf 12885426183) (lf 1187975) (lf 1187975)) (lf 7449468971) (lf 53331750363153) (lf 69826438291503)) (node (node (lf 963857191877664902) (lf 109962437656616) (lf 963857191877664902) (lf 963857191877664902)) (lf 12148088985) (lf 119311441666201) (lf 17114579134)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697948) (lf 53332690034775) (lf 3424553)) (node (node (lf 56628003282983) (lf 125359358771296) (lf 56628003282983) (lf 56628003282983)) (lf 56630687899719) (lf 13208400238713586106406) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 7969930299079227113608) (lf 16712016073)) (node (node (lf 11879456909) (lf 17046683655) (lf 11879456909) (lf 11879456909)) (lf 11215841098488869093392) (lf 12544200349672429731908) (lf 130857454665904)) (node (node (lf 50031738724379) (lf 123156845821996) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637210) (lf 8255168603) (lf 3547567)) (node (node (lf 123705863954589) (lf 15301640259) (lf 123705863954589) (lf 123705863954589)) (lf 105015911309487) (lf 9371950412022486253726) (lf 3440955))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 40133852209157) (lf 40133852209157)) (lf 102815948431523) (lf 5436448781) (lf 1925291)) (node (node (lf 29139004465171) (lf 125354526933016) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 103367511405016791359471638) (lf 8389615675)) (node (node (lf 103914654638229) (lf 125356405981236) (lf 103914654638229) (lf 103914654638229)) (lf 68723839311925) (lf 53332555767837) (lf 3490065)) (node (node (lf 3422855203) (lf 14228774996) (lf 3422855203) (lf 3422855203)) (lf 12953575613) (lf 1013431976714764448) (lf 3162439))) (node (node (node (lf 42334217805837) (lf 3244417) (lf 42334217805837) (lf 42334217805837)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 15906676909)) (node (node (lf 98966516727957) (lf 123155772080156) (lf 98966516727957) (lf 98966516727957)) (lf 104465886920854) (lf 53332287332425) (lf 139104060407996)) (node (node (lf 4228112407) (lf 2031798) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 123709890928797) (lf 3391773)) (node (node (lf 55528357437477) (lf 123159530176596) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021381) (lf 13134568226422339960868) (lf 3244369))) (node (node (node (lf 1302663) (lf 1695751) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 14027432137) (lf 16040943847)) (node (node (lf 18143619768329) (lf 117659019165736) (lf 18143619768329) (lf 18143619768329)) (lf 16711688361) (lf 123709622493337) (lf 8523849793)) (node (node (lf 35736342749213) (lf 12885450816) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244511) (lf 52232909938719) (lf 3244331)) (node (node (lf 127005338443943) (lf 139653010145376) (lf 127005338443943) (lf 127005338443943)) (lf 963883583378350214) (lf 1908841) (lf 3211615)))) (node (node (node (node (lf 4630814725) (lf 3539303) (lf 4630814725) (lf 4630814725)) (lf 11879653541) (lf 12175328519692063703106) (lf 9150634525732254580904)) (node (node (lf 11879587985) (lf 94568200896536) (lf 11879587985) (lf 11879587985)) (lf 11879702697) (lf 12544200349672429617172) (lf 974899)) (node (node (lf 102815008792731) (lf 138550008840236) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 14967087323) (lf 3227913)) (node (node (lf 123705863938201) (lf 17046683715) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866527) (lf 6510338081) (lf 3309887))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064422562) (lf 7315628109) (lf 68726792478765)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 122060287959238) (lf 8255266875)) (node (node (lf 121508719730837) (lf 139650057355316) (lf 121508719730837) (lf 121508719730837)) (lf 33538661785629) (lf 51132995575837) (lf 3227927)) (node (node (lf 1351843) (lf 15034081376) (lf 1351843) (lf 1351843)) (lf 12953559201) (lf 1892581) (lf 3408201))) (node (node (node (lf 112710479126669) (lf 11275395112) (lf 112710479126669) (lf 112710479126669)) (lf 8707709974640019669132) (lf 778319) (lf 139104127590605)) (node (node (lf 17044108140563) (lf 138548935098396) (lf 17044108140563) (lf 17044108140563)) (lf 16711606453) (lf 123709622509781) (lf 8523735135)) (node (node (lf 10805829787) (lf 12482797626) (lf 10805829787) (lf 10805829787)) (lf 139101174472877) (lf 139103053717709) (lf 3440927)) (node (node (lf 29140078338053) (lf 138552693194836) (lf 29140078338053) (lf 29140078338053)) (lf 117111747322053) (lf 15369543845) (lf 3424597))) (node (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 123709085524113) (lf 17114718383)) (node (node (lf 10330573011789929414664) (lf 16644374568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1116992775226982552) (lf 136904298930377) (lf 3162371)) (node (node (lf 18143888220177) (lf 116561118134336) (lf 18143888220177) (lf 18143888220177)) (lf 69823216705583) (lf 105785658223678075989245982) (lf 3440941)) (node (node (lf 6715398561535624495238) (lf 139653278580836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 40136939708425) (lf 57731139051561) (lf 3408225)))) (node (node (node (node (lf 319495) (lf 3309933) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 1794255) (lf 7449960491)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 990910679573102740) (lf 1666398940255895602)) (node (node (lf 119857371906203) (lf 105565196386356) (lf 119857371906203) (lf 119857371906203)) (lf 68723839311931) (lf 1810525) (lf 3244301)) (node (node (lf 123705863905425) (lf 117661166649416) (lf 123705863905425) (lf 123705863905425)) (lf 9371806279240076607646) (lf 106389051217826615441096736) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 59926672416805) (lf 15906513101) (lf 13429788191944845393964)) (node (node (lf 46732801155093) (lf 12215091228) (lf 46732801155093) (lf 46732801155093)) (lf 11363464594523139899412) (lf 122060220711062) (lf 8389501021)) (node (node (lf 8117414157133615939732) (lf 13423263816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187757) (lf 123709890978005) (lf 3424537)) (node (node (lf 1351717) (lf 15436734566) (lf 1351717) (lf 1351717)) (lf 680003) (lf 1892515) (lf 3539273))) (node (node (node (lf 112161729937549) (lf 1490951) (lf 112161729937549) (lf 112161729937549)) (lf 3288719399) (lf 1827023) (lf 1957999)) (node (node (lf 100615985504407) (lf 12215189544) (lf 100615985504407) (lf 100615985504407)) (lf 12282306713) (lf 123709622509769) (lf 115457101795695841518534718)) (node (node (lf 10671579287) (lf 116560715481146) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 9298167940976811344076) (lf 3227943)) (node (node (lf 810742502202319010) (lf 126458199326806) (lf 810742502202319010) (lf 810742502202319010)) (lf 116561924391109) (lf 65427854647335) (lf 3359063))) (node (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (lf 1450033) (lf 5839167571) (lf 16040960233)) (node (node (lf 88520954912905) (lf 12215222316) (lf 88520954912905) (lf 88520954912905)) (lf 67624193450027) (lf 8265118743802991411352) (lf 3252619)) (node (node (lf 53328528777233) (lf 126456722931776) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405487) (lf 123710025162911) (lf 3309873)) (node (node (lf 26940786663433) (lf 16913465468) (lf 26940786663433) (lf 26940786663433)) (lf 99135754527527676485877828) (lf 15638257833) (lf 3514795))))) (node (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 128107668906183) (lf 15638241449)) (node (node (lf 5436088337) (lf 2031751) (lf 5436088337) (lf 5436088337)) (lf 26941055115281) (lf 1744981) (lf 130857723298000)) (node (node (lf 1269787) (lf 13892943916) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 1794139) (lf 3449251)) (node (node (lf 53330676293649) (lf 1695811) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117047) (lf 8265145767599913156766) (lf 3506485))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 5436448837) (lf 15906726059)) (node (node (lf 15944596496403) (lf 116558433779736) (lf 15944596496403) (lf 15944596496403)) (lf 7084346957107568115856) (lf 103367511432038939215151174) (lf 16712007896)) (node (node (lf 85837127663781805736230924) (lf 116560312827956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860077) (lf 68725718605853) (lf 3260687)) (node (node (lf 8265006124671490523280) (lf 138551887888456) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4362575905) (lf 123709890961617) (lf 3195205))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (lf 90673421238059478307602444) (lf 15906611405) (lf 139104127639725)) (node (node (lf 117108525703317) (lf 13892812828) (lf 117108525703317) (lf 117108525703317)) (lf 103366241058964) (lf 53332287348809) (lf 16980345020)) (node (node (lf 4228128799) (lf 15033876576) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 139103053766813) (lf 3244315)) (node (node (lf 55528894275619) (lf 17046683727) (lf 55528894275619) (lf 55528894275619)) (lf 46734143692805) (lf 1603340847951945764) (lf 3293515))) (node (node (node (lf 1302673) (lf 12886007872) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 12396576851988690042896) (lf 13503516619794991923246)) (node (node (lf 1253401) (lf 11274936360) (lf 1253401) (lf 1253401)) (lf 16711590057) (lf 136903762043033) (lf 140203706269886)) (node (node (lf 14966841503) (lf 16644522042) (lf 14966841503) (lf 14966841503)) (lf 9298023808193998979228) (lf 69825498701911) (lf 3457321)) (node (node (lf 10847144907794660253702) (lf 126458870415456) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 98530627489893313900199942) (lf 15638257863) (lf 3359067)))) (node (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331913224) (lf 8560226109437932765320) (lf 16712016041)) (node (node (lf 14026940557) (lf 17046757502) (lf 14026940557) (lf 14026940557)) (lf 11215908654132681342992) (lf 12544200349672429731860) (lf 129757943038128)) (node (node (lf 32437673615379) (lf 125355869110316) (lf 32437673615379) (lf 32437673615379)) (lf 855787295844155546) (lf 6376087579) (lf 3383707)) (node (node (lf 123705863954585) (lf 15435874371) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309471) (lf 1843297) (lf 3211583))) (node (node (node (lf 40134925950981) (lf 3359091) (lf 40134925950981) (lf 40134925950981)) (lf 129205167038635) (lf 6241755205) (lf 1941613)) (node (node (lf 46731190509587) (lf 126454038577176) (lf 46731190509587) (lf 46731190509587)) (lf 3959840803) (lf 103367511432038939215052822) (lf 8523833451)) (node (node (lf 121506840682645) (lf 126455917625396) (lf 121506840682645) (lf 121506840682645)) (lf 35738221912093) (lf 68725987057741) (lf 3490067)) (node (node (lf 2886000675) (lf 14362001487) (lf 2886000675) (lf 2886000675)) (lf 12953575601) (lf 1013431976714698912) (lf 3227975))) (node (node (node (lf 9887797112474236461060) (lf 10201653272) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488486564) (lf 1695823) (lf 16980484301)) (node (node (lf 116558702772373) (lf 125354795368476) (lf 116558702772373) (lf 116558702772373)) (lf 12953510069) (lf 53332287332377) (lf 2089087)) (node (node (lf 6375596055) (lf 16912924796) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 139103322218701) (lf 3440925)) (node (node (lf 29139809902597) (lf 125358553464916) (lf 29139809902597) (lf 29139809902597)) (lf 97926090784102505085681668) (lf 15906709733) (lf 3342673))) (node (node (node (lf 1433735) (lf 1105999) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 15101206733) (lf 17114718443)) (node (node (lf 18143619751945) (lf 123156577386536) (lf 18143619751945) (lf 18143619751945)) (lf 16711688345) (lf 136903762026697) (lf 8523620417)) (node (node (lf 35736342749209) (lf 109964048269376) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 69825364418591) (lf 3309867)) (node (node (lf 127005875314855) (lf 126459138850916) (lf 127005875314855) (lf 127005875314855)) (lf 1035941177416278150) (lf 57731273498697) (lf 3244383)))) (node (node (node (node (lf 1105927) (lf 3359083) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 1695949) (lf 1925227)) (node (node (lf 14027071633) (lf 98966247473176) (lf 14027071633) (lf 14027071633)) (lf 12953460911) (lf 121510599237829) (lf 1007699)) (node (node (lf 120407194837147) (lf 139649520484396) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026805) (lf 14832853147) (lf 3326217)) (node (node (lf 106113677893777) (lf 13422420040) (lf 106113677893777) (lf 106113677893777)) (lf 140200551833775) (lf 6510321745) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 7315496973) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 92369446043676) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136125476) (lf 999917878962077846) (lf 8255135803)) (node (node (lf 121508719730829) (lf 12483739706) (lf 121508719730829) (lf 121508719730829)) (lf 68723570810925) (lf 68725718556701) (lf 3277079)) (node (node (lf 11476983971) (lf 15301640271) (lf 11476983971) (lf 11476983971)) (lf 869299194305052832) (lf 1925349) (lf 3424585))) (node (node (node (lf 112711552868493) (lf 11543830572) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 909391) (lf 139104127590573)) (node (node (lf 47830433718291) (lf 139648446742556) (lf 47830433718291) (lf 47830433718291)) (lf 12953510057) (lf 119311441764553) (lf 8523735103)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 121510330736797) (lf 3178785)) (node (node (lf 55528894341157) (lf 139652204838996) (lf 55528894341157) (lf 55528894341157)) (lf 125907840344261) (lf 1062977070777794724) (lf 3473749))) (node (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 14027399313) (lf 140203773485231)) (node (node (lf 10330573015638421454856) (lf 138549740404776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1116998272919339160) (lf 123709622395033) (lf 3187075)) (node (node (lf 35736342732825) (lf 117660629778496) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705567) (lf 123710025195735) (lf 3457325)) (node (node (lf 8486285992611741450374) (lf 16644882534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453641) (lf 136904835916005) (lf 3440993)))) (node (node (node (node (lf 581639) (lf 3342701) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 1925327) (lf 8255266859)) (node (node (lf 1812127763) (lf 10201096216) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 120960776315028) (lf 8523800679)) (node (node (lf 119859250970779) (lf 12080144436) (lf 119859250970779) (lf 119859250970779)) (lf 33539064504365) (lf 53332555817045) (lf 3293453)) (node (node (lf 123708011454617) (lf 123158724870216) (lf 123708011454617) (lf 123708011454617)) (lf 1581121) (lf 123710025212121) (lf 3506497))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416781) (lf 14027432077) (lf 15906726117)) (node (node (lf 29139004465157) (lf 102265050841116) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 1777753) (lf 14020088513050138345532)) (node (node (lf 8117414157133615939724) (lf 1491023) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 139103322218715) (lf 3473689)) (node (node (lf 24741763391523) (lf 2031695) (lf 24741763391523) (lf 24741763391523)) (lf 1613893) (lf 1925283) (lf 3162443))) (node (node (node (lf 112161730035853) (lf 1491079) (lf 112161730035853) (lf 112161730035853)) (lf 7449485359) (lf 1958095) (lf 69826438324327)) (node (node (lf 118209782161559) (lf 102265856147496) (lf 118209782161559) (lf 118209782161559)) (lf 16711606441) (lf 136904298930391) (lf 140203773386943)) (node (node (lf 12819095707) (lf 117660227125306) (lf 12819095707) (lf 12819095707)) (lf 139100905906333) (lf 8265136760400524181660) (lf 3309863)) (node (node (lf 1026919682362613922) (lf 16644751446) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 125358017413317) (lf 13208400242012188368966) (lf 3408215))) (node (node (node (lf 5435957261) (lf 15301640199) (lf 5435957261) (lf 5435957261)) (lf 26941189365801) (lf 6107603027) (lf 16040960209)) (node (node (lf 10805780629) (lf 102266124582956) (lf 10805780629) (lf 10805780629)) (lf 94905178124558541550665770) (lf 9150593986187843240088) (lf 3285391)) (node (node (lf 53330676293661) (lf 16644571200) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405471) (lf 140202833862815) (lf 3375413)) (node (node (lf 57727649128487) (lf 17047683198) (lf 57727649128487) (lf 57727649128487)) (lf 99135754527523827993837576) (lf 136904835915977) (lf 3539297))))) (node (node (node (node (node (lf 1327238) (lf 3506533) (lf 1327238) (lf 1327238)) (lf 10920940892388331929636) (lf 119311039013061) (lf 136904835899593)) (node (node (lf 82209907429036952849055752) (lf 16912449543) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605713) (lf 48933972369477) (lf 130857723297968)) (node (node (lf 32437673631771) (lf 116559775957036) (lf 32437673631771) (lf 32437673631771)) (lf 855787295844155546) (lf 6376104027) (lf 3482023)) (node (node (lf 87046201075363972919820304) (lf 14227767363) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3522869))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 6241787981) (lf 1958123)) (node (node (lf 29138736029715) (lf 117657945423896) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 103366625961301253300994070) (lf 8523849851)) (node (node (lf 103914654638235) (lf 117659824472116) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977645) (lf 53332555767885) (lf 3293455)) (node (node (lf 1335331) (lf 139651399532616) (lf 1335331) (lf 1335331)) (lf 4362477601) (lf 123709622460577) (lf 3227973))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (lf 130304007577771) (lf 14832738445) (lf 16980484325)) (node (node (lf 117110136316053) (lf 116558702215196) (lf 117110136316053) (lf 117110136316053)) (lf 12819292327) (lf 53332287348761) (lf 139104060407996)) (node (node (lf 2080595991) (lf 15302312036) (lf 2080595991) (lf 2080595991)) (lf 103916399599773) (lf 123709890928845) (lf 3277083)) (node (node (lf 29140078370853) (lf 17047347326) (lf 29140078370853) (lf 29140078370853)) (lf 55530236715013) (lf 1603338648727093284) (lf 3342667))) (node (node (node (lf 1433745) (lf 13422362631) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 12396644407632502292496) (lf 13503584176538449985582)) (node (node (lf 18143619768341) (lf 13892911144) (lf 18143619768341) (lf 18143619768341)) (lf 16711590041) (lf 123709622493385) (lf 140203706269886)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 53332690001951) (lf 3506473)) (node (node (lf 10847144907794593103878) (lf 16644833376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 98531217785703672605851654) (lf 16040911015) (lf 3277149)))) (node (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (lf 11879653543) (lf 8560262142083443769480) (lf 15638012073)) (node (node (lf 10805715081) (lf 85772107743256) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 12544182333624451366932) (lf 1007735)) (node (node (lf 10404368998033204142098) (lf 126455380754476) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366643761306) (lf 6107586587) (lf 3178761)) (node (node (lf 123708011454623) (lf 2031683) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866551) (lf 53332690051153) (lf 3244351))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 22541666230281) (lf 22541666230281)) (lf 102816082649251) (lf 7315497029) (lf 68726792478821)) (node (node (lf 46732801122323) (lf 16644243480) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 122610110881991) (lf 8523833435)) (node (node (lf 121508719763613) (lf 16644472884) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311917) (lf 68725987057693) (lf 3162391)) (node (node (lf 10699336765825203077155) (lf 14362992726) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 12953575585) (lf 1013431976446263456) (lf 3342663))) (node (node (node (lf 9887797121270329483268) (lf 10470088732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707655931444491223180) (lf 663631) (lf 16980484269)) (node (node (lf 116560313385109) (lf 126454307012636) (lf 116560313385109) (lf 116560313385109)) (lf 12282405033) (lf 48933972287513) (lf 8523833407)) (node (node (lf 6375858207) (lf 17047142526) (lf 6375858207) (lf 6375858207)) (lf 139101174472885) (lf 123709890863261) (lf 3490077)) (node (node (lf 55528894308389) (lf 126458065109076) (lf 55528894308389) (lf 55528894308389)) (lf 97926681079912863791333380) (lf 15638241477) (lf 3375445))) (node (node (node (lf 1433759) (lf 1695879) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 14027432081) (lf 17114718439)) (node (node (lf 10330320810210796666888) (lf 125355600674856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711491737) (lf 119311307448473) (lf 8389402689)) (node (node (lf 53328528793625) (lf 12885549120) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 105784551419033653416149022) (lf 3375405)) (node (node (lf 127005875298467) (lf 16644866148) (lf 127005875298467) (lf 127005875298467)) (lf 1035945575865442438) (lf 57731273498665) (lf 3318163)))) (node (node (node (node (lf 73735) (lf 3391851) (lf 73735) (lf 73735)) (lf 1400875) (lf 1794253) (lf 7449976939)) (node (node (lf 14027202705) (lf 12215058456) (lf 14027202705) (lf 14027202705)) (lf 11879686313) (lf 121510599237781) (lf 1007667)) (node (node (lf 120409073885339) (lf 12215287860) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 14967070875) (lf 3178765)) (node (node (lf 123705863938193) (lf 13893173320) (lf 123705863938193) (lf 123705863938193)) (lf 140200551833759) (lf 6510321697) (lf 3375425))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26941055131661) (lf 14027432133) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 94568469331996) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125460) (lf 122060287959190) (lf 2072701)) (node (node (lf 6936696433977169445004) (lf 12886392896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570810909) (lf 68725718491165) (lf 3375385)) (node (node (lf 1368227) (lf 15302516836) (lf 1368227) (lf 1368227)) (lf 565315) (lf 1876131) (lf 3457353))) (node (node (node (lf 112711552966797) (lf 12080021511) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 1712335) (lf 139104127393965)) (node (node (lf 47830836387863) (lf 94569274638376) (lf 47830836387863) (lf 47830836387863)) (lf 12953510041) (lf 136903762043093) (lf 8523604031)) (node (node (lf 12819112095) (lf 12482895930) (lf 12819112095) (lf 12819112095)) (lf 103915996946589) (lf 139103053717661) (lf 3359011)) (node (node (lf 55528894275589) (lf 123159664394326) (lf 55528894275589) (lf 55528894275589)) (lf 125908377215173) (lf 1892455) (lf 3490133))) (node (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 15101206673) (lf 140203773452463)) (node (node (lf 10330573015638421438472) (lf 139649252048936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1116998272785121432) (lf 136904298930329) (lf 3195139)) (node (node (lf 53328528777241) (lf 123158187999296) (lf 53328528777241) (lf 53328528777241)) (lf 11732696719070832476190) (lf 140202833862875) (lf 3522861)) (node (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (lf 48933166948361) (lf 16712016103) (lf 3473761)))) (node (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (lf 32438747488291) (lf 1925339) (lf 13355992209000642732074)) (node (node (lf 5570256915) (lf 109961363914776) (lf 5570256915) (lf 5570256915)) (lf 12953460905) (lf 118761551593620) (lf 8523800663)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 68725987057755) (lf 3162383)) (node (node (lf 123708011454609) (lf 125357748158536) (lf 123708011454609) (lf 123708011454609)) (lf 4362592317) (lf 123710025212113) (lf 3522881))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (lf 90671650296583557193433100) (lf 14832738501) (lf 16980484331)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (lf 12685058213) (lf 53332287348821) (lf 139104127525053)) (node (node (lf 8117414155484147122316) (lf 1695926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472891) (lf 123709890977949) (lf 3490073)) (node (node (lf 29139809902627) (lf 2031823) (lf 29139809902627) (lf 29139809902627)) (lf 46734412161093) (lf 128658297356450) (lf 3195211))) (node (node (node (lf 385041) (lf 12482723847) (lf 385041) (lf 385041)) (lf 3154468903) (lf 1712209) (lf 61030076833839)) (node (node (lf 118209782210711) (lf 105564391079976) (lf 118209782210711) (lf 118209782210711)) (lf 16711606425) (lf 123709622509721) (lf 17114710238)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3375401)) (node (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (lf 125358554316997) (lf 13208400242012188368934) (lf 3473751))) (node (node (node (lf 2214731785) (lf 15301927012) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 5704933395) (lf 16040960177)) (node (node (lf 14563877013) (lf 105564659515436) (lf 14563877013) (lf 14563877013)) (lf 94905178124558541550665754) (lf 9150562459341049888920) (lf 3293443)) (node (node (lf 35736342700049) (lf 138551351017536) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117051) (lf 140202699612375) (lf 3391797)) (node (node (lf 26940786647049) (lf 139654889193596) (lf 26940786647049) (lf 26940786647049)) (lf 99135754527527676485877768) (lf 136904835915945) (lf 3375461))))) (node (node (node (node (node (lf 872488965) (lf 3539301) (lf 872488965) (lf 872488965)) (lf 10920940888539839889416) (lf 8560262142083443769540) (lf 136904835899561)) (node (node (lf 10805715085) (lf 16912539772) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 51133264076869) (lf 130857723101360)) (node (node (lf 32437539397651) (lf 117659287601196) (lf 32437539397651) (lf 32437539397651)) (lf 104466222637226) (lf 6241869851) (lf 3514795)) (node (node (lf 106113677910173) (lf 15033172035) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117023) (lf 9371954918370892693662) (lf 3359035))) (node (node (node (lf 22541666164741) (lf 3342703) (lf 22541666164741) (lf 22541666164741)) (lf 102816082665643) (lf 7315529805) (lf 16040943787)) (node (node (lf 46730922074131) (lf 123155503644696) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 103367511432038939215151126) (lf 8389615723)) (node (node (lf 103914386186381) (lf 123157382692916) (lf 103914386186381) (lf 103914386186381)) (lf 35738221977629) (lf 68725987057749) (lf 3326223)) (node (node (lf 2617548835) (lf 14227767375) (lf 2617548835) (lf 2617548835)) (lf 11806208975238779502624) (lf 1013431976714764496) (lf 3342661))) (node (node (node (lf 24740957888517) (lf 3408255) (lf 24740957888517) (lf 24740957888517)) (lf 103915728511141) (lf 15906480269) (lf 15906676941)) (node (node (lf 117110136348821) (lf 117658213859356) (lf 117110136348821) (lf 117110136348821)) (lf 12819292311) (lf 48934106505241) (lf 139104060407996)) (node (node (lf 4228112411) (lf 15436529766) (lf 4228112411) (lf 4228112411)) (lf 139100906021037) (lf 139103322218709) (lf 3326235)) (node (node (lf 24741763391493) (lf 117661971955796) (lf 24741763391493) (lf 24741763391493)) (lf 55531042086981) (lf 1603340847750348836) (lf 3178833))) (node (node (node (lf 1695889) (lf 13422878792) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 123709085556937) (lf 13503584176538181550126)) (node (node (lf 13745439023113) (lf 116559507521576) (lf 13745439023113) (lf 13745439023113)) (lf 12953395353) (lf 136904298930389) (lf 8523849825)) (node (node (lf 18144022470681) (lf 139650460008506) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244527) (lf 69825364451415) (lf 3522857)) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (lf 127008023060679) (lf 1071984270166769830) (lf 3342685)))) (node (node (node (node (lf 4630683653) (lf 3506535) (lf 4630683653) (lf 4630683653)) (lf 15637749927) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 11879456905) (lf 92369177608216) (lf 11879456905) (lf 11879456905)) (lf 11879702701) (lf 12544200348022960848916) (lf 974931)) (node (node (lf 10404369013426501148690) (lf 16644407340) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104466155389082) (lf 104576584825608357357961242) (lf 3211529)) (node (node (lf 88521223381137) (lf 16912449603) (lf 88521223381137) (lf 88521223381137)) (lf 140200551866543) (lf 6510338141) (lf 3277119))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 5167947789) (lf 59930565189677)) (node (node (lf 15944596496389) (lf 138548666662936) (lf 15944596496389) (lf 15944596496389)) (lf 1482805) (lf 122610110881943) (lf 8523833403)) (node (node (lf 121506572181645) (lf 138550545711156) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311901) (lf 68725718556749) (lf 3211543)) (node (node (lf 11476967587) (lf 15033172047) (lf 11476967587) (lf 11476967587)) (lf 12953559217) (lf 1013430876934635680) (lf 3375433))) (node (node (node (lf 95118293082253) (lf 11274616839) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 647239) (lf 15906480301)) (node (node (lf 1237015) (lf 16644276252) (lf 1237015) (lf 1237015)) (lf 12282405017) (lf 53332287234073) (lf 8523800639)) (node (node (lf 86441664369572614550798358) (lf 105565599039546) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557073053) (lf 139103322218653) (lf 3522845)) (node (node (lf 55528088969221) (lf 16644735060) (lf 55528088969221) (lf 55528088969221)) (lf 97926681115943859833552900) (lf 15906676933) (lf 3391829))) (node (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 15101206729) (lf 16040911023)) (node (node (lf 10330573015638421454868) (lf 126455112319016) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 864791196094234776) (lf 136903762026649) (lf 211114689036352)) (node (node (lf 53330676293663) (lf 13893107776) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 105785658228184424664121374) (lf 3391789)) (node (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 1646665) (lf 57731273269289) (lf 3342687)))) (node (node (node (node (lf 188423) (lf 3506539) (lf 188423) (lf 188423)) (lf 32438747504683) (lf 1925325) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 120960776315076) (lf 679987)) (node (node (lf 102265185861787) (lf 102266661453876) (lf 102265185861787) (lf 102265185861787)) (lf 35738222026781) (lf 122060556427418) (lf 3195149)) (node (node (lf 123708011454621) (lf 116561655005256) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 6510288929) (lf 3408193))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 59926403964941) (lf 14832771277) (lf 59930162339885)) (node (node (lf 46730922074117) (lf 98966515908636) (lf 46730922074117) (lf 46730922074117)) (lf 1387137825643986964) (lf 118761685827734) (lf 8389615709)) (node (node (lf 8117288054694580748428) (lf 1491011) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570745373) (lf 105181121531399715726917660) (lf 3408153)) (node (node (lf 1400995) (lf 15435874383) (lf 1400995) (lf 1400995)) (lf 581699) (lf 1925351) (lf 3490121))) (node (node (node (lf 112160656195725) (lf 12080701492) (lf 112160656195725) (lf 112160656195725)) (lf 3288719403) (lf 1695943) (lf 9298226494919463764140)) (node (node (lf 10256777031044682629126) (lf 98967321215016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711688375) (lf 119311441764505) (lf 69826438225983)) (node (node (lf 14966595743) (lf 13893058618) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 139103053652125) (lf 3457315)) (node (node (lf 99517413499043) (lf 125358687682646) (lf 99517413499043) (lf 99517413499043)) (lf 125908377247941) (lf 57731273252903) (lf 3539285))) (node (node (node (lf 1140957193) (lf 15033171975) (lf 1140957193) (lf 1140957193)) (lf 16040583343) (lf 8265082710607389065360) (lf 9372022478413690945710)) (node (node (lf 10268893333) (lf 98967589650476) (lf 10268893333) (lf 10268893333)) (lf 1531963) (lf 136903761928345) (lf 3227907)) (node (node (lf 35736342732817) (lf 125357211287616) (lf 35736342732817) (lf 35736342732817)) (lf 106115691405495) (lf 140202833862871) (lf 3178801)) (node (node (lf 22542605918217) (lf 139653412798566) (lf 22542605918217) (lf 22542605918217)) (lf 57729259970569) (lf 15638257865) (lf 3490145)))) (node (node (node (node (lf 1237127) (lf 3211631) (lf 1237127) (lf 1237127)) (lf 58827831894059) (lf 128657491869900) (lf 16040960235)) (node (node (lf 82814444134824463330082835) (lf 10201194520) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879653521) (lf 120960574849172) (lf 7986798679)) (node (node (lf 85835946946058649289785356) (lf 12080242740) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570860085) (lf 68725718605909) (lf 3211535)) (node (node (lf 7084274890716363292816) (lf 126457259802696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362592305) (lf 123710025212065) (lf 3547567))) (node (node (node (lf 756688309946753158) (lf 3473789) (lf 756688309946753158) (lf 756688309946753158)) (lf 90673421238059478307651620) (lf 15906480325) (lf 15906726061)) (node (node (lf 46732801122309) (lf 109961632350236) (lf 46732801122309) (lf 46732801122309)) (lf 12685058197) (lf 48934106603593) (lf 16980476124)) (node (node (lf 8117414157133615890572) (lf 14228570196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665325) (lf 139103053766869) (lf 3522841)) (node (node (lf 55528088969251) (lf 16912449615) (lf 55528088969251) (lf 55528088969251)) (lf 55530505183301) (lf 1876069) (lf 3244363))) (node (node (node (lf 9961593105864873607174) (lf 12483354682) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 819742003801809030) (lf 11274838056) (lf 819742003801809030) (lf 819742003801809030)) (lf 16711688373) (lf 136903762043081) (lf 17114710206)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697964) (lf 1826911) (lf 3408169)) (node (node (lf 56627600613411) (lf 139652339056726) (lf 56627600613411) (lf 56627600613411)) (lf 1630279) (lf 13208364209916567142438) (lf 3490135))) (node (node (node (lf 3288473609) (lf 15436144742) (lf 3288473609) (lf 3288473609)) (lf 35737416622121) (lf 6107619411) (lf 16040927441)) (node (node (lf 10805780617) (lf 109962706092076) (lf 10805780617) (lf 10805780617)) (lf 94905178124558541550600218) (lf 9150593986187843141784) (lf 3326211)) (node (node (lf 53328528744465) (lf 139650862661696) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372719) (lf 140202699612319) (lf 3424565)) (node (lf 57727112224777) (lf 99135754527527676485861384) (lf 16712016101) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f643d74bcb8c961afa07cc08d01f200fa5e4c4db09692f1e517875c978b0ad452b848a80af111402b4bc38aaa127a5e0c32912fd2efe0588bb28f8b1f142084bbd856a2eee3be80ec9773132c05c8bb2976f18245654bb583ba0b225d9c0f517631df415a4baf854a0c4c15a4bad93e22eae2d889f6975314fc28b4ba788c20ff25d2c6950d76200c2e14ba388f212fc1e0848d157617025d0c52709152e7e349848a94770c7c51d47cf8f9e0fec41d87b0973b0f042e04b6f856e2c9e34b848a956b157c25c4763956a1d8a41fc6bb164e122a182c11106090a5e1f085e0851b0a5c1468072900720fc401473f899e2dba39cc8310e711c26384873e8e3f1c7c02f42b1854a07341588b9b8efa03d25ccc3e10bb52e5e24f8b9587760fea5c9c15d02352e462fd86a28e0b1c143b1476190621d825c7c0b316dd28ae5158760971b00cc1054b8b8a3212423dfc7bf08212e2628084b6970f1d8c414873a94b329643e74b858ffe1d7a5c1c0db096d2e062f485c296ff00941054b7d899606040774b7b817a2de62948b7589922dd25bbc3c115552dd61e0849096df05d45b74b7387761242302c6050d452dc62668b6f806603d25b6c0b909192dae0e98b2b0b811f06306868a8df7104437d87c096d301541294b6782b2046a39ec7f90e792d961d38a2b0e712d8e18d82a5149529560c58a5496c317a42e04b5f8a7e127a5aec0b905751f6642287d896b70ddc1844b5986660aca5abc51302311e3e02f83750e46208c3c74b5582ae02440394b5387ae125a5a8c66b169f18f43414b4d8ae612c25a5c5750db92d262dc8004968f15dc5a2c66d0db92d0e150829300e52d061c286de967f18f43dd4b3d88e601ca3ddc64b083d1bce37987bb08212cee152831305652ce641a86f48347056c08b41a18342018c0d14b378c2a170259ac479094d2cce1fd808107f12cc605c84cd056a1a5c2464b2f8d5e0bea596c5c5165728741594b29925a07344f64b27907a1f4641887d0964b0c445544a118c7a2842591c229060d2c861c4807302220e2c1844389844e0e2258fc6ed11d52c763de841087130e24183474d8c561afa383c7070e992c6e37688ae963324cc18d88f887230e3c1c88072962f19144bb4b158aee1b82385c70b0f0e0bf2589c22906192c460618ae6961f08b4183437b8c1a2b421bcc37906f5293e5278306961b1554585c3490d852c2627b8b078c121a8a582c54f0d852c0e2a78b0186b21b0a57fcacd07b92bf637689f895f7119c2d74af98aaa2bde1a986c295eb153c0c8846f09e616ba579c325062623ea578c385070e01ca577ca5709192bb625d84df091a11e44524aeb86920c22574c32506522442573c55509352b962dd841e95c7295c15c4ae18b8a2b7e40187050f020aea56ec3510d852b6e21e83dc95b30d5c56bc1d705851d2641d874895ab19142e946c986ae19343644ad38c56146435f4ad1852a19343454acf8d7e16cc5084acd887e10f435f4acb89e21a8a564c6450d7d2b1e33686de958b0f9c25b4291852201ca3a5c7d110621d2a561c6490ba520fe414883e95830e0c36f4abf856e2af650e85c486f70dec0394abb900620a43e94ab984d605540394ab790c628b255ac7050f011d3e384874e8ee720a43b947ff90761ffa559c37d0dc12ac63cb83a6955f0d445544aad866a14b40914aa38ca62a8a555c47909192aa632686c0954f15dc25a4aa58b6224aa551c3510d812a8631585c6953f0cd429986ba95371cbc3a0c8350e811dbe41d876e8eff2a6c3bf4a9d9106001254dc8310ee12a6642b8004952f21445164a958ca61b02548c32715220ac4549c7770f2d214e429800495230c9c1d34a8f909628b2546c6530d8d0b8617682e112592a2e27b84ed139d2a2643889a900e52a1e23785ae950b218c002480190622002541c34d0d852a0627b84e113b529fe14e868894c319045304a7d8be61a8a396c8330e5929ee0ae811894f310f41ed4a7780be104438f8a75906a1ef2539c3bb093929c62738a6f8a92126a536c5ff0d4529ae2738a6494d315543614a678c8a1b02532c54709351fde3fc87f6908721144214a63822a145a530c651083d297e2a6853d083d1e16384878494bb19ec2d54a5b81e21df63be8a5990761cda52bc7d50f0529560cc807294a720ac34c4a5180be00e438e88330e19293e1148004949b013c12947278f5a1c0602f87010e4d292e0e282b29493013c04b4a47866629160e982b2948711e434c4a4189c6266251fc2a50d760ad451ec70310791f5638387d494770a9415a4a398976136c2458479133128de129824f035e08c241cc83b107128d623a85aa9467045c28b4a318ffa28be4228808945b16d40024a2b90621e62514c1230242011c0838105144f000402f86f5106a1c7a512c2a512a60e3449c4a238246048402681070e321be600086f78df21bda510c2b3143f170c50ec781143720a44014a198fae0e9c3cec7090f39285e29f8551083d28561c1838d06b9284e41d87ce942314ec2a5841e941f018c0328396941b02841614a0b8002104437b882f0f7d28262a386be940f0d3436047038e061dfa502c475053e1a2237fc0010e021bfa3bbc83b0ef90a2602f82890e3a20cc3bb4303868a0c0c1274a03832a06240394a018ce21b7a4ffc5430aae107a1eac3d5092d) (ReplayFast.packedGroup 6 0x29d605c8bae8ea711e423e8a7501ad06163a98184999f239420f4ccd83aa1712665c3c119932af415c4cc78ffe31a2662c209196603c2661c4f10c09330623d851b091532fe0218096997b014c51b4cbb8d3a276a65cc5b9153932de2da8a9c98ef1e0450d8c7698c7318c3af4cb58b8a201c40287850faa0adc34b8b6c813f07145ae87810ee61e0c1418243047e0124023809e8de7090c11f804b04361bcc38a4cb383ba033c16440d185ae253a04fc0b9054a086410b821b0f7e1f1437c870108fa041c068809e99631e9438c4caf85ae23e2656c96f083d32ae304895299532d743be8b70994f1c141054c19838a3062652c7830faa2db2651c017002a03c2650cb5d193f1d8c1054c9d86b61b0a64dc35b0d8d16162c284b68f571eac41883e3056e176c3a8878099330db41b786fc992f17b42e14b75816614a45ba8b8e992b31ec1fd4c938fa6324650d85c496eb1cdc5098b74991f1a7c646c8110bb5322e490841e9913033c0784c87830205cc4644c85927a107a641c47909962df42538c818fb21cd22c2c0dd0b0a12c263fc4cb016614a42454c7d806625aa63dc7b10ffe171263cc3bb0b8931de3a685c298eb146c29287c48b97172c35f4c738dfa1eac1f24c718c12311a637c5810dc131b626f860498d70734634c5f118cf0f042e24c658c9217fc3424c638eee2d8a630c4bb099a1a8c2fd895298bf27cc2d889ec98bb00b40bf80f498b716c44f94c59843206b2141c283008a090a62bc46113c5315648187ba98a70c443614c5188fa122a627c4db0d45313605c82b49897136c2304c498bf6311e26f86a2988b1cac39d4c3f8be230fa3b5c0010ed60892621c11b027531062dc87b6941b06e45064b1d8392170a526ca4d116a0c5445d4a4d862e0cac47d44618bea1a8a042c04508c20212438c1c9041521b647188df144d213623a85ae908b11d4345483b868a293241ac7010fdd20ce1c6830e90630a9c15486f8905f110c21f849e905b0e34183430586f20c1403948298a260c3240ec8790009205e4438004902b212c002481390b60012406c87100091fe643a80048fdb213400247e3911600123efc85100091f0e436841e8f6f008c00243ed88ae0fb21f4c45707d10fae22b83ea8f2721b400243e5889e0f921f1c44f07c50f961db83e487c70edc1f147478f261d1a389c7930e2510463f6841080bf1fb402f40018fda000238dc7ed0e351d6641787588e6320bc39847ab905e1eaa3dac83516391bd641a86f48f4720d43d14717906a1c5a38ec8330e391ea6419881c8f3f20cc3d447678f3e1d9a3bac79f0ee91ece41887b28d3320ec34c472590761c9204fc7f9013d02163fc80848eaf1fe43ef47558ff21eda390c8290e411d46414880c8e5720a43da4729908a1ca2287c8450a1d06b642281ac8d3320b434c461d902e1872394c8130c391c9640a861c8a1f1f8c28744118f8610420d6c75503591c863ab81ac829f1d440a7409f8e56027a042c7290109017e392805e8e3b1c7402f46fd8e42017a000c6fd000128a61908a2898072fa46014aed89ee2bb251cc4f11471198e2298662971f13245c74a51802a294252fc8e514bd199e229866683cb00640f241e38032078a332c4530cc9118e2268462879b0ed41e6457188a215c22b7c4510add0f3e1da83ce87970ed41e54039802a00e201bc015006d00d600a803487cb006c1f243e380360f8a232c44d08c9035e00b80d697ab116c5ea4b5588b22d5201fc01d007d11de22a847681c3007c07040df803e037a0f9c02103e507c601081f08b0b11642c2458988b216222c1c4590b05161e22c85868cef116c33b4041803a01025e9c27117a503e600e80f8967315dc2d447238e46017a53ac00116721cba2b6c56d082229d43f446f58dea000261fc3c107f530f606784b69877286c2e44c3985fa1dec3c3c8450f0d2ae60488ab8986f15d43704aa789ba2a9a61ac57708de13642d34c3385360a3c0394c319476294e3bd8a49908a294a3dec03b14911d0e08686f780021bdc3a146638822198c3de8835103d30be28886e0964f2c9c15a4c2d803e00841644809908a20242ed4bdd92ae2f72615c66b0dbd30a644781cd1151309e33685e696430d145904c2587762b0a611c61f0dbd308606784b8983f16dc4a34c1d86fa0c1a5b4c56b0ace29da3a9c75300bd0f665b483d90ba51d4e38e88330ea50e6603280630731208e22c84550b591c8e4118722983716c44b04c19839a242a60bc513061129262398a489487193c343482b908a20ac5214c1586720df41d94c138bee19b43444c118cd618fc3434c0f868a30361158306981718ac2e94c0988f2122a603c87f00093016138830e98071a2434584430c3e107a600c5b113e12ffe28884b097fb033c2534bfb8b6225da1c0c43d086e101a1bfc38106fe01ca5fcc33b117128865d28a2097ef074c0e288ec97eb008401185e697e70df419d8309076604445a14bf18aee12c252fca5f11652fbe1c9839500e52fb623885ac97d72f5c2e34be988b611543444be788f212a25f2c01f00092f8e2d8894497c316c44f04bdf8d221a3c5e24bdd90be01ca5edc5b112f12f661c686e097af0eec2074bd58b6216cc33b4bd38c4e08ba5e8c2a5063e0ae25e7c47f0ac2128a378c8330de200023d2c82f0f491c464178710979b)) (q (ReplayFast.packedGroup 6 0x1e04381873d0ee61e645be8cdf047e0e9c06a825f0f1d07de05c8a11129e039c4ae818110ba25444aa85191a562f7c3e687d7145e1e743c287091b322df407a8cdf039a06f40e581fd03fe07dc513895f074e099c2d885dd12c1285e6c7896712660b4448b87a711b628444a780e712ba362444b818110be0fbc6ce896115aa17fc4af81cd195225646cb8d9f0cf219ac50b4d979b12225c508894f01ce25740c088db12660b4448b87a71b1e259c42f83ef1b3a258456a85ff12be073465489590d420fac25b82c70dbe189433c8a17942e1afa56ac7a71422253c073895d1b12225c0c086a31b2e13544ac80b916e232a439b81b9039a35644af83bb15a9365e2f783ef1b12039c4ad84f90d3e0f846cf86590cd6285c6cb8da190121ff26cfc7a71422253c073895d1b12225c0c086df0dba0d940b185830a7e1afc6cb864d100e23ec3ce8281074d36762fa84610cda1b7c36e82c50bce12b41f44ca9817232a26cdc0b10e7d09b6345868304da2f526ccc2bb16ba02c44ac85551175363e508894f01ce363a6cbcac90d7e257c3158c97839a325a6c7c6eb12b932962f58d8e97632ec407747a79422253c188832715e622ec360864319490f361e686ff0f4d36562758b90994b255c36186551949364e22186c29b230aec3be873e9b1f1f6c3ee87ff0e561d442e283fb03ee17826c6c5ff12bd362e23c848b1af7128c50987da994b150c20f40e781ce284616b893281cf2844073895916c3139c35140e79422039c4b086a309ea13c444b895312660b6c16888db122e2d844af8c618be20f046304b619836039e6bd84f112a632943158a11189e256c5b085eb01cd35ee50886a281cf11e425f80e7078214642e08c3b957612225b0c64512bd039e25f83e10d3e11e41e08ba30b821ff440287d90eaa12a425183f907f6157c22e80e70b4e13d444b4a11994a19145084b31838a362a508c95f187625645088b6106ae2cc448b4b6194220c4461d895912be329431588fb16c2201c3c28d7b03a6362e5ae8d8a96c323ec2f48b610782254c3078b1d11b528463618ca512ae28426c3c1d3057530ee3508ca51876183c6c3843f07b5361e2a38496987730ec6c54d838c86107a61dc5470d8630ec15f8a6a9877236c4af8917039a151c35085e9194a18ac1888d8306b622ec058849705760eec61d87809b07151c3508ca506ba360c34085ae9b0704a45354ca5994a28244ac4ca59b06257c4a78ca51b0e35ee6bd89169b0f2cc43604c6198c232d605c8cb49663361c2f48311039a18244a983c10b8a201c40287850faa2cc46c5c8971b130b744994d878c16236a652c95f0d82329456589529b0305cc2458a5901dd3296627895b194a360444b4ca5897e0f0423c8ca5117602cc55587d70e1234c446d8d8585b624ca652c31106b20d6c48b88fb03a632926c1c957159d32966528b5c9b0313d43514d7f894e32040774d7d990212a250bc957142d35ee16889329af310f42e94d778eae203a6bac799074d35ce2f88033170f082c5c380f294f329e424d4d71959a0f6a69ecd3d0db928ae51582089adf151c3614d6d92661aa44a54d6b86520c6448b4d6994ae0ad26b3c181177135961688313125d358e4a782d11a21358626a84b084eb09cc13a86de95df09bc6b0400b816a002407a87370eee284c15b801116d90026004800b15dd35860d9822e85230a7c1484d5f8d4617d430483ea9abb13340598173064e03bc6ac87369ab7136c5f84d598eee284c5984d5782c20382577caef056d35560908123028e354e02687170e3d32d60e68cb48e4f17742ed81e10e4e0f8a6a8c46f081d353e1ed84969a9b151423585ae9a9714e42ba85a8815f009c05780f49a9318bc58e4d4788fe12045054d45895212ac24086f90ad31efc2b486fc944f03540698a2694870a6c2368a429a870e346154d418ce61b7a5e6cbcd07f934fe2f783e10d3e0ff422e86831a7b19642ed4d3b85320d3c1d94d398c6a2c7269bc69f154934d623784f10b5d34ce17d82fd0c2e04343a387c49a6302cc0b98b709a5f136c59c4aab89822aaa3e7c4cd076e0ee41da891b0f9e2db2696c72b0fa534ae2608c089a5304140b381209a4f132c5d04d25958623ea691c04914ed348602c813e9a3f266c1f389d49a3b16c42da8c069a3711f42464d0f84b2343a68cc9450b6a204a68bc26504b6081234cc2ab0d31198e12d86629a2b19ac36e4d1380660f323bcc3c9039e1712145c71f00be1bd43bc828b034d344618c831f1231343e02f8d0d8ef20a2a685c4111031342623d8488956f2adc4bb4d078b6a2072682c03307f5340e6518cd114ed34060be86fc99ef33dc0794cff804e073c1054cfd8d261ac4359842b0f89069e10581a70411089630c822499f70f1c31c4a0d941a082a67cc1b9041533de659820899eb08fc12081c7009527064e0841e935326a420f47bb8c8a1eea679c64b195933c623585aa99df00b40b880f48f7726d43dd4ced8c8a24a2675c46f0b5533a6322890a99cf19144654ce5854a3132671c3650dbd33860df85c299bf00b40be80f499bb10ac6694cdb802e00540794cd9869a0d6445e4cd78f4a0f3266ac7c50dfe0aac524442b891610ac2464cd38df61f9429b450f88f6042429085050a1d33461dc83b50919052e0b5814b01dd141623d85050915) (ReplayFast.packedGroup 6 0x1d4a042c17901090c1619d830490db213c4364d9789963692598c6091661357e0118d5e98b30aac62c4b9d8bd62e72632c29918c9358e6cb8d629acb0c646b24c558c9a3152674c64d19d13906481841e9c7f26f420f4d89804636221f6c02307d90fae01183ea9c7b06cc0f94d818a6636023b1c763056538ee3b38204988b31140794e398162234a539c5c5014229ca71bc62f0cc938d632186c09007200c35d4e3386861b0a666c3c519992ec62638bb09c63271420f4e2f88ea16b42d38091180502662f585c2801f00cc2678dd901e6003c04c86fe9c5b32e44f94e2b860e08a454e44038972100c25a4e29803e008c25b47fb8f0a1fea1f4c02307d1389e1a486c69c4b0d4c711c5570d89367e6b08d9f0b0938860598b789c3f09f46f84e1d8bd6178214bc5eb052d386e1df83c5141537de3458df70d1138663fe88010fb220f4255858f0d75385e1c686de9c2b0c4448c88bd0572074c1ad88fc9c2722e41a788f89c230ccc0e982b89c1f12b436e4e0d8a7a145a705c6df0dba38260b185829aef128c6bb85da94f329e424e4e0787c20fe2702c2210e51380e0a980e09c030d0c1844dff8a3214a458088b89bfb10fc1ee4dfb870a28025fec55f17f937e65098d2a9bef187c33b4df39be637d44e484c5138d37d626584c113a937ce45188a7097a22926f8c7230e8a29dc08686b105f9258e1a1834d12c60dac4bd4def830237626f6c15901c137ae05a802901e9087e3df821f0df929962688a6480f701ec1214de99002170a6f3c5331a55379668f88a7139223ac4f08cb5899a17c465a4de3817a02c44514de1866a0c9c4be4ddf8eee20e415986950d75230e461841e9bbb299c56483110a322f126a7c4d10a8e353a6edc2a50d5230e45ac4a61937a298259fc9bd167d376601984cf01e91fe619082fc8f6f00143fc87b7003e12e26ebc8f9038a23626eac7c30009374e22d84590db92a1e2728a869b9f073415480a5056d142e2858dce9ba3036c26b84b69b9f1bdc0874db39b5e2b1c5a18db29b9b29cc2e24dcb8de21e841e54b418cea2d02372c66d0dc937262e285c3085a0f2a6e3c54715c3126c24b80a107762b826e2c64d1411370e08f81230a0e043a12dc25b04b21772054c0a9056937060e186f89b7f19341ae4dbd839a17226ddc5570c961b1a6dcc193030e01ca6dbc4d3096136d62378688967b304c6d78b3c9b67304c2398af09b6318f43604daf8cda1b740b186de9b5b03444b14dab8226145a6c6c45d0d1135363ff8d389a7b20e450984890d261aea692c4d5093532ae30586a2983715240cb8435892e16bc21a83da977717d44ab4b3189e211bc206803f011a023c69a85ad0a22300a4abc66d158e179c2dc827303e1254e26a80de92a3139c17780c714dd236e061849890bf202c509848881a3034449945618aca158453b40d181a20b4448b40e78abe34f2068c0e712ca0b5c4a780d10dd2259a42ecbbb05750346598895910be03444ad84d50d4631842fa83eb12ad03464a8816505b6236c598895905ba225c16b894f01a2349463085f50bfe17a4350895312c221744af495185b6236c598895910be318469285f50d420fac4a8895b12af12c42bb8cab12b9254669285ff12be07342fa89610bd22cc44ac82dd112e31844a9803305ae253c068895710be131c6a588bb10ba06044ae8c1b0a9221345f7485d80660734263869f07c21b2c42e895112aa2e6c05080b51a9a0acc41888211b1a203c3b288050bb6170c30a8d170cc936363aa8a7307f5353634f877b0f061e04517873d0e0a176c2f080f30416345c0ef8287144d352e058817317372e6c15d4d259662256416b894f01ce259435184e70dda2572655c2d7129e039c376896498d70aec15980b5106131862758b069837255c2738d4d1a9630ac20f4b3196620b7444b4b319662034607389651b2e0342598cd8d12a602e46558c6b18c234941e0895f05b6236c5988c1a9a4b12ec0738965155612444ad852709b62572598cc6b18c236344a980b9195612ec073896510ba25442f78cb512be0b5c4a786ed0dd2257426d895b1a562aac1f0851f0d6e0eec1e18dab0ef60aec59881b91a4936ae34f84790fb22f9c25180d50ade1fac4188a48996b0f0465a4c6b8c1631aa630c7d70f0a1f343ec8d8d12a602e465584bb01ce259442f82d7129e1bb437482bb189a25744b386910d2e0a9c26d895b07d236ac2af84a307c2258433685b10bce257c0f58c6111b536ae4ab885f0dc22fbc6d58b4512c136ae03a8cab09b6256c51787d9097621744a8895507c22f9c6d582db11b536ae1f085ef0396176c2f08265144d363665580e712ca13c44ae86ed01a132ae35182dd112e039c4b282d7129e365c16d8c6b91b636340e68b5d0f02286c6358caa9b530db41b78a769b4f0eec24f4da588f202e45d04da38bfa179a6cfc4150a22353a6cec7770575366630a86649b2f0b446b541ed83da0b2206fc4b701be12c26c7c6550d8d037e0b080de9b130fb426f83ea9b0b1c7438a804a95ab11e42514a1787f2176c51787ae942314fc24d47a78c9a07fe1ab86c083ef0d941d340e79b0a28444a780e712ba362444b818110ba255446d893305a2245c3d38d8f142e254c3048c470d46256c25d84eb12b202e40fb8ac90d7e257c315864d039a23ec5ae82810f06))) (q (q (ReplayFast.packedGroup 6 0x253408d800f0dca11d460547c583a220c2372c9151a321b9c4a189490b5e0ba41758d3509ce236444a8939196a24fa149ca3d129623e419980a102360a84007885b127a2fcc1d989331ada0d941528a3b0ef61e043c38a1b05fa040c09d805101161b944a281d305251b9638586e519091c2e31d866b0d0d1b9628b86db10521a22149c94b11f216fc31a82930cae187c5c0868885272e04345411b801e046c361894a8237395c149893311f20c8c49e885b0dca2bc44a686af07560d9408d80a1001e0a9451d877b0f0e0bf4081813b00b2105c223843b0d0e1a2c3e286770bea2522372c8f902360a4c49983b31026003c49e885b16862d044a58e55122a20941d9829d11b224f442d8b4304f20284007863516ce010c09d815d0e161e043828a1b192e251c5e889430dce1b944a64bd18b5233ac07e8939112a00cc2c24b678c6a0ecc14e88d903920c8c13c80a104861dc43818a3b1cad2d0636283030c96321402c811302750a4e08d88f9147a252c1498d18961f045409d4a3d801e393c3624293927a216c0508e570c6a0de419981d305761e043b983b304f20a4c11f821506091c2e1528e108237003c09c885b127a046c1bc811100e62c3c409411b8e16003c09f84471c4a252c47c8933064624cc007813f0e161054021813911f2046c0ad8813076609e414e88d912920b7c48a8b631bae1e043b982430c6a20962da89448f8b09dc343470b801e3482181c63d0d89003e0078e5684a7144436e41d784e20c2a0d7c17f005a03ca09ac05f104904ae0198938801f094c49f8949147a1a8c0eb8c1f12862f4472e893f129204ac51e82eb112a0ba425d870b07660d94007813512660c7c0d78b40826b216c49e8379009e04d4181851308863212007c8f90666003a385c29916ce18c619988f8835f0d9472e8bd1129204ac175889501721ad442d893d17e62bc44998d6d009e0a9451d81350ef6040c385400f817223644a486b50a32047442d893d1276216449b88f91bae39645ae894d0ef61e0c5f987870e7a1f544998d6d1a56124424582a5035e0bec4a0842d08f611f43188219189e311c3e28d33128624e40b6800e96cf02e428c885b127a2d0c14c83ab1bae39645ae894d0f061f546958c6f12812d06373894c947b0ba451e88d883af39745e8893f12920ba446c8b4103ae28f630485ff1272251465a855985d622520ebc4170d6a10742ac893f12920ba446c82eb112a075c661846f128a300c0e6829916ba28f447c41d785d6225417488d9127e24e465a81d684a72f442a48253128625245b386e710b624f44a68af118552d9e5e88e5d04a62d042a489430a821ad4095851910b624f403182a107660d9417488d90dce25345f9866b18c235b472f86dd0d76160c31584d50d0e1a1404585f5026a0fac5b384b69c8f13544a98c611c8d397e4208785106e1e1c4998d6d054a2d8c17d82b311f208540dc863f04952d0642d893d063e0ccc49988f9053234ec31f822b16820de272ecbd110b624f46dc81971286396e3738dfb129928f63c08a1b147939663738943183f14f42a68c8496df284c5b74c0b8dce250a095ce5502552f466ba894a83b3174c0d881d8905317fc4a4412b922a20a4095893f04a616ec409412f866618d40e981ae825704bc47c812b0142146442d893d1aea252c199894905d2375c15d87830e061f5441e8bd1128a18d40d786bb12661a945f9894c97a317fc35184bb0916124434983bb18161aea51ec1d70c6a325c60f48298362204a129c5530a8232120ebc5b3128906be3548a3c825f04bc0508519053220a449981af0c5619344a58d6d04a609240dc81d7122a0c7c51ecbd1147a1aea129c64d129618ac095821504a6395e48a8e5585be2522129c519054a0c7c35d88371a761e1c1b282fa835f0a64097824f04a606bc4094829853204bc4148e55049d20a6221863f190a20a472ac2291025394e08a83089ca3188c1834e4f8c9618f46428e4d8a861b0a6bac6c11b76150c31e8c8483af075c40947338e461ccc06b4c6b865231aa5a0c04f049d21c60e581bd0df107c62f385b915822d040f847f58ec235d22c2c5f110e10e8e35186090bea0fac1d1892f05ca0b4406f43a38d4617fc4f785f50c1623cc30483eb134617a472680cf039a252c06d88af196a274425882d71c9e0b1c4be867f0746286c2e283bb092e167428886df0b090e8e22e855f0fea0e8c050849b0a3216744f384cf03021662727c94b05ae0b744be86a30c1623cc2ff82af0bea18241f589a30bd2393406782ef058e27bc4578cb513a212c401981cd055e27d472783a30e0a286c1058c970b8a09e431583bb0d0e127424b86250a2227042a980c89c9f12c405080b1093a126c468843d0a2215244e08c2b0b090e8e3c0873b006603b41d182ba96ff17b40e687051436325c2e2862b07761a2c207827916fd39365838e489c9719c43424e49896e391e23083ea9c8b193c31f89c0827b045409e4e438a5202f423c84bd1789386e3518e158c160bba6e5c53f0d7d3696315864d0b86074c4894d81816636020bcc3b902f133561da8cd4813f0cc404f4cd999b23852513c3b51c3515862288560817f005c5134009817e00222b4c4510ad12da62288b688a1f1acc28748098d3e20226a5c3b51b95351e1938d4a8ea70ee46a34179802e) (ReplayFast.packedGroup 6 0x32d45fd4e4584d21a6c674869d04d2391416b82689cab07343478691017232d415b89a313361e0c3ea8d269c9f26644e38cb513ad39164a08c49127e24e465a8be299d30b5c4a34c5f85ae2502134c9b90d1e1a444bd89cf017209a44fc8c5f13ca132c674890f038a0adc3c187d518fe0e6469dc8cf0a322bda674c69b13e60abc69d89b912f6273c13489f918be279426580b90d1e1a4415b87830faa0e6428c8adc98bf1a744ed869b13e6317c0fa80e3196a33a44d0426984d2389e18f83350666376e6d68dd7919e374e182890e9a7716c4594430580ce092454e426980ce02e44a4869d13b61a6c4f989b912f607d4071868f0d1a1a44626877b0f061e1c39e87d51a4e27943678ce9134200cc2668b7101e22f7c0b28141019e147c29988cf0b6e2a6c17e8dad06ee0cec69d83b305922bbc13482a100420c1254dc09b021a2a6c06b4ce987ce13642fb85b708de2d346748e3f081a10f457d808d007d26e637489b8977f05cc5df4c778bfe313a4dcc6eb0d3a26e44fc8be593ba2fa41d14869814202e443449b997ca1bac34e869b1ada374c4ec89e3189e26e42ff89ea93731a6c34e8dd313721bac4f189d9189e17a434881cd18ee0ada4dcc0a1017226e26e9c6eb08c2374c5f0c4db17c1374e34e89d509ce13c44e38999196a16c44eb4d938b7220726b6c69b1c5933a62fb846f080d316e34d8c5a951b0c441928a8d121d2f96375869d0d1e1a4428c8be509762fa46b689e50a8e153c4e78ce9119d35b6375869d0d3635b44f189d517c3135426f89c9133632d45f04d6d89761464347869109ce136c2a789c7118e33a605c832717892fa64fc89e709b627725f2c69d17ca2fa44fc8c99874627725f4c5190d36152c29d85470a9e33a464c86a30bea2fa2674c69b13e616dc71f4c9988c2315e5db899e97d3273446680b9099a0c9c5ef47638d221d8c1054be58dd61a6c62b89e4937b33a432489109373276469289cc936b135423049ad955224124cac94b127e155445c498393e6276c4e787ad13411df63488027016a03d43be82b6927b273c467855513f1248639880d691cb274446885530a822702450c5550a7e1544461486993ba34944e847ad8b72134c5f28ac48f270f045b646ff8dfe1eb2388c33d061117261f084a288b70eec2e44425884a29da05dc0bb0575115e1ac8a6888ab1c4401b444b868e2a52033c9bd00ce228416e893c80cf1e4c4da89bd00ce260c434844b08aa116c34186870bd2182c2fa860904f223944dc89950066115c4d6869f07c2131c49e82d112420734105875d0ebe1d943ec8a2f0eee1ffc3aa85e10bb6373c64b85c5199a0ff40f081df0df218542138753144e208425185670cc9115e4de86a108ad27160ba8bbe936311e465284a292df033c25544598a322b8222bc45708b212c2481c1c50575208e2a78e2688371c4437e407189a212c2037c33d0d81019e4de8d9300de26d4324893d0bfe07d4038806705ae0a8c5f444138b6a07ca037cd931ada18ac20d84130b7e326448186571bae17a42fa8609132a374c4e2893d05a201ba20cc1b503e501be4dc81c91242325c403879d0f0a1d9c5b18dad00de0d941bb896f05020c9410583a70dd600cc0b289b1114213d4411406f883201bc183830f069204626ebc1f500e2019c22a845b0d120a8c16b893c993310643268e45193224f437482d712dd364e6c988e48f2716d43c94d93927a0b6c4de4d918efe08fa6b6c071083635b40db822e9b070a040e2823e9adb35b411487929adb01c420d81b7046134f60e68c97143a2cea699c1cd1656325a690c54314c5326622d84590dba2712637c4f109b60fa2632c14901dd2b964f581cd12551b9665a893884a31a74492405580aa08a4372834515ca0942628c69b041633fc01687ab1931307e05c88ac95cb2b947224c1b865224d25e8c40f081217ec1f64249868a0924591425183620942124c24900062f440ad8c329817269447a8def11612f4611483450619092602a8229068a06c412440558dca0152572c6551b05015602a8ae4970323ac37388f296cf138c27b83e89683364c360403180622e9a589c6c30d7e194c1ae4a3d8782161431a8d3d0ebd20a629f8551190902ee05d8830904b02c46c846e5868a045458943998172122a191c0a718a1046e373894a801f046c0cb893d10b636e400789430d86396c4a542938d1210e4342411b927a216c1498bf3129a003c08d8add12960a6437383b31292250c1bc82e905d611d469a8041809e010404b4293801e046c56e894b0532216c49e89331ada395448a82a5063e0a4c09f8139009e040c1d9836502b60bf4039878904ee1c0c4a482b305d2319446c81cd12890a4e4a4893d0236003c56e894b126635b472a8915054a0c7c0508a3b0526013c42d829907662bc44a682e905d6236444a86e7128634d449c8323127e32d44a28c6504ee2f52191cd3510b624f427385a902c601cc13b8c6518350a4e3bd87870276040c17e83651a75046e007885b127a23e408d82a1052604e40818399129a2fcc1d9893306ca28f44a5894906460ba416f88d9122a07146ed43998236003c149813f00a204e415086cb0dca252c18183b3190a04541cc46e58d96046c0078293027e022c09c8063181628d42d785150b12136c4a442939caa28f44a589150526)) (q (ReplayFast.packedGroup 6 0x3a261fb85c28d030e6c2e6863101c60abc1778e7b0d021a8426a84e709d60fa47448e791d023a3c7428e8303021a440e682b30f061e0439e8a1b0b8618ac35f85551d261a7c4cc8e91118d3a4e4cf88cd1d2302c46ec4e8f9d1e23842f588ee9d1f17c42f6899e9d131a84731cac90c8a154429f84930ba606c42d98dd48d0317341cd80e3055e0bbc73d86a31d1217fc63084611cc60fac36f86dd058e0e4c25b8e830a8e28242ba86c30d0218f4326864b0b5e1f0c5018a149d1317341cd80e3055e0bbc73d858b14da11847448e8d960e0fac745ce63096e0b1c36f472183be1c82744cc611cc61b7c36e83950b063a1e29f828a979315dc58a82c717913a16477869f11d13a0e4f1869f13a93a064eb869f13d539fe2a3828a9cfb2b242d988289cf7318473b86a109aa27741f4869f13ea39e6563866d058a179a73bc6a3074617d46d2cda513b939d6483869f1219398e3518c610cf21afc2aa8e629c7338e435185fd0c1e39ce1f58943128e2fc472dc69f128138e627389429b4b1a7c4fa4c0b86b629a25d6cbf7183223523bec2491025173631882690d221734489877d13d2300447a81c51496302c3c089fd0e0a286c4a682d712fe0a046d285e90d46313c27389df13a61a7c71c8bac9b4b34e410589f10066330c4d24c0b84d21df44f485cd122618c43488a4b0f061e043ea8a1b1816274c71c8da513e138e61348e5a9b4b330c4d28c5f0a322b22605ca0909ce151c31586a30bd22c7456489f08efb09a43be89fd129a0b5c376897e8efb09a460082690b9a244c4e189910c621a3c34888f5038a292c3c187810e7a1f543b98c0b13a602e42658bc50856330463f8c5d0a32234c36186bf06a60d24315897f1b5a0a040c0877d0de5302e348863104d2173448988f514961e0450d81c5181627c463089a50be2369435f8555104a234a605c26918162c4e589897e98171a4413488f514961e0c39e80e3159231842aa8e391815173613485cd18030b6c4a645cd84d21734589c2d712991736134897f11ea18c43488b1313fa173446980b102e61bb44f48c0113ee1a7c4ef84db176e357c4d28033187a2ef22e6c26912fe39cc60089f70d3e277c62785cd13a617fc4f88e5b996a2edc4d245cd8bd2136c2a484970b9a27c40e68e5a980309a423084e709e2274c4d28cb5180139ce13486ed13d139c62d98e3093ff09243f1406780ce27fa02ac06700a909260338248967b019c59e4db980ce36e26d9c0671b650a460338290851b019c146441f80ce107a1bfc06706fd2ae60338ab897df019c5f7439180ce0e42578c06715e12fce0338bf29867019c6194b4380ce2d0a567c067159d29560338a549643019c590437980ce0de2039c06700e5280e0338a029bc3019c1248004964b05243c74b1384d225fc47a863101c61a4459289f70d3e277c554834706b6234c05882b50f061cf43ea8de11ce227a458989f11a6618ac50489d31a6218244d24b1384d20abc3298cc3162628244d2851918be274a738c0b104d2038c3048c0a9bc3313c6238c0b13d12c96318826915520d6c469817308c21a4405882b50f061f54134868f09762ecc01989a51b2a13c44e98c7f13d118c631882db05d22c9449a832511f12c9631882e9055e2c946f08d119b5a0c4c688897c9cdf019c1248a849cdb27d419489789bc3019c31882e9164a2f041248de11cd7019c12488169bc30ca45424c1b9836252a6b1c5430c8638c2527c9f70b721f8a318ca4f1ac63784318894a9bc3358c5278de11b5a0c7c4a54de181c60abc6b182ef04d237841be894c9bc30c4459188129ac7293c16b8d631bc239a6574897d066623f26b1cdad1ac60c4c4be4de180ce293c16b8bc104d22c641c68249185a00125e0cde111a20ca445e4b19978227f2527ca4f164a2c6418880e3055e293c17786c116821b0c734837d00ce308c617841e9cd309a44a64e65982e3752527c26905ae293c7324e678d862d043608b050a76230c32188b49ccb0c444bf8b410d861b047328cad0c86188c47e882d063636b2732cc2f0a860e3445e831d1b59293e1888269064a0c4c6d68a4f12261b0c5a086c1071a20b461786231c81293e13483131b5a0c9c527838d00ce234c12487e2949f0c4c6d68311185a293a5bec0b916f9398e0648a789ae336b41888325064e243c467854f0d8e190c32a8e3f0ae6298a134c2691ad92b9e05080b115ce233a5c0c53f0aa238fa145cd71092d09a65c0828b0d3a250413488d905d224d426d8e5f8dd6250a5c0c28b04d21a745c084db05b623a25c0c2db1cbe09a45c04e5f85b6397a730c7d50f25397e14584bb04d21a74347869111d2135426f88e711c202e416b88dd1bba23b43c987d70f0a313418883250d82397632688d48517397434d894704d20a2a72ec69b08c209a472cc2db11dd343e26584cd1335317e34784cd07312afe2dc8812851723642fe86a2835f06bc079816d051509a61348d6c937317c40198691056e1e0c3c0873d0e0a286c62e80f101ea082c1038d390282343a4dac691092e2afc24d49838906260a134c26913721a6c72c8ce90d3a26d462f4e598d3a1a6c72c89789cb713543488d25092e2afe05083bb157d39664da89729caf134c1ea4e459caa27ba5fdcc4912d509a613489b90d3a1a6c722897912e625c423084df12d6) (ReplayFast.packedGroup 6 0x1cf405c8bc50a321a842e681811ace37bc100899f1c8a26745f0c74d1a6508060128d8909be102c7408eab0bda08044fa83a70d7e0d9433d86de936f1a8425d86810c621a444e589cd1d6627442f68d33188e18ac4cb86c100663a3475a88c506b6241212ec1b105ae1eec35086810b9a18c4347869104ba237447388ed189a1e0c38187d50f32354c47084f111d6060473c866d158e10041b2868904f20e9a12ec1b105ae1eec35084bb0b9a18c4347869104ba02e46268bc50f061e0428c873d0faa1dcc6688b6d085626dc4b68977196a07341e4896b09be13c44b989751c862e846608c5d117a25f435f86c30c560d6c1a488fd1b5a30f437949b784ba1eec25d868f01721a443188c4d0e061e643c087050ef61f645e281b10d421a042e680e317c21ad42938e790cda0f7c0118c6f1bca278425081cd1caa1004341868904f226dc36e855f094a033c074820303ba16dc16483950b0630cc20a865697c31eec35085cd17c231bc73c4be18d1e1a4412e80b90c621eec25d8bc50a3231343c087830e7a337c3ea8b6d085633443b981b10d4217341578be913c2279c4d781cd07921afc3618be1158e19343368daf0dba18ac1c68909142a160c6d68281023a140c3794be98d2231343818799030239e43368be90802383c1f44be98cda1a2413c89b799c60e9a2ecc6ed13910976318869103621a044e581cd05661c0c3cc82d712e21eec35085cd01c639e43368ac7004631bc36e836507262724256818109f20e9c13c8b3c83630b5c3dd86a109761a04318868f0d2216c40d888dd11ce3a1405c8bc5189e146447586ed159223ca0d8c5b105ae1eec35084bb0d0218c43478691036225c474f80b9189a2f1462787830a3225d43ea8ac9174225f20d8c6a109761734318868f0d223aa405c8c4d178a1dec3c187810f0e1cf43ea87051946337c6688b6d08560eec5f485270a66147c7418da509b63a4c0198b7101e205ac4db825d04f20a0473a864915861a2c0d8845d0bb2301a4dbc1b9038a2b0c73a425d819e00cc34686910ec6080c2f781dd136e276406982c906ca0e346d68df104ba0bea6d2c9e3133617bc0198eb51212192456181b90ec6176413c845d0d152fa634886311d5231343c1873d0d1e02e425d8bc50a321a846d284a1188e3ac46f78ddd17d136965648da49d531a8425d86810c6227347598c4f188e27244cb80330bde3a3475a86ed1d5117662f7869105661e0c3c087550e0a0ff42ec82069d6b071414087629d67273434f89c69d07137c2788e829d631a3c3488ddd134530f673c866d04f2100434447bb8f76236407182af0f760bbc1cd86a30d0230f449f8945196a182470d4c3d87361a0431886910c0a29f41f58e1b1d3e00cc49f80b9189a13343c1873d187a03c2757c6bf0c82194420f47bb8d461a0416b87bb12e223747578977196a18244b54eaf8d2218c434082d712e231343c187d50e7a02e42e6860514fa0fac70d8e9f17e22dc462f85951d311eee35186810c621a3c34887bb11ce31343c187d50bfe23b46a9860911c1354e26687928f771a8c34085cd0bea1eec35a85ff1aa61bb430483eb1cee2fc473dce5513c139de7498cb51d01354e30483eb0dda27344e4869f17e2271a3ddc6a30bea1a042e686310d1e1a445368d53017231343c187810faa286c3048e7707d61eec28c8d2b0732317c72784cb1cf51eee2f48eab0d7e18ac33c863d0c9a1b745d6857d0b861eea6a9c6a30bd21a04318869113a2269c4378b071396265c4e681cd006634cc15987630c561e0c3c08287050209fc35f86c10e0e286c482851906b60d1c66685c5118a36b421680b102e6048c6948d529d5b277458a89e69d573a040e685c30c561afc6d24ea993a224144628ea586b62a52746c691177d39ee4cd8577162a0b1c25946818d0239ec16d82e9126939ee34085cd0c621a4473d86a109aa13ac1f48e1b1d2a3a7c0198e8d1d3a17c40e682b30f021c1410381dd184d3a3626a85b11d3d39ee3408e950d02118474f86a30bd2173431880e30d2239ec63085ff07d6386c25880df0aee0b5c74c896d10c225dc26781cd13720acc0508781093a286c63c4e7b8d023a7c35185cd01c60abc73d80df0c120faa73dce9f1d4a3a3473d4ea7858e12da752c60507d612dc00f8a2c9d4715446564e9f9d3e0b5c750ce5b128d3a7e4b9869f12f13a764bb8e9b85ae251274cc9751d2f0b5c4a14e9591ba38e616b88d89c3725ac396c2d712711a062e686810e5a0b6c3768e388e5b1cb427584e709aa1a8434085cd1c361bb47414e1b8736038c15782ef14e70fa473c472d8736038c157872d05b6386a396ca6d0d4617a434085cd0c621a44376846118c20fac39684b70962033c2bb88eb13c2266c0e6803305661d8c3c18781074a1cf450d8a7301d91cb637686911d0a3a047498e83039a00cc15987630f061e041d2828705021c1c50d85c30b8a333435c86330776125c2a48e95016204846a38123177a051404d84c7009a035c39687149d2b231c34f88cc9d27267c34f89989d23267c26389d88d030e6c2e6863101c60abc348868105b638e42c581811c3612ec35084d509d6252c72d83e91cfa251c563866d1b5e2fd436e8da30522160c0f486850a7e0e5c315864d0d860d2447c88b901620ad45d98781143625140e985c71272)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c39e8b7d17120d941c68dad1d3b0bf4740c14515352e260d889e509a6273c3488ddd1c4e25243768e95189a1e0c39e8b7d019e3a340718e8107d62e22740c1b1035e1bb44fc888319a20a7c239860d0dc23a043454e95864e0c9418988cf121e36b402a8a9c9d27150c2ab8e3e9caf191c71f44d38362134c72b81ae9d1b276c34f89f29d0715f420f4e818afa2cfa72bc2d3129138ae2d983d6997f1bb44a14a618a8229825e1ca1d0b8d2dae2a8841e95cf0e34164493d880e18961e8841e89a706c44bd89e50dda06c4441897b090637740d7869113f2389c4f9869f1292276c7158cd109a6268431289ed0bd62b9c05080b1119e24f45e18c0b0d7e0eec487862b16d52b9e0d889e513f2377471389f30d3e276c241897b1c56220c4a48cd109a6268426783eb035e0a7c0c080e30d220ad45d98783004a1cf438387f701de033c25c855f0afa2cfc35f8519127a15542cc81230342117465f46259106334414f86450c061d8c6e586850c4a38fa269c1af053e06c43488de509a6183401e847313da2b9c345840f15a20ad431583bb121e1e040e98e459436171a715c9f906220c9c1928313119e24f44878dad0d8e19543218e3f0afa298a713c1b11971374e29f8e30835f06bc0d888f09b932c544ed4afb8a8a139457d4ac18d1e1a4456041af835e3914658ccb11bb936ce26c85ac996306c465881b11d0134ee2a384d1136919462a586509963276c58a838312912b062998335178929862a9841e87af0f5c20f49c58aa226e6335841e8ec71544328c6510d7d06be0d889e5035e132c05c81b11c8a0abc34786910ec62ca415b87830faa349c63f83991a7627e23b1c4cb017209a40d889fb0d1e1a443b189f90a4e2f141888333121e0c7c6d6837d1c551d8e3b18bdf0a3214a43618353119d1d8e18886c30d822a54530890f0a860cc446741af8362279444089bb1c8a0e6c15789cf1d062b044d08033099e27144fc8cb113da2ca42f889b9016a02c405288cf04d206c44fd89c513f222044c689bb07361a446d982b30ec61e0c3c0873d0e0a286c1038d3903ba09640d780cf12920e0c1644db3863e0ccc6e94cb1836232da4e2c1b1196229a43608e7b119e190c4e28331121d32c60d8831106a627144674ac1836209a44fd8e451d1a27cc13481b113f625241c189cf09a638a46d98e5713da17b41578b2913f20fbc3488ac119a2389c370866b00ea11cc69982b30afa38fc31586330c6a1e0c3c083d1121e1c1c50d80530b8a11242a988cf016205d4556800d009a32c46e44e8d87ce19b42fb81f09caf134c71486011cae25241c18c2f19a20a842398c029b67134c7148269036227ec1578de513da2ca46d989f30bda25244da8ac10aa214fc742c66b1c7d3a0e72281b104d227ec74089da9ba7374c6d64e8192920e0c34f8ac713e539ee3618b410a7e38fa73bc57709a2151c53286c30b5204a40644e75939e27cc1f5869f1ce7276c038c57700e1398629d8e3e9cb719b42fb86829cab19145674e4581c606c415782f49c372bf44f24cf38c7a33ca70ac64b08d21a0a6f2ce570aa214fc2d98e3e9bbb06c413489fa99c71a3c3488ddc99a32fbc37086df0b0230f6338807297432e844d24be393de32d44e849c58d22271255dcb9d1576354a5d0c8f513e232d44e9468194ae354a129c6c10d8619e431e825318a918c64d185cd955223fa12ece6f11f906c634786910c6217340d882db174202e462687830faa1a04693825d19a206c416d8ba10d1e02e43488631189a1e0c3ea86811a4e09745f1468183620b6c2e6868104ba30f4668c6a10bfa39ca61ec1b105b61a0412e86910c622e8462687830faa2f8e5f18c4f12852f8e34789391cb6354c5f1894684bb183c12e86a28d0306c417482db01c60abc70a80e30d0206c416d858b0c62173417486911742313434787830faa31fc05c84cb178a146461e8cd10d46338c6c4894b0d7e24d43478691189a1e0c3ea873d16fa033c49c8d53128a1904328841f1b4b15f425c4ce383620b6c31885cd05d21a445d08c4d0d1e1e0c3ea8c7f0172132c5e28519187a16c43488c4d0f061f5434789391aa62512668c4f91cb61a8c2fe8946987b183c62386a31cb6252c45c89470d860d243368ac71b5e2fd41488397182609cc2008da297d31bb44e84ba18d0206c44dbc2db127d1eee46289050bb30d6c5a086c10d86190c100c543083d06c607182af03620bbc1cd8e950f7612ec318868f0d22176405c8c4d0f061f541008ba1136d08062ec820101c60abc0d882ef07361eec12e8939196a3a724dbc5d901721eec25d86910c6231343c187d50d1e2f1428c80e3055e06c41778c7f12962bdc45c45d983621a0449f420181c60abc0d882ef07361eec35084bb0d021734318868f0d2216c449f8e9f01722f1462785190402252c2938942840308042be8eae84bb13c44a142018d860ea437041b18f761a8425d86810c621a3c34881b104ba08044738e8511da313462387831cc22382100c25d03620b5c3dd86a10d0208044b88e9f12ee311c65a8e1a840309740d887bb0d42080435a85d90dda3a0c73b8c4f1cf517663408eb3189e1762100c25d03621eec4db820109b613c473b4201936e080474189e1196a266a100c68f136e12ec3488631189a1e0c3ea8b6d07761c0c3cc87811436) (ReplayFast.packedGroup 6 0x1272348c0370d21236e37683a28f7b0d1c360471b842600dc044841b09c61182386c0370426106c04484e3160d1a46109841b0112138c49a831106520c944a582530d45106e0448ea108362d9c5dd441b9d42106c1f48bba8d1f1afc6e58b6a8d1b080436145df970a31a220dcb911d41022615782ee806f06bc04488ad05b200da0dec1d313d9063e2aa88da806f02244bd81af115a084c55f80db15962a9c57e81af115a036c4788883170600dc4f2857709ba2c54259839317de0fac52a8bec806f1ad44f981af115a036c441888113760abc34881bd13da2ca42f68aed1a660acc1dd862b085a1dec3c187810f0e28bc38387051436334403a868f18d20f244d084e108e600ec20483df031e233c0bd8529017a04842ef890f05023ad41028a91006e07840a3841a8bbf048c03a862b0d1a1a44119829b009a1a1c38d86591032177c31c81dd03c2185c5738d5505f636b20c7c1af115a268403a869105661c0c3cc87810e0a22044dd818f121e0a0475a8205006e07740f0870d05921c741b2816f074d063e14d818f0f791a3e0d788ad1106273c26b8dcb136a1544002848f8b7638fa0dec1af115a22044c6868f0d2216fc5f889cf189207140e581bd121e194c54a834706b61afc6d688cf0a3205ec05e82b517be1e0c26487070faa048c090848f085e041c1e64c4991061a4415987830faa2b246688c5b1342132467180bd1892233a62dc519035e22b434784e10c0211cc01d8b51081e3a4c1dd88cf017a123a624c5b31d252fc66e88de507d52e0e1888327064a0c4c467890f1b5a09241c481f315cd025634180950d092b2e0448cb8954f2a9c4f24ac58a8a38fa55fc08919723a32044c2db011117ee56985c08113084c04485fb09b6357c5f84a7395260e9a2fdc1af1892084c04485f5176e29ca134c5fb1595022610981af01122b141348abe89a7138c5c1426998b606bc15782dd111e22ac2698c91115230a413485ed15da18241f5889d0782228c26a82dd1d15324662d82dd035e134c53684bb09aa228c5648ce30a32378c44685ff0c8a06bc44782af0d1e1a44533835b1122292c3c187d509120eec0ec4c5b835e312616e8b2d914a1a7c4554089835e2b142fa80890b622afc134c1af0d22311c35182dd09aa223c4548c2909a6227413488a2811317d40444aed8d222cb2044c089035e2b1616e88988113084c0448abf835e0b7458d88a6812300ec0394089835e0abc34786910d460b7425d889f1136229c45284d30cda2b1c73c8daf17ea1b741c6839307d21004039858301a22cf42758e5b0b6201d404880890a06144428a82790536228c31588a918521b0c1ae88911c860acc09b87830f0202843ea877315da10ac1e486f28427084c55f8ac1929a1a6c4a349838a8638c22fec94d0d3a2502109c1af04260b6c16c88ac8be717f430783ea8427084c4fd897b11e217cc4c18a8d8dd227e24c1c1af115a27ec34e89db09ba036c34d89f3055e1a445468c5b13da2ca415987811436260c4e78c69158a26824c1c9fb0d3a276c34d8d3b0be2260a546c3131ae117ce10989fb12f6076e37589e480ab1ad444182af06220c9c1928313119e243c6d680550c9a2c8414d804f1076093c1158e93151a076a109c213035e0b7445888990dd222ba109cac1035e1a4416e88b11132084c34e84d3114a3124627889d0bd217cc4548c291a760acc451878107823242658c6ed13f9317e3618b410d82234c6b1891295830b740d788b11132194637588a689a70c44193832506262234448889704921b0c5a086c10a86190c6ea4269878217c4596421391621a6c45541b18caa388a0d7c1af1962134a0d7c4d304d206c471389fb1d1a15dc6ee81af0d1e1a34348821313da19444fc8ac1139e31343c187030faa20f46a989a109b2183423785a70a321aec31586350d160a544874ac1958206c471389491106134c13489fb1d1a15dc0d7848309a239d425a80dd0ce2183423780731c5e14e42d34ac18362084c4f68e271292220c269826913f63a342bb8ddd035e1a3c3488ac1139e31343c187d51aa626843068ea8958306c471389491106134c13489fb1d1a15dc0d7848309a239d425a80dd052218346da46518362084c4f68e27129225ec4418881131a26ec269826913f63a342bb8ddd01c60abc347868d0d2239dc58a89cf06ca0e341c98bef017231346d680750ef61e0c38187870e0e1f543cc82fd05f6354c4d084d908e216b42d38165140614642a5853b074e233c2478e3f04ae34a408483c70c2629da109c1b11c4e252444184d304d227ec74685771bba06bc348865113f23aac75789cf017231343c187030faa20f43358671042626842668c5f158214644678a03146a16ac5f7846b1aa330dc71f42138c061a3c34684d908de169c28c848f0d760eec31585d31aa2084c3454eaf9d1a120c2688e7507aa151429c8e849d5706c471389491106134c13489fb1d1a15dc0d786031d531b8c5028bee8ca306c426986510b6638fc74fc53b1591309e2fc8c269bbb06c46ee4d11855e34426eec97b0652377274ac327062622ea6eece9512f5364e6c989e292b325c418989589713150c2ab8c8489a706bc0d8894909a60b4c4bd44d38362389c4a48e8d0942377426989cf01722794265868d0d221bb474a8c4d17be1dec3c185290a36)) (q (ReplayFast.packedGroup 6 0x163a3e5c2630bb91d1e32a8cac8b1f21c42c788dd17f625ea2cacb0b1179163e438858f1a3625d44b88899099602e4430896d0f9622f43a3894f0d5e0a941b88373056e1dec3c1873d0faa317475486fd0e6231a454d85951bb225ac638882a953702e46858d2b01ae25cc0788c7118f91f2e26580b90a522dbc39b873f12d63aa46348c7116ba25cc3c187d51a551d1e4388edc8b1f346c4388975113225c405c858f080b1d1c63487cb0a3214a445e8b0b129e33943c1873d08091f2e63484cb01722c9c39b84059db606e40e681c512ee2c5c47e8a670bfe0d6c2e986a3117a09b439f840512d51d1e438897a8e271c4c3e5458f90e225c468d889912ea132c05c896912da3aa46348b5d0ef61e0c3c388430e7a1f546608a9b0a321654294858f01de22f4585894f0d5e0a9459782fd0db218640a2809b0e8d2a6e68d889918d225d454d8edb91ba2fee16d893495372d743c187d5099602e4695897318e225ac24586930d2e330439e877b0f0e2e3c6548033117a05b40788bfb15360bf44a74c6986221b0c55486c111fa3b7c6794bfb8692299c36089770c5634cc65a8bfb12f121c643886eb18d1303e324883b96420a6c41d4a93804e03d2438c5371ad11b361a48eda8a6f076c68d86eb114e303c18885370bb20d1c4648c8712ba29d4357836b054a1dec38187870f322cbc17e83a7020a041c7718257114e29d43c1873d017221dc4c389af050e2dc437e899b10e2182462389d508f238f229bc8a7062202e44c389af121214dc4648c8715260db44a182db11d6071465482bb0d9a266c3bd87830c12311c39e8df313aa02bc0778cdf08f202fc1538a48952702e477187e7850207141d38a93057514de18888a7017204741a4853712ba29d4357836b054a1dec3c187030f0e1cf43ea8799165e0bf410b89430d6a21dc4d782db14da23ac25d828119be0e9c0b587010e461f9c3a28e230a0e122a711c47b08fa0432607cd1b0dd6076c7118a67114e14dc6438eef06ca0dac06886c31682303a777ce27017227840e982bb0e061e641d382811dc73b2c4754537823a38bc4ae836b054a1abc4538e27017227840e982bb0ef61e1c17e8b2f042e3b2c4758cb50a6e266c6388df29d970b6c4a145379c4e02e40e982bb0e061e643c187d50e7a21dc4d786b5050232d466f83a7133605ac3048701188e1f9c4ea84791a56141e21585070a6d1f1676588c8849731343e28b5c8457190c115824a9bbb20744644b0f8a862c3a6eac1b115d604546dd8db11c81303e60b855a836306c41248c0f15d604546ea4b6f8eee2dba6b4c6eb13911e4e37589e68e1f1a5c15382a90f2600e637a870f0071226e1548d0a87730ee41da898516da226a4ffc9ff1225346e7718ddd129902b60568d691a353bb63258ee8840336c45a082009dd70d1c3614c758456093a3a3c10d0e8e31d2259c4b3138d342e0568d0a9a3702b468d4d3b869234ea774c63d083d3b8e6ee8ee312853b9e53689e09dcb0c945254ee38dd6377449a4119860e04641864ee1884e2daa76fc543066222f2737ce691cde344276ec3490d861b042a18cf28233056c08c4edb8d862d0436085430c7a26a276cced11daf2aa447b4ed59552242a769c46112553b461ac835b11ed2a661248a989d9f36ec36186c10a8618f46454d759aea1b0a685c47d17892dae68586388dff14fc5b543e58dfe0f92766c5ef134130ee36086c30c56146461d8dbc9d9717644844d3b822a34ea764c3c90b893b1e48583c111fd3b161b589329d8700c42b04ec18f620fea75fc6a91c7915c65e2847b0ae13af64ff89669d73183475c4e3d854a38f2758c53f0aa23ac275dc34711ed3ae6239840c9d4714fc7514c078292129a415c82b12e507b60f68a84817724341248c06815302ec15480a89d6f17b469c4eb5864a240a450c8a111893ace0e68ab69d6316cc20f4eaf88320b22755c317062622da754c6eb12f53a2e1e08c3b0b8937766ee82dd12f537766ee8e7585ba279271eca53167538be1a48e298d821b0c5a0863d0401389e18883251c472aa44844de5924624a4652c3c11949377637582dd13f5260e31e8982964f1ddc5098b2684df09bc71e4dd18d5e0a945244db587d612e2671c5571c6106ce0d98ce29b07005c00d84aa9ae30c946c14091803a02426b5c64b191506ce16481b3060d358e19588b69aab0c9c45a4d3b8a8604e2671c2c9060e09bc0f94c098a5202f4604416982d205dc37e40bb90e202ea40ec249103931ce2278c7290e7005c00d8be710e502ee05d82b299772ba4497832d11ed2bce5798917062a23da648cd6b1a2224ba40bc329102d31a637489e698b71b9c4be4c498b6e2bba5f8c32705751a764d2869d13312fb665d89fa84a300dc128893097bf38a4516403587f62ccc01a41af835e1b825c2c54d083d2e0e4a18b118dda252a57ec5b7083d2bb61c68ac6957f11cc60946f38a3e1bca0d7c58100e500de0d78abf115a00dc565c2d512912afe01b82eb035e2a9e16b889494ab27a434e89d4811327f434e89dc806f022401b8948936b243c327863f1c7d1c6e2be86dc8e1b0c44194832513f21a46554890e8837135c5884089806e06bc044821385da2252044c0370426022420d870d0e361a4449c83eb11b2138c35185e90bfe25140e68aed07760f0449f84b701ee) (ReplayFast.packedGroup 6 0x2b615480ac8d9b2c343664d37806e34da587c349161d08ae1a3822a9cd71a7c77d4c73803631ca6afc03d1d710a5e34f82969abb136c1d14c91873632424dec5bf137931be6378d5e99f711041ed4cdd86863aea659c2a905692da60818308947305cc05980ee8d5b052c2828d028d571aac356887b8d263372109ccb301e502ee05d896081ff2a4c07f8e5514710846108868a81ff084c07f82db1289084e5498a3901fe21ec733860b05b6313c5b48cfb04262dde05c84cd12822ddc3eb878514ea2d7406881d311f22e8e32687bc842703fc16d821296d32a4c51c80ff0c16313c16d82ed10f6399c5b48bb712712da61e08895099a02e46ac880b0fb61ec443983c10bd624dc4a083e117463bec2ed8b3307f2196c330842716d133ee549893909e22e444a34ae99d82231a55ec2e3122921ee07f82db10f6245254ac6210b7928e607f86e905b6252a43dc2e301fd21960b58ef6903712fc5bb40ff95262ba472a80fe8b9b0d5c54a40ff81fe2a4c57488ed0b9a038c40d88d7017221943c187810faa286c78788e1099a0f045bb849111d2146426d8c4f1abe17a425b85c10b8a033c3158bad1aba1b141ad88b290cb399c53a8b5d01a208845d6481b81fe18c616888d88b9b03fc44783ff85ba2362110c3470f7a363c32186c30a76333a07fca930442330c549822109e2120c07f8f0e84432a4c5748e5510f62ba41ff8abd0c62034411088bf103623fc1ad85cc90372a4c733899d039a2d743bd87870d5e0dac15282fb05fa21944c980b90fce085c0b5817d0e461d147118e3c84432a4c57483ff1cce2af443d899d039a2d743bd87870c620344357836b054a0bec17e878114361e0c3ea873d10ca26044c980b90d6a05cc0838109020a39ac548827f050e1c0438f881b19f6118425d8a39015e14c437a82211a0533ee0e6899f1d1e34f42e2861719f518c643d8a9315d22af435a8ec1117e05cc7358631068e23fa735c87b15262ba455e83ff133a07347338b5d0f021c143c1873d0ef61f6443280b909060a043f3836d06de1b543698e6b0baa118425d84db19be393c6398ad49cd70db40e688651302264c05c899f1d1e33fc105820518a200b40ef8479098202fc253487b95262ba41ff8e67157a02e42668cb50066395473580d1054a2ecc0b988cb0a9e327455e8a9315d20ffc73380b90066133465a8e551cd603441528bb3074a1abc1b58ce50ef61e1c17d87810e0a26cc43d8bad12163c641018217043217bc6808eab8eb20792735cec11e3e232c1a38bad1a8d0ffe5498ae91caa2af41ff891d16cb0b4449c43ff95262ba45b289290bf603441ff8eab06223b3a1ffca930bf603441b586af123e246c35a85df1db223dc45b83ff1551177e01982810392177c2c243ff878217c401984cd073604740598d3106ba1cd439b873b04661e1c50987ff0e56123428785c107fe1a5c770861705f517ee1e085f1099a3b0445b80b31a621cdc50987ff0bf612425b2cf2101a22d9418b8311160a39aa5b2cf2101a20dac5b24b8b955222d25b2cb8b1e3e0d641ab88cb121605cc698828116c92e2e78d8b8b05a23b6a5c5c3c1099a02cc6988f0d0e6e19345098b8b0d893c6e1ac83571e1a3c4616888b89e1b0f042f88d310e6e1ffc2e281c91d8b0b4447c4e6b862229346c786c31e3a1b026c7c54b1b1d188e1b28ec51c020c1c36186c11682144c3118c849ac70c447608d631cd52af65498ae91e1a395455e84f505ba118449c89470bde399c4a281cd07821714403878505762cec05e80d11d8222e255eca9315d23c3472a889d15262ba424188a9185217c41e08abd1cce0aec59d8de31e360342786cf0d05ba3c42786cf0d11293c861a18f1f8d821b0c5a0863d0a76107a64dc54f1935399e1888327064a399a78ec6430a76230a78dcec111193c4617289149cd723dc73587bc9d83153c5854e6b8caa190c361853b19152ba65498f111e1e3c543748f11115e23cc24189a317c616c4157839b13ea3b045748bc11cd63242760ca9317ca0f842f7848317c617fc01984c11e3206e40e2891115860eec6ac8ec09e3300cc5ae8ca90f020e946534f178ef61e0c51787551a7d3c56374892f1e270b444a54be58b162f92788c6e905ba252a07fcd5f08de13c43048407081a03fc1ee83811a69098606881b9181d089637c87430ed20bfc13082249e1f13c46af8b30817702ec4664f0d85a20b744494d0182d6340254cca9911ed3c2e01982089e1300444184f078d121a2c31e86769bb70cbc6ed4f05967e38fc781c54b0d7d3c0672a89ec9dff1abc6d683431dfb1b0c360853b167d3bee23c84bf0b913be62f68b1c9def05f438f4c5b924e250c16889e495271b2c1cd848318b50f6632485ff07b11cce00b8732816f02dc5494ef58bfe24a254cca99116d3bce30189ec9de31d2439b4a379cd6234210ac215047d09c61388a3698b71bac62d81db1ddf0b444a14ee38066266a76fc0e904052f9e5f38c8101e1337666e8b9e9db735d445c477d91f21df445c4ea9859a23c2737c0071b0937663618e351d2526261da85c71311342e2d989ec98fb0a042c24c5b880a311e375892690e30d64714482b8686380436086c31682144c728841e880b21c4202882a9537183c623482b98b625d22c7ce6f1781101668d887112ea25c444c80b9080a))) (q (q (ReplayFast.packedGroup 6 0x7342f8845486db2d941b6869d158a00cc22b8c870dd6278446483170c461e9c484469d92de0db6365869d06da1bac363ca5501fe272234ec6cb0d3a03fc4cb436d8d96159c07f88e7139600cc3d38905062a188c0b9836c8c470a043fa858486db2c0c46241d983b225bc1b686eb13350db60ec836d12de120c3668c8719361bac475892713c223247138033039a17f60588b9a86db07641a18f2a83b31b2c0ec825101fe239c4918af5132d076636582d10bfa03fc7908d688363022401d836b1b5a06c40ec82e306da10942f1436d8d96094407f89b705b639f20ecc03b01120dac6d681b103b2188c212836c89270fac4a9436d86da00dc34d8aa483b300ec044836b1b5a06c431186cb04a20db42ff8a6d0c8a2b24225849303b10db607f86cb0736248c72a84048363038c0d882e306da178c26a82db01be31041f545e38bc600dc07f89b68bc70b6c48a436d83620b8c365825101fe1bac4db896f1d9506c607186cb073606c431185e3123a00dc07f836d132d178e07181b10c461b2c1cd86eb0d9e0e741cf836d01fe248c4e588e7139207342f880331d82082c66d88c486db135473f82218d460bbc52985e307d506c637586cf01fe06c44cb896f133506c60d886230d9e03fc1d086eb06ca1b1c1b682211baa00cc57a89d115d6131c0588b9b039a30641a38ed495eb272c0e68bde86db06c437586cf0c461b1c07f839f07421b545fb8bdf161a23040198cf7098e2e6c058836d117123064b788ea86db00cc67b84c715ea2e6c05888cb118223241b68a87119933de01989d7118e161466dc0b11b3a1d7a5efc6cb0736239c4e384050066131c7608d4711891b1e07f891511ae24a448f8855124a248c493836d150e24aa311c2d10686188a0d8c36506221b1c07186cb04a203fc0d88bdf1baa0c9c1888b8a97bf038c0d883111dad06c6192832b122a248c0d888b68d8f0b4431141b183621b1a110c8eb04422352575c96f1191274648389d5068e35ba363c55506922bac36383071bda394457782c892df139c73f4793865a376a044c08915191b5e1dd85c686df33ec24f436d86da0dbc1b283e1098e00cc2f886d70e6a1d743d783fb07fa0efc374828702fa33da374c71d0f8e119236bc36507c21f6451782970bb6077436b896f0591022637480890f25109626a8bde81131ba4212808919322742044c6cb01fe35740444c9b8cb6266c32d84c5133132662738a6c8ca300dc20244258dd21e4c37484250ca231d447946519e2a1ba44f789a3084a1e4c2738c9909ce17c401d8033039a221c2638d4711a215243288de109ce07341578c9115c119462f881cd055e244465d82810b0a1d7c3bb87ff0ca20aea63ac4e7195531ae327868a98972a1c72c4b6b8ad636b257accdb1902360a562c6eb11d52a1e273846094a713546cf465b899e131c4ea44259e2a00dc21245cb806e31ac4188a528acf0b445608c4b0bf9109607f8f2886f70dec48741778a722b1201dc177084a172c456803b0d960e6c68d854709d23c9c07d8a86884b10942e58cb688ab0c4c570442582ee172c01d86cb073622b468d84e91cfd05de2e58a8c8077172c365839b115a346c01d86e91caa27e201dc5cb007638b20b4ce610d8900ee2e5803b1291015e1898325064e36b448788cf0c9a208a02ac64d193500ee2e588ad13da0b642e589490b9622b4796892d006e1b2c1cd8d1b139e23c40e684250bda175437489f900aa159c3bd87810e061e1c3828a1b0f321de464b85c50c560eec1e383c1134200ec57a85cb115a036c2e588cf0c563cb449689f91376263402b82330f7a36b41b586af054a0bf417d81090c2e2daa02bc8cf137622044878281041608140ee81e105920d941d3817708aa05a201dcf2d0b9624b4365839b115a346c4e7846f13b60fb423c8409004a00ec10582790502243c2b58dad10460d1c3628d8f0a76015c63a8e3e8ad71abc71e456796760aec6d680a1017a233c0c888231a762cfa212c5ed137622044c684bb09e613744d089db07c20f0423c8ca50b8a3a2c73587fd100a159c2b58a2f0eaa0a5c2ed83f91666078432d84248b97172c6e386cb073631e45364dc78b96371c78cc2dd1289371e2e582ed0b96371c16e839b0d9631e423089469b8f1ba479685cb1e323c7c16e88d907361b2c68d8c791b8e0c9c73388d1018629ba6e3c5ed039a371c4a540f781ee12da78cc5cb1e3200dc07f82dd127d3ca637489d098f313d468d45cb9e5a3ca42e58cab111d172e4498f290dd2172c4574651814231e424c45cb8ca200dc07f88a30a8e1a8c2f485cb006e03fc45185471cce22a40fa8c2915c13ca6449803701fe3ca44514f2d855e3c62795c6c30aa214fc6d8841e9e53139c3284f278a8e2844792cb3f0d7d006e00d80190bc13c8e4498f1f85ba245278ec2e505a2225211ccb9d0472171278dc53d1c7d170631985c09e333c6444a891505ca252278ccf1911260b744964f19859e0b444564f0d828a026c39946298c523bee0db85bc9def13641f54ee1859e252276dc09108113afe1e0889c9d770d241a388b49d7300dc75f4e8b8bd63a2a737c0151cdd302625e8c0898a317b462847ab806e1eaa387c0150e1d1aae35286aa8fcf0c943f34e3d806e38f24d6c9ad13a137561a48dd49cdf01dc7374dd986b637620d8c3490361) (ReplayFast.packedGroup 6 0xfbc01d86cb09761bac4f2846f09b2276c5f684790d5a197c496837b0172015c5ae87830f021c0c39e87d50ee61e641cc8b6d0a320f242b588cf193a243c3638165074a2dac411862b167e090c0218b0e8d8f2e6c07783a701aa1a622b5c47900762d743c187d516da0f241cc851901721c0c3cc873d01fe18144dd808907de05cc6a38a39074e03542b58dad0d323bac487469980fe1f9c13e8a508cbf03fc3028eff1dfa0c441a1835706b236b448788cf1d5200ec059817308f203fc4dd8881131a0a041d387950f2e1e6450986990e721234215850f1472337c05b80d3017e335410b862f0cbe1c92356c0ff139e022437589e509b2276c23c86cb17da11bc25d86050076038c1cd839d07421b5434d892d06f602e45ae8b9b0ef61e0c01287d90faa2b545b683df0776102c30682f48d370dac6d680ff0dd62794790860486f724b44f68b2903a60dec47846818692208c7298b3e8cc719341a38c0d1b1e1b1460b8e3e8c63233c1ac8efd0c4735b4549461789ca16cc0bb83d4891f123c54e46078dda2792302c0ff1519178e37f86c28bbf073415d45318b760012286c079024503fe0448c7101fd047e087811e81ff022407f84eb0d46182404440ff81fe1bac36586c6884b13ac30244058dda249a07fcbb7011102761718f0e811302740ed809d01123bf404e8cb7013a022420280ff0a1a076a202c31100760274212892d006e26844dd888101121b2c1cd89cf080a133405c85df0a6236b41b586af054a29d43bd87830f021c0c3c387d514361e6417e82fb0bc6243c1ad88cf02e604145d983a7005e17ee12b82888bc736b42c5892d139e26844dd898d0d6a08cc10d835d023a3c0405c84cd03a60f046a9849108f6171c31b8cd28a6302742ef8089084a24b401b86cb073610144e78311134226ec440898d00760d1c1a4890f119e3c040b980b9099a00dc0e983c11a8e0aec6ac8029005e1e0c3c08737108e1f5450d8d5309221c3c2e2869308f614c42f585c70c5e36a4548827d0cc61ab436c45df813a1094496803b139e02e44d084cd062200dc4dd8881011200cc2ef8dad06d61abc1528a7517661dec0b9816b0f0e233c17d82fd06b6243c10b88650e82388c52445df868e0d2448788cf038a351a2b3c73301ae085c39782fb05561bd2212c09d03b602742128efd011110960448e55013a00ec4d0808912c60d0c6d68357121e0d64467817313da06ac21288f0835700cc0d5450d89a239fa115c02f017d03fe07f809d196d03fe04e81db0112027401d89a113b627b4286892d01fe36b40b489cf0d5e0dac6e289a113b627b44968dad054a0c4c4dd8881121e074c59d877b0f0e0bec10d82191c5a074c59d8781143617ac04c8e3d199a18dc3a9416988f21a0453a40ff813a27b4286892d01fe276c0448169139e151c3618089007602744d084c706220d1c1a4890f119e074c0588d4705761e0450d8a090c563a242e34169807602744d0808908f2354c02b87d70f0a2d740dc81d3121e0a5432683471b1e08ac0b4450d81fe0274212c2cd129103fe04e81db01121b2c04e8bed01fe268401d88f1006627b44ed84c70a8e10946d6836b1dfa14344968b29130a351c14088cf1bb2243a286c31100661b241ac890f119e05cc3114425811202744d088f1007600cc4ed84c7084a24b45948d471d82233a22ac0bf1a89109604486cb013a2fb407f85471c65088624f882f07b503fe04e88f113da2684044803b139e2a4c65a892d1dfa0d5c2ef890e813b0274212809d0442181c5b080fe84430274110842585b6397a110c0ff12de02220ecc0a114d503fe04e80ff0bc506c63058c4e81ff0b8c04ec1d9013a109404e81d9073606c463b845501fe00dc62341b1813a07643658c7705a216c456080ff1ad1027604e808903b22b1426d863111ae00dc07f8e7f11cd02760ec803b01c61b2c1cd809d0362143426a82208a1b06c404e803b13a21bac21a4455924600dc22a443593c2272465a89268363027421a41ab862a188a04ec08903b2136c62784610bd2159c34d80ff1cfe00ec0d880890736274401985fb1b5a1abc4e5892310de269c4e681cd0d9e25641528d3d0ad61dec3c087870e0a286c59782fd040e171430b809d0a1a06ac513469b806e1a6c76945fb80661ad476087c50bf600dc07f89cb118a05cc3118905068e26b22fdc9290bf6248a4e8c91d132e00dc07f45678112076426d86cb0ace274416880ff127d27465328d4f0a8e125c15f843f0d891f167338d6283b302240ec86cb07361f1412880ff1caa115432287f59d621afa3e2ce55086b0b4472f436d8686299a0ecc1b1011200ec36581d91b5a0db412880ff086a238448e899d132e0c4c0e686eb1336139c2a38a871d1e2b8221ac6cb06da094407f843511ce2b142c588c0886b0db4019843519361bac49389e1039a26146a382810f8911563658405124510d6365836d04a203fc35781d90fea139c2a3845502ca10d24c2c1cd0be2327c36744558d5e1b2c12880ff0fea139c2a38455098e00cc4c28313054a29ac0508bb2930b151c1cd892918a61b0c3118ed11b8a0d723fac0330736248c4e589c7134e26144ac82a5039a17c436784c70ef61e0c3c087870e7a1c1417d820b040e095c14383a5035637ac05f80f28d9f073459d469d9db222da22ac9d7124a)) (q (ReplayFast.packedGroup 6 0x257a423c3e10d3e1f746f2872b0ea2211a4afc92d186e215c0718b150dc21b7c33089250abe19b433584c112560fb4645869f12be22dc05985331b160f8448e8b3109e2357a4afc92d162a249426088570cc2120c08e854d032a34d448e8e6b0fb61f743ff872b12be18ac3238b9d1251257e36f866d12562c5449283e110ae198461b866b191622dc028854d08ea038c4af844911ae0eec2f78d048d37029c1b289ad0632245465f82a50d3611e451b49ad935a32fa535c143029235fa51bcb150dbe19b41f6866b0dc2157c61b891512921a6c6428947189a1304235877b0f061f643ea8e6b16da24e41dd84f10c12101a4e8c98d110226ec71f842114ed26b61b289ad014e28dc4e884c10d3528de1b286df0cd61b842bd8c37073e0e6c071825f122a252442d8c8508d628dc1778a6585222956305868a946f18ac327864711f225140e98d9116b927461b28b150dbe19b475086e10abe0e84053803b122a24ec42c885b0d3602e433084791afe01d459249ad814e0ca448a496f924a258e72788e892bf1b7c33586e10af630dc330829112be21143058e3e92bf1b842bd86610522257c422860b119d257e23586df0ce21b842bd8b150cc20a44501884500a22134302860b09f9256603a86608f8b11ac2a687c490df0f843ee8ca50e561d444a288478c8e210e2ff8d3e90470b8c46c48138bda3adc0e48e3b100d1f1637185ab0ce2280a387ca030a9a28d2369c44f15aa26aa330c6e10dbe15ec61e40a7807619840538dad06d20d9c1b286ed0da60b44370855f0dbe038c49d894310b6216434d8c370af61304171809d0cda19c433588d91272251c0398c85006617bc1f08e6b00ea10843ee86e90e560ff2369c94913ca2c5437086df0af619b433886810e1e0b22340c0e301c10cfe37086df186e15ec19f460585221812021c2790502010c04b433f910619c43358a0300e638fc0e3c54d00a2310a053c6ed06ca00ec07180a713d227ec04e89a505c6133447a81c711a602cc2998d310e6e284c695849113be0f0434041c78682071c18340a786ca029c3a5833f0dc21b7c39286d3061d1b6646789e50db23724081847909820c3c6c080cf12922b9c6a18aee8e970c2437087258a2a29ea36cc8cf13ca02cc2998dc902421d2c69540a786ca04741a086d904662c8c05388128e1f0b3420c41c7836e1f8a053c2d11bad012e2608479108220f438487750fa2090411f81c9038e06ec025852f085e1222025c4c100961c643d286f9014e034c5558d1301e11b661a086d58dbe0c1c369c1b717a51b265e986de8d8f189c57746ab819e1b842af8b348d372c544a0468198ee27c2330c94d0cbf0b444fd463192122c5448346239e122d7202ac8bb122e01545ae88fb03a639544af4617855608645974605807a025a243c32f090d15b665d8a37192115ae1528c3083a3074415d41c18df220c40e08b588a6f191c298c63b083d121e193892e881f147c684437b817a2fc20edc60d0d11022675d83030d8a193462a8e531169015e65d8233192224bc1978a98807703fc044803b00ae185c0ed405781fe015c0ed436b8a622e020f3cb810b762a7206ec6c31c6a2e0202bc0ff13da181401d80890a8e1394793846f1dfa028450483110c56125c1dd82bf125a0dec5e182ba808700f4478403b81fe32dc07f894901fe273c30289bb131a022401d86cb0736010c06e81e7125a00dc29b80b900ae162c237837b16ba1dec3c1870310861f543cc840f119e153c64e85af0b4e243c0b2855f0fce0e9c478827906d6183459f86890ae619644ed86d909821aaa207c03b01fe273c0f3892d006e0e6c36586050a6e015c044846f06f62d7438187990f02286c3c187070e7a1dec51780b901ba010c4f689bb02e60e9c13c840f13b632e44f9856b1a8e03b4067856d121e193434585e90c1a096c2e288f1090e0a1c78681208adb11bc1b58b3f0ae612d22b5c279006e00942b5890f0c9a1a2c34385e90c1a19642ee81f911e115ae3f3836b11e218ac3068bea881f00ec260856a83cf03fc4e786050c6203fc4e7862301fe273c01d80b302e6181406e8043137622044c6808908de3bfc77e831106860d5c6d6890f1ada079c2b684c113b632e44f9840f0a32152c29d86bd1c7e0dac30983a70f2a1e5c42187490db204840918d290cc204240228d228adb00ec04480ff0c0a273c02180dd1dfa0d0c6d68357121e079c2378d6d06223bfc059817313da26ec32f89db197227cc20785190a9614ec35e8e3f0c260dac1d387950f2e1e64421874914261ce436c81231a52143c33080450092340a207c5a70ae63c920f3c31108de05cc2af81e70b4e1e5c35e83a706d709e4140868b0c1a23c20f3ca130e92162c05989bb131a157c2d385190a9614ec6958d290242048c71f81090092184c2b640dd81fe273c302808900761b2c1cd869b125a00dc29b846f06f6037402b8b5c81bb00ec04480ff0c0a273c021836506d636b434d892d006e0e6c3658537017211bc1bd8681119e1b4c1cf817313da220c4dd8881131a0fbc07187830f021cf43828a1b0d8e13044ed8cb903ce27cc06780dd18a203b447880250c1a0a44207868b07762a82363c7830e7a273c071839b1472033c0f346ad87be10220f3ccb905920bd410781e7041a3c1a021c0ff139e27b430289bb0112) (q (ReplayFast.packedGroup 6 0x1b0c3608543167d005e1ce80a712b6005c49680a712b6005c260847906ca1b842af8847124e060457a88b701662b1c577892b019e1a7c6bf4aef814e256c00b891505b62bba57ac0a712b6005c48a82db11ae0d94370855f09822bd436f8ed9158e19ac562892b19161a7c2a18b350d7e1f6c3158ced0ffe3be257ac0a712b6005c48a82db019e2bbe1b28aeb958e0522562c64b0aae1afa423c0a712b6005c48a83650dc2157c423414982920b22423cc370dbe13042418ac7176e0b6c335892b123a235c6458e6b0066211a560c6df0d8630bc5a086c10c3e107a552c66b13723212514c181016628e4778882a8f8f34c449c41bb968228a200bc365002e09d406784c108f2128456382d103761b8474688cf0abe1f1a13ac2c9059a2b1c0a4c2750831005e00b8365094205245528ac1190e130423c83650dc2157c6bf80b311712b061b281ba954b0d942508149098211e43708b030abe22e43e3c173016635fa0a4cac71d41005e2508365002e052449d894910461b7c56386e10cd6251c750855f154a250c6ff8ac1117202cc0c084c108f20d9463f8d8b0fae1f441f087090e9e1fcc62e882b02461664081842908c638043e38dad06ce1c72560c3591ae92a9626080e3013a30dc49c8c85006621bc73540a786ca029c2658aa5162a316a053c0a7154b24944a082d113b52a6661b841f1373192c78141bb86b226e2053c95b014e06ec1b28b15124e245442b82f70736334437086df0afa19ac645892d08da192c031885718e229945a086bf123a235c2ab88b706ba2dd477a8a9083770d941b381ba937336ec36186df185e26e2514c6c10c3e32120ddcb15153230b416889e5137626344408181158e334437089f300ea01942be8b3f0d821afc1ac83570a32233c48780b3059a23c475780cf14721cd439b8749145206ec550c1df18b12a6658a885b128624ec49b8859129231c4563818110461b7c3708dff1272251c338866b0afa160401985ef190a01cc5a0807506b20d5c45c88f901662e3c14087370e761d2438281a7145126b6468854d13cd256e000892f1027252c16889f8836315f469040a786ca000405381b1102520ae2948120836300041b2882b1b5a06c41688c710dc21b7c16d892f124e24742be866d0cd6235c019892b191617bc5a0864b159a0d2466e88b705022e3c5ba873b12521c142ff8cf90ba5204e1b28001014e120c415895b102603424adc365000226b4415c9dd124a20ac4ad49ad9b5a06c60008365125a1b7c33586e10afa27e40d88e3e9027252c48a83430dc21b7c3618b410afa19ac5c4855a83630d0c5a040a7962a27744928f2112b500060d8803b000225342608479014e24c41cd89fb0dda27a405c86b51632120c16d88f507421a6c4f88ba10bbe0734278846f0c121e0c5cd87d5004a2f5c5b6469b8172330c2ff89a516e232a439b81b9038a356461289128363000401d89df0076000405389310dda27a41cd89fb0d6a2c640d8826f89b602e401d848301c631dc4f882db11ea2e842ef846f166218241f3878116fe27da0d8c03b0002029c37689e90736038c0d881f505dd06c60d888f48003204c23c89ad006e02e45468001135a1bb44ae869b0c0e02e401b8813098211e425083650dc21b7c2af866d05b60e846bf80cf15ce09bc419815d0a2a160a409c0010d36029c1b289ad102629d43c087051436181c37689d510f2120c36f866d0cd61b8466882db13c615f4475841f146e2a443188281038a3adc4f08c6d133617bc5c64813814e000434d89ad0c0e1bb44ea887906520d9424186df0cda19ac3708cd113c615f420f82db11d628dc5488631038a2d743c08a1b10263adc25d8ee6902726b419480010dda0d9434d89d5014e181c24182db11d600ec43c8cd10dbe19ac370857d083e28dc5488631038a2d743c1873d00ea19b44f18877135e02e41d0839f1026098c549c1430f1d2a46236829b18d528de2ff8609086a266a409c813038a27846548a368eff07146b8877f16b928de636899a935b029c00084048c0b23bc5b88c56891b001c52840018d360d941d089ad065202e401b80a70dc21b7c2af879108f213046bf80cf0c0a000412a83671b5a2b9c2f282db083100061b280a70d3626b419487910dc2157c01b80b90742130423c8d7f01a6038c2418011029a29ec58a803b146e1b4c3f087db0f0a284c5ae8c4d14ea00042464a3786ca029c34d89ad06521e44370855f006e02e41d084c108f235fc067814d14f615ec01d8a37151b1aa42b54a3786ca36b43c78ae700ea30b413a80728c0b26b434d83650dc2157c01b80b90742029c1948791098211e46bf80cf029a29ec36f8c370b1600ec1cd80e311061984335807508ea38fc30283671b5a2b9c17a820f041a1a2c221864f00a2047436c460593761e3c30282a50a3e2f123c8cdc905b628da1dbc4510da5004601b83b71af60ee2000c2a706ea0044000879094f7130425088731902328a0a6c14d14d5050e0a18c648c0b105c20a89bb110200dc4e8878f0d4e15aa028c6df0cd619c4370857b162a30dc241839b01c6220c71f88cf0cc2280c2358051109a13f430282f4946f2c5436f866b186e107c235866d13b20fb4370857b0b16120c0718b3111d225bc4cc80330bde17fc323868b04f232840e28631185a30ca4d6c0a706ca) (ReplayFast.packedGroup 6 0x244c1b38a75054a1e0c3c0873d0faa1dcc5b6842b07420e7c5d9800b01de39bc0698241079a086411543f18d862d0428c8543178a38c41528e5112cd0c5e1ac8b011682260a18ac081098211e401d8001002227f436086bf06b20d2428c893112ce02e4125c2a5178908f60678a38811305cc05981208103004401d89df011200044fe8483037624c400b808102870b6c63886451741020612584cb030200ec1b28011000227f404489df037624c411e801701721b0435f8519164e1cdc5be80f5028602044b3834911a60b6c47a8c711a622692040c89b01ae1cc43f58b270fe20d9c15285710101092e01d8365002200044fe808913be06ec498823d002e09bc4f4409f817200ec0088991138622240e2809f0efe2d746a3825f0f0600b439e8a92847b0c4419283130d862d04360891312ce2c8c3218e64837700ec008865f011106c61888315062e317a03bc0b30e1203d405981730e121d3c51c8121024601dc7864089807600444a64017802200ec4fd401186ca120c0718017006e02e420980890dbe1b8432c855f0362128423c84c114f629ac008823d0302320c06981bb0bca0b6c6d6831306ce29d4152877b0f061e045e2800b17661f643ea87730a32149428d84a30da62aac36186bf07e218ac1e6824b005a3972125c4c10e0202fc53b8cfd1c0906ee0d8801706ca104c370855f006e02e411e8c8301a606040718483098211e40088a6b14f61b7c49d81bb0622092c6d6836714ea0a943bd87830f022f140058bb31c861f643ea87730a32149445c84a315561afc1ad83f10c560f3447c41bb8d8630bc0dd424b8362005c01d836508261b842af8037017208f464180d303021b7c318805d0496187c31c88b918121f5c5608785068e1af45ae8ac911f2074c4a2424b8dc2157c01b80b90302162c0718483098211e40088a7b0d821afc3de83490a3230bc2ad88f9164e34ac6c584210e6e1fc43eb80f50b321e141f9824b0f92118a318c2f71276038c24184c106ca1b842af8479002202e401b8a6b14f618c430f863911720dd447c8347158118e65c48b0a8c630bdc49d86c10f7a0d2447c8375117108f61d0823c8bcb1b846ab85e4847b038c241801703621304044836508261b842af8479002202e401b8a6b14f612846bf80cf01a608f42f28dad06260d9c53a82a50ef61e0c3c08bc500162ecc3ec87d50ee6146401284a30da62aac21586c30d7e0eec1f8862b079a18c432689088c631b7c30f8c370c7218c420f46399c8223fc21c84f117a10f3618982af073608cc1ae811d1cde18e412082430432074c1e6463980fe0a0452845e58dbe2b9c16d85e4847b0d9420986df047a250a1bac0b906ea1e3c3c6878b008a092c3a087830e0e370a0d8c3a1036106f63358ac5083d06c600b8089036236b453a87810ee61e0c3fb873d054a0da41b383130c720d9420986e10abe06f42658d6716fa020428c85290a4a1b0c35f862b0c9a1b1c48389ab05b62b2473788e917ee0a0412146c786ca1b7c30f857d083e1b1c62a40819136166422680810e651b1e157839b0cc708cc562835c837b36b418982af037a1e444ea46318a96195435f41bd962a06f42668c71133506f658a8dad14ea1e0c39e80b901ea0b6c6388ee311d506c631c84130112005c05c83650906038c5608311069206f40d88df313aa231c16d8529164e1cdc5be80cf15d506c61b28017082618e40d884cb0dc216042be8ac1068e0d2418886df017219ac20f864b0d7e1464593873716fa033c57386c716ae20ca0d8c08906ca104c00b8639036206f456083470622198c318495b838a206616d88ea8cc70b6c63888eb13360714654463986ca104c31c8311158118e600b841301120d9437086df017218e46d68a7512821e0c58a857d0b021cf44a1818110b619c43358c7100e6107c49c846d0c962dc433146398736005c1578413011218e41b286e10abe1b7c05c81b11282216c58a857d0b02250c0dd8349117214a459387370fe2166422e866b18e2321449c864b0e7e198e53288d8836305cc0c08819190e27540d883490cc5206658a8ae88cc72d043608c23083d18e607184bb0996133435182ef0c1e17cc4cc8d5b133502261d0839d01111046325841e847b30dc5524089802e022405c84c1006e11e40a68a7b082600041b28949073e1b8436f855f1afe033c06986631b5a0d9c53a82a50ef61e0c3c08bb300162f143ec87d50ee6286c28c8ad5085608f217cc2c9041e0bd211ec2a5131a26ec01b8365158e2b244f989ed14921ac435982f9141629dc20881c300ee20640d6823d0bae18e42e1466389422b9c3318349068e1b1c39288328cc70c2441686e10dbe14540ae86c70cc6160a044c36512b60e84044495b89962bbc4ed40898112276a0dec6df0cd62a62044c39d15ea104c00b80b9055e0d941cd894912b61cdc3bb8b2716ba29d428c85291b5a022456481bc92b7220c66886e10afa1b7c3358e3f08da2cfc071895a95eb0d94577cb1513c9256e07780cf108f0b2417a820f041a1a2a209c3650002211c4ad80170172252c209847907422bba2f2c5e502912bbe01b86e10dbe157c3368d7f019e12be16d8148882700044a58847002e0d9424189dd0dc21b7c1d182db0cda19c426f84af11e6268c164841317c5256e26584c11d59211e00089f8814f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc36f86590c3900462608479017200dc63783bd05b6238c47788b310a20f8402581650022157c2ba8d8b1cd61ae43f087db15761e146ac88ed16ba0eec2ff81b90ba616cc3238cce8023214445980111a2a297c6678a3517de30da025c037017229ec260858b000200ec1d38279060a00dc16d8b5d14ea012c0dc80d10bfe0e345d686df0cf220ea056c0b9090626644ec88c712de23a426685ef0bfe00cc1ec87970e6e06cc66f816b074a02b21ecc7771ab22d741dd81b9038a2b0c48340ad935602e439b875f01e2082c10481b9038a0784483873315860eec05641b3933200cc26680b90002120c1d38ca917661f9c13c81b9054a241c1ec834501a101062c58001116e215c48f8855123a235c492892b12be133401984790bde0f8434f839317de280c03a84750082104c1d381b30f2a1e640f087d90f6612a406a825088270f842f78033099a162c01d816b0826284c07281e104121d743b287d90eaa056a072c69f07c211e426682510e021ebc3f787d91cd612a42b780e50a09104e2f7875f0f6208240f082508083235c07182790502010447b440f81a20fde1c683f38dc22ff40a443f19316237c2f780330f9d0ef62fa8e7884a30fec1fe83bd0dd10146496803701720144128439f832a0d02028c479073e1e0c3ea8d2b0a321adc028856b1b590f360ca8bee80a30e3402843c388de15dc6d9439f919e29d46d6838d1a8630dc5c28050873b220c1a0cbef0cc1043600b8949021a0d0465f437588c217d43368e0f0bcd0d061cd831598de2eec305866d17ea2b1c6d18a0503d20e446d78396821b0e6c071810d197e052e27886a30c1e0bba086ccbf07d600ec2c58d5b1d42052c0b58915126e216449d88b91272251c4a080b9099a11e41f0810d0ef61e0c3ec87d51cd62aac21585050ade0f0c3f587e910621ed43538a48821b133405c885b16ba29d40dc80d10482157c2ba8ad50fb6284c6ac881b077625142ff85b3021a174a0a5c3eb1ab63a842c580010076245449b8859117224e44a389410172133418a83a70f2a1e5c3cc87d90eee284c6ac87391cd63134282862302961fac2b74315899a02e449d88590b1600ec13c8315060b1dec3c183050fb21cf40a58e6a862b133442d8a7500960344305824111b200cc17f4305899a02e43bd87830fb228bc39e87d51cd603d45558505005e0fdc2b7825b1069012e35183e1099a02e453a80d10482157c2d08ad50d121f843ed87dd0cb21c246ac87510bb60fdc07a4017802e0b44025894a836728ac1d3404b802e0b44025415b82ca11e434f83e11cd612a41fe855f01ca117469585190b55012e45c8cbf0366012c00b84c10736038c04e885b127200cc17f824110b61b74370866b0ce2056a17fc1f518de2eec4a383e109423a842af857515aa1f744378ca50e561d4464289450c76210a0d9c1b3197d0ab623085f50cda383c4ab41b38366005a0e3cc4507f506ce6378d5b12810436323841e8097005c1688823002f06cc4a489f9119e0d046d68355121e3aa412884c109420a0400086a90dda2794440898d1376220c0e3839317de280c03a801708ea157c2ba86db062a107c30985b313da18d40e4837502d60e741f7804b0d76147c29786fb14ee1d1410b823f0eda1e1c17d82ff055a0432025c4c10c6a07241ba816b08f20a0441e88390096200410c82171d6e3404639875903ca0c121cec48301c613f44d085af0066146451e437585021aa400083a70f2e20e435d852f06e90c5600086a90dda279423a80750982128414088cf110226344dd803b0906038c20b84210a9a213427e831513da18d40e4837502d60e7435d851f073e085c11f876d0ee21e1c40082fb05fe0ab415585c707921d0a1cfc16b0c6a0a0435488650e0229dc38b8827043633d43b687710e52200475b8666873b072431a84c1110226344dd8841107a012c3ba87d10436085c12189d11b0a0f24207437585021aa400083a70f2e1e643b788390e7202dc37986ba862b191c3008682838f233c37689e5110630dc0e386e30f8a3a120e3c6ed13ca3aa412884a103ea15ec0e343058fb61d7c76f84a4838f1b7c33686810291056e1cb8a0302b600447068c84836727e44a480e31106233c37689e504a212840d98305072a0e4c5f78a03002e15d40e3848e860b038c25081b3067d094637689e5119e220c4ed8577162a0e4c00b8bee83673aa40fa882d071a0c141848ded059231240d940179106005a120c6e1071e0e4400bca03146a14f400b41bb8c1a28120a6cceb09fa16a204fc4430b55020626589e4802f1b74335841f00231534678400b93b62c5470d4001873a002c08e803b000200444fe839b048206ec18a801705ee36fa00bc31500760044040800b037624c44a680b308f213042508251029a09043158017000227f44b3834712260e7c04f831785b623d204fc08102e6130401d80111322270c444877f013e097c290889b06e90c56008803b037624c400580b30102130423c800113fa0d94361851907322f143eb82a50e9e259c5b480888483002c059803b002e02042608479000200444fe86bf0a3206ec4988399178a25343eb82a50f0a259c5ae87bd12260b6c0e288f48017004401d88d3062a18ac04084c108f2128400089fd1322270c4448365062e24c412880b9029a0fc41a4835b12ce) (ReplayFast.packedGroup 6 0x6f468a86df072a160a099c519110627940538e9319a2060409681331a2a03d41d3855f004a09e42cc845d012d055600b80e900221b0c585835b1b5a055453a877b0fb2020401b83b701c6120c3c187d5077202e439e8ca30e061e643c382a50002243c4f289db0302359c5be8cc108f20e9c03f80d301aa10ac70f4155802e03a40088b0b1b5a29d43c187030f321cf435f86c300120d6c000890f1106279459f8cd103022df438d857d074e033c336867b0a2e12e41f58125024e010a00ec38d0bc9005e00e800901d2004446782db176e22cc45f8cb5002d0156152815505f60bf410b87230e8a1f947118507178900760088ec1001203a402a877b0f061e043ea8a1b003a056c76080d1054a1f642a786bf0c562c141ad858b017200dc35a82db159206cc5d68479098226241db81ca82b7153c6ad8b151a5e008c1e6401d8172056c00e41cb9492055635886b310f500762a786bf0906038c56281b315560eec77485750dba19b433c867b02aa0fb42d3801d081613f20d9c54f0d7e18f45628875083e2a645f78575032a28d20adc4a10aee1b742a786bf02aa000c3db4055855e29d402a40099172252407480110736056c00485570a8606cc20f866b1a2a382436f41b38736056c07182af0366150c2ab8113083e19ac31e8d150dbe1604507839708ee09ac343411386920802004c39b00020044074894902b602e401b86c316160d6c06881a914ea1dec3c187030fb21cf43ea8799022637d41db8ac9128606046b38b7d074e250423c8aab01aa002447c894507821a62089c01107362c2c35f8ac50c7a107c38d857d0a2e19c43708113072d056e2a786bf1d822b1431e815b083e06242ba8c370dba09dc1cb41a9854a24ca0adc54f0d7e2b1431e841f0aea297436e40e9835203a40ad89270996060445b801100022b1449682db0d3a3b3c46b83490502245c1d3879b0fee072c28c8543191619ac68a86df0abe0e542cc858308ba31c45a8891d0bfe06ac49441cb85b6235c0008281074e1e6439c80b70f2e1ffc3b787950fb2246c48f88570d7e18ac67681ab03923be448e823f125631c410c8217158e19b41de892517de1b741ef847900ea157c05f84a483672a6c17741a981d224520adc0e9002222dc2a786bf10ae2b1431e8c8b0aea1b740aac6710cf6280c2d540e981d23c4446740e990e20042028c155072d005e6738acf1195004600b801111a224bc07489e7129627e42658181017200dc4c789bf110a000416d88f30fce244402889a318e2277423c815b0ef61e0c381873d0faa1e645be80f519be02dc660842b074e03540fe81f904fe1bf405f8d03106206b430d8a4882b702e44438b5d14ea177c0dc80d1181e27ba028c181017200043f38911110e120c0198be3195201446b340e9925e03a44a5410d8ef61e0c3ec87550faa056a074c9f9017200dc442800117ca35746378bb705b60ef44d188f313ea03a414081a90fcd03a624182db11e62f8c2ff80330982221c48889bd1e2e2d7453a8260815b00f42054011802e043400886ed1192101437688790172181c16d88eb015a1e5c3bb8b5d14ea177c0dc895b01a227846078908815b181c24184050dda0b6c4758a370d4612ec43b8987017200dc000803b015a19b41de83df01d2266c68f840108f21a2413c83a702d616c44f085df039a1dec3c187d90faa2b546958aab0a0a15bc35b83c90b961faa074c2db11d616c421a40ad880a181c37682db11d6120c51b86a3097602e401b89e3015a266c26f89d508f203a44f085df039a3ae43bd80d10fb20fda074c6ed13aa11e405c80e916ba1ddc37689d508f21a8c25d82db006e1f6c75c840e81d321e401b81b912b624246078222815b120c20286ed0c0e28dc05c8037006610d42f780ad02d60e940a487370ebe03a4078820b034e0e340e580d102f22a320a4c7771ab22d741dd81b912b62b0c48440e98e6e1d7c66240ad806621e405c80010fce32a45d9890900a306e41528c0f01a101062bf86e08023005c086805118de2edc16d8d5b077a010401b80ad098200443ca87970fb21ddc53a80d1071a1aac0a4401180a22edc16d8c6f1ab60ef402080ad0172004445f886711c206cc074877716ba29d42ef81b9038a03444ce8c0f11fd03a61d28bb705b6238463783bd133e130423c80b90fb61cdc3af80e901e2033c12087830f021f5450d8b6d07320eec35c8c97133a17fc182820303ba2b9c75c80d0860b06e40e28ac311fd09066268a25029103a60b58bb710ce130423c80b9006e162c01d80e9004e2cd42af82410f061e043ea8a1b16da0e6421585050d7215bc64b8cd70fd5090653a824101a106ce4c9898110ce02e400083a70fce23fc02587370eee2d7453a85df03720344607899c809709fc1438037017229ec260847901ea03bc05b81fd01aa02fc37e82a7178a1adc2e5401180a22edc16d8c6f1ab60ef40208037017202b453d84c108f20fc40088cb500960e940d489eb0bfe06cc3bb8d5916ba0eec0dc81c5158624320d9c037017200cc26084790e6e03c406781b3071a088e54680d0836731bc1de84ae835305f401984c10bde0f84209844d179a0eda025c033017200dc00083a719522dc43f38bb304fe06a40e587350e6e1cf434a82a505521be43ec8a13164e03443b483b70856147c35c838d0446)) (q (ReplayFast.packedGroup 6 0x224003800907362edc09980d71caa245449c8b771289035e1cd813313722edc0598941104624e469880330e6e0bfc5098d151036321474f89448113038c1cd800701ae052c004831518de356c4a58ea1016605cc299894108f229ec4a38d2b1b0224dc48a89390fae0354069824b178a0f84384874f054e362c6f5850b0111035e0038009016631bc5db8d5b129614cc41189411a561f5c38487c6813736b4694871c810311cc3e0405b959219142e9851916e5001e4a48009000e2794294898d1376220c4408081016605cc000805b158e19b46d78393071a2fbc36e8dad00ea157c06b8279052230cc1d388f1121e1e543cb87990f0e1d245098739105634a45cf8a39016e026c695856681af19b42948883167a26842d889ed1c422dd43e888f10fe617e46c6859880b7002400389e50a5202cc0b9800100b6276c0a6805b07da276c003848301c613ec4f989490012386c4f28529110602cc06b815b0c5619343228b3f121e27b461782811a562fbc47887d31abe286c5ce89a082b727cc02d89db01ae11e44a48009000e386c4f285290736047404080b30d8206cc370838d1b5a092c0ad41b38906038c28885830ab60e540b0843704ea211a06bc009000e386c4f285291376020405981730d7e2b24315864d13da243c695828104fa0a143eb87d30e121d3c50d8a3901ea048c5ce80d50919016e4a48009000e386c4f28529131a26ec4418881010202cc0b980010942334403a805b074e1e543cb87990f0e1d245098b270e7220ac0918b9f092224b451c8103028a026c217800d01ae1cbc38b804d0ace36b41c68e0080b7002408e80071c3625240d1888319a212844f2852913760e6c07181a1010205cc10086dd0366193432586450cf6243c4f6827d00ee1f5c710805b134106ce4a48009000e386c370838d1b5a1b7432c8d1504f204740d1888319a201d44f28529131a26ec440839b01c6068404080b302e6120c36082231c7e140c0d980cf147228a439b873d020a1d245098b2702462e7c248892d085e087a0d9c4b5097206cc28084010d15088e13c80750a5226344dd8881016605cc2108437088a025c01280f50e6e1cf43a48a13164e20ac0918d29173e24b4084821f86ae243c13e823b046a187453b420184f2220c00480071c36252466889e50a520e6c08e80e3034202040598173090615f459f855b0d8210dc2228097004a03d439b8b2702b724b41ab815a80b7016c02141a38d861afc59f857d0a2e1b8418081a28397188471f409f80e62fbc33a86de811b17a442240079292002408e8007013e15d45a2808c813f002408e8949013e276c059817300022cfc782839d0d7e19ac23a85190d0e09e40a6c3a71bf21e5a046c09f07da220c24180e30a763a7c2ba8c370d7e053436e8bef0cf219ec04685a709fa057e57f840a813f26e41078577162a34541ca8f050a76072a003c001001205cc4fc85330166027c4ed8d2b0fae1e741d38279098211e44418949000e19b436f838d17de36b423a86a90d0e18ac41f4007801205cc4fc85330166027c4ed8d2b0fae1d3c09184c10e1203d400380010f3a0e9c03f84790f9a263444089491d1a057c1078dad0d5220fc11d84330401083e6a1838d1aa1057e04f8e8d001205cc4fc85330166276c69587d70e9e048c260870901ea001c000879d074e01fc23c87cd131a2204210815f1b5a1aa441f823b040329241558a2282bf027c746800913f214cc05989db1a561f343ec84790982360406788831292162c0b9811d071a2b9c36c866107e6083c548409f929215dc58a809f09760b1c25a409f910625246688475162a0e345a3857713f200240af86971b02033c04f84b882bf27e46d686a900ea1284299898d137622040b9800102be0e9c100862b0d7620dc420878700ee095c17d420184f21a2c16381b282bf1aa429980b302e61e5c0af8749107207e609184330d75072e2bb8a32836712e420183ea82bf1aa429980b300021e543cb87990f0e1d2439c82fb1a5228e4509848b064611ec490821e82b7243c1408ea882672c542bb86dd04ee2d1c0748051072e0f0c0af8db481d326e42bb8d15162a107c29d851706021b0a04fcef709690156235866d0bf20a4c37186831572027a00bc5cf1bf9004631586351de62112004c0e90022002400b80551192321c00088cf099602e416d88b30fce22d4554864d1d761afc45d851914ea0a945938bc50ef61cdc349847b08f21e1c74e8b7c80ab004400481bd002e03a435a813301a2056c16d85d901c6120c53a87830faa37d41dc877b0fb200dc1db88730e061e6439e8787054a02e4000805503022df46b38cc1074e01fc0d9847901a603542158df104fa09fc46a41b3920e1f9c474405581c6120c53a87830faa0ee439e877b0f0e02e4000890911d6337c3f3816b00a9056e53a87830faa1cf43bd8787054a02e435a80010906038c25081b302b6328c1dc8519178a2e7c23d82fd1d022df407789af0bb224240b5817d00a906f61a4838d1581056e0d986c316160d6c0ad80d0836731c4687415b94ea1e0c3ea873d0ef61e1c15284a1017200045648c7105b605540c08b7d19823a0417e869316da3b1c3f388ed1aa623820aac9e1133632d44754133802e002407480b90022000404081550a32155c2a18b270f2e1cdc3f88133083e) (ReplayFast.packedGroup 6 0x74c52380e9943a0262072c8e712a223aa06bc93f18ea250a003c1d51b810006003803b01ae24c4000832711a60c9448983131d79035e00380010076035c4b38319036227f206bc0070076035c46980010656244c19787a713f9035e01d800700020c4406b8dbb1602260c36040d7800e00ec00089fd065a27fa04ec57f1b55022617c8a90810301fc6aa88f680ff0cac19288b680af19fc2d3400780020c44003808900fe015c1938325171501fe044800700020c4404040578112001c000831100fe022400380010622015c3618b410906038c560838f01ca027406b40e580020c4400380571582022436086c31682120c07180e501d2156c27c85110d4619e436e40e99e42001a072c38f0d862d0407480d78ab61074289830d036e2aa4117409b8c7a3152044c00700020c4471440819552293203fc8b706563b5a02bc0010e1a001c000831100ae233c195869080af24b44388007800e015c00084870ad9015e00380010652015c00040078002204c197832d063236b43c982d10ef90006003803b13f6000404489e90302132c04d807f11ea277c23c80d7126202e437687e713fa244c32687bd0d7e02044b3407f8076001c4fd808913d2060403f80010906026c47a80d7126202e437687e713fa244c6388143134a1ef40198967054a359a06bc2d100fd026e01d800713f60b6c03f4089800e00ec03f82d1126209bc4ef848305b62edc47a89a517421a6c5d5817d02d600cc260858b0076270c44485ef07c2104c13f82511a5a039203fc03b000e253203bc84d0681012e0d3820903c202fa01cc07307222802004c88314061c3c78d8a34800f012c0718007011200e403b82db1bea00240598173000214a404d8037164e226c3cb87db0e6e0e9c1db8a3901ea01fc00e8dad049629d423c878311d21c1c13f8d290e65026e003809b0c1200e403b82d10dda002416d81730002249446b892f08f2035c42b8279050223dc32686bf0d0a1a2c335843708e6322c5f78c2e8137022401c80e30906001c03b82d1001214a416d8df5016613e4536896f003a11e46d6824b02d22472025c0e3000e022401c807705a20b6c6fa8009016605cc0008987135e249c4ea88eb08f21f9c484809b13ce14cc0258b271561026e326801d0d7e36b4040c5190495012e0b9814d14b2012a03bc039000e01dc03cc3bd08c20dd433684ad058a1b8a03bc0390112001c00480b302e6000416d8c711a1e020409985290dda052403b83a70f2e1e645938739123a34c446b40778a5231c4059817300ee1d245098b270246124442a891f123a235c03c800d085e0f04140827f009a24a447b87150896026a03bcc71094202cc0b98737147203d403f8077123a23844c981fd04fe2d7478687830e0e20aa03bc7371472033c3f8880b04f214a463883eb094202cc0b98d3111c6235c477803702aa06cc4768b791d1e01da0d9c6450d16117455a859882ab238c29480b302e617a42ff88ed00ee2de20a4c529016624bc4d188f3164e1cdc39f41338906249c4cd88eb02aa28dc69881490e6d020600382d1007302240038009023a120c1cd80e3007202040998cbf1296052e2fa84610cda2b1c6d784f917ea1b7417785830522144455f86850d860e446df41338112052c040c039000e016e2fa83750cda0ab4106871b05262bf201cc39b01c6016c0d982ef01c6022424180070c161a8c27c83ef03ea37d400480b302e60004040893710b2250448a8943128a390c60482a705521f5c3ce87850e120e9c5ae80f500fe075401c408181c6022424180070c161a8c27c8009197e252c6fa80b302e604740008ac90c8a04cc28c8c2f10b6250448a8943164e390c3cb81a9074e0e4413c80808367022402d814b9706001c3d382e3011200240b980011286250446c88f908f20a0406bca1918fd016e1cd80e302960bbc0a5800718e20fac044800901ae016c3d38939036623bc4f58b7513c506ce4a18945016605cc0008b7516f23a3c1e088d50fae1f4c3ce8a1b04720e9a02dcc711a1e02cc08e84830bfe299c5648645057a016c2e987d7159a1c242ad8a390afa30820adc6ed13e9052e0038c7107d6022468784a10012035c0a5815b1272251c01b80b302e600044a18529164e1e5c40583a7127625145bc85eb00ef096c03b87d682b7001c305808918e2343c00480b3023a120c56481330a3215f459384b90e6e08f20a5cabd000d04ce564855b0c8a2b3421b82110ba5035e5c18089800e022426084cd18de2edc6ad89988113001c04480d718de0ef206bc13308f2128406b8089000e002405980e305b62edc0ad814b003a36b40b4899f11c2267448e8d3d15a6092a0b4c0b302d234c439b8777142629d440d892882d3235c0b488ec8297056c0038bb701120b6c06b8483029623cc4d18be3125d052e0038bb701120b6c099847901ae002405981731b02053406787d70f0a1c24302869f029634c4120891c82b7001c5db813301ae022472a80070bfe34dc16d8479001202cc0a5815b123a268c6c0814d019e1f5c3c2824082b705cc0008d3100661cd439b873b0e7228bc509872b0f320e9c140814d13ea26f469f414d8166379a0a5c47911ae23cc2998b2704961f6c207413381ae0224003800909060b6c6378bb71ab625bc492899911d217fc69883d90e6d035e00382d10113))) (q (q (ReplayFast.packedGroup 6 0x284074816501c903a61f082a5006e1aa451d8a8d17621dec3c2848108fe03543c3822519190396428807681bb01d405388ed0016010c27386a30bd215240448dad011a235c15288f300e223a418c88df11c60d941b38369074231844708ae1098e07540e180dd176208ac5d940dd90a202944ac886c814f010c64c800a811b0204168800a80e301d4479808d0086002c638807907d601c458f408d80860394005408980ea010c0058081011a23a404488ed05a2235c01b838d18c21b8436f88e10abe19643368671098e23bc74783e10bb6203c3ab84ab019e1064573408d81020e3403a88f3162a2c7a044c075152d020646c807580ea0b6c00540759706002c63a804280ab30bc09e404380020234005c00911e2252400582cd125a00044e780dd068e36b460588cf016205cc32682950d7e282428c8b8113ca30443358d1508ba1a142af860d1342133c2cc87fb175d00462688b38801727e402a86ed13ca000400488f112920b34496801102e602c4005811d065226ec441888104660d040218075071a36b435482a514761dec38187870f320bec17e83a7020a17ea02ac001001223c44a489f90022002c08e83650dda2794021cc37052a0b34441839b0dbe0d04021866b0ce20d8471f864f1979010e37082cd11060e6c07183410af6083c23a864f0d02211a008c00911e225241668001139e0e6c07188cf0022181c2a482951106010c1a0819508ea28d460886db0aea290c71f4043986e220c36f86e1068219ac2bd8e3f01c20222014c6530fe9004602a88f08013004405380290012020409988b311aa05cc19580e911e60b4446b80b102862eb415d877b0f061e04517873d1436235c4768bad116602c44748c610086230447083e90c5613141de86c101de23bc50a80cf176a0a5a0a1c2d107362b243b185470a7e333c32086c1142a0d7436f86e10c4e160c0ae883281d300a400880a70266002445988d50656050c46b80b10dda03a427388ea8287004416880288267004416d802881030044053802905b60204479812f85b61354630807914da0fac14584b70aa214fc1638c2b199d020600480110052029c16d88b305a2235c058808109aa03a646a8a6d11da2eb431a8adf0085029e0008011011b26dc47340118052002447880110002273c1cd82cd024a28541ae86e10dbe2b1c3358b810d7e2b2459f85151df620ca008c9f9014e002448788f100520b3449686ed13ca233c058832b0002273c04684e513420fa40a189f311060d0414f8475002204bc09989ed03a603a415d414383d6309a099c8830682180c09981490aea145c1b2838d020636b435482a518722eba046c8cf01620232099c475053e180c3858142811b220c1a0829f08ea04bc2d38497011a15d41e88e85037504be28c81771a861c2c6d6812f13d90236441834108ea169c24b85751c5627b41ed81d3087e023457040a7801223c40538001139e220c1b581a2823f024c0cf40a793f20156000800b8c0e12844e7800b014e01541f540e581c6391a014c02911b1035e26a8461092500a60728949001222e447c82e302e61b2c000832b127e24dc42c893b01ae24543058cab18c2162c01b80b1097613547318939128225140e982bb1a8e1dec3c187810e0600a40178a2f0e7a1c1c50d879901de034c06a813306ca0e9c13e80bf0e021c7c02f82a7104e1d043ad8155128e078c3368daf035a1b742c18219046a140c08f41558bd60f8404c8e370bb504ce36f8ac70cb2251c2f58b98824f135435185f312a504966d88e7a81cb252c4a486ed02a902b64e484d513a9015633688830aee1c6c68a80551c7d029e2bb8c351a2a05da005ce73139d002600080e50012002c0de817d1b5a2bcc16d88e711ae155415286bf0c562b244768bad05661e0450d804398c2238404c88ef00f20fa41de400b8016039400482db11a9002e00480e5001623cc02182d111ae2eb458f82d111ae010c476832d0002239c5b085e90a92139c57040438002239c2ff8b61163d002e07282db0013039400088f1139e243c00585550e9a00044e782cd125a32dc4f6800913ca06040e983250aaa220c07181331b5a2cec3c0870314361e6435f8b3f013a0a44056836507262fbc0538043074d029e4f68883014e183459e803d08e60fb436b840a814f13fc14540438aaa1afc59f80a70e3615f4336867b175227cc09381250132010c4d040ad967e220c36f86e1158e19c433d86790afa27cc1f680730132171c4d083bb015904ce0008b0d139d002600089cf1412220c1a08b3f0c7a01942ba8008801727e40058001139e1524303400b81ca23c44fc8cb713da1bb448789f9059a24b4441839b13ca002c6d6835f054a0cfc1a08133034d002e4f2890f13f20b3449681d30c6a00044e78883071a002c36f86590cda19c410789f314062bec4d085eb01320f8440487fc82d720c40b541a7832a281436d8a3481cb23e400080e5129205f435a811d073624fc46c8995122a2c3435f8dad0c562b244a281a703a62cec3c08a1b18c224e41f48099128e2b1c3368daf072e09cc6d141a789aa2a6c145417d9602155417188e681cb2c44072416b856a02940e0416983a60262072c0010736038c4a480e502ab000406b414991061b7c61b86610cd60a7c0a1ce57108904ce30685f90c0626844f989ed0c6a) (ReplayFast.packedGroup 6 0x18244bb897912d6073465a803312e2154c692849912e60eec26383e1192901b649a82dd17f6237406688630d4201544bc8aed03fa054c0dd83e912d601b42f382930b6207bc1518977012a20bc0d941bb976e13ac0d3406d97f62374350805512f219bc49a8aed02a6218c4bf8415019a01b403985890e1e06ea0a9c4d509b6069a036c86303fa2bb41c5811103ee01b403182a302a604dc223843b0d15054e0a981ec83fb2a4459041f78a9a154c0d341c3819a1a8c2ff860912ee25ac65a8a7912e106ee373897482ff17bc14b8bc7040d05f62ff8e6314d905b6321874682bb15dc68a409f82da25ac30486a3013e137c3bb8a1302b905b62c5816d05a224620b6c3ef01c6120c0d38cb512ee17fc536805509f201e44bc415d92e6038c2c5848305a224646cb820d12f904f602a8bda813f01544bc87db126a120c2c582d11232069c3368e17129e083c67287830faa120c1688919034e19b405c803701c61a8c25d88631b5e1b7404f855f00f225cc27c847909462aac55f847307be0eec047840a80ab015409ac1bb123104362f78f0a80ab3acc2ea86a3007225ac2f781eb00aa04d427a84e7113225c405c810c826b07dc4ba85d5007225ac35185ef03d601541f084a1006e12ec430896d12d2226427c813512ee05746e782b30576052434a82a7016a25f409e852b0a3a282c3168c970422201470c865d0eaa00c405f415d80660f842f780370ef61e0c3c087d9145e1d5450d8e1d0bb600c41fe8099199a077c0f0861508be11520a4c2b305760a94058812f0b2a253a09ec89912ea25ac2f784bb10c225b44b4813d05660aec1528ba50162253c31a825d117904f61f085ef006e1dec3c18781143e1f645178755143618b43198e1d006233340ef81e108a904d60fa85d5007225ac35185ef03d6015449a848300660f8401b84bb019a21844b485bf026a25f409e894f029205743bd87031e2e1f6441e862b0d7605f4352897e82bb00cc1f085ef05660aec34b82a7055202d441886f110421e840ae83fd07f6117c1e7415d806e1ebc3d887d9145e377c25185e10bb6158c0f08d98829300cc09e894f0b7e120c1f085ef006e21844b485190a56052415982bb0d2e0a9c15480b50de21e841e783fb0f5e1f64251855f0ac607f44bf414987c217bc3c18755172d04f61f085ef054a1aa415987830e063c5c3aa883d0c560ff42c986ba826b00cc09a813c80ab12ec4b6897309b61354271897512e2226405c8cb519522d74019897702da05fc3c187810e7a1f5438280f10416081c12c873308fa0c8c6938519159225f201cc6a3019a218c27584f709e2137c4b881a7113225d44b980b902920c446348d111782070c4be80391b2e018c14d804f08e608042c180550db61a220a4c971113202e44b98975034e0abc5ae89350f061f546cb8d2b181225f428c801d0d862b240a44039872200e4370815d0611084601b85ed1b42325a0d8c08f00ca11cc6fb40cd836225ac30480cd0d45083e6348d10819b06c44b584eb09ee06ec066420d834e22644b88c69003a33944a742098ef61f6456a42018fae1e140fe894f14763394634897c83fb1b841c68934836f324c40d41b183622ada0d9c2d1123225c444c8cb505b623720d8c1b1126a0b440d941b1926a06dc4ba83ef01420b7416d889911ba133c01981b109aa118416883eb123212dc0f581cd019e296c15d41b1926a0b7444c82db11ba00cc2f881b712ea133c050896d12d225cc0dd891903d607340d882bb02fe1e0c3c0873d0e0a286c0788089040e2a1412c81a5199a02fa0dbc1b703ef0b7449a41b7837603340db897709ce2a1c4bc85eb126a0b4416d891911ba07340f58ae10a9203220f5cc690b1d078e1f084c70066073401b85eb17360aec3bd87830f0228bc39e87550e0a176c07883fb07fa03541df80831a2e1ba20e1cc691cd106de2ff81b716c225c20dbc1b703770b4449a41b7926a120c0d9c2dd019904362f78033097e0aec0868ca883630b6c63088dd12d6073401984cf1735069e328897e834711cc344417d871a1b8436f85b50abe19c425581f3019e2b9a093c2db024d05de15281d306360aca0aac00b115905264a7897912ee24641528cd90f02286c35f862b192e237416d897a808720cc1c68309036e0d14021414380662e6a09ec8110f7216fc58b85ff1a7e2f6a09ac785057604bc56441338076274c00088b0825f02e405889710aaa22f208fc4d507d103a626a849681cb105420e865681bb17c469c40a78dda25ea046c2d1153902260e6820a8103114c09a866480eb06dc392830e802313442bb84b50022169c0a9811e80871b24419400b8002038c004800b008601d4473864d0d7e28246e58551199e19ac68a86df02c6160c0978e4680eb010c004800b00ea193430582950d7e372c4e2868480eb00044db4071941e30ba021c075011a235c47980891b5a029c45980b114761c0c3cc87830e7a1dec5178173054a00dc040807111d20c6442788e30016010c004823318c223841f484c7077a2ecc07788ef005e1bb406780d507c223ac27386a314da17a447682970bb60774132828903ee0b22053c07511e62c7c08e8075011a235c040807111d223cc0448dad0632213c46f800b0086002411984e70d4615242f480a711da03746258c6111c22b840ea81c314e2)) (q (ReplayFast.packedGroup 6 0x1b8a15ac6950d2e20fa03bc5d500ed0ab62ea8628836317540d8401195da0042153cafd00210a563d68010826f04dc0084289877a004203cc0790021016e02d8010850b2a1c008427d9722004213ac5d5152909ce5a4801084df175474642698baa3a3a130c5d51659097672d801084b739e400842578baa3622128c957002109066ca8010847b2b1c008423b9b5e004211ccbbb002108d623080108457304c008422594fa00420f4c1e90021088e1f38010843f19bc008420f8cd200420fec5b9002107ce2fc801083d7175430841d98bee00420e1c5d503e506be2f38010811b19b4008406b8baa16f2034c5b7002101862ea83ec80af17541f540238bea0042010c43f0886125a00fc37d0dbd004e31e86be8007216c00181eb0026216c0018883003e21e427382d70d462a1401d87e30a8e1afc27389b900ae18f43e1401f8006216c44182dd102a004c010802303862a1437587e305b605f463083bd011a214443e88670022215c0368033039a133c4298d4718161fb2009c85b002606bc43140139106018403580690006076440a80011512221c0108319003e21d442d802310d6004c376887909ce0b6c5988a8714da0b444288867002221f442b80331a7a07340f1862d0c6605fc75c80b503be1d4a0ecc1d910b5007e42d8003003e07ae40681c3150a000442581d985ba220a0e1c85b035f0b5c441401f8046007c25b84d51105008642d806b00d201840108003003e2f74573888b05920ddc01d8a8482bb02f4665414394360372089c635143e2e9452540578a72015a008c1fd002102ee1478e4a80ef09dc33b401193e622ac00888ef038606ba008c1d913ea07ac49580bb19d2083c455811313c607ac4958979000200ec4e689f709ce00442a285490a72107c466817318c229b40ae8142802325e401d89f70226278c43f81f503d60bbc03b839f00ee059408989e3115625e400089cd09ce00ec4fb820f03ea07ac495801107da2cc45368143933e3a44572814280ef22ac4bc8001139a044c4f1803b03ea07ac17784e713ee21fc03b420f915607ac49580b9139a028408989e3016229c446641d99156044c4f181eb125633a44bc8001038600ec73389cd03ea27dc06484e70a8e0bbc73b86bf133e3a4410781d9115600cc08989e303d624ac43f8b9b02ca01da107c1eb125607145728653121901f603e83fc84030d4471a41f7867a1b0a0f8c377060d0746152831f056506ee31e806e8227044c4bc8ce913e5026e29f809a835f0ba44bc416b95e206ba0adc16b016a0742089c9f3040227340ad81f113e600ec4fb8201139a06ec4778c61133e044c466817b03d624ac0e681f7041b133c01985fc83ef07dc455411382262734100c001115607f64f981f785ba251a089c58b13e600ec4fb811309de030c37686a313ea28442aa86bf083619e4705411393e600ec4fb81bb11de07dc486828103d624ac630899f02262584455805502b727ac0be815a83ef302c0ad41bb83ea0bb40dd411382262c2c0ad41138226056a0f8c39b03d624ac1888e6d064a2aa44864057969615d402b41eb83d6251a0f7cc2b083d07b6315845a83d70b444f940bb86660cd418f80ba838700ec00589f68377002c45541b3894e128c06983e4834f05d42fe40a5814a32ca0a9c03912f503f62588b4d0afa346a07bc0fd01ed053e28a8b92829311041ee413d806e374209ac1351d6d04de2fa866d03e104d631a8802825f120423f8753144e1702094c29714620262093c1a9056503ee1928d868193139450489b90c7a107c50884e50a8e11bc2d38575129a13942a3846f0b4e15d432f84e50a8e11bc36185af024e03241d880fb1e1e0bd2064c2d90191049e0948a6e8217002c066c94d062e27ea04fc00101c6002c4e989df13f6049c47a406d8502015400081770f02286c382877b145e1c0c18d81d3054a00dc2f68d330b8a006c0448d4919fe081421683b5005a07840ef8d4b07961e843d187a50f3e1ea433285db089e0f8c38e8865017e15a41b4810b029d01560198984807304d45fd88dd026e2fec46e893505ba226401c8971196a027c4b58bb712e900e65fd88dd027a00e44a782a503d60acc3c08a1b126a0334630896b0be201b44ba812f0d42135402a83e912f20ef42db897f0b8a1b9c1dd897d1d46127a097cc6112d62fec46e813d0072253c15281eb05661e0450d85f1019a3732036c0cd02a500e65fd88dd027a07ac066806d117a04bc4be893505ba226405882bb00721e0c3c0896b0e7a1f5450d873f12ea05244bb85f1196a25c40a9c4e71b99052663b8a6d12e6139c0a68970827b073409b4039926a182401c8c610d462bb427881a6825f07ac5fd88dd027a04bc56486bf12ee18ac49a82dd113205243c08a1b192e25e42308aed037625ac0a5c5f10b8504f60e681c512ee112c47e412f80da22f4157812f0c1231c401c86a304d2365427b81bb003a052a097cbfb11ba25ac097813792ee17fc09e412f83d62fec46e893505ba226465a812f029225c43c185470e7a1cfc4ba406d80da3b744be406d97f62374066893505ba226403681b30d4201544bc8aed037616dc65685b1022a25ac0a98977196a25c42738541093e298c67d858702ae04da0d9c93505ba22645fd81c311b901b649a82dd11322fec46e80cd00da1a8c2f485ff0bea) (q (ReplayFast.packedGroup 6 0xb441f4825088c310d420f445f877a1b0a22dc073060a087c34444598846066c2204113838a044a02dc07900b5115601b8a8c82d70df40b5402f899e00ba229c69f0b9111462c5855a889f162c27c41a18b160682226c58b0b0500262d68008889716ac00444478b520022222c5a7001111062d7800883330664004419d833a00220c4c1890011062e0c58008831b0634004443f8ae6002221dc53d001110d629d8008886714e4004419b83360022217c4d1001110ae26e8008884b1364004442389e6002220dc5a3001110662d28008882f11d4004441388e20022207c46f001110162cf80088807167400443f78af200221f9c57b00110fc62ba800887db15dc00443eb88d600221f3c54500110f962a6800887c7152c00443db88ce00221ecc549001106460c88008832b065400443d18a9e00221e7c59b00110f362748008877b151c004439989ea00221a0c4db00110c362738008832f065c00442b789ca0022144c30d1bf60d02142c4431af1083e1078b4e81db0a1400440df89e20022064c2890192037c00483cd0dda25b206fc9bb077a227c4dd8037055e25b401d89c300160e941778bc9135601845988993098e0f3a064c9bb055e26fc06484bb01da015c4c98289113e133c26684c70012269c4d58e771386037c01d82d712d90a261ec89ba81db032425d89bb0d4618244dd40c9937e03244d3828911c626ec15b889f000203b215bc9bb137e03244d3828905da238a144c03708a20a2436987db14261f843c289ab08f226ec1e8896d05d6227c05c83990a3207dc4aa82a519ca2d8c15b831112020734362865313650f4600083da851326ec63889bb089e113401b89930bde0f44175889f00660a221e8c057137625b4000889f09a624ea064c0c907a226ec1f18c6113250f8e4dd8037079e0f6e44f83d985ba24ea1e8c9bb1386238c176889f001603b6174896c819326fc06486cb079a03b21e7c44f089a00cc2f7828987fa0a243d743cd877a26ea1e1c06f1b5903264dd80c9007625b41dec2d71275032627380c9193239fa144ca2f05110ede487890518c223fa144c44f08a6176a0f1c90f14da242a08fc9ef12ca1b3c479410b8482047c35140ed82a603b401d8a4e81db054c01d8d1b0266002407689f1196200ec56485510a7e39c2076c1530076346c45880ed0076042a0adcb410d86190c6e940ed82a600ec0048d1b026622c407689a5099e07340198d4711a632c4074c03b01d103b601d8c6113f503a66058b0d122601b46d640ad8b76001203dc25b04a100a60e683350bf900266c98d07128627947778927077a01ec1e1899b13c2120c1db88eb00121ad44d7887705ba229c019802901d22574144838d11921b8419a80b103c627540568d250afa056a074c3b711d63bbc49381cd006e0ef42f68009090626bc43b86a9063e0a940e88d330ef61e04319862d14921c1450d8207199a17140ef83bb0ea602b424e402993ca00a44f4407b98b602841e18057133627841db88eb0bda0ef424189af10ee073403d82bb12861e0c3c0873d143617141dd89e505ba229c74b803303c625d44ea80ad14a603a425b80cf058e03b46158a61190d0f0e1e689e480f701ec1e18008879b31841de43c3863e257419a8ddc877b27241de88a7079a27921dece7512850ede76589e4800737ec0014289903a01ea0b5cdfb076e1d2a03dc07b18b5056e24e843d0ab901ee4f2816b1212250c4f288a700120ccc4c3887712b60ef41e186a105120b6c4758e9900020a044e480ad084a266c0198d1d0bde0f84105875d0ebe1d94517876f0eee1d5469f815b07f60ff431587c9084601ec23242899286229c4f283c3051231844e483cd80023a62144c9e5114e20644cd89e113ca0abc0048033086a135416b83e912ea00ec14089e90b0a0a241e5c75f0ffe3ada1e1c943001229b435189e10c16008c30488eb1d6e266c40380330ece161414082d712e90ef64a1895b00120ccc15784bb14da278435185e90c161824475899b0226116421a43b786820c321d8cd4d0ebd00264f280091dde249a1d2c1f500150e8604686dc801300244f24041862a0104039439f8dfe2f2c20f439d83e60a7431e820f0d090e46152831d05650e2e04681f306ff1b7c36e8685012a058c18b826b06460e5a1bcc2f906110dd61988d8686c30c543704009801227241b08e9886d713dc13e4361800205ac4534229863a0ae2004c009005300ec74c400993ce27a40b588a7045203440048c6106c225d4014800a86c30d4410085e28053302c464831d0162321c1b0802913c10d864cd8033054a0ac45de84bb0cb6033c724400993d2279c0b5822901a2229c4848e9712ea00241b08241084a01b44f043618502266c02a817d13c108a64f48b0d04520df419e874a845325d44f4816b114e002c58688c901622e8c630817d1212266c4f08281058a00cc2f887810e0a02220b5c2dd128500be0178ba6823308a412481188007000c0b5435f800629921a3c0031bc109ce0018272868b000c6684341800636e2148c00305210a36001828c867f000c1bf432d80062ae2191c00317dd0c5e0018390862b000c578430d80062fca183c00318650c160018b4285ff000c5aa42f980060de2166c003145901ce0018072858b0cc4481400f926a003c45c40058006001215ec671070a) (ReplayFast.packedGroup 6 0x11bc2dbc3230dc11536335854d0a9510de33c86dd07e2193c31f8c8a87970f2c63e402f925e10dc2df802f0b5e248c1868c610aa63a1c31e8d6a805f00bc48e85a309d616c649185af800216ba21bc92919da17fc536817d14ce2b24491800112320ea41d783530dc230bc34583cf086e11422c6c479078217c41f0869f0b1900be49784cf0b62235c019802f1246000448c8aaf0296072466387b1187e0f7c09b8579100a1f5471088b706a63b3a2d8c2e9074a2462017c02f0b5f2464040c2d7122900be0fa810b07de015c01985f1099e038c49786cb0b7e21540c085af0b623a1c29f8dcb09aa1b0c315864d124a0c440a5869f07c20a0463e81c90eba1d7c3b28761170e05fc517876f0eaa1e6406a81e10bb608fc01783a70102134a2d8cc8b0cd6058c36f84d51d4e035a2d7c551179516b656e814a8b570ce40a545a9888a152c1f986db07e2322c327840c8a9718fc2a545a79522052a2d2c6710d1209ac36f45a3960e24721b0c48706c114261a8814a88ff02c41ba44658fb211fc524850908a500d62328713006912ae1f08453095611fc06a84e684cf099c3e541638cd6058c68a45a184760234342830506fd0c8619086af0ff2185c1384549831215222cfc8e11a6626722cec2d31291166e66084fa8b2b1b7436f8387089915ce0ce844708820fcc2b942f3856e0bca0b1c6df02c611322c7c55f08a5162618283b28927105c22542bd857a067422543b78aa21afa0f1c3bd08be154c00285b5057e08820c7c40f0889001e00384da8297243c47c82d703c6052c2c489108297163c071859509260edc2cd88f70b1e165447e818f11aa243c0718493120a078c01984cf02fa2eb46a388b514d215540a586be8217008c085807a8b373b144874595995e243a0f1c8f9121e0b5c2c780e3121e23f4249803b031e241448988d5061a1a8c2f481e30b7e0edc01186090066015c2a7890707c2131c47c82d111ee2eb46a38c95116a164e1dd83d9092d078e487858f01c6124c482830d03c516366528e6b0abe1b7432c8a170bb6163442f458f9122243c16e88f88b1714fc24b45898dda23f20a5c14b11aa243c448818f05d223f20c7c03b074a244a0a5c90f0622162c0c785890f02286c657890f1832242c315858f06d6052a0c7c58b1832242c487862b1d7622d447d835311fa1b3c3c08a1b0b1e0dac47f85f11b7a0eec763890509de063a2c7c90b0c56124c48282410297052c47f458b921618ac1888c97100e1e142c48ebb116a23ec1a98d3d11f9162647c8c19121e0aec05882dd112109f606f827c85b3011c16c44b1885e12c216cc04904e105660ac851685a70b6416988f085b30b64456897b0076002c4fd4587981202f457142d985b223c22c1c3f1086a112a132c2650cc915ee09e8dac84530a9411445798bd6319a2bbca8114822682216c511089906c621781b0884f10b421383f8831706640c580728aeb08cc1ae4573882601ca028c6dd0dc20c8c18b827700a115c60cc8413001107b60f686be8adf0f4436144fd8896111c20784fc8adb0adc2b5c40f0881159e20786828ab727f41f785bf061a156a2b1c04f06f1056e0ad86c0819b03344fd86bf0d8215541a9897f02660b744a640cd8c7a0332074c30d0265033606685630ace259c4fd8b01126232744898ac913e203a436186bf11620d4c3158c7912fe34f411a45679616158e2a18ce28ac30c3424d455d881e300a2adc3bd0515154e1de86be8a9f0fb41a084b08a9b1b7c20b83228a9719ac68a83f3081915260ca80728a8f150c580454587e20e82292c525139d0fde1d0823b089906360c683f7001114f61358d408a77183414e8c028a730f8c35f4081843602020dac1b5038514be102852b978e0a5a292c2d1127d0326064856108a509c6083810909f5093e138824e8447088c5ff4521884a1112206c3070d0d06760c6819d00e506c61f684b0807f103c20681b1007d147e1a086a28a3b1e14647451b85ae24fa285c20d1189141e3548a3e8a0b19ec36e42518c1a094222dc3ed0dc1101e1f986db05221a221eec0df06820fa21c0c40f03b2109411183d5080e11041c083dc87ab06740c6845a85e710cc1ea4151844636dc0ec815081d3038c17981c5090605f463089f1134a00cc589828101d2015411a896709761b346a388d281d300cc14080e90b0a234c3af80b10eee0b12179c133162503fe17980ff11b914063618201105110a61f3843319090136214804c89ff0fc420f412f861a1a8a064c0c9025d012e064804a89f7032450544f981921ba227ac0c91e1913ce0648a2689e303243a940bf819202fa274c0c90e4d0616064818489cf032453b44e581921ed226ec0c90e3d017e064805e89b703243df44d981921bf2269c0c90f1d134660f89ce895f0fac22044ad917202f449f40c182a612b400080c1115912b606084a785a212960008894893b15f445244939122000447e448d87da10ac25844878826067400442ff85fe1112203c223084a101a116c3e70881054620782b7087e088c034893c818b10cc2238005093611bc28b80c5018e0afc0a88117033e01cc1168c1c88ef10cc20f447587d60f9c2224471882e0c52237c44701261112235c3ed1a29119e1f1846088c70f8c36240c984e6032448f89bb05a224ea128c40f0d15016e171805b0046))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c2f482d1020e184444a8859126e25140b98c61127204ac02e83bb093210a468a84030a9501761f084c70d3e0fec0e38c950f5e1ec406981bf039e136451787ff0dea01742ed881f166e1992083c30d14d9039e16f803905ca039a07ac47907820822073c4a70a49012e16f82e50096117c13085bd01cd012e78986070c1e149418680c5009636b408c8004818b0fc4062404b8c1e149418682350ac20b94168860705c6183c292830d02da185c44a88b902e624dc42c83190d52168c35185e90bfe31844a289390256131c1f0804b06ca041c16180a101ea30ac39d84290e562e5424b4107858229e2025c3e1098e05cc34f8107052e012c0ef81e10d2e0bf427c8287074e1e6439c8761141a03d227cc3e1098e02fc26c83c519290bf66be80f2820f131c408880f0f3a1c243aa83a701e60fec1fe828704fe035606a83bf09f1012e1f084c70d3e0a5c2ed81df03c2012c17d82fd020e042430d404b82e61e243c387390ec21e5405780f3074e0a1c025461b8c3213cc3b581cf1929185e13986070c1e1494308c30d05a22c1c02b81b11281183e16f8f1d000200e22e4c5c912ed06de1e081b68c0f0b442b08605807625322e6cc610265158616f803882db0f640638560829705b40a540e781ce052a14cc29902950d861b0814a881b10340a541ff83fe052a2a5c54b0295093e2e6814a8467093c0a5415b82b6052a08cc11902950806100814a817702ec0a540e584660392301cad7029517f6557814a8bf72e8c0a545f9993a052a2fbc2330da917d61198cba8be72aa40a542498492052a2f3caa302950a36146814a8bc730540a54307860e052a280cc0d02950e261c4814a893b2b640a5448995a2052a027c04f02950916122814a851f0a3c0a543638c86052a1adc35b029501661198058854708cc151422f846608ba126c24d02950d7632a814a86af18fc0a543558c9e052a1a8c64d0295091e123814a869f0d3c0a5429b86aa052a12dc23306c5089e21584468413122402987cc837b089c0a5416d86a21402073c35703fe1b0c21a816c80f31494491405f80be3432033c8ad05ae22b403385e3111e226401d88b105a2042c03c82350046096c00883a11126228c4528d1d09760f7c44b855f006e22a410486ce80cf22b403382d71131019e456806705a2224a033ca8f115200ec45885e3111e22b46148067071a385c37086590cd6039c63086ff113a1afc315864b0422107c1f0849c81cf00ec45881bd111a228c00e837b18e21e04073889c80cf2a3c45485e318520abc44785ed007622c41cd88ad04c2225c69e86cf0c561e0436086bf1436171414d835d0a86019c2aa8163114631c475f429b807622c414d86df0cd61bfc45183c10bce227463888a48bcf0c44130835706b6224c44682a51c8517961ab814a8bc70b6c45645e1887e111a2b1c44708de0142003c48508fa11ec0038cc88a9b153c4524505943a05da1eac40f03b20f521c5c8b100762a9c44c426184c222c401d8899154e22b2130c2610716119c5a884031a290e2e56488a90d7e192c31e841f07e20e8431582610716111445680df0a3e0c3444e88a5114617ac21ccb9d080f014c3fe438b8c9618f420f83f10a09098613086bf0c9618f433c841f07e21b72130c3bd08ce228c23588a50bc2227425f88ad0bfe182c0118d151152223c13083e10abe0f044d842a788ce1afa0f9c23d074207cc20383f1071610e4153429b86460a6c1ca864d0ac6105c2a9854d081a228c04681ff0bc6119c56445e38646105c3458383071a225c2f181f514aa0b4a2f1c8a91132224c4478c290d9e1e0450d8579113a178630488ac8ac722b42b188a90c9a0c8c14d838311320e3444b87a71552020435f82db06b6223c614888d0d9e1e0c3c087d5143617843048023113a015c5bd88a30dfe372c0b184d51d4d17862d0868b06fe17b4239866b0b8a227437f83c11145158e1c6889707060c8c56485cd1d4a223445685ff05b605f4548888f1146158c22845df9486052a2ecc3ed0dc5175613c82810b9f1a2c2e5c6490295158e04086a303ea0bbc1638d1d04ae369445285a9086a2b22295c40f0a550ce6040892c85330a6419c83b288b30fdc2888008868f0d1c0a5440193e200ec4bb43f7881e11621d5c6a50c6a1aea1b5c43507c638fa1b0c339032e10ec08a8563027509ae1f88360847308e404685a118e22c1c1b5827d0dbe1b74200823b07ee10b434483ab060e09ac17780e51c660e5a2e4c001115113ae1f7857709d617064528001138d16f600085248b6300ec4be85af85ae252a2d4c2a5063a390a2d1c00b111d04ae09588d88acb15941f189ac8acb27041e888c281071594603407d810601f2295c18b0011039e50d857881032454017893100760b5c48c40538d3e0f843ec8a2f01ce39aa017c52b14da3c7c017892900a602043768918805f3c7c01788928a573c8c04089190002248c01786ed0619136601985ef037e073c05f804b03c214aa025c0d30df2035426c827f0095014e4498053061a16c2029c89300a6235c00582e91231014e44985af00a510de14c814a80a7168c01985f107de248c351823500ae153c49284c707c21a7c48a82d712320f2c0a584370a9a16e464583e707d611d42d483f30dbe196433885db00e6203c0298755172a11222dcc3f10866) (ReplayFast.packedGroup 6 0xa4001802103ea02dc17780e700ea0c8c20b838d1b5a0e541b2802f00721a8418683410b82032c2f780eb01ea20443c280930d9e0c1c2e7811881eb032c01b80f5023234f4078862b0cb20dfa07ac0cb006e03d432c80f081eb1b741bf83f10a6103ae01080e7000600e405b830d019617bc1a085c10d4200a401781f505de01d41c68dad054a0c4c1918365006e169c049881101e219641bf862b0c8e34cc08c40938502071415283130f3a1e143b383a71d6a2d6410580eb012503c62f78b9881cf00840fa8023046a0f7403d40cb913a00044cb40c58bde00dc1f08c8f0f0a3b9434b8d7680eb000c05b802900421b8436f867107e6116c0fa82ef01c206d4164406b80ea01aa05bc021005200bc16e8399046a00d405b80cb1856116c36f86e10ce20fc41f9818b00e6105c062844081970e64064ca6d1e3102de0108399046a00d42f7805714da0b74014802f000600e407380c908d625140e6894101960c94078869503520c5c0cc84170882146409a894b077a0f4405b40f18bde2914699877b0c5618d4029894b0aa624fa065c021005200bc001803905ba0e645368235006a015c07380c9128a073468a846b0bde152c20b8403062e36b41898ae10195039e07e83f10dba19c40c58447001210cc20b83171b5a2514065c5ef0d9e1dec49f80531281032606483eb083d032601a8399046a29b416e8021005200bc0018039019206440c5832d04ee0e3c3438e95035218ac69989448193110400483ed128a03162f781cd1282321421483e5016f24fc25681b6806b0b7449c4021800600e4005802111c20bb444e4021816e000c01c800b006a0314176839911ce1a8c0108c2b0dbe1b84065867107e2062c1168cce8043032406580210dba0024338818a80430fc436d8ccf07ce0084220832d0d0d032e33f83eb0dba0fc466740c98b761f7a062c8a3111e0c3465540b7800600e40058235073207cc4474035800600e40058057006a1534176854f11d100d624180030072002c014802f006a02dc44780c185b6056a05bc2ed073229b447640938d460e6413088ae806b17ac049800b03aa17ac1e084bf07c203d4029843908621ebc599803507f101361f081cd006e0a5c297812902fe2044405880f050e09fc319862d00561e143ff87570566171434b883107ea15a4251402996ca00a4172804b05c6000c168815b000600e42d1810b061a29b44a283cb00662252014cf1305ca000c01c8261000214941868553018a3bb200fc0df160d000e014804d05420c5418286e105ae0fcc001829d003e2362026c0a9005231c40148dfb0182007e630851b05be00bc16b860907361b2c4a0804d003e252c2fe80b7038a05ac00781a90b0d030630480df0ae609ac2ae40b78d460d4c19e80df117216a46d6404d87360c44018800f12960cc42fe40298e5a013416b8d1905d60b5c1f780b707d202a40fa81370736250444a8cb50a3600a405888b9001e384c1a982890622252c0d486351a6500a61f081cd0be2131c0198c95078a05fc0f081df126e00a418882bb17361e0c39e875501e201f405f4029839a00cc0bf81e1098e216449b85f10736003c060814b129600c401482bb02ce05c43c0805f194d03061f081cd0be2131c0198c95077e05fc0f0803702d60dd419881a90ef634cc5cd84650c5e059c0b884e6816f0ba416b82eb1c8e146c46c8cb5112902a61748e388127101c2bc404d85be00ba020c41d02c5007e0a982d702a60ba40208945129a054c026851b05d63184723889512722504267801e809b00c42ac88d9039a32d45ae89390f061f546cb8c71128100c61888335001d007e46c81cd10b224dc0a982eb18c2042c44a893904d204ac1f0817f192a077c0f083bf078a00c432c801f1b5a06a418f8d33034e18d4709800e80630f8401b85db0422202c407862d0ffe1d543ab8031019101060a98a6d05ae0ba42ff82eb097623644a688951a3a013428d8c6109aa24e409589410bde0f84054841d1bf6010415080b70cb203042e5868b08ba024c04583fd0bc61ee411987091b36384a060c94107c217bc19981c5034e22e4144851d024d02de0a9801f0d0a1b7c6d685cb07520c7c0e281a7001d02a60b182d718c224e44a083e105d223642f782eb112a04ac2ff803707ae32143238f170ba606e42ca81d10cb203442ed8289102222e43848d9a809b0b5c17588950172149c25d82e904ae01345598dad03520c7c5938bc50e6e11e44a08c71097204ac644404d85ae0bac44a80b90a4e216417488d9126e12ec2ff855f018231c44a08d2b0fae1f443c287090e9e1fcc51d8c5d01a20a2445c833502ea02a41628aad016e166438c804c8183120c227857d0b020c142d98c850c8e0a4c345867108da01ca055c47d0156122a025c2df01ce149402580c105ca032a0adc935094a24fa025c2df009504662e489ca8097012c0738524809700e408c80010bca012c17288ae81cf039c2b0404b8dda012a073c0e70076012c65880e7007617940ad40e784e6039c0df81ff049e127413a41bf85a22c4402541198c060012073c2bf05a2039a04dc1ff01361b0a073c04b01ce1a8c02582531621039e24a86c31621012e02580e7061a0afc08c8241044a29e20b6c3e7083d0466025829b05a222e430380e705c60b9416f804b057e00e42d186cb061a)) (q (ReplayFast.packedGroup 6 0x34f460d83250bf60342014c01907c21be4014882101321ff4517804280570f1464a802b11b100a600c83e109861be40148821179e1f743a8804384ca176a01ec1df11b100a627d84f318f6109a008c011127d00765b3823480230b74005c00300720084014803d00b60b4400180390052008458d82db000600e401785a3001636b4014802100221bb4001803905b6042c14081c5002e268c01985ef01e9004616d8003007200bc2d1810b001600a400b8021002229b42ff85cb0976135437689a313ba00cc00e8def0e6a1cec517872b1a7d00760108a6d09aa01042ff85cb0176120c05080b111a2239424f83d7013a16d418380730ba208c4345808b04990046010800300720b6c01785a30016005c0858057005200442af8d610dba19640214011805200bc01080030072060416d85a3001636b415280370216359400b86cb00ce015400e89a3110a263c4f789dd023e004426780330bde34cc02e877b050e09fc30a83bf0fb212aa033c4d511b5015601780438dda268c4ee811f0bde0f8428e4011934601544f7400b890600a400b8021000600e402d82db071a385c0088c2b0dc219642af804300ce0b44005834700d5002e005802f030217d45fb86ed1346133c019820d018a2e6c472886880cf016c16d8a6d09aa0e3400886e11c2e19c42da81c31aae2b9a02dc0290042000c5888038808700a40108003163600e2014c067000600e401480d11c5e010c0be801700da107402d8343005e0c442fd802103020e940858bf7001601c41c6806b0dc101c645c820d127101b601480d11c5e010c1cf802901a238bc02180210cd6058c70b8e4680b700a40688e2f1e56010e0018043023200e400b80cb005203442fd802100b60b440ad405b805e01fc0e9805b0016019e033889480b707d41778067030200042854043800600e400b80cb005203442fd80210d9629b41b68a67089e00bc188834909422a3c04f8181000207142854029802e008400180390d960bdc02182db00ce000402d80cb0052239c29284cf0066015c0368a6d0bfe2b245338645089e0dfc1a2866b00e226a433185a680e336941638c2e80db000403c8119039a01b46a387ba80b7010c03882d100b501c600b82db0216015c0be84d5096e3a1c14582c70aa207ba02dc04305b6000c01c80670b4600bc01080410d1e000c01c810b02fa005c18982a50c560d442cf85ef006603f2021c2f7002e00840018039012605f4723804107d2010c017805b011a008c11e823b021606bc0f4839680b70c4c3658939112a251441481810016073403685f9041a22e2021c0931c8e05f400b8021000600e4171804b00b6115c2d18281117205ec49c8895128a24dc4a085ef099e00cc0e48c7d1ae606ac297876506ce077c39e8085015e02fa014c0170042008c11a85a10742113c31e864b1d05005e0018c61002e11cc2348b0900520c8c0ad402998561b7c370841f0ce215fc039401d8042000c3768038802f318402180170c123184010800300722d4435185a5097613dc039823b04ae007402585fb06a217cc244802f1b5a1a2c35f8311048e0d6c2d182ef0646019c61781810002107c4508acd050a02c42058119004a0ac200ec0170c12169403986a309ee000c5a88c61003a1a2c06082a2803b000c325841f0afe1b841ca815a802f182463080210006018c58384f709be0104014801d023201c404880b70c56192c20f80170456095c20583bb0292025c0d08e4d0a8e0d240178dad03a614142e34017800600e40108b0709be010427b8071016e192c20f860900c60244630801d023200a40328279053e19f42d186df0dba0d9421685150d860c4400b81fd045e08e441982d100ce36b4017818114e61b3a00bc257002e102a05bc60900e200740148b0718c2097412b815e81230c1c1a8868a80e33184021cb0709ee000c01c803d004100760148021160e137c02084f700c6182463080030072010c12e835f0d16095c183840b07a6107c00e852505a2000458d86bf06da01c200ec00300720084177803d0d82007435f85430ae900f601e8b1a80872c1c0018039004213dc3228b1b18c2000c01c8021007b00045f44029960e000c01c84df09d6008402084f7097618246308025007a023c11586890d1618ac04886470b96191420f80290baa010c177852500022c6a021c69f05a200bc2fa81c5008636b45b1877b0f021c0c3ec87050f32080c10585d7016e157c37083650b220e9a05bcad517d1010e1c685f70dc2096c28a80428123137c27b806318c2008400180390232024422686db0a2a00a404982d1005e34f406882ad061d024e001815a8123318400180390052056c168802f1a7a2f6406840758c5634f46d6402980c60194048803d0b45008600f8003007200a4017802103ea02dc17780e700ae01d41c68323072636b420b8313054a024c53680eb023222a44ce81b10066275c2638127177e232a093c3d90a92110207ec1c5050203d6631820a81d700a4001802103ea02dc17780e700ea0e346d6802f00721b2c69e80eb00da098431a88ae81d7000c01c8029005e008405b80e700ea07d417782c7072a0e346d68323082e024c0758d3d0c56152c20686db0b7211d420f40eb8d9e1e0450d877b145e34f431581cd00ae00dc36580cb0af2228c036840d0cb21b6c07884b28127) (ReplayFast.packedGroup 6 0x28c07740058f3a1dd41d38283048608fc1b4836709ba012410d84e48007000c00280390076002c60088f48017000c00280390076003c469801f001622c40c0801901020c9c01389a5041a073400a40278016001400185cd007100660018606802b0b34200400f803e001401c8003007603346584005803e000c16b8005023a0e6c4a6800f06a61b9c2d84005800a0054630800500160b5c05482df0102007c0018895129a24e437380190296252a00ac2d71171001616b801f000600141cd894d001e22e41a9811a80230e6c0d48bf9001d001616b801f0006004400582d7112a0b7c040800b1bc6146c00f8029000a36b42d4802a800b00a400f81750a36132c00582df023a02046f1852901520ba417b85fb067a1b0c0378bf706620b142218b6f034e226c3c184510e6e005401387070faa140c0778121077200140a2810f034a1bda015c01f02ea132c29480a905be020417482d71b5a06a418e8ce504962ee4593877b0f061a4c013802d0e6e1c1c07781211a5205e42fe878717ee086417d81ad04c613d2014c01f02ea146c26582df0102002c6f185290152000c2ff85e70c8a299c0e28331058a01bc1d78b6f034e1e0c6d686850e6e00b45ea87070b5203bc12a84f50241007e00f802b0bfe04bc014804b010200d416b802b0bfe347428f803f129610dc2e586850d1600bc001851b017216cc536807708320a646d6845508f22502015c03505ae010c46c802f0052012c040803505ae00ac28d86e51d3600d2015c03505ae010c076802b04d22512015c03505ae010c46c803505ae24e4005803505ae010c07680290bfa035c4a5804b010200dc0178033128a0734018804107b222e405882bb10b224dc4a084290ef61e0c50f817f098e0f8430987d90e7a18cc0f081df005613c401e4031873600c2020c029009602040e6830d15c100f62548cef017d00d6014804b0102010c017800b000600e401d8133007a23d44f8830d01da31842f681cd00ae2694019855b065200d44ef84c707c2351c64a859311a500d625b8ae1019e0f64469817301622172014c00b000600d402080290072100401d81330ab631844d240298086015402d8609005231c4030405b85ae24e402e805b05be020416b8035005e002c4a2894101ae32d428d405d808638e202dc04305ae236416b804300aa01044a5803505be02045fb893905be020416b802f0bde00cc4a284c707c232d464a851b07760c341de849680ab0b5c00182350682253402082df010203b413e802f05ae00d4021806912c601544a5831106621b0c21a856480ab03b428d82df010200bc021803517ee2d743c187d50ef602e416b804108f234ac28c894b03ee15ea020c04100aa0204017803501da000c00581330072146c16b827d128a008449c40558016000c16f823501d200e2020c0430006010430380808087002c001860b05d200e40978132808300d4017800b0006010416b8039080200ec09988f518c2269401983ca808300d41998037055e00bc005800305de015430480430a36035c46c89390082016c4a2894d0ffa1f7431a8d33145e25040788697098e0f8436884a280b7286c02040558a3e002c15782ef005e00d40308029008604bc28d404397ee0ccc5ae878114360104470857911d9010675b8944806b00f401c82d71a3a00fc16f894b01020ccc01a403f8bfe00f401c8a670c8a2b241d7868b083629b201ac03d00720ba416b803511b100f60058003020e04ca01ac5ff0a3e01840fa802905ae00d449c40298016000c014403585ae0e6c0e280370bfe147c01785ef0066250442c84c707c2041c28d8b5d017232a45f387830f0205043aa87d50e0a01f40a6820703c20612017c00b00060e2a014c0df007d008631a83c10172074c0108d530d2e2f0c708402183a618d472287d28033071400c401d82ee36b200cc1750662083200bc0250111004608d894c8017000c175803905ba1812001c00b00060b9401740038052000c1ff800a8007000c01c802100460b3400c8017005200741348011001607340208035078215e440387850d9e0acc1bd80d10d2e30ec1a482dd117100d600580170069008e1888054803b002c00e80228043000c01c8021001600f4014801709420fa4011801100420b3400c800300721bb425e89a30b1a23ca011c00b00460bb403d403d8dda00f2020c0110016005c01084c9006900f64ee84e3074500a6176800a80333c6400540118022002c27780c900160b7400b89390022002c2778235002e015c53682dd0032250407b8a788033004400582dd05da236400584ef046a006414b880b0ffe20443c282e5005e1a8c2f482dd000600e40e6852f02fe1b3c2e28281002a03441da85fb00b601344a540198042128402084c300160b9401784ef046a0b7400c802900b600f4315862d129620a435f403d839a0f8404c8d3304221ff434b86590fb2163c36e402980160b7417688d88033002c17684ef0042128402082e5005e29b400b8003007200640e68bf700521bb4479402986a23a1c1db8cce8033002c17682dd11b21b2c010800b09de08d435185e905ca00bc01b82ed05ba00f449b84c307c200ac01484810552006400181e10086016c159877b0f061f643aa8453084e3b0a02dc00b05ca00bc16e800300720c4460d8055864a17ca021c0391a66))) (q (q (ReplayFast.packedGroup 6 0x2f844f6409d931a220428c8b810242048c30982d88133011c1384097816605d409140938846103c0cd84588123000c4e7404d85e60adc2d9804d083d023e1f680268117000c4f6408581620b12040cc0916f615da03fc1c904320aac67081ad03f608fa03ec97b00660ec463e407b804e15144da406380c6009c20b840d0d1607ac0464079814e27e203ac13f001d01c6212843f001101b623f833880cb000c4d085f113d901862a1800e80a71504007404d87ce2d4a018c333014a0aec05a81c0803b000c02e8027003a0084018846b08560fb471f83eb001211140c584430ce21a1c19685d8806309cc001805d004e252416981f5003a02b471f83eb13b6008400389f912f60ca42df8881131a17b401889a103d601340ee80530cb2385c03a868280a70f84108862b0c6a1a2c2d3830706460364164403180c2007400180ad1c7e0fac010805d004e108c0188671031614ac25783f3087a3b6a018c00300ba009c4a482d3039a00740568e3f07d6276c4bd800713f2385c6d68d3d1d7218ac31a84790d0e273c14783e700c90086157800312f60174013815503ea0bd200ec00300ba009c4bd83f1003a00844568001139e10cc15b818e8043000c02e802707e2108c2b885b712910076001805d004e0fc400989cf086600741e68562803b000c00389f900ba009c2a289a10026273c02b81b1003a276c21983f112f60ca44568155098e00cc0e68b9b1292059424985b6803b276c1f0805d004e10cc2f5897b0142007425d83cd115a055401981cd1b4e325200ec4330935004e00189a10782120c009877b0f5e008405084d1017a003c0c8843b00a6276c25f801d0896117420b803100ba009c2a285eb1c0d00c60188dad022a0cec1bc4031855e16fc001800713f200c40e8401d88760fc428a8027027201741a7833b0039014e21f822680431f343bd800313420f0400389f91476206c6d689db00a622b40108001099a25ec24883610a66003a029c43f000610ac25a80db1291004e00189a1002622b4029802700d7014402e40538006268400988ad0a8a015c2f5848d00a6276a018cb2905ce23c2009c003196a1672003c003000e10d4564806b0b5a2a0c036803104c227b419c89cf03a601e46d6831b19ca1e0450d8013134215e471640138026009c018826100da000c4e78007086a01ac54183390b5a01e46d6831b19ca1dec207813d08f201c44ed4079800e10d40fb806a80ef000c345868703d6087a038c43f0a4101be6398ad48063001c21a806b15ee00c42158007086a01ac1fb8a83000601b42d68ac900dd00c60018007086a2b2403585ad150601b40cd83f70062111c20a8441082e1454038806f801e27b419c89db134201bc4e7407186a6016409d406f817a00fc52b881a80db01ac0038435159201b41fb83cd1d0d01b6035800708be0cf457c800f0aa618ac21a8a830b5a000c564826113da0ce46d681d3016208a43c08a1b00da268415b86d70b1501b605881d304521e0450d816904e501ae001801300ba009a032c3eb05fe12ba003c013004e001c01d8cf3015a0a9a003c003000e17a459f8065053a01ac34589a107d638fc1ce85eb1a1501960018b3f000e17a447880651a3a27b42f889a1081e01b43458e3f075e118a032c5e90026000c2f68ecd13da103c1364007800e01bc032800e80df0f441a9830280cb001c31e85530006273c032806f11e201ac4d084cd05ce0982037c0031a1618f450383390aa6000c4e780bd0026009c0e681bb1b5a08a43bd8781143604f424285c480cb001c31e8065078501b620781d9041d01ae14e825080cb001c31e8a0706720c740288261054a154c00189cf017a22044c686130d7e080428c85b313da074c15c8ccb0ef61e0c3c089a10faa286c2078ec90a1e17140558d2b078e276c27d8381043206b429d81df11e101460018aca800f000c59f8e3f07c6118c7128ac90b5a0c4419e834d001e27b46d6833903a60a94003819b07ee12bc4d083cd02ba273a003c00307c62b244f68463069a0ce419e8dad054a16b40e98e25001e0c442108881131a004c013826101620ae43bd87830f021e1c39e87d5143601442a989cf000e3b24287832109ca0dc41b9894909ba33bc169400787c616b40018ac913da074c15282b90f02286c028877b084222044c68013004e001c09e40518c5e170a009c01300ca192c27f806b00a20af423886e080d70194325801308c1019600982a680a3019429c805080cb192c028c0510026107c1f884350ac50146009805107e2104402883cf0d7d0146028841b0dba19ec35f40518dc2054c028801300ca0004130819908ce112a032c0130006019434789ce80cb014403280130006192c1a8841f0b06152403589cf08be0c045d4406b939e117c15b81e30ae90146009846700a2112a009c66b0dba18f42a9866b08d6000c1f9806b16a21a1c29e829100e6023c00983cf00d201842d981eb15b61022035c63d08061afa033c0b9098211e415a8bc480bb00ec4bd405b818e003a02ac2d105be03fc46e85a3004d010e00188f0808308f4013403f817a0dd201ec56f001d00e6061800e806b0d3c0074031886a1782017cb0d001d00b61ec800e80570adc1ea856a8053065c0074027800627ea00fcdad039a0e4200cc5ab061100560ce8298801f000c467400b81a6) (ReplayFast.packedGroup 6 0x13e00e804d959622b2018c01d0052018c026802d0062044c02d807506de0adc220841307b60162018c04d005a018c00e80290736022c19c81d3000623c44c6888113f218d44a482d5115a15b44d0806500661bbc424875900621e043828a1b040e161475b8ce104b20792026c01d031e018c00e808b0672074c00188f113f2273c4a48333014e22b42688cb516ba26843c18781009e1f5450d89db1a563adc28c81d9009a0c1407f40a785aa007203dc08b134201941e0815e80ef16bc4fc4063803a00d40148003129203641d981490519013e047804e80ab000c178404f884a03c2010c04b017e22b200ec153004207d400e804f015a0ce402a859c809f22b416d8894803b0084045801d05c1013609a80fd01950086021815302820134010818505a204c2026c07702a60cbc099808b028202940b9804f0502000c026894904e617b475b87fd100e28bc3ce83a706ca041c32c807a809f01dc0a98141014a05cc0578133011600840258949009a276c03180a70cb2034c02785ed13420344061827f050e204440787090eaa0352027c2b7081e013c05d40d58066131c1f0815d01e603541fe40a7814e041a068c04b009a276c052817301c20d9407580ed074e01cc3ca8417145e029c32c80d301a2030c4d082b7017711d423b8444814f03b40758073082e02ec053802681c3012c02689db014a05cc083865901a601ec40887090ece03844d0810b009f029c0b6804e81c300cc2638213021901ee13789db018617744d081dd056e103c16480e11c0603f400440638282054c010804b00f602340b1810701d603b4183806300e504ee30c86648043008419c41398776057a099c091028205f2098c00713f103de0e6837a810f0f7c76d404f8ada103c0ab813b014e021c05d80d3083e18941aa8448809b023c027842f08ea013420f843302b2111c237813a809b034c02640bb828a056a03ec0f7012501de021814102a604c405480770282000c0be80a5012200b403e856d026a04cc03980bb129101f6001808b00ca01f44d040bb81ae024a03bc141011605f4048801d005a0ce402d8139093602ec15b8419026a04cc1108076826304c41308167015a0ce20b3c1190d85056e2ef841e828305040c383388283007404540f581ea0502072c16701c9052607e8176825f07ac03440f1890e03c4085410f854204ba060c10f0052162205dc05b018200b424f82b7017504be1bc810f00e503fe0468689082e0392077c12700e501de039830700ed002e00584fa81cb03c402040cf81b2041a060c05b02b502ee67d8074812703b40834071833a03bc07f4067811e12c2026c08f004d004e22180030396000c038805d009a019c0c789ed00260ce2038c12f0a22001c00189f90c5625240bb802712f605fc0858339019e02ec6d640678006001c4fc862b0a32172c29b8511086604bc4e78067031e0ce2033c337017a03246d680670e0620f435d86a501be042a033c2c50b390136003800313f218ac28c840f031e0ce406085cb0a6e180402683330a22144c04989cf09a2029406480671b5a276c2128071090e06340ce82f9060a301434440c1800e000c4fc818f0672103c31585190182144c219812f01ca024c4e784d1066a029406480671b5a276c2d5842500e22d6c0c6819d075a0bc40eb81488183000c4f6800713f2063c19c840f088618ac28c80c11c7e074c199861f144205e42f488f10d1217b418280c507aa276c02880a500ce273c01682b700da002438180fd107a0eaa009c0030866004c4e740ff880a03fc0ce417f82fe063e001818b859625220c4c007015105fe0bf8187859e0616001894882ff187c221841f086614940bec003014a00044bd40f181e203bc03941798c1a103c53f40ff81ae03fa0bbc0d90215058600189db098202920acc16102b105ae29f81ed16bd05a628c8529022a1b120b3c1d90345013e217808f0969003e027800e82c707642b3415f839a2cac6de415d87c2131c1fd405380a6126a0adc02d09350556067810682a300e401684988297077c13841498522076a0a2c3570819050606b8106823b04742ba413f823a114209dc11d033d045e08e8116801f04ec00741398536003a09bc35b001d04d60c4800e82670654007413187a2003a097c43b001d04b60c3800e809f013c007412b825a003a094c131001d049e0c9800e824b1554007411f8692003a08dc33b001d04661ac800e822b0d4c00741138696003a088c557001d043e088800e804f1b74013410b8dc2009a083c6df004d03fe371802681fb0fcc01340f78ce6009a07ac38f004d03c61c3802681df0e1401340ed8726009a075c395004d03a62be802681cf160401340df86fa009a06cc383004d035e338802681a719ac013408d811a009a068c6db004d033e1c68026819b360c0d9401b803613a2065c00309f9032618f8506818f0ccc08940978a52025a062c1510701030e34f80f08183000c4da405585c6015205fc04b1dc102ee01185190866141c05e8090816f000c4d040b58a6a07e2057c003110102b6071802187360082054c00313f1029e1f88026814b000c45640a38006263204fc00f0d820d8c1ae868c8047008c193800f064a0e6c6888249102d02660908099024502761528003024a0c4400388ad016205d4042877b0f062a84383809d1592)) (q (ReplayFast.packedGroup 6 0x2a7c28c85230a6a273c01580b700ca00cc6708d49040e161426d827b1d550036000803b00a2054a005c001011600ec0a98eb7100e1e14042804c800f000c00380a90672001404581d3000200ec0a989cf001609cc19e8dad0b3a014404e40078152000c19c80050662022c0e980af0146000401d8153000e09cc2ce85ed007e1e0c3c087070faa286c77c87791a9218dc02880a50996025c63f8021046e1a5c39040058006003419c80050666022c31a8031000200ec0a989cf001200a4016856d016e019400880a50066006400d82a501ba36b440383770ece015c13c858480370ccc0128a4a803307d4178401181160f3416a8151002204e2006c003067200140188019000200ec0a98185001200a424183330d4a022c31a81d3001a1dec3c187810e061f543b98a1b107a1aec28c801b1b5a0ddc08d8057018209e4011401b8fb2000401d81530906022c01b80a3054a01fc03d83ef07ee031405284d113b605840658aab08f2157c1e480cc8033000401d8153067200c4002818509060ccc0458eb7100e1e14006c1d305760b54268400b9e56273a002c005015100263738000800b000401d800b02a50006000818f0672001400e80b100720cd4004852d02ea022c000801b0062073415d87830e0e04840818825016e061406c8019015e028c0048039066a022c0e682bb0f061c1c556852d02421c0c41e878114361dec00d80010d52032405a862d008200bc2e2800d0085006600c8dac808728bc01b82a5021209c427281df035a087440f813b0bb90076018800303ea006c0008035000a038c17880d9086e0ecc0968127003a01ca002c0050149010600d8001011601942f6802e807302a400d85fd000100be046843701c9009e3d584da804b050c3c04023842a0c2a00dc2730002063c00d40218a5202cc055859a80370004004808b067200c42f680210036000c4fc852d018d006e00189f90c6a0ccc69982a51b5a046c00d80f5021d00860188339000a0004004808b0042000c19885ed03a600dc456808502ea02c43bd87830f0228bc3838a1b1a922c743158637030a036406786590bba077c0118dad067a1c4479581031056273a011c8ad010a1e0c38380b102ea22044c68331013a02640b489ce80430004005c1150015006e06f811b01ea0ecc085815701dd002e36080210d8500160288001809e010c00d805b0012022c0a980ad0002060419c8091014602bc01280031e560d0c4a4800b000a079c35f8eed01d2042c28b80eb022d001604585ed1e560d0c6d6802f06560724140800900461afc3158eed0a060afc002816a80472e0401380d301d6041a005c153030202b40008091067200940178f2b068636b44a4832b03920a0405780a300820d940d583a7016e1e5c3cc8023052a1dbc39c862b1dda276c121823f0a061314023804904360864005402f8bca026a013cb81085a034c013401b814a061c00d4005800a201a012c11902ce1b04010c0611dd9006e0a9801b00b60084004808b0672009404880af014a000c795811d005e1afc5c080d302aa2522017c2f7011607243158eed005e13b4508858b01420eec5e180fa805f3bb4315808b006e0cac004817b03920a0474380650976135c6f489db0f321dc41d38d7105060d9412f80411df234cc26987fd0d2e1f640414025865605ec14080f7017a14a43c187030e0e1e644158123074e028c0578047008a01241b28041028e03dc3c08a1b0e0a1dec517803703920a042f68267040a35240a584d28043054c045801b0392016c19c80a50042120c0928039005e1afc6d686cf0f02286c776816b00a62a2c032402180420ce2011c08d03b2024c04a82a30d090086048805b011600240a9801b014a008c01b81c90502008435f86c30c56047c6d682a50d9e34f43bd87810e061f643b98799047e085c0c282dd00f63bb404683ef020e009c1b2855f01d20e9c4ed8597030605bc037402180b6022c0a9801b014a0a040308111030a3bb4360811f025604a46d686cf0f021c140018e3f00060024045807d01a6041c01380eb085a01cc06d80950bd20224012810109c204ba00dc01b00b602441a88dcb0d7e1544001848e803700840a9805b0012022c19c803700460734031817b01ee02f43bd87830f021c0c51787070faa286c3cc882b16f630240528081030a02dc0bd848305ba276c2fd835101b636b435f810500ce17b42e283bb003611a409f85110969006e00d81070216196406b80e7010e176a00dc36501d60e9c20682870cb2006a033c08d00d207641118e151c7d018e02d8137013d016e004800300f100260038008801f053c00740578052046c1d940098012013e0fa80318006167200ec0d7019d0026001894900120b2c00e4009803a000c01889f90012013c4a480d9011618d4478833900da1e0450d805a8013000c4fc88f1001200c400e804f12920364165833916520cd405882bb0ef628bc031862b086e010402b82b7081e1a1c06b80d3033a11041f384331c7d015e47889a103d6015c34280670cb2030c4ed406391e200744a482cb16520ce419a80b105761e0450d80d90116016e64b8040809f000c02740598242040c18540098062000c4fc89cf0012062c00e400991e20074045833916520cd405e804f196a0aec4d08783081e1f540a689db011e109422280710011) (q (ReplayFast.packedGroup 4 0xe241bb81f1033a0ecc280824506d61b12004c08b000200ec0a98dad006206242998009067202f400f80c9014a1dec3c187810c5618b43198cb50faa286c0a6818505ae002e05b80010076054c05780a30116073400289db086e031420785ed0d0e1de409e865908f6009a003c001000e014400d800b000a006c0c282cb067200646d68011066a00c4052808b039a02c415d878114361c143c187070ef628bc0578037056e0e6c21b840f003a1464219801318061a1c2f481d90cb2176c2ee85c507be07841dd84090042005a00ec40f039a00dc15b81f5005615b42f68c970b8a18ac1dd86870932196407c86ad0bb5006e002801b0672012c0c5401b800a007401680350052006c21b83b306ee0cfc20b800f089500760458031039a0194008839b000a0cd405780a5016e02c401982bb0f061e043838705143602241038259003600646d680210116073400e40219a52017c0b8850c80370abc00d401d8d72170a00dc03103ea0152008c0050006004200cc5ab06ee0e2400a401193f2142422f400d800627e4000803b02a600142fe4009831e0022005c029005a15b2004c001000f000c02e4005800200ec0a9818f0006000400386a5011618d419c80050662074c051803b02a616740058009001a029403687810e061c1450d883d0d76) (ReplayFast.packedGroup 3 0x2cd001a00043738003000e0242001c0010076054c00182eb000601ac00040038006000401d8153001200a4002894900160ddc14c400b929216744568011011636b40078013067202e451d80c9196a1dec3c187810c5618b431987d5143634ac005400f9292167445680010076054c0048029000a00d4045851900260ce465a89a1086e103c1d9844b001e0cfa008c005000200ec0a98009006a00f403b40098006004429980010076054c00280090b5622b42ce894901660ddc009833916520cd415d801505321e0c0de81650e0e0162009c00100760b2c0a94011800200ec0a980050012000c2d589f91292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h58 h60 h64 h66 h73 h92 h113 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1849,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z341 7),(R Z3933 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,(R u57 Z2080 57),(R u120 Z2897 120)⟩,⟨⟨Z594,Z4006,Z594,Z594⟩,Z1476,Z2275,Z3328⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,Z1585,Z2427,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3821,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,Z1905,(R u113 (R u101 Z2732 101) 113)⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,(R u120 Z1228 120),Z2170,(R u92 Z3098 92)⟩,⟨⟨Z675,Z4024,Z675,Z675⟩,Z1508,Z2336,Z3385⟩,⟨⟨Z807,(R Z4111 u60 60),Z807,Z807⟩,(R u64 Z1616 64),Z2466,Z3632⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3879,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1100,(R u101 Z1938 101),Z2784⟩,⟨⟨Z478,Z3969,Z478,Z478⟩,(R u92 Z1328 92),Z2227,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z710 7),(R Z4042 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1532,Z2362,Z3443⟩,⟨⟨Z869,Z4129,Z869,Z869⟩,Z1726,(R (R Z2562 u49 49) u58 58),Z3666⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3909,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1145 7),Z2029,Z2824⟩,⟨⟨(R Z541 u73 73),Z3987,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u92 Z1434 92),Z2258,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4060,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1549,Z2383,Z3510⟩,⟨⟨Z924,Z4147,Z924,Z924⟩,Z1773,(R Z2618 u49 49),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z995 u28 28),Z1866,(R u120 Z2690 120)⟩,⟨⟨(R u71 Z363 71),Z3937,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1205 u56 56),(R Z2138 u58 58),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z609,Z4010,Z609,Z609⟩,(R (R Z1496 u89 89) u125 125),(R u37 Z2290 37),Z3339⟩,⟨⟨Z788,Z4091,Z788,Z788⟩,Z1590,Z2434,Z3593⟩⟩,⟨⟨⟨Z156,Z3830,Z156,Z156⟩,Z1054,(R u37 Z1909 37),(R u113 (R u101 Z2745 101) 113)⟩,⟨⟨Z446,Z3954,Z446,Z446⟩,(R u57 Z1245 57),Z2194,(R u57 Z3112 57)⟩,⟨⟨Z690,Z4028,Z690,Z690⟩,Z1513,Z2342,Z3397⟩,⟨⟨(R u1 Z819 1),Z4115,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u92 Z1633 92),(R Z2484 u128 128),Z3642⟩⟩,⟨⟨⟨Z267,Z3889,Z267,Z267⟩,Z1123,Z1957,(R u120 Z2792 120)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3973,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1393 u89 89) u123 123),Z2234,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u7 Z722 7),(R (R Z4047 u27 27) u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1536,Z2368,Z3452⟩,⟨⟨Z877,Z4133,Z877,Z877⟩,Z1732,(R Z2567 u58 58),Z3691⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3918,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),(R u120 Z2049 120),(R u120 Z2833 120)⟩,⟨⟨Z551,Z3991,Z551,Z551⟩,(R u92 Z1438 92),Z2262,(R u64 Z3268 64)⟩,⟨⟨Z761,Z4065,Z761,Z761⟩,Z1556,Z2395,Z3521⟩,⟨⟨Z950,Z4152,Z950,Z950⟩,(R Z1813 u97 97),Z2647,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3792,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1007 92),(R u37 (R Z1888 u5 5) 37),Z2697⟩,⟨⟨(R u71 Z368 71),Z3941,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1215 120),(R Z2143 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z628,Z4015,Z628,Z628⟩,Z1500,(R u101 Z2304 101),Z3353⟩,⟨⟨Z797,Z4101,Z797,Z797⟩,Z1595,(R u64 Z2445 64),Z3611⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,(R Z1075 u69 69),(R u37 Z1913 37),Z2762⟩,⟨⟨Z452,Z3959,Z452,Z452⟩,(R Z1309 u28 28),(R (R Z2217 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨⟨Z697,Z4033,Z697,Z697⟩,Z1517,Z2347,Z3425⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4119,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u92 Z1644 92),(R u121 (R u113 Z2516 113) 121),Z3653⟩⟩,⟨⟨⟨Z288,Z3900,Z288,Z288⟩,Z1127,(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨Z494,Z3978,Z494,Z494⟩,(R u92 Z1424 92),Z2250,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z733 71),Z4051,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1541,Z2372,Z3463⟩,⟨⟨Z881,Z4138,Z881,Z881⟩,Z1749,(R u113 Z2577 113),Z3710⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3922,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),Z2055,(R u120 Z2841 120)⟩,⟨⟨(R Z570 u28 28),(R Z3996 u60 60),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1444 92),Z2266,Z3317⟩,⟨⟨Z769,Z4070,Z769,Z769⟩,Z1568,Z2408,Z3530⟩,⟨⟨Z964,Z4157,Z964,Z964⟩,Z1822,Z2663,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3816,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1028,(R u101 Z1895 101),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z389 1),Z3945,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1223 120),(R Z2165 u105 105),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4019,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1504,Z2329,Z3375⟩,⟨⟨Z802,Z4106,Z802,Z802⟩,Z1605,Z2457,Z3616⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,Z1089,(R u101 Z1934 101),(R Z2777 u56 56)⟩,⟨⟨Z456,(R Z3963 u27 27),Z456,Z456⟩,(R Z1313 u58 58),(R (R Z2222 u105 105) u123 123),(R u64 Z3172 64)⟩,⟨⟨Z701,(R Z4038 u27 27),Z701,Z701⟩,Z1528,Z2356,Z3434⟩,⟨⟨Z864,Z4123,Z864,Z864⟩,(R u37 (R u1 Z1677 1) 37),(R u121 (R u113 Z2529 113) 121),Z3660⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z3905 u27 27),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨Z525,(R Z3982 u27 27),Z525,Z525⟩,(R u92 Z1428 92),Z2254,Z3237⟩,⟨⟨(R u71 Z742 71),Z4056,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1545,Z2376,Z3501⟩,⟨⟨(R Z911 u66 66),Z4142,(R Z911 u66 66),(R Z911 u66 66)⟩,(R (R Z1760 u66 66) u97 97),Z2614,Z3716⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3926,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1182,(R u57 Z2067 57),(R u120 Z2886 120)⟩,⟨⟨Z583,(R Z4000 u27 27),Z583,Z583⟩,Z1462,Z2271,Z3322⟩,⟨⟨Z773,Z4074,Z773,Z773⟩,Z1581,Z2415,Z3550⟩,⟨⟨Z976,(R Z4165 u60 60),Z976,Z976⟩,Z1839,(R u120 Z2680 120),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z991 u28 28),Z1852,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z343 7),(R Z3934 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1194,Z2117,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z599,Z4007,Z599,Z599⟩,Z1487,Z2276,Z3333⟩,⟨⟨Z778,Z4082,Z778,Z778⟩,Z1586,Z2430,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1044 u5 5),(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨⟨Z441,Z3951,Z441,Z441⟩,Z1229,Z2191,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z678,Z4025,Z678,Z678⟩,Z1509,Z2339,Z3386⟩,⟨⟨Z810,Z4112,Z810,Z810⟩,(R u64 Z1622 64),Z2472,Z3633⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,Z1102,(R u101 Z1939 101),Z2788⟩,⟨⟨Z479,Z3970,Z479,Z479⟩,(R (R Z1339 u89 89) u122 122),Z2228,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z713 7),(R Z4043 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1533,Z2365,Z3445⟩,⟨⟨Z873,Z4130,Z873,Z873⟩,Z1727,(R (R Z2563 u49 49) u58 58),Z3668⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3910,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R Z2034 u56 56),(R Z2829 u56 56)⟩,⟨⟨Z546,Z3988,Z546,Z546⟩,(R u92 Z1435 92),Z2259,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u71 Z751 71),(R Z4062 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1552,Z2388,Z3512⟩,⟨⟨(R Z942 u27 27),Z4148,(R Z942 u27 27),(R Z942 u27 27)⟩,Z1787,(R u113 Z2623 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z996 u28 28),Z1867,(R u120 Z2691 120)⟩,⟨⟨(R u71 Z364 71),Z3938,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1206 u56 56),(R Z2140 u58 58),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z611,Z4011,Z611,Z611⟩,(R Z1497 u125 125),(R u37 Z2291 37),Z3341⟩,⟨⟨Z791,Z4093,Z791,Z791⟩,Z1591,Z2435,Z3608⟩⟩,⟨⟨⟨Z157,Z3833,Z157,Z157⟩,Z1058,(R u37 Z1910 37),Z2753⟩,⟨⟨Z447,Z3955,Z447,Z447⟩,(R u57 Z1253 57),Z2195,(R u57 Z3116 57)⟩,⟨⟨Z691,Z4029,Z691,Z691⟩,Z1514,Z2343,Z3408⟩,⟨⟨(R u1 Z823 1),Z4116,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u92 Z1637 92),(R Z2485 u128 128),Z3645⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3896,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1124,Z1958,(R u120 Z2793 120)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3974,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u92 Z1421 92),Z2236,Z3211⟩,⟨⟨(R u7 Z723 7),(R Z4048 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1538,Z2369,Z3454⟩,⟨⟨Z878,Z4134,Z878,Z878⟩,Z1734,(R u113 Z2568 113),Z3696⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3919,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),(R u120 Z2051 120),(R u120 Z2834 120)⟩,⟨⟨Z557,Z3992,Z557,Z557⟩,(R u92 Z1439 92),Z2263,(R u64 Z3274 64)⟩,⟨⟨Z764,Z4067,Z764,Z764⟩,Z1557,Z2401,Z3524⟩,⟨⟨Z952,Z4153,Z952,Z952⟩,(R Z1814 u97 97),Z2650,Z3753⟩⟩⟩,⟨⟨⟨⟨Z88,Z3801,Z88,Z88⟩,Z1008,(R u101 Z1889 101),Z2700⟩,⟨⟨(R u71 Z369 71),Z3942,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1217 120),Z2154,(R u57 Z2924 57)⟩,⟨⟨Z629,Z4016,Z629,Z629⟩,Z1501,(R u101 Z2311 101),Z3359⟩,⟨⟨Z798,Z4103,Z798,Z798⟩,Z1597,(R u64 Z2449 64),Z3613⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,Z1076,(R u37 Z1915 37),Z2770⟩,⟨⟨Z453,Z3960,Z453,Z453⟩,(R (R Z1310 u28 28) u58 58),(R Z2218 u105 105),(R u57 Z3124 57)⟩,⟨⟨Z698,(R Z4034 u27 27),Z698,Z698⟩,Z1518,Z2348,Z3427⟩,⟨⟨(R u65 Z849 65),Z4120,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1656 u128 128),(R u121 (R u113 Z2519 113) 121),Z3654⟩⟩,⟨⟨⟨Z289,Z3902,Z289,Z289⟩,Z1128,(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨Z497,Z3979,Z497,Z497⟩,(R u92 Z1425 92),Z2251,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z736 71),Z4053,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1542,Z2373,Z3469⟩,⟨⟨Z882,Z4139,Z882,Z882⟩,Z1750,(R Z2593 u122 122),Z3712⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3923,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R u120 Z2056 120),Z2847⟩,⟨⟨(R Z571 u28 28),Z3997,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1445 92),Z2267,Z3318⟩,⟨⟨Z770,Z4071,Z770,Z770⟩,Z1569,Z2409,Z3531⟩,⟨⟨Z966,(R Z4159 u60 60),Z966,Z966⟩,Z1825,Z2675,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3817,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R u101 Z1896 101),(R u37 Z2720 37)⟩,⟨⟨(R u1 Z398 1),Z3946,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1224 120),(R (R Z2166 u105 105) u122 122),(R u57 Z3010 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4020,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1505,Z2330,Z3378⟩,⟨⟨Z803,Z4107,Z803,Z803⟩,Z1606,Z2462,Z3618⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,Z1092,(R u101 Z1935 101),(R u120 Z2780 120)⟩,⟨⟨Z457,Z3964,Z457,Z457⟩,(R (R Z1314 u28 28) u58 58),Z2223,(R Z3183 u58 58)⟩,⟨⟨Z702,(R Z4039 u27 27),Z702,Z702⟩,Z1529,Z2358,Z3436⟩,⟨⟨Z865,(R Z4126 u60 60),Z865,Z865⟩,Z1712,(R u121 (R u113 Z2532 113) 121),Z3661⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z3906 u27 27),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),Z2817⟩,⟨⟨Z529,Z3983,Z529,Z529⟩,(R u92 Z1429 92),Z2255,Z3257⟩,⟨⟨(R u71 Z745 71),Z4057,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1546,Z2377,Z3505⟩,⟨⟨(R Z914 u66 66),(R Z4144 u60 60),(R Z914 u66 66),(R Z914 u66 66)⟩,(R (R Z1761 u66 66) u97 97),(R Z2615 u49 49),Z3718⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3927,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1183,(R u57 Z2070 57),(R u120 Z2888 120)⟩,⟨⟨(R u92 Z584 92),Z4001,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1469,Z2272,Z3324⟩,⟨⟨Z774,(R Z4076 u60 60),Z774,Z774⟩,Z1582,Z2418,Z3563⟩,⟨⟨Z977,(R Z4166 u60 60),Z977,Z977⟩,Z1842,Z2681,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3782,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z992 u28 28),Z1855,Z2687⟩,⟨⟨Z360,Z3935,Z360,Z360⟩,Z1196,Z2119,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z602,Z4008,Z602,Z602⟩,(R Z1494 u89 89),(R u37 Z2278 37),Z3335⟩,⟨⟨Z782,Z4085,Z782,Z782⟩,Z1588,Z2432,Z3570⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,(R Z1046 u5 5),(R u37 Z1907 37),(R u113 (R u101 Z2738 101) 113)⟩,⟨⟨Z443,Z3952,Z443,Z443⟩,(R u57 Z1242 57),Z2192,(R u57 Z3106 57)⟩,⟨⟨Z681,Z4026,Z681,Z681⟩,Z1511,Z2340,Z3388⟩,⟨⟨Z811,Z4113,Z811,Z811⟩,(R u64 Z1626 64),Z2479,Z3635⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,Z1106,(R u101 Z1940 101),(R u120 Z2790 120)⟩,⟨⟨Z482,Z3971,Z482,Z482⟩,(R u92 Z1372 92),Z2230,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z4044 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1534,Z2366,Z3446⟩,⟨⟨Z875,Z4131,Z875,Z875⟩,Z1728,(R (R Z2565 u49 49) u58 58),Z3670⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3915,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R Z2035 u56 56),(R Z2830 u56 56)⟩,⟨⟨Z547,Z3989,Z547,Z547⟩,(R u92 Z1436 92),Z2260,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z758,Z4063,Z758,Z758⟩,Z1553,Z2389,Z3514⟩,⟨⟨(R Z943 u27 27),(R Z4150 u60 60),(R Z943 u27 27),(R Z943 u27 27)⟩,Z1788,(R u113 Z2633 113),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 Z1001 92),Z1869,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z365 71),Z3939,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,(R Z2141 u58 58),(R u57 Z2919 57)⟩,⟨⟨(R Z621 u5 5),Z4012,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1498 u89 89) u125 125),(R u37 Z2294 37),Z3351⟩,⟨⟨Z794,(R Z4097 u60 60),Z794,Z794⟩,Z1592,Z2437,Z3609⟩⟩,⟨⟨⟨Z158,Z3835,Z158,Z158⟩,Z1060,(R u37 Z1911 37),Z2758⟩,⟨⟨Z450,(R Z3957 u60 60),Z450,Z450⟩,(R u57 Z1254 57),Z2201,(R u57 Z3117 57)⟩,⟨⟨Z694,(R Z4031 u60 60),Z694,Z694⟩,Z1515,Z2345,Z3422⟩,⟨⟨(R Z833 u49 49),Z4117,(R Z833 u49 49),(R Z833 u49 49)⟩,(R u92 Z1638 92),(R Z2486 u128 128),Z3651⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3898,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1125,(R u37 (R u7 Z1962 7) 37),(R u120 Z2794 120)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3975,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u92 Z1422 92),Z2238,(R u64 Z3215 64)⟩,⟨⟨(R u7 Z725 7),(R Z4049 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1539,Z2370,Z3456⟩,⟨⟨Z879,Z4135,Z879,Z879⟩,Z1735,(R u113 Z2570 113),Z3707⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3920,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R u120 Z2053 120),(R u120 Z2837 120)⟩,⟨⟨(R Z567 u28 28),Z3993,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1440 92),Z2264,(R u64 Z3280 64)⟩,⟨⟨Z765,Z4068,Z765,Z765⟩,Z1562,Z2404,Z3527⟩,⟨⟨Z958,(R Z4155 u60 60),Z958,Z958⟩,(R Z1817 u97 97),Z2651,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1023,(R u101 Z1891 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),(R Z3943 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1221 120),Z2156,(R u57 Z2925 57)⟩,⟨⟨Z635,(R Z4017 u27 27),Z635,Z635⟩,Z1502,(R u101 Z2317 101),Z3372⟩,⟨⟨Z799,Z4104,Z799,Z799⟩,Z1598,(R u64 Z2451 64),Z3614⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,Z1079,(R u101 Z1932 101),Z2771⟩,⟨⟨Z454,Z3961,Z454,Z454⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2219 u105 105) u123 123),Z3158⟩,⟨⟨Z699,(R Z4035 u27 27),Z699,Z699⟩,Z1519,Z2349,Z3432⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4121,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 (R u113 Z2523 113) 121),Z3656⟩⟩,⟨⟨⟨Z293,Z3903,Z293,Z293⟩,Z1129,(R u101 (R u71 Z1988 71) 101),Z2799⟩,⟨⟨Z500,Z3980,Z500,Z500⟩,(R u92 Z1426 92),Z2252,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z739 71),Z4054,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1543,Z2374,Z3477⟩,⟨⟨Z884,Z4140,Z884,Z884⟩,Z1752,Z2594,Z3713⟩⟩,⟨⟨⟨Z334,Z3924,Z334,Z334⟩,(R u71 Z1174 71),(R u120 Z2057 120),Z2850⟩,⟨⟨(R Z572 u28 28),Z3998,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1446 92),Z2268,Z3319⟩,⟨⟨Z771,Z4072,Z771,Z771⟩,(R Z1579 u27 27),Z2411,Z3534⟩,⟨⟨Z970,Z4160,Z970,Z970⟩,Z1833,(R u120 Z2678 120),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,(R u101 Z1901 101),(R Z2722 u49 49)⟩,⟨⟨(R u1 Z405 1),Z3948,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u120 Z1226 120),(R (R Z2167 u105 105) u122 122),(R u57 Z3011 57)⟩,⟨⟨Z652,Z4022,Z652,Z652⟩,Z1506,Z2332,Z3382⟩,⟨⟨Z804,Z4108,Z804,Z804⟩,(R u64 Z1610 64),Z2463,Z3619⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,Z1097,(R u101 Z1936 101),(R u120 Z2781 120)⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,(R u92 Z1325 92),Z2224,Z3204⟩,⟨⟨Z703,(R Z4040 u27 27),Z703,Z703⟩,Z1530,Z2359,Z3437⟩,⟨⟨Z866,(R Z4127 u60 60),Z866,Z866⟩,Z1723,(R u113 (R Z2537 u97 97) 113),Z3663⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3907,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1141 7),Z2011,Z2819⟩,⟨⟨Z538,Z3984,Z538,Z538⟩,(R u92 Z1430 92),Z2256,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4058,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1547,Z2379,Z3508⟩,⟨⟨Z917,Z4145,Z917,Z917⟩,(R (R Z1763 u66 66) u97 97),(R Z2616 u49 49),Z3721⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3928,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,(R u57 Z2074 57),(R u120 Z2889 120)⟩,⟨⟨(R u92 Z588 92),Z4002,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1470,Z2273,Z3325⟩,⟨⟨Z775,Z4077,Z775,Z775⟩,Z1583,Z2420,Z3564⟩,⟨⟨Z982,Z4167,Z982,Z982⟩,Z1843,Z2682,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3783,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z994 u28 28),Z1865,Z2688⟩,⟨⟨(R u71 Z362 71),Z3936,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,Z2128,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z605,Z4009,Z605,Z605⟩,(R (R Z1495 u89 89) u125 125),(R u37 Z2285 37),Z3337⟩,⟨⟨Z787,Z4089,Z787,Z787⟩,Z1589,Z2433,Z3589⟩⟩,⟨⟨⟨Z155,Z3825,Z155,Z155⟩,Z1051,(R u37 Z1908 37),(R u101 Z2742 101)⟩,⟨⟨Z444,Z3953,Z444,Z444⟩,(R u57 Z1244 57),Z2193,(R u57 Z3110 57)⟩,⟨⟨Z686,Z4027,Z686,Z686⟩,Z1512,Z2341,Z3390⟩,⟨⟨(R u1 Z814 1),Z4114,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1627 u28 28),(R Z2482 u128 128),Z3641⟩⟩,⟨⟨⟨Z264,Z3882,Z264,Z264⟩,Z1113,(R u101 Z1941 101),(R u120 Z2791 120)⟩,⟨⟨Z485,Z3972,Z485,Z485⟩,(R u92 Z1373 92),Z2232,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z719 7),(R Z4045 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1535,Z2367,Z3449⟩,⟨⟨Z876,Z4132,Z876,Z876⟩,Z1729,(R (R Z2566 u49 49) u58 58),Z3689⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3916,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1149 7),Z2048,(R Z2831 u56 56)⟩,⟨⟨Z548,Z3990,Z548,Z548⟩,(R u92 Z1437 92),Z2261,(R u64 Z3267 64)⟩,⟨⟨Z759,Z4064,Z759,Z759⟩,Z1555,Z2394,Z3515⟩,⟨⟨Z948,Z4151,Z948,Z948⟩,Z1799,(R Z2645 u123 123),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3791,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1005 92),Z1870,Z2693⟩,⟨⟨(R u71 Z366 71),Z3940,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u120 Z1212 120),(R Z2142 u58 58),(R u57 Z2921 57)⟩,⟨⟨(R Z625 u5 5),(R Z4014 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1499 u89 89) u125 125),Z2299,Z3352⟩,⟨⟨Z795,Z4099,Z795,Z795⟩,Z1594,(R u64 Z2438 64),Z3610⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,(R Z1072 u69 69),(R u37 Z1912 37),Z2760⟩,⟨⟨Z451,Z3958,Z451,Z451⟩,Z1288,Z2203,(R u57 Z3118 57)⟩,⟨⟨Z696,Z4032,Z696,Z696⟩,Z1516,Z2346,Z3424⟩,⟨⟨(R u65 Z843 65),Z4118,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u92 Z1643 92),(R Z2487 u128 128),Z3652⟩⟩,⟨⟨⟨Z287,Z3899,Z287,Z287⟩,Z1126,(R u37 (R u7 Z1971 7) 37),(R u120 Z2795 120)⟩,⟨⟨Z493,(R Z3977 u60 60),Z493,Z493⟩,(R u92 Z1423 92),Z2241,(R u64 Z3218 64)⟩,⟨⟨Z728,Z4050,Z728,Z728⟩,Z1540,Z2371,Z3458⟩,⟨⟨Z880,(R Z4137 u60 60),Z880,Z880⟩,Z1737,(R u113 Z2573 113),Z3708⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3921,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),(R u120 Z2054 120),(R u120 Z2839 120)⟩,⟨⟨(R Z569 u28 28),Z3994,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1441 92),Z2265,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩,⟨⟨Z768,Z4069,Z768,Z768⟩,Z1563,Z2406,Z3528⟩,⟨⟨Z961,Z4156,Z961,Z961⟩,Z1818,Z2657,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3808,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1025,(R u101 Z1892 101),(R u37 Z2710 37)⟩,⟨⟨Z386,Z3944,Z386,Z386⟩,Z1222,(R (R Z2164 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4018,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1503,(R (R Z2325 u105 105) u125 125),Z3373⟩,⟨⟨Z800,Z4105,Z800,Z800⟩,Z1600,(R u64 Z2454 64),Z3615⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,Z1086,(R u101 Z1933 101),Z2772⟩,⟨⟨Z455,Z3962,Z455,Z455⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2220 u105 105) u123 123),(R u64 Z3161 64)⟩,⟨⟨Z700,(R Z4036 u27 27),Z700,Z700⟩,Z1520,Z2353,Z3433⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4122,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 (R u113 Z2525 113) 121),Z3658⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3904,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1997 71) 101),Z2804⟩,⟨⟨(R Z519 u27 27),Z3981,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 Z1427 92),Z2253,Z3231⟩,⟨⟨(R u71 Z740 71),Z4055,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1544,Z2375,Z3483⟩,⟨⟨Z895,Z4141,Z895,Z895⟩,Z1755,Z2604,Z3715⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3925,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1175 71),Z2059,Z2858⟩,⟨⟨(R u92 Z575 92),Z3999,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1447,Z2269,Z3321⟩,⟨⟨Z772,Z4073,Z772,Z772⟩,Z1580,Z2414,Z3545⟩,⟨⟨Z973,Z4161,Z973,Z973⟩,Z1834,(R u120 Z2679 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3820,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1038,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2729 101)⟩,⟨⟨Z410,Z3949,Z410,Z410⟩,(R u120 Z1227 120),(R (R Z2168 u105 105) u122 122),(R u57 Z3013 57)⟩,⟨⟨Z673,Z4023,Z673,Z673⟩,Z1507,Z2335,Z3384⟩,⟨⟨Z805,Z4109,Z805,Z805⟩,(R u64 Z1615 64),Z2465,Z3620⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3877,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1098,(R u101 Z1937 101),(R u120 Z2783 120)⟩,⟨⟨Z460,Z3968,Z460,Z460⟩,(R u92 Z1326 92),Z2225,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z704,(R Z4041 u27 27),Z704,Z704⟩,Z1531,Z2361,Z3439⟩,⟨⟨Z868,Z4128,Z868,Z868⟩,Z1724,Z2541,Z3665⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3908,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1143 7),Z2022,Z2821⟩,⟨⟨(R Z540 u73 73),Z3985,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u92 Z1433 92),Z2257,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4059,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1548,Z2382,Z3509⟩,⟨⟨Z921,Z4146,Z921,Z921⟩,Z1765,(R Z2617 u49 49),Z3722⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3930,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1187,(R u57 Z2076 57),(R u120 Z2891 120)⟩,⟨⟨(R u92 Z589 92),Z4005,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1471,Z2274,Z3327⟩,⟨⟨Z776,Z4078,Z776,Z776⟩,Z1584,Z2424,Z3566⟩,⟨Z986,Z1844,(R u120 Z2684 120),Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
