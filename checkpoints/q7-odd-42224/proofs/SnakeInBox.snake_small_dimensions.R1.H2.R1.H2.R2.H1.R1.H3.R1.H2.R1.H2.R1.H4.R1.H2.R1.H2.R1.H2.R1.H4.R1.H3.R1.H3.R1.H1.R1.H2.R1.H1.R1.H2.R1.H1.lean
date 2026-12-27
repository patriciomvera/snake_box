import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 94568469331996) (lf 286725) (lf 286725)) (lf 62126769446957) (lf 48934106603593) (lf 679987)) (node (node (lf 10537345173) (lf 131954281152576) (lf 10537345173) (lf 10537345173)) (lf 68723839311901) (lf 121510330736797) (lf 8523849841)) (node (lf 121508719763613) (lf 125908377247941) (lf 130307497435301) (lf 3359031)) (node (lf 56628540203047) (lf 1695943) (lf 68726792478821) (lf 3539303))) (node (node (node (lf 9740205138888510980100) (lf 105564659515436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12617810068) (lf 123709622509781) (lf 1040503)) (node (node (lf 10671562903) (lf 139651399532616) (lf 10671562903) (lf 10671562903)) (lf 69823216705591) (lf 140202833862815) (lf 3195139)) (node (lf 10671579287) (lf 99135754527527676485877828) (lf 131407143526599) (lf 3260743)) (node (lf 127554490237064) (lf 132506252353681) (lf 132507057627309) (lf 3506547))) (node (node (node (lf 9961593105864873607174) (lf 12214460470) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 93696104730989123407757334) (lf 6376087579) (lf 729145)) (node (node (lf 84628054252200188107210760) (lf 125358553464916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9371806279240076607646) (lf 123710025113761) (lf 3244301)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 62129454227529) (lf 3342675)) (node (lf 59927477723173) (lf 46734814781461) (lf 140203773485231) (lf 3473789))) (node (node (node (lf 11879587985) (lf 117660227125306) (lf 11879587985) (lf 11879587985)) (lf 94905178115550791936065562) (lf 51133398294557) (lf 8389501021)) (node (node (lf 10671595675) (lf 126459138850916) (lf 10671595675) (lf 10671595675)) (lf 106115489988768) (lf 15504023779) (lf 3522841)) (node (lf 2617548835) (lf 100344827939109294114897932) (lf 7449960547) (lf 3277151)) (node (lf 4228243495) (lf 990910679573102740) (lf 1085498367919587504) (lf 17046683655)))) (node (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 12953460909) (lf 53332287348761) (lf 2023635)) (node (node (lf 1745045) (lf 14362001475) (lf 1745045) (lf 1745045)) (lf 12685107373) (lf 995415378645057692) (lf 1040449)) (node (lf 8117414157133615939732) (lf 1630279) (lf 1062975421309026468) (lf 3522871)) (node (lf 15503581351) (lf 53331750395977) (lf 62129722662957) (lf 3162479))) (node (node (node (lf 13490135177) (lf 13892943916) (lf 13490135177) (lf 13490135177)) (lf 12617810068) (lf 123709622509721) (lf 8523800679)) (node (node (lf 118208171548823) (lf 15033172047) (lf 118208171548823) (lf 118208171548823)) (lf 140200686117051) (lf 8265145767599913156766) (lf 3293443)) (node (lf 14966841503) (lf 114912455614661) (lf 9076870068535266394278) (lf 3457353)) (node (lf 32438747504683) (lf 5839167571) (lf 1080994217999302828) (lf 3408249))) (node (node (node (lf 1695903) (lf 123157516910646) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 14832853203) (lf 8389615707)) (node (node (lf 119307280507017) (lf 139652204838996) (lf 119307280507017) (lf 119307280507017)) (lf 4362592289) (lf 123709622460577) (lf 3260687)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 128108608659657) (lf 3473749)) (node (lf 90673421238059478307651596) (lf 102762974708232082422267924) (lf 1974385) (lf 3408255))) (node (node (node (lf 1237141) (lf 131953878499386) (lf 1237141) (lf 1237141)) (lf 1126004373065261210) (lf 53332555702301) (lf 140204578824415)) (node (node (lf 981886983952629915) (lf 131956831289446) (lf 981886983952629915) (lf 981886983952629915)) (lf 811075) (lf 1876069) (lf 3522845)) (node (lf 1351717) (lf 14832738501) (lf 16040960235) (lf 3514795)) (node (lf 12819243183) (lf 103367511432038939215151126) (lf 1007733) (lf 102264782405656)))) (node (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (lf 12953460881) (lf 53332287332425) (lf 137455464104146)) (node (node (lf 14295474325) (lf 13422420040) (lf 14295474325) (lf 14295474325)) (lf 12684992669) (lf 105784551419033653416149022) (lf 1024065)) (node (lf 6375596059) (lf 127008023060679) (lf 57731273252903) (lf 3350935)) (node (lf 11208532105) (lf 101553901350691461298487312) (lf 68726792429613) (lf 3309935))) (node (node (node (lf 24740957888517) (lf 125355869110316) (lf 24740957888517) (lf 24740957888517)) (lf 31339772698647) (lf 119311307448473) (lf 7986667575)) (node (node (lf 14429905047) (lf 16107044943) (lf 14429905047) (lf 14429905047)) (lf 140200686117039) (lf 53332690051105) (lf 3514795)) (node (lf 35736342749209) (lf 114912455598217) (lf 9076870067985174806694) (lf 3244363)) (node (lf 58827831894059) (lf 14430150867) (lf 110621361578709332567638062) (lf 3506553))) (node (node (node (lf 1140957193) (lf 12214829110) (lf 1140957193) (lf 1140957193)) (lf 35737953558553) (lf 16846151899) (lf 8255135803)) (node (node (lf 972865490711134356) (lf 131955757547606) (lf 972865490711134356) (lf 972865490711134356)) (lf 96716463925156082222497824) (lf 1013431976446263456) (lf 3211543)) (node (lf 123705863938193) (lf 1794255) (lf 15638257865) (lf 3408215)) (node (lf 130304812884133) (lf 121510599237829) (lf 132507192107241) (lf 13422362631))) (node (node (node (lf 1728667) (lf 109964048269376) (lf 1728667) (lf 1728667)) (lf 35738222026797) (lf 68725718491165) (lf 140203773386943)) (node (node (lf 51129237020685) (lf 139654083887216) (lf 51129237020685) (lf 51129237020685)) (lf 55531042054213) (lf 107598678076773038304280612) (lf 3522851)) (node (lf 10773348923200854310916) (lf 14832738445) (lf 16040943843) (lf 3457381)) (node (lf 16040452267) (lf 122610110881991) (lf 974947) (lf 116558433779736)))) (node (node (node (node (lf 1122313) (lf 10469998620) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 5973385241) (lf 8389566565)) (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 35738356211759) (lf 140202833862875) (lf 794689)) (node (lf 10805829787) (lf 1646665) (lf 108203214755541699262988326) (lf 3522881)) (node (lf 11879620745) (lf 123709085556881) (lf 132507057873125) (lf 3482023))) (node (node (node (lf 112161730035853) (lf 139649520484396) (lf 112161730035853) (lf 112161730035853)) (lf 93694038668630720082395158) (lf 1008925627905540248) (lf 16577781975)) (node (node (lf 31337759301641) (lf 17046683727) (lf 31337759301641) (lf 31337759301641)) (lf 140200551866527) (lf 123710025212113) (lf 3211529)) (node (lf 35736342700049) (lf 8560262142083443769540) (lf 7584161895) (lf 3457357)) (node (lf 1417261) (lf 1761491) (lf 140203907735783) (lf 3375485))) (node (node (node (lf 11879456909) (lf 109963645616186) (lf 11879456909) (lf 11879456909)) (lf 94902964506261946789871642) (lf 9224371956933029675162) (lf 16846250171)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 106115624304816) (lf 7181475939) (lf 3408153)) (node (lf 123708011454617) (lf 1679437) (lf 16175145161) (lf 3359067)) (node (lf 1433647) (lf 990910679573217476) (lf 132507191877809) (lf 15301640199))) (node (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 68723570860077) (lf 121510733455517) (lf 1148555359906676926)) (node (lf 85837127663781805736230924) (lf 55531042021381) (lf 107598678076773038304034852) (lf 3227943)) (node (lf 15369347237) (lf 647239) (lf 9224444023324234498218) (lf 3408231)) (node (lf 8781505959783715651750) (lf 9076770979996205891734) (lf 1007699) (lf 126454038577176))))) (node (node (node (node (node (lf 1161964990027055108) (lf 100066027552796) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 12953460911) (lf 5973401685) (lf 111830139851395718072385586)) (node (node (lf 1253525) (lf 12885917760) (lf 1253525) (lf 1253525)) (lf 68723570745373) (lf 1008927827197329612) (lf 8523849793)) (node (lf 121506572181645) (lf 116561924391109) (lf 1062977070778040516) (lf 3408183)) (node (lf 10846928735012479320070) (lf 1827023) (lf 59930565189677) (lf 3359083))) (node (node (node (lf 10268844169) (lf 11543273516) (lf 10268844169) (lf 10268844169)) (lf 1540260) (lf 119311441764553) (lf 974951)) (node (node (lf 12282175639) (lf 14227767375) (lf 12282175639) (lf 12282175639)) (lf 106115691405495) (lf 140202699612375) (lf 3227907)) (node (lf 12819095707) (lf 99135754527523827993837576) (lf 135805726941383) (lf 3342663)) (node (lf 127555161342088) (lf 8265082710607389065360) (lf 1080994218402152620) (lf 3539315))) (node (node (node (lf 1302673) (lf 13893025846) (lf 1302673) (lf 1302673)) (lf 93696104730988573316399126) (lf 6107586587) (lf 13872483031964266987576)) (node (node (lf 84628054252200188107194376) (lf 126458065109076) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1581121) (lf 123709890961617) (lf 3162383)) (node (lf 106113677910169) (lf 647245) (lf 7047258185) (lf 3375445)) (node (lf 59926403915789) (lf 102762974726248130400632900) (lf 140203773452463) (lf 3539325))) (node (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (lf 105016045559979) (lf 68725718605853) (lf 114852565098911132447113276)) (node (node (lf 12550643867) (lf 131956697071716) (lf 12550643867) (lf 12550643867)) (lf 565315) (lf 15772459235) (lf 3195163)) (node (lf 2886000675) (lf 14027432133) (lf 8255299691) (lf 3318163)) (node (lf 7449468967) (lf 1761367) (lf 1085498367919390896) (lf 85772107743256)))) (node (node (node (node (lf 2483200005) (lf 13892812828) (lf 2483200005) (lf 2483200005)) (lf 16174686381) (lf 5973401673) (lf 2056419)) (node (node (lf 10537345173) (lf 15301640259) (lf 10537345173) (lf 10537345173)) (lf 12685107357) (lf 1008927826794610844) (lf 8523751521)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1062977070777794724) (lf 3359035)) (node (lf 15503646887) (lf 62127843418185) (lf 68727060930637) (lf 3211631))) (node (node (node (lf 109961364504713) (lf 116559775957036) (lf 109961364504713) (lf 109961364504713)) (lf 12617810068) (lf 119311441666201) (lf 8523800631)) (node (node (lf 118209782161559) (lf 15301640271) (lf 118209782161559) (lf 118209782161559)) (lf 106115691372719) (lf 9371954918371161129118) (lf 3326211)) (node (lf 8191210140627843104918) (lf 110514274869385) (lf 8781695141208057757862) (lf 3490121)) (node (lf 58827026571307) (lf 6107603027) (lf 1957999) (lf 3424633))) (node (node (node (lf 1695919) (lf 125356540198966) (lf 1695919) (lf 1695919)) (lf 135252682399910) (lf 16846135515) (lf 8389615675)) (node (node (lf 88520954912905) (lf 123159664394326) (lf 88520954912905) (lf 88520954912905)) (lf 4362575929) (lf 1013431976714764496) (lf 3293455)) (node (lf 106113677893785) (lf 1695949) (lf 15638257893) (lf 3490133)) (node (lf 90673421238057828838834188) (lf 102762974726248130400518164) (lf 62129856946257) (lf 11543085063))) (node (node (node (lf 1269909) (lf 12483264570) (lf 1269909) (lf 1269909)) (lf 1126003273486385306) (lf 68725718556749) (lf 140204578824383)) (node (node (lf 1286173) (lf 15436054630) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 59930430972003) (lf 3277089)) (node (lf 55528357404707) (lf 15906480325) (lf 15906726115) (lf 3375461)) (node (lf 16040468655) (lf 103367511405016791359471638) (lf 958563) (lf 105563317338136)))) (node (node (node (node (lf 188423) (lf 125354795368476) (lf 188423) (lf 188423)) (lf 16174817457) (lf 6510288981) (lf 1024117)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 864795044787617948) (lf 105785658228184424664121374) (lf 8389533761)) (node (lf 4228112407) (lf 117661570236615) (lf 56631493189671) (lf 3375425)) (node (lf 15637733541) (lf 123709085556937) (lf 59930162339885) (lf 3342703))) (node (node (node (lf 42334217805837) (lf 126455380754476) (lf 42334217805837) (lf 42334217805837)) (lf 34638307680279) (lf 123709622395033) (lf 17114783975)) (node (node (lf 118209782210711) (lf 16107823216) (lf 118209782210711) (lf 118209782210711)) (lf 140200686117023) (lf 6510338129) (lf 3522821)) (node (lf 18143888220177) (lf 128107668906181) (lf 1908841) (lf 3293515)) (node (lf 102266259734699) (lf 14698586323) (lf 132507192090855) (lf 3539321))) (node (node (node (lf 3288473609) (lf 139650191573046) (lf 3288473609) (lf 3288473609)) (lf 4362543159) (lf 14967070875) (lf 17114816747)) (node (node (lf 972861642219094152) (lf 14362312790) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691421873) (lf 1013430876934635680) (lf 3227927)) (node (lf 123708011454621) (lf 1925327) (lf 132506789388489) (lf 3473751)) (node (lf 6936768500368374268044) (lf 121510599237781) (lf 132507192107217) (lf 14227767303))) (node (node (node (lf 115459056910484) (lf 12885549120) (lf 115459056910484) (lf 115459056910484)) (lf 35738222026781) (lf 105181121531399715726917660) (lf 1148555360443678942)) (node (node (lf 85837127663781805736280084) (lf 17046683772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 46734143692805) (lf 107598382910851810972958756) (lf 3178789)) (node (lf 1417381) (lf 15906480269) (lf 16846282987) (lf 3506533)) (node (lf 12819226791) (lf 9076798002144061571270) (lf 974931) (lf 117657945423896)))) (node (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 3691405347) (lf 6510288969) (lf 8389566549)) (node (node (lf 47832447049751) (lf 126457259802696) (lf 47832447049751) (lf 47832447049751)) (lf 35738356211743) (lf 123710025195679) (lf 7584096321)) (node (lf 10805829783) (lf 57729259987013) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 15637717129) (lf 132506252353737) (lf 132507057873069) (lf 3359091))) (node (node (node (lf 647185) (lf 102266795671606) (lf 647185) (lf 647185)) (lf 93696104730989123407855654) (lf 1794139) (lf 16577781943)) (node (node (lf 84628054144109948558278664) (lf 17047347326) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 140200551833775) (lf 123710025212065) (lf 3227913)) (node (lf 87046201075363972919787536) (lf 8560226109437932765320) (lf 62129454243913) (lf 3178833)) (node (lf 24741897609229) (lf 1794259) (lf 132507192058031) (lf 3391869))) (node (node (node (lf 10805715081) (lf 12482895930) (lf 10805715081) (lf 10805715081)) (lf 94905178124558541550665770) (lf 1810525) (lf 8389615725)) (node (node (lf 50031738724379) (lf 131956428636256) (lf 50031738724379) (lf 50031738724379)) (lf 106115624304800) (lf 6778806307) (lf 3424537)) (node (lf 123708011454609) (lf 6241755205) (lf 1925227) (lf 3490139)) (node (lf 3288719403) (lf 990910679573217428) (lf 132507057856721) (lf 15435874311))) (node (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 68723570860061) (lf 123709890928845) (lf 1148553160883421374)) (node (lf 103914654638235) (lf 117111747322053) (lf 130307497681093) (lf 3309863)) (node (lf 1368103) (lf 778319) (lf 1941613) (lf 3424615)) (node (lf 1450033) (lf 9076798002144061472918) (lf 1007667) (lf 131951596797976))))) (node (node (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (lf 16174686383) (lf 48934106603545) (lf 2056439)) (node (node (lf 14295441557) (lf 139650862661696) (lf 14295441557) (lf 14295441557)) (lf 12953559227) (lf 1008927827197329564) (lf 1040497)) (node (lf 121508719730837) (lf 125358017413317) (lf 1062977070778040484) (lf 3473719)) (node (lf 10847144907794593103878) (lf 1958095) (lf 68726792478765) (lf 3441003))) (node (node (node (lf 110511187435657) (lf 109962706092076) (lf 110511187435657) (lf 110511187435657)) (lf 1540244) (lf 119311441764505) (lf 974935)) (node (node (lf 14429659287) (lf 14228774996) (lf 14429659287) (lf 14429659287)) (lf 106115691405487) (lf 140202699612319) (lf 3252619)) (node (lf 12819095703) (lf 99135754527527676485877768) (lf 131407143297191) (lf 3375433)) (node (lf 127555161325704) (lf 8855378520966094717072) (lf 1080994218401956012) (lf 3252619))) (node (node (node (lf 1433745) (lf 116560447045686) (lf 1433745) (lf 1433745)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 88520954929301) (lf 131955623329876) (lf 88520954929301) (lf 88520954929301)) (lf 4362592317) (lf 123709890961569) (lf 3211535)) (node (lf 123705863954585) (lf 745551) (lf 7584161865) (lf 3391829)) (node (lf 90671650296583557193433100) (lf 102762089264516544363790356) (lf 8855513644349823500462) (lf 3359103))) (node (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (lf 855787295844155546) (lf 68725987057749) (lf 2089087)) (node (node (lf 14698143899) (lf 15301836900) (lf 14698143899) (lf 14698143899)) (lf 581699) (lf 15772475619) (lf 3277083)) (node (lf 6644129827) (lf 14832771277) (lf 7181459499) (lf 3342687)) (node (lf 7449600047) (lf 52232641470487) (lf 1085498367650955440) (lf 94568200896536)))) (node (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 106114751766673) (lf 48934106505241) (lf 2056403)) (node (node (lf 117108525703317) (lf 16107044931) (lf 117108525703317) (lf 117108525703317)) (lf 12953559213) (lf 1826911) (lf 1024113)) (node (lf 1302559) (lf 98530627489893313900199942) (lf 1892455) (lf 3391803)) (node (lf 126456052433063) (lf 53331750363153) (lf 68727060930605) (lf 3244399))) (node (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 123709622493385) (lf 7986798679)) (node (node (lf 12282224791) (lf 15302516836) (lf 12282224791) (lf 12282224791)) (lf 106115691372703) (lf 9371950412022486253726) (lf 3350935)) (node (lf 1318945) (lf 128107668906183) (lf 9076843046387410583718) (lf 3162443)) (node (lf 32438613270563) (lf 6107619411) (lf 62129856929895) (lf 3449251))) (node (node (node (lf 113261375897744) (lf 126456051843126) (lf 113261375897744) (lf 113261375897744)) (lf 135252682399894) (lf 14832853147) (lf 8523833403)) (node (node (lf 119307280490633) (lf 125358687682646) (lf 119307280490633) (lf 119307280490633)) (lf 4362575905) (lf 1013431976714764448) (lf 3326223)) (node (lf 123705863938201) (lf 1794253) (lf 132506789404873) (lf 3539285)) (node (lf 90673421238059478307602444) (lf 121510599237843) (lf 7584211025) (lf 12482723847))) (node (node (node (lf 1728661) (lf 139650460008506) (lf 1728661) (lf 1728661)) (lf 1126004372998013082) (lf 51132995575837) (lf 140204578693311)) (node (node (lf 15944730714125) (lf 139653412798566) (lf 15944730714125) (lf 15944730714125)) (lf 46734412161093) (lf 55531981545509) (lf 3359011)) (node (lf 55528357404677) (lf 13758931085) (lf 16846266603) (lf 3391845)) (node (lf 11745452199) (lf 103367511432038939215052822) (lf 958547) (lf 109961363914776)))) (node (node (node (node (lf 319495) (lf 126454307012636) (lf 319495) (lf 319495)) (lf 16174686353) (lf 5973385289) (lf 958565)) (node (node (lf 30238650343447) (lf 117661166649416) (lf 30238650343447) (lf 30238650343447)) (lf 1564735) (lf 105785658223678075989245982) (lf 925793)) (node (lf 6375596055) (lf 126457663258823) (lf 108203214782563847118798918) (lf 3408193)) (node (lf 11879637129) (lf 132505178579145) (lf 68726792233005) (lf 3408241))) (node (node (node (lf 9887797121270329483268) (lf 131952938975276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239992635415) (lf 1008925627905638600) (lf 17114783959)) (node (node (lf 963870386419859607) (lf 1015887) (lf 963870386419859607) (lf 963870386419859607)) (lf 140200551866551) (lf 106389051217826615441096736) (lf 3547567)) (node (lf 35736342732825) (lf 119310502109321) (lf 7047274597) (lf 3342667)) (node (lf 128654538801323) (lf 1745107) (lf 140203907735787) (lf 3187075))) (node (node (node (lf 5435957257) (lf 105565599039546) (lf 5435957257) (lf 5435957257)) (lf 3825655833) (lf 14698569883) (lf 17114816731)) (node (node (lf 972865490711134344) (lf 139652339056726) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691421857) (lf 1859683) (lf 3277079)) (node (lf 106113677861009) (lf 1925339) (lf 16175145189) (lf 3490135)) (node (lf 8707709976289488486564) (lf 119311307415701) (lf 132507192107185) (lf 14362001415))) (node (node (node (lf 1220629) (lf 13893107776) (lf 1220629) (lf 1220629)) (lf 68723839311931) (lf 123709890978005) (lf 1148555360443678910)) (node (lf 85837127663781805736280076) (lf 55530236715013) (lf 107598678058756990325784612) (lf 3227941)) (node (lf 15369347237) (lf 8707854109071898083468) (lf 16040943787) (lf 3539301)) (node (lf 16040452263) (lf 8191327264458147414166) (lf 974899) (lf 123155503644696)))) (node (node (node (node (lf 40133852274697) (lf 100067101294636) (lf 40133852274697) (lf 40133852274697)) (lf 3959840803) (lf 6510288921) (lf 7852564565)) (node (node (lf 10256777031044749778950) (lf 131954818023496) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 34638576148527) (lf 140202833862871) (lf 3162371)) (node (lf 12819112095) (lf 40136939708425) (lf 108203214782563297027211302) (lf 3211591)) (node (lf 96768164659336) (lf 123709085524113) (lf 132507057823949) (lf 3391859))) (node (node (node (lf 647199) (lf 105565330604086) (lf 647199) (lf 647199)) (lf 93696104730989123407855638) (lf 6376104027) (lf 16577650871)) (node (node (lf 84628054252200188107210772) (lf 117661971955796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 140200551833759) (lf 123710025179345) (lf 3293449)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 7047274569) (lf 3211601)) (node (lf 59926403964965) (lf 1744981) (lf 140203907735727) (lf 3416479))) (node (node (node (lf 11879456905) (lf 13893058618) (lf 11879456905) (lf 11879456905)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 8389615709)) (node (node (lf 1270046982769180699) (lf 15033401440) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 869299194305052832) (lf 7181492323) (lf 3473689)) (node (lf 7084274890716363292816) (lf 7315497029) (lf 7449976939) (lf 3178845)) (node (lf 3288719399) (lf 972894631594852500) (lf 132507057660081) (lf 16107044871))) (node (node (node (lf 46731190509573) (lf 125357211287616) (lf 46731190509573) (lf 46731190509573)) (lf 35738221912093) (lf 123709890928797) (lf 9408965512754617893054)) (node (lf 103914386186381) (lf 125907840344261) (lf 125909316706469) (lf 3326247)) (node (lf 56628003266595) (lf 909391) (lf 68727060930667) (lf 3457383)) (node (lf 35737416622125) (lf 9076798001593970114710) (lf 811091) (lf 10201563160))))) (node (node (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (lf 132504104607919) (lf 6510288983) (lf 2023651)) (node (node (lf 1286293) (lf 13422362691) (lf 1286293) (lf 1286293)) (lf 106115557187757) (lf 1008927827197264028) (lf 1040481)) (node (lf 8117288054694580748428) (lf 125358554316997) (lf 1044961022799544484) (lf 3506487)) (node (lf 12282355879) (lf 1712209) (lf 68727060930661) (lf 3309933))) (node (node (node (lf 13490069641) (lf 11543371820) (lf 13490069641) (lf 13490069641)) (lf 1343636) (lf 123709622509769) (lf 974903)) (node (node (lf 100615985504407) (lf 14362001487) (lf 100615985504407) (lf 100615985504407)) (lf 106115691405471) (lf 140202699579551) (lf 3260675)) (node (lf 14966579351) (lf 99135754527527676485861384) (lf 9076870068535266394310) (lf 3408201)) (node (lf 1400875) (lf 1728595) (lf 1067481769849749676) (lf 3375481))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 135802505322647) (lf 14967087323) (lf 8389615723)) (node (node (lf 84122774184073) (lf 14228095060) (lf 84122774184073) (lf 84122774184073)) (lf 4362592313) (lf 123709890896033) (lf 3244303)) (node (lf 123708011454623) (lf 876623) (lf 132506789404901) (lf 3424597)) (node (lf 90673421238059478307651620) (lf 102762974726248130400632852) (lf 9372022478413690945710) (lf 3383707))) (node (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1126004373065261226) (lf 53332555767837) (lf 115457101795695841518534718)) (node (node (lf 14698373275) (lf 139653278580836) (lf 14698373275) (lf 14698373275)) (lf 680003) (lf 128658297356515) (lf 3391773)) (node (lf 87650737709102135901454371) (lf 15906513101) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 11879702699) (lf 103367511432038939215151174) (lf 1085497268139327664) (lf 100065759117336)))) (node (node (node (node (lf 78582687194285503361908741) (lf 117658213859356) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 132504104607917) (lf 5973401625) (lf 1859795)) (node (node (lf 14295441557) (lf 1015875) (lf 14295441557) (lf 14295441557)) (lf 12953559197) (lf 52232909938719) (lf 1024097)) (node (lf 2080595991) (lf 98531217785703672605851654) (lf 57731273482311) (lf 3522875)) (node (lf 11879637157) (lf 62127843385361) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 123156845821996) (lf 24740957921293) (lf 24740957921293)) (lf 34638441930791) (lf 123709622493337) (lf 7986798647)) (node (node (lf 14429708439) (lf 15435874383) (lf 14429708439) (lf 14429708439)) (lf 140200686117047) (lf 1843297) (lf 3416479)) (node (lf 18144022470681) (lf 119311039013061) (lf 9076870068535266164902) (lf 3195211)) (node (lf 58827831877675) (lf 12470404365078758056002) (lf 61030076833839) (lf 3473785))) (node (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 135252212498582) (lf 14967070931) (lf 8255266875)) (node (node (lf 720660063086346376) (lf 126458199326806) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362543153) (lf 1013431976714698912) (lf 3277077)) (node (lf 106113677893777) (lf 1925325) (lf 16175145191) (lf 3359063)) (node (lf 97318390292645) (lf 117112149942421) (lf 111225344864161882050265136) (lf 12885426183))) (node (node (node (lf 1269911) (lf 12885450816) (lf 1269911) (lf 1269911)) (lf 1548349) (lf 68725718556701) (lf 140204310388927)) (node (node (lf 51129237069845) (lf 16107143280) (lf 51129237069845) (lf 51129237069845)) (lf 55530505183301) (lf 107598678076773038304280644) (lf 3391779)) (node (lf 1315075282931302404) (lf 15906611405) (lf 15906726059) (lf 3424613)) (node (lf 12819226795) (lf 103367511432038389123694614) (lf 958515) (lf 10201194520)))) (node (node (node (node (lf 581639) (lf 131951865233436) (lf 581639) (lf 581639)) (lf 132504104607889) (lf 48933972287513) (lf 958549)) (node (node (lf 47830836387863) (lf 123158724870216) (lf 47830836387863) (lf 47830836387863)) (lf 35738356244535) (lf 123710025195735) (lf 925761)) (node (lf 6375858207) (lf 126458200178887) (lf 108203214782563847118798886) (lf 3440961)) (node (lf 15637733513) (lf 132506252353741) (lf 110016382146554406048989228) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 11543740460) (lf 112710479126669) (lf 112710479126669)) (lf 34638307581975) (lf 977398781112287384) (lf 17114783927)) (node (node (lf 1253401) (lf 1695868) (lf 1253401) (lf 1253401)) (lf 140200551866543) (lf 123710025212121) (lf 3178761)) (node (lf 53328528777241) (lf 119311039013001) (lf 57731273498697) (lf 3440973)) (node (lf 128655344124075) (lf 14698602707) (lf 132507192090799) (lf 3219847))) (node (node (node (lf 10805715085) (lf 12482797626) (lf 10805715085) (lf 10805715085)) (lf 4362543129) (lf 16846119067) (lf 17114816699)) (node (node (lf 972865490711117960) (lf 125359358771296) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557105825) (lf 6913040483) (lf 3375385)) (node (lf 123705863905425) (lf 128657491869900) (lf 15638241481) (lf 3539287)) (node (lf 8707709976289488437388) (lf 121510330671253) (lf 132507192074417) (lf 15033171975))) (node (node (node (lf 15944596496389) (lf 116561118134336) (lf 15944596496389) (lf 15944596496389)) (lf 33539064438813) (lf 123709890977949) (lf 1148555360443547838)) (node (lf 85837127663780156267462668) (lf 55531042086981) (lf 107598678076771388835266596) (lf 3211559)) (node (lf 1876133) (lf 663631) (lf 15772442795) (lf 3359079)) (node (lf 16040583343) (lf 9076798002144061571222) (lf 1007715) (lf 125354526933016)))) (node (node (node (node (lf 9739988966106397196292) (lf 102266124582956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12684927125) (lf 5973286937) (lf 2023543)) (node (node (lf 10256777044239291965446) (lf 13422788680) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 34638576148511) (lf 123710025162911) (lf 3187075)) (node (lf 14966595743) (lf 57729259986953) (lf 131407277777063) (lf 3227975)) (node (lf 127555161342116) (lf 132505178546321) (lf 132507057823917) (lf 3424627))) (node (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (lf 93696104703966975552176150) (lf 8255168603) (lf 1144050110474928310)) (node (node (lf 84628054252196339615170568) (lf 123159530176596) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 7084410014100092207262) (lf 123710025179297) (lf 3326217)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 7584161893) (lf 3342673)) (node (lf 59926672416805) (lf 51132995625029) (lf 140203773485287) (lf 3441021))) (node (node (node (lf 14026940553) (lf 116560715481146) (lf 14026940553) (lf 14026940553)) (lf 94905178124558541550600218) (lf 68725718605909) (lf 68727732019293)) (node (node (lf 1270064574955225115) (lf 139653010145376) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 106115624206496) (lf 6913024035) (lf 3490073)) (node (lf 8265006124671624741008) (lf 5167947789) (lf 7315742763) (lf 3211615)) (node (lf 7449485359) (lf 990909030104334484) (lf 1085498367919587536) (lf 1015815))) (node (node (node (lf 1243039678521843716) (lf 126456722931776) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 68723839311917) (lf 123709890863261) (lf 1040509)) (node (lf 121508719730843) (lf 125908377215173) (lf 128108474179749) (lf 3522861)) (node (lf 56628540137507) (lf 1712335) (lf 62129722712109) (lf 3506535)) (node (lf 35737416605713) (lf 1777753) (lf 811059) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c42f984f5136a0f2251ac169044d1db631388528e631cc41a447458c3a1d143b68a34930b135c277479b89ae0ea431683c9130a1d0c3e3879a896312c405e454185e2150427c441188ce104251ac4f50bfa0f22208c411146928e624684b4946f0bc44cc4a3585e20f12519c54b0a0928c63118415145f14f43214a2d8426179a515c1ed036d1b7e3b486de9453198c2fb84f092a305144a84a278156093a3a7c7c70e9d287615182689437055410882de932f0a141114407880e184c40c480781120f7a2a4c4e105fe152428344079016101c29989df1022265c4048545102e14f440a8543102613844038397143a16e431989070a4e19cc24e8312900f101c4cb88090a7a20542a1881309c2151440b89df102214cc4058a1b100e1a2440d85b90c66177c293859d0626241c512c49d0ce5286e2038997101214f440a8545102e277c40885331016288c50e499793be2044203853310162064346867f0d22205c40d88070736288c40a85351026084c50089970bce1674512804d02b6286a512c14705660b7a511c5b90c66179410382b3094219ea50dc0271435271e0a3815b138d28862d984e50a4d2866102804c941f182c33a44079432101c31388030c4a203c31188150c42206c30f8a0f093a205c2dc867b055e284250fc691100d101e2038a1d9036250633f8818923715642f344078c860ffc48d880f080e103c20588110fc620244a088190d1a1a4440b88070736056426849418c86246c40784071022100c406840b1012103c3f183ff14261284405839b10321a44403815909a611ec4a082070b6a28742f14207842e081c0264a1d9016166c50e804d040e0ac416f4a1d842e009450dc03900cd246e48d8a1993be204250bc39f0099285605283f6923718d424e891b1427283c40b491b9236284640386911031246e1ff880b1422241c33986770b7a0acc48d804c94230ffc1cb84d10996056423d87e308322032507c68d10311cb603081eb00991a7e34f872d0691283630a84d709e1282e11d818102fe1a92504c3170aa20c4a2aec55d0ac213ba503c3a907d1281619180550641280e326825a940316f410285e493ff052c0a6887a93fb1efc3a3c7ad0e8d18ae31582a1047927ee0f981a293f30bfc28149f780d608924fac63d04991cbe397834893e705cc4f8c087045127be144826884e309c443549ed91ba09fc41749eb8d3223724f4c2b7057201324f3c49d0c6a19da153c60d07ed0a9615282a693a70464134826b023a274a4f2c2b50499278e34887ea93c3021c11249df8d1e20624eec39b0866134a4edc2b1056601324ecc2a30499275e0c3804c93ab08140d149d383de01324e8c4e10a051b9e3de86e6939f132c269811f02b927360b9820b0349272e31b82bd049927260c581a0938f16f402647218f1e1c824e2c65704d9270e1b585e693830c4431c83f8937f020c06749bd926614624ddc28d044526e626b853509e9268e0b9828d134526de15786370ce90a9e153804c936b1dc43cc8748935f061c4d749b383d226c608e804c935f0aac12449ad8406061c0d146e98d6a1ba24d5c7450f7a1e52488c9110ed926a6101804c934f1ef43b649a5855209a24d1c08304412686141827710d5267e1d983da933b183c04283dc9337100c4ccc3a90791265e2cf820f0736179a4cac63507ed0f2e233841307951b8e3db86e2932702244be49919312190a4c7c98f0412082c440498f9042084c41a498d841205cc0ce498b8f52190a4c4c9210f51261e0b98830930b0ea430e860293070e6c19f49818736134a4bfc08f12fb0ed4039476f8f5a1dba4bdc177044508ae0bb822a92f3084c2f04977811e10c406949758aae05dc0d04973842617924b8c08f04491c0638087c70dad25be02083490d8a1edc397448786aa121a3b3c7690ecd25b60bb896b8112089a3bdc7ad0ef51c2635a87088f8b1f1c3e24969811208922bbc57709cd1eae3d687aa92cf13842a5852892cb1ddc3d3496387620fda4b0c47f08ee0d5a4afc40f1129257613f887092b70ec41f94959810a255e1da83da92ab05dc4a9c083044d25460ab804c92330abc48c494f86e200e24a6c79b0c0525164a282de9297084c0a182de929304b400c80c0928f010401086c30f6a1ada366c3b907f91ab602086ad0d9925160a181550099250e0a3815b009924661598213009a008c48c474b8b3e05e428246b18d621d2a4a0c47508f60d5a3ddc7bd0f7524fe0bb8226927b0e84267493b925e1e9a49cc3bb0c2124de22c806f07f924d6273861092671dac3bbc7c70eed24c6389892f8f8e1c02496c1771257155410a81a500be179a494c0a3049d1b0607c80f300620364352c00300821a843db86c4806b03e401a86c10d47000c35286a2924f1e643b847198d6a1c62492c3fd012608f2491c1770a1524863de8744923f0c141ec426383de098c0d9491d86aa122248dc3a102b6134248cc18d0345140628081a4922f0e8410a85e4922b0d2439a86ab80061ab435549138f7624463de87a8921f082c2f0490d8d1e227a485c28d121305cc11149078ca619541ab490582a2050402649038ce2178a480c54f0316068a47fc85910ca217c47ec2f107850f161e285ed079523ee1f48601047923e6203841d0fe523de47b88e10a72238a47bc53f0a6a23a247ac0830449) (q (ReplayFast.packedGroup 6 0x11ce30b843d0d661b243ae876109220ea44cd83c706b611ca222c3ab01b6118421e844495df0b9c17183c8887b0eac21e83c695db0f2417c86a095bf0ab41034a93844a29de043881889170bf42454a098026004405f49c5864613d44d2c9a70e4d257e3ba84f49087210c1ab49198e9e1b5a3e3c921078907ae0f585c48d8f135c28c44df835a137c36347bd90ea0d5a3dbca490e220a5424686768d4b06a435247b585e60f123d6c7070f4b1d541f547a38a0e14141b583028f4318cc2df85268f3f18341ed479d8742134a3ccc3a10bcd1e5e47c88cb081e1fd23c7c7ff083e22823c4c78912be1fb23c4c40b083e1fca3c2c7850fea107c44b4785883a106c3f6478387ea0fdc31c83148efb138c3084769856a27123b1c025073e019a042c085147d1d6e1b7836b07bd1a7632b89a48a5f18341ee452b8a56181c29741718d3a1a8c37987310b1e05c23acc2b112310fee42e83fa8e8b185c3a247118c6229da1c0c38114110c5e1c0831686270e04189431587020c52187c379061d0c361bc830c861f0b94187430d85ca0c3237ec7110df91afe38886be86931d8c1a440418ec60102001c76300051af63b186bc8d4f1e3c35346f98f4a1be237ac7a50de91b4e3d286d28e3f1e9438f472f8f6e1cba350c7b70d411ace3da86b28e371ed43c441678e36059a007c71b001d1bfe38d86fe8e671eb439946f18f7a1bc2361c7bd0d851c363de870c8ddb1da437647558ed21d52395c7690e551b2e3cc86ca8e831e643cb47398f321df2394c7990e511bbe3e386ee888b1f1c22246c78f8e1b1a301c7a10c051cde3d186028e671e7c30146f18f3a180a2b3c7850acd1bbe3c18566888b1d6422246ed8eb611121d7c741075d0d8639b83608d971ce41b043498e660d220b3c6f102cd1b1e37681668d871bbc0b340418d960102359c6c300811aa63638040801f1acc00740038d52000a353c6a70005282e3168a0a8d8309dc3604a8787062a1a545c383151529d653d8a9294a3004c528479b8c3a1e6a52bc4b914e929561748a5493a7187452b474588061d12024c04913a5251e008894694ef101456f43c18bda0f022a0c61d0a810f2e30b83ca94d715645354a6f8c6629da4eec15913b9258642e8960941b14d45064a318c2e28c24cdc617133518ae10c862a92eb00a44ba49b98c2a26e20c1c0150305061600a8184875f0b9c1d745b186fa16c224ac37b092912461bd849089270dec24940218022008200fc011003d0c3e00b830e861b005c186439186ee0e4204fc013013d0276009809c94db0e14537472d870a1cb21d2c37f07490e8e1bf83a28b8b0e142e244ab870612aa256c383095912a61c184a88b8f0e142e341f183e229b2575c39d00992ba626b851695cf219c29e885895cb0abc16f4ae3893a1332570c6390622149a56fc3a901320fa2364c6c900811a86350800295bb1ebc49384f88e1f1c6c387470b8f8e1c2a4d9c06113652b6e3df866295b3182c2944ad78162093256ac49d15a70e6c21384ca95a3176433c494d8f8e2532567c0a1077601ca4a7c94f0cf52b3620184190fe52b2e31e80b304992b26125818712852b1e346867f11e12b162de85e2958700a406b4ac18c1e18342bc4abf86ca0dbc2f14abd8b3e142a133c6590ade099a55dc2170742178a55cc5430c85244e4898662956f16e42f04ab5882a104c44b4ab38b3e05d42854ab18b7e19d253fc38306fe13421fdca7f10c10fd61fa860907f52abe04980d08d931e3c3644aad8b72283c532476d8c421db2555c41308321fd2554c6250c4e211a4b0c96110092a9e2a68aa58b721792244c0eb09112a8e2da859b0bc529fe2138a7e954312ec0ad894313b616f433c42a78c6a127421382a70ced2a7e049823e878317f41e084f4953b06bc12d4a9b87520f1a4ebc24d0496029c4eb4a998aaa142a54bc0a3019d2a560c3824a952717942f3836f0ad20d5a548c449088e0fca547c36906ca0ce24d4c2db05c204944d44a8d855a0aac0264a7f8c6a12742688365073a241c53f4a8b8972128410385e29513276c2508678950f12ec25082df150b08444d44a838c6e19e433b83850ae6092c0c585c495030aec15e804c94ff276c33b4a7d8e9e1e9a33dc02300cd19e633d86050cf124761a7891c94f70e141bf85e494f30ea41f5458d8b221634471448386aa120a53bc1890b8614a2245c5530a051216245834d090929d631a837f07360e5c26183f3062a241c2dc867294e713845324a7184260b7a537c4e109c6171a536c575036929ae10a8a69804e068a34ec7b50d3a000a533c09307d51aee3d286ba931326241e14a658c6616e429340cb80b6032c01547358e6a0d22531c08907b929862b485e494bf0a2411449b18c120f623e0c24f049a07cc4d847718ee2116c3cc87c10cc529761248191044d296e147822094b318141254a578752100417883c9136a13ba52ac4dd09be2452498c251052e086416889311491294e2fc83c694a302543524a4f82ee141a526c17b049d26161788984949718041e349fd8c36198c4fe83c694930264318823c948f0c2c28c4a458112232236dc7ad0db51b8604483da8d6b1ad437046c58d8a0102521c4d70a2929060488224947f02940394a3d8316092a51dc69911bd1d1631283a90c8626241e346af8c3a1d1435787a90c86) (ReplayFast.packedGroup 6 0xfbe33f886d0d22215434688690d1e218c42e83ef10ce175c4ed83a107f5175e31985b910ba19d4483839707f7153c51143ef87f6217c33f886d0d22215434688690d1e218c42e83ef0bae1edc2de894314e11ede2eb86790bae2174250820705be05644a187e904aa20ec31b8a948baf217415782b113b620ec4a182550fd210bc011808f01ad0fbe42e868f10c61a34434869110aa19fc43683fb10be143447f886114962164185840b15ce188c59e86430f4e1ea43d8892f0e9e1eec39587b7164212341f383a70bf2198c22d83ef070e12f45c5832087df217428688ff10c2102c59e86230c861e9c3bb830b0e9e0f9c2fe85150a32078c1d383ed0f52269c49787cd10ae175c43284ef141a0bac17a81610d421bdc0c183df046e0fbc04787e896430fec42f867f10da1a4442a868d10d21a3c4318b3d10ba19e414a82af0562276c41d8943074224f4268845b085e198c3f485fb14911ede1fd885f14961ec439587a70eee1d3c42e868f10c61a34434869110aa19fc436850d11fe218442c830b08162b9c3118b3d0b5616f428a87b7128613542fe84d708b60f9c432848d0aaa133c1c385d316ce0c822ebc85d171a2c842ef85d70bc52c8642e8b20971b126423a8679171a133a525c85d0d1e218c34688690d22215433f886d07f6217c216839b1496132c26984a11286081c2de8b9b8ab21792564ca0d151324443214a4b8d1a21a4347886307360fec42f842d10ba1a4442a867f10da11d455084d10942081c2ac8a7491ff18d424e842112b60c541cd84d11542132a1fdc69110aa1a34434821307f51ede3d387a90eee1eec28a85f70cc50fee47f867f10da1a4442a868d10d21a3c431885d07f6128424c849d0f6e0e6c55385e50bce0c5c2da85bd06ae01341b58961804e0cea3dbc49d10c21264250885d0f6e17942de867112860b7a4a2c7a714611ede42c8403167a21741c383a1072e276c026890706ae16f42f086750b3218cc432886715ce0bc426b830b13490fee47f867f10da1a4442a868d10d21a3c431885d07f61edc1d089db138d1ede1de867f10da1a4442a868d10d21a3c431885d144617942f38867062a16d42de8943099e134422d836f12c2241c1ab84490f6e0a54157866f10761d643118859082a0ef459e87e9086e01e412a83fd1462024c3d387a9125e2484525823c8f6f25144f3843687f723fc33f886d0d22215434688690d1e218c59e885d073617942f385b50b7a250c57884d108b60fec1b7896107fe10cc1d489070fd201e454d89fd0e8617ec497874f138e0abc337883b04aa1eda47fc67f10da1a4442a868d10d21a3c431885d0bae23fc2ac88588baf085c10385d7151123fe34788630d1a21a4348885515921fa40ac82e1051e20142378415063214cc1de8b3d0aaa153c4328867130a1dcc3b786b10f7e2e6c47f4b9d8f7624841e18b9b8bf2198a564c67f10da1a4442a868d10d21a3c5648862938f0b7c4e38678959314cc59e885d0aaa084c2a7886510ce26144d387a91462095441d8637055e2b225ccc591103d2e5e14a812d05bd2e56022802a97271ad406046dd924e1b725c8c30b07d92e3e3af8492971b0ac44a14b7988b62de25c5c2eb07b12e2614789e08e0b18bc04c840d06162e241f586010bfa08fc3828518971318bc3ab87530e121ce411f85ff0a310fbe04c8a490c020fba5c3c60107d52e163178099061629e25c1c07b0d41269627789a506412e06270818c96ff24841e14b7d8e721d225bdc11b04992de617583de96ef062c18b46cd81621b325bac07507b52dce17584ee941f18cc2dc8a0f0a612dc603a83dc96df01a41fc4b6d86d20c1a5b5c18b049d2da606a806901ad2d9e175850296cb0ea41f34b63864214543bb872496c30ec41ec4b5f8bfa14525aec4e50c212d6e2fe84f696b31dac26b8b578eee14525aac14f16a708441704b5187520f1c1f389210ea12d3e3588706969b13bc5a5c9b507852d2603a822692330fa448c80bc968f0ec43084b45826e02f25a1c7550efd2d061ed836906092cfe270852c967b184c43547338e661efa38ec5f307521464350871d061907b60f681b484d3038c1344b2594922c943884a19842a2862564cac905bd2cee0b9828904452ce61cd83408e0b1ce43824aeb899a134c2508aea8a5f14bc1b4879e966f0eb448a4b358e62123c3544b3384361a82598c5bd093a250c2684b2f893a256a596c29113c12cae107828d05c12ca61478224964f13bc2fe83c296370a3458d4b258eaa1c1a4ccc40513312a6e2028a9a8ac315844a64b2381b204bc079429f853e0a743544b218b3a16641ab4b1f8f7e1d1c1e243298652177a58ec8970622232a2dbc5b70bc52c6e16d82e1041a276a58cc21d09b61bc258bc4d909dd2bf610c809515f926ee2fe85188f0f16d432986728b2f1cc426d86a282f305e44dd43498b2e0d243c34b1587560f0a589c41f11252c46147828d10012c3e0438810961b0b9c17183c294132824577896e961722ac44587d912dd2c261db8610960f00740614b058b5a145256fc2e115be0b6a581c5b911d52c06267839b113d2bfe10c825c95fb0a7c11e4afb855e092a57cc637055e093257bc8b706ad2296452835695eb0e5c2674af38c4a281a578c39b099d1d76049824c86bb0d741e244918e5e0d6e1e3835b0791))) (q (ReplayFast.packedGroup 6 0x2ac2620c4a7009930fe32b8268987b05540a1804c80b30164083490f8a9e243a61dc655094619ca61cc0a501a530de0c4804c986b0bf42834c3381a2035c054802300991e460a4804c8007000c3c8490194322402618c5df00cb01942f04c2f8caa3052616c04d14b62b2a615ca5b13ad30a614a85ab091a19e2613c0a700992c4e535804c95f7062c57d45298b7214a256cc419162514a62a78ad8870314c41c08528983311d460c4c258a9e308e2dc852a95b32b64512477d8ca61df2610c4e10c21307e60f88e30a86227260fc5450a7e226233ec6530b6a19f260ec1870099306e32a8c150a0d306623d8356982f109c2684c1586020d5a609c5b9144930462dc854d0bbd303e2a68a64981b195c3084bfd94b619dc33a84a717c316f40264a7f920a29fa5e4c8d7130a23625d1c5b90a512cf63298af6950b18b4469404b80962a12594c04b17912c6e0258bfc95bf012c5d14add80962f8247fc04b11fd1ede02587b68baf012c2eb48578096215a550c04b163528660258a18951b012c56f435780960d5a540c04b151926ce02589b294b7012c54049e9809627a24edc04b13b528f60258aa09353012c4d449d78096275a3e0c04b0f81081e025820692a3012c4a849438096250a152c04b05491d660258758809b012c026490580962412369c05f00ca068a04fc6d3013d26f631d8a3c916f0954524404b809622da45dc08f01ae00a4459c3b51681012e346804a915b00ac0ce46cf86160f9a03fc6a70d9e01fa43ac08b14b513fe05180d287eb02941fa404b809622da1c2c17314bd012e348804a86ff0f7c1ed84ff06660c12025c04b11660dfc1c288750426178a2fac17304410d460488b28869710541788add0c8509064d38984831b135c18589bd1309012e459834b06a22f04025818d0d220a3443a418d8d2221d40b98240809722cc1a583511782082c02586910cfe21d445d828d1679012e105838506fe17942a7804b03190d4e286818c869722cc1a9834b115a21d42fa85a6915b22cc1a88c0d115a1a445e94c0d86a60d2c27485a694f715540bb89c68beb15541098a7a8483271c110898d0ab2032c5954239848217d411c4c0b875202641f54483869e120a243c34f090d0d9e2f283670bc1302618a83fc980f1eac3214c058b3216d42f14aa58a8e2a92601c54316430bc420a8b2088cb11941e24c018b6a19e25ffc0410f212ff617082db042e276a5fdc59117f30bc45e14bf784260b825fac5990a0928561dc8a148dab1b2436a809e97a716742cc8af68e031c0411e4bc18b42166c57b4b7b8046033a38ec2e70e392cc61c28b308b5318dc5bd45a38b460d3c2d4447386f611ca38ec5fd0e392eae3198bc087070e0c5d54bc38c362f0a2e6c53b0b992cd61718bd29643187459048fb8c6223ea575c37b166929fe53f8aea888b19442224b5f8c5a2d7a5cec61b17392cde1738b36970b10045c24b7b857a2dea556c6331559137e10e84de930b14dc4c24bbb8c6e2eea512c6351449122e2ce848a95e7100c579408587720212024c04300911b3631e86cc8f4313943d0482990520d5a582c6050c0e07bc0fb85788e470eac35587230e6a0c345824bb388de2eca39bca490e121cda5bec4d70c3a0ea4185840105e214645be83c897e7160c2d84b4583fa25ba204c09908122d125f8c8bb06ad2fbe26b853709e12fb629d830b16bf1d3c3bb8b5f07d52fae3038504967f062c31d8b3e97d308445cf4be785e20f22196c3fd065a0fda5f2c5570a0523fe47f8b5515192cfe2a58b3e97c7011401589ac97c32a34565804c91ff0b6416d820311fd2f7e03c84108d8f14dc36346ef835e1bba5eec7bb0cc52f6e1da83de97b30ee43084a478a6e135c5234bd7871a0c9a5eac2310a312f4e17782f512292f46127812504952f3e33882de8d87086426b862f02fe06b40b585190d861de25e6c3eb0eaa180a2d6c5ad179706bc2b34bc985c20b6415888fe978f0ea4237807913f902e605c83ec978b1d543b94bc38cc61efc3a3876f164d2f0653285b906260fc43394bbf88ee11624c2c61d13091736178861d09ae26143b589a50eee173428a4b4196820f725dec819010e089a5ddc1870576092a5dcc62d0bee17e428c8b4396860faa5dbc5710c212ed61da806907bd26ee4dd83ea9767192c4fe4bb186d60c1a5d7c2a305b12eb615885bd0ce92e8e5468ba300990e0e1c283830ce52eae02689db05be047c33b4ba98ad2171a5d3c40510f12e961838338974702b41264ba1805206925cfc027034906c639881b10d512e6624c86550ced2e362378a9a80bb067c02e81a09017202c1ab4b8b90da09ec40d4b098caa18d45844b6784ee09721ddc3bb00d611624c0c42d13012cf615782d896430f242fe84ee95cf05ec0ce459789b2165a4bbc0a312ed29ce3198a72958b0bc420a86ae936f16d44db4a738b860ac433a4a4b814e0352511c0d70236034a50bc63507e5077e0ef81dd0a2d06de0eb81d30b3606da47fc14f11fd271e109819e920f16cc272852891ff04fc026485d8736179242bcaa707f6285a41dc14b05c11f362a38a7287f716e43198673025219d21f7c67f10da1a34434885d0d1e218c1f7857b0d220fec42a82130f6f0b7c2ebc9c71286130456243fb8af6215442e82b30562276c10389430f3215544328b1b1731) (q (ReplayFast.packedGroup 6 0x24f201bccc9006d1246299830909aa143c53288ea8883302433c8aad0b6a16f44758af7120a2e1423b8b0082cb123433883e90e9e1e9c3218533122d044622081110aca0594249875f1706124265cc559122d2bc6578843709992d2e32187a9169614a44754bbf9732127431a867303ee16d415f890502462b845df8af6973318d44f38b9919722cf2658cae1072e26cc2f14bbf876e2efa657c36f099d0fbe1f7886a96771a444284af58ce616d41ab8ae188fe2bd23b2c27d167620e2009c0790d6a004c06140518c2e150c32189111641004e03c81350d6a1ba464480f301f2014400942c78d120b1c18dc69111e50b1e163831a8de314cc29a854315c223aa0f8c1b903e11ab622786108637330434b831a88e7248430b86c50d5a11cc5c18765043a124c32884410de205941304c0f8b5616e457488ea86371a444778caf0c6e189430b84051986182c32a865315ee332c40c80791962322436b86d90dbe1d3c49087b114f2266432183090636227c24588e5181e14d44754ccb99861a446578405052a27ac664c6530caa2bdc47786370c4a185c604848d0cd212841268093140e1d3c3d386430a6628641b34cc38d2232bc312840507520a5466188190ebb04d403c86370cee12343ae891899871a446578295016e00dc4f54cb1852a1d7201bc8ef0c6e0f8c1de8cb3008605441d08675173216d457b847f006e32c43ce4caf8d22214404c86250c2e101466186070c6623ac657881900f2322436c86df12421ec44cc864305d614cc29a8a4f11c932be3488851052e21ac14a8cae99871a4414b886b197e026420282950cee123438887570d6a32246614cc787560f1a662c81908fe2372660ccc1052e0a5434888d314a62142661ccaf1031330614a8691198227aa3e3c7c70f51330665f89e711a532fe32b886a8a3b147428b831f06191f5645387d4997b026448c4cbb8ca619541ab4cb9893a30261cb847f0cf2133c2de8904854f1274302860d054e302265bc37916ca229a65ac559086d32ce33b867509422f82658c43718c728646314caf851630fa444c06f13c91f5644487d512dd32b6037826c8aeb15d40f6407180e21842376c64908be1bb264dc21d035a280a631c02700cd09fe32c8c9a84e3318c13f8270995715542f04ca98806105444a4ca78b3a32962cc8356992f0bf464b49cd8ab2273258ac45f1629273601489cc994719fc4284ca196ae1e9a528c23b047a06040bf8a50993f0ecc3704c9d85f60d5a307c60f0dc1326e2b7826a993308645244c978b3a142a359c6b30e760e425c3c099125e1d3c5c34c6b811231aa5c3cb871491325604488b299271ddc0bd8a4697eb138c5fa4c7d80522d02630c53d0a6a226200bc017002a14623c9c08301a11bf637e879296d7163c2774013821e004a380c63b16d50946128870119110d7e1e2835f01f11bb61d586ec8e470ea43914b4b8c3a3182007c077001d16b629b8b4a8697150c1a5418d8c5a06322bfc57f0b5930ae31b8c2a8e4717cc3914c618a6e31f2505cc6114152f363168bcc8e6f18c439b400f85ea003a5a5c61d16950d2e30a834a96b718745ad4c518c5a31422cbc2e90b2d308631d8c2097fb18dc5fe418d8a6e06325f6c62d17d916b632785ac98db18546364afb8c6e2bea294c6350a512df63168b7c98e7185c6394c758c5a31d2627c027189d291e3168a46981b18dc6064b7b82aa2dea637c63d18dd2aae2578aaa987718d461d49e58c6e2792558c6331561324614685f486db0db41824c8f80460672646c0b30099322e599823c991304d403c80bc990f05dc5de4a278c7a289a62fc56b09cd299e62f8226946f0ea451b87430d8f0c2c3a78a670d8d32162008a3695c32b8444f495f85c60ba4277400f806205b400d800f12bd320e2ac8a19173e061c0cf4c81815a03840394b9f8ab228645cf804c98fb0bc426b870d134e31f412d4c7f82d2254a63ec985037a13d263dc25310a1293601180d68d8f1ddc52686c698f311b417b83c2930715644c14c77805213fa63ac3a908021b3a5bec53716f931ce1d48403078d1b5612b87fc8027004c36a4c718b3e179a637c3b901620fda56bc5590bbd294e31e8ad68e7f0c5436645e98bd2294a0f0c1e10a2d1afe35f873e9557107455587f097ab1cac1924bcd861614dc26b86f1179a1de45ea4c6d8a8615721d7c6ab075d31ae1138177168131a60478c5701ad319e1828b6096b71dbc3a38b5b078531961d383f2948714d452144f98d62180a069c0830772029406980290f0513ce27985eb09f1318e41b8275103d318600980150471317e0b484f498bb20c4178882498b70bc44dc4c5989fe315e0148c55811e22ce11381771165314e30b8615118128de30e8a3689ff020c27f4c51940e314219ec2ff0aae0cf2628c3ed0616224a627c559073e0cfa625c2ff0aa60ce23e0c63d0156034c068805b0f8128ee6258a3b110931363c585b098971a1c344887a8d431a8437b8182989305dc5a447918c261854472414980460524067413d827a1e4260ecc1d04912d2e26b82f1169613d25e8c30b10112406009801714f21f52064c18b0c76093c5e880c91201031e0ce80c707f10c8e1918a05003d3106620867693d71a444f54c478d221a5c4774c4583160922621c39f154d272e05389ca95b711bc56d4ab18ca6) (ReplayFast.packedGroup 6 0xe7c48d4013802627aa016c5330c85006e50c85e280271a5c01b8691003623bc016860b0c8a19543298cbf15ee004c469803511d6027c33686f0813f16e431283a9083201e409a8679091a24640498c44806b1a444698397111e22d43ef8079077a02dc01a88e50916227c21b8a310a7a1e9c3a2845b0e9e04e426540358c4a0ea430b841900f204d416384d70a6a190c3d387b30f521ddc38c86b512422c641688c890186110402981df012e1b12009c6910caa194c57b849d0de21a4432a865315ee32fc30b84190c6e08b44758623006a004c2bd8bd306de239456a8535113e190c488898480271a4447583e3111e22d43ef801308b60cb201ac49d14b60a9c33c85bd191900b601b869111de185c20c801b00f200d44698625013e010c1d08a19005a310c552889f11ca150c4c88c84805b00dc09a801b0c6e1a44477803511a6027c0218a19074201e4475831703b60d7c0b28c730e8a1d34299853d0dd2179444f80f90ce2009c627802d07921314033416580f2106434888d307420b1c09a86170c4a010c50c835f06ea0ea422d846108da0f2433881650bca0b442998c070e2d0f261d088d30c4a185c20c83bd016e19cc57884cb0ba2016c21b833b05d6266c49087a90c8614d428088e482cb013c312888f116a1f7c24c816515ee2f0404b855b168a20da1bac57b0b3a0dac47284d70a6a274c44f855912c10d7e1d0869111a601e41de80b70f32178c29986710e8a116c65a84ca83b700dc34888ef006a234c31283a908321d7204fc63714b632ca01ac0370d22223c45a87df0c2e106431b822d00f204d416383e3093a279c5128c1317fa1e1c15a85ab11d621ac01a8af70dc6116c00985d1013e1ecc3d4871912420b441e386010bd2076a04fc8eb077a13ec04f41db826a0b1c0ed409f9462227c21380271671004e311841900f204d4163835f013e17dc00985e886bf188c30b841900f204d416385ff0c020f1c009c7430e9a1ddc38c801305a2077c0fd85330f31027e20c8079026a0b1c04f837505a21c54373892106bd00d634888eb0c46185c20c8079006a15ec1b7859d15aa239444f84d70a6a0bc427789b500a100d61ac869111d6188c02783e3111e22d43ef841900f204d4163832d08b600d404f85f70c9e19442f487310e861d3438f87770e321ad400982d10186077428e40358d22223c45a87df0c2e106403c8135058e00d204fc04f0c2e106403c8135058e0dd404f82d086eb185c20c8135058e07ec3cc85330c86076e3d381db0f650cb61d088eb093a185c20c807915aa24f444f831500ae28c41ba87b30f520bac35a892119120f2404983a707f9076e385801303b6096a01ac601043a0f1c3a687190d6a1ba400982d1018603e40fe8005006906c61fe832d0629027e38987150e2e1c2c37386db04b62c8c6448921078e0eac04f81b08dc7304c24e8ad50e7d006e34b80370036144236bc49906ad14463488aa90c2e106416388d3188e214404c8c890dae1b7c49785650f6208e4184864302f614cc2888c2311d5006e00d84a58d2223ba00dc0370dc62cec31a849d0f0e106403c8135058e0b0c313869110d6086412880930036183432a83fd07ee2bdc21386f10629006e4358219111e22d44f38a25182616f447584a500360ba444f46e3967600dc34883b78cae279c4f483a1182623ac51285ab05720ef450c83b71206227c56a84270ab2009c37149038bfe189c20c8a310a7a1e9c3d987770d6a145c11a8c88876f223c45a8627093a106403c8135058e0944049801b113e2b542138559132a0edc53a401b8c4e106451887a70f6624bc35a801a8de30e5c2dc854f06ce19e42ef89b3195d006e00d80c28dc729d42f3834109f72c2427d8bb0806f095c01b4631876e128c49b45658c622e1a252c11d057d1246252867688e71e1c1ab42e98736127460b4139891a31d200dc01d0036294206fc6310c36037a088c6570ce619dc2de89e9120a159206fc64b080a0ea41f18099043208f459287370e061c1c1bd82e90e1a24843aa825b04ba24040884037988e2a4c06f8691045a18dc05b88190832185c145886b052220dc09c8a77044e05a464388e50c4a0ea45dd85c913d6241401b82bd14b628641d0831f0c861ecc3d486ff092211cc0fe81a9038e07142bd802d0f3219ae0cd80668923269c1d08b1909b6191427885650af6240a239c6170c4a106418f86430f5224843d387770742013c1d483e3111e22d43ef83bd016e110437b86c50306025c6078165197210dc268444197062bb218fc5330a6a2c0c48b4139988e2eec4698c2d0c6e27ac482849d127a2b842b28477167904c62ce85530bbd037e348881905160a4441b88b50fbe2144447886b188e1a644f582190c4e185c20c8819058e1a24161866b11a60ea404c8a49164a1c0c383892f0e1a1d543d383eb0c86124439b8651063e04c409c849308e61d7c0d486e301be096218fc2c3058e206420c88b50fbe2144447886b13d6311c33588d304322c942468a490e0e1d5404c83a90c4e0fac1848617125e1e9c321853308821b7c381870d0d321a2449880c103fe07f418f8473113e04341cd8a01057d19ae428886b0432189c30b8bbf1732127430586450caa194c3358af7196211fc5708bd315a62414472889f03e61bc45a54a938d222a4a2b2caf508ee)))) (q (q (ReplayFast.packedGroup 6 0x230c30982550c4e086445787db00ea03bc44d842d0736044422d86630cfe1ee4476892f147a22dc2688295150d04461cd842d13021e7c1ed84cb1286051c3048bad03b503be03b85910c26192c2a182690f4e1ea438589a70f76198c238846301de165c130811109dd073e0f381cf11d51a96159804a839f073c4b488c2839f073c40a86a50cfe23b45aa89da839f073c03c846f0832016442682550c2a189c35282950dc61b6c32187a70f5224bc49083c7078a1804178823b113605ec53586e78d1a23a2371c4e90a6623dc2a1821311361a3c46c885d05c207dc4a146db93b606120ccc08b10ea0b840cc8b551352033a352c2db05b2012c0a388d904261a54474469384060b6233ec61504d1079e4bd88e0839f23d43fc41b5839e079c0da4501850a287414289f680b3016447544fb8eb6169a0c2c67f11d9016602c867f0d1e1a3447688d9030a23a202cc87f00b2230c00987f90a0213ec46c8bbb18562544336c0230bdf020c54b45298146279202cc50100b225aa28ec77d0a230f6c1ee847518291406476868910fd13f634788ea89f71a6443f405980b205dc0b98969076a0a4c4f28c0d00de15dc3b4448381460524615448180320c9a164c2550c4614f418582c888f3269c3dd8a2888832de427940fb8c6603ea0d0c0290aa206821f8c4e114650f261dc80a507f10ede17082d902aa0a921bac64d04ba280c06c86a486bf081c16f434d875a2cdc59a8b6a8227291c4998bee813b08fc11d8113013905964ed816515750cce3298bb70ce90cbe2d58b56865b192c4a6431f891a2e42172c3f1062501ee03d87b4859b192c5fd42c981321d3c2b28b5f18520fb2163c7330cc50b161cf85e485330ffc4ab42758c6e092c5358a5a84e301e4204426b883a190a134c41f157109163198ba2843719fc441415f869a0d542d340ff814226fa07ec55518e101862a78a6480b3024407f8bdb0c6e024411380ff00b213f41da813c80b3024411382250c6e03fc0af82fb177601841da8c8107b60dfc0268423066a10b419780590316063c134806701fa25f4135824506ae19f45414059849e068c037805882bf024411380ff06da0c141b18061043504f61ef877d185e1842080c2711106208413c885481ff0ed424084790c6e04041ab80fb01fd040624084790c6e1df41ab40ff8122290407f848108f211f431b8c8106ae25f432980b10c2209a42b8867281f7194c5ae406181220d4431b8225177603ec080813d120a0ed41ed83df12fa3204058815f0872018402d833305f6068c122818b04d22a0c135867d06ad09ae32a845884d312a422883551269086e31b810700de09341278a5b031e064403341dd82ee15540d2418584262b945dd89428273055c61e8a3a813f1894185853d0a3101fe20586230c2a04e4523407186fa2ffc2d8400793d60a0434888370d22311c13a88d3081e214404c86270fbe223c00982c3016e01c40c286430f4e1ecc04f892f0d6a09f416682c5018202f45248007043601fa0c2c69111a6103c04c8627188e17b42f7879102ee15545fa82c704d6227c13488eb06160fac3ab86b50e12292416480c1053202f204fc691188e09d4469840f10a202643d3892f0e9e027c09681350592206452488fb08fa0864246886b127a0a2c4f48c3e813f1ecc35a87190f4e24bc469840f10a2026431387df111e030405e80070532027c524823905a2322c10d81dd03fe1ae437b81850616008214cc0070032189c45a8295052e0a6414d8cbf05ca0c6421689471306013c18b863319650b9646980990fbe223c45a889f0626007435486c50d462ccc11f817b02fe283c475407184ea14cc172842d073601c450082c711ca0c7c29a89cf009a23ac23d8475094218cc3c38af6858f05dc16342e5913e0c4c29e854311d61f3447242c7885a0e6c2a4831718950a9e17282e707d509d6210849d0762265431a810b0f0e306413a8ad50996046c18a83a1186e14a2140c01304ff1a44463427588422b8a038c559073610b423e807082eb15640ba82ff157909ce0c58c2484d7182c60d42698f9a304c18942518d2623120efcb5f0ed50596338893c822306bc0d68b34821710845974071940229fa009c68900e2004c085886d04ea23ca085c0710d120cb440d8765002501c612b80708213086445b4071802601c432b8271021221ac0ef80128213004c038865704e2004c084811080e3004c038810b022221ac139881882230a0413a88048217004c0388691103209f441b810b13d61a5c038869110a2189c40c80790c2e106416388ef0222322412886d90dbe180449087b1078e116c2888ad51826227c51888ea822301c434888ef103202641db88d282170ad444489ee80e3004c0388271021309bc4f940e38c8624ec45b407180e22cb4009826f077a021c071826904d60adc4f48109090606d2084c10b00ae0422038c01304de02dc03886090c6a18dc04382a680e3311c00983bd016e0d7c0388375086e09bc61f89e902ca0442038c26f08fe11dc1ab87870b6a128425c801b0ad601c413f4375802609bc61f82b7120a1e744f4435f893a0442196c01304de2782153c0e304d201cc15c80b483bf09cc0b98bbc80271a24009831a83b7113c25641658ce232e209cc9650c85027e428856511a500de03c861b1719004e12b8012806b) (q (ReplayFast.packedGroup 6 0x84c0d187630312276c4a5804c92a31efc3b7891909d2249437b8947946a283237bc8dd0d1a236c109854f0a8e241434e836713b6169c2b6856b0ec61bda4a2c8dd0d1a236c109893d0a9e151c48285e513b60b5402f80d69287116c46e86130d1a236c109893d051e204423788bf076a109421883df0626225c175854309de135426b802c927b2c6c16c815513b50ede14283b6927723743098663126a192c346869110c6236c43d893784260eda49ac8dd0c26198c325869110c60a1443d44f78f76269c46e8613076a0f741ed82eb08b6198c2fb864b0d2213dc431887b02d2265a498c2070de12056492882f11ba09bc13c828313da218c408881510f5236621588d8924b245c46e491b922224664f5887a9223028c48849178cfe237a488c083135e2dec61e8a8114ba033a487c18b14d62a043b4490796123052482c54711ba1a4447b873f10f61954109890386ce0d5a47ec51109c2091247bc6330a8e19d2476c69d06ce169a475c6790ca607aa474c46f17f523861ea822690ff21fc0a1820691b30c441e448cf8a8e19ca461c3ff18ae00a455a88be915f153c295449193b61244026437599360dd244dc02301a9222629985350d3921fe54682d9055630f2433ca8105bd06860c581a08c570264315485d861618b453c8bc51309215e2c688ee909b1d3c3bb89ba9067084433d45a38372168a40ac2a9187d1fe62058a2e86eb09dc1ba47db8c2e106432147cd8ab20e7c4b047b78a9e171c0c5852c8f6b123433347a18b7a0ac433c45778bd2198a286c5fb0c0227f20f3c50d03cd042e286810a83d714340f540618a1a15da016c06100590fc61f8802c81f703ec01641a1834200b2122c245005906c628681b084e709cc016479f944200b23cec50d18bd1c06380802c8f332cfc01640c9819200b23bec96700591da64de802c8ecb14345e44763988600b23aec90f00591d66622802c8e7f2ac4016473395f600b238bc9d100591c56608802c8e2730840164381870200b2384ca7300591bde5d5802c8de3215c01646e7955a00b2371c90700591b7e4e4802c87f70fec01646db8f9a00b236bcb1d00591a7655b802c8cdf1e84016463f94de00b231dcaa7005915262a4802c8c7327040164189831200b2292c52500590c46188802c8b7716ec016451f8a3e00b22e1c5c3005916fe2df802c8b6716cc01645218a4200b20c5c18b005918ce319802c8bb318e401645d78a1a1d622a7c54f0059152e2a5802c8aa3154401645c78c7600b22a6c54d0059171628685c48a6314c4016452b8a5600b2296c52d0059149e293802c8b73143447b45478b7200b2291c5230059139e28684e689cb139401644e189c200b218bc50d062d147628685c6862b143418a45118a8e00b227ec50d0c7d12c6142869c88bf25343d343d18b32177a1afc41904aa0b244a242e9842615542f3426388be331a106c711013212c20f3c1f70b8d076e00c819c839f0f441eb80d6830b0b8416d820d0549059616d82e1042e0a92088c63513b63102085c39f008a15642f28ba9006903be1d8842507b5037e1d488fc812b154c4fc402d805a21fc34888ea80b3025409780bc805b23ac37388eb005a1fe427e88d902b201644678429030a1274131405989fa236401687f9039e0a1443388eb051a20cc147881504de037c47680ef021610bc461821308de226c20581590c960b7c3ac85330aaa0162085c1cf051e0a3401687f909fa23640ac82630942081c16f89db0742253c3ce40ef82b210cc4ee82630942081c16f89db0ce21d8c55f803881bf19fc475405997f62382016c8eb0d1e23ac0c288d9005a23840e7828510ce23ac325828f102a079c07788c30832042c0ed81cf051e2054475828510ce192c46c802d11c2079c07788c30832042c3328059109a095413784b7022219e414a82d301be2afc4678cbb144904460e7828f102a23ac14288670c96236401688e103ce03bc4618419021612dc23786650c26016442682550c4e08641378165052a276c33780df119e044418a892d0af6198c4fe87b9074e24bc4924165839e0a3c40a88eb050a219c325802d11c2079c07788c30832042c2628a70821709bc0b28a3d0216098c2508a8b040e2f3a131c4d10742276c56882de821711bc2bd859d178e27f465d88cf074e289452b8b3081df073c085808901dd05960b28263093212841038ca70f6d098e26684cb0cf20b5c2e985d683cf00b447081cf051e205403a8079118603bc085c10b03b705940ed86790b7a250c16f85d9099d076e25f84a106bd059616a89db02ca24f42ce85990dad042e23d8475096e130c1ab8c0105a63012077c1cf051a0ed4370851d0a22181c30285990b6a15e454582630cf100b602c884d04aa189c0e7828510ce23ac10c828d10660a3c40a826f115e1f6c016867f11da044444d80ef021504461748a3d15a9042e2c88613062a226c20f82690cfe1ea447689210c6a042c02888c2805b073c146883311d616443098059109a0954313828510ce192c10c828f102a09bc18b88cf0132103c5e388c3022200b444d82690f4e1ecc49786b5116e02f414a812d14e100b6309826f085a0e6c0ed866308b619fc4c088ed025a0b5c4a180bd0b7a1b7c42e87b10059076e3e187bf0d6a1eac05f8643003214cc19f41118c96233c2c8840f178e) (ReplayFast.packedGroup 6 0x150c45a83e709621a4433f87ef10e622e40ac854701de22fe33c88a98742276a1f3c40b06f60de41bb83e68e67218c1bd837907fe1084217842d114e1fbc44883130c4a22a445580b9096213ee3d3874f07da124404c8273917209cc42044b18c4a22d430982690d2219fc12a88730e6622e205cc5430c4a22d4309837b06f20ddc25884fb0e4a1e9c3bf832504d21d5405c48a9916a184c1bc8377115214f425887250f4e0c94268855502ee006412b81a5042621ca454c8b50db6225e33f88b887cf1e9c3d8874f0e560f9c19083a705d6298a43dc159011e2aba431c8b510931a344584833906614fc45548338a7220bc2a28890905f05dc2a447338e66210240ac4cd00c6132a408c47b0dc11fe631a849d0f0d1fd621086e0896318b41bd837909611f5e1cd85e68f8712743ea47978d3212723c2cbf702b2051c0ad87ef040e095416c8a8110811d9602682070b7617923b1c43302b2134a1a6c61906990dd613b83748d8f18b436346f78c5e294236bc62d146d0b2620682c884bb18b412e46a1802a1a8223cc61908f11b3e31686ce89a318b43fc407f8a6e01fa1cac04318c505560aa883282630e540984139808a04e2257c555156510d62578434887312bc21c43a3895e0e8a255c4af095512a625784a881df134407744cf899e03ba266c4cd01dd132e26580ee89a7134c077415782ae03ba0adc15b01dd05060a080ee828b05140774147828e03ba24bc49701dd11de23b80ee88eb11d407744c5898a03ba0acc15901dd12fe25f80ee884310840774429885203ba213c42701dd10ce21980ee897b12f407744c7898e03ba261c4c301dd132626480ee87330e6407743a1874203ba260c4c101dd0e761ce80ee87370e6c07744bb897603ba25cc4b901dd127e24f80ee89431284077449b893603ba24cc49901dd127624e80ee872f0e5c077447b88f603ba23fc47f01dd0e4e1c980ee88fb11f4077414d829a03ba0a8c15101dd12de25b80ee885f10bc077415382a603ba216c42d01dd19762ec83110a59143603a8b508a170df41bc837709ae14dc1788b6289f7135c29b81f889631d3c3bb83e70bfa07e212ec25d14fa1fe2248c67f11690a6620f8a2e84bb102c36741f986f20df428a40ef91ba0974077817309220114492829910f607e40778209051a2a840dbc057036d1246492829910f603bc4ed838384120a3416c43518caa12420fcc29910f603bc46e84b11921069e385892f043208ec12d817b034e07e2199c559174103be077891885331a4446e40ef81de0d4432e88dd0cfe237c2a3863311fa084c2a786e311d903be27d886306a20ccc03a80ef0fea0a6445f84190cba2374309882f0a16212433f821911be084c2a78b0f0d3a15ec27b87030705142e1a8818a89f70ccc46e84b180d612c448b438391ba19741a8854f01de1fd40bd818b1092189c12a823b0cfe0a5448288de86a30ccc03a80ef0fea0a6445f841911ba184c41784fb11ae16441a887a909ee2c3a1a8c4fb0706218c46b853506a21974109862301de1fd414c88bf0fb609545d7884889f70d444bd4383905e237413c864b06660a6445f861311ae16441c184fb02d22834587876f15b513ee1a8865d04260ccc0ce89c70ab20eee06582e0870714d446e882f066601d407787f5053222fc20c86130fae05ec58784d70b2209e4325846f09ee2f0c5fd89fd0cc614343bc82f90f861c740d6816b02cd0d46199807501de1fd414c88bf0832197446e8613105e1f5c137821f050a0a3c43188110c9611bc1c1835109ee27f43df87790bfa1d1c3b783c50776235c3b2853509e20be444b816b0e3a1564242c17b138d0eee46e8299117e0a3c408846f01de1fd420c833300ea0e0c1a887bf0e8e0f14175826f050a218c3258bc71196121410f865d0aaa141c5fa850b0c1616741ab83bb0946245a1c1c333043e1974109882f11ba15ec2c888d70aaa14145f5860b0cfe178449588df0b7a0e0a27bc7bb12420a0c243c46f0aed0d4646e826f051e2044237893486672e244088225044e237414288630c960a6445f846f105e0a0c07787f5083219740b4817711ae164449a8bc70f7e1dbc5ad8a0d05d60bc42a786d7112e1f3433f88df13b61b9a14cc29906a2204214cc29911ba20bc2c8896d11ad0bfe1f98679062a151a14cc0eb01de1fd446e80890cfe237c19983ff0f2e1e1420f840f05320ec431a848707ba0bfc64e8a911612139c36b433391ba20bc14188dd0cfe237c4b683330f521eec4d388d70112184c1da896909ee24d437b845b0a6a135c5b983de8667235c46e867f11be197407787f50c260ccc424862704aa190c13485330a6a225c10989050ec6276a199c0890cba18dc157896b0496084c5dd83b503262b9456f833300c613ec2f3465d91ba097634688da81df020c41788dd127e235c2c8881511ba246416189451276116c07783ff1186035c4ff881108de255c45f40ef902a251449d845b124a24644b084e91236212431388dd0c2622a43eb868d0cba236c10983b7127a218c1478219102211bc23888bf076a0f7c07783db05d6232c4a186f708621dac3b989a7112e1c2c3bb872b0f521fe4523830b045e06041908a0504ba03643594945924a24643df876f12a2251c4a2432d84320cb24b2c1551499258629985350a8614fc44b88db0052))) (q (ReplayFast.packedGroup 6 0x67a1f9c49d07e5075e2d58b5e83ab075c0ea805709e1183e1ff860e89e30474391425184a2231a187c61509e2283426a830e84a3094448588768e4b1a3446242dd82e60a344f8425185ba0942307caab0c1d06de1058173051a2a341c18a81055606da16ec67f11921a3c34888770e4a0b723c2c68d118d1df60a3815b00991d9634888768ec3276c3a5c67f11911cd61cd833e8e670e84077473185be231c397c68f02b11cb61d084c910cd1c960ad8b2a85bb083c4ed8725051a0b72392c20f028e01342de87a10932130455185e30b422292391c1ef00991c862ac87d68def18d424e86768d9328642f242878b3216744524185850e061416c815b05490d162e383448d8b023c5a044ab88a612aa27dc39b0a9a109c188849309f6134c54783068927056c0a38764861f171c308405980f202643888a7900b2124c18787210ec10f462d983d08d8318cc46743758d461152012c02506e90d36012834c8d67009448a46ad804a1aca354c0250ded165e01285968d3f0094391463b804a2cd22ffc025166d0a7e012829e8a3700944b74349804a0d22289c0251411142e012869e8963009439744a7804a1cd2248c0250d91121e01286c4808300940204457804a1cc222ac0250d5105c6012817086fb009452a437b804a282a1bcc0250d810dde20a8642868f0e5c26942fd85fa2f921a2c18b0ef90d0e12a87448657056c540423590fe2a32101c5ff046a027a0fcc27b090d044622a84570c2101763a7892f0c4e106430b83a9013225341f58513047d00fe3f28013104100f60bb89db05620abc1a9805c807705dc4c3402d8422012c10184a711d60442012c8b50d1e12c4439832b068e00ec01f8343068a00f4311837906f60094451802d114e100c5b287530e7207e45858491117222d40bb83771122155c5f489db0d1a22c4109839b05be2804057c147009900b645a802d015e2244258887306ef0d1c01d803f06860d1401e802511460cac31184150a162c2c29e837d06f20ddc3a588b114f6084c0bd81dd0a3600645ea877e89631a4445a40af916a12c421388b5093602bc4ed8896815f109c24d88b5092222e431a86770cf218341fb80af009a16f442440a9884e00a40ac80d505be02a4025449b873a056c07744738eee0f9e3d387da86d3109c637432b916a21241f3802511460d1c1a28343007e00f401d832b07fe100c20984150faa22442a6839b09360c1c1b4836b0996134c2ef85e7093e1cb2195c8d706ee0f9c45586ad1122150c01288a305e20de419087250e9e1ccc2ec863b06560e5c2a384728e670094451837b114e189465b4473893a30ec23946ad8c76148c45a463b8a9e22d4348867f10e622e42a389728c1f127426545238d1e0e6a24dc54d004a228c1a38345068600fc01e803b0806104c24d87d48a43128433c44fb8622109c19c449b8622109c228c39b06710f9e1f384e1004a152c0bb87a2889f152c0bb897b0ed2062c169819e87cf124445c88b50d1e1a44346887311620e6c109863a86571a3c45a42fb8bb22362139c4291429009645a868f004907e629a81f883670ec407d84e1120d00960d9896d1156009429988330a8614d44588891073609cc2d985e51432128446b427384e60e6c21681b30656179450c820509360bec64e8340865709cc1cd842d0366148c2dd852105f60d0464e84510d590bee21681b3004e0cac026844f023e0d5c23d84d284e70e6c21681b3189e0ce419f82fb017216ec2d9804d09360d5a05cc5e5032a14aa012c1b3116a0094016c49d112d00963a588b103661ccc4b688ab06f60de4453802507fe10bc21682e50fde224405c84fb017222d430c86430cfe09541394025914e1d2c45881b30e6622d44b688ab0c32009444883130816232c1f386430d2219fc43988b90f0a09bc1468285104e216c2c8864b0f861ee4331845b0c1e00b23e1c37b06f21d3c46d83ed10f61fba012c8b5004a12c20fcc4d703f100963a588b103661ccc4b688ab06fa0de43e184d70a2a1dfc3aa84911172128410388410fde023c0ac80d705be00944ed484186f60de420783ed0126026443147c38e9622c40d98733116a25b445586190a9a1f0c3f7840f11b61e9c3218255121e210246dc40f06f60de43a783ed0922024c04c88b910c72be442047c38736023c0ac80d109a6049c23a820714e91d2e34688b4889f111c22783d88e670d1c1a28343007e00f401d86210c4a1f0c45c44b18d2221ca0d9c8630e66230c0d988db06ad06ce2588863116a06cc44b457982ee2fd20d9c4e30b3216d432986790af215542f08c310e9607a44f481b291b70ecc23a86e08c3f11d41ab44b1915612c43998347068a0d0c01f803d0076124445c861f1122232c18a87d50762285a465c53509ae188c0fc877f0eaa1cac45a837b06f20ddc205869107da0c9405c8873012600643f7815901a9187e24888b910c61ccc461839b099603bc23a83570b6a19e44d98b9a896322d44318733118612c42a6839b099603bc23a835714ea16cc4d98679112d12c6431873311860d1c1a28343007e00f401d84b10c3e188431288b90faa1e1c2a38c3b06ad12c644888ab0e66218c4618347068a0d0c01f803d007612c43ea85d91196319a46bc4911171232e4318733118622d423a83570f0e225a461c39708f6132a258c73310c6) (q (ReplayFast.packedGroup 6 0x4c44283bd10a613a430e846d05e22284479876d04aa12143a886d90f520c6c347864310362b1c29a805909f61efc46a8747006d121642980ff0ffe11b417882550eda23cc450868d11e2122c29a84850fb5122e49084e901fe1ffc0098885077a2e2440d803711aa1a3c27d448588da0bc445088f301fe1ffc009848b090a15ec2c88587131e23c43478720890b03fc3ff8013110a1a344788213090a16ac29185e489171564563446d91e61a3c24587a90636206c23687470f7e1b643a880ff0ffe0166237861d09d2004c44283bd10a609543b6864304d22b1c29985351142084c1cd84fb09261c8446a82e10af6016413786490cc5122e490846d81fe1ffc236831b103511b603c846d07890c6e07f87ff00262e2444241398616135c178861d0f4e1ea43d8874f0eee269c3958c7514f2291c28a8985140a0c8408a81e30aba172c03840ff8916232407f840311aa0c6c45080830d0503fe18d88a101fe1d2449089270f521b0432c895511ce122c464861d0272190c38486ab139a20e409c802912aa239c24588c90c3a1bc4175863b0ab200a427984ef02d2135c19986df0426214c129888481ff0c6c450802901fe0bac37186ab0de21c2656388f28de315641cd83408dc70c6c45086c188661aae34788f2827300a4299895511ce14d429f88f10d56020c51180d702720132355c18913a903fe18d88a100521aac40d8521051e052c41d80ff00951aae18d88a101062554473848b1192187434188d5075211b41e14683805210ac61c463b8b2223ca253c5930b0618ea236c46f11e50ede20a854305e218742778b2109e62c5c2fe84db00160f0c355846108da129a18dc48b119210544aa88e70a860c6c44288f3158e1a3c1098159076e0b84595886d04de0a3c41c864b11d2206a337c54f03161b8a07ac1c302d61f0c07a46598c4618943b6818b144e235231fc61d1242269c1e183c5075601f41e0863b82d61aca307c921134e2c9a2d4c4ef00fa165a245c48b0a430c6c442448b811e0ed44aa88f302922284014808f076a25544798149114210c439780d682930c645a0868f085d020605180810292320402644518ab211421fdc53d09a20c2c6504007918e001c392428783d61484025425182a20132003c0070cb1075e28183630bbd02be21380ae800f001c12881d711920a1c194c555042600f416f4287800e231c0eb88c9050e15543478147009a1e842608a00850f085c02d81dc8503116c26740ad855a02b4124426b8a0a17840fa8a6c84a3001c12889550fe1099624c86c084a3001c0bb83f1050e075c46486db0a8e0a0461d88770626001c270848b04a21664452865507f61c2449842518a8e1b6c28883290e2d001e4638765118e001c3c282510a9e084c33f88c90c66151c34e83670b4e15ac2b687870cde18fc37883130d1e12720dac20705a61482089c147093e03ba057c39b093a126c3d080af01dd001e08987f104ca18ec3418877000e09544228ae5177616a402688c70d1e056a003c00711261e1413581b5073509ae34188770c7609943c280071126156408987f1118214d431186150bce17941e4857b0b561214135864307fe103c45e849d0c6a183c24d835114e9121629a84d70c461e9c3d48777134e145c506816909091a0e08982810fe118ee08987f10f0a084c1408876821708540854113836a044a1e4c5591401044e32c8785000e224c219839b02b2134c0778447016715641098a74800f1e1408988bd000e21dc10980b3118e06d4214815905be0f2407783a10ec10f2624e874a84ff0b841108b6f00d212fc1fe40b38fe206d446380b3108a095431188c10c2a09a43d489a70f661ad43d3892f083e001c43b87850632044c45e8213062a135c128882b0b222fbc33f81691192265c31a849d10be0864325894d074e0ff4049823f047a05ec14a819d12920b7a0dac68f118d001e059884504a2094c0da87f1000e231a0dac113117a1a24464863506320c5434c842907910466266836501dd001e3418007119102ce0598877022622f418c8315023223243cb86cc82330464059c113117a1e141328af90166081c57288c70d1e12740ad87a115b9044e18c88c10a6a135c311861504a220ac3e9840b061606d40eb88c90c6e09fc43b8af9055e024c125817b013e2ee43bc877f0ef6269c3aa8c5107d612341d686770cf2231c32b85ab0b22217c08984ef02d62f2c31d432b951a0cac39141b5836a099646481d78cfe231a0dac8c1108a0c2c2058615036a05ec0eb84d10f4e1ea416489a70fe2099432cc27f10ed0d360b682f509e9099646086150f0a09444158213118e16445f7873102d2323c3b041d782f6211446085350f0a0944415825304aa08c443b87f10426231c49e8591051e1a3c0ac82df13b60e840118155033a05a401c8a0d06e61dac0eb85e2836b2304185840b0a6a135c30a878504a220ac3e9807f013e094c12a87810ef221dc3f8870f134e084c463893d076e1644347826f10be2fbc0ac864b04321b0c0b682df179a0a5454e834c82331a2443b404985b20b6c02580490232196413281b5132d1f5e14282a90e45090e14a82d505a6035406b8093043e2b9c1214379844e01d41bc47858f0a23123eac2b313b6012c0ad82e08f87036c359472385b20b6c0a3804a89e305cc0c5854f0416) (ReplayFast.packedGroup 6 0x94c410898f0fae056439082df103e276c10c864b074224b42f38103106231742a784290f3620b201fc9210f521d0c41a80090fca184c255881d0c4e1a44321865b1042056458d8285103e086401f894d074e0ea441684290c6a127405780ef11520bfa01fc5330af61354275883100761412004c57b0c2612ac40e86270026095401f800904c624843d487db0cfe1a3c346853310721b7c41a403f8af6184c2ad857d0d820bac33f88390d1e20d4255881d04aa004c313803f12421ea43ed85330dbd00fe05b803f13320f14416845b06a1002633f88390012083634688348013162c4118457016e00fc2bd85c904260d24004854f0d390026255881d0c4e095430980b7007e084c44486430f52269c49087a709d200242ac882518ba0c541648c5b17ce0f14232882d02d20e9c2378635162209fa004c4d70956207431382550c26190c3d8872b0f52269c3d986b50f4e1ddc3a780b7007e084c37a871f0bc2179c2d583870a2e14540bf820d05e2316c193800902dd0836255881d04aa2094186839b041a1d122c5c4ab103a0954009857b0c26189c2c5835d106a24843d487db0cfe1a3c29988390dbf1b7c412839b131e179a36fc533106a12ac40e82550c4e0a644c7869c8d831604418857d106a15ec01d8a9886a318d424e85ef0f420e841cb835110510d76235835c8cd30abc33446ab906a1a6e34688368d070b6c16c8147040d19a60f389cb040d18163478658895712ac41b8605058619fc346868f1072263c32ccbbb073d181625582af0aa320e433f8836848b062c2a882448bf7012c1cf45ef8f421df426745878cd2128410385e28a63194c4db452982f62ba40c544ff88422d820c1c5150a32078c0c144ab88a62082241c42d12ad114e3488836887b1a3c41b442b8432207a1cfc77d05bd042e0858a80872b0e7c1ca4363898a0b7a183c4050b222f1a090c12108b101de3ad807684eb171c0c58551049609161568a81009629a2088c5590221055e12285470a9a0c4c298410382ae008c03380d70b0e040c269425f86b610f412cc4b1171d044601484330e69036e06d80d90a3502ae12c85fb04bd0206088863d01561c0412789f50106061c3e0842b062a1f0421480ab0772020403986cd0246114c25589e501d1044630286371252254c13a89550c0a30ac011830706c60dac48888790326063c2f3811109fe234434d8432860f0c144bb830684eb09d43028637125210d60c9895284eb09d4088c65912aa181461580430bde234450c80230c6e028c29484ff0106120c067815700c610d42f3897d0f3a044407445ef80461a540ab85ee8cb3181431b863a84eb09d446889110d2e21e231dc18b125109d63028c2b04ea2ddc3e64605922221e434488d48b97244443885cb004630ac34488a08b97028c48888710d122284615869902ae26fa2c3c94f09a515ce177859313490356014843301a915c60418b7a8abb10841d8863507e5148e0ab814500990e761ce804c8a43055c1ce80ee8a03133c2668433074913ee26784cd073610da245c42d0736134a242c433158511c60ac842f18d1118e1cd85de889f0a144bd443186de0d5a11dc4e10a0908ce300823307d107e6014843101ad079e0ac82de836f19fc40d40ff872e0c0a02cc05911e501de04486e107be10b418240598d22221402c8077051e23fa03bc88500b223cc03b828501fe1814112806913b103fe280805880ef221440d886d17161a3c32580590d1a23c410981b7107201dc11d88a103f2235431e80ff061e056c49683a105be239c2f385e30a86153c0f388e90ae215cc5a388c8861f18f45408a9515b903fe03b823b00b203fc18783a10bb62f8c56e430f80ee08ec109805901fe0c3c2aa8579089e2f8c28e85e4861f228441c88e70a8623a4464826b8762108463541f990da1a34478868f107207e4325807704762284109861300b203fc3ff8625178e23244b4896b02d205dc10f88e7076a2d042a1872d04d6057c3ad8bf1060a15b41ef8771061d09ae2f385e30a9e16ac1858b5917dd07e610981f88477084c02c80ff0ffe1564487839b0e4217942bd856903ce147416c8047030e320c1258a7b043e182431e85a711aa1d6c5e388c880ef016407f87ff07fe10643c7840f11920e6c46a8969022608ec10f8c8280b323cc2908059119225a41468839158e084c03b81f98af61644473817714f61554135407781fe0164464852103f22b1c11d82130c26214c3ff82550eda1a3c03b86430a66118c23d847517e215e44738543114211b61cd8a7488c70ed407f87ff07b610b44508269127e239a03bc76d10a603fc3ff82550a4201644648969050a21b40fc8ac704761a3c10983b50c96184c10c826f1712206c3f087a70f661ea449786b5134e1eec331845b08c611c41ef83db05d6108421688d51142026445b823f052a05ec16f8a7b025a239c05e854300ee165c277423b8ffe1e3c20e823b07360c6e23a80b284770ffc20783db076223520fcca4500b303fc3ff841910a6016407f87ff002622144738b89103601e40bb899710da185c11d89210f761c242aa8a7b042623cc135857b03f108ee38486d90e0605dc07f87ff002622144cb886d04322e2440d80790aaa29ec10988f302f609ac0ee8b8b08de192c2bd801913fa17cc12a80c3172e08ea02cc0ff0ffe))))) (q (q (q (ReplayFast.packedGroup 6 0x5c205818303ca1bec17382a70082045436740158616102c26b86230c2a150c3d387a90f621d3c3bb89a70e56005c28a84ef064231b42c985ff0d5a1b3c08a83ea80231a6426b86150a8608040fe801502da05ac0df80710f52269c27784d70a86188c30a80710f4e1ddc00b8a470f621cac3a7892f0616102c17182ef03ca094c00883250d5a025c1c88117022a322c39e40118a86135c205861500e21e9c3a7877705c6291c0f282530616188c28a892f0022007c04b809b0a5e080c1f5409b8c020f94351823d0536115204bc30b0816188c1f686a301361152038c2cf09a1007e00882ef05c618542ff801f15d60b3c12e401f80221a8a00ac1fd04020c2c20584d70c4618542a1832705c60bbc17a831b0d120b3c321807f07f61e9c3d487b1002a1d3c4d3872b141a0c942c183490b6201c400f878b012e123c164409786161b3c1f683ad012e146a1a4c58305de0b8c35c86bb05922bac1d686ce864f102c3118615059e116218dc1fd0402102c34c84d70c4618542a182ef07221cec38d8689059e190c1fd87a90b62269c2c18a0c85cb10844ad42c98b06164c25842518c2a150c1a641e58c460c2c28a81e30d4107860f281e08467060c19186bd0df508362c98583124218542a182f1161a18fa0abc3ab08c20f0a09cc2f1082a0f143a687490dd2249c62d898502da05ac2c981c30f8603da07fc14104a1039e1cd80fe813b1b4404e40c58bd617b45a1851480cb01941d1403b884e127437b849b13b500262298821007620ac41b8413001210643f28159064e209401fc083090900ee21e86ab0636209422988210956207441b803f072e0e8401d8351105211943f2867f01ce20e43d389db0caa083201dc03f07420c6c412883708ca1f9401d845310422094255881d0ff2194c4ed882d062623dc0d98156807f114c4108837007e04e406280ef0efa1e8401d413988a6208441b83510bde00ea062c31b104a15443f28421062620b441b81570f4e24bc33f88390ca604e4215403f8956207418d85510fca0954412803f08420b944168099018a1e9c41b81578956207412a86270c2619fc268826910721b6c41840e78956207412a862701ce20c43c88268818b20b424680c509562074313892f0e9e23ec1f6829504660c2c11f817b106e19fc41c863311ee182c0ab403f8956207418d85510fca095441286270ac620c430a82690f4e24bc01f84d308f611d441b88290cfe20e41a48653105a0b24215c42b11ed00fe255881d0aa21f9412a86271062185441282690f4e114c410815b097620dc33f803f107220b44ed82c904fd158e2298821063620942b184d301ce051c3be8599040e16da2b1c453104220dc23d84750cfe20a441c84a1040e30122a8c46510490c6e34d8835087a0e6c2298821063620d4229882109161df42a8883507360f22024c285009110ae255881d04aa114c4108295055210ac524439d8efa133426984a107390d2624e87f911860d24265420d8dee083447b4561876210841ed441388260022297c5630ac107e604781f889d70e6c07744598a6a2a244dc43d585d6201a1d9c3b10fe906ce16487a681cf039c1da8806827b138428385090a221692073cc15106e00ec07383d5193d039e23287e5133e06cc0738633027a04e43d3413d8956207412a86270532184c41b40e78956207423287e5133e108441680990caa0ecc24c845904aa031431380e7103e04f410c84eb09c21c1c497830b0eaa1e9c1f585ed053113ae255881d116e0a5433b41b38caa119418c84390c6a18c418a81b288cb20dc347831908af10bc62a403f8d1e19fc01f84ca818b20dc01d83271056102c416841f0fca106c1ff8319093a18d44ad8315093a03142e185bf0a4613341a8c47b069311d441440c5876218d424e83f7187619cc329882908f614bc06284cc864f1054004427f8a8e153c33c86e7093a0c4a106c2c9105904e6255881d084210bc41682c90fc900fe24e883880130c9c10688310586002403a84ab103a1a3c33f868d107220d44c7803f0fae207c10c864b069201e43f281590272121413f434990022c445944139907220c400480750c2612ac40e86270f96056449e81e7090a2c444ed882518ba11bc1d08965178610a42bd882d0bce0ea42a78bcd02721342106cc4900131a3c004820c807f09bc3eb8723103e276c13d8b5510010026004803b8cfe20e2004c4ab103a189c01d882d07520c9c004812d0efa05643d087e5091a095465e4009864e084c01d882d0752002416f82e1055209bc5888bb3103d00ee19387f9093a12ac40e8213015e1e843be803f0076095416f87e513b610a41d0810280772094109861309562074313803b0c8628c4299854718760d9c414403b904a002430984ab103a189c3d489210f7601442bb846f00762c44111403f84de2c6a004c68d007e1604418800912aa1f9217fc5d70426286c4a58be10bc100fe33f803e84ff150c412403f8d1e20e413f803f05fe197c2f442ff9046184c41c827f007e098c1ae8349106a00243f282ff103e0c34193c69110410c360ac828516350bfe13f80090fca15ec17f84ab103a086441a86130c4e0e6c38a853509ae1a4432188210f4e02bc4a683a910590bfe274882518ba150c35783c50d2205a4237882110ea200213fc83500121f942bd84ab103a) (q (ReplayFast.packedGroup 6 0x1644277894d077e198a287c1f306a51406288869c89eb109c08944f1842615545f1839e895f23842834165854a056c0b2430785060c1a255c285126d12963fe8013118d124e3f680131125068e1a981a2892315545fa448f87ae2db2071c62704aa038a232c83d108a004c3f3426984d2088a0dfc1bf118111560b98952870b05cc4b541bf837e21f20dcc36b06de0f62081c1b9020504f60dc813c80130e140044453921600220c2c18500111146278800883ab0754004438387060022220c75d0011057e0dc815e81fb03f400441018372040221fc5f5001110f64848008885712bc004417582ea00221f9c1b90ae90e464e6800886bf32440044343978200220f6c1b903d905e60bc800885fb297c00442dd931a002201cc1b900710a4e0dc85a4852306e42d3420984120022146c1b905250a262cd8008850f168400441d183a20022134c2890011082e105800882e705cc00441498522002201dc28d00110056477803b002903ee4d1800880771a443478ac70fae220200ac03b08a2005442780410721005600a808908a200544778969051a002416e858d11c6184c1438627076a089c0b480fb113a307c0a487fb04aa09a43d489a7088211e207dc01508a2089c0b483b511de25a4146800905ba163447188690c96184c143842d0dc20f7422d8475193a198c3df876f141a03ec1c842dd927e022400a42c7876a1b12016c4290999005601688c50c2e21a400a8817050e0b1c3fd841900f20b740bb83f10a961384283857b05d623bc325846f163e198a16ec43d058e1fec12a8015102e231403c841900760a1c228802d0c4e21a447182dd113a23bc325846f0cfe23c43198325051a00242c6830713fa23441d38311084e0fca16ec015102e01e420c861704d20bc43d48921078a11bc47742c780760a1c228886911de192c04188ef02b223146488485001224fc44e8415002a205c4718c1f11d10a1e16e8868805b00b41c841cd8752100c313861704aa073402e87370f4e143c321420183ee1712016c02d00771a3c477402d90d210f410c88c508a2005440b88ef0c9600b42dc853d113a00ec468803d0ff6056401f403d84aa00dc02e874280771274213803b0c1632ec17e839306de132a016c8c5002a205c477846f10d2192c13d8451087a0864192828d00120d7c01e802d11a206c43fd815903ce286c025828709420d3c48e8500836301e41a1402d918a005440b846f10d209ec228843d0c4e185c01686f703ce0e7c16f8cbb0ff607640968359083201e412a87db0f4e1ecc3d4892f0d6a1ba449084f715fa03e42228585005e144a01ec325051a00244628015102e276c16982c711a218d424e8201113a105447488e302ee00f4113806900da06c2163c015102e11bc3138617075210ac471885709ae0b1a215c177044e067403a80230e8a09543fd435f88a20c941468009118a005440b88690c9609ec21e82190c4e08b444687dd02f610fc4718177044e01d422a889d06be0ac41a9435f88a623441af842a88ab005440b846f0c2e155c5f489db08a6234420183a918e627f4358857b0a0a13543014453893a00b433c81f5073d10fe237861709ae164433187b90f7e1ddc4a687470ede0edc506816b02da1c7221ec451109e0e44477868f00830abc5dd804115050b7600a881704f623ba00ac01511e22e24344888083330b740044015887e06643fd843d118a004c440828f002910f621e8451894a220221ec3bd051e10f221fc8ef0d2222043478152887b25a446241b3836613420ccc4a51102052c1478198885725543fd441381de0e9626683650749074e0e9800887cb020441e43ad8762108431a849d07ed0e8e3f18099101d0e4656388ee86ef05641a8cb2b00110d363ed800686931df45d687a10982161a1a0c6890fd50c9e1c48572864b1f5439143238432253218dc54506ed09161cd854d0925042e085824485cf24843d48a30859f05dc61a42cb8682109c18b42a7855e196214dc51103af16740eb423387fe1e2418b88f908a1083e2cf80088403109c24e849a83fb188c521409b8736026a0d5c5af0356159a09dc4910dd604ea0f2c42907621b120b1c47702c507361d48099149210143d641c787361d8a0e2c70d0f92199a0dfc0130fed060e3f98013117905f62f2836707461b4c022835282c7331457b411789ba15fa04dc52301dd025e10c82a1140501c62358596808312842fd401f841e002200bc015187a0ac4349401585b61a9417040058e9e0eb44a6843f0d9d0006185840b09ae188c30a8543002a00040b68251064e271422c876b0eea001412987770dfe060c52385150d2e1be40f1868905961e340e281cd0abe16c200ac30b0816135c31186150a86005419384f508b21dac3ba877304a6095c3bb86ff0e5608cc1918a470a2a1a5c0b186b702fa1a2416581c70e362fca00ac30b0816135c31186150a8605ac00b80150ea61d3c39487a709a2094c12b8232802f0c2c205869909ae18542a187790efe1ddc4d3872b0f4e13bc1908a0509a21a5c2c9825707221afc191401582d60c2c20584d70c4618542a18a470a2a078c00a8a050e4e1cac4d387b118da134434b868904a616c437e8182802b291c18585430c46135c28a81e302d6102c34c8615002e094c32187a9002a269c2c484ee802f0c2c311851503c6) (ReplayFast.packedGroup 6 0x10bc04680af07b517ee23a899e8beb0ad42dc45ef8b5616da100c059040216f22f5c311174e0c241888c0b10f1175e250804c8b8f171c267847f0f79171e0a88477099d073614a82bd0572047441e885501de08643258427039a21e2165c5590736013450c85c7004e157416545c7943215642ae87cc8b8728645cd45c1943229d22dfc5a50b710a362d5854709ae0fea0aec5a50099047e1cd848b0ab2132c08f84991432298464e40eb81d60a32083c0eb02b900e6075803881d303ac0744017820e005a0a4c149002d05060a0801682a3054400b447f88fe005a23bc477002d04fe09f8016820b041400b414f829e005a0a5c14b002d0a3e1478016810f021c00b408b8116005a070c0e1002d0b0633282c089fb199427e451d8cca1472256c6650959016633980588b7b19dc02c45b98cea01622dbc67900b1128625080588b6b16fc02c45af8b82016215bc2b700b10ae615c805885670acc02c42b18562016215dc2bb00b10af615e80588947128c02c45a78b860162154c2a900b10abe15780588b4b16f402c45a18b6a01622a3c54700b1167e3388058856b0ad402c459b8c6601622cbc65500b1163632980588b1718d402c45878c6e01622bfc65700b1108e2118962827309dc09c40db84ee036a2bec5fd0d3d097e577825e8af318745a640058c5a001213fc28311d1014620a805081c7103c07141ff8c5a09fa008c1ff0021116630a845887f718b41fd44f78c3613da05cc54f017110162028bc68aa3119c2a845018c9e140226ec61d18f106ae26e81aa8537138414d409b8866026a085c2af021515de30e8be68a43100442e42998c460a620e9c17303a514461098720882f10cc29043d18a220f42131c5550af107564d981d4842b186c131407b882e01ea07ec20b01f900d610a80348aeb186c58a457392222f8a2b3c553192d129e2e3866e8653095c194441f883e129a167c557059d0ca612a883c8643220c43c887d10e20ea4630840305e20c2c19483210e4e19845bf45638ca21aca2afc0810f320f8c18940ff81fe005a24cc49900b103e634888e481e703cc07c80310f8515761cb89c288db1b84635847508d9154603c813701f1014e0298bd685170a2c00b449d893a01621cec213073906660cc801683a700ec10481d280cb01942ef453185e210043cd45138b7607cc29545018b061bba169ca8105a60e842f34267850a099a278cbd311dd058e0b1801682cb0a140b244eb85ba082451581d2894f107456c84eb094e11d41ab80b70f120ec427880590c6a1574329831509ca1842278c67f113d13ae05b878915b20ec41ff86e0894f107405b878907fe2b641d88810892f11d423d83568727132c1c9835688fb12944414471850a0b6a016c49700590426150810888bf2194466862b109506be1cd85e481e30ea430a82f1082a13cc3ba87730dfe1ac44cd8c79078601f407881cb035b06b40d786b2888b153c2ef4407823601a42b080b4836f105449089a7036d0f260b684a6877f1a2443e43ad88be190a1d1c07915350e760ac82e0812f1c2c04b41a980f2111206dc25b16ce06a406d43498a6a188c30a8ac88653135c29b861d05e2269217fc49310e10a9e0c1887882c703ac0b140918122005a13fc30b1099099635983fd02fe2a7a106c20703cd06de10683b6836b100c02c86370dad06ce132805882a7135426b87b6829b053400b40b380462da2046c08d002d02be23e8016812b148c06b80d10046309a02ec153002d01063fe88d3193221aa00bca13103206dc4ef8041080e1e9c4978a1100ba203405788030c4e005c14a82a90562276c402877d043208f40498095075a0e8a04ac42f1135005e5088213015e200c3138041080e1e9c3a7805d101a079c3f18017091a126424e880f0746103c1f6809517a209fa04ac42d07360f24059839c802f284400b88130082101c3d3877700ba20343d086790efa16ac2a381fd012a203c5e8842d09d502be50882a70426284200bc01710321a3440b867f10361a3c30980411422017440682130aaa1c84174850105fe20241d080950fc6276c40784f10366200a00bc01710321a3440b867f10361a3c508805d101a16744058475093217bc2e988be812b15740578314802f206434688170cfe206c347861300ba20340208a1109c6166429887f9012a200c407831310121b6c0d987e3002e206434688170cfe206c508868f0b3216d40da8caa82cb0594341404193be284402e880d1282206c23887e304aa200c5dd82af073e084c020430d861a0faa004c0890011017640c868d1422017440b854f1032084c4a0881b0a8e0d9c2f2832913b61a3c1d0432991ee1cfc32a880a80bb017440c432584161c8202ec05d143d0c3608a825880bb206433f881910361a3c40c868d102e0174588868313b6056c1a8405d90321a3440b830d0fc6154420387a70a26200c10987d7064a2014137864b043201741df880f102618d43fc832905aa0d22289c51310310d2616f839f06921e842ce84991015154640c82551006144e10982af0c090c3640c868d102e185c1868159100a19a432588030432144c32083290426204c0f389db0bae0e842ac8103101210a4407851b87522f32289c30d100a19a440182191032192c13c8159080e0efc1948812877f1ea43dd89a70f4e188c30b853509ae))) (q (ReplayFast.packedGroup 6 0x83c2ea85690ba2019c1b7845500d605ec0fa810506ae11d40038465037e189c06586890129032e2d587eb110619fc2a384d70a6a11cc28b406b828a067a033c0670ba217541b78569028a067c0fa806b0ba6032c148810501aa0252065c1a5033e254c052861f0efa035c244844701de2e0428383350f4502561a9854680cf0dbc03380cb012a03341bb409586de019c035809501aa16dc22380e0812b0dbc03380cb012a082c066c95505210256066809506de019c0a2806b0a1e067a0a2c177052205ca066c0cb00ce0dbc2aa829108a9032e033806b06de029410980cd0efa131c2f2855501960a440f98382819b064c1098351052202862aa81770329019e04a806b06de0d542b682890ad60284052821301ae00e424480cd098a130c1b1842107a60f342f282270c22066c27e806701a5035e02e828f05c103360358599028a3252050c59906de01ac0a283550142053426280cc81430dbc1aa859900d6051405081a101ae10bc244808b0449035e16384890116035c0cd822083430dbc1aa859900d6051414480a10a66176c06781a101de0b1c137836f08b6001c24480d5051612746548196834309bc299836f08b60ffc217800709120a2c0cbc1270d220fbc43e82cd10e1049e63d8882819f0e7414780cf085e1222069c2b305620132050c06b0b3205141aa836f0142084c1ce85e50986033e14780cd858e1222050c06b0b32051404a80a1070e12e42618c9501a6314c003832104a62cea050c0a10ada0d541b785e51432049c25b842f01aa12242db8059024a048c30480cd0116033a066c0cd00e5049e07781270f2505162ac8193014a02840a241938ab20e6c4b94145886600a4242848f0de1029619487eb04a61f9a050c145098e1b2204ac0950ada0d542a7806b06de063c0c985dd098e0e84261839b01420b841478c950911028619483410106034405080a5009a0c4c0c4852a8327153c2f2821301a9063e2a7859b00b216e425c81290d9102561b7813d012a0dbc148820b0a9e05cc0cf818901aa04163be8350812b05dc1b78599041e01ac082854f033e0624270813d0bca025426383a107360b7c0268125024606544bf87a2827b18b40d98356820b1664107806b06de084c1028a19012a12842cd8104812b0ca404a80e19086094c3de4095888e11d434487eb027a026c181406b86de025403584a70256082c2ea8345052101ae0c9806b01c2063c04a836f0342083c2cc83570896113423b822301d6065c2cc820f0aaa17540cf81f1030e09b428e82b48343188c0c9806b01c2063c04a836f0af6068429a823306ae0a4422584750416001c0cb85ab0ba2067c0c385290a3a1de42c389a70b7a261415e8c8305fd08ce0c7856d0ad2065a0d0c7f704ae21f20cbc67f014d06562f281a5074200aa0c9c06b01c2063c1b7844709720d5c2b481930bca286433f84a083270dbc03580e1088e0d5c2cc82890ad215b425384b7031e116c2ac8533060a19fc2c3849d0b7208cc15a810107de1a44325887d10e232545fd8006831f1b5444140e1812a01ac10980ad01920ab4085812b062a038422384b7095a18f405883b907f104ae2a7818b033d0386195806b012a032416a8a81074203bc08583150d9a10dc1e982268193084c16f839f02b6051c0c38c83115902b615782df073e12ec051c5a50b6d0256051832b03a20dbc04a817705210256051832b06de0d5404a8489051d0256051832b0b3215ac2b4856d06aa084c0b283b5043e184404a85db098611b204ac0af042602542f280ad0ab203a45a08073048e0d8a051c36f014611d41ab80d50b0e15b42b485b900b20af425c84b70b863252051c16900d60dbc2bd800702e605dc14881bf094e15b42b48a0d0ed61d3c06a858700b2123425c849d094202542e18acd049e024c62882a6812b064c0c785e480d70dbc064809500d605cc0bb815f0912020c051814d01a102560648c5880d70324035836f08b6001c04a84510342129c2af8290812b020420186170c4a0f8c48883170222172c18580d5057604ac04a848d0a190326035808112220dbc22d83ff096e10bc2198007075203242e580e101aa04ae2c382bb057a013450c8023034a1744082c62d00b10386003816902e605dc2d68291077e15b42b480a78b0e0162035c06b014e131433680a31839029e053806b01c2148c399804c81c3029c488818714b203542c385bc81ab1a2410d40a780d6286404083e312220dbc22384b9096e12b42c380a70206275a053c28906861a443de406b8102189422d8047028a029c3ac80d50b960c2c205806b015e001c30b80e10256123425b8b5100ea0252035c0a7028a0dbc03584b7085e0d7c095406b814e1d641248145008e02545258197032a01ac0958047097212842f285690a39021611a8159055e2a0415683a101de111c25687c1020a12242178159055e2a0415682a3074203a407780850959139e441867f0b0e06cc273861086bf113424442dd8b0e0abc2de40cb8ab229ec148835f01960b72084c67f0ffa214443588d300f204245a78c728c6319fc472462d8b2e16341ab4121824e0482072c35701ca2b3a292c5bb0a4a2c4a234c59308d200cc17786ca8c57153c51642c58a9a0b1230dc547115d108e1d884210b16127421187828c0b1a3433f88810a8e118e2a68462811b) (q (ReplayFast.packedGroup 6 0x234c03f85970b1a0d5c1b2844481c311ec23a8af70b6603842c6818e81c311ec23a8af70b66019c34488830a9e25e2033c00d0146029c08e8066814f1a2444140a38cfe0032033c00d0cfe003434480a111050036009836f001a18b403f400d8006019c22d800d088e112c23a847703660c5c05380a3000e185c20180dd01921d14175807500f20384087869108f9043e1cd84330672154c112822702be0742070c1110fd5037600385b7073614cc2f281e9013611f434887eb039a170a053c0a7023a21e2053c3170222060a006c00d11a6028c34888788147064c001400d801a000c1cd8431014617940538217040e034c25085b6814f0a242b6818f00060e6c2f28067062e044431287910736170c25085b7014e26cc15c80ef02020ffc2168007037e11f423283a909ae14d432187a7065a0fba051c559000502563be82b1014500361b78ca480070dbc001859906ae037430b83bd0026000c10780670af6116c21d8447089611dc0d985b700b2029c03f86230c0e003414180e1012a22541d4810f0f7e1d1c3d583c30c860bac2998a4e821f198c325869110b20aa443840e18c46185c51884150f4e1ea45ce874f0eee1eec17182f305da1a44480866306fa192c32383ef0d660aa443c883d02fe027a006c6230c2e1f7c447889f10a2234c51884150a7a1d141d480c906161e9c006825d05da1d3c3bb837d14f20fec08a82030a5e096206ec36f000616640cf83568007004c1b780dd0c5a000c460889901c21054445879100ce116c03f88cd0c4a1d141d480c90c8600343d3892f0e9e1ddc0c78c75061612341f585b7014e045414a884b04060dec02780d301f221f2070c36f18c2038206ec36f01ba31842a380e18c5a063a06ec00306de06ec1aa84890512156c3c8806703360254316801300fe225431286430f521eec3d887a708b6224c06487450af6033c06e834908f203844ae40dd8e9e0bdc006807500fe22541d487d1110e05a4276816b03da12341f486b30d4e192437686e50cc6043c13c80dc83db029c41f8229065a0a2c42c41bb8f22019c001819b012a0dbc316801300fe225431286430f4e224c22d874500ea0ea42bd80cf05220d5c22381b3014e135c1a4883f02d20cb417e8858812b0dbc31688930806042444a807f0ad2174c2d280948337000c3c8819b082a001a0cdc0670af6116c0cd86430f5206ec1788006837715ec22d860f000d066e2f885f3000e0bc42bc40cf8f22227c47288c70a861054178860f0f52190c2f885f30af1032631283a91312190a03fc49d0b160162001c47506de000c1448356800702bc3c8806706de15ec22d82910ada15a400188e511320a0c0c783150342233426887a90d221eec43e86630bf2192c12e83ef091a0aa42db400386de0a442b4856d0ab602bc3c880670af6116c0cd8003050601fc0c783150c4631840d08879019e032443080ad0c96244a03fc0af0f220dbc148855b0ada15a4001819b031e18941f1828306de0a443c8806708b6318403f84d1015a0324438407f89ae156c2bd87a70f521d3c4d387bb09de257c33185f90c9619241f7807f019e21c203fc62508160c2c177830d04b9000e033857b0b921f7c447889f031e0c5426b81a111a6102c03f83fb069205840f185b102da000a0cdc36f052215a42b6855b0f22019c2bd85c90d221f7c447889f031e0c5426b81a111a6102c03f800107f60d240b082f503c6066a0d0c49d0b160b920cdc0030b6103de2c385f4819f0aa413340a38976028c3be40cd8432038a050c0a101930dbc10980d70192122406785990c3d03261aa80cc814319fc03380e10142001c23a80af0c520dbc2bd85c90ffa1f7c44784f111ca227c57b8343083e1e4463084d7069219f4007855b02d61e9c3d987a902ca1c2c37489a710d62684277864d05de1f0c0648ca305422bfa064c165134205a422d8227019201d414a80f7037602aa050c0130336084c050419b81c231841de8c530212038431480670af6190c33f87a903362392070c54f01c101463fe88e5113e0d3403c87a91242014208ec0130325042656c84150fd90386070801306de084c0c980d709120d540a289530329038600980890a9e084c0c988b309861792056c7910f12190a04ac52301c1004e0d08205015a11f403381a1040a001c05681090b4a0dbc2b4835708ee11342258447012a174c0098419082a2b3407087eb0926162c2de811d028a2e7a009c10913c6151c2d285690ba617542e8857b002601e427b87a9146221c40a2806b173e07b40e6826d01d6088a084c3410026086a056c16506de15a40d0820506ae11dc224844b000e0254148845b015a088427087131272176408442218a3a07d453d40ad8ad20dbc04a82910baa02b42d2854706a629ea102c56903e30dbc30f41a186de15a4066c14512a5025604a80d50199067e23a800681ab00ec19540cd812a083c06680d5011e25c40e8822681ab03541078095019a1e442e9856900ce0dbc2bd80070d1216942a385230c46038434888e5068614d4223864301361ea40cdc241113d03861ff80ef088e0d5a06ac20f012a15a41b787bd0896112427340cd8f2215a4033836f0af6116c1ab8447089611d423b8007037e032c3f588830cfe161c2a385bd0c4614d415a87db10aa1ea413d864b17b9032e34884a4812b) (ReplayFast.packedGroup 6 0x10541a5864302da1ea449089a70c1e15d403884ee8017220c0b9896b0015058629985350a86151c0d788708147061c0e8400b807a090400581730d1a22040b080a50b0e05c4438839b064a320c05184a1057a093408d84ce82e3114400387eb00f20c640da831510f2127436641618d1a22044c7803d000e09040b9846f0c2a0ccc438854305e21054064826911ea2154137864b178615ec12184d7062a058418583e307520c841e183870e860cbc2f14161819221e41f2858b093a10a410c822700ea0f143588c650c050326312862707c902760c5861a8017001c120846f007a1a34440898f001621c42ac839b064a0e442f280a305120a1c3f585470f7a01e429a84990e8a132c2138878801711bc30a854305e2105400587eb00f21f1c11f400b8a861854237841505e2032443787cf016e0f9431386430f4e1ea44978921134e002c1e183c502ae16042c7860100fa0f040b884b102c20272121c547088109060a4843c847f1f6c14c862708a220f2005c2f10a86185449089a70c1e15d4235800a847705340458484837f10b42fd8357193a11ec1f0400d801a0d0c24c84ca81ef161c2bf80f7056a06fc13642358b220bc45fd85f70af1048624e842307621084461823306ae165c23a8121099a205408342338b1a168403f416f8c2a0a3204dc0470135002e1788543180613cc2778b170016136c28586f302dd03de2bf80f6845307dc15c804c844b15fc15b85be8443153416283670229085e1578587152a1df2106c11f0de1026e250809a83d716340f58768840f084c2a7807a840705fc26f403d807a23920c1c25504e100f601e820281f3060c269403d8cfe00f43fb868f01f1052e147814b05b60b84159820681f303e443e822101a6083410b80d6844303e443e821303cd083607c887d02b20ddc0698217074219ec01c837306e2178c102c59f099d07b626780a30bc502260488224807b080c34780f910fa084c01e854f0cfe01ee2a385e506ce0e8408a403d81f221f4102868f03da0a3c142803b04de0224432821904aa189c11686131132107c630831505321e9c497874f007a230403d88cd08be026445b830b052a0fb45af848d0bdd01ee33f81a0807b0954309889905321ea43dd89210f4e24bc18a841f10ca0864313864b11161f64318846f00f200f403d81a90cc60d741e388cd0b0a0e9c2c5849d04c9022607c887d04262194325839b0326156428885690af606440af83570aba02244608631080a169446684f505950226216808907c10816425867f0d1e03e443e82af0b0e092c0c3877d0206084c101c68d11c507b634780f910fa1c8c07c887d03d218c406941e982b62d4a0f2c587056a09320e8c2bb049506fe1f9824a822b166c069862d022906ee3128627010221420cfc38908d1066e35987c30ca22d9a0c8c0670b45063e24e85bc808301044358297110505e6270859b04760a4c2da858d02c7149c03f8312822b151c2dc4103855e0b7a06fc89f11ca037c4ba84e1113e155c32e88d30c4a040c3fe840f105e231c23e827510a2095404c834d0f4e1d3c53c8309022a14b206fc8e5113e040c0bd818b10a2058c46989550ffa026406f87fd04aa189c1de87db02f211f20b1c8e50206058c34a842682c7062c42882fb0ffa09541dc83110c4e05ec0b18639118e11f404987db02f31e9c497823f0432113c43541638a92064419e41038a72040c2a2889f0a7e239427085330b9220bc0bb82cf047611f40bc8227052601b42b68611022b1a142cd41038a7e255447240df905e231a068c3d7060502160ac80670426244416f808505d215541d084c312f2034c15281f70582049406880df01ce248a06fc3d7133a140a042c0df00ce144444f8085020610540f288c682070214472877902c61c9c38180670a22227c2a1891110a2189c0ac821305be0e7425581e5022a21ac463810304320bc41c381858902090a042c8e50ef2058c03385110109058e0338511113e084c26184290bc618ac46985ab061607f206fc8e50f22019c288889f08b624840b183ff085e10a446380df11a5058e033851102c6021608a808482c70454488815904260b7c0338511020612e41d0804d03ee17842a7831507e9040e106820702b2019c07785e3093a07dc02682c102060612042c159040e0b7c0c1839702c60214428418380ce03bc2f18447095a167a0b1c20700ce056416f83a1009a07dc2f080d3054a21ac326821903e6234c18982e108b61554457837711ca1e4444f840b0c4a223c3ef82c7051e231c28d810e822b056410982df024a1e4a070c067077a0384219851108f903861de80e1069e0d54244839b019e13a40338559031e0c5c288888308fa1a240a6849d01dd03861de839b019e14d4311861509d2019c22d816301c2045432187a70f521ddc49081830b5607f4184819b0ab2063a0cdc433084e1ff41d188d2831f2a3c5d2418380ce0e6c56b41158736106420187fd11a6127404d85a50bc607a42db40e180ce1a242888882819f223c3ef806708b6038446380cf0a8e16cc31086891106058c0878511113d043e30a8543082a06dc4c540cf81c2231c30a84e9111e1f7c033845b021e1884231889f019e150c20a82f10c861ea449089a707860f141d583c90781043e07088c70c2a019c22d8463113e150c20a82f10192)))) (q (q (ReplayFast.packedGroup 6 0x2d2047c03d0c321fcc3f387e90fda086432580c9179a001c1d3808d8372247a01bc7890b6e123401e84d70c46186405687a70f5224844d384ef05d6023c0468037000e26c41ec80b58c1a16e2046c6190f52269c27782eb0f4e211c430832d0c960e9c1ec808c811f1fa432587770e9e1fcc3f387ed034e0c2c523823707d901ee01e861900020aa415782b301a6012c0ad80b5011e01ec2c882830d1a00541038041074207b431184d701de133c2d585a107fe116c0c8851107de192c33187b90f7e1ddc3b787ab0a2e2834321817b02d206740118497000e03243f68255107d02d600080d302b60acc02582af0552127424c859f011e03a403d868d002a0e840c985e301f203ac05a8993086d03ae025867b06e600e2057c15b085e02ca054cbed00210036210847b0019029602e828f05b502460ac82df0426286c214811301520e92047c0890001023645e889508de2fe2044c2b30096035a040c5a5032501ee00080d3007607a2037c03b12d1018657b841900c211ec463406187fe0e4c20f40418a6614d403d4027884e126a00bc3ff0936107a008c59b0b1a16d42dc400d893a108c20384cc80170aa4238400984be1c42000c0810016002405288510b0e0ed44b480a300020e14075857f056a0794308876900c232b2000c969076a00f405780910292040407f856107be10b446982eb06da227c000801700de1c02004c00b004e095c05b803d0c2a020431380a50012003413e8135188e0484469840f0132004421685590736023429a83170c860cfc3d98019172500464698099081e095c3138c47016e227c189867d02de1e9c3d9892f0e9e1c64020857f00220b4414a85b90b6e0c7c2cd401183f6004407b400d8102002c05280af01221a5c00a800d113e10b40df855907360f842d0811f0bbd003601e800b0102009c05b8257014a02bc04885610c4e19f43d3892f00820a2c04440098016009c0528081007a00242168c47073600341924009816e023c3138257113e19f43d3892f188e04840048040811b0e6c2a384630b86064425084ca804f002c0468026820302bc04883da81ef06cc2cd85470a9e1e7c481408f8292024421f408d810210bc22a808f11ea0ed41ed83dd011a31f424b81cf01d60444291409b88020bc41d4861d1242269c642815709ba16a2040c00b01960204003809b007a002c05288d301ee161c0808171113d040617880010c7503de0dd8127010603dc44f84330052121451185230d2e00541cd85a50b8503de46984030c3a0c642a182f10626190c00087a90b36269c34b801502de153c29384d514cd0296348800a81030204005409b893a162c139408188aa032a013c6910ff9002e040809b004e002c4b4807180e203aa040c09b004e0204005803d000e220c3f584190d1a220407b849d014a28640b080c906d221c207bc7eb10f20c1c325807110a9026e04d80af004e161c005803d1106164404883b507be089c2b083db01460bac0b48879085a03fc438836d0a86005c279806f0ed61c04649824e81731a3400a409b804e0274440809b093a08cc05180ff014a01341d085c6814b0af456540a38b0e028a04dc081000e0274440803d0016220c2c8802710f2026c2ac839b0312029450c85c319061c842d085a50a8e0b2c0a240a58282128427d407183ca01bc07b4027820201c404080a5107a1fac01e88830d1a220409080b9085a15641cd814d0916132c2508107004e083401a414d801611ec23a8152820301c40578081014a20f43f5803d013a22040488561090602e643c8099081e189c43883130cfa05bc3d3892f0e9e02e42db82950aca08e4185817b115d02e624684a109320fb450c830b02010276346888280e300f400580810fd6029441e8627000e01c443884191106164404e807909ee1a343a887a911021f6c2ac839b0a6a166c30285eb0a8e057c3cf80b906760dac3de409d807a002c04087eb014a20f4313800700e221c4441809d10f21a344408559073605340c484fb028205440ae85c28313002c23b847f02a706443de85a10bbd0536313848d09421c4450c874f02c20f9a04ec49d084e1a344408559073603bc265814108ee1702038c7cf110619f43d489a712420bc42a184190c2a16442ba834b0c1e13bc0b6807081030204005809d047610bc0fc88f512b203ac2918497022312ec15b85af0b6d027622b80818102220a045c41506161732040c03d00161644003808b010205c404dc40307520f8c2c3803d0c2a21c418985430d1a0bc4440815309de1dac363809c8117002c045814d0d1a22041cd8111062e026c29285c2829b08ec24e8417029a03ac47a414d893a162c2bf807f045216f2045c007001600f44388543082a022c064c46f050609fc2fc82348117001c438868d1102032441e803d001616440458879062605342cd854f0a8e14ac29381890c1623d402c85b90516128415f414d8a4208c40c641018b36153c2a3879f06ce1ef2045c0c90116053400388710d1a220420a803d0a86002c2c5849d085230cc266822508b604040cb4171886631da064c0070192220a087c61506361ea449089a7076d0326064800b10de1f3c01e817108de043c438868d086600a444085590736026c37885c3143215742d082910e4105c60b8823b10e105c601e8591019218543e7854305e2) (q (ReplayFast.packedGroup 6 0x9c3b58773125e1cac0c2402783e607bc0fb82f1130a26e42bd8169160a2b0406382268047193419140218cfe000200ec687000100362c58597094616f2000c001001a00160b9820900760e0c17082a901a6075402b805b03a615bc2754001800200a400680050b3600042a3854f042617841b3815f0c5a0a4408a805909ca010c5ec84a8802f151c44f82130441001601e8017001a0004014802700c21a3c00e8851000a0124435401d842614d434786150b0e0abc125824d01460b7c08d804d00c6008401a857b0039008644f8037000e32545298438803b188c29a8c830b8605a42d58a0d126614a2002c0270c4614d4030841d0d1e084c44787df026e172430a822d04aa086432187a70f661ea435a89a70042001c00e857b0046227c00288d3076200bc22d845d07aa0f244dc402f8a6a185426b800f0b06164c20e862304aa190c3d986e904ee04dc07a85350c2a135c007841d0c46095432187b10ece1ecc35a87a708b2080c0184023876a00ba00ec615083a188c29a82550c861ec43b387a9134e1ecc35a87a7125e1ebc109868f111e1f7c09b84d7069213bc0b4816b02da0bac011889f033e00c422d803308720ec41ef80750186007402a403387c22d8403a840911a500c6497813700661a8c2d58041009e0e340698052804715640d280191692030a010c2550c46185420e85350c861e9c4978afd0f621d9c3d489210f661ba435a827708ce01e42a88021078a00c41a4816b0045018634787fc804f0a3c01382110096034c09f82da80ab1a8c020404985520122029ca390b6d010610c829f0d5100ce29b87770e16086431784d70a02145c28a819b063a08dc060402f8ab217842f385a50346006419b833116e2030a013c28f05b20b840a780d2804304dc30a846717be09c403c83cb0352030c17c82c90041008e13b87a912421ecc37487ab026e119c2a8807905ee03cc2f4802f03560dd200bc001005200344888623007a14d430a801709ae00042e4814b09562684486841b0d1e1f7c447885110d6008c10c8007004e234c18583270d8600cc2c180050ed61e9c12886430bfe158c5e640058b060c2c30a84d70eee001404f81fd059206046264033807a1a3c42880330ed631fc5064033911e1f7c20d86230a6a18540198c7f0691009e21282c68047086413b841b0c4614d430a84d708ce0bc40db80270ef21c9c01185930b0604e403e83c90d6606b462d817f02ce1dd200bc001002e00a634a8014802f003401489110426156402080170346050c2d285e10f3a00342d285b7042615641b385e10002057c14884a90b1a162c5ec40418426156400b82de806f135c5ef82f10e9a1d24374892718b613bc0e181c10aa100ce3bb8a470e9e1c2c26b830b064e08640028231045e0fac1f685f90966096c4d282f50359009e1d581570ca213e2011c2f108ce135c4c285790ed61dd43b9876f0bf20eac38586ff0d62104403e8027035a098412d802301da03640f0816b0392014c1ba402780660e241b04023839603b413040218d721d7c010849500aa12d200bc9fb0345003600086990002002e34788828003000400582af042e040c109804b094216dc0f582dc801700f400080370c2a223c3ef88510c4e005c01180a500161ff412a8723050a21ac10c802711a6162c24e85bd0b6e19142cb858d15ee01841ac800d118e01ec3be82d70b4e169402084d7002a190c2c4810f0f4e0d243bb894d02d605b42be407b918e00f416f81190426109c00a8c1f0b120142013c72304aa189c30a840f0132009c2db807b025a1df416b85a70b4a07d402080150c8616243d983490d6a05a40ed80c080f7189c12a8099004e16dc2d5840f0c2a0b7c0fd8213002a14fc2c486430f4e1ebc3a085cf070e03bc267845b0362231c216847b08ea227c0548af6804f103c30a848d0942012c16f8041025a12ec25f86430f4e1ecc3a786b5140e0fa405e88c7074e2dd2005c0a510a20b0c0ac8a1b05be07ec109804b002a043425080910a7e16242db88d30b56002c435802703f210cc24288c7099a03bc03a845b070e31cc4d585ce804f08642db85ab0b1214fc05b86270c2a223c3ef889f0826102c21788c70752026c178808b0f2a166c2e785bd070e0e3c1c58645099e116c1e185790e861d343a484d909b61c2c374892701b6150414e816902760de2011c0170706000200bc03d000200dc42886270c2a0a5415482b301a621ac02581e904320104044803b0046162c24e82730ffa095400b86430f4e1ea44978921047a024c21188c70352009c01fc7fd118e01e444787df007a227c02883c91589008e06981e90076022413782b30096010442882a910d608640ad82950c4e185446980e30ffa008c01f80b3015e227c18988c700f6023c1cc808d07420052046c8d3111e1f7c2c4808b011a16d457b843b01e205a40ce851f0349023e0ad8155099e0dc401c408d8b3601643058381086a149a03dc8d3118e0ea41ff803b0566012c02080d302b61f7c246859f097a03ac2f180150b12026c3a883e9012615c2020c53f008101762c5818e8083010400a4037800200dc10b8103042602e201bc07b000200f434680150426081c02080490d060e7c0f382df04de1694040805d012a16dc24e84bf09821e242f1857b070600dc0478255107e0324003808d0c12) (ReplayFast.packedGroup 6 0x1ad44a440358012227a00ac0030029009634a8001003e002400a80890086084c0be85a506a5008e346801f002a1a3c001c0090112084c0298003172a0e7a001c21300a6008c16a8002804700241dd803e803b1a2c00e401f8d0a00760108009002a009c044807b0086084c00b86870329005e00b80008027000444f8bed11a500462d583fa801b000418a878903420032001c2130012034c1d0807d0bca000c102400f82662c1a006c41f02121fc2004c021003a007c3fe8025004e2fa4004825500262142004c001003a00940138be901a6007c03b886b044e114c00785390ffa006c4638419007a01e430b8623001a0d343d387a90f5624bc3a78921022e00242c3801101460934469804d01260ea4086825f15e500263fe88c700f2214457e806d00d2008c46983a90011008e213849d0b160fda007c00f003b003400e808a803f007c346800f802a00342888067001d007e340800d002a007600080630086064c00bc1f50a39003e006839b001e00f404085110efa00d401c84cf072a175a006c021007a1a3c3fe800d11a600940138be9044e006c03a88c70c2e119c54d874d0d6a060c42886870027028c2c38ade801b1a3c012802717d21a1c34a80d3002a0034031808515ed004601280270045003e01b801e800b021c02a4001801e004c002801d0002008423e4005801e004c00b80b88003016c0308057004e00ec1b58017000a00045f480110525004e007867f014e022c013805700c200740098044802f151c2a780170736013c035813c8023034c008401f8736007c01685e6802f005c02b854700de18b200bc59b00ae151c0b1400f801e008400e868f08f9003e343868f001e0c6434a8058801f005c007801480b7009c02d403d851e00f202cc59b00ae23bc2a3854f00e618b403280590a4e020c251831281171a1400a408980520052007c00f01bd00060bc8000810b159c000408389e2000203ec2e9000101ee248800080ef113c000407385360002037c1d7000101ae1e8800080c7098c00040618a96000202dc3f10001015e270800080ab24fc000405383ba0002028c0fd0001013e0988000809310ac000404782ea0002022c7a30001010e53d800080832fac000403f8456000201ec97b000100ee2838000806f154c00040358b3a0002019c505000100c62848000805f138c000402d841e0002014c5550001009e0bb8000804b155c000402192aa000200ec00109c2152c0bb85070a920c0411384af079e0344370401b92da0002007c4e90003007400080290036003c0cc401b804e001c010802d001e009400087fd00360954342801501aa214200dc02d001e00ec017801b002a1a0c08281f7032500be01287fd00f200b4007803b00021884013803d113e006c2a18ac5002a05a402883830af607541a84025804a00b600080298d1200844414027804200043448883001e01ba012c00f01f5008e5f4830e80371a14000400f80021a140108015003a0004344888304260094003800f0a9e006c428832b076a1da4253812b05a607c410f80768037007400086891106003c01e8025000e00a444f854302ca21ac013861504aa086415080cf01c60ecc469400f803a00043448883004a001c014889f004e107c0b2821301ae268443580b7111e1f7c01e861509ae14d4007802310a20ed413588d3061600b40a3877d02b6061c4d785730056024c034819d192a05a426284c906fe2ed43ad82eb003626e42d581de805b0074195821301ae000416f8a81055a0aac1d080f9005a12b426780a108f60f4c16980390cd6089a016c00106aa057c28e801a80471934310825504320a8432180e30f4e1c2c0118c9b16ce110c1d74029803a00041cd81930a220474216815f0ad2122c2658c9d028e13fc2564025803a0004344888302ca084c06b89a110d6009c05b83bd004a153c009802910a20cac3b4818b094e1c0416a82d300d6019c1a380b1086d00a601e889f05e2150c03c8419077a02dc000862104aa1f6c35780510f4e06f404b401382ca084c1cd82450326144448782df002616ec26781290581009600e80010d12220c10980d7004e01e420c816510d619344d0888f0fbe00f430a84d70a6a00a4428802d113e003c012830f1502234c1cf853116fa076410e86a0804b00f4178853509ae185402780450086056c1d0839f052a0094277802f0b0612341408138804b000401e876b0ee61c2c35880250c0215da017c03d0a6a135c000864d0c42185427789b90af6164c2c1816b037a006c3e185ab038a02aa016c21301ae01e420c85110ab2042c2bd839f05be011c4d789ad025a320c049801902d202ec36e8a0c805300f429a84d7077a000432680b70c42185412a821905421f6c07187a711a61f144a683ab007e0e6c0c980e1084e16ac3da84ca804f0074000868911061ff40ac8027000e10bc45d40278002007434488830ffa0004255886b0c9a0564310803d073a02141098911051e071c0f380270a9e00a41898513058204a40928123099e0e5c04180e500e618243cf4029885200b4266849f01d2020c1dc8a3e804f02140e3889f082a150c255886b1222214410c861509ae009c46983a9179a0eb2013c085038e0c5444f82f1082a150c255886b1222214410c821303ce0e740ac8429005a134c1a384cd070e0e8457b849f009a))) (q (ReplayFast.packedGroup 4 0xe6c3f5800700f2002420c862300c6009c04283570b2e1264008857b00ce13dc26786d90f5204b43ed80c301ba00642ea805280230004001839b006e1c840208a19039a16f2006c00300020904440802d0fd6012400682eb000e106403c800b11060c9423782ff05ce0f12005c0030015003600180011102082c0b98089005a00240238033062a21c426a88830c261a3c0d085e1002221e2004c6890436000e00689110002005c009800d0ffa00241578587000600f4126824b006a024c0bd80150fbe2a1447788d30a760c2c20681ff0e86006c0038079075229e44cd861718e60d6c3a982f308c20df439c809e801300240454017801a244401140158002127402e85b70b1a07d42e240038006004e00e800d0b0e0abc126806900a90026004802700f6010c109802900a6005c2f2805f0055000e2e48002801b008401188510002007c0118025006a00542e487fd0012003418a80270026068424e858b007600e4100802f069e15a418180308073000400f858b00120c5401c403b8002007c2c5849d00120c5403f80398c1a089c03483fc8027000403b886b0a720954311800911a60c2c04c870502f600ec14a80390b56004c3d380c509a100ee00080990432188c45b80cd0e0e17b43d24039804e16dc24684a107da012c3ab819d05be) (q (ReplayFast.packedGroup 2 0x1400d800b00e2012407380508003000c00088810c461fac3e7886f0012003400d80070832185c0058883000a01e4237801105fe0c5429e8a310e8a1e9c3d987a9054e1ddc35a892109ee162c24e800f078a08541e385950b0a0e9c2fe84b107fa024c05f80bd063a04bc28a851903c6121a008c0010006) (ReplayFast.packedGroup 0 0x42006c0658003013a000c3f580091102000419480270446))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h60 h64 h73 h84 h90 h92 h122 h126
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3961,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1197,Z2225,(R u57 Z2928 57)⟩,⟨⟨(R u73 Z467 73),Z4075,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1516,Z2373,(R u64 Z3266 64)⟩,⟨Z694,Z1755,Z2586,Z3572⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),Z2758,Z3792⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4002,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2250,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u73 Z520 73),Z4113,(R u73 Z520 73),(R u73 Z520 73)⟩,Z1566,Z2418,Z3319⟩,⟨(R u71 Z742 71),Z1839,Z2632,Z3647⟩,⟨(R (R u84 Z1020 84) u92 92),Z2057,Z2795,Z3840⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4039,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1366,(R u37 Z2291 37),(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z571,Z4134,Z571,Z571⟩,Z1605,Z2470,Z3375⟩,⟨Z788,Z1870,Z2659,Z3706⟩,⟨Z1094,Z2126,Z2847,Z3877⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4057,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1472,Z2336,(R u64 Z3172 64)⟩,⟨⟨(R u73 Z626 73),Z4153,(R u73 Z626 73),(R u73 Z626 73)⟩,(R (R Z1658 u92 92) u128 128),(R u121 Z2516 121),Z3439⟩,⟨(R u1 Z814 1),Z1931,(R u37 Z2712 37),Z3754⟩,⟨(R u7 Z1146 7),(R Z2169 u122 122),(R Z2907 u128 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1219 84),Z2230,(R u121 Z2937 121)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4087,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R u90 Z1531 90),(R Z2380 u126 126),(R u64 (R u60 Z3271 60) 64)⟩,⟨Z701,Z1765,(R Z2592 u122 122),Z3579⟩,⟨(R u84 Z950 84),Z2022,Z2766,Z3818⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4007,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2256,(R u57 Z3010 57)⟩,⟨⟨Z526,Z4118,Z526,Z526⟩,Z1583,Z2430,Z3325⟩,⟨(R u71 Z751 71),Z1845,Z2642,Z3656⟩,⟨Z1025,(R u57 Z2067 57),(R Z2805 u126 126),Z3859⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4043,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨⟨Z581,Z4139,Z581,Z581⟩,(R u64 Z1616 64),Z2479,Z3386⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),Z2676,Z3712⟩,⟨Z1100,Z2141,Z2859,Z3882⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4061,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R Z1496 u89 89),Z2344,Z3251⟩,⟨⟨(R Z649 u69 69),Z4158,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3458⟩,⟨Z864,(R u101 Z1936 101),(R u101 Z2729 101),Z3763⟩,⟨(R u71 Z1163 71),Z2193,(R u57 Z2915 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1225 84),Z2234,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u90 Z485 90),Z4103,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1543 90),Z2404,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u7 Z720 7),Z1799,Z2604,Z3613⟩,⟨(R u84 Z999 84),Z2035,Z2771,Z3824⟩⟩,⟨⟨⟨Z264,Z4011,Z264,Z264⟩,Z1349,Z2264,(R u57 Z3015 57)⟩,⟨⟨(R u73 Z535 73),Z4124,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1588,Z2439,Z3337⟩,⟨Z764,Z1857,Z2646,Z3665⟩,⟨Z1038,(R u121 Z2093 121),Z2830,Z3863⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4048 u126 126),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1400,(R u101 Z2316 101),(R u57 Z3124 57)⟩,⟨⟨(R Z595 u92 92),Z4143,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1627,(R Z2486 u128 128),Z3424⟩,⟨Z799,(R u101 Z1895 101),(R u84 Z2683 84),Z3718⟩,⟨Z1120,Z2154,Z2886,Z3915⟩⟩,⟨⟨⟨(R u73 (R u65 Z431 65) 73),Z4067,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1502,Z2349,Z3257⟩,⟨⟨Z670,Z4164,Z670,Z670⟩,Z1726,Z2563,Z3486⟩,⟨(R Z887 u20 20),(R u101 Z1940 101),(R u101 Z2738 101),Z3780⟩,⟨(R u71 Z1171 71),Z2201,(R u57 Z2920 57),Z3951⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3978 u126 126),Z141,Z141⟩,(R u57 Z1248 57),(R u60 Z2239 60),(R u57 Z2951 57)⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,Z1558,Z2411,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R u71 Z733 71),Z1818,Z2618,Z3619⟩,⟨(R u84 Z1008 84),Z2052,Z2780,Z3830⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4016,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1362,(R Z2274 u124 124),(R u121 Z3039 121)⟩,⟨⟨Z554,Z4130,Z554,Z554⟩,Z1595,Z2463,Z3352⟩,⟨Z775,Z1865,(R u60 Z2652 60),Z3675⟩,⟨Z1076,(R u121 (R u73 Z2106 73) 121),Z2837,Z3873⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4053,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1468,Z2325,(R u121 Z3149 121)⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,(R (R Z1654 u92 92) u128 128),(R u57 Z2493 57),Z3433⟩,⟨Z803,Z1905,(R u84 Z2692 84),Z3733⟩,⟨Z1129,(R Z2164 u122 122),Z2895,Z3927⟩⟩,⟨⟨⟨Z453,Z4071,Z453,Z453⟩,Z1509,Z2362,(R Z3261 u128 128)⟩,⟨Z678,Z1732,Z2567,Z3501⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1971 7) 37),Z2748,Z3786⟩,⟨Z1177,Z2220,(R u57 Z2924 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3963,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u84 Z1213 84),(R u60 Z2226 60),(R u57 Z2929 57)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),(R Z4077 u126 126),(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1520,(R Z2376 u126 126),(R u64 Z3268 64)⟩,⟨Z696,(R (R Z1760 u66 66) u97 97),(R Z2588 u122 122),Z3574⟩,⟨(R Z938 u20 20),(R u101 (R u71 Z1999 71) 101),Z2760,Z3801⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4003,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2251,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u73 Z522 73),Z4114,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1580,Z2420,Z3321⟩,⟨(R u71 Z745 71),Z1842,Z2637,Z3651⟩,⟨(R (R u84 Z1021 84) u92 92),Z2059,(R Z2801 u126 126),Z3841⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4040,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1367,(R u37 Z2294 37),(R u60 Z3076 60)⟩,⟨⟨Z572,Z4135,Z572,Z572⟩,Z1606,Z2472,Z3382⟩,⟨Z790,(R u37 Z1873 37),(R u60 Z2661 60),Z3707⟩,⟨Z1095,Z2138,Z2850,Z3879⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1475,Z2339,Z3183⟩,⟨⟨(R u73 Z631 73),Z4154,(R u73 Z631 73),(R u73 Z631 73)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2519 121),Z3443⟩,⟨(R u1 Z823 1),(R u101 Z1932 101),(R u37 Z2714 37),Z3756⟩,⟨(R u7 Z1148 7),Z2170,(R Z2909 u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3970,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1221 84),(R u60 Z2231 60),(R u121 Z2939 121)⟩,⟨⟨(R u90 Z478 90),Z4091,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1532 90),(R Z2381 u126 126),(R u64 Z3272 64)⟩,⟨Z703,Z1773,(R Z2593 u122 122),Z3589⟩,⟨(R u84 Z952 84),Z2023,Z2767,Z3820⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4008,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2258,(R u57 Z3012 57)⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,Z1584,Z2432,Z3327⟩,⟨Z754,Z1848,Z2643,Z3658⟩,⟨Z1027,(R u57 Z2070 57),Z2806,Z3860⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4044,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1389 u89 89) u92 92),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨⟨Z583,Z4140,Z583,Z583⟩,(R u64 Z1619 64),(R Z2482 u128 128),Z3388⟩,⟨Z796,(R u101 Z1889 101),(R u84 Z2677 84),Z3713⟩,⟨Z1101,Z2143,Z2862,Z3901⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),(R Z4063 u126 126),(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R Z1498 u89 89),Z2346,Z3252⟩,⟨⟨Z652,(R Z4160 u126 126),Z652,Z652⟩,Z1712,Z2542,Z3472⟩,⟨Z871,(R u101 Z1937 101),(R u101 Z2732 101),Z3775⟩,⟨(R u71 Z1165 71),Z2194,(R u57 Z2916 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1226 84),(R u60 Z2235 60),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R Z1550 u126 126),Z2406,(R u64 Z3279 64)⟩,⟨(R u7 Z722 7),(R (R Z1813 u67 67) u97 97),Z2610,Z3614⟩,⟨(R u84 Z1000 84),Z2048,Z2772,Z3825⟩⟩,⟨⟨⟨Z267,Z4012,Z267,Z267⟩,Z1353,Z2267,(R u121 Z3036 121)⟩,⟨⟨Z538,Z4125,Z538,Z538⟩,Z1589,(R u64 Z2443 64),Z3338⟩,⟨Z769,Z1858,Z2647,Z3668⟩,⟨(R (R Z1070 u69 69) u81 81),(R u121 Z2096 121),Z2833,Z3864⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4049,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u60 Z1401 60),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨(R Z596 u92 92),(R Z4145 u126 126),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1634,(R Z2487 u128 128),Z3425⟩,⟨Z800,(R u101 Z1896 101),Z2685,Z3721⟩,⟨Z1123,Z2156,Z2888,Z3921⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z4068,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1503,Z2353,(R Z3258 u128 128)⟩,⟨⟨Z675,(R Z4167 u126 126),Z675,Z675⟩,Z1727,Z2564,Z3488⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 Z1941 101),(R u101 Z2740 101),Z3782⟩,⟨(R u71 Z1172 71),Z2217,(R u57 Z2921 57),Z3952⟩⟩⟩,⟨⟨⟨⟨Z156,Z3979,Z156,Z156⟩,(R u57 Z1250 57),(R u60 Z2240 60),(R u57 Z2952 57)⟩,⟨⟨Z512,Z4109,Z512,Z512⟩,Z1559,Z2412,(R u64 Z3284 64)⟩,⟨(R u71 Z736 71),Z1821,Z2619,Z3620⟩,⟨(R u84 Z1012 84),Z2054,Z2783,Z3833⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4034,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1363,Z2276,(R u121 Z3040 121)⟩,⟨⟨Z568,Z4131,Z568,Z568⟩,Z1597,Z2465,Z3353⟩,⟨Z783,Z1867,Z2653,Z3689⟩,⟨Z1082,(R u121 (R u73 Z2109 73) 121),Z2839,Z3874⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4054,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1469,Z2329,(R u64 Z3160 64)⟩,⟨⟨Z609,Z4149,Z609,Z609⟩,(R (R Z1655 u92 92) u128 128),(R u57 Z2497 57),Z3434⟩,⟨Z804,(R u37 Z1910 37),Z2700,Z3739⟩,⟨(R u7 Z1132 7),(R Z2166 u122 122),Z2897,Z3929⟩⟩,⟨⟨⟨Z455,Z4072,Z455,Z455⟩,Z1510,Z2366,(R Z3262 u128 128)⟩,⟨Z681,Z1749,Z2573,Z3505⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2753,Z3787⟩,⟨Z1182,Z2221,(R u57 Z2925 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z1215 84),Z2227,(R u121 Z2935 121)⟩,⟨⟨(R u73 Z470 73),Z4078,(R u73 Z470 73),(R u73 Z470 73)⟩,(R u90 Z1527 90),(R Z2378 u126 126),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z697,(R (R Z1761 u66 66) u97 97),(R Z2589 u122 122),Z3577⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z2000 71) 101),Z2762,Z3805⟩⟩,⟨⟨⟨Z185,Z4005,Z185,Z185⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2253,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u73 Z523 73),Z4115,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1581,Z2424,Z3322⟩,⟨(R u71 Z748 71),Z1843,Z2639,Z3652⟩,⟨(R (R u84 Z1022 84) u92 92),Z2060,(R Z2803 u126 126),Z3854⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4041,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1384,Z2299,Z3105⟩,⟨⟨Z573,Z4136,Z573,Z573⟩,(R u64 Z1610 64),Z2474,Z3384⟩,⟨Z791,(R u37 Z1879 37),(R u60 Z2664 60),Z3708⟩,⟨Z1097,Z2139,Z2855,Z3880⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4059,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1494 u89 89),Z2341,Z3211⟩,⟨⟨(R u73 Z638 73),(R Z4156 u126 126),(R u73 Z638 73),(R u73 Z638 73)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3446⟩,⟨(R u1 Z830 1),(R u101 Z1933 101),(R u37 Z2719 37),Z3757⟩,⟨(R u7 Z1149 7),Z2183,(R Z2910 u128 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1222,Z2232,(R u121 Z2940 121)⟩,⟨⟨Z479,Z4095,Z479,Z479⟩,(R u90 Z1537 90),Z2382,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z705,Z1787,Z2594,Z3591⟩,⟨(R (R Z969 u67 67) u81 81),Z2029,Z2768,Z3821⟩⟩,⟨⟨⟨Z247,Z4009,Z247,Z247⟩,Z1341,Z2260,(R u57 Z3013 57)⟩,⟨⟨(R u73 Z531 73),Z4121,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1585,Z2434,Z3328⟩,⟨Z758,Z1852,Z2644,Z3661⟩,⟨Z1028,(R u57 Z2076 57),Z2807,Z3861⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4045,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1390 u89 89) u92 92),(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨⟨Z587,Z4141,Z587,Z587⟩,(R u64 Z1622 64),(R Z2484 u128 128),Z3390⟩,⟨Z797,(R u101 Z1891 101),Z2679,Z3715⟩,⟨Z1102,Z2144,(R u64 Z2867 64),Z3907⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4064,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R Z1499 u89 89),Z2347,Z3253⟩,⟨⟨Z657,Z4161,Z657,Z657⟩,Z1723,Z2551,Z3477⟩,⟨Z883,(R u101 Z1938 101),(R u101 Z2734 101),Z3776⟩,⟨(R u71 Z1167 71),Z2195,(R u57 Z2917 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1227 84),(R u60 Z2237 60),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z499,Z4106,Z499,Z499⟩,Z1553,Z2408,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u7 Z723 7),(R (R Z1814 u67 67) u97 97),Z2615,Z3615⟩,⟨(R u84 Z1002 84),Z2049,Z2773,Z3827⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1355,(R Z2270 u124 124),(R u121 Z3037 121)⟩,⟨⟨(R Z544 u67 67),(R Z4128 u126 126),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1592,Z2457,Z3339⟩,⟨Z770,Z1859,(R u60 Z2649 60),Z3670⟩,⟨(R (R Z1072 u69 69) u81 81),(R u121 (R u73 Z2100 73) 121),Z2834,Z3866⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4050,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u60 Z1404 60),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨(R Z597 u92 92),Z4146,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1635,Z2488,Z3427⟩,⟨Z801,(R u101 Z1901 101),(R u84 Z2686 84),Z3722⟩,⟨Z1124,Z2158,Z2889,Z3923⟩⟩,⟨⟨⟨Z440,Z4069,Z440,Z440⟩,Z1504,Z2356,(R Z3259 u128 128)⟩,⟨Z676,Z1728,Z2565,Z3491⟩,⟨(R u84 Z903 84),Z1957,(R u101 Z2742 101),Z3783⟩,⟨(R u71 Z1174 71),Z2218,(R u57 Z2922 57),Z3953⟩⟩⟩,⟨⟨⟨⟨Z159,Z4000,Z159,Z159⟩,(R u57 Z1253 57),(R u60 Z2242 60),(R u57 Z2954 57)⟩,⟨⟨(R Z515 u9 9),Z4110,(R Z515 u9 9),(R Z515 u9 9)⟩,Z1564,Z2414,Z3317⟩,⟨(R u71 Z739 71),Z1822,Z2620,Z3644⟩,⟨(R (R u84 Z1017 84) u92 92),Z2055,Z2791,Z3835⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4035,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1364,(R u37 Z2278 37),(R u121 Z3041 121)⟩,⟨⟨Z569,Z4132,Z569,Z569⟩,Z1598,Z2466,Z3357⟩,⟨Z785,Z1868,(R u60 Z2655 60),Z3690⟩,⟨Z1083,Z2117,Z2841,Z3875⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4055,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1470,Z2333,(R u64 Z3161 64)⟩,⟨⟨(R (R Z620 u5 5) u9 9),(R Z4151 u126 126),(R (R Z620 u5 5) u9 9),(R (R Z620 u5 5) u9 9)⟩,(R Z1656 u128 128),(R u57 Z2499 57),Z3436⟩,⟨Z805,(R u37 Z1911 37),(R u37 Z2703 37),Z3742⟩,⟨(R u7 Z1135 7),(R Z2167 u122 122),Z2901,Z3931⟩⟩,⟨⟨⟨Z458,Z4073,Z458,Z458⟩,Z1514,Z2368,Z3263⟩,⟨Z686,Z1750,Z2577,Z3506⟩,⟨Z930,(R u37 (R u7 Z1974 7) 37),Z2755,Z3789⟩,⟨Z1184,Z2222,(R u57 Z2926 57),(R Z3958 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3965,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1217,(R u60 Z2229 60),(R u121 Z2936 121)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4079,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1528,(R Z2379 u126 126),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z700,(R (R Z1763 u66 66) u97 97),(R Z2591 u122 122),Z3578⟩,⟨(R u84 Z948 84),Z2011,Z2764,Z3816⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4006,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2254,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,Z1582,Z2427,Z3323⟩,⟨(R u71 Z749 71),Z1844,Z2641,Z3653⟩,⟨Z1023,Z2064,(R Z2804 u126 126),Z3858⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4042,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1386,(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨Z574,(R Z4138 u126 126),Z574,Z574⟩,(R u64 Z1613 64),Z2476,Z3385⟩,⟨Z794,(R u37 Z1880 37),Z2674,Z3710⟩,⟨Z1098,Z2140,Z2858,Z3881⟩⟩,⟨⟨⟨Z386,Z4060,Z386,Z386⟩,(R Z1495 u89 89),Z2342,Z3237⟩,⟨⟨(R u73 Z644 73),Z4157,(R u73 Z644 73),(R u73 Z644 73)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2537 u81 81) u97 97),Z3452⟩,⟨Z833,(R u101 Z1934 101),Z2722,Z3762⟩,⟨(R u71 Z1158 71),Z2191,(R Z2911 u128 128),Z3943⟩⟩⟩,⟨⟨⟨⟨Z61,Z3972,Z61,Z61⟩,Z1223,(R u60 Z2233 60),(R u121 Z2942 121)⟩,⟨⟨(R u90 Z482 90),(R Z4099 u126 126),(R u90 Z482 90),(R u90 Z482 90)⟩,(R u90 Z1538 90),Z2395,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u7 Z716 7),Z1788,Z2597,Z3596⟩,⟨(R u84 Z997 84),Z2030,Z2770,Z3823⟩⟩,⟨⟨⟨Z261,Z4010,Z261,Z261⟩,Z1346,Z2262,(R u57 Z3014 57)⟩,⟨⟨(R u73 Z532 73),Z4122,(R u73 Z532 73),(R u73 Z532 73)⟩,Z1586,Z2435,Z3331⟩,⟨Z759,Z1855,Z2645,Z3663⟩,⟨Z1032,(R Z2086 u9 9),Z2819,Z3862⟩⟩,⟨⟨⟨Z334,Z4046,Z334,Z334⟩,(R (R Z1391 u89 89) u92 92),(R u101 Z2313 101),(R u57 Z3123 57)⟩,⟨⟨(R Z593 u92 92),Z4142,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u64 Z1624 64),(R Z2485 u128 128),Z3417⟩,⟨Z798,(R u101 Z1892 101),(R u84 Z2680 84),Z3716⟩,⟨Z1103,Z2152,Z2882,Z3909⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4065,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1500,Z2348,Z3255⟩,⟨⟨Z659,(R Z4163 u126 126),Z659,Z659⟩,Z1724,Z2562,Z3479⟩,⟨(R (R Z885 u20 20) u26 26),(R u101 Z1939 101),(R u101 Z2736 101),Z3778⟩,⟨(R u71 Z1169 71),Z2196,(R u57 Z2918 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1228,Z2238,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z500,Z4107,Z500,Z500⟩,Z1554,Z2409,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u7 Z725 7),(R (R Z1817 u67 67) u97 97),Z2616,Z3616⟩,⟨(R u84 Z1006 84),Z2051,Z2776,Z3829⟩⟩,⟨⟨⟨Z288,(R Z4015 u126 126),Z288,Z288⟩,Z1358,(R Z2273 u124 124),(R u121 Z3038 121)⟩,⟨⟨Z546,(R Z4129 u126 126),Z546,Z546⟩,Z1594,Z2462,Z3351⟩,⟨Z771,Z1862,Z2650,Z3674⟩,⟨(R (R Z1075 u69 69) u81 81),(R u121 Z2102 121),Z2836,Z3868⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4051,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u60 Z1413 60),(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨⟨(R Z598 u92 92),Z4147,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1646,(R u57 Z2490 57),Z3432⟩,⟨Z802,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u84 Z2689 84),Z3724⟩,⟨Z1128,Z2161,Z2892,Z3925⟩⟩,⟨⟨⟨Z451,Z4070,Z451,Z451⟩,Z1508,Z2359,(R Z3260 u128 128)⟩,⟨Z677,Z1729,Z2566,Z3500⟩,⟨(R u90 (R u84 Z905 84) 90),(R u37 (R u7 Z1962 7) 37),(R u101 Z2745 101),Z3784⟩,⟨(R u71 Z1175 71),Z2219,(R u57 Z2923 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z4001,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u90 Z1331 90),(R u60 Z2243 60),Z2999⟩,⟨⟨(R Z519 u9 9),(R Z4112 u126 126),(R Z519 u9 9),(R Z519 u9 9)⟩,Z1565,Z2415,Z3318⟩,⟨(R u71 Z740 71),Z1828,Z2627,Z3645⟩,⟨(R (R u84 Z1018 84) u92 92),Z2056,Z2792,Z3837⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4038,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1365,(R u37 Z2290 37),(R Z3050 u124 124)⟩,⟨⟨Z570,Z4133,Z570,Z570⟩,Z1600,Z2468,Z3359⟩,⟨Z787,Z1869,(R u60 Z2658 60),Z3696⟩,⟨Z1089,Z2122,Z2843,Z3876⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4056,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1471,Z2335,Z3166⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z4152,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,(R (R Z1657 u92 92) u128 128),(R u57 Z2503 57),Z3437⟩,⟨Z809,(R u37 Z1912 37),(R u37 Z2710 37),Z3752⟩,⟨(R u7 Z1139 7),(R Z2168 u122 122),(R Z2906 u128 128),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R (R Z465 u9 9) u26 26),Z4074,(R (R Z465 u9 9) u26 26),(R (R Z465 u9 9) u26 26)⟩,Z1515,Z2370,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z688,Z1752,Z2583,Z3534⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),Z2757,Z3791⟩,⟨Z1196,Z2223,(R u57 Z2927 57),Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
