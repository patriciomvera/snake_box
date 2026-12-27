import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 126456051843126) (lf 12148056227) (lf 12148056227)) (lf 9371810785588483047582) (lf 9445746397716005191888)) (node (node (lf 112711552966797) (lf 3227973) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 15301640271) (lf 26941055131661) (lf 26941055131661)) (lf 99135754527527676485861384) (lf 136904835899593)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 132505178579145) (lf 9372026984762097385646)) (node (node (lf 2214846487) (lf 126454038577176) (lf 2214846487) (lf 2214846487)) (lf 35738222026805) (lf 136903761928345) (lf 15906611389))) (node (node (node (lf 2483101701) (lf 3424537) (lf 2483101701) (lf 2483101701)) (node (lf 56628003266595) (lf 12885450816) (lf 56628003266595) (lf 56628003266595)) (lf 96718788228420168508112928) (lf 130307766132933)) (node (node (lf 1695919) (lf 3375445) (lf 1695919) (lf 1695919)) (node (lf 130304812916909) (lf 123159664394326) (lf 130304812916909) (lf 130304812916909)) (lf 647245) (lf 16846282987)) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366241173668) (lf 6241820693) (lf 132507192074417)) (node (node (lf 35736342749213) (lf 123155772080156) (lf 35736342749213) (lf 35736342749213)) (lf 103916399599773) (lf 14698569883) (lf 1153061709118554302))) (node (node (node (lf 319495) (lf 3260711) (lf 319495) (lf 319495)) (node (lf 15637733541) (lf 1695939) (lf 15637733541) (lf 15637733541)) (lf 1728707) (lf 128108608643239)) (node (node (lf 14027071633) (lf 3342687) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 130307900350637)) (node (node (lf 972861642219094152) (lf 1597575) (lf 972861642219094152) (lf 972861642219094152)) (lf 855784546461073558) (lf 999917878962176150) (lf 1859763)) (node (node (lf 123705863954585) (lf 123156845821996) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244511) (lf 53332690034775) (lf 17249067249))) (node (node (node (lf 10268844169) (lf 3522871) (lf 10268844169) (lf 10268844169)) (node (lf 32438613270563) (lf 13422420040) (lf 32438613270563) (lf 32438613270563)) (lf 1026932878448541828) (lf 66528037642341)) (node (node (lf 46730922074131) (lf 3506535) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446929) (lf 778319) (lf 62129856897071)) (node (node (lf 981871590655615122) (lf 17046757502) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289750364184) (lf 53332287332377) (lf 140754200363224)) (node (node (lf 2886000675) (lf 123157382692916) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 8265145767599913156766) (lf 141303956250817)))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 105565599039546) (lf 12148121765) (lf 12148121765)) (lf 35738356260913) (lf 9445746396616225063072)) (node (node (lf 647185) (lf 3424585) (lf 647185) (lf 647185)) (node (lf 59927477755949) (lf 16107823216) (lf 59927477755949) (lf 59927477755949)) (lf 119311039013063) (lf 16712081641)) (node (node (lf 47832447000599) (lf 3473785) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 10805829787) (lf 94568469331996) (lf 10805829787) (lf 10805829787)) (lf 33539064438813) (lf 1117012018962432152) (lf 137454792966332))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 13893107776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 141300197728433) (lf 1062977070778040484)) (node (node (lf 5435957261) (lf 3539285) (lf 5435957261) (lf 5435957261)) (node (lf 8707655931444491223180) (lf 136353804124246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1695949) (lf 1941613)) (node (node (lf 84628054252200188107210772) (lf 10470088732) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366241058964) (lf 1540282755513507862) (lf 141303419347121)) (node (node (lf 35736342732825) (lf 136349911810076) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 53332555816989) (lf 2105473))) (node (node (node (lf 1368199) (lf 3375405) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 14362894422) (lf 11879620745) (lf 11879620745)) (lf 55530505183301) (lf 131407143526567)) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 100344827939109294114897932) (lf 16175177933)) (node (node (lf 32437673631771) (lf 688135) (lf 32437673631771) (lf 32437673631771)) (lf 104465886920854) (lf 1777753) (lf 991317)) (node (node (lf 123708011454621) (lf 136350985551916) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 69825364451415) (lf 141304358969569))) (node (node (node (lf 7379382255801213173892) (lf 3506491) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 123158724870216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217785703672605851654) (lf 136904835916005)) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 1827023) (lf 69826438291503)) (node (node (lf 85835946946058649289785356) (lf 100065759117336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1414164371881812010) (lf 53332287234073) (lf 2056379)) (node (node (lf 15235063971) (lf 136351522422836) (lf 15235063971) (lf 15235063971)) (lf 140200686117023) (lf 106390194929471084095537232) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 12482936890) (lf 15369412773) (lf 15369412773)) (lf 35738356228129) (lf 15772475619)) (node (node (lf 1187975) (lf 3244363) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 17047347326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013061) (lf 1925227)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 8855446076609906966728) (lf 111225344864161882050265136)) (node (node (lf 10671579287) (lf 105563585773596) (lf 10671579287) (lf 10671579287)) (lf 33538661785629) (lf 1558297154291458074) (lf 1720445434923434046))) (node (node (node (lf 13221601413) (lf 3375389) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 125357211287616) (lf 12282355879) (lf 12282355879)) (lf 1153027620231151776) (lf 1892455)) (node (node (lf 5436219409) (lf 3473751) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (lf 1794255) (lf 62129722662989)) (node (node (lf 119307280507029) (lf 12080701492) (lf 119307280507029) (lf 119307280507029)) (lf 1396149973103861798) (lf 119311441748167) (lf 8892402629997261095088)) (node (node (lf 53330676293661) (lf 102266124582956) (lf 53330676293661) (lf 53330676293661)) (lf 103915996946589) (lf 51132995575837) (lf 70927023743073))) (node (node (node (lf 40133315338245) (lf 3457327) (lf 40133315338245) (lf 40133315338245)) (node (lf 127555161342116) (lf 15302418532) (lf 127555161342116) (lf 127555161342116)) (lf 55531042086981) (lf 1071984270166769830)) (node (node (lf 12013707411) (lf 3375461) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 14832738501) (lf 15906676909)) (node (node (lf 87421711769747) (lf 15301640199) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136309) (lf 53332287348809) (lf 696373)) (node (node (lf 123708011454609) (lf 105565196386356) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705591) (lf 123710025195735) (lf 141304358772929))) (node (node (node (lf 42334217805837) (lf 3375425) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 136352864600136) (lf 129205167038635) (lf 129205167038635)) (lf 8486430125394151096454) (lf 132506789404873)) (node (node (lf 99516071190675) (lf 3309935) (lf 99516071190675) (lf 99516071190675)) (lf 11879686289) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 121506572230805) (lf 13087473688) (lf 121506572230805) (lf 121506572230805)) (lf 105016045559963) (lf 136904298930391) (lf 16846250171)) (node (node (lf 15235113123) (lf 12214362166) (lf 15235113123) (lf 15235113123)) (lf 140200551866543) (lf 106390194929469984315408416) (lf 3416479)))) (node (node (node (node (lf 873787397950718084) (lf 3211543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565637) (lf 126456320278586) (lf 125905692565637) (lf 125905692565637)) (lf 96718788228421268288241712) (lf 1876069)) (node (node (lf 1302663) (lf 3457357) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307602444) (lf 15435874388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 8560226109437932765320) (lf 16040960235)) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (lf 11363464596172608667668) (lf 14698602707) (lf 132507192107241)) (node (node (lf 14966579351) (lf 10469629980) (lf 14966579351) (lf 14966579351)) (lf 12953559227) (lf 14832853147) (lf 141304358887615))) (node (node (node (lf 7231862348606289805445) (lf 3359011) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 139650862661696) (lf 127005875364007) (lf 127005875364007)) (lf 565315) (lf 1612349146718330918)) (node (node (lf 10805715081) (lf 3211615) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 1925339) (lf 132507057873125)) (node (node (lf 88520954912905) (lf 12885426183) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973036613654) (lf 122609976631495) (lf 2056419)) (node (node (lf 53330676293649) (lf 109962706092076) (lf 53330676293649) (lf 53330676293649)) (lf 7084401006900703232156) (lf 15101304989) (lf 70926621089857))) (node (node (node (lf 9731907717) (lf 3359031) (lf 9731907717) (lf 9731907717)) (node (lf 127555161325704) (lf 16643981379) (lf 127555161325704) (lf 127555161325704)) (lf 112713432342661) (lf 57731273498697)) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 15906480269) (lf 62129856929895)) (node (node (lf 120409073885339) (lf 16107233392) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542169) (lf 48934106505241) (lf 140754200363224)) (node (node (lf 8265006124671624741008) (lf 12080242740) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672799) (lf 140202833862815) (lf 17248952545))) (node (node (node (lf 95117487743109) (lf 3506497) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053937981860438178) (lf 14362001487) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 15638257865)) (node (node (lf 99516071190661) (lf 3457393) (lf 99516071190661) (lf 99516071190661)) (lf 132503030833297) (lf 62127843385361) (lf 140203773485231)) (node (node (lf 8117414157133615939724) (lf 10201235480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227824150620029082) (lf 136903762043033) (lf 16846266557)) (node (node (lf 55528894341157) (lf 12214501430) (lf 55528894341157) (lf 55528894341157)) (lf 7084410014100092207262) (lf 123710025179345) (lf 3178761))))) (node (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 131953610063926) (lf 15369281699) (lf 15369281699)) (lf 9371806279240076607646) (lf 9445746397716005191840)) (node (node (lf 918820095555379332) (lf 3227975) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741897609229) (lf 15302516836) (lf 24741897609229) (lf 24741897609229)) (lf 114912455614661) (lf 16712016101)) (node (node (lf 30238247673875) (lf 3375481) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 132506252353741) (lf 9372022478413690945710)) (node (node (lf 2080595991) (lf 131951596797976) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 1117015867454570696) (lf 140754267504860))) (node (node (node (lf 4630585349) (lf 3473689) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 13087801408) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421873) (lf 130307766132901)) (node (node (lf 927837191354318982) (lf 3391829) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739076749) (lf 125358687682646) (lf 130303739076749) (lf 130303739076749)) (lf 745551) (lf 16040943787)) (node (node (lf 7896026205551422750854) (lf 10200743943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103366241173652) (lf 12544200349672429617172) (lf 141303419363505)) (node (node (lf 35736342749209) (lf 125354795368476) (lf 35736342749209) (lf 35736342749209)) (lf 12685107373) (lf 9224371956933029675162) (lf 1153061709118423230))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 688195) (lf 11879637129) (lf 11879637129)) (lf 1859779) (lf 131407277777063)) (node (node (lf 14027202705) (lf 3375457) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 139653412798566) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 15906726061)) (node (node (lf 972865490711134344) (lf 13422878792) (lf 972865490711134344) (lf 972865490711134344)) (lf 104465887019174) (lf 972895731106496662) (lf 1728691)) (node (node (lf 123708011454623) (lf 125355869110316) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956091) (lf 69825498701915) (lf 17249067233))) (node (node (node (lf 110511187435657) (lf 3309881) (lf 110511187435657) (lf 110511187435657)) (node (lf 58827831877675) (lf 13893173320) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 62129454227529)) (node (node (lf 29139004497941) (lf 3539303) (lf 29139004497941) (lf 29139004497941)) (lf 11216124826914795126800) (lf 909391) (lf 69826572574767)) (node (node (lf 981886983952629915) (lf 85772107743256) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 48933972287513) (lf 2089211)) (node (node (lf 1306066984232058915) (lf 125356405981236) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691372703) (lf 9371954918371161129118) (lf 141303956119745)))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 13087752250) (lf 11611185285) (lf 11611185285)) (lf 35738356260897) (lf 15504023779)) (node (node (lf 647199) (lf 3457353) (lf 647199) (lf 647199)) (node (lf 59926672416781) (lf 16643981391) (lf 59926672416781) (lf 59926672416781)) (lf 128107132035271) (lf 16175145161)) (node (node (lf 84023517438318590189256710) (lf 3506553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550856883) (lf 123709085524113) (lf 62129454063665)) (node (node (lf 10805829783) (lf 98966515908636) (lf 10805829783) (lf 10805829783)) (lf 35738221977645) (lf 1117015867454455960) (lf 140753327849660))) (node (node (node (lf 13221568645) (lf 3244315) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 12885590080) (lf 11745419427) (lf 11745419427)) (lf 141300197630113) (lf 1044961022799544484)) (node (node (lf 2214731785) (lf 3359063) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 139652339056726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1679555) (lf 62129722712165)) (node (node (lf 84628054252200188107210760) (lf 11543085063) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1499191) (lf 1540279456911376406) (lf 141303419314353)) (node (node (lf 53328528777241) (lf 139648446742556) (lf 53328528777241) (lf 53328528777241)) (lf 12953559221) (lf 53332555767885) (lf 70927023808625))) (node (node (node (lf 1630343) (lf 3391789) (lf 1630343) (lf 1630343)) (node (lf 15637815461) (lf 15033172035) (lf 15637815461) (lf 15637815461)) (lf 55531042054213) (lf 1071984270166999238)) (node (node (lf 1234000593027235859) (lf 3490145) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12819226791) (lf 14027432133) (lf 16175177901)) (node (node (lf 32437539397651) (lf 1106004) (lf 32437539397651) (lf 32437539397651)) (lf 855784546461073558) (lf 53332287348821) (lf 991285)) (node (node (lf 106113677861009) (lf 139649520484396) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956079) (lf 69825364418591) (lf 141304358969537))) (node (node (node (lf 24740152582149) (lf 3522875) (lf 24740152582149) (lf 24740152582149)) (node (lf 102816082665643) (lf 125357748158536) (lf 102816082665643) (lf 102816082665643)) (lf 98531217821735768159698950) (lf 128108608659657)) (node (node (lf 46731190509573) (lf 3506539) (lf 46731190509573) (lf 46731190509573)) (lf 12953460911) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 85837127663781805736280084) (lf 102264782405656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414164371881811994) (lf 66526963769369) (lf 17114816747)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 106389051217826615441096736) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3457297) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 117660227125306) (lf 15369281669) (lf 15369281669)) (lf 70922862583865) (lf 15504007331)) (node (node (lf 1302673) (lf 3293515) (lf 1302673) (lf 1302673)) (node (lf 90673421184014633310388236) (lf 14362001492) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 119310502109321) (lf 7449976939)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 8265082710607389065360) (lf 111225898279995991998988336)) (node (node (lf 12819095707) (lf 10469531676) (lf 12819095707) (lf 12819095707)) (lf 11658617006051033448476) (lf 14967087323) (lf 1720445434923302974))) (node (node (node (lf 11074183301) (lf 3391773) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 126456722931776) (lf 15503581351) (lf 15503581351)) (lf 1153027620231053472) (lf 61029942616103)) (node (node (lf 82209907429036952849055752) (lf 3490135) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (lf 1925327) (lf 62129722662957)) (node (node (lf 88520954929289) (lf 12214255623) (lf 88520954929289) (lf 88520954929289)) (lf 1396149973103861782) (lf 119311441748119) (lf 9445818464107209818288)) (node (node (lf 35736342700049) (lf 105564659515436) (lf 35736342700049) (lf 35736342700049)) (lf 12685058221) (lf 15101305051) (lf 70927023743041))) (node (node (node (lf 40133852209157) (lf 3178801) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044931881714614408) (lf 15436636262) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 46734412128261) (lf 1071983720075411622)) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 15906480325) (lf 15906480301)) (node (node (lf 102815008792731) (lf 15301927012) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 66526963769431) (lf 2039929)) (node (node (lf 8264866511433774596240) (lf 12080144436) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 140202833862875) (lf 17249018097))) (node (node (node (lf 9887797112474236461060) (lf 3408193) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 102816082649251) (lf 139651399532616) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489704943750) (lf 16175145191)) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (lf 16174686381) (lf 53331750395921) (lf 140203907735727)) (node (node (lf 121506572181645) (lf 109961363914776) (lf 121506572181645) (lf 121506572181645)) (lf 105015911211163) (lf 123709622509721) (lf 16846119099)) (node (node (lf 8338730055520019054755) (lf 13087719478) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866527) (lf 123710025212121) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 131953878499386) (lf 125906229436549) (lf 125906229436549)) (lf 96718788228421268288241696) (lf 13134568226422339960868)) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 16107044948) (lf 97318390292645) (lf 97318390292645)) (lf 8560262138234951729288) (lf 15906726115)) (node (node (lf 118209782145171) (lf 3441023) (lf 118209782145171) (lf 118209782145171)) (lf 99517816152213) (lf 14430134419) (lf 132507192107217)) (node (node (lf 14966841503) (lf 13892812828) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 14967070931) (lf 141304358756543))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 13422362691) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 581699) (lf 1612345848116068390)) (node (node (lf 11879456905) (lf 3244383) (lf 11879456905) (lf 11879456905)) (node (lf 91277957943850287122169894) (lf 136354743648356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1053962173398220994) (lf 16175177963)) (node (node (lf 119307817394325) (lf 12886007872) (lf 119307817394325) (lf 119307817394325)) (lf 105015642841255) (lf 122609976631447) (lf 2056403)) (node (node (lf 88521357631641) (lf 13892943916) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 14832738461) (lf 70926620958785))) (node (node (node (lf 10268778629) (lf 3424567) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 16644595832) (lf 1400875) (lf 1400875)) (lf 125907571875973) (lf 66528037642343)) (node (node (lf 14161240211) (lf 3408231) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 1695823) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 16643981319) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023605) (lf 66526426882073) (lf 17181909224)) (node (node (lf 8265006124671490523280) (lf 13893009460) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405487) (lf 140202699612375) (lf 17248952513))) (node (node (node (lf 112709673787525) (lf 3522881) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944579064430763) (lf 14362992726) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 44535120437257) (lf 136905372803301)) (node (node (lf 99516339626117) (lf 3482023) (lf 99516339626117) (lf 99516339626117)) (lf 12953460881) (lf 62128917192721) (lf 140203773452463)) (node (node (lf 8117414155484147122316) (lf 117657945423896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224227824150619963546) (lf 136904298930377) (lf 17248919773)) (node (node (lf 55528357404677) (lf 117659958689846) (lf 55528357404677) (lf 55528357404677)) (lf 9371810785588751548590) (lf 123710025179297) (lf 3211529))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 136351656640566) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 9445746397716005126304)) (node (node (lf 918828891648401540) (lf 3342663) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538393350181) (lf 15436734566) (lf 33538393350181) (lf 33538393350181)) (lf 119310502125765) (lf 15638241481)) (node (node (lf 30238650343447) (lf 3424633) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 123709085556881) (lf 1974385)) (node (node (lf 6375596059) (lf 136349643374616) (lf 6375596059) (lf 6375596059)) (lf 35738222026781) (lf 1008925627905540248) (lf 140754267504828))) (node (node (node (lf 4630618117) (lf 3490073) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 109964048269376) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744829) (lf 130307497435301)) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 126458199326806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 876623) (lf 15772442795)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 99517749035156) (lf 1761367) (lf 132507057856689)) (node (node (lf 53330676293663) (lf 126454307012636) (lf 53330676293663) (lf 53330676293663)) (lf 12685107357) (lf 1810525) (lf 1153061708313116862))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 15637815463) (lf 1597524) (lf 15637815463) (lf 15637815463)) (lf 1613893) (lf 128108608413863)) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 136355548954736) (lf 11745452199) (lf 11745452199)) (lf 5436448781) (lf 16175177957)) (node (node (lf 972865490711117960) (lf 1695751) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465887019158) (lf 999917878962077846) (lf 137454121795762)) (node (node (lf 88521223381137) (lf 126455380754476) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211759) (lf 69825498701911) (lf 17249067201))) (node (node (node (lf 13490069641) (lf 3359035) (lf 13490069641) (lf 13490069641)) (node (lf 32438747488291) (lf 13422461000) (lf 32438747488291) (lf 32438747488291)) (lf 56630687899719) (lf 66528037642313)) (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (lf 11879702701) (lf 1712335) (lf 69826438324327)) (node (node (lf 981886983952621714) (lf 94568200896536) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638576050203) (lf 66526426865689) (lf 2056427)) (node (node (lf 11208532131) (lf 126455917625396) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 1843297) (lf 9482770504547611443392)))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 109963645616186) (lf 15369347237) (lf 15369347237)) (lf 70922862583869) (lf 15772459235)) (node (node (lf 647215) (lf 3490121) (lf 647215) (lf 647215)) (node (lf 59926403915789) (lf 16644694136) (lf 59926403915789) (lf 59926403915789)) (lf 128107668906183) (lf 16712016073)) (node (node (lf 84023517546408279781031942) (lf 3539321) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388643) (lf 132505178546321) (lf 111225898279995991999184976)) (node (node (lf 12819112095) (lf 100066027552796) (lf 12819112095) (lf 12819112095)) (lf 35738221977629) (lf 1794139) (lf 2089087))) (node (node (node (lf 10000375941) (lf 3277083) (lf 10000375941) (lf 10000375941)) (node (lf 12282290339) (lf 117660629778496) (lf 12282290339) (lf 12282290339)) (lf 869299194305052832) (lf 1062975421309026468)) (node (node (lf 3288473609) (lf 3408215) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 125359358771296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1794253) (lf 62129722712109)) (node (node (lf 84628054252200188107194376) (lf 11543830572) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638441930775) (lf 12617996333166656798742) (lf 9445818464107210014928)) (node (node (lf 35736342732817) (lf 98967589650476) (lf 35736342732817) (lf 35736342732817)) (lf 12953559213) (lf 53332555767837) (lf 70927023808609))) (node (node (node (lf 1122313) (lf 3440941) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 15033983072) (lf 15637717129) (lf 15637717129)) (lf 46734143692805) (lf 1071984270166999206)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 14832771277) (lf 132507057627309)) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558581) (lf 48934106603593) (lf 827477)) (node (node (lf 123705863905425) (lf 100067638165556) (lf 123705863905425) (lf 123705863905425)) (lf 69823350956063) (lf 105784551419033653416149022) (lf 141304358904033))) (node (node (node (lf 24740957921293) (lf 3195197) (lf 24740957921293) (lf 24740957921293)) (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 15638257893)) (node (node (lf 46732801187861) (lf 3211631) (lf 46732801187861) (lf 46732801187861)) (lf 16174686383) (lf 1712209) (lf 132507192090855)) (node (node (lf 85837127663781805736230924) (lf 105563317338136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1414164371814563866) (lf 66526426767385) (lf 17114816731)) (node (node (lf 12013854883) (lf 102266795671606) (lf 12013854883) (lf 12013854883)) (lf 105015911309471) (lf 106390194929471084095537184) (lf 3326211)))) (node (node (node (node (lf 1597587) (lf 3490065) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 123157785346106) (lf 99517413499013) (lf 99517413499013)) (lf 35737953509409) (lf 15772442787)) (node (node (lf 1433745) (lf 3342667) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651596) (lf 15033172052) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8560262142083443769540) (lf 7449960491)) (node (node (lf 118208171548823) (lf 3359103) (lf 118208171548823) (lf 118208171548823)) (lf 6863008549520194945170) (lf 8855378520966094717072) (lf 111225898279995991730552880)) (node (node (lf 14966579355) (lf 13087506460) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 14832853203) (lf 14093889002892771967038))) (node (node (node (lf 13221666949) (lf 3440925) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 131954281152576) (lf 15503646887) (lf 15503646887)) (lf 1153027620096835744) (lf 57731273252903)) (node (node (lf 10805715085) (lf 3539287) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (lf 1794243) (lf 62129722466349)) (node (node (lf 119307817394327) (lf 12214919222) (lf 119307817394327) (lf 119307817394327)) (lf 1396146674501730326) (lf 122610110881943) (lf 9445818464106941382832)) (node (node (lf 53328528744465) (lf 11543273516) (lf 53328528744465) (lf 53328528744465)) (lf 12685058205) (lf 14832853149) (lf 70927023611969))) (node (node (node (lf 40133852274697) (lf 3309873) (lf 40133852274697) (lf 40133852274697)) (node (lf 127554490237064) (lf 16107044931) (lf 127554490237064) (lf 127554490237064)) (lf 97926681079912863791333380) (lf 1908841)) (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 102814874558611) (lf 15436144742) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 53332287348761) (lf 13872528070709319761976)) (node (node (lf 8265006124671624773784) (lf 13087703092) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 69823216705567) (lf 140202833862871) (lf 17249018081))) (node (node (node (lf 9887797121270329483268) (lf 3440961) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 129205167022243) (lf 688207) (lf 129205167022243) (lf 129205167022243)) (lf 1646665) (lf 136904835915977)) (node (node (lf 86321931657349) (lf 3408241) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766673) (lf 62128917192777) (lf 140203773485287)) (node (node (lf 6936696433977169445004) (lf 10201194520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7010609527555859234970) (lf 136903762043081) (lf 17249034477)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 123710025212113) (lf 3547567)))) (node (node (node (node (lf 872488965) (lf 3375385) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 136351925076026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96718788228421268288176160) (lf 130307766132963)) (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 16643981396) (lf 130303739125925) (lf 130303739125925)) (lf 8560262142083443769480) (lf 15906726059)) (node (node (lf 118209782210711) (lf 3473791) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 14698569875) (lf 132507192107185)) (node (node (lf 1318945) (lf 10469670940) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 16846151899) (lf 140203773386943))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 13423370312) (lf 11879637157) (lf 11879637157)) (lf 1614019) (lf 13208364209916567142438)) (node (node (lf 14026940553) (lf 3293535) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 132507057873069)) (node (node (lf 720660063086346376) (lf 1597447) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617327796375) (lf 118211661586583) (lf 2056371)) (node (node (lf 106113677910173) (lf 11543412780) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244535) (lf 1008927827197264028) (lf 70926084087873))) (node (node (node (lf 110511187370117) (lf 3473719) (lf 110511187370117) (lf 110511187370117)) (node (lf 32438747504683) (lf 17046683715) (lf 32438747504683) (lf 32438747504683)) (lf 918844288368394372) (lf 62129454243913)) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 663631) (lf 62129856929839)) (node (node (lf 120409073868947) (lf 16644104312) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 53332287332425) (lf 17181909208)) (node (node (lf 1335331) (lf 12080283700) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 122610245099679) (lf 17248821441))) (node (node (node (lf 95118293082253) (lf 3547567) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064422562) (lf 15033172047) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 57729259970569) (lf 132506789388489)) (node (node (lf 702645114753925252) (lf 3506545) (lf 702645114753925252) (lf 702645114753925252)) (lf 16174817457) (lf 101553901283135817486237712) (lf 8855513644349823500462)) (node (node (lf 8117414157133615890572) (lf 123155503644696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224218816401005428890) (lf 123709622395033) (lf 17248919741)) (node (node (lf 10773348927599370608644) (lf 123157516910646) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 9371810785588751548574) (lf 141302345474265) (lf 3227913))))) (node (node (node (node (node (lf 1106053) (lf 3211535) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 139650191573046) (lf 125906229436579) (lf 125906229436579)) (lf 35738356260921) (lf 9445746397715736690848)) (node (node (lf 918828892453707908) (lf 3375433) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538393350157) (lf 16107044943) (lf 33538393350157) (lf 33538393350157)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (lf 12148170915) (lf 132505178579089) (lf 62129856913457)) (node (node (lf 6375596055) (lf 139648178307096) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 1117015867454570648) (lf 140754267373756))) (node (node (node (lf 10000343173) (lf 3522841) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 12885549120) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 141300197744817) (lf 1062977070778040516)) (node (node (lf 1140957193) (lf 3473749) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 131955757547606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328519692063703106) (lf 9224444023324234498218)) (node (node (lf 84628054144109948558278664) (lf 10469212167) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 846776247694688404) (lf 1540282755513507910) (lf 141303419347153)) (node (node (lf 18143888220177) (lf 131951865233436) (lf 18143888220177) (lf 18143888220177)) (lf 106115557138605) (lf 53332555817045) (lf 1148555359906676926))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 15637733513) (lf 14362001475) (lf 15637733513) (lf 15637733513)) (lf 46734412161093) (lf 131407143526599)) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 139654083887216) (lf 12819226795) (lf 12819226795)) (lf 5167947789) (lf 132507057823949)) (node (node (lf 1269787) (lf 1695879) (lf 1269787) (lf 1269787)) (lf 100617260679318) (lf 999917328870719638) (lf 991333)) (node (node (lf 106113677893777) (lf 131952938975276) (lf 106113677893777) (lf 106113677893777)) (lf 35738356211743) (lf 69825498701855) (lf 141304358969585))) (node (node (node (lf 13490135177) (lf 3391803) (lf 13490135177) (lf 13490135177)) (node (lf 58827831894059) (lf 117661166649416) (lf 58827831894059) (lf 58827831894059)) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 46730922074117) (lf 3441003) (lf 46730922074117) (lf 46730922074117)) (lf 106114751783085) (lf 1695943) (lf 69826438324271)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (lf 11584834534455803985946) (lf 66526963769417) (lf 2056411)) (node (node (lf 11476967587) (lf 131953475846196) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 53332690018385) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 13893058618) (lf 12148056197) (lf 12148056197)) (lf 35738356228145) (lf 15369789603)) (node (node (lf 9961593105864873607174) (lf 3195211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90671650296583557193433100) (lf 17046683727) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 119310502125705) (lf 9150666052579048063176)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 132506252353681) (lf 111225898279995991999184944)) (node (node (lf 14966595743) (lf 102265050841116) (lf 14966595743) (lf 14966595743)) (lf 35738221912093) (lf 6376087579) (lf 1720445434923434078))) (node (node (node (lf 11074117765) (lf 3326235) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 123158187999296) (lf 15503515811) (lf 15503515811)) (lf 1153027620231151792) (lf 1062977070777794724)) (node (node (lf 5435957257) (lf 3424599) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 126458870415456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1925325) (lf 59930565189677)) (node (node (lf 84122774184073) (lf 12080021511) (lf 84122774184073) (lf 84122774184073)) (lf 31339772698647) (lf 122610110882003) (lf 9445818464107210014896)) (node (node (lf 53328528777233) (lf 100067101294636) (lf 53328528777233) (lf 53328528777233)) (lf 12953559197) (lf 53332555702301) (lf 70927023808577))) (node (node (node (lf 13745036271621) (lf 3522861) (lf 13745036271621) (lf 13745036271621)) (node (lf 96768164659336) (lf 15301640259) (lf 96768164659336) (lf 96768164659336)) (lf 55530236715013) (lf 1044962122311188646)) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 15906513101) (lf 15906676941)) (node (node (lf 10404368998033204142098) (lf 15033491552) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 48934106603545) (lf 827445)) (node (node (lf 123708011454617) (lf 102266661453876) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 105785658223678075989245982) (lf 141304358904001))) (node (node (node (lf 24740957888517) (lf 3350935) (lf 24740957888517) (lf 24740957888517)) (node (lf 129204227498147) (lf 131954818023496) (lf 129204227498147) (lf 129204227498147)) (lf 7896134315035445444742) (lf 136905372803303)) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (lf 12953460909) (lf 53331750395977) (lf 140203907735787)) (node (node (lf 121506840682651) (lf 10201096216) (lf 121506840682651) (lf 121506840682651)) (lf 105016045559979) (lf 123709622509769) (lf 17114816699)) (node (node (lf 15235080355) (lf 105565330604086) (lf 15235080355) (lf 15235080355)) (lf 140200551866551) (lf 106390194929471083827036192) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3358995) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 125356808634426) (lf 125906229502117) (lf 125906229502117)) (lf 96716463925156082222497824) (lf 8634112179769926238370)) (node (node (lf 1695889) (lf 3391821) (lf 1695889) (lf 1695889)) (node (lf 90673421238057828838834188) (lf 15301640276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 7969930299079227113608) (lf 1630363545496281130)) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 8855446076609906966672) (lf 111225898279994892218925104)) (node (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 16846135515) (lf 1720444884026638398))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 136352327729216) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 1612349146718330950)) (node (node (lf 11879456909) (lf 3359067) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 1925315) (lf 59930162339885)) (node (node (lf 119307280507017) (lf 12483354682) (lf 119307280507017) (lf 119307280507017)) (lf 11437260579666835849238) (lf 119311441649815) (lf 9445818463007429755056)) (node (node (lf 53330676293657) (lf 13087637548) (lf 53330676293657) (lf 53330676293657)) (lf 12684992669) (lf 15101305037) (lf 70926621089889))) (node (node (node (lf 9740205138888510980100) (lf 3391797) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555161342088) (lf 16107724912) (lf 127555161342088) (lf 127555161342088)) (lf 125907840344261) (lf 62129454243941)) (node (node (lf 12013723795) (lf 3539301) (lf 12013723795) (lf 12013723795)) (lf 62125695688749) (lf 14832738445) (lf 1957999)) (node (node (lf 120407060603027) (lf 16107044871) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 66526426882121) (lf 141303956185305)) (node (node (lf 8265006124671624773776) (lf 109963242962996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672815) (lf 123710025162911) (lf 17249018049))) (node (node (node (lf 86321394720901) (lf 3473729) (lf 86321394720901) (lf 86321394720901)) (node (lf 837765199746654370) (lf 1695828) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453701) (lf 16712016103)) (node (node (lf 99516339658901) (lf 3441009) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 53331750363153) (lf 131407411994799)) (node (node (lf 8117414157133615939732) (lf 13892780056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029098) (lf 119311441666201) (lf 17249034429)) (node (node (lf 55528357404707) (lf 13893025846) (lf 55528357404707) (lf 55528357404707)) (lf 140200551833759) (lf 123710025212065) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 3408153) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 96718788228421268019740704) (lf 130307497681093)) (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 17046683732) (lf 130303739125901) (lf 130303739125901)) (lf 8560262142083443753096) (lf 16040943843)) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846776247694688404) (lf 981902380672499858) (lf 132507192074449)) (node (node (lf 18144022470681) (lf 117658213859356) (lf 18144022470681) (lf 18144022470681)) (lf 12685107381) (lf 14967070875) (lf 1153061709118554334))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 1695811) (lf 11208532105) (lf 11208532105)) (lf 1630403) (lf 131407277777123)) (node (node (lf 11879587985) (lf 3318163) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 15906726117)) (node (node (lf 972865490711134356) (lf 1105987) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015642742935) (lf 999917878962176198) (lf 1859795)) (node (node (lf 106113677910169) (lf 117659287601196) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244527) (lf 1826911) (lf 17249067257))) (node (node (node (lf 13490004101) (lf 3506487) (lf 13490004101) (lf 13490004101)) (node (lf 58827026571307) (lf 17047249022) (lf 58827026571307) (lf 58827026571307)) (lf 1026930679425286276) (lf 66527500755017)) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (lf 62125695672337) (lf 647239) (lf 69826572574823)) (node (node (lf 837756402579759250) (lf 17046683655) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 66526963769429) (lf 16712007896)) (node (node (lf 2885984291) (lf 117659824472116) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 140202699579551) (lf 141303956250849))) (node (node (node (lf 95118293049477) (lf 3195205) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 15034081376) (lf 1417261) (lf 1417261)) (lf 99135754527527676485877828) (lf 16175145189)) (node (node (lf 810731505810817156) (lf 3539313) (lf 810731505810817156) (lf 810731505810817156)) (lf 16174686353) (lf 123709085556937) (lf 9372026984762365821102)) (node (node (lf 1302559) (lf 125354526933016) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 136904298930329) (lf 17248788669)) (node (node (lf 11611185315) (lf 125356540198966) (lf 11611185315) (lf 11611185315)) (lf 9371810785588751483038) (lf 123709890961569) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f5c00d804d014a04040a3842b07222f325f4c2c117bb06340514bcd93a22e163a88a2a8723006c026801d0046008405280ad0202051c2158b850d1619e4342868d072221363a38bcc87232aec56089e9158a0e444264b85809a040400d80a5028e10ac5c2874717b71d3c5ed4b85809a040400d80a5028e10ac5c28bd98e962f7a5e6c74b13c52e165c28bd8978f1394273849c970b2f743a88b83170a2a7241bc7f5106d10ae2158bc70e8e2f325f3c9d7128628f45f2c3ab15a12f5e4d68bd70d0a1d3c4e14bd7935a24b44dd89b317ae1d2c4e44bd78b022e745eb4be385d6028a5f0c7491391234e48988d297bf1d244ee4bdd973a27a25edc9e916f62e425ecc953150628c455d858117af050c0df80a305d62f5612c825703ca08725e9c747179d2f461008320979f1d3454e4bcd8e9a2f0c54e442b8d0a08442158b37887a110c315442b88562dd4342821104b20afc0248b3697970c1c1904b378e9228ac46a81bf07562cdc09e442b96ea0124108868508562eec5e5862888571a141088259002e10ac5114bcb96ea1a141088259057e1b14180842b060e2f261d58320978f2a5c5e18bc58e922aea5e1c58117831a343af4bbf8d961e125dec49d0936132c2304bbb8e7e1d04307801901e203725dcc5f1176f1fcc4634b9d8b022e725dac819105324444144bb390e6212e489884a96e725cc5b98bb18e9a25e25d7c3ab06452eb618480f106452ea6570858101e20502215c2eb0856257452d8a8d17520062215c5810ec210ac0a14bab8be22d3e5a788a2975303c405181bf02792e9e3a38984974b1d3c4b34ba38e8e2a725d0c2ef0412093a5cfc6d10f092e76340875e97370c6442b887297332a5c10689bc908b24444224b978e9226125cac7410c512c5658a8832966f0c840788b3697270c141904b918b021d825c7c9e916ea2aea5c6c7d30ec12e2e10080f11713291400c4b878af61f543b04b858fae1d825c1c581153923564a58a770145213635986570532186c426890711a92e06505893700312dfe108832896e725fc3428b7296fb0bf412b4b7b93a21f5c4f44b7996de29c25bbc5810aee2aa25b9c97f16e6259a5bac68516e7084412a484191de2102588cb1108312dc6341876096df29943a68a6b0fee2c9a5b6c91508392dae3c78b69968a230a5b3c7410c552d960ca816090c3218429487f511692d8e199812910b3216448b881c96c3023c25388071222223a5afc343068e065c0904b5d96160cca5adc7630f092d662f68b5790f2232e46688ca969f244c4624b47968a23ca3fbc7f716b228923fbcb5b0fee2d3a591c741141b1df419047f7968e1a0c57c89d7168e250c51e821116461d045a38af913ae28343fb89730faa29a40db87d314de1ea44a18a3d06422c8c1bf83b30c1626e45368b3185ba2c9636f841d162324543c84a0d928628f41dd83c3141a1da41cf832306420de40678b30922b2c9448a47f78fee2d3246ec90711b91fde3fb8b59144a2d1c4a18a3d16222d5c0788b3114ca0c843a4839f14e228343df83c314e52d5e58883bb128628f41918325073e2cc450683bd13ea043c1a24b1186060c1458889f48fef2d645128b5714d21fdc5adca730f7e2d3a5acc7d7169d2d5e3ea8b4e8fef2d3c3fb8b4716a715e45a44b518fea21823fbc7f716992d2e34186288fef299c5a587a90b8a1e4c48d87f3115e24643f88867122a1fdc4618b47169e29942a5852902022d4c5a880f7132e2d562d681b10bd92d4e5a38943147a1d041848b310d062c8a5a8c943147a0c8c192837f073e2cc450680dd028e0daa5a5cb4b169f2bcc5384b4b8f5217143c989150fee21c45a387d314de2d2c5a6caf913ad2d2e4a18a3d16960dfc1d983b51372265c16e81b108392d2e3a183230642034c5984b498d061d7a5a3ca6b0e9a29925a2c91712292cb6596879096872374483891a96830c0c1a24b3f8ed21d1257fc42115fe1d5259ec90712092cee305866d0c992ce61848b37860e006259ac19101aa047a599c7f7115614a2598c20704360062591c62b0c521df4190832906120c1c591485b9236241c42d4b2f860608d41a1864f0ca2184416786fe965b14a4595c91b1653241c4574b278d061d6a592c91710e12c8e01a8018964307340514b1f811e015c402890f0ff1203e44287ef811e1fbc4074b1d80c225ca58dc1eb04752c6617f806104ad2c5e2bc8a66962b244c4394b1384220c92588c3bd14192c3e1d5842e961b14743a248d9922e2362585c8711613245c42c4b0784222c1633f82ff04b202f439b4b0383d2185a580c6890eb52bfe4828afd920e21d257dc16d02d601bc0a581490fd7001404787e71222201a3f4c0050fd61fa257cc75114c92bde3a78a6a95eb1d444eb487b8fea21ea579c74914c92bc61f283ef07712bbe48988a295db16cc2db84ba95d7024c04a83f895d3001425387e912022242573c3ab0f092b9628782ff0e691fb600287ef0fd9215e489885690a7023c1718805121e214a571c20906412b86100820f00312b7e339823504ad12de25b801895bb03c400c4adb821215542954ad989e22b5e2d785f08b8316a42e085ec8cc327fc3308a0295ab28744e48ac507060ef4569c2dd08312b46190832301e203e41008018959f0d341aa89e8959b24d449d835512b92b2e1a6835312cd) (ReplayFast.packedGroup 6 0x2ce654d87d915292cde16682c304ad229648388a495f30f441994ae18fe2028c568c15307da0de23f8c26b0fe1291636f870c94171ce43c4432d8f8a2d6a115c46d0a8d01463078628809f223c253401f8456013c00f80ab003601444b98023015e0cb458748a384220c9a419c39b06f11fc61f58376865b2dcc492897116721a344518ae112c50c7e3df87868457006c1968bf104562eec3a48a2b148a2f92115c32d00a22bcc5f8832d003630e45f8832d00362eec115837f166e2b42115c22b02022fc4196831f015a02ac00f801d003630fc2be8169166e20cc59c87f110e61d2454a87bb15f210741aa83bb068a27e2115c04d02022fc4052801b17ce08ac1bf8a0b12520e3c1c2892d126e08245c94a0b86fe282c4ca8ad094170dfc0a080f102860e1456884b514160c143b48b4d02c21fca568cb3915a108ae1968bbb003601340808bf117ce05040788143065a0c7c05680ab014a007c00e8c4b133a29145c58019189a1eec3dc8a951536070434580a304560952626c16910661fc44398af9083a0d541dd8bd713f1312e3a4832c97cf29045f34c4987e20fcc0514c3b8f8630de2ea87a2983f07fc1274c0584da0df25f3cbc70d0a2f9a5f8c32d17be1d2c1964b8f87b62fc25bcc5c50f252d360c487f386f20df40c68c1e88570b94051432d863e040405680ab00a2029400f8023003a013400d8b4d18760cb43f9842b14491fce5e1895d14b62f9451b432d96f2040461b8bc312ba296c54e8b39180a05a441a87f3114a31240a1814101e2006419687a9171e07040c7818d15661ed456487630f452e3e4ae8a5b00320c5c54680a304562f3c5c74c498a9215f429185ad1565301652d895d06fe2b42196c10102d22be441987f110e610741dd832d18092d360288b4c988f0e943c34c4587de0d12621c23107d60d025c8c68d172130f63a889f8980b2f5c5024af9980a05a218fc04f187a006c57c831f12c624944b88b3915c30ed4191832101e62b82620c749152930f6080804d15f2310400d8051063e30f461cc749148a252c59c8c389883006c026805102020c7c57c8c3d187f1d244ce4c3d986e30ee07b814116f216044ae8a5b1672296c4ae8c39876a2b4261bc997178626a261ac76518671d9c25d4af997b22be2618c38b070226c2617c3e707d2028a614c25703ca09625b9cb7312cd2d366138bc316992fd611880a295f301445fa89d700a22be25fac04f18522fd44b34c2998521a143468c2d95761d3c4f44c2b84da0a9a614cbd5184f301c4f44c2597de308e4ee8c218e9a278a60fc2c70145307610182549837182c3134c19840a0c9a60bc6d10c5130361028c0e974f244c419431f80a2013c18f8973181a1a143468ba712fd3036027831f181a2c3a60ac3f70689304e26984d10f05304611a8254981f0ecc1904c0d809e0c7c0288973015e02ac00f8023114725e43af85490af625f42d6852311461fc446285f118171ea43ad4b9b973610825fac04f16e50c7e0288bf515f20c7a5fac31f0e962fd2604c7630f052ff637887a097eb0c7c5fa8bfc980f1d4454e4c05962a10825fec31f17fa1d445c14bfd8ea21d7c54e4bef8e9e10a63a88a96863f10a40288af3063e2ff42144be7895213942738461092d0c7e214831f17771d244a5431f8852014457984290202013400d831f17762f7a5edc46d0a852eee0a3820904b22cdc5dd8bf8863f10a43a3831e966f1d24522431f88520c7c0a38101014a013400d8bdf080a2f9c5fb8b7504220afc1808b3717b52f9e12c821117ed10a6028842917de2de2214c14702020144026801b17ce10a45bc8bd514b627a454e820904b22eec5fdc74d15752eee59c8bbb06420a843144be7928201240258931128625745ba8581177910a60288b7900360134028810108522f9c5fd823d17aa2e3a5f3c01b009a02940288101028e0c7c214840504aa0afc1808be717f72f545e74be797aa2aec52d89e917b72eec5d4c6c50c5110a65bc825904ae01242148bdb0e9a2ea25edc259042227a45eac5810ebd2ea612b804904b22f545288ba9157510a65c189dd1716050218fc01b009a02940278051063e10a45b9c75112f110a62148b0f930a2b763a48978885325cc346892512e2259c59c896d12ee2b740518b73085208f41d587d7086a0634217442984b20c84214875a95bb0bac12b82cb0fae2c3a18fc051063e28945cc8adc974308b4186834697331d245154add978628da1c8c75113a10c7e1c8816700a20294026801b173228f44a1831f13ae2f9c028801b009a02940b38a3d12860c7c4eb8add15ef1a0c57b4add80a2006c02680a502ce28f44a1831f13ae0bbc12c820d15ed0c7e1778ba104120e9c59c8bfb063e07ac56e4b99872201345cc874b17b5300e1f287a0980300645ffc43d087e126a5edcbdb17fb1a145fc4bfb854a0a9c26c808297f31d1c5fbc749152d2f6e1778259041a08243a389e2973301341c88bdb17322fd6342868d17e71d3c55d4b9985de09fc5cc825897e30f740514b998e9e1d445cc4bdb809a0e445ed8bef8d0a1a345f5cbcf15752f6e1778259041a08245ed89e2872301441c88beb14492fb611883e106912f9659c8be497d7014400d842b16992f9e3a58a7097af08b418683408857250c51e831716722f9a1c8c14702020294026801b0856)) (q (ReplayFast.packedGroup 6 0x23e2445c8fb11bd214647d888a902f245c40b4591922e16420f1c91703c5032e48b80ca8d2f239c34b483991d61a5a40bc8e50d2d205647486968b2322dc2c844c991321322408c8970991129e44984a68577214415d41e39072078a065c817019502ce40880b29027204c059480d902a02ca047c80d011d2016402808e901320240474afb87122bea66cc03f19e131fe0068c7e95c30c2c570488f89c6223a482c66512092ffe1c78cd897cb10f45f24be789d62f9a5a6c09f16992ef65ff8bbc963f00f458f437b8a9e0dea61cc7bd18712bb62218aec98971ec462541db8aea076a640c6c3190130ce21f8c328fe30c2c3f84c438616310a5bac06716e9089e02082268453010411444fd89ba13f222ac43908a91bae27186ea8b9f13842e745cd89c2173202bc03d00ad11ae021846a88d3010c23444678086119a086c03f0219042e01f810a98cb13ac68a4c4d89d63132606c4e918c914561838c0c88bb10f422e4069808a01a2272c4e50a29144e27285128a2f139428b451189ca1442090c0470241048e0238122823f011c08f4b1b858a2c6a37ec4eb0df908ee024823a8bc713a42f1451f8882147a22fc43d08bd1bfe27586fe8e0313ac3804b0388862c0a30bc4430c2d178627485e088e710fc239446f887e11ba381c4eb0e0511c621f84709a270b246894d07808a341a638c17118e12e2e2748b8a966b011c59a4d598dbe18e26abc3e50fa210ca3f3c46d0c950dee0848528854b0dec04740058fce001213ec27d0549355602c824e9aa709bc153486b90fa21aa432c91710c92fa605f8be888570bc42154d518c1e07ca6a7c11b06890be62ea85090ade1802174c2f905d2028a6a6c26d06ed23b63b8837687fb0bc405143fb87fa02741fd488f894e1bac447891111d9352e02d81429a9304741a24d478e7a1e8a2cbc5970b261e8a6a2c02d0549350e08b8544926f24dc051830b0683011c0248340926f283c49b4d4186160e8469e4d3f861634f63b8827106ed34ee37787a09a73133426a87329a6f1dc434c87a09a6b018409e45cb8b9617245b04d33841a18ba477c0950126100a405c6f50f410dee477880a86eb0dec39e83748abf157c2b2897c9a63165c2cc837888c310f423046718ce21bc439a4d2f80ca0312696c4eb09ce1942695c3450686044c5fa4d2984620d0a693c5950b2614fa1f0c3e307c2028a692c04900961942691c2fb17c51a863d287a309d61cf43508343046a1bf2690c3f507ee028a68fc1170285347617d80a29a3708cc37d864c9a33182c3254c6780be319a68bc6f10f3d24de49b80a29a2b182c30687029a271a8c13c4d11842618a2687c1ff04da0a92440c90111011ff648087fc9a1b16043468067093d2ede08481ab0a5222be2f68bb7115d342e2a185450a32178a684c2ef085d341e05c8027027201a2455c917115614aa5c6c6891719225644a84a696172c2c20d4d05860a0e6c1934d0382562bf42104d018ea22a7a67fc6a90f1133f66628a9e97bb0d1c1a282cb17b933ee351873099f30d0411f832499ef0c0c1924bb98e922a7a482c7b709ea1d545dc890499eb16043468067093533ce1a983bd082e2c2c6744cf1820a040c3f54cef8ae21d72676c575178133ae3f08b0099d304241994ce788ca18ea672c22d16bd0b9e17a82e70145338e0d585f099c315a46584cdf874e0c82410c907104133761de8caa904f1d8c3bb8a9e8feb1fd44134cd185ba0d7c6684cdb86b228e2403c807011d33662b5835f05ba332266bc74f13d53356232863699a71d2c4f54195832a0592668c7b915fd333e15e827a999b08d46414ccb846a0d0a664c7bb03622bfa663c26115d133163a68abc99771f5c3ad4ca9819a0c8a3bbccbb0eee1d8c3a68abd19521cf4661c211064132ee3b18cbb19831d245644cbf8cce18a265ec2110c5932ee3b18cb98e9a2c9c55e4cb796ae17c265ac7d3160132ce3ea8ab4996313d42f84caf88c6193a656c11b068d32ae1c28caa912322442534cab8352106a654c763194f1d444f54c958eca1d8c39c875b0c96193c3e98c94994b045c2a14ca38ac206dc0944ca18b5a327264fc68d14e532762ae844b0a45326e2bc875c993311142914c978afe1d7264ac2cd0dfd324e33686289923045c1a241338266093a647c6d30f1532363678628991708b41a14c8981020aba643c7550252242c412c8cd10492bb639c860d15da1e0a642c45b0c55320e1a3834302020eec094841715fb2bf44104c81874609c41564c5d8c1619b462e4c7f84260954314862b09a600ac22e4b2183822c8263ec117068d31ee2b6875498f3182c236866b0c9d076e33a81da98ef19b41284c35807e010419a4be597ca1e142688c3498eb19ec3f0875a98e7245c4554c71819e31be2cc816098db072c17d843298d70e545c94c698d06319e109825498cb063c05f80a298c70eac1964c6187561e1a2e8c5d10a3214fa62fc11301453176101862898b71a843a24c5985da028a62bc60d0c4d315611a864e98a7184c117864e97fb1d8c5fe4c518d161cda627c50d0145313605f82c30145312e36f85c50f2930e617084fb0e2d30ce239867908dd2fc60c9815e97cf1a6437f82cf05920dda5f2c78b0f0e1aec3648c3283b711b45ed873f0c9d07560ea809303b502b605680ab083d2e2e0ca859f0bc5) (ReplayFast.packedGroup 6 0x216c6744e238f961d6a710c3e10861387e4eb867513c9387628e83090e8916460a685909c37269407988de85eb10c421a82f5185d06060c081870bd9386607d80f312210f3e08283ce9c2f1bbc3b5879e9c2b249c4c98b609c0717547014dcf809e0f5c6e78b6099bf085c66f4e13861223ea373c6e70f2138464af8a5d16c1383e2b68a649c1b0f941a24e0b934203cc07d89009c130c244754c99993218b2703c60b0cd618a2702ca81149e25445b04e038ade180a700c5190e8937fe0d48cd09bfb01540964dfb8c1e110a6fcc60f0c5937de33e845c879f0f3c1994df581c22ba26f9c1b7083524b653b892c98671d9c3b28977001a30ca6f7c6c50f0535be6f78d6e9be31b2c3698dec9bdf1b143678ded9512005c0068015003135be55c8a830d92005c0068d6e9bd714243024aff8eca1d9c6b44929925226ca1ecc1b715fd0f5e1ec83d7100d30ce4bb87650ece30ca6f4c3851bcf06c420d4de581e603ec47d4de3856a1e426f0c5a70bd9377e01f803d025537761d583b51321376e1818322897f130425f85229bb30ecc1da89889baf110422187449bab137427085ee9ba71b443c441a38346061c09445918b4e170c2c84dd189c613843c743d58b8e0f521e9c3d31b9f1b8c3c84a0b941618b26e6c6d70c99372e57c88591945372610a832890830ef420d8871161221945a28af906620da41b58dc50f261e440818105057207842c7814f045221044164dc787861e4a6e2c3c310fd35e60d585ad09ea35e26e1c3bb168132a61818343068e2d7c2128ca89b831b7c3c74dbf8bde1c243ca43d587aa1e4a6deca8d0f161e1c35d86c90ece297a6ddc6df10fe36e65a3870e9b6f01340964db58eca1afc3c4492d801a24b26d9c3c3195536c61da87869acf28a46b34b1b801a2c6a6cbcd970a8536be1e583cd101136b636786bf1ad136ae1e18b789ad3276c6b44da98d321bf26d3c343068e065c6d2c0cd0241368e4dc89970a2a03cc4594481889612026d0c1b7035226826cfc9f7002e003400a88ea9b3b158465185291b3731cc40e4d9995de148a6cbc11d0bc614fa6bccd790e29365646588fc9b2703cc4744d918c1619a43144d8f86060c826c6cb7913f5362e325864f059a1bfa6c4c78f1b0f2cac2934d8585861bf244ac5a70b5622526c1c6d70e1d36061e18d7f883235f648a887e9af713dc2778d709af323f446585f09aef182c42888930e2e1c5435486d70c4e192c2228d7588c611fa6b9c5750cea1d7a43fc6df0f2111a6404887f08d1356e44488f6969b00345a64a5f801a297a678ca8d1ab633c2423c08f054a211c4168269029e0db26b8c5c30b8e2d820f1c26103c5032e08180ca9adf005445f4d6d8fae1efc51c4d6b93b61e2c3c386bb0d921d9c6b4c017002a00344734d67802e005400688e892531e1c3b3878b0da61b0c5148d5b002e24a25c4c0fb01e623e2478ca0f17111bae2ba8758856f1e441b682b70d2a023c47886ea9acb0c1c10283209713356c5c44d639abe24026b0c3b713ba14544888d5f861203cc1914d5d89e22d826adc7870f161d943b386d3001919be3e9866f0eb534f639f853e9a2b1aa438b4cf18f0e1e2c3b287670da6297a619c017002a23ea5c4c7870f161d943b386d3169b005c00a8b809637005c00a88cc925b005c4964ae1877616fc3d14a5f802e005447c4a5b8fae1f545174a5784ba1faa529c8a11186148c2f8844509da127a226c44d0a45203e44b852a88d7137c407846a94a30b7438b4a3d947a26241c1898e949b19a43058a498c5618a4520c4d308b928f61c2838f1361076e080821f03b5288e37a864a93e71bd430886a6926f0bc4172893693ab09b44768016936f0c4c69e8014932b1dcc2d1497186260c4425a494d8ee624fc1bc494b80b203124a3cb8f0146054c1ba49418b321dcc4a0894386220df24a0c773096a24fc189837c927f057425a493d94ee09b4138800d125b00544884929802a23a248bc3a115c124162b38904922702645a6401992b20062480c94f120123ee49288fa91f3257447c48eb926a23aa474c93b11d1239e49888e69223252c5c448e5929a239246fc95511bd233649488cc917f254c45f48bd92c222f245bc92d116d22ce4a188b2921f00d422e486f89ce30ca25dc947097500ee01d886e887f012c21f4437927e10da483c049163511ce273847288df139c237447189ce11c244cc947113111ae26f846a88d3137c234446789be119a235c43b08d511a621d846888cf10ec23344bb928212ea00bc0170975003600684ba802b005425d401994ae0062480ca4d003123ee4b8801891f3296c00c48eb93e60062474ca230031239e4ea801891cb292400c48df94a60062466c995003122fe5288018917b297c00c48b7936e0062459ca3d00312266520801890df24f400c44b5896a006221fc43f003110de21b80188883110400c44ab8956006221ec43d0031110e2218018905f21bc41747ff90de1ffa253c8bf094d023e45f808e910722fc45e483f920220fa41dc901107521fe4808882809f244402740059222001243ec91110fd21b6488886c900724444014805921e2012427c87d109d222648388889023244c40848679226219a406c8cd1019225e46688b2911b2334446481591f62052264c8fb09910aee47d82ba902723ec409489391f6))) (q (q (ReplayFast.packedGroup 6 0xb041fe4f27846a3a043e98c5b861e0d0c1678799068e03647978c5b0dfd14de11a8537195b0c3c65645378cee1d7c7968e81046a3c9c12a8257166e1c8c11a8f2f0c9e14dc1a383491e630c341858427087e3aec105809306013cbe3a0861106861e6437f4f2d846a19dc75e864d0a6e1d041a34f2b8c16084c1018f29887e193a793cd730cee1d7c65482351e4214dc1a38741061a10fc63f8c249e4b2a54791c75113c13c8602282350cee34b475e864f0e721d0430983470686375c0cb82cf00b2028a654c6770ebe3a0411a8d2d06060d1c1a18047032e32a478e85371d7a193c3cc82cf0e72184c59780a31bae316402c8ade9e3b08d41818347008e19dc3af8b5f17aa04dc2378c110c9e083c10087391bad32a611a830306860d1c0cb80470cee1d7c740811b021e32a43df8f1904ae3c7c75e8f1d1d753c7e247846e9e3b08d41818347019a3c6e1cf83229e330c0c11a8343068e065c16080cd06460e7c1ff4833860a20ca58dc99b1635388623285510b8a38826c0c7b31b013c5e54686bf0d9e297a78aca8d0d921aec52f4f138cf211b43284f11858e0b2c0f94e018eda38025e5c20717953c3e1c4836a862b005c18a4d538a3a033c2d14315802a003425d83151bad1af635e8d529e1b16a42e185ec9e1716942f84f0989ea17a2783c2fb05d60f840518f0582260d22781c1130285062e0a2818b02813c0615a82b30c712ff63e08bfc9dff199c60d4efd8b761b243c44ef9838e3be277dc2fd04a132261798c889df306f40514c4f82ee05d426b80848ce319c477a8c4e9cef164c2cb8e770f3d3bde2ea87cd0f3d3bd6378879f03361e82055c0af015617ba779c4ed0e693bc603284989ddf388c34687cb1d020bbc17a8209074e0c84194842f060e341c1f3823b049d1d663e487589ab7356c38b4eed85f60bac17e87cb185e10c460687a30f4a1dac775ce810df93ba612b8251005233b40344ee78dca2d82772c9151be53b8e3f187609dc321646744edf8332047a76ec5d50a7e151439d851b023e065c3d14edb8f262da42f64ed982123b3a6dccdb90f213b5e07080e700093b5636f8b451c6d1f1e3e38b00992f1f2464b4ed38c16183c11d4eb58dbe3ad2768c7cb0eb93b3e232852a9a8f1cf43b5876d068617843d286430d121bf20c7c18b031e351a766c67b0eb53b2e29a83449d93172436f84651b113b1e1e68b609d8b1b8c36d8b609d87009c01982549d8300ac01b82549d7f13d432e8a449d7b19dc3284ebb8f320b3c1ff4eb9842218a275bc44708fd3ad643f8b430c7931563058c549d67045c65285450e861e6c1a24eb18cae3abe36f86369ab3195c6ac4cd58dbe33525c0c2151701351e6a383449d5b39a42964eab88ba1b3c2688ea98f121ce43144ea78c1e2922752c4f50bdd3a8e2a1853f0332033408f4ea196a2233a74fcd7d083d1c2638487909d3b31cc59488c3123636fa74dcb570bdd342e2a285431a161d0c0cd8d489d3308246074b2d86860d1c1dd810116593a0e30584af0d7e20066c88e830c4d01ce402880100e53a5e1ff83449d231b447484e958a6e193a749c3c90661221e23f863711b2221a748c20d1b213a3e1e582d9083d21b62e28d7108d6112423f4393900e21b41c94e8d81ee0c8a745c6770ebd3a2630887449abb13ec6ae4e8791b218da742c7370e5a0b0c3814c658e6e1cb41618c649d0700dc22e4e818cee1d6a5aecb5d083d39fe3cf87a10b7e0eec2f78b57083d39f62df879e9cf71acc38748f191e226c273cc55d0be139de1f386fc9c4318dc47088970a4d29163d88a4497c739d471083e1037a2f8c2174e75838e39ce17d84349ce31d943c24d958b5a13d42ae87bd036236526ffca3d1bfd366e2948d9b025103460688a1d0e922842737c3ab198533961838ce481a303443418e6e81a30344737ca170e9a2842731c7630e890346068875a9c7f06ac09440d181a2273c3a88a1081a308440688e6306410346737874101a20c1c71f862a9cc71f4c50d87d5142a1efc50f87d714121ea473780df076a1df44c786291b2218bc3078a19088a00d43af8b810dbe15240668a110b5a148c4508b450f220eec1e48e629cdf28443a487510e9a28744e78a17172b08443418b2706520c943be8b949cdb2d145bc4be58d8a1e145f287390c4d39ae268862e9cd3225c4704e678f7e1e82732c6990f09398e5a089ec9cc3083c1008b809cbf083c25b4d958be2365438b4e5d8f7e1d725a6ca0f0d7e1b3c5a64e5b91b218ea72cc60b0c9d395e3a083249cab209c6f74cc98ace3322729c67f1751394620e87171c9f224c43b42cd85960b343d04e4b8f9233ba162c2c51c9535361888d4c9c9b0c4c0aa83789c6733a4719837a9c9707ac13c4c5985fe31626f9c7b51be539261e483329c8f0824182839b0641317e1818b41068e0eec10f841f0c72222c43b40d781ae048a11cc3e106860d1411c8c5e9c8b0c0c1a34e43861a0c3c21e4e41912e14a269dc7710f9a0fbc69d4e3f806a2e0271ec78f1c772d1c3864e399042231a17bc7e105ed38de2e2878e85ef0bdc1d384349c6b15c43ac42f5874e0bd2719c89710bd29066c88a410c552dae5b585e89c6326246af88b69c5f269407d8e1a9c5b263407d88ea9c57046c28d8bda9c530ec407983269c4f0c2418388f8833f05240cf816a9c4b) (ReplayFast.packedGroup 6 0x386c1bf8bc10af60e7c1da89fd01a20ff46d083c31e772c945574e1b978215ec4fe8d8f1c2308444afc74d1559220655a88238af62f02133c4051f0607b423a8e1b1ede099c6c7836584223312133c30312be297454787bd036e153c1bf839f076a0ecc06889ab07fa272c07285ad1586099c1dd83c1077e0d140808365106a2e9c41088a5118a049c29185f100463cea1b2ca8f02d605b40a6836500da01c40378e11163e1b6435688151046049a133c5ad01ca1ef40db854f083a21c4439887910ca2e9c57788cb033e05b42918ad90b8201b4037874d08aa0da444082669c373e0c3de81b703da3e546e18b6d86fe0e7c0688dab07862db26e1c3030a9e363c1918201041e08446e18f9711ba0ff470d4f97917e03cc4d14dc38b8a153c0b385ad01fa03346e14f958b8a06dc2a783531f1a03942d685ed119e3b6c41b83bb080e0f0c0b580d1028e3e4e3b48305073e0de27c6c98d076a357c7c6830711d638b47c7c20f06513e364c68d5f06420c8c1008e2c975308445d44f878b4a16b46d8898c9f071a343ad8e9d1f0e3e0c3e989829f071a343af868d06a62e1c7c681b71f0617143d485491f021f4c5018f8f1b1e08447c8c74d15713e3e1cf83b501a2269c1e18f5e9f1b1f4c5584f8399da1f4c5534f3b815e2c7a20ac35319da27ea0f6c1ed1e9e105479d8f829f172a4c7c4c74d15453e0e1088f830fa62ae27c3c7d31f0b1efc5634f838e9a3e063e98a9a9e771a3420a8f3b0ebe15ec2a48ced060607b410482111e9e1ea416987051e421f5c7a98f771efa3dfc46e8a5b05ba27027bfca2d05ba26fa7becf7b05ba35b27bdc7bf139523762e288dd0dbe087c5964f7994560b744de4f7794660b744e24f5394620b744e144159e763d3c7a981ed082a3d1e1ac87511ee9237636f8f451c822374080891b068a0eec6254f218d1a1d7c11a8257091e194462d8f209d3b1f5c3e98a34882b10543e989e6882b1ea4346875316f61efc3ea840f082a0b743af8ced13d627844d6854913be083410581ff0b8a278c4738e9d0a520c3c0808347043e08d47a389e49e773d4c79d8f719e9e1f5c79c4f3b9ea63dc479d8f711e9e3dd63eb8a2a9ee70f4443f4f718d1a1d7c0f682091e9e3d4c2a485751b261f4c79b4d9394b61f5c516820f04021ea43eb8d6d13de23a42e283091b262edc4c84f3786a63cda7b7ca3906a6281a7b6c6a51ed70b1c13c4f6993f20d3c4ee4f6786b228aa7b2c74d14613d8e34e82789ec31d444e64f5d8e9a27fa6c9cf390402083c1da8d9306453d563df875a9ea725e47a981ec9e8f1b7c7a38c4a9ea71d343a8897f0422259a799cc29047507b634681ed0eb52b2e565896883db1f5c0f68bc10af625f434682d304b2124c676897b1e66260c02f8251043e25b420782dd12ca3d4c4c08235045e25a447d8acb0612303a7a9c98312da0b744b287bf1306261c36f8c4b123a222c7a2897f1e6b1b443174f338fa63d3a66dca3506b2279a60accdb13d507b60f6868d05a6096402f82511e661d6c79a8f530fa6012451a8a89158e0d4c60a8a03045a08c46908b41003204640514f538f961f845634f358d1a1d6c16982590ebe15ec67681ed1e6a017c12887a90fae1f4c51a8aa715362ac4207841506b20d4c2e289e7140608b467b801901e63d7c4d341ed9e6a1a34169825900be094410f8f531eae1d7c3ad84930af61ea47ae8ced091e07b41908325181e0e7c1da80d101fa03347b08a2b145a296c6ee85c51eaa06ac2d689ef1b87370c76d4f61881e105416e89bd137e27044c485c51ebf16b476d4f5d8d1a3d5c1698f3304a209647a9875b0f521d7c2bd8f3500be012410f8f391e7e08b4118823501463cf408c830f068a0eec6768f591eb627844e889e50b8a2de420a86df123e2474465888b0bde1c2c31c4f5b86b22e127acca2d06b2277a7abc68d19753d5608483d10672216c5bc41ed8f1a1c14024821f0e820c0c0f683090c56240425b88e5117e23ac6c581091c82237a7a9cf4f0f7e1f5c51c835906a60b744f58a0713960ecc6c74f51861223a260acc151e7f276c1ac8a28982b3ce41188049182a028a79ccf391e7e27ba79cc3591e7130561168c15061e3cf6473835911d130561168f3d182a04644744f3d80920d6479c822d046234844738f3d01453d3e346875a9e9b13ac274879e9e97280c1a789e68e071a643814f4983a610ca5dbc5ad176d39062e286df1e8a3904470433987a20ce27a3cb431e8b195c31c4ee38a923d047718a2b12da153c5164f419e823d0c54a855515253d0e2b0854f15413d064bc897d0a9625ea79fc9d1069e25b279ec11906893cee1a989f89e732b2c4e64f37935e0b745014f358a922f02799c68d1e63019412c4f2f8f6a2de250ec39f075628741e18a369a4b1714554489183220482133c89104ce2022654c5d30eda1e8a11bc30d046e0d1a322c64508e11c8e186843e8a6f094405d825487fb08d433b875f195214dc1fe872306860d243a0830d008e193c21f8f1f18d23092391c6770ebe34947408235059e3c9c327804b08de3c7c2c0825504ae2d7c3918f309e4f3a0411a86770c8e3cbc790872304ad349611a86771d7a1934692846f0e8216045af43fd8a6e32a433b875f046a34b4004800f00260c3c1a38343032e3c9c75e864d1e3e182c12a8257043a)) (q (ReplayFast.packedGroup 6 0x46c2a34fa5841e33dc01382589f473cb43af4fa189ee06e42f84ce789ee17ba49ac65919cd1126224844f15d1249649d893506a624927c1ca2912ee0d4c4fb4f718b8a149a7a5c347032e0d0a79fc19b0a8d3ce679f897695973ce4565896c9e333d243a68d1d94620d4c4ff4cdb8e9a25fa4accaef194117e611d800b062b01a4614418f8f8e347478c87bf12b22a242fc8315031e0eac7a545f98f7e3474740875d1e3207b451a8cdb06a617e45014f69934603ec7cb4ecb94660d4c50046978db2098c34b4e51976e226268ec7051e321efc5938d1d12a62a0c728818f062a27fc1d5834f13c539463df8b271a3a3a043ae87051e3207b47ca8a3106a627fc2fcc5f90ae239447324d1d9e3234747658f5b8e9a3d227acc5e50b093d364fe8353145d3d264fc8353145539963b187a30f3e0b3c7324ecb8ec61efc740875d0e0a2c9c0f68c25060617e458685711ca21e7c732c6fd095e12e434c87830f0a0ed42de4e518eba15c418187631d021d6c59385350bb614bc1a38745045a090430b8d8f095e1a6c1da8f588bf31d8c7a68e810eba1d6c59383031d3239441918325076a09041258201041e09341a1834707ee011c0908d2101b21d1430b84af09721a7c043879f0bf21782728c303161a1d8c7a68e810eba1d6c5938e5107ee36941a38049045a091c1228d211cca375c01685850bf21e7c37e84b90d3e17ee28f87448bf317ec2fc80c49ccb1d8c06985850e8a185c34f869b0f3e17cc3c14e5186062c345a086a1033236926a3c7bd036e13d47284d1d8f7e1c1478c818f1a3a0f9c1f487631e9a351c18a80910e9a23526a3c3ab1a8d355e3a689dc9a8f1d347b44d1d8f7e1c140c7875d1e323474175842f08661d8c1d787a30bf6351a68ec78d104e1c147408d1d0f461e8437e84af09721a647a6875d062a1e0c1d785f30b79347604d8935069e1d8c49887a10756399437e418f87ca063c601c04700920d220c7c3e50eba355c35084e90eb634740c78ef9180610ca6abc3e5013a2fb4586873d061e1e8c29a81209a3b1d746778d1d013a2fb4586830f024134761f286a109d217ec2ec8d1d1aad063e1f28d470d4213a40c74d47812a02741758f48831f0f943ad86a1031e300e17d8245014606641a4418f87ca1a843ae875b0866063c601873d1d96351a601ce8118061bf425784b90d323d662de87829e331efc78c43158ec63a043ae8b01164e3bb41968787086a10bc26a85ff06293c665938ee2862b0f7c61783e51cea3c6473b86d51dde0c5278cc4d51e313cf6100820f08813c860238049068d3c761948bd106421d04184862b006a23aa76ac329195f2f447164c8b861203cc1924b87944a0d4c4fa4b2d84a214dc1804b0d84620fd41a14759944a0d644eb44939cd214aa133c2510052095a124c30d191507b634682671e3a07b465d875b0f7e305211ec57b0eb107b678e82671ee23c741338f571e423c745c382671eae3cf44e881b7126207b47a78f671daa158479f87a90d1a14942e2875f0fa6279c7ac89e3195e3e6c23986df1c6e248448f887b112e232c29485ed0bde04042d284ed047a090c124849316ce2cb211ec05f13a224c424c8e4308ae0d1c1a28aff046208b411e83bb11ce10741bf8db51d5200547c18b0c80bf017c22d84989eb3099c78e8f570e9a3d9a79ec2671e3a3d5c79e4caf846a182c6e68cae9e8f08d41a34f3d8ea23d9a76acf3d1daa0342790cced1eb13b567a38ced1eb2171418585610f521a344e881b70fa61da479089e71f361b7c46e8e37165a278c48f8231045a302c46588e70bda16942d68ed513153cf62b087a90d1a33b43af8f591eb627446d587d31242247443d8f2113ce222c7cf8f9b07061b7c4d68fa1041a082c0ff8f951e7a0c3c46e4fa184a2096410f84931e8a3cd44f14f9f878606dc20e4f9d8ea2279a448c0d511213d9e7b389dc970f099c3468b871e493e6e4f2835914653aee11a864d06860d1c0cb8eba9f331d4454a4f9593c60d645184caf965a36243a08cae97eb02940dc841d07760d0c6a48bf4844f078411346e987961ba43c84f838da2187c18080c309313c761338b729dab0e940aa87891b6a0df4709c6d104f1302e02f841584260962133c68d181633b4133897b03da1a3420a8987170e25f47098ed51dc72ec44bf4e138756384c4b64ed58422370c1908bcb0e820c24315803511f5384e1da8b6d0362258a6e1c329064608041078e12882b1a347aa42678d1a099c3ad8d6d0d1a10543af857b0a921d6c3d482671f0633b47ab8a2d145628bc76a8d8f1b86080410781ab11d2357c4c84ed58b8a37742d681ab07fa17b45198ed5118510563468c0b04ce1a3420a8cbb1eaa28e26c9c201041e22f25e8c30717a12ede07d8f8e882b099c676868d082a1d6c7718f7514b6364c65d8a2d0b8a2edc6ee899106420ca46af830701f623a278cc4b90b7910563468cbb13dd099e7c18ced03da0d4c1338a930d1a1d6c5e089f90f5215242bd8303152a06dc20a8a990f7e2a7c5b683210606084446e8a969103344c3d344158d1a1d6c202870519da3c8478e87bf1e31099e7c18ced03da1a3413384150eb62f042bd8aa1036e3e543d487bf11022aaa7cac3030642386e1088f8891030dfc1cf80d107fa0f0c5928aa484cf1a347aa83531f0607b413388810f66) (q (ReplayFast.packedGroup 6 0x1e1a7e9c735099e1cba7e8c27512853f3e35c8fcd8dde1cca7e5c6c91b3d3f260ac81789f8f081c1934fc58596093a7e1c07f055d38261838e089bef18b431484d11bed250e3b889429f831ae43144fbf8ee605641bc48ed8d3a23b203bc07702f93ef62da87869f771e1477e85b50d76367a7dbc2a5103604327dacabd079227fa7d9cf4b068607cc16383fe90b321641994fa387760ef43d1876f01a13cae0958859066d3c7e05c82529b9b087c6e647df8afe1f7a762c15913293aae39f862691bb152c46e484186a621026ffc27f1bfd39de3b68e7699cb00446724dd18cee3e8a065c0e101950576007815c8e131ec43844dcf9ba2373a46ec7b111b93a9e3d8887e90831ecc4204b6d8f6a2db26dfc7b11b7d37fe0b38dfe9af3158c6bc4449887211226bdc4e11af5117e755845e9cef12e473b4d5d89c63b125b1c4dd1ab90d3e1a78b6296bb0d345ae45cb89c2172a6e5c3531b9535c62708d7090db158c4364e1580163a9a672c01319c90bd63e582f498ff266470a4947872e251a4eac31113a92f767908bdc98cf319c63f4ed98cda3caa66ac65719a932262a68ed88d9b1b346444e8f8f663a3a0aec77302b934761788d1c80bf1a1402f4c0b8d0a302a16bc12505ad32fe3058cbe9c530c247144dab8f6a36aa6e2c7b31b8911ae021846a9227024c4894eff8d8a3bfa6f2c0f71bc937c63618df093e71dac4f94a238c22288a52fca8d14bd191602486448097012c78f486f809621ba239c04b08e511c602584709e3b2a440068f1c9f630eac5f24fab8fa62efa634c05b18d23e7e12c82bf04753e6e07c8f6b841e0c92091c18b02453d6e138837c9ea335b43c34e3f8d861e122aac1090aaa38fa79bcac70cf62af2585cb0b06611f7e34487df0ec13cb604980611e53048c0a14f1d9522005c00a88bc9e33275c47b89de9df329ac47b8aa29d97357c5e88bb7117939660cd859b0bc50f6e1ed837d03ce09e2719c5c51c6525363d983c916b905760ae83130026002425c894d1ed60df2455c4651155388618788f89b7308d46454d0985f63cc21aecd090eb20d746134d5592ba019402c84711f4e23e268ec20b1aa912362a3848d0a81319e3428c6698af1a1462b4d0993ba1d643a489e8991719b472c4c5d8d7e1e1262dc3bb16f11d663ac8bef0eb20d645c28c558d0632ea5fac743067a151a5afc74d14552b2e7908b5e9003182c3258d8b095e1a64400446f809611ba520c3e11a92028a3bac53700d209523acc75908ea2b2c382812517ea1dd432a865d0cc627944f182350c163e8c5938c7f18b63cac52047758eea30921f5c30b04620fac1a14bf5926211d438289df08de23dc4f28677046a3a04328864f18b61d045af477592621d6423a8acb0d061dd44ef846f11ee31544f2477593ba2c9c3ac84f50ad21d4c3d88b7b080a06dc5fa8c5d0ef61dd46d686d10a3226b416e8d950e2e3eac47f88fd10f6232c2f785bf0b46056406883831f3d31760db84050eb213d42b4847515961ec43828c5d1f36291464588f30be22d142d285ad1b8a3eac0688769074a1e2262ecb49164e1a0c62e4bf595962c9c3a9868316f610145a4875908ea1c143548bf51f36317611a8f2d0c16317463f8c5b1e512fd63548acb164e1d4c34189dd16f606dc20289db126224bc4e989d90eb213d42b487b10dbe322c2f785f10b4a16b42d58fab1a1226b416e86ad0e2a23cc47f8b4510f621fc6e286e9080e03446b8830b17e9342610683b71d51322e36f88c311922d14449887f081e1c525d5c3af0b761e2a57bc7430a7d1d6609281ed0eb2275c57b8cba970f0eb46844b6780b20962565cacb16ce0d3c1ae8a0496cf27a41ab89cc959704945658cbb14431a0c6124925885e10c41758ef885af0b5c5938f1891ef197436f8e2085af2b2c16b8f5b1a3a1a0c47b89249273002c0138ec3006a096431582bf0c1608ea47bc77d11ed2496341820f06520c8401a8b6691ef083c688862f0e8200d4192486d835616b45d5848181ca328216bc1ed031e32d45658f1d0f523ec47b78b8714b623dc4d9886d05ae0b7c49288e917a208043be839f1bba034479b89ef07a206ac2b48a2712722884359848115b23a946b886db04c61e4440a891c8903230c4638b4511121202492ca5b124a3c6247bc5151ea23a62436c1ed170e32d47d8818f15963c7452d84f51ede27bc3d48db911d20c244928d1d0cc61acc38b88f311ea23dc5a28aef11121204068839f1abe0c8c7d780df19423d22240c66309ea15a44f78a27127228841e8887f07a60f543c887930db621b47a4805509012496565830903da2e1c65a8fb109ea15a43ea87a9031e3dbc49286830422322c19083250ebe3ebc3be80cd01a636447a4858508e23b2c2d685470dbe16fc5b54db98f522f44100877d073e03441e88db91e6f347434180509b73198c3598dbb1b723b2c36b86770c2608bc3264f1d9f623dbc5c383531f6a1f547a68f1d1a3a198c7db8f37135e1acc7d94fb9873e2f427dbc5151c123a6278ec3530f523ec43418f1d06fe1df41d9839f1b223cdc0688ecb1b8a24547cf4a418c1629027dac3531f6208441048d1d1e6e26bc33186b31f661f547a64fb386a63ec47c68d951e913ec6501835314693ebe4c6835313213eb632c863a9f5726441ac898a9f53064c1ff4fa78a36) (ReplayFast.packedGroup 6 0x1b7c32e870d03d223ca04bc4e709d23fc2034ca7b19ae1f5453f897709ce13a453b89d51512406c51487b319da298c42886310dbe19740348fa7012e1d641818e9913760b746bc899b076a2f44728409795121f5453f8ced14c613d44bb8a770ac206dc4ea87b3062a025c1698d790e2a21744cd88fd201a0edc4658f0b0f110c5654484f5036e1ecc05084b313760b746bc885d13360eec80683c30492283c13c830b074a0dda04bc4e909ce3e9c67687d514ee27543c684b1012e17e46cb875710be0c5444c485f9f4a40722fcca770e863a6480e406995121f5453f8ced14c613d44bb901b145206dc4ea87b30142025c4fb8f83079201a4546875710ba0b4c2fc8ee890bb3fbc20f4069a0363e0c4fb8ced12ee28a43ea8a7f036e275454484e70142027c04b84e90a8e14fc080811f0eae002400980690476095c169894c90a32a2427a897709ce13a453d8a770ac2406c51481b713aa1ecc2758a85122e34b475e8677150627dc7c1821f0c96112c33183c90e7e151c08083371e56217442f8b0900aa2144465887108fe3a9474785c708d540763a889daa037315480050198fae0e643c250178afe2a463ea875c8d630b8416c86ab0d6235c24eaca910ec6275280ac7b905ba0e0c808501380462c7a254c39f060a2a2438284b30952391c19082110da93fde1da8ff6a007283c5148a890142027c3c68dc507fe400c542501186aa0ef420c500f836e3342806c7630ed22a441e18a0e95a70e2c569500b83720b84210500986ae33a2803c021163d40161078ff2a007139c275823506861d043295001980a29da686c2110d060c943a083070612343463388989fff01a41274ffd88ca149a696c2350cee34b27fdc0fb00fe05ea1edc3db06f13fe635482929fef03dc6ed4ff58ed21e227f9c0f906513fc629f8a8d89ce027c2748a8c9fdf393c38a49178cd2245a546c5450a36047a544ca8904e709cc5464fed842233da7ebc2111ca53c7e08783469df708246824ef9877a37a26f3c38d1bcd3a4e1dd84189ceb082c711c02d055d346611180049a1f08241944bc780ce2f1a686c4e7014213ac3a08303060e192c11d4a89996a2a2248bc4e709d6346230ac34d1d2514c61af8418872f19fc1088efa862306a467942738e9229da0b7c73f0a8d02162dd85b5002d012e18887050ed20e940258085095212cc51487d70f0a1e1c59386d504da0bbc1be816f086902160088085122e2f320f4cb451d4d02163eb83968097012c04280ff8f1a10143b483a5122e0c4438280ff0f1216ec2988d0d04e6185413a86a703d20dda686c9db0e9e2a0a298c60f0a611bde5a78c9c81ff03fc54286f70ef6335e53b8b27180b1d3454146f78dbe1da41d2870114fe245c4ed84b10142027c25984a90f661e3420287870dee367c20083c9069a35344dd82dd07162c4237bc705095212cc60284e7014213a4188800b045a1bdc13686d103e62a0c39f8cd714f6237453b4cd78a7e31f467687570ee91bde11686f6980b080c0ff86d48e031f542dc878683d30b3c38040ff8e0a101407f82730d7e0c443b486150e8a12e43548081180903fe040878d074a1da448b8311095a3f842dd87d50f121aa436784d909a6133c602874503de07a40f8837706fa054c5c583bb080a03fc2388b8f13863d4c4f18ab7155a29ac4a1838b0cba351c29f857912fd03fe008800b00261a3468680ff02fa07645f48f1e980b245c0098c0519da147a602c7b30f1a10145c78f53156e29ac32e8dbb077609247da4b8f8e9e355a59bc74d1379251e3a68a9892872adc77c8aac84e702041d287690622005c0ac85b506fa1e240f582730def1bdc36a4085874a1da448b83110016004c4ea8081128e250c55e860f04061a0c3a286290d9e1afc00b80851c2a2f5407f49438ed227541d2831100261efc7f187850f0e16d44a1801693ab13ac2748a910f7e1e7a4a3c619074a1da448b83110e0a004c66b87bf1fc61e143c386d50b6a250e30a86990e8a1e7c28f852f0eb9245e1ce8bd08def080c3418b2c872f0e5c73a8b8f124914c61018b4a810b12b40ac85950109012e382804b0c2608bc33b864f0c9a34b418880130ed20e943af87451d023f9429887bf15962f9c37b42c39e960fac05142a389ea1c32025c613045e19dc327864d0622388c3af8fe5009614c43a2877105860a8c04a8ee88097184c117864f0c9a34b4188801108de012c7eb8c29166e079c17d89468def184c188873b0f1216542dd801704ea250c35386f706ee054c200442b8cea1f9a040cc05074200441368081122e343c5f481ff08560ab40a989d4922f0e841368081122e0dd2602c3a10022002c602826d0102005c48b89429e232c2419b45fd8be617f43cf49d589aa05e2161c7710ede1bfa151c2c30dfd0206008800b180a0e8404082a313a9245e0a9842b802210ac68742a384da00440058c0507420c44040807d002e2e3c624861512861dc40c9891708023c4416782a30d4d3fae5178a35144a28e447b8a329fd31b4c36180169fcf279c43f89e49b1b36344fe4b9b81c606a45cd4fe58af216042374fe38f7e1d8c7f0c78509aa1e1a042c17702f602d40424fdf87a20cc27eec30506453f6e1db86d11fb31d9c3c44c05874205643b9897118093f5e117867903e6094432682eb0d461bfa7eac5b90eee))))) (q (q (q (ReplayFast.packedGroup 6 0x7946734f6b8ed23fc272fc9a508ca265a68ec74915250e1e1c389ce97bf0e3c4c541778b6a05da0b2c165032605d2309cbdf06063c8411a8e4506863d2c08b810f026204dc68e86130ca60b3c37f8f6b0402397a7b5c2351c8a04c467b46138c263dac2215057846a3914087811706063d2c1a18f211bb60c941cf8201041e0ffc82ac443059e194a777c2151201339e1818f21073e1da46ed80f101f2375a5efceef17be1d2c77741af835e339a829c1a1035a2022823c3a31ba511a626f8468931f267c6d5898e89a31344823504fa09e1e1a828c07f1221413e3c486cb0fc930c661889cf070626b20d2c1a50bd9411e77f86c508ba00dc65f4eefa08e0c0c11a8eef1c8a043c098904da06e0c92825c0f101f223e2824c7690f09411e7778c26a08b22944638be49ddf08d47f286771ddd3c263d88f08900319a4400503b826a40ea821c0ef01ea2392820c7d30eb540fe07780f5122140f66f489151b5540ee0e28976a073146c08d80dd17163e9a81bc201041e23e281ac2350606184c1008fb2a05b2f44191902d06413a263b28e88805300a401b84988e4f36f428087271fb33f6452f503382aa0372696c741046a3c2c6965031806a18aa806c00d002e403242fc4bb10bd3c9e11a8f2719161c8c1a3502f846a29fa405c76b101540b601988f8a05708d453f8256a0531dbc7265027846a0d22812c0610285408e0e581bf014540861318cc6a03f1db42ed879ea03b04440a0501b8426080c47c4c17841a305a806c01511f5400e0e280a2a003003400a8017117d3fc61d187849ccf1d8c7334fef838a04f407a80ef11f134765078ade8fd709843f54c1f9a3a0bc460f88f89fd31cb4061872e9f63028c4ed8d489f4b3c844ed89b6983b08b460e41d7812a075a7c1cf830a9615745334f8395261544532406380c607140a24f398bc21e9a793c05b046a0d241a38e211d8627dc09e4f0b8cda319a783c05b1a9605044fb8033049d3bde33b868d08e13bbe32786510e820d1c1a1810f059e3c9a44cc7871fc21e144d5889913953bb66588d4f11f13ba66548a5e95cb2b944ed4edf8ec61f0c3cf4e0f8aca383a329c65310de1932762c6f514bd3a6e37a86110ca50e1e1c3838d0702263a74bca2b0702284274ac5b50b76367a1c3ca09070e2642728c5ad0bd538fe2da85bb14bd38ae35f862c9c431d0411a864f04ce1c8a6cbc7c10f0d34fe1f7830b069534b611a8723191534ae11880a29a470e941bc4d218a361d12391c30f0e45342e2db8d0a9a1b003400a801711c9342e3678c0899af1bc477b4c4586163112659c5b70b66297a658c30d1c4132561db8dd298b31f046f74c4993b61e8c3d085df185f1bcc0514c05952a16e44ce4be98f0e1b0c2da892c97cb1ef46584be38c1608343154bdd8f7e32ca5e3c7bf153d2ed616e8b2f836e1ef42104b2b829a2d82590c3b7173d2bb60db8e9b08352a3676f853e810b19dc71a406980d20212161c069058502060348080951301a46914a8580d23ec2541c0691fd129fe0348f06924b01a44924a4180d2290253dc06917c529de0348eee94c701a4776467180d219c251fc0691a150bd603482f4945301a45f2423980d208e2507c06918b10036034800c802b01a400a42e780d20b9a49bc069126d005e034801687c301a41f049f780d22fa24edc0691a4127560348c48937701a461749b780d234aa174c06905d1266e0348c9492ef01a45ee494d80d22bb24a2c06916411fce03487f2922f01a459740a380d2028a44cc5b50d863c720b2c17502fa16640b2486180d234c400a800d0976375a42fc0691a7e26dc0068dd689d313a44e448158cda205242ec5190ece168a2b7c5191e2d116611a86790ade38ac23685d10c9e18443098a5f08b223e2428c2d304b113ae11a8cad1ba219dc18583eb1e4e13aa40ac60b1db2319c3ba47598c1636d46c5470b8ac2158c53445f9817a030c12b459d8b3a1d1227fc5191d8913ae74a834689d333c42db85b314be139e3b28e3e892b03240a78bb50219116622c84ff0929136e22d843c898320b40a744b38fa6269a258c9bd1ba62a5a254c5ed098217ba113c3c3044d0c56185834684e72b043448abe844f0e0420d406980d209ca04fc3031cdd01a653b806914fe027c3ea875a83d33224050c8b516a233a204fc683180901a60348a85122e400204bc5c510c101a653b901b14522a244ea806911ee298c04b8977036e07b436f85c50f6628fc4a284db0a9607a404f8c4b0142248448f891d0d5221ec44b88cb1116107c74785290bde17b4058870b020e169c4048b63107e20541138638813f2a244ea901b145201a447b8a63012e25dc0f489f70a9606dc0f685c50a4a027c1dd83c3141e0c2c46e8345150604046d28d9b1a1a03a44ed40a19512275480d8a2900d223dc531809712ee07a44fb854b036e07b42e287b30f1a028404f8c4b1242247c43d88971196106c29485ed06fe04042d287890e7a1da474b41e98b8a0f241bd8b2b1895025e3468581178d01a653d8a7700d215e45a48c0480d329ec53b901b13aa13ac03480971ba22a146768a6303d229fc3ea8cee83d32a2432e86df0d5225dc51487b309ea1c344798b4520061d342548a831e721b4418a409780d21aa453d89d51512406c51487b313ee0f2404b857514c615c453f84f510a2) (ReplayFast.packedGroup 6 0x283c81f5071974241ae3a68910a0cb062c0a08a0f0202043c2a8903f843e093c3a68ee69c3703e4107818b0282283c0808e1b049d40ee3a38aa8a0732d247b24ff191ca22cc83588de9f5b01dc8348f5f96923092600c6891801304611a866d1db23042600ca0f04ad136e4ae8abb0d0a126c60e84da97ef019c3428c1d093a126c22d8c011c86043c0a180c112ed0c565fb8aba8133011c02480990136300c18a83fe9e4b41945384f098e522792757c8f711653ab668e8aa89cbf18343534e1b843e1542708ca3111ba28b26f0c54b16a9316e72f8f708aa324d42a884651d592f361d189ac977323dc5494a3f822e28fa11bc303022e184c51f823701e2288607c843e8a53288455485c506061ed454e8ff7135206c42d6854b0bda230c6398b450a52040462d834494430c0c08b8613046e412a4a7c5a10a3d22c63a48a988e47273c6d589de895312a42e08b6080bb045c51f8613028201742384387870a0e1a372c39f0641017602e87228c27045c0a0813f017225da1b2c5c31bc106ee3a18723194904c65a1879480ef01dc68089eb06ca03c407c813103750d9668089eb153e0d9467b41bb974222f20d7c7bd196a2b1a07fc1ff049e0b9417880a281eb2ee456440778c2606bc03b8aaf152a03d45d080ff1c2240e467b40ff80ee3c9207ac579154216045348465129e1524080810f022604dc29588b1111603d407f8a0f1562197475740ff9852095c12c8901043e084c49a8aac81eb1a0c3448aad19aa2ac203bc1af0b02184c03b80f501fe28cc5128feb11ee3a7458040ff8b8a15243da81bb19ee03fc100820f1532237c7fb810f134a2d040d885ad07763b6a0ddc7b50a9203c407b80f902622d045d083bb12223d7c46640ff8b0233dc10890730b0215e465a874d128503d62bc80f501e203e40988ba111c903d62bc8a931c3633da03bc1af0c2601dc0988ba1179a310c2c085790a923fc407a88af14421d4453288f720822a6a07ad03f01ea03bc3a888e680ef06bc2c085790c2615240dd8101008e043c089813700ee28cc5168a251fd617142328689141e14a4614825704b222c4474821f0426222c7d68a3080ef06ec0d7861300ee310c08085810af215244578ff10ea2299453a894914861b944ce4077837604d4089810f008e04040d785810af2184c2a4903b14da2a942e2852918e62ca4461891b1b5603441f583a50ed2028c8389041157e3c2407f85a500ee237a838c7530a921d5c13987870b4a3c2281dc1bb026e044c0878047020206bc2c086130a923fc42e2903b14ca23dc2328a9b0a5a1a2450788b11852095c12c888b1222087c1098935152d40ee2e281010b0215e42a4852911622ca4445891b1b560344185903b0686087c8388af511ee41047ce50718caa1a0c344894311ba18ec2328a6ea077152408085c50a522ca448d87b518b53fc62bc907883772f340d785790c2615240dd830f068a0eec7f8903b15322a9483889a4a0cb4194068503b8a9215e42c08ff1207622be3da89df13ae27744c585c5115d41ee47b8a9aa07716042bc903b0ea241ce53288f720c32a6c7c08b00a0771d445494ff1861e0d1c118800f001216048318ff1014604f40a8823f048e037439f8a4918491ca678c89e683772e840eb805b0375075e4738751122106ee0dd81af174215e42a4813d20c203441e181d706920d14118874120e640ec3948c24a0f32a4c83bc75113bd1ca659386830c52096405f8729182e0c020ebc18d03ae0ffa83ac3850702262a830c13d037606bc5d085790a920c2c7908345077627dc830907391ca244446690718b8a4162830d03b1442096281dc213184906ee30981bb188727943a88a98837706bc62180d1174216042bc85490376016c4729065116506ee0d79063027a40ec0dd8d2b14424182835c8f70031250e4a18ab89887418c1858c4320d60fb479080a2835f06bc836506f8402083c480506d98822aca826c747155940e607880f912013fc6831906c835f06bc5cccb99146d3cfe100820f11d106be8348303035e043c098904d06061d1c1928201041e084445f4ee78402083c48841afa0d20c0c30981af1dce2e0c033874d15761a141088c1d1e03412c1924ee788e2160c1818ba1209640e482641afa0d206bc673c06706061d243a38a970d0a084460e832501e203e448841afa0d206bc2c145af8e8e2ada0d7c3030c2615dc5d08f21068e0d14238821f05963cfc0d785bf0a8e3e9c79e84410b5303e419241af87761ed42a48749153229d44a48a4314ca267432f81b10f263b6c7f88921123e24742d785a906fe339c43d88cb111610741ff81af0c723c040bf8ee69e7f0c0c07b8f3ea007016c07a9002a0db06ec0515069a0ba3b1e8348a9c8dcb11942e2852d1652246c63988c30f6a06c478681af095238dc3c986e90dca3b1a832c5c520c941ae1858344a0d34174833c74b13b941962328d871b55418e03081c50279400e09e81bb200540e618790389a57300c6958348a0c30c2c19d83ff20bf0b0412b505d8e92309a82dc7b50f221ba43728d70a0b316b40d887b51db53cfe08b8f21068a0d1c81d9039045a0b2c09e805b00c2110479f80a29cb7087c72d48af88ca06c42d688af1ee13d7e0d88f5e9fe30c0c191832101e203e4098891103ca3912673c303073e0c8c19081311c8a)) (q (ReplayFast.packedGroup 6 0x77600f8ec682170d541e48bd9210a0ed41cf899d142237a4438887516122d1459e8fdf0f221d5410f86d70c661d1c54c8b3b152d007e00f8f008167182c5d4401f911e339c0e2805d079241742c88acd06aa420c84589a906fe0e7c1d981b107f603444e480b30a9615745548a7100ce042c0ee841d10e22c2400f41dd85a60b7412c868b1589042e81b831d2039007e0338aa90362256c52c8a8b079204944328b451e1e0da41ea87930f22052c12e82610b7e179c36b907f206e077410f83390216206440d8005054a01bc00f82db101a21e420e41dd9e260954560868b10fe2b12059c5ad0362422c1bf83c91db616fc2e28aa920fe40dc0ee8b090165077681b908b06fe256c52c8a8b106221c420e82d305b60b5416e8ac50c8a389c47c832503ba037c57d40b38b5a0f240d88edb0b8a171c2e1895b14b22a2c0928865168a3c3c1b487910296096c12e826104c61b5c168821f0672042c40c881b009e0014152807108a603ac00f82db09e6366405942d18b8a2aa42e385c30b7e256c52c82d1083a21e446585f11af62d8c5388ac500ce1a2c12a42d185a60b74127825105a22b140308067014619cc6b5481388e215122c8c3c919ce0494692837f076a0e7c1d98749151629644ad89a901a227240d88eb71bd221c443b8b0910ca2d142c88af91e1e0da41ea814b04ba0984131810b1032206c0278005054a01c4279801f05b6204a692c749211506962e381a4811f107c2f882b5011d2b5e0dc841f016217c2447cce7038a152461e8d25145625245218a9d13ba0f241aa908506fe0ed41cf83b3133a28444de81b11d6e37a4549887110ea21e42bb8b0910ca2d1459e88cb14ca3f7c1b487930f221d5478682b904c618cc332888f1af62b5a842cbd1175a24447738ff29a4b3494780c749146d349661e8d250e9227a41d9908a9a4b07141e4854919ce42141aa8acf1392420c4d481b10b5a3c046928eda9e03420c4d4838f0b5a06c41e485490aee29c48448f00a1172f44825832906460c2481b508985ba2f94843cb57083942160e283c9187a339c84285830e922ddc4e489e90b8a420c4d4907116ae3782842c1c5079230f467385770e92272453889e9210626a40d885ad20e221e44658e791e032b145f582110cfe394c70a87411e01420e1da80f71abe420681b8328a0e726b4838898a9643083436883b720e638fc3b2860d1642394c3f2507d89c613843ca50739d521e2c33f87e4987b1d444f8c74b153905de1d28176838b01744f789f9210207144e690731f1a03442948c3d171a280c4f882dd1b1b41f44d749f1870a16b40d887b5083a21c45a2859107aa27c46c64c3d8a9215e482c85c513f5071602e8c3c80c7071403180ef1e59420602e83148c8b016c7cd8259049e2bdc3458644a0ff146c0888540a0fb3a6410483b31fe63822839c39f060a2f4478d8f9b11d703c4475507183623bbe1c7841a9dab26341da8d5f1da9382e4d08e0b1abe3bbc194503d86ee41c41be4eb78f6a40f222dc45b0c5d373e04b833288d70f243da855d09ea39e446188cf118e21945a2887b11120da443f879107a6107434a82e11b9e11ac75b4d7d8f6a35f46f446159aba1e420edce4903b6185273cc55d17c927c64f889330f6a10744388879168a232c43f879107a6280436d8d7316c639e44fa507183260582832cf1b06ee0c8407880f920ab079c4754dc981f237226b5c471022b04542a24b3f967e35aa7ddc3b5076e26b27c0c7d31dfa1e1c3c285b50d7635a27adc31302aa3d6c00a42198ed20e946e985b50b7601fc10c8c81001921563e98fbb0f0d1c263e98f8085c701fc640408f8162023c384885505c530ae1028c2a977b17146f0449b83720b6c20f4037977a00dc24d504d840e086c47c503f842a0c9a819c2070436237a7d6c0af0be13e0633d8a28900319bc4004f25860a3c6a673c7b50f5a28da59fc5bb15fd05de0ac8176947f188c3c249ed860a2cfa4a1cf6b0ed21b4c5f4452987920f0c4f64315940a08de3a489f880ef146c819405d80ba01dc54f82371692331211bccc100bb01dc02e8bc116923a2c3af84710eba1a2451f8943046e091e4af8a94846f08dc4a3874d14ca23dc7c042378e9a2a4a02ecb991f5a0c0c03b805d008a016c0308247046e08d44db8e451e960b0c08780a3206a4152123c05d00c23eb41818077048e03c40878977027d091e03b805d00ce11c451f8fad048e339c033806100b601141818f831f160c543a38ac11e4a23e411682c2848f019c02d8045060608441928321025e3ecc7228443048e292202ecfad00ee017470d8c110a52339e8268ab28a53386c6088bf90a5128863a38a968aa3386c24d8bbd16ea307422d8049087901762a880771f5a386c04c805d08e62fdc510874d19ce2a72510cce71575017608b805d147e2e84510503b91622b025e9cbd306293fc6108867f064a03e45244551a0da01dc2388a3f01323eb470d83030aa23fc44a1903b207e1d1c560503fa07e299446e8a6ea07f23dc3a38ac49fe30c0c1088325064203e47f88fb3845a09243078fb306de07ca2a8ce1b060615442d782591852083c10890370e8e22fa70dc0f1021e05022d7ca0f05fe044c4bb8f028aa319fc2a885af1581154633f8315207617142a8874714e1154670d906501e241c408081130aa2) (ReplayFast.packedGroup 6 0x2043b485b5035e3d6c82843fb8ed209fc54b84b10da208342da893d054d077661e8b1108ea07745f741db952a1ed40db841f16ba21c443b887902022c2446c8b451126232c5dc8a650d1a076c2ba8a9907f61b7c23187951d6216fc54b85410e7e305a5dcc769036e11d42b484f517ca07742d28a970f12198c68a4943987a2c443b4845f0ea2250c54a830b10be1fc456888d500fa0bc40d787890d8624b40ac8ba906fa02e414e8259154a093c77b868d0eae2a6419f8a6507f62ee2588c751152a007c4bc81b7062e3d9c61e89bd07162ed443c88cb16220eec1e483c313f20344185876906f20ddc02583eb068a09e444888ed19da3fd453285a50ad22f92588c01f0ea225e418b8f67137a0e2c54a8bb510e22d147bc81670f6a06dc61e8b1101a236043c886d718a7314c42089f898a72a543da83171ece0e2c5da8871168a2de45498dd115312c4600f875112f20c5c7b389bd07162a545da8871168a3de43da81b718a62c2e4fc8b0b043e3094588887f0dae2cec54c4c53803e1d444bc83171ece26f41c58a95176a21c45a28c3d09d71ed46128f2f10fe2d2454984eb153113466f784d11dfd2db63c38fe116d9312e3618271054d2ea62da8fc8896716942d684b30f0d2db669885bc95ef198c58f485f8ed2117c040830b1a82348c0ac885e95a70acc42944f18b5613c42f84aa58cee08d41284a698f6a1852528c7b5083e18542e38dbe936b171c6ae499b8dae3742406c7d31dfa1e1c3c285b51019263e3068628901b1aec806455f8476094a22fc5bb0da61e2214fc15902ee05ec03e829f03b206341ba408f811e1e420d7c5bb0b6a24b449e86c3055503d62b5855f12f1007e02e801f140e28e455a845f13d603d454f875f196a06bc1bf83b507660e7c56389ab1396287c16e81b10b5a0ef420e8879119639e45e18a72900303e410d832881eb007c07a475f97a22eb46c98ff31179191607880f91179117e00f8d0088a719dc62940c38016191200fc01f145e01744fe83c9131e114c5c6845f15623a2c3d98aaf018629a432e875f13c2203440083b3155a22bc4e0498f803e2a5402e84530b023f943af89e112be20063418211100238543228901119b0c240788324901b2f448028bad12011d7e00f8f9882171a0c368820d021519be16e8d808c8b1a0c63445178c1a38aa254c60d0d7e3442229c01f20d90d363a48ab285a319b431541c58d860e8c1388c81054e0bc404140b386b62812031c6730165011e8458c26803f071400f804714561ed41e480630a922e3454d8e8b15320b4484283b507660dfc25442d180c615242294063838a011c51583c90f6a007c031837f05a22e3454d8e8b1532117c1a689dd076a0ecc254c99d1ef206c4592434d8dbe28ac1e487b5069a12a44ce8de710e22c245a28e490f2a312c08085bf0a8a2a4a254c37f14560e941db80d11ef23602168c37f07921ed453a8a43129215e42c08a9314ca171416889dd076a0e7c1d9899d01a226f40d88dab16da248448f82db05aa21ac465836906d6098c0a484a885a30f243da834d05a217143da83a5076e03444de8dab1242247c43d889715a62a6c3378ffd1531117e77b875e80c7011c00f8063210a114e7af801e85a326746f38871168a3cba031c58114ca15e45498fe5210a418447b82d11531011e0318047003e15e42c08fe5145a114c4008f6488a73fac3e98b271ec9030e033868d19ea12742658517012a030c79985f880c7011c81c801e808f007c0e2805d0f6a0f24023837f08a615242a5855d171a3a2c03181b10ea216441d9845f154e2a947bf8b2488bf33b43af8b4914de29b44dc86551199018e2ae854b06720ed40314453808e0dfc0e283c90f6a007c32281b10ea2114c5c68e8b101a117c82c83b30b8a26fc5538b311549117e3da89df13ce117c4f2480d971a1ed41e4837f0a4a33b47af875f169241641cf83b30caa170c2e380d1101a29bc53689b9119b29ac457c2dd111f1acc6dd480d8b5a06c41e487b5101a42247c8480d938e26d4495846a88a71ed41e481b10ea216b41bf85790b02114c82c83b30b8a26fc5339089154e1f4c5938f888c8b007c02386451692203440dc74d134520361da8f5e8c8b1ed42bc85811fca1d4432283b5073e37644cb899f131e247c48e88971126316c400866f1346179c4d346458f6a262c4ef89d71f760e94391891f123a225c4498f7108ca2794400866f13c6279c2f3c6630d6613d45284047803e011c2a5855d0ea216445e88bad200a239467688b28b23277c67689d68673265c676899e80c715245c6855d00c633b457a40638a923e0c2398062808f07141e4801f06722f445d69005087e164446690590b7e1714472857915ee151429f8321008e3cf22c8cbad17a203dc5db832904221d3445f4339803e0ce43a884531ebd117e6258b691779114e0b385790b023f9445782d113c90ce60e2801f06723d7a031c0670d1a33d424e84cb00c6145a1fdc7690a8615143a18b8b1cb2348a19cc3c90af216047f287511316277c4eb83391e5e247c44b8f7108ca279433b899a86733e0478482d1900230920eec6830da2083410c810b88be18ba00fc1c519ce007c5158a9d07920d54085856714ca077484283b5073e26745088de910e22c247ef821f16ea2882085c01f1456071454e8ce70215))) (q (q (ReplayFast.packedGroup 6 0x3f62277c561036e1ed42f884ed0bda17142df81a506ca41f418c87051be6107c56b82d30e9229645388aa90dce1a2c25e84ef070603443b4830509fe3c5452f878912860df40aa8171119340dc19344ef8f6a069483e808e899313ac3da81b7063215840258b11119e2314464887b15de37cc20f874913362724143828909363b6c52984ef088e1322588c7b509d606dc18c8561009617b42f88fa109de1d24529ca5920b62b040318bea93372c8410482f30d962aec1578c9d00fe037c7138326926f0e0c16a80d11af61da427f86911dfa297a44ecde310a51e563da81a5011d1b9e27e889d1136013c37388048eb3183471f43198e92256a025c4eb00f22784834804b06fe042c1dd83c907862734068830b074a0e8c65a8345131626b44f3810101ca0b741ae8ca315fa2cba085c37f036e1ed4085898b196a279c1ae83190e472d5c20d410b86fe06dc3da8167074a3eec0688cb513ce0d7416e8bb51082360443889cd13ca2d143c8899b0e45012e834807913c21ed4275801f14a2279c08583bb07920f0c4e680d106161da41bb834507d609241bc819101aa2e2c44885250b2213d4025898b02c231bc43684b91fea384c4f1404b80963082085c07913c213ac8348a5113ce0d742b087b50216262c07285ad0632233c462887b15de41cc2918445184a1a0c3688d32863316b4072835d036e15843da8365177a06942f884f117ca277c27d89d70aea1a34254881d1b6e294a085c07913c213ac8348a5113ce0d740db87b513a624bc08585ab0b4e0c6446188cf168a21ec20f82e102f50c6603c89e109d641a4528810b0b4a0c644eb8c250d1a27844f3835d036e15843da81dd062626b416e841f10e231cc5a287950dbe279449b8758863301e44f084eb20d2294408585a513ce06dc2b087b51d4a3094189c9e10b8a277c2df816713ce0d740db8683009603440ee89ad18620b744208d81139a279418c8e8083bb08340ee404b8d06012c27f83128217059c4f3835d036e15843da89d9125e2c4446188cf168a21ec20f82d305ba0b844d6810b08ea24f41b183931647171c76d410b984a042c368820d1f852c460db85610f6a17b45f28b0b8b8a1642254c7b513a624bc5a28614872706dc3da8df3083e3a3c16e839286271da46d687890b7635a430684a911ce0c4c6904a518e1230924dac7b5083e0b8452841f9804607e24a1c6bb19f513fe2da84fe927b275c4f387b501a21c8c1e1887f0aea1e447f387931c3e1b5c23687e70b7e34f249bc46308da3dc44ef48d58fa62cfc7c041d9812a0762275c079003e259c4be84eb0e9226143f880df196a1ffc0f6898312c625cc0d885ad0aba39e44628aef0a463284222897f04221a0c593862b164618ba3f8c7f112fa1ed465a87ff03da370c4c1896312e60dfc1d981b10b5a15748448964913f1b1465f867f1ca618bc39f803501fa03347d38541090a11c2275c01f09d6260c65a842a901b0ed43e9880d186616ec364878a90bb080410788fa90af1b14108867f1d5113ae00f897d00f2259c3f884eb0b5a258c3ffc3b50bba370a3f8c3bb07920f0c4b480d106062d041a1839f1e360c8406681e5006623ea275c42b003e25f427585490aba2f044b944eb80f210ac00f897d0f6a259c491896f09d6037c2ee8963036241642e185c70b8a25ec676897317ca230c46788c5168a21ec577841f0a460b8422386148bbb0ed45e88de489d7007c66d80790856007c5ca89668857007c5cb407980f22e121fdc6d31acd0c663058d2d1d75089e367878883f3158429185f1025a02bc25f847b09fa015c3ff889e83bb1a0c3688ea883b71a0c79a41af8ed2311a0bdc791136a1e4a098d0450a4501e661e875100f2418208ecb01153501e63a88a950f6a007c4bc81b7062e3d9c61e8079023a03441e1822710e22d146e2879115321b5c09883b91d223092098ca950f6a0f0c4bc81b7062e3d9c1138871168a37141bf8167076e314c4de411d86fe1ed40db83171ece0e8c1d2817b137a3de44ce83bb07922ed45cd80e313f221d40fc830b10422a5c1a28b490202152409440798ea22a543da801f12f206dc18b8f67187a04c44ce80e3071a01e406883c31bd235f475b8c2510e221cc43c8a99152619a44328b4510ae232c305836b0f221e4c18c81470dae16fc0fa842b1b2229945268e830d9e15a45f2800d0b4a217203cc99d03aa1c1454a87b512f20d8c3b4817b07760f244fc830b06f206bc6a687f1068a224408d811d19da244446a8161126e016403c80c5095a14420d7c76906160de40a38377071a038c0db83171ece26f47bc8bb5173621cc0fc8ba7152e05ac1f582490b4a36d413c417b933a1ed418b8f671bce21c45a2817b184a21fc7488a9882f71ed418b8f67133a379c4388b45071a06dc7bc8b0b0f6a26746f38871168a0c5c27541318ea22c4409883bb07920f0c4fc885f01a104c60b38751152a1ed400f8979036e0c5c7b38c3d0262034474b822710e22d145bc8dc50f222a4c54c86d7108237444fc41318ea22a5400f8979062e3d9c4a189f902623d0454981091b9d04c600f8c3d0ea22a543da8b110ed2250c4fc845f12f20c5c7b381db05a60774532857507f606bc3c486c3125a056428c89950b7e17740bb8ea308c611b454c86df02623ac20bbc15902ee05ec03e81d8835f) (ReplayFast.packedGroup 6 0x104259832080833c9406f82b706560c143b481b70ac21ed416e841f10e621d443b884b1042224c096804d00820acc05385a508f61e243548c390526195412d837d03261004165905e808306dc2b080df10ea208409481050f6a21e446584f106ca21c45a2804114d22f4421b42b79e4a1da415b80991b1e12ce019849b97a232d430a8018856f3c940db87b505ba107c0db856101be21d44108129020221c45a2830517a23e347538347046a38ba057c879119606dc2b087b5097e02ba04cca0310aa2632001c04b00060eec1e483c301a21da41828f9306ee0264067803b1c8e26ba04cc3051bb60c9c4d782171eb900ee6c780990066079c6eb400380d613ac025803b000602b42778bd1056e1cf474c8cb5138d0ade2d2878709661f4c07984c2815b16b40db85610f6a0b8427d841f10ea21e441088cb0bde16fc2e284f3025a04a402a81010d99000e275804b00d600ec2d385ab0b5a06dc2b087b5015a126c000800317a21af421b8f8d1b960104082810309fa21c45848865168a3f7c83e87910f260ae482d82a509820ada27ec1b700821ed420f84fd1242247c5a888cb1fbe375456944fda0fa2272001c4ef009500060db85610f6a13bc27e887110ea21945a2882120fa0f543c883d31bbe1b6c6ae8001000513f60db85610f6a107c16986bd17a23e34020843702f624843fa8b51025a3f7c026821f049e00cc1048e30886f264c07980fb086d130e07d80188937034418285ad09de2f447238693064102b6279804a807706dc2b087b5007613cc15a80ad09862b5a15ac87510f220844658fad02590ace17084fb196e107a01dc49b01a206dc2b087b509fa36cc159892b0082249c4998ddb0a2a357c07d803a85671ed40db84fd083e158476d85c70b86138427982b31186233c4628b450fea2bbc3c8812d0a460ad440487fd10a6111e21c80231aba111c02b42b3893613cc06887b5036e13f46d9841f0ac23b6c2e285c709c216fc2f886bd1f1a372c08086cd09ea0aca366c4ef17a20ce45db8d5f087e368c47285750a891af62778bd11b1e07e4349c0331c610ace42982b505661e4442d8fde8c2b03cc4d344fd8ac23b6c2e38879119602bc279c0df09df2f441948323041e082418488b689cf26345018e950fa61e2a264c7911db6171c2e184e10dc613c436d817b0007000c42344c39c7204b225fc7b51645126e182876906462f447238321006622dc06780d31f260df47b689ec815f15842f8836510e221cc43a8b4515de20840574041807e00f40208f2a815f15846ef907d025a148c25f8439015d01ce00e807288f71da418283770f12096c7fc406b80d60f0c1e483bb00961d2450280d11f2611461818f25019e40b214bc38f08422c540b5428f8f0e1da44784289940a0a1e4e481f986063a62035c4eb00961d240358353140a0c0c190808f84222faa035c06b0e9226a42d684eb01ca256c52c8a8b036e15843da808f071e41c4438887310ea21e45a28ba715de2084465816d0a4604b41b281a50be2131c03680af88f605ec373408f80d61d244d485ad09d6039454581b70ac21ed40478ac5015e248448c891f10f61fd457788cb1d1e04b429181a515ae04ae73c9012815f1d240478ac50fca272403589a90b5a13ac072895b14b206dc2b087b5025621d443c8821119604b41b281a50be213c43c880af1ab904ae4d487b51b6603443b48b9f17d5023e0358749135216b427580e5036e15843da8705011e248448c891f0fea2bbc46580b1825a07e4291408f8e0a01ac3a489a90b5a13ac072895b14b22a2c0db85610f6a023c439887510f22bbc41088cb0a4604b41b281a50be202bc25f80b0811f1c143a4806b135216b427580e512b62a2c0db85610f6a107c04788cf0fea04b40568edb0f22171c15a8852811f26a42b081b70b5a1ed40d2895b1516023a058c47b0dcd01ae02584eb01621f943a48a8b14b2256c5628287139201ac1a9812a80d70b740db85610f6a107c438887310ea21e45a2884b1042232c1b284f1051216940d7878b01a21aa40bd838300d50a263da8561036e21e446584f106ca21c45a281a50be213ec30a428799e2139c71f40b1809613ac058835306be04ae6af8a05060640b2058c04b016216943a4885717d501ae14c829100d6029c13182611bea04b2058c4eb0f6a06dc18c87050ac2012c05889211232247c43d8aef119637cc20f8ad71baa06942f685f10e920b4c1438a71025627241c182d501a2201444d84fd1e4a037c25f42878b8a2aa452c85bf133624dc4e440b189d61ed40db804b099202c446788c510f637cc20f874905a629c4345812b1392126c1c1828705120b5406887691dfa0a3c3c985bf0b8a2aa427f8f1514be1e4436b873109da2044222845118ae2aea147ca590f6a06dc18c85611db63cbc2df8d7115521a4427f8a5e82571a2c10486cb0d9a38a4157807f1c4e23e419386bd02e61c9a058c7b520fa06dc18c87050ac20d940d285ed0be2171427684ef10e621d44258aef10421d2452c8a7115521a2c36689c9016213cc26284c3097e037c07380e11e4a03441c1879105320a5c15a87ea816329643da907d036e0c642b086e7015e02c4054812d0256037c07380e1020201dc06883830f220a641478693198d01de182807711911b3610482f30d961b3415389431c7e)) (q (ReplayFast.packedGroup 6 0x2c40b3831903ea296454580d113921da482780830d9602bc562408383f239d415782a701fa135c041826b019e024c2008f9284df15840db81f50f6a0d7c1a986e71516281418181f9064a0c844e480df076a01ac2d68edb0b7e17142e18aa90872125456241db87660ed43a489c9016201aa0b9c0010f1a101421540af8f6a15840db82b3015e3a3c40287f91db6170c0b988c3119e23145a287f515de1e4409684470a4505ce0db87b50ac20acc0578e8f1cf213c44da89210fea401c09640ad82e616d40348a8304de0ab2000c6e30cde07d43da84050f1a007c37480d1057211ac0db856107aa0a941908d8f06521d0c18483071daa037c7198dcb0202000407d843f11ca126c2a38ced0b7e22cc3c98b691d49000615c84050f1a007c37186e901a211ac1ea866f03ea0a946c78ed51c660ca406f8321060e0c240db833901fa32d401a89a710820e0c51e81db1ed2130405685a70b560002260c6f71cf10a9637186e901a20ae4202878d003e11ac1ea82a488d71ed43ff89631bd23adc0d885ad10f225ec4658ced196a25cc73c898285731ba4371866f03ea10143c6801f08d6158420282d71b1e0ae482c85c301a2138467b80df036e16b41da8303181e171426084390b7e07b465a83fd154e11c47d380fd006a3e4459386830efa18ba235c6e901a21b8c3da84050f1a007c491896f0fe217740f68cb512c625cc4c18385036216b42ae908917ca3b6c25f89651186233c2e285c303f22d1443d89690f221074383846a8dd31b3433746e38dc619ba373c0d10dcb0c1437246e387860344366c30503ea1b921aec35d12cd1af65c489a888f7272423d89a88cdf1e34202800289d70e6c10b8320807f00fc7db435d86ba32d44f344e78a36046c2a0447b81022e22025cba7103d000e00f84eb0096000c23d84e7035213dc3378f4d060632d474c83fd1562270455787b305ba0e3c592466f8c2a19bc3d986bc8cdf19bc16e86bd996a2ac2337c38f0352106c4388b4510ca2c2427e89fd196a2ac4337839f0d7919be1c781a9083621cc4258871168a2194584866f0d7b28547ef83cf06d20c446e283d306d61e4c130814d04521a4e2e68883108519be3b483051e4a0c848378211019e2ab41be86b304b60a4230ac4fd13fa059c4e083b31c8e3a6410484ef142a0c2465a80fd1562009c3d98db310e22c245a2833110fe087c557867704a913f60fc83fd196a27045578ab1071e1ecc16e8d7e89ef0eec1e483c313fa13ce068803b86061da41cf8f9300760dda273c003009626841da84b397a22edc6b142278b76089a23dc34d0007012c275801f0f6a15840db800306fe0ed41d9839f096603441e182b901ca16b476d85bf09c2170c2e283d505ae130421c8cb503da0ff44ab8a55154e11c455f8fa7098633dc07e802709ce095412c821f05a611ec20e44e78d063e42261c20f04020062260c7b5196a07b41fe89c7137227145f28b6910fd0f562d680e5078606dc2b087b5013232aa15cc39f01a20f0c1da837f036e1ed46ec82a51f5e32d41fe89a716622692152c3b5124e264c4cc8dd9073e03441e1837f036e15843da841b10e221e45848865168a232c1ea879106ca13044c68af91fbe040c1b4836b05720784131814f105620b441787e9054a225407382b489830e7c068837f1bb20ed465a83fd134e19bc4d244b38096000c1cf83b3076a13ac0db85610f6a007c03580e50b5a0a4c1a9835f140a2a2c50e80d113923b6c2df85c30b8a10e45548ac5052e0c7424ac89f17d511ee4388873168a078c5d386e915f601b40b644379e96283c127429786060c941078201206e3bb408d851b195a03741658fa885270ed41cf806b07662f8405883c301a102c62d680e5036e15843da829280d71d244d4400389d61584025801f00d6000c16b8ddb1b1e037c01980b102ce03f40668b41077641642df84e10b86171414b80d108f610e465a81ed07fa10dc5534439870a15840db85ad097e1ed416e9089083a21c4439887510f22d145d38aef1042232c1e9816d0a4613c4037806d087205ec58f803f024d11ee0fc81ed07fa26fc21bc4711f4d0ade27a886c852f376c0668b4106060d1c16580d3019e004c3b4837d13da1a94723827881630d4c16b8ddb1b1e00cc02080b101a2126c1c183c305ae376c0db87b505ba10744388b451b8a2f441fe8e2e81633c94182832100662f44108874d1f2d010635e8f8c800701ac27581b70ac21ed4025800300820eec1e483c301a23e4c0a382b701ca16b41c7829702d60b7441a8ba71042229446280b08077376c067803a856f0c143b483771f263c94067803b195d01060db85610f6a010407285ad052741c404cc2b5015d01060db85610f6a01040688383083621c443a887910ca2d1441088cb07aa2de41b280990656376c06f8129092a0daa04cc1b70f6a15841c1841b10f2232c1b288751042377c4388b450f222de41ea907d10ca2c24149809915f23f7c1b4836b0572098c21b8103029e04b4416882f054a0ad402a82b7112910de0db87b50706106c4388865052602641b48b091fbe07845a2879105720dac2b0887911960d9443a88211bbe2de41ea907d01ce03840a78521105620b42f887e9054a13dc15bca4719da28ea04cc09914061d9c3b28fcb09cd0a4e0db838310823e32020c3051e4a) (q (ReplayFast.packedGroup 6 0x30920bdc10702f609ba141c215040a23e2137c74903bb077400141df8afe2d220eec4050f1a0c0c80b8ac1046a0d1c087903720ae1b9481a904a82f7041c057817b03be07720fec2110dc90776001874903b906b61c781ad03f90776318830314e2076c2be89c9034a07740338f9b05ba11cc70d855109b6195444741df8e92077a0fec2db0839077e23a817b06060c5c083832b015e000c52c8a8b06c23a6443189c903ba2aa42a68bfb0322197416e8ec91b761ab435a84a683bb0c0c2b981170c262e8482541db876614548258322834b0c0c4ae8a71158a15f4033868b1c3640dc2d78258832308441928ac52096183c7f8417b81aa041a0bbc207043600620b9c43b0c6d053e362894d1ca5041e5cb80030faa2c9c66d40e18066033407e40b193da1b9479280d300661102057c3c9015e3d841e180af01a20eec18580b120d2035680b80028163000c4b3835b130a32d40f687d513060d141a189731d0233bc3ad8101043e26044bd86550dbe0352057c3c9077602bc2948969060a0e7c3b49064815f02bc13f83c30776000c18180e1020e02c45d68e61175a300c1818ddb006603dc10084b7096a1da47c9837702c2027413c410ba0961da40f3837681630eec60183c3063a0e7c730810f069208fc11880b0820f25ac792839f0ed23e4c0198377019e079c47d40e1878603441cf8d8e81ab1534232852b1cd218f2058c945027902be1e180b101aa02bc1cf83b3136103561e48529135e1b947928515042a23aa058c3c912d207e44b240af86060c845d680218412080410788b68007000400187a90f5e1ecc5598b011561000e00080210f1a101403c89e1073e285400f897d076a36844d08003015e02c41d989c106fe292c53e80d510e221cc5848865168a2e9c3c980e113fa13f41a640e181ca0f3c7878ce906d205342e68263050622e40b685b1009d02c61e1839f142902be1bf897d0f1a10147a6835f156632d455887b3015e0b7427b83b51b420ff479d40af87662702010c0010f1a101403c89e1003e02bc010800303ea02c41a640d59342368477740b1880a25f4058827f0966363c19486e50642368451e89fd01a20c2465a80fd15621ecc16e8d8108362abc438867716123b0c10f8fde8163363c7a6402180021e34202807913c20eec1e183c9142a27f41828020815f00041a6878d080a01e400089e11382082400f897d17a2391c6c78e0b05ae14a430a40ab82e23f4204ccb09168a3f7c6e6879080a3081c02840219b1e2d046ed8343006603340f289008003000483484050f1a007c03c80010162259c2b081b713a624bc33781f50f6a03540858a5113ce0084142887110ea21e45a2882111960d9427880990b4a0384057812d020e015458580aa820f1ed40bd40e18d521acc3c489e30e722d2a057c4050f1a007c03c800112ce039c07081b70ac202c433780d5021629444f38021050a21c443c88cb0132169443b889305ba05cc4c589d913a624bc3da80af09f61c4c2f786db062622544f181f70fd902be202878d003e01e40008967036e1584058866f01aa042c52889e700420a14438887911961ed42788365168a274c497817a81331ed4278836505660642010c0010f1a101403c801f12ce19bc06a810b14a2279c0588561036e27644e9892f0f6a26b40a78099015e16942d385ab03ba278c010887110ea2d14410893d1bfa05ea010c1b713b2274c49787b5083e3a3c170817b1242247c48e87f51196224c094812d004205dc2e381071d4a16420bbcb611aba2c7c57b86ab054502be2b081b7015d02660a780010f1a101403c89ad0cde007c4b380b101aa042c52889e702e627644978363013216940ee8c24813315840db87b5097e02641598392829f00043c6840500f226b4337801f12ce02c406a810b14a2279c0b989d913a624bc06f817701a214840708561036e1ed4159814f10e221e44328b45119613220a7c5610f6a06dc76d85c30b8e0acc0708e8f100e20a476b814f03be0db44348867119624643ca417780021e3420280790cde007c4b380b101aa042c52889e702e6262c3b4845f02ee16947fa86c3053e35a20bbc78d080a01e4000866f003e259c05880d5021629444f3817313161da422f8561036e07d43da82b302ee21c443c88cb06ca13c40c8c1a5095105de1b1898b0162259c0db89d9125e1ed4202841f07260b4c0bf8c4b1ad216d40bb41738ac206dc4ec89d3125e03942d680af897e02ba06ac0b112ce0eec1e183c9139e27341858345196a04044f380d506fe0e941d1898b135a03945da8afd194503561e489cd196a279c1e189cf06160eec1a1823513ca1b7c1a2824907d61da41e683cb12ce06dc4ec89d3126224bc3da837906ee064444880a30a4a02942c88daf0fde13d432e883b01aa09fc16e82790e2a1a4447e8895119639e206accb513ce13d4124830b068a1da41bc80d511ce006c4d681fd10be21b44c540b192ce0d741af89e8800319bc3c68405003e1b8c000817304de076c33781f506521e34202866f0dc600040b9801f04de1d2414980b1000226a45e88b88813315840db87b501310a160db87b51be60a1420f40b181be05cc3da81b7000210143c6801f0cde1b8c13785610b5a1d2405882d30132107a058c1730ac206dc37180df0b5a12fc202878d003e19bc000826f07aa) (ReplayFast.packedGroup 6 0x2b02294c3b51abe40b2279c0470a9e035422381f913920b7418187b3035203941c7841f10e22d1443f8ccd1581111e1dd83c301a210de2288f9287ff1e3420283bb078613ca1c3c3bb079214a47c983050ed20e7c3728f2506ee00cc067905481b7036c4a742db801a005c6eb4269a0622922114c385021716b40d8841d16ae39e2083c75113d1011e02380d50e9226144d4908320b9011e3a4804681d70b6c7ef4047808e041c08580d5015e1ecc50280d112b629645458385070e21c44398b0910ca2d145d38fdf15f20da41b583d31b8a1e440f080c90d2a0534114883d107e2114002804f20a609a403785b101d605b21c3c04701aa041c5028705015e1ecc56a875113d20ecc0ee41c5990200b40e241dd930a422c4f44107820e07743a880d50e9226a47fb89e8856719b422341dd820e035402382b310e22d143a480d11b8a077482e42b38e921ecc0838047056602bc085841905ba03544e481f920b90ace0b3837f070a28f41c3830307fd06e6101843680e706e4159403d807a01ca061c21301850b0e18582c28b231ab434b455d8fb62a12275c30509d50e1e20283868aa31ef48444437861a3eca15acf21086d0ace3de82b2836b06d415a4451873e1142020cdd90081071625781c480e7029c039454d800e3c1a29ec66d1e4d0b0e79082c28a43084c49c40d78fb2035a056c3b70159140e1e18eb689fb001c80140ff802203fa27dc7bd20150c461c2831082330c3c08c445f876e117a234c3a517510b4630582d08087010c23444f786162b421c3c167070d136e1cd8c2a834b0e840d244c98ec6365a260c66d17c512fe1d88ffa895316d47ed44a7839634d207ac5e501e912763e18d0a89370eac5e84495874e343a235c769203111861818e08888f182c60b4047820e03543a48046887701841274439873e2f32023c047073e41a2085c749021510ae2d28dd287ff14546078bad1701042e06a898501aa0f0c06883c9140a417418583bb143a376c085832087ab06a40728128836706cc170841e81ab03541e58002879b1b444a68c1687971f5459343a39c4a21fa059c68304221dd40598e5718cd07a61088d8e81ab000c3ea874d01aa2adc0f48b011571035606a800283d330943a680030faa02bc3c68cef10462a8c535901712fe0e8c4ff8fb503d10e8e202875b03f20e8c4e18f5301a20e0c6c043a386061b9478d82411b4d0e4e1da8700851f2f34147436d8d36185a19bcb09168a0cdc3c8821f0dae3af21b2c87f1686335218ec76906390d761bf8a3d06ca0db43c3835d0f090db63b2876716350d962db8c8e86c30dfc0d78bdf051d0d76361832f8b662c6a18ec6e5073e28fa147c9ad06c61da47b5828f1fc21b0c18e41af8b7206ba18ec5b31ad10c6653c84df09c613846c442db86d2078411441a59eb61dc400a417b98261182047c08f064902be057835f02f60d644f4800305b6069456242db86be0d644f48353140a0c0c16d8325062708445fd42db86be0d644f48353140a04943c6840505420d7c1ac89e906a628140fc89c905ba08b411a8b89158226a40d482a3011e1b9a151c7b307860e1459242a186060d0c1a38f4b019a40dc81686e5076a0ffc07e82c1004e093a0a8c68b141e0a141188250823304640a880dc850b1a2c5078f31014506b61248eec82f702bc001840502f61f54593874d1f2905ee00187d5196a2c9c7c887b300062a442bd8b6f080a02bc16b80030faa2c9c740875b15221524677830302f633dc792824101a20d1c08082a5078621fc48f88971d9e3e220bdc405015e0b5c09280030faa33bc5938e810eb619541818da7043e090437280d1054a0f0c75a84651f1102ce7618774815f02cc0bd80af0f661ebc5628003140a2b3c0d2c14f17d5068678a8a5f032316dc3c1417b815e1ebc05980030f6641744c28303034a11d40c88bea81af36f42db85b314be3c5473840b3815e1ecc05980030f661f7c0ef8f90816732d44c140af800605ec05781a1050a02cc2028acd00060c541aa81ad2116035c1518b7481af0844336860b0c52292407c805b1e163e6c12c8233054225140a2813d0ae6035c23780930c961c7418042a380ce15f4119822f128a412c0a24285800605ec05781a10afe3a2a0d0c96906aa261406ac7d51d0102be0bd80af0546035414281a101672b3c05989cc850b28041aa8ac0834306840d68003050a053e10887d9029d0ae67cf8ec0850b2b141aa8a02835b0c541aa8bea8343101456680030e0a06840d6857d00ce0a145ba82110d0a096415f89450476050c00983071796183c02882a106023cb4285849d0a7a1de43a24285850a0d5455d908b0cae0ae2142c6df0e0a28144ff866110fe247444982851b1906b64fa835514e1068636f865d05b607f418a835514b2256c5459083211603444d4837f076621fc4e48921123a0b7443d886b11261c3c20e81ad06d20dac35686b50342097459542db8cba0c541aa8abb21160ae61d988af1391035606a82a2854b1d3455b42a382f602bc001896913020d544c28a9103da25cc65a89830cba15242b8897b08ca21fc75a891f065e203a14fc06102890a1616e8e7a82f705ec142906885272b0423a86550cb2197455d8ac50fb21b14149894d1a22117425785031d090a4e3ec867f0d8a2534313428582f6041c001826f83be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25740d68fb1041e2d9a30ac2d31a5d17be2cf8b648b9b082471445b181f640fa2d7c0fb1c5a0d046eb45ab84120c9a2d3c0fb04360c9a2b7c03303ca22f2279c76f1f7e39343d083770a3e344c0f88744858b0c141a084f30ade0de41bb8fdd0686033c0f582c5096e00cc6c7456f873a26ac0c789a887a70d7c1a983d3140913ce3b787710ee613cc4b08a0713563c74079824901f612aa2b4c7c7135113ce3b78a0709e626aa1cdc9cb031e2722010c39b1066033c07e80211c4505be0b78e4717a238c45db898889e70e746ed447b81be0ed46ed432f84c20da20d7c7d90ed21e143c38fe1035e0cba22bc6c50f09114e3b885b084df1d9c2d9826e888f115c223432f8d760cba224c3ff152e1d1c00143ff8e92000a0b0cc031fee0e7c7928f93175a2f4407c893f0106044c0b043cf86063242111c331066608941118cd8850f0b74143414f8ed20e7c3c4400380022a740018001153a041c1e78001029e2a721e7c00117d50a8e15081091551035e1698c50812f08b447c405d80a2413422d88f880030174676800080bb0a8c06a800100ba04940f689f915260f2408480d70b4e3d0404b42a387fa0a8a1b2c3031abe2b2a151c00100ba04940f6868d0546101406a8a992082208c1ff84f30b4e0d9436f81b71b1e376c0f481f91dce2a5c7bc80cd0cae317a1c3cb2f17660a42151c00119da035c1b280d50002017409281ed06fe0e7c068838705462a4a1c3c0d70b4d0d963c6840500f20f3a0b7c39d0736262206bc8230001028606b8ac4800302840009068807f00fc12e83688003028400080a1153a05bc050814f808e053a151c3c30b55053e0a78ac480032acc0008a9c82df02845f5410389ea2bb2050c0a1080a03544ee847b184902861c3805d01420f2c59382110fa61b9406880d5152a2a6c0818a9905a23644526877d006a0ca2081c337133a06dc2028d7d05460f4c0fc8f7881430e1c02e878d080a0d940508cb50b5e0ffc2b780d101aa2a5c4a48a7514862a5454d81b70ad213d42e68a990bde0b5c4fc816f08c60cdc081899c866f0ed40f0cbb71abe2f4448841038cc613d42b48cab070a21c443a8aed161221945a288890b863f7c57c83690f2211fc08181e10db611220b7c1b7196a2a6c229816f133a21041da8e19070613ba0b7c67719560e144388aed066e02642df810102dd17be74086770606374448b86471d75173633184f50dbe21fc48f891d1196224c7528ebf0d621c522b7c4051c8e3ee479280d5152e2a5454d89bd1c32198c7bc86b3133a0e3c6a340a180ba04942b78585171a3a2c27980a115262a6447b8a9486cb0e1c3ea8cef1d0215bc06a8a93152e2a6408e87b306c9171e3b4839f060a1b9479287871fc21e1477385b3019e00542d8c69d06f916be532804714dd16ae7728daa8b4f035454a456f81aa2992279c0d515350ffe3da87b315610e1e1ff8387080a03544ee847b8f1a0f2c03c43ff984a0e1e1ff838688cf151c59a85a2888f1b1c317442b87420c2c6a08fbf14bd0f4e20282d6879f03544ee4097812e33a21d1c60d1f810a0e3b4904684df1f646f7405d84de0174834426f880a1e3402e828304de007a16cc57f003d0a0e06a897883bf0ecc141832680bb0c5c16c8a9d062e0b641e7805d0f1a10144fc83c9003e15fc84287df03be3a2c54d8a971532195c1d989bd1ef20e8a02ec31705b22a741e784050f1a405c02e43cf862e0b644bc43a38f66223a1a5c0f904360c92170c3031e8d0b6606a89e901aa011c5628003029e03545fd4293846a0d2a023c749008d03ae0c180c9007d011e023875101aa27a2023c749008d02be1a2832106462f44601811b0066375a041c769073e0c141bb8f9301060c841918bd1180600cc06784b6810707e41628348808f03540aa80830c62028429280af01aa281400185e50792011c1a987b305260344655838510e22c244328b45079e0dac1e98793029a1a4c07542938106028406a8bfb0c1619b410889ed0ade18a20d9c8bb0ffa015a041c0d5010605564d483b5052d04164e4847b1df5020e05780d5158228141e4804706a61ecc04180d11b8a24546554083808e06a40b380af01aa2b040508525140a0f241a98a8b12b604943d9878d080a1da41cf81550ac60a4c490891d10f62d4444581b3083e3a3c16982dd139208246828333020a1fbc44284671d622aec6e986d101050a4e05780d5074628120aac04701ca06a456086df00060d4c545895b0f1a055417082d905ba27241d18921123224743fa8aef11160f5409681050206201c3f7888505262c7c23380231d62148c2158aba85272b0452c895b0526014c68c863887470f243d9887e85430d4c42c83d482ab011c0d483c906a61ecc74f40a1815e035450280030792011c1a987b30e0a2aa408482a1074626a42dc80a101a22be4584887115aa0acc5f540a193520ed4382878d060a1da43c48be701420c9c104903704020554726837d058e3d8a050c9a9155204242a78b89045e111c33c865108c60284295444788de19443368bfa8747011c084854f07920d4c77083d48543035455480af01aa281402383530f660f241d18ac0852f2f446af8b89210102be02380d5060614a44d481a9088e07e44e482dd024a1ecc3c68405015e13cc20f8aa910e22d142d3823505423c9414b45a790fe) (ReplayFast.packedGroup 6 0x284a164c07706060ffc1dd803d08f21ddc1bf8fbf09ee1dd41648f388eeb0eec01e837f00ee0c0c1ff87278eee02ba034c06904f101de06883ff077600f43bb837f060a12ec3df8749024a0eec7c98b3507fe2aa43bb83051f263efc03b81710f121ba678b8bea88f31ddc3e18c3b0c7a11e44cf83851425076618180ae80d307640be403d80d200f437490688e3f3d5438ece5d0e0f1a342c246e980d200f437446938f7e3f8c3c286991ad100f63a4803c89f71e843c3859708f73f8423d878489770ed43d08db11fc21e142da847b8d320b6a164c3b5060a3e4c1bb8fbf01b61a8c16489ed03e209e422f82da835f0e7c5b6403d87fe1ddc2a78525077604940d78705007a0b3414384bb0f862acc0db8b2f10ea208427d83d5025211ec4d444fb877613ec01e44bb835e00f409283bb0e0a14941ff8777059a153c3d187a10b7e0a544d481a901ca2d040808d9a869b3f843c2869914bd0a561da8db10f0a1a6471f403d835e0ffc3bb854f07760d3425d87a90f7e1f0c5028ab3077a0f141e380d1060a3e4c1cf8377028e096c2b489a920523efc01e82750d7a232201ec9a9036e2a2c71f8a5f029e12f422f86a913922ed416e88731a06212c01e829483bf0e7c182837713da07c40ef4569836e03941ea804b80961ac20efc39f060a0ddc7c990291f7e054c5c485e103be220225dc34d07fe1ddc2a783bb0f461e842df84bb01a20ef41a08707131912ee1828f93073e0ddc2cf8fe10d460b6e25d82da869b06bc1ff87770776042450287bf1cce1e8c2df8341131a0d344fe87bd1bc21d3446789ff10f62ed44d784f387662e7a1a6c10907fe1ddc50287bf0776399c3d18ca90f7e0d3434c8c090be639721a6cd9f093a3d721a0c3b51b621e1434c8e94835f0ffc3bb8525077604940d78b4102020d041668ac486830c0c1ff83410eee153c29281250f821bdc34987a3135216fc38341af869a0eec29283ff0eee06bc2798da10ad22b145588f85134e1e8c07285bf1b3915a61ff87770a9e0eec3e087a30b7e366c072856889e71ddc1dd83b50992280c5628f85077a36c43c280d10b6a37c418284f289930ed43e084c90f0a16d43e38f14835f0eec1ff87770a9e1f0c3d1863d0b7e06bc383c1a901ca366a0d7c98d134e0ef4068839f035d18f61da8fd4869b04241a645fb83de004c2fd406987760ffc0928069077a18f42a485650ac21ddc34b8f4115222aa234bcc3b13fa27842838ab28c7b01a41de83bb07fe04943bb863d13be27ec38e82cd0e0d190e3e18fd4859b0c0c3df8b410c860d0c16686968e3b0ffc3bb81250dee1c1e3a48aa88d270ed434946f78f821e843d186430eba1d6c2f987190f0518f6034863d20d201a431e86e98f7e1b9e5938c208c7b0eec1de87490c791a8661d8fe10b2e16f2349c7c11dfa13243d085970dde0b6e00a82da8c7b0ffc3bb8c3b0c7a1a4c283828715662cbc43a88210d411b6e3d185bf0bda2d542d28db113511a861818345020214a41ea89a88d270ffc3bb8c3b13fa28140db87bd0f7e399c3d18f870b7e176c2f688cf10f62ed44d783b31fc61e1434c8d9e8c7b0ffc3bb8c3b080a04941a683030682141c56287c118921e8c3d085db0dde0166181834502360162283c7bf0c7910e63e0871f0f410d363498a0480d30eec092876300d215942b080d1069a277c61d89e0869b0d3423c8f40869b0e7c1828c3b0d561efc559406980d21d8c1a689df139e10e483444ff8bb613fa21cc3bb187627843de87bf0f4616fc2ed8507074a10e44c58bb516ae2d52283c7bf1fc61e1469b8d68869b03441dd8125069a141c7c980839122020a283c3050ec60eec1cf80ae89f704045a0434d860a1d8c1dd834d073e0ddc3a48aa90f7e399c7f187870d4634c4686434d8a0e0c143b183bb073e1aac3df84fb036e0d3227dc06907761d8c182839f0d561efc2838749024a0eec7c98b35028e2acc5028a8b078a0f1c35080e50b5a04ae3588835174e20844528873118a04b429184fb02551a865458305073e0ddc12d8f93135205bc7df807702a62ed416e80df0d7a31c4439887504ea005c67f884b104212f414a803d0259141e3b183bb0a0e11e618287c3073e3f843c2878706ee1a7423c45078ec60eec61d40698776141c3b180690d42279c5538a1b073e0c1405746b18b5a05aa355c3770f461e847f087870bb61a8c36d46a187761ac406887c720d20c2c3b183bb0d4101a61dd85070ec60ffc35589e714062a9c50d839f060a0ddc3718f851cce3f8c7d187870d4621842ed80688dc71d2456246ab8f8e1aaa36dc01710c11aae1dd86ab0d631d8c4ef8a130f820e7c18284c91fc21e1469886bb1a191aae1dd85070ec6034483483bb060a1a8635087c1073e1e8c3d084c90bb61bbc430806980d216f2350c7c1073e3f82283c7630f8630dc4ef8aa714260e7c7f0878509921aec23cc5b31a1908f6092818e808716fc2ec8527014611e40528042835b1a3411e407b8ae23b7202ccd4914be2b140d69037141e141c03d8059064a031407d81d48d2f1f243ad86a1048217646d28cf68d2b1f343d187a10bb230ba349c7c7140519be34f86168c870c0c1a18b410f461e843ad875d059a066432185850bc21a1c25c86fc8cc3059c18183410492375c2d78651841e33da31ecb410f4614d43ae46398606)) (q (ReplayFast.packedGroup 6 0x76450f83bd140e0c0c6c78ddb03ca0d920d7c03d07fe26ac0b8828d01d614943bb8ca707760ed41c98db11fc206bc2da8a1f1e3a0ef434d8a0706061d146af851e82e30ffc01e8ca707fe00f4075825b051a14943bb8961077604941da87890b7605c42da8a1f1e3a0ef450383031b1e376c1b28d5f006617ec25b425b8eee1e141da8ca682570c0c6ed80f31b260c82075c03d07fe329c07583ff007a09c43be8777077604ac12d8385071e287c4e5830506ee0a74372425b87fe00f43bb83bb13560c541ff803d0eee0eec50383bd143e07667268d930dc904ae1ff803d01d609c43be8aab0eee0eec1468bdd0fa63e1412d81d90b5a03942b081b707fe00f454783bb080a3dbc50383bd078a0f1c0688f93028e04aa12dc3ff051a03ac01e82710efa1ddc1dd89ab04b60c5619583031b1e376c1a181e59abe07942d7425b87fe03ac5ee803d0fa63e143be86a90eee0eec2028f6f140e0ef406883051f7e0ddc4768f1d04b61b4c4e58f7d0d9a0e1a138c03d07fe329c01e83ff15560eec138837f062a0c0c5a08d8f1bb60d0c08d856e862b0ffc01e83bb0eee09c41bf8789140e0ef450f81ef13560b361c782c99c8e272a0f7c3050eee07bc7c9427181d61ea401e83ff15560eec1468bdd0fa63e14138830316820d0c08d82c90efe363c2b78dda85932d0408d87770f120ed44d5824919da364c45e8a7319ee13d401a886d157a1a0c317427187fe03ac1468bdd0ac206dc01e87d31f0a1ddc54783bb080a3dbc50383bd078a0f1c0688f93029e051c2d28171135603940954171860a0e7c1bb825b1a623e4c3e98f8517ba39340b885bb064e3c740fa81e704e222f44e58f7d0b4e0e1c3598abc851b00f41ff8cc083df39340b88d93064d05ae0d480e502d503ae1ff803d194e00f41ff8aab051a0cac3bb83bb06060b2455a80eb06be104c1a28ac9023632d4330875b164e2b1c4d58c9f056e2af2075c3ff007a1ddc1dd828d06062aac3a48ac90eba1d6c5a0853306861d1432081ef01d618741b640eb807a0ffc555877707760b240d78a1f059a1d24564828d0eba15d4539875b077e2ad42b081b706562a3c3c28783076a16944d580e501d622a44678ca11cf23cda166c37f07060e1444c40eb81ca1fd4075812c859300f41ff8aab19de3302075c0e503521fd441b83d502d605b405380ea851b0ffc01e8a0707761ddc1de8a1f0592329c0d7c3051f260e7c0d781591fc20a343c242c9807a0ffc50383bd143e0eec3bb8ca7060a0e7c3c38fe10f0a16cc146c8ed1e390a2660986cf183508f62b28561155230ec559405f8d1a1baa01ec751007a0d7c02f81df847a27a202fc3ff024a00f43bb83d30826103c203841106be0d4c1dd8303068a017c03b839f076603441cd83bf0782008c283804b8dee0b32011c303068a04041a183ff0eee101409289a9151629644ad80e519962c341168ac101b217942b085ad03aa012c0ef87c1158a0a2446188cf118a31cc3fa883715de14ac093816d0a461194011806d163d0a262d68b550b8217c42df8b630f4e1a4437e41df8db61e8c46181218b7e2cca025c5ad0ac20c0c1a1822d161a03944ad8a591516087c1a2810107fe1ddc6018aa91dda35247d8801b041e029419287ef005a23040908ac50096230c46788c50fea20dc577812702da2bec2918b1f08fa078c1468d94809716b42b080e507fe2d5473c85cf163e163c02581268243283c31c84391295036634b8ab30f861e8c3d085d90242369406c83250e8a0844337407786460c8420480cd206d017e1da8409052d00f61dd83ff007a102c3bb80770a9e017c14490751316273c07281df061627340848d9b0b7e13dc3d1428980be0b220efc05f07fe1ddc01e837f07761024834405f807a017c1828303062a017c181830507fe1ddc3a483bb01a20ef41a08a0480bf01dc1ff8777007a0dfc1dd840903be0eec206840b05121d2427485e507fe1ddc1bf89a9070a0e3c06889c91f2606bc22889a90b5a03942a78125140a1554104881d10420c9c63988c7019e03f456d8e790be2118c5f587f709da017a274c74909770dfc4d48ab3071e1f0c274428987fe1ddc1dd82890bca1d2423cc9a9158a0e143e081af01a10a261bf87490143028455941df8e920ffc01e837f07761ddc20481df01a20e0c1de828883bf0ffc1dd803d06fe1ddc204864300ee14947c980db03bd01de1ff8777007a0dfc1dd807713be11e425d84f78f7e41a225dc6a10f0d11e603b82c987760ffc3bb803d06fe41a43df8fbd059110263df84fa85931a4c7334077807a01dc164830506060c5618a80d0859301dc01e82c90812267c1c784f688130eec01e82c907fe1ddc1bf80ae859301dc01e82c9062b0e141de898c859301dc1ff83bb007a11e4204840d0e92009e1ff877706fe04940688f9306ee06bc59a87bf0f822aa455989a9158a0e3c4e4827104d6082418a8327019e03f42f78035004e1e9c36b86fd1af229c4115846d0cf20b2218ac655158a082419380cf01fa17bc01a80270f4e1bf42608abb0cc629c4115846d0593168424c82db099a133c3c4407787fe0eec01e877706fe01dc1c183bd05920c0c18a83418f7e0d0473342c987760b2425d84f783f226fa25dc3ff0e4e0b261ff877709761efc18a407787fe0eec01e877706fe01dc18182c9015e) (ReplayFast.packedGroup 6 0x3ac55481510b4a16dc2d98a5f0d221bd4405879f07ea0fbc068875113d20c0c1438e89082e147c438887310ea031c4328c73174e2bbc410816b02da067c291812d029a00741b484c715d2099402141518076006c0b381a9006201a41ff877702be10143c3817b082e21d4410875107aa27a408083b302a105ee143906881d717543cf86f5196617543cf86f518760fbc1fb817b01d6297a0afca59151625744ad83ff003600c403487770e0a03940d4816700762b040af85490ac6153c11e8a7115520fd41f789db0a16175427380d1014a1e7c30386010dae1bf434c86a313ee02d42d286910f0a06bc20b887310ee2e9c0cf816b02da1d440a5814d13d20ecc4e4807100de2d8457481ef84ba088415d41af92ba101414383b90552082c0ff84b682bf2964545895d12b6006c018806901ca06a401d815f07de276c06880a5035e16942db85b314be1a443a889e9050e105c438887310ca2e9c577819f02d605b4291814b029a00942638ae906d209945b041af8062057c1fa83ff00d21ddc3828c09032306446d4879e8323174c374417b893a2faa0afc15f15520ffc00d80310eee03940d487a30b7e366c08081719682041a0afc3ff003600c403487770e0a03940d4803b0baa30ec3cf83f50dfa1a6434f87830b4a1d444f48303050e1d1420b851b10e62fac8268aef193101a63a4806882a305441708af082a308d41498d3f06060ee2075c5190b46057c1878fa70c8e3802050c9db0d2901a601885e50036059c1ff8ac50eee028403485d31a2e00a2034c01b02ce00c41ff8777035e06440f7895d1e2a06840b886ef012a024c28787a10e660ba4578830301d62faa014c1af08e6257409285b304de174c6548c0900d21e7c1fb89db0e321c6c05c86010b1212640bd802902a106be0c881ef0baa30ec70b83f7034216cc0d741ef9a760fbc77441af8a32335c2ea81af0b4611c47d3815e82ff151c24684708063006c018874900a700ec1388a0480631d241ff801b03de1ddc61d85d51dbe0b3c202828d0062096c1fc85a50b6e16cc0bf819714be0d3434c86f5140a175409280530a92158c76e86070a8229c424584831d562faa029cac114b22a2c07281a900761d444f483b313920b7420b887110e621d45848ba715de2084198816d0a4604b411280a7004a014c58f428d87fe1ddc14681e5069900c60188c08851b16cc28c85a306e21e1a0c8c6c9032107be3a481ee82fb2c243fa817c83df006c01d83ff024a2814562877703de09c6554854f04c3042415041ef8baa335c70b81a10b6606bc238815683cb0e7c083417d80a604b200dc01b07a60d7c1ac8125031e27a44d483030a51006e3a8801a81970e941f7830b09f500c661d85d50062063476f82cf07f100c661d85d51c062bac76f86050e3600c200dc01b09ee032a0abc5190bb6119a065c01b0dce41a2018c4cf09c9006e0f2801b187e26a43df83ff007626846d08c3f1352158409287770f8e1d6c4d387bd083621dc43c88931196032c6ec89a10e3e149401840cb934e26843c38fe10b4a16f45f28593132e19d473240318f7a0ce459385e71345006e3a483b503ca006c01887bf052d00c618183b507fe1ddc6d887851fc213ec2d285b507ee0b6c23d86bb0d861a6c3cf87450b7e1784297875d007a2acc56289c9036e1ef45ac8bb4803707940f787bf156600f45f5803b07fe1ddc26487bf158a1ea40db841b10f2232c2788877112621c45848a0512b62964545895d076a08440188a710d0a05f43bd8f170da2272413880cb00362aa2065cce91409006e2c68865024a146427f85a301a2051c59a815701960d9c2a3854104c609842428ae90c56006c6fd42718bb633a4554417d8f121d643144031842206dc1da83ff0eee00ec202847517ca13d475285a50b7e1e246e986a913920b746a387130caa197436b8e1515821af430582d1064e1e9c5248d1b00620c140be825b831a0fe20f7c3ff0eee13240f783b5007612cc3ad8e8117a22edc6af85610d1a399400c88b30b7e040e3de810283e32c9c5e88bb71abe22fa0f7c3ff0eee36c42d2803b099200f45598295158a06dc3de841b10f2232c73e85ec83cb0ffc3e1863d0e9226a41ff87c30c7a0f2c40d41d98f922c020d7c7cd05f105c64ae8a5f13b61dac34a405590e231cc3a889d713ca32244ef405380aa014c111416f87de0d0a0a9c27f02dd04ae3a28211160503ae35c860d0e8a1a9c28f801304ed0386363867d0e59036e1818ae280d337ac2c48602807b15942b08ab2807700ec1ff803d00d20e141c6838f143e0b244f54069851a00ec1bf80eb0a4a0ffc01e8125194e26ac3bb83bb062a1ddc38089610776101450383bd143e39347c9830501b605640a9837713da07bc35281f108861e2478e80fb0b621364034403b81d614941ff803d024a0a3401d81ed0e9a2af41e58585169100ee0b8812b051a03ac2a783ff007a0eec5ee87d31f0a06bc01d80e1143e0ecc1de89cb140e2ed45a08875020220841ea41af87fe00f465340e18256059c01e83bb07fe049401d8a1f077a281c5a08d8f01c2376a01dc12b01d6153c1ff803d077610147c9803b028e281c084856882e30ffc146803d197104ae1ff803d080a26ac0b88c1507a60ed40954171807a0ffc4d580eb0a4a1ddc0b881af0efa329c4d583bb024a))) (q (q (ReplayFast.packedGroup 6 0x7dc0f140318f5203940d4803b07fe0f4c502841b10e621d443c8ba715de208446587c1158a1f0c01e8ab307aa04b45aa85ad0aaa06d4358818702da2f94291858f0b9e00940d940298036059c092803106b20d7c1e989e912ba0c0c58680290a92158c2a7803d14e22aa42ea8fb109ce142c81b8607064a02fc07e804398162faa014c03106be0f4c1ac89e906062c344ae801b01ca06a401d8405024a00a455985ad008608d46658f471e960fbc4ed80d1009a2b143de81f9050e1074114887314e22bbc03286790a462cb42fc8445206e127c08d8586809b1bc43398a0f0bf21cd2021c01b00620d7c0148ab30b5a0f4c1ac89e9035200ec1ff8405024a1ddc0fc839b00862b1473287bd05ba16fc84385ec8087047c0fc8ac115660c0c586895d02ce04943c28783073e01341fb89db141e010c3cf8e170dae09ec5838abb00b229c4029865909022aa445084651d0d01662868c5080a70c0c2c5847109ce151429f9037067e1cfc15a81f31aa901363828303161a25742cb83450f461e840cc86ef014601642f0402980620f4c1af835913d20c0c1ff8405024a00a402682350eee014c6d3808e80a70c0c11a8053196630240fc895d1996276c7a38b0d0baa11646568edf206e205459686d50c7e14143a285330c01014e37a86111d123a6c3cf85390ca50136018835f00520f4c1ac89e906062c341ff8777032200c41e9835f12ba04941a983590bca006c4f4802907fe1ddc02689db014a0fbc06881f907362b141438ac114b22a2c4ad80e50f0616942db85b314be1a440298523088a2fac4a68cbc80a703940d4803b1152229c41b816b02da067c0a5814d00de01c45b08ae90dc207ba026c9e90606092406c8344805300c41e9835f06b227a4181895d00521bc4665867315c900a6018835f12ba0f4c00d816707fe1ddc05080290a1e0bfc78a8fcd034100c63a4803080871e742c98d390b7900c600d8031007a06a401d8ab30086013438287bd083621d443c87511042232c4f483d516aa0c0c08085bf1e8e3992026c04307fe006c01887771566257401e81a9158a01345fe86f11dea0fd43cf85bf141e1bc42d6895d0ce229c42688abb0902229446386731de617aa026cac500860ffc00d80310eee2acc2d68a591516256c01e80e5035200ec026841710e221cc43a8865174e2bbc3a888210d6205b429189e907aa0324263802517d604043628b410f0a0fbc1d980d1139205348108368809b2b1406b8ac500a601a402183ff003600c43bb8ab312ba10140b3812503aa00f43c280a71c2e1e8c3cf83ef13b61b5c0688751009a27a452f83030b2a1d146728b070c2d029e2c985e107ee06640b8406987fe39545f54053958a010c19583ff003600c43bb8ab30b5a2a2c4ae803d01ca06a401d852518920294029841710e221cc43a8865174e2bbc3a888210d6205b429189e907aa051c0c180c9098e00940868819100601d401f80d107de3e4a029c3ff0036059c3bb8043158a014c03480a701af1b145f540a780860ffc00d80310eee1e8c1f780d10f3e1b5c70b82d302ce014c4ae8c49014a2acc2d68a591516256c202812503aa00f407281a90f0a013452f858d0a32035c08083d50ad2207c4128149174e2bbc3a8816d0a4627a426380a681af15042a3817f0b16122439b404d85a602942d68a591516256c07281a9097a133426b80c5009a04b440f8825174e1d44358816d033e27a40a680a78766272416a828b050220e45b0406985a625741ff801b00621ddc5628043189210140b381250bb616f42578d390f3a1d4402c89e880a71e1c6048e550d763c5428c85db0b461e8c1b88bf100260c3c30b8e008087006c0188ab30b5a00f407281a900760ffc029852500862b143de8073083621cc43a8879174e208446586b102da0f540968be50bda060400e858f0366173a021c01b0062014c1ff877712ba059c202804300d21bc477a901f0b7a283c69c4069940a006c0188ab30b5a2964545803d01ca06a401d8ac1014e006c0298ac100d2385c06b8a5f0a320ffc3bb879f0de61e8c20282d301d60fe40cb854702fe150423884890e6e047e3628bfa81d70b4c00d803100a62b040348e1701ae297c28c83ff0eee1e7c37987a3080a059c021895d024a07544ea83f301d61b2c3c0871b0e32057408f85470a8211c42478615010e002c017855e81d70ffc3bb81e50f09035e5608069140a101400d816700620ffc3bb805300862acc2d68a59151600f407281a900763f8436484cd01ae029e20b887110e621d45848ba7104205b4096801d014e088a06bc3ff0eee1e7c37987a3080a04940f283f9032e035c2c5881280d3101400d816700620ffc3bb8053008625742ed85df1e2a16f426684d700d21e74507873280d328141ff8777156616b452c8a8b12ba00f407281a900761e8437980a3014a01a4438887310ea2c245d3882102da04b400e822280d3029455985ad14b22a2c2028167024a075401e80e5035200ec20b82d3018a0134096881d103e2c245d38aef02da148c012822280871e1c6048f15203e14642ed86f30b461e8c1b88bf102b60fe2018c74907fe00c43bb895d02be010c2a485630a9e08f45388aa913b611b428585d50ba218043cf85b71d89010e0af863114b22a2c4ae895b07fe006c01880690eee03940d481670076) (ReplayFast.packedGroup 6 0x8601087bf000a0494012803b007a03441c2875b06ba1c7201ec7bf1e9e1efc1ff8777000a0dfc092804d04fe3eac5cf8e47051e279c4f189e113ae00f44c5404d86fe1efc3c287871fc61efc3e38b271cba1b542c286990bf900ee1ff8777000a0dfc3df87851fc600ec0688a3d20ea0e147d586c31d020d7458d85db1cc900ee3df805f07fe1ddc002837f0f0a1e1c7f1803b06c227844eb898b071e26b47d58b9f13ce278c01ec7bd056d00ee5e88e81164e0c14677836d1c0216f2012c0210f7e3d3c01083ff0eee00141bf87bf0f0e16d43c28fe3004a2e7c361874d20010096002837f07fe1ddc01087010e161efc01287bf0f0e16d438088d513c21a4c4eb89ad13ce06dc27a82dd0f7a39fa012c74d03e100860128020804f15042428546804b00141c080d1071627241c689a901d20ffc3bb837f0076190c22f8ab3007a00940db84ff1552008c50283ef0855008e084834e8043008c002803b13d201544d484bb071e15844e481f9140a0a8c00289a9070a03441c789c904120dfc1828327038a0ffc3bb804d03f212ec2f2895d024a00844ea82f100ca009c3698a5f0a32176c70080570ef61e7c732863f0c92094a02bcd53132a03f41b98d44804f08241828327038a1e1473a84db0f3603f428d80cd13da1504246822b0a8e121431786168043149400284bb06fe0ffc3bb89a9071e27240268ac50f7a0e1406883050bca049427d8f9306ee009c06785ef04d60b4c3d386fd004211b43bd86d302ae297a02ac00506fe0a5c4f44023800a008c1c080d1071627241c689a907fe1ddc22f802509522fea012c08112ba297c0d284b704160b8a011c00506fe27a401180d1070a0a5c4d4402393d2008c1f78436804729c42b183ff0eee00141bf8125140a008c4d484bb035203941c785ad0bca27242c5804d158a13d43de8e7910da233c55d87f505660f542388101004a15545544025800a0dfc4d4838f13920ffc3bb84bb009a2b143de84f510da2aec5cf80250f361512026c7c1177d009629289e9000a26a41c789c904120c141bf8327038a12ec2f2836307fe1ddc09286ab1f2611e43d48b35019e13d4013801d01fa21b41698a5f1cea1b3c55d402393d20c14538856307fe1ddc002837f0076059c32184c9020a2acc56282dd036e13d43de841f10ee21e444988cb0bce2f9455d85a5042233fc19387171712195470a401d8a32176c2a0400580760ffc2028125000a00741af8c1507a62b2465a81ed158e07e44e582dd198a00a44d58a7307962c9c55a87a9021500763a483ff000a009455a8023158e00744d58029194d00762b081b70f7a00ec20d8879119613c443a882110e62bbc5d3887107fe001452e8a8f01ca16b4358816d16aa04b40d180731cf2148c2c7801d00ae2c7c3fd880310fa013c03a84550d5e097c36e881680530ed47654025800a0ffc56483cb1989008e1ff8005196a2b2200dc35f06b2077a002c125000a063c002801b0052049438f401b804600141fe80050036009402a80710b5a15840d48ced00f621e43a888cb009a279a03dc1a90076106c3de8f9c80e301540148f2280ab006c0148025000a008c1ff87bf0606059c3ae8b270eee39942ed85350a5e2e84731836d0c2e1e0c25785bc80a72c9c4af404d97ca275a011c023000a014c74040238052006c02a804d0076006c0d48029004a01547a1800500e216b43df8e650b7e01a43de8a0300462a9a038cf4313fa008c550405580aa0094014800500361efc02f8f2315ea16b40d4803b1f3a1ef43918e7880ab00940148005003606a401d8055157e2abc3de85610b5a1efc73285bf00d101560128029000a006c0d4803b19da1c2c0298b271cca16fc4af85ad00d21ef4501805514dd01a65ac841a80ab2c9c07281a90076040c52a8a8715723284450817d1151014e3df8004809b3d847a1803b04c241da014c0050f9200a42a4875c805300a400287c9007f2c9c6124029800a1f247408029000a1f243ad86550eba15ec00d803f009a0c0c1e581f91f222dbc3a680e5035200ec2028f53156e105c64184651cb621c2026c0051c960f2c7c4403f83b20012014c0050f92006c01481ad007e021423790771ec200ec0848c2507aa322c40e821f1e2100fe0928005005206b401287c9003611c403d8f61035200ec02a8751184a105c4f38683079a0b744d64029800a1f247408125080a00141ff8777004a00a400d83cb1f12008c7ae4031873e3ee4058836d0f0900a63e485d50ae201ec71a8c3b1dbe11c41678da909161e14303839f04b500963e38004804700ec13040058e9200a43d4801b01ca06a401d83ff024a25745458031065600141ac89e9009a00f455985ad0f8207e4562839b050e154420e8a7110e221cc43a887910ca2e9c5778821119605ac0b6852316aa17c40a381850b1e01b401284450b7e13b401183ef13b60344032814b007e14942c3849f10de125a01fc03f0b9e06cc0934023835200ec20e887707fe1ddc4f483030656059c7c983430f4e034410f86d70046097415d404d8f8600a2002c0310f5203940d4803b083621cc43a8879174e2bbc3e0882111962b143e1803d15660f540968ad90b5a06d4358810101921d445f2852313d2106c4398ba702da0074438830314b2256c02b81f90ff631141a389c910fa0014068821f08aa)) (q (ReplayFast.packedGroup 6 0x10d216ac0070caa10f422187470e9622fc47382110c5501663188058828f18c46c240cf828e033a0a5c14b019d04a609480ce8143028406740718c6201c2168c6311b5100c6318803085130a2406740998132033a166cf47019d0b2666580ce858b3a2c06742bb9b72033a159c2b3019d0ae655280ce85530b44067406380c6033a061c63101850a9660880ce854740bc06742a19676033a14dce21019d0a5e81380ce852b202c06742939d36033a147c4c1019d0a3681580ce851714f406742878ca6033a140c815019d09ce75d80ce84e3322c067426f9db2033a134ca4d019d09963188e8484c318c473b425f8fce033a12dcd8b019d095e6b980ce84a332fc067423d9d02033a11cc239019d08ee70380ce846b27cc06742339446033a117cd77019d08ae68d80ce844b31dc067422398f2033a110cbdb019d082e11980ce83ef08bc06741f188da033a0f7c6fb019d079637a80ce83bf1bb406741d9846a033a0eac669019d071633980ce836b19b406741b38cee033a0d7c675019d06b633580ce834f18c448341a38c621bf20d0c6310475067e32680ce832b193c06741918c96033a0c3c6f1019d061631f80ce830718c4581415f8c62185a04dc60b019d02463188472809318c434740458c6211c2008cadf019d003e33380ce800f2eec4ae8011000e003c0c1815f008a1a0c8358952808b026c0488049008a095c12a830104120834612415f977625740088007001e24443eb8bbb12ba2c9c0af4183977606144b08003030624ea0c2cbbb0f8e25720c1cbbb12ba1a24024804516f9060635c872c82f71f14630415f8e9a254a0adc3ff1221033e0678c4282a3019c08b815117da408a09ad023026a2fb20a9c3ad1ba505462bb8d1e829b1da41cc87d70f0d016628680950d161cd4381805881b3016c20a4075845a01d2067d03b029a28cc3a9800315862a64002898112aa05441cf8f250dca036407c80ce82a3053451988b100062b0c560815b140228641de8a99000a260464b8aaf1eaa39740a8858114da1d3455b867b0c461b4455f81531eee1ef411489a482a322c4560814d1466000c56180051302325c557815b140228641de87bf0ec63d5472e8c090f0a15242c085a506fe0ecc1da8a6d138a26940d8855104e505361d5814d128e2adc54c870902bd05364a38ab70422251c0a88ab715322afc0a68aaf0b5a05ec0d58bcb02b6280419483210e820c2446f80350c561a0c3428ac114da0d5c482417f86520c843a08268829b2a644a38ab7029a057a0bec3051e4a1b941ee8c7108a60f6a0b6c1a702d905ee4c08bad02f502ee04980bb1e5105ee5e8900511bd054655b89a502a2357c81941718b5a338a0b5c29b057a09e20b2c43508620f8c544415b82b640ea0afc7491581056e181816506422a640af8a33000a056c4c0415f8fae0c0c0b28321064600cc3ad815f02d6059c07e80cd04820d1a0b5c16512aa29ec4d2416595320eac519875300062b0c3df8b270549057e181832102b70c8c5d6803317a2237a0abc30d045a10ec7d2415382ce0ed40a8c32906420c1c717414d8fc62c9a0a5c0670cf209520a3c60b192504b6342845a8257167c0ca41298ce6388466541118a3604442a1412786d60da40a4814b14ad048e6758a9a8243361c3cb411f8ec60c7a08ec00b040e37da08dc6b70532131c30d410d8d860fea082c67d1451039e073844c814f0424053881d16120cd2081cb5f14623a747668a3480f301e451c40eb860e3062074c18d02c9038e5159017003e01347b240cf8ede0c140f38dd7019e034c1bc874507e21a9413c84eb160503661828321175a3a343b7837d207a12e42d0812a81af04940c7802081930ffc4bc40b187324122057c1b1071e1082053c0e50aa902960018a9f000a261a050c9f31016079c047c36f058e09da042c8271ea1020e25684b90da901ee3b4878680ef296c3c24073800627243eb89b280e300ac15c405f8246050201fc1cd2046007a01dc4650cbe18ea011c3bd2011008600d802300420014382803f0f7e1d8c1d98e811fc61e143c386c3125a16cc01d4057876e117c5f4878480971b044c74029861e353a011c01b0f1a00145e3800500ae006c01183fd00522a4c54c899d035226f41c78125164e2a5c3b1871f1cba3d5408e88230a92195416e8a65184a1194181804b0776105c4388c7311b224d431b821f0dae0d1c76f81010b7e14b2014c057000a26744de838f00361efc002805f0239008e02b801b005201cc03881a90f7e0014202812513f23de4549807700f6277407180230ab23d040d68a6480470424011407b8f7e1d6c72e85c70e0d01c63df8005137a0e3c02fc00500be29945938cef152e2a543de807080e7015c039407781a228f46794023804604a47d18121103901d6101825080e700144ce4057800a015c00d403f8f7e00fa038cbb51c9e179a02bc33713ba013402ac74f152d01363df8b2680831d8c62c40298036008600287c71535006e54e800587fe006c65383ff003600140108a1f070a00a44d5402180360ffc01089ab059a0012010c3ff0052006e002837f07fe0494010835306be0f4c00d830300820e140688763188a0fbc03b4041809a03441c18040809b0fbc0a982c4807b0c2c1bc80af010500863a480208077164c73240218ea20082012cb4f0a45) (q (ReplayFast.packedGroup 6 0x3a44de838314221da41c589dd060a0df416381e784f2079c19040e98ea641a40748081060a38641bf85aa81d30dfc2028e9713ba03a407d8d608557321c0848a9281d3101407585cd122212fc03f85b10b6a16ec0748175060624b41fc834f0d860b1c155439d873a1da43c4878d178e2a7435f8a208a0b42144bc439d8f1a2f1c54e899d062e16d42dd839d144114063b1844d0f0e3f840ae44ff8756421227bc09b042206d45ba8c671491115e1d5842b08ad13c670b892c84a70b1c051406580ca094a276c7370f321cc2275c6b90d8e24b2271c3b51339138624f846d0821057624f892c829f27741cf814f02ba0e7426444df8b3e12da0efc3030e8906060ef818089bb0eac194417b8ec605ea1cec9dd125a0e7418288a301570e740558e1883731b5c0c84001904e06e421587530002084462a8b850829129622a875c845308441ff89dc8113022411441278112049a251c08915d10f5e04483d6894302245b0404f8112013a220c2bb03b232b423742a183b20a82215d069042206e2045c439011506e622083170372315483441b9904e06e400187670eca1ce42154441904e06e400187670eca1cf439c84151cde10ae51b8d670d06323220acb7b164e27a2209c3ab1b1d0be63a489bc83732f6439e83250e720be4367862d006a209c3b187690e7a0c84607837f07561d245088a2b1ca6033c54d80791b020d7c1aa897913f203c40dc836a85f3209c3b38765002a005c00682f88823359c00a8017001a056a102c59b0b3902b605680f7082203cc07d88e907622f42056c0f7082203cc07d8005019223ec4c382050ec602b464a8cda8823259400289b2881f0bec6848b1d04b110361d587c518c610bc21882fd05d60cd416887a4878b08444664319843e2dd20d7c21107450236220875c811711b43c54089835e022c5138089078a2a2c3eb8ced164e1d745308a810a921052045c3c501122a2c0018a8f0f7e035c64d8974811329e40d7840f01121034470889714ea138426f854b0a4d022653a842b06322a1c53c84e109be103c53a854b0a4e31cc4618655078a2a2c20889d9094a128c250808d0116022426e87090aba0ed45138c7f0362394218cca79081e29d42a58655078a2a2c7aa8a8f0f620c62207c4e3081e289c21c81af094a128c250808d0116022427585490836298453a8413164e3812275ca2708721d72207c3c5151610f43ae8455081d06be0d784e3878a2a2a0d7c1af151e1efc11e41af89d61d1c25284a30942023404580891c0a06bc530841113b2084403180cf150e1aa427184eb9516000c11e87d7144d138e27084e309ba1eac3328e3c835f29d43a484eb144e2a2c0d78bd5081d13ae1e28a8b035e32ea1e2c74914e908a61c483c4806300c411e41618f7a08a2085c7bd021500f60b0803c89d31ef42f340e18a02038201fc095007d007e3ed801e89cf17942c144d78bca162a268c5e50b0d074e2f281d2899317942de44c78bca1f92260c5e50a2512ee2f28510896f17942f144b58bca1782029c60700a512ce3028052895b180c02944ab8c12014a0e6c1cd00a507460e880528383070402941c38386014a24fc5b300a512762ff8052839f073c02944998ae6014a247c57d00a5123628780528917142c02944898a12014a242c5f700a512062fa805288fb175c02944798bb2014a239c5d300a511c62ea805288db16dc02944678f9a014a22dc5b900a511662f9805288ab15fc02944518fb2014a226c7c300a5112e3f1805288871f4402944418ae2014a0e4c1c900a510f63ea805288771f2402944398fba014a21bc4d51cd5007e3e087d9003d10ae3a68a80881f103c4ba441b8af6014a20bcf5519761d6c3ea801e882b29d4209c4e309be137432c844b110d10463a88a74881f001453a440d89be138c31b40799ef22a6a00fc74b003e029403c409987a20262172c7cb07ca10ca099c2f105ca028a094c393046204cc5f6401182520042205c1f11d4510260878c44880f01847d243fd861e3c7a1fdc30704020c921fbc68519090a7e0e5829e87e70c0c5f684a707260d4c67c813c859b0c0c16643e18a4a11bc15d43dd8c1e0da2123c09b0e89014e1238c411566014c517800317ba2c9a029ca9518822acc3eb805287b70e1480842518d8a09421a5c30306950f560c3879e879b0e3c66843cb8c1e3f5a1e3c2030a2d0f16197812685831e843cf872f1fd2066c1a182c1069a0fe2094c12900c20d4a1e0c35308650efe35f8c088773109c7828314876f044c05143ad817e028a0b2c0f9175a0062003c00702c905460038150826b001c09a403f800e00fa018c00700610a160038284874b001c5fb439b800e3002151c00705450e4e0039022851b001c146428b800e0a2a1c6c00714fd0e1e00389248703001c5204379800e29da1b9c00714c50dc60038e4285eb001c17a4239800e08e21b7c007141d0db6003897085cf001c173436b800e10f21b4c00708850d9e00384b486cb001c25b4361800e11021aec00712810d6600384aa86a7001c1f0434f800e27da1a6c00713b50d0e00389d48683001c4dd4339800e26da19bc00718990cd60038c0c863f001c3f940a3800e028a18ac0071511049e1c48126861715e4759875c85f31cf40ad8bc911d101ee1cf807a85d31a2c2868ef085c72a342a142e18756) (ReplayFast.packedGroup 6 0x21c40ef8221161227e40118a9282f716d46d8402b953600ac532821101360fdc229814b036a18ac54d87b7064a05ec12a848704e105ee06f80f512f207640fb89f9122238641ab80d3133a102c0d582aa8057084406786a9013606d431587b708ea13d4524803500563fb44fc815912f20d5c63d89091126214438b4159813606d4108862b005600d406c84f7028a062c15f83ac820b008400e8a9b0f6e02a404d87530a920414231815903e2299426b866509ea08440da80cf0c562924354844501b211fc1698d5a80832f2c02041598ea611bc0a584d0820b00843a980a9020a13440a584e6820b02a410880cf013606d431584d3057600843a9801d04e20644105869904b624b400085190bb638044f685470f46114c0cb83f909fe135a020cbad10022442010ca9d164e02a200ec0a90d8a02a433f80a9020a2a7c02082e7004200744fc82c10dde08445838437069a165c4964021820a2a7c05487390eda13ac0108eb8804f189c265872c804319fc054401d820a2a7c0108a9306560b9c14880a90d8a00040208785076a05740bd82110f8e19fc72981590c5e10dc160873f09921bcc2c9859707f2065c00e802709ad05ee24f847103d900861958291015200844bc81598d8a084433f83cb119a18bc038891080430cac1738a2b020a2a7c7a4815900410576362826482b30cac1738f49145602a43a986c5000203a43c282651422008c5848871042219fc0c483a3086e1eec0ae410585ce1e3405483171456000c1be838b02f619f41938a1102b204141da899d0452394c1d1862f086e3194270892d090612442818d2715250c9e1be80a904cb00041cf878482f728ac001829114ca197c054837d07161ebc3c682110cfe18bc1d1862904ca1d04265845d006a3e6c193897918f6243443d817a87170d541af89f912f2084433f834b119a0144488437d8d8a02a20a5c09b04220fdc0a588cd03ee24421b9c47307a90b9e0548ceb08ad0a4603180a884eb13fc51541fb824a03d43dd83d883db11b427841e1893e11b449640a9815209d20c4c3b5073e267466e8a1082f70ed41cf899d1b6628420b5c46d0f0502a6054875306f902a60c48a2b075602a450880b102d502a60bd8189145613fc1d58a21153a2a6c54b81fb015105ee0c48a2b0756288454e81e1153e0b9c768817b06e6127421a40a9847a195c02b89bd0d6602a4169842f077607b412e84f507161d6a0f6c0a905a610bc1dd8057137a0b7c0f0899d047a195c3598949148602342008a9313f207b4468861b073a29942278cd5011221ac47141ed92f22c2446c8ce919aa07b453242638dbe38ec43f425d8f6229145a3887e815308f436f8057137a07844ce83890cae1acc4a48a4301521c4447988ff11ea2d1442788d305220a6408d826304ba01b421540a9847a1b7c32b8057137a1acc05488d711c623fc30d8eb10e1e11dc3d88a65073b1a3420d8760815308f436f8057137a07844ce83890d662524521886b109e0a4414c826304ba1314054806f073a2d14215c42b0f6235c46e0442b9292290c046837915260eec2e58796873b1b7c32b86b311e61c3c3d8808906eb0eec1bc41fb831228ac1d58a21153a07844ce8a9b152e08f432b8057137a1acc4a48a4303ea07ec190873d0eba1d6c63087851fc21a3436a8a6509721a64264808d06f2127422c8a9307760b843cf846505a62a7c75886df11c6236443588f3011213e4388418994422a740018a9f073a2a5c5108189153a000c54f8a9b00ae26f43ae854908aa2e0c3de8a6509d213d447f88fd10f6232c4138375023e1e147f085a50daa17a434c8e7c86eb015c4de8a1107062a7c16e84e30f7a06c420e8ea5104e2b820c4c39f00062a7c54e80d70a0902c602b8769016205f4630416b860a10bc2188315122606243b8837518d62f440b5440186a607440034379885e10c40e1831485cf2a7c02b82e686830fa418a431f8706403a173c82702f6318c7f082538daa12e42644185838607441738341085d015e0c2831f153e000c51582ef030a0c7c54f800314560e9c02b842f086a082412940db874e036c1bc431f80ae09f61d98b5a84a70abc15380b5031a094a0c2c3b300ae1e143a9842b1441015e3688a970e8e11a436986c3125a0ecc3b387870b2a127c2c986cb1536391c54e80570f621ef454f8a2b0f461e7c17a8261068214540c280b504fa398c10a83091221015e18f89790da61b0c49683b30ece1e1c24f85930d96145402b891106123a6202bc51500ae26740d58a9d07661e1c2d28a9b1c8e284410a8d8f065227e4016875d08022a7c3d1827d01ae28aa13ec2f507ce0d3c13e44018a920f4476d85c5152615d45328ce10802230a18fc3b3063d11a63688a970e8e1d6c54e431f8a2a0c7a229c74106120c1c1fb891088032d1443f823c873b035c4bc438b8d1a29921becceb0f8e28ac0018a9e863f372448880f11a1d09e60e181d1014509d65d18a9683cf209c279415980061d4c22480e9885637ba017c1591f7e1dcc01780e9063e11a2074c37f01d226f41c589dd06fa02540f389dd06fa09d470c8f24805f03a44de838314220e2c4ee83050ed20dfc01780b5063d00be1bf80e9137a0e0c508876907162774182837d058e10140b3827904ea114c70c8785064e00bc62780931bb60e74200427986fe))))) (q (q (q (ReplayFast.packedGroup 6 0xd941b3835911660ba424b8ded074a122c45f85531c8108861058231072600b40a18067045614940088413044108ae016820b04620e4c0df822b028601840588d1c8457045c68e413f87260a7c1db813e84431f6c21c874b0e51082e1dc824f008701841a981bf067100b6016806700860ee41274043841600b42c08067026a08b4110810f022623e418a8042844308b409e8049a09641a2016c20b026a1524008843904420d4c1f28427084a01841278259045a0cfc3ab8fef094e2b244d48a9d0b5a139c53880450f521f6c562804909ea1b7c0168b6b11f216fc7d34221841606fc0088c910442087c1128101022604dc18a82590eae29c42a4831504b21d5c554846509260c5412c87571552119432a863a844b06fc1a2422187720d2409b824e805b00d4016894b0976133c2668a0a84171d4c209906883e32a9c0f88aaa83f70eac42641f19ab22a8a0ebc593096906fe3a081d7037e093c12c8129067a0cec219842d028604f40f681f10efa18b20f8c757060630b4181884c83db00d41b841bf862a06fc0eb8113027a0e3412283030e8207b401a862b184907b61c68245061a0c3c181874106e2239c315874f117d075e187830d00b60c0c0eb401183b20a8c00882b9049e089402d806104720c0c4268cb080230a8c0088061049a0a6c11c4011854600440ec81f1012a07b418182c9015208041078c7d07ca0d941b486ff050d07c611c830303db0a340d9906883c3078456241eb849e04a403083c083c31d1c3a58ab9013e279a0e0c1cd0382028a029c1cd0916014a0efc48b0955046610f86550dae18cc08c41a9860a0e54661419f85d60e4a0c4c21307ed05ee3a4817b07a21d1c3a580d113ba1b941088a9682f705ec1aa835106ae1d240c489dc832b1f6c22b418b873e0eac504418984ea25e20bdc7ad02f6240c5bc892116a20cc42e2891f112e154c3aa85270c6a118c10f86550e92288404d819482f71eb473641598872001c20081c3062a10ba0a5c3091a41051e5d68dc91aca22f208cc09b033d03be3a1830905c5007e00f84c68177019c53940b186a634a41c0403f953e00fc4c3800514721d3405887490fae2b22058cabd164e330203cc8ef03a500fe67e803f153d01c6108800b00b603641a5825505da068201fc0b1007e0f1410880bb00f20f2c038834b117902ee12c80d900ce385445e407184221b141e5862f00e222f201fc3c50422026c0da8a9f09ee076405d8a4901b2094401f40bb813607dc1fb88bc81631a0c6604079878a084454f803f069622f470a8067183900fe01f8b53198100fe503875f075628e456383b313960b741da89ab03fa287c1e2807914e62dd415f8301007e02ec2c08cc080f30ef40b08079198102a6078810f07e5028608780ef20c60464051407988aa2d2202bc30d061e22f2011c28b021e0a92010cbd9003b00840158a2b028e25e41af80a90002007402b80791536008c32d89bd04221b94508838303f602844ce80b11bfe1aa470787830d0a263c0f041478042007454d802b14561ee402b80790046196c054804106fe0ed41cf899d1422051c4fc835507b60ef46c0887110ea2a7c5848b3d06620ccc3aa821f020215245ba8a65008a155c6648a9308e215120a3c211119a01041cf83031fda0d2c488822d16ea354404e8105895e117428b409d999e09ec1278095013a0b1c0978d2a8163007402b802b00f228ac54d80231422360454f80210f72196c4de81fb1bfe06a42ad8421152621dc23888931b061e7a015c0a9075600046308fe10f0a1afc49685990b26008400e8a9b03c21edc35480230cb600ac7c9842f14220b4c0a387a5153e027c6dd83d113f100ae054800118c20eac3c286bf03c23f84496817b0082007401180b1005610d40c681d3012a098404f840280570eac1dd8021003a2a6c054800118c21e1435f81e10f6e1aa4011865b05a60d046dd8a9e804702a4011802b0143059c0008c051b6100ae0118021003a2a6c0548057137a26740158a650cca028454f810512f215b40ac8dff14560eac0a58c62820b00ac082846f01422a7c010801d153600ac5328665133a008c0548057000205640c48a110a020eac51580790f72078460486a90d9e24b4239879f0dae1c3c47f887b07b60aec4fc418980021afc11a829505261e140f5808e82b302a41cf826502971afc2804105815200ac0118499013608440da8159149102860548001003a2a6c01087ab00562674011809b00ae26f410881b50552033c52482890d7e00d44968fed09ba127c4fc8a2b00f21e1c1aa83c9071e0e7c20c8a1101330264438402b933a008c054809b0042007402b89bd035a0284108814b08a6033c4bc802b153e000473786bf145601e4270835f071e06a43c38421073e21c45088b4507861e4436b82a104be27e41888a92805702a410880cf013606b431584d3029625e41fb8453133a008c010801d00ae08ac0158a930ab60844067809b153626f40008e6f0d7e1d145158501125a06a41cf851d079a09ec16a81f71aa102860118021003a2a6c05480570f561ee454f8a2b01420eac28040a180021afc3c280a1047500ae0f88e01046624b2011c1050042007454d80a900ae26f4015866514ca0844229832106fe0c940a5897901360fdc0008e6f0dca0ed45158a1101fa0d7c5da80d3019a) (ReplayFast.packedGroup 6 0x13a2021c07500b2004451b8a9d008602c405a4043979e2aec04b8cb1002228dc0018ac9045a055c0218d510d0a333c257869d08ba37e2058c8cd11f1025e6588011146e000c5648409012e05ba050c30320d101d603a80a1016102d63a88038814302d40038525002228dc0018ac901420c3c7d281cd00c2139c70d9068816b02d41049068816b004451b800315920c3c7d2806105e209643428bea814301d40088a3700062b24058830f021e3e9403080a1027901d60088a3700062b24186840700e902c647c80b120961942058c011146e02a6603803880eb004c186822d183e3e9202bc6cf0d7e0052021c30d040614dc7d2403993ba30844ee906901aa01344f5400b85d20a14286836f0085001e0058117007215dc003804503b20a2c7228c24800f002c01c8579000e01d41878cad0462015c050c0f120d101d60058117007215e45d0807512221d2447c4075801600e42bc8059805a41a201cc00b022e2e8401c8059194a04441b04059801600e408b8ba1087e016403a86130272386c63e81d9008a2f048344039801601d402c86130272001c1a780f90066096401c80a11a8500e60038059001601d430980f9031a00e40548ca50a3212dc18590688153001c02c834f001601d430981390066096407c80a19dee41a203ac0070016045c19d854d03750166003800b022e050c6a5806700c206ec63e823103b202840514039800e002c08b8499007206ec63e823103b201d44bb80a300b202860cd80451a8501d603081cd028500e60058499000e045c6a5854d039a0cec4bb40078016045c6488743000e12640dd85411a9611f40e68d2a800f002c1e78b8f0016045c14b8349046232443a08029079e001c5d080a1000601d42bc8577037e27a447c8abb153a2b24022805b09fa084c5fa89a90bbe176c07681b10b5a34ac01c813d03da3c5c31640398426016c2a4813b066a02d412c80390cfe11140988ac480eb32443a081bb00ea06246768aba8143002c1e78bd880eb045c64882970e8601146524007800e038c5cc40578c26126408b851b014203747d381930b3e137c62281628093095412782ff056a1c84395834d0e7a1e82005c00b1f1500de22a843b0eb9002e01b800a808718942764037973a3ab2005c05700860124009830d045a080c01b8b0d1e96354407f827b095e002c22e83c68093012447283c520f1015e021840907de09244728049805a41e2021caab000e28b41ff8a92806f016c03088e5061a3e92016c0f90ca100ae186822d0406354403a82bd06de0bcc089834907da0e8c13d40198e961d2427f89dc800f00443a48007002200647738bd8803300440548bd88023006402b801114ca015c00880190e9a31545354011800e004403381510d1a2e742c08091006d006600c811717da00b45d083930286012409e4019800e00ac08780b10056041c09b813502260c540878475000e004422a82e5033e010c10982030032040447240438056044c0838135026e067c008831505ca11540218f8a833f0c543f0839b067e10ca083c107025f1f5c3ae404382521d340214129957a23dc55c41078056043c00380b1a06e309a015cbed072600b40a1802b00af2a74003874d15760844834402b805a00ac22a402d800e08fc0308353069100ae5f68393027a33ac0038bed072600b4008802b1526010e83d8a9e805b1f2c172824b0eb500ae0038033174200ac02b803f068e27ac1208416805700440038405005623dc05d875104221052015c007006623940549076800f004401680b1020e04bc10f822d0252010c0a1813d01be001c0cf802b037e072c8218aa91526267c22a8b2703e22a8c4ac88da839704a40838043028600ac09e812f045a01262bc8048837f2ddc58b8a70805700b43a487530055067e02182fd04b204fe33f868917a5049e1978126800f010c01681070252050c0038455027e00ae0159068827f010c083812f025204f40a1800708aa08b43a4804881773e4454d405980ce123c0a14007802200b40838007016202ec09f8b9100b210cc17e81e080b30d4c211805903c104fe05d8525025200b40838007027e067c1a9842300c2050c12c84e70d123e44091419f8252089209fc129020e00b40df8b2709ce050c0308353067104a60978231005a04a2097c02d020e001c0f5831508463c12094c113067e31b405140bb816200b40df801101762c9c5c88cfd11ee299446e8a6a82033abc45e40bb820e00b4080843306a604a405d4101820204a63a484ff20d104060838315022600b400384230692090c78185250202139a083c19f025104060338135170610cc18a811317ae04f48258106817700440588ac911ee29c4033802d037e04940e582fb18da103c127833f0d0a050c55d88dd170502c601681bf1f4a0f94636403b9a0227aa016c02d08261f5c613402d802206fc016820b04620e4c0588091025e00ec05d8aaa8163045c81280b081773acc68e403b80762bcc016820b046206fc1c9812f007602ec0898315067e10b4008852501220e940fd40bb9c1a02ec0a1403b825e0044016820b046204fc116821f037e00ec0808e0d0c8a334a097c0110416087c1158221020204bc01dc4650aae124c01d412f841608c41108113014600b409f812f021e0404115822d043e004411980f917b108ce292809106d6)) (q (ReplayFast.packedGroup 6 0xbd402141cb85ee010a0dfccdf008506ee13f8d1280fb01f402141b98d86010a03fc07f008506b6136804283470bbc021419f84fe0c020cdc27f04ed066613f827a83270ab4021418f854e010a0c1c2af008505de368804282cb07fc021415f842a010a0aec209008505361d08042828b0ec40214143874e010a0a0c4db0085048e16781a281772a6c3718123146a1d4c0018f85164e02ea091c1230282260c3a889e70756126c5d68165028505060918753024a05040a28b27157105163a681228287130c26e4141958a260c0028e9c8227044c021411d84d6010a086c143019a0512076c3b304fa1e1c24f810c8197183422888270dde1a9c0ae81e7023a09dc04782bd0f4a12047e74097803a277203cc39f060a01ec7f087851a6223b4800406f8e921d545ec87a9003901b61838fc6806325e401887d7172d00c658780298052032c1d58fe118c20624097875b00de01b401881d501da09848064031825e00a43ad806f0062260a036c7ff012e25cc014812f0eb601bc1d5818900f20c740364097805204bc3ad806f13061a04018c03112fd01e60148969130e25ac1e8818913061d6c32a80cb07561e1435484f504ba08f2037c0cb07561e1463081891f56203439286870e32050421784351eb206340be901f00f100c630c802912d2032c1d587850d52062438287ff00de00c44c3896b07a2025a0a0cc611fc21322036cb9300da11ac0a682150da60a741ae84c880df036c03740cb92f2000466d40978f6208f43ad865704c61a3427a897280d30ecc021402995ba261465a8183130e1d8c3df823d00520fd4034879f05a2025c3c240698306261c01483bb03122b744c28cb50f7e08f40658983164e25fc2df8189130e063c3df823d033225b43de8e5d0a921d8c4bc874f12ce07e40af8177147a258c0d8806881971d8c1f783eb0196064a04bc18915ba261465a89830306261c0c787bf047a2c9c4bf819912da1ef47aa868d12e60dfc3a7896703f2057c0218097028100a656e89850306261c3df8b2712fe00a45d2419987ca10345d2418395ba2614064896d18aa3b8a0a9c1530085057e1da85dd1bb500f63b1839f07de00f2014c30305920d14586876303121e8427d87a3076a06640c986ef0052369425a83251fda060c10240298ec61e840c48303161a0b2427d83b5068a1e8c0cc81930dde028c12485db005214ec806885d0e8a1b24582815e83271d8c3d081a305a212bc25c84c90f0506264bc804d172d01d62268439130e03244b6404d92f2336c03a896d019201344c34075887a2ec44bf807507562dca03ac0750182127c0c440278d8e009a0c4c46d201905de2d285ad1b62258a0b7c2170085058e10d81ad1909054628a804282830b745da80af12c504e6074884c826f2eb45e5817702ca0ca209ac49f08da297a098c4a90085005e00b800d002a10fa093c3ab17962eb4825904d06510486002897e8237171436f837b1652246c06c411380022e7a05ec20d0085025639a8fd3098217e404a80bd18520682083c0e312d903fe611875301fe27ac00189d1020e31d44f341079846041c07f89eb0ea6000c4e8811188962c9a083c75301fe27ac001811312ce041c23a8b7b19360442089c0ff13d61ec408384f50ea6000c4e8811313162dec1d7823d070e19741dd82630d521e145d58afe822f11040ec82808227277407f89eb020e1ec427a8753000621b420a89e282233c6411e410793ae355c4f1868101fe27ac3a9800316f61d6a07fc7bf164e308a076c4af097203041df83af099103761f8837681b31ec471b40d58e9a2672063c5c30f1d0316000845b192903063b28c5c81631f5c11e40a98ed2000450b404385f2010a049c3570356241200dc0670035024618c8330810f1aa4310861f03721c3203ac0010f0d01ce0008246809306d40ec83fd058609bc29b40438086012459389c880df047c7f18253065901b60a6846b09aa094a024c9c900e63dea021cb37138500e6037806d024d00ae21c82e080371a1412c400b801641a2009c4650dbe0482005ca9d0626104c00589850023006c51b400b80262b1400581d9038a0042005c07500262b1400385250122002c5f54011802228dc0018ac916323e941a68cb10692099c089836e801719fc02482310016010c0e0802b0e820c3c658833d2036016c818813c8057012411881c10cfe00ac0088a3700062b247d2803900c20bfc246833f01b213b40628fef0d8e021a005c049046219fc0088a3700062b240548fa50072024c00540a98e82062465840498cfe00ac0088a3700062b241fe901b11f2016c02440438cfe004451b80031592001c29280431f4a00e403082ff067e139c0a180c10d8a13b2021c0070a4a1d041878cb1067a406c02d84e70c5600d40a040398cfe004451b800315923e941a2806105fe043c80d82588027004451b80031592010c00984090161004e0218011146e004c181830f0071004e03a8011146e034402180031592001c7d2806101aa043c1fe834503b20eec0098abb042202a2009c013021e3fbc4d483fd043e031c00489c9070607d416e895b14b218643598657043a412c70d813d0a9206740e687bd083a21c4439887911b2078c42588d311963d1414c811b0b821b6403784a281ab004451b8043016340dc01cd01b17e600e204bc8771126) (ReplayFast.packedGroup 6 0x3efc0178e9280c30c141cf85a7062e1afc6da80ab029e01b44884047810205340f58131044e0694488403d8042012403a8a9d003e00ec01e8a1101da011c4bc80f5036e018c1c1806080971d8c09881f1009624b2031c07503da41a2030c7c10176196c668405980ea41a2023c075014201d401e801f0076015402c804712220f1483440479f4a01845868047045a080c60e8d510d0a04140cc405980ea016201ec075153a007c01d803d20cd0126031809713ba012402a8211019e114c506406380ea27c2024c04900c6008603a8a9d003e00ec22680208093015404d8075153a10141ad835506be277404b89f912f206d4181804904e5018e03a8a9d14ca159c3dd8055036a018c05d84f50cca1d54484822f05ba02f41028087019d018e03a8a9d00aa018c5ec4075803e01545e38b2680ab288454e801f00761efc02a809680a3047406e404782ca0c3411681571e9604ca021c259049e01dc0d9401f80061d2c3a9801f14222f4c0fe89dc803f000c00f8383070a013420283631d2e27741bf875301da05745e9878d000203140988227098e010c208401f80061d4c20280ed07861ebc3c68047098e007c4ee8051024a0d7c6f9856b10e221d45848b45167a371c3c887550b7e2f4c32a811900021b141148fd700c60f2c0d783310e82197c4fc87f71fda04b422383211c3203f4208877f1aa501460018753080a03b43c68047003e277426380c9089208a47eb83c507961d042d48910808f026422480030ea60d8c0768075008e0d6c1aa89dd045227e41e2834b210a07b41818fed02b61df43078df900a208b40f98685013a12bc22e404780061d4c076807516720f0c3d78047124221ec20c82dd17b201a484240478892011c001409980061d4c5e9800306be1d4c0768b3907861ebc04c892110f636cc298804d05ba031204cc00306be011e00a8753080a03b459c83c30f5e1e446e286d703f206d404d82a105ba011c04c84188227119c01d410d88e200ea080d00502020ca41008bad117d040680280f117a222fa044c03902da0222074c76f035a078c0a08193016e0d0a065c06903b60824713408b872a23b200ac08b002a1d9c228849f18c232d4074810d1859022e065803b196a036c2288100802b114465a80ed002a032c01d8cb50e92036a00ac451196a005435d876515ce41a200accb5002a3c5452f8cb508a211b40748abb01160eac015c74f007d00560898451023e0eac3c2878b01161cf422d800d002a0bf40158323039e03f208fc451196a047c2368138823f1d2c6b441138e0a1d1c6b740cb88a232d407680cb196a044c24f846d0e92297a089c76308a232d46f7874d1789032e3b18451196a1aec3c280ed18121e340868751007e032c5f5410d88a232d4080c74901db008454e403f81fe27a201bc037007d011e4f789f9008e280a06dc003146d035e16f84a0815b0dcc01d403f815a1d3401f40ad815a115465a82d90af216043eb80d714d62a8c094823c81af02b462a82d881ab01840868f2c815b04bc056403f80761d4c0018cb501763dd464d823d17862a4c53288f708aa00fa056c03b0ea6000c071403f812e2dc402a403b807e00ea052c1c900990236225808c810f11144848893121622346ba8086809b01344ce406b8ef61a1421b812d09920db4698404d809a01aa03bc2cb0341013602680d51345013662a86830ea626440018f551355010e33f83a28053035c00e874d015a029406b802901ae0294026875d00ee0c6c184814303fe010c07c8c9b172204ec45f88e504d207340e58101026d013605680a5028607fc03b804d037e057c4bf80f1117d02b606b8f4f01ae02b43a6801c815b035c58080d7003a036c535804300ee02940a181ff1ed216b455c81ab015a1ec467088c3168a1d6c0d9887f0776078206dc0d7164d02b605280db007d029605280d7003a01a40898f64814b029406b8184814b1d4c00180d7003a01dc05680a500d2051c03b80f101f2010c03481511fc6047c1b384c8814b1c143a980d7003a0014052820b00d23f8c3b1811f037240342c985970f3e0b3c77540d781ae1f5c08387bf0419035e076874d01ad03b60ea814501ae03b400287d7146103b60af80ed00d20c82076c077006a057c3a081770c59035e06b84051ee9035e09287531456035c07641d5861207520f3c7d714490516092807701fa05140ff8e190fae02b2075c0eb175a082445f412182422a5a0c2cb01017501de03484ee809b050c190404380d2061403b843b0eba007422a804302de1d34090404380ee10ec3ae8455003a0614190873d009a00140214121824228c20c2c0770876050c0c281cc80ef10f43ae843d083601dc10a81e680ef10f41098077147108560a1815d06f2068c21a82791a0e3f12109c7530eba1154052407780d224a42708765037201da106c753000600fa076c0a51455010e0768042810709fc04140c5818a010a04ec27f013906160c28042841709f4021414f84fe053a06dc0db0085051e0a380428413372402141338266010a102c28f008507fe6b2804282fb09fc0be408f84fe023a075c0eb0085012e025804283f70a0c02141f98566010a0f8c45f0085076e0ed804283db07e402141eb8432010a0d2c1a500850206040804283cf125402141e39a9a010a0f0cb870085075674c8042839b))) (q (q (ReplayFast.packedGroup 6 0x41c1848baf0052034c06688270ece32ec0978f4f01da3bdc2a38f588087363c0214013803e28c43eb823d009a25fc01e8039002632d455c801d0052209c65d8f4f0dbe19546bc8a6a80531f5c1d58029196a31843c28fe1010604c2026c01f14620eac080403d803e28c41d5803d06120c1c7b48f8f117d00f600f8a3107562ebc19080f3020d00e600f8a31011a2a8c3eb83ab003a00dc4bf802f002632d455c8039077600f411e839d02b229ac4ff8c891652246c026887f010901363eb8cb5157211b4800887f0eca11ec034403d803e28c401c83bb0fae0eac0178013196a2ae439e8cbb025e31843c28fe10caa12743549001086a1a6416980691b7606ca01cc3ab0fae0de2009c01f14621f5c1d5804d005e01943c3807b0f161cf43b28baf2002133c26c803906ea004a01cc0a501e612cc095812c8027013400f8a3107561f5c0328787025e106c535802f0eca400425e873d064207d45d780df0f161aa465d80a9104e0234551801d006e25fc2a78cb5157200a45278951071208f40ac824b002627fc21a85c9021232240ce8279115622d459482b1106221244358591007200f2032c01f146204bc00f8a31009a00bc23690010eca0eac3eb8785006e25fc00e812901ca16940468aa30052293c4a8841b093a29ac2188435077601d450b8389062a0f8c11e89ff191222d4456886b106e2bbc032808880d31f5c01d8459025d013600f8a310fae0eac65a8ab900521ec4413812f18c21e147f08083200204c4045869b0d3200ec0738073017a04740eb8435029614bc05b812b0e8a01341838f68803f10145fc8abb196a2ae400f87a90f7a1294090401f820603c44ff806917f22aec65a8ab905ba000c075838f006e209c043801f0eba1604535810b07760ef403c80d081e32fe455d8cb51572000c07580f110f2232c08180370362021c00f875d0b5a39e42c08a6a81e310140908bf9157601a465a8ab905ba03ac1c78037036210741dd8b41021e0c0c7cd8249117d03ae20280fb01d603c2083c20f040222fa078c119064503ae1838309117e101407d820f02320ca2034c40500d203ac09080f901e207fc45f40eb81d6040e053897e81d701a407540fb81ee0482071c49901ae045206cc10d01d102d618383050e7a066c0dd82c701cd02b60c880a108dd029e002801e8143043401d408b860a02840454073817a02d405140178226012c056801680db1d24028404b8e72020403b8017802e064201fc03f07560772019c047016500960288391004a3d94019823d04221df40674033804a01b40258d8f17a200cc47480cd0599012e0368025009600cc18d874d1462081c47480d300e5012e083804b13de01b401280e3036608f41628bd1064203ec18480fd1d86148410f8a3101b2289412b841b014e28b206cc7a902060adc52d406d80da0ca2012c02501b235b47a740fb81f603cc47440d9820e048c2b081030dbe1ec408d8137145a171408c85ad035617b45b480d8826f33b4012411b82360c0c0918025020607a46768e108237048c0818107004a27bc08d8ced1459048e0128a5b073902ce01d812301d100967b280251ada2c9a036c32306123cfa012cf65020e009402589ef144a038c0818683164e084405987a902fe087c52d84f51bba062c0368ea11fbd00960838a250ac6040c3a68a310d062c9c1088fed03d21ea406f8a5b09ea1df46ee862f0b5a01b422280248267059c0e9413182ce132207ec16701f901360ba804c825b05e4026412988b6013208fc1bd009901f603e804c80ff01fc02640fb81f6013208ec1c7009904661da804c822f0ebc026410587520132079c0f3009903de07b804c81db1e3425b403b8f3e00ea074c7a30075039e3d0803a81bb1e9401d40d788f200ea065c443007503260f2803a818b1be401d40bd87d200ea05ac3e7007502be2ed803a815707bc01d40a187be00ea04ec6f3007502660c3803a812f1f3c01d40918f8a00ea043c7bf007502063b6803a80ef1dac01d4039871200e203ac39902f901c6003811680df19fc038406d8ac205c2035c09b02c5006e108801a80a7123c029400f801e0602032c56301cd01263b28048805f127c01740638002054a030ccb50329016600f8f7480970f4c02540558052032a028c01f1455012e4f782d706ae28da024c6bf1cbd001e1f0800680430c5c010404788e600ea020c44d007500f60b482990292035a017c4390ece3182010c0b5003f01d4834802100aa00f44fc8075153a1eec024802f142201048428979036e03d410880ed06aa186400f803b0ec61f0405d865b00de0c7c486890b096221ec46585a51df233840268a650d0a012a020c03d13f201d454e8021009200bc50883bd01da0d5402a801f00760dfc3e083b500d202ec02682dd202a196c5ff8cc910e225e45328b09012100be02c8055003a007c01d8075153a00f44fc835500421eec024839f0f8202ec32d802f10ea2cf43aa804101e900be03a8a9d003e00ec02c801d0f8202ec1cf830500aa1dbc01e89f906aa0084024802f008e05bc028817703f603a402681a10b4a06c44828a6500d601d454e803d13f20d5401087bb00aa007c01d83bb0686107c169868500c900be03a8a9d003e00ec02c801d0f8202ec1cf83050ede00f44fc835500421eec02a82dd015e01341138061125a) (ReplayFast.packedGroup 6 0xea009c011000e01140248039008600d401d4011802e002c00880170046001c01082dd0f7a1c14026803103620e3c502804f01a20ef400c841d14e221cc0248039007a00ac019801b15de017415f808500fa1df401f8013005200141838083017e015408084450a92037c00f404f8196001a010c007002e0084562404d800e014c0698007009a014c00380450072010c08080350e8202f2026c007002e0552011c007002e0142003c00720d1001600b8003009a297c05780048043012402781070151003e011800e800f001c010405980ca003a02bc0e3001d015606a800e801300240074037806e003a029c0f7001d0016059800480a30154007401b8036003a027c00f00de0012025c053001d0126076800e808b2f0c007402d805a003a01fc1a1000900660b08018807b422c0074035800a030c00740338112003a018c5ad003100be02d800e8053001c0cf4025800e0fe200fc5230031007602280048033001c028400f8022005c0538003001e261200bc00700d9004600380251731000e0038051000e1d2400140078052027c003400d800a12e40194007801a001c0488029014a00040308ae718c20044374400d8032001c014800d000202441d5806118c203047f080111b3d0036003800d00520eac00f400d805200c400b800d000e00a4000809118c216940498072801b00345794017800a001c014800d0176025c01c80ff016e0bf404a809d0026068403c808307f601fc4874007800e005c0928029062e039c01f40178032001e00b800701ce2812003c0170052001c082806a800f001400b8029003a040c0688039007a1ec4003891d11263afc35480010936022c26e8ae70e820c243eb8059006a23e200ec00d080a00740528a70802f08dc002803d0cb61eac014800d002e062470783570eaa240c5a28007000210e40178ae70206028a00bc03d0ea605ec024804b000a196c3d586df005200c41ab8c7b1206242458488d9168a224c61a8173002d012e3a9803d02f6012400280630b4a03ec014814302ba00340d1805f012600c2024c005005200340228a670116135c077403d8052018405d403b820e02f2014c0e720d1008e08684990a7e1cec06c4017800a1b7c06384f51d7e1c5435a86ad05be013c753400d9eae003483483ab01e61d248424011800a12e403a400d8002004400b8439004e41a41d5802f15ce030402b800d01fa0232008d0690022027c1d5802b0116023405a8e2680230014834806107560004008809118c23f84060807700ea04c2008d069013e00c407a83ab00220d5c015808b011a02d42304011800a018405d865b0f5a1d544818b450e9227e400381031421001e7b98005800a1d4c0038003001f021c0524007816200160029069000e0c0c0ec807101a603746d34007800e019c01140058022042c54e80db0082043c035804b146e00144c28029001e1ba4067400f8082009c000800f093e011c074803b15d602ac27281c1096500a600880db0082009c000810b091e00f401486e914be1e1407080c90102012404780f880d710e4000802f0dd22b9a014c0410002127c02384ad005200ea025c0f1060a01ec24f8108804f000403e816a802f10e40008129022e1e1a007c09b013207140898027091203340078016804f01ac04d80990226009c025406b8136026408980ac8023039483480010216281454e809b01f202a406b80cf00222b1451b86e9073e001416e8e1d01a226141de80eb02c207dc538806b11f103968348119002341a418b810b01ae00440ee40db8216039406d410f984e042e03680e5a0d2035e1d580e50116126c0468039061202d41b580d6819f00e40674109800201f404282da81ff04fc05d4021804a008407f40139da6004a083c3dd002501260248012800f001c00941058222004a081c1a900250406589801281f705dc00940f983f2004a079c1270025018e031801280e301c4009406b80d6004a02bc0570025006e00d80128183030400940018002004a013c02700250186030801280df01bc00940f184ca004a007c00f002503b61e280128047008c00940eb89ee004a073cc55002503960da8012819f033c009409b8136004a070c23b00250376111801281af0aa400940d39fda004a04fc09f00250336070801280bb017400940cb83fa004a061c0c3002502f652480128173145c00940b7872e004a05ac521002502a67eb8012814b2c9c00940a3969a004a046cb7f0025022e737801281132dd400940858d7e004a041c62b00250206101801280ff1b1c009407d8d9e004a03cc62900250166316801280871a0c00940398422004a015c6850025000e0018038803b079c538401380261d1c0158bd30086016400e404f809e0f5a026c081009901de048807280eb164c0594073820a01d417d831500e6047c2184075820a10bc21a811d00e501a63a080b50d4d01960cb818d0279017e0c1818f00fa01fc0d38ffe803f032c00f8073104e032c218805f01ba12143c3405f886210bc0e18336809b01dc52f402b8056004a004c00901f2017a01ec041104e03a407380d70079010e3a68012807b123c05580c90382028c09a81de8073009451b402981560702009c0130852278a009c01317a5007e0e88e728027007c51883ab0fae00e401e804d00260b4c2178435031a04cc24d80b90086)) (q (ReplayFast.packedGroup 2 0x243c22e8101005e0024034845901d2031402c8024800b00440098003002a1c140278019003a010401380010142015c0078005018a009200cc0070046004c00b800300220104024802b0066006c02e82bf00521ba4023804a802b00440098017002a2b12009c0370023001c009802d0022011402480390086) (q (ReplayFast.packedGroup 1 0x2a000c013002e000c00880150e0a00040208005001a1ba2002c013002e008c00380110006001400a8705009e00640208027000200e43c181350172) (ReplayFast.packedGroup 0 0x80170026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h84 h92 h106 h123 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),Z4045,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1604,Z2482⟩,⟨⟨Z293,Z3635,Z293,Z293⟩,⟨Z1079,Z4120,Z1079,Z1079⟩,Z1844,Z2687⟩,⟨⟨Z493,Z3854,Z493,Z493⟩,Z1232,Z2049,Z2857⟩,⟨⟨(R u7 Z710 7),Z3955,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1501,Z2269,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,Z4065,Z930,Z930⟩,Z1632,Z2579⟩,⟨⟨(R u71 Z332 71),Z3707,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1117,Z4140,Z1117,Z1117⟩,(R u37 Z1873 37),(R u101 Z2740 101)⟩,⟨⟨Z541,Z3886,Z541,Z541⟩,(R (R Z1336 u92 92) u122 122),(R u58 Z2136 58),Z2892⟩,⟨⟨Z761,Z3973,Z761,Z761⟩,Z1534,(R u101 Z2320 101),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3503,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),Z4084,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u101 (R u65 Z1703 65) 101),Z2624⟩,⟨⟨(R u71 Z369 71),Z3757,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z4159,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u37 Z1907 37),Z2786⟩,⟨⟨(R Z596 u92 92),Z3914,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1388 u92 92),(R Z2219 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z791,Z4010,Z791,Z791⟩,Z1556,Z2383,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3579,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1028,Z4103,Z1028,Z1028⟩,(R Z1763 u106 106),Z2658⟩,⟨⟨Z444,Z3791,Z444,Z444⟩,Z1202,(R u37 (R u7 Z1973 7) 37),Z2813⟩,⟨⟨(R Z647 u69 69),Z3938,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1418 u20 20),Z2236,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u1 Z823 1),Z4027,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1584,Z2430,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z4050,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1608,Z2487⟩,⟨⟨(R u7 Z306 7),Z3654,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1091,Z4125,Z1091,Z1091⟩,Z1849,(R u84 Z2691 84)⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,(R u121 Z1271 121),Z2054,Z2869⟩,⟨⟨(R u71 Z733 71),Z3961,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1508,(R Z2273 u106 106),(R u126 (R Z3209 u122 122) 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z4069,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1647,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z338 7),Z3715,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1125,Z4144,Z1125,Z1125⟩,(R u101 Z1889 101),Z2753⟩,⟨⟨Z569,Z3898,Z569,Z569⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2193 u41 41) u59 59),Z2900⟩,⟨⟨Z770,Z3977,Z770,Z770⟩,Z1538,Z2333,Z3264⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3527,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),Z4088,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1724,Z2633⟩,⟨⟨(R u1 Z398 1),Z3761,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z4166,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z1931,(R u126 Z2793 126)⟩,⟨⟨Z602,(R Z3921 u106 106),Z602,Z602⟩,(R (R Z1392 u92 92) u123 123),Z2223,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z800,Z4014,Z800,Z800⟩,Z1560,Z2394,Z3296⟩⟩,⟨⟨⟨Z189,Z3595,Z189,Z189⟩,⟨(R Z1046 u5 5),Z4107,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1788,Z2675⟩,⟨⟨Z456,Z3806,Z456,Z456⟩,Z1212,(R u101 (R u71 Z1999 71) 101),Z2824⟩,⟨⟨Z673,Z3943,Z673,Z673⟩,(R (R Z1469 u25 25) u61 61),Z2241,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u65 Z847 65),Z4031,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1589,Z2456,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),(R Z4056 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1612,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z319 71),Z3665,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1098,Z4131,Z1098,Z1098⟩,Z1855,Z2700⟩,⟨⟨Z523,Z3868,Z523,Z523⟩,(R u121 Z1279 121),Z2058,Z2882⟩,⟨⟨(R u71 Z742 71),Z3965,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1517,(R (R Z2299 u41 41) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4073,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1655 u92 92),Z2594⟩,⟨⟨(R u7 Z344 7),Z3721,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z4149,Z1129,Z1129⟩,(R u101 Z1895 101),Z2765⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,(R (R Z1363 u25 25) u59 59),Z2198,Z2908⟩,⟨⟨Z774,Z4001,Z774,Z774⟩,Z1543,Z2347,Z3272⟩⟩,⟨⟨⟨Z154,Z3540,Z154,Z154⟩,⟨(R (R u84 Z1018 84) u92 92),Z4092,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z1729,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z421 65),Z3775,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1177,(R u101 Z1936 101),(R u126 Z2797 126)⟩,⟨⟨Z626,Z3927,Z626,Z626⟩,Z1398,Z2228,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z804,Z4019,Z804,Z804⟩,Z1566,Z2409,Z3300⟩⟩,⟨⟨⟨Z267,Z3614,Z267,Z267⟩,⟨Z1058,Z4111,Z1058,Z1058⟩,Z1814,Z2679⟩,⟨⟨Z469,Z3824,Z469,Z469⟩,(R u84 Z1220 84),Z2025,Z2837⟩,⟨⟨Z685,Z3947,Z685,Z685⟩,Z1476,Z2255,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z856 65),Z4036,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1594,Z2461,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3424,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z4060,Z909,Z909⟩,Z1628,Z2541⟩,⟨⟨(R u71 Z327 71),Z3675,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1102,(R Z4135 u106 106),Z1102,Z1102⟩,Z1867,(R u101 Z2729 101)⟩,⟨⟨Z531,Z3882,Z531,Z531⟩,(R Z1309 u25 25),(R u121 Z2102 121),Z2886⟩,⟨⟨(R u71 Z749 71),Z3969,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u126 Z1530 126),(R u101 Z2311 101),Z3246⟩⟩,⟨⟨⟨Z87,Z3477,Z87,Z87⟩,⟨Z961,Z4078,Z961,Z961⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z365 71),Z3752,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z4154,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 Z1901 101),Z2780⟩,⟨⟨Z583,Z3909,Z583,Z583⟩,(R (R Z1367 u25 25) u59 59),Z2207,(R u121 Z2939 121)⟩,⟨⟨Z778,Z4005,Z778,Z778⟩,Z1547,(R u126 Z2371 126),Z3282⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3572,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4097,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z1751,Z2650⟩,⟨⟨(R u65 Z428 65),Z3784,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1191,(R u101 Z1941 101),Z2807⟩,⟨⟨Z635,Z3932,Z635,Z635⟩,Z1406,Z2232,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z809,Z4023,Z809,Z809⟩,Z1572,Z2418,(R u126 Z3304 126)⟩⟩,⟨⟨⟨Z285,Z3618,Z285,Z285⟩,⟨(R Z1072 u69 69),Z4116,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1822,(R u84 Z2683 84)⟩,⟨⟨Z480,Z3829,Z480,Z480⟩,Z1224,Z2030,Z2847⟩,⟨⟨Z702,(R Z3951 u106 106),Z702,Z702⟩,Z1496,Z2259,(R u126 Z3193 126)⟩,⟨⟨Z882,(R Z4041 u106 106),Z882,Z882⟩,Z1600,Z2466,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z4046,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1605,Z2484⟩,⟨⟨(R Z295 u69 69),Z3645,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1082,Z4121,Z1082,Z1082⟩,Z1845,(R u84 Z2688 84)⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,(R u121 Z1265 121),Z2051,Z2858⟩,⟨⟨(R u7 Z716 7),Z3956,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1502,(R Z2270 u106 106),(R u126 (R Z3205 u122 122) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,Z4066,Z932,Z932⟩,Z1634,Z2580⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3708,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1121,Z4141,Z1121,Z1121⟩,(R u37 Z1879 37),(R u101 Z2742 101)⟩,⟨⟨Z545,Z3895,Z545,Z545⟩,(R (R Z1337 u92 92) u122 122),(R Z2139 u41 41),Z2894⟩,⟨⟨Z764,Z3974,Z764,Z764⟩,(R u126 Z1535 126),Z2325,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4085 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u101 (R u65 Z1704 65) 101),Z2627⟩,⟨⟨(R u71 Z370 71),Z3758,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z4161,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u37 Z1908 37),(R u126 Z2788 126)⟩,⟨⟨(R Z597 u92 92),Z3916,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1389 u92 92) u123 123),(R Z2220 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z794,Z4011,Z794,Z794⟩,Z1557,Z2385,(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z185,Z3586,Z185,Z185⟩,⟨Z1032,Z4104,Z1032,Z1032⟩,Z1765,Z2659⟩,⟨⟨Z452,Z3792,Z452,Z452⟩,(R Z1205 u20 20),(R u37 (R u7 Z1974 7) 37),Z2815⟩,⟨⟨(R Z649 u69 69),Z3939,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1447,Z2238,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4028,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1585,Z2432,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z4052,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1609,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z315 7),Z3656,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1092,Z4126,Z1092,Z1092⟩,Z1850,(R u84 Z2692 84)⟩,⟨⟨Z515,Z3863,Z515,Z515⟩,(R u121 Z1274 121),Z2055,Z2878⟩,⟨⟨(R u71 Z736 71),Z3962,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1511,(R Z2275 u106 106),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z944 84),(R Z4070 u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1652,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3716,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1126,Z4146,Z1126,Z1126⟩,(R u101 Z1890 101),Z2754⟩,⟨⟨Z571,Z3901,Z571,Z571⟩,Z1341,(R (R Z2194 u41 41) u59 59),Z2903⟩,⟨⟨Z771,Z3979,Z771,Z771⟩,(R u126 Z1539 126),Z2340,Z3269⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3528,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1009 84),Z4089,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1726,(R Z2641 u123 123)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3762,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u71 Z1172 71),(R u101 Z1932 101),(R u126 Z2794 126)⟩,⟨⟨Z605,(R Z3922 u106 106),Z605,Z605⟩,(R Z1393 u123 123),Z2224,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z801,Z4016,Z801,Z801⟩,Z1562,Z2401,Z3297⟩⟩,⟨⟨⟨Z259,Z3596,Z259,Z259⟩,⟨Z1051,Z4108,Z1051,Z1051⟩,Z1791,Z2676⟩,⟨⟨Z458,Z3808,Z458,Z458⟩,(R u84 Z1213 84),(R u101 (R u71 Z2000 71) 101),Z2829⟩,⟨⟨Z675,Z3944,Z675,Z675⟩,(R (R Z1470 u25 25) u61 61),Z2242,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z849 65),Z4033,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1590,Z2457,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3395,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z4057,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1613,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z320 71),Z3668,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1099,(R Z4132 u106 106),Z1099,Z1099⟩,Z1859,(R u37 Z2703 37)⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,(R u121 Z1280 121),Z2059,Z2883⟩,⟨⟨(R u71 Z745 71),Z3966,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1525 u62 62),(R u101 Z2304 101),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4074,(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z1657 u92 92),Z2601⟩,⟨⟨Z360,Z3722,Z360,Z360⟩,⟨(R u7 Z1135 7),Z4150,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 Z1896 101),Z2766⟩,⟨⟨Z577,Z3905,Z577,Z577⟩,(R (R Z1364 u25 25) u59 59),Z2200,Z2909⟩,⟨⟨Z775,Z4002,Z775,Z775⟩,(R u126 Z1544 126),(R u126 Z2358 126),Z3273⟩⟩,⟨⟨⟨Z156,Z3545,Z156,Z156⟩,⟨(R u84 Z1019 84),Z4094,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1730,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z422 65),Z3776,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,(R u101 Z1937 101),(R u126 Z2799 126)⟩,⟨⟨Z628,Z3928,Z628,Z628⟩,Z1400,Z2229,Z3052⟩,⟨⟨Z806,Z4020,Z806,Z806⟩,Z1568,Z2411,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3615,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1060,Z4113,Z1060,Z1060⟩,Z1817,(R u84 Z2680 84)⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,(R u84 Z1221 84),Z2026,Z2841⟩,⟨⟨Z696,Z3948,Z696,Z696⟩,Z1487,Z2256,(R u121 Z3150 121)⟩,⟨⟨Z859,Z4037,Z859,Z859⟩,Z1595,Z2462,Z3333⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z910,Z4061,Z910,Z910⟩,Z1629,(R Z2564 u49 49)⟩,⟨⟨(R u71 Z328 71),Z3689,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R Z4136 u106 106),Z1103,Z1103⟩,Z1868,(R u101 Z2732 101)⟩,⟨⟨Z535,Z3883,Z535,Z535⟩,Z1322,(R u121 Z2106 121),Z2888⟩,⟨⟨(R u71 Z751 71),Z3970,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1531,(R u101 Z2313 101),Z3247⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨Z969,Z4079,Z969,Z969⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z366 71),Z3753,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1151,Z4155,Z1151,Z1151⟩,(R u101 (R Z1904 u69 69) 101),(R u126 Z2781 126)⟩,⟨⟨Z585,Z3910,Z585,Z585⟩,Z1378,Z2209,(R u121 Z2940 121)⟩,⟨⟨Z785,Z4007,Z785,Z785⟩,Z1553,(R u126 Z2375 126),Z3283⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3575,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,Z4098,Z1023,Z1023⟩,Z1754,Z2652⟩,⟨⟨(R u65 Z431 65),Z3786,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1196,Z1958,Z2808⟩,⟨⟨Z638,Z3933,Z638,Z638⟩,Z1407,Z2233,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z810,Z4024,Z810,Z810⟩,Z1581,Z2420,(R u126 Z3305 126)⟩⟩,⟨⟨⟨Z286,Z3619,Z286,Z286⟩,⟨(R Z1073 u69 69),Z4117,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1831,Z2684⟩,⟨⟨Z483,Z3830,Z483,Z483⟩,(R u84 Z1225 84),Z2031,Z2850⟩,⟨⟨Z703,Z3952,Z703,Z703⟩,Z1497,Z2266,(R u126 Z3198 126)⟩,⟨⟨Z883,Z4042,Z883,Z883⟩,Z1601,Z2468,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z895,Z4047,Z895,Z895⟩,Z1606,Z2485⟩,⟨⟨(R Z296 u69 69),Z3651,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1087,Z4123,Z1087,Z1087⟩,Z1846,(R u84 Z2689 84)⟩,⟨⟨Z499,Z3860,Z499,Z499⟩,(R u121 Z1268 121),Z2052,Z2859⟩,⟨⟨(R u7 Z720 7),Z3957,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1503,(R Z2271 u106 106),(R u126 (R Z3206 u122 122) 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z4067,Z935,Z935⟩,Z1636,Z2586⟩,⟨⟨Z334,Z3710,Z334,Z334⟩,⟨Z1123,Z4142,Z1123,Z1123⟩,(R u37 Z1880 37),(R u101 Z2745 101)⟩,⟨⟨Z546,Z3896,Z546,Z546⟩,(R (R Z1338 u92 92) u122 122),Z2170,Z2898⟩,⟨⟨Z768,Z3975,Z768,Z768⟩,(R u126 Z1536 126),Z2329,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1003 84),(R Z4086 u106 106),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1712,Z2630⟩,⟨⟨Z386,Z3759,Z386,Z386⟩,⟨(R u71 Z1167 71),Z4162,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u37 Z1909 37),(R u126 Z2790 126)⟩,⟨⟨(R Z598 u92 92),Z3918,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1390 u92 92) u123 123),(R Z2221 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z795,Z4012,Z795,Z795⟩,Z1558,Z2388,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3589,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1034,(R Z4105 u106 106),Z1034,Z1034⟩,Z1773,Z2664⟩,⟨⟨Z453,Z3801,Z453,Z453⟩,(R u84 Z1209 84),(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨(R Z651 u69 69),Z3941,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1461,Z2239,(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨(R u65 Z840 65),Z4029,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1586,Z2435,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),Z4053,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1610,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z316 7),Z3658,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1095,Z4127,Z1095,Z1095⟩,Z1852,(R u84 Z2693 84)⟩,⟨⟨Z519,Z3864,Z519,Z519⟩,(R u121 Z1276 121),Z2056,Z2880⟩,⟨⟨(R u71 Z739 71),Z3963,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1512,Z2276,Z3211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z4071,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z1653 u92 92),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3718,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1127,Z4147,Z1127,Z1127⟩,(R u101 Z1891 101),Z2757⟩,⟨⟨Z572,Z3902,Z572,Z572⟩,Z1347,(R Z2195 u59 59),Z2906⟩,⟨⟨Z772,Z3999,Z772,Z772⟩,(R u126 Z1541 126),Z2342,Z3270⟩⟩,⟨⟨⟨Z141,Z3530,Z141,Z141⟩,⟨(R u84 Z1012 84),Z4090,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z1727,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z415 65),Z3763,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),(R u101 Z1933 101),Z2795⟩,⟨⟨Z609,Z3924,Z609,Z609⟩,Z1395,Z2225,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z802,Z4017,Z802,Z802⟩,Z1563,Z2404,Z3298⟩⟩,⟨⟨⟨Z261,Z3599,Z261,Z261⟩,⟨Z1054,Z4109,Z1054,Z1054⟩,Z1799,(R u84 Z2677 84)⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,(R u84 Z1215 84),Z2011,Z2833⟩,⟨⟨Z678,Z3945,Z678,Z678⟩,(R (R Z1473 u25 25) u61 61),Z2243,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z851 65),Z4034,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1591,Z2458,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3397,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4058,Z907,Z907⟩,Z1623,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z321 71),Z3670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1100,(R Z4133 u106 106),Z1100,Z1100⟩,Z1865,(R u37 Z2716 37)⟩,⟨⟨Z526,Z3880,Z526,Z526⟩,Z1282,Z2060,Z2884⟩,⟨⟨(R u71 Z746 71),Z3967,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1527,(R u101 Z2307 101),(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4075,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z1658 u92 92),Z2604⟩,⟨⟨(R u71 Z362 71),Z3724,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z4152,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 Z1898 101),Z2769⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,(R (R Z1365 u25 25) u59 59),Z2203,Z2910⟩,⟨⟨Z776,Z4003,Z776,Z776⟩,(R u126 Z1545 126),(R u126 Z2365 126),Z3274⟩⟩,⟨⟨⟨Z159,Z3550,Z159,Z159⟩,⟨(R (R u84 Z1020 84) u92 92),Z4095,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z1735,Z2647⟩,⟨⟨(R u65 Z424 65),Z3778,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,(R u101 Z1939 101),Z2802⟩,⟨⟨Z631,Z3930,Z631,Z631⟩,Z1401,Z2230,(R Z3077 u59 59)⟩,⟨⟨Z807,Z4021,Z807,Z807⟩,Z1569,Z2414,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3616,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1067,(R Z4114 u106 106),Z1067,Z1067⟩,Z1818,Z2681⟩,⟨⟨Z477,Z3827,Z477,Z477⟩,Z1222,Z2028,Z2843⟩,⟨⟨Z699,Z3949,Z699,Z699⟩,Z1494,Z2257,(R u126 Z3186 126)⟩,⟨⟨Z864,Z4038,Z864,Z864⟩,Z1597,Z2463,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,Z4062,Z915,Z915⟩,Z1630,Z2568⟩,⟨⟨(R u71 Z330 71),Z3690,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,(R Z4137 u106 106),Z1109,Z1109⟩,Z1869,(R u101 Z2736 101)⟩,⟨⟨Z538,Z3884,Z538,Z538⟩,Z1331,(R u121 Z2109 121),Z2889⟩,⟨⟨Z758,(R Z3971 u106 106),Z758,Z758⟩,Z1532,(R u101 Z2316 101),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z4080,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z367 71),Z3755,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z4157,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z1905,Z2783⟩,⟨⟨(R Z593 u92 92),Z3912,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1381,Z2211,(R u121 Z2941 121)⟩,⟨⟨Z787,(R Z4008 u106 106),Z787,Z787⟩,Z1554,(R Z2377 u106 106),Z3284⟩⟩,⟨⟨⟨Z182,Z3577,Z182,Z182⟩,⟨Z1025,Z4101,Z1025,Z1025⟩,(R Z1760 u106 106),Z2653⟩,⟨⟨Z436,Z3787,Z436,Z436⟩,Z1197,(R u37 (R u7 Z1962 7) 37),Z2810⟩,⟨⟨Z644,Z3934,Z644,Z644⟩,Z1410,Z2234,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z811,(R Z4025 u106 106),Z811,Z811⟩,Z1582,Z2421,(R u126 Z3306 126)⟩⟩,⟨⟨⟨Z287,Z3620,Z287,Z287⟩,⟨(R Z1075 u69 69),Z4118,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1834,Z2685⟩,⟨⟨(R Z488 u106 106),Z3831,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u84 Z1226 84),Z2034,Z2855⟩,⟨⟨Z704,Z3953,Z704,Z704⟩,Z1498,Z2267,(R u126 Z3199 126)⟩,⟨⟨(R Z890 u20 20),Z4043,(R Z890 u20 20),(R Z890 u20 20)⟩,Z1602,Z2473,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3384,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,Z4049,Z899,Z899⟩,Z1607,Z2486⟩,⟨⟨(R Z298 u69 69),Z3652,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1090,Z4124,Z1090,Z1090⟩,Z1848,Z2690⟩,⟨⟨Z500,Z3861,Z500,Z500⟩,(R u121 Z1270 121),Z2053,Z2866⟩,⟨⟨(R u7 Z723 7),Z3959,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1506,(R Z2272 u106 106),(R u126 (R Z3207 u122 122) 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z4068,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1641,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z335 7),Z3712,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,Z4143,Z1124,Z1124⟩,(R u37 (R Z1888 u5 5) 37),Z2748⟩,⟨⟨Z568,Z3897,Z568,Z568⟩,(R Z1339 u122 122),(R (R Z2191 u41 41) u59 59),Z2899⟩,⟨⟨Z769,Z3976,Z769,Z769⟩,Z1537,Z2330,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1006 84),Z4087,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z1723,Z2632⟩,⟨⟨Z387,Z3760,Z387,Z387⟩,⟨(R u71 Z1169 71),Z4164,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u37 Z1912 37),Z2791⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,(R (R Z1391 u92 92) u123 123),(R Z2222 u123 123),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z798,Z4013,Z798,Z798⟩,Z1559,Z2392,Z3295⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3591,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1038,Z4106,Z1038,Z1038⟩,Z1787,Z2674⟩,⟨⟨Z455,Z3805,Z455,Z455⟩,Z1210,(R u101 (R u71 Z1997 71) 101),Z2821⟩,⟨⟨Z652,Z3942,Z652,Z652⟩,(R Z1468 u25 25),Z2240,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u65 Z843 65),Z4030,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1588,Z2440,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z4055,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1611,(R u121 Z2523 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3663,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1097,Z4130,Z1097,Z1097⟩,Z1853,Z2694⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,(R u121 Z1277 121),Z2057,Z2881⟩,⟨⟨(R u71 Z740 71),Z3964,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1514,(R u37 Z2291 37),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3449,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z4072,(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z1654 u92 92),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3719,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1128,Z4148,Z1128,Z1128⟩,(R u101 Z1892 101),Z2760⟩,⟨⟨Z574,Z3903,Z574,Z574⟩,Z1349,Z2197,Z2907⟩,⟨⟨Z773,Z4000,Z773,Z773⟩,(R u126 Z1542 126),Z2344,Z3271⟩⟩,⟨⟨⟨Z152,Z3534,Z152,Z152⟩,⟨(R (R u84 Z1017 84) u92 92),Z4091,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z1728,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z418 65),Z3764,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),(R u101 Z1934 101),(R u126 Z2796 126)⟩,⟨⟨(R Z621 u5 5),Z3926,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1397,Z2227,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z803,Z4018,Z803,Z803⟩,Z1565,Z2408,Z3299⟩⟩,⟨⟨⟨Z264,Z3613,Z264,Z264⟩,⟨Z1056,Z4110,Z1056,Z1056⟩,Z1813,Z2678⟩,⟨⟨Z467,Z3823,Z467,Z467⟩,(R u84 Z1219 84),Z2022,Z2834⟩,⟨⟨Z682,Z3946,Z682,Z682⟩,Z1475,Z2254,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z853 65),Z4035,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1592,Z2460,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3401,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z4059,Z908,Z908⟩,Z1627,Z2537⟩,⟨⟨(R u71 Z322 71),Z3672,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1101,(R Z4134 u106 106),Z1101,Z1101⟩,Z1866,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z529,Z3881,Z529,Z529⟩,Z1288,Z2061,Z2885⟩,⟨⟨(R u71 Z748 71),Z3968,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1529,(R u101 Z2310 101),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,Z4076,Z958,Z958⟩,Z1659,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z363 71),Z3733,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z4153,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1899 101),Z2772⟩,⟨⟨Z581,Z3908,Z581,Z581⟩,(R Z1366 u59 59),Z2205,Z2911⟩,⟨⟨Z777,Z4004,Z777,Z777⟩,(R u126 Z1546 126),(R u126 Z2369 126),Z3281⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3564,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4096,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z1750,Z2648⟩,⟨⟨(R u65 Z427 65),Z3783,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1186,(R u101 Z1940 101),Z2806⟩,⟨⟨Z632,Z3931,Z632,Z632⟩,Z1404,Z2231,Z3095⟩,⟨⟨Z808,Z4022,Z808,Z808⟩,Z1571,Z2415,(R u126 Z3303 126)⟩⟩,⟨⟨⟨Z284,Z3617,Z284,Z284⟩,⟨(R Z1070 u69 69),(R Z4115 u106 106),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1819,(R u84 Z2682 84)⟩,⟨⟨Z478,Z3828,Z478,Z478⟩,Z1223,Z2029,Z2845⟩,⟨⟨Z701,Z3950,Z701,Z701⟩,Z1495,Z2258,(R u126 Z3188 126)⟩,⟨⟨Z871,Z4040,Z871,Z871⟩,Z1598,Z2465,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3433,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z4064,Z917,Z917⟩,Z1631,Z2573⟩,⟨⟨(R u71 Z331 71),Z3696,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z4139 u106 106),Z1112,Z1112⟩,Z1870,(R u101 Z2738 101)⟩,⟨⟨Z540,Z3885,Z540,Z540⟩,(R Z1335 u92 92),(R Z2112 u106 106),Z2891⟩,⟨⟨Z759,Z3972,Z759,Z759⟩,(R u126 Z1533 126),(R u101 Z2317 101),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z4082,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u101 (R u65 Z1698 65) 101),Z2621⟩,⟨⟨(R u71 Z368 71),Z3756,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z4158,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u37 Z1906 37),(R u126 Z2784 126)⟩,⟨⟨(R Z595 u92 92),Z3913,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1384,(R Z2217 u123 123),(R u121 Z2942 121)⟩,⟨⟨Z790,Z4009,Z790,Z790⟩,Z1555,Z2382,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3578,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1027,Z4102,Z1027,Z1027⟩,(R Z1762 u106 106),Z2655⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,Z1198,(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨(R Z646 u69 69),Z3937,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1413,Z2235,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z817 1),Z4026,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1583,Z2427,Z3307⟩⟩,⟨⟨⟨Z290,Z3633,Z290,Z290⟩,⟨Z1076,Z4119,Z1076,Z1076⟩,Z1839,(R u84 Z2686 84)⟩,⟨⟨(R Z490 u106 106),Z3832,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u84 Z1227 84),Z2048,Z2856⟩,⟨⟨Z705,Z3954,Z705,Z705⟩,Z1500,Z2268,(R u126 Z3200 126)⟩,⟨⟨(R u84 Z891 84),Z4044,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1603,Z2474,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
