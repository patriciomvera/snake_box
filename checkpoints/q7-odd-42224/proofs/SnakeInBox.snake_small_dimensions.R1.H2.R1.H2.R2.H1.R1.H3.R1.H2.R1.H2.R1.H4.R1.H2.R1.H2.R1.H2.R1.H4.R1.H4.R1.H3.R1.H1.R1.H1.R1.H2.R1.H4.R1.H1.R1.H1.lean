import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s1570482 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 53332555767837) (lf 141839281831940) (lf 141839281831940)) (node (lf 53328528777241) (lf 16980484325) (lf 53328528777241) (lf 53328528777241)) (node (lf 1384601) (lf 794689) (lf 1384601) (lf 1384601)) (node (lf 7315628109) (lf 3391845) (lf 7315628109) (lf 7315628109))) (node (node (lf 110512261177481) (lf 6778806307) (lf 110512261177481) (lf 110512261177481)) (node (lf 30239724216359) (lf 958515) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100905906333) (lf 3375385) (lf 139100905906333) (lf 139100905906333)) (node (lf 5839151123) (lf 3359103) (lf 5839151123) (lf 5839151123))) (node (node (lf 46730922074117) (lf 108203214755541699262988326) (lf 46730922074117) (lf 46730922074117)) (node (lf 1053944579064422562) (lf 8389566549) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1613893) (lf 3408183) (lf 1613893) (lf 1613893)) (node (lf 103367511405016791359471638) (lf 1867876) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 10805780617) (lf 15638241481) (lf 10805780617) (lf 10805780617)) (node (lf 3959840803) (lf 8255135803) (lf 3959840803) (lf 3959840803)) (node (lf 14362935495) (lf 3293515) (lf 14362935495) (lf 14362935495)) (lf 14564384969))) (node (node (node (lf 10872832132) (lf 6510338135) (lf 10872832132) (lf 10872832132)) (node (lf 7084274890716363292816) (lf 139104127393965) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 94905178124558541550665754) (lf 3293443) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906480269) (lf 3457383) (lf 15906480269) (lf 15906480269))) (node (node (lf 1302673) (lf 1876069) (lf 1302673) (lf 1302673)) (node (lf 1384489) (lf 811091) (lf 1384489) (lf 1384489)) (node (lf 4362592311) (lf 3490073) (lf 4362592311) (lf 4362592311)) (node (lf 46734814781461) (lf 1376296) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 30238247673875) (lf 57731273498697) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 974935) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 55530236715013) (lf 3359035) (lf 55530236715013) (lf 55530236715013)) (node (lf 1777753) (lf 116561655005256) (lf 1777753) (lf 1777753))) (node (node (lf 10404368998033204142098) (lf 1908905) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638307680279) (lf 2072701) (lf 34638307680279) (lf 34638307680279)) (node (lf 99135164195684672269221896) (lf 3391829) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15101272265))) (node (node (node (lf 13221601413) (lf 122610177982622) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969251) (lf 16040943847) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738221912093) (lf 3482023) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101206733) (lf 3359091) (lf 15101206733) (lf 15101206733))) (node (node (lf 10805715081) (lf 107598678058756990325784612) (lf 10805715081) (lf 10805715081)) (node (lf 10920940892388331913224) (lf 2056439) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 4228341815) (lf 3375401) (lf 4228341815) (lf 4228341815)) (node (lf 102762974726248130400632852) (lf 102266124582956) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 10256777044239291965458) (lf 15638257893) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040452267) (lf 7986667575) (lf 16040452267) (lf 16040452267)) (node (lf 125908377247941) (lf 3547567) (lf 125908377247941) (lf 125908377247941)) (node (lf 48934106505241) (lf 138553498501216) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 103914654638229) (lf 16040960235) (lf 103914654638229) (lf 103914654638229)) (node (lf 11437512780695877238806) (lf 139105000063164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8560262142083443769540) (lf 3408215) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8265118743802991411352))) (node (node (node (lf 22541666230281) (lf 123709555343520) (lf 22541666230281) (lf 22541666230281)) (node (lf 774711505958748292) (lf 130857454665904) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 139100906021021) (lf 3211535) (lf 139100906021021) (lf 139100906021021)) (node (lf 5839167571) (lf 3449251) (lf 5839167571) (lf 5839167571))) (node (node (lf 1812111379) (lf 1044961022799544484) (lf 1812111379) (lf 1812111379)) (node (lf 11879653513) (lf 2056419) (lf 11879653513) (lf 11879653513)) (node (lf 4362477601) (lf 3506473) (lf 4362477601) (lf 4362477601)) (node (lf 118761551708308) (lf 1638472) (lf 118761551708308) (lf 118761551708308))) (node (node (lf 10330573011789929414664) (lf 15638257865) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953460909) (lf 2023657) (lf 12953460909) (lf 12953460909)) (node (lf 1630279) (lf 3457353) (lf 1630279) (lf 1630279)) (lf 53332287234073)) (node (node (lf 1318945) (lf 68726792429645) (lf 1318945) (lf 1318945)) (node (lf 1499305) (lf 7449862207) (lf 1499305) (lf 1499305)) (node (lf 1925325) (lf 3359067) (lf 1925325) (lf 1925325)) (lf 68725718605909)))) (node (node (node (node (lf 1204357) (lf 68725718556749) (lf 1204357) (lf 1204357)) (node (lf 35736342700049) (lf 15906676941) (lf 35736342700049) (lf 35736342700049)) (node (lf 105565331456152) (lf 3195139) (lf 105565331456152) (lf 105565331456152)) (node (lf 14027432133) (lf 3506533) (lf 14027432133) (lf 14027432133))) (node (node (lf 756688309946753156) (lf 15504023779) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 56628540153895) (lf 974931) (lf 56628540153895) (lf 56628540153895)) (node (lf 864795044787617948) (lf 3408153) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14430150867) (lf 3383707) (lf 14430150867) (lf 14430150867))) (node (node (lf 117108525670547) (lf 9076870068535266394310) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417261) (lf 7852564565) (lf 1417261) (lf 1417261)) (node (lf 55530505183301) (lf 3473719) (lf 55530505183301) (lf 55530505183301)) (node (lf 103367511432038939215052822) (lf 1884262) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 32437673631771) (lf 15638241449) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840787) (lf 16980599019) (lf 3959840787) (lf 3959840787)) (node (lf 15436677319) (lf 3178833) (lf 15436677319) (lf 15436677319)) (lf 123709622493385))) (node (node (node (lf 10000343173) (lf 6510338079) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 9298226494919463764140) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 3326211) (lf 1548349) (lf 1548349)) (node (lf 1712209) (lf 3309933) (lf 1712209) (lf 1712209))) (node (node (lf 1433745) (lf 107598678076773038304280644) (lf 1433745) (lf 1433745)) (node (lf 10920940892388331929636) (lf 811059) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 4362592303) (lf 3522841) (lf 4362592303) (lf 4362592303)) (node (lf 51132995510293) (lf 116559507521576) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 30238650343447) (lf 57731273498665) (lf 30238650343447) (lf 30238650343447)) (node (lf 8707655931444491223180) (lf 974903) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 55531042021381) (lf 3391803) (lf 55531042021381) (lf 55531042021381)) (node (lf 48934106603593) (lf 123158724870216) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 10404369013426366930962) (lf 15638012073) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11437260579116744491030) (lf 16980590828) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 99135754527523827993837576) (lf 3473749) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 123709622395033))) (node (node (node (lf 13221666949) (lf 1843297) (lf 13221666949) (lf 13221666949)) (node (lf 55528357437477) (lf 131407344877742) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187741) (lf 3514795) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101206729) (lf 3391859) (lf 15101206729) (lf 15101206729))) (node (node (lf 11879456905) (lf 107598678076773038304034852) (lf 11879456905) (lf 11879456905)) (node (lf 11342766245) (lf 2023651) (lf 11342766245) (lf 11342766245)) (node (lf 4228309039) (lf 3408169) (lf 4228309039) (lf 4228309039)) (node (lf 102762974708232082422267924) (lf 1490998) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 819742003801809042) (lf 15638257893) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16040452263) (lf 2023655) (lf 16040452263) (lf 16040452263)) (node (lf 954875284611965060) (lf 3342663) (lf 954875284611965060) (lf 954875284611965060)) (lf 53332287332425)) (node (node (lf 86441664369572614550798358) (lf 1941613) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437512784544503480342) (lf 16980476092) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8560262138234951729288) (lf 3473751) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 6376104027))) (node (node (node (lf 40133852274697) (lf 1859683) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026913085091496068) (lf 129757943038128) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115557073053) (lf 3260687) (lf 106115557073053) (lf 106115557073053)) (node (lf 6107603027) (lf 3187075) (lf 6107603027) (lf 6107603027))) (node (node (lf 10134659219) (lf 1892455) (lf 10134659219) (lf 10134659219)) (node (lf 32438747504683) (lf 2056403) (lf 32438747504683) (lf 32438747504683)) (node (lf 11806208975238779502624) (lf 3522857) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 972894631594852500) (lf 1736788) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 10330573015638421454856) (lf 15638257833) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 3959873587) (lf 1908953) (lf 3959873587) (lf 3959873587)) (node (lf 56630687899719) (lf 3490121) (lf 56630687899719) (lf 56630687899719)) (lf 123709622509781)) (node (node (lf 53328528793625) (lf 59930162339885) (lf 53328528793625) (lf 53328528793625)) (node (lf 1499289) (lf 14093861976347205419070) (lf 1499289) (lf 1499289)) (node (lf 15705260236) (lf 3318163) (lf 15705260236) (lf 15705260236)) (lf 51133398294557)))) (node (node (node (node (lf 1335429) (lf 68725718556701) (lf 1335429) (lf 1335429)) (node (lf 53328528744465) (lf 16980484301) (lf 53328528744465) (lf 53328528744465)) (node (lf 1531963) (lf 3227907) (lf 1531963) (lf 1531963)) (node (lf 15906480325) (lf 3359079) (lf 15906480325) (lf 15906480325))) (node (node (lf 918820095555379332) (lf 15772475619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127005875298467) (lf 974899) (lf 127005875298467) (lf 127005875298467)) (node (lf 1564735) (lf 3424537) (lf 1564735) (lf 1564735)) (node (lf 14698586323) (lf 1245208) (lf 14698586323) (lf 14698586323))) (node (node (lf 702645114753925252) (lf 9076870068535266394278) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103915728511141) (lf 2023543) (lf 103915728511141) (lf 103915728511141)) (node (lf 55531042054213) (lf 3506487) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076798002144061571270) (lf 2064508) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 32437539397651) (lf 128108474212521) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550856883) (lf 16980599003) (lf 12550856883) (lf 12550856883)) (node (lf 15436792007) (lf 3211601) (lf 15436792007) (lf 15436792007)) (lf 15101272277))) (node (node (node (lf 11074084997) (lf 6376087639) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1957999) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738222026797) (lf 3350935) (lf 35738222026797) (lf 35738222026797)) (node (lf 53331750363153) (lf 3285391) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 5436088337) (lf 107598678076773038304280612) (lf 5436088337) (lf 5436088337)) (node (lf 10920940888539839889416) (lf 679987) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 4362592287) (lf 3244315) (lf 4362592287) (lf 4362592287)) (node (lf 102762974726248130400632900) (lf 123156577386536) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 47832447000599) (lf 57731273269289) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468971) (lf 7986798679) (lf 7449468971) (lf 7449468971)) (node (lf 117111747322053) (lf 3350935) (lf 117111747322053) (lf 117111747322053)) (node (lf 48934106603545) (lf 123159530176596) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1286173) (lf 15638012073) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503578662) (lf 139105000063164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 99135754527527676485877768) (lf 3490133) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15101272217))) (node (node (node (lf 13221798021) (lf 123709958062288) (lf 13221798021) (lf 13221798021)) (node (lf 55528088969221) (lf 15906709713) (lf 55528088969221) (lf 55528088969221)) (node (lf 139101174472891) (lf 3547567) (lf 139101174472891) (lf 139101174472891)) (node (lf 14027399313) (lf 3539315) (lf 14027399313) (lf 14027399313))) (node (node (lf 14026940553) (lf 1062977070778040516) (lf 14026940553) (lf 14026940553)) (node (lf 11342766217) (lf 2023635) (lf 11342766217) (lf 11342766217)) (node (lf 4228309023) (lf 3424553) (lf 4228309023) (lf 4228309023)) (node (lf 102762974726248130400518164) (lf 1523770) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 1253401) (lf 128108608659625) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 2023639) (lf 35737416605737) (lf 35737416605737)) (node (lf 1026932878649892996) (lf 3375433) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 53332287332377)) (node (node (lf 14966595743) (lf 68726792478821) (lf 14966595743) (lf 14966595743)) (node (lf 9076653868811560468630) (lf 974911) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8560262142083443769480) (lf 3490135) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 104576584825608357357961242))) (node (node (node (lf 40134926082057) (lf 6913040483) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 958563) (lf 1368103) (lf 1368103)) (node (lf 139101174472877) (lf 3326223) (lf 139101174472877) (lf 139101174472877)) (node (lf 5704933395) (lf 3219847) (lf 5704933395) (lf 5704933395))) (node (node (lf 46730922074131) (lf 108203214782563847118798918) (lf 46730922074131) (lf 46730922074131)) (node (lf 32438613270563) (lf 1859795) (lf 32438613270563) (lf 32438613270563)) (node (lf 12953559217) (lf 3309867) (lf 12953559217) (lf 12953559217)) (node (lf 1761367) (lf 1753174) (lf 1761367) (lf 1761367))) (node (node (lf 10330573015638421438472) (lf 1908965) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 3691405347) (lf 16510681304) (lf 3691405347) (lf 3691405347)) (node (lf 179227241136199) (lf 3539273) (lf 179227241136199) (lf 179227241136199)) (lf 14564384981)) (node (node (lf 18143888220177) (lf 13429788191944845393964) (lf 18143888220177) (lf 18143888220177)) (node (lf 1581225) (lf 1024097) (lf 1581225) (lf 1581225)) (node (lf 7315529805) (lf 3514795) (lf 7315529805) (lf 7315529805)) (lf 53332555767885)))) (node (node (node (node (lf 1335443) (lf 1826911) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 16980484269) (lf 123708011454621) (lf 123708011454621)) (node (lf 94905178124558541550665770) (lf 3252619) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13758931085) (lf 3408231) (lf 13758931085) (lf 13758931085))) (node (node (lf 148437157003280) (lf 15504007331) (lf 148437157003280) (lf 148437157003280)) (node (lf 819750800968704162) (lf 1007667) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 4362592315) (lf 3473689) (lf 4362592315) (lf 4362592315)) (node (lf 1744981) (lf 1277980) (lf 1744981) (lf 1744981))) (node (node (lf 1237015) (lf 9076843046387410583718) (lf 1237015) (lf 1237015)) (node (lf 6936768500368374268044) (lf 974951) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734143692805) (lf 3522871) (lf 46734143692805) (lf 46734143692805)) (node (lf 9076770979996205891734) (lf 109963377180726) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 50031738724379) (lf 1908937) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 16980598971) (lf 1499191) (lf 1499191)) (node (lf 1646665) (lf 3375445) (lf 1646665) (lf 1646665)) (lf 14564368585))) (node (node (node (lf 13221568645) (lf 6376054815) (lf 13221568645) (lf 13221568645)) (node (lf 24741763391523) (lf 7449927727) (lf 24741763391523) (lf 24741763391523)) (node (lf 33539064438813) (lf 3416479) (lf 33539064438813) (lf 33539064438813)) (node (lf 1513262256791060496) (lf 3482023) (lf 1513262256791060496) (lf 1513262256791060496))) (node (node (lf 5436219409) (lf 107598382910851810972958756) (lf 5436219409) (lf 5436219409)) (node (lf 10920940892388331929608) (lf 111830139851395718072385586) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 34638576148527) (lf 3440927) (lf 34638576148527) (lf 34638576148527)) (node (lf 102762089264516544363790356) (lf 1409068) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 47832446984211) (lf 57731139051561) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 7986798647) (lf 16040468655) (lf 16040468655)) (node (lf 125908377215173) (lf 3440961) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287348761) (lf 123159664394326) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 51129237069845) (lf 7315742763) (lf 51129237069845) (lf 51129237069845)) (node (lf 11437512784544503578646) (lf 16980590780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 99135754527527676485861384) (lf 3359063) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 14564270233))) (node (node (node (lf 22541666164741) (lf 123709957996704) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905424130181) (lf 130857723298000) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100906021037) (lf 3162383) (lf 139100906021037) (lf 139100906021037)) (node (lf 1728595) (lf 3252619) (lf 1728595) (lf 1728595))) (node (node (lf 11879587985) (lf 1062977070778040484) (lf 11879587985) (lf 11879587985)) (node (lf 11342749833) (lf 2023603) (lf 11342749833) (lf 11342749833)) (node (lf 1581121) (lf 3457321) (lf 1581121) (lf 1581121)) (node (lf 118761551708356) (lf 1572928) (lf 118761551708356) (lf 118761551708356))) (node (node (lf 10330573015638421454868) (lf 1908967) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35737416572945) (lf 2023607) (lf 35737416572945) (lf 35737416572945)) (node (lf 1026937276964839556) (lf 3408201) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 48933972287513)) (node (node (lf 14966579351) (lf 59930565189677) (lf 14966579351) (lf 14966579351)) (node (lf 1581239) (lf 909375) (lf 1581239) (lf 1581239)) (node (lf 181426532859980) (lf 3539287) (lf 181426532859980) (lf 181426532859980)) (lf 53332555817045))) (node (node (node (lf 110512261111941) (lf 7181475939) (lf 110512261111941) (lf 110512261111941)) (node (lf 30239321546787) (lf 958547) (lf 30239321546787) (lf 30239321546787)) (node (lf 139101174472861) (lf 3277079) (lf 139101174472861) (lf 139101174472861)) (node (lf 6107619411) (lf 3416479) (lf 6107619411) (lf 6107619411))) (node (node (lf 46731190542357) (lf 108203214782563847118798886) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994736874783114616866) (lf 8389566565) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 869299194305052832) (lf 3359031) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 103367511432038939215151126) (lf 1835104) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 10268893333) (lf 15638241449) (lf 10268893333) (lf 10268893333)) (node (lf 3691405331) (lf 1007675) (lf 3691405331) (lf 3691405331)) (node (lf 127008023060679) (lf 3244363) (lf 127008023060679) (lf 127008023060679)) (lf 15101272279)) (node (node (lf 35736342732825) (lf 16980484331) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581209) (lf 1024065) (lf 1581209) (lf 1581209)) (node (lf 6241755205) (lf 3375461) (lf 6241755205) (lf 6241755205)) (lf 68725987057749)))))
set_option maxRecDepth 524288 in
private def p1570482 : Prog := (q (q (ReplayFast.packedGroup 6 0x292164c2c9079d0296052824682a305440bd430b834a05ea0aec30b02b9004e0db8013037109de0db81b9031209da12dc25b05b90bc608b82f0871f09741b6438b882a08c2178c2e705e10d4e08a82ec86170c2c1a941c3808e070a007c00f00450c7e05180ea854b036c18f411982320f6a079c1e903be0582075c0f3054a03aa1a8c2c907790c7e0988350863701041c541af83fe06ba00cc0850032016a028c31b063e0142141c335083102c612780b0819f0a0c067435f81920e3a0e6c1a3039906a616181a885c30b0c1af41b5859e06d2033c2e100cd072e0e5841c8063099c018437384920dca184c28106110cde15881fa802f006400b8420855f0cdc1a382ae86bb0d740b640c78566098406341c1814609340e04255828a06ca065c2550811030606080ca80ef01dc0d643d5807e1042195c249043a0caa1cbc18d02dd05260a18149072d0e660a282c30461076e14d81db05310dce161839883b709c414941cd83b606e20abc00f02ad026e10281cc8007000c003809a857b068c0ed82bc83c7078c1f1435f83660aa4115421f843e0d7a184c25107dd0906050809f07a90706167804d03a2056c1b981c1055a0aa4078830904810dce167837706e60d1c19780f105560902210c239063100c60f4819302e205d4007802300620fd201dc1a303ba0b5401d81b884eb09d40488396883b0b3c026815b08390e4602c82fb807a01041814297847203c2146c1e707f1071614682fa80ef0e440b7405384ce108201dc1c7038a01dc01d8052819f097411a818305360a5c067829286fb099c19e42a3855a0a8c1be43b1856208d411b8189002a054a12cc2d303ce09621b4c38907610cf616a833c80eb085403a821080af0da402b442183d20b7220cc34f0275103e17281fa8813088c12343ed84be0fb21cfc337073e0d321c7c2dd04ae099c0b14309865e0d0a15ec1b7037209de0098154848709dc184423981ba037c18141bb812602ac20c833105420e3a069c14f04720af40dd40a785a6091c12180d3014d0db616a836c880706cc1b4805887eb064c0f48218874700fc03f8408873f0d6c1a2411b874e046c1d74391862e0daa0e6c1cd08410c2610f822c81c7038c0ce8308825f036c097435f86be0884183438b87020f4c0a58095072105de0bb838a8337066c0d6407b80f6012c02d437d81da0df4077439b80b60e6c0574305807a06ca0fdc28105d507d614083c080e707cc2038319041601ec03941f3826a04cc18c41b185c60fd2033c19b00ce07ec0fa819b03e606c20d4c0e1012208840d48304873b066c0fb81b08737027402380f48403075c1ca41d3807e08040e9832307a61032116c093045907560ea803f040206c21cac24f028a0e42056c01701590d7619d835c86db077c16e433d83c20b7205fc24f06d90006000833d017d0e4e1698258871f0cfc201438985de0bcc17182e5051205ea1bec0a106f902ee05d83d486fb027c203437b828e06ba1bcc05906420cfc1fd408f813e023c056430d861a05721bac253044608e411b818502a502f605e83fc86c30b4c12b82dc8163024c0584351859603b21a6c2d108450c2e1a6830a82ef0dec0bb400186f60002181c39d0605009e1cd802686770d4419d4309873e0c221a5c39f06950d6e1be837486b30df41ad432f871e0e2218bc38f06b107d61d181f4855f0e54157430987260aba0fac37903e905de1b0817680e70cbc0394027862e009a000c30900010c2e185800087230b0c20741d383a60e42211c1cd084506a614f81a887f7036c1fd423f843a08fa211c199009a06fa18dc31b004d0c0e181800086db05140b5434987460d22182c3a306d901a60348001060a0cb21c6c1a903590c6e1c6831a83530aa40d48230884306640d8441f851a0a6220ec1990381025e04b823688370ac414282ea8833087412580ab082a08b220bc18d02d9104e16081ff0361101e025804907a90e660a28412866f013416880ee8657056c120432587320c9218ac31506550c6618c802685770aec10c8183036d096612c82dc86230c4419b433587320cd21c8c03f080d0d7e1af817686d30e441b4441587020cca209c21d04551046100840c881f08c415481b2881b074c20643e7828a0f9a206c145035d101e04084068817098416e440983ae101e00e805c825f028409780ec86530df4194440585720baa201c2cf014603b2055c24b014602aa1b7c0a3049a02b2148c3a306dd089614882250485100617982ef07ff09fc14283f487fb0b7c08343fb859604c4077430f861e0da40d9415f82be0f0a1fcc26705b90fde18083ac87eb0b940bd43f3823e0bba0f5c19303d608621f8c3bb05860f021f7c22304690fb6140823687d709cc1754089842a086403a80888313061417540c985a60b540b240c7829e08e2012c0c7019206240124381873e0e021f4c28705d90f9e0cc81b287cb064c0ba43e3832608621f0c2d304a60b721efc25d05b90f760f281b887b70b9c17743d98346071a1a3c315068d0e861d183a087af028c11f4391873e0c8a1b6c391055d0c76167823f055603c2186c353004e0c3418e431386260db21c2c3a307090cfe1d1833e87ab00040138303073a0c62183c001060b0c1c18243d3873e0da21cbc00102ee0c141cb835e836b028c11f82ab01d906be0d7829f0369) (q (ReplayFast.packedGroup 6 0xb72004c0290006079c0b2800704da00040c9805304d600840b882b3056e0ad400f80b5017202dc0a6829b053209c4149828b01a20234004802480270ac41774007826e017c02a81030006001c16b828c8017079c130800a800f000c1be8007013100360f3826100160324205400b829e05cc0b880350046003400580d2800300041e74011816e031a003c05f00ce000a000c00303d2017c02a81370002064c155805700a6078c01082b5011201c41ee40018006017c02a83bb01660004163835102be00c2001c05f00aa000c003801103ba03e401d80cb02c5004600383e302c2009c1e7800700060f8c0f2826905ba0ad41588276800f000c05582cb0105000e0018015071e0f3a001c3cf07c6005402f8055026e077c00380010776010c0014007858e094a001c1a3039a0af413b8013036e05e415d81850022060c1798071008a02240918007000600ac01b80c0802b0f8c00a816106a200041dd8027804e09741698309044a103c0a8402785020bac15c82e305ca0e340bd4015804e0f8c02f83b906a2000400a83ab07ee084c0f2807500dd00561e7801d06a2000403083bb03ca0ef40e8801500f201fc09c821903160f0412980a5049e056c1ae80b0802b0d4400083bb03ca007409b83c1002a1004045812102460a1c175807585ca06c40c880750575029613e83a681330c0416480010799022e06a82830161018601483cf00870b9c021402986a2020a013c05f07c6049c1da8061025202ac01382f50052020e00083ba80530b9c0ee81a304ed009e173812900aa04dc18082f50002009c1e483c70796046416b81e505d60b7413b8295034a022410a80290421009e17a8301004d01be1d6804383ca0bac13b828504fe0c2a013c00102520ecc1d483c1077a0eec1df82d701ca009c04583c2804f04ac096812502b6074400e824f00860c84198835502d605b40a1802701ae020c1cd4027804e0d8c0c74043824a056c10e8291070a01bc11e809d05f2070c07a40098372004c0218008811707941b0406185ce07ea02fc3a500be04dc06682ff078a0cdc1ef405f874a03141e08101026e0bfc1e280cd00be094a00ac10b01320bcc00a82ee80bf04dc11780fb07520ecc09480cd0146015c02f83bd014a0ed41528343065e022c1dc826703d6064c0308174814b0b9c05282eb01aa09cc0dd405f85aa073402f83d8818b03141dd40cd83da08ba065c2d304b5031600082cb07ce0e92061c279045502ce00082cb015703e41d94097859e025a053c2d1055d025e125817681170b44045402180420e1a037c2cd065501a6173835280af03cc1af4011830e004201cc23901dd00061e780010072015c1f183690786094c16980f30166032a02bc23b000200e41318229079e069c1c7816507c607d41b48181080a025c1c6815303d202dc135403987820b0c1e783e3000201bc055810104d203e41b683a507660ef40eb8129009a066402b83a70802046408583b505be036c1fd80a7073e0d04110820d041e0d2c1e9810907b600e4020806880af075c03f803f00ae0f6a055c3b9078607a41c9406f879e0f8c00081a7047601bc134836d02ca02ac1dc81e9032609ac0298171056206240ab40ab879e0004134836d01f2075c1d983bd009a072c1bb8371068e0f4c1fd83db076a00fc1f240a781b60aba052c3d1020901be00081010749000600083a880db0b9c08b82ee80cf01541554001879e00040f48375055500560d88289021900061e783e3034e005400083b907c6069c1f883c100ce042c2004067814a0ed409382df05d201b413e83af074e019c1c4406d824e0b7c0a2824f003a075c1e7821301aa024c058833106660ce419a83d307020d641a78201046605bc09d81a905f609ec0418365031d019e0a2824f003a075c09b806d007e0e8c091832106460c9c061834907a60e0418b81b300ce01bc0b782ad014e09bc08340a5828a093c0eb82e702320e9c01f83a306460f4c1c083eb05c1026608581190222041200ac40104ba0a041c7840502c208dc11a801502a605e40c880cf08360a6c11f80c5014a0262000c3cf07c6069c1d281ed0002097414082dd080a0ec2000c3e3079e07b41b083c307ce0ee412683c10586051400080ab02160e241d74001849a028c09482c3028a087405583af050e0bc41da82df01b60a941a0834306960e04071832f020e0dcc118814b02ee0334137809100010f9e07d83b28157087406a8093071602aa082c10505390f9608c83a687c70bfc1e2438d82f2033a1bac35f032607a4133817500c20fd2155c1e906be00c212fc1c1077901be11582e105560aa403781088303097c140818084d709ac1f24369850210141f6422d843a092c11642278586089a14ec2ef05ce0da2113c24f0719060611a82b903f505fe180822682fb05fc0c0817c845f0efc18083b682fb08bc14e8232814f05f4053427d82421002129c3610785048609083ae847f05840024177814608fa0aac0a30549052e04a814a814f05dc13e408b81460caa037c06f035900460088154800b0b4c1298223014e091c002808b06e9052e0a5823087b70b0c1f34265829e09940b9438784d60e1a1e8c117075d0e1e0ca8174861f0e1c0a2830e822304441d3410d876a04341d7438d828a0e041e9838d08190f3e18083be844f0bfc1e840a5844e) (ReplayFast.packedGroup 6 0x841e0824906420c8c19f81550019000e00083b7075e036401083c10586003c003801b04d20ea400583a5003a092416383a70236019407b8401027e0ecc1e282db024a028c0218003067e0e140308037002e06d401c833300960a3c057802f0631003e003801b04d20ea400583a5003a00841e0821d04920b1c0b38001076e009c1de80f705b60ecc00983bb07e2003c0e980230236024404a8401078a07fc00f8061067e0e140c6801707ae0a3c203400f80160e9400d8269075200841e0800700020edc17e8093001e0f12013c00b004e0e9200dc01b00160e9200dc001076e03dc1d98007005a00cc00d83bc80670b5403f402d80aa00041db80f7076600841e0821d000e09241638167004e0ef400980fd07760fc41d481d3003a008c04983af0236036420083c503fe007c03083850316107c1eb402780020edc07b83b3000e006e0e0801a804300840298024804300041db80f70766001c01083df01fa0b541d480ff077a01441d2402180020edc07b83b3000e01bc03483a5077a014400d401186ee00441a383fb0769001600083b7000a006e07e83a8800b00b400381d7076a008419180050586002404983af00da00561e281ff006d0016003802d00420c9c18b8321070a007405481d7034e039c0b383c1002a063400d824d000a05640b4814100ae009617e83c4803702a4073816700360564002831f01460bdc18e40158782001c016802106460f4c19083a1076a00541de82d503ae00041db8033004a051c0d78026804b0ed400a83bd05aa00b4003802106420e841e0803306460f4c19281d700020edc02f8025033a104c1e2811505ce020a02fc2cb01de03ac15180390542037c06e80a100e607541ce8307065a01aa019c2cb008200f401280ef01d60c7c153809d048200cc10581c4804b0b2c09a81f304820a5a010c01d03ae0b2c010805900f6010401e824101d60094078402d805a0ed2006c38107a600041db800703ae0b0c0a2831b04020954049805f001a0f12016c00700020edc00a83bd01fa0ea403482d500560f1416083df0782000c00bc2c1000e00740eb803700c20c8c02d8253005a005a00ac00703ae0b2c00083b70332018c00881bf0396081c0138001076e069c0038167037a058407e80e7000a0fc41d4801d0332075c1e08145080600fc1d38065007a010412782cb00320dac18b801502dd004600083b700c6001c0eb82cb01ce0ddc1b8831507a601c41e28011074e019407e83a9003a014402c83c1008200f4127801880e3000401583b680c700041db82fd004f00ac1e2400780020edc1dc8007004e079c0f08063074a0eec1de820900e20ecc17e804d069a0f141bb834707f600ac1da4071800203dc1db4037849e075c0a283d307020c6c01b4061803a093c0eb814500ee05bc1ab83d307020c6c02f4003803a093c0eb8145040608141d3806500ea062c0b7835707a60e0418d805f060a000a021c01d049e075c0a28355003e05bc102818b074e019403a401f849e075c0a2836706fe007c01bc05f0359009e1dc81ef000d00660a282c1033206b4101800306fe0e0c1488359037e05bc1038015831601e2007c08507060c4c1ea8087074d00361d7811d0539002e00080ff076d001e01383b907f203dc1d980fd075203fc1d2826705620b1416a804501920ef4007804d00e2073c10480070782003400583bb06ee0c541a38019002d001e01b8343000e005201bc24b0412073c02680a301e20c7c0218377062a0cec00c8037004b08e40f94007849608240e7804d01460d041a1834506960e04188832906b600dc00c81bf053e0ab417b82fd078a00941f983af074e08b4003827300c1005e05182cf01e20c7c06e8133026a07cc00b839080170e94005834d077500ee00e81d7049e05140b383bd02c20664026803b08060274020803d01d60d041e98381035a080c0014089876e021e08f840080bf0aa40ce80c30005014605481bd02ce0704028806700bd021610e82490731013e0d0804f037d020e0fa82ec80870ab407481be807308e401c80ed0092027c1814037812a02b2019c033006e010a00ac32f012d003e0b88175002a003a03fc06905b9014e0fd82e305ca05ec01383ff0572014c019823503060bcc09e829a80070afc0014007821e001a00dc1d9003500860ec802080fb084c0f84079842e0efa03ac219077d01c60c983be80df07b41df406983be0efa033c1e5077d019604383be80c707a41df406180d20ed2013c001076d001e003802680bb017402c807d080d006e00d8416804f043c01340158476005202fc23f0785001600283c280af0c241e1405384760e32028c3e10785011616983c2808709141e1403b848e0f0a01bc223078500d611d8162806709441e1403184ae0f0a015c2e7022a0bba014c30d01460142013c2df02120ff403180650175009608e83e8804708740a282c3049e0e2c1b740218036021402d4009849e0c6c161838107a6089c1ca803d0011007e020837a802b00cc015819503b5004e01d81dd06c2058a004c1fd03ee06ac0044011807e0b0404d4009843e08c2003c0e10179000e001821f046209d4115400383f2066a000c003000e09b419e8003000209640144001800200a400480130006079c00a8006801305fc001802903ce0594003800904ca00440f3801584da))) (q (ReplayFast.packedGroup 4 0xf401f800f069a083400982df01b604c400880a70126086c08d803b08020f12009c00304a600041db80ff000e059c00681a7037a01f41d2802107820b0c07e83a9003a03dc1d9804d039205140cc8403007e0e9c032803d00820b2c12783b5000a00ac1a083c507a60062008c199009a0b0c16f80db02620fec0538341043e0f4c1c0817d0359003e00083b701ee0ecc07f83a5009a0044006c00700020edc00180fd075203fc1d2801d01ee0ecc1658253039200841e083bb00ce07741de8209009a0034007805b01020e9c0448024801f024c127832106460c9c14883810622013c0df808f053e0aa40cf8243029208c2006c001076e000c07b83b301fe0e9412981dd077a0134033800701fa0ea400e81c9075e003402d8321067e0fec1da806d00490036001825300ce00041db80ff074a020408d800b88020092001c00702ce00041db801b04d20ea400583a500060eec07b83b30026097a001c01b04d20ea401083c1001a024c001400d800e00841e0800b074a006c13483a9003a00041db80f700460eca001c01b04d20ea401083c101220254001800b074a00fc01083c10586001c0eb801b04d20ea400e8167006a00041db80f705b60b641d981c1077a003402c805d008e0a3c0e38097032e0c3a006c00b074a006c13483a9000e) (q (ReplayFast.packedGroup 3 0xf04001825301fa072407b83a901fe0ecc1d2801d001a0b0c00783bd00d2074c002804b0092002c00880090126046c0094011828a0b2c127834106ae0a9409780bf072e00a2005c001076e000c07e83a9001a001c01083c101fe0e94129800f077a01a40e983a7076a044c005400580020edc00180fd075200340038021078203fc1d28253001e0ef403481d3074e0b0c07b83b3039200441da800502260d04009c4010029004600e83fb06f20d041a18041007a002418b809102ba02fa007c00700420f040068145058600041db800301fa0ea407f83a5003a093c01880f70766094c0e48045037a01340cc84030082) (ReplayFast.packedGroup 0 0x41db80070042))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570482 : (runProg 5 (evenMask 217) (s1570482,get4 s1570482 0) p1570482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  intro h26 h60 h63 h64 h90 h92 h110 h120 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1570482 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2342,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z771,(R u120 Z2790 120),Z771,Z771⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u64 (R u63 Z3274 63) 64),(R u124 (R u92 Z1440 92) 124),(R u124 (R u92 Z1440 92) 124)⟩,⟨(R u37 Z1913 37),Z3776,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z186,(R u57 Z2497 57),Z186,Z186⟩,⟨Z922,(R u57 Z2918 57),Z922,Z922⟩,⟨Z1546,Z3432,Z1546,Z1546⟩,⟨(R u57 Z2080 57),Z3880,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨Z455,Z2618,Z455,Z455⟩,⟨(R Z1075 u69 69),(R u57 Z2952 57),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1712,Z3574,Z1712,Z1712⟩,⟨Z2194,(R (R Z4028 u26 26) u90 90),Z2194,Z2194⟩⟩,⟨⟨(R u92 Z589 92),(R u124 Z2687 124),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u57 Z1253 57),(R u57 Z3124 57),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3668,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,(R u124 Z2257 124)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u63 Z2388 63),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z805,Z2799,Z805,Z805⟩,⟨Z1470,Z3325,Z1470,Z1470⟩,⟨(R u101 Z1941 101),Z3789,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u71 Z320 71),Z2541,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z970,(R u57 Z2926 57),Z970,Z970⟩,⟨(R u63 Z1560 63),Z3437,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2126,(R (R Z3981 u26 26) u90 90),Z2126,Z2126⟩⟩,⟨⟨Z496,Z2650,Z496,Z496⟩,⟨Z1124,(R u63 (R u57 Z3011 57) 63),Z1124,Z1124⟩,⟨Z1728,Z3589,Z1728,Z1728⟩,⟨Z2223,Z4105,Z2223,Z2223⟩⟩,⟨⟨(R Z621 u5 5),(R u124 (R u120 Z2691 120) 124),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1353,Z3158,Z1353,Z1353⟩,⟨Z1840,Z3708,Z1840,Z1840⟩,(R u124 Z2266 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2434 u103 103) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z868,(R u120 Z2833 120),Z868,Z868⟩,⟨Z1514,Z3335,Z1514,Z1514⟩,⟨(R u120 Z2051 120),Z3833,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨(R u71 Z365 71),Z2565,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z996 u28 28),(R u121 Z2935 121),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u63 Z1566 63),Z3508,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2140,Z4001,Z2140,Z2140⟩⟩,⟨⟨(R Z519 u3 3),(R u120 Z2674 120),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u71 Z1171 71),(R u57 Z3015 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1755,Z3620,Z1755,Z1755⟩,⟨Z2232,Z4151,Z2232,Z2232⟩⟩,⟨⟨Z690,(R u101 Z2729 101),Z690,Z690⟩,⟨(R Z1365 u28 28),(R (R Z3209 u110 110) u122 122),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z1865,Z3718,Z1865,Z1865⟩,Z2271⟩⟩,⟨⟨⟨Z158,(R (R Z2487 u110 110) u128 128),Z158,Z158⟩,⟨(R Z911 u90 90),(R (R u120 Z2910 120) u128 128),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1536,Z3384,Z1536,Z1536⟩,⟨(R u57 Z2067 57),Z3861,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z2591 u122 122),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1013 92),(R u121 Z2939 121),(R u92 Z1013 92),(R u92 Z1013 92)⟩,⟨(R u64 Z1626 64),Z3514,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2166 u110 110) u122 122),(R (R Z4022 u26 26) u90 90),(R (R Z2166 u110 110) u122 122),(R (R Z2166 u110 110) u122 122)⟩⟩,⟨⟨(R Z570 u28 28),(R u124 Z2681 124),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u120 Z1223 120),(R u124 (R u92 Z3087 92) 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1765,Z3656,Z1765,Z1765⟩,Z2241⟩,⟨⟨Z758,Z2770,Z758,Z758⟩,⟨(R u124 (R u92 Z1429 92) 124),(R u63 Z3231 63),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,⟨(R u101 Z1892 101),Z3733,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2346,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z775,(R u120 Z2791 120),Z775,Z775⟩,⟨(R u92 (R Z1441 u90 90) 92),Z3319,(R u92 (R Z1441 u90 90) 92),(R u92 (R Z1441 u90 90) 92)⟩,⟨(R u101 Z1932 101),Z3782,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R Z188 u67 67),(R u121 Z2516 121),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z926,(R u57 Z2921 57),Z926,Z926⟩,⟨(R Z1547 u90 90),Z3433,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2093 121),Z3881,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z473,Z2641,Z473,Z473⟩,⟨Z1076,(R u57 Z2954 57),Z1076,Z1076⟩,⟨Z1724,Z3577,Z1724,Z1724⟩,⟨Z2195,(R (R Z4029 u26 26) u90 90),Z2195,Z2195⟩⟩,⟨⟨Z602,(R u124 Z2688 124),Z602,Z602⟩,⟨(R u57 Z1254 57),(R u121 Z3136 121),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3689,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,Z2260⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z2392 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),Z2804,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1500,Z3327,Z1500,Z1500⟩,⟨Z2011,Z3816,Z2011,Z2011⟩⟩,⟨⟨(R u71 Z321 71),Z2562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z992 u28 28),(R u57 Z2927 57),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u63 Z1562 63),Z3439,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2135,Z3990,Z2135,Z2135⟩⟩,⟨⟨Z499,Z2651,Z499,Z499⟩,⟨Z1125,(R u63 (R u57 Z3012 57) 63),Z1125,Z1125⟩,⟨Z1732,Z3591,Z1732,Z1732⟩,⟨Z2225,Z4107,Z2225,Z2225⟩⟩,⟨⟨(R Z624 u5 5),(R u120 Z2692 120),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R Z1362 u28 28),(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z1842,Z3712,Z1842,Z1842⟩,Z2267⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2435,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z877,(R (R Z2858 u103 103) u127 127),Z877,Z877⟩,⟨Z1529,Z3337,Z1529,Z1529⟩,⟨(R u120 Z2054 120),Z3835,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨(R u71 Z366 71),Z2567,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z998 92),(R u121 Z2936 121),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u63 Z1571 63),Z3509,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2141,(R (R Z4017 u26 26) u90 90),Z2141,Z2141⟩⟩,⟨⟨(R Z540 u67 67),(R u124 Z2675 124),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u71 Z1174 71),(R u124 (R u121 Z3027 121) 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1760 u97 97),Z3651,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2234⟩,⟨⟨Z728,Z2753,Z728,Z728⟩,⟨(R Z1366 u28 28),(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z1868,Z3721,Z1868,Z1868⟩,(R u37 Z2278 37)⟩⟩,⟨⟨⟨Z159,Z2488,Z159,Z159⟩,⟨(R Z914 u90 90),(R (R u120 Z2911 120) u128 128),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1540,Z3386,Z1540,Z1540⟩,⟨(R u57 Z2070 57),Z3866,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨(R u65 Z415 65),Z2594,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1025,(R u121 Z2940 121),Z1025,Z1025⟩,⟨(R Z1627 u28 28),Z3515,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R Z2167 u122 122),(R (R Z4025 u26 26) u90 90),(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨(R Z571 u28 28),(R u124 Z2682 124),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u57 Z1248 57),(R u124 (R u92 Z3098 92) 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1773,Z3658,Z1773,Z1773⟩,Z2250⟩,⟨⟨Z765,Z2772,Z765,Z765⟩,⟨(R u124 (R u92 Z1430 92) 124),(R u63 Z3237 63),(R u124 (R u92 Z1430 92) 124),(R u124 (R u92 Z1430 92) 124)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3756,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,Z2336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2348,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,(R u120 Z2793 120),Z776,Z776⟩,⟨Z1447,Z3321,Z1447,Z1447⟩,⟨(R u101 Z1937 101),Z3784,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z2525 121),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z958,(R u57 Z2922 57),Z958,Z958⟩,⟨Z1553,Z3434,Z1553,Z1553⟩,⟨(R u121 Z2096 121),(R (R Z3942 u26 26) u90 90),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R Z487 u90 90),Z2642,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1113,Z2999,Z1113,Z1113⟩,⟨Z1726,Z3578,Z1726,Z1726⟩,⟨Z2217,(R (R Z4032 u26 26) u90 90),Z2217,Z2217⟩⟩,⟨⟨Z605,Z2689,Z605,Z605⟩,⟨(R u121 Z1274 121),(R u121 Z3137 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3690,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u124 Z2261 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z2394 63),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,Z2806,Z859,Z859⟩,⟨Z1502,Z3328,Z1502,Z1502⟩,⟨Z2029,Z3823,Z2029,Z2029⟩⟩,⟨⟨(R u7 Z343 7),Z2563,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z994 u28 28),(R u57 Z2928 57),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u63 Z1563 63),Z3445,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2138,Z3992,Z2138,Z2138⟩⟩,⟨⟨Z503,Z2657,Z503,Z503⟩,⟨(R u7 Z1145 7),(R u57 Z3013 57),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1749,Z3613,Z1749,Z1749⟩,⟨Z2227,Z4133,Z2227,Z2227⟩⟩,⟨⟨Z652,(R u124 Z2693 124),Z652,Z652⟩,⟨(R Z1363 u28 28),(R (R Z3206 u122 122) u128 128),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z1843,Z3713,Z1843,Z1843⟩,(R u124 Z2268 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2482 u110 110) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z880,(R u120 Z2897 120),Z880,Z880⟩,⟨Z1530,Z3339,Z1530,Z1530⟩,⟨(R u120 Z2056 120),Z3841,(R u120 Z2056 120),(R u120 Z2056 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z2588 u122 122),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1004 92),(R u121 Z2937 121),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u63 Z1572 63),Z3510,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2143,(R (R Z4018 u26 26) u90 90),Z2143,Z2143⟩⟩,⟨⟨Z546,Z2677,Z546,Z546⟩,⟨Z1193,(R u124 (R u121 Z3028 121) 124),Z1193,Z1193⟩,⟨(R Z1761 u97 97),Z3652,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2236⟩,⟨⟨(R u71 Z740 71),Z2758,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1393,(R u64 (R u63 Z3218 63) 64),Z1393,Z1393⟩,⟨Z1869,Z3722,Z1869,Z1869⟩,Z2299⟩⟩,⟨⟨⟨Z161,(R u57 Z2490 57),Z161,Z161⟩,⟨Z917,(R u57 Z2916 57),Z917,Z917⟩,⟨Z1541,Z3390,Z1541,Z1541⟩,⟨(R u57 Z2074 57),Z3868,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z444,Z2615,Z444,Z444⟩,⟨Z1028,(R u121 Z2942 121),Z1028,Z1028⟩,⟨(R u92 Z1643 92),Z3524,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2170,(R (R Z4026 u26 26) u90 90),Z2170,Z2170⟩⟩,⟨⟨(R Z572 u28 28),(R u124 (R u120 Z2684 120) 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u57 Z1250 57),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z3660,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩,(R u124 Z2252 124)⟩,⟨⟨Z769,(R Z2777 u56 56),Z769,Z769⟩,⟨(R u124 (R u92 Z1438 92) 124),(R u64 (R u63 Z3267 63) 64),(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,⟨(R u37 Z1908 37),Z3763,(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,(R u120 Z2794 120),Z800,Z800⟩,⟨Z1469,Z3322,Z1469,Z1469⟩,⟨(R u101 Z1938 101),Z3786,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z2529 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z964 u67 67),(R u57 Z2925 57),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u63 Z1557 63),Z3436,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2117,(R (R Z3962 u26 26) u90 90),Z2117,Z2117⟩⟩,⟨⟨Z493,Z2644,Z493,Z493⟩,⟨Z1123,(R u63 (R u57 Z3010 57) 63),Z1123,Z1123⟩,⟨Z1727,Z3579,Z1727,Z1727⟩,⟨Z2220,Z4038,Z2220,Z2220⟩⟩,⟨⟨Z609,(R u124 (R u120 Z2690 120) 124),Z609,Z609⟩,⟨Z1341,(R u121 Z3138 121),Z1341,Z1341⟩,⟨Z1818,Z3707,Z1818,Z1818⟩,(R u124 Z2263 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z2401 63),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z865,(R u63 Z2824 63),Z865,Z865⟩,⟨Z1508,Z3331,Z1508,Z1508⟩,⟨(R (R Z2035 u39 39) u56 56),Z3830,(R (R Z2035 u39 39) u56 56),(R (R Z2035 u39 39) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z2564,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z995 u28 28),(R u57 Z2929 57),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1564,Z3463,Z1564,Z1564⟩,⟨Z2139,(R (R Z3999 u26 26) u90 90),Z2139,Z2139⟩⟩,⟨⟨Z509,Z2663,Z509,Z509⟩,⟨(R u71 Z1165 71),(R u57 Z3014 57),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1752,Z3616,Z1752,Z1752⟩,⟨Z2230,Z4140,Z2230,Z2230⟩⟩,⟨⟨Z659,(R u37 Z2710 37),Z659,Z659⟩,⟨(R Z1364 u28 28),(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z1844,Z3716,Z1844,Z1844⟩,(R u124 Z2269 124)⟩⟩,⟨⟨⟨Z155,(R (R Z2485 u110 110) u128 128),Z155,Z155⟩,⟨Z906,(R (R u120 Z2906 120) u128 128),Z906,Z906⟩,⟨Z1535,Z3382,Z1535,Z1535⟩,⟨Z2064,Z3854,Z2064,Z2064⟩⟩,⟨⟨(R u71 Z368 71),(R Z2589 u122 122),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 Z1010 92),(R u121 Z2938 121),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z1606,Z3512,Z1606,Z1606⟩,⟨(R (R Z2164 u110 110) u122 122),(R (R Z4019 u26 26) u90 90),(R (R Z2164 u110 110) u122 122),(R (R Z2164 u110 110) u122 122)⟩⟩,⟨⟨(R Z569 u28 28),(R u124 (R u120 Z2678 120) 124),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1199,(R u124 (R u121 Z3029 121) 124),Z1199,Z1199⟩,⟨(R Z1763 u97 97),Z3653,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2238⟩,⟨⟨(R u71 Z749 71),Z2760,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R u64 (R u63 Z3220 63) 64),(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3724,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,Z2330⟩⟩,⟨⟨⟨Z183,(R u57 Z2493 57),Z183,Z183⟩,⟨Z919,(R u57 Z2917 57),Z919,Z919⟩,⟨Z1542,Z3427,Z1542,Z1542⟩,⟨(R u57 Z2076 57),Z3875,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z453,Z2616,Z453,Z453⟩,⟨(R Z1046 u5 5),(R u57 Z2951 57),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1656 u128 128),Z3572,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2193,(R (R Z4027 u26 26) u90 90),Z2193,Z2193⟩⟩,⟨⟨(R u92 Z575 92),(R u120 Z2686 120),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u57 Z1251 57),(R u63 (R u57 Z3118 57) 63),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1799,Z3665,Z1799,Z1799⟩,(R u124 Z2255 124)⟩,⟨⟨Z770,(R u120 Z2781 120),Z770,Z770⟩,⟨(R u124 (R u92 Z1439 92) 124),(R u64 (R u63 Z3268 63) 64),(R u124 (R u92 Z1439 92) 124),(R u124 (R u92 Z1439 92) 124)⟩,⟨(R u37 Z1910 37),Z3775,(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2341⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1570482 ok1570482)
