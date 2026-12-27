import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131955623329876) (lf 286739) (lf 286739)) (lf 132503030833321) (lf 139103053652125) (lf 3195197)) (node (lf 46732801187861) (lf 8389140525) (lf 7584161893) (lf 3219847)) (node (lf 53328528744465) (lf 125358017413317) (lf 69826438291503) (lf 102265050841116)) (node (lf 6789194545579406164104) (lf 6107603027) (lf 2089087) (lf 12214460470))) (node (node (node (lf 22541666164741) (lf 138553766936676) (lf 22541666164741) (lf 22541666164741)) (lf 3691405331) (lf 140202699612375) (lf 3195211)) (node (lf 117658348609670) (lf 69823216705591) (lf 1049465172316979368) (lf 11543830572)) (node (lf 11476983971) (lf 745551) (lf 62129856946225) (lf 100066832859176)) (node (lf 1417261) (lf 122060220711062) (lf 3285391) (lf 125356808634426))) (node (node (lf 9961593105864873607174) (lf 104465954168982) (lf 1892581) (lf 3391845)) (node (lf 88521223348365) (lf 105015911309471) (lf 62129722662989) (lf 15033491552)) (node (lf 99517145063587) (lf 14027432077) (lf 1007735) (lf 100067101294636)) (node (lf 4228243495) (lf 1794139) (lf 3326223) (lf 139650862661696))) (node (node (lf 10805715081) (lf 104466155389082) (lf 13208400242012188368966) (lf 3441009)) (node (lf 10805829783) (lf 106115624272032) (lf 132507057627309) (lf 548888)) (node (lf 56628540203047) (lf 1712209) (lf 8389615723) (lf 105565196386356)) (node (lf 26941055115281) (lf 105180088500219139439820828) (lf 3375401) (lf 14227767375)))) (node (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 106114751733905) (lf 1826911) (lf 3277119)) (node (lf 14228357269) (lf 8389042205) (lf 7047258153) (lf 3359103)) (node (lf 123705863954589) (lf 98530627489893313900199942) (lf 132507192090855) (lf 10469629980)) (node (lf 8560118009301034107016) (lf 1744981) (lf 14093884496544365527102) (lf 123157516910646))) (node (node (node (lf 110512261177481) (lf 139653412798566) (lf 110512261177481) (lf 110512261177481)) (lf 101167217803412) (lf 1843297) (lf 3178833)) (node (lf 10404368998033204142098) (lf 69823216672799) (lf 16040960235) (lf 12214919222)) (node (lf 24741763391523) (lf 1794253) (lf 13577312605488242360368) (lf 109962437656616)) (node (lf 97318390292621) (lf 712789) (lf 3416479) (lf 139650460008506))) (node (node (lf 1433759) (lf 101717107974313) (lf 1892515) (lf 3359079)) (node (lf 990879889489084556) (lf 140200551833775) (lf 68726792429645) (lf 16107233392)) (node (lf 99517413531813) (lf 15906611405) (lf 1666398940255895602) (lf 11543371820)) (node (lf 12819243183) (lf 14967070875) (lf 3490067) (lf 16912449603))) (node (node (lf 14027071633) (lf 4362559517) (lf 131407277777095) (lf 3359091)) (node (lf 12819095707) (lf 565315) (lf 139104127393965) (lf 14227767320)) (node (lf 100617059377319) (lf 101553310987325458780586000) (lf 8523833435) (lf 116560312827956)) (node (lf 62126769446953) (lf 139103053766869) (lf 3260715) (lf 15301640271)))) (node (node (node (node (lf 188423) (lf 139652339056726) (lf 188423) (lf 188423)) (lf 8855234388183685070992) (lf 69825364418591) (lf 3440961)) (node (lf 30238247673875) (lf 1564735) (lf 62129453998121) (lf 3473791)) (node (lf 123708011454621) (lf 44535120437257) (lf 140203907735727) (lf 123155772080156)) (node (lf 102815948431523) (lf 121510330671253) (lf 17114710206) (lf 138550679928886))) (node (node (lf 112711552966797) (lf 1499191) (lf 123710025212065) (lf 3227987)) (node (lf 119857371906203) (lf 106115691405471) (lf 16040943787) (lf 12886007872)) (node (lf 55528357437477) (lf 128657491869900) (lf 132507192107185) (lf 117659019165736)) (node (lf 792728653582860428) (lf 794709) (lf 3211529) (lf 13893107776))) (node (node (lf 3288473609) (lf 105565532897448) (lf 1603340847951945796) (lf 3539303)) (node (lf 4228128799) (lf 1581121) (lf 132507057873069) (lf 17046757502)) (node (lf 1026915284316102818) (lf 663631) (lf 974903) (lf 123156845821996)) (node (lf 16040452267) (lf 68725718605909) (lf 3522847) (lf 116561655005256))) (node (node (lf 82814444134824463330082835) (lf 8389091381) (lf 62129454243941) (lf 3375481)) (node (lf 14966841503) (lf 55531042054213) (lf 1957999) (lf 15435874328)) (node (lf 26940786663461) (lf 123709085556881) (lf 8389501021) (lf 126455917625396)) (node (lf 97318524526761) (lf 139103322218709) (lf 3522869) (lf 16912449615)))) (node (node (node (node (lf 1237127) (lf 138553498501216) (lf 1237127) (lf 1237127)) (lf 3557187619) (lf 123710025195679) (lf 3178821)) (node (lf 47832447049751) (lf 69823350956079) (lf 128108608430249) (lf 10470088732)) (node (lf 2885984291) (lf 936859236700815496) (lf 9372026984762366017742) (lf 138548935098396)) (node (lf 129205167055019) (lf 14295793812) (lf 3162371) (lf 13893058618))) (node (node (lf 385041) (lf 11437512780695877238806) (lf 123709958095008) (lf 3318163)) (node (lf 88521223397517) (lf 140200686117047) (lf 68727060930667) (lf 14227767303)) (node (lf 55528894275589) (lf 7315628109) (lf 8892402629997261095088) (lf 131952670539816)) (node (lf 1062946280693858444) (lf 696345) (lf 3211535) (lf 125357211287616))) (node (node (lf 82209907429036952849055752) (lf 105015911211163) (lf 13134568226422339960868) (lf 3285391)) (node (lf 6375596055) (lf 106115691389089) (lf 139104396091621) (lf 12080021528)) (node (lf 30239724216359) (lf 1712335) (lf 7986798647) (lf 138550008840236)) (node (lf 1450033) (lf 68725987057693) (lf 3227941) (lf 126457259802696))) (node (node (lf 46732801122323) (lf 4362510381) (lf 62129454243881) (lf 3473785)) (node (lf 53328528793625) (lf 117111747322053) (lf 69826572574823) (lf 92369446043676)) (node (lf 10920940892388331913224) (lf 132505178546321) (lf 2072796) (lf 102266795671606)) (node (lf 132503030849705) (lf 139103322218653) (lf 3473719) (lf 117661971955796))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751766673) (lf 9298167940976811344076) (lf 3244349)) (node (lf 46732801122309) (lf 8389140509) (lf 62129454227529) (lf 3391869)) (node (lf 53330676293657) (lf 125358554316997) (lf 110620845065368920025317422) (lf 105563585773596)) (node (lf 8560118009301034123428) (lf 5704933395) (lf 14093884496544902529118) (lf 13893025846))) (node (node (node (lf 22541666230281) (lf 139653278580836) (lf 22541666230281) (lf 22541666230281)) (lf 1482805) (lf 140202699579551) (lf 3244363)) (node (lf 18143619768329) (lf 69823216705583) (lf 7449976939) (lf 12080021511)) (node (lf 1368227) (lf 876623) (lf 13577312605488510992464) (lf 102265856147496)) (node (lf 3288703013) (lf 14899929238) (lf 3293443) (lf 126456320278586))) (node (node (lf 1302673) (lf 101167352037526) (lf 1925349) (lf 3424613)) (node (lf 121506572181645) (lf 140200551866551) (lf 62129722662957) (lf 15301640199)) (node (lf 99517413499043) (lf 14832738501) (lf 974899) (lf 102266124582956)) (node (lf 7449468967) (lf 6376104027) (lf 3490065) (lf 14227767363))) (node (node (lf 11879456905) (lf 12550750362) (lf 13208400242012188368934) (lf 3457393)) (node (lf 12819112095) (lf 106115624206496) (lf 139104127590605) (lf 13422362648)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 8389615707) (lf 109963242962996)) (node (lf 62125695672361) (lf 123709890978005) (lf 3408169) (lf 14228774996)))) (node (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 132504104607913) (lf 69825498701915) (lf 3350935)) (node (lf 14228553877) (lf 8388976669) (lf 57731139051561) (lf 3383707)) (node (lf 123708011454623) (lf 127008023060679) (lf 140203907735787) (lf 13892812828)) (node (lf 10994520702001000833058) (lf 51132995625029) (lf 14093884494345342271550) (lf 125356540198966))) (node (node (node (lf 109960827576454) (lf 138554572243056) (lf 109960827576454) (lf 109960827576454)) (lf 12349513892) (lf 53332555735073) (lf 3211601)) (node (lf 102815008792731) (lf 96111964126363120197550110) (lf 1941739) (lf 12482723847)) (node (lf 55528088969251) (lf 1925325) (lf 13577312604388730732592) (lf 11274936360)) (node (lf 130304007577771) (lf 794711) (lf 3449251) (lf 12885450816))) (node (node (lf 1695903) (lf 106115288719529) (lf 1925283) (lf 3408231)) (node (lf 990879889489035404) (lf 140200551833759) (lf 68726792429613) (lf 16912449543)) (node (lf 125905692598437) (lf 14832738445) (lf 1040503) (lf 13892943916)) (node (lf 16040468655) (lf 122060556427418) (lf 3277079) (lf 17046683715))) (node (node (lf 14027202705) (lf 8389140539) (lf 16040911047) (lf 3391859)) (node (lf 14966579355) (lf 581699) (lf 9298240007368016167116) (lf 14362001432)) (node (lf 127005875314855) (lf 123709085556937) (lf 8523833403) (lf 117659824472116)) (node (lf 62125695639569) (lf 121510733455517) (lf 3178801) (lf 15435874383)))) (node (node (node (node (lf 319495) (lf 125359358771296) (lf 319495) (lf 319495)) (lf 8855301943827497287824) (lf 105784551419033653416149022) (lf 3473729)) (node (lf 30238650343447) (lf 35738356244535) (lf 7047028777) (lf 196615)) (node (lf 123708011454609) (lf 114912455614661) (lf 140203773485287) (lf 125354795368476)) (node (lf 129204227498147) (lf 14765695172) (lf 17114579134) (lf 139650191573046))) (node (node (lf 112160656195725) (lf 11437260579116744491030) (lf 123710025113761) (lf 3277149)) (node (lf 119859250970779) (lf 140200686117051) (lf 1925291) (lf 13422878792)) (node (lf 55528894308389) (lf 1679437) (lf 132507057856721) (lf 123156577386536)) (node (lf 1062946280693907620) (lf 6510256153) (lf 3227913) (lf 116561118134336))) (node (node (lf 5435957257) (lf 105565532881064) (lf 1603340847951945764) (lf 3359083)) (node (lf 6375612447) (lf 4362592305) (lf 139104127639781) (lf 10469212184)) (node (lf 1026919682362613922) (lf 647239) (lf 8523800679) (lf 125355869110316)) (node (lf 16040452263) (lf 68725718605853) (lf 3178785) (lf 117661166649416))) (node (node (lf 1220629) (lf 3959791645) (lf 7047274597) (lf 3408249)) (node (lf 1318945) (lf 55531042086981) (lf 62129856929895) (lf 16107044888)) (node (lf 10920940892388331929636) (lf 132505178579089) (lf 1711436586065690716) (lf 131953475846196)) (node (lf 106114751783085) (lf 123709890928797) (lf 3359031) (lf 16913129596)))) (node (node (node (node (lf 1368199) (lf 139653010145376) (lf 1368199) (lf 1368199)) (lf 3557187603) (lf 140202833862871) (lf 3227973)) (node (lf 84023517438318590189256710) (lf 69823350956063) (lf 132506789388489) (lf 11274616839)) (node (lf 11208532131) (lf 1044949476249747592) (lf 8855513644349823500462) (lf 139648446742556)) (node (lf 129205167022243) (lf 120960574849172) (lf 3195139) (lf 116560715481146))) (node (node (lf 647185) (lf 11437512784544503480342) (lf 1013431976714698912) (lf 3342687)) (node (lf 86322065875085) (lf 140200686117039) (lf 68726792478821) (lf 14228185172)) (node (lf 88253503491431971867082756) (lf 14027432133) (lf 1085498367919390896) (lf 138549740404776)) (node (lf 3288719399) (lf 794697) (lf 3244303) (lf 126456722931776))) (node (node (lf 10805715085) (lf 104466155389082) (lf 15906676933) (lf 3309935)) (node (lf 6375858207) (lf 106115288670369) (lf 132507057823917) (lf 12214255640)) (node (lf 56628540153895) (lf 1695943) (lf 7986667575) (lf 139649520484396)) (node (lf 26941189365801) (lf 68725718556749) (lf 3309861) (lf 131954818023496))) (node (node (lf 29139004497941) (lf 4362510365) (lf 7047274569) (lf 3506553)) (node (lf 35736342732825) (lf 125907840344261) (lf 62129856897071) (lf 94568469331996)) (node (lf 97318121824393) (lf 132506252353681) (lf 16980476124) (lf 105565330604086)) (node (lf 132504104607919) (lf 139103053717709) (lf 3506487) (lf 123159530176596))))) (node (node (node (node (node (lf 1335431) (lf 139652204838996) (lf 1335431) (lf 1335431)) (lf 132504104607917) (lf 9298167940976811278492) (lf 3277117)) (node (lf 117110136348821) (lf 3557138461) (lf 62129454227497) (lf 3416479)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 110621361578709332567638062) (lf 10469531676)) (node (lf 8560081976655523119240) (lf 6107586579) (lf 14093884496544902529086) (lf 116560447045686))) (node (node (node (lf 40134926082057) (lf 131956831289446) (lf 40134926082057) (lf 40134926082057)) (lf 1387137825643986964) (lf 9371954918371161129118) (lf 3260747)) (node (lf 1677910025) (lf 69823216705567) (lf 7449960491) (lf 12080701492)) (node (lf 1400995) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 105564391079976)) (node (lf 7315267629) (lf 14430027926) (lf 3326211) (lf 131953878499386))) (node (node (lf 1433745) (lf 104465886920854) (lf 1876131) (lf 3457381)) (node (lf 720662262378037388) (lf 140200551866543) (lf 68727060930637) (lf 15301927012)) (node (lf 125905692565667) (lf 15906480325) (lf 1007699) (lf 105564659515436)) (node (lf 7449600047) (lf 14967087323) (lf 3358995) (lf 14362001475))) (node (node (lf 14026940553) (lf 4362559541) (lf 13208400238713586106406) (lf 3482023)) (node (lf 14966595743) (lf 869299194036617376) (lf 139104127590573) (lf 647192)) (node (lf 100616656707747) (lf 62128917192777) (lf 8389615675) (lf 12080242740)) (node (lf 62126769446957) (lf 139103322218715) (lf 3424553) (lf 14362001487)))) (node (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 132503030800529) (lf 69825498701855) (lf 3375425)) (node (lf 1237015) (lf 11658630516849915559964) (lf 7584161865) (lf 3408255)) (node (lf 106113677893777) (lf 1035941177416278150) (lf 140203907735783) (lf 116558702215196)) (node (lf 96218878664867) (lf 6241820741) (lf 140203773386943) (lf 126456051843126))) (node (node (node (lf 1155085) (lf 139654083887216) (lf 1155085) (lf 1155085)) (lf 12349513876) (lf 6510223393) (lf 3244369)) (node (lf 120409073885339) (lf 106115691405495) (lf 15906726059) (lf 12483354682)) (node (lf 29140078370853) (lf 1794255) (lf 132507192107241) (lf 13892911144)) (node (lf 95119232770189) (lf 712777) (lf 3547567) (lf 109964048269376))) (node (node (lf 927837191354318982) (lf 106115288703145) (lf 128658297356450) (lf 3424615)) (node (lf 1302559) (lf 9371810785588483047582) (lf 132507057873125) (lf 16912539772)) (node (lf 125906229469349) (lf 15906480269) (lf 974951) (lf 116559775957036)) (node (lf 11745452199) (lf 1810525) (lf 3195163) (lf 13422420040))) (node (node (lf 7674638256168252833928) (lf 3959857197) (lf 1071984270166769830) (lf 3539315)) (node (lf 12819095703) (lf 680003) (lf 8855504637150434525356) (lf 15033171992)) (node (lf 8486322024707295297670) (lf 132505178579145) (lf 2072701) (lf 123157382692916)) (node (lf 62126769446929) (lf 139103053766813) (lf 3391797) (lf 16107044943)))) (node (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (lf 3691421747) (lf 123710025195735) (lf 3522881)) (node (lf 47832447000599) (lf 69823350956091) (lf 132506789404873) (lf 1105944)) (node (lf 864779649745649808) (lf 110514274869385) (lf 140203773485231) (lf 126454307012636)) (node (lf 129205167038635) (lf 120960574849172) (lf 140203706269886) (lf 105565599039546))) (node (node (lf 112161729937549) (lf 11437512784544503578662) (lf 123709958095056) (lf 3211615)) (node (lf 1286173) (lf 106115691372719) (lf 1941613) (lf 1105999)) (node (lf 55528088969221) (lf 5436448837) (lf 1085498367919587536) (lf 125355600674856)) (node (lf 1062946280693907596) (lf 696393) (lf 3326217) (lf 117660629778496))) (node (node (lf 5436088337) (lf 1531963) (lf 13134568226422339960868) (lf 3441003)) (node (lf 2080595991) (lf 1441187619047604256) (lf 130307900350637) (lf 11274616856)) (node (lf 1368103) (lf 778319) (lf 8523800663) (lf 126455380754476)) (node (lf 16040583343) (lf 68725987057749) (lf 3244321) (lf 123158724870216))) (node (node (lf 29138736029715) (lf 8389091373) (lf 57731273498665) (lf 3424633)) (node (lf 35736342749213) (lf 55531042021381) (lf 69826572574827) (lf 16912449560)) (node (lf 10920940888539839889416) (lf 132506252353737) (lf 16980476124) (lf 138550545711156)) (node (lf 132503030849709) (lf 139103322218701) (lf 3408183) (lf 17046683727)))) (node (node (node (node (lf 1630343) (lf 126459138850916) (lf 1630343) (lf 1630343)) (lf 3959873587) (lf 123710025162911) (lf 3293509)) (node (lf 118209782210711) (lf 34638576148527) (lf 132506789388457) (lf 11275395112)) (node (lf 11476967587) (lf 1044949476249731208) (lf 9372022478413690945710) (lf 94569274638376)) (node (lf 1053937981860438178) (lf 52232641372183) (lf 3227907) (lf 117660227125306))) (node (node (lf 647199) (lf 105015777091735) (lf 123709957996704) (lf 3514795)) (node (lf 121506572230805) (lf 140200686117023) (lf 59930565189677) (lf 14362001415)) (node (lf 88255274414894044026257412) (lf 14832771277) (lf 1085498367650955440) (lf 139649252048936)) (node (lf 4228259887) (lf 794649) (lf 3260687) (lf 131954281152576))) (node (node (lf 11879456909) (lf 12752216234) (lf 1062977070777794724) (lf 3375473)) (node (lf 86441664369572614550798358) (lf 869299194036617376) (lf 139104396091597) (lf 12482723864)) (node (lf 30239724199971) (lf 1827023) (lf 25233899624) (lf 100067638165556)) (node (lf 62125695688745) (lf 68725718556701) (lf 3326245) (lf 138551887888456))) (node (node (lf 29138736029701) (lf 8389140533) (lf 7047274537) (lf 3539321)) (node (lf 35736342732817) (lf 125908377215173) (lf 69826572574767) (lf 98966515908636)) (node (lf 101716168319113) (lf 8855378520966094717072) (lf 16980476124) (lf 12214362166)) (node (lf 106114751766697) (lf 121510330736797) (lf 3522871) (lf 125358553464916))))) (node (node (node (node (node (lf 1327238) (lf 123159664394326) (lf 1327238) (lf 1327238)) (lf 132503030833297) (lf 9298154428528259072156) (lf 3326269)) (node (lf 12080873621) (lf 8389042221) (lf 7047258185) (lf 3441021)) (node (lf 106113677910173) (lf 56630687899719) (lf 110621361574202983892762670) (lf 109961632350236)) (node (lf 8560118009301034123400) (lf 102157552558725185994768402) (lf 14093884496544902398014) (lf 117659958689846))) (node (node (node (lf 79791760533807327459983364) (lf 138553901154406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716973625493) (lf 9371950412022486253726) (lf 3342667)) (node (lf 1269787) (lf 69823216672815) (lf 13355992209000642732074) (lf 12214255623)) (node (lf 1351717) (lf 1695949) (lf 111225344864161882050265136) (lf 11274838056)) (node (lf 7315234853) (lf 5839167561) (lf 3350935) (lf 138550948364346))) (node (node (lf 1302663) (lf 106115288719541) (lf 1925351) (lf 3539301)) (node (lf 990879889489084564) (lf 140200551866527) (lf 68727060930605) (lf 15436144742)) (node (lf 125906229436579) (lf 13758931085) (lf 1007667) (lf 109962706092076)) (node (lf 11879702695) (lf 14832853147) (lf 3424531) (lf 15301640259))) (node (node (lf 11879587985) (lf 4362559533) (lf 108203214782563847118569510) (lf 3539313)) (node (lf 10671579287) (lf 106115221553312) (lf 130307497500845) (lf 1695768)) (node (lf 127004935774371) (lf 62128917192721) (lf 8523833451) (lf 13893009460)) (node (lf 35737416572945) (lf 123709890977949) (lf 3522857) (lf 14362992726)))) (node (node (node (node (lf 73735) (lf 138552827412566) (lf 73735) (lf 73735)) (lf 132504104607889) (lf 69825364451415) (lf 3408193)) (node (lf 17044108140563) (lf 11658900732827557789724) (lf 7584161833) (lf 3441023)) (node (lf 123705863938193) (lf 1646665) (lf 132507192058031) (lf 117658213859356)) (node (lf 102816082665643) (lf 5704818709) (lf 17114710238) (lf 131953610063926))) (node (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 12148048020) (lf 123710025212113) (lf 3342673)) (node (lf 120409073901723) (lf 106115691405487) (lf 1958123) (lf 12885426183)) (node (lf 24741763391493) (lf 1925339) (lf 132507192107217) (lf 116559507521576)) (node (lf 130303739125901) (lf 712729) (lf 3178761) (lf 12885549120))) (node (node (lf 1187857) (lf 101717040857256) (lf 1876069) (lf 3457383)) (node (lf 2214846487) (lf 9371806279240076607646) (lf 139104396091627) (lf 17046683655)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 974935) (lf 117659287601196)) (node (lf 12819226795) (lf 68725987057755) (lf 3244315) (lf 13893173320))) (node (node (lf 5570224147) (lf 3959857181) (lf 1908841) (lf 3252619)) (node (lf 14966579351) (lf 1613893) (lf 9298226494919463764140) (lf 15301640216)) (node (lf 1384489) (lf 132506252353741) (lf 8389615709) (lf 125356405981236)) (node (lf 91880723694654925561987088) (lf 123709890928845) (lf 3473717) (lf 16107823216)))) (node (node (node (node (lf 1122439) (lf 131956428636256) (lf 1122439) (lf 1122439)) (lf 3959857203) (lf 140202833862875) (lf 3547567)) (node (lf 47832446984211) (lf 69823350956087) (lf 132506789404841) (lf 10469212167)) (node (lf 1335331) (lf 1044949476249747652) (lf 140203773452463) (lf 131951865233436)) (node (lf 102816082649251) (lf 14765695124) (lf 140203706269886) (lf 109963645616186))) (node (node (lf 253969) (lf 11437512784544503578646) (lf 1013431976714698912) (lf 3277151)) (node (lf 88521223397525) (lf 106115691372703) (lf 62129722712165) (lf 1695879)) (node (lf 55528894341157) (lf 6241755205) (lf 1085498367919587504) (lf 126455112319016)) (node (lf 1062944631225090188) (lf 5704851481) (lf 3162383) (lf 123158187999296))) (node (node (lf 5436219409) (lf 94905178124557991190806554) (lf 1603338648727093284) (lf 3211631)) (node (lf 6375596059) (lf 106115691389105) (lf 139104127639725) (lf 11543085080)) (node (lf 30239321546787) (lf 909391) (lf 8523800631) (lf 131952938975276)) (node (lf 8781505959783715651750) (lf 68725987057741) (lf 3326241) (lf 125357748158536))) (node (node (lf 46730922074131) (lf 8389091357) (lf 7584161895) (lf 3449251)) (node (lf 35736342749209) (lf 97926090784102505085681668) (lf 62129856929839) (lf 17046683672)) (node (lf 10920940892388331929608) (lf 123709085524113) (lf 2072812) (lf 139650057355316)) (node (lf 106114751783081) (lf 123709890863261) (lf 3424567) (lf 17047347326)))) (node (node (node (node (lf 22541129293829) (lf 131956697071716) (lf 22541129293829) (lf 22541129293829)) (lf 3691405347) (lf 140202833862815) (lf 3211591)) (node (lf 100066162565254) (lf 34638576148511) (lf 132506789159081) (lf 11543085063)) (node (lf 1351843) (lf 647245) (lf 1974385) (lf 98967321215016)) (node (lf 1053944579064422562) (lf 14899929286) (lf 3252619) (lf 123157785346106))) (node (node (lf 647215) (lf 104465954168998) (lf 123709823778976) (lf 3375461)) (node (lf 121506572230797) (lf 105015911309487) (lf 68727060930661) (lf 14362402902)) (node (lf 95119098552483) (lf 15906513101) (lf 1085497268139327664) (lf 98967589650476)) (node (lf 7449485359) (lf 598041) (lf 3293455) (lf 138551351017536))) (node (node (lf 14026940557) (lf 12752216218) (lf 1892455) (lf 3408241)) (node (lf 10805829787) (lf 106115624272048) (lf 139104396091565) (lf 12885426200)) (node (lf 56628540137507) (lf 1958095) (lf 8523849851) (lf 102266661453876)) (node (lf 62126769446959) (lf 68725718491165) (lf 3309863) (lf 139651399532616))) (node (node (lf 46732801155093) (lf 4362444829) (lf 57731273269289) (lf 3187075)) (node (lf 35736342700049) (lf 125908377247941) (lf 69826438324271) (lf 100066027552796)) (node (lf 128105521160357) (lf 5839167571) (lf 16980476124) (lf 109963377180726)) (node (lf 97318390276241) (lf 139103053717661) (lf 3359035) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26961a487b109aa0cc41f382890e0522b614389a50e8919d63bd88ad0cea0a1c3a288ff134a269e03f86de934b09c43ca87b10bda0a24093870307ee0f9c1988195036e02fe05f82628ceb15441a484b50f620f342ae86750cee1a1c2b982890abe1c0c3e083b107521edc3da83e708360cc4495c4a90b1d22b623782870e8a1ec41d883a90f6e1ed449587bb08ee11cc3de88ad0f720dd426d853e92ef122423e8976934705540c149a188821e324cfc6c7000d26760148991047d266e29e853f069212a41984999878a0e7a4cbc4410ddd24ee2a5893a92570c2c495899586860cf418b49938336098a4c8c2b7056a01324c7c3a91011263609b812d0e69262e159825f05c602ac490498988360e7a4c3c5510f19124e4c3849308f61cda4c3c72908fa1f6245fc209117d0b2e16482cb009926161bb843c92ef25dc3dc4983876a1eb24c0c375083610f24bfc35f06b214f24bec4cb098e207a4bdc019000d25e6247855c92ef11043dd4975811a10241d14973827e06440d849718052061a4b7c55f0b0d166633f85990005186e337861a837706ec292496d8cea19dc33045b38cde16ca4b5c1fd05bd25a6126822892cf09f43e046278c4e0c924b2c3bd1035250623a89331282114a4b1c215047125860b4823e92570c2c494892a92bf024c0488852919704cc465495d85e211424adc0950ab608da4acc0ab04b517ae10181f3009907be0f785eb0081255e278853a8b7316e40204955810a08b24a9c0eb0165254601881b68c530104314867f0b6d253e1b6853e929b05ac11f494b908e114a2f2c6770bc925260a68947849a08aa4a2c14f045d215616a88550bc9250e2a887928c47188c19249419176178a49fc34b0371120e178848308b124f62618452927715344144633893e14fa312c6330b430c942d08624927300c40dc429d82b20a7411a4937832a06da49ac55902b608d2499c47502b605ca498c2ad04bd24be1e380b08c1316f432c8608925b051400342ff85fe0e4a495c447066124a620a839e924b07e4026491b92361a644928699124f112400349258e2a11cc42b87129237246c48a871092470ae4468491b92361572490c20f03f6013248fc2bb0b21247626e83309237245c38d854d0a9e1c54387841b0da60efc383891986160e7a48bc54b0ab9072e03381cb009924561de86d28b17155c27c84791075128e25184508b13162c2a085889227150c2a38586922314440fc853c921f07f40c0490d8aae0a8411b490b83220972484c903009a02ac160825e9207063c481490787f21b4a482c6210649240e15f825c920312d42ba42c5858a0b1c02648ff87621eda47ec41b0b2523ee15087c0830304fc0c048f98322098a47bc19704b9230e15788c291eb21ac12e48f381be237612f826301c62372478c1f1009921c6438804c91df0b1412e48ed87f215e2475c36b087d23a613c82650e85239e15d82bd0099224e449864891cb0ab412048e3832206ca470c27904fa1d6246fc44b066123760e7804c91b7050c11748d9828608aa2bfc4df0afd235e24088d588ee218643086ee91a715342a786f106161baa26cc4d90ae923462868590919f0c2c1d245a98b522322466c3a90dd517b62a882150bda0892465c215044923262398456918f0ae42c8416582ca001a2f7c2250bde115a462c1b103660d3401948c385620132460c1c901c60132423c8470c8122fe0fb804c917b197c45dc6850c8122e60a0822a916f0acc12f48b589b608141ba853e9167137c2bb486188821bc22d4c6410b5219cc4524615890218522d5c5ab0cea157230ac2d50c2a21842ae48b1890215722e6c6810b9922be3648006907f1ac441f48ad915a07f410087bc915b1d1410587568d4b1a94003486790ce1902455c3cd07251a863508006915304fc00348a789ca15f2452c4730ab9228e23b855c91430dd421f489f8d62001a321c6770c851ab635680068bd319642f4489d841614f244dc5f30bc1226607580b0912f0d0c1804895823e08aa449c68b0cb922461508586911f11143eb488d89f613cc445c041064a16e4340862091130bbc1cc488787e60e5a442c3ff0af1220e344865c8c9b053c11545fd8cee19322d6c5ad0bf91a263458688910319dc33a487f81ce027a22dc45b072521f605683ca90f70ffc2be45f78d1e19dc2fb4879896a15da43bc3f707ce0cc243ac3af0fa517c62d685f090e70ae42c946698cd21522438c0ab04bd21be042822e90db1564231486b8322001a434c3cd0ae5170601781b88b4f01042d385c08bdb17b4433c5a90ce615720b6c12102d9219610282e290c7042c089804c90c316b433e419f837206d408e819e90bf0f8c1f783308d071a14341485d8be619c242dc24d05bd216634586488be71a2c2f94857888a001a42ac6770c21214e00180410b361a042dc459f800616762cf859c8c8b114c2f7c5ef0cca1912428c5ad0c29213e1f483fb0661213626c85769097000c192859d0cde188a2d2c0030b4e169204cc099046d212634188478d0a19ca2f5c5b70cfe17aa422c1490455096612c81b49087043c084804c908314442c8483f8282001a41ec49702d6061a41dc15b08c520e61f68401066120de0b084fb08c520d61d583bd0dd520ce3c684770f1d0bf617e8392906320c440e8477103d20c624084731049) (ReplayFast.packedGroup 6 0x2364331499b8262114a094c157025205d24bfc97f0df6099c380497f84d209fc3a149598aae08d2332c66f075e1992482c789077a1b6a43ac681077a19ba3eac835100e0ebc37646d18dee1b361df87de8d8b1b1443a86e28d8b0eb41df86ea8d831b0437683bf0fa91b061de86bf87761b8a35dc0ad12610b0605582c104c11ade161825c8d6707cc10186b28d6b1cd425f87388d67230c4ac804c8d3b0f1c13146998df204cc389468b842a08da342c2150469182e0c8866a8097063c0c8860b0099011e023804a8d031b0400346778d9a001a337c695000d19b635480068cd71aec00346658d7e001a331c699000d195636280068ca71b44003464f8d3a001a31ec6b3000d18e635b83308c631ad4003461d803a001a0b6c01b02d90c361ad830c8c171adc003430986a60bac18446078c16181a2eec60b0bb9175e30585d68b6b182c2da40418c720102001c6390005185e31c861c870f19bc1c345d98cde1762300c6811209166e340859a8bcf1a0430040dd8c2e03722e8c6170bcd16fe33b85be8b8b1a142e245bb8c7a16ea02cc63d00b1172633286628b8f199432745c38d16170a038c68b00e1152633685488b8b19ac2a444a78caa129a2e1c653094d0e1e318838681bb174406e40718b8a01c22dfc5c700e116ee2e4807080b3170c02c40418b7e01022d1c5bb0081000e2d1800292bf25fc4cd48f38022257a192c3570649012e02588f2926f153445148a58a9a229241bc559106d243626b89368a0f11cc2294505843a24320b1c01302c50e1e176838688270d5c282437d86ae141a1b4c35508250bde17482f6804f003c0134309802a0c221afc35106d1026e008809a83970d7c0e5402b802e00aa1acc35906f9028600c80a0813f006404f416d839a05b228dc35f0a3510961ae84248a330d7c28c442786ba109a28ec35f0a3922a605e892e90ff006443f4609883610e20d6c1ad139916f62de8040835b27140d689c88557161429281dd0b06149406d81eb035f182415541ad835e1ac405f838904460ab40d641af938a06bc4e4459b8b36000a0d7c6b1017e0e2411189db05ba093c1c48223115206ba4edc9db1185278622284ea93bf056c0ba49dd8912123c40f48c18a4614ac27a81eb111517fe0c981b2880f1a2c2ff425b80ce23020d6c8ff035e173c01881ad066202b412d41af880e06bc2e749db805e173a4ecc4170b2519a620d862186ea10d22e7c08b019507d610381f5009916763458668835f06bc12e44e789ce135419845038152000c2ce85ce864b0c9428186210d02195a4ebc6890ce102fe14380bf135d2756204839e93a709c43a140bf817e27324e8c3a907721baa4e7c09d048126fe1e28592934b0d241a581b493070ee437b486b8032006c12246b187721b7a324c68b0c92118205fc0bf137621ac358487787721bca435c86b138a09c443b492d891e245a43bc3b9137e1b72435c271055a1f3e1dc86dc8d6326ec3d8887713061ec44dd886b039221dc05f83cd134a081c01781ff0f7a1c9424787cf0d62065416187c1109212d425f81b7125a1ee24d2c6b10f6202fc02682c10f9d21ae4dd87b110ee21ac4c1c271134921c6285859090d726ec05f88710f7a1ec443b83cd10d612d426a87b9090221243e082c30f9d21262af8917109215ca438c7b110ee1344435c7b113061f3e13887948c831b5409986ee8ba70cf41a4853a88bb04cc40f432789b6117205fc287064e02fc1da8746871f0a241388700817f0c9c05f83b50efd02fe43585d3064e0ed405f82710f2d02fe1da80bf05121c1a05fc3b50d661f3c43883b50f9e21dc0ca80bf0aa2260c0d884b509a2135409387db0fae12042ae85ed0ce60e3c342864108b121c60f98203118621c2208c2b304b9103e208840f1115260e43b8195017e06d2435c3271305174e19385d28cff0c141d246758a1a14da2dbc5b70081174e1da83b10fa916de2db867f0ba5101e43581b2864f0a1c33a8327137626bc20389cd87720a2436949ab856623f2203c4070d930ee436d4407880e07f44e289ab0d921a5434e887700fe123c2f6813308861b124d5c9c51392080c0f9804d118602ac130819510ed101e4d581110446101c12782e69397011402182ce880f0e242b689c5080e27261dc89c784e21b724e2c3b90dcd101e1f38111080e230c4df440786ee00a420349c385121bea233c15b09f2119a4e0c4f908c526fe47f88768cb309c43d246098c1201022dec6590b7926f6138879e864f0c9c4dd49438a96250a4ddc3b107721bb24dcc1330ea526de062834b006926d610a893493530f1c12f48b58a9e15443c34327871215b44d78327116a0814111824f135226cc088828904e20b7c34c88c30e0126ce10282e69363138429d49a982260b9a203c06d069600bc20348b58ada0e24193820506ea127c29f84d1116a005c1ba853d13360f1c1e2843d10c607540e8828904e209844d448b5840a127c45a8375093e14fc1a4838906060c724d7c3b90dad26a643b8700865b1254286853c864f0c9c19689a9135b02d420349ab87721a524d4c37506ba1c2c088843c934f142c268853a92ef10c4089886311ce14442ca48ad91ce01340f982e28ceb19d4392877b12ee269c45649a58f2a23fe0ca825c915b23fc10a82870e8a22b425a89a50f7204cc322c6450449)) (q (ReplayFast.packedGroup 6 0x98c08e819c9107220c2c44017802e08240fb89ce802f05ac24c801695db1a0c2b94aeb897e15ca574c019003a0e924e7c991139e013215fc2ad047d05a60b482bf047d2b9e200857a95cb04dc2618acc95c70b7c17081f715612b86161859095bf0b9c16f82bb15612b7645c86769127224c2914897912e0e62121c0190036090a4cec2770e05061e0c3877504da1d620c3c27104ea1cfa0b2c23f0036059200bc017030d14061568241047e05a44ce8209009a039c49842998aa60a642808584954f157c25f8aa695b705043374ad982821a8256bc34506052b563d981e50e99267655882dc830f26740c34017802e006c0c34ad3855a0b7a568c2bb10812b3e25f8acc944f155c51385b9081a161a566c47108a52b2e2a989c0959312a428e40a181ce0282563c64308a50206040807b0dd129ce1448a728e171c2c1984ac58f5209dc38d46398c72001a561c4d10bfd086e099821b00ea0892560ca9507252a6e22b807315352aee261813708a5213e55d86dd109e0ee43cd4abf8a16231a55ec9fb0725213e142884f0e8518662cc861905ed2aee14487a6923f145c48f49898616262255cc3af0f392ade0998458956304345584ab5841609340c14ab38f3220e2558c107009926de4db80c6955f133c2bb405180a2014c29541cb85720b8416f8a9f03952ab62a6847d0ab92aae3398aa99176122a553c47114192a960ac815710a519fe2f9885904721194046867e94eb12fc53a4aa382ee226c11d4887810a221a506c9f509f22832550c8bb1529289625f8a24953f03841204a91821a041c4c88a90953b1214099817295370bbc1cd4a9989fa13d444548ab85de22aa545c4710aa62a2a4e0c47113812a5e0428396952b0bbc2284a9388ea20ea548c5eb05bd2a3e274857c951b0e941cf80ef013d2a2e27c84609513159c2b4888a940b04cc5024529912614a2543c4c30a492a161f4857895070d242bc4a8182060b52449c89308c129fe0868a7d84120b9a53dc4d70661213e2bb857909ae1e64427449183d2124244bc897072d29e61f88578839b09f4135875e824307340904a7782720892492c90b0ced0486090819c841b08344924a75917a1142539c27b0f7d29b6180839294d3151c2c244bd897a266a533c13103c6130c4a0421f843e08842cd49b1840e0dcc4d8488d8ae615842b186269107220c29145158a2a1642430c1430cd5122e265899a864f053c19342f185e2122c22843678a5614941b38363111917de10e82a1126a17dc4fe46958d2a11f42448861146528d601a80ca90c31a5423e8489077221823efc81b11421f7a518c441088a267a34ac69514d9170610185c08d2b290434a8a3514d1234e17082e70406239a34aca410aca28d434a86e90dce299c1da89bb13a228c421f84390dc61bdc204841d06ee013446986db048e264411f81c705c9234e2a582a111a6275c2c34a3594820ee451a8565077e0ef41d787d10ff61fe447584390c12102420a88050fc6152c48b86710d12160c27c84470ffd0e061c085c494e3070c0df8172853b087414e4a3b843a024c51d44f783ba13da51ec50b0b1d1fae1ab8353088228f43f54a6f8d2e1c144454631888a18c2536c7cf0f3529ae10281ac94d309c436c48d38aba0ed44dd89d10a961b8c37b88d31311299e13586de94cb09c43b44a6384d609c43b04a61843a24d252fc26b0f652976150858484af0a8412b46cf8d9e1f2c4454a5b888a194a52cc4450d01295e0ec852494ab236c3354a53877e1f42312c4f50b090f8631283e094a3110449d4a4f87b613142b94a4d86a20d5c2914a4b824e114a361c7e90f8e1b0c4454a49857223f2523c72f148b0ee436a4a15848e0b9c50a82e09487087411b4021804204d40bc4a418af228fe37a83b9100513de27b8524947b15342304a3b853e08da51cc247057208fa51bc5250a56070c314c62906bd1fce3f98330946b20041df83bd0fa222843fd4a338ffa11043ff47e38fc60cc2518c9bb0c122742517c4df09d21fbe3f78330945b07641714a2b8e7e13a426b8766945315443ae4a2785520a9c2dc4a258266114a511c12b08a52886123822a811302d404449f78a5627dc1b385b8943f050c49c8330801305cc00481768efb166c2cf85b909ee188a176c2ed043a1df2152c127045d079e123822c82030d441ab852881ff079c07f82d480b3040402c40d38ad6036415240d181a2034c2c34a1d86ae0d542c142ed85da167202cc02303d60d9c02c4a1b8ad6103415249f78a5614941b189f6854715ac15184fd0b09286625b845705e61802396c72d0661285e14a89fc942b0adc490437f86fe1712509c4f90aa6160a25bc4b708a50a961528586942312144cd4a0f8092010c1094a0d91061492505c4d30af928263cd82650ed1281e278859093730b9c17082b70bd51ec63d88330825b04b44dc4a0588ea114a3b3c7670661280e254851a94031e0c19848bd917a14924ffc3b3102927f62b589f493f70bbc22b49f99202114a4fbc4f50c0127d62a984f90b0927ce2ac815b08ea11924f8c40b081a222a248c025092205e24f7c48508a527b6010817480e30e0c0488070923b1d2c48e875693d709943d344838986120a4f4c827089219da4f3c6f113cb112433749e391b222ba4edc8d90d01273620483050741272646c866e938b) (q (ReplayFast.packedGroup 6 0xbac209407185aa056c45d845105d201c42f98859126a08cc537883704420044067835710a501c645d845105d21a0c16a855902b62a9c2f0865d02ee0404292852b001e0c4427984fb014617ec2d682f10716023c21580710ade0f841c28548811f003c2b9888d0a8a16d42d385bb011e009a1c5c2e90c321694038888c85e30ba42a382210ae601c430c40a382b624d411982211641018e03c800511f20644586814507160e0c17881e90b6604cc3ae80630eee0a5c5534063800a23e40c88b0d028a0e2c1788079070616cc099875d0ab2056c44b85af024e06dc19f834915ae12d40b7851f0362283c0f48b050ada0974131829104b60b14065806316022c4c051876306320c14232865110b2214432e82d5085a14aa2d9c27d0edd0e2e47c8191161a051403c85b303d209f41c545b3926628922d7c8f911bd020e412878f103e020c3b94599897e1e2a1c5c76f0ee21d7425f89408707049c0d886b30f7204cc3b042f585e209f43b78aa70eed0bc640e81330ee104161688b1f04fa1dc2051c769097e07a424280a30eda0d94295865f11760bc2051cb0101960d2419884a90b1e106c3b5855b1606009404a8aa280e30f541ed84bf03d21214038863f0c8e190c2f985d10cc205dc004852b16320d7a038c3d507a20f6c25f81e9090a08ec051885502ee17842f285f30cc208cc29585250022033c1af877d0c5e01c42eb81048477121409a82f5158d028e00780a30cce14ac1af862d0c562c642d9859f043e17ec0138383012216ea051c00f10a216b416a845107162c641af852b0cba19842df85990b5e009c05182338476150c11945bf844201c42df8027019e16cc2ea81049633003c316862b0b66167c10f8027012208ca4eac0bf0f6526d639784890ff925d61a480c892670a4448547c990b21a245458a13060a27523e3c9750b0d020e499889b136901e647c8079010629ec57d882a810706445868b1880f3225c00288f903222c340a28b2308221adc12e8291058e0b14478804f0106208439a87e90f8e1ee43fe878b14f6123c0f485510bfe06dc338867d024e050c2f988510ede1a2c34282d500f217b2041c0051646064412e82c5161a0b1c47882910d6e104444b88f9016a020c53d8b1881071204027819110061fc43e487bf0e761e440f485510bfe1854338867d0ce617cc2e888bb165206dc093814302e6020c3ba4b298f921b2c0d08255022e12d42298133026a0a3c301859f044224d45944b2391f2064458681451646076408f8b2a810717b43458079810601e40678aa4965723e40c88b0d028a06dc25a8a7b104220bc2a584810aba19e42e4852509f22ca62248826964725cc0da8a7b104220bc39d848916452c9e25f8848964b09f43bd4b23922e19cc45d8a4a91e300144b981ff11e1292e0da81b1096a292a590c0cf0825117639c845d0ee5211e2ae88470a0d2c7e58f87c104fa1dda58fc55f13ea283434681e911762b3c3dc4b1d8e3e1cec13e872495fb0fcc21b4a258f761d843dc877b15fa289258dc27d0ee5139e39a87390e7a2a9c39b4145828a139c0db4b19823e06da589c8190eda2c4613e87b6961f047c0d84b0d91f22c3253dc4e914f52c3601888de960f050c437489791f2225c54188de92a307244a84b05960a2c1c40e8479103d2c1e23a848510492c1639a873908e21cda57ec21515fa24d24a8c6b30599225e2228191112e25441c980bd04c525460c88301068a047c4a84b0384fa1b62563c4bf08b12a0e17c83fd072516e6541857688270d5c2dc80410b36196c00481e908252566150895891f302b447c4a35891e2b1a4e5cb0f045524161578260917b13e445e48f78cc2149205dc0bb022224123c1c18d0361096629e833f0a6d02ee47b8865017623dc1028b110d521e0c461802f0192096405684e109a2280205dc779162223dc2bf879101762c32114c44f14d902ee47b82050d521e0c51a8b0516260b744e580e90452013405d8b03039e06c2582c24d0e4223dc5888b050d2928d647b8b11018e2c0c115824d160d08a6581822891ef23dc5888a350196017c21f8a350f122c441d883970f09250e4a1855c960f1c8458880850d2923de47b8a358e822c1c51a8790962f02b40644b0796222c1c2bd4a35850e1d7404286c891ef2c4406386a90f0628d446180ab009a23dc3364a35946a2c44065834d15ce1e443a082750ef128d65888a34962b133c2bd4b1196221b26364878496272b7c589810712412c4e17382e1041e239a588c3f312092c3e08f866c961b09c43ae4b0b815a097a584c4ad04b92c1e26e84cf14020fb42bc4b05810a08bc581c1430cd916de2db8104960322a421f4aff84d21e9a42ac85502ed2bf62d6864695f7138426887f2946f0fa42ba4077802628da038c07700e10aae50e82aa918329344604a37820228da1b3c10106cd1df61ab877c95f309344224a9986ae2a62552c013154929be2ac883a881f0d5420749f186aa27c200bc24b002d14061258500944b11e4512461985d21862367c7f50d9d1c263848a6e8bff15442ae4071844201c226ac4d50bfd2476517891c808f010c0234af7810a19aa517c4d7145d1d2e3a583308f331e64198430d803a0c322ffc1450bfd2bd60ca826295e7135c2bb4af18286194a3fbc7f706612bbe45c865286b30cec1ac49cf855e) (ReplayFast.packedGroup 6 0x10b41df87d28767153c2a6880b0856218a19dc2ff076e201c121854b1276208c2a7881110ce0cec1f983e30e3601ec1d948678a9620e219dc54b0a9e204449d8867067624a418586d08677152c3fb888d00e601ec1ca871b0676044421f488d8a96153c408893b076710ac41683b30da1219e223893a85ff090c4038a51076e0b4417f80bf0efe153c44b83ef0ff10bfe121880714a20ee417f82b90efe22d217fc54f11fa225c17f87f88eff106c1d188fd05720af404f442d87de23aa1dbc807048610b42a7855110ce1544446841b14f223f415c82bd05761e1435483b70bae01344c2877e911b225c1fa8578885b090c403888d0a9620bc4118133091220e41f8842c911b223452848ad84de1c62446c5510a9e219c2a8854d111a225c47e82b91341225e2a7854d116a202c15c88c713b2144c198488d87ea2172433c7911492203a431c54f116a248c406485f87f62176271857490ab144c463485390f2114a121c54f0a9a201c12183bf10a61eec3da89890f59214e121880704fa0efc1dc88530fa229e43ee48538772153c2a6827b10a621544c48a790ffd21563fc88850e1d214e4138989101d211e28684950a691b9e37387949087153439b84490c9d201e2a7854d077a2054403844915d2001a40ec3bd1029090e2a5873d103a1b442a5824310730ee440242438a96090c27343b38616111c1d982f90fed090e1f88242903b152c4b2424385fa208c09984890859072e463824303951f9e3fd83f90e191df640d83f90e351c9e2bc84d707da1f8a373c5b30e89173e0ff85ce8d670fec3d8412d931a04b438e469b8106194a07bc0f71071023e07b808e810703dc041406381ee018a00bc0f7002d199e07b88be8ca303dc53d464581ee2b7a31cc0f710bd01e607b80788a0303dc280462f81ee2a42315c0f71561184e07b88d2841b03dc106460f81ee287a306c0f71429182607b89b88bd703dc2f545fb81ee1aca198c0f7066117d607b899084b703dc12d42cb81ee0b2a2f7c0f711590b1607b82c48bcb03dc47345e381ee25da2f0c0f7131507d607b81f48bb703dc49045d781ee218a2eac0f711b9173e07b89088b7f03dc461404d81ee01322ddc0f7108516d607b8083000d16ce07b8083113d16be07b80830ced16b659287908b4b1124329456f8eb61526143882e8a8b12fc229454391c21efc14387448a3329cc38c827d0e05139e4b3882e892326a431c446581ee1c6c041865288bb1124336442d8a860e5c1c9807305de17ba215c5430266121425f86448827130c50843d588921a021d9c49506ea0c5a1d3c8030e320ff41f587f287170ffc1f483fb0e150e16224897b119d0e0e125823e86bb07f40d640038006176c09d435b890217fa19fc2f308a10bd64e7825e85e3056c4e042eb816a02c2160c6710ab9084e08f815083af05244b441c9843a256207bc0f70dcd067604281e681ef0d6c1ae80f6828b15342398846823716041664105824a0672080c221012208e207bc3af073e1f9a05bc21d12b221742ae40a7849a22e2051c4770a9a219c572408f94fe230c57140838892018a038c96d0a4901ae45e8acc80c700140c88b0d0b5e018c1608071126601aa038c1f509c206d2035cb0d0322018c16088f10d6e16bc1958079112e001447c8145160a14640358071028606c40db81d9096a0d2419f80a301062004412882d0aa615741d8867d102e214421f80f305a9020e0418823100a24ec30a80f3087e26ea041c55f141a20743ff893b0c2a0ec4079843f102901c60388083096a06d40ec808f01471ee43dd87c1154e1ef2047cb1b097e16ca038c12708ba06c40ec807105ea0e0a041cb050ada2c740418105163501ae156806a81071eec58f87bc80c716bc1958897000a064458680630d6610440da81b1134a13840a1851900d6230c08685ce80d7064458680050d6606c40a1811b0b5e269444b81d71562173a031c5af000a0644586890b0106096c031813f11e206dc055897480c700144858b0d11f206440a280790b5e018c041825b112e1cbc392806b09c206dc0a1827d0e3d01ae39a87370e421c9434d872b010607240ec8291066606440d08117160a1ce435a84e70426013c035811f036e0d2413e86d5011e183c325865f05aa20dc295810301ee169c399862f0c120d7c1d38730811f1c9c39588bb0d062b34228800d027610fc2ee873307aa2232041c191161d01c60ec81f509cd018e03180711215018e03185af00f2064458681b5036213840a18b1b0f7901c6002825b03b20a4403185af112e23e40c88b0d028a01c40db81270286022c04180c5015607d2038c25b0692138419f88010de60ecc21f881680c705bc2d7833300f2225c00288f903222c340a28117016a147c0318143036206dc0ec8a0f096a0d2419f822f04ba098c03980b712a20b14053804f00e21b7c3d9843f07661eda038c29102de147c582808f00e2114c323864310a2174433082d502e6040454080a282031bc44a086da8147124407b8076811f1bbc3fe83b3087e204a038c0710de21ffc21f89fe80e304d414880710db61e141d9843f0f1101c60ad80710c1a183c30886130be622ec34185e50b9224d4119845102ee0404295822100220c441c540718ab2056c55382d500e217d432585e3126a08cc5378465106e088400880cf09e6)))) (q (q (ReplayFast.packedGroup 6 0x10a436986d507f207a42ae86710cfa19cc33c868910a222ec2e482d5051e09e403c428f8dca1b84349856d0afa12d4292852b09f213f402a86f101a20a3c4cb4295852a09ec13f82d3086f123c36a42958ad201dc14a86d504f609fc169c6d9108a1b5a14ac55d0cf2172433e8851016a26ec0f4827f05aa1b5c07983a90dd60a541f28ae9032a25ea14ac57d096a13a426b852b06620d8420a843680ef0a5c36d8b1700ee0a4414a883304f20a6e35486d680ef0a5436e8a6f052215a44dd8aa70aba19f42e88673117619e42e482d305220a6c12f84290da61b541fc8b0b0afa12d4584852b142a0cc436b833309c61bbc098817302f2120c0298076954f123c24086f90e6a0fe412f885d14162a9a419c6d9049220ca537ca6f162f0a5436e4a6f84fe29bc36b4ae987ea2ba2537c2910d5120ce537822a8ad30ee441986f4873b162432485470ad208dc1ce836888bb11742ae483387722c5a22ec45d10652c5e5488b1384d61b72548c2830da60a04548428f96261304261828e9627266c2958451066a0a3a031c0630f452a2636b86dd15121b4a587c3db099215ca586c5850b5716ac3474b058b561982581c283104d2c0627684ad12f52bf6271874a95e315dc2bc85b9099e2ba61f283308b3f04d42cf406380c61c52573c8bb12b90ba6174845095c700940bb4629804600943144adf85061c5256cc4b50a0d2b5e1d4880e94df29bc36e4ab188ea266a327c64f1327052456c464f8c9e1c7207bc0bd1325030e06183ed01ee19440c981b6954f02b43964aa58f22092439d464f8286193a551c4450d412a4654486d68b5f16bc38c4a89810619ba540c1d1033d2176200885c94f70924116484584922112147c56b0ace15a414786070c4d29ce45c866e94df097408e866e838307042314a6989d21ec22e2c5670b89298e141871094a3135c0ca81b2949322f43884a2587da2c5a50fc90b0cc5285617f842c80f301e436b4a0f84f227fa506c9bb0ff527fe36b856d00f127ae2b4840b0b0d0ce619b833893cb0ef44f1c9bb0dd12766141871a8d371a6c3ad49cf92460bf24b3c3ed08022382486c4d7032a24340d981ff006507363ba82830dfa259c0e6438b8af22bcc1c549cd88861f8a4e2c47308c1270645c866a9373110c3b349a186ae0d542c4499185020a0c3a8871104d622fa4c6c4cf0661262e46d86808f8f17cc34487c70d1525ee12e897b04c50eae1d5874e931312242ae45b38f7e0a2438185430b660b224c3ca99151216124c2c9e30ead25ee07480b092ef271437d49678eea0a044b349758af216e42bb83ed099e1f8a4b6c083115d259e39f80830d492596041865490db056c23e886c92b3056c0e4495194d208d2471c14311c524ee2b587c70a09144e1f485128b6f236400344598022004c11943398672116202ac0550b6d24ce4998746812f08d411b8097154924ce041863c925315dc27484d70af20fa41984921893e2482491c3e907f62382490c37906351ace1f486b2892315f447f890b07f61242484c8430ed123e613d82830ee9018e3aa8063133d230e461877091e311d424548eb87561c3a473c38b0e19238622183308c9313e432448df828219aa0a3c1470d01237620087f6860f0c1c38348d391a61cfc13f86fc91a709e413d86fa9187112435248bf8f3e22f60418680916b1e6c3a6886b810619aa433c8e10eea0a0439f483d91d21d7c133873e900f073416487748fa716bc3ac45ad95e21d6a2aac8050aaa1fe203fc5ad0a9a01fc378477f876a1ba22e7c5cf0b251aa6485866e8c3b111c19845d786f20cb22e7c423009916ee210858e8b5b01fc4f245a5841a20f22cbc4d70661139e3dd8449113d11a613d827d04f2099436986d70dba01e603c866e85ff13a457341818842164a03fc807030215342a882ff00fe1aa4524878c80ff01fc0c082ff100e1dfc2eb433b87721ffa165c3b914a506060c082cb0a9a261a165c18112761aa4403854d0f7609943d182c311f906060c082cb0aa216b2165c181100e15443bd827b11da1bfa0c0c80700fe152c2d284e706760b24161886b03010b2611182c914c609f43ca42c993d61efa0c0c5190a860604431841b0446165c28b85bb0592298c13e81ad0b9e1e52164c5430f7e0994433418195d2106c1cf816b07460274234859705920b2c11e85bb03fe2bf430e8065030111a628b8469009a16ec0ff8afd00ca187409f81848b4b201c03f854b0b4a0cec47e82c311da1f4c13d82650e01225e40782710f39223640182710f350f561ea881490cf24943d348638f6609f440148438f6609943cd47d38f2a09bc381433b8a9e0cec3da4501811a273200dc24b0a02006c15f46a98a9a153c40546398b1e108419845d7916a05ac15c83828677153c2a688b5101605ac19d451387f60cc2216c0ad066110ae1618244874f0e241c583a6876f0c5c1d9c2f906610cee132879d0586097c050824485ff152c2d2893a84870fec1f487f680ff210c12182d1100e0edc17f833b00fe15342a880bf07660ae445a878d0f0a106c31c85130b1d0ece16880bf11fa153c21587f880ff090c403833b00fe0ae415d8551116a1aa420d85d7087101fe121880706760bfc1db842d11fa153c40487f900fe0eca216c8fd0857153c2a689d9116a202c404885506620ecc03d870f0222) (q (ReplayFast.packedGroup 6 0xefc3ec85e310520ee43ff8887133e1e3414882a10f461886310825e8e6f1bc439b87150772221c3ff473788b2267c3c68551049a1cdc4bc86710d121bc436383af077e202c3ec828b04ee1d543d189ab105223d414882d90b7e25bc1bb8409087923d636388f48cd3157c59488fd1051178e4c085e30cd1165e2bb83e50b2d0bd6116822b056222a41ca82f4965723e43394b298aca157c3d182b310512c961ee8b26964307ec16f4b0385ce0b8415b8666933f267c5818895848e2252581cb210f7621d438a8b03143a29e440a445988b208aa58fcb1f0ea92c8e0428b218ffe0ee43784b1f8286267a031c827050e0a2413880628c4322641ba8621087a042c4974b1d920a03224b2c4730aa205142ae86710ce617cc45d8451001a25940b04b1b877a1b7a4a9c3c912a52c661448772962f02c413048ad96120e3c4564b098eea09dc37e4afb94d21d12578c3af0dbd20ce1c982f9106505de0f5817683570a840d54a5d8ad62972574c50d15c129a626b8a6895c711fc571462d83d6077444545618ac212ec2b9461b8c3618b20e8c25d03a2164255ec3c506612a9e1bc853c952f12d45604a9590de1b4a482c62b031e2412549c19b04b92a46261814494e7252c537c07f1161190e194832f09d9104e321841294c30ca419784ee80d7130c035490783c6241a2c5c8590b15193e3278a20946b1ee43a281310e4928ce1498a60945f0ebc3984a1f875e1ed243ac875152d28761de86f090eb21bc08f83f310e9285e06c8684942b091c11f4a0f826605e219bc33708a127fe1d7880e93cb0ebc40649e3875e1d3a3c3c3af0f0d26fe1d7870e937711dc5194727875e1fe217fc2ff0e4e15da4d0c095101d265e25f87fc930f22641d14975952a0e62020c2c30081026e141809a92cb0884001491d945e2474267875692bb15dc2dc893292b710841d148f9917627ba1a3c8f9068d254627887c690830134162884092770de4319493389560cc2492c2c3047d248645c88ae92271374385445d845e1174116451b8b2215e44df85b90aee12a419841d18962074428d4907890a04c40b948d7924a1d6235ec7e50d79235612f859311330f2444c47c5943e1bea35ec7c50d7a222a2a2c4850a89233650e855f0fe1219e0a0822e8b5f112c350434790ce16bc1a3483388960cc23ebc26b151116f62de86e88fa725943d046118ee20c2c3b545df8bbe1842328c70712661e5a31dc27b0db118a625a81448b7b15a44f180010b791846132827d0f4d177e13c827d0b971f4c38c45698dea15a458945bd95e21bca2b4ca910de911a61da86e282c308d411b816102be23ca22ec14904a1116608f899e889b0ffc55e444187660e4a1cec2830df50e56256826286b7155c0d5433f860a2a32166c4d30fc50a5610e895a848b0484122428f90fe0f2a0f6c27d0ed9077e0aa8aca83571a242f9893a82c70b4c1ca4125810e0e5a07ec74d01eb21ac38640f388d21b62068c57907f60fa45578330819f19442be40af84d61e8204dc26b0e0101e623d84730fad00061dc800080ef09244a64071896604942264055829208ba020cb0b10ba282c19840018a96000430888810aba010407a400191ae026c36e80790db615a403b80d1137610a403886d30d260fe448b86710be61a240e485050546285c06986f108821bbc00081ed05aa240402a409b815e033c30888810aba01061ad88d480031a2424086e50d2601042d385bd0bbe18ec2e5833f02c600041d4809a819f15a403886d313fe15a403886d313760fe434980af00ee10a40f282d50afa12d446b89170ce219e42e485250d1213f402ac9170ce219e42f985c9019e015429540d180e226ec03b8569071207a4068848f122e19f442882d501e6241c34a40d183d201c44dd842900ee15a4057848f122e19c433e86790be61a2406b88510b92116416a80cf00aa14ac25a857d07f20fd41f2870b12f6066c33140cf819e03442a38236815f01e436d4071851e01c4057861081eb01e428f845c81af1a242f984fd02b2254206ac6890be6035c06a8913046d01c613d8070815f220446b855c80e309fc2b480b500f226ec36d86d90dae02bc0ef84fd073a1b540a4883315d2229c2be86ef096a0d6c2408070815f15a436c827f0dae01e436d89bb015e07640f681e90daa0a540a480cd14a22ba4453857d0dde12d4274835b09020cc433886731176257437188cd082a027c46783a10de20c1432440af8ad21b6413f86d7016a01e403b89bb0b020b4416a80f501fa0e7436a8295029207c44198ae90afa13a40d5833104c6097405782cc873b01e4168816f04a2272219fc5f309f20e744fa42958ad201e403b89bb0db61a4c37086d90daa1b5c0a48a5115d2229c2be86ef096a13a41ad8481066219c433983c10d1222ec19f862880f326ec2b4838900f21b4c1fc856d148101e603c828f84d21b7203cc8d70ad20a5403b828f00f1003e1a8800e921b12fc51a47c78ab22a4a314c9a1130d156e03f87c6812f156c04b400f801e18a2035c47100d502de2ab80b680ab0d4402a483386562432324c5530c91201e442897485e3154c178468b80522482342c07f0d15138e03f868489bf01fc4bc449388522792241c16f09250d1e16888068603137c57d42d3868e0c02147c6d3051e283c36c428f849229ca03cc56d1376) (ReplayFast.packedGroup 6 0xfbe1f7809e87ef0fdc04f43f587ea027a1b5c36b013d0fce1f9809e821f043c04f43f187f2027a1eac3f1013d0446088809e867f1784568862a858316fc12e41ed8fea1a244664153897e224a0a3c07f10621fa4239811d10b20b0208ec35306ae1182076cad5100103862258006817304740a9409f87aa296436088190172027c3db81ed103228340428a62813f02e440980ed0e6611d42c58817141a051c10285d70f121bb43b686810faa050c56180e1067e19c448b881b013e256c1c9833109c224fa19fc78901da1ccc42c833f13e51bb6076873300e611d409985ec8baf2254376876c8173162c40b81471032175c3a8820503ce1db414482710e221e7c05c82ad10c91d4640c89910f6d0a96444854d054a16a22ebc8190ea21db42eb8b108ea3262c0a345d78f1203b440c8223049e0a240a3858b102e081407687330e22191437885d71035162e0a386ed0eda262c40c858b0f3e1bb43b68a0d010a09dc388461b965625e22c5c61b0f6e1bb43b680ed0e66051c34081430322288420887891036162c49646ed828e2064138879f051229220e8c2b303a1186e4c88818855f1e34083862b0bd60abc16f45d78f3e10b623e815b016d07c60ff81f100990e4649d8ad90bad084e56885ce827f07f442d40ed84261c4440c80ed04ee1e7a076c2130e22051c07687b703fa206434088cf027e0644462805b05121db412682e68427051c05a8213117d02e60a380b9085a211a109c14701da1edc109876d049a276a1afc62b01821e0a109c271103103b6376814701da0ee43fd821310de1db440c89bd117a051a109ca631031051e40c8751028e0a043db416795a2284446a4147941a21543b68a1d0e2221bc42a876d028e2874388835f0425051e42a876d028e21543b68a1d10de1c420a0c14102ce125c55a409f87222b442e78833008610844ad8873013d0d7e1268954866b0cd417b861b06bd29ae0a2881c943b1d441458818942318ac2f0485590320a1c3a845fb8bf617ac0d480ab10a9280e265857291ef13c447b49e1895615da40cca0d0c4220622c5c6810b1619c244ac8950d01162e2c5844893bf047c00349ab9102267e556881c932f14342c7498188e6207249ec137090224f24a6c30b151904862218120902b144c2204123824608fa0efc81503be08fa0ddc2a709fa06ec271492791762b0245fc8bf0e2103b609f868081c3027c07680e105c5247e2df825e8c5f18bc30441a789f228c20d1c1a70346149248cc9d71145012e025825c920b01c435b48fd812a141247ac30d0749228645088ae91db0b840e380e100ce0132450c27111421e92467c1fd12e5091612288ce91a30644041897a919f12ac457834513c1228614482870e2e020c3ab4245895609123f7c3bd0de509163f785788143028412248919216001a443ca79102d1fbe1fd83e90fdd00160028a6a90af0014581478d800a1e32378c0050de11b1e00286c68b9f00142e740b9800a02e242ac0051639211e002890486bb00141ae4841800a21022dac0050b6916de00285b6903b001440e45a5800a1692047c005011d005e00280168ccf00143334645800a1912317c0050c5d18ae002862a8c270014309420d800a0832306c0050c19182600286088bd700142f5404b800a012a2fdc0050bf506b600281ac8beb00142fa425b800a096a2f7c0050bdd0b1600282c48bcb00142f245e1800a17820fac00503e9176e00285da8bab00142ea45bf800a16fa418c00510ad0136002804c9053265c40040bb8ef61bfc05d878e800f001400345e38a220aec2ca445f88be178a038c45f00e1018e57480628c3b18740314385870a018a0e8c45f03a1209e22f8a02904b2464031407780ee018a241c45f090520764938062902b253403145d78bae018a2d2c5a500c5202e42a80628fff211c0314017802e018a3ecc91f00c51eee46880628ceb19d4031432d865a018a3d1c8cf00c5059e0b3806286170c2c031450f8a1e018a28bc51700c51426284806288d711ac03144498892018a0b5c16b00c5125e24b80628933126403144a188be128224ac49500c505b622f816c88db11b4031477188be20c2286c50d00c5111e22380628a3b117c28e430d88be0c321a2c34506920e4a38ac2e305c207f412745978c0a0a3203ec02513bd00760a2800d08a1006603e8a76800b00740028019074a199219dc4730346114a031c33b0ee2018c2bc8a1d102a0cec3b883f90e2a0a142cb47558ce622ec55d45978eaa28742cb88148f1b0b9c17082030b7d1cde156825c8de31b1c086862b0b7e2c82363c2e105ce083c2df45cf8bca173a216c4e109a210b22f1c379008a127c29e8ac9127502e63158905031e02e40da433b8676287440a433b8bc6209c19d87bb0d8e1c5413f87550b2f15e42dc85968d8f178c47688268cd30a4411b46218af216e42bb83e91265178e19d87bb0bc62c8c56f45e386761eec1408b1f045d0cee378833b10390f3e2b183cf0ae5035e15380d68b5715ac4484459898624b433988bb14210cee378833b08b229e4413445988b2267c3c685510e6e209437883af10160ee43ff83bf0fb219a436385e3105223d42d588870e2a188413b87a28b570dd416b82d9114210f41f1895f081211bc2d585868c431bc41dc87ff077e1f64443862091eb1b1c37883af1016))) (q (ReplayFast.packedGroup 6 0x17c062812f01ee032202fc493021d0176061874d04ce1e6c02e805b0ba90176061874d04ce1e6c13c876904c60414195832f03360e542588af7045a08bc4e681270ffa26dc0a8805d00be05fc29c844715222002082c0c30e9a099c3cd8263039e0412097ca25019210043f140c390d60b443cd884304d61da44018a5515ee050c061412985a204a43a682790ed208b411788df04a104a6168866b11b6020c484407d89960512012c15b004a01f45718129025e076c0f0832c8f6f09dc38647af82220b8a11ac15b043a01f444d82348f3f044c3c4c37b013d13762bb84dd099e1f8c3c1c3e50af1145608883e708750dbe2f2836f009a106c2c9436f840a14442f184170f0214ec1b785150fc51e0627084d10fc51db6102810b009a14442f184170862269c29d84e10fc51d961bd809f07f21fe41d786e88ea3073c02647498a5e163a399c49f0f051cae1fc8592830b00a40c246e58aee200a361c7b310c609e413d82ff8e9a0bfc386459f8f1a0b7c08985be891f28c441443038f660a0c1358302866f157c2ab89790ce21a242c284f512de19e42e486731176035c2f9848f0a3e1ae43e187fd105221241e1833701b200dc02781eb091a16fc1f0835585061eca06cca2308da0d5406c82370442167c22946bd8abe1a2e48c89f48c9711143354429885215e231cc28301e90c0e07a879a80770dd424a830b08fe00ec2198995060511fe089810b08fd18c61f182fc8c5b0bf4221862787de0f8c3fb4623900a26d448b46018da22044416803f86160e7c24a803e8bfb0fcc1cb45e18226083c17145d7881220922d3c4c7109103de07b8af6800300044b245a3800218b22d0c001109505860008160812f000404b41af800206ba0f7c00103dd13560008a26891b00044fb446d8002222a1f0c00107c111ae0008a18883300042d043b7800218021afc0010c4d0d5e00085a686ab000431143518002168a196c00111e50c8e1b78432863f044c2fa43178c5607cc1af431589aa183a17cc6b1135e0ee4337814305f21bd4061c0c30af10be61dc866f01062c4a0fcc3f9073d05ee0aa8a3882a7042c026411d86ee0396089809e800300043a887e080770c2c18b40018bc218c43f480010fe200ec23783550912121c23987ed0e561f341ba80e50a1214f410582010f5e0a043a440e5823a0dd40a9817b0a7a08340fc841901ca0ecc18e417b88d60472072c15300520c54026831f01ca0cc41f78432823b0dd40a9868b062e0c6c17c811d0a1e142402684190661047629e817b08d900fe1ba84150616111c1db403b82a600ec08e83f9007e1fd208ec7e5023a0eb43e6411d86461fb40a9803b0c621fa41ba855d007e19c433987f510b222ec20d811d065a1ffc10681f5096a1cac4cd87488647054c01d80010fe218c43f4835706a212fc2eb432187de0e4a18fc3c5072500fe00088cd007b275c48b403b86460c8418f803f007a00ec2a5854f0eda1fd20a9c83102a507b61f1833082a707b41918321063e00fc01e803b02a61f341d6830d073e1af20a9c00103da15343f48473023a17f434788cd0fea192c45d81530c3a1fc41ba8435013e0f8c198850b0b2a096c4d3853d0e92127c478872a83db054c30e81ed06ea123421a41ed82a618741918321063e00fc01e803b03da152c2a787f50d7a28f4286863883db1f343f48153090e000430e8a6d07c61b0c1988671147a07b2361c1530c3a0f8c1988a3d122e1fd230ec36f07de10d20a9c7ed02a618743f2854f06aa157433888590fd518763f480010fe21fb425f835502a61f941ab83510a9e175e582852286ab0d5424087e886ab11dc51841538fda0c8c190831f007e00f401d839f06aa175c186854d02a61b0c1a9c2fd07de0f8c470415380021fc41ab835306a2054a2ebc30b0f9a0efc372452987de12361f1861c86ab11dc246830b0f9901a621c80690869000600087b70fd9051e58a8814800320742f087890a3e00043fa83f90b26163c0ea88270aed000640e84770bae1ebc2a685e1028e1d941aa835706a200043f083d5000e14a40f4872b117209243c082971202220a294c35706a60d4429445d7903a051c3b2879f0f6e154c3f687330bae15723dbc5e10e232abc388479f8bc21e243fa857707f224ac3884733903a11dc3f6881d06460c8418f803f007a00ec39947898f121f92399c4730e651e261d786e48f070dd429f476d87f21af23a8c3b90dc9175e43c85d68e67213436147118af21bb62dc83e506611b061fc858e8d030f542bc45e1877a1b922ebc32306420c7c01f803d007619e42e48a4d091e120439589490d8516ae21a843301ca044c23fc04d0bb6143c29e41618ab20582002c2d100090d76168835c80fb11fc03e40d78aae035a06ac55701a9059e15981668b17038c54f44758aae2972230c5570b55112e1258856887f0fac43e443d84aa22b2214c3d50fcd10162148404880710a420144258852109204fc43d013d10ee21d809e887310e404f4435886a027a219c43f013d044e089809e8213042404f410b8216027a20ac415013d0f9e1f3809e87cb0f9404f43e387c6027a1b8c371013d0dee1bd809e886310cc04f437786ee027a1bac375013d10be218809e883f10bc04f441d883a027a20dc41f013d106620c809e882f105c04f43f98836027a1b7c36f013d) (q (ReplayFast.packedGroup 6 0x16401b879b027e1cbc025842d100902f610280c100b200dc3cd802d096a02f44d9824d0e5e1ba421688050bca0ef43b240c180b2154401b879b043a00b425a8127029e05243fe88290e5e09ac21687b3100a0814374804b0522179411a89350fa217e41bc85c712a214ea025c4930095016601b879b00b20a441508805005a28c43dd882880b300dc3cd855104d61ecc016848f00b200dc3cd8565005a12d410280c1092a0782060c5370cea13c4586880480b300b425a846f01ee200451880e500b226d2016c0370f36035c401802d14bd012e10282e30bc21db2016c04b018600b440080590e5e035c40180370f3615940608695079a15cc4d58686818303d406b8803006e1edc3cd40bd837206cc02d80e280b308140a4824d03ae06e44d9805b018200ca016c0d7100600dc3cd804b04ee1c34016872f0292093409f81fd14fe06cc07182e6805b00dc3cd80d7100615940ab86730d0609dc38680bd0f0a15442b983cd117619c42f9867b009603dc14e81590d2a04441e783d70dd228ec38686e9022218ac0a886b90f8600b402c846d02fe06cc0c6866a82ff049c0a784b70ff905660f9862b0d29055e07b80d7100600dc3cd85ff0f0a02f43db40f589260442061c0d7100600dc3cd87b701ae200c01b879b14be030c19e834106c2012c07a80f701ae200c199832b065200dc3cd86b90f8602f43c285510dd2157433886730cf217cc45d86830b9228ec29581d91272183c093814f02922bdc3fe872f019612dc08883cf0b45030e02580f501ae200c01b879b02ae1c3406187850aa209ac3d9803101ee1e6c2b2855d0ce622ec3418573079a0d3c1778159127207cc0fe862b0d2a1cba0acc127029e2b1c3fe40c382ae1c3406b8803006e030c3cd415781ae200c01b82770f35038e071875081ef12044dd40f59002035c401804b006e1e6c07a80f70a760d040a8c861037103de19580370f36035c401804b01ee00c43db40f7950206d207ac801040a297a072c0e50ffa28c4193847b05f61f42072c44f090e26d43e88201129d035e2bb804b8096200c27484d703b61f8a025c0370f36012c0a780d70f0a288452f40d984d608ac12687b281af012c26d8801006e1e6c06b872f04d625243d940d78aa2053c3cd856512f219cc13582770d061ecc3868573079a1a544a2831715ed012e37480370f361edc06c87fd0096200424080d70f6600dc3cd80bd0f0a15442ae86710ce619e42f988590d06172451d80e50c26191408385ea81cb012c40080370f3615942b983cd01ae1ecc05e878501b21ff424086b90f86093439786950c5604441e783d70fb21f1c1b384f30b4503663fe804b1002120406b87b3006e1e6c40282770e1a02f43c286e910920f3406c822b049a1cbc34a83bd0221036624089170ce21a2423a84f508c20f0c33988bb0f86049c19c83bd07c1035e01b826b0f35034e194832f09d5012e0258785006e1e6c062c277006e1e6c38680c394be02f6123862e80971e041e0851f0ffa00dc3cd85650d721f0c025872f0aa2122413587b3017a2014311842d016e19c4339827702b2055c2f9868911761a0c386850508ea15cc06983cd01860c941eb81110d29030e203821d094a128c2ce845304ae003403785028097012c40280bd89261e0401b879b082e1d2413587b301ca0dba025c6e90f02030c2a887fd009615741d782cb017a11cc3fc830b1331012e01b879b054205243c086710be61a240e4815102aa0c0c13b8ab50e1a14cc28a403782fe099c3d980c50dd200dc10280f700961e0406b872f049a0ef42cf40d7900a157c4cf86730d0615cc1e680bc809703dc435870d018a05fc40282670f6600dc10286e901ae1e142ab855f01ea1cbc4cf867301b21a0c171857307b2012a07bc2670f6600dc10286e902fe201406b87850aae031425a80f50e5e267c06c82e30186012e085804a81b3157c06c40f5849a052409f878d0372016c2df40d98ce21a241de80d88097178402540d985220ac42df858506f613c4097403781ea05fc13387b301b20934397899f01ae1e14402867110b200dc3978801034e21b4518403790021ba40628829006d036640082670f661ba4062864d055e20a401b870c81af0ab406c40378ffa12040bf88050a96031413387b301ee1ae43e188b1109219c433c83cd07be0f641e985c9006e0a4409f872f01b21e1415480d711820cde1b0843481b3091c3c682df0b1617aa01bc17f100a152c3fe80c5116219cc45d86710d1217cc240884907a60f641ef855f04ce1ecc35c87c312de161427e84f5083218dc19b813f0e5e00dc54c80d9019a1e142f5824715a500de01b83af06d10cde06282670f6605fc40282b1055a17ac3c2859f066e093439742678c7203120f0ca530dd105fe07b8593058a0acc16187b302fe017602e870c82ff03dc2c9817f018b200c06281db8af2124c1f2417f85660d520a8c409082e1054402855512dd03de07b860b04c504be0fa853a8253042c089804c820b12fc48686870ae6150430d40f790d62262062c8030aee16e426b87e2817b0ebc16583bd0ff20dd420a843480bf1374400405d80ba02b43c2855105220b4405a86e9025202f4435874d0502200c4038429100203b408186150ffa282c42e87e280bb017402f40c3877a1ba202fc0c30e9a0a0413c88030ed2) (ReplayFast.packedGroup 6 0x4a4076875686cf2c2c541874b04ba066c350436388ee1a242f984f90aa21a2c2a38649046e14042c4434f8b920c5218dc671122d0bee2a8892d0ce2216417d42af86ee00a418d40f987f21cac08e85e4812703e4154809281ab03541688543055e0ac64d7874c855f0c0c06a839d0eb1035615883b10aee035428f82af0c8616e4255874a855f1e0c15740dd89e2295a06ac75705620e241dc8aa30b7a1d6c1a787430af215dc48e83c7078a098c03889968127024c06a840d01b90d561dc85bc869f09ac3ac825511d225fc181874d076208d21a0c5610ae613241af428f882a0a3c1d1433f923a15ea193c3ef07c61d2a18ac525067e148a17ac375013d0496170812505bd02864d780a0848723b416f41258216176a050c0a10e7e049418a8a2081431d340508125055a1d0c1a0826f05e905960b584990485028636b874d014205943ac8311077a1d5c1ea83750aea10d448e841513c5059605082890df60594188c3270e8d0596092874d0eae0cdc096c11107e603b2050c0a10eb6049403f83110ce219cc33c8689117617240b2875915461d4c24084bf04e21d0c1a781510e3a04b44f7434f8abe049416882310d3e1af427c8a1301b606f615585250a4606f419fc05703dd0c46092892d11461c740b5838282cb2a8c3a680a10eb61d4c24089170ce622ec0b2812d089a120448b867311761bec137874313f209741fd83e909661d2a0b2c12504961d4c24089170ce221640ef40a182ca0284188812505721d341a787430a361d6419f874b0d76270a19fc31108861d5c38e84df067e19ca1a7c34f024a12bc463434f8e960d041f48a3708b613b21a0c223030d0286188874d066e028219fc71d0ea604b419ec4bf11f1059609282b904960592050c32b0eae0cf43a9885f0eb2274c09282b90e5624c405086b6867b049446384f1057201fc240855d0cf217243408759097e14940ec87af13850c46188874c866f0ef436b4311824a0c443ac89c304460cfc0c387428623049428f8873118e142c188833708420eaa19bc91d0e960cce1fd857486230cdc06c4125935e1d3436b83330e8a0c4411183bd075e1d3c1a0833d082a21f40924341877a088c1f988d2867b16bc4d7874d0dae0efc3a383bd0e960c861d98320866f105c48e43338622088c41e8744864f0efc36b4311935e1d3418883258dae0c5e1de8680862b047c35043118e8a1d641ce89af0e9a0c0e43a873e85ef0c2c3d182f7073d0bee23c846685ef03bc21242f5910a1bea158c74d110a15e42dc857707d20abc3a584cf160225fa157c4d315f905c60b8852484cf0fa41c9406f80de02541c340e781ce0f2a121c24b056e17d43338970846b0fc42bc42118db209c437a41eb875e1b4a0edc4890915071e0538662834f19c442c886c82ff0dd429a41778e2e1d5c2fd87a482e71b7c12686d482cf19bc36f80a70da9058645c8006817b092c22580bd02b3042c33382de82af095434a415393961d720a8c24b02d60afa0a7c56d04e20a242b784650f5105261be8526827b097413182b1125d038e57980e2826b04d44f640f7960e001a07ac07f12c5008e011817681d715e455780ea81db0dd421940eb87da2372071c2430af101560718983100a1f0402a8579105e0e5c04289d880ab1f0407580550eb6260c40286f7077a09fc1f9871a81d71bdc4c18805010a1c6c00382690f5209fc1de875b07c62342072c0850bf9038e1268aee81b30f542ba40d7881a102c4f884c10919007e0f5801f02f103160048a0880bb102419b402d848e1834569858b0bb5002632580090e9a031401682810f6500b6004874d005a031402e87fd01ae093439789b51556188a02ec0c5005a00243a6816700b9035e14582750e1a1bc43cd40c5900600b428f805f8926017a061c3e507ea1f8a047c10b083a027a033c37507f204742f18153013d017613a879a80b3013c0b0402d8ffa00243a6880100b21e6c03387850aa200b4397805d100a023c3d980ed052e16f41408615100609fc0818428811f00243a6824d011e1c34023828b0012200c2bb82f50af1011e12682df05c2011c333405d90021e14016872f090200243a684c300ba1ecc45b82b3049a164c16f80eb0ccd0176400878500121d340f285ff0cf217242928a07058a09fc02e402d80121d34005c45914ce078c09885510902130c2ff8413005a19f433986610ba222ec295852502f229c425e845506ca0d8c005837d05ee185c32d406780b21e6c00480c3055a091c56982e10b16019c3338211038e08fa061c0590f3620043fe848100121d3426187b301da030c39784130cc214942788ae1100a16f41de8050818709244e040c182260b9a05ec5f50226112a02cc49300121d3413a880304e610a2016c481005a1572028c481122e00b6209867d0ce619842e888bb005900de12682df05c2042c333402d898604c40f1817908aa14ac028800b06220cd2004c02d096a1b9401b879b018a0022025c2010c6500263c280c100b2154401b879b043a00b425a804b100220a407b84bf0972131406c872f0bee056c1358979100a1ecc338867d0be6174449a8239053e023400483c104ee1c3411585c10dd202543fc80bd05b60c5433540bd8bde108c1d140098342088c35c87c30b460d7c0b980090bba04f408b866a809700dc3cd8a5f017a))))) (q (q (q (ReplayFast.packedGroup 6 0x77c0e5c2770395077e3da819387f20e8a011c55104621594338821d0be624d414f829102b608e40e4829d146619cc341867d01ae13c40b78277032609c45278275006e008c0e582510e061d8417c822c8047035c27985d102b611f42a886f700460e04367419384ee1594148821d04ea00dc0c981750e3620b40888864832713c42a88193039716541fc841b0bd61ebc0d3c6d3012a1c3a0c9c4f106de0dfc3da4175852623ea0b3c5770af20f94534414b936600da09ac0090ed1012e1dc83bf026a1ed43e087ad00961eca09ac3b90d021fe440280f90595005609a8101002a0c2430f821f0b3608e409580a5814a05d206bc47d0aa2069c2ae405788fa1f1c42c805680d725742bc83e90dd20ec41ca4041872a0104249406383c62a1a020c0410dde273c06b40418af2052c01b80630daa04c402080d70dbe0e5428983e90aee133c25486f3118e078c37b806b05ee20d20a5c1670dde052c45986f282cf248c453414b80821b7c0a586d902ce12d40c986dd055a12420c9c26f10f61b4a0b3c36700c610dc02086df02961b642ae86731176113c36a864113dd035e06b86e28297091c4e440d787760e52031c0410dbe006c36e838901ae1b6403186ef0296017c13786d28297052c27281fd114e06cc28981930cdd035e0b7816680c70e5402086df0496072c03186f304160b7c22585f5056e01842d2845f0d7d018e02086df00361b7412581cb0dee15ac1ca816f06ce1a4c37088b1090219c433c88590d12172450d82a304da018c14885f50b0e161402784f503de035a031c24b03bd01061d083c10dba018c37980410dde120436c8367116219cc45d8abb006e0c9c37b82c30d5101061e086dd064e1bdc10686d312ce0102106c3a10c75018e19386f707821b7416183a1072a164428580630dde1364289839c80c70c9c37b82c30b2213c42c9806305a20d9c1be88a508e61b8c338867310b222ec2318155085624940778253041a210424f8391024e06121e0c3a104ca1b621d0c3a104d20e8419386f70dba0b0c13f83ab912200da1d0c3950da621d41cec3b10dd10e562bc89e10dd90e1e19386de870b00dc2bb857909ae1bb21c1c375092a11fa1bec383061e0c34187837d073e1b121c1c99706fb0eb41dd83f90dd50de64d8803686df0fe42ca43678a9a279a1a7c45d006d0cee46c8036866f0f542bf8036866b02141cc432d85062a52193c5690c4216f2192c4db006d0c862a689c486370a243898287006e09c43e9431186420cc2181c3c5013d0bee2da8036859b0ee437742ab82b6121409a8023097e288c19681dd09f61492153c5590cfd08fe00381910d3a10141a4834b036d051e2228734825b131c29240e185021d8202bc6710bfd005e1de83af0ed60ee43b483bf0ec6005c02b83d50aea12d43b5804b0eee0bf43b7823f07260bbc1828611062610d422884150c7e051c42c8a8b0ee5015e1cf841501c22052025c3d507260fe41cf83130869005e1df8763075e1dac1de81cd0ec2005c07c8776802f1dd42af81cd0ec20ee43b483af0ed60efc3b183bd002e1d7c58483f3025a0bf43b9876f097e230c27c87c9090218fc32e8056802f0ee43b483bf0ec60ef400b876f0c620bf41f789b8802f1dd42af81cd0ec20ee43b483af0ed60efc3b183bd047e012c3b984bf054e0a2c37e82ab059a005c4a642cd87720ef4028871e855704441f9854b09f20aac2c189f508120a4421f843b06d61d9c54986a485571a3434888bb0b92066c29242a78eea1dcc25f83bd075e1dac1dc8769077e1d8c11f81cd006e0aac1c284f9054e1a3434888bb0b92015e28384510a4a148c006805706690a9e3b984f9006e1d840fe816f0eea12fc2af854b0b0627d406d8291054e092c16f42a78b021a8c3ae8943054e0d3c33c42ab8eea12fc1de83af0ed60ee43b483bf0ec608fc12a855f0a960734351871f133e19c433c88590d121724155830b073e10242c3829111210aae27c82f10555012e11f855f0a960dd4096808f0dfa176c14580370b3e157433988bb0d06012c12782ad05c6240c094404b809612d42b982b19156114211fc473007e12043b942058c1200da09dc205006d01762af86870cc21a3c2b985230b060f3402e4119823204ea0e0c8b3006d0696434839281bf037c38c843d049a09d44bb40df81be1b4c136803707160ee43864121877e1c1a06fc1c70df902c6137884e8037092c1568737047e02c400d812081631cdc03881508037229c0fe824b055a24c400d89a905ba037c058419b834a0cea06ec6f50dd2221436940d5838a0702051c3bd0ddd017e442805f0f6600dc00480d50ed21ff409b84c30146120406e894b122d037606a87fd090200dc26180090ed201fc40287d90c5622c433c85c904da1e6c159859101ba0b8a051c0090ed2035405187fc832f19cc45d893c830f19cc48b40d58af221742bb83ed059900de18880370e9e0ebc36b4037806e0ac2050c55b063500de01b8885006e0c0c11181870e860d9c01b80d50e8a1b5c1818223030e1d0c2df810d077a0ddc1f98432806f1bec01b874304ee028201bc6fb01aa1d140cb873f006e098c48f833702260ddc21984b3064d065e14480a1864a1d6201bc3370d4203543a280f90eb6028443f87a30e82226408e83a10b7e0c1401b825d0e3a066c0cb82fb064e) (q (ReplayFast.packedGroup 6 0x24d428685bb057a176c2f283790ba6026c13a871880c320c438980490df21224000891b0ce221643dd859109e201842a6883b08c61bf40bd86fe80c320c4389891b0ce2216400087bb0b2213c4190830510e20604385821306e6083c02486f90ce622ec17e870d0d32281446484b505de0ccc29f8719094223c418c8061087d012600082fd0e1a064c162854d05ea0964383887103021c2c18380490086173a162c50d0b760b1217ac3bb00cd096648d86710be6000414882b305721c0452186fe832702341d18001011a064c438820b05fa1c3421084230e160c1c17a850d092e0962183c49f07660db4488831d0052013217ac08d11e9064e000820b0bca0e8c210858d032623d4162c0010416125c12c827d888e1c2a0c9c49f154d019e48d86710be6000413e86ff0aa2019c14882b30e02087411b808d0326069a033c6d300ce0a661fc89be80cf00044188713123619c442c85e30b2a04a4278850d0642019c38782f5060d09f60008ad104fa0fe438782fd0e1a000455f84170e160fbc09480ed069509f6439800080cf07e4033830c847b246c338868900020a44159896f0e350696246812481ff102421c4001922a000438182fd050210a438c409b8aea133c4894001858a1c0422e827d058a1c040d286ff07be1be438183430e32246c33886890da6026c40e855f053220c43898001099212ec4bb867d10a21534382869701fe161c204840f0e1e0e8c11e87c4858b0d0c225871881371c6c1a1871910621c0c40e81a50dfe241404d41a586861c644188713000212fc38b84b504fa25dc381823104d609443808201054e001a000c27d12ee1c0c1a18719044620c4389881d0e0a1a5c13587010da6001c08b8191034a1c6c35b83c30dfe094414882c502de013c00041a585fa1c341a1871910621c4c40e891b0ce61a0c23988bb08a20bbc2af81a484fb1c0c37e827d06861c621a5c3ad0e0d0d0e17e8577089a15e219ec48115cd0cde146860706bd0cae04785da85fb0ee4369423f850e0eac1c740b9923605bc19583a7089e0d241a583cd0ce60bf411f822304fa1c0c19b871702760e0405c81b8866f04cc19e423f8ce61a0c1e6832b074e0fbc17e83fb06920d2c1a186fd0ae612fc4bb8717066e08fc0dc87010276112a19bc22707310bf63398683140507061558330829f053c3bb4015877a0052075c25108190056075877700aa1cf40e0882f133e19cc45d801505fa076c41142fd907218b436841c18d0220e200ac839002a0cdc417401581d61ddc0e080150f2616b451040158ca61544075877700aa1cf44cf86710be6070409d867d0ba2216441c87cb0a3e050c1e08627075e0efc368860105fa11f40ad8823002a27ca0e0c7c113b203ac3bb80e5107103ae0a7882f01d61c6c14281c089230b4410a80ba891f0a2437a448d8b7e044c363448b85561cb223dc6c3026911e615b833088cf1b8c1dc87d088cb0a2405d445f84da1ce222ec2910755116e16687fc88ab15dc17c86b2879f20bc00383cf13b10c261848006889b0be44734425884a1bb2225c26b133903de0c8897a806f03dc01b416782ce00da221c929006d10fe4328036847f08fc01b41a18342190a02fc1a100bd0e2e1c58036825f04bc01b443d95f200da21bca8f006d038e07180368857234401b41f183e200da09fc13f006d10965798036800b001401b44138e2a00da206c5b7006d102e0d08a60819f033c01b4401834228d21f4caf5006d0f86528803687bf211401b43d38342150a041c083006d075e0eb803686030c0401b43cf960e00da1e5ca4b006d0f0e485803687832b0c01b43a192d600da1c8c5eb006d0e064d28036835b06b401b437f92e600da0fac1f5006d0df647f803686df240c01b435d921e00da184c8db006d00be0178036831b063401b41a9835200da103c207006d07ce0f98036832b065401b42f989ae00da17bc1a109dd0bb60d084ec8323064401b41fd83fa00da01ac1a10069067e0cf8036836f06dc01b41b5836a00da018c031006d0afe2748036836706cc01b41b9837200da15bc4d1006d0aae27080368287050c01b41ff83fe00da100c201006d080e101803685470ab415f824311c90a7627880d684db1bcc1368717053a20ac58c829d105609b438b82a305061ef2153c8e3006d016614880590b7d0a7614e83bd110d0a8e1268920853f0a74379426d84da0a7c41587ef04690a7e143803712da196214ec3b910010a4e1fc843884db1dcc37983b9100202141de85fc84a70d7401b418f831e00da0e2c1c3038a138a11cc0db142d06c60d88036843f13e406b420d8ace18920efc47d0aa2008c2ae41c9802e1b62011c0230ce211f40ad821d054e20d20bac719079e0f5c3844025877a1bd2011c21d0ce217cc49a82910aa2056c11c81c901ae13c4011802502ea1bdc417826f0eee1a040e5c3b9001105d62a8821d047216541fc8395039500960ba859507f2069c01281cb93421bd2012c3f1004905d6417871b0efa00964428a408047008c2a882310aca19c4176821d0be624d4148815b0472072433c85c90ce622ec33e85d104aa035c0e586f702ea2014562847d07e6009441682ab10460bf4366402582221f7c4328025006d072e338815b043a17cc11c8935052228cc2788275006e077c0e586de83bf09d401b808d012a) (ReplayFast.packedGroup 6 0x6ae0ef881c834f087c40e419d8d021ff438883850aee16e417684a9033a0054360898e833b1c441c285770b720bb440f821f088d06661f8857a832f0ee43fe419383221a742bc40cb819600020c0c415013d05ee123860d063e04920bac415087503e61f6800081ef0fac0004085877a0b2c0ba808507c60cc422380f70fba05ec3d683bd059605d41f980010d8a0c341cf8a8d085e0a240e480f9048e1f6c151814b04e61e5a0bdc3bd059603dc3ee817500cf0fcc03341758c7a223c0428229059503de1de82cb010a0f544188a6c810b0b2c1de83ef065205d43ee817b0392001c1cb808500021f74145827701ee1e5a0bdc28904e20a1c3284175862e0b2a0aec2a106b5051e0c78129082503e6111814701f200520a3c223000e07241de815d0abe153449b868b0ce219cc33c86890b92051c072c0e50001051e2af8a1301b613e423b854d05a2147c14582770286251c0ba80d70242051a0bac55f0d4e06f4222859882bb091c0ce800105160cea07cc1c907720ef409a815d03f203e4186415d88ee0ebc0ae879d126e19cc45d8175101212fc228827705de0cd40004175888a19920aec51f03a1055609d843f00c21ebc0cc810b162d05463d0880911fa1e2a0a7c3b90e4d04f6239847d0e69030e1ea80c282730ee439740c5818a1eca095c76113aa1efa070c0e10ee901fe03f8a2882431a0c22786b50ae60f3422f8481124d04461cb8101810a0002054c21d06d218d42e683b70152129412b40e390de000206fc729077e1b5206ac235000102e637380008143035406d831480b30b2417d8518802b1bdc1dc8059100a038c00a87770a9200543bb805f84f2017a041c0830001024e442800080bf0a1402f8000810f0fcc0004059905e053c00aca5b002901561c180ec802b208c02c808700aa1cf437b8015009220b2043c6f710721f0404383170ded021e0498086813704440004093812620bc02a873d133e19cc45d84890dee005441684bf1581024e1e6882f01262b1409e81910ca5024e02a873d133e19cc341869b0f52159404980150ded024e575882c80b3208c02c808793062012037c3f5086d019e141800080b3015439e86f7002a20b402480e3079d00de14180370001012609884c314d5008e37a880f052a1e9a00dc84f0e4609343af400185fa000448d86730cf21a0c2e488310e26012438b848100361bf402c871b00ce1c6425f80870df201bc48a86ff0aa2002c4bb80930e0215940118573079a026c050825905b20a4c0d340a18b2a13c428b8525025228b204dc0590e36245414c86d2812710441598593031e106c094839105c5021e00d809b0df901be02c871b00361bf4024871710621c4c48d867d0ba200041238a3902aa241c4bb406780b21c6c17e870d00361bf4024871710621c4c48d8673117600042b6838b0af2026c26183a70df22ac4005880b0dfd016600d86fd000201644bb82470dfe07ac38788310e26026c37c80490e2e246c338885905e21b4c4a6812080b320c438980490e2e130c00d86fd0902246c33988bb0136266c37c401b90621c4c0248717123619cc45d893d0686246c00d86f910621c4c02487170ce622ec34c85450e31006e36980490e2e000441880df0e021c4c240891b0ce622ec33e85f100b2006409c821508a61bfc25f801b0e3101660248717000220c406f87010e26120417e870d00ce0a4415982ad00b21c6c37f81eb0e1e02842af86810e31019e037808680b3012438b80b9000220c406f870102de01fc3898481123619e42e486710d1217cc33e82d10e0a1a5c14882b3055a16fc38d86ff009e07ac049820d13d6085402c84e30d0a1c3c04680910f461c1c1b28067098211b40ae85a08173012438b88310e26065c48d40878002037c05c406f80921c5c000883101be1c04389891b0ce622ec037815104962b941d0406f90fe07ac4c3870e80cf06ec0f7852a80c304a421f404980c21be404d86fd009208fc0bd404980921c6c0bd80670e02152c00085bf047a10243cf80670e0200042df804f123619c42f982ad0dfe012438d817b0a9608f411c86970abe1a241488585038a0d441ab86850a3e12442b688310e2619cc34182fd0e0a27ac1a085710da605d403785c480c3012438d817b00ce1c042a5800100c2021c0c982910b7e0b6411e804f08121e24024871b0a96246c338868902f6157c2c286ff10621c4c244816f0302019c33986830cfa17442f9800105a21c1434b86d3049e088c14686070bce157c4f584d5068206fc0e18a7109fe0f5c010810102561682043c0670e02021c000419380c2207437f81eb0e1e20c4389891b0ce221644f98305032621fc1d2419380ce02e612f8700810f24540d2406180c20bf438680b90326021c1cd4193923620c438980610dfa04cc2448673117627ea05cc18100ce1c0400082ad06fa012438d817b0abe20c438982fd0e1a26a405c870a80c3060403080008303246c33988bb10621c4c0bd82870dfa026c0ed86f880cf019c0bdc71905fa1c342bb8579099e0e9a04dc1c70001019e024871b0a96246c338800104e21bf413a8977048e1bfc0f581ab0e1d018612389768093019c4758001123619c42f980490df2018414882b305721c0437f821d126a14342dd827d0002018414882b90dfe012437c891b0ce217cc1598701043a))) (q (ReplayFast.packedGroup 6 0xd1c0628093018a09fc2214051877e1e5a021c04300a206fc04e40cf84fa044204ec0c501f602741ea8007064e22e4124827f019e0a3c1d7880881f704044338006813b152c388826d0902157433988bb07aa2a5c06c40518086152c02881bf0e2202744c4855d0902117a04ec0c501b212d41ea80510ce622ec003839305de112409e845080a306fc02886790b921cd4062871101b2277440f84b503d21494038c4f91039014619383bd00a1016e09e881c80a31cd42a5871113ba1572021c14d0fba152c0b680430aba19cc45d867d10a21cec41080c505a21bd41de80511056056c1ba880f007e0394134827f0f4e03ac1b7809d00e201340fa83cb04c6016c1528007115205d42154051871201440f480e501f609a416a87a70522235a0adc3af0de905361df86f48237021c081c39b05a6032a022c16f154a0582021c54b02da157433988bb0cfa21440b78821018a05845528297008a0b540ec804308be07940ad8007020209a43d382a701a610aa021c1d900862072022c6f5029a040c072404385a2066c1ef815b000e040413487a7054e0dfc1558033008a010c08d83c282db2604410415b94f60b441a7414d81f61bd204fc02b013e14ec1e2826503dd04ae38882f7029a200c1f783e3025612bc3f9412b8e221bd4015837502561c444ff414d8e220692095c32b0a75029629b802b85860f8c01582ed03c100ae14983e30e2200ac09a8289100500ae06083e3018a12d41e6871105ea0ee437a80bf0db2053416380a5031200ac09e884881831c440e983e3052605b40c1815b03a60f141f18711029a0dd409580c1013d074e0c185310a5a056c1ba895e83070bac1614181848609042ed40c1825208e4060415b8306119c0c180850efd00560de801481e308a412c40c1885e0b24094402b899a0d240a680c100562af412140c1829a13341a4871106ea01e424d80090a7a07ec09481d3135a06044e840a586ea0534052849b0a7a176c12d80f0814b05340c482c702f604f41e684b5029a06240ad80c100f20a440048711014a052c11c8849034b0ee437a40a5834a01e400482c70e22102c11980a481831c440f6823d059e176c060415b80f20a44004814d03120b640ad8229148a091c03c800906ea0b1c3888279014a060456b427982b6053403c8009069208cc15b82eb066108ce13a87ce82b7091c03c814d03120dd416384b5079a1c4413c81ed03022124052c4b50dea2084180879102622ac40ad863f0c8e17cc2e880a5046507b6424873a80f30d4c1f1834903da11e2015c2c7029a12d41e6871105f60bdc06f802b00f2212217bc71105ed0bee17b8483096a2122015c24d041600aa163c2fb029a0d243888375092a14f4163813a85f7060c176800885ef1bd4178c3bf0fb90bb6165846883db1c4425582f681e303c404f418389560bb20a6c349095207b4004814d0306091c16884f105e20ee40b980d70db50bc629784a90a5a0d2423f82f085eb0ee41c342ed869207b20a6c34909521c44176814d02f6060a0e9c2930661060e38884a906920cc41f1829300121ac40b6c283147d053629884a90a5a0d2438882f5029a060c0e9814b06620f1c1f180090d6228fc1dc80c503f20ed4135846702da1b7217ac32509520d2425a83cd05ea052c19883e300121b2422d86b109e20ee406286d500ae07e217ac4f10e22143c107813d10920bd20c1c14d03050bd639d80d70f210bc61818330829704a40a542ed90620bda0a6c14d05ee264a175c3c5002900ae24e814d00550b9e04d82e6859f08f411c804c8313127c1ba889c805714f40c4837b00550b261078242858f111c51882f6858b084c12c42c3869224ca13cc9d1001103be022804304f2178205ac0b501c6100a073c0ef01cd08b6044822c84c31ef438887be835306f41d14001805e00020bfc49502fd065600081a904c103a60ca832f07d2097407482ea857b03dc1cb42bb868a29b20e7c47b08aa15e20c2c4f1048500a60148377005e01b20b6c26304be073c0b6823f009a07c40c242b9837a0e7a159c43900d2042402642a389e2005208ac2b7025d02d605a8404819302d408a4033816a00ca000c0c90001031e063800082130424000410f821e000214cc3f100010a561fb800085270f9c0004107820e0002017c02f00010436086800084fb0ffc00040318062000213dc3fd000102b60568000815702ac00042798b020b3a139c5810a3909962c08426802b163c00a42598b26005212bc5910029090e2ca80148483106c00a423f858e005211ec2bd002908e615d8014846b145c00a422985660052109c2b90029083e2888014841b142c00a41f98a1a00520f7c58d002907ae161801480970ebc025405987a601620edc5530d1500ee01f803a80c712140314177827605da0e8c55f0b0906662a685a8822f082c3994085877e0212062c355018903d620b8014813b027420e83a2803b007413d800104ca09e407a8117156615e208bc2f910f6071c0cc40f584f6000413c82fa803b09ec2ef4013848e285412182408023004400980f50d4d000e0b78481022e1124566801d0005063e0c78014838f0ec4062c0c504f204d20c7c18f11dd0316062800104f604d20e2c4810eaa29ba062c0c5116906fe1de8326818b0b4412a80c4837b0fe400a41bb8ee22072053c0a70ca9) (q (ReplayFast.packedGroup 6 0x45419840838002254c159404f8912026c2a88979097e19e42e4804f05c601be0ec83910a4a09040c2404f897e12242a889790ce622ec174809b05a20a44114823d059e08e41c8804f010606b40ed806f079a06f41594083911a1da2037c4bf091215444bc867311760ba433885f3035a08ec3af876b043a026404b404b82520b8a022c229031e04a40a840358202032c0b1843306ee0dac01a40398006026c0438439086609041c8815d010500a611481a4800700a4340800300720074025806f008a1dd2037c003050600a4072800303ea01ba034c3df00d1012e001804b04fe00a4001801d01720442025c00300de007405c8775046200a401c8085009601a44c982690f4e001c1d58191085608fc06981f1036502e6001802905020a0c118801d00d20722037c6f500060a0400186f5005201bc36c80af85060392037c6f505121bd43eb800280d304041a74029800611ec01483b905020792029c28701c100a6001803908f60ee40f2828304d60bb436e815b021e07fc014404b84020dd406087328007014c001804b0e2203640d081e901b212ac40a404b80d2012c001406980a6021c2bc80030f7e014c01c82870ec2040441f822e80970a2c3df400382ce01bc01c804b00a6016c36f80030f7a01a450f40038902000c2ae8937015d000e25f82230f561abc33886730be622ec13b879507be227c3bd80030786154411080910cd101be01c804b1326038c029404b8ec20a2402540538d6211ea025c76104e202e201cc05300721c9413f804a80a700e4029873b0aee01bc073857880a700e4029872481cf0f94064c2f90e5900e6025803904fe0324073804b007204e4340814915fd04e60258039027209fc075414983d60eaa09cc28303ea0792073c03908f60ee4025828303c90306060830101ea10d2064c03900a70a0c0254039819204e2013c5b10cae009c01c80530291032636f804b077211ec0fc822b00d306f40d4861d002a0cc41f180e7087201a40644015841a0052115ca1f0dbd08161068241083e04520fcc6df077211ec3de81f9079a2bc43da81bd05720e4c21a806906260d620fcc04b040a07e2057c54f015e1ed2102c05b020a10040938277113e08ac3ca819104a207ac12e41fb84ee1e520fcc10902730e543df410985121d82025c04b0e4a1b5400e813901ca1c7a025c10900960a040f283b908f603940fac01d002d042636f81090f7e0a6450f81bd002a09640ea82b282131b7c084804a83c30ee423d4109850e1d841dc81e08097012c084847b03e703940f6c01d0391044604381110ee907961ca86f482130e241dc83950fae28fa025c6df00961efc0f286df077211ec0f4808701da0dd4084810f086a013407a820f022a04bc15587b083d3021436f41e58f7a078c3b086b103c1078e02d84bf091204cc53941e181ca11ea0b3c1670f7d056e0c7815b0099076e34188bb08a215cc2b082f30ac6159419b41d38ada16ca0b4c24b055a05940b48128813f0a440e8405b813e208402d831b0edd06fe109824b12c204a20bfc375092a05fc01585aa829b0534333419d81da02120c9c09b04520b82056c0ad066105b6170823d072105960fe824b05b90576043837106ee29b20a8c25905c609041c8411f81ea0cc2051c29113fa059204fc05b0ede027c166805e813f15dc17c82bf06622a1422d4083859e0b8a02dc05b013e1cd202dc0830f16016c41080a30339020e04187b900b6208405182470d0208b414c8a40814f081418f816c813f020c05387b8811f027c219405b8dde020c3dc811f049a016c04187b9023e091c3c58551011e0a4416c83bd0326157c48b86710d12161c2048151103e0ee40ed87fd01ca09dc3d085bf02ba14a421d415d86ee02120a8c0830f72047c123878b0aa2064c2af808f0522245c33886890b0e10240e884f10be60ef416c82d7032e0dec2df87a102ba05420cbc43b005614ea0c9c3bd023e020c3dc808f05b20b3c1d78809037a064c3c4881e8327020c3dc811f048e1e2c047829104521e8410e83af10120ef42a8824d0e6a25e433885f3046e02340d4408f877a023a0bac53f0a760a7424a408f832605d404187b9023e093439a82470f1602141dc83af06ea1ff4404808f00560adc21a8415062105d60cb8174836b0b8c218853a834f095c0cdc4f101ae07e20cbc19305160ef404187b90136178417181fb0305064e0c983bd01061ee40cb811f034e0b6c08f856d0335069e04187b9023e093439a82470f16207c1718391034e05320cbc3bd01ca065a0d2c18f02b60e44026810d05c5064e40f80830f72047c126873503c6091c3c5855112f219e42e4897d0a4a13c40c98256806309ec01880ca83370c241138655033609dc3d0419b854e064454981b1069a13aa0c9c3b90ffa207c2d383cd0516044203bc16500ed060e48f80ab0099023e1ba803b011e035c2ed895682eb09d43d040138426004a0b6c2df05c207cc094411f823e08aa0b0c11314f9047e08f86548107020c13f816113be08ba057c2b906160212041c16d010602ba0adc23f02b5020e32a816d0506020a0b6c82102da195413487a1032610aa0b6c30902c3040422d415b8156097a0a6c24104b103fe01981b4807b00f42a5829101fe25ba09ec20d04ad040e109825681f7084c172409d810e026c08140438086) (ReplayFast.packedGroup 6 0x16c000854b131219cc45d8025091204dc429400b88be0004021800b0e2207943df800f81361c441dc8803010e0672005c3b100be0092000c001077a002c0078063002609dc36e82290535004e009808b002a016c031856d0002124c0808397057a0f3413d80b5024e0412009c00f002a022c00580290dba06ac009408b8002003c00a800b076201fe36a86e90202075a00ac01500fd01b6144806c80ff018c03f808385121b6203fc063001e01d636c806d84e22a22031c06300da0094000406f80ea1862036c00f0885018e249800080270b4400980ba80af023404a87a3101d00e604680950f461daa007c81d0002016c01c800f026201f4012400f80720004007828b0049003e000800b001e0ef4025c6d507620126374810115b625a2023c73b008b093456e40398002005e1de806a801f000400781c9050e0092007c1c900020ec402f400b801e005c13f800a802f000458d8017000207b40678492802f002c000800f05020092005c0170002002c22181c6802f005c0054037954219ca005c001077a1bd400780010016071c00e86d913260cb2016c27b01ee0cc2005c001077a002c36a401b857e0322005c001077a1b7c00d827f0016016c00d856d009200b41c480dc805b0a7c013c5790b7215dc07c898c8037002c00d804101d5006e07986de802f00041d881ce8017002c00ac3bd0001002e36a86f5001e002c02d801509120d9c2ae8673155200da00ac0f3001f2c6c000400b88f60ec400040038116032a000c3950002003c37a40018016000c0008015049606fc0a680fa802b000400580030036005c00a815900020b840014017808e00e400b401b829a013a000c00100060b3c114800b02c200560b7801a8003000c167800b0002058412680388003009c00182cf0226002c11e86670472084c114802f000200b41bd8015087600ac0cf402d8006002c109823d059e009c0b0824d00fe044c333805b04da120425f88b10cf2172401683610546148a016c02f087601b414a817d037206c425684ea800305841268667022600b403f802f0cce016c13684bf116219cc341804b008a15cc1e6800101660cbc069819e8097271c36c40458aca2ae2013c003059e002c0138160805b0dec047401b84ee006a013c0030016009c1d7802c806b254c000402d849a06f4114879d04e21daa013c24d0452084436e4017828e0972005c0270016003e001800f04b20384167400f837a27fa005c027001e002c001803504ea03c4391400b801e009c0018017058a009c007805b0006005c00581bd13ca00b41d782750f3900b6001802d00730a1c0e440178006016c00b825900b6000c00581bd13ca1e1c001805b034e005e16780e1047a002c0de80170bb6279200bc1bd059e044c11e8017001704c4486866100c613c412b82750452084c3bc83b90015003e0138003001e00e422f813b008a015c121820f0095015e001879f059d0116001803908be06f4398804500ae0ea404c872e80af03d412081290862083c09781150915011607a8241059e07bc1bd8379022a1cb201cc00300b600d401c82c5097e12043908551116219e42e4806f009e011413b87228073000c114872304e209dc01c4035837a28ba007c0270006003c01a82c50006009c00780350026015c094808301821dca041c003004e003c01a821304820e4405f405781ea06f41d78085029e203405c80ec806b000c01a8259048203d41c882e3025210c402b878f041e04bc08a82ab1401015e120839105c610c4120839101ea06f41d7880d033606d408a81c0808b0b8c0c78128806b000c1678113047a0e4407081bd002f0ebc042880d06ea023a007c02700b6000c01a82130026005c25f84890266137c144890d020a19f4339804f0cc2174445d81d907222a7450783390a56149406681c3001d00d602d8027000600d4041803900ae011413b877880af12fc244855112f219e42e4827701b2090c278852500ae076411a804a81b3011406c4083804e000c11480830ef209dc01a803980720ee409a408380060b3c11480350aa225e4339808304ee0364070c11d010903660de8ab88107016c25f848911760ba400182cf022608a41688039026a020c34a40358006088c1448271049e0ee401c81930f35009e0f28035004e000c36d828700261b6201ac6d503ca009c01a86da8183083c081403580b6000c00986d9042604cc01a80bf8512013a05cc097040a0cc2027c09b05c500d624481d9072204ec12086f3048612fc48688f6804f079436a80270516013a013c05b009e000c04d80b9004e021c14380350db1009e370809b0262132c2a886e9076a0b8c0ec8941004e1bcc0cd8180804f04c424484cb12f20414486867d0ce60f4433085d1117611ac0bc84bd0476009a05cc003045209d436e404f83ca000c027804504ee1b7204cc09701ea04f4396409787de0c8a027c00305a2016c04d8039009e025c0b9816d05cd025e02280090446026c2a882d101320b8c09d86e1012e0a7a04cc0450012088c04d855105a208f416783910dc2025c14f819b06f60de408a811f032d025e2448979097e1a543398083879a076a027c0030072016c04d82d1009e1cbc38f80bf02a2026c11482cf0472020a027c09b009e025c171813b053d025e04d8229047a0b3c11c808305260a5414f819b06f6)))) (q (q (ReplayFast.packedGroup 6 0x40098489122e19f42f88289003a0b44232803b119500760f180108027004c03286811056017c009800b0d0220ac00e80b1055a0dbc030401d83ca01ec340805b002204cc24485ed0f21004e0f2805b002204cc244800b000224b433e86730be222ec0328013046200743408087003e1e9c10b8a9b0449007e34085ca803b0c3c02d8011000224b433e85f1043619cc45d85d10ce21a2409984890a960b441c4807b04de1a0411286cb0a8e08644f784570982186400f802103ba14842c2858301b606ba009c05b00220004496867d0be20794005801d0d021e44465807b0b95004600980010022002c011873b0abe016c28f84810242061a011c3d5150a006c2bd40178ada0162008c013002e004200cc28303f5005e000805b097e12042a58917110201c402e40118026016c24080010022002c02187bf07aa15f425a8afb122e00dc13340118016006401180110c9e0724009805b097e1204168800b000209c442482890d560f3402580348023008c00c80170026004402d80010a960b4400588b10ce210f42f986d90ebe1a8c3ae8505009600e2011c0230016004c00c82d1087a1a8c0294023801605a4008c01300b60064000854b05a222c433885f300210066009805b0002002c0fe80170046015453786710d121a0400c801d01621e9c12580a301360b7200cc00b02d20062011c68100890076000805b14de19c42f986810f221e9c150856b0ab6008a00cc1e50026016c240800105a2005c187838900161a0402286cb0f221dd448b82150ce219f433c88590be2172400c801d09f22b2c41b815f00520aa418a84b5098201a4093819900de17b2034c68103fa06cc0c8867680530ebc1b1880e803b1a044f440178026002c000802905a2010c00e828300d2005a014c02900cb02140f240558eea0f545428a2b0af500ee039809c805300a4009800b087a0152014c013005200ec02ac6af0096139a01dc0010026152c02d88b10ce217cc005803b02d200460088053903a012e02d80010a9622c433c85c90ce21a2442c8481097e157c00584f90d7a0284509403b802600042a5805b116219c413887970076207201ac09b049605940b585f5006a10ec032835d0d5900ee000855f0ada016c1d687c9112d00a6009801791861d8c02d80010a9622c4338855f075a1f243b540138026005c0148725003a02bc38f402988be00ec1ba80130002005c005813b00be00a438f803f00560f8c1f7853f0a761cb4278804b08de245a025c0010a96002c338868904ee1c8c04f8154807f017c09d80ed000e04a40898143031a06c40d982ab006500ee06f80178026000400b845f070e00ec01f8a1f0e22012a01fc711007e012e057804a807f000402d803f08e6245c33988bb0016080438880590ec2039413b8795113e0a9c25a802b1581012e00e81cc8077000400b8085070d00a6144805e802f117c00580010026005c02f8117031200ac15b805504e6075409f82890391005e0058017087a009e04286d8802f004c042800b00d9004e22f87110002010c130873b0e221bd4178871100160dd408b802b060210d420a89fe8017016c005800108b200a40138013002e0eec03e402780260efc3bf4013804e00a40458012804f00a401d8017077a0a2c0254013805200ec52380010016147c0dd801700a6093403c87d10dd2004c1458275122e1e6c33886890136152c0a7808d004d004e03c824d0002002c00b80530abe004c344828b04ea27d404d879b011b0a44046407980a60bb41268017051609d404d8079011d023604682dc811f126404d824d0772274436e830b011a0b7415785be811b08240fb818280f3000400b855f0016147c0dd805b098613e4009868913ea0a4416e81d9025a29d432f838d15d9014e1d88008807700ec02980790117005c03ec28b01c901e6000806383c20e1a029c0170ada014a01dc00f0001005e02d800b000211640318029008e005c014803b0d020022031c00100861efc00b800b0a3e06ec2a5805b0986157433988bb007611ec1ea8ac08077005400bc017004900a60e4800b038a016a013c5d712dd004e02d800b08e2000427c863f0cba068c567400b80520a2c009800b004e039414f4027804e0214014828b002600ec013800b0396017e04d808701d90126126820b05cd00ee014828b002600ec23d80e5001500ee1dc802780520a2c00582230026009c01d86e3076a04d404d805f023500ee0248013004e002c1118383007604d4076817f012e0f8c28483308077004c013804900762742024c05b00921b54098807d0051012601480270026002c126820b05160b9a014c01300520004009804304c20124095806300aa0212031c049010a002c00980010086098403187110e7604ac1ba80ed021604a42ed80790f22091c15a8123000d01e602d813101ae13c4314853a80c7004c000804304c2002c031800900f20214024407980261c440c4811700f2102c254844080c70ee4024c1e500271fbc009828b077a0ec437480d10de9009e1c3800080270ef400580270762016c00984cb0002152c02f8049073a1b5424489890ce622ec4ba405f82021ba2013c01305022c6a009c3bd004e1bd2005c00b0391003e1de838680170a140e482870002010c005801304c2003c014c82b0d020a7a007c00f03c900561dc81e48027) (q (ReplayFast.packedGroup 5 0x19c41e883db0ce622ec006828d04aa005c0a9400d80b60ba400580010c0618142ec8419096e114427a85c3001a046200bc05b0902000448b8673097e002c19e83b90daa1a4c36e86e303fa264c02580b70932268a009c00b0012011c14c801a8013000402d80070026005c24480090ed20a2409988030e22200449686731176214a004c013000e002200bc013000e005c401801905121da200cc013000e0046008800b087a1cba00bc0110016001c009872f03fa1c4405e81bb026a1e1404085ed04de049c3cd83e1018615e2009c01100b6001c00580010032005c244801507ba004c14f813b02f6245c4248671096a21641dc86db05da0dd429d853f09e21f1c24a4013802a016c00b84890025005e011801d0022002c00c8001000e03141dc86d502e6005c0104023800e0bb200ec0110016006400e84250035008622f8125029607540c4401b8f0615ec21e801a803b1cec00c800b0022075c003808880330ee40418014802f016c240801380022c9402d40118002018c003c00703e6004c0108011002e1d82008c0e5000f0084009800b000e0f8c1f7806704ee1ec40748794800f0084141801100260084000854b00b6262433988bb004e008c24487bd0032002c1cb840d044e001c02d801d03220e4c1778451096a0a9c0db82070065009e14181088047016c0088021097e000449686710cf221642e4802310390086009800100861efc1ea82610022227c49686710cf221642e4857d089212d4011401f8b7e10fa00ec3290855004e008805b0912004c00e8021004e007c01a80110002002c0148037007204ec01f837501de0f8c1f7802b0a7603fc13b84b10f3100e602d84890002245c33885f30f1e22bc3d28959089100de0148037027600fc1ba83e30056257c29d82a7092a13c406b866c806f22bc1228191054e080c160403580260722013c00b0002021c04d80e50ee604ec01e82e2803f0084009800b003e009c014c24702f6261200fc08500261b6401086f30db6002c09d89e7002205bc000842d01ae128436e84f1014a002c00381430322007a010c01d00420042011c05b0912000427c814502e22b2a010c05b097e122400089170ce622ec1588848803f002c1c982bb05a606da00ec0130022002c02a801d003e00843c8882b00ca04ec01f8375005605d2010c3d5150a0cfa00fc00b002601540f280650022000449686710be6002c00e86810f22087c02b85050f4e19dc0c8842b0582098c1e4811c803b091c053401380260074144801f00be228200fc0130512021c138800b003a05dc00f802300421b72011c087001605dc0288021855a013a00fc05b0022) (ReplayFast.packedGroup 4 0x5e0058007000a10f423d4011800e001400688030f362994003800500210056029880080270014003800d100611ec25a8829022e0b2a006c00901a9001600082f50026003402d80050912000400a89170ce21a2443b80010012026c2a5800b02760b8c00f829106f607444b784f10812065a009c00d002a000402d80050912245c33886890012026c005854b000e1a5414f802b0276013c14881d109e214ec1ba82ec801b0054000855f00b6001424489170ce61a0c58786790b9222ec44080090136001c06284bf10920ba451183cd07a2004c0ab800b001a165a009c673117612241c68ab6801b002c00085e9083213d425384f7031500160068001000e0314002876103a60052002c0150012026c005800d0026117c00281c88027000400a80090136002c0068007018a016c24084bf10920f34009871f035a09c410183910e4602ac2df819480270ee400a80090136003400582530db1003600082f50012003422f8049148900360008007018a004c02d8481097e245c339800d067a0ee436a86930dc6012c03b400d8002001c06282230026157c2a5805b0016002424084bf122e19c442483d107b619cc45d800d051a0ba434484070be6005c12681730e4223f451d850508c211d404880a8802f088c000855f00b6002c24084bf122e))) (q (ReplayFast.packedGroup 3 0x1e003800d877a000a003c01100820044003800d0dd10046008800b000e1bd4009807f00e9004e36d881d0016077c544400d8dea002c006810104222a22006c00b03ce1b6413886dd055a0df40068107021a0dbc02640118126001c00582fe801b00b401880ad018d0026000805b09022c9a003c3b100050016153866e800700240038005001603f40018009000e00143cd800d100609c409a400d88f6026c14c86948007001c002872f08f60024005805b0022005c006848703761f44001802b022d003600280070e5e1ba40068011002e002c23d80130002200c00486b9018a21241e680150007026c00f802f0005) (q (ReplayFast.packedGroup 2 0xc24980010016110c003800d091d0006000800d00d50006001802500060004007800700060f64004800100b6002c008847300090046003800307b20024000805b00160044244800584ee212425a800d0de61b6436e813b00090046003800307b2002422f83bd0daa1b640a0866e800f0004003800d070d) (ReplayFast.packedGroup 0 0x1062))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h66 h73 h76 h113 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4136,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1221,Z2375,Z3599⟩,⟨Z459,(R u30 Z1515 30),(R u60 Z2658 60),Z3868⟩,⟨Z776,(R (R Z1761 u66 66) u97 97),Z2824,Z3964⟩,⟨Z1017,(R u57 Z2070 57),Z3211,Z4039⟩⟩,⟨⟨⟨Z155,Z4156,Z155,Z155⟩,(R u57 Z1251 57),Z2420,Z3663⟩,⟨(R (R Z541 u73 73) u76 76),Z1566,(R Z2697 u124 124),Z3902⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),Z2863,Z3982⟩,⟨Z1076,(R (R Z2218 u105 105) u108 108),Z3324,Z4059⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1390 u89 89) u123 123),(R u121 (R u113 Z2516 113) 121),Z3776⟩,⟨Z689,Z1591,Z2765,Z3926⟩,⟨Z892,(R u101 Z1935 101),(R u57 Z2919 57),Z4000⟩,⟨(R u7 Z1146 7),Z2276,Z3390,Z4078⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1497 u94 94) u125 125),(R Z2615 u49 49),Z3828⟩,⟨(R u71 Z736 71),(R (R Z1655 u94 94) u128 128),Z2795,(R Z3946 u76 76)⟩,⟨Z935,Z2011,(R u57 Z3110 57),Z4019⟩,⟨Z1194,Z2351,Z3508,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4141,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1225,Z2382,Z3610⟩,⟨(R (R (R Z488 u66 66) u73 73) u76 76),(R u30 Z1519 30),(R u60 Z2662 60),Z3880⟩,⟨Z788,Z1787,Z2833,Z3969⟩,⟨Z1022,Z2117,(R Z3235 u64 64),Z4043⟩⟩,⟨⟨⟨Z186,Z4161,Z186,Z186⟩,(R (R Z1335 u89 89) u94 94),Z2435,Z3689⟩,⟨(R Z621 u5 5),Z1572,(R u101 Z2729 101),Z3906⟩,⟨Z865,(R u101 Z1891 101),(R Z2884 u64 64),Z3987⟩,⟨Z1105,(R u60 (R u44 Z2226 44) 60),Z3331,Z4064⟩⟩,⟨⟨(R u71 Z330 71),Z1422,(R u121 (R u113 Z2529 113) 121),Z3784⟩,⟨(R Z702 u94 94),Z1597,Z2770,Z3932⟩,⟨Z901,(R u101 Z1939 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4006⟩,⟨(R u71 Z1163 71),(R u101 Z2317 101),Z3408,Z4099⟩⟩,⟨⟨(R u71 Z369 71),(R u30 Z1503 30),Z2626,Z3833⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),Z2799,(R Z3951 u76 76)⟩,⟨Z948,Z2033,(R u57 Z3117 57),Z4025⟩,⟨Z1200,Z2361,Z3522,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4146,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1231,Z2401,Z3616⟩,⟨Z496,Z1553,Z2666,Z3884⟩,⟨Z800,Z1831,Z2841,Z3973⟩,⟨Z1054,Z2161,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4048⟩⟩,⟨⟨Z293,Z1341,Z2465,Z3701⟩,⟨(R (R Z647 u69 69) u73 73),Z1582,(R u101 Z2742 101),Z3910⟩,⟨Z877,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2889,Z3991⟩,⟨(R Z1123 u94 94),(R u60 (R u44 Z2235 44) 60),Z3352,Z4069⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1445 u76 76) u124 124),(R (R Z2562 u49 49) u58 58),Z3792⟩,⟨(R u7 Z713 7),Z1606,Z2783,Z3938⟩,⟨(R Z913 u66 66),(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3003 57) 60),Z4010⟩,⟨(R u71 Z1171 71),Z2335,Z3467,Z4105⟩⟩,⟨⟨Z410,(R u30 Z1507 30),Z2648,Z3858⟩,⟨(R u71 Z751 71),Z1726,Z2806,(R Z3955 u76 76)⟩,⟨Z971,Z2052,(R u30 Z3178 30),Z4029⟩,⟨Z1209,Z2367,Z3570,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4151,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1244 57),Z2412,Z3632⟩,⟨Z512,Z1562,Z2683,Z3898⟩,⟨(R u1 Z817 1),(R Z1866 u108 108),Z2853,Z3978⟩,⟨Z1064,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3317,Z4055⟩⟩,⟨⟨(R u7 Z305 7),(R Z1365 u28 28),(R (R Z2484 u108 108) u128 128),Z3756⟩,⟨Z680,Z1586,Z2755,Z3921⟩,⟨Z884,(R u37 Z1913 37),Z2908,Z3995⟩,⟨(R Z1128 u94 94),(R u60 (R u44 Z2239 44) 60),Z3384,Z4073⟩⟩,⟨⟨Z360,Z1487,(R Z2567 u58 58),Z3823⟩,⟨(R u7 Z723 7),Z1638,Z2790,(R Z3942 u76 76)⟩,⟨Z922,(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57),Z4015⟩,⟨Z1182,Z2345,Z3491,Z4109⟩⟩,⟨⟨Z450,(R u30 Z1511 30),Z2654,Z3862⟩,⟨Z765,Z1749,Z2811,Z3960⟩,⟨(R Z996 u28 28),Z2056,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4034⟩,⟨Z1215,Z2371,Z3577,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1222,Z2376,Z3601⟩,⟨Z460,(R u30 Z1516 30),Z2659,Z3874⟩,⟨Z777,(R (R Z1763 u66 66) u97 97),Z2829,Z3965⟩,⟨Z1018,(R u57 Z2074 57),(R Z3232 u64 64),Z4040⟩⟩,⟨⟨⟨Z158,Z4157,Z158,Z158⟩,Z1288,Z2427,Z3665⟩,⟨Z551,Z1568,(R u37 Z2703 37),Z3903⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1880 37),(R Z2880 u64 64),Z3983⟩,⟨(R u30 Z1087 30),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3325,Z4060⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1391 u89 89) u123 123),(R u121 (R u113 Z2519 113) 121),Z3778⟩,⟨Z696,Z1592,Z2766,Z3927⟩,⟨Z895,(R u101 Z1936 101),(R u57 Z2922 57),Z4001⟩,⟨(R u7 Z1148 7),(R u37 Z2278 37),Z3397,Z4085⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2616 u49 49),Z3829⟩,⟨(R u71 Z739 71),(R (R Z1656 u94 94) u128 128),Z2796,(R Z3948 u76 76)⟩,⟨Z940,Z2025,(R u57 Z3111 57),Z4022⟩,⟨Z1195,Z2356,Z3509,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4142,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1226,Z2385,Z3613⟩,⟨(R (R (R Z490 u66 66) u73 73) u76 76),(R u30 Z1520 30),Z2663,Z3881⟩,⟨Z794,Z1799,Z2834,Z3970⟩,⟨(R Z1044 u5 5),Z2122,(R Z3236 u64 64),Z4044⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4163,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2450,Z3690⟩,⟨Z628,Z1574,(R u113 (R u101 Z2732 101) 113),Z3907⟩,⟨Z868,(R u101 Z1892 101),(R Z2885 u64 64),Z3988⟩,⟨Z1106,(R u60 (R u44 Z2229 44) 60),Z3333,Z4065⟩⟩,⟨⟨(R u71 Z331 71),Z1425,(R u121 (R u113 Z2532 113) 121),Z3786⟩,⟨(R Z704 u94 94),Z1598,Z2771,Z3935⟩,⟨Z903,(R u101 Z1940 101),(R u60 (R u57 Z3000 57) 60),Z4007⟩,⟨(R u71 Z1165 71),(R (R Z2325 u105 105) u125 125),Z3427,Z4101⟩⟩,⟨⟨(R u71 Z370 71),(R u30 Z1504 30),(R u113 Z2632 113),Z3835⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),Z2800,(R Z3952 u76 76)⟩,⟨Z952,Z2048,(R u57 Z3118 57),Z4026⟩,⟨Z1201,Z2362,Z3545,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4147,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1233,Z2404,Z3617⟩,⟨Z499,Z1554,(R u60 Z2667 60),(R Z3895 u76 76)⟩,⟨Z804,Z1845,Z2843,Z3974⟩,⟨Z1056,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4049⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1362 u28 28),Z2470,Z3746⟩,⟨(R (R Z651 u69 69) u73 73),Z1583,(R u113 (R u101 Z2745 101) 113),Z3916⟩,⟨Z879,Z1905,Z2897,Z3992⟩,⟨(R Z1124 u94 94),(R u44 Z2236 44),Z3353,Z4070⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1446 u76 76) u124 124),(R (R Z2563 u49 49) u58 58),Z3801⟩,⟨(R u7 Z714 7),(R u30 Z1608 30),Z2784,(R Z3939 u76 76)⟩,⟨(R Z914 u66 66),(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57),Z4011⟩,⟨(R u71 Z1174 71),Z2339,Z3469,Z4106⟩⟩,⟨⟨Z440,(R u30 Z1508 30),(R u60 Z2649 60),Z3859⟩,⟨Z758,Z1729,Z2807,(R Z3956 u76 76)⟩,⟨(R Z992 u28 28),Z2053,(R (R Z3179 u58 58) u64 64),Z4030⟩,⟨Z1210,Z2368,Z3572,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4152,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1245 57),Z2414,Z3635⟩,⟨Z515,Z1563,Z2685,Z3899⟩,⟨(R u65 Z840 65),(R Z1869 u108 108),Z2855,Z3979⟩,⟨Z1067,(R (R Z2168 u105 105) u122 122),Z3319,Z4056⟩⟩,⟨⟨(R u7 Z306 7),(R Z1366 u28 28),(R Z2485 u128 128),Z3757⟩,⟨Z683,Z1588,Z2758,Z3922⟩,⟨Z885,(R u101 Z1932 101),(R Z2909 u128 128),Z3997⟩,⟨(R u7 Z1135 7),(R u60 (R u44 Z2240 44) 60),Z3385,Z4074⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1494 u89 89) u94 94),(R u113 Z2573 113),Z3824⟩,⟨(R u7 Z725 7),Z1649,Z2792,(R Z3943 u76 76)⟩,⟨Z926,(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57),Z4016⟩,⟨Z1183,Z2346,Z3495,Z4110⟩⟩,⟨⟨Z452,(R u30 Z1512 30),(R u60 Z2655 60),Z3863⟩,⟨Z770,Z1750,Z2813,Z3961⟩,⟨Z1002,Z2057,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4035⟩,⟨Z1217,Z2372,Z3578,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1223,Z2379,Z3602⟩,⟨Z485,(R u30 Z1517 30),Z2660,Z3875⟩,⟨Z780,Z1765,Z2830,Z3966⟩,⟨Z1019,(R u57 Z2083 57),(R Z3233 u64 64),Z4041⟩⟩,⟨⟨⟨Z161,Z4158,Z161,Z161⟩,(R (R Z1312 u28 28) u58 58),Z2432,Z3666⟩,⟨(R u44 Z555 44),Z1569,(R u37 Z2716 37),Z3904⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3984⟩,⟨(R u30 Z1091 30),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3327,Z4061⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2523 113) 121),Z3780⟩,⟨(R Z699 u94 94),Z1594,Z2767,Z3928⟩,⟨Z897,(R u101 Z1937 101),(R u57 Z2924 57),Z4002⟩,⟨(R u7 Z1149 7),(R u101 Z2304 101),Z3401,Z4087⟩⟩,⟨⟨(R u71 Z367 71),(R u30 Z1501 30),(R Z2618 u49 49),Z3830⟩,⟨(R u71 Z740 71),(R Z1657 u128 128),Z2797,(R Z3949 u76 76)⟩,⟨Z945,Z2028,(R u57 Z3112 57),Z4023⟩,⟨Z1197,Z2358,Z3510,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4143,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1227,Z2392,Z3614⟩,⟨Z493,(R u30 Z1521 30),(R u60 Z2664 60),Z3882⟩,⟨Z798,(R Z1814 u97 97),Z2837,Z3971⟩,⟨Z1050,(R u44 Z2128 44),Z3257,Z4045⟩⟩,⟨⟨⟨Z247,Z4164,Z247,Z247⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),(R u44 Z2453 44),Z3691⟩,⟨Z635,Z1580,(R u101 Z2736 101),Z3908⟩,⟨Z875,(R u101 Z1895 101),Z2886,Z3989⟩,⟨Z1108,(R u60 (R u44 Z2231 44) 60),Z3339,Z4067⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1431,(R u113 (R Z2537 u97 97) 113),Z3787⟩,⟨Z705,Z1604,Z2780,Z3936⟩,⟨Z905,(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60),Z4008⟩,⟨(R u71 Z1167 71),Z2329,Z3443,Z4103⟩⟩,⟨⟨Z386,(R u30 Z1505 30),(R Z2645 u123 123),Z3841⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),Z2802,(R Z3953 u76 76)⟩,⟨Z969,Z2049,Z3158,Z4027⟩,⟨Z1202,Z2365,Z3564,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4148,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1239 57),Z2409,Z3619⟩,⟨Z503,Z1557,Z2679,(R Z3896 u76 76)⟩,⟨(R Z805 u76 76),Z1848,Z2847,Z3975⟩,⟨Z1058,(R (R Z2165 u105 105) u108 108),(R (R Z3262 u123 123) u128 128),Z4050⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1363 u28 28),(R (R Z2482 u108 108) u128 128),Z3752⟩,⟨Z652,Z1584,Z2753,Z3919⟩,⟨Z880,(R u37 Z1906 37),(R Z2906 u128 128),Z3993⟩,⟨(R Z1126 u94 94),(R u60 (R u44 Z2237 44) 60),Z3359,Z4071⟩⟩,⟨⟨(R u7 Z343 7),Z1447,(R Z2564 u49 49),Z3805⟩,⟨(R u7 Z716 7),(R (R Z1631 u28 28) u64 64),Z2786,(R Z3940 u76 76)⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57),Z4012⟩,⟨(R u71 Z1175 71),Z2341,Z3471,Z4107⟩⟩,⟨⟨Z443,(R u30 Z1509 30),Z2651,Z3860⟩,⟨Z761,Z1732,Z2808,(R Z3958 u76 76)⟩,⟨(R Z994 u28 28),Z2054,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4032⟩,⟨Z1212,Z2369,Z3574,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4153,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1248 57),Z2415,Z3639⟩,⟨Z538,Z1564,Z2686,Z3900⟩,⟨(R u65 Z843 65),(R Z1870 u108 108),Z2858,Z3980⟩,⟨(R Z1072 u69 69),Z2188,Z3321,Z4057⟩⟩,⟨⟨(R u7 Z315 7),Z1373,(R (R Z2486 u108 108) u128 128),Z3763⟩,⟨Z685,Z1589,Z2760,Z3923⟩,⟨Z889,(R u101 Z1933 101),(R Z2910 u128 128),Z3998⟩,⟨(R u7 Z1137 7),(R u60 (R u44 Z2242 44) 60),Z3386,Z4075⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2593 u122 122),Z3826⟩,⟨Z728,(R Z1653 u94 94),Z2793,(R Z3944 u76 76)⟩,⟨Z928,(R u101 (R u71 Z1999 71) 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4017⟩,⟨Z1189,Z2348,Z3496,Z4112⟩⟩,⟨⟨Z454,(R u30 Z1513 30),(R u60 Z2656 60),Z3864⟩,⟨Z772,Z1752,Z2815,Z3962⟩,⟨Z1010,Z2060,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4036⟩,⟨Z1219,Z2373,Z3579,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4140,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1224,Z2380,Z3604⟩,⟨(R (R (R Z487 u66 66) u73 73) u76 76),(R u30 Z1518 30),(R u60 Z2661 60),Z3876⟩,⟨Z787,Z1773,Z2832,Z3968⟩,⟨Z1021,Z2086,(R Z3234 u64 64),Z4042⟩⟩,⟨⟨⟨Z163,Z4160,Z163,Z163⟩,Z1328,Z2434,Z3670⟩,⟨Z599,Z1571,(R Z2722 u49 49),Z3905⟩,⟨Z864,(R u101 Z1889 101),Z2882,Z3985⟩,⟨(R u30 Z1094 30),(R u44 Z2225 44),Z3328,Z4063⟩⟩,⟨⟨(R u71 Z327 71),Z1421,(R u121 (R u113 Z2525 113) 121),Z3783⟩,⟨(R Z701 u94 94),Z1595,Z2768,Z3930⟩,⟨Z899,(R u101 Z1938 101),(R u57 Z2925 57),Z4005⟩,⟨(R u71 Z1161 71),(R u101 Z2311 101),Z3405,Z4091⟩⟩,⟨⟨(R u71 Z368 71),(R u30 Z1502 30),Z2619,Z3832⟩,⟨(R u71 Z742 71),(R (R Z1658 u94 94) u128 128),Z2798,(R Z3950 u76 76)⟩,⟨Z947,Z2031,(R u57 Z3116 57),Z4024⟩,⟨Z1199,Z2359,Z3515,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4145,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1228,Z2394,Z3615⟩,⟨Z494,(R u30 Z1525 30),(R u60 Z2665 60),Z3883⟩,⟨Z799,Z1818,Z2839,Z3972⟩,⟨Z1051,(R u44 Z2132 44),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4046⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2463,Z3696⟩,⟨Z641,Z1581,(R u113 (R u101 Z2738 101) 113),Z3909⟩,⟨Z876,(R u101 Z1901 101),Z2888,Z3990⟩,⟨Z1112,(R u60 (R u44 Z2233 44) 60),Z3351,Z4068⟩⟩,⟨⟨Z334,(R (R Z1444 u76 76) u124 124),Z2541,Z3789⟩,⟨(R u7 Z710 7),Z1605,Z2781,Z3937⟩,⟨Z908,Z1957,(R u60 (R u57 Z3002 57) 60),Z4009⟩,⟨(R u71 Z1169 71),Z2332,Z3445,Z4104⟩⟩,⟨⟨(R u1 Z402 1),(R u30 Z1506 30),Z2647,Z3854⟩,⟨(R u71 Z749 71),Z1712,Z2804,(R Z3954 u76 76)⟩,⟨Z970,Z2051,(R u30 Z3168 30),Z4028⟩,⟨Z1203,Z2366,Z3568,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4149,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1242 57),Z2411,Z3620⟩,⟨Z509,Z1560,Z2680,Z3897⟩,⟨Z811,(R Z1865 u108 108),Z2850,Z3976⟩,⟨Z1060,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3263 u123 123) u125 125),Z4053⟩⟩,⟨⟨(R u7 Z304 7),(R Z1364 u28 28),(R Z2483 u108 108),Z3754⟩,⟨Z679,Z1585,Z2754,Z3920⟩,⟨Z882,(R u37 Z1910 37),(R Z2907 u128 128),Z3994⟩,⟨(R Z1127 u94 94),(R u44 Z2238 44),Z3382,Z4072⟩⟩,⟨⟨(R u7 Z344 7),Z1473,(R (R Z2565 u49 49) u58 58),Z3820⟩,⟨(R u7 Z720 7),Z1637,Z2788,(R Z3941 u76 76)⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57),Z4013⟩,⟨Z1177,Z2343,Z3475,Z4108⟩⟩,⟨⟨Z444,(R u30 Z1510 30),(R u60 Z2652 60),Z3861⟩,⟨Z764,Z1734,Z2810,(R Z3959 u76 76)⟩,⟨(R Z995 u28 28),Z2055,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4033⟩,⟨Z1213,Z2370,Z3575,Z4131⟩⟩⟩,⟨⟨⟨⟨Z153,Z4154,Z153,Z153⟩,(R u57 Z1250 57),Z2418,Z3644⟩,⟨(R (R Z540 u73 73) u76 76),Z1565,Z2692,Z3901⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1873 37),Z2859,Z3981⟩,⟨(R Z1075 u69 69),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3322,Z4058⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1389 u89 89) u123 123),(R (R Z2487 u108 108) u128 128),Z3775⟩,⟨Z687,Z1590,Z2764,Z3924⟩,⟨Z891,(R u101 Z1934 101),(R Z2911 u128 128),Z3999⟩,⟨(R u7 Z1139 7),(R u60 (R u44 Z2243 44) 60),Z3388,Z4077⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2594,Z3827⟩,⟨(R u71 Z733 71),(R (R Z1654 u94 94) u128 128),Z2794,(R Z3945 u76 76)⟩,⟨Z932,(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57),Z4018⟩,⟨Z1191,Z2349,Z3505,Z4113⟩⟩,⟨⟨Z456,(R u30 Z1514 30),Z2657,Z3866⟩,⟨Z775,Z1755,Z2821,Z3963⟩,⟨Z1011,(R u57 Z2067 57),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4038⟩,⟨Z1220,Z2374,Z3589,Z4135⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
