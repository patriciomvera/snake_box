import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2208248 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 10625473221738958618640) (lf 11543273516) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1564735) (lf 9298167940976811344076)) (node (node (lf 112711552868493) (lf 3473717) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517145063557) (lf 14227767363) (lf 99517145063557) (lf 99517145063557)) (lf 1859779) (lf 1892455)) (node (node (lf 46732801122309) (lf 3457381) (lf 46732801122309) (lf 46732801122309)) (lf 1053944579064422562) (lf 15906480325) (lf 139104127590573)) (node (node (lf 1269787) (lf 1835143) (lf 1269787) (lf 1269787)) (lf 864788446912512144) (lf 972895731106496662) (lf 8389615707))) (node (node (node (lf 2483134469) (lf 3293455) (lf 2483134469) (lf 2483134469)) (node (lf 8264866511433774596240) (lf 12080242740) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672799) (lf 140202699579551)) (node (node (lf 1695903) (lf 3326271) (lf 1695903) (lf 1695903)) (node (lf 56628003282983) (lf 14362001487) (lf 56628003282983) (lf 56628003282983)) (lf 8412670172895966150788) (lf 7047274597)) (node (node (lf 117110136348821) (lf 3539313) (lf 117110136348821) (lf 117110136348821)) (lf 8707655931444491223180) (lf 5436448785) (lf 140203773485287)) (node (node (lf 18143888236557) (lf 10201096216) (lf 18143888236557) (lf 18143888236557)) (lf 12550824099) (lf 14564368537) (lf 9372081034554964132026))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (lf 140200551866543) (lf 9445746397716005126304)) (node (node (lf 14026940553) (lf 3260747) (lf 14026940553) (lf 14026940553)) (node (lf 8486285992611741450374) (lf 138552693194836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1044953874766020744) (lf 7315742763)) (node (node (lf 100615582834835) (lf 3359103) (lf 100615582834835) (lf 100615582834835)) (lf 12819243183) (lf 8043744303020015894674) (lf 974931)) (node (node (lf 990878240020267148) (lf 105563585773596) (lf 990878240020267148) (lf 990878240020267148)) (lf 1499191) (lf 16846135515) (lf 140754468831452))) (node (node (node (lf 92919001325701) (lf 3309863) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528088969221) (lf 138550948364346) (lf 55528088969221) (lf 55528088969221)) (lf 141300197744817) (lf 1876069)) (node (node (lf 12013756563) (lf 3473751) (lf 12013756563) (lf 12013756563)) (node (lf 1044931881915957412) (lf 139654889193596) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1053962173398220994) (lf 68726792478821)) (node (node (lf 48930482233353) (lf 12214255623) (lf 48930482233353) (lf 48930482233353)) (lf 3288703017) (lf 990910679573217428) (lf 8523800679)) (node (node (lf 14966595743) (lf 105564391079976) (lf 14966595743) (lf 14966595743)) (lf 11585104751532957909034) (lf 123709890978005) (lf 17249067261)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 116559775957036) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956091) (lf 1826911)) (node (node (lf 918828891648401540) (lf 3408183) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229502117) (lf 1835075) (lf 125906229502117) (lf 125906229502117)) (lf 11953868503918561476612) (lf 108203214755541699262988326)) (node (node (lf 117108257235091) (lf 3408231) (lf 117108257235091) (lf 117108257235091)) (lf 11068532859376786292748) (lf 15906480269) (lf 1135037413930598572)) (node (node (lf 10404368998033204142098) (lf 15436144742) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557187619) (lf 48934106603545) (lf 8523833403))) (node (node (node (lf 9463472261) (lf 3490067) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 15033860148) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405495) (lf 123710025212121)) (node (node (lf 1140957193) (lf 3440961) (lf 1140957193) (lf 1140957193)) (node (lf 88859811084653856798556166) (lf 15301640271) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15503909063) (lf 15638257893)) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1433647) (lf 15101206673) (lf 1076488969238724782)) (node (node (lf 10477894764999764770828) (lf 116558433779736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1387137825643986964) (lf 15101272217) (lf 208915598884972))) (node (node (node (lf 1122439) (lf 3490077) (lf 1122439) (lf 1122439)) (node (lf 8338730055520019054755) (lf 138550679928886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7084410014100092207262) (lf 6913040483)) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 26940786663461) (lf 126458199326806) (lf 26940786663461) (lf 26940786663461)) (lf 745539) (lf 16040960235)) (node (node (lf 118209782145171) (lf 3473791) (lf 118209782145171) (lf 118209782145171)) (lf 16040452267) (lf 51132995510293) (lf 1007667)) (node (node (lf 2214846487) (lf 13892812828) (lf 2214846487) (lf 2214846487)) (lf 11437512784544503578646) (lf 14698569883) (lf 14093884496544902529086))) (node (node (node (lf 10268844169) (lf 3457321) (lf 10268844169) (lf 10268844169)) (node (lf 88253503491431971867082756) (lf 12885549120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140750441922736) (lf 13134568226422340206628)) (node (node (lf 29138736029715) (lf 3244381) (lf 29138736029715) (lf 29138736029715)) (lf 1400875) (lf 7315529805) (lf 7315693645)) (node (node (lf 10330573011789929414664) (lf 12885426183) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 4362477609) (lf 1761367) (lf 7986798647)) (node (node (lf 12819095703) (lf 13892911144) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 121510733455517) (lf 141304358772929)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 106113677893785) (lf 126455380754476) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956079) (lf 12913148743045081579550)) (node (node (lf 9961593105864873607174) (lf 3522871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8412526040113757855906) (lf 15435874371) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 13758931077) (lf 131407277777063)) (node (node (lf 86321931657349) (lf 3391851) (lf 86321931657349) (lf 86321931657349)) (lf 130304007577771) (lf 647239) (lf 1957999)) (node (node (lf 102814874558611) (lf 17046757502) (lf 102814874558611) (lf 102814874558611)) (lf 3691405331) (lf 15101272279) (lf 16980599019))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 3422855203) (lf 139650057355316) (lf 3422855203) (lf 3422855203)) (lf 106115691372719) (lf 141302345490593)) (node (node (lf 2214731785) (lf 3178821) (lf 2214731785) (lf 2214731785)) (node (lf 100617059377319) (lf 16912449615) (lf 100617059377319) (lf 100617059377319)) (lf 14564253833) (lf 15638257833)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 3154468903) (lf 6107603027) (lf 7449976913)) (node (node (lf 88521223397517) (lf 126454038577176) (lf 88521223397517) (lf 88521223397517)) (lf 1387137825643986964) (lf 6241869851) (lf 141304224768237))) (node (node (node (lf 1122313) (lf 3326241) (lf 1122313) (lf 1122313)) (node (lf 55528088969251) (lf 13087752250) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 106993846205060452603936802)) (node (node (lf 5570256915) (lf 3391829) (lf 5570256915) (lf 5570256915)) (node (lf 10920940892388331929636) (lf 15436873830) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1679555) (lf 16040943843)) (node (node (lf 7896026205551422750854) (lf 10469212167) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8781505959783715651750) (lf 12544200348022960848916) (lf 13651140118577370775602)) (node (node (lf 4228112411) (lf 125354795368476) (lf 4228112411) (lf 4228112411)) (lf 855784546461073558) (lf 51133398294557) (lf 141304358887647))) (node (node (node (lf 1155085) (lf 3375405) (lf 1155085) (lf 1155085)) (node (lf 99517145063587) (lf 15033958464) (lf 99517145063587) (lf 99517145063587)) (lf 1597507) (lf 128108474425509)) (node (node (lf 15944596496389) (lf 3293535) (lf 15944596496389) (lf 15944596496389)) (lf 58827831877675) (lf 5167947789) (lf 7315497005)) (node (node (lf 119307280507029) (lf 1695751) (lf 119307280507029) (lf 119307280507029)) (lf 106114751783085) (lf 103367511432038389123694614) (lf 2097384)) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 123709890928797) (lf 1157564759124213952)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 123708011454621) (lf 102266661453876) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 140202833862871)) (node (node (lf 1695889) (lf 3522875) (lf 1695889) (lf 1695889)) (node (lf 8412526040113757855876) (lf 17046683715) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125908377247941) (lf 1044962122311188646)) (node (node (lf 117108257235077) (lf 3408241) (lf 117108257235077) (lf 117108257235077)) (lf 130304007577765) (lf 1695943) (lf 8523735143)) (node (node (lf 981871590655615122) (lf 98966247473176) (lf 981871590655615122) (lf 981871590655615122)) (lf 12148170899) (lf 14564384921) (lf 17114816731))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 13087719478) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 141302345375905)) (node (node (lf 5436088337) (lf 3342663) (lf 5436088337) (lf 5436088337)) (node (lf 127005338427555) (lf 117661971955796) (lf 127005338427555) (lf 127005338427555)) (lf 1044953874766020804) (lf 15638241449)) (node (node (lf 30238650343447) (lf 3441021) (lf 30238650343447) (lf 30238650343447)) (lf 7449468967) (lf 14295916691) (lf 1657385142991847472)) (node (node (lf 121506572181645) (lf 94568469331996) (lf 121506572181645) (lf 121506572181645)) (lf 12148162708) (lf 8255135771) (lf 1153060609606910172))) (node (node (node (lf 9740061023700435124228) (lf 3178789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741763391493) (lf 117660227125306) (lf 24741763391493) (lf 24741763391493)) (lf 175926223028256) (lf 15772475619)) (node (node (lf 12013707411) (lf 3539285) (lf 12013707411) (lf 12013707411)) (node (lf 10920940892388331913224) (lf 138553766936676) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1925327) (lf 9224444023324234498218)) (node (node (lf 48930482233367) (lf 11543085063) (lf 48930482233367) (lf 48930482233367)) (lf 3288719401) (lf 121510330785941) (lf 1859795)) (node (node (lf 6375858207) (lf 94569274638376) (lf 6375858207) (lf 6375858207)) (lf 104465886920854) (lf 68725718556701) (lf 1153061709118554302))) (node (node (node (lf 9887797112474236461060) (lf 3522861) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 125906229436579) (lf 139650862661696) (lf 125906229436579) (lf 125906229436579)) (lf 811075) (lf 1062977070778040484)) (node (node (lf 46730922074117) (lf 3228003) (lf 46730922074117) (lf 46730922074117)) (lf 102815948431523) (lf 14027432133) (lf 139104127639781)) (node (node (lf 972865490711134356) (lf 14228185172) (lf 972865490711134356) (lf 972865490711134356)) (lf 106114751766673) (lf 119311441649815) (lf 17181769944)) (node (node (lf 18143888220177) (lf 98967589650476) (lf 18143888220177) (lf 18143888220177)) (lf 1126004372998078618) (lf 139103053717709) (lf 3227907))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10625612834976808796176) (lf 13087637548) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738356244535) (lf 8265136760400524181660)) (node (node (lf 95118293049477) (lf 3506485) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229469349) (lf 14228676692) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 65428391796839)) (node (node (lf 83418980732527781374738436) (lf 3506533) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1417261) (lf 13758931085) (lf 130307497500845)) (node (node (lf 32437673631771) (lf 15301640199) (lf 32437673631771) (lf 32437673631771)) (lf 1466419) (lf 999917878962077846) (lf 8389615675))) (node (node (node (lf 2483200005) (lf 3326223) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773784) (lf 13893009460) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 96111964126363120197550110) (lf 8265145767599913156766)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 56628540153895) (lf 14362992726) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 57731273498665)) (node (node (lf 117110136283269) (lf 3359091) (lf 117110136283269) (lf 117110136283269)) (lf 1062946280693907596) (lf 1513254010252525584) (lf 140203773485231)) (node (node (lf 51129505521691) (lf 13087473688) (lf 51129505521691) (lf 51129505521691)) (lf 12550824083) (lf 14564368537) (lf 2072701))) (node (node (node (lf 188423) (lf 3326235) (lf 188423) (lf 188423)) (node (lf 12013854883) (lf 15033876534) (lf 12013854883) (lf 12013854883)) (lf 140200551866527) (lf 9445746397715736690848)) (node (node (lf 11879587985) (lf 3293515) (lf 11879587985) (lf 11879587985)) (node (lf 8486322024707362447494) (lf 139652204838996) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1044953874766004360) (lf 7449960491)) (node (node (lf 100615985504407) (lf 3383707) (lf 100615985504407) (lf 100615985504407)) (lf 16040468655) (lf 1744981) (lf 974899)) (node (node (lf 990879889489035404) (lf 10469531676) (lf 990879889489035404) (lf 990879889489035404)) (lf 34638307581975) (lf 14832853147) (lf 2089087))) (node (node (node (lf 10268778629) (lf 3375401) (lf 10268778629) (lf 10268778629)) (node (lf 29140078338053) (lf 139650460008506) (lf 29140078338053) (lf 29140078338053)) (lf 141300197744801) (lf 59930430971941)) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (lf 1044928033423917192) (lf 1679437) (lf 59930565189677)) (node (node (lf 10330320810210796666888) (lf 12214919222) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416605713) (lf 972894631594852500) (lf 8523800663)) (node (node (lf 10671579287) (lf 11274838056) (lf 10671579287) (lf 10671579287)) (lf 11585104751532957909018) (lf 139103322218715) (lf 141304359002337)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 106113677910169) (lf 117659287601196) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211759) (lf 69825364451415)) (node (node (lf 253969) (lf 3424567) (lf 253969) (lf 253969)) (node (lf 125905692565637) (lf 1835203) (lf 125905692565637) (lf 125905692565637)) (lf 11953940561512599404548) (lf 108203214782563847118569510)) (node (node (lf 99516339626131) (lf 3424615) (lf 99516339626131) (lf 99516339626131)) (lf 11068532859376786243596) (lf 8707854109071898083468) (lf 1067481769849749676)) (node (node (lf 10404369013426501156891) (lf 16912449543) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3557187603) (lf 14564384981) (lf 8255266875))) (node (node (node (lf 10000343173) (lf 3522835) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 141302345490653)) (node (node (lf 2214731789) (lf 3473729) (lf 2214731789) (lf 2214731789)) (node (lf 88859811120685952352403462) (lf 15302516836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8486466157489704943750) (lf 15638257893)) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3288719399) (lf 1008921229322190992) (lf 1144045712696787118)) (node (node (lf 10478164982626875818004) (lf 117657945423896) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 169328347856932) (lf 1777817) (lf 208915598884956))) (node (node (node (lf 1237127) (lf 3522845) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (lf 9371810785588751483038) (lf 7181475939)) (node (node (lf 1543675923) (lf 3244369) (lf 1543675923) (lf 1543675923)) (node (lf 22542605918217) (lf 138552827412566) (lf 22542605918217) (lf 22542605918217)) (lf 876635) (lf 15906726115)) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (lf 12819226791) (lf 12544200349672429731908) (lf 811091)) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (lf 11437512780695877238806) (lf 9224371956933029675162) (lf 14093884496544902398014))) (node (node (node (lf 11342585993) (lf 3522857) (lf 11342585993) (lf 11342585993)) (node (lf 88255274378863047984037892) (lf 13893107776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140750441922720) (lf 13134550210374361710628)) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (lf 32438747504683) (lf 5436448781) (lf 7315693613)) (node (node (lf 10330573015638421454856) (lf 12886007872) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3288670225) (lf 103367511432038939215151174) (lf 7986667575)) (node (node (lf 14966579351) (lf 116559507521576) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 139103053766813) (lf 17249050849)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 138550008840236) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 12913288357382577569822)) (node (node (lf 1187975) (lf 3359035) (lf 1187975) (lf 1187975)) (node (lf 8412490009117514285188) (lf 15436636262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15369674949) (lf 128108608413863)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 95119232770189) (lf 778319) (lf 7449960551)) (node (node (lf 120409073885339) (lf 85772107743256) (lf 120409073885339) (lf 120409073885339)) (lf 12282405043) (lf 123709622509721) (lf 16980599003))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 6644097059) (lf 102266795671606) (lf 6644097059) (lf 6644097059)) (lf 106115691372703) (lf 123709890961569)) (node (node (lf 3288473609) (lf 3227973) (lf 3288473609) (lf 3288473609)) (node (lf 127005338443943) (lf 16913129596) (lf 127005338443943) (lf 127005338443943)) (lf 15637995657) (lf 15638257833)) (node (node (lf 17044108140563) (lf 3375485) (lf 17044108140563) (lf 17044108140563)) (lf 4228243499) (lf 5704933395) (lf 1657385143260479568)) (node (node (lf 121506840682651) (lf 138548666662936) (lf 121506840682651) (lf 121506840682651)) (lf 169328347742228) (lf 6376087635) (lf 141304224768221))) (node (node (node (lf 22541666164741) (lf 3359011) (lf 22541666164741) (lf 22541666164741)) (node (lf 29140078338083) (lf 12482895930) (lf 29140078338083) (lf 29140078338083)) (lf 35738356162593) (lf 15504023779)) (node (node (lf 82814444134824463330082835) (lf 3424597) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 89464347790445215167578120) (lf 16913268860) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1794253) (lf 16846282987)) (node (node (lf 1253401) (lf 10470088732) (lf 1253401) (lf 1253401)) (lf 1450033) (lf 12544200349672429617172) (lf 2056419)) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (lf 104465887019174) (lf 68725718605853) (lf 141304358887615))) (node (node (node (lf 24740957921293) (lf 3391789) (lf 24740957921293) (lf 24740957921293)) (node (lf 125905424130211) (lf 125357211287616) (lf 125905424130211) (lf 125905424130211)) (lf 565315) (lf 130307766132901)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (lf 10994736874783114616866) (lf 7315628109) (lf 68726792429645)) (node (node (lf 119307817394325) (lf 1105999) (lf 119307817394325) (lf 119307817394325)) (lf 106114751783081) (lf 122610110882003) (lf 2097368)) (node (node (lf 18144022470681) (lf 126455112319016) (lf 18144022470681) (lf 18144022470681)) (lf 138001260044443) (lf 139103322218701) (lf 3162371)))) (node (node (node (node (lf 872488965) (lf 3211535) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 105565196386356) (lf 106113677861009) (lf 106113677861009)) (lf 69823216705583) (lf 123710025162911)) (node (node (lf 1302663) (lf 3244351) (lf 1302663) (lf 1302663)) (node (lf 1368103) (lf 17047249022) (lf 1368103) (lf 1368103)) (lf 117111747289221) (lf 1071984270166769830)) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (lf 130303739076749) (lf 1827023) (lf 7449927727)) (node (node (lf 981886983952629915) (lf 100065759117336) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550856883) (lf 15101272277) (lf 17114816699))) (node (node (node (lf 13221798021) (lf 3522841) (lf 13221798021) (lf 13221798021)) (node (lf 11476967587) (lf 12214460470) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 9445746397716005191888)) (node (node (lf 10805715085) (lf 3162443) (lf 10805715085) (lf 10805715085)) (node (lf 127005875298467) (lf 15034122324) (lf 127005875298467) (lf 127005875298467)) (lf 972891882010476680) (lf 1908905)) (node (node (lf 47830836387863) (lf 3473789) (lf 47830836387863) (lf 47830836387863)) (lf 7449600047) (lf 14698602707) (lf 1657384043480219696)) (node (node (lf 720662262378037388) (lf 98966515908636) (lf 720662262378037388) (lf 720662262378037388)) (lf 99517749035156) (lf 104576584825608357357961242) (lf 140754468946156))) (node (node (node (lf 84122371432581) (lf 3309861) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528357437477) (lf 15033909306) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047604256) (lf 15504007331)) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 128104447402149) (lf 139653278580836) (lf 128104447402149) (lf 128104447402149)) (lf 1794243) (lf 1941613)) (node (node (lf 48929945346057) (lf 11543830572) (lf 48929945346057) (lf 48929945346057)) (lf 4362477615) (lf 117112149942421) (lf 1859763)) (node (node (lf 10805829787) (lf 98967321215016) (lf 10805829787) (lf 10805829787)) (lf 855784546461073558) (lf 68725718491165) (lf 1153061709118423230))) (node (node (node (lf 9887797121270329483268) (lf 3375413) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 99517413531813) (lf 1695811) (lf 99517413531813) (lf 99517413531813)) (lf 1614019) (lf 1044961022799544484)) (node (node (lf 46732801155093) (lf 3375461) (lf 46732801155093) (lf 46732801155093)) (lf 129204227498147) (lf 14832771277) (lf 130307900350637)) (node (node (lf 972861642219094152) (lf 14362001415) (lf 972861642219094152) (lf 972861642219094152)) (lf 106114751733905) (lf 118211661586583) (lf 2056315)) (node (node (lf 35736342732825) (lf 100067101294636) (lf 35736342732825) (lf 35736342732825)) (lf 1126004372998013082) (lf 121510330736797) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 88521357631641) (lf 11543371820) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244527) (lf 9298167940976811278492)) (node (node (lf 112711552966797) (lf 3522869) (lf 112711552966797) (lf 112711552966797)) (node (lf 125905424130181) (lf 14362001475) (lf 125905424130181) (lf 125905424130181)) (lf 55531042086981) (lf 108203214782563847118798918)) (node (node (lf 86321931657363) (lf 3539301) (lf 86321931657363) (lf 86321931657363)) (lf 11068262641749675245580) (lf 15906611405) (lf 139104127393965)) (node (node (lf 32437539397651) (lf 15301927012) (lf 32437539397651) (lf 32437539397651)) (lf 3691421747) (lf 999917328870719638) (lf 8523833451))) (node (node (node (lf 4630683653) (lf 3358995) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 116560312827956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96114251527134608856825886) (lf 9371954918371161129118)) (node (node (lf 927837191354318982) (lf 3375425) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 30239724199971) (lf 1835087) (lf 30239724199971) (lf 30239724199971)) (lf 12027664488512300269574) (lf 7047274537)) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1062944631225090188) (lf 15101206733) (lf 140203773452463)) (node (node (lf 51129237069845) (lf 10201194520) (lf 51129237069845) (lf 51129237069845)) (lf 1482805) (lf 1843417) (lf 68727732019293))) (node (node (node (lf 319495) (lf 3391773) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 125356540198966) (lf 15235080355) (lf 15235080355)) (lf 140200551833775) (lf 9445746396616225063072)) (node (node (lf 14027202705) (lf 3342667) (lf 14027202705) (lf 14027202705)) (node (lf 8486322024707295297670) (lf 15034138710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 745549) (lf 7181459499)) (node (node (lf 118208171548823) (lf 3408255) (lf 118208171548823) (lf 118208171548823)) (lf 11745452199) (lf 51132995624981) (lf 1007715)) (node (node (lf 1302559) (lf 13087506460) (lf 1302559) (lf 1302559)) (lf 11437260579116744491030) (lf 14967070931) (lf 69827243663455))) (node (node (node (lf 11342520453) (lf 3408169) (lf 11342520453) (lf 11342520453)) (node (lf 55528894341157) (lf 12885450816) (lf 55528894341157) (lf 55528894341157)) (lf 141300197630113) (lf 59930162274341)) (node (node (lf 7748434236364146507923) (lf 3539287) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1044931881915957384) (lf 5436448837) (lf 68726792478765)) (node (node (lf 84628054144109948558278664) (lf 12482723847) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 4362477613) (lf 990909030104334484) (lf 8523800631)) (node (node (lf 12819095707) (lf 13087604776) (lf 12819095707) (lf 12819095707)) (lf 11585104749883086422042) (lf 123709890977949) (lf 17249067233)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 15033794604) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 69825364451359)) (node (node (lf 385041) (lf 3473719) (lf 385041) (lf 385041)) (node (lf 125906229436549) (lf 15301640259) (lf 125906229436549) (lf 125906229436549)) (lf 14295867589) (lf 108203214782563297027211302)) (node (node (lf 117108525670547) (lf 3457383) (lf 117108525670547) (lf 117108525670547)) (lf 97318390292645) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 10404369013426501148690) (lf 16912539772) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959873587) (lf 119311441764505) (lf 8255135803))) (node (node (node (lf 11074084997) (lf 3178773) (lf 11074084997) (lf 11074084997)) (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 123710025179345)) (node (node (lf 3288473613) (lf 3522881) (lf 3288473613) (lf 3288473613)) (node (lf 100616656707747) (lf 15435874383) (lf 100616656707747) (lf 100616656707747)) (lf 14564253893) (lf 128108608659625)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228259887) (lf 1728595) (lf 1144045712428351662)) (node (node (lf 10478164982626875768844) (lf 15033630744) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 169328347856916) (lf 1794139) (lf 1711436586065690716))) (node (node (node (lf 1368199) (lf 3178785) (lf 1368199) (lf 1368199)) (node (lf 24741763391523) (lf 105565599039546) (lf 24741763391523) (lf 24741763391523)) (lf 9371810785588483047582) (lf 6778806307)) (node (node (lf 1812111379) (lf 3342673) (lf 1812111379) (lf 1812111379)) (node (lf 57727112241161) (lf 139652339056726) (lf 57727112241161) (lf 57727112241161)) (lf 12175328519692063703106) (lf 16846266603)) (node (node (lf 6715326495144419672198) (lf 10200743943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040452263) (lf 12544200349672429731860) (lf 811059)) (node (node (lf 6375612447) (lf 117658213859356) (lf 6375612447) (lf 6375612447)) (lf 11437512784544503480342) (lf 1810525) (lf 14093884496544365527102))) (node (node (node (lf 11342651529) (lf 3195179) (lf 11342651529) (lf 11342651529)) (node (lf 88255274414894044026257412) (lf 116561118134336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1153027620231053472) (lf 13134568224772871192612)) (node (node (lf 29139004465171) (lf 3211615) (lf 29139004465171) (lf 29139004465171)) (lf 58827026571307) (lf 6241755205) (lf 8389501005)) (node (node (lf 10330573015638421438472) (lf 1105987) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 4362477585) (lf 103367511432038939215151126) (lf 17248887001)) (node (node (lf 14966841503) (lf 117659019165736) (lf 14966841503) (lf 14966841503)) (lf 138001528610987) (lf 123709890928845) (lf 17249050817)))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 106113677893777) (lf 139649520484396) (lf 106113677893777) (lf 106113677893777)) (lf 34638576148527) (lf 12913288357382309134366)) (node (node (lf 1302673) (lf 3391803) (lf 1302673) (lf 1302673)) (node (lf 8412526037914533249156) (lf 16912449603) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14295801989) (lf 1071984270166999238)) (node (node (lf 117108525703317) (lf 3309935) (lf 117108525703317) (lf 117108525703317)) (lf 130303739125925) (lf 909391) (lf 8523735147)) (node (node (lf 102815008776339) (lf 92369177608216) (lf 102815008776339) (lf 102815008776339)) (lf 12550840499) (lf 1777879) (lf 16980598971))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 6644129827) (lf 105565330604086) (lf 6644129827) (lf 6644129827)) (lf 140200686117047) (lf 141302345474257)) (node (node (lf 5435957257) (lf 3211591) (lf 5435957257) (lf 5435957257)) (node (lf 127005875314855) (lf 17046683727) (lf 127005875314855) (lf 127005875314855)) (lf 15638143173) (lf 1908965)) (node (node (lf 30238247673875) (lf 3391869) (lf 30238247673875) (lf 30238247673875)) (lf 7449468971) (lf 14430150867) (lf 1657385143260479536)) (node (node (lf 121506572230805) (lf 139648178307096) (lf 121506572230805) (lf 121506572230805)) (lf 99517816152213) (lf 6376087579) (lf 139105067180253))) (node (node (node (lf 22541666230281) (lf 3391779) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528894275619) (lf 13893058618) (lf 55528894275619) (lf 55528894275619)) (lf 1441187619047604256) (lf 15772459235)) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (node (lf 10920940888539839889416) (lf 17047486590) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1925325) (lf 16040943787)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 26941189365801) (lf 119311307530389) (lf 2056403)) (node (node (lf 4228112407) (lf 138548935098396) (lf 4228112407) (lf 4228112407)) (lf 104465887019158) (lf 68725718556749) (lf 141304358756543))) (node (node (node (lf 24740957888517) (lf 3440941) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517413499043) (lf 126456722931776) (lf 99517413499043) (lf 99517413499043)) (lf 581699) (lf 128108474179749)) (node (node (lf 46731190542357) (lf 3342687) (lf 46731190542357) (lf 46731190542357)) (lf 10994736881380318601250) (lf 6241755149) (lf 68726792429613)) (node (node (lf 720660063086346376) (lf 1695879) (lf 720660063086346376) (lf 720660063086346376)) (lf 106114751766697) (lf 119311441748119) (lf 1900760)) (node (node (lf 35736342749213) (lf 138549740404776) (lf 35736342749213) (lf 35736342749213)) (lf 855786745484361882) (lf 123709890863261) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 3244303) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 12080144436) (lf 123705863905425) (lf 123705863905425)) (lf 69823216705567) (lf 140202833862815)) (node (node (lf 1433735) (lf 3277119) (lf 1433735) (lf 1433735)) (node (lf 30239321546787) (lf 14227767375) (lf 30239321546787) (lf 30239321546787)) (lf 125907840311429) (lf 1071983720075411622)) (node (node (lf 99516339626117) (lf 3457393) (lf 99516339626117) (lf 99516339626117)) (lf 792728653582860428) (lf 1958095) (lf 8523735087)) (node (node (lf 981886983952621714) (lf 102264782405656) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282388643) (lf 15101272277) (lf 16846250171))) (node (node (node (lf 7231862348606289805445) (lf 3195163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013838499) (lf 13893025846) (lf 12013838499) (lf 12013838499)) (lf 105015911309471) (lf 8302034753247350751392)) (node (node (lf 10805715081) (lf 3195211) (lf 10805715081) (lf 10805715081)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (lf 1044949476048404616) (lf 1925227)) (node (node (lf 47832447000599) (lf 3506557) (lf 47832447000599) (lf 47832447000599)) (lf 11879702699) (lf 14430134419) (lf 1007735)) (node (node (lf 990879889489084564) (lf 100066027552796) (lf 990879889489084564) (lf 990879889489084564)) (lf 99517749035156) (lf 14967087323) (lf 140754468946140))) (node (node (node (lf 92918464454789) (lf 3211559) (lf 92918464454789) (lf 92918464454789)) (node (lf 29139809902597) (lf 125356808634426) (lf 29139809902597) (lf 29139809902597)) (lf 1441187619047604256) (lf 15772442787)) (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (node (lf 128104984289447) (lf 138553901154406) (lf 128104984289447) (lf 128104984289447)) (lf 1925315) (lf 7315742821)) (node (node (lf 18143619751945) (lf 12080021511) (lf 18143619751945) (lf 18143619751945)) (lf 35737416605737) (lf 121510599237781) (lf 1728691)) (node (node (lf 10805829783) (lf 100066832859176) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 12839352759550854397980) (lf 1153061708313116862))) (node (node (node (lf 95117487743109) (lf 3391797) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119098552453) (lf 1597519) (lf 95119098552453) (lf 95119098552453)) (lf 1630403) (lf 1062975421309026468)) (node (node (lf 29139004465157) (lf 3391845) (lf 29139004465157) (lf 29139004465157)) (lf 129205167038635) (lf 15906513101) (lf 139104127639725)) (node (node (lf 972865490711134344) (lf 14362402902) (lf 972865490711134344) (lf 972865490711134344)) (lf 797232803100295312) (lf 999917878962176198) (lf 8523849851)) (node (node (lf 35736342732817) (lf 102266124582956) (lf 35736342732817) (lf 35736342732817)) (lf 1126002723126591642) (lf 139103053717661) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 13892943916) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244511) (lf 9298154428528259072156)) (node (node (lf 918820095555379332) (lf 3359031) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (lf 55531042021381) (lf 108203214782563847118798886)) (node (node (lf 99516071190675) (lf 3359079) (lf 99516071190675) (lf 99516071190675)) (lf 11068532859376786292772) (lf 14832738445) (lf 1135037413930598604)) (node (node (lf 50031738724379) (lf 15435874311) (lf 50031738724379) (lf 50031738724379)) (lf 3959857203) (lf 1777753) (lf 8523833435))) (node (node (node (lf 4630814725) (lf 3424531) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 117659824472116) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96114251522628260181950494) (lf 9371950412022486253726)) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 88858040197222780681601030) (lf 1835215) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12027736546106338197510) (lf 7047258153)) (node (node (lf 7822122132367603810436) (lf 3473779) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1062946280693858444) (lf 14027432081) (lf 1144045712696983758)) (node (node (lf 51129237069837) (lf 13892780056) (lf 51129237069837) (lf 51129237069837)) (lf 29140480991253) (lf 15101272217) (lf 1711436586065690716))) (node (node (node (lf 581639) (lf 3440925) (lf 581639) (lf 581639)) (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (lf 140200551833759) (lf 1859683)) (node (node (lf 7674638256168252833928) (lf 3178833) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1384489) (lf 125358687682646) (lf 1384489) (lf 1384489)) (lf 876621) (lf 109412288176133265261609002)) (node (node (lf 118209782161559) (lf 3441023) (lf 118209782161559) (lf 118209782161559)) (lf 12819226795) (lf 51133264076869) (lf 1007699)) (node (node (lf 2214846491) (lf 10469629980) (lf 2214846491) (lf 2214846491)) (lf 11437512784544503578662) (lf 14967070875) (lf 14093884496544902529118))) (node (node (node (lf 92919001391241) (lf 3424553) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894275589) (lf 13087801408) (lf 55528894275589) (lf 55528894275589)) (lf 106115624206496) (lf 13134568226422340206660)) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (lf 1044931881915941000) (lf 6241787981) (lf 8389501029)) (node (node (lf 10330573015638421454868) (lf 12483354682) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 35737416572945) (lf 990910679573102740) (lf 7986798679)) (node (node (lf 14966579355) (lf 11274936360) (lf 14966579355) (lf 14966579355)) (lf 94905178124557991190806554) (lf 139103053766869) (lf 17249067201)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 88521223381137) (lf 125355869110316) (lf 88521223381137) (lf 88521223381137)) (lf 69823350956087) (lf 69825364418591)) (node (node (lf 647215) (lf 3506487) (lf 647215) (lf 647215)) (node (lf 6641602578041397330052) (lf 15302418532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15369609413) (lf 131407277777095)) (node (node (lf 117110136283283) (lf 3359083) (lf 117110136283283) (lf 117110136283283)) (lf 97318390292621) (lf 663631) (lf 1135037413527748780)) (node (node (lf 102815008792731) (lf 17046683655) (lf 102815008792731) (lf 102815008792731)) (lf 3691405347) (lf 15101272279) (lf 17114833147))) (node (node (node (lf 13221568645) (lf 3227927) (lf 13221568645) (lf 13221568645)) (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 123710025179297)) (node (node (lf 5435957261) (lf 3547567) (lf 5435957261) (lf 5435957261)) (node (lf 127004935774371) (lf 15436734566) (lf 127004935774371) (lf 127004935774371)) (lf 15638077639) (lf 1908967)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449485359) (lf 5839167571) (lf 7449976937)) (node (node (lf 88521223397525) (lf 125354526933016) (lf 88521223397525) (lf 88521223397525)) (lf 1387137825643986964) (lf 6376104027) (lf 208915598770268))) (node (node (node (lf 1630343) (lf 3244321) (lf 1630343) (lf 1630343)) (node (lf 29139809902627) (lf 12482797626) (lf 29139809902627) (lf 29139809902627)) (lf 9371806279240076607646) (lf 6913024035)) (node (node (lf 1812127763) (lf 3375445) (lf 1812127763) (lf 1812127763)) (node (lf 10920688686960707141640) (lf 15302656100) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1695949) (lf 15906726059)) (node (node (lf 7895918115861830975622) (lf 10201653272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16040583343) (lf 12544182333624451366932) (lf 679987)) (node (node (lf 2080595991) (lf 15033663516) (lf 2080595991) (lf 2080595991)) (lf 100617327796375) (lf 68725718605909) (lf 14093884494345342271550))) (node (node (node (lf 6198790635083801870468) (lf 3309867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119098552483) (lf 117660629778496) (lf 95119098552483) (lf 95119098552483)) (lf 140750441808032) (lf 13134568226422339960868)) (node (node (lf 46732801122323) (lf 3277151) (lf 46732801122323) (lf 46732801122323)) (lf 32438613270563) (lf 7315497029) (lf 8389500973)) (node (node (lf 84122774184073) (lf 1597575) (lf 84122774184073) (lf 84122774184073)) (lf 97318524526761) (lf 103367511405016791359471638) (lf 17181769944)) (node (node (lf 8191210140627843104918) (lf 15033761832) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 138001528610971) (lf 139103322218709) (lf 17248821441)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938193) (lf 100067638165556) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148511) (lf 140202833862875)) (node (node (lf 1433745) (lf 3440955) (lf 1433745) (lf 1433745)) (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15369543813) (lf 1071984270166999206)) (node (node (lf 99516071190661) (lf 3375473) (lf 99516071190661) (lf 99516071190661)) (lf 130303739125901) (lf 1712335) (lf 7449960495)) (node (node (lf 120409073868947) (lf 94568200896536) (lf 120409073868947) (lf 120409073868947)) (lf 12148170915) (lf 14564384921) (lf 17114816747))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 87650737709102135901454371) (lf 12214362166) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200686117039) (lf 141302345474209)) (node (node (lf 3288604689) (lf 3227975) (lf 3288604689) (lf 3288604689)) (node (lf 100617059360931) (lf 17047347326) (lf 100617059360931) (lf 100617059360931)) (lf 14564237449) (lf 15638241449)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (lf 4228243495) (lf 14698586323) (lf 1657385143260282928)) (node (node (lf 88521223348365) (lf 92369446043676) (lf 88521223348365) (lf 88521223348365)) (lf 12148162724) (lf 6107586587) (lf 141304224653533))) (node (node (node (lf 9739988966106397196292) (lf 3424547) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (lf 175926223028272) (lf 15369789603)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (node (lf 10920940892388331929608) (lf 126459138850916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1794255) (lf 15772442795)) (node (node (lf 18143619768329) (lf 11275395112) (lf 18143619768329) (lf 18143619768329)) (lf 35737416622121) (lf 121510330785989) (lf 2056371)) (node (node (lf 6375596055) (lf 139648446742556) (lf 6375596055) (lf 6375596055)) (lf 100617260679318) (lf 51132995575837) (lf 1153061709118554334))) (node (node (node (lf 42334217805837) (lf 3457325) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 138551351017536) (lf 125905692565667) (lf 125905692565667)) (lf 680003) (lf 1062977070778040516)) (node (node (lf 29138736029701) (lf 3514795) (lf 29138736029701) (lf 29138736029701)) (lf 102816082665643) (lf 7315496973) (lf 68726792233005)) (node (node (lf 7969714099905612644488) (lf 14227767303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 97318390276241) (lf 122610110881943) (lf 17181769944)) (node (node (lf 35736342749209) (lf 139649252048936) (lf 35736342749209) (lf 35736342749209)) (lf 1126004372998078634) (lf 139103322218653) (lf 3195139)))) (node (node (node (node (lf 4630585349) (lf 3260687) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 13087703092) (lf 123708011454609) (lf 123708011454609)) (lf 69823216672815) (lf 140202699612375)) (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (node (lf 30239724216359) (lf 14228774996) (lf 30239724216359) (lf 30239724216359)) (lf 125908377182341) (lf 1908841)) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (lf 1062946280693907620) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (lf 12282388627) (lf 1777877) (lf 16846119099))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (lf 140200551866551) (lf 9445746397716005191840)) (node (node (lf 11879456905) (lf 3244363) (lf 11879456905) (lf 11879456905)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1044953874094915720) (lf 7449976939)) (node (node (lf 84023517546408279781031942) (lf 3539325) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702695) (lf 14698569875) (lf 974947)) (node (node (lf 990879889489084556) (lf 102265050841116) (lf 990879889489084556) (lf 990879889489084556)) (lf 12148048020) (lf 14832853203) (lf 139105000063196))) (node (node (node (lf 9731907717) (lf 3227943) (lf 9731907717) (lf 9731907717)) (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (lf 175926222913568) (lf 8634112179769926238370)) (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (node (lf 792726454291169416) (lf 139653412798566) (lf 792726454291169416) (lf 792726454291169416)) (lf 1925339) (lf 8389501035)) (node (node (lf 48930482233365) (lf 12080701492) (lf 48930482233365) (lf 48930482233365)) (lf 26941055115281) (lf 990910679573217476) (lf 137454121795762)) (node (node (lf 12819112095) (lf 102265856147496) (lf 12819112095) (lf 12819112095)) (lf 11584834533905444192282) (lf 12839492372788972978204) (lf 1148555359906676926))) (node (node (node (lf 95118293082253) (lf 3424565) (lf 95118293082253) (lf 95118293082253)) (node (lf 125905692598437) (lf 1695939) (lf 125905692598437) (lf 125905692598437)) (lf 1728707) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 3424613) (lf 46732801187861) (lf 46732801187861)) (lf 1053937981860438178) (lf 14832738501) (lf 139104127590605)) (node (node (lf 972865490711117960) (lf 1835015) (lf 972865490711117960) (lf 972865490711117960)) (lf 864788446912544912) (lf 999917878962176150) (lf 8389615723)) (node (node (lf 35736342700049) (lf 105564659515436) (lf 35736342700049) (lf 35736342700049)) (lf 9224227823600260169882) (lf 139103053652125) (lf 3293443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x157a571c36508ad 0x1d341e34ae58926 0x5a573c2a30d0e 0x82405244dd89ba) (w 0xfac1914ae9842e 0x2bb649b887c95d7 0x1ea2577c8870791 0x201443f4af18f06)) (q (w 0x181e26f860695e7 0x13343fc892b117d 0x39c1de4af58006 0x2be649b88d095ef) (w 0xeb2456c80b1159 0x247c4804afb870a 0x19a457fc88115fb 0x1fe63fd87f89603))) (q (q (w 0x24c440d47fb8006 0x2c0e00180910fee 0x6ac03a81850306 0x24b44544b05835a) (w 0x1c0088292960f 0x2c2e4a188869613 0x11541e38b0d914a 0x2c3e3b4835d0546)) (q (w 0x1dca588c943120d 0x24dc49a4b138b46 0x116458ac8a7126b 0xc8c11d8300962f) (w 0xe1c1d64b19864e 0x235e40488d69637 0xeb458ecaf31271 0xeaa58fc3870f5a)))) (q (q (q (w 0x120c2a74b2184be 0x2c9612082c49647 0xeaa593c2650755 0x200c4114b2984ae) (w 0x1fc19348038122 0x1a1c3a683ca9047 0x4841de4b2b8ed2 0x2064497880e965b)) (q (w 0x1d42597c09100b2 0x8740524b319246 0x2cd62ec87aa9667 0x2cde08485390ac1) (w 0x24ca59cc8d71105 0x1eac4918b3b9286 0x24dc41a49238ea2 0x5a443ec87d167b))) (q (q (w 0x2d0629a857c967f 0x2292442c80b1109 0x14dc3af4b439286 0x237e49688de968b) (w 0x1a6c32c834f0e55 0xe4c15a83d30d32 0x222e496888a968f 0x7ec22f4b49928e)) (q (w 0x2d3638c87349697 0x2d3e0f180dd0299 0x2d4632986ad0d2d 0xf525a9c7950ebd) (w 0x24b44a34b558726 0x250c4a0490b9216 0x19e25acc8fb16af 0x202c4484b5b8d6e))))) (q (q (q (q (w 0x2d0e5a189409123 0x2d0c3e44b5d88ba 0xe6408783b896bf 0x2d8e5ab891696c3) (w 0x16025b2c9351231 0x168c3ba4b678a6a 0x1db433a856296d3 0x2db658a845e96d7)) (q (w 0x1ef25b7c6a90ee1 0x17c42b04b718bfa 0x2dd6456845e96e7 0xf4c1eb81e9029d) (w 0x206c49888bc96ef 0x20ca5bcc091099a 0x245a443c8871286 0x162c3b94b7b9286))) (q (q (w 0x2dfe0f3819896fb 0x2c3a5c0cb0b10c5 0x1aa43b74b838806 0x2e1e5af8456970b) (w 0x2b1c30c878f0fad 0x1de25c4cacf15b6 0x1f945614b8b8b56 0x1fb45174b8d9576)) (q (w 0x1ad43bc4b8f9436 0x29444b380169723 0x23fe49688fe94a3 0x14e40724b9390ea) (w 0x2e5e0848016972b 0x2e664bc8a9f0149 0x1de25cdc7ed0ef1 0x2e7e2d28b9d8fd6)))) (q (q (q (w 0x1de2541ca83002d 0xe541db47798d76 0x2e8e35d82e29743 0x5ea436c93110d9) (w 0x229a5d2c5a10212 0x1ad43ba4ba795da 0xe6408383b89753 0x21fc49688749757)) (q (w 0x21ce49b887290eb 0x1a6241ec9311079 0x17643d64bad8952 0x2ec62d58ba8975f) (w 0x158a5d9c52f0a9d 0x2e5e3ac8657172e 0x27ca5dac5ab0ee9 0x13e42504bb78d5e))) (q (q (w 0x1dd227cc4c1097e 0x2eee2d58bb98d76 0x5ea5dec397076d 0x2e4c3374bbf8b56) (w 0xfe25c9c6f50616 0x9c41db4bc1885e 0x23f649b88fc9787 0xdcc0524bc59232)) (q (w 0x21de48f8876978f 0x202c4254bc99276 0x2f2e2d58b9a9097 0x130628b85190981) (w 0x2925e6c8071101 0x2f461a08bcf83be 0xf625e9c8f71279 0x2925eac2b10862)))))) (q (q (q (q (q (w 0x14240434bd7885a 0x19aa5ecc31d063e 0x12fa5edc3af15fe 0x1f625eec47b08fa) (w 0x124c33d4bdf886a 0x2f8e3f6877097c3 0x1aec5f2c59f0ee9 0x2fa648f893a97cf)) (q (w 0x2f261858bc90f51 0x1ea25f5c7830f55 0x16025f6c77d0dea 0x1e6c1ff4bef8952) (w 0x2fce201845497e3 0x2e725fac78f0f71 0x16944d64b9d8b52 0x140427f87b897ef))) (q (q (w 0x2fe622383d489ff 0x2fee36d85cd0f71 0x117c5fecba70765 0x211649b884497ff) (w 0x19e2600c275076d 0x30161448c038e02 0xeca603c6530ced 0x19ac48088071102)) (q (w 0x302e3f687729813 0x292606cba708bd 0xe8400b4c0f868e 0xbe418f4c118746) (w 0x30565d3845c9827 0x153a60bc7e10edd 0xac40524c199672 0x307621483d49837)))) (q (q (q (w 0x292483cb7b120d 0x19125bdc4370872 0x16943ba4c1f8a4a 0x26b4611c6bb1843) (w 0x168408a8176984b 0x309e35d8b8a82ef 0xf52614c43b07a1 0xdbc0524c2b887e)) (q (w 0xff40ef8c0e985b 0x10ac5eb4c0f87f2 0x1e543cd8ae097af 0x17f429a8560985f) (w 0x30ce17c83fc9863 0x1f6a61ac41914f1 0x30e63f18c378c32 0x30ee22084430149))) (q (q (w 0xeea61ec3930771 0x1f843de4c3f8506 0x202640488489883 0xf8a424c43b07ed) (w 0x1332621c38d0806 0x1aec5f148bd917a 0x311e2498676988b 0xfe2424c2f71091)) (q (w 0x294624c18f087a 0x1d243d54c4b9092 0x1d9420c83c8989b 0x234e49688d2989f) (w 0x2c5422d4c519272 0x314e3c184030f56 0x31561a6834305c9 0x315e108821314e1))))) (q (q (q (q (w 0x19ac62ccaff0755 0x31763a2874918b7 0x317e3a187490f95 0x1f32630c78907c1) (w 0x15b23e6c7cf0e7a 0x171c31247cf8a5e 0x2541144c6383ce 0x1a9457342238446)) (q (w 0x8a63b2840f0e32 0x12a45f787590d31 0xd3c1a483f698cb 0x24e2633c6c90e56) (w 0x2c743d44c69925a 0x1ea2635c3870762 0x1acc2554c6d8efa 0x31c6324866898df))) (q (q (w 0x1332639c3870755 0x29245dc7f51176 0x158a63ac0c30686 0x195433b4c778232) (w 0x1b4e369875e98f3 0x21ea63dcb0b1265 0x224a4a0c9411286 0x103c22b4b3b9676)) (q (w 0x31fe0f8845898fb 0x3206142849f0cf5 0x194c24986ab0cf5 0x1fcc497882c9907) (w 0x292081c0030206 0x32160f0882d8186 0x1adc643c28505c5 0x207c489889c9913)))) (q (q (q (w 0x323604884271917 0x20643fa88c70a45 0xb4419b87f58122 0x8c41364c8f8172) (w 0x170c0cc4231870a 0xa62648c0d704db 0xfe2148c2910012 0x236a14cc39b0852)) (q (w 0x3ec1d948db9286 0x32562ce85669927 0x1e7c64bc1e30331 0x325a64cc3f707ea) (w 0xffe3af83ff0a6e 0x2e1e3a48743170d 0x325e35182a305a1 0x19a464dc7450f51))) (q (q (w 0x10c02283ca993b 0x328658a8456993f 0x328e3c184030f52 0x97c50886b113b1) (w 0x199c337864904ca 0x1bbc6514ca58d3e 0xa8c1e34ca786ca 0x1abc6324ca98ed2)) (q (w 0x12a435586989957 0x51c1eb4cad8ca6 0x2cce1068b32995f 0x19a2658c2fd0649) (w 0x24e448087ad0e8a 0x21fc4408805100e 0x32ce5838836900b 0x100465ac16708aa))))))) (q (q (q (q (q (q (w 0x32de1eb83d30262 0x67265cc8f71071 0x9041804cbb83c6 0x10541e34301868a) (w 0x2141934cbd853e 0x13343fe88c0997f 0xb62460c8eb0ffb 0xab41e94cc184b2)) (q (w 0x331638287c09987 0x153a663c6090c81 0x1ab433c4cc981f6 0x33361a6872a9997) (w 0x1f02667c14707a9 0x1fac56a4cd18fda 0x33562d4877299a7 0x2e4266bc6b50cf1))) (q (q (w 0x10041e94cd98b4a 0x337635b877099b7 0x335266fc36908bd 0x16ac3b94ce18fd6) (w 0x1dcc2d28ad499c7 0x339e2ca877299cb 0x153a674c78f19c9 0x19a2675c66b0e96)) (q (w 0x2b7a676c6490dd6 0x16643ba4cef8c92 0x32ee06e8cba99e3 0x33a63c78cd319d1) (w 0x19a2679c29b05a1 0x33be34f86af19de 0x1a6267ac1470b01 0x1e3c3a98695199a)))) (q (q (q (w 0x23f44324ccd8f22 0x234659e88d099ef 0x133259ec1fb08b1 0x2c1c4334cf9917e) (w 0x33ee14483bc960f 0x219a67ec283076d 0x2c1c16c4867925a 0x123c35a867699ff)) (q (w 0x1f02680c7530dfe 0xf4a681c4fd09f6 0x334c3b94d05856a 0x1fac3b94d078b56) (w 0x201e40388689a13 0xc92685c5a50ee5 0x1abc3b74d0d810a 0x22a44458ca89a1f))) (q (q (w 0x1dac09e8aee9a23 0x4841dc480d901a 0x344e57f83b095df 0x1a1268ac11b0771) (w 0x21f40b64d178c92 0x346e2cf855e9a33 0x1dca40dc81b0121 0x202c41d4d1d8b3a)) (q (w 0x20de49688369017 0x20e241dc6e70f51 0x2fa4480483997a6 0x2925e9c7a71203) (w 0xfd25f4c37906e2 0x2b6a68fc42d031e 0x1dac1e44d218dce 0xab45bb4d23827a))))) (q (q (q (q (w 0x349e5b2873a9a4b 0x1adc6904d298f52 0x34ae14d82d69a43 0x1532696c5910ee5) (w 0x34c63d68d2f98a2 0x1532434cbcd10d1 0xe141d74bcd8e9e 0x2c0a69ac25f1a67)) (q (w 0xeaa69bc139026a 0x1d1c2a64d39870a 0x34f62d287769a77 0xe3422a8b0d1a45) (w 0x1b425f4d3f8806 0x19a26a0c5ab0d76 0x1d343d68d439202 0x1d742b14d458e92))) (q (q (w 0x1d741de4d478776 0xf541a58bce9a93 0x17c464a4bcf87ae 0x352e1c283ca992b) (w 0x35360b6887d0759 0x1a8c64b8cf70cd1 0x1a9c16c4d4f8c92 0x1fc43b94d5184be)) (q (w 0x35561ca83bc9aa7 0x348c6abcb0d08b1 0x231646284cc9ab3 0xeb459ccb390a99) (w 0x357658888629ab7 0x357e566876b1495 0x358656f87691495 0x16042c1853b0c49)))) (q (q (q (w 0x359632d875e9ac7 0x16ac35d806d0985 0x204649588109acf 0x35a609884a30add) (w 0xa459c92b1165 0x1f2a3f9c92f0fe6 0x1ac1724d6b8efa 0x35b617c824880d7)) (q (w 0x35be13782f90639 0x15fa6b8c6d505fd 0x1eaa6b9c1310c12 0x29243fc87f18d2) (w 0x21fc1d64c6992ce 0x1960328c869aeb 0x1a5a643c6530d29 0x1802159c2b30e4a))) (q (q (w 0x14bc2b74d7789be 0x35ee39f86689af3 0x5f2303c4d50c0d 0x111c0524d7d828e) (w 0xdec5e34d7f888a 0x36061c28b28978f 0x360e026804f0d35 0x3616132825713e1)) (q (w 0x361e21984310149 0x306a43fc77d10fd 0x306e1ea83d30286 0x362628e85190d35) (w 0x19fa6c5c52f0a99 0x21a41684d8d8906 0x10bc2364d8f875e 0x128623d84a088db)))))) (q (q (q (q (q (w 0xfe26c8c07f0375 0x30426c9c5c10b86 0x170c6c981bb0106 0x36561c28ca89823) (w 0x283a6cbc5050c01 0x1d5c1fa4d9984be 0x244c40f43f587f6 0x207e645809087f7)) (q (w 0x10961ac836b084a 0x1eaa489c29b078d 0x145c3214c8b8efa 0x186c2c14d9b8a36) (w 0x3fc6ba4145828a 0x367639087d89aeb 0x21326cfc27f0cfd 0x21360488819125e))) (q (q (w 0x3686307860b16f1 0x1f626d1c27f064d 0xfda6d2c79d0d92 0xe6c6d3c79d05fa) (w 0x36ae036817e9b53 0xf42634ca5518d1 0xe6c1e8c04b009a 0x160a634cc69014a)) (q (w 0x34bc3d54dad828e 0x141428383229b5f 0x2f365e683ac8a0f 0x17062e085bd0fb5) (w 0xf526d8c7570fb5 0x18242be414b8296 0x36d649c87aa9b67 0x62400187f9107d)))) (q (q (q (w 0x20fe3ce83f68ff3 0x2cc26dbc2f907ed 0xddc0524b319286 0x36ee3a686689b73) (w 0x224a5e8c0c317a1 0x22bc44c48939286 0x36f649f83e31133 0x194445f892b11f1)) (q (w 0x18f45534651899a 0x23e607381bc917f 0x36fe17486db063d 0x370644a89371289) (w 0xa6e1c05d05bd 0x207c21147f78fee 0x1f1c39a81d906d6 0x108e3e4873506b2))) (q (q (w 0xe2c1c4825d0ff5 0x37163cd87de903f 0x2426bac5d91ae9 0x4f42b643fb87f6) (w 0x12a434a4dc78a5e 0x372e32486869b93 0x14a40524dcd8e32 0x146c28b88be9b9f)) (q (w 0x2d3e0258b4e917f 0x3242631c51b18c5 0xd246b84c91836a 0x12ae23e84aa9ae3) (w 0x189a311c51b0c45 0x120432f46278a36 0x1cb628e872c8cbf 0x1c9a395c51d0e55))))) (q (q (q (q (w 0x11fc2a047278a3a 0x189628d86248a83 0xafa162c04d0589 0x147439442bf809a) (w 0xb0602682c08e53 0x2c92161c04d0585 0x12c0a64b25868a 0x5460258150829b)) (q (w 0x14aa0a7c04b029d 0x124037452b8a2e 0x37461cb8c0080df 0x31d2642c51b1909) (w 0x10fc6e24c758a3a 0x4fe021813e9b8b 0x148a30ac5130c29 0x11c25245238a1e))) (q (q (w 0x129e02384a6894b 0x16202bc04100ad 0x11cc24440598082 0x184e28986128913) (w 0x1c7a308c5130c21 0x11cc245471f8a2a 0xaa602282a88917 0xaaa153c045054d)) (q (w 0xe3462742ab808a 0x21261cd8848989f 0x32c2637c47d18dd 0x16546554cb18dfa) (w 0x374e1cd83d49957 0x2cba6e3c5891b8d 0x2f7427c4b2f8082 0x2e5e2408b9689f3)))) (q (q (q (w 0x312a5eec51d18cd 0x10c69b4c4b8736 0x10961b4842498cf 0x323a608c4db1821) (w 0x1f846694c8f8a1e 0x3756364872a9a6f 0x20040014dd78fa6 0xe3ff80029003)) (q (w 0x2423ffc81d0121 0x208404848199032 0x207641480d28123 0x34a410c82701a5) (w 0x20ac0694825904a 0x209e42a823681a7 0x8da414c857046d 0x230c266423790a6))) (q (q (w 0x16ee47385ba899b 0x1b1a415c9110d8d 0x24943a846c7921e 0x2156494875090a7) (w 0x20923a8c9270ea1 0x250c11b48259286 0x1b1e4a186c6846f 0x247242bc91f1219)) (q (w 0x23dc47148c3923e 0x207647b881c91c7 0x22522ddc8f70b75 0x24dc4134895926e) (w 0x20ae49b882a904f 0x20a2410c92d1041 0x24b44294829925a 0x21e6457887890a7)))))))) (q (q (q (q (q (q (q (w 0x34a435c8af10d5 0x24bc40c40d3915e 0x205649888149033 0x22f23fbc9310fed) (w 0x24ac45b48af9262 0x20be495882e916f 0x23c242fc92b10bd 0x23cc00148bd91e6)) (q (w 0x24647980908007 0x205a266c8f30999 0x228c42148179146 0x214645188509087) (w 0x2002450c8a31141 0x120400b48019146 0x11ee23d80168903 0x5a268c4d1002d))) (q (q (w 0x11c400b447f88fe 0x11f623e801688e3 0x5a26dc4db002d 0x29fc00b48a394fa) (w 0x23c6501801691cf 0x5a479c9e5002d 0x2a3c00b48f79536 0x243e4e28016921b)) (q (w 0x5a488ca93002d 0x287c00b491d950e 0x24965338016923f 0x5a493ca39002d) (w 0x2a5c00b49299346 0x5e54580169257 0x1382009c01309c1 0x54270400b8016)))) (q (q (q (w 0x13864b784e0802b 0x129a252c4750949 0x144425244a788ea 0x129e28884a6894b) (w 0x12aa473c97511cd 0x13459244ab8a32 0x24be1a78dd6925b 0x11f2238c96d08e1)) (q (w 0x25cc451447d809e 0x13864ba84e09147 0x23c2498c51918dd 0x255c47948f192b6) (w 0x23de4c888f691e7 0x243a486c9851219 0x2624488490f92a6 0x24764be891c9223))) (q (q (w 0x247a49bc9791505 0x25ac492491f92be 0x249e4b18926924b 0x24aa494c94f1251) (w 0x260400b492b931a 0x250e3b58dc6802f 0x31aa4b6c38d1705 0x72c647496f8f06)) (q (w 0x268e009892492f3 0x216467c86f304d5 0x21a135c7f30ff6 0x239c0524035806a) (w 0x24da043c2f705f2 0x65c26d48598026 0x65c1d183fc832f 0xf1a0cbc79f09b6))))) (q (q (q (q (w 0xe141e449c5870a 0x280e3aa856293cb 0x65c50fc3a107f9 0x28e62e1879f032f) (w 0x174c2ed877f19f1 0xfd2533c7af0f52 0x29f65eb80a5031e 0x29f253fc6e713e1)) (q (w 0x2f02541c37106f2 0x1740634a878f36 0x2a3e3cd83f69517 0xfd2549c39b087e) (w 0x1fea54bc18f087a 0x136a54dc3890716 0x2fc2592c3a30742 0x172a5c1c39b087e))) (q (q (w 0x2bb44444bc18f3e 0xe144f283ad17e3 0x31be29480c698d7 0x323e1d18da70025) (w 0x371e17c883f0029 0x31a26ebc37508cd 0x18f26ecc37706de 0x1b626edc6450faa)) (q (w 0x23d26eec7210cb2 0x1b7c5bc4ddf9006 0x25fc5814de186b6 0x9546f1ca89154a) (w 0x1fc18e4de5959e 0x78c06e81509bcf 0x279c4f18b0282a3 0x1c8639086949bd3)))) (q (q (q (w 0x37ae1e3873d07c1 0x37b61c6829f05d6 0xee26f7c765078d 0x37c60938937072e) (w 0x4c43f08c4f1585 0x14f43578bef0ede 0x34fc5858abf1572 0x7ec1ae88a5161e)) (q (w 0x37ce1c68403167a 0xedc3e086730525 0x37cc5368b9b0fda 0x26a46f880110732) (w 0x2e6e50489cb13d6 0x37c6098829b1955 0x37ce3b28c4f078e 0xd7469f85951571))) (q (q (w 0x2541be4df583f6 0x11bc3c78341089e 0x1fb41bec7bd08d6 0x2e6c6fa8a6d089f) (w 0x2b0451f89cb1412 0x295c51289a913d6 0x37de375873a9737 0x2e1428f869f135e)) (q (w 0x2e163f586450ede 0xbbc1e3873f104d 0x5b2413c29d049a 0x175c4624df99966) (w 0x16e43a3878b0a9a 0x319c17583df07c2 0x4d407a838d1002 0x2ab45488c6687bf)))))) (q (q (q (q (q (w 0x378c3f5876f0d5e 0x20a22dcc139026a 0x93417783c70e7e 0x25b46f685b9053a) (w 0x22944498b0b071a 0x5b402a805302ce 0xd7422f88a9106e 0x1dba2dcc1fb01ea)) (q (w 0x297c3b286af1a6e 0x20a60fd8b0f078e 0x96c17686e3060d 0x175c2e8848b19f2) (w 0x20a43a7854d0a9e 0x1fec3f9829f1162 0x4d41ae80f518ce 0x20a2176ca53149e))) (q (q (w 0x16e4176838f053a 0x2be443988a51616 0x1540298041114e 0x22a441b816702da) (w 0x3d40fd835d08be 0xf7c1c6882685db 0xbb454a8ab114c2 0x2be445288931616)) (q (w 0x14c0208167114e 0x22a441b816d00aa 0x7ec07a835d08be 0x1dbc34f82d085db) (w 0x298c63387e1049a 0xf0c5308a4f14a6 0xbb4201840f0816 0x5b402a805310ce)))) (q (q (q (w 0x117c454883702ce 0xbb607a81fb06ba 0x1f8434a8dd50cf1 0x11fc27c82390572) (w 0x32ac3b787590a7a 0x4c43578bef0952 0x59c5058a1100a2 0x20dc6918ca902da)) (q (w 0x2cf445288a91616 0x284c4fe838d0806 0x209e07a81fb05da 0x32a44d88b851359) (w 0x22944558b0b1186 0x20a61c6840308ae 0x26cc527c99d06ba 0x27c2413c827132e))) (q (q (w 0x1dbc5c8869f1bee 0xd8c05a89ef0fd6 0x1a7c67589f0816b 0x27bc3f5876f1722) (w 0x37aa529c01d003e 0xf7c59782ef054a 0x5b409c80b514a6 0x23f441b88c302ce)) (q (w 0x22ac585889315f2 0x7ec45288a71152 0xe342018b3d01ea 0x25544f1899513ea) (w 0x209c4ec89df13ce 0x1f846f989d6816b 0x27344e986af0ede 0x22945858d231952))))) (q (q (q (q (w 0xd741c6840308ae 0x26fc4c989b713aa 0x2b5a05ac0b51372 0x1abc35a82d904b6) (w 0x1d9448942a58d3e 0x2b145688ad518ca 0xa943b787eb0fc2 0x19a21efc13102b6)) (q (w 0x1ee43578ad70db6 0x378c3f5876f1722 0xb2c1f181850306 0xa740298055059a) (w 0x58c674873d0e7e 0xf7c62783c9078a 0x16246f6838d01ea 0x1f946f98ae08307))) (q (q (w 0x2b74357876f059b 0x16240c18acb15a6 0x2c2c201896d071a 0x229c47e88a51126) (w 0x117c4548867106e 0x325a0c1c35d03f6 0x1abc52e8a5f04b6 0x296c3f5876f1722)) (q (w 0x22a4433818314c2 0xf7e1ae81fb08be 0xf7c4d988291339 0x1abc50843df86ba) (w 0x1fac413cca90ede 0x2cf44528a0d1616 0x27f44cb838d0806 0x1cea1efc3df1426)))) (q (q (q (w 0x27c428f86eb06ca 0x1dbc5c886450d3e 0x22ac4f788c30fd6 0x26544fa8403167a) (w 0x20a61ef89d913be 0x32a4489c6af13a5 0x22943f58b0b0ede 0xe342018457139e)) (q (w 0x26fc4db89d506ba 0x2d605a88291372 0x291c414c25b19d9 0x2e4434f86af148a) (w 0x1fac521496d8ede 0x229c47e896d14a7 0x26f41ae81fb08be 0x27ec52489dd1336))) (q (q (w 0x1cea05acb9b016a 0xa8c152496d86c2 0x353a152c69f05ae 0xa746334b0f84b6) (w 0x224c1e38ded170b 0x154029838d1616 0x1fb43f58a7098cb 0x34de3f78ad299db)) (q (w 0x1dcc6768dd594ee 0x16d43fc40b5816a 0x31841f187cb05de 0x1fe61c687650f12) (w 0x20dc0b3813d1589 0x3d40fd845f1152 0x16942ca89cf06ba 0xdf45384deb8b0e))))))) (q (q (q (q (q (q (w 0x100430487da86fb 0x236c6f6cd231286 0x113c5304df79616 0x16941be4dfb949a) (w 0x37f62d28ad286fb 0xdf66fe8ced06f9 0xdf25c2c29f1709 0x2d45fb8b9b1bd6)) (q (w 0x37fc2d28a429bff 0x16945064dff816a 0x37fe05a8dff1c03 0x2c2c691859513d9) (w 0xe342018b3d114a 0x113c4f04e03932a 0x27744db89f51c06 0x2d605a8dff13be))) (q (q (w 0x1c1442cc01510b1 0x1ef43e087910f26 0x2b545c28dee9bff 0x14c02a8a89154a) (w 0x380e07a816d02ce 0x2b145688df315a9 0x348c65487eb0fc2 0x2cf41c688a51616)) (q (w 0xb345694df38806 0x37cc166cacb15ba 0x2c2c6918ca90ee6 0x100c1c68b3d114a) (w 0x54009890e9c0b 0x1e443c987051c0f 0x273a704c7bd0f82 0x38144ea8e090fd6)))) (q (q (q (w 0x540098a509c0b 0x1e443c987051c17 0x12ea706c7bd0f82 0x1fac52d4e0f8952) (w 0x2984709ce0d1c23 0x4c4944e059c0a 0x1e4c3828e15802a 0x385e3de87c10f22)) (q (w 0x385c70cc7eb1359 0x38167028e1b9366 0x37fc70ec7eb1575 0x16947014e1f9582) (w 0x20dc2c387bd0f1e 0x2cf445288a91616 0x3824201838d03f6 0x2c2c41b8e029c13))) (q (q (w 0x7ec59e88a51152 0x273c701c403071a 0x161c70487eb0fc2 0x16545654e099c26) (w 0x22945858d231c27 0x7ec1c6840308b2 0x387c70489d514c2 0xf1a702ce051c36)) (q (w 0x1d941c68c4f170a 0x60c2dc4e098832 0x254c4a784031bd6 0x2e6c05a895b12ce) (w 0xd7422b40b58782 0xf8c44a88a68b73 0xc2a4a7c35d08ae 0x229c0df887300e2))))) (q (q (q (q (w 0xd744a784570302 0x254e2dc8a0c80e3 0x62441e88ed0c21 0x67c4a7895b8b6a) (w 0x32ac50849678f12 0x4e414d89671416 0xf1c3e58131026a 0x348c3b28789189e)) (q (w 0x2e6e201838d1952 0x22945858b5715aa 0x15f270dc40312a6 0x386c52d4e1f8eb2) (w 0x386e3b987eb0fc2 0x293e70d8a4f132d 0x22945ab89670f95 0x16545054e1b8b72))) (q (q (w 0x313c09a81391c36 0x1d94201838d1a46 0x4c00a88f09c37 0x13f432089529c43) (w 0x16e43e586091c42 0x2c2c44588a5128e 0x1e4c67487651c36 0x1ef43e0877b0f22)) (q (w 0x4e44b34e1b8806 0x1e2462787cb026a 0x100c1c68d230eca 0x38862ca8acc92cf) (w 0x2c2c5ab8d231736 0x1fac3f08953114a 0x293c201838d1c36 0x73c12c87f8949f)))) (q (q (q (w 0x253c6278071019e 0x1f043bd8ce90db6 0x2c2c1c6819f0f7a 0x16e44528b571126) (w 0x26844a68e190806 0x296a038ca4f132e 0x42c0ce81e70c82 0x13f428481c3037e)) (q (w 0x1f043c887931c16 0x1c450c8e110f7a 0x6fc085819c80e3 0x135c51180890386) (w 0x1c426780990142 0x270c3fc4071816a 0xa945488c648113 0x219c1ae876f0d5e))) (q (q (w 0x22945858ca91152 0x2d6201838d0b72 0x22405a8deb1be9 0x1f2409a81390a2a) (w 0x1d943c48c4f193e 0x2d5c4498b0b071a 0x2d620185b9114a 0x1b6c322851f0e75)) (q (w 0x1abc56842a58d3e 0xd743b782a50ff3 0x2c2c65488ab1186 0x100c1c685b9114a) (w 0x2d605a8ce90f72 0x2d46f58df51395 0x22945858826816b 0x2d44dc8b3d1c02)))))) (q (q (q (q (q (w 0x26c205ac403071a 0x22945858ca91a1e 0x2d44cb8bf70b72 0x100c1c680710032) (w 0x4e46f98088816b 0x1d946278c9f026a 0x22945858b571126 0x100c1c687eb12a6)) (q (w 0x2246f989d68113 0x38041ef40898fc2 0x2244dc8a091c06 0x1fac4d687e10fd6) (w 0x2260388019016a 0x26746f583df05d9 0x2244df89fd14ae 0x1ef44b38ce88113))) (q (q (w 0x16e44528b571616 0x2c2c4b340b58806 0x100c2dc88a516ae 0x12a4710858287bf) (w 0x4740de8b4f18c6 0xf7c5188acd15be 0x32a405a87eb0fc2 0x16e44528b0b1a46)) (q (w 0x2d6201838d0782 0x4740e18033077d 0x2d605a89f907bf 0x2d605a83df1331) (w 0x22405a83df1431 0x1f74701407180e2 0x1e4c382800a8113 0x2d63de87c10f22)))) (q (q (q (w 0x272432084490111 0x145c05080a3153e 0x11441e0851d0a36 0x22405a8e048113) (w 0x22603887730b0e 0xf7e001886f05e5 0x37cc4e748278d86 0x2d2044c0890fd6)) (q (w 0x2244d38e051c32 0x384405a408980e2 0x1c40448a551c0a 0x182432080168113) (w 0x251c39d87cb0a3e 0x259e446888b1186 0x1a74312809f0e55 0x244414d85910b0a))) (q (q (w 0x32a41e38131123a 0x1d941c68c4f1a46 0xda4353896708fa 0x100c0098015121a) (w 0x190455349678eca 0x1dca50cc51b0a2e 0x1c0450c80b512ce 0x1e4c67486db0e0a)) (q (w 0x1d543bd878f0f22 0x259e3de87c10ea6 0x2b4250cc6af0d2d 0x2d3e5628a4f9956) (w 0x313c0988ca91a46 0x100c3b283c70536 0x2b543f58b9b871a 0x154a632c7e10fd6))))) (q (q (q (q (w 0x5840ae86a70916 0xa7411782cf05a2 0x16d41f382f30002 0x37ce1c684c50b5e) (w 0x14bc09e84a70add 0x22e46f986110b12 0x200c458886f11de 0x7fc40c809107f6)) (q (w 0x1c6438a845d03ee 0x100c4bf83690e3a 0x1f2c28a87890eca 0x100c3b287890f92) (w 0x22944a38abb15aa 0x225457c880711c6 0x22344478b0b1116 0x1fac1818c651112))) (q (q (w 0x42c1dc4c658fc2 0x374400b8df38732 0x31944b34df59452 0x380e05a8e1698cb) (w 0x38166e88df31251 0x20c70bc11d0385 0x31944cc8e051c37 0x38163ac869498cb)) (q (w 0x3844706c0b51c19 0x1c40448c6514aa 0x3841cb892a80e3 0x24aa044c1bd0772) (w 0x386c044810b1ba2 0x348c65482cc8113 0x275459e88a51616 0x100c1c689b30112)))) (q (q (q (w 0x1dba044cdfd0ee6 0x3812070c6af0b2a 0xb362c185810fa2 0x1f2c09a813912b5) (w 0x1d943c48c4f129e 0x2d5c56987e515c2 0x16e44528b0b1a46 0x2b4a4a7c403071a)) (q (w 0x3196570895b8fca 0x32a456e894f1a1d 0xe342dc88a51616 0x16540cf89b30806) (w 0x22945858d231596 0x26cc201838d0b72 0x37ac0c182ec929f 0x224509894f13aa))) (q (q (w 0x2b044d98a61145e 0x60447c407180e2 0x224c57683e3075a 0xda463e88a5114e) (w 0x380c3f089b50f12 0x2264d38403070a 0x229c0c1c36908ad 0x3fc1d682ed95da)) (q (w 0xe144d480891326 0x2e6c56a40898806 0x3ec1d6887b1616 0x1fac3f08abb070a) (w 0xbb2044c08912ce 0x3ec1d648f98806 0x229c5768b28929f 0x28224b3c9970b72))))))))) (q (q (q (q (q (q (q (q (w 0x259c47c894f1652 0x2261c284030112 0x296247cca551c19 0x1f6c61b86091286) (w 0x10042078a6319d2 0x236c453845714b6 0x253c1ae887b15da 0x267470888f913fa)) (q (w 0x2261c2808914ae 0x2c6a4b3c5910eed 0x298407d840305da 0x1c40448ac11366) (w 0x2264d38e0280e3 0xc428480130255 0xf8c0c081bd037e 0x1ef43bd87910f26))) (q (q (w 0x33a43de42ed8f82 0x1fb4044844e94af 0x1f22044c3c1133e 0xa7c38e83c71692) (w 0x37c453a4b9b8eca 0x544d14deb94de 0x1c1437e8a6b016a 0x268e3de87930f82)) (q (w 0x268c2378319076d 0x37f63e087bd0eae 0x4c48f4e0399da 0x1c143c98e05802a) (w 0x33443de80b50dfa 0x380c50d8b8f1446 0x4c0058924971f 0xdf43b94e03802a)))) (q (q (q (w 0x18242d2863e86fb 0x33b41e0837c9c1b 0x2c48f437d971e 0x29e25c7c0150026) (w 0x2432708c7ed0fc2 0x2aac05a80150026 0xc2a70dc7bd0f26 0x1cc12b82d90e5e)) (q (w 0x624179835f00aa 0x23bc41e886d07f6 0xf8c2da861111da 0x224c5cd871518c2) (w 0x348c4408877100e 0x4e409a87c9193e 0x2c2c4e2829d189e 0x21ec5ab87cb0a26))) (q (q (w 0x1e243b2838d129e 0x2a7c05a8dfe9c43 0xbb407989ca9bff 0xe9457688950752) (w 0x37c455f42ed953e 0x32a462789c51572 0x95c17688891a46 0x1d947108dff1412)) (q (w 0xa943b742ed871a 0x165456242a58b4a 0xd7c039830a8753 0x33b41768a5686bf) (w 0x14cc09a882485db 0x10647088a569bff 0x1c4044837d05da 0x59c02a8c668113))))) (q (q (q (q (w 0x6241f342ed82da 0xfec437884105e6 0x2fc41d742f38122 0xf9e3888a1886fb) (w 0x37ea5f8c00b1c15 0x22452687ed11f2 0x1dd2044c0710782 0x342c5694dfb8b2a)) (q (w 0x38862ca8b909c17 0x388e3ff88b7094d 0x105c20a82a300aa 0x348c1e5856f02d2) (w 0x220c58588db1972 0x4f43b5838d10f6 0x2246ea8e0a882b 0x1c643e4407180e2))) (q (q (w 0x1abc3ba40898ec2 0x1dca713c5951c4b 0x300a5fbce1917ee 0x222601c6530d52) (w 0x10245a1c4571686 0xd0c3944e198f12 0x38ae35a87709c53 0xafc36482390cf1)) (q (w 0x32b434a834d0e56 0x1caa716c4a90ca6 0x38be34a8699069a 0x37ea718c393076d) (w 0x1e240444e338d6a 0x2d5c5688ad51c6b 0x1f843f58457114a 0x102456a4e3786d2)))) (q (q (q (w 0x1f843f58e371c73 0x28a271dce271c6f 0x12b433b4e3d8fd6 0x36c3af87b1199a) (w 0x9e41468aa7002e 0x194c1c98e310772 0x38f43f586a90eea 0xf5c06a83b88f63)) (q (w 0xb4414d8b77199b 0x25f45638e3f8d4e 0x35a434d4e418726 0x1a9c168829b07ae) (w 0x1d8c3e48acf0e22 0x38fc56d4d698f12 0x39042978d691322 0x22a446d8b5710ce))) (q (q (w 0x161c1c98457114a 0x1f843f586af0eea 0x1ec471c83691c7a 0x1ec671d87e10fd6) (w 0x35a632986a90cf1 0x38f43d8824b1c61 0x38ee1a582c08f63 0x1ec652987b11c6d)) (q (w 0x1cd2529c10b1249 0x1ec46764bc5978a 0x8e416047b180e2 0x38f61eb834b1c6f) (w 0xb4271fc8db1065 0x296a720c45d160e 0x249a3d8c7eb0f62 0x28f400a800b0026)))))) (q (q (q (q (q (w 0x38640708a469c87 0x39161b487bd19d2 0x2d5c3e58cc71485 0x340c4fd85b9114a) (w 0x390c20487630e0a 0x1dec3c8879319d2 0x391452087c10f7a 0x254c6fa89ce998f)) (q (w 0x1c147024953967a 0x1e4c3c887c1016a 0x273a681ca230f7a 0x16944a94df583f6) (w 0x254e3de8ce90812 0x7a4702c0d5029d 0xa6c722c3d307ae 0x254c454886705a2))) (q (q (w 0xee4125869f006e 0xda471887730ee2 0x28a24a9c7bd0eae 0x22945ab87cb1c1a) (w 0x340c3b189f90b72 0x33a42048953144e 0x1fe24a9c7bd0ef6 0x96c33447f98b4a)) (q (w 0x254e67389529a07 0x331a5c7ca23171d 0x296a4a9cbf712a6 0x254c3b98cc78b4a) (w 0x28d46fe844e92a7 0x32ec0df444f942e 0x4411c812707ae 0xdc38582930a12)))) (q (q (q (w 0xee43c887930ce6 0xe4c3e087bd1c62 0x16945384cbb8ee2 0x37f465d4e0d8ee6) (w 0x28a2227c953089e 0x1c422787730b4a 0x1a8c334444f8f62 0x38e422b47b18c92)) (q (w 0x254e58d8aed114e 0x32ee20884130ffd 0x22026fec25717fd 0x254c52d4e3990ae) (w 0x1f843f580fb06d2 0x2e9c22c495399da 0x39266068b1a9c8f 0x296a152c2a51589))) (q (q (w 0x97c5ff4d3d9a7a 0x39367248a5d1c97 0x229c22b840914ad 0xda407d8b1b15da) (w 0x33ba69ec9531a7a 0x15a45c487d904be 0x10c02081689713 0x148c463881919df)) (q (w 0x16242978cc909ca 0x143c3888b89054a 0x1ee436d873b0e6a 0x1004204840519d2) (w 0x2bf446188a708ae 0x22045768cb911ae 0xda407d8b1b1106 0x13c44bc42a58d3e))))) (q (q (q (q (w 0xc2c652873b08ae 0x21dc57e88c3114e 0x1bac4408aed100e 0x97c47c89fd1926) (w 0x7fc152896514ba 0x1a7c35a8e4d03ee 0x254c07d83691a7a 0x259612b8d98854b)) (q (w 0x115a5c4c00b1c0d 0x10247234ca5974e 0x2f8c4d14d3d9636 0x381e34e8aae9b33) (w 0x361c044829b0a32 0x10045ab8d8f0e56 0x21ec1a9837106f2 0x97c1d7846f08d6))) (q (q (w 0xe1c70d8e4309c2 0x1dec3c7879319d2 0x23e437e87050ea6 0x1ad43e089a30f7a) (w 0x254c07d8d990d3e 0x380e5358e029b33 0x386e14d813107b5 0x1ef436d8b4d19d1)) (q (w 0x254c7154e478f82 0x391c3fc87729c9b 0x1bac56747f98d3e 0x230c3fc87709c8f) (w 0x39344b283b31102 0x3ec4a982a51b32 0x38043b947f997ee 0x254c6cc87f906c2)))) (q (q (q (w 0x2fa2152cbf7054a 0x1fe6237846b0866 0x235c1d7874f1991 0x19ac4828903110a) (w 0x1c4152844e92a7 0x1dcc2d28aba80e3 0x389c55c42a59c3a 0x2fde2048b3c889f)) (q (w 0xeaa42cc00b10b1 0x1c41524d99974e 0xa965b1873480e3 0x2d8e04f80950701) (w 0xb44323829b0d2d 0x12145bc4e018cd2 0x123c35586769c3b 0x1c5436e87349c9b))) (q (q (w 0x1b7432586689c9f 0x1c643b087c69ca3 0x395642f82aa9ca7 0xda458d84091949) (w 0x395e1c3894e994b 0x2b2a72cc5a51a1d 0x16947124e5b9c4e 0x386472fcadd1cbb)) (q (w 0x1f0c69b8a770fe2 0x34dc1b48dd49a6f 0x33dc1694c6598ca 0x29846328e0a99ef) (w 0x16944f7407180e2 0x1fac4f74c658ee6 0x102471a4c6598ca 0x5400988f29a6f))))))) (q (q (q (q (q (q (w 0x3ec69e4dd58016 0x398614383be9a7b 0x3752731c7110d2d 0x31944fa4dd593d2) (w 0x1214457407180e2 0x1fda632ce510cde 0x1c743e44e65890e 0x39a63c4841b1ccf)) (q (w 0x39ae23b84791661 0x39b628a85130f8d 0x1f2a737c84d0405 0x1532738c1cb039a) (w 0x59a739c5310b5e 0x1efa73ac1f703ae 0x101422b4e778e02 0x101c22c4e7986ae))) (q (q (w 0x1aac7164e7b83ee 0x11dc239854e9c5b 0x39fe73986109cfb 0x3a063fe88eb0bbd) (w 0x13b62a684ed0a9d 0x199439a4e83915e 0xd6419b833b05a2 0x11fc240875e8ccb)) (q (w 0x139c27285529d0b 0x143c28a873889cf 0x28341448ace9d0f 0x206c38b8cf89d13) (w 0xb5a38bc7f70ff6 0x3a02745c2d1003a 0x39cc2a68e8189da 0xa6c12582d09d1b)))) (q (q (q (w 0x1e443c98e149d1f 0x8b41554e15934e 0x1540ff816c9d23 0x94612886689d27) (w 0x206a74aca9b19f1 0x27fa74bc421083e 0xf5274cc36106d2 0x268c4ff4e9b8262)) (q (w 0x1e443c98e029347 0x269c0058e149d3b 0x216270ac7930f22 0x147c31e4859953e) (w 0x3a8620481829d3f 0x24aa751c6090f95 0x2acc00a800b0026 0x1cec19c87f49d4b))) (q (q (w 0x1ba44574ea78e6a 0xf22632ce5118ca 0x96403c4417882e 0xb5a754c3070612) (w 0x3a3c34b4e1b9c36 0xb6411682d69d1f 0x1e3427688c49d57 0xb62756c7470f16)) (q (w 0x19f2757c05304c2 0x12943444eb18cae 0x3ad632b84809d67 0xf2275bc1ff0ffd) (w 0xb425c2c3c7170a 0x330275cc24d053a 0x3ae43fd8cc180a6 0x3af611c83d29d77))))) (q (q (q (q (w 0x18fa75fc53b0ebd 0x7fc724458f8b1e 0x2a344c18b789d83 0x28045bc4ec39552) (w 0x2de24acca0512b2 0x942500ccef1cfa 0x145439942518c9a 0x327c4b04a058a1e)) (q (w 0x3b1e1cc89269d8b 0x9e4478810b1371 0x30f41db828d0512 0x1bb43d34ec98726) (w 0x47400b4ecb8baa 0xf8a766c9cf0216 0x23042ee41cf839e 0x23060ff845e8bbb))) (q (q (w 0x2a245bc4ecf86ce 0x2a645bc4ed192fe 0xaac1694ed3931e 0x121c1308cea9dab) (w 0x2de2675c8fd15f2 0x1e042ea81f70676 0x1ebc22f84570efe 0x1a5a76bcecf0f52)) (q (w 0x206a76cc65b0576 0x104422b4edb90da 0x104c22c435786ae 0x3b761ab8b7903ee) (w 0x22bc74b8e6716f1 0x163e30c858e9d2f 0x3b7e4a889c316f1 0x193667c864d0ff5)))) (q (q (q (w 0x3b86085811d1145 0x105e1c68139082d 0xf8a65ec38d1979 0x1e0c59a4ee3838e) (w 0x47408589369dcb 0x101c77184589dcf 0x3ba63258d029dc7 0x1cd276ececf1db9)) (q (w 0x208a76bc3691dae 0x18443e5482386f2 0x274c08589109dd7 0x3bbe2548ac49ddb) (w 0x38d2768caa51da1 0xe3420c8ca91692 0xefc073854e9de3 0x19bc333824b0e96))) (q (q (w 0x28b2779c8d311fe 0x1f9c2354ef58d5e 0x9d45294ef7886a 0xe4c71883b9006e) (w 0x3be63f3877094a7 0x2d2a6c5c5891b15 0xe4c1dd4b4b86d2 0x3bf608583bc9df7)) (q (w 0x2eca77fc7e519b1 0x4744934bb38b12 0x4747764f01937a 0x37cc4784eed93a6) (w 0x1fbc66c4f039372 0x3c1e471888e9e0b 0x163a784c6b51841 0x210c462458f8fca)))))) (q (q (q (q (q (w 0xf8c3608f0b8312 0x3c361f180cf07c2 0x38c41dc82751d99 0xafa787c393141a) (w 0x1a6434a8f11869a 0x3c5637a8d029e27 0x3c5e72b8b1d17d5 0x3c663d48b1d0755)) (q (w 0x1cca78dc6e704be 0x1ea278ec7a916ca 0x3b5a78fcafd1276 0x2bcc46188a71272) (w 0x97c649888115da 0x2d9439a4ed78dce 0x1eba790cc6d16cb 0x1e044624f2396da))) (q (q (w 0x3c9e3d3877f1e4b 0x124c33d87590ac5 0xe3c1c887f69e53 0xd843758d4e9e57) (w 0x4dc5814f2d84b6 0xe4c1eb413b8276 0x1b8e3718ee89e5f 0x5b2774c7490f91)) (q (w 0x373a078c05301e2 0x373e31f86450c3a 0x27d2798c8571119 0x38f45aa4f338d76) (w 0xb2c39886869c7b 0x1cc6324866b0cce 0x336a4a9c25f12a5 0x205440d4f358536)))) (q (q (q (w 0x6ac0d681d100f6 0x306660c83ae9e6f 0x97c4a9874d0e96 0x30761cd8c1c92a7) (w 0xa6c200839307a5 0x8a4343845d1492 0x20dc5858b111152 0x1d8438c83691066)) (q (w 0x1a1c42b88aa9067 0x100414d8f3988ba 0x3cee1c98b5507ae 0x1d84151840f1e71) (w 0x1cc424184ba9e73 0x1a1439c84a30a3e 0x22ac58888fd1186 0x14432488a5114e))) (q (q (w 0x3cec09881631696 0x29243b080f51066 0xda432487191e72 0x392c517473183f6) (w 0x1ad456e8ad90e62 0x2b840fd83690d5e 0x1db43f787e514ee 0x2b4c07a869f1c16)) (q (w 0x20ce13d8ba08e63 0x382e1c2840f0791 0xbfa398c7311e65 0x3c1c4a14e4b8482) (w 0x6441fc4f079a46 0xe846db4f338746 0x7400f8c189b6f 0xebc0138cc89833))))) (q (q (q (q (w 0x5b441a8aed15f2 0x392a60cc0f71832 0x746fc4e4b868a 0x37e607b8bff08be) (w 0x3ce61a5834d0fb1 0xf1a5a0c58b1681 0x294c4ff4f3b9616 0x11645d38e5694a7)) (q (w 0x17646978ee49e7b 0x230c4554d2f81ea 0x3d061db8a249e7f 0x5f40bd820f0259) (w 0x28cc3c18a48825b 0x3d1624f847a9e87 0x158a7a3c283077d 0x33fc22f4f498b3e))) (q (q (w 0x3d2e329869899ff 0x351c1cc83971e89 0x2c1c16b4f458776 0x9dc14584dc960f) (w 0x3d3e3f087729e9b 0x1ef27a8c59f0ee5 0x2227a9c5ef0fd6 0x1f843ec4b499692)) (q (w 0x3d5e3f087709eab 0x3d666548b0d08b9 0x1d7a68dc4931a35 0xe5c6924f5b8f1e) (w 0xf2c79886869ebb 0x3cc635282a30e32 0x3d7e2b68e3f02cd 0xda42078d1118f9)))) (q (q (q (w 0x3d8e3f58d0a9ec3 0x7ec2a688d102cd 0x254e07d895291a3 0x3472679c80719e5) (w 0xd745874d1d8fd6 0x3d9e07d8c6a9ecb 0x23727b4c7eb1625 0x15347b5c56b15f2)) (q (w 0x1fb46734f6d8a5e 0x8541bd846e9edf 0x4a4003812e9ee3 0x4be2d58c0a8253) (w 0x1dc27b9cf6314b5 0x23e44fe4f758d3e 0x27f62cf8d0e91f3 0x1cd2590c3851641))) (q (q (w 0x2e9c1d64f778dd6 0x3dee35887709ef3 0x3c4a7bec6bb0ee1 0x97c3d84f7f8472) (w 0x3e061998c8c8f63 0x157a63bc49518ed 0xbc0bd4f83892a 0xee27c2c1190ac6)) (q (w 0x22b422b4f878226 0x3e2e3c38b789f13 0x3e36208835b08b9 0x15aa7c7c27f1ad1) (w 0x1e147c54f918a5e 0x3e3e3808f8e9f17 0x3e4e40c881300f1 0xeda7cac5950955)))))))) (q (q (q (q (q (q (q (w 0x7b40a54f9784f6 0x160c2c08d630eba 0x7ac06a814c9ac7 0x11a27ccc5810afa) (w 0x10d43f3820717d2 0x36c41ea4ef79dee 0x3e6e3f387729b63 0x298c7cec7191e41)) (q (w 0xda434f8d0b0fca 0x31b42078b169f3f 0x3e8e3a487a69f43 0x2a6c7d2ccbb08b1) (w 0xecc1d580f702be 0x57c3fd8fa49f4f 0x39c422c415f81d2 0x1d0c54d87ff1976))) (q (q (w 0x974127815f075a 0x221476783571f4e 0x24cc49f8b57115a 0x1cec0ff852282bf) (w 0x1b9c7cf4fa588be 0x1aec52f8a5d13be 0x3dcc5308e5d0d6a 0x46c1448f4494bb)) (q (w 0x37363508dcc94bf 0x1a843b087191a2d 0x1d743ea83d49a2f 0x1f560a38cf50b06) (w 0x2ee27b9c5910ee9 0xd3c2254f9f8b2a 0x1ac434d4fa78fa6 0x3eae5ab80889f53)))) (q (q (q (w 0x3ebe6368fad9266 0xb827d8c6a10cd1 0xb8a7d9c6b704fe 0x35aa7dac02b006e) (w 0x207c1d64fb796ae 0x1c545bc481f8766 0x1dfc3d44fb98e3a 0xd6c6f08b791f77)) (q (w 0x3eee36f8fba9f7b 0x3efe352871b0e71 0x92c7e0c0e70765 0x3f0e2498c830ace) (w 0x293452e8c2114b5 0xb4252eca5b0fde 0x3c7a610c6a704be 0x317612f866f18ba))) (q (q (w 0x1dca7e2c0e702fd 0x1a9c76b4a5d94ba 0x3f1e3708cf89daf 0x1eac4a787471671) (w 0x2f3259cc0fb189a 0x24fc49c888511a6 0x297259cc0fb1672 0x1bbc3d74a5d998e)) (q (w 0x349e69387ae998f 0x36c60ee81e11b61 0x31c6373825f18e1 0x2bb447e8dbb0755) (w 0x1b9c12f8d5110ca 0x2a6c07483ac9f93 0x3f2e40d87ff0fee 0xecc1d580f71535))))) (q (q (q (q (w 0x346668c83b29f9b 0x2c4a7e7c4131f95 0xda45c34fd18fce 0x3f4e2078f610e32) (w 0xeaa7eac6a90ee9 0x1eaa7ebc3c70592 0x1adc3ba4fd98f02 0x3f763f28cd49fb7)) (q (w 0x21927efc8db1af1 0x3f5c22b4fe1926a 0xe1445688851122 0x3d861c28f609faf) (w 0x3f8e04487190549 0x2de27f2c7490f51 0x3e43fb4fe78b9e 0x3fae0b48fe981d6))) (q (q (w 0x1f227f6c7e50eed 0x4845b942a5854a 0x15842de86249fdf 0x2d045b38f9903d6) (w 0x15ba2dec5350b16 0x16947f646258e9e 0x3e6431585609fdb 0xe5c1cc8a508c57)) (q (w 0x5340f487da94a3 0x15f42c187550a7a 0x17c457245838c32 0x120c02884be9f33) (w 0x3fce0f5814c9fe3 0x2c0a165c2cb02d1 0x348a7fac29f053a 0x1f943b94887910e)))) (q (q (q (w 0xdb43768de09fef 0x13cc35f85dc9bc3 0x1eac6b587c90b5e 0x3cc49a894718da) (w 0x348c63588891116 0xe143b2877d027a 0x3fee3f28f7c9ff3 0xe1407d8b3f129d)) (q (w 0x31b259fc589027a 0x1a847f149019202 0x16443f287789ffb 0x1dfc37287a88ef3) (w 0x14d42c585609fff 0x400e3f38f7ca003 0x11ac2348db118e9 0x8442374c75886a))) (q (q (w 0x32b47888dc89b63 0x81c0524cad8ca6 0x9543fd4f11842a 0x401e07683aca00b) (w 0x9541338a9b0fee 0xcbc1958686a013 0x39c2418c08a017 0x5f2604c5610abe)) (q (w 0x10dc3ec500d8286 0x22c4244500f8e4a 0x3f1a808c4ef0fe6 0x1fec3d485d30bb6) (w 0x3f43a48389189a 0x3f1e1d983ab01da 0x33e47ecc5d31fb1 0x40566a18beca027)))))) (q (q (q (q (q (w 0x16360a3858d16cd 0xf625b3c1411749 0x361c0528ba58286 0x1a1a1bdc37b06e6) (w 0x192c32650178e32 0x1dfc37087a88c9b 0xe2c07483aea033 0x34ec3d3501b84be)) (q (w 0xb2e16583caa03b 0x407e009800b0249 0x16142be85930299 0x11fc23e891d0c32) (w 0x40862708013002a 0x408e6548d231361 0x3afa5dec2791779 0xd2c1244ebf8f32))) (q (q (w 0x1e7c7525025868e 0x3a8c2e550278f2a 0x20b22e5c52d0e8e 0x1ac43ba482d83b6) (w 0x27264e48b889d47 0x2bb449a8fa30755 0x3e8e1ca83f89713 0x333615a83931999)) (q (w 0x12c3588bb516ed 0x40a615a839307ae 0x15e47d487d3168d 0xf5c1e98ccd2052) (w 0x3dec15a8d890726 0x1a622bcc6b10eea 0x194c142827308fa 0xf4c3e9872a968f)))) (q (q (q (w 0xdfa666c75b0cb2 0x11f47d3827d012a 0x40a61ce839b08c2 0x37c66686d30e55) (w 0xf4c1a787d307ae 0xad47bd80df873e 0xa5c1a08db88da7 0x12c432982e305ca)) (q (w 0x7a43698fa90d2e 0x441cf83d707a6 0xad46c48007001a 0xa5e2bc86b10eea) (w 0x360c3ad85ab16ed 0x1b4e15a86b10d2e 0x36e67bd82b51999 0xb8c172902916ed))) (q (q (w 0x1a6402784b10b56 0x3dec15a834f1b72 0x36e635887750da6 0x28a407986eb12dd) (w 0x26b45068ad3159e 0xdfc3f68c89139e 0x53c125827d012a 0x397417182e518aa)) (q (w 0x11f452e84b10b56 0x1d6c1ce839b0d32 0x1b4c6dc83d307b2 0x1dd42bc8e27052e) (w 0xa5e15a86b11ef6 0x15e617080bf05c5 0x1b4e00380110529 0x315634c8ccd0d35))))) (q (q (q (q (w 0x11f2644c6270c79 0x17646c54ccd873a 0x5e4015817c9b73 0xaec1eb46318c62) (w 0x31ec3d55029873a 0x1f6a63dc38d1952 0x159a815c6170f32 0x53a816c1150b42)) (q (w 0x1b417341e383c6 0x161c5dc502f8d76 0x40ce2c48ac4a063 0x1a1a81ac9ad1576) (w 0x2c4481bc6490d42 0x40ee38c90399266 0x1f5a0f0c1e10fb5 0x1fc281ec51d0a36))) (q (q (w 0x1d8481d503f8b4a 0x27ea820c7a72077 0x40fc3b850438dde 0x1d846e6503f8eea) (w 0x1b9c3be9040a08b 0x3ec63248fb0a083 0x33b456950478dce 0x157c087847aa093)) (q (w 0xd44788504b8ac2 0x23f47d8504d88ce 0x41467888466a09f 0x414e3738901208d) (w 0x407646b89392039 0x415653783651415 0x1ef282bc5010941 0xa041df50598b9a)))) (q (q (q (w 0x41763ca8fa2a0b7 0x417e486810b13a1 0x36ba830cc2315a9 0x419607a90638bb2) (w 0x92c1418fb1159d 0xdc1388f02a0cf 0xe5441983b9076e 0x41a63738f209e07)) (q (w 0x416a301c4df0c05 0xe5c5e1505b823a 0x37cc82d891d1787 0x416c5e18016a0d7) (w 0x1a84834506d9be6 0x41c62979064a0df 0x3ff63be86e71ff9 0x40da295c4fd0a55))) (q (q (w 0x41ce1e98b110536 0x3ff439a8401122e 0x1d8438c86e70d42 0x41be38c906ea0eb) (w 0x31b20f1c0dd03c5 0x2f8c56950778dde 0x241e4838734a0f3 0xb9a661c39d1985)) (q (w 0x1761bb805d04fa 0xb92692c39d1a49 0x411a83dc2e1005a 0xf4a83ec6e71e3e) (w 0xdfa83fc2b1088a 0x2e0a2bcc2e10af2 0xe6477e508183c6 0x12c02683d69dfb))))))) (q (q (q (q (q (q (w 0x24d42e687aea107 0x9c4140847ea10b 0x352629c8d49210f 0xf62844c2650761) (w 0x3ec2845c04b009a 0x344e37582651a26 0x1eea301c4d50c05 0xd3c394908d8d92)) (q (w 0x423e3c787db0fae 0x11bc23484371e21 0x274408e905e886f 0xf5c0f483d2a0bf) (w 0x42460c881c083d3 0x161629e81490b09 0x411a692c0111a49 0x194c16250938496))) (q (q (w 0xe4173867b067e 0xb9e004802b1f6a 0x11a423583731e21 0x9943758fb086e7) (w 0xf4c3ae857ca12b 0x426671389eca12f 0xe6c14c81e307a9 0xac421d83d28533)) (q (w 0x420c5bb509b8736 0x10a43ca829896ef 0x1d2c591867a8533 0x1be43dd4b238c8e) (w 0x3d2e3568f4aa13b 0x31e624986b918f1 0x370a032c6b900c9 0xe6c1e94dc384fa)))) (q (q (q (w 0x1c04193509f8852 0x120c07d8bb2a143 0x142c0d98198a147 0xc3418a83f9018e) (w 0x1f4003803b005a 0x18ec10b860680fb 0x181e39485290c86 0x23da852c6e718b9)) (q (w 0x429e6f98bc320b6 0x2adc00a801311ed 0x17842f68014a153 0x1e0c2018c7aa157) (w 0x355e6ab89c498f7 0x31aa856c6fd0f75 0x30403750af8806 0x19a407b9010a163))) (q (q (w 0x23f469a901b0cd6 0x8ac1e5888915da 0x2a645188295070a 0x27dc56d824b131e) (w 0x42ce17e83fca023 0x42d608b82810775 0xb4285bcb3111f5 0x21a41d550b990d6)) (q (w 0x2b6a85dc2d110d3 0x176446850bd8d6a 0x100c443816691a3 0x224442a4887871a) (w 0xf2a85fcd2310ab 0xdf61c280fb06fa 0x4306352836905a1 0x31ba861c2410581))))) (q (q (q (q (w 0x2c8544c6f80fe 0x64447b50a9956e 0x43160e181bd0106 0x24c2255c04f0955) (w 0x140c01a4931809e 0x140e0278f94806b 0x409a528c39514a1 0x29545f84f958f3a)) (q (w 0x1c8632c872097e3 0x3b9a6eec7971bb9 0x194c7264ee78242 0x370e1bb8dc29c9b) (w 0x34b26ffc3911bfd 0x1aac65650278fca 0x3efe1ac8fbe995b 0x2d1a692c00f1a49))) (q (q (w 0x420c5e74b478d5a 0x371e1d08dc6979f 0x1c26f4c9551bd1 0x271c76f50c7858e) (w 0x3b4e55a8ed29dbf 0x31c27aec0111eb9 0x366c6e74c718d4a 0x36862898da09b37)) (q (w 0x3cc209dc0430275 0x1da45734dcf8eca 0x3cc60228ff495cf 0x172a7dcc5151f71) (w 0x1a9c33245cb8e82 0x1c5e28a87168ccb 0x3a9a746c5131d19 0x39b474b4ea79d0e)))) (q (q (q (w 0x3ef61b68fbc9d2f 0x1c3a211ce6d0845 0x2fc2384c70909aa 0x1c3e3cd87970f32) (w 0x3d723ccc0eb1bfd 0x1a9c7e44dff801e 0x234607a88d09ebb 0x181a746ce7d1d19)) (q (w 0x1147534607812e 0x3a5e3b28e969d4f 0x2f027e4c7590ced 0xa6c7314bc18326) (w 0x34d471c86889cc7 0x38e632487690546 0x2412705c7651c15 0x1a8c71c4ff59122))) (q (q (w 0x196c1378d6c9c73 0x1e6c52e4d6d8742 0x432620084030fb6 0x432e13a82871255) (w 0x802866c7151d19 0x72414f884d909a 0x2c2c1c28c6b078e 0x1fea867cafb10f6)) (q (w 0x1e82868c25d049e 0x1e8674284dd09b6 0xf4c12483470895 0x3edc45250d383d2) (w 0x2b6c2078a449f6f 0xfec418813ea1ab 0x20fe367883e9063 0x1e7c86bc19307f1)))))) (q (q (q (q (q (w 0x436e17b831ca1b3 0xb6250fc79d143d 0x1540b550dd90d6 0x3b1e1cb8ec6a1bf) (w 0x6fa870c083064d 0x98c54d50e38326 0xedc1cb8f00a1cb 0x14b42a650e7877e)) (q (w 0x295a875c75f21d3 0x1c645e250ed8bee 0x43c621583f4a1df 0x2a3a879c7ed0f79) (w 0x3e46754a8f885e 0x43d607d854c99d7 0x64c3cf8b251865 0x1c043c987be964b))) (q (q (w 0x43de07e8a9a9867 0xeb287cc3950771 0x43ee5768935189a 0x37ba6bbc4d51aed) (w 0x1f945214def8832 0x1f9453850fd9496 0x1f944bf50ff94f2 0x1cf43d45101931e)) (q (w 0x44163f28a14a207 0x441e3dd85050f79 0x2c82884c7e10f1e 0x2ffa885c457174e) (w 0x29f2886c0f303f6 0x8e412082b91bce 0x12342fd855e8573 0x27bc8528a2894fb)))) (q (q (q (w 0x19ba887cad3159e 0x2a0c22651118dce 0xe147fa8ca8a227 0x292456e866f1feb) (w 0x27ca88aca2f15b2 0x2b5a88bc9f10d42 0x445e88b86a70d4a 0x29ca889c3412225)) (q (w 0x28ac5228ad71ec2 0x19743ce875e9ec3 0x2c941d08a7d002a 0x5253ec00f0012) (w 0x9d459651198e06 0x8e46f380a4a237 0x4454b8b770876 0x447617c83a1001e))) (q (q (w 0x447e38286fd0029 0x2c943ca85fd0f7e 0x2b32890c00f0012 0x2b2c5638ac920a6) (w 0xd3c18d86d8a247 0x794625844d204a 0x30ec32e8a1f0f3a 0x21403f801517ae)) (q (w 0x3c0048b250742 0xe14691512585f2 0x290c8858a70a24f 0x442e56789ef1452) (w 0x29f288cc6fb2231 0x27ba894c5350b16 0x10a43f8512b86d2 0x2b72896cb131526))))) (q (q (q (q (w 0x27d45248ad91a9e 0x115c5c488a6a25f 0x276c6a78a2c9713 0x44bc5c48a2b142e) (w 0x44c61b489da9713 0xeac1c28d451489 0x44ce3d7893f110a 0x44c4899836913e9)) (q (w 0x31c25c4d1171712 0x29d43be808916b2 0x29dc53c8a7313c2 0x1df40444b599436) (w 0x23f46388adb226b 0x60c45288a716ae 0x3fde2ce8ff6a26f 0x44e613b91190649))) (q (q (w 0x44ee2ad85570385 0x2f9435784ab0976 0x44f605280bf018a 0x3c18e902517a2) (w 0x44941fe81e52252 0xe8417c875507ee 0x44fe2cf8a7d0eb2 0x130c25d86af0955)) (q (w 0x2f441a0913ca283 0x1a5c255513d8b3e 0x3ff44f95143895e 0x24828a2c9f113ee) (w 0x26527c4c73b1f12 0x27d44fb89dd1ff2 0x44c41b489e713c6 0x17c48168b591f12)))) (q (q (q (w 0x30ec2958c4b2246 0x1b6c200854317ae 0x34d4523502d8a3e 0x373a8a3cad7145a) (w 0x290c324813d070a 0x2b3c4d68a2915a2 0xe1432490b69b9f 0x2b1c56490470eca)) (q (w 0x1df46e78a41144e 0x192409e90109b9f 0x26d456f876b0546 0x40465258adb159a) (w 0x27bc8088dcf15a5 0xda48974dcf8496 0x3fd4638512f94ee 0x452650d8a73146a))) (q (q (w 0x2b448a483691f11 0x373c21789ef225e 0x10042a1815102ee 0x44b488e41518496) (w 0x1a7c8168c6f02a2 0x1b248a184bf0d3a 0x450428f84fd002a 0x44e488d852d2242)) (q (w 0x1d645f38009164a 0x1b6c89f82390496 0xff40f2913d0646 0x449489d800f2252) (w 0xe8417c875507ee 0x29d20a8c59f14fa 0x22a422b4177a292 0x3e261b482d910ce)))))))))) (q (q (q (q (q (w 0x44b688b840114e2 0x40b688b80c12059 0x41028a1c5f10c79 0x1a46e7514b8546) (w 0x150c896842917ae 0x450c88b80510a5a 0x44ec0a8902d0c4e 0x44fc125913d0646)) (q (w 0x794892913917ce 0x1d5417c83f707fa 0x446c890912914fa 0x3c0048b250742) (w 0x189c8a189ef0b3e 0xc8c89d8151205a 0x2f9c89f824b227a 0xff40f291252272))) (q (q (w 0x29f43aa82f907ee 0x446c89091290b3e 0x3c0048b250742 0xe1440688fa8a5b) (w 0x27cc4ee8995208e 0x276c4f689f113ea 0x44bc7c481769b9f 0x10bc21f80691b9e)) (q (w 0x448488b852d1876 0x2c9489c84012236 0x44fc1258be70012 0x79489e83230db6) (w 0x4494007912907fa 0x167c53e875507ee 0x54402882f90742 0x27f4497869682a3)))) (q (q (q (w 0x44c47fe452d8d5e 0x40447b08c5d1dea 0x2d6488e8dcf222a 0x10042a187f10426) (w 0x44e488b86db0496 0x159c2418009164a 0x2f9423181b3035e 0x44f4191852d02a2)) (q (w 0x8e489483fd03ca 0x1d648928be7227e 0x167c53e875507ee 0xe8488d912105f2) (w 0x445c8874b59801e 0x44e48908b591fee 0x446c5f38009164a 0x6cc0d785670906))) (q (q (w 0x44f4191852d02a2 0x4494007912903ca 0x1d641fb913f0472 0x167c53e875507fa) (w 0x167c3b983a105f2 0x27dc82989f282a3 0x29ca0d7c9f113ea 0x25141b488fd208e)) (q (w 0x14b63be80891fc6 0x14b453c91371461 0x1b6c12586688a5b 0x30b253ec323063a) (w 0x2d660078d6f06ee 0x371a157c2af1ad9 0x245928085224a 0x24d464e4c2d801e))))) (q (q (q (q (w 0x1a9c0c188a711fa 0x39c2e681c29adb 0x24d469a87a71b9f 0x35b453c4f8995da) (w 0x395465d501195b6 0xa6c32382489cab 0x3652816c2d10cd2 0x383a887cc971702)) (q (w 0x1d7c2a08e0f8b2a 0x1eec3e9872d222b 0x17fc25080150db2 0x2459291390022) (w 0x31405f823f02a2 0xe841fb83410702 0x2a0c3ca832504de 0xbe40078c2d0646))) (q (q (w 0x1caa88ec7950f7e 0x35cc3e551218686 0x2c2c5ab8e0b1ae7 0x1e743cd872aa24b) (w 0x130c2d58b768e57 0x444c89084d50942 0x2c9461691390022 0xfdc0a8800f0012)) (q (w 0xe8417c83430e56 0x44a47f68ad2a253 0xe0404a80bf018a 0x1a5c34c83430952) (w 0x2a0c11f82390d5e 0x9bc88e800f0646 0x44a661682f9064a 0xfdc5248401221d)))) (q (q (q (w 0x1cb4395912d9526 0xd0e56e83530686 0x443a896c79b2259 0x17d431e510f881e) (w 0x36845658ad30b22 0x29c062801509c6 0xfdc62586d917a2 0xa843bd87850c12)) (q (w 0x2d5c81b80890f9a 0x2a544c5823f1622 0x443c52487610e32 0x29dc1d0912d15c2) (w 0x28bc13789f51506 0x2c9489c8ad904ea 0xc8c1a9800f0012 0x30b417c83250496))) (w 0x2277 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,123156175143044),(26,108312365498509),(43,1188963496839159812),(44,1188972292932182020),(46,1044930232648343685),(50,125905424138373),(53,1044931881915957393),(55,756688309946753156),(56,66498742336053757865033852),(62,22838394147670992534588661047346903572227323732101),(67,463041867043928677747883294852),(68,1720444884832018494),(72,14942214005766452543494),(90,9445872497405120061573),(105,130869245464505973024653331),(111,9482702941203526369427),(112,17181761751),(120,84628054184646193965113349),(129,1703885825068828578298268649308164),(148,954862087519273109),(150,4381525415372725074774249677324420),(151,16980123801),(157,1764762774112797123438590556241924),(159,10256777044239291965458),(162,8302007728899599098009),(165,968378385771675807),(166,819742003801809042),(167,963857191877664914),(168,7859240819739455676573),(175,518611431156617652406650584539707562205190),(187,4665518767532953097974909158015017),(193,175926223028265),(203,75565944242085207345250436),(215,76776087740495372103254052),(231,94905178124557991190716439),(240,9445881521095975379103),(241,117658147291287),(244,100617260679327),(273,1008911880453062808),(276,108210298408848792945614889),(280,88255274428408691668852740),(283,124825206662251983023669283),(296,13134568226422339739683),(309,11419197076555677939049360733958707010131013451780),(310,995382389537726610),(328,1026919682631073957),(331,127005875314844),(332,9335016377732713341080),(338,314473646569911892749278756912),(339,10846928735012546469922),(340,10847144907794660253730),(341,10847144912193109418018),(343,1040434329870999715),(345,9408884439714182324393),(348,38385637032569177014461660525797548166),(351,819750800968704162),(352,1035923583082487970),(353,1035927981531660455),(354,1035927981531652258),(357,421996660355358394052522362193109764456468),(358,636378257774015594384877731990),(371,70126146966182303028650117),(374,3122224120148755144278218918196238449356472324),(377,15768827496442123310264593983873584913044992463107832351424518),(384,128655344099495),(417,2810219243176733063176940922396941588218847268),(427,1441221704109383721),(431,90673421170501635002310673),(441,77378853383193828546289798),(445,510089633608678640147733094534),(446,292179540974397115527594188822),(468,15034163286),(488,104465887019143),(495,2150098839976533167854894152990724),(499,127008760971375),(506,104466155389082),(509,14794640053176776130566),(511,41542959220268933917647492475379703954),(522,420603628787006256175701531918310716899334),(523,11437512782895235981337),(529,34897455101275552323140190044093742336648392548358),(530,311984466277949303550063656966),(539,77380661222661496975368326),(551,127007820791892),(566,9445881489759692783776),(568,89070240825411),(573,887298196832829572),(574,109412279795844),(575,950348591616016516),(576,1022406185653944452),(580,1459212463857246212),(581,1459221259950268420),(592,1026937276964839556),(594,21878194247),(595,21878325319),(597,15436792007),(608,127557846032520),(614,14942340130748496445506),(616,923326993851793540),(621,986377388634980484),(622,1058434982672908420),(624,128657491853447),(627,12544182333624384331796),(630,12544182333624451440660),(636,70126110225840184721735812),(639,1153060609606656197),(641,15436816583),(643,995408229403304106),(657,184723389906960),(661,130307161989264),(662,345764771684221689079346646056803653460004),(672,981902380739747986),(700,70124781871093701105991844),(705,633902377437122862257838407832),(706,999917328065290387),(710,968391031162069145),(711,1148541614803312800),(732,1441187619047579689),(733,129661795582611912733114394),(734,76775054655265005635027096),(736,1153061707172241598),(741,945861755995310209767865737278),(750,262471399174598936929398964252),(769,1058469072567173276),(771,5192920852556431697869021516562577),(776,1576312102422495262),(777,1576329145188302878),(778,1576329145188270110),(785,1008928926708973726),(786,103367511405016790554009622),(787,1144036915530088606),(789,42706013458937791491478316401236033688),(792,77681785949494568201404549),(806,2048768509300306193827614299308036),(808,2150187987981889633573664434176034),(815,1053968771944571042),(818,111232096331939019871346729),(867,124826092376219787239112746),(873,1026919682362613907),(881,13134563722822712401961),(900,138554371768492),(903,140204578537530),(907,18444864046566870888793636277804122116),(911,13503584176538450182190),(912,1148547113166889158),(915,139654017663206),(916,131407344877742),(917,138004749836462),(918,139654017630382),(920,9298208420038216753177),(936,15643388478538002350130),(956,140202833797289),(972,15237393441090730926099),(976,628949709146599426510627586180),(984,13134568225872584024105),(998,1720444884026638398),(999,103367511432038939215175702),(1002,77682892722613246647263385),(1017,14351864145614343290884),(1018,24483625881570601938845702),(1019,14499438098204019703812),(1020,77378853383189980524052614),(1021,14647012050793696116740),(1022,14794766178158820032578),(1023,14610172612439680614406),(1024,15089733908562725355524),(1025,15089787958356128956422),(1026,93394131737694472273362980),(1027,3481897),(1028,3514653),(1029,3547417),(1030,15237402452140222726169),(1032,3252489),(1034,3219725),(1035,3350797),(1036,14351918195407746891782),(1037,14462598659850004201478),(1038,129660319644891343849947155),(1039,119997251088368065889599494),(1040,127242468005662085500534803),(1041,8707732492637753811089),(1042,124824616366432827151122451),(1043,2251510887994791519974630409420804),(1044,13134550211474074476585),(1045,126035018195834416413818922),(1046,7600855791170697257094),(1047,3252503),(1048,1744480360882367976155257424183302),(1049,102816485318825),(1051,3449113),(1052,3121433),(1053,208915598884965),(1054,3219739),(1055,1067482317055287474),(1057,3350811),(1058,3416349),(1060,1126002723462176941),(1061,3547421),(1062,193132549993065123368197554182),(1064,3350817),(1065,15532708014095745040434),(1066,11474424317879643684914),(1067,3481959),(1068,1053962173800874068),(1071,3252519),(1075,3449129),(1076,163281033904164),(1077,3547433),(1078,3219755),(1081,3416365),(1082,2531629),(1083,3481901),(1084,3547437),(1086,2531609),(1087,169883070341212),(1090,3547445),(1091,1785067466335404185729185746173972),(1093,3449143),(1096,3547447),(1097,3383611),(1098,3416379),(1100,3547451),(1104,3350847),(1105,89070240825423),(1110,3547457),(1111,14499618272979467206722),(1113,3252549),(1115,3252551),(1117,14352044320389790793794),(1118,3318111),(1119,120960776265888),(1120,1441187618107891729),(1121,3481969),(1122,15053020595190753755202),(1128,309511609325692414002767011862),(1129,3449173),(1131,3514709),(1133,3383639),(1135,3449175),(1137,3514711),(1139,113810326306948),(1144,774708206148550700),(1145,756693807639068712),(1147,1144003375592931454),(1148,9445872497403776942124),(1150,3416421),(1151,3449189),(1152,196271349407852),(1155,1616852746614145072),(1157,3137895),(1158,1026909785281298532),(1159,729668911339962396),(1160,1035916984536039526),(1161,128103574454300),(1166,963859390498111574),(1167,810737003167514676),(1169,37783433399989785114329138),(1170,864780198695960640),(1171,819744202422255670),(1172,729666712316706840),(1173,1134996176338190460),(1174,126456052408487),(1175,141303285129407),(1176,128107467563177),(1178,3416445),(1179,954852191243370580),(1184,3137845),(1185,12617996332616766644249),(1191,1387155418031472665),(1193,257522056795314166893839196185),(1196,425883413369146834369548369936),(1197,141304358994044),(1202,1026915276597567525),(1203,140753059455191),(1206,13577290084189959725097),(1207,4612172439626294001684),(1212,49183545415209925350475182844405882886),(1233,9445872497404179644460),(1250,11437512784544503603238),(1252,1053962173263609884),(1266,11437512784544503603222),(1278,17181761749),(1280,31060032041904160473561125012703293039438213578768),(1281,1130522268021588116),(1282,202317388120143),(1292,130857387704486),(1295,1058448728179105946),(1308,8154447271713762754692),(1319,1008924525172277350),(1320,99517815881786),(1321,7084373982552615551020),(1323,140754468700286),(1326,1523770),(1327,69218973125743600821543046),(1331,119697676230353639839383581),(1342,881466507090592937824815456354),(1343,1026913082406707240),(1345,510089633756252594936701231238),(1347,1148524020402372762),(1349,62870636635070970534658181),(1351,1148524020402372778),(1353,140200283398314),(1355,842273747042033821),(1357,14647012061241271173124),(1393,175926223028269),(1394,1031445275444158674),(1395,886458763938104537795170590761),(1396,8301962670360853979270),(1397,71333670855769177309012108),(1398,3416373),(1399,117110136520861),(1400,208915598770235),(1401,3449141),(1402,2150158270771006118228631549427716),(1403,99517749035029),(1404,3416405),(1405,169328482099220),(1406,3481957),(1407,2924853),(1408,11400574283493642354724),(1409,1582191371073917402547305542893572),(1410,25942680003081725013854013281011702741382419578886),(1411,11843278096073809510408),(1412,1026915284316102803),(1413,3383607),(1414,2629943),(1415,32644797613767974040477737),(1416,3383655),(1417,17181614233),(1418,3121473),(1419,209461327675424),(1420,71335257271255916770336908),(1421,169328750534676),(1422,3121461),(1423,37783433354950488090910740),(1424,1387164214258737193),(1425,841869352860943665953132683284),(1426,66195588485396870957416580),(1427,1387164214124494893),(1428,1387137825644060713),(1429,886458763938104537794700689430),(1430,959366238378950813),(1431,23575750763100529028571140),(1432,15237560108916392214578),(1433,8301962670360853946502),(1434,1711436586065502237),(1435,990910679572750483),(1436,4612100397977322299417),(1437,3121467),(1438,1441187619047448601),(1439,3210116305033915211784),(1440,122060220833990),(1441,4686022490505976725552),(1442,1126024166355148978),(1443,8523427179288354660498),(1444,1400689311288713278),(1445,1441187617638162457),(1446,13577375654783514107952),(1447,1008897586063261782),(1448,1071983720276500646),(1449,1139534964633067698),(1450,104465887043734),(1451,3383679),(1452,62266579571652625077354636),(1453,1062975421308805284),(1454,1724914395571945504),(1455,11843381719552337231934),(1456,14295670931),(1457,105564995911839),(1458,1715931938416295984),(1459,959367336212717704),(1460,15571001497),(1461,77682081124419699876339860),(1462,209461327560736),(1463,17181761765),(1464,1153060609606721693),(1465,8302007727800892760212),(1466,238048629882912),(1467,7896030720147173081234),(1468,2150158270771006118235229424582662),(1469,9408767325230800699526),(1470,17181630677),(1471,1004422574141300882),(1472,2548009),(1473,1148520721598988442),(1474,421969742677092898114105378711087295365124),(1475,4685968426419525935152),(1476,343042845786024841717168798930662916079652),(1477,17181769881),(1478,141301472280660),(1479,1053962173263806516),(1480,17181745368),(1481,309516445619203623138613297164),(1482,7859114700806403817619),(1483,567045152502920110435027959940),(1484,954858789118541908),(1485,38387896057571878250078249),(1486,139103792013465),(1487,16980443361),(1488,12550840484),(1489,92919873962120),(1490,855784545655709849),(1491,2629941),(1492,1876184),(1493,12147957907),(1494,1044962122311327910),(1495,14020088513050138288157),(1496,1876121),(1497,12544177830023884120084),(1498,1900697),(1499,128104379760680),(1500,1769641),(1501,1384601),(1502,15369412771),(1503,84122707067016),(1504,8191345281055680061597),(1505,12148088995),(1506,1607845547359404080),(1507,7600927850414539522182),(1508,37783433354926297895436300),(1509,139103791751321),(1510,102770058275972434868215828),(1511,7600882814967484694672),(1512,927846538478362758),(1513,1607853794636169308),(1514,869295345141883030),(1515,7600927858112328761478),(1516,53199119402195294268555396),(1517,257522057164172478927826354196),(1518,9372072020758840697010),(1519,9445881521099196866743),(1520,1044961022799683748),(1521,16980443329),(1522,1900757),(1523,1745065),(1524,7600927850414807957638),(1525,208915598639163),(1526,1711437685778587693),(1527,1040450275608510614),(1528,1053962173263855674),(1529,11806208973589176516640),(1530,1153061709319864540),(1531,11806488200064876650521),(1532,1148518522240098454),(1533,1153060609605869661),(1534,176475173322772),(1535,2398315446753187594260),(1536,99517749108899),(1537,1139537714687090852),(1538,9335097462319832539309),(1539,1062977070912282820),(1540,4462664967283386772967006430208036),(1541,16980312257),(1542,169878908960800),(1543,619032286222284303674125713542),(1544,4482954797575102453441908524089478),(1545,8707705472689861066915),(1546,1391648023146528800),(1547,140204712984792),(1548,217903139613398485610763853829),(1549,510088726914318432774606946438),(1550,106115422937238),(1551,9445746396616225038496),(1552,10920927384338698674214),(1553,1843369),(1554,11342643224),(1555,17181253785),(1556,6899906540167461388438),(1557,1148520721599053974),(1558,7600900826617349382285),(1559,138001259675772),(1560,9335025397028340605076),(1561,1139536614571860141),(1562,9371810715761507786807),(1563,9445881521098324631742),(1564,9408979025751650787518),(1565,9408767324131020636294),(1566,12282405012),(1567,1031423832416919700),(1568,140204713132252),(1569,11585104753182225391642),(1570,16980123817),(1571,1062977070778040533),(1572,9224214310602354712733),(1573,619032286222306828269533659270),(1574,208915598639155),(1575,1396185707433091094),(1576,3121493),(1577,37782326356633139330547744),(1578,77682044239930503562903718),(1579,88521223381056),(1580,196266382737444),(1581,31435797993673398306619428),(1582,37782916828106974120288297),(1583,1720444882952634419),(1584,11585127269531094761514),(1585,139653010940059),(1586,7971868418978875625020946746196004),(1587,1582191373794443236556237485244420),(1588,62266690297155812051779642),(1589,4353710854812477866004),(1590,208915733127276),(1591,68008571386447543841988744),(1592,13134644787066249322537),(1593,169328750534692),(1594,9445881515048862933126),(1595,972894631594500229),(1596,1062978720045375657),(1597,37782732306603249683062825),(1598,1441221704109449264),(1599,175932665503806),(1600,8560320698775009304709),(1601,127008962683044),(1602,1004400035360940166),(1603,1071984270167023814),(1604,5152289178844166540922229622046878),(1605,208915733127260),(1606,2555776747748960717202868393869318),(1607,65894058146394448495747219),(1608,121506639339669),(1609,1387155418031357977),(1610,1013427027301343380),(1611,89464311135655545251635236),(1612,57430876315712655801376914),(1613,208915598770275),(1614,114861087508179586827198500),(1615,1396180759362289671),(1616,209461327675440),(1617,4612172442925231693872),(1618,4685765761137155317780),(1619,562985691509088301),(1620,11437445230550093021225),(1621,127008022773910),(1622,8523427204578195865762),(1623,968374537145335961),(1624,9335110950025413558412),(1625,2629913),(1626,217897094246408121622296969236),(1627,3712121714295909716684660910792724),(1628,3514649),(1629,119688341966159519812812806),(1630,11437512782895236112425),(1631,8707786537483153735837),(1632,89464347790447414392070149),(1633,104465886945443),(1634,1153060607593390253),(1635,208915598639149),(1636,102761941677051505598177305),(1637,8707903660214080315556),(1638,896316943174353028),(1639,968378385771675801),(1640,139104060408001),(1641,141304291893374),(1642,17181712537),(1643,129757741858980),(1644,17181745377),(1645,100617260679231),(1646,17181745321),(1647,175926222856224),(1648,16980385945),(1649,2097305),(1650,17181950078),(1651,2097367),(1652,16980598910),(1653,1032473428561955796012945842181),(1654,17249050688),(1655,1261056275853246471),(1656,15571017881),(1657,15680484620968715952164),(1658,7969961829224420925593),(1659,107900466539568310081847304),(1660,14610298737421724516418),(1661,1031423832416952468),(1662,125906229543081),(1663,31434469602905265302405128),(1664,139105067114701),(1665,107598382910851810972770345),(1666,1040435979809603753),(1667,139654956523646),(1668,16980386008),(1669,2097377),(1670,8707786535833684967581),(1671,17181761752),(1672,11843273600171703156777),(1673,3800484171886946000916),(1674,117110136520857),(1675,1612358492500041798),(1676,26598323548540835505274888),(1677,125908847075538),(1678,16980386005),(1679,7121285483450149888157),(1680,9371995421074818834541),(1681,11437373172956055093273),(1682,963870936913961112),(1683,4612172464367923232816),(1684,4612235516962534981680),(1685,10921224649951651635208),(1686,17181712599),(1687,37782178872765186853543961),(1688,309521886043754414385807376404),(1689,1387138925356941332),(1690,11363649243207575085076),(1691,1720444883556638779),(1692,169328482099236),(1693,12544339963460102823956),(1694,38386531012023421849829401),(1695,26296534919090384597680153),(1696,108864805871769),(1697,14056905430107817787428),(1698,37782916828106975730884644),(1699,7969952814327443783828),(1700,7859263334438789087366),(1701,11437512780696078565398),(1702,26598323611591230288461832),(1703,32644797613767974040444964),(1704,10920927384338698674184),(1705,1144052858851360960),(1706,102816485245076),(1707,35665710034614559919357984),(1708,26296534932601183614009369),(1709,27808540860944495759736852),(1710,2941225),(1711,1144031965311123575),(1712,1144040761404145783),(1713,628941247772833425907936321686),(1714,1126026914529951907),(1715,114362364010649),(1716,129757876101284),(1717,14093884498194169839678),(1718,37782916814576383626125348),(1719,6899875012220888047756),(1720,131403183644834),(1721,7748415323679420395048113369759767),(1722,4612235504314728464413),(1723,1135036313747824852),(1724,103367511405016791560798230),(1725,13134617768217465888804),(1726,7969961814378463568008),(1727,9408767324130752200838),(1728,1387138925357015081),(1729,130857454854279),(1730,1026913077574344741),(1731,7600927858112060326022),(1732,127558852665510),(1733,12544200349122673451028),(1734,1062977070777532485),(1735,257507548283359593711190442004),(1736,6383294111765882896529),(1737,995415926924337330),(1738,11437445230550093045801),(1739,9298226489421435977940),(1740,176475173437476),(1741,633902377437140877204492910726),(1742,9445881521098995851454),(1743,8707908163811694452905),(1744,2576128491667288936085706539925510),(1745,8707894623874210668684),(1746,9445881513952169935035),(1747,1058450378587521197),(1748,1058450378587562157),(1749,972870438983245972),(1750,8191327264457341984921),(1751,37783433282890696774795284),(1752,1153027619291373721),(1753,972895731106496607),(1754,230905831440476),(1755,1126004372998037667),(1756,102763306745121806009704468),(1757,13134568226422339821604),(1758,14056968457410037825562),(1759,792728653179756587),(1760,3137851),(1761,779215655408902277),(1762,1148548761762881719),(1763,65894058146394448495747235),(1764,1071984270166999255),(1765,108203214782563847118823462),(1766,13208440778806814089254),(1767,720662261438062613),(1768,12148121763),(1769,104466155495574),(1770,1053962173263708200),(1771,869299193298362528),(1772,510088726914313931375076687930),(1773,77077323026176458423263392),(1774,1148547663124029610),(1775,12949965645805820968966),(1776,2535571098588731946571302363709446),(1777,67701543152012896275398660),(1778,4624944002790145084021426039685124),(1779,6494033130150792765585),(1780,415961757322706005379592093700),(1781,7084009138749754892311),(1782,56830785000684663943348205588415135769),(1783,11437553315291882471462),(1784,127008021733399),(1785,12147990675),(1786,1008892082800304153),(1787,8377269068686498764120328312864793),(1788,26598766346968594762637317),(1789,1900759),(1790,19647000139807061178581012),(1791,7896030721796641939608),(1792,484611276759048373525919907085713213300772),(1793,1053962173263904832),(1794,963857191877664917),(1795,8781668106414274691174),(1796,51510160895823749418672850371321397252),(1797,11437553318590417379350),(1798,17181442112),(1799,1040449725382819976),(1800,141304223744064),(1801,138553028739158),(1802,1139548708125474840),(1803,8117382631936224231557),(1804,572013781887442992),(1805,6004063715210746646653125668298760),(1806,144296506903552030783294527347498240049158),(1807,1022439175701061830),(1808,17181745367),(1809,30830486412029406969200646),(1810,1892568),(1811,1892567),(1812,131407344877745),(1813,2097381),(1814,9371986446866886082728),(1815,9371999959316109738182),(1816,12282405028),(1817,1876183),(1818,1720444883556614203),(1819,1035923583082487973),(1820,31133566412661804620914708),(1821,1035932928931324066),(1822,69519986951421555606069398),(1823,2810137),(1824,257511175503540295367743799328),(1825,1053962173263822902),(1826,7896030720147173081237),(1827,125359358844973),(1828,2398342471100536193044),(1829,128654404575399),(1830,129757876101325),(1831,13577375654233758277680),(1832,1603340298196131876),(1833,1720444884832018526),(1834,172880391634971897449285331096375063085062),(1835,1387155418434150425),(1836,17181761761),(1837,138553968263254),(1838,1892577),(1839,138553565610086),(1840,99517413359749),(1841,1044962122310475815),(1842,973051399391511442648450875398),(1843,14093884496544902135855),(1844,1720444884563222575),(1845,1860053724232704050),(1846,1720444884832141391),(1847,193137990638882247014594248710),(1848,14093884496544901898271),(1849,12544213862120780636180),(1850,84628312650750550461325332),(1851,1139548160047939757),(1852,1441187618846269481),(1853,1441187618846138393),(1854,1531272257522393108),(1855,866660789699711173965964886036),(1856,3791295481418356150638031437196180165270667284),(1857,65305221574669726230795419363173744660),(1858,9224173766658688598148),(1859,202317119479856),(1860,1008905833407086636),(1861,10920940892388331929605),(1862,6896326306411350215975420320514068),(1863,6004182572265815237814016784334889),(1864,10847144912193109418021),(1865,84628054292737532555853841),(1866,2150158270771006118239079124484100),(1867,519972560624343499848986184128841321152518),(1868,105564659392553),(1869,104465887019031),(1870,1139548708125802560),(1871,8302034753247350358097),(1872,1441221704109482025),(1873,15503917225),(1874,1135035763589218428),(1875,911156513748434544607635947536),(1876,49851485795126143728871316108232327184),(1877,10920940892388331905032),(1878,8276064954694311554513083642109972),(1879,89464348029139843910148101),(1880,1062975419295498403),(1881,886463599936530901493638414374),(1882,1031449119036588164),(1883,980472087565787576298069237766),(1884,89464347821974261319671843),(1885,540417582215828345356596821566431277760518),(1886,855784546461065379),(1887,1148542164492017842),(1888,19647221523255592023654417),(1889,564532698138107373520033136656),(1890,1396215947962236935),(1891,819754649997312054),(1892,1031424932128849948),(1893,1711436586065502285),(1894,1008905833206161436),(1895,1441187617638129681),(1896,67703757013528611200942096),(1897,628911625031406149845175746576),(1898,402943173672859391269022351191967659212808),(1899,20771236167982662500094916836267859974),(1900,1071984270166646947),(1901,11031504262140027600902),(1902,435582533303392589543607963695420784451590),(1903,386269332112014665571836854288),(1904,815240603533221967),(1905,96725650673923516201844767),(1906,1711436583582261277),(1907,815240603533221972),(1908,14093884494345342009395),(1909,7748747065010334177932980630568990),(1910,8486317514509389709340),(1911,127008627023958),(1912,572013781484757033),(1913,1042400220956592903248971210820),(1914,128105185067060),(1915,77076621928286323230351494),(1916,17114661057),(1917,100617461989524),(1918,99516809453715),(1919,17114636513),(1920,55012803243485373355442204),(1921,842272647462354972),(1922,15369773249),(1923,28412966877252667945926681),(1924,1876193),(1925,2150158270771006118226433197432850),(1926,28683330126454147512456834814838538996538088325143),(1927,1008906933991997468),(1928,7600927848764735201414),(1929,70126220951332925597876386),(1930,107599010100150317097525289),(1931,4612100396326310027289),(1932,4612235516959112183844),(1933,4612235513110821486633),(1934,4612235518062315241552),(1935,196271215165548),(1936,4686036005156035559472),(1937,4612172457769041264672),(1938,123315045840711636725891138),(1939,1010273924621906151859196362818),(1940,8560320693277451124884),(1941,14499438109751106387972),(1942,463926290647719977),(1943,100617462005910),(1944,1582191373794258791636246970105860),(1945,1126004372997906579),(1946,100617259835431),(1947,25942680003083386629978382538154258800297690316804),(1948,1153061709118038183),(1949,15237542063728671211558),(1950,25692072022796068251238425),(1951,3023169),(1952,954860988543959092),(1953,1135009372893569078),(1954,69218973125743600217522310),(1955,125906229469332),(1956,117112082825364),(1957,1040457421292904614),(1958,8671001134076987064454),(1959,17114833112),(1960,2097365),(1961,139104999973077),(1962,1148557009979556030),(1963,17114833128),(1964,255035295425001064963810598944),(1965,1148557008368713906),(1966,4612140911130032021512),(1967,2393557092557860895820887300947988),(1968,569521333927362438717774790697),(1969,2072801),(1970,32644797613773472068378665),(1971,35666447904377508301316118),(1972,139103322153113),(1973,103065279977135281921474630),(1974,292182262422707962826025648148),(1975,16980304065),(1976,1153027618821611665),(1977,15571099863),(1978,2097257),(1979,13577299091390623776813),(1980,176475173437460),(1981,17181761705),(1982,2097321),(1983,574474002033319326497803395237),(1984,2555776747748960717201219126427654),(1985,990910679573217413),(1986,7969952822022146015365),(1987,99517748977817),(1988,567617575768726024142112439329520815087657),(1989,2576170576490284032236265043787782),(1990,1441221704109383712),(1991,1139537714687090857),(1992,103367511432038939215175750),(1993,1582216129874555527191914881269764),(1994,138002401026172),(1995,99517749108905),(1996,8449622214436684710045),(1997,17114529985),(1998,4686036004056255488048),(1999,1761449),(2000,4686036004053637849120),(2001,1126004372998103194),(2002,7464758726568265025863722975232025),(2003,9482702919763586662558),(2004,1071983718196125862),(2005,1860056473280503870),(2006,1715941285204647998),(2007,4686036011753105317950),(2008,1603340847884836900),(2009,1031421083302305958),(2010,1044928033423794309),(2011,11843381721201604542526),(2012,314470320990737138909272211462),(2013,25502392427),(2014,63140865323836744350787136037151031302),(2015,1657381293090267177),(2016,169334790332452),(2017,93095811537533775709380661),(2018,972865490711019541),(2019,63144577091456966753701091441725644806),(2020,1062977070777917636),(2021,419240837358325359305714266051415610802180),(2022,119997251088368065554096134),(2023,28135322722119053798801067406695994182250092609540),(2024,140202028310681),(2025,572013781887410217),(2026,15504023768),(2027,130870573697653067947089961),(2028,208915598630941),(2029,15369699497),(2030,17114603673),(2031,124825944703176459411832854),(2032,3121449),(2033,38387896264764402700894256),(2034,208915598770227),(2035,170158797617887948390144828080598986915846),(2036,118780098020886115820675078),(2037,65304004585526153747135320181203599366),(2038,17114661089),(2039,8302007727800892956829),(2040,1044953874093875209),(2041,1004402782663532690),(2042,13171439173478790897705),(2043,17114603733),(2044,21104029949712953097008352696126054425),(2045,17114603689),(2046,4686036001307274756144),(2047,208915598762029),(2048,120960709206164),(2049,17114341545),(2050,982954919004746136508650536964),(2051,1387137825643929619),(2052,8053089726611606117099180201844742),(2053,108203214755541699262816303),(2054,7969817686545936883848),(2055,9445881521098727104687),(2056,5152296598018526905106062230495268),(2057,980563363679048010365646946333),(2058,314474552895314696800511041572),(2059,108203546859985970909691942),(2060,208915598762085),(2061,11363649242107258019859),(2062,1062279495530088269697377804308),(2063,579421832443704357601647198357),(2064,42373889006630359676255567456345555030),(2065,767592343199765657278839406633),(2066,8338788606713825362083),(2067,17114603735),(2068,127005875265686),(2069,1153061707440677054),(2070,3969935569239656632274698041867561802433634340),(2071,96768365985945),(2072,1384537),(2073,1008923970248548377),(2074,1008923978503487577),(2075,13208400242012121243686),(2076,14056950469402760618022),(2077,1715941283929563174),(2078,140754603163855),(2079,139654890062016),(2080,4686036001307275001894),(2081,819749698570919990),(2082,1612358492500041766),(2083,1603350193733672996),(2084,141302277570624),(2085,544758907139085341769740632196),(2086,4827723575302964489453575601365126),(2087,1878060425154437156),(2088,62266801009146552286158982),(2089,572025879065829412),(2090,963875884916981809),(2091,1067478470241067140),(2092,140754468946013),(2093,99517144998021),(2094,1139515171880214682),(2095,8412530538214551486492),(2096,17047036030),(2097,37783433264874648796110868),(2098,37783433264874648796110873),(2099,107602662902291470788427879),(2100,4686036005155767099440),(2101,963869837402284118),(2102,123157450399901),(2103,572025879065829424),(2104,37783433264875748509065241),(2105,1022595903178465838542411849829),(2106,55314923860285404409012272),(2107,208915733127213),(2108,127558382788732),(2109,1044931881915957381),(2110,563017030543646756),(2111,1148518522240229545),(2112,77076917049169904617586839),(2113,12282380423),(2114,229263006474348),(2115,7785341243557791547526),(2116,11363649242107862163476),(2117,12752183431),(2118,1153060609606934763),(2119,1153061709319815390),(2120,8117409651884117090444),(2121,1603372185442639973),(2122,1603338098971156525),(2123,67103352950434546010480806),(2124,127004868001832),(2125,102816619552937),(2126,1153060609606901989),(2127,106115422937254),(2128,9335083922380335382668),(2129,12544673227083547582489),(2130,4612154448318535475241),(2131,1144013822497103998),(2132,1144042962843959422),(2133,8634089657922559262883),(2134,1153060609606901933),(2135,35665710021103761037115412),(2136,941344691298836612),(2137,9224430485583491866778),(2138,815249400431583365),(2139,13171524772660922433586),(2140,15975348768584749072420),(2141,31434026890058544154198052),(2142,139653614125156),(2143,2474746155116667824822939088732185),(2144,10920936398134553395236),(2145,1035923583283822759),(2146,5152276789468475225108085965226110),(2147,66498742336049359281422377),(2148,9445881505694423179319),(2149,9297974259800998035580),(2150,56494765993921269300101993004179619860),(2151,1315850145114418729246543679354175794754748422),(2152,119988322805682997972582406),(2153,5152291646260583634121076054982819),(2154,9371972910221762240575),(2155,9224358429639325401245),(2156,986392784549593245),(2157,6899875013320668119180),(2158,15975348768584749056008),(2159,84628054184646193696653329),(2160,8707655931444088512645),(2161,8117553783565672751244),(2162,119988322805688496067747846),(2163,6715430084532582662172),(2164,12544736280227311427604),(2165,841874792916514513888654041108),(2166,1153060607928541310),(2167,13171547285161903972400),(2168,869297544165146778),(2169,139104999932097),(2170,102762089264516544363667481),(2171,119988322805688494993874950),(2172,12550840468),(2173,1878069770264682516),(2174,141299459014710),(2175,141300130103360),(2176,17248010247),(2177,208915598860396),(2178,1157548810836099116),(2179,140754468946125),(2180,17114833101),(2181,564568364844401302991754739760),(2182,2398315446753187569689),(2183,2576121065839630201904018821029924),(2184,13134644787616005259300),(2185,345761116286968219347333376463141248147590),(2186,41543060664511856600629127732662517896),(2187,126459139391593),(2188,8744788135113588580515),(2189,7859128224800969089181),(2190,76473265881672425395216541),(2191,9335119974269313196195),(2192,139654017663153),(2193,76776087740495375190638628),(2194,562182363670514572359568564910981059633205),(2195,11437373172956055117849),(2196,584377521609683061204575297660),(2197,123156577132593),(2198,2843688048512825847835927545750428816081494052),(2199,41875347385992382949513853565657227300),(2200,810740296265924657),(2201,564555668651098335349372788772),(2202,1720444885033345086),(2203,628942453340841138439009509417),(2204,69219046881190300020400268),(2205,4605446927671750018053825768965769203093921854),(2208,972895181216448648),(2209,68010268680586249578479773),(2210,628943061604072991898892369960),(2211,762640585846957142222035034132),(2212,4624864813620432626024280010244137),(2213,38388006922709196815654953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2208248,get4 s2208248 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2208248 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29dc89d88a508ad 0x30b419183531506 0x36ca89dc00f05f2 0x2d5c68b8e530946) (w 0x336c89d4db39622 0x44b4570910f1492 0x29dc8948add0686 0x447456c8a2f13ea)) (q (w 0x9d413783531506 0xc94191824b0472 0xbe461691390742 0xd0e0078009164a) (w 0xaec432904f15b9 0x103c14d8a491842 0x36dc3a98c2f0492 0x97c17c83a10802))) (q (q (w 0xaec4e28a4899b7 0x191c39f82490536 0x23f43d8866915ba 0x97c43188651616) (w 0x44b45a68ae0a09f 0x92448d865b15ba 0xb44816829b11fe 0xe8412f8cdb209e)) (q (w 0xf1a5a6c6a705f2 0x15ba66dc74d0e7e 0x36da2b7c52f027a 0x40b6200840f185e) (w 0x2d3451783a1076d 0x2d3653b835315b2 0x3e54827c505037d 0x63c1fa83fd17a2)))) (q (q (q (w 0xc645a689f516b2 0x447c36d83a11506 0xbe461691390686 0x2d36004800f164a) (w 0x4ac10981731aa5 0x2400881bf0382 0x443e1098ad282e7 0x1c9a88eca19225d)) (q (w 0x1bc25d91410952 0x2ba410b85a506a2 0x44e482b910f15a6 0x13f43ce8d6f0472) (w 0x3e54283817307de 0x2d3418e82750f36 0x2c941a1911f05f2 0x30b40a8800f0012))) (q (q (w 0x34d44a087ca86a3 0x32bc524902d0eca 0xfbe1d086090c4e 0x338a313c5a90c79) (w 0xfbc31389418fe2 0xd440e180e70256 0x141c27e8173031e 0x1dec3cd8f95185e)) (q (w 0x27d411c81510022 0x28bc89c8ad91ade 0x30b45a6831d04ea 0xd0c88f8a7705f2) (w 0x5ce0078009164a 0xd4622087e51b35 0x31ba1f7d11d13e9 0xfbc62583d702de))))) (q (q (q (q (w 0x2b4c2d4835117ba 0x1b6c00881c30256 0xd0c88f913902a2 0x35bc0078009164a) (w 0x9d411f82390496 0xfdc6168b4d063a 0x5be1d082f902e6 0xd4635390ef0f61)) (q (w 0x2b841a88a1915b9 0x28bc53b836915b2 0x2a4c88e4c2f93ea 0x141c00a86c9185e) (w 0x92c36d913902de 0xc7413a823f0472 0x30b45a68d6f13ea 0x245928343223e))) (q (q (w 0x2b4a0b7c2f9001e 0xfbc5ee872515d2 0x92c6b791390db6 0x2d3418e823f0472) (w 0x2c941a1911f185a 0x5cc0b7800f0012 0x28620b7c3a105f2 0xe840b78a9317ba)) (q (w 0x2d3418e823f0472 0x5cc1a182f9185a 0x44b41a88ae082df 0x29dc1b4816f15ba) (w 0x44e456c86db0742 0x28bc1258d6f13ea 0x30b45a6831d04ea 0x2c941a1911f05f2)))) (q (q (q (w 0x15ba0b7c00f0012 0x1a6456584a30b12 0x1ec456e86af1956 0x21ec44088db15fa) (w 0x26cc0a680fb1a6a 0x3fd43d8414d9492 0x10044978a1915ba 0x534108846708de)) (q (w 0x29243b28a490db6 0x2a3c68f8ae1213e 0x8fc13a8a2f02de 0x35bc18e89f50472) (w 0x447c5608ad9169a 0x44e41d080110686 0x2459282f9185a 0x28620a6c151001e))) (q (q (w 0x444c6db879d2242 0x2a0c1378b63047e 0xbe40078c2d0646 0x5ce2e68bd282df) (w 0x442c2fa85a5183d 0x100435786970fa6 0x37741fb801517a2 0x8fc1d0816f0f36)) (q (w 0x24592913904de 0x30b41918a8306a6 0x5be13a82f9001e 0xd0e70785411ac9) (w 0x546e38ddd2225 0xc8c0078009164a 0x3b621f7c2f9185a 0x23f46bd456f8d5e)))))) (q (q (q (q (q (w 0x1cd43be8919054a 0x1b6420087112022 0x1a9c373879d1b52 0x23fc33447d39526) (w 0x15ba5a6c9390e9a 0xc8c1a987d32242 0x2a4c125823f2272 0x1d8c513456f85f2)) (q (w 0x2a0c2b7816e8fa7 0xbe4616814d0646 0x5be0078009164a 0x15be84f86af207d) (w 0x24e43a688ff14f9 0x36dc3bd87a91e36 0x1a9c17c8d6d0802 0xd3c3958d64985f))) (q (q (w 0x54400885410742 0x1cae0078009164a 0x1cac6db879b207d 0x1abc34b86990952) (w 0x1cae0a6823f0f46 0x34d443ec87d02cd 0x26b456280fb027a 0x2b3c4f78abb1486)) (q (w 0x78c1ed8a29206a 0x1bc21583f51c1e 0x84478882150a56 0xae41d081f10432) (w 0x44e40a8832320ae 0xabc616831d04ea 0x2459282f91506 0x141c3004d1f801e)))) (q (q (q (w 0x35ee3b290b69acb 0x11bc233892f1431 0x2a0c19182b90cb6 0x347c00782f9185a) (w 0x75c2dd88c48573 0x40c4008f31090a 0x336c76283c90196 0x11cc012873f0e96)) (q (w 0x23fc502911114fa 0x24e449e88891232 0x67c0a987a71f12 0xc7412583230db6) (w 0x6ec0c081c30b9a 0x347e1c286a701ce 0x32c3e581d71e61 0x336c5c283c9136a))) (q (q (w 0x29f423980250e7e 0x251447f8a052222 0x3e2449c88891232 0x92c19186db0f4e) (w 0x39c0e185cd063a 0x9668f83850d4e 0x15ba502c06918dd 0xaec549814d0f46)) (q (w 0x2d7c0c1456f85f2 0x8c6f44b5f8efa 0xeac065833906da 0x1f24738845715f6) (w 0x22b44428e0b078e 0x24cc49f8b0b16ae 0x103c3b28fa118da 0xf1a637c3850efa))))) (q (q (q (q (w 0x229c58589352206 0xd4c14d8457114a 0x2de268fc31d0492 0x1e042ea89e50392) (w 0x1ebc7dd910306b6 0x24e422b84590f52 0x21ec5798b0b1152 0x29c68f824b0756)) (q (w 0x1e6c1fb84011876 0x3c53f8c6f13ee 0x196c17c83a10456 0xabc4aa89e313ce) (w 0x27ac4f089dd070a 0xbe46169139029a 0x5440078009164a 0x31be15c82af0ade))) (q (q (w 0x1cae11c82b90e55 0x37762d286af0985 0x3140e185050c02 0xe0407380c3017e) (w 0x415c14d833f1b1e 0x1cac18e83250492 0xabc32d87a30742 0x15bc51a838502a2)) (q (w 0x29cc63786a7029a 0xbe461691390572 0x37a60078009164a 0xd4c707c72b0639) (w 0x37a617c8c2d1bd2 0xbe4192823902dd 0x24e464e416f985a 0x3fd64408af315fa)))) (q (q (q (w 0x2c841d98549147d 0x31768998c5d1fea 0x31bc0b786db0d4e 0x44e40a8814d0ade) (w 0x3c0048b25185a 0x1e6c6db501185f2 0x60c816c40121aa 0xe141d58af31152)) (q (w 0x44e46f49011148a 0x2459282f9185a 0x37a6637856f001e 0x1b6c1c2902d1a3d) (w 0x97c1928a73148a 0xe846378de90496 0x2c9417c8c2d2272 0x196c0a6800f0012))) (q (q (w 0xd0a637c56f0572 0x300451543438022 0xbe461691390742 0x31bc0078009164a) (w 0x75c7db845c9a3f 0x3f847454de98392 0x200c2e78f2b1e4e 0x1c746f48fb91036)) (q (w 0x10c1b482a50a2a 0x3ede1db8a309e4f 0x26845ab813d1dd5 0x199c08988ef11f6) (w 0x11cc2648a1d07f6 0x37a479385150e3a 0xf340218fb7054a 0x1b9c1b486a7078e))))))) (q (q (q (q (q (q (w 0x1d947db44c999b6 0x15a264cf410992 0x724100884f1022 0x14cc40e420182ae) (w 0x26d40fb87170722 0x2a6456181130b9e 0x2a0228ac0e71462 0x18f47dc85871cfa)) (q (w 0x39c430485af1da2 0x393c3b2871d0f96 0x117402082010a2a 0x1e9c16b8e8b0e6a) (w 0x201c46188a5128e 0x2c2c4458af9126a 0x1324444888d111e 0x1b9c1b486a7033e))) (q (q (w 0x439c50b420181ce 0x9240e1829b0402 0x440cf83190186 0x383c053865b0456) (w 0x138c28284fd0302 0x36dc6e383f50ef6 0xe8404b8095089a 0x347c637856f0572)) (q (w 0xbe46168151029a 0x806004800f164a 0xc74124833f0701 0xe84100872b0633) (w 0xabc32d8c2d05f2 0x1d0c1e242018572 0x16a46ed43c5879a 0x240088c910256)))) (q (q (q (w 0x2482b8342879b 0x54406280bf2272 0x24592872b063a 0x1e6c1fb8c3b185a) (w 0x3c10083a105f2 0x2c946e384010403 0x2b5a1a1c00f0012 0x2ba4567444d9ada)) (q (w 0x229c47e84411f62 0x9d4226852d08ba 0x7c45e8831d0496 0x114436d8dc70802) (w 0xd0c88b8369029a 0x287c0c78b592272 0x3c0048b25002a 0x433a264cc2d05f2))) (q (q (w 0x28ac5228bff0ed2 0x54c6b68aa91306 0x17340e180e70256 0x2a4c61d80a71712) (w 0x92c13a844d0a5a 0x1e8c0a88011033e 0x114436d8dc70802 0xd0c88b8369029a)) (q (w 0x287c0c78b592272 0x3c0048b25002a 0x13262648c2d05f2 0x1136228852d0899) (w 0x145656b825f1459 0x44dc5158ffd1461 0x38c422687178a2a 0x92481282c31526))))) (q (q (q (q (w 0xda41a191170992 0x100432e91390742 0x287c0c78b591b8e 0x5436d8c2d05f2) (w 0x5340078009164a 0xb0c54991448687 0xc74124902506a6 0xb0e20082f90742)) (q (w 0x221483e87490755 0x9d482389db120a 0x27c44f982c30496 0x31400891148587) (w 0x9d418e8319017e 0xd0c1618c6f13b6 0x544250814d0742 0x371c3ce865d2272))) (q (q (w 0xbe450f818f16b2 0x245928015185a 0x292a1a1c451001e 0x2d5c5858d95226a) (w 0x451c3be80248993 0x23ec2648a4715be 0x28c2012c905110a 0x2d5c0128a2d226a)) (q (w 0x2814568402591f6 0x3e244448b851362 0x1d3439f8745090e 0x291c5168abf1522) (w 0x3ec453e866f155a 0x9610a80a7004a 0x2b6c6ca877d1691 0x945158a4515ae)))) (q (q (q (w 0x1df47d588fa804b 0x945eb472ba08e 0x2a0c54782b90852 0x54489c83a10456) (w 0x371c20086bd029a 0x5436d8c2d05f2 0x960078009164a 0x29d42968a932291)) (q (w 0x44e40128a1b18de 0x10040a682f9185a 0x3c0048b251b8e 0x286a012c3430db6) (w 0xc745418a7304be 0xae4539481d8496 0x30b489c91170d4e 0x3c0048b2505f2))) (q (q (w 0x44e440e8024909f 0x63c5ac8343109e 0x245928015143e 0x300461682f9001e) (w 0x92c39540258742 0xae418e89f713e6 0x27c44f08a83151e 0x44e41d08343004a)) (q (w 0x2d646e38401029a 0x2c9400a8a1f031e 0x30b417c800f0012 0xb0c63789da804b) (w 0x19746e3814d2272 0x94192827516b2 0x5450f818f185a 0xbe40078009164a)))))) (q (q (q (q (q (w 0x63c2b783ee8687 0x245928015143e 0xfbe01282f9001e 0x28b450b86e71a9d) (w 0x1b9c522472b9456 0x230c1d58735070a 0x60c45388ab15da 0x1cb454981770e56)) (q (w 0x1c441a183ef222e 0x9d41a98a830682 0xc9419186d90496 0x10040c78b59004a) (w 0x371c32e8a1f0f3a 0xbe46169139002a 0x5340078009164a 0xecc6e78c4c804b))) (q (q (w 0x229c57689350756 0x10045e881770306 0x2b5a1a1c3530e56 0x445c89b844d0dce) (w 0x1b9c62e43ef858e 0xb1c88b83ef21aa 0x36dc3cd83530e56 0xbe489c81510686)) (q (w 0x3c6168009164a 0x1b9c1a8465d829a 0x29cc53a8a790e5b 0xd0c6db879b0cba) (w 0x44e40a683530e56 0x2459282f9185a 0x1c6453c4343801e 0x2c443cd86870cbb)))) (q (q (q (w 0x1da420088fb1b6e 0x5dc7d886490546 0x445c5398a75146a 0x21a48604177858e) (w 0x291456b82a3070a 0x5dc1b4872b185e 0x5341a183230db6 0x2c9417c8c2d2272)) (q (w 0x36520bbc00f0012 0xfdc2008183161a 0x28ac5228adb0f36 0xf3488543439ec2) (w 0xff42008bd10386 0x2d8c1b4879b07ee 0x13f428282c7063a 0x544012824b064a))) (q (q (w 0x44e40bb83a1103a 0x2459282f9185a 0x103c7fe43cd801e 0x97c50b83cd1462) (w 0x207428a83690686 0x30b489c83a102ee 0x3c0048b2505f2 0x5de1d08c01029a)) (q (w 0x6ba1a1c3532289 0x103c1a1831d0496 0x2d644f089dd13ee 0x36dc1fa879b031e) (w 0x2c9417c8c2d2272 0x5343d1800f0012 0x8fc16143cd82ee 0x1cae17c8d6f063a))))) (q (q (q (q (w 0x115c427cba715f5 0x28141db89da940b 0xc9428281c301ce 0xbe41d082c3047e) (w 0x278439583530802 0x5dc3958bd113ba 0xbe489c814d004a 0xf346168009164a)) (q (w 0x63c82742c3801e 0xb0c1378b59064a 0x5dc1e6872b17a2 0x2c9417c8c2d2272) (w 0x940a6800f0012 0xc7411c904c82ef 0xbe4616800f1506 0x70c034812a8587))) (q (q (w 0xb0c5eb8215018e 0x141c27e82750e4e 0x2a0c5478323063a 0x30b41d0801102ee) (w 0x544007800905f2 0x29d2063c02509aa 0x10a416141778a5a 0x6bc22681768587)) (q (w 0x20720bbd1170f46 0xc741a983430e2e 0xfbc51543438496 0x3ff453c43cd8dce) (w 0xd4c1e68a7314ea 0x6bc0bb86db0646 0x38c20bbc7a30686 0x1c9c161817704ea)))) (q (q (q (w 0x3c0048b252272 0x2a4c01284d5029a 0xbe40638a9716b2 0x3af418e4177985a) (w 0x31c0bb84010742 0x286a1a1c2f9185a 0x29cc53a8a790e5a 0xfbe8778fb0879b)) (q (w 0x11365168a310dce 0x14b6416833f07a5 0x2af2226c44d1455 0xcdc3738ec30b9e) (w 0x1ea43d58fbb0162 0x201c49c82d905a2 0xecc0e5888115e6 0x14b40e180e717fe))) (q (q (w 0xf342268401001e 0x445c3d181af06a6 0x51c0b89140879b 0x30c0e1812b1ba6) (w 0x415c28284fd017e 0x4412583250632 0x10046db87530742 0x135439382c302ee)) (q (w 0x2d64012834302a2 0x44e40638a93152e 0xbe40048b25185a 0x3af419240bf801e) (w 0xe8405f83cd0a0a 0x44e45ac84e302a2 0x1dec1fa8009164a 0xd0c0bb84011b6e)))))))) (q (q (q (q (q (q (q (w 0x2a5c26a87270586 0x2a4c0078c2d004a 0x960a682f9018e 0x9205fc1d502cd) (w 0x347c012c3a11802 0x5361d08c00818f 0x103c6db879b1461 0x285c50d82010802)) (q (w 0xae4063816f029a 0x31e0128c6f0ade 0x31bc0638c0113b5 0x31e1d08025055e) (w 0x2fb20a6c6af1b91 0x3dea0b7c457162a 0x9cc5ad41778fe2 0x3dc45eb83728403))) (q (q (w 0x42543508bc484e7 0x15cc3b942af8dd6 0xb0e3f08f7c8573 0xe1484a826518b1) (w 0xd0e1b282ae8633 0xf363f585f70f79 0x52100c6570401 0x1ec2226c5ff0bd6)) (q (w 0x31b2296c25f18b2 0x15ce63e856f962a 0x1c5e1ae8257060d 0x239a393c875060d) (w 0x34fa395c3d701aa 0x1c3c3ef472d83f6 0x321a40ec4010806 0xb12502c5190a3a)))) (q (q (q (w 0x1d6c1c983970d2a 0x287e28c80a30a3a 0x1df45f88dc5156d 0x146c267851d0f06) (w 0x116a53ec4d709b2 0x97c16a4a9786ce 0x362432d82be85ab 0x1464051851d0d2a)) (q (w 0x9d414388e6964b 0x2d661c68dee9693 0x43825adc031064d 0xa8c1e24b8984fa) (w 0x2f4670f869c978b 0x1ffa600c2891aa9 0x3e1a616c0571022 0x20c0434c2f872a))) (q (q (w 0x239a043c31f064e 0xeca473c28b04ee 0x5041eb4c5984ae 0x133c28e881c98bb) (w 0x1e6c224481d8a36 0x146c28e87dd207a 0x2adc637c0a30142 0x2abc3578b24990f)) (q (w 0x347e3578770964b 0x1ce2502c6a91409 0x16bc3d54d3f9e7e 0x24645ab89350f8e) (w 0x1c5a6b7c77d122e 0x90415f46f18de2 0x130424b806e8483 0x281455544c18972))))) (q (q (q (q (w 0x31443d34dc7955e 0x37266858aa698a3 0x3c826e7c6af1c6d 0x1a941b08ddb8dde) (w 0x45c1df4de98e32 0x383e3f78aa69bdf 0x8fc7034e1f9b92 0x2aac149907d0472)) (q (w 0x381e12585190a3a 0x2ef4395c2c10e55 0x30f401b8e07140a 0x27242c490709c0f) (w 0x42c54f8aa3134e 0x2d240878585020e 0xe4c7188a7d0772 0x135c26c851b099e))) (q (q (w 0x1f945534b498a32 0x15cc738cab71c9f 0xda473ecaab0dce 0x29ac6e48b49147a) (w 0xc42d4ebd9c3e 0x3a2c1c783910462 0x2c2c4338ca905a2 0x207422b88a51152)) (q (w 0x1a941518fd3156e 0x3af43308a05155e 0x29ec4b88b49147a 0xc0c70f8a6b06d2) (w 0x2d263f58aa68463 0x37241188ebd9566 0xff464887be8463 0x8e41e9844b0f2a)))) (q (q (q (w 0xee401b82930476 0x28c05083931c62 0x324626c84cf0e16 0x324451e8b0f1649) (w 0xda41638aab0dd6 0x8c45038e1f14d6 0x28f2592cdc90fc2 0x2adc70f8a6b1fa6)) (q (w 0x28145578dc90fc2 0xa343954c91964a 0xe4c7188bbd0772 0x28c5928a051922) (w 0x29f4703472b858e 0x2c9605183931c62 0x2acc5038de91ce1 0x32466e482310e56))) (q (q (w 0x32445578a051cf9 0x1cac5598b25147a 0xda46e482c70462 0x11fa118ce1f14d6) (w 0x1cae13c828d0a72 0x168c5da8f4516d6 0x2d7471a4b258236 0x2d246e44b5d8812)) (q (w 0x3f1c5a683aa9693 0x1a9c12f86e71fea 0x2acc53d89710a1a 0x135c26c89c91692) (w 0x2d361188a23099e 0xf4c38c840116bd 0xe0c3a18dc5156e 0xeac14d8a5d147a)))))) (q (q (q (q (q (w 0x2bcc8608c731a72 0x2abc28d851d10ce 0x2acc5a68aab140a 0x2dae1188a231692) (w 0x189c55b85cd1915 0x189e0f88aa70fca 0x2dac454893908be 0x145c28d910d134e)) (q (w 0x27245a48ab31b92 0xda426784d709b2 0x269a5b5c2311446 0x24e45a5845f0c4e) (w 0x372428b851b1152 0x13644e48b491566 0x189e1b484cf09ae 0x404a648c5a91751))) (q (q (w 0x229c1d689351536 0x32444d38b4b01e6 0x1fc479086df0dda 0x25c428687c30e32) (w 0x2d245598dc914f6 0x133c26b84d91392 0x2abc352836908a2 0x9745a68aab140a)) (q (w 0x2bcc1188a2316d6 0x434467c46278c4e 0x37243138e709693 0x189c7078a6a8c4f) (w 0x16646d646279b92 0x2aba5a6c5190a36 0x2aac12f90530d5e 0x8c451187750d6a)))) (q (q (q (w 0x444031817e96d7 0x37245b58ebc9bd3 0x3c6c5d48aaa96d7 0x2acc52a8a7d070e) (w 0x2dac55b87e11b8a 0x288c6e4851b0a3a 0x2a7a5b5c5ab0462 0x16745598e079672)) (q (w 0x37242c38aa70fd6 0x8c45118b6b134e 0x387c35a84c09c3f 0xb1c28c80990a2e) (w 0x1b9c75e44c196d6 0x13066e484c11556 0x7c454f859d2285 0xda4791815f1672))) (q (q (w 0x2adc5358a7d0f4e 0x1fac3f287ef1566 0x145c28d84c1154e 0x372453d89710a1a) (w 0x288c5b589a70c4e 0x428c25c415f8462 0x394c30585dd0d6a 0x1b9c5558a05155e)) (q (w 0x24d47dd8c6d09e6 0x22944538b5715f2 0x146c31e81f108be 0x29ec28c850d0a2e) (w 0x2adc2e68627033e 0x1fbc53583690fca 0x372455387eb1566 0x29f42d282311446))))) (q (q (q (q (w 0x372455387eb1566 0x2a8c0af8b6b134e 0x281c473808682bf 0x3c8452e86db0dde) (w 0x2abc35287191c32 0xda476b8aab140a 0x1fbc5598a6b0702 0x393c55b8aa70fd6)) (q (w 0x16145a68a9f134e 0x26428d815f1682 0x146428680a30142 0xb1c53d897512e2) (w 0x189c1188a231b92 0x3f4c78d8dc6810f 0x2acc55b8a6b0efa 0x37243f587e50fde))) (q (q (w 0x288c0438a3d070a 0x2c340c140878462 0x21e0438aa68133 0xeca0afc1131879) (w 0x1bbc3d44231a1ee 0x200c09988248703 0x130679883ca8267 0x161637685db0f5d)) (q (w 0x702290c5210e75 0x3a5a313c11d0106 0x1bb43d744218842 0x207640e8456904b) (w 0x37142288e4f18dd 0x2c0a473c51d0a36 0x32c0e48975845a 0x143422c89e5138a)))) (q (q (q (w 0x2a7e0118a7b12e2 0x16742e68e07134d 0x190c32085870b52 0x2a7a28bc5170a36) (w 0x34e457d833906da 0x22144e287c918fa 0x24fc5858b57115a 0xce63b2877d1266)) (q (w 0x1734320c5a5117d 0x1df455383390f56 0x2a9a19cc1f1156e 0x19062e681f10c82) (w 0x22455782b51f51 0x1474636893316ae 0x1df404389e90a32 0x22fe3568d888c87))) (q (q (w 0x2d5c0448aaf056a 0x19045558c8b1266 0x21c4f486430dce 0xce451e8ab70efa) (w 0xad43588d888673 0xce2320c08713d2 0x1162321ca2311ce 0x2aaa4d3c94b115a)) (q (w 0x355c373829b117e 0x190451e87651f42 0x190c4d38089155e 0x2adc3be808713d2) (w 0x27a2321ca2311ce 0x40fa45fc0870d6e 0x22fe22888bf0f46 0x1b9c63690731265))))))) (q (q (q (q (q (q (w 0x1d8438c88bf1556 0xe6c55b8641155e 0x190c200840f147a 0x269a321c8e7156e) (w 0x2adc2048d370672 0xce63218a551446 0x31fa45fc5ab1fb5 0x1f943ee85170802)) (q (w 0xce428d851d154e 0x1b9c3d4893f115a 0x288c3218a550f06 0x239e2cf8f288a2f) (w 0x2aac55387e519b9 0x21c4f483390a2e 0xce45028aae8673 0x9540668b028a2f))) (q (q (w 0xf8c1b6835b0046 0x328c57d8d391dc6 0x29ec4b8850d0806 0x22b44998893070e) (w 0x1b9c3d4893f110a 0x29543c185171556 0x28f2286ca230c86 0xce4557850d0c82)) (q (w 0x1aec7f68aa68673 0x19045578d37156e 0x24cc5ab808713d2 0x143653e86e70f52) (w 0xe4c0438cfd13d1 0x143619c850d1556 0x2ada28bc3651bb5 0x147428d8dc51f3a)))) (q (q (q (w 0x20cc50386ef06ca 0x135c267850d17e2 0x21c4f4833909b2 0x190c3208aae8c87) (w 0x190434f903e8c83 0x2fc46e284510f46 0x136426b84cf0a1a 0x2ada26bc51d0a36)) (q (w 0xa6c5ac450d903a 0x190e04389e88c83 0xb12286cc7d0a19 0x133c38685790402) (w 0x190c35b80a309b2 0x287c1db4201940a 0xb1632186b70506 0x12dc3ef87530cf5))) (q (q (w 0x112416282e3207e 0xa0c3ba82011066 0x147435b84d70672 0x190c05180a10a36) (w 0x9a2100c4510f46 0x8bc068800310b6 0x1da43338b31004e 0x25c432486a1208e)) (q (w 0xc0c1d2808714f6 0xf841f1893911fe 0x1b9c3d489331126 0x1e0c1c682011556) (w 0xce44198a550806 0x21e26b8a3d0c86 0x1d4c3ef8b59156d 0x3ea4358829b0d2a))))) (q (q (q (q (w 0x24cc5858087155e 0x295422487830f52 0x28428d851d1066 0x1b9c22885190146) (w 0x135c51e82011556 0x1432043c3390c86 0x1b9c3d4893f115a 0x135c51e82011556)) (q (w 0x2860438a0706ca 0x281c1b282011cf9 0x1df42288c87010e 0x21e26b8a3d0142) (w 0x21c5358e0f0ee1 0x3d9a043c6430d76 0xa046f740a1827a 0x3461088dd68147))) (q (q (w 0x32ea100c8011171 0xb74234426990be 0x1fb484f842917c6 0xb7635d8642858b) (w 0x117219cc6bb05c1 0x1ac45b444499a7e 0x21c5cf8ab2896f 0xf5a043caa705ba)) (q (w 0x102422c42dd8736 0x2b2c8008ac0899f 0x179c2fc89c889af 0x1e543df44d98bfa) (w 0x167c24985668a1b 0x1cf43a18f1a8a33 0x1d0c6cc845e8a37 0x15e63578be48a3b)))) (q (q (q (w 0x2afa321c3690a39 0x346a386cac92002 0x389455f481d8a6a 0x1d847138ad090b7) (w 0x2d2a4b8c763158a 0x269e3a180f31ef2 0x21a63a1886905b1 0x1fac3b789a71225)) (q (w 0x2eb2489c5f70ec2 0x1a9c6c7829b0d5e 0x272607d874304be 0x27244f4cfd515b1) (w 0x17945608ea50cb2 0x269c4ea85f10bea 0x244c5658add06d2 0x19663b1876112e2))) (q (q (w 0x164455c80fb1ab5 0x17343a087430b3a 0x19643b183a90b0e 0x196679a81828753) (w 0x389c56287eb1a1d 0x169456249138ec6 0x244e48985950ec6 0x1c3607380fb0e19)) (q (w 0x1ee43ca8ea114b9 0x2bf445486690db6 0x97c1d7888115e6 0x259c34f873f0e86) (w 0x1c345688ac90fd6 0x25c63b087631226 0x1fac4b88cd915ad 0xea43b0891315a2)))))) (q (q (q (q (q (w 0x25c612f89e89227 0x135e07380fb09ad 0x1a9c6a88ff10cd5 0x12a47ea86af15b2) (w 0xebc440880715fa 0x384c1b4897109ae 0xea44898acb15ba 0x1d8c3b0873f0e86)) (q (w 0x135e2e78edc8753 0x3f52489c51b0751 0x25c65628acf0b2a 0x135a4e4c6af1ee5) (w 0x24e46458fbb1d96 0x1d0c4a78af31152 0x25c226bc3a90e7a 0x27a63b189131392))) (q (q (w 0x2bcc36d893918d9 0x2ae42f88fc3188e 0x194c4d384d7139a 0x2a8456386af0b4a) (w 0x25c44f48a8512f6 0x244e1d487631226 0x269c56b8f9913a5 0x27a62c885350a36)) (q (w 0x2b444f484d7157d 0x2ab454889871592 0xea43b187611226 0x2bcc2e68db48753) (w 0x244e2418cc889af 0x347a4f4c6a70cd1 0x14ec5e04a058fda 0x29d47138a6e940f)))) (q (q (q (w 0x287e1d487630ec2 0x1a9c3738b01075d 0x288e39f874304be 0x288c56389c9159d) (w 0x287c3b18a051cb6 0x3c144b84a0581f6 0x281450f87630cc2 0x92c36d8d6892e3)) (q (w 0x25c43b1844e940b 0x288c7b78adc889f 0x38cc56b497181f6 0x2b2455f8971147b) (w 0x1d8c3b08a1f089e 0x2b743f68b7c889f 0x1aa45f249719592 0x287c7198ac8943f))) (q (q (w 0x287e22787630ec2 0x29d252ac46307a9 0xea4227857912e2 0x40021d4c7610ec6) (w 0x15e4564497182e6 0x389c3b1844f0ec2 0x1c340b98668889f 0x2b5c88b8a230dce)) (q (w 0x1cfc39e844f0a2a 0xb1c3b18761074a 0x2f6a0b9c3a9143e 0x40042af80e70906) (w 0x162c29a873f0e86 0x113e43f83aa8753 0x1c364f68ea31591 0x1c3243fc36d165d))))) (q (q (q (q (w 0x1d843b181731c4e 0x30406282e48e1b 0x1d8c7cf8ac8818b 0x1c340b98a1f93e6) (w 0x30344a741738ec2 0x1d8c562470d86ca 0x16940b9859514d7 0xac2b3417382e6)) (q (w 0x323c0058e8494f7 0x3a1253ec0871b52 0x364c009800b09c2 0x127433f4a9f810e) (w 0x126c2b3449d8516 0x149c261449b823e 0x127202fc05f0922 0x1dac56544918e06))) (q (q (w 0xdc0e144c39492 0x21418e85070a4f 0x2a9e631857e9547 0x2aae12f86e70cd1) (w 0x2abe51a876914e9 0x2ba2559cb010755 0x21c0524ab7810e 0x2ba60438bd6814b)) (q (w 0x303a580c0871895 0x21c5994b03810e 0x2cce0438bce961b 0x306a5a6c08718d1) (w 0x21c5bd4b69810e 0x2dee0438c3a96d7 0x361a5bec0871afd 0x21c00a4b9f810e)))) (q (q (q (w 0x2a0e0438a82802b 0x2fa25d6c0871bb1 0x21c6474bcf810e 0x2d604380b497af) (w 0x2a009c0870025 0x21c3fc400b810e 0x2f6e0438f108ff3 0x358a5f4c0871ded)) (q (w 0x21c8104bf1810e 0x306e043901e981f 0xdea1b9c08706e5 0x21c416437b810e) (w 0x30ee0439050905b 0x42aa0a8c08702a1 0x21c21b4c4b810e 0x318e0439118886f))) (q (q (w 0x2f1a634c087223d 0x21c0124bc7810e 0x31e04380c6804b 0x1132139c08704e5) (w 0x3f2468d4087810e 0x97c28e444d8926 0x12740054c6f86d2 0x3ccc1fc8e850326)) (q (w 0x1e6c0638da907a2 0x283473c8a5d0736 0x1b6c37785cf16f2 0x3eec76584010396) (w 0x60c22f87a90f56 0x273c45489391d9e 0x44ac4a78d7515e6 0x2a245528abb15a6))))))))) (q (q (q (q (q (q (q (q (w 0x27bc39e874312fe 0x27bc28d8ace893b 0x15f224ec49d15a6 0x9fc5064c7f9fe6) (w 0x321e36d86ef1ad2 0x2762647c3a3002d 0x2b724b2cd8512ca 0x1dac5214d3f8ece)) (q (w 0x355e2c5859d158a 0x2b2a6b1c7671481 0x1dac5644d3f9a7e 0x1da46b14d7f948e) (w 0x2b1c3b38ad69ac7 0x2b443b38ac49b0b 0x27cc3b389ec9b0f 0x36d612f8ace9b13))) (q (q (w 0x2b1a6e3c6190af9 0x36126e4ca450ed6 0xea26c2cd890a36 0x1d0c12f83ab09ae) (w 0x358c6bf44d78e7a 0x35fe2fc8e029ac7 0x362656b87691489 0x142a6ecc76913b9)) (q (w 0x2de2285c0850bea 0x1da452443318662 0x16946c34ddb95ba 0x1da45214e078b2a) (w 0xea2709cad11c1f 0x269c56689d70bfa 0x2b7c708825f0ece 0x5cc4fb8ae115b6)))) (q (q (q (w 0x39c4b88acc8753 0x1b9c511876718e2 0x27dc5618adb15be 0xfe24b8c1730e7a) (w 0x1f844ad49a783c6 0x2b3a1d4c3a912b7 0x1f944f78d8709ae 0x1ad435783a912e2)) (q (w 0x5cc5c68be50d3e 0x256c6698ae08753 0x40fc76b90bc92b7 0x27dc56a87ef14f2) (w 0x1e8c8808a99156a 0x1ad4567497192b6 0x2a945448ed7093a 0x1f9c3f290ff13de))) (q (q (w 0x150c4ad87a312e2 0xea60b991010752 0x2b3224ec7671599 0x1da43b58adf1c4e) (w 0x288e0b983a91496 0x1f842618e271bb5 0x2b6a511c3a91446 0x2b7c5668fd509ae)) (q (w 0x3f5456744d793ee 0x1f944f78ad10a36 0x1f9c56a44d789ae 0x135a6c3c7ef19a7) (w 0x1da46ab87750d3e 0x3b4226bd0fd0ed6 0x3eec767840b081a 0x25c43f289ef0306))))) (q (q (q (q (w 0x24e43d585d50b9e 0x2e344a78af31152 0x43f46c390ff09ae 0x1cf43a183a91446) (w 0x135e5f383a982e6 0x33224b8c17312b5 0x2b6c2c3827f1b1a 0x1bbc3738775220a)) (q (w 0x24e43d486db1a42 0x2b544418af311ae 0x1d0c26b8ac3129e 0xea40b987410e7a) (w 0x127456f4a2392e2 0x19fc2c38912893b 0x2b3c13f8fdb0d6e 0x1b6c37786e7141a))) (q (q (w 0x2bcc46b89390f52 0x135c5c6894f1106 0x5cc3a0873d0e86 0x288c3f283a912e2) (w 0x2b6c3f28ace82e7 0x135e6c390fe8753 0x275a3a0c1731a3d 0x381a489cad50bee)) (q (w 0x5ce0b987730e82 0x27da3a0cce916e1 0x1abc7f649718d76 0x2dc663a8bde9447) (w 0x2925c6c73d1075 0x361469f46078c0e 0x12c027858097bf 0x34862c88dc698eb)))) (q (q (q (w 0x1d7a69fcdd913e5 0x2dda6abc79b0736 0x3fd41d54d858576 0x30ae1cd8c2a9b1b) (w 0x11ea24dc5fb0935 0x195c3af4dc7892a 0x2aae39f8aaa9bb3 0x11ea70fc6ff17e9)) (q (w 0x12642708013002a 0x2c1474499893e 0x2c00a8016851f 0x5448e4e4f8026) (w 0x387a72dc00b0026 0xe7c6664e1f8be6 0x39c62f390a8999b 0x2ec1134e7d8bf2))) (q (q (w 0x7060de81c103ba 0x3d2a74bc2b10149 0x393a75ec2b5199a 0x3af43af4edd8326) (w 0x3bae35686531902 0xad434c907b1999 0x144884ef78eb6 0x24c434b4f05801a)) (q (w 0x1af45bc4f118d3a 0x3cd607790d09e4f 0x26d43b18e271355 0x26c27a0c1731e7f) (w 0x2b227b7c9b50ec2 0x127624e87610ec6 0x16ac7a04f719c66 0x2c027bccf711faa)))))) (q (q (q (q (q (w 0x32ba7c4c39b2106 0x16347c28693199a 0x16ac712458d8a6a 0x190a7a0cf410d27) (w 0xe944f98a750a2a 0x27dc6378ada8c87 0x7c4321876114f2 0x1dd45f884b302fa)) (q (w 0x3dbc24e8599028e 0x190e0b98f791e82 0x2b1a637c5ab1fa9 0x1d8c4d54f4184be) (w 0x34242d48f79936a 0x190c0b987eb1a5a 0x3e6628d89ae9f0b 0x1d8c4d585911faa))) (q (q (w 0x26544da8f6f1366 0x146c5634f9d82e6 0x127456589ed1faa 0x51c2c68dfa9f43) (w 0x1d8c4e48fa08b1b 0x3e143218f9d0b52 0x27cc28d8a3c9393 0x1d8c7d089c915ba)) (q (w 0x3e147ce85a90ec2 0x2ea456d49c98c86 0x27244fb895b0a36 0x190c7c28f9d0b52) (w 0x3e147ce85a90ee6 0x68c1f146438c86 0x27262d58ea28347 0x3dba51ec49d1ef2)))) (q (q (q (w 0x28f42ca81731d46 0x16645dc4dfb82e6 0x28f60b98a3d1bf6 0x190a6fdc5991d45) (w 0x1d944cd4643947a 0x1d8c5204a3d936a 0x33c46afcd5f0eca 0x33c63578173147a)) (q (w 0x35843b08765148d 0x190e3218cf11ac3 0x31bc678c1731359 0x26547cc89b298df) (w 0x31bc5da8f8582e6 0x2d965b287a898df 0x31be3218f5718dd 0x5fa034c0690149))) (q (q (w 0x1d0c62d4f9980b6 0x1abc6374c5b8e7e 0x26ac3b389b098df 0x3e862d58f4e9f3b) (w 0x3e727d4c1731f3a 0x2f7c35a8173176a 0x16647a74bdf9f52 0x89604b82249f53)) (q (w 0x15fc16081110c42 0xf643ae839d199a 0x22a422c840107aa 0x39c0f883ad15e6) (w 0x1f54259817b02fa 0x16643a187750ee6 0x1f565ef8cf1028e 0x38cc539825f20f9))))) (q (q (q (q (w 0x278453a8fa914ee 0x31bc5ef87d5133e 0x1f5632181730e7a 0x3e72511c6431446) (w 0x1f940b98a2319aa 0x1f5481386430faa 0x37c23e47d58c86 0x33747a58b5100ca)) (q (w 0x12c475140df856a 0xb8c170836f18aa 0xeac593824b132e 0x1d0c5c6893f110a) (w 0x1ac47ab89b3056a 0x5cc69280df135e 0x3e7206fc9c91ef6 0x37e06f81731776))) (q (q (w 0x12c68418b7d16d1 0x190c3ea8f9f01bd 0x1f5615d869881bf 0x2c40e586651859) (w 0x201c0b9851d0306 0x2bcc45488811186 0x21a462d87430756 0x3e1228ec6a706d2)) (q (w 0x3d52332cf4f1faa 0x16543324a238f1e 0x1da43b589b11356 0x27b2332c1731336) (w 0x37225a8c9dd0ed6 0x1dac5624bdf8a36 0x1f0c5c88eff21fa 0x1abc60b84c317be)))) (q (q (q (w 0x19942d58b511ac6 0x19ec24780148987 0x32b412182391d7e 0x1abc25487210ca6) (w 0x1abc2cc87768487 0xda435390ba8e43 0x27ba5a8c74304be 0xea43f28ad30a36)) (q (w 0x305c3e182430e42 0x130c33285990d5e 0x15f2121c64301be 0x1c842bec7590fa2) (w 0x1abc2cc86990d36 0x3c6c53b47218952 0x130c12187208fa3 0x90e32180df0cca))) (q (q (w 0x1472390ceff1c25 0x7c1b4825f1d0e 0x2d441b4804510d2 0x230c60b869f18b6) (w 0x97c3a183ab1102 0x166455787211b12 0x34fc32184c30cca 0x376a261c0df0486)) (q (w 0x1c846c484c30a36 0x190c06f82431a7e 0x283437e8e4e8487 0x146e0058c0e8987) (w 0x2c00980151219 0x40e06681028a3b 0x190e4cd876b1355 0x190a332c20f0149))))))) (q (q (q (q (q (q (w 0x389c3588173176a 0x102c1ad84568c87 0x37c32182428e43 0x1d0e00989288c87) (w 0x90c3218f9f1ac5 0x187c50340df81be 0x190e2d58f788487 0x5cc3f38e331faa)) (q (w 0x2b843b18aca90d3 0x2aac37389009357 0x240656689ed158e 0x2aac557c6e71e3d) (w 0x24043b18adb13ee 0x1cf43ba8ea30d3e 0x29ae5358ad49203 0x1fb44d588691201))) (q (q (w 0x51c60e48698fce 0x21a671388689203 0x25bc37786e7141d 0x21a406f496592ca) (w 0x21a4713864290d3 0x190e0b980df0fce 0x21a6570876115b9 0xc401b831d12c9)) (q (w 0x2941ec8ccd068a 0x118c52a846501ce 0x5f40bd821b0416 0x29743ba8f9f0966) (w 0x51c5f8804f1202 0x21a42cc87ef0fce 0x3dbc24e8d611ee2 0x5cc3f387ed0c86)))) (q (q (q (w 0x8444e7403181be 0x347c6738f9c81bf 0xc60188ce302e6 0x5ce10d820b0149) (w 0x1ea2108c79b1e65 0xdec17246439a86 0x1e5c6ce42e5856a 0x24060a18bf886f7)) (q (w 0x29f24b2c6fb0cf9 0x543a14a7d89c2 0x19475e47438016 0x1f4c5184065856a) (w 0x1d8c48e47d38062 0x48c7424aab91ee 0x1d8c4e64b51821e 0x446c24bdf93ae))) (q (q (w 0x2b0c3b18ab8981f 0x30c60908c30985b 0x3923eac65b0fa9 0xe7c29e8149154e) (w 0x73e0e78f0c8a7b 0x37f2553c2bd1851 0x44448e4c2986ba 0x2e9c6394c55820a)) (q (w 0x8c41d54c5b9d42 0x11c6bc897a8463 0x14447114c6f8086 0x347e868823099e3) (w 0x34960fa81fd0ffd 0x40a69fc3671975 0x44448f41038046 0x41c08b8e849ac7))))) (q (q (q (q (w 0x420c3ca8c3d1b0b 0xd7422f4d898726 0x372614380169b3b 0x340c88d910149) (w 0x1a602480689b23 0x213420480b708ad 0xe1c2678e791dc6 0x2c442644cf8f12)) (q (w 0x37f610281ba9bb7 0xf4c709c3452185 0x2ae2711c39b07ee 0x2be45e64ebd8b46) (w 0x1e543dd4bcd95da 0xb7471d83d49d7f 0x22b42674f0d8736 0x133e499893f1126))) (q (q (w 0x5c479782391b11 0x5c61c983b9076e 0x1a1a71dce3b1e5d 0xf623e2c7450f8a) (w 0x19921ecd08b1d2e 0x83c0ba4665840a 0x814052420f80ce 0x184088820f02ea)) (q (w 0x81608b83ba82eb 0x3a5e1388281126d 0x3c7e13882811249 0xa9a7a5c105002d) (w 0x3d2a42ec7f710ba 0xa0400b4f4b8222 0xac416f4f5584e2 0x77c112844a9ee3)))) (q (q (q (w 0x3de684a8a14844b 0x33363ae8ccd19e9 0x2cca67ac3670ffd 0x51c0bd8179017a) (w 0x1a41db812c9f0b 0xadc11c843d014a 0xb741ea80110012 0xe6c0a390831e1a)) (q (w 0x19243518f14825b 0x116469f845e9e2b 0x401a69fc3571a4a 0x34fc68fcd1f0716) (w 0x37f60c78dfc9a7f 0x51c5f8902908f9 0x95c5fe85b89f3b 0x22b44428d3e9f53))) (q (q (w 0x3eae2e485409a7f 0x3e747dbc75f07fa 0x44004865b0476 0xe4c6c48795076e) (w 0x92617482488013 0x40a4083811708f9 0xe4c0a38f8517e2 0x35fe2f38d7e9f3b)) (q (w 0x38627e3d0831d09 0xda483a4ff186d2 0x2e1c6cc81829fe7 0x3a126ccce230802) (w 0x16e1cd8b0100b6 0x38c411f823b1f6d 0x36243ca812d0022 0x5f2004c3930012)))))) (q (q (q (q (q (w 0x3452096c4b3044a 0x1d1455942258726 0x1e546cc4ab38e92 0x1c647f8825f14b6) (w 0x1abc35a8ad1159e 0x16ac1b487751452 0x206268ac9ef14e2 0x2b3c46390370542)) (q (w 0x7d427486b50a46 0x230c22d873903fa 0x252c4a488ad10ae 0x2b4438c8d371fc6) (w 0xda434f897f154a 0x296c35784090f12 0x57c11289cf0012 0x27bc2d587751a2a))) (q (q (w 0x2132150c94114e2 0xb7422549418156 0x13404d809d2116 0x1c641a1404d8096) (w 0x16ac5dc82a085bb 0xd0e01c84f88543 0x3456083814102f5 0x2d5c34387451ca5)) (q (w 0x11ec2b14d899622 0x42d40258271210e 0x12e08d817b0776 0x12a0bdcb3302f1) (w 0x12e1c9806d1a2a 0x285268ac69f0ee9 0x2c6c53180c718b2 0xa861508ad49b33)))) (q (q (q (w 0xb1c7dbc9710ee9 0x40464b88bb4a00f 0x28ca809c2c712e1 0x23ca519c40f0812) (w 0x19aa80fc28d04f2 0xe545a95021890e 0x40b61468016a04b 0x1a6281ec0b91099)) (q (w 0x12146d04f7f9efe 0x80610084a69b43 0x2bea81fcb171915 0x191c33b504d81fe) (w 0x194c602504f8906 0x36141dc4c058d56 0x2f426c2c3950f2a 0x317c3e486090e22))) (q (q (w 0xf141e4829b0e92 0x414614383bc97a3 0x415e16b8e8b00ad 0x12fa130c2612041) (w 0x116227cc4f90076 0x304a427c0ff109e 0x3ba41e34c1384ea 0x372e1518dcaa043)) (q (w 0x2a838c5331ab5 0x17fc041828b1962 0x41ce3ca8e770bd6 0xe8c0c890b30025) (w 0x224442b8228a0f7 0x1c643e6894b1292 0x389c5164229881e 0x3ae4732866ea10f))))) (q (q (q (q (w 0x3996353825b0dd6 0xa8c35287c50111 0x222c4a3888d10ae 0x2b5c3be8f1a8f8b) (w 0x1b9c515488b95ba 0x3f5c4a58d6a9d73 0x242c573508b881e 0x1c6435280890f8a)) (q (w 0x242c3a48ca89217 0x45c73047c58f8a 0x2b9e0f281989217 0x1d7c1fb83fd0a76) (w 0x36141db823f0476 0x3ee229dc795072a 0x1e1e3e687cb0f0e 0x3e2e7dc8f8b0f91))) (q (q (w 0x14ee29d80111b09 0x35a26c2c7191b11 0x194c7bf8e2f0df2 0xe845a94d898d52) (w 0x38be35a8c4696a7 0x11ea7bfc40f2249 0x2d841dc803b072e 0x31d408d8563077e)) (q (w 0x2b9c1fe50a38a6a 0x1a4c5644ae787ee 0x126c17e800aa157 0x14dc29c847f07ee) (w 0x5460a8875d0eaa 0xeea24dc9330f55 0x42ce3ae8539203e 0x2c2c5ab8d7313c9)))) (q (q (q (w 0xc4c51c86009ae7 0xc4e0dd81bd010a 0xefa114c7c50451 0x18067668df31b92) (w 0x103c11447c5939e 0x8a47128ad08453 0x27bc1508a430b56 0x1b9c2b94dc994e2)) (q (w 0xdbc86d50b786d2 0x16ac5dc8dc8a17b 0x24dc74b8deea187 0x41c26f7cbc31756) (w 0x2eac48e4e9781de 0x41c65138bc30146 0x8c27e2c06d1f89 0x8c640d87ff2012))) (q (q (w 0x40265938b1d17d9 0x5a867c2331661 0x28e5e180a31756 0x43861cc81070775) (w 0x129a873c1f50461 0x347c67a50ef916a 0x33d6456888508be 0x271405b832b12e9)) (q (w 0x35e2195c45708b2 0xa8c8604975a1de 0x2e5e08c8b96a183 0x43be083811711ed) (w 0x351c395c72b0ac5 0x1cac6414d478926 0x430c56a472b8926 0x2794065832aa187)))))))) (q (q (q (q (q (q (w 0x125c75a432b8046 0x19fe35a867f0cf2 0x27da75ac113077d 0x33244d050f79fb6) (w 0x11de23b84731502 0x3a3287fca9b0755 0x3a5a3c2c7470f0a 0x3ee43e44e978716)) (q (w 0x443e5dc8994a217 0x444e2ff87050f7d 0x3e4a33cc6550cf1 0x220443b83050de2) (w 0x104c65d8a9b1652 0xc1612b83650822 0x1bc635882b505c1 0x36a41fc819314f9))) (q (q (w 0x1e5488980c70736 0x392e72583d294fb 0x20ae67c87151055 0x40dc567827f2141) (w 0xa6c15a8ad10e32 0xd4c895813107ae 0x438a850c45d02ce 0xc5c0cb50e38bd6)) (q (w 0x41cc26e41978106 0x3544727907b159e 0x11740f8816121c6 0x137218bc9ef2256) (w 0x393c83d8cb10106 0x32c63ca80c71302 0xe243e4871d1bc5 0x41ce1d7901b0e92)))) (q (q (q (w 0x3a3473987472215 0x1e1c839888311ae 0x27bc3538953090a 0xa2c00c827d159e) (w 0x32c435e84dd0496 0x7dc8718e4f20f6 0x29c03f90a103e2 0x2a243d1839b1602)) (q (w 0x31c07d898112fe 0x1e1e4e787952226 0x41ec658827d09b9 0x1e5406389811c9e) (w 0x23644428d329d1b 0x39dc2768c191bca 0x17ac0c985cb1f16 0x44ac1b68e8d0b5a))) (q (q (w 0x2a245528f8d08ba 0xe143ca80fb12fe 0x27bc00c8b848b97 0x393c83d8e8d09ba) (w 0x31c4c08a89154a 0x65c3df4de58f2a 0x37942f5819321c6 0x4e42e581f103fe)) (q (w 0x290c1c28e0b026a 0x1e5488989810f0e 0x1fc18b4197939e 0x31c4c08b011772) (w 0xc5e2c387952226 0x1d3c62f90cd170d 0x2d5c5768af9129e 0xd9457188a5114e))))) (q (q (q (q (w 0x23a42ef45cb81f6 0x32c401385ad0ff6 0xe2c1258cc909da 0x253c649874f0712) (w 0x1e8c5768af9179a 0x67c07d897f1512 0x20d44a281968f0f 0x1e1c45388891212)) (q (w 0x1e8c2e58a0d2226 0x27ba0cbc19f0f2a 0x36d22e5cfa91772 0x32c44f785eb1866) (w 0x444c649824b1772 0x3d9c52147878f2a 0x22a422c831702b2 0x1e1c4408af3100e))) (q (q (w 0x65c2c385cb141a 0x300c567419781f6 0x27bc12b825f141a 0x92c0448ad1052e) (w 0x2bb44a78c930e92 0x290c45288a716ae 0x273c6fa884f08b2 0x18442428bb2862f)) (q (w 0x3e2c7c788f5159e 0x2b44401912b141a 0x1f2c22b8ae30b6a 0x22a41f18e351cd2) (w 0x7dc4498b5711ae 0x21ec4418af303fe 0x395c79e8789070e 0x2a9418b819714b6)))) (q (q (q (w 0x26b407d897f1512 0x1bfc7274197a186 0x9943df8acf0df2 0x2bb45e68c930b9a) (w 0x4394649431781f6 0x173487445cb929e 0x20fc36b850d0ebe 0x235c725879507ee)) (q (w 0x7fc65d85cb1106 0x2a9418b88a708be 0xfdc07d897f1512 0xe6c1fc8193141a) (w 0x1e54200840f1486 0xaaa18bc40914ba 0x466082cf0d4a 0x32ec182880710be))) (q (q (w 0xecc0ff81611102 0x2ee44f782571852 0x2a940cf83170b0e 0x104407d897f1512) (w 0x1e541cd83f705d2 0x103c521840914ba 0xaae50683650802 0x378c42280730351)) (q (w 0x94c131838b114e 0x37d4886870d08be 0x28341b282ab139e 0x604208841301f6) (w 0x29743ca839b07f2 0x10042078a430812 0x1fec36d882a8557 0x1d341c4838b0f7e)))))) (q (q (q (q (w 0x17442eb80210e92 0x6a44a78c930b9a 0x3ec4228aed179a 0xc5e74d8166860b) (w 0x2a245528305106a 0x19fa182c0fb12fe 0x92c12f8acf0e02 0x2ee44f7912b221a)) (q (w 0xc142c390350a7a 0x29f409489cf1bea 0xfdc0c082e90556 0x29741cd879507f2) (w 0x100420784091486 0x26b44c083a5032e 0x16c42ef4197a186 0x14cc0c442ab89da))) (q (q (w 0x22cc24441898a62 0x65e0cb8aba860b 0x2b446498a0518d9 0x2b3c38c8aed126a) (w 0x60c76b8b5f114e 0x14f64bf8a89154a 0x2b3c56886e71f5d 0x27bc3be8cdd1ef6)) (q (w 0x26b43f88ad30a7a 0x26b229ec1972186 0x3eec7f345dfa186 0x7fc49c8c8b1d96) (w 0x3ec6498bff15e6 0x173c74a467f8efa 0x1b5e57690fb075a 0x2bcc2e789391915)))) (q (q (q (w 0x229c7678fcb16f2 0x3ec37686df0dae 0x22147678fca8e03 0x1c04636893f115a) (w 0x44ac33f824f04ba 0x25fc5448aa513de 0x1c6481c8c6c8f0f 0xf4c56886e70536)) (q (w 0x1e1c66e8f7b159e 0x1fc45698a430736 0x103c20984110bbe 0x14f60cb853d0802) (w 0x39a476585cf1f15 0x2b4c5ab893917d6 0x2bcc5528a8912fe 0x395c0ff81f710f6))) (q (w 0x1e2420489ad1a7a 0x65c861853d14ba 0x14f6029816c832f 0x273c6fa85d9207d) (w 0x20ae86c8e4e8f0f 0xcbc1971575 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(4,42208120870463230253684446949348278425),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(18,1035930730243580061),(24,974901),(26,108312365498509),(37,7969952807180618244249),(38,139650863128711),(43,1188963496839159812),(44,1188972292932182020),(45,41542168132012850288212991240467193990),(46,1044930232648343685),(47,1044953874564259973),(50,1040457420286353577),(52,95668116070537),(53,1044931881915957393),(55,756688309946753156),(56,66498742336053757865033852),(62,22838394147670992534588661047346903572227323732101),(67,1139539363417579677),(68,1720444884832018494),(72,14942214005766452543494),(76,170978420703273),(80,35666521794940442994188313),(81,123157450399897),(82,95668115996806),(90,1153060607593128069),(95,84628054283725385901482004),(98,1044950023857815697),(99,102815948365981),(104,7121298991500185804953),(105,130869245464505973024653331),(111,1008912430208851996),(112,17181761751),(120,84628054184646193965113349),(129,1703885825975744321955822492098566),(148,954862087519273109),(150,345765603100845316019676319616147666444438),(151,16980123801),(153,4605660599075025442605731966523623822646706182),(157,1764762774112797123438590556241924),(159,10256777044239291965458),(162,8302007728899599098009),(165,968378385771675807),(166,130857387704535),(167,963857191877664914),(168,534854480056560543610554261638),(175,100617461932185),(183,38388006913682204338290733),(184,9335029885232792117401),(185,869290396399902854),(186,52594508859882547132285061),(187,9372081023559176552617),(189,65288746569245809509040272),(193,175926223028265),(196,10404346509172259651611),(203,628941247625155847090751414325),(209,777463220340090712152300855325),(215,76776087740495372103254052),(224,554663635604186041877978603668),(231,3501383072076922303766703468608220092350824471),(240,9445881521095975379103),(241,117658147291287),(244,100617260679327),(256,30830228135087779023470596),(258,815249400096039045),(263,6235706646178032681105),(264,1148522371134759059),(273,1008911880453062808),(274,117110270763161),(276,4686004476107467186217),(280,51177326554227825285614408649511403526),(283,124825206662251983023669283),(288,819750801170038951),(289,9408830389920846012573),(292,8338730053320861573163),(296,13134568226422339739683),(304,107598235323386772274356229),(308,89162965020890133151481862),(309,11419197076555677939049360733958707010131013451780),(310,995382389537726610),(313,9445602263283052814470),(327,579421832369809290518511001762),(328,1026919682631073957),(331,127005875314844),(332,9335016377732713341080),(336,9371954901326381654134),(338,314473646569911892749278756912),(339,10846928735012546469922),(340,10847144907794660253730),(341,57828314142946322554349905513990545428),(343,4058747622506614882349),(345,9408884439714182324393),(348,140752455393491),(351,819750800968704162),(352,1035923583082487970),(353,17114833065),(354,1139516821147672745),(357,421996660355358394052522362193109764456468),(358,636378257774015594384877731990),(362,89464348029142592689324040),(366,4685936921013544984621),(370,574474000815766656490729963654),(371,70126146966182303028650117),(374,3122224120148755144278218918196238449356472324),(377,15768827496442123310264593983873584913044992463107832351424518),(384,128655344099495),(386,1787975236655292420),(393,2810198823243954803970044866788049616926457988),(395,693303852728554668921335259156),(396,463926290647785517),(405,29233489522750069109102477161628479718023365828614),(408,17614096554156082120569493596040986630),(412,96768366002340),(417,574473094970082793244553552008),(424,38387379733410688073596969),(427,1441221704109383721),(431,90673421170501635002310673),(441,9445602264932320256134),(445,1153061708111863998),(446,292179540974397115527594188822),(448,208915598884909),(468,141302546022500),(482,1396149973036613654),(486,139104999973021),(488,104465887019143),(492,7010586999660775391376),(495,2150098839976533167854894152990724),(499,127008760971375),(503,38387379737915390433820708),(506,104466155389082),(509,14794640053176776130566),(511,41542959220268933917647492475379703954),(522,420603628787006256175701531918310716899334),(523,11437512782895235981337),(528,519972560624343499848986184133241045385222),(529,34897455101275552323140190044093742336648392548358),(530,311984466277949303550063656966),(539,9445881489758954430598),(548,33249297322493342369841184),(550,1062977070777991381),(551,4686035995256739479588),(566,9445881489759692783776),(568,89070240825411),(571,12544740816812287483957),(573,887298196832829572),(574,109412279795844),(575,950348591616016516),(576,1022406185653944452),(580,1459212463857246212),(581,1459221259950268420),(584,1044961021390069893),(588,1053968221517553861),(589,226507784929372),(590,139653413519479),(592,1026937276964839556),(594,21878194247),(595,21878325319),(597,15436792007),(600,9408663734191557648528),(603,127007888580761),(608,3456776132010745004018079223040450416768843780),(609,9335119977568653639724),(612,1022615245954447485431978565673),(614,14942340130748496445506),(615,63307059358414575559230227174962429958),(616,923326993851793540),(619,17248010304),(620,1139539363417989148),(621,986377388634980484),(622,1058434982672908420),(624,128657491853447),(627,12544182333624384331796),(630,12544182333624451440660),(636,70126110225840184721973384),(639,1153060609606656197),(641,15436816583),(643,995408229403304106),(645,71334925328957726195556509),(646,139104060407995),(650,8486529193584326156325),(651,4686036005155766804525),(652,125908847075476),(653,631420150498008126055739801686),(654,1053967671761666148),(656,13577290084189758423057),(657,184723389906960),(659,8117310574342186303621),(661,130307161989264),(662,3984960646211776692265),(669,76472491032849636998193286),(670,84628054184646193696636933),(672,981902380739747986),(695,176480140107884),(697,4686036004053637849136),(700,1892565),(702,77682892826202636354773190),(705,633902377437122862257838407832),(706,208915598516253),(710,8523368657785120546969),(711,1148541614803312800),(732,1441187619047579689),(733,129661795582611912733114394),(734,76775054655265005635027096),(736,1153061707172241598),(741,983017481616946023962465476614),(750,262471399174598936929398964252),(751,1144037463540285464),(768,8264956591673061908508),(769,1058469072567173276),(771,348491019256973627137581254768073674834054),(776,1576312102422495262),(777,1576329145188302878),(778,1576329145188270110),(785,1008928926708973726),(786,103367511405016790554009622),(787,8117382639083049926789),(789,42706013458937791491478316401236033688),(792,77681785949494568201404549),(800,1396207702229082167),(801,37783433354957087979618340),(806,2048768509300306193827614299308036),(808,2150187987981889633573664434176034),(812,11806740463766819119143),(814,1144019865918300224),(815,1053968771944571042),(818,783714856385847430),(828,1062978720246833316),(831,11602063158597916142066056915541267563296248242182),(841,1892505),(867,124826092376219787239112746),(873,1026919682362613907),(875,567611759361705387738036231617834309959684),(881,13134563722822712401961),(888,1040432131049070756),(896,778601280822088509999584936153655040504716594353075699716),(900,138554371768492),(902,25692071982258723265708057),(903,140204578537530),(907,90673421260580225223573545),(911,13503584176538450182190),(912,175926222970927),(915,11400574252703558221860),(916,131407344877742),(917,69823915664425223462224006),(918,26296534919090384597655577),(920,9298208420038216753177),(928,1153060607123234942),(929,1053962173263577112),(936,15643388478538002350130),(956,140202833797289),(962,6896333739492785165717875596689428),(963,554644290392851325101875380249),(972,15237393441090730926099),(976,628949709146599426510627586180),(984,13134568225872584024105),(994,1008905833944465436),(998,1720444884026638398),(999,103367511432038939215175702),(1000,623979812740633613484968788009),(1001,139652339499127),(1002,1044962120432017571),(1017,14351864145614343290884),(1018,24483625881570601938845702),(1019,14499438098204019703812),(1020,9445602261084298018950),(1021,14647012050793696116740),(1022,14794766178158820032578),(1023,14610172612439680614406),(1024,15089733908562725355524),(1025,15089787958356128956422),(1026,93394131737694472273362980),(1027,3481897),(1028,3514653),(1029,3547417),(1030,15237402452140222726169),(1032,3252489),(1034,3219725),(1035,3350797),(1036,14351918195407746891782),(1037,14462598659850004201478),(1038,125908847091925),(1039,119997251088368065889599494),(1040,127242468005662085500534803),(1041,8707732492637753811089),(1042,208915598639181),(1043,2251510887994791519974630409420804),(1044,13134550211474074476585),(1045,70730425507639618738471069),(1046,797232802361991302),(1047,3252503),(1048,1744480360882367976155257424183302),(1049,102816485318825),(1051,3449113),(1052,3121433),(1053,208915598884965),(1054,3219739),(1055,1067482317055287474),(1057,3350811),(1058,3416349),(1060,1126002723462176941),(1061,3547421),(1062,193132549993065123368197554182),(1064,3350817),(1065,15532708014095745040434),(1066,11474424317879643684914),(1067,3481959),(1068,1053962173800874068),(1069,118761483714644),(1070,1338772745269375909803418336673796),(1071,3252519),(1075,3449129),(1076,1144052859253260407),(1077,3547433),(1078,3219755),(1081,3416365),(1082,2531629),(1083,3481901),(1084,3547437),(1086,11400484171913575448596),(1087,193138292981076167406993350660),(1090,3547445),(1091,1785067466335404185729185746173972),(1093,623991301446746810569585999913),(1096,3547447),(1097,3383611),(1098,3416379),(1100,3547451),(1104,3350847),(1105,89070240825423),(1110,3547457),(1111,14499618272979467206722),(1113,3252549),(1115,3252551),(1117,14352044320389790793794),(1118,3318111),(1119,15369314457),(1120,1441187618107891729),(1121,3481969),(1122,15053020595190753755202),(1128,309511609325692414002767011862),(1129,3449173),(1131,3514709),(1133,3383639),(1135,3449175),(1137,3514711),(1139,1044961021926867092),(1144,774708206148550700),(1145,756693807639068712),(1147,1144003375592931454),(1148,9445872497403776942124),(1150,3416421),(1151,3449189),(1152,1148518522240098457),(1155,1616852746614145072),(1157,99517413400709),(1158,1026909785281298532),(1159,729668911339962396),(1160,1035916984536039526),(1161,1144053408405110812),(1166,963859390498111574),(1167,810737003167514676),(1169,37783433399989785114329138),(1170,864780198695960640),(1171,819744202422255670),(1172,729666712316706840),(1173,1134996176338190460),(1174,126456052408487),(1175,141303285129407),(1176,128107467563177),(1178,3416445),(1179,954852191243370580),(1184,193132549993065123368197529606),(1185,12617996332616766644249),(1191,1387155418031472665),(1193,257522056795314166893839196185),(1196,425883413369146834369548369936),(1197,17248010364),(1202,8671001163216125796516),(1203,140753059455191),(1206,13577290084189959725097),(1207,4612172439626294001684),(1208,139653614125096),(1210,970648358311206203257147531286),(1212,49183545415209925350475182844405882886),(1233,9445872497404179644460),(1235,75565759788164616591442071),(1237,1144052858179518583),(1250,11437512784544503603238),(1252,15503532185),(1266,11437512784544503603222),(1268,13134568224772870971428),(1278,17181761749),(1280,31060032041904160473561125012703293039438213578768),(1281,1130522268021588116),(1283,8191345281056015605917),(1292,130857387704486),(1295,1035897741270368296),(1297,140204713033918),(1305,837769594772398143),(1308,8154447271713762754692),(1310,1144014371111755800),(1319,1008924525172277350),(1320,99517815881786),(1321,7084373982552615551020),(1322,9482495749232052674710),(1323,140754468700286),(1326,1523770),(1327,69218973125743600821543046),(1331,119697676230353639839383581),(1333,139653010866295),(1341,8117540287062857556101),(1343,1026913082406707240),(1345,58337570675921678262050950),(1347,1148524020402372762),(1349,62870636635070970534658181),(1351,1148524020402372778),(1353,140200283398314),(1355,11806208975237504303121),(1357,14647012061241271173124),(1359,619040749957517312626043273378),(1361,61963942288379895728021637),(1363,8523238035801391882390),(1365,9371909848834950332535),(1367,196271215165541),(1369,4538385488073688784932),(1371,1013405584475791494),(1393,175926223028269),(1394,1031445275444158674),(1395,75565907348601459046580370),(1396,869299743993495686),(1397,71333670855769177309012108),(1398,3416373),(1399,117110136520861),(1400,208915598770235),(1401,3449141),(1402,2150158270771006118228631549427716),(1403,99517749035029),(1404,3416405),(1405,169328482099220),(1406,3481957),(1407,2924853),(1408,75564763632451740893315206),(1409,75564763609927145485369478),(1410,25942680003081725013854013281011702741382419578886),(1411,11843278096073809510408),(1412,1026915284316102803),(1413,3383607),(1414,1013405584475758726),(1415,32644797613767974040477737),(1416,3383655),(1417,17181614233),(1418,3121473),(1419,209461327675424),(1420,71335257271255916770336908),(1421,169328750534676),(1422,3121461),(1423,37783433354950488090910740),(1424,1387164214258737193),(1425,841869352860943665953132683284),(1426,9482657895311513690246),(1427,1387164214124494893),(1428,1387137825644060713),(1429,886458763938104537794700689430),(1430,959366238378950813),(1431,23575750763100529028571140),(1432,15237560108916392214578),(1433,824256599149428880),(1434,1711436586065502237),(1435,990910679572750483),(1436,4612100397977322299417),(1437,3121467),(1438,1441187619047448601),(1439,3210116305033915211784),(1440,122060220833990),(1441,4686022490505976725552),(1442,1126024166355148978),(1443,8523427179288354660498),(1444,17614096554156082120614530692296097798),(1445,1441187617638162457),(1446,7010587002409554411578),(1447,1008897586063261782),(1448,75565722854139123649912966),(1449,1139534964633067683),(1450,104465887043734),(1451,3383679),(1452,1396185707433091110),(1453,8707655931444088447109),(1454,4685936901221932990496),(1455,38388006990268137216655401),(1456,14295670931),(1457,105564995911839),(1458,4612235518062315241520),(1459,959367336212717704),(1460,57430728741759516167766150),(1461,1148524020670529670),(1462,209461327560736),(1463,17181761765),(1464,9445881521096176885894),(1465,8302007727800892760212),(1466,238048629882912),(1467,7896030720147173081234),(1468,2150158270771006118235229424582662),(1469,1148522920890466438),(1470,1148522920622030982),(1471,1004422574141300882),(1472,2548009),(1473,1148520721598988442),(1474,421969742677092898114105378711087295365124),(1476,8707655931444424056965),(1477,17181769881),(1478,208915598860389),(1479,1053962173263806516),(1480,17181745368),(1481,309516445619203623138613297164),(1482,7859114700806403817619),(1483,567045152502920110435028082822),(1484,954858789118541908),(1485,38387896057571878250078249),(1486,139103792013465),(1487,869299743725060230),(1488,12550840484),(1489,92919873962120),(1490,855784545655709849),(1491,2629941),(1492,1876184),(1493,12147957907),(1494,57430728737258116637507642),(1495,14020088513050138288157),(1496,1876121),(1497,12544177830023884120084),(1498,1900697),(1499,128104379760680),(1500,1769641),(1501,1384601),(1502,15369412771),(1503,84122707067016),(1504,8191345281055680061597),(1505,12148088995),(1506,11437445230550092947478),(1507,869292046204256390),(1508,37783433354926297895436300),(1509,139103791751321),(1510,15384998937023700443156),(1511,869292046472691846),(1512,520002968925802111189686861851434305380374),(1513,1607853794636169308),(1514,869295345141883030),(1515,8043699254927503499411),(1516,53199119402195294268555396),(1517,869290396399935622),(1518,9372072020758840697010),(1519,1144031963566235676),(1520,1044961022799683748),(1521,16980443329),(1522,1900757),(1523,1745065),(1524,9408708772936878891142),(1525,208915598639163),(1526,1711437685778587693),(1527,1040450275608510614),(1528,76775054659769704774033558),(1529,11806208973589176516640),(1530,1153061709319864540),(1531,11806488200064876650521),(1532,1148518522240098454),(1533,1153060609605869661),(1534,176475173322772),(1535,2398315446753187594260),(1536,1031427131153162388),(1538,1139537714687156397),(1539,1062977070912282820),(1540,4462664967283386772967006430208036),(1541,16980312257),(1542,169878908960800),(1543,8523359632991330787480),(1544,4482954797575102453441908524089478),(1545,8707705475438841536675),(1546,1391648023146528800),(1547,140204712984792),(1548,217903139613398485610763853829),(1549,70730204146705234585125013),(1550,106115422937238),(1551,9445746396616225038496),(1552,10920927384338698674214),(1553,1843369),(1554,11342643224),(1555,17181253785),(1556,2398315445104255696916),(1557,140200283398294),(1558,1144031967324332116),(1559,102816485187737),(1560,9335025397028340801693),(1562,9371810715761507786807),(1563,9445881521098324631742),(1564,9408979025751650787518),(1565,7121298993149788790918),(1566,12282405012),(1567,1031423832416919700),(1568,140204713132252),(1569,11585104753182225391642),(1570,16980123817),(1571,1062977070778040533),(1572,9224214310602354712733),(1573,1053966022695624867),(1574,208915598639155),(1575,1396185707433091094),(1576,1535796200598241372),(1577,37782326356633139330547744),(1578,7895936133009253769302),(1579,88521223381056),(1580,1387137825308483604),(1581,4685765761137155317796),(1582,824256599484997779),(1583,1720444882952634419),(1584,11585127269531094761514),(1585,1067479020399337635),(1586,7971868418978875625020946746196004),(1587,1582191373794443236556237485244420),(1588,1139541012483776675),(1589,4353710854812477866004),(1590,208915733127276),(1591,12618536781614682906631),(1592,13134644787066249322537),(1593,169328750534692),(1594,118761685926023),(1595,972894631594500229),(1596,1062978720045375657),(1597,37782732306603249683062825),(1598,1441221704109449264),(1599,534855084482612888824553070738),(1600,8560320698775009304709),(1601,127008962683044),(1602,1004400035360940166),(1603,8523427209525125423213),(1604,5152289178844166540922229622046878),(1605,208915733127260),(1606,2555776747748960717202868393869318),(1607,1008909132882002052),(1608,15369773209),(1609,1387155418031357977),(1610,1013427027301343380),(1611,89464311135655545251635236),(1612,57430876315712655801376914),(1613,208915598770275),(1614,114861087508179586827198500),(1615,1396180759362289671),(1616,209461327675440),(1617,4612172442925231693872),(1618,4685765761137155317780),(1619,562985691509088301),(1620,11437445230550093021225),(1621,127008022773910),(1622,8523427204578195865762),(1623,968374537145335961),(1625,2629913),(1626,217897094246408121622296969236),(1627,3712121714295909716684660910792724),(1628,3514649),(1629,119688341966159519812812806),(1630,11437512782895236112425),(1631,8707786537483153735837),(1632,89464347790447414392070149),(1633,104465886945443),(1634,1153060607593390253),(1635,208915598639149),(1636,102761941677051505598177305),(1637,8707903660214080315556),(1638,7969961814379738636420),(1639,968378385771675801),(1640,139104060408001),(1641,141302278135934),(1642,17181712537),(1643,129757741858980),(1644,17181745377),(1645,1396170314471628838),(1646,17181745321),(1647,175926222856224),(1648,16980385945),(1649,2097305),(1650,17181950078),(1651,2097367),(1652,16980598910),(1653,1032473428561955796012945842181),(1654,17249050688),(1655,1261056275853246471),(1656,3763455571901072670726),(1657,15680484620968715952164),(1658,589382020818824303714407374620712511971334),(1659,107900466539568310081847304),(1660,14610298737421724516418),(1661,1031423832416952468),(1662,125906229543081),(1663,31434469602905265302405128),(1664,139105067114701),(1665,107598382910851810972770345),(1666,1040435979809603753),(1667,139654956523646),(1668,16980386008),(1669,2097377),(1670,8707786535833684967581),(1671,17181761752),(1672,11843273600171703156777),(1673,3800484171886946000916),(1674,1769577),(1675,1612358492500041798),(1676,26598323548540835505274888),(1677,125908847075538),(1678,16980386005),(1679,119997251088368065889673222),(1680,1148541614467727558),(1681,11437373172956055093273),(1682,119686534126683053747314694),(1683,4612172464367923232816),(1684,4612235516962534981680),(1685,10921224649951651635208),(1686,17181712599),(1687,37782178872765186853543961),(1688,309521886043754414385807376404),(1689,1387138925356941332),(1690,11363649243207575085076),(1691,1720444883556638779),(1692,169328482099236),(1693,12544339963460102823956),(1695,8782597818727640525625098340900870),(1696,108864805871769),(1697,14056905430107817787428),(1698,37782916828106975730884644),(1699,8449581680388622942342),(1700,7859263334438789087366),(1701,11437512780696078565398),(1702,26598323611591230288461832),(1703,32644797613767974040444964),(1704,10920927384338698674184),(1705,1144052858851360960),(1706,102816485245076),(1707,1148542163887808695),(1708,26296534932601183614009369),(1709,27808540860944495759736852),(1710,2941225),(1711,139652339515511),(1712,139653413257335),(1713,54407639334887458893611060),(1714,623989487800172859641375858858),(1715,114362364010649),(1716,129757876101284),(1717,14093884498194169839678),(1718,37782916814576383626125348),(1719,13614269152277721628763),(1720,131403183644834),(1721,68625776815248360883736397083658608693),(1722,4612235504314728464413),(1723,1135036313747824852),(1724,103367511405016791560798230),(1725,107901315423093412180975666),(1726,7969961814378463568008),(1727,9335106465120168443968),(1728,1387138925357015081),(1729,130857454854279),(1730,124826276879687122061869094),(1731,17248559230),(1732,76776124638487670919970984),(1733,12544200349122673451028),(1734,37782916828106973113630756),(1735,257507548283359593711190442004),(1736,463042169349179571497212215443),(1737,995415926924337330),(1738,11437445230550093045801),(1739,9298226489421435977940),(1740,762647837003685480734055014420),(1741,633902377437140877204492910726),(1742,1441187617906696224),(1743,8707908163811694452905),(1744,172881056715539494448266044985166612529158),(1745,8707894623874210668684),(1746,9445881513952169935035),(1747,1058450378587521197),(1748,1058450378587562157),(1749,972870438983245972),(1750,8191327264457341984921),(1751,37783433282890696774795284),(1752,1153027619291373721),(1753,1022603762377029074486142230629),(1755,1126004372998037667),(1756,102763306745121806009704468),(1757,13134568226422339821604),(1758,14056968457410037825562),(1759,792728653179756587),(1760,3137851),(1761,779215655408902277),(1762,1148548761762881719),(1763,959375033398083718),(1764,76775054551657472173531254),(1765,886400735498763035597401940009),(1766,13208440778806814089254),(1767,1049434381964599461),(1768,12148121763),(1769,104466155495574),(1770,1053962173263708200),(1771,869299193298362528),(1772,1126025815018324131),(1773,193132549993065123368197496838),(1774,1040455222940958856),(1775,12949965645805820968966),(1776,2535571098588731946571302363709446),(1777,67701543152012896275398660),(1779,6494033130150792765585),(1780,972865490979594373),(1781,7084009138749754892311),(1782,56830785000684663943348205588415135769),(1783,954862638147510356),(1784,127008021733399),(1785,12147990675),(1786,1008892082800304153),(1787,8377269068686498764120328312864793),(1788,26598766346968594762637317),(1789,127008022798489),(1790,6899798442230055862412),(1791,7896030721796641939608),(1792,484611276759048373525919907085713213300772),(1793,1053962173263904832),(1794,963857191877664917),(1795,15436816503),(1796,51510160895823749418672850371321397252),(1798,17181442112),(1799,123157517099111),(1800,141304223744064),(1801,126455314186407),(1802,1139548708125474840),(1803,8117382631936224231557),(1804,572013781887442992),(1805,6004063715210746646653125668298760),(1806,144296506903552030783294527347498240049158),(1807,9445881522747860590797),(1808,17181745367),(1809,9224407969235226517672),(1810,1892568),(1811,1892567),(1812,131407344877745),(1813,2097381),(1814,9371986446866886082728),(1815,129757741859029),(1816,12282405028),(1817,1876183),(1818,1720444883556614203),(1819,1035923583082487973),(1820,31133566412661804620914708),(1821,69520282108335583481053334),(1822,69519986951421555606069398),(1823,2810137),(1824,257511175503540295367743799328),(1825,1053962173263822902),(1826,7896030720147173081237),(1827,125359358844973),(1828,2398342471100536193044),(1830,129757876101325),(1831,128657894621388),(1832,1603340298196131876),(1833,1720444884832018526),(1834,172880391634971897449285331096375063085062),(1835,1387155418434150425),(1836,17181761761),(1837,1053962173935091798),(1838,1892577),(1839,138553565610086),(1840,99517413359749),(1841,1044962122310475815),(1842,4382581042785247441565352586066399522772369414),(1843,14093884496544902135855),(1844,1720444884563222575),(1845,1860053724232704050),(1846,1720444884832141391),(1847,193137990638882247014594248710),(1848,76776124651994072762384510),(1849,12544213862120780636180),(1850,84628312650750550461325332),(1851,1139548160047939757),(1852,1441187618846269481),(1853,1441187618846138393),(1854,9372085528807870210174),(1855,866660789699711173965964886036),(1856,3791295481418356150638031437196180165270667284),(1857,65305221574669726230795419363173744660),(1858,9224173766658688598148),(1859,202317119479856),(1860,1008905833407086636),(1861,10920940892388331929605),(1863,6004182572265815237814016784334889),(1864,10847144912193109418021),(1865,84628054292737532555853841),(1867,414379549934395411),(1868,105564659392553),(1869,104465887019031),(1870,1139548708125802560),(1871,8302034753247350358097),(1872,1441221704109482025),(1873,15503917225),(1874,1135035763589218428),(1875,911156513748434544607635947536),(1876,49851485795126143728871316108232327184),(1877,10920940892388331905032),(1878,8276064954694311554513083642109972),(1879,89464348029139843910148101),(1880,1062975419295498403),(1881,886463599936530901493638414374),(1882,99516809453721),(1883,980472087565787576298069237766),(1884,1026919679476473908),(1885,540417582215828345356596821566431277760518),(1886,977398777151930452),(1887,140754468831419),(1888,19647221523255592023654417),(1889,564532698138107373520033136656),(1890,1396215947962236935),(1891,819754649997312054),(1892,1031424932128849948),(1893,1711436586065502285),(1894,1008905833206161436),(1895,1441187617638129681),(1896,67703757013528611200942096),(1897,628911625031406149845175746576),(1898,402943173672859391269022351191967659212808),(1899,20771236167982662500094916836267859974),(1900,1071984270166646947),(1901,11031504262140027600902),(1902,8634085144975337824411),(1903,386269332112014665571836854288),(1904,815240603533221967),(1905,96725650673923516201844767),(1906,1711436583582261277),(1907,815240603533221972),(1908,14093884494345342009395),(1909,75566387153117803982545065),(1910,8486317514509389709340),(1911,127008627023958),(1912,572013781484757033),(1913,1042400220956592903248971210820),(1914,128105185067060),(1915,8560329682332482404521),(1916,17114661057),(1917,100617461989524),(1918,99516809453715),(1919,17114636513),(1920,55012803243485373355442204),(1921,842272647462354972),(1922,126454709936230),(1923,28412966877252667945926681),(1924,1876193),(1925,2150158270771006118226433197432850),(1926,8486344547653301584022),(1927,1008906933991997468),(1928,8781690634858845773990),(1929,70126220951332925597876386),(1930,13134644787066249257001),(1931,4612100396326310027289),(1932,4612235516959112183844),(1933,4612235513110821486633),(1934,4612235518062315241552),(1935,7084364968756828586048),(1936,4686036005156035559472),(1937,4612172457769041264672),(1938,123315045840711636725891138),(1939,4766589109642071602924424840478726),(1940,8560320693277451124884),(1941,14499438109751106387972),(1942,463926290647719977),(1943,100617462005910),(1944,1582191373794258791636246970105860),(1945,1126004372997906579),(1946,982950083301467680192250159110),(1947,25942680003083386629978382538154258800297690316804),(1948,1153061709118038183),(1949,15237542063728671211558),(1951,1144041309146636312),(1952,8412679115214369923109),(1953,1135009372893569078),(1954,69218973125743600217522310),(1955,125906229469332),(1956,117112082825364),(1957,1008895387510186133),(1958,8671001134076987064454),(1959,17114833112),(1960,2097365),(1961,139104999973077),(1962,1008905833676054674),(1963,17114833128),(1964,255035295425001064963810598944),(1965,1148557008368713906),(1966,4612140911130032021512),(1967,2393557092557860895820887300947988),(1968,569521333927362438717774790697),(1969,2072801),(1970,32644797613773472068378665),(1971,35666447904377508301316118),(1972,139103322153113),(1973,103065279977135281921474630),(1974,292182262422707962826025648148),(1975,1144040759390822424),(1976,6752301060730723270792),(1977,15571099863),(1978,2097257),(1979,13577299091390623776813),(1980,107603769666379853054386229),(1981,17181761705),(1982,2097321),(1983,68625776815248360883736397083859935285),(1984,2555776747748960717201219126427654),(1985,990910679573217413),(1986,7969961814379671527572),(1987,99517748977817),(1988,9224214310602019152016),(1990,1441221704109383712),(1992,103367511432038939215175750),(1993,1582216129874555527191914881269764),(1994,138002401026172),(1995,99517749108905),(1996,7969714099905478402181),(1997,17114529985),(1998,628943363688170165234767929497),(1999,1761449),(2000,17114833049),(2001,1126004372998103194),(2002,7464758726568265025863722975232025),(2003,9482702919763586662558),(2004,2398355981899217051668),(2005,963886882651070610),(2006,1715941285204647998),(2008,1603340847884836900),(2009,1031421083302305958),(2010,1044928033423794309),(2011,139652473274408),(2012,314470320990737138909272211462),(2013,25502392427),(2014,63140865323836744350787136037151031302),(2015,1657381293090267177),(2016,169334790332452),(2017,93095811537533775709380661),(2018,972870438983245845),(2019,9224196293453992312964),(2020,1062977070777917636),(2021,419240837358325359305714266051415610802180),(2022,119997251088368065554096134),(2023,28135322722119053798801067406695994182250092609540),(2024,140202028310681),(2025,572013781887410217),(2026,15504023768),(2027,130870573697653067947089961),(2028,208915598630941),(2029,15369699497),(2030,17114603673),(2031,124825944703176459411832854),(2032,3121449),(2033,38387896264764402700894256),(2034,208915598770227),(2036,118780098020886115820675078),(2037,65304004585526153747135320181203599366),(2038,17114661089),(2039,8302007727800892956829),(2040,572013781887442985),(2041,453139856263458032918628671529),(2042,11400650846886532259876),(2043,17114603733),(2044,21104029949712953097008352696126054425),(2045,17114603689),(2046,4686036001307274756144),(2047,208915598762029),(2048,120960709206164),(2049,17114341545),(2050,982954919004746136508650536964),(2051,139652473626750),(2052,4686036000204541804589),(2053,108203214755541699262816303),(2054,7969817686545936883848),(2055,9445881521098727104687),(2056,139648245415976),(2057,139653614477438),(2058,314474552895314696800511041572),(2059,108203546859985970909691942),(2060,208915598762085),(2061,11363649242107258019859),(2062,1062279495530088269697377804308),(2063,8449424029661579591720),(2064,945879886451055143739527192614),(2065,767592343199765657278839406633),(2066,1139534964633067701),(2067,17114603735),(2068,127005875265686),(2069,1153061707440677054),(2070,8449617691592382234770),(2071,96768365985945),(2072,1384537),(2073,1008923970248548377),(2074,1008923978503487577),(2075,13208400242012121243686),(2076,14056950469402760618022),(2077,1715941283929563174),(2078,200569862114963179866100531206),(2080,4686036001307275001894),(2081,819749698570919990),(2082,1612358492500041766),(2083,1603350193733672996),(2084,141302277570624),(2085,544758907139085341769740632196),(2086,1387155418165714973),(2087,1062977070777000005),(2088,815249400699977861),(2089,572025879065829412),(2090,963875884916981809),(2091,732940296198178650922051371024),(2092,140754468946013),(2093,99517144998021),(2094,1139515171880214682),(2095,8412530538214551486492),(2096,17047036030),(2097,37783433264874648796110868),(2098,37783433264874648796110873),(2099,107602662902291470788427879),(2100,4686036005155767099440),(2101,963869837402284118),(2102,123157450399901),(2103,572025879065829424),(2104,963863239258193972),(2106,55314923860285404409012272),(2107,208915733127213),(2108,127558382788732),(2109,75565907425167600715538579),(2110,563017030543646756),(2111,1148518522240229545),(2112,77076917049169904617586839),(2113,12282380423),(2114,229263006474348),(2115,118209580417076),(2116,11363649242107862163476),(2117,314474553264204522484333453353),(2118,1153060609606934763),(2119,1153061709319815390),(2120,8117409651884117090444),(2121,1603372185442639973),(2122,1603338098971156525),(2123,67103352950434546010480806),(2124,127004868001832),(2125,102816619552937),(2126,1153060609606901989),(2127,106115422937254),(2129,972895731307683993),(2130,4612154448318535475241),(2131,1144013822497103998),(2132,1144042962843959422),(2133,117658012663894),(2134,1153060609606901933),(2135,35665710021103761037115412),(2136,941344691298836612),(2137,69218862436271958973906984),(2138,815249400431583365),(2139,4686036000205347151913),(2140,15975348768584749072420),(2141,31434026890058544154198052),(2142,6899870508621260685452),(2143,2474746155116667824822939088732185),(2144,10920936398135492943908),(2145,1144037463540572278),(2146,5152276789468475225108085965226110),(2147,66498742336049359281422377),(2148,9445881505694423179319),(2149,9297974259800998035580),(2151,124826092412234286781227043),(2152,119988322805682997972582406),(2153,5152291646260583634121076054982819),(2154,9371972910221762240575),(2155,9224358429639325401245),(2156,986392784549593245),(2157,6899875013320668119180),(2158,15975348768584749056008),(2159,84628054184646193696653329),(2160,99516809420947),(2163,419244659132234348366789020977510809206790),(2165,841874792916514513888654041108),(2166,1153060607928541310),(2167,9371761230047717007486),(2168,869297544165146778),(2169,139104999932097),(2170,102762089264516544363667481),(2171,1144040213930033192),(2172,12550840468),(2173,1878069770264682516),(2174,141299459014710),(2175,119997251088368065553940484),(2176,17248010247),(2177,208915598860396),(2178,1157548810836099116),(2179,140754468946125),(2180,17114833101),(2182,2398315446753187569689),(2183,118757456674840),(2184,13134644787616005259300),(2185,1139548158436941981),(2187,126459139391593),(2189,7859128224800969089181),(2192,139654017663153),(2193,76776087740495375190638628),(2195,11437373172956055117849),(2197,123156577132593),(2200,810740296265924657),(2203,628942453340841138439009509417),(2208,972895181216448648),(2213,38388006922709196815654953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2208248 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2002427c7950f79 0x1c147014801826a 0x23d63768fb891d3 0x281a0cbc19714e1) (w 0x65c5144a058bd6 0x29f679d88ce940f 0x23e25c3c3931f2d 0x3e4a47cc7bd0f2a)) (q (w 0x3cac5c24c038036 0x32c657c8d3a9867 0xa0413d839911e1 0x34f65e183bf0772) (w 0x42c6dac11d11e5 0x37964db89d9018e 0x11c2705c11d1d09 0x392e4e1810b023a))) (q (q (w 0x13401b823b1d09 0x36dc7804e8d9c62 0x30f406b8e8c9d2b 0x3cf66e887c49e77) (w 0xee2740ce811a75 0x3e2e1c98bc31d9a 0x27a433584ef19f1 0x1d3462f87fb0c1a)) (q (w 0x3fa45c280eb1036 0xa7c14e805505da 0x33ac16882d91ca2 0x219c6028acf0d4e) (w 0x2c2c5ab88fd106e 0x117445288a71152 0x2b444bf8a89154a 0x2e0416742ed8452)))) (q (q (q (w 0x5740aa8f31078a 0x2832277c0f901d6 0x2f7434e460d9e7a 0x15ec1f787bf15a2) (w 0x409435386eb036a 0x43aa0dac79507fa 0x1c42e680870f22 0x15ee3d18cb503e2)) (q (w 0x21c3d987b70db1 0x89c2c380710ee6 0xd3c4538af90af6 0x6d422585b9012e) (w 0x39c4f7835d0f46 0xf4c5bb8acf0262 0x8fc13c83d703d2 0x37cc766823b0472))) (q (q (w 0x273c1c98c3d1c62 0x3bbc2ca8bd0836b 0x183c5e28ac515a2 0x317c1c7881b18ce) (w 0x2a245528b851866 0x22945ab8b0b12fe 0xa6c1518b4e869f 0x5ac1678131027a)) (q (w 0xd3c3a48e6682d7 0x5ac02a8053170a 0x2c2c5ab883710ce 0x2a9422e88a51152) (w 0x38fc0b4416b9512 0x30ca1a7c13d1af2 0x35e402988e51122 0x38b4562813d069e))))) (q (q (q (q (w 0x2a245528d890946 0x14e52189ef12fe 0x21945858ceb1865 0x13b4753434f90c6) (w 0x22244468af91186 0xb4475d8c330a66 0x1a9c375834f1d5e 0x1ffc40d8053159e)) (q (w 0x27bc4bf8a89154a 0x29f43c240539486 0xd3e3e487cd0e92 0x21ac1e28157059d) (w 0x1c741a7894b1122 0x8a45688053053e 0x7fc0fb84ef0f46 0x27bc1ae8a4302d6))) (q (q (w 0x2f42029caa51512 0x2c2c5e28ad11dde 0xa8c527415796ae 0x4c40ad82cf0536) (w 0x2294454886702ae 0x38b4567416b8b0e 0x8a416c8ad10d4e 0x5640b0815710c6)) (q (w 0x40d42c4816b08ba 0x27bc1ae80530b0e 0x430c30681b51486 0xfda029ca070bbe) (w 0x30f43ca8f331d1a 0x10245218a5d0726 0x14a0abc401081e 0x281c4e7815720da)))) (q (q (q (w 0x44ac3538e4080a7 0x49c06a83d70536 0xedc61e8e89006e 0x1c20abc39313de) (w 0x194c812875f0f66 0x1ad41a582c10ee2 0x36c1498b5507ae 0xdc093801101aa)) (q (w 0xe4c3d18c3d1c62 0x67c0ab819f0606 0x16240b5415783f6 0x11741768159a06a) (w 0x5ae4f781fb2256 0x4f44768e7f18bd 0x32d46198b850272 0x2a940ac8e9301e2))) (q (q (w 0x2d5c585897f1512 0x20dc4538af9114a 0x11540fd80f51152 0x290c0b58a0d06ba) (w 0x3c64f781fb02ae 0x1e5482e8f3b07ed 0x10245218a5d0726 0x419a0abc401081e)) (q (w 0x23f471882831c8e 0x2b441b28455114e 0x67c5c38297141a 0x5ae35882e282b3) (w 0xf1c044829b15a2 0x2fdc4528b0b16ae 0xe643c481270056 0x9ec69e8a5b0706)))))) (q (q (q (q (q (w 0x67c50688331f2e 0x6d60fd81591486 0xff437582e9060d 0x3d5414180d7159e) (w 0x1e541ca90f9076e 0x184445e88608527 0x1f2c17781870552 0x1cb469b8e6907c6)) (q (w 0xe345ac841718c2 0xb1c1498a5b0f12 0x22945ab88931616 0x7ec22c88a710e6) (w 0xd940fd81591486 0x88c0ab80f1036a 0x177c5038053033e 0x3e429e4053a186))) (q (q (w 0x5662ca8d5281e3 0xeda0c3c0431061 0x9d43d042238512 0xedc1dc8df3006e) (w 0xdc13a892a8527 0xa5e1db83b91be6 0x388a171c0c71e01 0xc92176c7530ca6)) (q (w 0x17ac0438c6905f6 0x8e400b40878372 0x30f41e9803701aa 0x10040dcce3116aa) (w 0x296c1ca840f1486 0x150c0cb8a290812 0x44aa17dc7c308a2 0x1b9c3d3434f858e)))) (q (q (q (w 0xd3c22e88a7126a 0x3b346008acf0efa 0x31c0cb8a29033e 0x150c0298ad30f0e) (w 0x1f0c86189ad05f6 0xc4c0f88a0d08a2 0xef414380170322 0x67c0638ecd072a)) (q (w 0x1e1c50681971452 0x430c4d682fb15a6 0x26043e1845100a6 0x14fc83d43138a86) (w 0x424407280850eaa 0xc4a072c1910382 0xa1c00b80e50b9a 0x28340638ecd077a))) (q (q (w 0x14c5698787033e 0xe5486189ad05f6 0x11442a181971452 0x24d41c041c18f86) (w 0x704189c5b9114e 0x150c0298ad30efa 0x70622887c305f6 0x33c36185b505e5)) (q (w 0xf8c6b587c91d9e 0x313c65e841718c2 0x2c2c4498b57115a 0xe343be8933127e) (w 0xb1c895845685e7 0x224c0e78c4e869f 0x173c1a788a51616 0xd3e64587a90baa))))) (q (q (q (q (w 0x38c4521838d05e6 0x25fc552822b04ea 0x1df40cb8a291512 0x26b417d8787033e) (w 0x2b4c0e08a5d2186 0x1f0c228854300a6 0xa745ac4381941a 0xbce49982f31616)) (q (w 0x290c1a7c38d069e 0x2a941c08ecd187a 0x65c5148a8912fe 0xbec3c3819f0efa) (w 0x70452e90c3135a 0x11442a1805315a6 0x2b4c3be83130f86 0x11442a182fb00a6))) (q (q (w 0xd3c52e41c18f86 0x2a244bf8aa5018e 0x7041258e311486 0x28342a181971452) (w 0xbec3c3819f0efa 0x11443e190c3135a 0xc9c19e882c869f 0x1b6c31381c3064a)) (q (w 0xbcc64587a90b9a 0x5c6aa808314ba 0x67c77e834f1d9a 0x2604552877d0f0e) (w 0xbec86189ad12fe 0x7041258e311486 0x11442a181971452 0x2d62179ca0d0f86)))) (q (q (q (w 0x2b445858c4f1be2 0x1cb47ac88a5158a 0x273c6fa912b167a 0x2b1219ec38d058e) (w 0x348c098829b1956 0x22945858c4f16b2 0x21c86381f108ba 0x3b34895822915a2)) (q (w 0x29741c6833d033e 0xbec86189ad058e 0x7041258e311486 0x11442a181971452) (w 0xbcc5698a0d0f86 0x28a40e0824b1742 0x1f0c2288543032e 0x28a40e0824b077e))) (q (q (w 0x1f0c2288543032e 0xbce40088c4810f 0x322c56885af178a 0x2d5c49a8d691ad6) (w 0x1b6c37286f71616 0x115c2b988a5114e 0x26b4544897f154a 0xbec22887c32186)) (q (w 0xd2c120433d86ba 0x172434b905d07fa 0x1e4c1ca902517ba 0x2d6473187c88483) (w 0x16e44528b0b16ae 0x393c1208a5d0f12 0x1aa432986f90dfe 0x2b4c1148ad11ad2))))))) (q (q (q (q (q (q (w 0x290c17d82c7067a 0x65c514824b1c62 0x9643e184510a86 0x21c12d8acf049a) (w 0x7fc40d40878382 0x1f1451981b48383 0x26b45e188331c62 0x27bc506827b2186)) (q (w 0x150c0cb8a29010e 0x1e1a0dac7c308a2 0x28a486189ad20da 0x1f0c2288543032e) (w 0x90617d808713de 0x1ac458586411f69 0x386422c8ad1114a 0x29741cc812706ca))) (q (q (w 0x2e841db8df51486 0x26b48368e31077e 0x90456980530496 0x28a486181b505f6) (w 0x1f0c2288543032e 0x23ca029c08713de 0x21e4ec828704ea 0x9ec138828111e1)) (q (w 0x14cc0c64087810e 0x10476d41b58b6e 0x944169830705ea 0x340a120c25b0dc6) (w 0x407a12cc6490d46 0x1bac1f742718506 0x173474f428184b6 0x11fa169c7390c12)))) (q (q (q (w 0x2e8487c80db006e 0x173c3d542fba04a 0xd3e2d28ea2867b 0xe067188bab2195) (w 0x22ba1fecf0915b1 0x9ec75a44ef8baa 0x14f60fe8a968a67 0x15422bdc5a91fb5)) (q (w 0x234c6b5853d1b42 0x24fc49c8b57115a 0x274c2ec8b351266 0x261c3be80e70226) (w 0x387229ec52f1522 0x19bc305860f0172 0x22b447f8d6b08b6 0x24cc49f893916ae))) (q (q (w 0x3bec12587a91a52 0xa9438a871d0a7a 0x1dd434f83690dce 0x2a4456b8ac90b52) (w 0x14c4f98987155a 0x397402942a58efa 0x1abc2d4877488b7 0x5fc0a180688a7b)) (q (w 0x169e2d38b0d02f2 0x1a4259861b1b59 0x3cbc1a585930eea 0x5f41c9814707aa) (w 0x16a47ea4069961a 0x16e60828d628b6f 0x3dda2efc5a91d45 0x19c0bf460d86ca))))) (q (q (q (q (w 0x1bbc11189d88c23 0x26ba30dc39314fe 0x189e4d989b11fe6 0x8e4486836920dd) (w 0x204482b46419c62 0x24fc05c8d2510d6 0x2cd46948f230e3a 0xda437390690bb2)) (q (w 0x261c5568ad713a6 0x190614d877d0c82 0x190449582391c61 0x19ae1b48b428c83) (w 0x284a152c77d054a 0x2b641b482810702 0xf4c20082a515ba 0x45c0838641195e))) (q (q (w 0x445c1c986270226 0x217c65d8088854b 0x24cc82082a716ae 0xdb41ad85d90456) (w 0x41d44db88f3166a 0x44c08b81070efa 0x279c4fa89f313e2 0xf04152899512aa)) (q (w 0x30f40298f090726 0x34fc49f8b34820f 0x84c6f442a58efa 0xa944e880c7121a) (w 0xf543778141141e 0x2aa489b84011e42 0x16a45158983151a 0x29741cd862720ea)))) (q (q (q (w 0x1f0c1b487191c32 0xe0688b810700a6 0x35147fa85490765 0x1454852888b0dce) (w 0x41c1c08a2d15ae 0x19646e64381a22e 0x21ec5798b111152 0x39c28ac25f0766)) (q (w 0x357461046418736 0x10ec1e9829b206e 0x29741cd86410b4e 0x97c1b4871918b6) (w 0x28bc56e8ad90c83 0x13402983811366 0xe0608387c308a2 0x224134c269054d))) (q (q (w 0x24cc5888b571b9a 0x954636836d06b6 0x6bc3be8a7f20de 0x279c4fa89f313e2) (w 0x1f0c1c089db12aa 0x19f21c0c1070782 0x2143a142ed85da 0xbdc19f879f0646)) (q (w 0x31c6d482c11c46 0x1b6c37783d3132e 0x2d7c4c98f210802 0x26844d28999054a) (w 0x32441cd8369129a 0x1a9438c8e1914ba 0xe04083805306d2 0xf4c67988808cb3)))))) (q (q (q (q (q (w 0x3ea412b84010766 0x329452e469d86ba 0xe7434e8a11018e 0x39c08881051222) (w 0x95c86e893e8d3b 0x70a358c36920ee 0xa4371c00b0bea 0x16c488879f0f3a)) (q (w 0x1942014c213018e 0x3eec1278b310b9e 0x316c45287ab1d96 0x29741c38ea1099e) (w 0x14bc3588a110052 0x51c0a080511592 0x84c34e817902fe 0xa943ba89d30d3e))) (q (q (w 0x2ab45488a2d0b52 0x1df432c89b1130e 0x1f0c228804d00a6 0xa61c08661020e) (w 0x60c22f84131099 0x26ca02dc36906ae 0xe0402980291922 0xa464889948053)) (q (w 0x2cd2014c0530702 0x5e65a58107962a 0x283c012905f1879 0x14721c0cec913a2) (w 0x1e7c125833f197e 0x388c33f86db0582 0x104c79083d31b52 0x44dc01284010822)))) (q (q (q (w 0x2a3455489d1141e 0x41d43e18a2b1306 0x1df40bc83690736 0xcfe35287190a2e) (w 0x19fc12e824f0e01 0xe04784833e899f 0x1df483a81790a2e 0x1c64352836900a6)) (q (w 0x354786433f8736 0x30f401b8275024e 0xe6c50982971c62 0xa063528280852f) (w 0x54c2a1829707fa 0xe6c28a8ad8852f 0x3c241b48e1914ba 0xcfc14b8a2f01f6))) (q (q (w 0x14c1b48e1914ba 0x10040b742978052 0x8e456b8a1107a6 0x30f4776827904ea) (w 0x5be1b483931c62 0xcfe49a8fbb0dad 0x28b476b8f0915ad 0x2b743be817902de)) (q (w 0xa5c4c38aad1522 0x27c214bc02900a6 0xf4c14d90371e12 0x2c445ab80890802) (w 0xe4c30d87a91266 0xe0638c877d00a6 0x2d5c4428fcf0111 0xdb41ad8933127e))))) (q (q (q (q (w 0x3c84636826704aa 0x445c53f89f1035e 0x279c4f189550f86 0x27cc38c89f50efa) (w 0x20e40b341af93b6 0xe0478481ae87fb 0xa414b89f513e6 0xe54111402980a6)) (q (w 0x29147f88a5d0447 0x1c6428b89fb20de 0xa5e1b482290d4a 0x2cd41448eb513a5) (w 0x229c37789351422 0x42dc63e857315ae 0x3bb21c0c3690efa 0x145614483bf177a))) (q (q (w 0x145450886ef0ae5 0x26c40bc90b715ae 0xda414b8a470702 0x3bc19f42978efa) (w 0x33e416c825d21a2 0x248448c8d6f10d6 0x16c05c80b10e72 0x1bb436f82a508be)) (q (w 0x1eaa02dc3691e42 0x24d44618e5305a6 0x229445388ab16ae 0x266c2d4821300b6) (w 0x1a941b4877d00a6 0x28dc15289bd0e32 0x133c1148a3b12c2 0x2d7c79084110826)))) (q (q (q (w 0x258451d8a37142e 0xda411486a50e32 0xeb479a8cf880b7 0x1eac57685cf1a72) (w 0x24fc45387150dda 0x3f5c0c18b5f0ae6 0x2a44516840f070a 0x16c5238987155a)) (q (w 0xa414b877d06d2 0xefc1cb8db480b7 0xa5e6f98087076e 0x116457d81c90655) (w 0xa5c4ed8d3913ca 0x24d483b8b35136e 0x251445688851122 0x27cc20780891296))) (q (q (w 0x27744aa89e313ce 0x16e014877d00b6 0x27d456e82291491 0x3552014c02900b6) (w 0x16e4de8efd1e02 0x274c0128eed1801 0x41ec3ce8012852f 0xb4e2f285f5054b)) (q (w 0x1fc581879f0549 0xb4c84881bd010a 0xa1c488832b8322 0x947828eed1aaa) (w 0xe0602a87f4804b 0x2a6a195c00d0655 0x148c39b44cf804e 0x147658e83b28a2b)))))))) (q (q (q (q (q (q (q (w 0x186e7ca90d71d49 0x4292014c45b0051 0x116e2398a8d0d4e 0x1aa43298e8f1ad1) (w 0x1b9c39789af0ca3 0x1f2463687110db6 0x22a45ab893510ce 0x1df422b88a5114e)) (q (w 0xb4c0de465986d2 0x64448f467f8322 0x31c0e181bd0106 0x57427383808d3b) (w 0x11c2273c04102c2 0x35540de82870322 0x2432238c0c71c96 0x417c6aa82870656))) (q (q (w 0xe544e88a0f018e 0xb5c273873a8657 0x24ec43588d31186 0x3552358c93f1272) (w 0x99c7e546d79bca 0x1bac3888e008e03 0x23f41b4825b0c1a 0x230c4548867114e)) (q (w 0x324a3a1c6a71156 0x3ada3c2c183174e 0x734426478783ee 0x1a2666d86888f43) (w 0x7ec07a83fd1669 0x274c0128a1087fb 0x2141524025872a 0x3faa169c2d32122)))) (q (q (q (w 0x3b3c755881b0276 0x1ece456880b10d6 0x1b5c6f282d3010d 0x2f02169c9b713b2) (w 0xb4c04385e50a7e 0x21ea29fc9b70dae 0x17dc42747b79ae6 0x266c11489b08f8b)) (q (w 0x2c3c36d87ba8453 0x17cc66247cd86ba 0x1fac66a89ae8feb 0xa47b180529003) (w 0x20c67f88ad68053 0x1bf43de85e31ba9 0x20e63ca8ebf0fea 0xa60148c2300a5))) (q (q (w 0x114116840f04d1 0x2c445ab8dcd0f92 0x24cc1b6835b0a1e 0x31b4829906f1e3a) (w 0x1a8438c86e70efa 0x26642ef8a2c808b 0xdb41ad90e680a7 0x22b4442845708b2)) (q (w 0x222e1c2894e84d3 0x2bea0e0c1f70381 0x28b23dbc40f0f6e 0x1f144e6488d9cb2) (w 0x23c61418e30917b 0x1c6483483690089 0x175437987a6929b 0x26860208dda930f))))) (q (q (q (q (w 0x11724d2c7471d01 0x28024e9c1ff06da 0x59a503ce751ce6 0x117a527c1fb01ea) (w 0x29f61b681fd83fa 0x1cd439c84e90a45 0x2a461c583ac89d3 0xe4c76340ef81de)) (q (w 0x2ab61cb911a952f 0x2a9a581c7e31c3d 0x44c2dc4aa78736 0x5162c981448b73) (w 0x27922c9c0311389 0x1ad422649c58062 0x27962d08c76889b 0x33c2587c39b1891))) (q (q (w 0xc47b34047808e 0xdf6018837c962b 0x28259ec031215d 0x16642c640a18ed6) (w 0x2d0e1ce8c0e8b1b 0x5d25c0c6a31b95 0xe4c0dc4175800a 0x2e160188c6a8373)) (q (w 0x4312142c28505cd 0x11e432642e7818e 0x2f060548c028c9b 0x40f25e8c7611b09) (w 0x107c5cd4bdd8a1e 0x2e6e0188fd6883f 0xfba0abc15715a9 0x1041c043ef8d42)))) (q (q (q (w 0x2fde1ce90d28703 0x42fa601c3931e75 0x25403e4c058ed6 0x303e0188f7e80fb) (w 0x2e02619c0a11ff1 0x1045e047698ed2 0x2e0612f8d6c8083 0x55a5afc03116bd)) (q (w 0x1d94845415788a2 0xa061b082809783 0x11c21c0c50f0701 0x134c03e4471833e) (w 0x143e1b08e6480fb 0x116422b80b70f41 0x1f2c6e08ee28f43 0x21343d08789070e))) (q (q (w 0xd6c4f3895513be 0x115c22c818306da 0x277e17c8ae68f43 0x4082624c5310b75) (w 0x2d5c585871d053e 0x31de79f8f6e98d7 0x31da0bbc34f02ed 0x1fc21a7c0290f86)) (q (w 0x166421d877300d2 0xe5424e8ccf028e 0x29aa034c451009a 0x32467138c779cba) (w 0x389c6af406980d2 0x12cc0be4ca59ac2 0x112c3f881df028a 0x16641a587730eea)))))) (q (q (q (q (q (w 0x12746678147195e 0x16dc3f841458726 0x32440a241df96de 0x37ec3e9414588a2) (w 0x112e01889db145a 0x22259c5911a11 0x2fc2004c1711a12 0x16646678775025a)) (q (w 0xe4c0af90ab028e 0x1f4a096cce108a2 0x41c20b8ca2d1c4e 0x4b40af80090a76) (w 0xc42a18451009a 0x1f0c03481448013 0x1f0c652834f0052 0x328459a40698052))) (q (q (w 0x3e1420085b91376 0x18c42bf412d999e 0x1d746668d530ee6 0x16641b49029025a) (w 0x28b43e9844b028e 0x11440348a2f142e 0x1d84018873d0f86 0x1a61a780290eca)) (q (w 0x1a43b187610011 0x3294014834f0f86 0x1d840b880290f86 0x263e180290062) (w 0x1f0c434817902dd 0x2401487610e7a 0x30f401b8aaa80d3 0x5e45ef8df31c62)))) (q (q (q (w 0x1cf40a98acb1686 0xa43b187c31c4e 0x287a004c0690012 0x1a600480290ec2) (w 0x2403481772131 0xa43b187c308a2 0x243e18ca48013 0x1d8484340098052)) (q (w 0xc400487c30fa6 0x12cc56840098052 0x1d8463b8069893a 0x389c3e180090052) (w 0x1f0c014876100d2 0x5474240098012 0x38c7d540698016 0x27cc5e18eec81c7))) (q (q (w 0x2d5c7748d22825b 0x379a0a2c7651616 0x6441f5812b006e 0x5c638c851682bf) (w 0x1a1c3a681a30f55 0x226449a88570536 0x25144a4865717ee 0x38d45ae89291296)) (q (w 0x2674091810f0812 0x265c14482231df6 0x1a9438c836902e2 0xe4c3e184510c4e) (w 0x1d84340877d0f46 0x5c4577899282e3 0x5c61c980091352 0x41d43ba86b51579))))) (q (q (q (q (w 0xe4c08d85a906d2 0x1f0c22887612186 0x5c60048171187a 0x114472e859f1aa5) (w 0x26a44d887a30f86 0x2afa0bbc1710012 0x1c2436c41a39cba 0x244411d801504ea)) (q (w 0x280c03185370bda 0x191c8a085630ace 0x50433789e90906 0x147c49c817b11fe) (w 0x34a43d480970e22 0xda437385a720d2 0x1a7c841877d0f46 0x92c2d48f850eea))) (q (q (w 0x39741c9811b0776 0x112e72e8ad6869f 0x5c400481a3069e 0x2c9455f41a382ee) (w 0xe4c8418cd503be 0x243e184510346 0x5c60bb81710f46 0x1d8c3b985991d79)) (q (w 0x11440b88dc90fe2 0x1e8c16380090f86 0x1ad44d7417182ee 0x26cc68e89ac82ef) (w 0x68e00481711352 0x50486582811425 0x2b642d3809702f6 0x2b0408d8b250776)))) (q (q (q (w 0x430c66a85a919c2 0x420c3e184510ec2 0x1a4c56e417b8726 0x240b881a302f6) (w 0x30b42cc8f9c869f 0x33846e48225157e 0x1f0c228817b069e 0x68c0b882c70012)) (q (w 0x1163b0804482e3 0x244d48be71329 0x11455e417b82e2 0x2afc3b090c30af6) (w 0x1f0c22889eb1392 0x27c40228bb68347 0x168c5da8b250096 0x5ec0b881a31626))) (q (q (w 0x12e1c990830012 0x338455f87610541 0x1f0c4f58ac11392 0x24228804b044a) (w 0x8a2025c17b02e2 0x5c63e18a3d0d02 0x26c47ea90b7135d 0x5ee4cd859d02e2)) (q (w 0x17f42b0875d0771 0x15e44d841a38242 0x30944ca417182e2 0x12c00489a902e2) (w 0x8a67e98a3e82e3 0x16dc150d0b71579 0x1d948618229157e 0x8a651f87c308a2))))))) (q (q (q (q (q (q (w 0x430c1148ce11581 0x1f0c2288a3f0eca 0x8a46f789ea8453 0x8a600481710096) (w 0xd3e08d90f91465 0x3f4c1b48ffd1489 0x410a29dc04b093b 0x1a944b18fe314be)) (q (w 0x14ec3be8fd306d2 0x8a42d1804b069e 0x3974523434f82e2 0xbe017817e8a77) (w 0x112e29d90b70895 0x2cda017c637005d 0x244437788a7210a 0xa3413c8a1108ae))) (q (q (w 0x103c7a28a5f06d2 0x112c0ef8a471312 0x12c3e18451069e 0x8a408d87a30b46) (w 0x11443d18d5302e2 0x5c411485a30f86 0x29247e98e5e869f 0x428c6af444b99c2)) (q (w 0xb1c1a7844b1b92 0x168c02587c308a2 0x291a1a7c1710452 0x43544ee8045096e) (w 0x2432225c7c3081e 0xe5c1cc8b13005e 0x1bbc507827b0776 0x15842b185cd0f5e)))) (q (q (q (w 0x26144a28d49126a 0x168c022808913e2 0x27ca017c11b0efa 0x335213dc02f0a7a) (w 0x1584036817f0c6e 0x12dc4c4853b9a92 0xbc13d85a30236 0x30fc4ee402f8896)) (q (w 0x9ee519840f072a 0x15844ec85cd198d 0x46c4ab90b314be 0x9ec7ed89f31f5a) (w 0x1f0c228802f03be 0x46c3be87a30b46 0x1f0c22887a31aa6 0x14ec4fa402f8b46))) (q (q (w 0x168c08d8ce1131a 0x358425b89dc83bf 0xbc0ef90c30eca 0x1f0c2288229069e) (w 0xa92017c1710096 0x12e07285fb0bd2 0x1d5470a85010abd 0x1efa0b8c7bd0f82)) (q (w 0x215465441df98d2 0x167c4d442298c92 0x9ee4cc80310052 0x1b9c6108fe118d9) (w 0xf4c14d817706d2 0x1004204899d0736 0x5de4cc827b0eea 0x5dc32c866b1361))))) (q (q (q (q (w 0x5de4cc877d0062 0x11440bb817b1aa5 0xc401489a90f86 0x5de4cc87a304f6) (w 0x1b9c3a68d4318d9 0x5ee3be86a71e36 0x5c21a7c6db0899 0xa44d487eb0bde)) (q (w 0x5dc4d989ad0062 0x1eda0b8c99904f6 0xc429a900101ce 0x173424d41778efa) (w 0x1df429a8177181e 0x9ec0b8910e82ef 0x1f4c8614171805e 0x289213dc5990b52))) (q (q (w 0x126e017844b8012 0x27ac0bdc25f02f5 0x430c6708ac10a77 0xc401487c308a2) (w 0x14f416380448a7b 0x430c6708ac1157e 0xc401484510f86 0x14f42ef853a8a7b)) (q (w 0x11448618ce11582 0x14ee01880290f86 0x14ec29ecf091579 0xa43e184512186) (w 0x2e9c68f453b8062 0x5c429d849a8af7 0x44c48378ef48937 0x114029453b976a)))) (q (q (q (w 0x285a029c53b058e 0x1d943e98a2d0b1a 0x430a29dc7c30ec2 0x11443e1853b1ed2) (w 0x14ec8618053145e 0x14e51587c308a2 0x1d643aa815107fd 0xc488b894c87ff)) (q (w 0x5c424d868100a6 0x4647cc4599805e 0x14a08ccb0d014a 0x397486145a782f6) (w 0x27cc01887c308a2 0x126c2cc80530b4e 0x32222ccc02f02e2 0x1e743cf85291896))) (q (q (w 0xadc3af8b0d014a 0xffc4f2890d048a 0xf4c0a181411c26 0xe6c5078ccf07aa) (w 0x19ac52e85170802 0x3d8488b88310e32 0x11443e1827b0d02 0xade4f889850efa)) (q (w 0xaec15e81191219 0xf541e981430282 0x10042048a5d0736 0x347c2ee4119930a) (w 0x182c37682bb99f2 0x24d46b58c6d1916 0x22944538b5715da 0x4645af81830e2a)))))) (q (q (q (q (q (w 0x430c2a1858d158e 0x260c01887c308a2 0xaea08ccaa9151a 0x1bb4645860b15da) (w 0x24fc56388a70d7e 0x5dc63e857316be 0x291486a8bc11736 0x1f0c2a183690232)) (q (w 0x2b5c5548a8d1306 0x9ec2cc89f1056e 0xc43e184512186 0xbc0b8849b00a6) (w 0x114461190c28233 0x4640b880310f86 0xbc0b8849b00a6 0x1fac32089f48233))) (q (q (w 0x11448618b13009a 0x3afa026c0310f86 0x292452e86db0fd6 0xda47e98c5b07de) (w 0x9a43d0417784be 0x297469b894b115a 0x27643f5840f1072 0x25544f189f513ba)) (q (w 0x430c16e817713ce 0x46402680310f86 0x11440b8849b00a6 0x1fac72f404d805e) (w 0x1f0c22890c31626 0x14c08c804d0062 0x2f9c01781710936 0x200456c404d8936)))) (q (q (q (w 0x1f0c22890c30232 0x126c029804d0062 0x430a026c02f02e2 0x114429d80539e12) (w 0x1cbc32841198f86 0x1f2438885730db6 0x22944548b5710ce 0x5de3be840f18fa)) (q (w 0x1e7c15bc4990abd 0x14a15dc7550f3a 0x46401887c308a2 0xbc0b8849b009a) (w 0x1362088e54805f 0x7f2029c03b08f5 0x2e5c794411986ce 0x5c624986b917c2))) (q (q (w 0x65a15ec6f52029 0xc43e184511846 0x1b9c2b78b4a87df 0x3e0c086847a87ff) (w 0x17c45b9849b8abe 0x14ee7c1904a8a2f 0x348a2b7c0c70a2d 0xd7467f45738c4a)) (q (w 0x16668658a128b1b 0x7ec0798bfd08b1 0x43408f80168b4f 0x15be0a8856e8b6f) (w 0x40647ec838b04d5 0x2bb449a83ad18da 0x7ec0798459114e 0x9ae12a826704ca))))) (q (q (q (q (w 0x16e64f78d0515a1 0x24fc3ff88851f99 0x29721b1cbed06c6 0x177e20084090ade) (w 0x24ac312c11f0385 0x2adc052853900fe 0x31c21e843b0a2e 0x10ee2f8898d0ade)) (q (w 0xa221ec49b0ac1 0x207a24dca250fa6 0x145e7e690d101d2 0x22b44428ecf1976) (w 0x189e01881968adf 0x4f458588db0ae5 0x2d0431589668ae7 0x5a315c59d0a6a))) (q (q (w 0x30ca318c123021e 0x96c2c64637881e 0x190657685168b1b 0x221422f8fcd0f0d) (w 0x99449f8363115a 0xd8e208841317da 0x36ba135c26b0b4d 0x5a2208c5cf0a62)) (q (w 0x169e405886b1c36 0x194637b86e51189 0x2aea32cc3951659 0x31ca343ca6b0052) (w 0x1e4c15b46bf84be 0x20ea15bc7550f22 0x377456e46d9926a 0x14428f87190906)))) (q (q (q (w 0x163439d860d0cde 0x27d437586a704b6 0x24d447e907715b2 0x117c45588c3114e) (w 0x27e22c6cc2306ca 0x104c2ef804d0482 0x115c4dd82510812 0x42dc767835720de)) (q (w 0x276c8988b4b0d4e 0x2574510895f005e 0x21ac43c88ad0dce 0x20ec49c88ff127e) (w 0x1694611877d1456 0x15bc0c1404d945e 0xfbc4f54241915a 0x25dc41d893f0482))) (q (q (w 0xc40148a81153a 0x190467c43ef8efa 0x3eec5a58fd9114e 0x104c1b682308adf) (w 0x7ec135845f1f1a 0x20ec49f8885115a 0xe243fb426b8efa 0x21ac80d83ab1982)) (q (w 0x1132306c25f110a 0x322c226c6db0b9a 0x1b644a2464198da 0x1b663be8e6d1552) (w 0x354a372c0091575 0x2534523470988a2 0x358420790d51492 0x1df441d440f8f86))))))))) (q (q (q (q (q (q (q (q (w 0x2b747e98a488e5f 0x1f0c384476393ea 0x26ac01447a18b3e 0x2f923dbc7c31582) (w 0x1f0c34347f18d6a 0x65c3e1849a8d0f 0x65e3e184510fa6 0x27c1a58e0516a9)) (q (w 0x1a1a04fc3931c8a 0x8e404f82c11cba 0x38c41c98c3d1c8a 0x27aa24dc02f02a6) (w 0x2afc0bb80290542 0x28fc4f583691fa6 0x126c3e18d5f0052 0x27c71b41778f6e))) (q (q (w 0xe4c61e8e5d1c8a 0x42dc56b42a19c62 0x103e207849d148e 0x1164f8804513e5) (w 0x445c3b1840f881e 0x351c091806e8937 0x12fc25c80490182 0x12ac24d86b50926)) (q (w 0x54c15081770b3e 0x1ba42904049805e 0x182c30787ff19f2 0xe3c62f83910ff6) (w 0x230c69187151d5e 0x2d5c0a28c6b10ce 0x229445488ab1616 0x397402441458d4e)))) (q (q (q (w 0x1f0c0bb859f0e12 0xa2c152847a8093 0x301c7268d831db2 0x2afc3888a5d1ad2) (w 0x35ac72987c70812 0x272c2ee85ad0b5e 0x1b6c3768a090ade 0x31b47dd8c8b20ee)) (q (w 0x2af449f894b0d6a 0x25dc4f583ef0482 0x2a0431b8a3f0efa 0xa40178ab9153a) (w 0x1243e9844b0f6e 0x3d0489141778f86 0x182c2b785dc854b 0x1f1c7dd8c8b0dda))) (q (q (w 0x1c6449f894b1e42 0xda44c18ad70482 0x1df422d817b0db2 0x13488b81af054a) (w 0x1f0c02487d30052 0x29ea152c02f02ee 0x12e4060806f0c6a 0x124c66c83ef897e)) (q (w 0x12ac152844b8d6a 0x5dc2d2802f02a6 0x16bc2ef8d6a8937 0x283c2b785dd13a2) (w 0x3eec64590770dda 0x90449f894b18da 0x5ec36c8983130a 0x27620bdc02f08b6))))) (q (q (q (q (w 0x279c01783630bbe 0x9064ab89e312aa 0x1e1c7e682550e01 0x11644e9860f0e3a) (w 0x22141208d6b0f92 0x24fc4db8b57115a 0x27c4636826b1266 0x25544f189ed14fe)) (q (w 0xa4026817b13ce 0x16943e180490fa6 0x9063be802f02ee 0x8ec18a8aa705fd) (w 0x20fc1fc83f703c6 0x17c460d426b8736 0xaec501879f0bda 0x29741cd883f04d6))) (q (q (w 0xbc0a984010812 0x11f2135cc830926 0x346c2b38539006e 0x1c442e68ed90d2a) (w 0x2d5c49a87c90f5e 0x320c3be88a5114e 0x124c60386db0ca6 0x17c47e142ff8d5e)) (q (w 0x24fc1b489b7110a 0x116489881fb0c82 0x301c13582ff08ae 0x126c35782410926) (w 0x16943e180490fa6 0x1cea120c02f02ee 0x24847d2866f09ca 0x206430688c7120a)))) (q (q (q (w 0x115c22f84130382 0x1abc3a18ecf06ae 0x284c37582dd15ba 0x443452e89d50876) (w 0xbc12f86a718b6 0x262c54a8ab10b4a 0x2bb47e042dd86d2 0x115c4ea88a7192a)) (q (w 0x301c125826b221a 0x33641f784ab1906 0xb7456c86b50926 0xda40248a2f0b4a) (w 0x27d4017815302ee 0x169422542418482 0x39742558763054a 0xbc0a981770482))) (q (q (w 0x906587814e82ef 0x1240bb87a1032d 0xb40158f288093 0x12fc25c80c100de) (w 0x41bc29e402b8926 0x16544f5885b06d2 0x3262037c0090092 0x2d541e98a5d1c26)) (q (w 0x3061c984010812 0x1df433583ff02dd 0x5bc3358ad682df 0x2d8406080450efa) (w 0x14d47f7802f1e12 0x116024859500de 0x38cc0229117081d 0x1242ca8e250092)))))) (q (q (q (q (q (w 0x6bc018817a808b 0x150c0228595009a 0x116017806f0092 0x18ac3ea81491b8d) (w 0x27f42548bef07de 0x165429a8c750d5e 0x1bc7198045009b 0x1c24024802f02a6)) (q (w 0x1163e180490b2a 0x1662037c25f0765 0x38c40fd8b610b1a 0x1347f7876313aa) (w 0x2456085351c66 0x1242ca802f02a6 0x1f0c2288d53008a 0x1d8a060c0490b2a))) (q (q (w 0x38cc0268ad905ba 0xbc4fa804902a6 0x28bc01880291582 0x1240ac80450182) (w 0x3d8c022c7c308a2 0x373a026c6e50093 0x30f43ba8e45013e 0x290a060ce310726)) (q (w 0xaa0accad11fa6 0x1172015c59f0d6a 0x44ac5678a43028a 0x25fc5448aa502ae) (w 0x37d43e18d5f158a 0x167c0608049008a 0x54c02684ab0056 0x167c02281a3005e)))) (q (q (q (w 0x1244f78579009a 0x17f428640c1809a 0x316c8868a5d139e 0x2b3c1a8825f0db6) (w 0xbc8958ad11452 0x12ac01589ef028b 0x13401780c102a6 0x1342bc8049008a)) (q (w 0x2d4c5ae8a5c8183 0x44ac5688017047e 0x2d84091802f1bea 0x1246188e31187a) (w 0x13406085350b3e 0x1140268145008a 0x1342cf8ba90092 0x3040248e2713de))) (q (q (w 0x16f42548158808b 0x12402687c3008a 0xbe060802f02a6 0x27ba022c65716a1) (w 0x1a1a017c049005e 0x1260178be71846 0x1361c98df316ed 0xbe0178f9f0091)) (q (w 0x24a2024c393199d 0x31b2060c00d000a 0x94c1d541458cc6 0x4a0abc7fb1536) (w 0x33c0c641598f26 0x3cdc03d85d10352 0x206440983fb1082 0x13b40da81aa80f7))))) (q (q (q (q (w 0x1b0c17a40cf8bae 0x5be1858309049a 0x3ec4dd869d13f1 0x133c649417781ce) (w 0x6363c0833c82f7 0x30da0cbc5d51049 0x21c36b41a38f36 0x6a64db89f70422)) (q (w 0xf0c167824b077d 0x6d63f281a2835f 0x2de47698ed1150a 0x44040d1897a84d7) (w 0x43e20d1c98f12fe 0x32cc76742a581ce 0x65c50042dd9d26 0x24d441b818d1f76))) (q (q (w 0x117c45388a915f2 0x1a3217fc2dd06d2 0x13b45bc433d894a 0xbfc0d443518822) (w 0xa9401784011e06 0x219c0d7816285ff 0x1541b388a9106e 0x173c62441af9d9e)) (q (w 0x1f9461b43578f02 0x9aa1f7ca8506c7 0x24d40c68fbb032e 0x6bc1b4845f114e) (w 0x68c78181a9054a 0xbc20082ff0b12 0x1d7c65680e2835f 0x1ea43bd83f91b6e)))) (q (q (q (w 0xa5c3298d690db6 0x4414506426b872a 0x1a9c35283a904d6 0xb3c34f824b0eee) (w 0x219c0b183c305ae 0x229c4548935106e 0x150c767805506ce 0x161c2008f030352)) (q (w 0x1eba135c02f0782 0x40645bc85d50de6 0xcac5674297831a 0x3b7c0638e4a859f) (w 0x3eec0cb895916f2 0x117c4538935031a 0xa940d7826b06d2 0x16240d18f030352))) (q (q (w 0x6be017840105fe 0x3244fd82e31379 0x58c098813f16aa 0x15441788a9106e) (w 0x43e4646889b1d9e 0x16240d181af084e 0x6a415283dd05fe 0x4fe01784011e06)) (q (w 0x38c402d80c71379 0x20dc4548cde80b7 0x1b9c64e41af82ce 0x92c14482cf0d4e) (w 0x6d4505405b80b6 0x24d402d8a15141a 0xda422f88a711fa 0x10340ea81af0b12))))))) (q (q (q (q (q (q (w 0xa9478181a9027e 0x27ea09fc401005e 0x397416041af80b6 0x38c41e981b90472) (w 0x24d478181a9035e 0x102c22f88a711fa 0xbc09f8329065a 0x234209fc3950802)) (q (w 0x3cda0d4c3fd0e8e 0x6b4059801b09ee 0x2364405884b02da 0x3d459a87af1a76) (w 0x6be0d480430bb2 0x2cc00d84f11e6d 0x234c0b681ad0aa6 0x24fc49c880b1096))) (q (q (w 0x10c2ec80f5035e 0x34ec59a401b8352 0x117c4538af9126a 0x6e2ec80f50036) (w 0x1b9c4ac8cfb1d85 0x10341ca836d032e 0x1dfc2ec87af031a 0x2d6a021c13f166a)) (q (w 0x3e8c06b8127010e 0x6a65dc89d8810f 0x10c3bd86db010d 0x150c0a98b350f5e) (w 0xd4c2ec819f0802 0x4fc00d85870352 0x3e8c3cd8fb68087 0x24fc42581ab0302)))) (q (q (q (w 0x3d4200802f0086 0x4fc00d85870bb2 0x6c2c481a3084a 0xbc20083dd027e) (w 0x441461b4043881a 0x3e8a043ca0d1416 0x6ac59a81810ef6 0x6a62ec8845126a)) (q (w 0x7540b1801f00b1 0x227440884270116 0x154423987fd19f2 0x6040d5884711a6) (w 0xf742008fa3032e 0xda42ec818d01ea 0x2cd43bd87470efe 0x229c22f8043106a))) (q (q (w 0x100409f80f50352 0x2b4646401f805e 0x212c0d581ad03a2 0x117c021801f127e) (w 0x16240d181a9114e 0x3d4200802f0036 0x6e1ee813f0bb2 0x117a00fc0f50351)) (q (w 0x7c453801b065a 0x27ba00dc401027e 0x8cc1e5401fa0da 0x1bdc3d740438e7e) (w 0x2b60dc8a4280b3 0x6a09fcc031495 0x2d5451b416386ca 0x23404584268353))))) (q (q (q (q (w 0x175437b8f228117 0x92c57b816c8357 0xba418483070082 0x1cea020c39507ee) (w 0x161c7c980af1a2a 0x20dc205840d0082 0x68c45588c31152 0xba418483070042)) (q (w 0x21cc1ca840107ee 0x2a12020c45f114e 0x1e2057c9e30ef2 0x22e40b88a10116) (w 0x2b409f80af118a 0xfe41ee84510082 0xba418483070042 0x21cc1ca840107ee))) (q (q (w 0x2a62020c45f114e 0x109a057ca8907de 0x208475481d5011a 0x205c450879901d6) (w 0x93405788c515ea 0xc2418380210082 0xfe41fb818105d2 0xf74200802f0346)) (q (w 0x21cc45488a5072a 0x22ba020c45f114e 0x184c6bc88ed08ea 0xbc2068943027a) (w 0x8404541ad8b12 0x6a41848307118a 0xfe41fb81e305d2 0x6b41ca83dd0802)))) (q (q (q (w 0x1dec3a380410ad2 0x1bbc88187a90e92 0x24d40c68fff0356 0x229445388db10e6) (w 0xbc0a9816308be 0x1bbc79140418036 0x1042ec801b02c6 0x23419d85148037)) (q (w 0xc2401083068083 0x24fc3cc88790ff6 0x13bc3d7408b9266 0x22e045818d1ffe) (w 0x19440c683571279 0x161c0aa855282c7 0x1c7c34187750796 0x13c469387370d3e))) (q (q (w 0x8b426385d509d6 0x230c18483071f26 0x24ec585887911a6 0x2454499893f1272) (w 0xe3c00086ef0122 0x3ffc0cb88ae8003 0xba40458001031a 0x2bc1fc83f70302)) (q (w 0x60d186ef072a 0x1e6c4fb90a713ad 0x1e1c00081c082ab 0x5540ff81f70346) (w 0x248a000c02f03f6 0x3e47f48f2b0086 0x281c0e087810b9e 0x234c4a18c6f035a)))))) (q (q (q (q (q (w 0x24e458588db1016 0x102c0ff8933127e 0x4f42c4852f0ad2 0x184c26284cb0ed6) (w 0x35e41fd847511de 0x24cc46d894318de 0x102c0ff81f7005e 0x1dac09e85890ad2)) (q (w 0xc2407c8f928087 0x2be41748a01193e 0xfdc405889110f2 0x6b43a488e511ba) (w 0x6347ff81970f52 0x16243b586ef0086 0xe54200840b0002 0x55422981ff03ee))) (q (q (w 0x6017801b03f6 0x1e440a88c90081 0xc1c39b802109d6 0x24ec43c88c30612) (w 0xccc19d86ef127e 0xc1c01080788357 0x246402040218612 0x2324409802110e6)) (q (w 0x65c0d6c8af1176 0xccc0d5818d1ffe 0xf740d180af191a 0x10040aa81af8dde) (w 0x330c82d8e84836b 0x25444b089551e66 0xfe0aa8395007e 0x9020d6c3330359)))) (q (q (q (w 0x270c51b81a91e66 0x6347ff8197035a 0x15a401f8c8d0356 0x55400086ef036a) (w 0xf74200802f02a6 0x114c0ff81f703f6 0x24ec64d40018036 0xc1c4388877046e)) (q (w 0x22c1c7824d053a 0xfdc0c082e902c6 0x68c1ca80af07f2 0x2b6c7168ade807f) (w 0x1e6475d850f0d4a 0x8417483f50302 0x24e443c886b11fe 0x1bbc3d48933127e))) (q (q (w 0x2a6456690a909c6 0x1dec3cd879d0f3e 0x23bc4098615007e 0x20643ff88031036) (w 0xf0416381a307f6 0x8414e82f4807f 0x1ebc3a485d50796 0x21e43778fff0f52)) (q (w 0x184c4a188e51122 0x2064477886f1026 0x1dac09e83fb0122 0x91c3af408b831a) (w 0x1f641fb85411ae2 0x5563cd90d91e66 0x22c4a8898f2202 0x102c01f85690086))))) (q (q (q (q (w 0xf74200802f0a86 0x7fc0fb81fb072a 0x4181801b08a6 0xdc11c88f68003) (w 0xf4c6f98e310772 0xe543cd8a4b13ae 0x22e20081af007f 0x58e2ea84f10a95)) (q (w 0x2d5487e81551379 0xfe41fb81e3027e 0xfc18183950a86 0x54c04585690802) (w 0x7ec01784510002 0x6c22981ff03ee 0x3ccc8288e848003 0xd8c4e789811d9a))) (q (q (w 0x385a01fcdb7072a 0x2474045c5f5010a 0x4364799818f0a36 0xbf401f89cd158a) (w 0xfdc1fc80871b6e 0x22c47b403f872a 0xbf486c8f332152 0x2b5450a89d71b6e)) (q (w 0xfe1ca83f7007e 0x6fc06b811d11ed 0x31c2fa808505ce 0x2b5450a89d72152) (w 0x22e3cd879d0f3e 0x4fc1b181e316a9 0xfdc1fc83c1015a 0x44140aa413f872a)))) (q (q (q (w 0x6a61ca89b9141a 0x175464f847116f1 0x1ebc3a4877f0b9a 0xb3a0d7c18d0f52) (w 0x6bc39486e70ca6 0xfdc17b82fd0ed6 0x33ec16741af872a 0x25440cc829701ae)) (q (w 0x239444881af1386 0x1f6430481e71286 0x7dc3f2902b2192 0x1d7c021840b03fe) (w 0x15a40d483f901c6 0x54c228813f007e 0x22c20083950a86 0x6c0f881fb0002))) (q (q (w 0x414424041af805e 0x273c4c08ecd1e66 0x6a46db875f035e 0x4fc01f856901c6) (w 0x22c1fc815308a2 0x7ec000802f03e2 0x150c1ca84010036 0x23dc08e8cfa8353)) (q (w 0xa5c6db8f33059e 0x263c54c8a1513ae 0xe5420580430352 0x4fc01f81ff03ee) (w 0x4045815308a2 0x100400d81f103f6 0x35c74a403f805e 0x4fc01f90f913f6)))))))) (q (q (q (q (q (w 0x54c000808b07f2 0xe54200802f08a2 0x600d81fb03e2 0x2de200dc5d500b1) (w 0x414201fca8512f6 0x171c5bf4043823a 0x3b8437188a280b3 0x29455b8db700fe)) (q (w 0xfdc0c783490daa 0xe5486c8f3307f2 0x1f641ca815512e6 0x1cf47b6408b8f36) (w 0x271c07a85d920c6 0x2a8429785890116 0x14442a183630fca 0xbc55a879b0a26))) (q (q (w 0x62008001154a 0xbc41778fe906a1 0x58c010408b8f06 0x70440a808b0612) (w 0x234c49f887903fe 0x22e3c187a91272 0x35e16e841116f1 0x139c2d380f90f65)) (q (w 0x24e446985891a52 0x1ea449f88ad08be 0x22c5b6413f86d2 0x22e1ae86ef0f52) (w 0x29120b1c69f1fd9 0x2d9437381a99dfe 0x3df44ee836902c6 0x6be38887e50f06)))) (q (q (q (w 0xd3434882db0581 0x53c1e98efb0022 0xe4c5aa87711c0a 0x1f6c3ec861d035e) (w 0x6be0a983630fca 0x2d543ed85770ee5 0x6e67198ace836b 0x100c20081af0159)) (q (w 0x25c20d7c00114ba 0x1ac45ba41e3805e 0x285437787a9127e 0x5e41b489d70526) (w 0x1e8c7b9869f03c6 0x78e0178991156a 0x2854611808b13ed 0x162469789d70526))) (q (q (w 0x1e8c0f18acd0a5e 0x263c52e87830117 0xa6c54c8991156a 0xbc525839307a6) (w 0x100c0d7802f15aa 0x100452e8405080e 0x3ef446041af8002 0x3eec0cb81e396f2)) (q (w 0x14447c88aa083cf 0x1c4c74889788467 0x1b7c5b28d290d62 0x1eca11bc93f10d6) (w 0x8dc06b80f902ba 0x16242018407127e 0x10143c3885f08a6 0x5763f28d0a81af))))) (q (q (w 0x29742018401015a 0x42e448242378002 0x9063518f1504b6 0x22a123c5910b05) (w 0x2a644c88ab5131e 0xf4c14d802f14c6 0x100c525802f15aa 0x8dc5318405080e)) (w 0x40d787570ef6 0x289a000c401005e 0x24cc46d89431116 0x45c93f110a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6678284351369885769753),(1,14942159955973048942596),(4,8523522113),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(13,1711436583582408749),(15,123157450301480),(16,6085386449600359341903236829511696),(18,69521536504946989809893404),(20,69826907906113),(21,1031441425945133208),(23,1040449),(24,974901),(26,108312365498509),(31,4340698125673790103975380327317520),(32,111233572102993962317774895),(33,815249400700051589),(34,619039239021644250672329302150),(35,459406197741830160),(36,968378385771700377),(37,37222704510648721182580007225554796691),(38,7896030721796440563864),(41,887299847174111366),(43,1188963496839159812),(44,122606016749714),(45,63145550800646688926807974513895350300),(46,1044930232648343685),(47,1044953874564259973),(50,1040457420286353577),(52,75566497784037700388667526),(53,1044931881915957393),(55,1387164214124421140),(56,66498742336053757865033852),(61,14262096249655905321423443044554641889775962077535725013745668),(62,340316931007193313763440874919893052563589),(67,77078245228247960320131116),(68,1720444884832018494),(69,115158080335456592256753689),(72,14942214005766452543494),(76,170978420703273),(79,7896030721797044502677),(80,3210116308882340356121),(81,123157450399897),(82,95668115996806),(86,123158054477878),(87,1126004368903684163),(90,1153060607593128069),(95,84628054283725385901482004),(96,89070643503128),(98,1044950023857815697),(99,102815948365981),(103,462831212326184086192877564363945648824340),(104,7121298991500185804953),(105,130869245464505973024653331),(107,19133372428529774917678961189443646927995481929194976850419718),(111,1008912430208851996),(112,17181761751),(113,117661972979867),(114,37222846487515946744272974856313798803),(119,169330495365139),(120,84628054382809525573066757),(129,1703885825975744321955822492098566),(131,1445724208050642973),(140,1441187617638162449),(148,954862087519273109),(150,8486317507359409504284),(151,16980123801),(153,4605660599075025442605731966523623822646706182),(157,1764762774112797123438590556241924),(159,78170657240928265449455703165874966885883553640625520816102252550),(162,14020097521898459275301),(165,968378385771675807),(166,130857387704535),(167,963857191877664914),(168,534854480056560543610554261638),(170,5192928272640216797127354063618205),(171,983017480915911197966488092676),(172,1139548710139166867),(174,2089185),(175,288591186260611489379531695316354353766545),(177,17114603625),(181,1040424433796546696),(183,49852094274851565290201627680928243724),(184,69218973125737003147796614),(185,869290396399902854),(186,6420228132309881241733),(187,4462593156785625449083266935234581),(188,37783433251352852046258201),(189,8052879209406132567316154389045254),(193,175926223028265),(195,212949262803023434589264822288),(196,10404346509172259651611),(198,208915598630997),(203,208915598581837),(209,855786741994012679),(212,1148541612252233782),(213,943348091191828678545902895120),(214,1204384535399625296267661229924854981908987920),(218,77380661420831976147312821),(220,15034146916),(224,118477608307068424572575750),(231,3501383072076922303766703468608220092350824471),(239,9335178522164785946787),(240,9445881521095975379103),(241,34714232175999506764063548305743317747189594398726),(243,4237577169921490259602041923020950916921761798),(244,100617260679327),(254,1441187618107924497),(256,30830228135087779023470596),(258,815249400096039045),(263,6235706646178032681105),(264,1148522371134759059),(273,125906632220845),(274,117110270763161),(276,2474746156628341608175289424560169),(280,51177326554227825285614408649511403526),(281,103371053314990781107970127),(288,37782732347126299540922406),(289,9408830389920846012573),(291,77380661308241985999913112),(292,8338730053320861573163),(296,13134568226422339739683),(300,13134568225872583958569),(304,107598235323386772274356229),(308,8782533445845597685855752194072582),(310,995382389537726610),(312,1031423831544315944),(313,9445602263283052814470),(317,1144033615250096281),(320,572013784303247401),(322,8560320674582800539781),(327,579421832369809290518511001762),(328,1026919682631073957),(331,63140865351073540909036793534190059526),(332,9335016377732713341080),(336,8301998704107017535640),(339,10846928735012546469922),(340,10847144907794660253730),(341,57828314142946322554349905513990545428),(343,4058747622506614882349),(345,9408884439714182324393),(347,9335183030712350212309),(348,140752455393491),(349,9261296970277639069883),(350,38388006927212796845596708),(351,819750800968704162),(352,1035923583082487970),(353,17114833065),(354,1139516821147672745),(357,421996660355358394052522362193109764456468),(358,636378257774015594384877731990),(361,557138911035487648456483602460),(362,89464348029142592689324040),(370,574474000815766656490729963654),(371,628940037776913478527738871934),(374,584376916777851890912602685604),(377,144294678971646624732147990875790345551876),(381,9335070417629304078470),(384,128655344099495),(386,1787975236655292420),(393,4612235493320216125481),(395,693303852728554668921335259156),(396,463926290647785517),(408,17614096554156082120569493596040986630),(412,96768366002340),(414,886463599936557923091402637350),(415,69288544791962579870113434342940262404),(417,574473094970082793244553552008),(423,125908847075437),(431,90673421170501635002310673),(433,1148555359034204350),(441,9445602264932320256134),(445,1153061708111863998),(446,25691703047370651400871958),(448,24483551959483569500528649),(468,141302546022500),(482,1396149973036613654),(486,139104999973021),(488,104465887019143),(492,7010586999660775391376),(495,2150098839976533167854894152990724),(499,127008760971375),(506,104466155389082),(509,14794640053176776130566),(520,4612235507615612444692),(522,420603628787006256175701531918310716899334),(523,11437512782895235981337),(527,4686022464116690903081),(528,519972560624343499848986184133241045385222),(529,34897455101275552323140190044093742336648392548358),(539,9445881489758954430598),(542,66498890031626627358892166),(548,33249297322493342369841184),(550,125908376461405),(551,4686035995256739479588),(566,9445881489759692783776),(571,12544740816812287483957),(573,887298196832829572),(574,109412279795844),(575,950348591616016516),(576,1022406185653944452),(580,1459212463857246212),(581,1459221259950268420),(584,1044961021390069893),(588,1053968221517553861),(592,1026937276964839556),(594,21878194247),(595,21878325319),(597,15436792007),(600,9408663734191557648528),(601,16980386007),(603,127007888580761),(608,3456776132010745004018079223040450416768843780),(609,9335119977568653639724),(612,1022615245954447485431978565673),(614,14942340130748496445506),(616,923326993851793540),(619,17248010304),(620,1139539363417989148),(621,986377388634980484),(622,1058434982672908420),(624,128657491853447),(628,13578316908205145718800),(636,70126110225840184721973384),(639,1153060609606656197),(641,15436816583),(643,995408229403304106),(645,71334925328957726195556509),(646,139104060407995),(651,119997251088368065889640454),(652,125908847075476),(653,631420150498008126055739801686),(654,209460522156052),(657,184723389906960),(659,8117310574342186303621),(661,130307161989264),(662,3984960646211776692265),(665,815246651652546713),(669,66498890031626628634001542),(671,557140119961307263085658308636),(672,981902380739747986),(697,1022574139008421547254860931097),(700,1892565),(701,119997730703713982338015238),(702,77682892826202636354773190),(706,208915598516253),(711,1148541614803312800),(713,1396149973036736550),(731,1008923425392271509),(732,8264997129568339673128),(733,129661795582611912733114394),(736,1153061707172241598),(741,983017481616946023962465476614),(750,262471399174598936929398964252),(768,8264956591673061908508),(769,1058469072567173276),(771,348491019256973627137581254768073674834054),(776,7969754636150751002769),(777,1576329145188302878),(781,623992509487406483174860234876),(785,1008928926708973726),(786,8117526747124300087429),(787,9371954912322101698613),(792,1008923426667380885),(801,37783433354957087979618340),(806,250093812170447533423001124868),(812,959369537115160733),(814,1144019865918300224),(815,1053968771944571042),(818,783714856385847430),(828,1062978720246833316),(831,68008977214817165452148883),(836,7261870196598804012851694345314342),(841,1892505),(863,1387164214527172649),(867,124826092376219787239112746),(873,1026919682362613907),(888,1040432131049070756),(902,25692071982258723265708057),(903,140204578537530),(907,90673421260580225223573545),(911,13503584176538450182190),(912,175926222970927),(915,11400574252703558221860),(916,131407344877742),(917,69823915664425223462224006),(918,26296534919090384597655577),(919,208915733127269),(920,9298208420038216753177),(928,1153060607123234942),(936,15643388478538002350130),(948,13208364209366676987945),(956,140202833797289),(962,25692072022792768911081497),(963,119686534126683053747281926),(972,15237393441090730926099),(984,13134568225872584024105),(994,1153060607928787101),(998,5192923331756370241042403056525353),(999,103367511432038939215175702),(1000,623979812740633613484968788009),(1016,1876181),(1017,14351864145614343290884),(1018,1153060607928934573),(1020,9445602261084298018950),(1021,14647012050793696116740),(1022,14794766178158820032578),(1023,14610172612439680614406),(1025,15089787958356128956422),(1026,93394131737694472273362980),(1027,3481897),(1028,3514653),(1029,3547417),(1030,15237402452140222726169),(1035,3350797),(1037,14462598659850004201478),(1038,125908847091925),(1039,119997251088368065889599494),(1041,8707732492637753811089),(1043,2251510887994791519974630409420804),(1044,13134550211474074476585),(1045,70730425507639618738471069),(1046,797232802361991302),(1049,102816485318825),(1051,3449113),(1053,208915598884965),(1054,3219739),(1055,1067482317055287474),(1057,3350811),(1060,1126002723462176941),(1061,3547421),(1062,193132549993065123368197554182),(1063,140754468700347),(1064,3350817),(1065,15532708014095745040434),(1068,1053962173800874068),(1070,1338772745269375909803418336673796),(1075,3449129),(1077,3547433),(1078,3219755),(1081,3416365),(1082,2531629),(1083,3481901),(1084,3547437),(1086,11400484171913575448596),(1087,193138292981076167406993350660),(1090,3547445),(1091,1785067466335404185729185746173972),(1093,1387155418165714969),(1094,1153045211745402932),(1096,3547447),(1097,3383611),(1098,3416379),(1100,3547451),(1104,3350847),(1110,3547457),(1111,14499618272979467206722),(1113,3252549),(1115,3252551),(1117,14352044320389790793794),(1118,77380587521265140666908700),(1119,15369314457),(1120,1441187618107891729),(1121,3481969),(1122,15053020595190753755202),(1129,3449173),(1131,3514709),(1133,3383639),(1135,3449175),(1137,3514711),(1139,1044961021926867092),(1140,76473302901278406086074432),(1144,125906363785385),(1145,756693807639068712),(1146,2576175538225296778784306335186950),(1147,1144003375592931454),(1148,1153060607592185900),(1150,3416421),(1151,3449189),(1152,1148518522240098457),(1155,1616852746614145072),(1157,99517413400709),(1158,1026909785281298532),(1159,729668911339962396),(1161,1144053408405110812),(1166,963859390498111574),(1167,810737003167514676),(1170,864780198695960640),(1171,819744202422255670),(1172,729666712316706840),(1173,1134996176338190460),(1174,126456052408487),(1175,141303285129407),(1176,128107467563177),(1178,3416445),(1179,954852191243370580),(1184,193132549993065123368197529606),(1185,12617996332616766644249),(1191,1387155418031472665),(1193,257522056795314166893839196185),(1197,17248010364),(1202,8671001163216125796516),(1203,140753059455191),(1206,13577290084189959725097),(1207,4612172439626294001684),(1208,139653614125096),(1210,970648358311206203257147531286),(1212,49183545415209925350475182844405882886),(1219,14020088513049668526157),(1232,23575750731575332442406921),(1233,9445872497404179644460),(1234,462804624541409828247781389015412656799764),(1235,75565759788164616591442071),(1250,1396149973036736534),(1263,619035912999743154159323676818),(1268,13134568224772870971428),(1280,31060032041904160473561125012703293039438213578768),(1282,9335052420825262547101),(1292,130857387704486),(1297,140204713033918),(1308,8154447271713762754692),(1319,84628054382822719511273494),(1320,99517815881786),(1321,7084373982552615551020),(1322,9482495749232052674710),(1323,140754468700286),(1326,1523770),(1331,119697676230353639839383581),(1333,139653010866295),(1342,175926222757905),(1345,58337570675921678262050950),(1347,1148524020402372762),(1349,62870636635070970534658181),(1351,1148524020402372778),(1352,169328347611155),(1353,140200283398314),(1355,99517815881782),(1357,14647012061241271173124),(1359,619040749957517312626043273378),(1361,61963942288379895728021637),(1366,959366238043398301),(1367,196271215165541),(1369,4538385488073688784932),(1371,1013405584475791494),(1393,175926223028269),(1394,1031445275444158674),(1395,75565907348601459046580370),(1396,869299743993495686),(1397,71333670855769177309012108),(1398,3416373),(1400,208915598770235),(1401,3449141),(1402,2150158270771006118228631549427716),(1404,3416405),(1405,169328482099220),(1406,3481957),(1407,2924853),(1408,75564763632451740893315206),(1409,1148557008570163405),(1410,25942680003081725013854013281011702741382419578886),(1411,11843278096073809510408),(1412,1026915284316102803),(1413,3383607),(1416,3383655),(1417,17181614233),(1418,3136225745947647483926),(1419,209461327675424),(1420,71335257271255916770336908),(1421,169328750534676),(1422,3121461),(1423,37783433354950488090910740),(1424,1387164214258737193),(1425,841869352860943665953132683284),(1427,1387164214124494893),(1428,1387137825644060713),(1429,886458763938104537794700689430),(1431,23575750763100529028571140),(1432,15237560108916392214578),(1433,824256599149428880),(1436,4612100397977322299417),(1437,3121467),(1438,2398342472200383283220),(1439,3210116305033915211784),(1441,1040449173949014168),(1442,1126024166355148978),(1443,8523427179288354660498),(1444,17614096554156082120614530692296097798),(1445,1441187617638162457),(1446,7010587002409554411578),(1447,1008897586063261782),(1448,75565722854139123649912966),(1450,104465887043734),(1451,3383679),(1452,1396185707433091110),(1456,14295670931),(1457,105564995911839),(1458,4612235518062315241520),(1459,959367336212717704),(1460,57430728741759516167766150),(1461,1148524020670529670),(1463,17181761765),(1464,9445881521096176885894),(1468,2150158270771006118235229424582662),(1469,1148522920890466438),(1470,1148522920622030982),(1472,37782916814576383626223657),(1473,1148520721598988442),(1474,279253417023684628),(1475,100617462063273),(1476,8707655931444424056965),(1477,17181769881),(1478,208915598860389),(1479,1053962173263806516),(1480,17181745368),(1481,309516445619203623138613297164),(1482,7859114700806403817619),(1484,954858789118541908),(1485,15975173135896802664489),(1486,139103792013465),(1487,869299743725060230),(1488,12550840484),(1489,92919873962120),(1490,855784545655709849),(1492,1876184),(1493,12147957907),(1494,57430728737258116637507642),(1495,14020088513050138288157),(1496,1876121),(1497,12544177830023884120084),(1498,1900697),(1500,1769641),(1501,1384601),(1502,15369412771),(1503,84122707067016),(1505,12148088995),(1506,11437445230550092947478),(1507,869292046204256390),(1508,37783433354926297895436300),(1509,139103791751321),(1510,15384998937023700443156),(1511,869292046472691846),(1512,15237582619218283315238),(1513,1607853794636169308),(1514,869295345141883030),(1515,8043699254927503499411),(1516,53199119402195294268555396),(1517,869290396399935622),(1518,24482445096286304323436550),(1520,1044961022799683748),(1521,16980443329),(1522,1900757),(1523,1745065),(1524,9408708772936878891142),(1525,208915598639163),(1526,1711437685778587693),(1529,11806208973589176516640),(1530,1153061709319864540),(1532,1148518522240098454),(1533,1153060609605869661),(1535,2398315446753187594260),(1536,1031427131153162388),(1538,302086991478316143573624832025),(1539,1062977070912282820),(1540,4462664967283386772967006430208036),(1541,16980312257),(1542,169878908960800),(1544,4482954797575102453441908524089478),(1545,8707705475438841536675),(1546,1391648023146528800),(1547,140204712984792),(1548,217903139613398485610763853829),(1550,106115422937238),(1551,9445746396616225038496),(1552,10920927384338698674214),(1553,1843369),(1555,17181253785),(1556,2398315445104255696916),(1557,140200283398294),(1559,102816485187737),(1562,9371810715761507786807),(1563,9445881521098324631742),(1564,9408979025751650787518),(1565,7121298993149788790918),(1566,12282405012),(1568,140204713132252),(1569,11585104753182225391642),(1570,16980123817),(1571,1062977070778040533),(1573,1053966022695624867),(1574,208915598639155),(1575,1396185707433091094),(1576,1535796200598241372),(1577,37782326356633139330547744),(1578,7895936133009253769302),(1579,88521223381056),(1580,1387137825308483604),(1582,824256599484997779),(1584,11585127269531094761514),(1585,1067479020399337635),(1586,7971868418978875625020946746196004),(1587,1582191373794443236556237485244420),(1588,1139541012483776675),(1590,208915733127276),(1591,12618536781614682906631),(1592,13134644787066249322537),(1593,169328750534692),(1596,1062978720045375657),(1597,37782732306603249683062825),(1598,1441221704109449264),(1599,534855084482612888824553070738),(1600,8560320698775009304709),(1601,127008962683044),(1602,1004400035360940166),(1603,8523427209525125423213),(1605,208915733127260),(1606,2555776747748960717202868393869318),(1607,1008909132882002052),(1609,1387155418031357977),(1611,89464311135655545251635236),(1612,57430876315712655801376914),(1614,114861087508179586827198500),(1615,1396180759362289671),(1617,4612172442925231693872),(1619,562985691509088301),(1620,11437445230550093021225),(1623,968374537145335961),(1624,15385138550811373772820),(1627,3712121714295909716684660910792724),(1628,3514649),(1631,8707786537483153735837),(1632,89464347790447414392070149),(1633,104465886945443),(1636,102761941677051505598177305),(1637,8707903660214080315556),(1640,139104060408001),(1641,141302278135934),(1643,129757741858980),(1644,17181745377),(1646,17181745321),(1648,16980385945),(1649,2097305),(1650,17181950078),(1651,2097367),(1652,16980598910),(1654,17249050688),(1655,1261056275853246471),(1658,589382020818824303714407374620712511971334),(1659,107900466539568310081847304),(1660,14610298737421724516418),(1662,125906229543081),(1664,139105067114701),(1666,1040435979809603753),(1667,139654956523646),(1669,2097377),(1670,8707786535833684967581),(1671,17181761752),(1672,11843273600171703156777),(1673,3800484171886946000916),(1674,1769577),(1675,1612358492500041798),(1676,26598323548540835505274888),(1677,125908847075538),(1679,119997251088368065889673222),(1680,1148541614467727558),(1681,11437373172956055093273),(1682,119686534126683053747314694),(1684,4612235516962534981680),(1685,10921224649951651635208),(1686,17181712599),(1688,309521886043754414385807376404),(1689,1387138925356941332),(1690,11363649243207575085076),(1692,169328482099236),(1696,108864805871769),(1698,37782916828106975730884644),(1701,11437512780696078565398),(1702,26598323611591230288461832),(1703,32644797613767974040444964),(1704,10920927384338698674184),(1705,1144052858851360960),(1706,102816485245076),(1707,1148542163887808695),(1708,26296534932601183614009369),(1709,27808540860944495759736852),(1711,139652339515511),(1712,139653413257335),(1714,623989487800172859641375858858),(1715,114362364010649),(1716,129757876101284),(1717,14093884498194169839678),(1720,131403183644834),(1722,4612235504314728464413),(1723,1135036313747824852),(1724,103367511405016791560798230),(1725,107901315423093412180975666),(1726,7969961814378463568008),(1727,9335106465120168443968),(1728,1387138925357015081),(1731,17248559230),(1733,12544200349122673451028),(1734,37782916828106973113630756),(1735,257507548283359593711190442004),(1736,463042169349179571497212215443),(1737,995415926924337330),(1738,11437445230550093045801),(1739,9298226489421435977940),(1740,762647837003685480734055014420),(1741,633902377437140877204492910726),(1742,1441187617906696224),(1743,8707908163811694452905),(1745,8707894623874210668684),(1746,9445881513952169935035),(1747,1058450378587521197),(1748,1058450378587562157),(1749,972870438983245972),(1752,1153027619291373721),(1753,1022603762377029074486142230629),(1755,1126004372998037667),(1756,102763306745121806009704468),(1757,13134568226422339821604),(1758,14056968457410037825562),(1759,792728653179756587),(1761,779215655408902277),(1762,1148548761762881719),(1768,12148121763),(1769,104466155495574),(1770,1053962173263708200),(1771,869299193298362528),(1772,1126025815018324131),(1774,1040455222940958856),(1775,12949965645805820968966),(1776,2535571098588731946571302363709446),(1777,67701543152012896275398660),(1779,6494033130150792765585),(1781,7084009138749754892311),(1782,56830785000684663943348205588415135769),(1785,12147990675),(1786,1008892082800304153),(1787,8377269068686498764120328312864793),(1788,26598766346968594762637317),(1790,6899798442230055862412),(1791,7896030721796641939608),(1792,484611276759048373525919907085713213300772),(1793,1053962173263904832),(1794,963857191877664917),(1795,15436816503),(1796,51510160895823749418672850371321397252),(1797,619024730103798259121615159430),(1798,17181442112),(1799,123157517099111),(1800,141304223744064),(1801,126455314186407),(1808,17181745367),(1809,9224407969235226517672),(1811,1892567),(1812,131407344877745),(1813,2097381),(1814,9371986446866886082728),(1815,129757741859029),(1816,12282405028),(1817,1876183),(1818,1720444883556614203),(1820,31133566412661804620914708),(1821,69520282108335583481053334),(1822,69519986951421555606069398),(1823,2810137),(1825,1053962173263822902),(1826,7896030720147173081237),(1828,2398342471100536193044),(1831,128657894621388),(1832,1603340298196131876),(1833,1720444884832018526),(1835,1387155418434150425),(1836,17181761761),(1837,1053962173935091798),(1838,1892577),(1840,99517413359749),(1844,1720444884563222575),(1845,1860053724232704050),(1847,193137990638882247014594248710),(1848,76776124651994072762384510),(1849,12544213862120780636180),(1851,1139548160047939757),(1852,1441187618846269481),(1853,1441187618846138393),(1854,9372085528807870210174),(1857,65305221574669726230795419363173744660),(1858,9224173766658688598148),(1859,202317119479856),(1860,1008905833407086636),(1861,10920940892388331929605),(1865,84628054292737532555853841),(1867,414379549934395411),(1868,105564659392553),(1869,104465887019031),(1870,1139548708125802560),(1873,15503917225),(1878,8276064954694311554513083642109972),(1879,89464348029139843910148101),(1880,1062975419295498403),(1881,886463599936530901493638414374),(1884,1026919679476473908),(1887,140754468831419),(1888,19647221523255592023654417),(1890,1396215947962236935),(1894,1008905833206161436),(1895,1441187617638129681),(1896,67703757013528611200942096),(1898,402943173672859391269022351191967659212808),(1899,20771236167982662500094916836267859974),(1902,8634085144975337824411),(1906,1711436583582261277),(1907,815240603533221972),(1909,75566387153117803982545065),(1911,127008627023958),(1912,572013781484757033),(1913,1042400220956592903248971210820),(1915,8560329682332482404521),(1916,17114661057),(1919,17114636513),(1923,28412966877252667945926681),(1924,1876193),(1925,2150158270771006118226433197432850),(1927,1008906933991997468),(1928,8781690634858845773990),(1929,70126220951332925597876386),(1930,13134644787066249257001),(1931,4612100396326310027289),(1932,4612235516959112183844),(1933,4612235513110821486633),(1935,7084364968756828586048),(1936,4686036005156035559472),(1937,4612172457769041264672),(1938,123315045840711636725891138),(1939,4766589109642071602924424840478726),(1942,463926290647719977),(1945,1126004372997906579),(1948,1153061709118038183),(1950,123157450432540),(1953,1135009372893569078),(1955,125906229469332),(1956,117112082825364),(1957,1008895387510186133),(1958,8671001134076987064454),(1959,17114833112),(1960,2097365),(1961,139104999973077),(1962,1008905833676054674),(1963,17114833128),(1965,1148557008368713906),(1966,4612140911130032021512),(1967,2393557092557860895820887300947988),(1969,2072801),(1970,32644797613773472068378665),(1973,103065279977135281921474630),(1976,6752301060730723270792),(1978,2097257),(1979,13577299091390623776813),(1980,107603769666379853054386229),(1981,17181761705),(1982,2097321),(1984,2555776747748960717201219126427654),(1985,990910679573217413),(1987,99517748977817),(1988,9224214310602019152016),(1989,1008906933993021468),(1997,17114529985),(1999,1761449),(2000,17114833049),(2003,9482702919763586662558),(2008,1603340847884836900),(2009,1031421083302305958),(2012,314470320990737138909272211462),(2013,25502392427),(2014,63140865323836744350787136037151031302),(2015,1657381293090267177),(2018,972870438983245845),(2019,9224196293453992312964),(2020,1062977070777917636),(2021,419240837358325359305714266051415610802180),(2022,119997251088368065554096134),(2024,140202028310681),(2026,15504023768),(2028,208915598630941),(2029,15369699497),(2030,17114603673),(2031,124825944703176459411832854),(2034,208915598770227),(2036,118780098020886115820675078),(2042,11400650846886532259876),(2043,17114603733),(2045,17114603689),(2047,208915598762029),(2049,17114341545),(2050,982954919004746136508650536964),(2051,139652473626750),(2052,4686036000204541804589),(2053,108203214755541699262816303),(2054,7969817686545936883848),(2055,9445881521098727104687),(2056,139648245415976),(2057,139653614477438),(2059,108203546859985970909691942),(2060,208915598762085),(2062,1062279495530088269697377804308),(2065,767592343199765657278839406633),(2067,17114603735),(2068,127005875265686),(2069,1153061707440677054),(2070,8449617691592382234770),(2071,96768365985945),(2072,1384537),(2073,1008923970248548377),(2074,1008923978503487577),(2075,13208400242012121243686),(2076,14056950469402760618022),(2077,1715941283929563174),(2080,4686036001307275001894),(2082,1612358492500041766),(2083,1603350193733672996),(2084,141302277570624),(2085,544758907139085341769740632196),(2086,1387155418165714973),(2087,1062977070777000005),(2089,572025879065829412),(2090,963875884916981809),(2092,140754468946013),(2094,1139515171880214682),(2096,17047036030),(2098,37783433264874648796110873),(2101,963869837402284118),(2102,123157450399901),(2103,572025879065829424),(2106,55314923860285404409012272),(2108,127558382788732),(2110,563017030543646756),(2111,1148518522240229545),(2112,77076917049169904617586839),(2113,12282380423),(2116,11363649242107862163476),(2118,1153060609606934763),(2119,1153061709319815390),(2121,1603372185442639973),(2122,1603338098971156525),(2123,67103352950434546010480806),(2125,102816619552937),(2126,1153060609606901989),(2127,106115422937254),(2132,1144042962843959422),(2134,1153060609606901933),(2136,941344691298836612),(2138,815249400431583365),(2141,31434026890058544154198052),(2142,6899870508621260685452),(2144,10920936398135492943908),(2145,1144037463540572278),(2151,124826092412234286781227043),(2152,119988322805682997972582406),(2156,986392784549593245),(2157,6899875013320668119180),(2159,84628054184646193696653329),(2160,99516809420947),(2166,1153060607928541310),(2167,9371761230047717007486),(2168,869297544165146778),(2169,139104999932097),(2170,102762089264516544363667481),(2171,1144040213930033192),(2172,12550840468),(2173,1878069770264682516),(2174,141299459014710),(2175,119997251088368065553940484),(2177,208915598860396),(2179,140754468946125),(2180,17114833101),(2184,13134644787616005259300),(2185,1139548158436941981),(2192,139654017663153),(2195,11437373172956055117849),(2197,123156577132593),(2200,810740296265924657),(2208,972895181216448648),(2213,38388006922709196815654953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2208248 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6be43d88db1285 0x257450e82971455 0x1c9c64942379442 0x4f443e424d84ca) (w 0x9ae07d888b0b12 0x303201fcaa1007d 0xfc6f0888b03fe 0x68c0578a271542)) (q (w 0x70422f403f805e 0x28744578de10347 0x22144458a2112ba 0xfc4a188e5115a) (w 0x3eec0cb818d0f52 0x30dc3ed86090116 0x17540f1403f8f36 0x3eec07d8b390822))) (q (q (w 0x10343f2803e8527 0xfe00084010816 0x37e422f833f114d 0x3ec0ff836d053b) (w 0x3d7a152cb390baa 0xa72167c1cb03aa 0xa7659c85d501f6 0x1b1c442874d129d)) (q (w 0x3eec36f8933127e 0x253c0bd8bb285bb 0x24fc49c888511a6 0x20ec0d4417b81f6) (w 0xb7467c817b0353 0xa941678c8d0666 0x162459c84110baa 0x290430487110a5e)))) (q (q (q (w 0x3ec1b187db0fb2 0x28dc4b090fd0062 0xbc01f8a171476 0x29743cd80010802) (w 0x22b445781a2807f 0x22c47281971f7a 0x162409e86090f9e 0xd8c3f28a270fb6)) (q (w 0x22e510895d143a 0x1e043bf82a51401 0x54c2a1847701f6 0x144c1b182328347) (w 0x78a0d1c73d0346 0x2a820f1c7810efe 0x162405781e306c6 0x24e476281970346))) (q (q (w 0x236c65c88d71152 0x21ec4418af31616 0x102c206808b1116 0x1d240008401005e) (w 0x22e3c0877f0e7a 0x22ec7de88c70081 0x65c16787a50346 0x230c49c85891b16)) (q (w 0x182446d8cb911ae 0x220c4408af31482 0x253c1b187db10f6 0x28dc4b090fd01f6) (w 0xbc0458a171476 0x1cf43a480010802 0xfc3c0877f0e8e 0x378a01fca5d0f36))))) (q (q (q (q (w 0xcf43a5864f1832 0xc40b383c3026a 0x21ec588838501f6 0x22e444588831972) (w 0x1064bf8aa51006 0x22e000803f1451 0x6347de88c11da1 0x22a449c8fbb032e)) (q (w 0x2a94544897f15e6 0x1034205808b1116 0x2de201fc03f1486 0x17547dd8fbd1d82) (w 0x28dc51d8beb031a 0x2bcc49c80fb12c2 0x101c2018a171cae 0xfe000803f080a))) (q (q (w 0x40da045c1311855 0xf4c516829b0ece 0x2a2c1ec41a39a0a 0x53c317862d0106) (w 0x68c1cf8773123e 0x8dc51589331622 0x44c44fc8cdd1986 0x289c1a9836506da)) (q (w 0x8de77f8a2a8347 0x117c45389351076 0x18743f281a305bb 0x21246d487288347) (w 0xd9489889f91a0a 0x1c9455b42e38736 0x17343778a2d02ee 0x1eac3d481670ece)))) (q (q (q (w 0x236c49a88370f9e 0x117c45288a71152 0x101c0ea8a5d05c6 0x1f6c30487d912be) (w 0x41944dd803f0fca 0xd8c513852f0b12 0xb720bbc0010802 0x26ec0bb81a3065a)) (q (w 0x1c443ed815320ca 0x14bc3f2803f0fb2 0x10041b18a270b12 0x100417141778002) (w 0x1c0c6b441a38002 0x236c04587ce83ab 0x29740d1845f114a 0x1f640bb873d0f06))) (q (q (w 0xfc3f287db0c12 0x10041b18a270b12 0x3dd45b2408b8002 0x5de66e8a2b0dce) (w 0x35a0d1c6a7046d 0x276c0d187350dda 0x288449d88c302ee 0x1f940008a1d12ba)) (q (w 0x65c5bc40d788a6 0x323406b818d1f76 0x288401f83c1005e 0x7dc0008a1d12ba) (w 0x53c61540d783fe 0x18744dd83631e66 0x5de52e87e50fb6 0x289c0a980d7080a)))))) (q (q (q (q (q (w 0xfc3ec871106c6 0x7ec00084010fca 0x1e0c0bb40d78116 0x54c04581fb01ae) (w 0x22e000803f0802 0x2d9406bceff1d71 0x1f7434f91310e22 0x1f9430c89670ef2)) (q (w 0x8de0c68af482ef 0x276c0d180d7027d 0x101c0bb8a271846 0x1dec3cd8a5d080a) (w 0xfc200808b0eae 0x450e895d1442 0x2fe0e580be8117 0x35e454893903cd))) (q (q (w 0x3bfc563413f831a 0x25ec0458ed702ef 0x38c6ab41e79542 0x38e36a86d11706) (w 0xd8c7fd81e713d9 0x2be200802f015e 0x323406b8af31cad 0x76416741e7805e)) (q (w 0x6ac7dd81ac85bb 0xa940f341ab8dde 0x33ba0d6cb390b9e 0x16242b48c6f1c7e) (w 0x9c001889e83cf 0x395c5d98389084e 0x2be40778c93129e 0x8cc47288dd110a)))) (q (q (q (w 0xb742b4802f035a 0x3ec0f3852f0b12 0x3dac23b42338062 0x366a171c03108ea) (w 0x7c41cd83d10b4a 0xcb4202829d14ba 0xb8c119808f0652 0x1f943ed860903ce)) (q (w 0x14bc2c48b390b9a 0x10042a18153015e 0x3ec018803f0782 0x12bc31d408f8116) (w 0x18642c889671a42 0x2a8406b40af8fca 0x35e49c818d12f6 0x79c11985130359))) (q (q (w 0x173405780d70b12 0x2bcc73589390f56 0x101c72b838710f6 0x1dec3cd8a5d080a) (w 0xfc1e0808f0eaa 0x22e04580fb0062 0x324a047c0011452 0x2be12b871710ea)) (q (w 0x1ca405786810b71 0x7dc64683290666 0xbc1b286ef053a 0xa9401f83c10802) (w 0x22c4bf8a89154a 0x2b3c354849081af 0x5c34085b91dae 0x31c04b8f330e52))))) (q (q (q (q (w 0x135406b8a0d1602 0x2a244c08aa50802 0xfc52e839b12fe 0x22c59c85d9139e) (w 0x7041998020812f 0x1bbc440829d10ee 0x21c2e5881706ca 0x36a467c88c5115e)) (q (w 0x2974200802f0d7a 0x2a2455282a5007e 0x17642ea85cf12fe 0x35e045808f1672) (w 0xf5456785771fb5 0x2bc4f785b9055e 0x7dc646833b0666 0xbc1b286ef053a))) (q (q (w 0xa9401f83c10802 0x22c4bf8a89154a 0x2e2427e8a8a8467 0xbb2157c081175a) (w 0x27bc76b8acf0e06 0x70c01c8037055e 0x3234196829d03e2 0x6419f8835017e)) (q (w 0x2040638f33002e 0x18841198a0d1602 0x100401780970fbe 0x2b144c080fb0782) (w 0xa9401f8a5d0736 0x17344bf8a89154a 0x2ce42ec89cf0baa 0x393a04bc08b011e)))) (q (q (q (w 0x273c06b80970486 0x2b1459c85cd0bb2 0x25e045808f14ba 0x2d3402f8149002d) (w 0x426c35d8cc307aa 0x7fc7c040d78736 0xbc61480af03ee 0x52c06b40af81f6)) (q (w 0x1bbc05740d78736 0x27bc76b81b8815f 0x2a24552840101ae 0xfc52e8ac512fe) (w 0x22c04780970b0e 0x9947fa8c9281af 0x1a8400b805d010e 0x2d3456781490dce))) (q (q (w 0x1aec661814b07aa 0x27bc2dc909b1fb6 0x21e52e839b158a 0x97449a8197067d) (w 0x117c5ff8149914e 0x36a4415414b86d2 0x2bc506814b1bea 0x25c2c380d7010e)) (q (w 0x10040178a5d0736 0x2a2455280fb0782 0x22c01f808f12fe 0x25e49c813e810f) (w 0x101c72b80d795e6 0x25fc043813f880a 0x22c0478aa51512 0x236c74d87ce810f))))))) (q (q (q (q (q (q (w 0x8ce4d38c2a8373 0x100452d839b02a6 0x22c01f80870ad2 0x22a449c8292807f) (w 0x1e0c2028e5715e6 0x2a244bf82dd007e 0x23c01880fb154a 0x22c043852f0b12)) (q (w 0x101420380d6807f 0x2a244bf8a5b1636 0x1e6c04780fb154a 0x222a01fc08b007e) (w 0x292c205840d01ae 0x28c454c8ab5131e 0x21e017803f0002 0x3ccc854805f11ed))) (q (q (w 0x31c6d48b0121b2 0x28540fd86b513ae 0x3b5c057814b15b6 0xf041cd8c2313ee) (w 0x263c5668591010e 0x3ec54c8991156a 0x45188a6315aa 0x17e01f802f0802)) (q (w 0x59c30981ff1bbd 0x173c46d8cb91286 0x4f46ad887b1106 0x263c20583851116) (w 0x14bc2c482dd156a 0xfc518803101f6 0x6aa045c001005e 0x38141ea408f865a)))) (q (q (q (w 0x285458082e7012a 0xca44eb8ab7011e 0x17342e785d50bb2 0xe6c1528b39035a) (w 0x162416e808b1496 0x54c02f85690a5e 0x2a644c88ab5131e 0x298c56a80fb0062)) (q (w 0xfc20080011462 0x123c285405f805e 0x2b6c50a89d70e06 0x27dc76b80af02f2) (w 0x2ad44c78c230a4a 0x45188ad51532 0x1e743cf90a90ef6 0xbc01f8a6300be))) (q (q (w 0x2a6409f80870782 0xfc4c78ab51462 0x2982000c02f0002 0x396a01fc78f0f36) (w 0x5454f405f8bc6 0x441c3de861f0daa 0x1f841fb87db0fb2 0xfdc367805e810f)) (q (w 0x1f8c88387bb0f7a 0x10041b183951596 0x2b4a02fc001007e 0x1004043805f0002) (w 0x17e1ca8001007e 0x1ef436a8d931cb5 0xfdc3f08a232212 0xfc200805f1596))))) (q (q (q (q (w 0x17e52e83950002 0x45178c391451 0x187c50240878802 0x17c0438a268117) (w 0x2b4a02fc001007e 0x1004043cacb06c6 0x409c569408f8002 0x456580af8002)) (q (w 0x4fe3f081b481af 0x52e3dd86c91c85 0x33a40bccc391485 0xbc674813f005e) (w 0x6ae0098068827f 0x4fa0d6c5310a99 0x17c51484010806 0xbc06b8ce91872))) (q (q (w 0x381461e413f8802 0x1f845aa87db03d6 0x7ae3f190ec836b 0x4fc51381b51481) (w 0xbc0a980d719d2 0x17e02f84030802 0xbc569895b1a15 0x17142a040d78002)) (q (w 0xb0400882450ebe 0x52a121cf39027f 0x18a47a7414ba20e 0x52e815814a8527) (w 0x1b540d5c4e10355 0x41741fb85c7220e 0x52c521429d872a 0x1f6414e8a5d0806)))) (q (q (q (w 0xbc67484010fb6 0x10040a981b50fc2 0x52e0178ce90ad2 0xa7636a83490e51) (w 0x441c3dd86c90355 0x1f643de85c1054b 0x1f6c12183da855f 0x1eec3648b8e8487)) (q (w 0x288c81587e12212 0x10040178ce90fc2 0x28a402f80d70296 0x17e02f80d70296) (w 0x290a061c0c3044d 0x37b206bca5b0806 0x236c585838512b6 0x21c0a5c88b10f6))) (q (q (w 0x17c0008401005e 0xbb62c48086844f 0xbbe07d8401062d 0x1f6c3048e9b1ebd) (w 0x23c297803112b6 0x89c52480fb005e 0x17c200800105da 0x395c0dc887a85e3)) (q (w 0x2924176805f0062 0x1f6c304808f044e 0xbc200800112b6 0x90c0ea861a8373) (w 0x95c56c8a131b52 0x150c649806f0496 0x27d40dc8a610ad2 0x10040fd89d51ff6)))))) (q (q (q (q (q (w 0xbc4569802f12b6 0x3ec1138a49011e 0x2b620eac00100be 0x22044038c211dfe) (w 0xcdc09881d505ff 0x2ac40ff81b9191a 0xc429782dd1316 0x114c7fd89f505da)) (q (w 0xbc4569802f0802 0x17c07d8227011e 0x14a432241d58002 0x23745e685cd0b4a) (w 0xca405281d50f9e 0x182430e81b9191a 0x7fc569895b0fb6 0x26344c582f103e2))) (q (q (w 0xb74113802f1562 0x417680310a5e 0x17c07d808f0802 0x3ec43f8e488373) (w 0x17c00080191562 0x433c17f41d5880a 0x200c09d8ad31d5a 0x14bc0ea83691d26)) (q (w 0xc46a68167011e 0x21ec54a8ab11316 0x220c65c80bf11ae 0x10041768383129e) (w 0x2984202805f01f6 0xe7c49580190736 0x41138a49073a 0x3fec038408f8372)))) (q (q (q (w 0x2b4c6c585cd03ab 0x235c04781f1010e 0x253c52488830736 0x10042a18153044e) (w 0xe0c02f80fb0002 0x162417740878372 0x7c40ea8ad2811f 0x2b2c6c585cd011e)) (q (w 0x220c65c88d7015e 0xfc2018e571492 0x54c04387570f36 0x17c07d80010a86) (w 0x645eb891c807f 0x415403d8db70fea 0x206c41e80cf0e1a 0x40ac3e28aa1139a))) (q (q (w 0xbc67484511872 0xf74200803f0fc2 0x235c404840d0816 0xc443d8b0b193e) (w 0x2cc4418cb902ce 0x117c07d83851a9a 0x17c4458af31152 0xdec8848e4e8033)) (q (w 0x2b14020861f15a2 0xbc67487e10fb6 0x100401f8a230e22 0x3534059840d0816) (w 0x22a422f80fb070a 0x6402f888b15e6 0x1062c38f4e8033 0x13f484a8ddd1591))))) (q (q (q (q (w 0x2c0c27f8bf5158e 0x1ee203dc7e10be6 0x62043c6c90526 0x22f200cc03f0082) (w 0x3694727408f9872 0x2b1404591090f76 0x1f840fd808f1bea 0x640bc8a408117)) (q (w 0xbc2008ce90116 0x30e406b4019807e 0x6452e84031482 0xfc017840119d2) (w 0x2b3c66e89ee8033 0xaba045c26504ae 0x33a4200808f8736 0x6401f87e1005e))) (q (q (w 0x1eec3648e4e815f 0x61a059c7e12212 0x2942e680a71d2e 0x33e36487230f72) (w 0x1f843ed861f0165 0xbc6748a231872 0x1ec8468e5a8167 0x1c145fa407b8fc2)) (q (w 0x1ec50580d78be6 0x5b406780511cb6 0x2a843f080fb02ce 0x40ac30e804112fa) (w 0x1f843ed80b3158a 0xf04511802f19d2 0x220457e88831972 0x100401f8a5d1cae)))) (q (q (q (w 0x297420384050032 0x75200cc05f015e 0x2cc56289cd0bee 0x2bc00c81f103f6) (w 0xfc000854302a6 0x1b6c12640198802 0x17cc5818bf5148a 0x288c3f080868083)) (q (w 0x4254054804680f7 0x21dc57e856b0616 0x21ec440833311b6 0xd946498d190082) (w 0x29144fd86db04ca 0x17cc58180d717ea 0x290c815807b1c86 0x18247af813d059e))) (q (q (w 0xfc67487e10fb6 0xc42c4802f0802 0x6402f80fb0a5e 0xe1c82c8d5a8083) (w 0x4c40208c2b14ba 0x14bc07d80311ebe 0x33a43f087db0c12 0x16240178401007e)) (q (w 0x26f2020c05f0032 0x52c0fd8a43079a 0xfc67480190082 0x11e017800100be) (w 0x1c203dc7e1011d 0xe1c6ad85cd0586 0x7c4023807b14ba 0x42a181530082)))))))) (q (q (q (q (q (q (q (w 0xfc674805f01f6 0x1624297802f0802 0x25c43b840198032 0x1061c38d5a807f) (w 0x6017800112b5 0x4017801919c9 0x65c0c68fbc8003 0x10c6f989268033)) (q (w 0x4e41984047818e 0x115c73d801880bf 0x1c600088a51266 0x116422b81f70031) (w 0x26f41ca8046810f 0x3fa4741404793f6 0x1b1411a861311da 0x420a054c5b503a6))) (q (q (w 0x3e2c4f740af8726 0x33e58b87a88167 0x1f5c027868f0c0d 0x186412384430882) (w 0xd8c3f289670b22 0x41ac4f640d78f36 0x5e4813801e82f3 0x24d47f28d22830f)) (q (w 0x115c45288a71616 0x14fa0dcc3650dde 0x27740dc82d30c2e 0x74e3f280011efa) (w 0x279c1c6880d00e1 0x3df44ee895513c6 0x43f281d314ba 0x31bc0544071803e)))) (q (q (q (w 0x2be447183e107c6 0x223c2898479112a 0xf247838c051112 0x14bc2b4813d071a) (w 0x1c40c340a98b12 0x5e481380b280e3 0xad483e812c8167 0x3a1448688f30ef6)) (q (w 0x92c138811d0472 0x38c461e8df3009a 0x2cc2b480af0726 0x2a2026c15300e2) (w 0x10fc1e940718f06 0x26dc61189ce8153 0x110455b404d809a 0x2474085867f0422))) (q (q (w 0xe544be80c70086 0xca438f8448815f 0x2adc28f8ca9122a 0x18ec1c684cd03e2) (w 0x17345228a8d0b1e 0x6343d5883b1d0e 0x24d44618fbb032e 0x229445388ab1616)) (q (w 0x4017836908ae 0x259c34f86190b22 0x91c77f8783009e 0x35c52e81530fca) (w 0x13e026854302a6 0x1d241e3805f0791 0x29c3d491030042 0x5545058b7b0dde))))) (q (q (q (q (w 0x1f9452e8395015e 0x22ec409897d12f6 0x17e5428aa11f76 0x17c3c1883b02ed) (w 0x21cc49a8197031a 0x115c45288a71616 0x150c0278a4106d2 0x2bd2027c04d0002)) (q (w 0x6347458391071e 0x219c6548fbb032e 0x229c4548b0b126a 0x115c35282a3114a) (w 0x2a944bf912b15a2 0x1a6a02fc2c71512 0xf1414d86990afa 0x38435782cd0262))) (q (q (w 0x22945858eef0b2a 0x4895805f08ae 0x13c5628a43058e 0x1b9c651404f809a) (w 0x35c4e8836914ba 0x27344e789bd1dfe 0x1342a18153009e 0x960dc8024809f)) (q (w 0x4f401280991789 0x17e3b58070804b 0x17c52e8e590049 0x963f28001005e) (w 0x1c6c053807902dd 0x33040aa873516f6 0xe5402383030dde 0x6a2038c96307ba)))) (q (q (q (w 0x291c03880799e86 0x21bc3f285690a86 0x3eec45d8813099a 0x65c0c68a3b146e) (w 0x29c19a802080e3 0x55439a8b7b0e3e 0xe5402383030dde 0x1c4340807912c6)) (q (w 0x133445d89151026 0x230c0c68fbb032e 0x22ac439893510ce 0x58c0c188a71152) (w 0x9451b8a3b06d2 0xbc00085430fca 0x860278569009a 0x348c07285cd1899))) (q (q (w 0x2c2c49a8ecd1d0a 0x229445380c70086 0x60c3cd8395141a 0x17c4c08a5d0372) (w 0xbc000845102a6 0x13c02680211486 0x1fec0e080f08043 0xe3c14f8cf9115e)) (q (w 0x3eec0cb818d0722 0x24d441b8d23078a 0x229445388a91616 0x271c4de813d0306) (w 0x162401089c312a2 0x860268001009e 0x382a012c09f0581 0x3ccc7188c3d0476)))))) (q (q (q (q (q (w 0x420c3cd843f07ee 0xc4c78740438726 0x5740218a5d0f06 0x5744e740438002) (w 0x8602680210086 0x20a2021cb0708a9 0x57456940478d4a 0x1c8404b40218042)) (q (w 0x222c09c8af31152 0x2a24552897f162a 0x5740008a431452 0x1e6c121404d8042) (w 0x253c72b838314ba 0x308c898404f8a86 0x148a038c00108ae 0x1cec2a485471d26))) (q (q (w 0x1b9c32487af0cce 0x44c40d18eff1456 0x22bc4648c2313b6 0x230c0c681971f76) (w 0x22ac47e8935106e 0x288403888a71152 0x1c63f2888d143a 0x375203cc18313d9)) (q (w 0x60c1ad89e71e4e 0x18fc304861705c6 0x173c2ea85a5183e 0x16240f38b390b9a) (w 0x7fc81380790a5e 0x116422b81f103ee 0x1f94000854302a6 0x1c461180fb0062)))) (q (q (q (w 0xd2484040798042 0x38c7fd8729009e 0x1e6c21f83630fb2 0x229c5768e5714ba) (w 0x1f942a1815300f2 0x3964010804d00e2 0x3e7c562404d8fca 0x643c3817b009f)) (q (w 0x115c4f781f706b6 0x2a24000818308b2 0x332200cc97f154a 0x97401389ef2062) (w 0x253c0cb874f067e 0x2bb457c89351926 0x2a944bf8019114e 0x13451480fb1512))) (q (q (w 0x97c3c240198042 0x477f8ad9004f 0x2b4c5178ffb13ea 0x3d8c00cc0210032) (w 0x1eec37c8e4e8043 0x33a43de85eb220e 0x2b42026cacf005e 0x384038ca430f9a)) (q (w 0x288c3eb81ed0c46 0x33a4181870b0d92 0x27bc2618661005e 0x441c2f5804d1efa) (w 0xbc67487bd0f76 0x1dac2b9404d8032 0x843f0804c80f3 0xae4311404d8032))))) (q (q (q (q (w 0xa9436587d70ebe 0xabc2f584470356 0x33a43de87bb220e 0x1343f08393005e) (w 0x844e780190042 0x840ae8a288043 0x339c0508ac48043 0x840ae80011486)) (q (w 0x1e2c3c689a4809b 0x6241558d5a812f 0xbac1fd884111d6 0xe1c04b83e107c6) (w 0xbc0f58018812f 0x1ee21f807a8133 0x6204fc02f14ad 0x1044df40af8966))) (q (q (w 0x273403d852f0b12 0x26404f85cd015e 0x3ec017801919d2 0x23a020c04d0042) (w 0xb644f7408f887e 0x5843b78bb90d3e 0x7dc0ff80970b0e 0x3ec045836508aa)) (q (w 0x220c46b887b1126 0x2a945448881100e 0x395c57988a912fe 0x17ac261408b8002) (w 0x283488987bb0f7a 0x1e8c0478a5d0116 0x84017801919d2 0x1044e78041009a)))) (q (q (q (w 0x116200cc0190fc2 0x41646c54021820e 0x32c4453404195f2 0x862ec84590042) (w 0x4f452780411069 0x1060178ce901ea 0x395a026c0f51b71 0x441c261408b982a)) (q (w 0x84569408f8f76 0x25e00081fb01ea 0x27bc0478071159d 0x1f848478e210c3e) (w 0xbc00c809719d2 0x2f12038cf9f02ba 0x10c452815b1616 0x44ac35282a308aa))) (q (q (w 0x3e7c0388a4313de 0x57400c81fb0002 0x102021c15d15a2 0x290c5628ad312b6) (w 0x1060109033005e 0x3d40ae80432066 0x389c000801903f6 0x7ec00080408087)) (q (w 0x10c819801901ea 0x1b9c791404182ba 0x1dcc1d487310bb2 0x165471987751e9e) (w 0x640fd8f9f2256 0x423a021c15d005e 0x44ac3578cb7027e 0x6d41618f57088a))))))) (q (q (q (q (q (q (w 0x54c569895b19d2 0x40cc010802f0a86 0x7ec07a815d0086 0x1041c980010032) (w 0x28a4895808a80e3 0xb0c03d8a5d0002 0x840388ad319d2 0x57402080432066)) (q (w 0x6407a81fb0002 0x1d2441d4019805e 0x229c58589350792 0x24e40434021914a) (w 0x448288ff115a 0x22dc2538d788083 0x10e3268cf9026e 0x4d42428fbb046d))) (q (q (w 0x9443338261126a 0x1b9c02088a70042 0x2ad44c780010306 0x1c600c802f1532) (w 0x1a2203dc5911771 0x2b7c6b086a50546 0x1d1403840879496 0x2b6c5c686a71076)) (q (w 0x22d425280871c5a 0x65c7dd818d115e 0x229c5858b11126a 0x1ec4fb8183114a) (w 0x45258d2d12b6 0x640178a99156a 0x16c53140718ad2 0x1ebc50a87830bb2)))) (q (q (q (w 0x2b7c37380471076 0x24d47848e5d15b6 0x404c4fb8183114e 0x34b43ba895b0082) (w 0x263c00080710782 0xbc2c88a99156a 0x164480340418032 0x1e1202dc019005e)) (q (w 0x263c00081830292 0x640178a99156a 0x9c56d407181f6 0x27dc038895b19b2) (w 0x40208a3100b6 0x129a013c019005e 0x409e8079178a 0x10645a8b0b0b12))) (q (q (w 0x22bc02082a11495 0x24d40c681971f76 0x54c0c188a5114e 0x2b3454c8ab50002) (w 0xbc61189f7004e 0x3d8c57040018032 0x600c802f0002 0x2bf487a8bfb0f61)) (q (w 0x1bc441888111ae 0x2e4472c8adb15be 0x2b844ad8ce90b4a 0x3ec61189f700e2) (w 0x14bc2c480011462 0x640178027159a 0x600c802f15aa 0x663d3874513d1))))) (q (q (q (q (w 0x27ba013c2672009 0x3f2a020c9eb1fee 0x34e41298d3904c6 0xc2c11782f480b7) (w 0x1ea40f184f50612 0x1be7ff86ef0f5e 0x2a6c1d680e902ad 0x47fd8aba80e3)) (q (w 0x17ec2f48e4e80f3 0x1e65f3807880f7 0x10603c80010081 0x2c6a043c59f1721) (w 0x2d42045cbeb163a 0x1e6c1ca8d551b6e 0x23e200840314ba 0x1e6c1cd843f0465))) (q (q (w 0x26637d8678812f 0x3002025c3a30095 0x277a022c395008a 0x19640878b51168a) (w 0xe541448c01008a 0x10f42fd8a9e808b 0x27e1cd80c71b52 0x21b402d887500dd)) (q (w 0x117c0e0840d03fe 0x16e653872115c6 0x1be03882631f99 0xce01b80330375) (w 0x11f2038c1dd029d 0x2be6418279051a 0x3f1a059c1211879 0x1bd464e40d78726)))) (q (q (q (w 0x293437a8af081c7 0x3965398a7713fe 0x3c63ca87930339 0x72c05885d90405) (w 0x9ac0508b3f1ab6 0x14bc2c4838501f6 0x12e086804a8143 0x2caa083c3851ae9)) (q (w 0x2c2c38c86a50546 0x182484b412d9622 0x394c14d84a30802 0x2d5c8228d170112) (w 0x43c78f41359622 0x5263ce8ae6827f 0xc1a0a7c7910ebd 0xd7c58282eb06aa))) (q (q (w 0x1eb449f884b10f2 0x1fea0aac6f50f06 0x1cc03a81a70266 0x1d2c67c88c51266) (w 0x1c740728bc90e9a 0x299479082bd0e2a 0xf74375896914d2 0x174c3c18a7313fe)) (q (w 0x16ea099ca770bb6 0x68431e8b790c12 0x13ac03981f103e6 0x1d2c0aa893d0a3e) (w 0x34a45e487150e3a 0x3c8415e813301ca 0x29c47fb859d14f2 0x29a45328a770f06)))))) (q (q (q (q (q (w 0x1bac353899f12d2 0xf744f08e9914e6 0xf9c53a407393fe 0x23fc4618fb10e6a) (w 0x278435389391276 0x15e453a40e58dd6 0x197453a41339f62 0x1c442cf8a191e9e)) (q (w 0x4cc47f891b0e6a 0x3a6453986eb0d4e 0x8fc4ff807313c2 0x8ac13c82750472) (w 0x270401b810f124a 0x39c08d813f0242 0x3fdc53c40738496 0x3960728a710e5e))) (q (q (w 0x2b9c26984df0e15 0x39453b850d0f2a 0x29cc0908073149a 0x8ec11f89ff1d32) (w 0x92c1da82790472 0xdc087892504ea 0x354a039c13f13c2 0x5243ca879b1896)) (q (w 0x24944b58a3915ce 0xe044308ed481cb 0x1d403b80911c12 0xc2c7d8873b05d6) (w 0x23fc4618a79060e 0x3fdc585887910d6 0x24cc49f89391276 0x1eb453881f303f2)))) (q (q (q (w 0x299453b878302aa 0x1a9c4cf896914d2 0x278474c8a730dd6 0x380a03ac9ff149a) (w 0x1d42fc85e7029e 0x17342ae855901ca 0x9d411d823f00e6 0x24944e0822b04f2)) (q (w 0xed40878121027e 0xdc073824b0236 0x1d63738d8c80e7 0x1de670878f2185) (w 0xec447f874d13d1 0x1b9c41d8ff51272 0xc43bd807714ee 0x1b9c4b740778d4e))) (q (q (w 0x2b9c0ef8a4d14ee 0x1dc3af8b450ab2 0x1de50d80e7024a 0x77c53b87831e35) (w 0xe1c3af8b450ab2 0xe1c3e84091949a 0x30c0df40e5949a 0x1fac1918b63033a)) (q (w 0x17f470187c1010a 0x3943c8879318d2 0x45406380910ef6 0x8ec11f823d00ee) (w 0x29cc14882950da6 0x1cc50d80370496 0x1db43e0407793c2 0x17e437f82b70cee))))) (q (q (q (q (w 0x1e443c984991c06 0x19d42af40918ea6 0x1734538859d0eea 0x39c125851d0f56) (w 0x1dec3aa80731436 0x24603b809114ee 0x3643af867117c9 0x45481140c381b6)) (q (w 0x2b9c2008a6f1faa 0x2c2c51a85350aaa 0x2a4c3af8b4507ee 0xec453c8a4d10f6) (w 0x39c3a4877d0f06 0x14743d440d993c2 0x27fc37780d901ce 0x195c13b823b047a))) (q (q (w 0x92c53b80c3124a 0x1dc0398a1b006e 0x3d4c53840778122 0x1de5f380770122) (w 0x1f043de879318d1 0xf8419a87c88123 0x44da40c38836 0x391206cc02f1586)) (q (w 0x367a012c393004a 0xbdc87840e58d6e 0x2a0c191413397b6 0xe1c593413f85fa) (w 0x11640fa8fbc8293 0x21320a7cfd908ae 0x2f5a0aac36d06b6 0xa6c1244157a1b2)))) (q (q (q (w 0x226444883c707c2 0xa8c85d415b871a 0xeaa0aec257070a 0x51643d8933028a) (w 0x5863cd843f1c45 0x1e6c1fb829d0fb1 0x5be45988ca82c7 0x29e43b08ce12185)) (q (w 0x1a4c53a85ab1e9e 0x1cbc164903882ef 0x1d84829906f0e32 0x1a4c53a8fdd14f2) (w 0x27840bb8a7714e2 0x5de5d88a731776 0x5e61b5835916f1 0x5ee1dc8077076d))) (q (q (w 0x13020c3c62714f1 0x23a20c4c38d082e 0xe4c71e419d8dfa 0x3d446b85528343) (w 0x68e2ec87a7127a 0x69e08f849f0acd 0x61e3f587e1030d 0x30aa0d4c25705a1)) (q (w 0x35fc2b341ab828e 0x311c5f086f900ee 0x35fc68d40778926 0x1ad403b87590caa) (w 0x2acc3a6864280ef 0x11fc2af41b59b1a 0x54005801308f6 0x4f459e41b989c2))))))))) (q (q (q (q (q (q (q (q (w 0x6760ce89fe8383 0x7f20e9c6e71701 0x3f642c28b791f7a 0x8b441341d59f76) (w 0x2d6463087c90196 0x30c0118419189e 0x8bc06683de83bf 0x31841f187c90d86)) (q (w 0x3102011c0c30046 0x1bd45e940c38f1e 0x11a410d8ae8819b 0x33478a41e388de) (w 0xe1c3c48b30819b 0x2c459741e78062 0x2fc19b82cb003a 0xf2c1d7816902ce))) (q (q (w 0x2c2c442880b224e 0xe1401888cf11b2 0x25d200ec13d01f6 0x63467c40b1826e) (w 0x332a00dcfff0036 0x1b40b540bf8ca6 0x3a60748a9082d7 0x15b42b581370401)) (q (w 0x23f412d80e283d7 0x318c75840e3926a 0x7ce35a88e683db 0x1f6a0fec133037d) (w 0x20c31242018fce 0xf8c59d87a88407 0xe7c10784b0844f 0x3f74568420f8282)))) (q (q (q (w 0x38ec1ea422d9362 0x461c980110282 0xefa117c7ef15a1 0x342c56842338246) (w 0x1ad433d422f845e 0x7e60fc90de846b 0x2a3a0c2c1850f31 0x1bbc4b64237872a)) (q (w 0x8b6000822c847b 0xbc56f8ff715a1 0x2afa11fc22f14ea 0xbc56f823f045a) (w 0xf92116c22f14ea 0x92c0f9422f870e 0x90e1d5823f81ce 0x4cc17b81b10645))) (q (q (w 0x1e54879424797b6 0x5c62d081708493 0x11bc235837915d1 0x99e2cb8d7c849b) (w 0x430a138c27d2179 0xa460188c171796 0x62149c4831a81 0x36ea00cc93d1206)) (q (w 0xa5659382650dd6 0x60a14fc78903bd 0x2f540b942a18806 0x99e036814704ce) (w 0x16145768d1f19f1 0x229c152cfd91f76 0xaae5cd8183127e 0x221458d80230755))))) (q (q (q (q (w 0x5a011c89316ae 0x3401788f71fba 0x5a157c00f000a 0x3040008b991fee) (w 0x24c04e809b055e 0x14006802f11ee 0x1fbc6854005801e 0x16002896b1302)) (q (w 0x36144865512c9 0x2a1a007c5cf0359 0x97c03a4093872a 0x26e5b7822c80eb) (w 0x8b204ec6810955 0x1a0432f40c18ca6 0xa2634b822c835b 0x8b2157c6811259))) (q (q (w 0x1abc11642b98d56 0xb06359822c857b 0x8b2161c6ad0459 0x196c11642b5856a) (w 0xb36254822c8597 0x8b2167cc830459 0x38411642b38566 0xb46700822c81c3)) (q (w 0x8b2169cd690459 0x3c4c11642d99dde 0xb8e7ea822c85bb 0x8b2175cf7b0459) (w 0x301c11642ed9c4e 0xbc6340850285df 0x8b217ad00f0459 0x3a8c11642ff968e)))) (q (q (q (w 0xc4e50c822c8613 0x8b218bc6811c25 0x5341164329896e 0xcae788822c829b) (w 0x8b2172c2e50459 0x3bdc116432d9dd6 0xcd6643822c8663 0x381a032c0650459)) (q (w 0x2d0c116433b8d02 0xcfe814822c867b 0x8b21a4c6811c45 0x1cac116434d8de2) (w 0xd56682822c86a3 0x5821abcd0f0459 0x2bc11641618d02 0x5ae0b5822c815f))) (q (q (w 0x920b1c68102c5 0x2fc11640258d02 0x8b6349822c817f 0xa720d0c6810341) (w 0x1a04008429d8d02 0xd663408e288023 0xd6e3a4874f1a61 0xec44418af32039)) (q (w 0xd6e2ec80ff06b6 0x1cd21aecc7f0b01 0x167c0dc436386c2 0x10e402f851a86cf) (w 0x43b4235892b0802 0x49c1c98a970432 0x136c26e89370256 0x23dc3f4892909a2)))))) (q (q (q (q (q (w 0x167421e405f800a 0x3fdc02f436b8be2 0xdac092405f91ee 0x1423f8a510256) (w 0x3fdc49b405f80be 0x17c49289290002 0x14034405f91ee 0x134426d84dd0e1e)) (q (w 0x17e002805f11ee 0x6e409285f1002d 0x11ec26d84dd0ac6 0xe940a9847f09a2) (w 0x167c0028001126e 0xd9a034c001126e 0x13740598ff70c0a 0x247c3d184d109b6))) (q (q (w 0x23dc000893700d2 0xd72095c005005e 0x221c02f41b98b16 0x3b9c487860503f6) (w 0x136c825856301ce 0x247c3d184d108f6 0x6e448e813d00d2 0x54c0008937005e)) (q (w 0x14493847d08fe 0xd7600089370b3e 0x17c2e68c7b06ad 0x5c82585630fca) (w 0x4ac493835d0b0e 0x247c0a9847f08f6 0x104000893700d2 0x17e002802f11ee)))) (q (q (q (w 0x136448e83690e59 0x294454b80c30372 0x54c26e847d01ae 0x3d6c3c78001126e) (w 0x120423f805f1256 0x1401788f70082 0x17f40928f4880d3 0xbc47b80690186)) (q (w 0x24ac0a9847f08f6 0x14000893700be 0xfc403e80a480bf 0xc9c57582f707e6) (w 0x63c0d98bcf1546 0x1427d85050106 0x30415c867a80d3 0x29600280a480fb))) (q (q (w 0x3212061c00515d1 0x1460840d7800a 0x4ae0028b68824b 0x2df20d9c00516d5) (w 0x145cf41b9800a 0xd760028a8286af 0x11fa1b3c0051471 0x1423d436b800a)) (q (w 0xde60028bce86db 0x3a121bdc0050ff1 0x147a6438f800a 0xe960028bda8723) (w 0xdca1d4c00517d1 0x144164373800a 0xf060028c3a876b 0x2f1a1e1c005086d))))) (q (q (q (q (w 0x1413943c5800a 0xf2e0028b5084e7 0x2dc2172c00505c9 0x140b943cd800a) (w 0xd46002835082e7 0x54217dc00505f5 0x1429d4151800a 0xf56002843c87a3)) (q (w 0x27a047c005011d 0x14022409f800a 0x78e00281e2808b 0x1992029c00500a5) (w 0x1409943d9800a 0x4fe002813e8267 0x91a0fec00503f9 0x140b84247800a))) (q (q (w 0x936002824c82e3 0x6fa002c00504cd 0x15440141bf874a 0x201c45c900b05aa) (w 0x21ec44084a51622 0x38e46c7813d0272 0xc407d837d1a66 0x99e1518649070a)) (q (w 0xefc1db83971d99 0xd8e388836285ab 0x290c1c18d7b13d1 0x30f41dc824b003e) (w 0x2cc40a2437d877e 0x2abc3368667074e 0x273c1be8a290062 0x152c2a785d901ce)))) (q (q (q (w 0x36cc17641458dce 0x3f144f743a78b2a 0xf6e1c28b212112 0x2b521efcc931359) (w 0x453883e59df2 0xf7c579893918da 0x425413286e7057a 0x54404f43e7935a)) (q (w 0x33d468f8d24813f 0x15ec67c43ef910a 0x3eec7ec858503aa 0x103420583ef127e) (w 0x256c7a842ab8556 0x5c382815887e3 0x24405a8cd10f7a 0xbc8248f508123))) (q (q (w 0x388456240b587e2 0x79c43d83de82b3 0xa6415e8a5d0c92 0x339c562852f0ee2) (w 0x362c2e688f887e7 0x290c69a801d082a 0x2b1481a852f07e6 0x3ec4bf8aa519ce)) (q (w 0x3df44f7825f1576 0x29c46718acf135a 0x173412443f39c56 0x7420a8d8b14ba) (w 0x7629780fb1a6a 0x19240f388fb2129 0x1dc414c82bd14ba 0x31144f7424999ce))))))) (q (q (q (q (q (q (w 0x14bc1248a43003a 0xfcc6738ac5206a 0x26b4567897f154a 0x2aec7158a7119c6) (w 0x52c1e68a42803b 0x33a45388abb158a 0x2d400e8ad5135a 0x2b547d08ce715a6)) (q (w 0x7605a8ad3003a 0xc40148fa115a9 0x745698001135a 0x256a00ec0b51576) (w 0x2aec00e8ced0052 0x760188ad3016a 0xa60ba81430149 0xf1205ac3a1191d))) (q (q (w 0x6a20a5c461174a 0x7d422c417586c2 0xe743af41a9880e 0x1be463c41f58596) (w 0x5c7aa82328493 0x68419f423396c2 0x1d7c76685410aea 0x41b43b98c3d0726)) (q (w 0x17f40cf82d51be6 0x28a43c887bb0d96 0x17ac72787ed003a 0x1dc214ccad30bfe) (w 0x2b4c3f6833f857a 0x2b3c14c8a431e5a 0x393c3c887bb0df2 0x7c3f685ff0bd6)))) (q (q (q (w 0x2b4c0cf8f3d141a 0xaf214cc01d1452 0x3c40df43a19e5a 0x290c05681e90862) (w 0x142456782390742 0xee472786731d9a 0x1d5c3c9879117c6 0x283414c87bd0f82)) (q (w 0x7c6f982d51e7a 0x28a456987ed033e 0x4bc569401f803a 0x49c35d8b0881e3) (w 0x19cc078859f006e 0xee41db87730122 0x1f043ab879117c6 0x28a456987ed0f7a))) (q (q (w 0x622048c01f003a 0x2c2c09e818503f2 0x290c0128c3c81e3 0x6b417d8a5d01e2) (w 0x9840238a0d1ba2 0x1a7c15e833b0c92 0x23544058afd20f2 0x2b3c6c588cf11b2)) (q (w 0x161c2e68a89154a 0x2b144e78abb01ea 0x31144f787ed19ce 0x7c4d6859f0c06) (w 0x2b4c00e8a290122 0x7435a8be2803b 0x2b4c3f6877315a6 0x7656987ed19c6))))) (q (q (q (q (w 0x2aec0008ce31359 0x74538802f12b6 0x29c4017895b1ea2 0x43c1a8401d803a) (w 0xe6400b401f815e 0x2ee40154025872e 0x54c1718e33013a 0xbc03c8ad48123)) (q (w 0x2462cf8090815f 0x167c078c2bd0ee9 0x943188e6081eb 0x3abc179412f872e) (w 0x40645c685850042 0x22a449a88671fb2 0x37d40478459114e 0x8ac5568275139e))) (q (q (w 0x744bf8a89154a 0xda4353802f15aa 0x37d42e68f228043 0x5c29c804b07a2) (w 0x843188d55050e 0xda46518a5d02a6 0x283400e86e714e2 0x3abc18240219e5a)) (q (w 0x24d4433866714ce 0x229c45485db11fa 0xda43738b4b1e46 0x2cc4e78df50097) (w 0x2a2455280211486 0x1a8c3248543003a 0x3e6c538807913de 0x860488acf01ea)))) (q (q (q (w 0x1e64f78bc30465 0x4bc1dc8dd10c61 0x2b5403c8281141a 0x3d40488acf0042) (w 0x400c53840218b3e 0x27bc0108abb0002 0x1764628804c80f3 0x7484983b6811f)) (q (w 0x23545988afd0706 0x2b14297804d119e 0x2aec83689cf1f3e 0x743be86490042) (w 0x27bc03c8ad50ec2 0x23c4142802480f3 0x2b3c35b8cfd1e8e 0x68a03cc9ef00f2))) (q (q (w 0xa0c19a807d0906 0xc242c3906d139e 0x1e417584d70efa 0x8455d800113de) (w 0x23c5624091803a 0x2b3c373812f85da 0xbac26b877d0122 0x27bc83689cf00f2)) (q (w 0x8455d8001003a 0x2aec097801c80f3 0x3ac32640918042 0x173c5d9814501f2) (w 0x240c3d3898711ae 0x2a9477991111272 0x1b9c03c86a712fe 0x8455d852f003a)))))) (q (q (q (q (q (w 0x10e325804281d7 0x8e450683630511 0xdf476682cb1ba2 0x246c3d385cf0086) (w 0x25fc5448aa51272 0x29ac15e80790d4e 0x1214243852f0fce 0x2b140a9903501d6)) (q (w 0x92c19f84d705da 0x1b9c04889cf05aa 0x2aec0008a71003a 0x182c02140f98042) (w 0x23fc12889e903d6 0x25fc5448aa501f2 0x1f9c53580790d4e 0x3ac24284870a5e))) (q (q (w 0xbb45628153206a 0xb54125833f09ae 0x29c400e86e70122 0x10e0108abb0002) (w 0x3ee41c080b902c9 0x62c39a873b1cd2 0x2314421897f02f2 0x35aa05ccaa51512)) (q (w 0x34c05c860f03a2 0x15243a68af5026e 0x9444f48e510b9e 0x23f446189470032) (w 0x238446f88e31016 0x121402188e511ba 0x40d429780eb090e 0x1f9c1768ac514d6)))) (q (q (q (w 0xb54125833f09ae 0x25fc5448aa50122 0x1b9c03c86a702a6 0x8455d800114e2) (w 0xed42354019803a 0xe542178a8708d2 0x2b546c38a5d05ea 0x643bd877d0f06)) (q (w 0x2aec0008a71003a 0xc346b840198042 0x10e23487d90476 0x29745d0842f046e) (w 0x10a048c77b0f06 0x2e8421782370f36 0x1f743cb83588087 0x28341b880d70fb6))) (q (q (w 0x11ac15183530482 0x2b600e80ad08d2 0x8a42978ce71589 0x10d45218e0f071a) (w 0x10c52e80ad0802 0x361c04880790032 0x2aec0008a7115aa 0xa04021c01d0042)) (q (w 0x1802048c0790032 0x411a056cdd1033e 0x176412586e717a6 0x24450680ad139e) (w 0x7400c80430efa 0x290a05cc0211576 0x176405c8e312296 0x24450680ad139e))))) (q (q (q (q (w 0x1e400c801d0086 0x5a00cc0211576 0x38c40d0803701aa 0x2ef403c82c7187a) (w 0x2d92021c019159e 0x2e8474486ef06c2 0x10c5218ef114ba 0x1c6400e877d0032)) (q (w 0x2467198ac48087 0x10e03c86a50085 0x273c16a8df32059 0x2b5435a8ef8815b) (w 0x2aec0008a710086 0x10e00c8acf0042 0x645678bbd0159 0x1bbc0478090815b))) (q (q (w 0x26c26b877d1d12 0x6456780010086 0x8455d80ad003a 0x38c425682dc8043) (w 0xb1c5de802100fa 0x30415c82e300f2 0x6600c8acf0086 0x27bc67190c109ad)) (q (w 0x24144358019135a 0x8600e8acf208e 0x158a021cbbb1359 0xefc3ae839700a6) (w 0x2eac08d85a30772 0x7483e822c80f3 0x29743c18019135a 0xa341dc8acf072a)))) (q (q (q (w 0x644d6801d022e 0x58452e40ad8496 0x8456a87831486 0x17641169053019a) (w 0x37444e78acf141a 0x9400b8f87177a 0x2eac00e824b015a 0x1e455d80a313de)) (q (w 0x92010c019135a 0x841db83bf022e 0xec200cc019135a 0x2746a04021900a) (w 0xc3c0c781fc804b 0x57a051c35d06f2 0x7f47668f4b0b6e 0x1fc06382150386))) (q (q (w 0xd9a056c9cf0186 0x2e66f38d65006e 0x23d42bf85871ce5 0x1e9c0eb8ac50c12) (w 0xf246918d6b0f92 0x2c2c5ab88d71272 0x220c57980d501b6 0xdc1d7801710f6)) (q (w 0x1d94544897f0496 0xe14073801d0efa 0x224060875e819b 0x1e9c2df893316ae) (w 0x1b6c2828d970e0e 0xfa41f680cd1046 0x26b455d8d770172 0x3b347a585b71452)))))))) (q (q (q (q (q (w 0x10a452184010f46 0x2b543be80c3014e 0x273c063801d085e 0x24ca05cc0ad0b9a) (w 0x1b2c3d383130992 0x2c4f782bf1452 0x1b6c497827d050e 0x170c00b8de70a0e)) (q (w 0x6ec6c883eb15d6 0x1fc05685cd0172 0x10b42158401018e 0x273c06182150852) (w 0x742178ad50efa 0x114426b8cdc815b 0x743778c6d0173 0x2c9c5678935019b))) (q (q (w 0x22245768b2913de 0x29c2069c385141a 0x229450680d315c6 0x2ed44d640d39616) (w 0xaa2075c6b7015e 0x2d5c3e480890e3a 0x1df43778c6d1266 0x21840758a710172)) (q (w 0x94c4f780cb0006 0x2ca41d68acf04c6 0x2a244bf8b270756 0x332044c01d0062) (w 0x164c0448af31272 0x32e1c280310792 0xc400e877d0f91 0xa6c06082890e22)))) (q (q (q (w 0xe1465482b90b26 0x27bc65482b907ca 0x22443d8b570196 0xe1401883c90b26) (w 0x449c0708ac48197 0x3345c589ac819b 0x27bc78a82bd1b0e 0x2244408afd003a)) (q (w 0xe1401883c90b26 0x283406980cb159e 0x32c56783852012 0x33600e8a0d01a6) (w 0x2e2a075d0090039 0x3ae53880eb1b0e 0x3ac4d69127169d 0x164c14d81310582))) (q (q (w 0x2b3c1c280310792 0x3347d88a710196 0x32c56786f504ca 0x220457e801d14e2) (w 0x34c1e485930112 0x2b8c50683850062 0x28340448af31152 0x164c01883850792)) (q (w 0x3fc06f408981a6 0x24fc442908907b6 0x16ac3bb84d717da 0xe1416083291576) (w 0x1eb2065c01d14e2 0x296c3c187510a8a 0x2aec07f89cf04e6 0x221449c8fd12112))))) (q (q (q (w 0x23fc57e8ad51b0e 0x19248239053120a 0x29c41c280310196 0x32e132801d0dde) (w 0x283406588bf159d 0x117c05582968197 0x22a449c8abb0616 0x2204579832910ee)) (q (w 0x2b3c1328b270632 0xd94206840b117e 0x2a94544897f0196 0x28343778089070a) (w 0x1a9c64e40cb803a 0x1bbc12b8acf019b 0x572069c01d141a 0x135c77c809b0d3e))) (q (q (w 0x367206fcad514e2 0x37c20682ab1282 0xc2c636833301a6 0x2bf44548939060e) (w 0xd844408af310ee 0x32c4f782571b02 0x2245528a8912fe 0x54c00e8a0d0dde)) (w 0x197 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,14942159955973048942596),(2,968380035039043737),(4,8523522113),(5,128657491853445),(6,1058471819668267181),(7,12544348970109601751060),(8,6752323574879495544935),(9,128657491853459),(10,128657491853475),(11,123156175143044),(12,1835189),(13,119697676230340995455664173),(14,1835132),(15,8449581680389831172198),(16,2535568626940742411776338625331220),(17,4828673503056002479715108322054899109726617606),(18,963878083739459687),(19,119989614136321549866778630),(20,55314776475501594624000133),(21,1031441425945133208),(23,1040449),(24,974901),(25,743181909983707269),(26,108312365498509),(31,140754535039016),(32,140192094945305),(33,15033770008),(34,9224403478279982850221),(35,1603338098971090985),(36,968378385771700377),(37,1393938149156294387670007003678670875900747801),(38,12544348967910376710169),(39,15033770070),(41,108312969625746),(43,1188963496839159812),(44,122606016749714),(45,4237577169921246823641147195335253842301493254),(46,1044930232648343685),(47,729663412841750553),(50,1031424931995656294),(52,547231461933678811951114969221),(53,1044931881915957393),(55,119997251088368066158075910),(56,963858841145106578),(57,7859177766045600620608),(58,4612154448317528817705),(59,9335083944373252522048),(60,14295670937),(61,1053965472939810973),(62,125907236061286),(67,17181745365),(68,1008900878692180021),(69,563000534916046868),(71,37783433354947741056475161),(72,15369764950),(73,1148524020402397338),(75,1148535565274505368),(76,1058473471150235812),(77,17181745254),(78,14362927207),(79,619035309496118089571085164701),(80,713091244770358305485457104921),(81,8117436689976502100125),(82,11678236816),(84,1148520721599053990),(86,636368887159887383328797859868),(87,123156644241433),(88,7951551351285401217082552576319507),(89,117110270763165),(90,123157853134980),(92,125907034775678),(95,1062975417483559014),(96,15369789542),(97,106115691405456),(98,1044950023857815697),(99,102815948365981),(101,1008900884799086645),(102,114861087508179586625380388),(103,4612235516959917588512),(104,7121298991500185804953),(107,122607426191521),(108,139652205051969),(112,17181630566),(113,15385147564608570368041),(114,1062975419295572137),(116,169328347652115),(119,169330495365139),(120,1769574),(122,1744998),(129,1703885825975744321955822492098566),(131,4612235504314862706717),(140,1441187617638162449),(146,547235693063366998711170474132),(148,954862087519273109),(149,7010587004609315938448),(150,15237582618665305841686),(153,7121285480700766822554),(154,1022603762376907477296203227237),(157,1764762774112797123438590556241924),(159,71335294196275308827746444),(164,1387164214527172653),(165,77680605177708426292412569),(166,130857052069990),(167,63144820480365259176496424994962907142),(168,65289853522529363233710237),(170,193138292981017615114145300486),(171,61662227405365096003903635),(172,140752858120278),(173,71949049537185222856822018935915765815),(177,9445881488110425358439),(181,761199607497826406),(183,2761029),(184,1031441423998943385),(185,106114550341785),(186,10920940895137379459110),(187,12886155328),(188,2150158270771006118236879430336518),(189,959372285894344768),(193,175926223028265),(195,9482765981153552236597),(198,208915598630997),(203,208915598581837),(206,9335119974268372779052),(211,8449599696438547423365),(212,1441187618846138397),(213,1148536115030319257),(215,11400511223751936237593),(217,140200686117008),(218,4612172464368526991396),(220,140200551833744),(224,26296534919090384933167124),(231,3501383072076922303766703468608220092350824471),(233,4612140917728041410601),(234,63144820480365258807557029473636556806),(239,285875021662148324811482088793416111501365822936489990),(240,9445881521095975379103),(241,1153027620029726873),(243,15237582615918338859061),(244,100617260679327),(246,8449590678241492107427),(249,125908376912020),(250,1126015367845797990),(254,66498041364285305107202188),(256,1148555358832697534),(257,8117526754271327133829),(258,815249400096039045),(263,77075773269958246540673171),(264,1148522371134759059),(273,125906632220845),(274,117110270763161),(275,37783433354933995416469530),(278,1253478),(279,11585104749883287748634),(280,51177326554227825285614408649511403526),(282,125909249589412),(286,13577366645383625023529),(287,125908375871509),(289,11364225790821297176597),(291,71333744642745472147267741),(292,1139539913710674089),(294,1153027620029702304),(300,13134568225872583958569),(307,141574580498289974944207563719621528985606),(308,8782533445845597685855752194072582),(309,3210116305033915269145),(310,995382389537726610),(312,6899870508621260488837),(317,1144033615250096281),(320,572013784303247401),(327,579421832369809290518511001762),(328,9335097459570382151733),(329,108862993801285),(330,13135468946347813937197),(334,16040419431),(335,34896853230242715349830735872704910629640182341638),(336,1441187618846335017),(338,8458705676934413308094302736588806),(339,10846928735012546469922),(341,2535494339052261670414373613707270),(343,100067035111527),(345,9408884436961980653670),(346,100616656707686),(347,9335183030712350212309),(348,15638241382),(349,9261296970277639069883),(350,1908838),(352,15637749862),(353,128108473950310),(354,1139516821147672745),(357,15235047526),(358,14430036070),(359,125908376911974),(360,484611276759048336351303370976077159931940),(361,129757741351014),(364,123158657810518),(369,15369699430),(370,70124818805112594830000230),(371,628940037776913478527738871934),(373,17181253734),(374,1761382),(375,1062977070777794662),(376,14564253799),(378,9445881521096176820326),(383,8449369985366539518054),(384,128655344099495),(393,130857051668582),(395,94019519832167),(404,117109331009638),(405,8781668110260619231334),(406,75566313294082264026914918),(408,8560113507351143981158),(410,8449617684992627679334),(412,96768366002340),(414,963870936511217766),(415,2097254),(417,574473094970082793244553552008),(420,9224227823600595697767),(422,824255500174786662),(423,125908847075437),(424,8449581680388622942310),(426,855784546461098086),(427,106115691372688),(429,37782916756040582982565917),(430,7121285482900595490973),(431,90673421170501635002310673),(437,116009349562500),(438,108312768168068),(441,1153027620230996125),(444,106114751766686),(445,1153027619761266848),(455,1125997774250328196),(456,1058471818124632210),(466,106114550341789),(467,15237978994261219033189),(468,1148524020133896349),(480,869299193499730077),(481,1153061705292841117),(482,106114751733918),(485,9224331403093154742421),(488,8117540287063797440674),(490,8117540287063797285021),(492,95668317429913),(495,11364203239290203185188),(499,881481013425462378854126886957),(503,71946047463235388637012618972120719366),(504,14295220348),(506,104466155389082),(527,4686022464116690903081),(528,519972560624343499848986184133241045385222),(529,34897455101275552323140190044093742336648392548358),(550,125908376461405),(551,4686035995256739479588),(566,9445881489759692783776),(580,1459212463857246212),(581,1459221259950268420),(588,1053968221517553861),(592,1026937276964839556),(595,21878325319),(600,9408663734191557648528),(619,17248010304),(628,13578316908205145718800),(636,70126110225840184721973384),(651,119997251088368065889640454),(652,125908847075476),(657,184723389906960),(659,8117310574342186303621),(661,130307161989264),(662,3984960646211776692265),(665,815246651652546713),(706,208915598516253),(731,1008923425392271509),(750,262471399174598936929398964252),(776,7969754636150751002769),(777,1576329145188302878),(806,250093812170447533423001124868),(863,1387164214527172649),(907,90673421260580225223573545),(912,175926222970927),(919,208915733127269),(928,1153060607123234942),(948,13208364209366676987945),(963,119686534126683053747281926),(984,13134568225872584024105),(999,103367511432038939215175702),(1016,1876181),(1017,14351864145614343290884),(1022,14794766178158820032578),(1023,14610172612439680614406),(1025,15089787958356128956422),(1026,93394131737694472273362980),(1027,3481897),(1029,3547417),(1030,15237402452140222726169),(1038,125908847091925),(1039,119997251088368065889599494),(1041,8707732492637753811089),(1049,102816485318825),(1053,208915598884965),(1055,1067482317055287474),(1062,193132549993065123368197554182),(1063,140754468700347),(1064,3350817),(1065,15532708014095745040434),(1068,1053962173800874068),(1070,1338772745269375909803418336673796),(1077,3547433),(1083,3481901),(1084,3547437),(1090,3547445),(1093,1387155418165714969),(1097,3383611),(1098,3416379),(1100,3547451),(1104,3350847),(1110,3547457),(1115,3252551),(1117,14352044320389790793794),(1119,15369314457),(1121,3481969),(1122,15053020595190753755202),(1129,3449173),(1131,3514709),(1133,3383639),(1146,2576175538225296778784306335186950),(1147,1144003375592931454),(1148,1153060607592185900),(1150,3416421),(1151,3449189),(1152,1148518522240098457),(1155,1616852746614145072),(1157,99517413400709),(1161,1144053408405110812),(1166,963859390498111574),(1170,864780198695960640),(1172,729666712316706840),(1176,128107467563177),(1178,3416445),(1185,12617996332616766644249),(1191,1387155418031472665),(1193,257522056795314166893839196185),(1197,17248010364),(1212,49183545415209925350475182844405882886),(1232,23575750731575332442406921),(1233,9445872497404179644460),(1250,1396149973036736534),(1268,13134568224772870971428),(1321,7084373982552615551020),(1322,9482495749232052674710),(1326,1523770),(1342,175926222757905),(1347,1148524020402372762),(1353,140200283398314),(1357,14647012061241271173124),(1366,959366238043398301),(1367,196271215165541),(1393,175926223028269),(1394,1031445275444158674),(1395,75565907348601459046580370),(1398,3416373),(1400,208915598770235),(1401,3449141),(1405,169328482099220),(1406,3481957),(1407,2924853),(1413,3383607),(1416,3383655),(1417,17181614233),(1418,3136225745947647483926),(1420,71335257271255916770336908),(1421,169328750534676),(1423,37783433354950488090910740),(1424,1387164214258737193),(1425,841869352860943665953132683284),(1427,1387164214124494893),(1428,1387137825644060713),(1432,15237560108916392214578),(1433,824256599149428880),(1444,17614096554156082120614530692296097798),(1445,1441187617638162457),(1451,3383679),(1459,959367336212717704),(1474,279253417023684628),(1475,100617462063273),(1476,8707655931444424056965),(1481,309516445619203623138613297164),(1482,7859114700806403817619),(1486,139103792013465),(1489,92919873962120),(1490,855784545655709849),(1492,1876184),(1493,12147957907),(1495,14020088513050138288157),(1496,1876121),(1497,12544177830023884120084),(1498,1900697),(1500,1769641),(1503,84122707067016),(1512,15237582619218283315238),(1515,8043699254927503499411),(1516,53199119402195294268555396),(1518,24482445096286304323436550),(1520,1044961022799683748),(1521,16980443329),(1522,1900757),(1523,1745065),(1525,208915598639163),(1529,11806208973589176516640),(1532,1148518522240098454),(1540,4462664967283386772967006430208036),(1541,16980312257),(1545,8707705475438841536675),(1550,106115422937238),(1552,10920927384338698674214),(1555,17181253785),(1557,140200283398294),(1559,102816485187737),(1562,9371810715761507786807),(1566,12282405012),(1569,11585104753182225391642),(1575,1396185707433091094),(1577,37782326356633139330547744),(1578,7895936133009253769302),(1579,88521223381056),(1580,1387137825308483604),(1582,824256599484997779),(1586,7971868418978875625020946746196004),(1587,1582191373794443236556237485244420),(1590,208915733127276),(1592,13134644787066249322537),(1593,169328750534692),(1598,1441221704109449264),(1600,8560320698775009304709),(1605,208915733127260),(1606,2555776747748960717202868393869318),(1609,1387155418031357977),(1611,89464311135655545251635236),(1612,57430876315712655801376914),(1617,4612172442925231693872),(1623,968374537145335961),(1631,8707786537483153735837),(1632,89464347790447414392070149),(1633,104465886945443),(1641,141302278135934),(1643,129757741858980),(1648,16980385945),(1649,2097305),(1651,2097367),(1652,16980598910),(1659,107900466539568310081847304),(1660,14610298737421724516418),(1664,139105067114701),(1667,139654956523646),(1669,2097377),(1670,8707786535833684967581),(1672,11843273600171703156777),(1673,3800484171886946000916),(1674,1769577),(1677,125908847075538),(1679,119997251088368065889673222),(1681,11437373172956055093273),(1682,119686534126683053747314694),(1685,10921224649951651635208),(1688,309521886043754414385807376404),(1690,11363649243207575085076),(1692,169328482099236),(1696,108864805871769),(1698,37782916828106975730884644),(1701,11437512780696078565398),(1703,32644797613767974040444964),(1704,10920927384338698674184),(1708,26296534932601183614009369),(1709,27808540860944495759736852),(1711,139652339515511),(1715,114362364010649),(1722,4612235504314728464413),(1723,1135036313747824852),(1727,9335106465120168443968),(1733,12544200349122673451028),(1735,257507548283359593711190442004),(1738,11437445230550093045801),(1739,9298226489421435977940),(1740,762647837003685480734055014420),(1742,1441187617906696224),(1745,8707894623874210668684),(1747,1058450378587521197),(1748,1058450378587562157),(1749,972870438983245972),(1752,1153027619291373721),(1753,1022603762377029074486142230629),(1755,1126004372998037667),(1758,14056968457410037825562),(1759,792728653179756587),(1761,779215655408902277),(1762,1148548761762881719),(1768,12148121763),(1769,104466155495574),(1771,869299193298362528),(1772,1126025815018324131),(1776,2535571098588731946571302363709446),(1781,7084009138749754892311),(1787,8377269068686498764120328312864793),(1790,6899798442230055862412),(1791,7896030721796641939608),(1793,1053962173263904832),(1798,17181442112),(1800,141304223744064),(1808,17181745367),(1813,2097381),(1815,129757741859029),(1816,12282405028),(1817,1876183),(1818,1720444883556614203),(1826,7896030720147173081237),(1831,128657894621388),(1833,1720444884832018526),(1835,1387155418434150425),(1844,1720444884563222575),(1847,193137990638882247014594248710),(1848,76776124651994072762384510),(1851,1139548160047939757),(1852,1441187618846269481),(1854,9372085528807870210174),(1870,1139548708125802560),(1881,886463599936530901493638414374),(1887,140754468831419),(1895,1441187617638129681),(1896,67703757013528611200942096),(1902,8634085144975337824411),(1906,1711436583582261277),(1912,572013781484757033),(1916,17114661057),(1925,2150158270771006118226433197432850),(1931,4612100396326310027289),(1932,4612235516959112183844),(1933,4612235513110821486633),(1938,123315045840711636725891138),(1957,1008895387510186133),(1959,17114833112),(1960,2097365),(1963,17114833128),(1966,4612140911130032021512),(1970,32644797613773472068378665),(1976,6752301060730723270792),(1979,13577299091390623776813),(1980,107603769666379853054386229),(1982,2097321),(1985,990910679573217413),(1988,9224214310602019152016),(1999,1761449),(2003,9482702919763586662558),(2008,1603340847884836900),(2009,1031421083302305958),(2013,25502392427),(2015,1657381293090267177),(2020,1062977070777917636),(2021,419240837358325359305714266051415610802180),(2024,140202028310681),(2028,208915598630941),(2029,15369699497),(2031,124825944703176459411832854),(2052,4686036000204541804589),(2054,7969817686545936883848),(2056,139648245415976),(2059,108203546859985970909691942),(2071,96768365985945),(2077,1715941283929563174),(2080,4686036001307275001894),(2082,1612358492500041766),(2086,1387155418165714973),(2087,1062977070777000005),(2089,572025879065829412),(2096,17047036030),(2106,55314923860285404409012272),(2111,1148518522240229545),(2125,102816619552937),(2126,1153060609606901989),(2127,106115422937254),(2132,1144042962843959422),(2134,1153060609606901933),(2136,941344691298836612),(2138,815249400431583365),(2142,6899870508621260685452),(2152,119988322805682997972582406),(2156,986392784549593245),(2157,6899875013320668119180),(2160,99516809420947),(2167,9371761230047717007486),(2170,102762089264516544363667481),(2171,1144040213930033192),(2172,12550840468),(2173,1878069770264682516),(2174,141299459014710),(2175,119997251088368065553940484),(2177,208915598860396),(2179,140754468946125),(2192,139654017663153),(2197,123156577132593),(2208,972895181216448648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2208248 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253c07381f31575 0x31b449f8885075a 0x27bc0578a710172 0x1bbc1c2824b04ae) (w 0x29c2069c9ad003a 0x39ba05cc0af0172 0x250c13581d90156 0x161c5628abb06b6)) (q (w 0x135c3b78e21010e 0x26b400e8aa512fe 0xc2c199805b0d6a 0x2e44f78361060e) (w 0x21dc454893918da 0x21ec4408af311b6 0x2a244bf80d30756 0x743778385154a))) (q (q (w 0x1bbc066405b935a 0x3be45384087803a 0x21c4f780410582 0x24e47d88c6d15aa) (w 0x2c9c4408af315fa 0x26b402d8acf04ca 0x7450686ef0196 0x356a020c089070a)) (q (w 0x1fca02dc0ff0bb2 0x2c8c45888530716 0x92c13182530916 0x221446983df1766) (w 0x34c449f89390baa 0x1dc426b877d18da 0x2b1407d80010a5e 0x19842cf85951576)))) (q (q (q (w 0x26b40188a8912fe 0x161c00e8a0d0dde 0xf9c57f83de810f 0x99400e859f1576) (w 0x28340438089959e 0x21c35a8088810f 0x1a7c0da4087941a 0x226132801d0dde)) (q (w 0x427c804838714b5 0xad40578a7109ae 0x6d435386a113de 0x1ddc132801d0dde) (w 0x2b3a044ca430112 0x21c4d680891752 0x6d2020c041141a 0x1bbc02085ab1a2a))) (q (q (w 0x21e5068265003a 0x21c044cbb1159d 0x1b417240418082 0x86c30840878582) (w 0x12240b785228157 0x6451440b989ca 0xc92020c0410197 0x1592066c2fd0df6)) (q (w 0x1d6432b807b0b6e 0x124c35c867b0132 0x16a069c04104fe 0x317202dcac50a5e) (w 0xc0419040df873e 0x10e057804281d7 0x89c06781c702a9 0x30aa057c7831946))))) (q (q (q (q (w 0x36f45f540cf8282 0x70c0dd85cd0302 0x77a07cc3870f06 0x24cc585889316ae) (w 0xc45f5808b089e 0x31ca08bc3870f06 0xd1c579831f0496 0xf8c05286db112e)) (q (w 0x6f40c081e5044e 0x2b5452181170b9a 0x3e403f81b306ae 0x1041818a8912fe) (w 0xe1c00e87830802 0xf846df8af081f3 0x21ec57988931272 0x39c7a58b1b04de))) (q (q (w 0x296c3c1838701f2 0x36c45148401015a 0x7462b853301a2 0x10c538819f06ea) (w 0xd5c52140d18082 0x17740e7807f162a 0xba436085b10646 0x2a2420083e107c6)) (q (w 0x1e0c020819f154a 0x13cc36d8387003a 0x10c6eb8a70822f 0x16c4785412f8082) (w 0x8bc06486e103a2 0xba400b8acf07c2 0xc9c191826f04fe 0x2e2408b812f036e)))) (q (q (q (w 0x24e457886db09e6 0x39c58d808b15e6 0x67c1ba8aa51512 0x26b4020804314e2) (w 0xe1c00e878301a2 0x45e373801c8193 0xc7c1a286b905c1 0x45c567412f84fe)) (q (w 0xdd436d83a5025e 0x119c020804314e2 0x1040218a7106ea 0x45c0698ace825f) (w 0x41141a641179576 0x39a414f82a71486 0xc0c544897f09ae 0x10c5388375058e))) (q (q (w 0x92c1c380310082 0x954001886104aa 0x2aec07b80d3159e 0x253c0748b1b18e6) (w 0x2c2c5888b57110a 0x4bc5788933127e 0x3444d68a8912fe 0x3e2001c387003a)) (q (w 0xdd4064800308c6 0xe020804314e2 0x24cc4a7811715e1 0xc44b889315e6) (w 0x3444d6801d070e 0xd2c19c40038196 0xc1ba846f074a 0x3260218a710082)))))) (q (q (q (q (q (w 0x24e41e1872f15a9 0x9fc6398acf15e6 0x6451480c90496 0x1040018375003a) (w 0xc1b9804314e2 0x5a001c04314e2 0x4cc0c881b104e2 0x32602080c7074a)) (q (w 0x32423780ad08cd 0xdd40cf800314b6 0xe020804314e2 0x3f643d481d711e9) (w 0x2d5c49c87cb0f92 0x2bec5c2887b15e6 0x2aa064c77d0062 0x39c07989ad0b46))) (q (q (w 0x29c0838abb0192 0x10a4061877d1486 0x11bc23384d70802 0xdd400e8a8912fe) (w 0x29c40208003139e 0x17242b240ab8086 0xd4003819904da 0x39c12590bd17b2)) (q (w 0x413457d83ab1576 0xe1400189cf06ea 0x10417b804314e2 0x1b6c13f831e81a3) (w 0x24e441d8c6d159e 0x1df41fa80d115e6 0x86c23184d705ee 0xdd40f1820b02e6)))) (q (q (q (w 0x740218a710082 0x3ecc157833481a3 0xfd43978c6d159e 0x88423481db09ae) (w 0xc1ba801d0186 0x34e0218a710082 0x3eec064877d0841 0x25fc26b8fd90b0a)) (q (w 0x24e443d8b571512 0x32600e8afb15e6 0x11a42008d23009d 0x24e406980a70192) (w 0x2bec43d8af31616 0xe1406889ad01e6 0x29c402083751486 0x2ac00189cf0086))) (q (q (w 0x2b3c36d8da2809f 0x10400e872f18da 0x2b3c2c38fda8193 0x2c44405904502ce) (w 0x4c40648933127e 0x427c26b8a550536 0x11a41cd835503e2 0x29c402083750852)) (q (w 0x2ec4d680f30086 0x29c400189cf0436 0x7746e940c98086 0x344095822081a3) (w 0x13c214839b0192 0x10c53880030156 0x8c49f404f8196 0xe1c01887831266))))) (q (q (q (q (w 0x2c6c0d283e28047 0x38d44a588851132 0x3aa055c3870f06 0x1adc7d980350132) (w 0x106c76880a701ca 0x9fc05f80ab083a 0x3eec39786db159e 0x2fac5788fd90b0a)) (q (w 0x1040218a7106ea 0xc4e7804f14b6 0x41141944035803a 0x5c4567825510ba) (w 0x3f4076824b135a 0x106c58d8c7301e6 0x8c58888850832 0x2aec01a8933127e))) (q (q (w 0x6451483871aea 0xb1c1818a8912fe 0x13c52d87830082 0x2b5400189cf003a) (w 0x161c2ca805a8047 0x1aec5f387771576 0x135c00189cf003a 0xe1c01180430f86)) (q (w 0x13c52d80191452 0xddc1b780a48007 0x866a280208047 0x1040dd813f1db9) (w 0x5c0618156806b 0x104063808300fe 0x290c05081588087 0x231442884d70752)))) (q (q (q (w 0x173c57989391f76 0x3c5c72b8a710baa 0x1045528a890002 0x27bc78d8acf0f86) (w 0x1e0c6ba89cf0006 0x2aec00c8a29070e 0x3c6c044404f803a 0x26b402dc00313de)) (q (w 0x28a41c38783009e 0x79a027c01d0032 0x3ec2978bb3209e 0x24e457886db0122) (w 0x220c57986b511ae 0x3c6c72b8acf10f6 0x1e0c00189ef070e 0x2aec0278ad5003a))) (q (q (w 0xe1c02d404f8196 0x743c180191452 0x11a2027c04f135a 0x81c1d283790856) (w 0x245c274405b849a 0x200c63388cd025a 0x7ba03fc7190d4a 0x4b45e881310c12)) (q (w 0x1fc02a82d710c6 0x20c05a804280ff 0x2460208327197e 0x64c00b8d970a4d) (w 0xc5418d83f50322 0x296c063801d0f46 0x10a04cc041009e 0x2b2021c041010a))))))) (q (q (q (q (q (q (w 0x21ea042c04108c2 0x290c69a813d1fbe 0xbc416c8071183a 0x12f42c385950946) (w 0x296c00189ef0eea 0xc40048a71009e 0x28a455d89ad01f6 0xe9c47d40718032)) (q (w 0xaf43b68c712282 0xfdc016875500e2 0x315c17b8017063a 0x119c1e08191159e) (w 0x7f4381850109fa 0x43646cb8e4f0146 0x27bc3d180431b4e 0x28a400e877d0006))) (q (q (w 0x16c04280c70032 0x24538819f0082 0x10e0278a5b1576 0x1a9c13382bd00e1) (w 0xa2c016803b159e 0x26b4295831d0496 0xf0462b821505ee 0x27bc552897f08ce)) (q (w 0x21400c8a290006 0x24538819f00b6 0x2d404183a31576 0x10c1cd8a430082) (w 0xd72016c04f14b6 0x296c020802d0622 0x2aec0048a71009e 0x1f43529016805b)))) (q (q (q (w 0x92c12f8483159e 0x234c14d83b30aa2 0x24e4484909f110a 0x10e87d8a43127e) (w 0x41c5d7874d0e9e 0x273c2ec8d7501fe 0xc4f786db005a 0x743be804f14b6)) (q (w 0xc455d800914e2 0x322a016c0191452 0x41c3a6874f0086 0x27bc2ec8d7501fe) (w 0x1df40278a5b0006 0x2aec0048a71003a 0x10e00c8a290062 0x363c12e824f00fd))) (q (q (w 0x290c1c2841f0546 0x25fc3528317213e 0xc4f78aa51512 0x64514801d0efa) (w 0x39c0e28353010a 0x63c0dd8f4b135a 0x11941ae830f06f2 0x2aec0048a7100b6)) (q (w 0x1040278a5b018e 0xb42038c043139e 0x24fc49c886b11fe 0x1a9c12f82bd0f4e) (w 0x1c41698acf0dce 0x28c2e68d772242 0x27bc3d1809106a6 0x743be87c30006))))) (q (q (q (q (w 0x273c01680191452 0x2453880430082 0x1c60278a5b1576 0x119a03ec30d06b9) (w 0x214038807d048e 0xb402189cf00b6 0x2aec020800914e2 0xd2016c04f14b6)) (q (w 0x91c0e1803300d2 0x10401b807d0106 0x99c3f382f48067 0x315c1d28a43135a) (w 0xcc18a80991526 0xa2c5148acf0d4e 0x2a944bf824b050e 0x114455d800313de))) (q (q (w 0x10bc6db8211002e 0xb456a879b0082 0x436a019c04f14b6 0xd610383a506f2) (w 0xf02021c35d0639 0xcc02182f70622 0x36dc10880170106 0xb456a879b085e)) (q (w 0x16e0278a5b0082 0x38443d8df71589 0x1b9c12f8d4f1a6a 0x19f44d68acf09ae) (w 0xe0c0738f4b0072 0x2a1c0dd8a290eb6 0xd4c521818f0126 0x208c0488f89014a)))) (q (q (q (w 0xd402182f700b6 0x84400b80830066 0x7455d800313de 0x1042178db708a2) (w 0x296c0168ad50f36 0x9340204033809e 0x2b543f3804f14b6 0x35c3ed4035805a)) (q (w 0x10bc3cd803508ca 0x10417b802d15aa 0x78201ac04f14b6 0x125c383405b8f36) (w 0x1e8c01e83270a02 0x1040278a5b05fa 0x201201ec01d006a 0x324c56786e70d4e))) (q (q (w 0x2ec01e824b0516 0x4a402d8221017a 0x27bc2368173135a 0xb456a842f0006) (w 0x10417b8abb0bb2 0x28a401a804f14b6 0x1f9c00e8033139e 0xd600c802d15aa)) (q (w 0xd41fa80590401 0x2b54217879b000e 0xcc0278a5b005a 0x11a40168cd28067) (w 0x2d4543819506f2 0x10bc6db8033002e 0x296c0168ad50f36 0x222019c041009e)))))) (q (q (q (q (q (w 0x27bc43580359842 0x6451480032256 0x44d683d30536 0x10fc55d803314e2) (w 0x2b540278a5b0736 0x3efc253403d805a 0x184c04685710a46 0x16e29781cb084e)) (q (w 0xc4f781d30111 0x645148001135a 0x2aec0198a71003a 0x434408090fe80d3) (w 0x229c57680ef103e 0x231c034805b08be 0x22ec45b88a111de 0x3eec67c88c50ffa))) (q (q (w 0x248449f818d032e 0x2b14098803d11ca 0x25fc52181ab1856 0x296c4f78aa51512) (w 0x44ac0168ad5009e 0x2aec00089ad0006 0x7400c8a290062 0x2d2201ec03314e2)) (q (w 0x34e40c681971f76 0x16e576893501de 0x393c17b8d971a19 0x70c06680a5024a) (w 0x2b3c041828b1bfa 0x8446a880a7002e 0x10340f889a1109a 0x60c22f87210802)))) (q (q (q (w 0x3d2c02d88a710ca 0xf415589cf018e 0x44ac4d680191452 0x2b540198a710002) (w 0x2aec0278a5b005a 0x1e8c5528a8912fe 0xc4f78041003a 0x1eac3768f24805b)) (q (w 0x145c57989390f5e 0xce76787871006 0x3d74567828b0199 0x1ec35e80331342) (w 0x5c10180830b9a 0x7c456a80c70422 0x31f452d8401081a 0xa840c1845f0e42))) (q (q (w 0x273c895802d0082 0xc4f7801d0556 0x5e5528a8912fe 0x39c12581f3159d) (w 0x2bb457d8d391642 0xb44f78017114e 0xa9200bc0cb0006 0x162c04b4033926a)) (q (w 0xb4020809f0b46 0xd201ec43f0f36 0x72c4d68c8d066e 0x60c22f8b4b0232) (w 0x273c01988a710ca 0xbc5148ad5007a 0x2a244bf83dd0032 0x44ac4f7801d154a))))) (q (q (q (q (w 0x6600b8a430006 0x6a41f7893f03a9 0xce01988a71cf2 0x2a244bf89cf0196) (w 0x296c00189ef154a 0xb201ac01d0032 0x8fc639403d8166 0x11343d4404f9636)) (q (w 0x1a6016805b8f56 0x1e0c1c38f1b159e 0x296c01a803d1452 0x27bc00b8a430032) (w 0x13a038c01d0006 0x2b3c038893f110a 0xf451483871e36 0x6452d8783006a))) (q (q (w 0x27bc00e80171486 0xb200bc02d0006 0xe1c78d8acf03e6 0x92c58d80e70f06) (w 0xc4f7801d18e6 0x2bcc49c805a8033 0xe1c78d8acf0032 0xb400189ef0f06)) (q (w 0x168c5d44019803a 0x427c5214035805a 0xc4f7829b0546 0x13e12f9052807b) (w 0x3f4456a8035159e 0xb400189ef003a 0xaa01ac01714e2 0xae01680030946)))) (q (q (q (w 0x1a2c484893500d1 0x1c640278acf0056 0x1a9400e80310efa 0x296c01e800313de) (w 0xd400b8a710032 0xa2c04180428057 0x1d41fa8acf00b2 0xe0c05a83a3053a)) (q (w 0x10bc0b187d90402 0xac56a84d70f36 0x10400c8a5b003a 0x27bc352801714e2) (w 0x1c4421140178006 0xae15c8be48033 0x6d200bc017005a 0xb637386a704be))) (q (q (w 0x740168017159d 0xe065800313de 0x278200bc41902b5 0xb4570401d9772) (w 0x1ef437e8e70806b 0x5441ea403da20e 0x2e741484041818e 0x29a2021c6bb0b56)) (q (w 0x1f943f78ab5005e 0xa027c0031a16 0x3384001405b8b52 0x1c61608bb480d3) (w 0xa03ac5a50005 0x1f63b8807b8fd6 0x166c001407f857a 0x2263f28002810b)))))))) (q (q (q (q (q (q (q (w 0xa046c2190005 0x1fbc00140918b22 0x25e2f780028127 0xa04cc2170005) (w 0x17c400140a18426 0x29e2f980028147 0xa055c5f50005 0x186400140ad8bda)) (q (w 0x2d631c80028167 0xa05dc6330005 0x178c00140bd8bc2 0x3262f28002817f) (w 0xa065c20d0005 0x87c00140d18412 0x35e10e800281a7 0x42c2001c63f0005))) (q (q (w 0x12e4141828d0236 0x124c1678351097e 0x7e15c8085003e 0x3964cb800113fd) (w 0x4740858dd11251 0x44c07281130002 0x2dc69583d681d3 0x1540b4816d0262)) (q (w 0x249202ac86b1016 0x44c07280e91ba2 0xa3a05bc10b023a 0x167c15b40e9802a) (w 0x1d4c35a86770f6a 0x3ae3c887930932 0x335a077c7ed030d 0xdb411a40f98ea6)))) (q (q (q (w 0x1bfc00980150016 0x1e4c3c8875301f2 0x3e43398be281f3 0x240058015124a) (w 0x4c67480eb10b2 0x263c987910dfe 0x1ffa075c04f1bc1 0x13c67c4101809e)) (q (w 0x42e0278c64820f 0x4ea089c04f0bb9 0x13c7e54117809e 0x476027884c8233) (w 0x1932092c04f1a49 0x13c1184129809e 0x4b602782688257 0x752097c04f029d))) (q (q (w 0x13c0bc4131809e 0x6e027801a8267 0x12a09bc04f02a9 0x13c057404b809e) (w 0xce0278032815f 0x1e4c3c88d0101d1 0x4c029404f81f2 0x1d4c35a8d010cee)) (q (w 0x2407c87930f22 0x3e402782770013 0x13c13c8008809f 0x1adc03e400981f2) (w 0x2f485440098012 0x2f4572404f815a 0x34c06140ad8a6e 0x2c7a05ec24d08d2))))) (q (q (q (q (w 0x34440c140c38f06 0x1dca069c38d0806 0xe4c48040e980ea 0x26604c80a481f3) (w 0x23da09dc0970f71 0x3df2082c111020a 0xe346ac41118126 0x1ae45f0413f8806)) (q (w 0x53e13d8772828b 0x6d20a8c0311a95 0x14e447b415584ca 0x214556820307aa) (w 0x242c6e888f682af 0x28c0ab41599756 0x26d406c81fb13ae 0x1eea0abc1f102b2))) (q (q (w 0x42a201ecce9007a 0x42b4883815b817e 0x5765708ce90f7a 0x28c461e8c971495) (w 0x235c6c590f501ce 0xd84482890310d6 0x2b6c297825b04b2 0x1ad415e8587159a)) (q (w 0x2b0c5f1877319ce 0x17340ae8a151ea2 0xfc3dd87bd0db6 0x42a20aecae119d2) (w 0x2f20afc5fb0bd2 0x1db403e40bd8126 0x55637a815480fb 0xdaa0b0c05b1b55)))) (q (q (q (w 0x32c05241638a72 0x1b416f40cb81ae 0x40341e2414b8296 0xac40b9806d205e) (w 0x52e61385ab0296 0x2ec42d5809d09f1 0x1b400286bb17ce 0x344a002c14b010e)) (q (w 0x2b1c50580ff070e 0x21e5138a59139a 0xc020a5cf791461 0x5963ef8dc50f2e) (w 0x5920b4c39d0961 0xdbc7b84165853a 0x19c0b4891c82db 0xbc566416980c2))) (q (q (w 0x83a0b7c00514de 0x3146b3417198aa 0xdfa062c025056a 0xacc0b5833104fa) (w 0x12c43ad8005056a 0xe7c1ce891d004a 0x960b780c50962 0x5ba062c0890ee5)) (q (w 0x24c46a0416b82e2 0x10c5134025804a 0x199a0b8cb870087 0x19243738783155e) (w 0x5c456541738d42 0x2ec45638a5902e6 0x5c615a80250906 0xfdc1fc805902c9)))))) (q (q (q (q (q (w 0x5c43cd843f0736 0x282c0b782b5033e 0x5fc25a805c80b3 0x1644e683d90052) (w 0x5a4012803902da 0x2e92014ca0b02de 0xb7c6e180230372 0x5a4029836d0052)) (q (w 0x8e505802502de 0x1e0038b670941 0x135428080811631 0x41fc0338377000e) (w 0x8c1cf80cf0962 0x945d8816f1416 0xa616d8bb48047 0x21a02cc1091729))) (q (q (w 0xa402c8ab921c2 0x19c00384d30336 0x33c0b584b117f2 0x2ec40b7839f0282) (w 0xad40118303004a 0x2b2c85a8042800f 0xa62418ac702e6 0xe456590f90085)) (q (w 0x10e012800706da 0x6c88188b71d65 0x24e40148a590086 0x199c47d88ff1622) (w 0x125455c86a10dd6 0xa6c0118483150a 0x2ec456382b50c92 0x6e012800706da)))) (q (q (q (w 0xe400d83cf177d 0x5bc003816906da 0x14c5d14007804a 0x5bc00380df02d2) (w 0x3e9c6134007804a 0x330c00282cb0656 0xab40b780a903d2 0x3d5a002c007073a)) (q (w 0x5cc5658f4f096a 0x29640028483158e 0x1c1ce82ad0152 0x3e7c0b78bb1004a) (w 0x11c12d8cf6800b 0x56450a40078d46 0x1441b480070037 0x27dc2d5822d02fa))) (q (q (w 0x50c59980078536 0x2b6c1c981e9012a 0x8e07c802f1762 0x29742ec8c2f13ad) (w 0x24e44ad8af10f5e 0x285402386eb11fe 0x2b6c1168e3104ea 0x962d587731762)) (q (w 0xec0bf80b52281 0x23dc8778063040a 0x16ac3b98393004a 0x444fb82251586) (w 0x35c0524011845a 0x124657834b000e 0x2b6c1c98011028e 0x1aa003c0231762))))) (q (q (q (q (w 0x462198357078a 0x27fa011d03b0e5d 0x2240498a15005e 0x946718996804b) (w 0x285404280c4804b 0x27fc072802f1412 0x1dca012c02502a6 0x9403a80298126)) (q (w 0xe615c82ee804b 0x512021c2a302a1 0x3eec08340478cae 0x1262c28fd91a3e) (w 0x4202cc39d1bb1 0x24ca008c2b50582 0x4aa02ec83b1b66 0x4b453e8721081a))) (q (q (w 0x2b2031c885115a 0x1e4484e4067810a 0x206140801c80d7 0x26200bc789002d) (w 0x52c56d408781a2 0x1e8c3f6815c812b 0x2967a88ac28133 0x3afa054c9070ed1)) (q (w 0xdec01240ad8db6 0x1960328354816b 0x2a2062c177133d 0x1d43ba40a98d4e) (w 0x3c62068c69f019f 0x2ec456d40d78dde 0x2b6c0178a7281bf 0x1cec197873281cb)))) (q (q (q (w 0x42604b87be81f3 0x14e40b182ff008d 0x4ae73b8024808f 0x192006c00d0049) (w 0xd847bb40118022 0x12649a804880cb 0x102096c1ed0049 0x100c61a40418146)) (q (w 0x10602080248283 0xa20a1c31d0049 0x20cc012414580b6 0x52e6098024828f) (w 0x920a8c2870049 0xdd4012415984ea 0x5a617c802482cb 0x92041c0830049))) (q (q (w 0x36a4012416b8df6 0x5be5eb802482db 0x920b8c3910049 0x2ab4012417985ce) (w 0x31e063802482fb 0x920c0c2230049 0x80c0124045808a 0x27e04f8024830b)) (q (w 0x92066c0cd0049 0x2f4012403d807a 0x960ab8024817b 0x38ba04ac3030129) (w 0xb2401141578ea6 0x2972011d07520a6 0x17341e88ef10296 0xa8c054904106a6))))))) (q (q (q (q (q (q (w 0x3943738023146a 0xbc3aa875702ae 0x14142af40238e32 0x19c38340a98a02) (w 0x8c36680a91c06 0xbc3aa8bb913c2 0x21407880850126 0x8e049802f14da)) (q (w 0x124c2af800d009d 0x229c49a883b15b6 0x2b0c4fb8b4b010a 0x275c83084d7136a) (w 0x363bd87550046 0x28c09080850ac1 0x2a606c8a6c8047 0x14e42b380530779))) (q (q (w 0x28c090817d0eba 0x28d2011c0850046 0x1d743ac8a79002e 0x2b3409f90fc80a7) (w 0x14c0178025136a 0x24c3c187a9127e 0x2b9a029cd5f02b2 0x2d2c4fb414b82d2)) (q (w 0x135c4da89d71bfe 0xa6c58888ad208a 0x3914499893f067a 0x1b9c3ae80530f52) (w 0x3940a58a5d0f06 0xf2c2ad8159025a 0x14dc3ae80230126 0xeea029c5350a72)))) (q (q (q (w 0xeea096c75d02b2 0x14c096816302a2 0xae406740538eba 0x229c49a883b01ca) (w 0x1e0c1b480d317e6 0x2b8483089f721fa 0x24c03d802f004a 0xe641dc40d3987a)) (q (w 0x5440ac8093124a 0x37aa069c0d3077e 0x313c69183c71c6a 0x3144998b0b16ae) (w 0x5041c68a790eca 0x2dc4e0412d8126 0x38d400f414b9dca 0x39432b80171296))) (q (q (w 0x1cc492883b072e 0x52c054810f0246 0x34c3b28141025a 0x29dc53c877d02ee) (w 0x391200bc07b0126 0x7d412280e500ba 0x14c1c7875f00b2 0x34042810f0246)) (q (w 0x1df4049807b0152 0x4d4176401f8726 0x38cc07240598efa 0x134537809100b2) (w 0x3b94499893911a6 0x28d452989c1003e 0x5dc0628a77002e 0x34c049807b14f2))))) (q (q (q (q (w 0x176462990fc802f 0x2dc06c89d7000e 0xda401280d30a86 0xbc570906113ee) (w 0x7e049801700f6 0x24d432b883b01c9 0x14c1cb88a70ebe 0x344eb88f71696)) (q (w 0x8c0878123136a 0x1e0c00f8ac30236 0xbc570906113ee 0x24c03d80d3002e) (w 0x191c353804a802f 0x14c022875f01ca 0x1e44eb89b5001a 0x941ca8ac30046))) (q (q (w 0x27dc03d8ae11532 0x5c52e8147005e 0x6c06c400d8126 0x36017800d0a86) (w 0x24cc2c08db30599 0x36c53787a70122 0x49c04785d901aa 0x2dc01b86e71382)) (q (w 0x60487c83b701ca 0x29740628177072a 0x150c53c877d002e 0x1ec049800d14ee) (w 0x6c0bd8a6c8037 0x5c52e8395001a 0x16c06c400d8126 0x3a200bcf510ee6)))) (q (q (q (w 0xd040a1400d801a 0x224074401b868e 0x24a2006c00d003f 0x2e009800b00be) (w 0x1e01780071495 0x26d2005c0150015 0x6bc445401382ba 0x28c46cc88f6802b)) (q (w 0x39c08f8121021a 0x5630480148047 0x3c2012c1650179 0xbc4e0403780ea) (w 0x3a4044809313ae 0x4740378100808b 0xfd406e8c988097 0x10a484f8c1d062e))) (q (q (w 0x1afc52e404d8736 0x16603d8f5080a7 0x25e405c84eb1725 0x60c22f8cc1047a) (w 0x229c43289191d9e 0x36402c8ae101c6 0x54c1b0898f0002 0x27dc353800d04b6)) (q (w 0x135c074405da0c2 0x36202ec05d00bf 0x17456d805f0fe2 0x2ec44da405d82a6) (w 0x3d94116406f80ba 0x1c0378adb0dd6 0x1744da814502ee 0x1e83089f7001a)))))) (q (q (q (q (q (w 0x1e8c01ec95b0079 0xd7c02b8d5080bb 0x1fcc43c886b101e 0x3f40798389120a) (w 0x2ca4375829501da 0x263c02e836118b2 0x28c412f86a71532 0x191c1894057800e)) (q (w 0x194334829b0e22 0x1a9c3758175012a 0x1c5188adb04be 0x201c57e88c3007a) (w 0x2b6c3d180571102 0x1e8c6718012807b 0x29e40a780d88027 0xf44ad80070026))) (q (q (w 0x2ec406c40138f46 0x1c51880ef007b 0x1ef4035815a80af 0x4c0048057220e) (w 0x1ef40358e7c80af 0x4c02b895b0012 0x2bb402440138f46 0x10041a482e28093)) (q (w 0xaec02488a70306 0x263c019808514ba 0x28c457082c71532 0x90c0454057800e) (w 0x2fac49f8885070e 0x135a02ec0071462 0xf426b405780ae 0xe418b83d2807b)))) (q (q (q (w 0x10042ab883f07ee 0x19541cd81830ebe 0x13c52e88a70f3a 0x2a644c780330092) (w 0x1c5188ae1058e 0x174570403380ae 0xac0268a5d0b9a 0xf402b803314f2)) (q (w 0x38ac009819f058e 0x176407f80208057 0xac0168ada8067 0x1c518801315c2) (w 0x1c0168a308027 0x4e0098a4a8057 0x28c4570802d01bd 0x4aa01ccd07000e))) (q (q (w 0x38ba01ec0090bfa 0x2b0c0af865502d6 0xd3c578404d8002 0x1004042809f14c6) (w 0x2bcc45489390306 0x2b0c01e8ae1009a 0x1d5468d403d8002 0x4561804d007a)) (q (w 0x8c28c403d808a 0x2b0c022804d007a 0x1ec3a040238002 0x1140118adb006a) (w 0x456180071462 0x402c8ac28047 0x13d40894035936a 0x21dc49c830b0f5e))))) (q (q (q (q (w 0x220457987810efe 0xf637783ab01ae 0x1c5c0fb83330095 0x21e45718d9d1d9e) (w 0x1ea449f88ad110a 0x2b84377803d0e92 0xda40118257006a 0x17c01c89b50002)) (q (w 0x28c454c898f0026 0x1ef2009ca4b000e 0x8e60580b50176 0x33a4011801714f1) (w 0xd6009803e8047 0xe6009811113ed 0xe453c8be701b1 0xe600989f702a6))) (q (q (w 0x1b46a0834302c1 0x32c02d86bb17ce 0x142b4809d2136 0x27dc52588bf00e2) (w 0xa4c0b9403f8026 0x15a404e803f14c6 0x22fc56d8071000a 0x26d400989f71496)) (q (w 0x8a002cae10072 0x8e0028a4b00f6 0x52453c82c514c5 0x28c403d8023002e) (w 0x4c4fb8a4b000e 0x1200bcadb000a 0x254175403980d2 0x220457e807b0046)))) (q (q (q (w 0x4c4fb8007002e 0x13f47e44017800a 0x346c04e84b90016 0x20742498067010a) (w 0x456180970492 0x27dc35c80351c22 0x26d400b80050026 0x3204023400b8072)) (q (w 0xb0c15a80c1065a 0x40088a788047 0x26d400580231586 0x1400b80090072) (w 0x1600989f71496 0x27da004c09915c1 0x97c1328a63004a 0x1b9c2ec80330186))) (q (q (w 0x28c407d809915c2 0x2e0008a79000e 0x362c008ce211599 0x222c26b888311ae) (w 0x2c56d80090bb2 0x1c51880fb000a 0x42004c00114f2 0x28c404d8043027a)) (q (w 0x27dc5858005000e 0x2b3400a80028017 0x842e680e100ea 0x2b6c3738c7104be) (w 0x135c07d89f70016 0x1140008a79011a 0x220457e887b0012 0x140038a311116))))))))) (q (q (q (q (q (q (w 0xe00084d71efa 0x2b8467489130f79 0x2400084d70006 0x26d401590108003) (w 0x256c67140038002 0x37c00089b50006 0x332000c001136a 0x42a40b888f70106)) (q (w 0x5e405580c902de 0x298c56d80c7020a 0x10040a086e70dde 0x4dc5ee84570e76) (w 0x1140508451131e 0x229c3908919136a 0x5bc47b4003800a 0x5fc05580c900c2))) (q (q (w 0x298c063810502f2 0xd94200814113ee 0x1422f845906d2 0x26050845100b6) (w 0xc20681c91389 0x1445388890012 0x1140038a31136a 0x2600080a48007)) (q (w 0x159c043803b0035 0x58c08f8083030a 0x28c063804107aa 0x2bc40689328017) (w 0x2b6c56686e71076 0x263c7c181a70a6a 0x1c5188085070a 0xfc43c180a3033e)))) (q (q (q (w 0x462008c0050806 0x7dc57688a50e42 0x222458580f703fe 0xe1469181c1027e) (w 0x40c62140138806 0x2bb444a8afb0756 0x2b3411580130006 0x2a644c7853502c6)) (q (w 0x1c5188005070a 0xfc43c1800909ae 0x3aa001c0011586 0x310c22b8af10b62) (w 0x4e444988a91272 0x2e144da887b15e6 0x39c08a808b15f6 0x100c00880030ac2))) (q (q (w 0x1454c898f0f06 0x1c51883f1010a 0x28c0cf800909ae 0x43da001c0011586) (w 0x55401e8adb04ae 0xc531800b06ca 0x141c28a99033e 0x456183f1010a)) (q (w 0x2426b80071462 0x4c4206812e8007 0x24e4005c7210b0a 0x49422f40119152) (w 0x3f6c4fb83691a3e 0x2c49f806315b6 0x28c40088af30e42 0x263c54c8005000e))))) (q (q (q (q (w 0x3f6c0138ada8017 0x3f642c289f7020e 0x229c49a80491f76 0x2bec1d580ed0016) (w 0xc022801115e6 0x2141f8800909ae 0x141c28a99131e 0x456180071462)) (q (w 0x1ec589400181a2 0x3a740ce87ba8007 0x164d180a7017e 0x2003c0b30001) (w 0x29b40178009803e 0x4635380648017 0x2009c79b0001 0x1f640004015887e))) (q (q (w 0x63ed8000802f 0x29ca00dc5fd0089 0x1d400682811752 0xdc03a801d00be) (w 0x7e03a8bb8803b 0x1c00a80130001 0x53400c84d68003 0x2003c759067e)) (q (w 0x2c4094400189ae 0x3c3d889e90216 0x220446d88d715fa 0x1a9c018887b1106) (w 0x3e2c480fb04be 0x4040b381cd0f9d 0x246c29180f9022e 0x23fc46d880b00aa)))) (q (q (q (w 0x27a446588fb120a 0xe0c3a683891536 0x3c69a83af146a 0x16244a98487090a) (w 0x1a9c0188a6512d2 0x7450d80fb04be 0xe9a007c01f13c2 0x246c2118719000e)) (q (w 0x23ec47f800116ae 0xe144f48a4d146a 0x25a43a4874d070e 0x286c12f86a70062) (w 0x600f89e1003a 0x220457e87b105d9 0x3c5378001075e 0x7c4f080fb04be))) (q (q (w 0x12000c01d1436 0x3ec482888518b2 0x143d8807e800b 0x150c0008a7701de) (w 0x7450d801f13c2 0x29dc07780e88003 0x286c2a180010dce 0x338c4cf4001803a)) (q (w 0xb453b40018002 0x7450d800101de 0x600f89e10a86 0x1653986b5019d) (w 0x2f9c00540018002 0x5b46bf40078002 0x108c708801511f2 0x14c63983af0e92)))))) (q (q (q (q (w 0x25a43d88905110a 0x251412f80310d42 0x267c07989190022 0x40058a350006) (w 0x3844674813a8007 0x4ca007c0010016 0x2cc4729841d0b66 0xe1c3c48e3510f6)) (q (w 0x29944b48a4d00a6 0x2b2008c0310c92 0x3c008801380f6 0x1ba436e86db128a) (w 0x3e48487690006 0x12ec2468e9d0211 0x354428f80510b3e 0xc36d800f0e72))) (q (q (w 0x2c34287690946 0xc432486a10002 0xe48c88651212 0xe1c29686db0275) (w 0x365451a8015149a 0x384467480170802 0x2c00187110e32 0x3022001c8890002)) (q (w 0x1efc3e0875500fa 0x2c00d825f0db6 0x3844427400f8002 0x6c0a48281149a) (w 0x241444280010016 0x1a84324800f0f62 0x3c03d89a2801f 0x3e000800b0036)))) (q (q (q (w 0x23f4029801313d1 0x1924007800315da 0x1c4f0400384be 0x384470640038006) (w 0x462cf8076801f 0x2c2cf80810019 0x3d4539800f0002 0x2c00880010016)) (q (w 0xc539400d8002 0x286c000800b00ee 0x2c2cf807f001a 0xb44f040018002) (w 0x453b801d1436 0xbc0148005000e 0x750012 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h56 h58 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2208248 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u48 48),Z4003,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1553,Z2376⟩,⟨⟨Z289,Z3568,Z289,Z289⟩,⟨Z904,Z4085,Z904,Z904⟩,(R u101 (R u65 Z1704 65) 101),Z2594⟩,⟨⟨Z460,Z3780,Z460,Z460⟩,(R Z1075 u69 69),(R u101 Z1937 101),Z2797⟩,⟨⟨Z599,(R Z3926 u48 48),Z599,Z599⟩,(R Z1233 u120 120),(R Z2220 u123 123),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z806,Z4023,Z806,Z806⟩,Z1572,Z2427⟩,⟨⟨(R u71 Z331 71),Z3612,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z924,Z4116,Z924,Z924⟩,Z1763,(R u56 Z2648 56)⟩,⟨⟨Z485,Z3832,Z485,Z485⟩,Z1125,(R u56 Z2027 56),Z2843⟩,⟨⟨Z654,Z3946,Z654,Z654⟩,(R u121 Z1279 121),(R u100 Z2264 100),Z3155⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),Z4042,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1594,Z2485⟩,⟨⟨(R u71 Z367 71),Z3666,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z966,Z4138,Z966,Z966⟩,(R u100 Z1869 100),(R u37 Z2710 37)⟩,⟨⟨Z522,Z3880,Z522,Z522⟩,(R u71 Z1163 71),Z2112,(R u57 Z2921 57)⟩,⟨⟨(R Z703 u94 94),Z3965,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1341,(R u101 Z2310 101),(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z181,Z3505,Z181,Z181⟩,⟨Z880,Z4063,Z880,Z880⟩,Z1641,Z2541⟩,⟨⟨(R u65 Z430 65),Z3721,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1018 u92 92),Z4167,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),Z2758⟩,⟨⟨Z564,Z3905,Z564,Z564⟩,(R u56 Z1195 56),(R Z2166 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z740 71),Z3984,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1469 u30 30),Z2356,(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,Z4008,Z788,Z788⟩,Z1557,Z2382⟩,⟨⟨(R Z296 u69 69),Z3574,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z908,(R Z4089 u48 48),Z908,Z908⟩,(R Z1734 u36 36),Z2618⟩,⟨⟨Z470,Z3786,Z470,Z470⟩,(R Z1100 u30 30),(R u101 Z1941 101),(R Z2801 u120 120)⟩,⟨⟨(R Z621 u5 5),Z3930,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1244 57),Z2227,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z810,(R Z4027 u48 48),Z810,Z810⟩,Z1580,Z2462⟩,⟨⟨(R u7 Z335 7),Z3616,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z940,Z4120,Z940,Z940⟩,(R u100 Z1799 100),(R u124 Z2675 124)⟩,⟨⟨Z489,Z3841,Z489,Z489⟩,Z1129,(R u100 Z2055 100),(R Z2855 u120 120)⟩,⟨⟨(R Z673 u30 30),Z3951,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1309 u28 28) u30 30),(R u124 Z2268 124),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3456,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,Z4048,Z859,Z859⟩,Z1600,(R u57 Z2490 57)⟩,⟨⟨Z387,Z3690,Z387,Z387⟩,⟨Z971,Z4142,Z971,Z971⟩,(R u37 Z1882 37),(R u101 Z2729 101)⟩,⟨⟨Z535,Z3884,Z535,Z535⟩,(R u71 Z1171 71),Z2135,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z710 7),Z3970,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1364 u28 28),(R u101 Z2320 101),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3512,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z885,Z4068,Z885,Z885⟩,(R (R Z1654 u92 92) u94 94),(R Z2563 u58 58)⟩,⟨⟨Z443,Z3745,Z443,Z443⟩,Z1023,(R u37 Z1908 37),(R u56 Z2765 56)⟩,⟨⟨(R Z570 u28 28),Z3909,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u56 Z1200 56),Z2170,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z748 71),Z3989,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1484,Z2362,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z796,Z4012,Z796,Z796⟩,Z1562,(R Z2404 u48 48)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3579,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z912,Z4093,Z912,Z912⟩,(R u100 Z1751 100),Z2627⟩,⟨⟨Z477,Z3803,Z477,Z477⟩,Z1106,(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨Z631,Z3938,Z631,Z631⟩,(R u57 Z1251 57),(R u124 Z2255 124),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z819 1),Z4033,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1584,Z2471⟩,⟨⟨(R u7 Z339 7),Z3632,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z948,Z4128,Z948,Z948⟩,(R u100 Z1853 100),(R u124 Z2682 124)⟩,⟨⟨Z493,Z3868,Z493,Z493⟩,(R u7 Z1141 7),(R u57 Z2070 57),(R u56 Z2862 56)⟩,⟨⟨Z680,Z3955,Z680,Z680⟩,(R (R Z1313 u30 30) u58 58),(R u37 Z2285 37),Z3186⟩⟩,⟨⟨⟨Z141,Z3475,Z141,Z141⟩,⟨Z868,Z4052,Z868,Z868⟩,Z1606,Z2511⟩,⟨⟨(R u1 Z405 1),Z3708,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z992 u28 28),(R Z4148 u48 48),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 Z1890 101),(R u101 Z2738 101)⟩,⟨⟨Z545,Z3897,Z545,Z545⟩,Z1177,(R Z2142 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z719 7),Z3974,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1388 u92 92),Z2336,Z3245⟩⟩,⟨⟨⟨Z247,Z3527,Z247,Z247⟩,⟨Z892,(R Z4072 u48 48),Z892,Z892⟩,Z1659,Z2571⟩,⟨⟨Z451,Z3755,Z451,Z451⟩,Z1032,(R u37 Z1912 37),(R u56 Z2769 56)⟩,⟨⟨Z576,Z3918,Z576,Z576⟩,Z1210,Z2196,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z758,Z3993,Z758,Z758⟩,Z1490,Z2368,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z800,Z4018,Z800,Z800⟩,Z1566,Z2414⟩,⟨⟨(R u71 Z322 71),Z3596,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z916,Z4101,Z916,Z916⟩,Z1755,(R Z2644 u123 123)⟩,⟨⟨Z481,Z3827,Z481,Z481⟩,Z1115,(R u101 (R u71 Z1997 71) 101),(R u56 Z2811 56)⟩,⟨⟨(R Z647 u69 69),Z3942,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1271 121),(R u124 Z2259 124),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),Z4037,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1589,Z2481⟩,⟨⟨(R u7 Z343 7),Z3651,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z956,Z4132,Z956,Z956⟩,(R u100 Z1865 100),(R u100 Z2689 100)⟩,⟨⟨Z499,Z3876,Z499,Z499⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z696,Z3961,Z696,Z696⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u37 Z2296 37),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3488,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z876,Z4057,Z876,Z876⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z421 65),Z3715,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z996 u28 28),Z4156,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1896 101),Z2748⟩,⟨⟨Z553,Z3901,Z553,Z553⟩,(R u56 Z1189 56),Z2150,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z725 7),Z3980,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1392 u92 92) u123 123),Z2348,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3534,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z899,Z4078,Z899,Z899⟩,(R u37 (R u1 Z1678 1) 37),(R Z2589 u122 122)⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,Z1054,(R u101 Z1932 101),Z2784⟩,⟨⟨(R Z595 u92 92),Z3922,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1222,Z2205,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z769,Z3999,Z769,Z769⟩,(R Z1496 u94 94),Z2372,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3328,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z782 u48 48),Z4004,(R Z782 u48 48),(R Z782 u48 48)⟩,Z1554,Z2377⟩,⟨⟨Z290,Z3569,Z290,Z290⟩,⟨Z905,Z4086,Z905,Z905⟩,Z1712,Z2599⟩,⟨⟨Z462,Z3782,Z462,Z462⟩,Z1076,(R u101 Z1938 101),Z2798⟩,⟨⟨Z602,Z3927,Z602,Z602⟩,Z1235,(R Z2221 u123 123),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z807,Z4024,Z807,Z807⟩,Z1574,Z2430⟩,⟨⟨(R u71 Z332 71),Z3613,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z926,Z4117,Z926,Z926⟩,Z1765,Z2651⟩,⟨⟨Z486,Z3833,Z486,Z486⟩,(R Z1126 u94 94),(R (R Z2033 u36 36) u48 48),Z2847⟩,⟨⟨Z656,Z3947,Z656,Z656⟩,(R u121 Z1280 121),(R u124 Z2265 124),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3449,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R Z4043 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1595,Z2486⟩,⟨⟨(R u71 Z368 71),Z3668,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z968,Z4139,Z968,Z968⟩,(R u100 Z1870 100),(R u37 Z2716 37)⟩,⟨⟨Z525,Z3881,Z525,Z525⟩,(R u71 Z1165 71),Z2117,(R u57 Z2922 57)⟩,⟨⟨(R Z704 u94 94),Z3966,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1358,(R u101 Z2311 101),Z3211⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3508,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z881,Z4064,Z881,Z881⟩,Z1642,Z2554⟩,⟨⟨(R u65 Z431 65),Z3722,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1020 u92 92),Z1905,Z2760⟩,⟨⟨(R Z567 u28 28),Z3906,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1196,(R Z2167 u122 122),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z742 71),Z3985,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1470 u30 30),Z2358,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z790,Z4009,Z790,Z790⟩,Z1558,Z2394⟩,⟨⟨(R u7 Z304 7),Z3575,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z909,(R Z4090 u48 48),Z909,Z909⟩,(R Z1735 u36 36),Z2619⟩,⟨⟨Z472,Z3787,Z472,Z472⟩,(R Z1102 u30 30),Z1957,(R Z2802 u120 120)⟩,⟨⟨(R Z623 u5 5),Z3935,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u57 Z1245 57),(R u124 Z2252 124),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,Z4028,Z811,Z811⟩,Z1581,Z2464⟩,⟨⟨(R u7 Z336 7),Z3617,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z943,Z4121,Z943,Z943⟩,Z1817,(R u100 Z2676 100)⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,(R u7 Z1135 7),(R Z2061 u120 120),(R Z2856 u120 120)⟩,⟨⟨(R Z675 u30 30),Z3952,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u124 (R u100 Z2269 100) 124),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3458,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,Z4049,Z864,Z864⟩,Z1603,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z389 1),Z3691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z973,Z4145,Z973,Z973⟩,(R u37 Z1885 37),(R u101 Z2732 101)⟩,⟨⟨Z538,Z3886,Z538,Z538⟩,(R u71 Z1172 71),(R Z2138 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z713 7),Z3971,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1365 u28 28),Z2325,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3515,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z887,Z4069,Z887,Z887⟩,(R (R Z1655 u92 92) u94 94),(R Z2565 u58 58)⟩,⟨⟨Z444,Z3746,Z444,Z444⟩,Z1025,(R u37 Z1909 37),(R u56 Z2766 56)⟩,⟨⟨(R Z571 u28 28),Z3910,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u56 Z1201 56),Z2191,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z749 71),Z3990,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1487,Z2365,(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,Z4015,Z797,Z797⟩,Z1563,(R Z2406 u48 48)⟩,⟨⟨(R u71 Z319 71),Z3589,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z913,Z4094,Z913,Z913⟩,(R u100 Z1752 100),Z2630⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,Z1108,(R u37 (R u7 Z1973 7) 37),(R u56 Z2807 56)⟩,⟨⟨Z635,Z3939,Z635,Z635⟩,(R u121 Z1265 121),Z2256,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z827 1),Z4034,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1585,Z2474⟩,⟨⟨(R u7 Z340 7),Z3635,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z950,Z4129,Z950,Z950⟩,(R u100 Z1854 100),(R u100 Z2683 100)⟩,⟨⟨Z494,Z3873,Z494,Z494⟩,(R u7 Z1143 7),(R u57 Z2074 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2287 37),Z3187⟩⟩,⟨⟨⟨Z155,Z3477,Z155,Z155⟩,⟨Z869,Z4054,Z869,Z869⟩,Z1614,(R u121 Z2516 121)⟩,⟨⟨Z410,Z3710,Z410,Z410⟩,⟨Z993,(R Z4151 u48 48),Z993,Z993⟩,(R u101 Z1891 101),(R u101 Z2740 101)⟩,⟨⟨Z546,Z3898,Z546,Z546⟩,Z1182,(R Z2143 u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z720 7),Z3975,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1389 u92 92) u123 123),Z2339,Z3246⟩⟩,⟨⟨⟨Z261,Z3528,Z261,Z261⟩,⟨Z894,Z4073,Z894,Z894⟩,(R u37 (R u1 Z1666 1) 37),Z2580⟩,⟨⟨Z452,Z3756,Z452,Z452⟩,(R Z1046 u5 5),(R u37 Z1913 37),Z2770⟩,⟨⟨Z585,Z3919,Z585,Z585⟩,Z1213,Z2197,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z759,Z3994,Z759,Z759⟩,Z1493,Z2369,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z801,Z4019,Z801,Z801⟩,Z1568,Z2415⟩,⟨⟨(R u71 Z327 71),Z3609,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z917,Z4102,Z917,Z917⟩,Z1756,(R Z2645 u123 123)⟩,⟨⟨Z482,Z3828,Z482,Z482⟩,Z1121,(R u101 (R u71 Z1999 71) 101),(R u56 Z2813 56)⟩,⟨⟨(R Z649 u69 69),Z3943,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u121 Z1274 121),(R u100 Z2260 100),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),Z4039,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1590,Z2482⟩,⟨⟨(R u71 Z362 71),Z3661,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z958,(R Z4133 u48 48),Z958,Z958⟩,(R u100 Z1866 100),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨Z500,Z3877,Z500,Z500⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z699 u94 94),Z3962,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1338 u92 92) u122 122),Z2299,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨Z178,Z3495,Z178,Z178⟩,⟨Z877,(R Z4058 u48 48),Z877,Z877⟩,(R (R Z1630 u30 30) u64 64),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z422 65),Z3716,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1000,Z4157,Z1000,Z1000⟩,(R u101 Z1898 101),Z2753⟩,⟨⟨Z555,Z3902,Z555,Z555⟩,(R u56 Z1191 56),Z2152,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z733 71),Z3981,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1393 u123 123),Z2349,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3563,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z901,Z4082,Z901,Z901⟩,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122)⟩,⟨⟨Z456,Z3775,Z456,Z456⟩,Z1056,(R u101 Z1933 101),Z2786⟩,⟨⟨(R Z596 u92 92),Z3923,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1225,Z2211,Z3105⟩,⟨⟨Z770,Z4000,Z770,Z770⟩,(R Z1497 u94 94),Z2373,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z785,Z4006,Z785,Z785⟩,Z1555,Z2379⟩,⟨⟨Z293,Z3570,Z293,Z293⟩,⟨Z906,Z4087,Z906,Z906⟩,Z1729,Z2615⟩,⟨⟨Z467,Z3783,Z467,Z467⟩,(R Z1097 u30 30),(R u101 Z1939 101),Z2799⟩,⟨⟨Z605,Z3928,Z605,Z605⟩,(R u57 Z1239 57),(R Z2222 u123 123),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3401,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,Z4025,Z808,Z808⟩,Z1577,Z2432⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3614,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z928,(R Z4118 u48 48),Z928,Z928⟩,(R Z1787 u36 36),(R u56 Z2654 56)⟩,⟨⟨Z487,Z3837,Z487,Z487⟩,(R Z1127 u94 94),(R u100 Z2048 100),Z2850⟩,⟨⟨Z659,Z3949,Z659,Z659⟩,Z1288,(R u124 (R u100 Z2266 100) 124),Z3166⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3452,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),Z4044,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1597,Z2487⟩,⟨⟨(R u71 Z370 71),Z3670,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z969,(R Z4140 u48 48),Z969,Z969⟩,(R u37 Z1875 37),(R u37 Z2719 37)⟩,⟨⟨Z526,Z3882,Z526,Z526⟩,(R u71 Z1167 71),Z2124,(R u57 Z2923 57)⟩,⟨⟨Z705,Z3967,Z705,Z705⟩,(R Z1362 u28 28),(R u101 Z2313 101),Z3225⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3509,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z882,Z4065,Z882,Z882⟩,Z1652,Z2560⟩,⟨⟨Z436,Z3724,Z436,Z436⟩,(R Z1021 u92 92),(R u37 Z1906 37),Z2762⟩,⟨⟨Z568,Z3907,Z568,Z568⟩,(R u56 Z1197 56),(R Z2168 u122 122),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z745 71),Z3986,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1472 u30 30),Z2359,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,(R Z4010 u48 48),Z791,Z791⟩,Z1559,Z2398⟩,⟨⟨(R u7 Z305 7),Z3577,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z910,Z4091,Z910,Z910⟩,(R u100 Z1749 100),Z2620⟩,⟨⟨Z473,Z3789,Z473,Z473⟩,Z1103,Z1958,(R Z2803 u120 120)⟩,⟨⟨(R Z625 u5 5),Z3936,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1248 57),Z2253,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),Z4029,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1582,Z2466⟩,⟨⟨(R u7 Z337 7),Z3619,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z945,Z4122,Z945,Z945⟩,(R u100 Z1846 100),Z2677⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,(R u7 Z1137 7),Z2064,(R Z2857 u120 120)⟩,⟨⟨(R Z678 u30 30),(R Z3953 u48 48),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2276,(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3469,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z865,Z4050,Z865,Z865⟩,Z1604,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z392 1),Z3696,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z980,Z4146,Z980,Z980⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101)⟩,⟨⟨Z540,Z3895,Z540,Z540⟩,(R u71 Z1174 71),(R Z2140 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z714 7),Z3972,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1366 u28 28),Z2329,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3519,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z889,Z4070,Z889,Z889⟩,(R Z1656 u94 94),(R Z2566 u58 58)⟩,⟨⟨Z446,Z3752,Z446,Z446⟩,Z1027,(R u37 Z1910 37),(R u56 Z2767 56)⟩,⟨⟨(R Z572 u28 28),Z3913,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u56 Z1202 56),Z2193,(R u124 Z3095 124)⟩,⟨⟨(R u71 Z751 71),Z3991,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1488,Z2366,(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z798,Z4016,Z798,Z798⟩,Z1564,(R Z2407 u48 48)⟩,⟨⟨(R u71 Z320 71),Z3591,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z914,Z4099,Z914,Z914⟩,(R u100 Z1753 100),(R Z2641 u123 123)⟩,⟨⟨Z479,Z3824,Z479,Z479⟩,Z1109,(R u37 (R u7 Z1974 7) 37),(R u56 Z2808 56)⟩,⟨⟨Z637,Z3940,Z637,Z637⟩,(R u121 Z1268 121),(R u124 (R u100 Z2257 100) 124),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z830 1),Z4035,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1586,Z2475⟩,⟨⟨(R u7 Z341 7),Z3644,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z952,Z4130,Z952,Z952⟩,(R u100 Z1858 100),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,(R u7 Z1145 7),(R u121 Z2093 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z685,Z3959,Z685,Z685⟩,Z1322,(R u37 Z2291 37),Z3192⟩⟩,⟨⟨⟨Z158,Z3479,Z158,Z158⟩,⟨Z873,Z4055,Z873,Z873⟩,(R (R Z1627 u28 28) u30 30),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z415 65),Z3712,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z994 u28 28),(R Z4152 u48 48),(R Z994 u28 28),(R Z994 u28 28)⟩,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨Z547,Z3899,Z547,Z547⟩,Z1183,Z2147,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z722 7),Z3978,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1390 u92 92) u123 123),Z2346,Z3247⟩⟩,⟨⟨⟨Z264,Z3530,Z264,Z264⟩,⟨Z895,Z4074,Z895,Z895⟩,(R u37 (R u1 Z1672 1) 37),Z2583⟩,⟨⟨Z453,Z3757,Z453,Z453⟩,(R Z1049 u5 5),(R u37 Z1914 37),Z2771⟩,⟨⟨(R Z593 u92 92),Z3920,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1219,Z2200,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z761,Z3997,Z761,Z761⟩,(R Z1494 u94 94),Z2370,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3385,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z802,Z4020,Z802,Z802⟩,Z1569,Z2418⟩,⟨⟨(R u71 Z328 71),Z3610,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z919,Z4114,Z919,Z919⟩,Z1757,(R Z2646 u123 123)⟩,⟨⟨Z483,Z3829,Z483,Z483⟩,(R Z1123 u94 94),(R u101 (R u71 Z2000 71) 101),(R u56 Z2815 56)⟩,⟨⟨(R Z651 u69 69),Z3944,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1276 121),(R u124 Z2261 124),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z87,Z3443,Z87,Z87⟩,⟨(R u65 Z845 65),Z4040,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1591,Z2483⟩,⟨⟨(R u71 Z365 71),Z3663,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z961,Z4134,Z961,Z961⟩,(R u100 Z1867 100),Z2700⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,(R u71 Z1158 71),(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨⟨(R Z701 u94 94),Z3963,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1339 u94 94) u122 122),(R u101 Z2304 101),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨Z179,Z3500,Z179,Z179⟩,⟨Z878,Z4059,Z878,Z878⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z424 65),Z3718,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1003,Z4160,Z1003,Z1003⟩,(R u101 Z1899 101),(R u56 Z2754 56)⟩,⟨⟨Z557,Z3903,Z557,Z557⟩,Z1193,Z2156,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z736 71),Z3982,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1447,(R Z2351 u48 48),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z285,Z3564,Z285,Z285⟩,⟨Z902,Z4083,Z902,Z902⟩,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122)⟩,⟨⟨Z457,Z3776,Z457,Z457⟩,Z1058,(R u101 Z1934 101),Z2788⟩,⟨⟨(R Z597 u92 92),Z3924,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1231 u120 120),(R Z2217 u123 123),(R u57 Z3106 57)⟩,⟨⟨Z772,Z4001,Z772,Z772⟩,(R Z1498 u94 94),Z2374,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z4007,Z787,Z787⟩,Z1556,Z2380⟩,⟨⟨(R Z295 u69 69),Z3572,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z907,Z4088,Z907,Z907⟩,Z1732,Z2616⟩,⟨⟨Z469,Z3784,Z469,Z469⟩,(R Z1098 u30 30),(R u101 Z1940 101),(R Z2800 u120 120)⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,(R u57 Z1242 57),Z2223,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3405,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z809,Z4026,Z809,Z809⟩,Z1579,Z2434⟩,⟨⟨Z334,Z3615,Z334,Z334⟩,⟨Z938,(R Z4119 u48 48),Z938,Z938⟩,(R Z1788 u36 36),(R u56 Z2660 56)⟩,⟨⟨Z488,Z3839,Z488,Z488⟩,(R Z1128 u94 94),(R u100 Z2050 100),(R Z2853 u120 120)⟩,⟨⟨Z661,Z3950,Z661,Z661⟩,Z1296,(R u100 Z2267 100),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3454,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),Z4045,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1598,Z2488⟩,⟨⟨Z386,Z3689,Z386,Z386⟩,⟨Z970,Z4141,Z970,Z970⟩,(R u37 Z1876 37),Z2722⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,(R u71 Z1169 71),Z2128,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z707 7),Z3969,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1363 u28 28),(R u101 Z2317 101),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z184,Z3510,Z184,Z184⟩,⟨Z884,Z4066,Z884,Z884⟩,(R (R Z1653 u92 92) u94 94),(R Z2562 u58 58)⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,(R Z1022 u92 92),(R u37 Z1907 37),(R u56 Z2764 56)⟩,⟨⟨(R Z569 u28 28),Z3908,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1199,(R Z2169 u122 122),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z746 71),Z3988,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1473,Z2361,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z795,Z4011,Z795,Z795⟩,Z1560,Z2401⟩,⟨⟨(R u7 Z316 7),Z3578,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z911,Z4092,Z911,Z911⟩,(R u100 Z1750 100),Z2626⟩,⟨⟨Z476,Z3801,Z476,Z476⟩,Z1105,(R u37 (R u7 Z1962 7) 37),(R Z2805 u120 120)⟩,⟨⟨Z628,Z3937,Z628,Z628⟩,(R u57 Z1250 57),(R u100 Z2254 100),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3425,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),Z4032,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1583,Z2468⟩,⟨⟨(R u7 Z338 7),Z3620,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z947,Z4123,Z947,Z947⟩,(R u100 Z1850 100),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨Z492,Z3866,Z492,Z492⟩,(R u7 Z1139 7),(R u57 Z2067 57),(R u56 Z2860 56)⟩,⟨⟨Z679,Z3954,Z679,Z679⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3471,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z866,Z4051,Z866,Z866⟩,Z1605,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z398 1),Z3707,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z991 u28 28),(R Z4147 u48 48),(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 Z1889 101),(R u101 Z2736 101)⟩,⟨⟨Z541,Z3896,Z541,Z541⟩,(R u71 Z1175 71),(R Z2141 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z716 7),(R Z3973 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1381,Z2335,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z188,Z3524,Z188,Z188⟩,⟨Z891,Z4071,Z891,Z891⟩,(R (R Z1658 u92 92) u94 94),(R Z2567 u58 58)⟩,⟨⟨Z450,Z3754,Z450,Z450⟩,Z1028,(R u37 Z1911 37),(R u56 Z2768 56)⟩,⟨⟨Z574,Z3914,Z574,Z574⟩,Z1209,Z2194,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z754,(R Z3992 u48 48),Z754,Z754⟩,Z1489,Z2367,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z799,Z4017,Z799,Z799⟩,Z1565,Z2411⟩,⟨⟨(R u71 Z321 71),Z3593,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z915,Z4100,Z915,Z915⟩,(R u100 Z1754 100),(R Z2642 u123 123)⟩,⟨⟨Z480,Z3826,Z480,Z480⟩,Z1112,(R u101 (R u71 Z1988 71) 101),(R u56 Z2810 56)⟩,⟨⟨Z644,Z3941,Z644,Z644⟩,(R u121 Z1270 121),(R u100 Z2258 100),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z833,Z4036,Z833,Z833⟩,Z1588,Z2477⟩,⟨⟨(R u7 Z342 7),Z3645,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z954,Z4131,Z954,Z954⟩,(R u100 Z1859 100),(R u124 Z2688 124)⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,(R u7 Z1146 7),(R u121 Z2096 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z689,Z3960,Z689,Z689⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u37 Z2294 37),Z3198⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3481,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z875,Z4056,Z875,Z875⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z418 65),Z3713,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z995 u28 28),Z4153,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 Z1895 101),(R u101 Z2745 101)⟩,⟨⟨Z551,Z3900,Z551,Z551⟩,Z1187,Z2148,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z723 7),Z3979,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1391 u92 92) u123 123),Z2347,(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z267,Z3531,Z267,Z267⟩,⟨Z897,Z4077,Z897,Z897⟩,(R u37 (R u1 Z1677 1) 37),(R Z2588 u122 122)⟩,⟨⟨Z454,Z3763,Z454,Z454⟩,Z1051,(R u37 Z1915 37),Z2773⟩,⟨⟨Z594,Z3921,Z594,Z594⟩,Z1220,Z2203,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z764,Z3998,Z764,Z764⟩,(R Z1495 u94 94),Z2371,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3386,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z804,Z4021,Z804,Z804⟩,Z1571,Z2420⟩,⟨⟨(R u71 Z330 71),Z3611,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z922,Z4115,Z922,Z922⟩,Z1758,Z2647⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,(R Z1124 u94 94),Z2011,Z2832⟩,⟨⟨Z652,Z3945,Z652,Z652⟩,(R u121 Z1277 121),(R u124 (R u100 Z2263 100) 124),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨(R u65 Z847 65),Z4041,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1592,Z2484⟩,⟨⟨(R u71 Z366 71),Z3665,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z964,Z4135,Z964,Z964⟩,(R u100 Z1868 100),(R u37 Z2703 37)⟩,⟨⟨Z519,Z3879,Z519,Z519⟩,(R u71 Z1161 71),(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨⟨(R Z702 u94 94),Z3964,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2307 101),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3501,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z879,Z4060,Z879,Z879⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2537⟩,⟨⟨(R u65 Z428 65),Z3719,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1017 u92 92),Z4161,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u101 Z1901 101),(R u56 Z2755 56)⟩,⟨⟨Z559,Z3904,Z559,Z559⟩,Z1194,(R Z2164 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z739 71),Z3983,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1468 u30 30),(R Z2353 u48 48),(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z287,Z3566,Z287,Z287⟩,⟨Z903,Z4084,Z903,Z903⟩,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122)⟩,⟨⟨Z459,Z3778,Z459,Z459⟩,(R Z1072 u69 69),(R u101 Z1936 101),Z2796⟩,⟨⟨(R Z598 u92 92),(R Z3925 u48 48),(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1232 u120 120),(R Z2219 u123 123),(R u57 Z3110 57)⟩,⟨⟨Z775,Z4002,Z775,Z775⟩,Z1499,Z2375,Z3325⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
