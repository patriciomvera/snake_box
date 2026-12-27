import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2292862 : Store4 := (node (node (node (node (node (lf 286739) (lf 3288719399) (lf 106993846205060452603936802) (lf 11275395112)) (node (lf 5436088337) (lf 855785096552431766) (lf 8855513644349823500462) (lf 11274977320)) (node (lf 51131384569883) (lf 1441187619047702576) (lf 3482023) (lf 819267)) (node (lf 55528357437477) (lf 1712209) (lf 3342661) (lf 55528357437477))) (node (node (lf 2483200005) (lf 62125695688745) (lf 127558852591782) (lf 1106020)) (node (lf 1220629) (lf 104466155389082) (lf 1007715) (lf 126455380754476)) (node (lf 6375596059) (lf 55531042021381) (lf 3326231) (lf 1695828)) (node (lf 56628540203047) (lf 1761367) (lf 3391829) (lf 56628540203047))) (node (node (lf 1368199) (lf 132503030849705) (lf 7047258153) (lf 10201194520)) (node (lf 30238650343447) (lf 35738356244527) (lf 8523833403) (lf 139650191573046)) (node (lf 35736342700049) (lf 44535120437257) (lf 3522857) (lf 126458199326806)) (node (lf 128104447402149) (lf 696345) (lf 3244399) (lf 128104447402149))) (node (node (lf 95118293082253) (lf 3691405331) (lf 59930565189677) (lf 10469629980)) (node (lf 101715631349911) (lf 106115691405487) (lf 1974497) (lf 109964048269376)) (node (lf 8265006124671624773776) (lf 1925339) (lf 3359035) (lf 8265006124671624773776)) (node (lf 1053944579064422562) (lf 69825364418591) (lf 3473785) (lf 1053944579064422562)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 13134568226422340206660) (lf 12482723847)) (node (lf 11879456905) (lf 855785096552431766) (lf 62129856946225) (lf 126455112319016)) (node (lf 88521223397517) (lf 12953575601) (lf 3326217) (lf 16107724912)) (node (lf 3020201989) (lf 62128917192721) (lf 3342663) (lf 3020201989))) (node (node (lf 10000375941) (lf 35737416605713) (lf 62129454243941) (lf 16107233392)) (node (lf 1946361877) (lf 12550750362) (lf 13651140118577370775602) (lf 105565330604086)) (node (lf 10671579287) (lf 109964384813188) (lf 3178785) (lf 819279)) (node (lf 100616656707747) (lf 122060220711062) (lf 3342687) (lf 100616656707747))) (node (node (lf 22541666230281) (lf 106114751766673) (lf 132506789404873) (lf 10201366552)) (node (lf 84023517438318590189256710) (lf 35738356211743) (lf 14093884496544902529118) (lf 109963645616186)) (node (lf 106113677910173) (lf 1044945627757707400) (lf 3522861) (lf 126458870415456)) (node (lf 8560118005452542083208) (lf 1794139) (lf 3441009) (lf 8560118005452542083208))) (node (node (lf 112711552966797) (lf 169328817618964) (lf 13429720636300764741676) (lf 10469802012)) (node (lf 828750302635278484) (lf 106115691372703) (lf 3162371) (lf 123158187999296)) (node (lf 2886000675) (lf 7315497029) (lf 3277117) (lf 2886000675)) (node (lf 59927477723173) (lf 8265145767599913156766) (lf 3219847) (lf 59927477723173)))) (node (node (node (lf 1335443) (lf 11745452199) (lf 1892455) (lf 13422878792)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 13577312605488510992432) (lf 102266124582956)) (node (lf 86321998758028) (lf 680003) (lf 3260687) (lf 13422461000)) (node (lf 95119098552483) (lf 5839167571) (lf 3244363) (lf 95119098552483))) (node (node (lf 13221798021) (lf 62125695639569) (lf 62129454243913) (lf 92369177608216)) (node (lf 5704425477) (lf 4094124077) (lf 974903) (lf 12214460470)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 3326241) (lf 14362001492)) (node (lf 127005875314855) (lf 122060220711062) (lf 3391845) (lf 127005875314855))) (node (node (lf 84122371432581) (lf 8855301943827497320592) (lf 131957033582792) (lf 92369446043676)) (node (lf 118209782161559) (lf 34638576148511) (lf 14093884494345342271550) (lf 117660227125306)) (node (lf 88521223381137) (lf 745539) (lf 3391797) (lf 16107044964)) (node (lf 10994520702001000833058) (lf 14899962010) (lf 3359091) (lf 10994520702001000833058))) (node (node (lf 1302673) (lf 1499191) (lf 62129856897071) (lf 94569274638376)) (node (lf 1269787) (lf 140200551866543) (lf 3252619) (lf 139650862661696)) (node (lf 11476983971) (lf 114362968211596) (lf 3408193) (lf 11476983971)) (node (lf 95119232770189) (lf 53332689952801) (lf 3408255) (lf 95119232770189)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 108203214782563847118569510) (lf 14362402902)) (node (lf 82814444134824463330082835) (lf 1531963) (lf 1085498367650955440) (lf 11543412780)) (node (lf 2214846487) (lf 1613893) (lf 3178773) (lf 126457259802696)) (node (lf 30239321546787) (lf 46734814781461) (lf 3178833) (lf 30239321546787))) (node (node (lf 319495) (lf 97318524526761) (lf 57731273269289) (lf 105563317338136)) (node (lf 83572884127876) (lf 4094009373) (lf 7986798647) (lf 123157516910646)) (node (lf 53330676293663) (lf 8486430125394151096454) (lf 3227943) (lf 16107044948)) (node (lf 10920940892388331929636) (lf 712777) (lf 3359079) (lf 10920940892388331929636))) (node (node (lf 110511187435657) (lf 417827) (lf 16040943787) (lf 105563585773596)) (node (lf 18143619751945) (lf 69823216672815) (lf 2089201) (lf 131953878499386)) (node (lf 123705863938193) (lf 1794253) (lf 3359031) (lf 139654083887216)) (node (lf 102815948431523) (lf 69825498701915) (lf 3375481) (lf 102815948431523))) (node (node (lf 2214731785) (lf 11437512784544503578646) (lf 110620845065368920025317422) (lf 11274838056)) (node (lf 120409073885339) (lf 9371810785588483047582) (lf 3318163) (lf 14362001475)) (node (lf 2751766563) (lf 909391) (lf 3178821) (lf 2751766563)) (node (lf 96768634470540) (lf 123709957996704) (lf 10201653272) (lf 96768634470540))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 59930162520101) (lf 11543085063)) (node (lf 5436219409) (lf 104465954168998) (lf 9372026984762365821102) (lf 117659019165736)) (node (lf 33537319477269) (lf 1441187619047702560) (lf 3547567) (lf 1597540)) (node (lf 2751766533) (lf 62127843418185) (lf 3211591) (lf 2751766533))) (node (node (lf 4630683653) (lf 62126769446959) (lf 1071984270166769830) (lf 15435874311)) (node (lf 1677893651) (lf 12752216234) (lf 1007667) (lf 131952938975276)) (node (lf 4228112407) (lf 97926090784102505085681668) (lf 3195163) (lf 14362001487)) (node (lf 88858040197222780681601030) (lf 6376054855) (lf 3359067) (lf 88858040197222780681601030))) (node (node (lf 1630343) (lf 106114751766697) (lf 57731139051561) (lf 10201235480)) (node (lf 30238650327059) (lf 35738356244511) (lf 2089087) (lf 105565599039546)) (node (lf 53330676293649) (lf 99135754491495030974873608) (lf 3195179) (lf 131955757547606)) (node (lf 6789194545579406164104) (lf 794697) (lf 3285391) (lf 6789194545579406164104))) (node (node (lf 112711552868493) (lf 3959840803) (lf 62129722662989) (lf 10469670940)) (node (lf 88520954912905) (lf 106115691405471) (lf 1974465) (lf 12885549120)) (node (lf 1335331) (lf 1053962173398220994) (lf 3391803) (lf 1335331)) (node (lf 1417261) (lf 105784551419033653416149022) (lf 3506553) (lf 1417261)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 13134568226422340206628) (lf 12483354682)) (node (lf 14026940553) (lf 104465886920854) (lf 62129856913457) (lf 131952670539816)) (node (lf 720662262378037388) (lf 869299194036617376) (lf 3162383) (lf 17046683715)) (node (lf 6778363941) (lf 101553310987325458780586000) (lf 3490121) (lf 6778363941))) (node (node (lf 13221601413) (lf 62126769446957) (lf 7047274597) (lf 17046683655)) (node (lf 5704458261) (lf 4362575931) (lf 1040503) (lf 12214362166)) (node (lf 12819095707) (lf 112163408068740) (lf 3211553) (lf 16107044943)) (node (lf 127004935774371) (lf 14899929238) (lf 3490145) (lf 127004935774371))) (node (node (lf 40134926016521) (lf 132503030833297) (lf 132506789404841) (lf 126454038577176)) (node (lf 100615582834835) (lf 69823350956087) (lf 14093884496544902529086) (lf 12482895930)) (node (lf 123705863954589) (lf 1044949476249747592) (lf 3178801) (lf 131956428636256)) (node (lf 8560118009301034123400) (lf 6376087579) (lf 3457393) (lf 8560118009301034123400))) (node (node (lf 385041) (lf 169328146415636) (lf 1957999) (lf 126454307012636)) (node (lf 828746454143238280) (lf 105015911309487) (lf 3187075) (lf 12885721152)) (node (lf 6644097059) (lf 100344827939109294114897932) (lf 3277119) (lf 6644097059)) (node (lf 90671650296583557193433100) (lf 9371950412022486253726) (lf 3416479) (lf 90671650296583557193433100)))) (node (node (node (lf 1597587) (lf 12819226795) (lf 108203214782563847118798918) (lf 688135)) (node (lf 1543675923) (lf 106115288604825) (lf 13577312605488242360368) (lf 105564659515436)) (node (lf 87971467526284) (lf 811075) (lf 3293455) (lf 117661166649416)) (node (lf 95119098552453) (lf 6107603027) (lf 3260747) (lf 95119098552453))) (node (node (lf 7231862348606289805445) (lf 62126769446929) (lf 62129454243881) (lf 94568200896536)) (node (lf 83418980732527781374738436) (lf 4094124061) (lf 8523800679) (lf 13893025846)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 3359011) (lf 15033172052)) (node (lf 100617059360931) (lf 5839167561) (lf 3424613) (lf 100617059360931))) (node (node (lf 92918464454789) (lf 8855301943827497287824) (lf 1925227) (lf 94568469331996)) (node (lf 118209782145171) (lf 69823216705591) (lf 17114718399) (lf 123157785346106)) (node (lf 106113677893785) (lf 876611) (lf 3424565) (lf 17046683748)) (node (lf 10994736874783114616866) (lf 51133398294557) (lf 3391859) (lf 10994736874783114616866))) (node (node (lf 1433745) (lf 34638307581975) (lf 69826572574767) (lf 100066832859176)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 3260675) (lf 13423370312)) (node (lf 93469629776035) (lf 663631) (lf 3440961) (lf 93469629776035)) (node (lf 792728653582860428) (lf 6510321697) (lf 3441023) (lf 792728653582860428)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 130857454854342) (lf 15033171975)) (node (lf 10403094675) (lf 94905178124558541550665770) (lf 1007735) (lf 117659287601196)) (node (lf 4228128799) (lf 55531042054213) (lf 3211543) (lf 131954818023496)) (node (lf 30239724216359) (lf 6241820693) (lf 3244369) (lf 30239724216359))) (node (node (lf 581639) (lf 106114751783085) (lf 7584161893) (lf 10201096216)) (node (lf 85771907383428) (lf 11658630518499585654812) (lf 25233899624) (lf 12214632502)) (node (lf 35736342732825) (lf 8486466157489704943750) (lf 3309863) (lf 17046683732)) (node (lf 10920940888539839889416) (lf 6510256201) (lf 3391851) (lf 10920940888539839889416))) (node (node (lf 110512261243017) (lf 417811) (lf 15973834922) (lf 10469531676)) (node (lf 2214797333) (lf 69823216672799) (lf 2089185) (lf 139650460008506)) (node (lf 106113677861009) (lf 1925325) (lf 3408183) (lf 106113677861009)) (node (lf 129205167038635) (lf 69825498701911) (lf 3408249) (lf 129205167038635))) (node (node (lf 3288473609) (lf 11437512780695877238806) (lf 110621361574202983892762670) (lf 13087604776)) (node (lf 981871590655615122) (lf 1581121) (lf 3326211) (lf 14362894422)) (node (lf 55528088969251) (lf 1695943) (lf 3195205) (lf 55528088969251)) (node (lf 95119165653132) (lf 6913040483) (lf 10469212167) (lf 95119165653132))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 55531981545509) (lf 12214255623)) (node (lf 10805715085) (lf 104465954168982) (lf 9372026984762097385646) (lf 123156577386536)) (node (lf 51131384569877) (lf 1441187619047604256) (lf 3211529) (lf 15436636262)) (node (lf 6778331173) (lf 62128917192781) (lf 3227975) (lf 6778331173))) (node (node (lf 4630814725) (lf 35737416605737) (lf 130857387475110) (lf 15436144742)) (node (lf 1946329107) (lf 12752216218) (lf 811091) (lf 139649520484396)) (node (lf 6375596055) (lf 97926681115941660810297348) (lf 3244315) (lf 14362992726)) (node (lf 88859811084653856798556166) (lf 52232641372183) (lf 3211615) (lf 88859811084653856798556166))) (node (node (lf 1122313) (lf 97318390276241) (lf 7584161865) (lf 117657945423896)) (node (lf 47832446984211) (lf 69823350956091) (lf 69827243663455) (lf 12482797626)) (node (lf 87046200935750735069642768) (lf 128107132035269) (lf 3244331) (lf 139652339056726)) (node (lf 8560118009301034123428) (lf 794649) (lf 3309935) (lf 8560118009301034123428))) (node (node (lf 95118293049477) (lf 4093943829) (lf 62129722662957) (lf 117658213859356)) (node (lf 6789122479188201341064) (lf 140200686117051) (lf 1843393) (lf 12885590080)) (node (lf 2617548835) (lf 5436448837) (lf 3522875) (lf 2617548835)) (node (lf 26941055082509) (lf 140202833862871) (lf 3539321) (lf 26941055082509)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 13134550210374361710628) (lf 12885426183)) (node (lf 11879587985) (lf 106115288719529) (lf 62129856716849) (lf 139649252048936)) (node (lf 87971467575444) (lf 565315) (lf 3211535) (lf 17047249022)) (node (lf 6778298373) (lf 132506252353737) (lf 3162443) (lf 6778298373))) (node (node (lf 11074183301) (lf 35737416572945) (lf 57731273498665) (lf 17046757502)) (node (lf 1946329093) (lf 35738222026797) (lf 974951) (lf 13087719478)) (node (lf 14966579355) (lf 1630279) (lf 3244321) (lf 17046683727)) (node (lf 100617059377319) (lf 14430027926) (lf 3514795) (lf 100617059377319))) (node (node (lf 79790579942186610048679940) (lf 106114751733905) (lf 128108608430249) (lf 131951596797976)) (node (lf 118207768879251) (lf 69823350956079) (lf 14093884496544902398014) (lf 13893058618)) (node (lf 106113677910169) (lf 1044949476249731208) (lf 3326257) (lf 139653010145376)) (node (lf 8560118009301034107016) (lf 104576584825608357357961242) (lf 3482023) (lf 8560118009301034107016))) (node (node (lf 385055) (lf 1387141673934684180) (lf 69826572574827) (lf 131951865233436)) (node (lf 828750302635278472) (lf 105015911309471) (lf 3195139) (lf 126456722931776)) (node (lf 87650737709102135901454371) (lf 14027432133) (lf 3350935) (lf 87650737709102135901454371)) (node (lf 90673421238059478307651620) (lf 1843297) (lf 3359103) (lf 90673421238059478307651620)))) (node (node (node (lf 1597603) (lf 16040452267) (lf 108203214782563847118798886) (lf 1106004)) (node (lf 1812111379) (lf 105565532897448) (lf 13577312604388730732592) (lf 11543273516)) (node (lf 1302559) (lf 1614019) (lf 3326223) (lf 123158724870216)) (node (lf 1368103) (lf 5704933395) (lf 3342667) (lf 1368103))) (node (node (lf 73735) (lf 91880723694654925561987088) (lf 7047274569) (lf 100065759117336)) (node (lf 86321931657363) (lf 4362575917) (lf 8523800663) (lf 12214501430)) (node (lf 35736342749213) (lf 127008023060679) (lf 3309861) (lf 819284)) (node (lf 8486285992611741450374) (lf 712789) (lf 3457381) (lf 8486285992611741450374))) (node (node (lf 92919001325701) (lf 450611) (lf 7449960491) (lf 100066027552796)) (node (lf 118209782210711) (lf 69823216705583) (lf 17114587327) (lf 12483067962)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 3473717) (lf 131956831289446)) (node (lf 10994736881380318609451) (lf 51132995575837) (lf 3424627) (lf 10994736881380318609451))) (node (node (lf 927837191354318982) (lf 11437260579116744491030) (lf 69826438324327) (lf 102265856147496)) (node (lf 102815008792731) (lf 140200551833775) (lf 3285391) (lf 688195)) (node (lf 1351717) (lf 647239) (lf 3522881) (lf 1351717)) (node (lf 96768634470564) (lf 6510223393) (lf 3539327) (lf 96768634470564)))) (node (node (node (lf 2483101701) (lf 35737416622125) (lf 130857454854310) (lf 15033491552)) (node (lf 10403111059) (lf 94905178124558541550665754) (lf 974947) (lf 123156845821996)) (node (lf 6375612447) (lf 55530236715013) (lf 3277079) (lf 139651399532616)) (node (lf 56628540153895) (lf 5704818709) (lf 3260753) (lf 56628540153895))) (node (node (lf 1122439) (lf 132503030849709) (lf 62129454227497) (lf 13087473688)) (node (lf 1237015) (lf 1564735) (lf 8523833451) (lf 126456051843126)) (node (lf 35736342732817) (lf 1646665) (lf 3326247) (lf 123159664394326)) (node (lf 10920940892388331929608) (lf 794709) (lf 3195245) (lf 10920940892388331929608))) (node (node (lf 1155085) (lf 3959873587) (lf 62129722712165) (lf 13087506460)) (node (lf 84122774184073) (lf 96114251522628260181950494) (lf 2089153) (lf 12885450816)) (node (lf 123705863905425) (lf 1794243) (lf 3424567) (lf 123705863905425)) (node (lf 102816082649251) (lf 69825498701855) (lf 3424633) (lf 102816082649251))) (node (node (lf 5435957257) (lf 11437512784544503480342) (lf 140203907735783) (lf 109962437656616)) (node (lf 981886983952621714) (lf 35738356260913) (lf 3350935) (lf 15033172035)) (node (lf 6778298403) (lf 1827023) (lf 3227973) (lf 6778298403)) (node (lf 96768634421388) (lf 7181475939) (lf 10470088732) (lf 96768634421388))))) (node (node (node (node (lf 1204357) (lf 7449468971) (lf 59930162274341) (lf 12214919222)) (node (lf 10805715081) (lf 101167352037526) (lf 1974385) (lf 11275108392)) (node (lf 88521223397525) (lf 1441187618913386528) (lf 3227913) (lf 16107044931)) (node (lf 55528088969221) (lf 62128917192777) (lf 3293511) (lf 55528088969221))) (node (node (lf 10000343173) (lf 62125695672361) (lf 1908841) (lf 16107044871)) (node (lf 5704425491) (lf 104466155389082) (lf 811059) (lf 102266795671606)) (node (lf 12819112095) (lf 112713432342661) (lf 3293467) (lf 15033172047)) (node (lf 88859811120685952352403462) (lf 14899929286) (lf 3318163) (lf 88859811120685952352403462))) (node (node (lf 22541666164741) (lf 132503030833321) (lf 7584161833) (lf 123155503644696)) (node (lf 47832447049751) (lf 35738356211759) (lf 69826438225983) (lf 13087752250)) (node (lf 88521357631641) (lf 936859236700815496) (lf 3309867) (lf 15033204832)) (node (lf 8560081976655523119240) (lf 598041) (lf 3342703) (lf 8560081976655523119240))) (node (node (lf 112710479093893) (lf 169328817618980) (lf 62129722466349) (lf 123155772080156)) (node (lf 720660063086346376) (lf 106115691372719) (lf 139654084690112) (lf 117660629778496)) (node (lf 2885984291) (lf 7315529805) (lf 3244349) (lf 2885984291)) (node (lf 59926672416805) (lf 140202699612375) (lf 3187075) (lf 59926672416805)))) (node (node (node (lf 1335431) (lf 12819243183) (lf 13134568226422339960868) (lf 12886007872)) (node (lf 14027202705) (lf 106115288719513) (lf 13577312605488510992464) (lf 100067101294636)) (node (lf 87971467575436) (lf 581699) (lf 3244303) (lf 13422420040)) (node (lf 88255274378863047984037892) (lf 123709085524113) (lf 3195211) (lf 88255274378863047984037892))) (node (node (lf 13221666949) (lf 62126769446953) (lf 7584161895) (lf 85772107743256)) (node (lf 5704491029) (lf 35738222026781) (lf 974935) (lf 109963377180726)) (node (lf 12819095703) (lf 56630687899719) (lf 3277089) (lf 17047347326)) (node (lf 127005338443943) (lf 122060220711062) (lf 3309923) (lf 127005338443943))) (node (node (lf 79791760533807327459983364) (lf 132503030800529) (lf 132506789159081) (lf 139648178307096)) (node (lf 100615985504407) (lf 69823350956063) (lf 14093884496544365527102) (lf 12482936890)) (node (lf 123705863954585) (lf 630851) (lf 3375413) (lf 15435874404)) (node (lf 1400875) (lf 14967070875) (lf 3539313) (lf 1400875))) (node (node (lf 9961593105864873607174) (lf 169328817504276) (lf 69826572574823) (lf 139648446742556)) (node (lf 828750302635262088) (lf 140200551866551) (lf 3227907) (lf 131954281152576)) (node (lf 11208532131) (lf 13758931085) (lf 3375425) (lf 11208532131)) (node (lf 97318390292621) (lf 6510338081) (lf 3383707) (lf 97318390292621)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 108203214755541699262988326) (lf 14362001415)) (node (lf 1812127763) (lf 105565532782744) (lf 16175145169) (lf 109962706092076)) (node (lf 2214846491) (lf 1630403) (lf 3391763) (lf 13422592072)) (node (lf 25841275035683) (lf 5704933397) (lf 3457357) (lf 25841275035683))) (node (node (lf 188423) (lf 91882494582086001678942224) (lf 7047274537) (lf 102264782405656)) (node (lf 86321931657349) (lf 4362575901) (lf 8523800631) (lf 117659958689846)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 3211559) (lf 15435874388)) (node (lf 1384489) (lf 794711) (lf 3539301) (lf 1384489))) (node (node (lf 92919001391241) (lf 483379) (lf 109412288176133265261609002) (lf 102265050841116)) (node (lf 1253401) (lf 69823216705567) (lf 140203706269886) (lf 126456320278586)) (node (lf 106113677893777) (lf 1679555) (lf 3522869) (lf 139653412798566)) (node (lf 102816082665643) (lf 1826911) (lf 3252619) (lf 102816082665643))) (node (node (lf 1187857) (lf 11437512784544503578662) (lf 69826438291503) (lf 105564391079976)) (node (lf 102814874558611) (lf 140200551833759) (lf 3293443) (lf 1597524)) (node (lf 24741763391523) (lf 778319) (lf 3547567) (lf 24741763391523)) (node (lf 792728653582860428) (lf 12986944728738600452128) (lf 10200743943) (lf 792728653582860428)))) (node (node (node (lf 4630585349) (lf 35737416622121) (lf 1071984270166769830) (lf 819207)) (node (lf 84672462880915) (lf 94905178124557991190806554) (lf 974899) (lf 11543543852)) (node (lf 2080595991) (lf 55531042086981) (lf 3293463) (lf 688207)) (node (lf 56628540137507) (lf 12544200348022960848916) (lf 3342673) (lf 56628540137507))) (node (node (lf 1237127) (lf 106114751783081) (lf 7047258185) (lf 109961363914776)) (node (lf 30238247673875) (lf 35738356244535) (lf 8523833435) (lf 131953610063926)) (node (lf 53330676293661) (lf 40136939708425) (lf 3457321) (lf 14362116182)) (node (lf 10920940892388331913224) (lf 696393) (lf 3211631) (lf 10920940892388331913224))) (node (node (lf 95117487743109) (lf 3691405347) (lf 62129722712109) (lf 109961632350236)) (node (lf 101715094462613) (lf 106115691405495) (lf 17114603713) (lf 13087801408)) (node (lf 123708011454617) (lf 1925315) (lf 3473719) (lf 123708011454617)) (node (lf 129205167055019) (lf 69825364451415) (lf 3449251) (lf 129205167055019))) (node (node (lf 3288604689) (lf 105015642742935) (lf 140203773485287) (lf 11274936360)) (node (lf 1286173) (lf 35738356162593) (lf 3449251) (lf 15033983072)) (node (lf 3020234789) (lf 1958095) (lf 3293509) (lf 3020234789)) (node (lf 3288719403) (lf 6778806307) (lf 11274616839) (lf 3288719403))))))
set_option maxRecDepth 524288 in
private def p2292862 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xde423c447b86f211ea1f1c37707c50c8e1868322864b0c34192404f806a013a026c03500990cce01d8332866300ec198438b86e60e2a064c037019106d602081b486ff0dfc240476190ae1d82194c3150651120e1bf8482890b0dfc24243eb86fa0faa1f4c37d07d10cee18b833a866f0c5c19b4339862e0ce243cc46f07f61052417c335105d1446288806e89db13b400145f180a6070a2b1c5630bd617c243bc0a1021921d622084470ea115962bb85648ac317bc2b047af811a1eba2e8c4a7081516fe253826a849717bc2e8423d849608f403a452583b20a8a277c0f3000613bc292458f871e0fe21aac35508f2163c2f485be90e717b42ec4871876a0f0432240d581aa0a12437c03f00820a2a436c0cb017521ae006803f000a00f405d80e490d303441d440fd8142099407e80ee90cf01d4432c03f00820a02431c4470b19218602d80ee8bcf076c15145318c62061432444fd86aa13f4298450b8a1601ba294c3bf077a1c52285c50b0bce14a2022c04501cd14462e1851090bf0e9420b48238956208a42ec3bd0782191a42dc175038d216612a880690af0ef41da873c8d6f12bc25886b690ab0184085432b862a0caa429c03f007a17f43ed85f890a30cd41d34399894a0e6420647cb850a0a0c06787ca909f06b4141481b8956206a426c2e905ce01d23d3c24d0f4d0bde17a82f700e9212e06880ec9093028413447a180b61e82423c0570121211622384ba908706440ec81f2835706440d5884183b205ca41fc061107d1fce3f487f3107f054408944e98bce13a4001457d8bae15f241ec201092120ee0d8805b0395177624985dd0bbe1722283c5d70a0d20e623e841a8f570a343d54837815e1cea2cac59506a91dee3bd8302906b061421e81be9067095c15582689063095413d47ad850e0a1410b87ac905f016c1a440c1808a20ba05fc0c1017e1dda3b5c1850f7114fe3b5853e905f06540de42a181ea0a82416c249047601d2415c2350a97152c037450d8a1a01ba414c32f104f0fec20945018a0214fa412c1b10505034e0698286904712c436045918b220d52410c0d1075903f602281be813b027407e481f81a20a1240ec2bd0505206e2568756903303441488284902f028408947b38f661ff240ac4ad09621d5c3ff86c08b2706a414144f586aa13d42c941e180d207f2094c21102e2078207ec12901f91e1e15887869017076c0fd478784ae1e0a0a7c14f0f0d20260688286900f12e40ce8276900700dc01c827a8ad710b40ce81b88873067421c81ba8a331da413342dd80de0b7428885c30ad502ce00180b309d2179c28c438d9006201c40188010cce109c40588090cca0cd4408866d071a0d2c331866907821104317805b0ca1204e09983028483090403a4811887619a2407c1b10841203619a841a901719ac2158668900f19a421f865e9007201c40184ba90130ed433148079002199a401c58d0cde12bc25886650caa0f94401862f100b03441d548038782198a2c6c4ab097513ae275858d06a920061de86628fff03443de47fd84ae0aac13347fb87f6102a3fcc33b089a0cda268c07b00f20c12267c4d10936133a3fbc4c105351fd624f84a309991fce03087e88fe310343bac77504cd1fbe39c84e10e651fb60a981550dd11fae25b82d304f11fa63f080750fcf03d417682a48fc3075c3f047e588de123a1d8c33507611f8e2c783548fc30bac15147df85e20bcc03a47dd83b20aa23edc15501cd13f627e859485c70b8417147d9877a1a623ebc6d3077a1b3a109c2a50552049c10947d5847201d23e9c2f105451f462da87b68d230ad415586908f9f072c0b781cc8f9b0b7c14247cb835a01d23e4c2ef05091f1e0aa80ec8427084c03a43af87ca0eba3e1c4b10f851f163b484ba8f8712ec3b487b88f830ed434147bf836207222dac5b5097614042f047bd866a0eb22bac575060d1eee0d482868f73095413547b787f610ac20647b5862a0c5c1a447b38eea10323d8c25504ed0b8e17180748f5706b43d547af841e1eb609380748f570b9c14047a9847e06b40e5476b8a0215522d8c76b0b611e9e11f80748a3f17ac2d844f989f2147a3d2c34b06920db419547a3877a1a023d0c33506951dfe21d84bb0ef20c122bac5750efe12ea3cfc3350841148e28d85e90a451e762a885708a8717a42a1479b885612ea37bc6f7002d1e661c6834a8f2f10bc25d47958c2a1c8403a45b38bbe16ca363c6c70c16005a3c9c4db0dd11e4609680fa8f1f0b4c266478d80de0d5428685e90b1d16ae2d685aa8bdb17bc2f6478b8bbe17723c4c5b90bb115762f985578bbe1572281c5030aad1e1e0ae80748ba31744254478589721054253827a8a2b01bc27e85148f0705fc13347818316099a3bfc5030bc91df60c282668b7317bc2dc477b8ade15662f785588ef317742ef85728eef000c03784ed0bd21432278c00309df13c427747758aaa1dce2e685b48ee30954134476f8a0615d22d0c5eb0b411db618f855380060d5427785d70b2113fe27f85528ed717ac2ed47698bb615462f585508a97142c2f3854a8ecf05640a5807488e3112c0d881ca86bf0d7c00b41a1834211c420a47638ec61d961db83c30e251d8e39e83b90e291d8639883b70e651d7e3af874f085e1d423afc43b08561d523aec6bb08761afa3adc22b0601) (q (ReplayFast.packedGroup 6 0x238e25682b7097617642f285b90ede140c1818135027a081427b84f10bd2236a102c2050402105246fc8df0d91238612a86a70f4306c414882828b8312bc25886d10d4e06c42c1c2911011013615b86090d8a129c24e83fb07fe1e842e086c9087e236425d85e50bc61dbc281851704d2099c05280a9015a101427685830a0a0ccc026813d00f60c1a199c34307720cca2e0c3fb0dae0adc2e0844d11b219d22e0c5c10fad236624e84a70882061428c84ba8b83170445fc4e10db117063d083fb0dae0ff424e84a7056e182436286cb087612ec2ec85e50bc215642f685030a26236413482670b8202a40ba8185080618dc33a848f092a016c2358205043608cc40684f708f6071c36883e1117d1e861c083fb0dae2384213843f088210ec36486750db21e8427086d28f430edc1e286d10f4218da470c49d094e0adc25d85e50a0609a405786ce91bf0efc36748dd82fa06342f484ed11b7029413448d9894e0ffc13480a5015a13c246bc17d09e1055e0c2840e8293055c0a4807491ab10ec36a48d380f601f424a48d1895a10dc25d48cf900e06742538414919b095413348cb833606643bb463d87ca0e9a20dc4b70842106c0ca846b0c7a1ec2464c22d02860c1a463c31b0d91231611788c3887a06140dc4879804e00b40e44431870e10c43f24827885212cc2378826905310a443c44b5896a11bc41448c18d5a1284209478d897a1e3245fc19503621a9c25b82cb0fea09da45ec2cd04460c123f5c45d0fd5197623786ad099e12f432e478d897e1e3245dc0bd0751132625f84c89173119424848b7859204e418140bb81da03ac0a880ba916b063413545eb81ee0a92127c4b7015e17aa120c24f048117ae15b82cb0bd522ce12a82cb04f122c619885850b2122be3e282688a1f128c265446188c2143a456c715066a1cf2287c3fd0df5045e16181170605098e13183ff0a1d22ae10582050371045e08b829c915306e4453c1950505087e10f82cd060122962c885850f1a0f8419848a387ae0fe2450c2d30995227e23684ca913b200c30245998b320e2a0bdc3ff02f5187e39487010c3e1e323bcc7790601226e21d868682ef05dc0cc81b88283050427b4047808e061c0df4899837e05940de47fb8e1a1fec44bc4630af52256235845a9127110439a4889858a08bc44445d38e42174a448c3d707020fe2447c2db05b21432446c3c10c6d05ee0bd840a911704fc181488985560c02443c1b9003a06f2442c4dd09ca1d323c9c7930de1220e441875909c21d32441c4db09b21d2a440c37306f2124a110c221041208340dc8407092121fe27284e30e9521f610f82c1060116962d283e285af130409282d690f7046c08e84cc90ef0de41bb84c890af098c42b486789820f7416b485782f60ffc1cc824a902b130416a847309951fee386840f063e15ea3f5c4630b211f8e16286f68f3b11bc25984c88e1b11741fe840a87e3124c1f884ce8e1311b422e849085af0b5c26647058f3a099a2e9c00b0ba51c0e3ce83008dff0b3416784f68df7060420546b38d66005400580130b79085e10b81b48def130435646f3814e02c42a946df86361032356c4b308de132a33dc4b9033a10b41fd84168cbb0f641ee878c8c7b1574265462d81e221da2a3c3d7065a0ea20e9c0030a8e074a291c0f30a460322314c335068d174e00a85d289df0f2c2774621844e125230ac4b704ed11fe23f841a8c231d1c22086848c1f14542d4460788fe116a300c4d507f117f6122823910cd05ce0ec8191035205ca2fcc2df051e0c2c41680cf050917be1218293061517ae12a85d704d215442ad45e984b2096c27842a185de0a8a124c053012108ee11d824905c60a8403a45df8ca2061433445d784aa09e22eac72103b2076c00585d38026173200bc629002d172e30e85ca8b8717e42e145bd8c0e16f22ddc60f0b75173630a86f68b5f18642d745ad8c4a16b22d3c5fd0b4d168e31085a28b3b18b42ce45978c02165a2b6c6110ad90d8e1bd87ea862f010c18b433b86f60cea19bc37b066d0ce61bd833886670dd4199433186ea0cc2199c30f06650cc61878330802b00541b1400b80160d8a009c01306c5005e38480168b971bfc00b45c38c7a005a2dec6ad002d16ee36f80168b5f1bec00b45ad8e0a005a2d3c65d002d168e38180168b3b1c3400b45978cf6005a2b6c6f3002d0d761ae8016862f0c5c00b435786ae005a18ac315002d13ee2b684fa8a9b15b42a6453d8ada14f2290c56d0a4114262b6850880df169c03740038b4e000a2bfc5a70afd149e2d385268b0f169c2c344f38b8613ca2c5c5c30b3914e62eb85388b0b175c2c2457b8bd21f8a276c5e909d915de2f485bc8a9317a42bd45418aee1502299c5770a9112a62ef84a88a1f17ac28744578bd6115a04cc5eb0131145e2d6858a86d717341b545138b9a172a1e6c5ef079905b62f7816c89531754254450f8ba612a222bc5bb08ad10062d78400879b168c1e6436b8b2e0daa0b6c53302d9026628b809880df144c03744f78a1e01ba001c4f7000513ce279800289f713ec00147cb85221f2a05fc037017d0d561bc83548f6b12ac40a47a58f6a1e923cdc4ad0f35068625c81a08ff310ac3fd47eb862e1fe23d4c25d0fd5120614687a8834f00e40d341a38072068a0d2c03903491006189840088f3) (ReplayFast.packedGroup 6 0xda60ce81628653064c481425386f60df439083b504a50b9612e890685c308040dd427d830a06ea11ec42b047909d612a82cb0c29094e1d38724847b16d43fc4219885e12b42da88e2841f238c0c5877483f704bc477807483b321d4345416384fa127c13a40fd91261a0205cc4a7093a09da044c0b901fa0764007821903f208ec0fd819102ea0b940b182a3047a0af43d7820f0d161cac31387070e72094c43a8089011e0b841508759095612ec2ec85e50bb617b4281851f09d20054229845b08d6132c25184a1097e09ac205840d0162029c1b4855285c31afc14a84b1110a1f0c2ec80a101561564194864c81fb08f43a840b9801e076410c80b905c20a8415182bd05e61f7c3ea807701fa1a1c39487010dd61cd435d8447045e12c444281fb0bb217940ba85590ede175c3d883050b321f0a07ec00f0172076415187df04320bcc3ea82bd05420b84172843b03f607e40ba821b0f5e0224047829501fa1a04339890b0962221405080ab0bb218c42ac832981ca02f42eb40fd887603f437286a90f86028405580ef0c7103f621d80fd0bca221435a83bd0c021ae207ec43b057a1dbc281854106020ca428f85db110a12ec35a849f078209ac07e86348653140c21d84e9002a134c22d40b983b208640fc8843090e003c0ec82190ad205d40c886f3088e02e43a9858d054617642f282bd0f5e083c2f6850304a6023c08980a109ce09ac45187f481731bcc223800f05ca076410c8569032205d4421848701721cec255858d0bb217942ed82a30bda140c28f82bd0f5e083c129808f09d2005422d846b0996128c40b826a81731bcc223800f00120b940ec82190ad206440ba8843090e0fc415182a90f5e083c09582531212022404780b90656005422d8485076a1d141df86290e3902e6004801102260dc405c831906520ed43a287b50ffe12ec2d8875687e30fc415e852487e31bcc223821b0ad205d427a858d0bca15040df85db0a3e140c3b784ab0322210c243877f09a204cc1f8846b09d5166605880a70232232a275c21903b20b94151820f04a6023c22d84e900290fc62c685e10a2622042ed851f0e1a17642f684ab0922177426583f108c6128425f840d061a0c6c27585988de7003c17281d90432086c2b4819102ea210c24381630cfe19e42ff86870d021a3421d84ab09760a8c2ec85e50bb6178415e87af041e17b4281851f0a26094c386808f09d2005422d846b0922132c23184a3097e1bcc135456983b208640fd44f59086121c00782e503b208640f182990de21bac15182a9057a04ac3ea867703f2086c3d7820f04a6023c21d84ab0dba1b8c07f8185097617642f285db0bc217b4281851f0a261c342748015112a12442658463094612fc13384f50ad20aea274c37109d2044a421c00f03b2086411d81f8843308642924519910a095428c47d5801e210c12287d48b6316c43db490b8f8619ca11ec1d905460aa40958219001e08f40fc421983b2003c172806900c2005417187df055204ac3f482f90432116a484c20f121110b6485842d0e9e10cc3a8442d885a10f43aa490b8d0e1a2c2148688921308ec17c490785a618523eec0ad0bd10b9607c87dc85c30b9415142a785c20a9a482c3bd0d71240e03281fc92030ef435a48ff83ae07ca47ec0f9054923ee3a982cb0d7505e60c1817909e1142e2858144919f1fd4403484183222102459c4b71165177621d85dd0975229618788a487b70c3c1ed48a586ee2292110c43d0441232e01c88ca897312e446743db86ee0f6a1d7c30d075d1eb602087ac896b10a425a4885896212ea2f8c2450be11e4e442879286c7010c1b1433b80860cea19cc043067123ce089810d00ca03dc2ce472f8e5e002c47948f9845e06e229fc53f04cd23de0ed82a891eb006c059477b8ef61ec218ec31d031a1032479c72f002a004c2ce48f185be0a0a2f8c1930be122c60d8879f889a1e7a1edc3db07b222c219bc043066d035642680d500e923be0d682eb0505238e0c5846511c504be143812f0505010601f8041050d09460e2888d04a10bd60d682f50505014e122805303260732476c4b3059a11dc26548eb8dce08ac34d48e98dca08ac34c48e78dd608ac34f48e5896e223c28683dd0999238e1fd8429081520a6259882891bf016c0e642ff82860bfc14d816703fe1dda013c0e9004e03b2136c5d104d922360e28089039121e611783008847113419a842287a3026c1e847d7830a096c051826a894b1294204460b83620a1a2dfc0cb050d15e62378414847f0a4c126823f109a01d4144c0cf051113a618c80a10b7e1032026c04d0fad0ebe27485790645013602684e50d85013636783af0dae12b421580af009a0adc30486c50d9612ec2f2850304de09a40c2817d031a095433a88e30d4e0af41da83c10da2206431b43af8d9e02bc46f82b70c1619d4220818504de15442ed83bd076a0f0436986d10c6e0cd43e184bb0d4e12ac06883af0db5182e367888d11be113430584af09621b44353886d866a203a305c8df00b6113436780af056e03fc1de86d311ca095430586a7052206c4143887910d9239613485510bb612ec1da843b0da21b6419a87988f7f0a443df48e3895a12ec2f2876f056e238c18048e1832a071a366c291019e03b2305c6cd0c16095447086a7052206c40e587af01dd))) (q (q (ReplayFast.packedGroup 6 0xadc008817904b6236a008c21f0b820c0c2ef83068013110c00483bd02e1002620880430ec203441d68041042e0a1c1428339002200240d982ed00ea00f405d408781a203ac07480870c01010e1de80430dc905c60b8868080870ef43408043077a05c646880458bca140c3b785d90ac21f742574043877a1a041de804301be104421b88d10bca140c2a080450ede137c331813f06060af40b8404581ae03fc37a83a701121a6415a80448087010c112c0d10ec10116112817f0f0606fc137825904b600d447a4043808610dc46885e50ede150402283bd0ec2104434c87e102e20af417683ad067200f4073813309be0c0a021c41100850116112817f0dbe06fc099804480871d843f883ad02e2010c17682eb00ea00f42db46df856a1b7a42ac191038608e41228074908302dc05a85ac8d8f0adc332469185221b1c348800500aa1fe411c8193104706b40e1481d86060c0403f821d0a15206e05b80b50b951fe602a80b70c0e03940a38074802b00841558257058a13042ec85e50ac21dbc14e8569002a0c02303c05702a203920efc1470c0d077615282a301f207740ef87ad00ce16ba3dfc4a1098a105210bc287042e0a123dac14702151ebe1da869a8f3f0ad4112870302fe1b7c10f82cf037e01e603c850a836b130412b82ab0ad221f408b850b058a01fc180417182e206d2197c66b065e197a3bbc3bd0e611d9e006860b800a165a01ec03d0c151d8e00680f710aa01d20b8c28b02e20a8a381c2b5044a0c020dac28b054608440da46df844a0c1a35ec04d0da91ade14881b1056e0ad43e58653050e210402081fb019617c42d346b3852206c402d844d0396086c40e83008bbf08b437f45c1826a04f427b417982f2114a2c3c1850e8d160e2c3853a88a7114c13344df856e198a257c4af0d0112c603285cc813b027408644af8e3e1bd430986cf04ae130416285690ffa20cc14e830103060052033c0670225112602085b487cf02d405b85ae874f02d405b85cc86970adc13742218ece12b425882210f6a206c32586bd069611243a4434b844212b417fc3bd0e6d088625882ff10461adc3b38635044219cc1a586af077e1ad217fc3e703620bfc2c1876707ce06c417f879f0c7e0efc32142ff874e208c26f84af07ce1b9c3b3864505fe0af441182ef0b82177c23fc71308fb0efc39843e7874e088441184af0ece18c42248682813f03dc04f42ff8ece12bc17f8644874f12c423e88230d6e1d9c31a82210ce60d2c35783c30d710d2e19a805b089a20bc23f834b06da1acc1f383a688fb208c26e888b0dbe034423e82210f461a1236fc88b0442208c25786e70d060bfc15e82ef0da21d8c2efc2ab03620a4402d844d0f7e072c0ba821b0e061ff217fc4af04421e843414015812a0bfa005c00b002a1fe2110c82309ba088426d882288930f94402422184421ba4221c3bd0dc9088644a8761088612c448281b7104612bc2ef83bd0c221c9c30d8747030a1b7c18d83210e2a22b422482210e95177e0688823056a0aac2ef83bd0d3a1b4c177808910de17ac3bb85ca8bbf0adc0db87f3071a19a42ef87af0bca110426c81950a8223e433648958ec212c439986b50886224e3ff885187861c423bbc5b500a302dc02885b782a2039a221c7670c861d9c25786451046222c1f28649036e14c43bb85b70886214431f488b8ece210e42e86428eef1d9c2588635036e0a5c31c88230a0615043fe863705de136414187770c99208e25587670c9e12bc3a2882301a21cec1df884290eb1a94426c08911e5210e25584af0e8a1ef438e4839852206c4140482d877a1cea40bc061022508fe0d8823f039505360ad814d00e91f3606887cc8ff3004c2e142c7858e088c180460782a201d22ccc1db0c0d155612084708a7f0a443fc449f88d61072110c43d045e14fc36f849f04ce13fc2b985550a2614043b3859910f201e408d822106f513f627e81448ff3010417b86148fe30ce441046df893a127c3f842ff82720bfa305c05900e911f6148860a8897015401380eb0de600b40e14443893a110c36f441d884a0d8c20e441f889611f420f47cb8f961fce15b82ab0cad1fa61e087368fbf10ec3a346c785561b1a3eec6e50fab0aac36747cb8d860acc32c4547817a151a3dac4ad095e1d02222c4450ea210fc38d47af85de0a2a222c44508761c5a3d6c00b002600542d747a78026002c00a85ca8ecf1e9c3b383c707821c441e084af095a1cc439b863d866a18f23d3c3c50eff0f043994777832a23123bac2ab0ce9112622488388ecf12ac3adc3c10e75094e01f8043075907ee12981fa8e4b094c3d3408984a6022211fc253047d035612980d48293094c0a4424184a60902005c2530015004e12980128e43094c41645fd84a617f211dc2530475005612980148bf3094c2fc470584a62132379c2530f5d0bde12982f68c53094c3ef461584a61f2a300c2530f59177612987f2829f094c0a7421384a6084a2dac2530fd10b8e12982e280eb094c03a408f84a61d9a045c08b011e072a2d8c49d08ca10f437d453f893e14fc0df4599893e1c141834569858a0aac1814507857e0c0227ac0af106513ae15a875a89d310ec442448582ca1dda22dc0650221114e3ee826e87e3019405b811282db0ffc0b6437d856e222a1bdc04f0a0e13da1b8c2bd0601) (ReplayFast.packedGroup 6 0x474119822300a209a2284c4cf002a128c25f8279074a0f8a283c63310321a6a17cc4cb09160c020a3c2f9028d13fe1da86490522206414181b10e81065e03c8145032e13c429644df8112116c05b80b5002d07a60f481be88b7022422d44a5876a1d0a03cc03500f1121605b85a28643156400a832104f100663b7850306020c0c11982230031079e02781e70715050608e850a826f04dc0a04405880a0e7a22dc10d022603dc032801682d30a6c0b481a488970c341898408889303dc0864025804a17a220dc1190119087e117821f10f20c1c167850a87eb12941cf432786760c9a1f9c05701dd0fbe11588b8870320fc224437d87020d1a1b5c14f01d203bc067803c864f113c3cc4325867221a4389425f861e0c4c209424189860bec0b24237916218fa10ec4650e8d07d609782410385079e284859e83cb0e5412541c783b607d20c4c54b046d0596004816510ba1cca0b2c0090229058625e857a828f1d8c08980650b85050e25f83d9099904561e2884281270af417e88a8811b00842eb80930119027e02d83270065023618083030f6201fc100848480130024416874c803304d4022401588de16e42f688c08013005439986e900121ae400c809f0da60aac046805b022a097c1da888509820cf4165874708561d24456841a822b109c226844f110a1d243a585d90bda1f8a04fc015011a002435c82550e661ba43a3809f0cce02bc12782b704d202f43b085510bb6221421587bd0e91027e00a86e900121ae4165861b0e4e006406b80ff013e1a7415a818b119a153c27f85590ae6175c18181191039027e02d81270112206c2e5819300ca202c01983270f4e03e4088408d802a14a43994051815e142a022c50d09ee2374229401580320ef41e1871100b60edc372844b0dea184c00a82cb01ae03fc09f82b706fa1dec2b785710ae606542ac85510f1622cc4668771110a02f4049817500420594050842701ce13b40e3851b011a032408a8160802b0ef400c83c30e22016c1db86e508960b2c38f86f50c26035c33180450d9e1f7426f80150a9e15bc44287fd0ad2141c213817507de086c470845a808b0ef41e187110ec21b9422582cb0e3e1bd43098019013e014405e85d70ab6157c2ac85570aa215bc2f980450d320ad40a188cd116e0c0c18081890316079c0f283ef07e60fd410e84cd0a2a1e342c0832506d5011602d80890b9a0e9c0c980650066202c19385d301f20112028c09f00b61b9416587bd0e6e014434c8147056a0b2c2f2825f0ede113c275873880a301442b9878b028f1e6c39a4051811217341d3800500aa064c032805101ce04cc0a3830500ea086c47f450f8dda1ef437044df8556130412a82cb0ab215842f688b3053a219c26680970796148a21bc0b111690dde1bc8377099d097e16585d90bca15643b7850304ea0c0446681950436216a059c23911fd006600c80d70e4e1bf430d80090d721a14374873301721d2414a87470c22061425d87c30bb2179405080b10ab21dbc45980b3017a1cf43de852881730b2c21b88d10bb2179405c854104bd12e622084ba808711bc021447787220e54064445b89820b942ae84cc824f02d407b85eb0552075c093810c802703dc47b8012803300642214321865a22ea00cc0190f4505c62878276803300641de80eb0bca05c200cc0191001050e0a18229060908b63d280310691061e0c383208167095416588b3017a031c07484df026608b418240198ec21e8c22583bd01fa006425d4045816e116a00cc2cb0bb2156401b85e50a061dbc06b86f5008a1cd445987b10e06027c3b581990d32024c059808900321732225c0091201027e05a809e86d305d42b54163815e1dc201bc0370072058a17cc0f50219033605b80b50b2d027e066809e824f049c17c431d8102142a05cc5b90ab2067421b844b06d202e442f425f8b721564165819d100e112c1b484b904be098409284770192146c28e831d09d9137e13b8279018a232a190c321081912be34f831b0d2d112e2ac85ed119d105e18d87b6863b14441168886836b09bc18e825904b602ca004c009036a1cea20ac505009d0eb60c5826e836b00241de874c808716e42f6841509421e72004c1b50dd200240218667056e187414887330ec214a405780d100b603b40998819057a1bcc18185710ae615443c5826f097605d421381cc836b06d4004829100821d840d8829101a2208406988390f76112c18b41b580120a4410b876101a22084143832d032a06d210bc3bd0e69010e00487610522021c05a8042836b0bfc1fd842b09761e2420b40438522034404388210f7602dc18b40098012010c30884ba80871ba4342861b0dfa1c9c06b85d90bca15843b785030a82004433381b50da6085c34e80891036010a10bc6e90d0a186c39386110f3d06ce3b7850300210026004876082f3179425d400980120ef44498736802b17942818833002a1ff20b8c0fd097503ae281876f0e3e184c37a8010817703d43da400981ae002439386fd0c361a1437480eb00121ba405d8685086e186c37e872701ae23442f2876f0a06150400886670f3e206c044869c81771a1430d86fd0e4e035c05d80eb8da623442ec85e50ac21dbc2818011036902ee34284370c361bf439380d711a217943b785030a820044333879f0d3a010e30e85dc8023)) (q (ReplayFast.packedGroup 6 0x10a00ac4b3002907ee02081fa84ff00143fc425189361efa11ec00f10a908de256823c843f03fc3e541dd851e1f320dec2210bad065e11087b0822b0fb408a418f897617943b785e10a2617642f68241060a04cc0c7864b077e08dc438418f88de124c44884ce819b13ac319862f0c8217dc18083030466088c099850b028e21ec05084a304d100d600e800b00ee12ec2ec85e50bb617b43b785030a82147c01a818f01c2053c32880890ece16d4066883e81c319a404480e10b6a20fc05a848481c30034070414f830a053c18683130819063e005801d097617943b785d90bda176c28f8541006a13ac28186710d2a1a7c0a7c22f060a0ddc12083ed030a230c41a84d1029e09ac21b80a7032e21ec25084bf081a1fec18d8414829f128c253825b10f6061c0cb407784820fb42fb86410c5e18c411784bb0bb217942f6876f0a06150418281330f3e18cc3f08089028e192429880a1106a09ac26884a3099621ec239850a803b0adc00e8427001609042a5851b052210bc21d80af03060c042b884ff0aa20bb4175804104de01d40a7817500ae01dc44641838436037e14884270ebe20ec222409185220bec0f184eb0ae213fc2a882ed05d601041378075029e05d402b825100ef09fc076401d856e002c04880df052203fc25d85d90bca176c2f185ed0ede140c28f851706ee0c04181821b045608cc1118133026a02bc435826f04d205d425186ad0996122424681830fc2007403b862305da06c403a802580ae070a00ec503015e09a412c826f0ede0c0c09a8301044608cc11581b700de14542e085350b1206f40c7801d0e021d3c01286b306661c5a0dec44b0031060e3018695008a1a7a06fc2b7097617642f285ed0ede15041bb8301006a08bc33c80190d0d024615b803f897617943b78301060608cc111813508a5002e12083ed09860af416282cb059a0b3c1a8800b0c6a1a9c35886050caa055429185e50bc21dbc28980910d1e1d7401f40918bd61494025c3f10b7900fe15a822b060e0c7424a846511f5002e01f800b058a18dc14882bd103e0272005c03f06a20af4005842f0876192414888250e9d002e15e8241097617642dc807700960ad400582911032219441280930bd61f9c06f85fd0121037e15e83b50a0d024e148882510ca2064329866b0cca19a4413809b065d002e31786330bd623f429285e70b86002c0028193012616d203bc5f7103214e2025c4bb0bc2144c2f2876f0bb216e415e82cf059a09041f6804b05222064432882500ee086c06f85eb030602460aa81730b6a015c41f8061012202dc1f3838f0b5a168c25a856c83070bec07dc3b511d501de1f6804b0522219444083070a1601dc30a40df876a1992025c62f0bd623f43f3804b0c661f8429285e70b86002c002819300ea024e12281e0809719041158307063a12542328648807f0d4416782cd05960b1412083ed007e18dc30483530cae19d42f285db0bc205543b785030a82147c28980fb058a19d4223822f0daa20d4049804b00fa1b24249846f0dae1ffc04ec3b50da1024e162822f118606540c286090d8a1b2c16782cd057a14343fd83c901260a2c06f809c81f7111c2ae8182807f0d4415e81bd056a00fc31886510ce217ac234403f857a152c25d85e50a8200d415a82fd05f6087c07d8077007e19a42f5869f0a4a16d4070c0050b4500fe03b82fd057a0614461819501260a2c01f80d1019e032c07080df076a01d40ee86c681f712ec2f0851305fa220416782cd0a1a0ad415e80fb0cd217ac34f8525069e168a07dc2b50976178428982fd1102176c28f85e50a820af40c288c3032a03ec2af8093051600fc06f85dc8abf0654145853781a21eba07dc2a50cb61fec1e4828b019e032c07d421f852e0a0c0ca88c30c9106f612082bd06a2152c25d85e50a8200d42f085130a061dbc16782cd05960fb410f855d07da060c32882a501ee06f4115867108d314942cb834f800a02dc2ee41bd8ca20a9407b867f060e142c18e8077092a1a1c23286710b6a14943054183845e2204183879f063a01e42498495113220d40de81bf08de11b40d381830a6e13b42bb834f08d11576053855b84b609a210fc2fb0c8218bc3188297054a111c432828301ea0a8c25d82110bca01d43b78077043d0d461658351056e148c2f2876f0a060dac15b82cb0c0a1aac35882cf059a130c02288fa8a471d7425d435391aa12ea1a8c523056e0af41a88291103220942ad85e50ede14e41b583528a730ed430b4353857a148c14888250ab617642f682b7015e17942818269094621dc12c85b9036e0b3416586ff0a72068c1a980af04d2129c1da85790e81156e25d8353876a10bc3a04351815e0adc2ab85d90bca17b43b785030a8209a42518877006a0dac1a84035806a00e42ff822f088e06f21a8c2b7015e140c13782cf059a0d4433c80450d0d0d460d98185069e0d441a9861e8aaf12ec2a5c4471135148e15b8523046604f418385730f1614b628d84ba8a470adc16782cd08a6146e21d864888a717dc320863b0976179428180450c910dae119813d060d026e02d82910fc20a940a7836b0d9a026c07d8075079e163a012c453004a09a220dc5d90bca15643b7850311660c0c3b8841b1199014612083ed08de10bc25d85d90bca17b43b785030996133c18083030946) (ReplayFast.packedGroup 6 0x17b4040866b0cd2156404e85e30a2e17ec330828b00f2124c2358425083a0cb419a865f06360d0a01ac04b006a15cc3c584e90c9100d6048863100960904243800b07da1924274843b0bb2176c2ac85ed0a3e06f413a8195012e08cc1118035024a031c26684cf0c8a1284235846f0912192c2048423063618fa01ac5ed087619042fb800180de1454288853b0b52147401a81a500020ed4064409780960904243800b0076024432484e90bb215643188275032a178428985ed0b7210ec31d864107da0c14384809d0102192c04b80f380d611cc0a284cb092214ac066c4bf112d025e2fb828b028e124a025c4c30482121c005801d00760bec32a863500ee05542f2876f09d61a3c09380890095024601d84870016025c04884470b1a17642f285db0ab217b43b785030a82147c01b88890199025e11781b70076007412083ed090e002c26182fb0122111c2c685d90bca176c2f085590bda01043b785030a82147c289803706ee0c041828133013a01e404b81bf0a62053c34f866901a7049c04483f10b45027608c887b094609e204bc28b00f207a424a4091890e00ec00e800b0c0a01dc22385d90bca176c2f6876f0a06150428f814f0d75014612e84c10f52205402882d70a7613e414e80970191014612e84c102d20b9201dc03b0ae215cc2a8878b00a201de00e84870a45014605782b70ee101062f6855908e6066c0b8403f8bda1564090811f0fea09e201dc01d090e002c05782b706020c0c09a803b0bea17cc281878b0ee2148a01dc22304660adc057801d04820fb4243800b06ee00ec24584cf0996128c25f82690a9e0ed42ac83e3113a183a01dc2b7015e0074243800b0b1a179428187710d56181400c86ba80730c7c23183f4806b156423785090d590076243800b003a010401a856f0ae215cc2b085ed0aa21e2c01c82ab06a500e63c5855d06a612ec26082570ffa1f8c419839708761334265829b053a12a4236816702420f2c0798527080100d6020803f006a06dc138848700160bec01c87cb055623540288233044600ec36b8091013900ee01d86d480a3121c0058305008200e415583530bc2144c2ec85ed0b721b14365860904820bec3e5803f006a00741f680810dae024436880d307c20f7c028806b08e605142498491099614ac1b3816080a301dc02840d38362127c267409183620a4406880d30f761a4203bc11d098a0a2c249405183620a44265846b00ed00e6243800b007e00d4180821b01be121c005824107da0074020830104460c0c099803f006a00e425d85d90bca15842f685030122014435980930982095c070c8330c5a0a72049c3bf0d9101461bb862300a21b5a048c3770bf6014432b407790121072028c4c100fe1332020c03f006a0a4400e84870016090402885730f160e342c681550fce109c217843b01f60ad4048804111de02841f9807480a3121c005803f003a00d414881b709860bec275809301f60144119822301c201dc0b987e102821f9c08b414185f61adc3354077852201da070c27100760382028c241090e00fc00e8035001613ac07d8051060903ee21d80e181c21a7a028c13305220fb424384c3097617642f085b90bda144c04080510fce03ec04487e1022f045c0d8838100820a1c0fd85f1016a03441af84830839045e3128075108220fa07dc2910d4206c429b828681030ddc23786ad0926124412f84cf097a12fc1b38081023a13f2049c487003a002c2758241007e00d414883ed06020c0c1118183026612ec2ec85e50b7217b4281803900a21f9c04980890fc203ec0d886b30702010414381fb0be202d4068856d06ba0d5c1af83b30f5903ee1bb86230c4a01fc03a87f5109220fa049c30105220bec03bc6a103620a1c06880fa80a30a44329809310d619ac0d587e105da01d40d885f1050e032c2d34039890e002c25d85d90bda0ddc2dc846f0d5a0144267803904a100d6243800b006a01dc2b785730bda1e2c1a983b50b1a13043f183bf084e111c26586890cfa1a0c235880c80ef00d400e824107da121c005807705561dd43048353088e17642f285db0bda140c2a0851f019b053c36a407786020c0c43c8233044619fc2ff86750a1601fc2608257099a158c08b4035890e152c01a401d890e007403b85710ae615443c584f506a501de01f8077090e007410f800b0602086c06f858d0bca140c05788330d7901de243801d043e002c03b83010ae61e2c2ab4077845e01dc33a854f0aa213042f685db0996122c25d4077845e13d433a403f84820fb4243800b00ee00fc2968637098219042fb85d90bca17b43b7808f902a1334155807f86060c0403f8140807f146c03b8637055e121c005803e80ef146c243801d0c5e090413883ed0016130c03b858d036e063c2ec85e5043608cc111822b0bda1dbc28186330fc2022406686490076192c0d881a3011e128c1358871077e05d431f81c70906108a0d1c4cb028f11ac0d1408f8142051c429808e83470efc31f842310e100ee2c685db0a3e179428185d90bda16e423783fb0d5a005441484cf097a12fc0d182650816105c231803a8347128c135817d07460efc0d1858306610236132808c80330adc00c41478112051a17ec44d105d087e17d821e85d712cc19041f5808207d211fc28d047d00ee01d88a485170dcc18e40438966)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc181809d103901b615b80510016000402e806f0eaa0efc036824f017a0ed43de874280df000439586270e0e12ac215841b097501760088001012e020201bc4ab0002020422084bb0bb217942ed85590bda140c28f8377013600dc03b805d0996128c25084bd097e09dc0c38199030a1dac20680a70ed9017625580810002110425d85d90ab217b404d80770b720ddc01b805d0bb6147c03784a3094212f425f827703360d5418f8185081901de270870680df12ac22084bb0bb216e42f683770102026c2ac803700ba176c28f85e50a82140c0008255030a09d43b584371156066405383990006092c2e283fd08f1017625580b9061e19ea028c4e10101004604080110002024a008c08109c2004201ac0af0695004600584ab0102000404780110bb217b41bb85e50a061dbc01a805101020004336868b0522024402d87c701a21292028c0010d16189c1bb80af056e0c04181809104de09a409e81350d66062c25180510ea900d631387070a061dbc03581b30e061b6433686a302aa137a008c4bb076a138421381d90ebe11144368742801702041f684ab05f60af416282cb00ba190c39a86cf0d6a004433182a3039e00d434c82b503161fbc34c843b0976179429988e9001500d63f387e10a4a1e541d3883e8023017415e82cb0d6a190c39a86f50c261c7c16682cf010212ac0638739002201dc01a84bb0d0203ac2f24011856e1bd4309871f0c8601bc38880110d022064066c3b90e61031e15b84ab087612ec2f2876f0a060dac022405d85960204000805d012d026e000809789c21afa02ec001058a020445f808100020174049c4e10ea10176040808f0126026c2708001057a12ac33687070c4e1cac063815509760a8c04b85e5039e0ad40c585030a66099c137855d04b2028405884f102261bfc02e822903d5026e00082bd015e138415b80ff09561c1c313872b018e12ec2f28503036609bc345818b05221a8c432809a818f07643d0875e812f19b435181550bd6149400bc45b016e005a049c08109c202461df806c811f000404084e10c990206255824080ef10ec07e80350e71004625584bb0bb6147c2f285030ede061400888d9036a099a037c42b088210fc38c87a10cf901b638880010e3501ae0c287fc80a31ab44768188809708840b2403b844604da018c031062900d6148805b103220941934027886a10ac38b401d8a7a171a000c3c10001005607a810e801711940f640018956121c0058091004e00042b785730ab215842f6878b076a12ec03b84e9085e1b5415580508003009c01d824107da121c005803500de055400e800104aa235426082ab002a0b1c02585f50a9e1594070401589820aac17c4001890e002c12083ed0076009c2c685d90bc217b42898377000201ac0368223102a22f423981450d8a1b5426584910a561c2406640018482121c0058027003a0fb401d80910b1a176412a8559037a00540408275032a17b41bb80370bb6147c02582ab0dae1b5404782330002049406384cd099e1b44250846b0912108c4638408811f0904243800b004e00741f6803b0b1a176412a8559037a005402582ab0dae020413a81950bda00dc2f08513060a0274145849308d610742118092809717b41bb8559006e0c041818233013a142a00ac5ed08de1bdc00a84cf074a0f5c17586d0803b121c005824107da007401d80270c0a1ac403b86a70bb213040254081890e002c12083ed003a00ec04880270ce602042ec84e90d0d020633a84c10bfe19fc2f68815099a1dd403f406f8a36009c31b84c1090e002c12083ed007619042fb858d0bb2012e2f6808e806b0bec33085fb071a195c2ec84c10bda133440a87cb00fd009e048803b003a121c005824109860bec0258035004e15bc2b885730ab215443c5838d097613a40aa81bd017a01bc15a80810d3e049c04480f30b4501be12a82fb04d2028407480e7052a016c2224027806a130c12084870016007417d806f02aa009c21d84eb01a61a7a013c48700de090401a81550096130c005801d01220fb417d858d0bb2176c2ac85ed0a3e00dc1bb84eb004e08cc11181bd04ea02f40ca8081012e049c04480f30b46000409280c7099a133c2d784a108d611bc24484090b5a0c6c211856c812f06542c685d90ab206f42ed851f0bda025c09280c7099a133c34d84a108d611bc24486a1084612bc20488e6812f16342ec8559037a17b41bb803700010206338812701120fc42cb4027890e002c12083ed0076012c03784eb0b1a17642f685e10a261564182809d004e01ac23981450922124c29783670b160efc1c54027890e002c12083ed0076130c00e80910b1a178428985d90b7217b4040804b0ab202741bb80370bc6145c01a815505f60a2c03c849308d606f413a80bd032a009c04b8127011203cc18b84250b5903ce02a80b70fb5025e350841d084a108c1968697095e0d0a013c671052a049c04480270b2d01be01d881100960904243800b007602441c685d90ab209d40de83ed00de08cc1118669032a0e342ed851f0bb217b432885fb0cc2000409280c7099a133c33284a108d611bc244866b0812108c18d865e800317b4000406f80960904243800b007602441c685d90ab2194413a81950bc2144c2f6865b0cc20fb4182809d0cd21c2407983ed071a178428985d90b72) (ReplayFast.packedGroup 6 0x15c0a7830b0546054c0a6866703ae058c15c869c835f06bc0c7423f90fe090c34e82190e8d05163748293038605d43dc80a1015e199c3f6830b01ca0af405e81bc825b00d4374879310fe01740c785db0a3e17642f68733028a1cf41c8874707f6238c096869d02da1b4a112c29303730c241448280835f17642dc819510521d1a0a2c29303ba1b4c0a286f6831f10bc2c6413388de088408b812790e61e5a02ec7df0dd20a4c11084bb0bb217942ed85590a06147c3a3805d032a06c40d786b9029a0b940cb86d3057a0c2c15285ef050203d434e8667057205aa02ec7df0dd20a4c399805d0d72049c0998528824f088425d85e50a0617642ac86e9052605d43dc80a1015e199c3f68127017a03a2093c7a9037a1b4c15e811986160a9407a828080bb0a4c1128286806b1ccc02e803480ef0a4411f403584420904441874d0782191c3a3843b097617942ed85030a3e00d433381270d3a046403b4127856a05aa01ac3c10c8e0adc01a8163077e05d40c286b90e2a1a1414881b102650176399822104821d3426c88830782191c30d86fd0e4e1e5c21785e50bb6140c28f874711c61a7403b81190cce0adc01a81630032061435c82bd0d0a1f8414885e7054a207c0dc805d09ad0466044881b107e004412980f50546075c03a40778bca140c11082410e9a0f0432386d3024e01ac3fe80a1015e1a1403b81190ccd01de36982ab0bca1dbc2ec85590442186c37e87270d7201dc0c7427d84fe09ee067807482330a4417a853f03be205a046c119011901ee0ce8255044209ec42c81230ad609f4101807b06f50936126884682e3062c11b4005800a05c2060c005018105b6002816c81cf00140734109800a042208dc00502350026002800881d7001407540c9800a03220efc00503bd00c6002803080230014008414d800a053210fc005043d081e00282068503001439240d5800a03520a4c005029109de002872084eb001418a423b800a08ea134c0050e09099600286f284bf001417b4253800a18a2128c0050c29084e0028212849f00142da414f800a0b8a03ac00500e901be208806e826704cc0a740918122053a11fc825029d08f62088324845318f40a742238b32053a10fc555029d085617e814e840f08fc0a741fb883a053a0fcc411085907b61d8814e835706ac0a741eb8846053a0f4c80d029d0766407814e83ab1ef40a741af835e053a0e7c335029d06c60d8814e839311340a741b988220dfa0dac421029d06ce208833a83471044228400f88220ce2006c471029d0016002800d001e094c2e683b50c31066e1598162831f02340de811982320c0a0c6c25502fd06262e681838782002a0bfc221115d053e17f8749029e1394376401d803a11ea0bcc5e50bb6140c28f816a829f053c3ab82ff09b61d220a7c14f02e7035c005417180b6034442587ab02990306147830b04361c8406780e501820a020b6c5f90fc2053204ac4c1012905ae3c0818b08ca17420b4c2df054505961c482310929058602b853e820f016c14981cc81cf041c073414f8fd2192a084c14901ce075c08481f880830b64020414789821e3a0a2c2bd103d009614881a9004a14fa0a0c2910196181c29f411b81ce043a03cc5410ede0c040dc81bf0236082403c403b8dfe0c0c01d83008147028c2ad413380b611340e4402b80560dbc195412d8442095c260824a824f095c11082ab115d032607c8010818f09ec13b81230191025606380210fee0a74265845502ce02540e94121832a065a08fc2b5075904760d383230afe14ea08bc4c1114104460bf81b881f715f42cd40f384ae062c158826681d7076c11d81f881cf05240eb82a681c310ac3e840d38e760f0432740c785aa0a6c10384ca8173088404ec43b0975026e21e85b30f1616c425d406d844e01b2021c46f033a10cc2dc809b0086151c20c409b8b7215642378433033a1e1204bc1a90479024e1688125037900260ae814d001102460d8841e811f062c4664085831a235a040c111010a043203fc2ef050501de36982bf0d7101be22c821506fd01b621e81810371017609683cf07d101461e78790806f12740b5827a802f07540b640118222043403082128017020417d80110c8600dc331815500160ad4036400b802202041f687ef0022005c34c8643006e198c028868101021cd437a86130e3e002c1f684ab087612ec2ec85e5083617b43b785030d6a0c04148822300fe13343fa84c104d21b3c0508380802f004439a800b002e0202028c0810022190c01b866302aa0bec028805d00db1a643ee8089074e044c22484b080bb004439a84ab088212ec2f2876f00161c0a028c0110e6a12ac22084bb0bca1dbc005808107da0c0411787ee806f004400580810e6a1bd4309871f006e12ac21d801902f1005e00b803789c21ce200bc4ab087608ac3bc84ba8023000400880510ea1004600880010102130c047806d006e138415a82fb0cda1a8c0aa82ab0db2049c0448016806f01b402e800b002200dc047808100de138400084ab0e0e189c395866d0d161a8c0aa841b0976109c3af8445076a016c3a1833507e21e92037c08109c201b402e800b002200dc04784ab000202041f686270e5619b4345815500de1d5403b84bb084e11141da805b0e860cd417e87a5016e00ac0894077895617642f285590bda)) (q (ReplayFast.packedGroup 6 0xa44072853f00e2015c074802d012e014c00485ae805b03a4014853f0e7e1a6c02b8713000a1b9c148807d078600b203ec0a100f903a619b81d881cb00a429f805b052203940d8808b0699039602d81b3069100de148827c80530014373874503061cc2013c47d0051002601480090a7e07fa004c027095a015c0658291006e0024076403780ae0a4409684bb0bca1dbc281803701960a4414282bd025a050407287f3102500de05080b5106600da066c15d01d901be11c8822806b01bc26b4029800a1b8406b8029006a1c4c11e81bd077a1c4201ac3b50e2100b60ae80ee8053002c38e40058222056c14880050902053401a80290b9a032c0764029800a1204014802d01d100d6014829102de06e43e7402b85d20a22002c29100520334002811f0e620edc0af80dd0212033c1a2802b0656051c1ac853f07d600d2084c291021200a40668005089e047c0d9842702be037406583470b9a074c0c8853f02361cea08fc02d0e620edc0af8860823706cc39c87350d3211bc23288e30b6617241be848e819b1c4401481c10522202406640dd80b603b206ac3b50e7500a601483b9023606b407480d501ba033c03a80cb021200a41d081b303520ed438885cd005e0d1c1db81d281ab046c0d6814d0522047a014c029023606b4074814d0352042414880d501da1b3406580d100ea06cc38985af005e1cc41a383bd03a50356148805b00ae03543894029823606b40a682910052047e08880ec8053042419e811b035a03a40a681a90522032c06780d101ba0a0403a85af039a00a41248497034503a60a68291023e09ec074411b852208940e1811180ae09a4128410983620a4440481110eca05fa07ac73903060ef4441408d85560232075c0b50bd6094c17882f302a21d8a073c0bd053900de35e86568027022401b835b06c2004c2ce806501d500de07a810901ce0a7c39780f90236018401b429f811201a408780f70b3a00b40fe410981ea0424426429d844220c20b5c43b02d5077602581dc81ab09a442780d48537212c06880090c010a5605b80b50b3907fe1df873a81f7144c3b9840f01f612520b3c2330ae904de15582570bb217942b0876f0a060a6c18083030ffa20cc05181ff02ce04dc01084f085170f14005408d857e023202ec2ab085601720acc15900e90936113818108761194145858d013617642f285db0b9217cc02085410a3e12540df86fb081e0e1c1c28389003e128419185490499084e21d821309750a2e21d858d0427026c2f285db0b92150428f84650302089c0df840f092a234c00f834101f5004607c88fd00220ad434c40118faa022414a82a90022075c109810f00ca018403485cd00ea175409883d084270a2c109429581120e9c008428b822a05620b9c4d30931049e09386ac810303e4040405981a20a3c0af80ed00b209a440f408d82e6023202ec17300b901ee0b9807a807705cc01d407982e601e2143c1730fd509fe0b98552803305cc00c413782e604da022c173008909e60b9882a849b05cc472424182e6197211fc173119508ee0b9888e845305cc2bd421f82e6165210ec1730a29081e0b9850c840b05cc2c841f782e613da05fc173017d07be0b982dc82b70ef40bf4041896e010201fc4b7007d047e149811e828f056c1264117896e045a047c4b7028d0016147800480e70ad4047400980e60022025c4e3009507761f684e6806b0fe401a415d82ba00d20a5c14b0069057e0af803483a70e3c01a41bd87ca00d20aac155006905660ac8034836b138401a418f89b600d20bfc4e50069012e26c84e1009505ce0b98035077a1c7a0b9c17f09ca05ca0bfc18f0c8105ce371817302fd06be0e781b482ff1c7c1da8723035e1c3c396822902fe0fec394417f84421ca4215817f0b72176425d41af877e1c7a0c7c3c10e3d05fe1ba8379082505de25680e108720cfc33d4163848a08e403a40818102084c0864145852204b2046c255044212ec28c817f0bb217942ac876f011a09e2096c0cb0f9104a622788de824b04a40fb40fb86ca0c8c07d838a823f056c1f941118392016c10340918522024410f805b066d03d611d827703de03d408d40b185b211cc41e81968127095c159826680fb088421587c5023d01761fd8221097617642f285b90ede140c02e804505820814180405d858604d41814037829e0a9201ac733006a1ba43c9887f00ba111c43185e50a06150401b82570f0e1a7403e86b90b0e09ac05080ab015e191c33387ed018220fc134407d90c6179428187870bb217b41108815098215842ac861b0dfa0b9408b82d3028e06642368093025a010e12b80b1015e029c0e984ef053d00de01a879300ba1ba443f88630bb6147c2f285030bb2156422387330442186c37e86d30efe191c2c38145016202bc05387610a520e740ee86b904aa01f40218267057607542b380bd0e8e13c401b840c80fb218c2f085130bca15042ec85ed0ab2111c110861b0dfa1c9c1138111037e05dc276850500fa232c447804f037a049426684bd097e154c2338383092901f6113807d043a12520a2c8630bca150428184470f721ae414782df02da1a744538110825b1dac3a34111844e044202ec7330d0a217401a86e910fe1e4c399822100ba11bc0c785d90bca15642f68503025a1ae408b86d3035e08fc3748293028a) (ReplayFast.packedGroup 6 0x12ec2f285030fae06142ed851f0a821dbc2f08613036a03d411783c7106a230c0238049032a03ec23180d5060a036413584a704b20ebc20640d5857a0b2c14186b481a70bec26181dd00161fbc16284c109561bd43098735087604dc25d40cd828a04a2060c0eb00dd01e6089806e80e7111c2208751036a110410b406d878201da031c14501da0332027c0ed0165009e0aa806e8027004c069400f856a003a009c82d11061d4c41680130e1618ac21d804f09d2023401385e50db6140c010807300de055414a8874809f20b43c940278876004c385862b09d202342f286db0a060084039801d811201ba007c2b9001e01ba009c0d300261a343608007076e004c34686c10eb6193c06a80268027034c3a980130d82018c0a5806f003a0aac36d808902120a5408c401d80c6004c03680d70e1618ac39d8185087a08bc110884511b215d42f285db0ede140c2a080790a3e099c2ae83bb119204e40c3825909da013a009c06300de1b04110804b0eb2111c25d85e50a061504069801d0de2054c0258759088e004c36d82570ea6061413580a1018209a403081128297012c3ac801d803a1d4a031c06300db012c3ac40638d8201b415b82b305721bc436d813100c6193a036c221088e12ec2f285030ea6061441b826e803b089c23281810882026c11b85c90922007411084ba803b11940c085e50bb6150428f806d115611840bd801d034d01360268185012501be0378662819f033c24882010406065a037c3bd02b619640c1818f0cdd003e0f1800e800301bc000401380260002075c0eb000105261118000828b058c000414183560002098c16d000103060608000825b078400040c98192000204bc097000102ce059800082530ca40004125838e0002044c0890001048e2f8800080a7014c000411f8baa000208ec5ef0001046e13b8000823320fc000411190160002084c24f00010186030800081ff07c400040f383b60002032c065000103be121800080d301a400040ed83260002074c19100010396122800081c71ce41de80f502fe1bba070c0f50ddd037e0eb800081bb070c0e2805b0345033e105820d032d006e12a82210bb2156440185e50a82140c0ce801b0ed503360f98000817f1aa40038676816312f444f407b872611dc290821e8037061400d807a807b0fec23784b70bb217842dc85ed0a26209c0d0805f066200f42c485850a9a0a1c2478491071208d2027c505009e081c1708834812311943104087822a01da03fc22b087615d203ec25d049501de0c7817f0c9e01d6005863880c70f140bf405f87b21322028c14b02b101162f285db0a06147c13640358d5e001433e4031887600c2007c6e5001e138c39c400f806a000437284dd0e7612ac39a809d0bb6147c47184dd0e7612ac0bf809d0bc2144c2ed851f0bca150421d84650e22184c0078681044e0604126806d02f6124424a81bf081e11cc1c2801f0239003e0e484dd0e7612ac0bf809d0bc2144c2ed851f0bca140c2ec85590876119437a818b006203cc20583190d9e129c1ff800f04d61ad401183b701621cc40f481af042a11ac0ca8643091e124414e8083017d00f623783310b12161401e87e50922020c1c2821d05b6090201ec45f08ce0f6c2648204806b00d4372400f851a003c16f8118806b0f0c0bf40318316103a000c0010d26056c34c40018d3200c400086a50fb2063a00bc55904aa0a740cb8123040e07dc2a184ed010a005a018c6a30d320f0400584d90d490086281876f056e00641b582c70592011200dc01b004206ea006c491001a123a017c26103c900a601e884a801f05a40a4821111e10036041827880130edc0064007800e03441d58009001e0a44003808701c620240d884ad09aa0a6a007c009000e034414880ed00b6015c40481ad0362003c03a40278012001c0688291101206b40d8800d0c0201d406e800f8262003c434400d80ae0332004c819000f00143738007056a00a414880050dce001c15586d10f92033c00481450b5e14fc177869b0bfa017c0c981fc8013001c01480050dce0a440d4807f00fa1b44156869a800f00a400286e705221cfc0048319000e06a40b0807f0da200341fd842b004e07d40ba87b2804f1cfc00682910052001c0d4807f0da201f434d80e90e85003600381a900fa1a6c0148291025e164c39f80050dce02443a1822b08760392003c009052200a400385bf04ea00bc0b08031038603bc1328282800f00240d8800706321cfc0c5822101c1001e00483190e7e00a400286e705221a6c00680cb025a16fc29f82850da206c412283fb000e0db40138175038205cc06f87b2800f001c195402786b6018c092400d8d360024014829102c200c413a800d038617c40b1825f0511003634d802902c20024017829100de003433281df01dd003634d802902c200343a181b101fe009c016c2ef05460a940288034804f06c4368873f0852001437386f90c2e0174119822100ba04f42ba400d8522091c0068129004d0026004802d0e86113c23f402d8e7e00b434d846502e201da074c257041d01de002802d11d61a6c373873f0012109c0d8807701cb0af40fd846b07de173c3b78300805b00b40d8807d80520a442df81610a7e04bc2f880970b5d00b63bb84870012068c02d836300520d1c0e9853e801300a426180050dce))) (q (q (ReplayFast.packedGroup 6 0xc26087a905a6205404782d7005a098c035804308061f0a011c00702fe00340138022801b05fc006401f81de019a006c01f000e000430686dd003212ac03080310cee02bc02a843b0b1a17642f285db0bc216e42f685030b42147c289803504aa1ee40cd88b500920ed401c86e700b201141ca804b073e00bc20380250019016600384ab00c212fc1c984050495012e1ca839f077e0c6410a86e08093001c00080610032007c0188055087616342f28503015e00d40cd8255116a1dc43dc85e10a26176c2ec85ed0c1a1b7425583d307aa04040178045072a026405e80c50dce0efc287404580c205f4003808509da09fc143846d01621c242478083047500be12a85ed0b72018421d80070002183436e801909560fec2378829034201141ca802f013212f40618273018a08a42d284ce808b01841fd817d0006001c042827f0a8a0a1c25e81d100d100d6003800100c60062018c01f000e000430686dd0032018422080af030a0efc02a86e110c61f0c2ec85e50bb61aa42dc85030a3e09ac253825904b6061c27d8589076a1b9c19880d1104e0752015c00700c209fc27680b10e1208c411d401f800e008c00c400d8006001c03083fb08de0684006401380f201440238044801f038c1de84e3003100260e481ae8007000c030804b000e12ac1df848700ca002425d400380e6012c003848700ca12ac03084650316000c113809b0972084c2e485e50bb60f0401885410a3e012441a802b11a6007c0f3400380060184009804a801317942ed85030a3e003c0b5400380e6000c0038001078201dc00480350dc1002600383c100ee0004004807500b200143e04075800e018c011c3c100e90026030804b02fe0022001c0610316012c003848700ca12ac12a84bb0bca140c133800f00c2012c24380650316119400384ab0976176c28f840b07fe1f0c01580230bb215642f08513019e112c12a8803043202ac05383b5000613cc29d851d034a031a039c04b00c20ef4009c00f002501c623584c7024207aa037c441110901ae260807c80a717b42ac808f00a61ea2034c47508ad00860ca80208097012c071401b830a17942a085d90b7211040bb801a80cf0724083401180221a02009c221013a17942ed85030a3e05aa003c013000d004600286b4800f0044221800700210196030843b01c5018e1da80be80c30184375800700c21bac000801080c3085c0bf404d844201343b484b880bb17b42b082d30129015e1da88050dcd01560da86ee80a70f5c05e81ec808b00dc2dd403b808a00ec2dd4051821a01ba027c06100dd011e032806e808b02dc037403f82a601ba01dc0b500dd00de07b806e8027137400940338966049a018c43d012100b6188807a80571194018402585b600fa010c28f005500060c1800080330004372400980121aa200ac001000e060c008c18f0025002e05680a504fd001e1de800185f6001c0008735001310ec11082b502f212ea000c73505f60044000803b01c200240378681045e190c0058013002a03ac04485cd074e0204032802103be019c2e98019029214042f088d08043037c3e94019823e174c150814902220da435a40158d021b3c110806b0ed22112004c0010d020bec01d80e1045e03f439a800b0026002436782af031e04fc1108574801308bc00586f50c260a641108185056e211428c85750bca04f409a8541003207bc10488c280030bec000800780760382000c7350022190c00a80070016004c24380090d6a0084000806f090e10ac256800b00261bd430984bb0bca1dbc15b836b00ba00b43674021852203a40d48025025e0512000c2910b9a0e9c02a80ed00ca0004019803703be03940298249068a068a004c00708561bd430984e90bca023401086cf00de0224023400788560bec01d80e1000e011435a40078016004c14880070196002429f403b8016136400940158022190c39a800b00260bec00a8711087e00ec35a804f008a0142027c2fb009e014602580e0809f004432187350016004c01d86b5002a1c4421f86f50c2613a404685e50d9e00840a0806f008f17341d3806501760332022c4e90bca002c00986f50c26023401080c10d9d00ee14881b10a7e16fc03880570246025c2e640158016004c02d81c9002a1ad414881b10a7e03940e5401585f6012c07084e90bca10ec00580130dea184c04680210d9e01bc0a083a701d6173403280ed009e02ec04f81df00c6042c07c811e8023002c00983c5031d002e0058011056a0bec14581b501c212ac39a843b0172062c232807f01b60112008c01100de0bec14581b501c212ac37a861300161cd409d80a908760adc0b3803a8023034c36782fb051606d407080470d0212ac39a843b0976179428180d9002201a409680b3028a014400a401181a61b3c14582fb036a038405184ab0e6a10ec25d85e50ede004404480470d021bd4309811f00e5004606986cf00220dc447e40a381a61b3c023868100161cd405c85e50a06036430986f504360354119812d0ba603240508011007702e42f285030ede00ec051808504dd0366005817501d203b40c480d900de03dc15480df01fe014408740d9856e02a413740d581e60494074807385460aa415e812b00320514037812901ee0622024c36506ce103a023c4c30016035c39a81b705f60a5c0ee80730956) (ReplayFast.packedGroup 4 0x179415e854100260c2a006c0210c860024030842b0002001c259800305f6008401f86130d6a0edc25d85d9003616e4340800f10520a4c271811d026600f40ca86cf067a053c0d1804f0116051a004c0210002018400484e3010e00fc14780050d021ce411084b90bca1504009830b05ce0ba41db873100522142004c4e300ca000400384ab0006008432186b5007e0edc398800d09761a042ec811d0ab20af40cb819500121c4400ec3c30001003603080210d6a000403785e50a0617641db87310c861dac0508851007e000c010800700a61b3c00e800c804706640008061047e13c4143816480430ef400040138006018410d811b0042230a006c07900a2011c01b85cc800300040bf801880030034036802702fe008c003800100aa000c00986c304ae01840c280070882218c2f285db0a06147c0128157073a09aa012c00300261b0c003806110c617642ed851f0bca140c26080d70c1a1b7422084ab08c611740c28257004a09ac35480a1014e215c1cc805101e210dc1cd827f00ae0f5c1e6402382fe008c1e0803500ed008e003800102fe0154030843b0b1a17642f68559001a19dc0018023078201dc00986c30266023c08b83bf076a1b8403886e68027007401d8012804b018422e8463000e10ec2c685d90bda15842ac85db0956)) (q (ReplayFast.packedGroup 3 0x118c0ba800b0f8500360108255000e00041db87310c2600642558061000a000c271873900ca027400685d90bca176c2f185e10ab217b4281851f0b56144c00981850efa01043b5870d015a02940818105003a1c440e7801f07ee0e141c48017033208fc01582db0285007e000800707ae0f641ee83a90046039a009c02100020edc39880090d02214401080190006016c00f81cf039208b2006c007095612ec2f285030bb2095400280030566024c02e818c8013045400040058042006401086f5000a0f14000400580420024006864304e2001c2598003004200fc147813109c600140fc873900221b3c26084bb0066) (ReplayFast.packedGroup 2 0x21002a1bd4002802100060184004801900021ad400881310099000601086130032002406b8001000e12ac030800500060edc006842b097617642f0801b0b7217b4289800f0d0220a4243846f007a03bc1498195033e017c21880dd08ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292862 : (runProg 6 (evenMask 217) (s2292862,get4 s2292862 0) p2292862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  intro h26 h28 h44 h60 h122 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u122 Z3195 122) 126) 128)
  have u110 := (R u128 (R u126 (R u122 Z3196 122) 126) 128)
  have u94 := (R u128 (R u126 (R u122 Z3197 122) 126) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292862 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1135 7),Z2511,Z3900⟩,⟨(R u7 Z343 7),(R Z1388 u89 89),Z2855,(R Z3990 u106 106)⟩,⟨Z662,(R (R Z1628 u28 28) u64 64),Z3335,(R Z4091 u114 114)⟩,⟨Z877,Z2011,Z3641,Z877⟩⟩,⟨⟨(R u1 Z43 1),Z1189,(R (R Z2644 u113 113) u123 123),(R Z3928 u114 114)⟩,⟨Z440,(R (R Z1494 u89 89) u94 94),(R u57 Z2923 57),Z4012⟩,⟨(R u7 Z720 7),Z1732,Z3430,(R Z4115 u106 106)⟩,⟨Z935,Z2170,Z3708,Z935⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1215,(R u60 Z2662 60),Z3949⟩,⟨Z499,Z1555,(R u57 Z3118 57),Z4049⟩,⟨Z775,Z1831,Z3515,Z4142⟩,⟨Z1000,(R u60 (R u44 Z2239 44) 60),Z3821,Z1000⟩⟩,⟨⟨Z287,(R u57 Z1251 57),Z2760,Z3969⟩,⟨Z578,Z1581,(R u128 (R u126 Z3304 126) 128),Z4067⟩,⟨Z808,(R u101 Z1901 101),Z3589,Z808⟩,⟨(R Z1075 u69 69),Z2401,Z3862,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1146 7),(R Z2562 u58 58),Z3907⟩,⟨(R u71 Z366 71),(R Z1392 u123 123),Z2863,Z3994⟩,⟨Z680,(R u128 Z1641 128),Z3359,Z4096⟩,⟨(R u26 Z881 26),Z2031,Z3651,(R u26 Z881 26)⟩⟩,⟨⟨(R u65 Z66 65),Z1196,Z2648,Z3932⟩,⟨(R u26 Z452 26),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R u57 Z2929 57) u58 58),Z4035⟩,⟨(R u71 Z742 71),(R (R Z1762 u106 106) u114 114),Z3469,(R Z4120 u114 114)⟩,⟨Z945,(R (R Z2218 u105 105) u108 108),Z3757,Z945⟩⟩,⟨⟨Z158,Z1222,Z2679,(R Z3954 u114 114)⟩,⟨Z515,Z1559,(R Z3232 u64 64),Z4053⟩,⟨Z787,(R Z1868 u108 108),Z3534,Z4148⟩,⟨Z1020,Z2276,Z3828,Z1020⟩⟩,⟨⟨Z293,(R (R (R u26 Z1311 26) u28 28) u58 58),(R Z2778 u62 62),(R Z3974 u114 114)⟩,⟨(R Z595 u108 108),Z1585,Z3317,Z4072⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),Z3602,(R u1 Z823 1)⟩,⟨Z1094,Z2430,Z3868,Z1094⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),Z2594,Z3916⟩,⟨Z386,Z1428,(R Z2881 u64 64),Z4001⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 (R u1 Z1677 1) 37),Z3386,(R Z4105 u106 106)⟩,⟨Z891,(R u57 Z2067 57),Z3665,Z891⟩⟩,⟨⟨(R u65 Z71 65),Z1201,Z2653,Z3940⟩,⟨(R u26 Z460 26),(R u26 Z1505 26),(R u60 (R u57 Z3003 57) 60),Z4039⟩,⟨(R u71 Z751 71),Z1787,Z3475,(R Z4132 u106 106)⟩,⟨Z952,(R (R Z2222 u105 105) u123 123),Z3776,Z952⟩⟩,⟨⟨Z178,Z1232,(R (R Z2694 u114 114) u124 124),Z3960⟩,⟨Z529,Z1565,(R Z3236 u64 64),Z4057⟩,⟨Z795,(R u37 Z1882 37),Z3564,(R Z4154 u114 114)⟩,⟨(R Z1044 u5 5),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3833,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z320 71),Z1341,Z2813,Z3980⟩,⟨Z599,Z1594,Z3322,Z4078⟩,⟨(R u65 Z849 65),(R (R Z1957 u110 110) u118 118),Z3615,(R u65 Z849 65)⟩,⟨Z1108,Z2444,Z3882,Z1108⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1175 71),Z2619,Z3924⟩,⟨Z410,Z1447,(R Z2908 u118 118),(R Z4008 u106 106)⟩,⟨(R u7 Z710 7),Z1712,Z3412,Z4109⟩,⟨Z919,Z2126,Z3689,Z919⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1209,Z2657,Z3945⟩,⟨(R (R Z490 u90 90) u106 106),(R u26 Z1517 26),(R u57 Z3014 57),Z4043⟩,⟨Z768,Z1814,Z3501,(R Z4136 u106 106)⟩,⟨(R Z992 u28 28),(R u60 (R u44 Z2231 44) 60),Z3784,(R Z992 u28 28)⟩⟩,⟨⟨Z185,(R u57 (R u26 Z1244 26) 57),(R u101 Z2742 101),Z3965⟩,⟨Z557,Z1571,(R u128 (R u126 Z3292 126) 128),Z4061⟩,⟨Z799,(R u101 Z1891 101),Z3572,Z4164⟩,⟨Z1054,Z2385,Z3858,Z1054⟩⟩,⟨⟨(R u7 Z339 7),(R Z1364 u28 28),Z2829,Z3985⟩,⟨Z635,Z1604,Z3326,Z4087⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1974 7) 37),Z3632,(R u26 Z866 26)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z2483 u108 108) u110 110),Z3896,(R (R Z1126 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1137 7),Z2548,Z3901⟩,⟨(R u7 Z344 7),(R (R Z1389 u89 89) u123 123),Z2856,Z3991⟩,⟨Z664,(R (R Z1629 u28 28) u64 64),Z3339,(R Z4092 u114 114)⟩,⟨(R u26 Z878 26),Z2023,Z3644,(R u26 Z878 26)⟩⟩,⟨⟨(R u1 Z44 1),Z1191,(R Z2645 u123 123),Z3929⟩,⟨(R u26 Z443 26),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 Z2925 57),Z4013⟩,⟨(R u7 Z722 7),Z1734,Z3443,Z4116⟩,⟨Z938,(R u44 Z2175 44),Z3733,Z938⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1219,Z2663,(R Z3951 u106 106)⟩,⟨Z505,Z1556,Z3211,Z4050⟩,⟨Z778,Z1841,Z3519,Z4143⟩,⟨Z1017,(R u60 (R u44 Z2240 44) 60),Z3823,Z1017⟩⟩,⟨⟨Z289,(R u57 Z1253 57),Z2765,(R Z3971 u106 106)⟩,⟨Z583,Z1582,(R u128 (R u126 Z3305 126) 128),Z4068⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),Z3591,Z811⟩,⟨Z1076,Z2404,Z3863,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1148 7),(R Z2563 u58 58),Z3908⟩,⟨(R u71 Z367 71),(R (R Z1393 u89 89) u123 123),Z2866,Z3995⟩,⟨(R Z699 u94 94),(R Z1653 u94 94),Z3382,Z4101⟩,⟨(R u26 Z882 26),Z2033,Z3658,(R u26 Z882 26)⟩⟩,⟨⟨(R u65 Z68 65),Z1197,(R u60 Z2649 60),Z3937⟩,⟨(R u26 Z456 26),(R u26 Z1501 26),(R u60 (R u57 Z3000 57) 60),Z4036⟩,⟨(R u71 Z745 71),(R (R Z1763 u106 106) u114 114),Z3470,Z4124⟩,⟨Z947,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3762,Z947⟩⟩,⟨⟨Z160,Z1224,Z2680,Z3955⟩,⟨Z522,Z1560,(R Z3233 u64 64),Z4054⟩,⟨Z788,(R Z1869 u108 108),Z3545,Z4149⟩,⟨Z1021,(R u37 Z2291 37),Z3829,Z1021⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2806,Z3975⟩,⟨(R Z596 u108 108),Z1590,Z3318,(R Z4073 u114 114)⟩,⟨(R u1 Z827 1),Z1931,Z3610,(R u1 Z827 1)⟩,⟨Z1097,Z2434,Z3875,Z1097⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1169 71),Z2615,(R Z3921 u106 106)⟩,⟨(R u1 Z389 1),Z1437,(R Z2884 u64 64),Z4002⟩,⟨(R (R Z704 u94 94) u110 110),(R u37 (R u1 Z1678 1) 37),Z3388,Z4106⟩,⟨Z902,(R u57 Z2070 57),Z3666,Z902⟩⟩,⟨⟨Z87,Z1202,Z2654,Z3941⟩,⟨Z462,(R u26 Z1506 26),(R u57 Z3010 57),Z4040⟩,⟨Z758,Z1791,Z3477,(R Z4133 u106 106)⟩,⟨Z954,(R u44 Z2225 44),Z3778,Z954⟩⟩,⟨⟨Z179,Z1233,Z2700,Z3961⟩,⟨Z535,Z1566,(R u128 Z3246 128),Z4058⟩,⟨Z796,(R u37 Z1883 37),Z3566,(R Z4157 u114 114)⟩,⟨(R Z1046 u5 5),Z2336,Z3835,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z321 71),Z1358,Z2815,Z3982⟩,⟨(R Z621 u5 5),Z1595,Z3323,Z4080⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1962 7) 37),Z3616,(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1123 u94 94),(R u44 Z2448 44),Z3883,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,(R (R Z2641 u113 113) u123 123),Z3925⟩,⟨(R u65 Z418 65),Z1469,(R u57 Z2919 57),Z4009⟩,⟨(R u7 Z713 7),Z1726,Z3424,Z4110⟩,⟨Z922,(R u44 Z2130 44),Z3691,Z922⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1210,(R u60 Z2658 60),Z3946⟩,⟨(R (R Z491 u90 90) u106 106),(R Z1524 u62 62),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R Z4044 u114 114)⟩,⟨Z770,Z1817,Z3505,(R Z4139 u106 106)⟩,⟨(R Z994 u28 28),(R u44 Z2234 44),Z3803,(R Z994 u28 28)⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1245 26) 57),(R (R (R Z2748 u113 113) u118 118) u125 125),Z3966⟩,⟨(R u44 Z559 44),Z1572,(R u128 (R u126 Z3293 126) 128),Z4064⟩,⟨Z801,(R u101 Z1892 101),Z3574,Z801⟩,⟨Z1058,Z2388,Z3859,Z1058⟩⟩,⟨⟨(R u7 Z340 7),(R Z1365 u28 28),Z2832,Z3986⟩,⟨(R Z647 u69 69),Z1606,Z3327,Z4088⟩,⟨Z868,(R u101 (R u71 Z1997 71) 101),Z3633,Z868⟩,⟨(R (R Z1127 u94 94) u118 118),(R u57 Z2490 57),Z3897,(R (R Z1127 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1139 7),Z2551,Z3905⟩,⟨(R u71 Z362 71),(R (R Z1390 u89 89) u123 123),Z2857,Z3992⟩,⟨Z671,(R (R Z1631 u28 28) u64 64),Z3352,Z4094⟩,⟨(R u26 Z879 26),Z2025,Z3645,(R u26 Z879 26)⟩⟩,⟨⟨(R u1 Z45 1),Z1193,(R (R Z2646 u113 113) u123 123),Z3930⟩,⟨(R u26 Z446 26),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z2926 57),Z4016⟩,⟨(R u7 Z723 7),Z1736,Z3445,Z4117⟩,⟨Z940,Z2188,Z3752,Z940⟩⟩,⟨⟨Z141,Z1220,(R u60 Z2664 60),Z3952⟩,⟨Z509,Z1557,Z3225,Z4051⟩,⟨Z780,Z1856,Z3521,Z4146⟩,⟨Z1018,(R u60 (R u44 Z2242 44) 60),Z3824,Z1018⟩⟩,⟨⟨Z290,(R u26 Z1305 26),Z2766,Z3972⟩,⟨Z593,Z1583,(R u128 (R u126 Z3306 126) 128),(R Z4070 u106 106)⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),Z3596,(R u1 Z814 1)⟩,⟨Z1088,Z2414,Z3864,Z1088⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1149 7),(R Z2565 u58 58),Z3909⟩,⟨(R u71 Z368 71),Z1425,Z2869,Z3998⟩,⟨(R (R Z701 u94 94) u110 110),(R u37 (R u1 Z1666 1) 37),Z3384,Z4102⟩,⟨(R u26 Z884 26),Z2054,Z3661,(R u26 Z884 26)⟩⟩,⟨⟨(R u65 Z69 65),Z1199,Z2651,Z3938⟩,⟨(R u26 Z457 26),Z1502,(R u60 (R u57 Z3001 57) 60),Z4037⟩,⟨(R u71 Z746 71),Z1765,Z3471,Z4130⟩,⟨Z948,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3763,Z948⟩⟩,⟨⟨Z162,Z1225,Z2683,Z3956⟩,⟨Z523,Z1562,(R Z3234 u64 64),Z4055⟩,⟨Z790,(R Z1870 u108 108),Z3551,Z4152⟩,⟨Z1022,Z2299,Z3830,Z1022⟩⟩,⟨⟨(R u7 Z314 7),(R (R u26 Z1313 26) u58 58),Z2808,Z3976⟩,⟨(R Z597 u108 108),Z1591,Z3319,Z4074⟩,⟨Z833,(R u101 Z1932 101),Z3613,Z833⟩,⟨Z1098,Z2435,Z3880,Z1098⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1171 71),Z2616,(R Z3922 u106 106)⟩,⟨(R u1 Z392 1),(R (R Z1442 u90 90) u124 124),(R Z2885 u64 64),Z4003⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z3390,Z4107⟩,⟨Z917,(R u57 Z2074 57),Z3670,Z917⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1203,(R u60 Z2655 60),Z3943⟩,⟨Z467,(R u26 Z1511 26),(R u57 Z3011 57),(R Z4041 u106 106)⟩,⟨Z761,Z1799,Z3495,(R (R Z4134 u106 106) u114 114)⟩,⟨Z966,(R u60 (R u44 Z2226 44) 60),Z3780,Z966⟩⟩,⟨⟨Z181,(R u57 (R u26 Z1239 26) 57),(R u37 Z2716 37),Z3963⟩,⟨Z538,Z1568,(R u128 Z3247 128),(R Z4059 u114 114)⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),Z3568,Z4158⟩,⟨(R Z1047 u5 5),Z2347,Z3837,(R Z1047 u5 5)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1362 u28 28),Z2817,Z3983⟩,⟨Z628,Z1597,Z3324,(R Z4085 u106 106)⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),Z3619,Z864⟩,⟨(R (R Z1124 u94 94) u118 118),(R u44 Z2453 44),Z3886,(R (R Z1124 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1184,(R (R Z2642 u113 113) u123 123),Z3926⟩,⟨(R u65 Z424 65),Z1470,(R u57 Z2920 57),Z4010⟩,⟨(R u7 Z714 7),Z1728,Z3427,Z4113⟩,⟨Z926,(R u44 Z2132 44),Z3692,Z926⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1212,Z2660,Z3947⟩,⟨Z493,Z1553,(R u57 Z3116 57),Z4045⟩,⟨Z772,Z1818,Z3506,Z4140⟩,⟨(R Z995 u28 28),(R u60 (R u44 Z2235 44) 60),Z3811,(R Z995 u28 28)⟩⟩,⟨⟨Z247,(R u57 Z1248 57),Z2754,Z3967⟩,⟨Z574,Z1579,(R u128 (R u126 Z3294 126) 128),Z4065⟩,⟨Z802,(R u101 Z1898 101),Z3575,Z802⟩,⟨Z1060,Z2392,Z3860,Z1060⟩⟩,⟨⟨(R u7 Z341 7),(R Z1366 u28 28),Z2837,Z3987⟩,⟨(R Z651 u69 69),Z1608,Z3328,Z4089⟩,⟨(R u26 Z873 26),(R u101 (R u71 Z1999 71) 101),Z3635,(R u26 Z873 26)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 Z2493 57),Z3898,(R (R Z1128 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1145 7),Z2560,Z3906⟩,⟨(R u71 Z365 71),(R (R Z1391 u89 89) u123 123),Z2859,(R Z3993 u114 114)⟩,⟨Z679,(R (R Z1632 u28 28) u64 64),Z3353,Z4095⟩,⟨Z880,Z2028,Z3649,Z880⟩⟩,⟨⟨(R u65 Z63 65),Z1195,Z2647,Z3931⟩,⟨(R u26 Z450 26),(R (R Z1497 u94 94) u125 125),(R u57 Z2927 57),Z4034⟩,⟨(R u71 Z739 71),Z1751,Z3447,Z4118⟩,⟨Z943,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3756,Z943⟩⟩,⟨⟨Z155,Z1221,(R u60 Z2665 60),Z3953⟩,⟨Z512,Z1558,Z3231,Z4052⟩,⟨Z785,(R Z1866 u108 108),Z3524,(R Z4147 u114 114)⟩,⟨Z1019,(R u60 (R u44 Z2243 44) 60),Z3825,Z1019⟩⟩,⟨⟨Z291,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2769,Z3973⟩,⟨(R Z594 u108 108),Z1584,(R u128 (R Z3315 u124 124) 128),Z4071⟩,⟨(R u1 Z817 1),(R u37 Z1908 37),Z3601,(R u1 Z817 1)⟩,⟨Z1089,Z2420,Z3866,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1163 71),(R Z2567 u58 58),Z3910⟩,⟨(R u71 Z370 71),Z1426,(R Z2880 u64 64),Z4000⟩,⟨(R (R Z702 u94 94) u110 110),(R u37 (R u1 Z1672 1) 37),Z3385,Z4103⟩,⟨Z887,Z2055,Z3663,Z887⟩⟩,⟨⟨(R u65 Z70 65),Z1200,(R u60 Z2652 60),Z3939⟩,⟨(R u26 Z459 26),Z1503,(R u60 (R u57 Z3002 57) 60),Z4038⟩,⟨(R u71 Z748 71),Z1773,Z3472,Z4131⟩,⟨Z950,(R (R Z2221 u108 108) u123 123),Z3773,Z950⟩⟩,⟨⟨Z163,Z1227,Z2692,Z3959⟩,⟨Z525,Z1563,(R Z3235 u64 64),(R Z4056 u106 106)⟩,⟨Z791,(R u37 Z1874 37),Z3563,(R Z4153 u114 114)⟩,⟨Z1023,(R u101 Z2317 101),Z3832,Z1023⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R u26 Z1314 26) u28 28) u58 58),Z2811,Z3979⟩,⟨(R Z598 u108 108),Z1592,Z3321,Z4075⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),Z3614,(R u65 Z840 65)⟩,⟨Z1105,(R u44 Z2442 44),Z3881,Z1105⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1172 71),Z2618,Z3923⟩,⟨(R u1 Z398 1),(R (R Z1446 u90 90) u124 124),(R u128 Z2902 128),Z4005⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),Z3403,(R Z4108 u114 114)⟩,⟨Z918,(R u44 Z2121 44),Z3675,Z918⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1205,(R u60 Z2656 60),Z3944⟩,⟨Z477,(R u26 Z1512 26),(R u57 Z3012 57),Z4042⟩,⟨Z764,Z1813,Z3500,(R Z4135 u106 106)⟩,⟨Z970,(R u60 (R u44 Z2229 44) 60),Z3783,Z970⟩⟩,⟨⟨Z184,(R u57 (R u26 Z1242 26) 57),Z2722,Z3964⟩,⟨Z546,Z1569,(R (R Z3263 u123 123) u125 125),Z4060⟩,⟨Z798,(R u101 Z1890 101),Z3570,Z4161⟩,⟨Z1051,Z2382,Z3854,Z1051⟩⟩,⟨⟨Z334,(R Z1363 u28 28),Z2824,Z3984⟩,⟨Z631,Z1598,Z3325,(R Z4086 u106 106)⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),Z3620,Z865⟩,⟨(R Z1125 u118 118),(R Z2459 u64 64),Z3895,(R Z1125 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1187,(R Z2643 u113 113),(R Z3927 u114 114)⟩,⟨(R (R Z436 u89 89) u105 105),Z1473,(R u57 Z2922 57),(R Z4011 u114 114)⟩,⟨(R u7 Z716 7),Z1729,Z3428,(R Z4114 u106 106)⟩,⟨Z932,(R Z2142 u58 58),Z3696,Z932⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1213,(R u60 Z2661 60),Z3948⟩,⟨Z496,Z1554,(R u57 Z3117 57),Z4046⟩,⟨Z774,Z1822,Z3512,(R Z4141 u114 114)⟩,⟨(R Z996 u28 28),(R u60 (R u44 Z2237 44) 60),Z3820,(R Z996 u28 28)⟩⟩,⟨⟨Z285,(R u57 Z1250 57),Z2757,Z3968⟩,⟨Z575,Z1580,(R u128 Z3300 128),Z4066⟩,⟨Z803,(R u101 Z1899 101),Z3577,Z803⟩,⟨Z1064,Z2394,Z3861,Z1064⟩⟩,⟨⟨(R u7 Z342 7),Z1384,Z2843,Z3988⟩,⟨Z652,Z1614,Z3333,Z4090⟩,⟨(R u26 Z875 26),(R u101 (R u71 Z2000 71) 101),Z3639,(R u26 Z875 26)⟩,⟨(R u7 Z1132 7),(R u57 Z2497 57),Z3899,(R u7 Z1132 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292862 ok2292862)
