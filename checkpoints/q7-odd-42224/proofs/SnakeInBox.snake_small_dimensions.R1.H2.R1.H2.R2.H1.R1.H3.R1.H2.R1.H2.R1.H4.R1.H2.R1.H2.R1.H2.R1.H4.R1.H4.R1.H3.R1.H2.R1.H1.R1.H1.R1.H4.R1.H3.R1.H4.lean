import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2395906 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (lf 12013854883) (lf 15369543813) (lf 7047258153)) (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (lf 128105521160359) (lf 5704933395) (lf 2007219)) (node (node (lf 954848893111279748) (lf 15301640244) (lf 954848893111279748) (lf 954848893111279748)) (lf 12550856883) (lf 14564368537) (lf 140204578824415)) (node (node (lf 51131384569883) (lf 126458870415456) (lf 51131384569883) (lf 51131384569883)) (lf 16980091067) (lf 8265145767599913156766) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (lf 55528894341157) (lf 15637979273) (lf 16040943787)) (node (node (lf 3288604689) (lf 13087506460) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 12544200349672429731860) (lf 1040503)) (node (node (lf 118209782161559) (lf 12482895930) (lf 118209782161559) (lf 118209782161559)) (lf 11437512784544503578662) (lf 1810525) (lf 3227907)) (node (lf 8117414157133615890572) (lf 69823216672799) (lf 1013431976714764448) (lf 3359035))) (node (node (node (lf 188423) (lf 11274616839) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 1925339) (lf 16980222125)) (node (node (lf 10403111059) (lf 11274936360) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 103367511432038939215151174) (lf 206716105719896)) (node (node (lf 88520954929289) (lf 15302418532) (lf 88520954929289) (lf 88520954929289)) (lf 12416639145) (lf 121510733455517) (lf 3162383)) (node (lf 14966579351) (lf 140200551833759) (lf 15772442787) (lf 3260747))) (node (node (node (lf 11342520453) (lf 15033171975) (lf 11342520453) (lf 11342520453)) (lf 127005875364007) (lf 909391) (lf 1958097)) (node (node (lf 46731190509573) (lf 116559775957036) (lf 46731190509573) (lf 46731190509573)) (lf 16040452263) (lf 6510288983) (lf 16846250171)) (node (node (lf 10404368998033204142098) (lf 16912449615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224218816401005428890) (lf 9298154428528259072156) (lf 3522841)) (node (lf 123705863938201) (lf 1614019) (lf 57731273252903) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 1630279) (lf 1908967)) (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (lf 1044936279962468516) (lf 14430150867) (lf 2023603)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 6241869907) (lf 1148555360443678942)) (node (node (lf 88521223397525) (lf 138553766936676) (lf 88521223397525) (lf 88521223397525)) (lf 12684992669) (lf 53332690051105) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 95119098552483) (lf 1044949476048404616) (lf 16980467941)) (node (node (lf 10805715081) (lf 117658213859356) (lf 10805715081) (lf 10805715081)) (lf 102816082649251) (lf 119311307530437) (lf 8523800631)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091763) (lf 53332555767885) (lf 3293443)) (node (lf 2080595991) (lf 12819325087) (lf 1859683) (lf 3211583))) (node (node (node (lf 1237127) (lf 425991) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 5167947789) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 123156577386536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846771849111306380) (lf 122610110881991) (lf 8523833451)) (node (node (lf 119307280490633) (lf 17046683715) (lf 119307280490633) (lf 119307280490633)) (lf 101717040758936) (lf 123709890928797) (lf 3293455)) (node (lf 18144022470681) (lf 12819308705) (lf 57731139264549) (lf 3391829))) (node (node (node (lf 11342651529) (lf 15435874311) (lf 11342651529) (lf 11342651529)) (lf 8486322024707295297670) (lf 1958095) (lf 974899)) (node (node (lf 83418980732527781374738436) (lf 126455380754476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941055115281) (lf 53332287332377) (lf 8389615677)) (node (node (lf 102814874558611) (lf 117661971955796) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 105784551419033653416149022) (lf 3326235)) (node (lf 10805780625) (lf 1613893) (lf 108203214782563847118569510) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 55528894275619) (lf 8486466157489704943750) (lf 15638241449)) (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 1044936279962452104) (lf 14430134419) (lf 1859795)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136125460) (lf 14967087323) (lf 1148553160883421374)) (node (node (lf 121506572181645) (lf 139654889193596) (lf 121506572181645) (lf 121506572181645)) (lf 1135011022429847708) (lf 106389051217826615441096736) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 12175328519692063703106) (lf 1876173)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (lf 1053944579064430763) (lf 9003002018649834406036) (lf 17114783959)) (node (node (lf 48929945346069) (lf 139650460008506) (lf 48929945346069) (lf 48929945346069)) (lf 105015642841255) (lf 51132995575837) (lf 3449251)) (node (lf 10805829787) (lf 17114325175) (lf 7181492323) (lf 3547567))) (node (node (node (lf 13745036271621) (lf 12483354682) (lf 13745036271621) (lf 13745036271621)) (lf 100616656707747) (lf 14832738501) (lf 17114718439)) (node (node (lf 46731190509587) (lf 139649252048936) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 9076798002144061571222) (lf 8255135803)) (node (node (lf 7969822190145161576596) (lf 14362001487) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3178773)) (node (lf 10625756950164884652048) (lf 104466222612640) (lf 13134550210374361710628) (lf 3539285))) (node (node (node (lf 24740957888517) (lf 17046683655) (lf 24740957888517) (lf 24740957888517)) (lf 57727112224777) (lf 15101206733) (lf 811091)) (node (node (lf 86321931657349) (lf 12482723892) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 123709622509781) (lf 16980549821)) (node (node (lf 120409073868947) (lf 138552693194836) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 140202833862875) (lf 3309861)) (node (lf 8264866511433774596240) (lf 55531042021381) (lf 8781695141208057757862) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 15638077639) (lf 13355992209000575549482)) (node (node (lf 1140957193) (lf 10469408796) (lf 1140957193) (lf 1140957193)) (lf 32438613270563) (lf 51132995625029) (lf 16980549861)) (node (node (lf 100615582834835) (lf 126456051843126) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 14967070931) (lf 1040481)) (node (lf 8117288054694580748428) (lf 69823216705591) (lf 123710025113761) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (lf 1026913085091496068) (lf 1925325) (lf 1679533)) (node (node (lf 82814444134824463330082835) (lf 100066832859176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068316686594672508964) (lf 1761367) (lf 16577650871)) (node (node (lf 10330573015638421454856) (lf 14362894422) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9076653869361651925142) (lf 123709890978005) (lf 3178761)) (node (lf 10671579287) (lf 140200551866551) (lf 15772459235) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 14227767303) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005875314855) (lf 14832738445) (lf 140203773485231)) (node (node (lf 46731190542357) (lf 11543273516) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 1777753) (lf 16980598971)) (node (node (lf 1269787) (lf 15301640271) (lf 1269787) (lf 1269787)) (lf 7010609527555859234970) (lf 9298167940976811344076) (lf 3326231)) (node (lf 123705863954585) (lf 565315) (lf 15369543845) (lf 3539287))) (node (node (node (lf 112710479126669) (lf 94568200896536) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929608) (lf 1712273) (lf 2023669)) (node (node (lf 702645114753925252) (lf 1695796) (lf 702645114753925252) (lf 702645114753925252)) (lf 3691405347) (lf 123709622509721) (lf 8523735103)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 68723570745373) (lf 140202833862815) (lf 3408169)) (node (lf 11208532131) (lf 15369609413) (lf 1908841) (lf 3539301))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8338730055520019054755) (lf 125908377247941) (lf 15638257893)) (node (node (lf 918828892453707908) (lf 10201194520) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168319113) (lf 6107619411) (lf 2056439)) (node (node (lf 1237015) (lf 15435874356) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 15101272217) (lf 140204578693311)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399599773) (lf 9371954918371161129118) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 15638143113) (lf 1925349)) (node (node (lf 9731940489) (lf 10469629980) (lf 9731940489) (lf 9731940489)) (lf 129204361732267) (lf 12544182333624451366932) (lf 974951)) (node (node (lf 100615985488019) (lf 13893058618) (lf 100615985488019) (lf 100615985488019)) (lf 11437512784544503578646) (lf 53332555817045) (lf 3252619)) (node (lf 1302559) (lf 11732696719070832476190) (lf 1013431976714698912) (lf 3391803))) (node (node (node (lf 319495) (lf 11275395112) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 1053962173398220994) (lf 1135035764260307116)) (node (node (lf 12013723795) (lf 13892911144) (lf 12013723795) (lf 12013723795)) (lf 103915460010125) (lf 103367511432038939215151126) (lf 2056315)) (node (node (lf 101715631349911) (lf 15436636262) (lf 101715631349911) (lf 101715631349911)) (lf 12416639129) (lf 139103053766813) (lf 3211535)) (node (lf 14966841503) (lf 9371806279240076607646) (lf 8634112179769926238370) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 15033491552) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 1712335) (lf 15973810384)) (node (node (lf 46732801187861) (lf 117659287601196) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 53332287348761) (lf 16846119099)) (node (node (lf 10404369013426501156891) (lf 16913129596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9224227823600260169882) (lf 9298167940976408625308) (lf 3195163)) (node (lf 10805813393) (lf 1630403) (lf 108203214782563847118798918) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (lf 55528088969251) (lf 12027664488512300269574) (lf 15638257833)) (node (node (lf 1433745) (lf 123155503644696) (lf 1433745) (lf 1433745)) (lf 1044928033423917192) (lf 14698586323) (lf 2056419)) (node (node (lf 30238650343447) (lf 13087719478) (lf 30238650343447) (lf 30238650343447)) (lf 837769598262853778) (lf 6241869851) (lf 1148555360443678910)) (node (node (lf 86322065875085) (lf 139653278580836) (lf 86322065875085) (lf 86322065875085)) (lf 16980091053) (lf 6510338081) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 1044953874094915720) (lf 15772459181)) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (lf 129205167055019) (lf 121510330671253) (lf 7986798647)) (node (node (lf 7895918115861830975622) (lf 125356808634426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091751) (lf 68725987057749) (lf 3326211)) (node (lf 4228112407) (lf 17114325179) (lf 6913040483) (lf 3244351))) (node (node (node (lf 1368199) (lf 1105972) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 14027432133) (lf 16040943847)) (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 122609976533143) (lf 8523833435)) (node (node (lf 119309428007061) (lf 17047249022) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 139103322218701) (lf 3326223)) (node (lf 18143888220177) (lf 12685090977) (lf 55531981545509) (lf 3424597))) (node (node (node (lf 6198790635083801870468) (lf 15436144742) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 1712209) (lf 1007715)) (node (node (lf 86321931657363) (lf 138550008840236) (lf 86321931657363) (lf 86321931657363)) (lf 1369121227842879504) (lf 5973385241) (lf 8389369917)) (node (node (lf 120407060603027) (lf 123159530176596) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 105785658228184424664121374) (lf 3490077)) (node (lf 123705863905425) (lf 55531042086981) (lf 131407143297191) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 29140078370853) (lf 14027382981) (lf 15638241449)) (node (node (lf 1695903) (lf 139648178307096) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 14698569875) (lf 1859763)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 1387137825643986964) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 121508719730837) (lf 1564735) (lf 123710025212113) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 1695949) (lf 1876141)) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (lf 1053944578930204834) (lf 9002984002601856041108) (lf 17114783927)) (node (node (lf 48929945346057) (lf 1597519) (lf 48929945346057) (lf 48929945346057)) (lf 105015642742935) (lf 68725718556701) (lf 3482023)) (node (lf 10805829783) (lf 17114325167) (lf 6913024035) (lf 3178821))) (node (node (node (lf 22541666164741) (lf 1597575) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 1679557) (lf 16040911023)) (node (node (lf 46732801122323) (lf 11543150636) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 9076770979996205891734) (lf 17114833147)) (node (node (lf 7969822186296669536392) (lf 14362992726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178115550791936065562) (lf 121510330736797) (lf 3277077)) (node (lf 10805829789) (lf 12752224416) (lf 1603336999258325028) (lf 3359063))) (node (node (node (lf 42334217805837) (lf 17046757502) (lf 42334217805837) (lf 42334217805837)) (lf 10920688686960707141640) (lf 123709085556881) (lf 811059)) (node (node (lf 117108525703317) (lf 548916) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 14564384981) (lf 16980353213)) (node (node (lf 837756402579759250) (lf 139652204838996) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538661785629) (lf 123710025195679) (lf 3211559)) (node (lf 1335331) (lf 11953868503918561476612) (lf 9076843046387410583718) (lf 3424613)))) (node (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 14564253833) (lf 1958123)) (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (lf 58827831877675) (lf 51133264076869) (lf 16980549845)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680279) (lf 16846151899) (lf 1024097)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 123709622460577) (lf 3473719))) (node (node (node (lf 13221798021) (lf 10201653272) (lf 13221798021) (lf 13221798021)) (lf 1026915284114751620) (lf 1794255) (lf 16980418765)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (lf 11068262641749675245580) (lf 48934106488855) (lf 1144050110474928310)) (node (node (lf 10330573015638421438472) (lf 15033172035) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9076626847213796245654) (lf 139103322218715) (lf 3211529)) (node (lf 12819095707) (lf 140200551866543) (lf 15369789603) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 14228185172) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360931) (lf 1679501) (lf 140203773452463)) (node (node (lf 29138736029701) (lf 13087637548) (lf 29138736029701) (lf 29138736029701)) (lf 12819226795) (lf 53332287348821) (lf 17114816747)) (node (node (lf 32437673631771) (lf 15302516836) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029098) (lf 8265136760400524181660) (lf 3375385)) (node (lf 15100813471) (lf 581699) (lf 9003056068993060733092) (lf 3178841))) (node (node (node (lf 95118293049477) (lf 10200973336) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331913224) (lf 15101206673) (lf 2056437)) (node (node (lf 954848893111279762) (lf 14227767348) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691405331) (lf 14564384921) (lf 8523604031)) (node (node (lf 18143888236565) (lf 138552827412566) (lf 18143888236565) (lf 18143888236565)) (lf 11658900734477227884572) (lf 140202699612375) (lf 3457321)) (node (lf 11476967587) (lf 13758931077) (lf 7047274597) (lf 3359079))))) (node (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 125908377182341) (lf 15638257893)) (node (node (lf 9961593105864873607174) (lf 13892780056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128105521160329) (lf 5839151123) (lf 2023651)) (node (node (lf 17044108140563) (lf 16912449588) (lf 17044108140563) (lf 17044108140563)) (lf 12282388627) (lf 1794139) (lf 140204310388927)) (node (node (lf 85837127663781805736280076) (lf 139653010145376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100906021037) (lf 9371950412022486253726) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 1044953874766020804) (lf 2072811)) (node (node (lf 10805715085) (lf 13892812828) (lf 10805715085) (lf 10805715085)) (lf 102815948431523) (lf 12544200348022960848916) (lf 974935)) (node (node (lf 118209782145171) (lf 116560715481146) (lf 118209782145171) (lf 118209782145171)) (lf 11437512780695877238806) (lf 68725718605909) (lf 3260675)) (node (lf 2214846491) (lf 12819325111) (lf 1013431976446263456) (lf 3440955))) (node (node (node (lf 581639) (lf 11543085063) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 1679437) (lf 1957999)) (node (node (lf 12013756563) (lf 116559507521576) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 103367511405016791359471638) (lf 8523849851)) (node (node (lf 119307817394327) (lf 16912449603) (lf 119307817394327) (lf 119307817394327)) (lf 101717107875993) (lf 123709890928845) (lf 3244303)) (node (lf 8191210140627843104918) (lf 12819341497) (lf 1876069) (lf 3227987))) (node (node (node (lf 10268844169) (lf 15301640199) (lf 10268844169) (lf 10268844169)) (lf 8486285992611741450374) (lf 1695943) (lf 974947)) (node (node (lf 46732801122309) (lf 123156845821996) (lf 46732801122309) (lf 46732801122309)) (lf 1071961176664260774) (lf 5973401625) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 17046683727) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1548349) (lf 1826911) (lf 3244315)) (node (lf 123705863938193) (lf 1728707) (lf 108203214782563847118798886) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 29140078338083) (lf 12027736546106338197510) (lf 15638257833)) (node (node (lf 1302663) (lf 125354526933016) (lf 1302663) (lf 1302663)) (lf 8560118005452542083208) (lf 14295916691) (lf 2056403)) (node (node (lf 47830836387863) (lf 12214460470) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 6107586587) (lf 1148555360443547838)) (node (node (lf 88521223348365) (lf 138553901154406) (lf 88521223348365) (lf 88521223348365)) (lf 16980091037) (lf 6510321753) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 1044953874766020744) (lf 16980467885)) (node (node (lf 14027071633) (lf 125354795368476) (lf 14027071633) (lf 14027071633)) (lf 129205167022243) (lf 9003002018649834406084) (lf 7986667575)) (node (node (lf 7896026202252887867526) (lf 126456320278586) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091735) (lf 53332555767837) (lf 3350935)) (node (lf 6375596055) (lf 12819292335) (lf 7181475939) (lf 3277119))) (node (node (node (lf 1630343) (lf 12214255623) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 14832771277) (lf 17114718443)) (node (node (lf 29138736029715) (lf 126455112319016) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 9076798002144061571270) (lf 8523833403)) (node (node (lf 6789122479188201341064) (lf 14227767375) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 67624059232283) (lf 123709890863261) (lf 3358995)) (node (lf 53328528777241) (lf 104466222612640) (lf 1603338648727339076) (lf 3473749))) (node (node (node (lf 1155085) (lf 16912449543) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 15101206733) (lf 1007699)) (node (node (lf 117108257235091) (lf 139649520484396) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 6510288921) (lf 1711436586065559612)) (node (node (lf 120409073885339) (lf 125358553464916) (lf 120409073885339) (lf 120409073885339)) (lf 33539064438813) (lf 105785658223678075989245982) (lf 3522845)) (node (lf 15100813465) (lf 46734412128261) (lf 9076870068535266394310) (lf 3228003)))) (node (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (lf 24741763391493) (lf 15637995717) (lf 1908905)) (node (node (lf 927837191354318982) (lf 92369446043676) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438747504683) (lf 1744981) (lf 1728691)) (node (node (lf 84023517438318590189256710) (lf 123157516910646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464594523139899412) (lf 16846135515) (lf 1040509)) (node (lf 121508719730829) (lf 34638576148527) (lf 123710025212065) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 774711505958748292) (lf 1679555) (lf 2072781)) (node (node (lf 1812111379) (lf 94569274638376) (lf 1812111379) (lf 1812111379)) (lf 1053944579064422562) (lf 9003002017000365523092) (lf 16577781975)) (node (node (lf 10330573015638421454868) (lf 14227767363) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 7010591510958326464662) (lf 68725718491165) (lf 3514795)) (node (lf 12819112095) (lf 17114325151) (lf 106993846205060452603936802) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 1105999) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 13758931085) (lf 17114718383)) (node (node (lf 15944596496389) (lf 100067101294636) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 9076798002144061472918) (lf 16980599019)) (node (node (lf 7969822190145161576584) (lf 15033172047) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124557991190806554) (lf 139103053717661) (lf 3162391)) (node (lf 123705863954589) (lf 12752191648) (lf 1603338648727093284) (lf 3408215))) (node (node (node (lf 9887797112474236461060) (lf 85772107743256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929636) (lf 1843409) (lf 679987)) (node (node (lf 117108257235077) (lf 1597492) (lf 117108257235077) (lf 117108257235077)) (lf 3557187603) (lf 119311441764505) (lf 1139548161054572732)) (node (node (lf 981871590655615122) (lf 123159664394326) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810925) (lf 140202833862871) (lf 3227943)) (node (lf 2617548835) (lf 11953940561512599404548) (lf 9076870068535266164902) (lf 3457381)))) (node (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (lf 55528088969221) (lf 15637995657) (lf 2056427)) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 48933972254741) (lf 16443547861)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 34638307581975) (lf 14967070875) (lf 3162371)) (node (lf 8117414157133615939724) (lf 69823216705567) (lf 1013431976714764496) (lf 3506487))) (node (node (node (lf 1105927) (lf 10469212167) (lf 1105927) (lf 1105927)) (lf 1026915284316102788) (lf 1925327) (lf 16980418733)) (node (node (lf 10403094675) (lf 11274838056) (lf 10403094675) (lf 10403094675)) (lf 11068316684945203691532) (lf 52232641470487) (lf 974953)) (node (node (lf 88520954929301) (lf 15033983072) (lf 88520954929301) (lf 88520954929301)) (lf 9076653869361651826838) (lf 123709890977949) (lf 3227913)) (node (lf 14966579355) (lf 140200551866527) (lf 15772475619) (lf 3195211))) (node (node (node (lf 9731907717) (lf 14362001415) (lf 9731907717) (lf 9731907717)) (lf 127005338427555) (lf 647239) (lf 9372022478413690945710)) (node (node (lf 46730922074117) (lf 11543371820) (lf 46730922074117) (lf 46730922074117)) (lf 16040452267) (lf 5973401685) (lf 17114816731)) (node (node (lf 32437539397651) (lf 15435874383) (lf 32437539397651) (lf 32437539397651)) (lf 9224227824150620029082) (lf 9298167940976811344028) (lf 3408153)) (node (lf 88521223381137) (lf 680003) (lf 1892455) (lf 3359067))) (node (node (node (lf 112711552966797) (lf 100065759117336) (lf 112711552966797) (lf 112711552966797)) (lf 92919941079177) (lf 5839167571) (lf 2007267)) (node (node (lf 954846693886673028) (lf 14362001460) (lf 954846693886673028) (lf 954846693886673028)) (lf 3959840803) (lf 15101272277) (lf 69826438225983)) (node (node (lf 51129505521691) (lf 139652339056726) (lf 51129505521691) (lf 51129505521691)) (lf 12685107373) (lf 140202699612319) (lf 3522857)) (node (lf 12013838499) (lf 15369674949) (lf 57731273498665) (lf 3408231))))) (node (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (lf 24741763391523) (lf 8412670172895966150788) (lf 128108608659625)) (node (node (lf 1187975) (lf 116558433779736) (lf 1187975) (lf 1187975)) (lf 828755251310133384) (lf 102157552558725185994768402) (lf 2023635)) (node (node (lf 30238247673875) (lf 17046683700) (lf 30238247673875) (lf 30238247673875)) (lf 12550824099) (lf 6376104027) (lf 140203773386943)) (node (node (lf 85837127663781805736230924) (lf 126459138850916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100906021021) (lf 1843297) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 88255274378863047984037892) (lf 972891882010476680) (lf 1925293)) (node (node (lf 14026940557) (lf 116558702215196) (lf 14026940557) (lf 14026940557)) (lf 129205167038635) (lf 12544200349672429617172) (lf 974903)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503480342) (lf 51133398294557) (lf 3285391)) (node (lf 4228128799) (lf 12819325103) (lf 1013430876934635680) (lf 3244349))) (node (node (node (lf 1122439) (lf 11543830572) (lf 1122439) (lf 1122439)) (lf 30239724199971) (lf 6241755205) (lf 61030076833839)) (node (node (lf 14161240211) (lf 117659019165736) (lf 14161240211) (lf 14161240211)) (lf 12684992653) (lf 103367511432038939215052822) (lf 8389615675)) (node (node (lf 101715094462601) (lf 16913031292) (lf 101715094462601) (lf 101715094462601)) (lf 12416524441) (lf 139103322218709) (lf 3260687)) (node (lf 1318945) (lf 12819341473) (lf 57731139264581) (lf 3375445))) (node (node (node (lf 11342585993) (lf 15301927012) (lf 11342585993) (lf 11342585993)) (lf 8486322021408760414342) (lf 1827023) (lf 974931)) (node (node (lf 83417800140907063963435012) (lf 125355869110316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941189365801) (lf 6510288981) (lf 8389615709)) (node (node (lf 102815008792731) (lf 17047347326) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504365) (lf 69825364451415) (lf 3277083)) (node (lf 15100813469) (lf 1859779) (lf 108203214755541699262988326) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 55528357404707) (lf 15503909063) (lf 1908965)) (node (node (lf 1433735) (lf 126454038577176) (lf 1433735) (lf 1433735)) (lf 1044936279962468488) (lf 14698602707) (lf 2056371)) (node (node (lf 47832447000599) (lf 13893025846) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125476) (lf 104576584825608357357961242) (lf 1148555359906676926)) (node (node (lf 103914654638229) (lf 139653412798566) (lf 103914654638229) (lf 103914654638229)) (lf 139100905906333) (lf 6510288929) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 1044953874766004360) (lf 2072805)) (node (node (lf 936836693155217544) (lf 126454307012636) (lf 936836693155217544) (lf 936836693155217544)) (lf 1053937981860438178) (lf 8117540287063797563540) (lf 17114783975)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 68725718556749) (lf 3416479)) (node (lf 6375858207) (lf 12819292319) (lf 6778806307) (lf 3350935))) (node (node (node (lf 1122313) (lf 12214919222) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 1712333) (lf 16040943791)) (node (node (lf 46730922074131) (lf 138549740404776) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 8191327264458147414166) (lf 8255266875)) (node (node (lf 7969714099905612644488) (lf 14228774996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550665770) (lf 139103322218653) (lf 3490067)) (node (lf 53328528744465) (lf 12752224440) (lf 1603338648727339044) (lf 3490133))) (node (node (node (lf 24740957921293) (lf 16912539772) (lf 24740957921293) (lf 24740957921293)) (lf 57727112241161) (lf 1712333) (lf 1007667)) (node (node (lf 117108525670547) (lf 12214255668) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 12691792317210438565912) (lf 16980598973)) (node (node (lf 102815008776339) (lf 126458065109076) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 123710025195735) (lf 3178785)) (node (lf 15100813457) (lf 55530505150469) (lf 9076870068535266394278) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357437477) (lf 14564335815) (lf 1925227)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (lf 58827026571307) (lf 48933972369477) (lf 9224480056518695862450)) (node (node (lf 84023517546408279781031942) (lf 125356540198966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674136010772) (lf 14832853147) (lf 8523849825)) (node (lf 6936696433977169445004) (lf 34638576148511) (lf 123710025179297) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (lf 1026915284316102818) (lf 1794253) (lf 2072749)) (node (node (lf 1812127763) (lf 11274715176) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 9003002018649834291348) (lf 16577781943)) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9076653869361651925158) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 14966595743) (lf 105015911309487) (lf 15504023779) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 1695879) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127005338443943) (lf 1810637) (lf 140203773485287)) (node (node (lf 29139004497941) (lf 102266124582956) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 9076798001593970114710) (lf 16980599003)) (node (node (lf 7969822190145161560200) (lf 15034081376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911211163) (lf 139103053652125) (lf 3277079)) (node (lf 10805829785) (lf 12617973920) (lf 15638241445) (lf 3490135))) (node (node (node (lf 95118293082253) (lf 92369177608216) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 15101206673) (lf 13651140118577370775602)) (node (node (lf 117108525670533) (lf 647220) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 15101272279) (lf 2089087)) (node (node (lf 981886983952621714) (lf 125358687682646) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810909) (lf 123710025162911) (lf 3375401)) (node (lf 2886000675) (lf 14295867589) (lf 9076870067985174806694) (lf 3506533)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 29140078338053) (lf 14027366537) (lf 1925291)) (node (node (lf 5435957257) (lf 10469531676) (lf 5435957257) (lf 5435957257)) (lf 96218878664867) (lf 12544200349672429731908) (lf 2023543)) (node (node (lf 118208171548823) (lf 13087752250) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 3195139)) (node (lf 8117414155484147122316) (lf 69823216672815) (lf 8302034753247350751392) (lf 3522871))) (node (node (node (lf 73735) (lf 10470088732) (lf 73735) (lf 73735)) (lf 1368103) (lf 1794243) (lf 15369609389)) (node (node (lf 12013707411) (lf 13087604776) (lf 12013707411) (lf 12013707411)) (lf 11068316686594672459788) (lf 47834326425623) (lf 860249)) (node (node (lf 84122774184073) (lf 15301640259) (lf 84122774184073) (lf 84122774184073)) (lf 9076653868811560468630) (lf 139103053766869) (lf 3195149)) (node (lf 12819095703) (lf 140200551833775) (lf 15504007331) (lf 3244363))) (node (node (node (lf 10268778629) (lf 14362402902) (lf 10268778629) (lf 10268778629)) (lf 127005875298467) (lf 778319) (lf 1958121)) (node (node (lf 46732801155093) (lf 13892943916) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 48934106603545) (lf 17114816699)) (node (node (lf 50031738724379) (lf 15436734566) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150619963546) (lf 9298167940976811278492) (lf 3490073)) (node (lf 10805813401) (lf 811075) (lf 57731273482279) (lf 3277149))) (node (node (node (lf 918820095555379332) (lf 102264782405656) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447402149) (lf 6107603027) (lf 2007251)) (node (node (lf 954848892909928580) (lf 15033172020) (lf 954848892909928580) (lf 954848892909928580)) (lf 3959840787) (lf 123709622493337) (lf 115457101795695841518534718)) (node (node (lf 51129237069845) (lf 125359358771296) (lf 51129237069845) (lf 51129237069845)) (lf 12685107357) (lf 140202699579551) (lf 3244331)) (node (lf 11476983971) (lf 14295801989) (lf 7047274537) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p2395906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198c4f2c8a5114220fc329865111661c5445889b90b3a169c0db89e4960726cc58188af0bf6188c4564b03936617e42de864b0bda1abc45987150c4a22c2580c56f091e133257fc489140e1a741fe84ad0b26109257ec11d01292bee2b8870895f3122c2564af781ea12ca57ac05f07fe10aa576caed15e71c6c4584af18d161c2a576caed0da62bc2576c9b315da2bc638c88b295db2bb43288af095db2bb438586af15e322bc2fd8aef8c5e22b2576c5f9114a20fc1d983b5012a2bae23c866295b719444ecc3b10e1526ce4d9869f0d421a8c35388b3115e226c4ec88ab0e3622c41d88a818da62a024ecc9b30d4e226c35288a90d4622bc35088b30d3e26f62ba865107621c424d9c8a511421b044d988b30e321c5445588b113b22b6c43a84e5115215bc4de4adb88ea136445288a103da169c31289b8899700c401a814f0996109a4ecc4d913b2229c2a384750b39276626c84eb15c621d24d9c6c109b2229445089b31152138427284dd115621d44538adb13b22b8e23a81ed0b492b6e33d868d1346151457349d98d8226cc45484e11156137445384e510ea13642bc8571114a228423a89bd03da169c2a289d90c9a229441f86270c3e2b6c04a83b307a60f54331870b05ca0d0c1a386090d12099c1c8801102ea0d8a56dc8a5114220fc0328663015e18240418411006a109a4dec62515c526ce26c88a5114226cc45584e70e3613b445388b110ea122456d857b0c4a26f2574c479012926f634d89bd08862b9e22984ac95b71b4c24486b1114a228426887090e1a046c32683ab15b626f428f8ae38c6a110a4d9c6b10aea136445288a1107e2b8c4d187090e1a19541da89b301292b9623d85a495c7136423885a50b3a07b42a2887509d6229a55ec3b115792b86090840f09a52b7e2d585ce95bb18342084adb837605ca551c6250c6a2a8a56cc40f14fa1a442f94ad7837a14742c14ad588fa130a569c6cd069d2b464e2830e959f19543314acd85c20a3a3e5c82f103e1f2a565c6a907320c8a564c1ed07ad2b1e38d88c8958b0e4c1e9476b85421daa561c2df051d2b0620784d68ed70edc1ad47358e6a1daa55fc6b306712af6369870c95770d941eb4ab983be0f5a55bc90906ce23521dec3bb077a025255ac54f146d2ace2ba8ab18d621c32557c68d09a12ab61528360955703cc2aa869b091212c21d4c3a707512a1e1d383ce836306c40dac35d06c206d45434aa9870e1bd2553c3b906712a9623685a695471b5c2214aa18da62a7e34d8a9d8aaa2a6e1c686f49533153c54bc1e1152b11d428185a695270f444d4c3b313512a4614781f905212a3e1d28338951b095404a4a8b93fa128a544c309060e005a543c2db01292a1612c828c9507195404a4a818ca21c2a410c733104129fe36f836294fb103c35a84d294f71a0c1ae4831902220c253cc69d07fa176a127c229049e0a2a53bca09062529d6177831294e70ec4359870a94e3005c537c3e107c610aa536c31314d727142e84a698d4e0bbc1904a6786ca0f3a1d4c3a901291f363fa88110f99299612a8a5f94be0eb4531c689067929860da809494bf0eb419a4a5d84aa0a3a52dc7330f1d1db639b876c8f0720443c149ab93561fc252cc82d0fe1295e38d890494ab0a4414781f90475294e1d5870c94a3122c2584a4f885a10ac2258406949b07b40a74a358d3a1a442dd8a350965292e35884d094930ddc29986ec948f103c2f94a458c2a0a3a3b1c8290ec5290e29684e7094d29061a38286947f26ec40d4937926e005a51ec475085928ee2d585fb0ba128e642d894f012928de23a85a6946b03b400b4a3388fa137425147f3903e1fca518c91f10a2005a517c1ed12fd28b62818a2b83da0552514c60f1201289e0f688c88eab209c3aa4a25837a05d2511c13514431e5441b875a943f0214218874310521ef2254c6910952176a50ec5490961286e2aa86f49433151c25847e98fd61fa250bc48909a51ffe40f87fe8f3f1cdc3cf4835906e20d240ec81f103928562db86070bdd284e4e68818942306e40608128941f207c3cc4a0d848a1792505c54d0a7a110a504c7370f25281e24484cc940b0c942f084c4940704dc500c78b13ff20b43ae49fd93ba1e424fdc3b1136127e6409867693ef075c1ea49f5810a01643a088270e711d2e35585e50ce60c92396c0850e5a1d2a4f9c213061d27c603b80ae93df088418749ed83fe09a24f5c1e3012927a61b283d293cf076c4f2c1ef0129278e26c89e18f261b0439b882493630d1c1da809500c626c24efc21b061d277639a87ce93b70bc418849d98a721514221482b905a20aa4ebc47b0b4527564e5881893a7124c34b49d18d5616ac10b82450b9e17944e7c7ef139b20dc3fd49cb906e1e524e4c187030601c40ae815b138f000c042871f10521d0a391c0030e431c8c39049c58f1e270e40887f49383123c26b49bf85de0c424dec53f0aa2110a4ddc82d0f9126e629d854b088526de00184310e42205c3df49b590361b024d9c47b03de16924d8c28f052207e413449af8e621e324d6c47b0cc51cae001872d0e5526ae416881a93530ed404a49a790362696416878a93471b6c36e844293430e240f383d2933f182c4cec259051d266e12285e50ce60c824ccc4c30cea0c8a4cbc4e109da22224cac96909c225aa4c9c3fd0959) (ReplayFast.packedGroup 6 0x2efc38586510c9a223c22185ff0a9a2d24071887485031e645d682b70dca0a043598bc3110220ec44283b106822f14386868f0dbe268c19b854d04aa0e444f383d0978b16541ea4bc3868a07b45e0c3b107a92e9e1df83c101292c56090815493db26a438649b18fa6206220bc4d909ba169423385750af2217c04a42818f322eb415b86e508ea0a040f6834707aa0f5c1d583910a9a065438889b1087a105c321471180c602ba140c47506ea148437288811076221443e86a705de2c5414083ab076621fc4f386c70b4a1364388866308ae19343768443106614f43d888750f26038c5d3428190fa0bbc35388851076220415b8281011607bc1e9870f0b4a194432684d90e22115c4d184430c861c3429e85170d120e441b18067055e27b4115828a962b221444085750a22222426e87110cc62c2e22b864d08851c462fc86111636088444642818e221654288857907aa025432a8acf05022c54172471196161c3e38886830e1d2c2e32a864d13ce02541e98b0b177f1b7c4d1854d07212c2e38686b108ae110c29e8b0a93630d1c1ea83d707560ecc1da8391012a064c4d847998e361e6220bc34707ae064c0ca841713630124023814c882f18445de834707aa0ed41d883b3012a26c403185b71716055c20b80ae977b11a4231866297770eac1ea4bb986020dfc1ae4bb588fa13125d9c435087e15623cccbad11161e64464821317660d0c48a8b670f1a207c4178521176a1b9424a855d03be0dd437686c712522ede1bf83d2976714843cc88c917662ed61ba83ab12521b1c5968bb1976e1e323ccc6e5092a15740ef895710c60dd429083471762245435382ef176a0e4c1d583b3076a24a404a86c700c60f5c0c9814d02060c8c3cc8bb7903e20bc3764bb5868e2ece37284950aba158e0ef83d48abb158c21b855c97630d1c1d887ad176209544fb809497631acc19b833d0d1e048408e870d0a2216025d7c6690cce2e0a5d6c0df09d60dd42908ba717571e343c8881f0fd620bc3e78ba9894219b43764ba786ea14841888ba58cde19d43e54ba386820f525d0c85101292e7e36f891f13452e7631082ae973708a415282c8973319e433e82570ca617ba5cbc067051d2e56178836b06292e4e03b81dd03411c76413871d00052e461c98320971f01a41474b8d820e04da39ec8170e7928fe51f849e97171abc32885ec86531a3c194870a97131a341f2867f0dea144c58a4a65868229925c3c6c70dd92e1626984d5091e160a5c1c31113fa12823e1c7c308612e062d585fd16421de42e74b7f827628041884b7d85de0c925bdc68709592de61b4831096ef14fc28f4a6186760ce416f8a608837134420d84d696eb1b8411e4b738d2a12ca25bc0df027512be257867f096d2dc6341833696df19bc33986ed0fea173a5b6c06908552dae2d885b3136d2da633684a096cf0bbc58b4b658216041c4e34b63843629d24edc36b13b52d861898a5b8cea12823bdca5b0ef51f2e37687cb094120c608786ad06451fd641887f48e6f1cdc3b047438e8602125afca0102752d762d585e296b7088458d4b5987260f5258dcb1b0d812d5e4f0831096ab1a3433d85a7089612b25a9c1bd02ed2086410877a96a304840a947338e661dea5a7c9d50d812d3612c83368e5f1cbc3f88ade96931a9423e86c1147e12823e6cb490e5e206c36086650cce17443e684a296971a9c48e47bf8f7e10c25a4c7c90fe22d124ffc9ff0f911de652c8778968f048426945898b1204d25a2c5d10ce2128a5a1c5650b212d060908338967f1a8c4c74b3d81be128a59dc38d03be2ce622d81a095471b4c4a5896715452cde0a08286966b094419b47c1842a09ea393c4310e4e1f02599c243072a0c82598c68d0cf60fdc27984ac8ebf1fac3af47318f1a1e3c3988733105e1fd4376866b0b9d2cbe38d8984965b0d9c595c2f113e52ca6090833a964f16dc35a840f0c0a17ca592c6ab048a0c824f5c389079e0f5c1da89ea964701040218324964317f41228274963f1c6c45581ed074a2c761a183d49637269c1874b118a7e2c4258cc0df062d1f4e41b87d2847b0c041d2835c846f08dc004823c962f0dd41874b1588ae187c2214b138a2e05d23d6c1e9068e0f523a8c747101a1eb2074c00301d21c7441387509623122c25a4b0f8b6e0ff430285da961b1a7411984050bb52c1e2ba870895db15dc4f2c11f09a126e638a88b093672bb445589b30bf22294450883f13ca13dc28189b911621c544598475160e2c2445784110bfe17ec44a88ad159e18cc318844313462c2c04a81ef00ce02bc214840101052c2e2b881db076a168c38683d30a2e1a243598391038a0d8c0968011055d2c263288662960f2bb445589b3137222c423a8715116617e4582c64d0cc52c0e1da870a937318944d98aed115627945778475114222944dc85f9107e18042fd8895115e18dc33186530c6a110c58189e70b452c0e452883f0ae6165c04a8067015e020c01a8033085217ac14549e5960626cc57688ab08ea17e445288a1107e198c30d89e5115e10442fd88ad0c6218bc22188b10ade1c542d288b303b607bc5414b0393662bb445585f9114a228441f8b03160a22bc2ff85fb112a22b423a8425085a0fe403384430cc618bc4588715116619542b8809503b61692582cb0313662bb445585f908ea)) (q (ReplayFast.packedGroup 6 0x207c4178b868fe31b9424a8bdb06860f5424a86e517b60d0c07f84330aba1fc4513483393b62ebc4f040ff801a0124002804701fe05322acc23910661562606c71510e52e864918ba090672684606836b0d8e079c1c48c0b0a420f5c1a186ed06d60bc441987b10f26276c18780df0c66268a606c3a502f2248c31385c898170d041eb4c0980d2055a5d9c64d0e15268e43b821b11191566604823907121c6c38a8559076226122acc6e5092a15645d983d303c6074c59780950d66195438584571345302638d886298071b8430d861f18061c2a603c71511d930161bb836b1139300e344835a98030eac3874bff8e3623925fec23f051d1dbe0428741104e1dba5fdc08b01120f0a142c285084d247e32b870a8f33119c23185a489ab214448f8799124d133e267868709a92fe635a840f09a910ce219843b0ac11fc62818bdb08ee01943f885110b491d461d1875101091d1e406874686bf19445788b8a86b30d7c347835897ef078c4f54b4b8d422d2a5fac4e709d6222a5f9c21b11cd2fa61778b24979f139c26e8974979b10242144a898a2e2a0c0cb807b15112a0e28a851706b91566219843b0ab127c635286a7122527ae23c89f08ff72f3c5f247f1815e116403b8560880f0f84203476186fa1cbe1d583d28b93247c505889c84730a04290871b0e2a08e446a891d1216213c48789150c662fc423a8627122e1e64505891311361a9423e84dd01c612843e4882d10361724374c6091611172648c82b58bf61b0211cc7150e360a0429086e50d4e0bbc11c88ed11b6211c46f88e517e22f343cc88e911c611f426e82b50b92225a15ac4750a7a237c46d8be50bf2185430786c1116a1cbc47342398e2a1c6c24a86e5047215744318957130a0e2415a844d08f215644d4851107a61c3c0e98a82856b1b9424a855d0e361c544c2863312fe255c43182b509b21374275897511162f6c37486390ab11ba61c483d70d62144c28a85110e1a13444d4814713e10ad638d8715130a0ad435386c11032209440d88370f6220b43fd87610fe21ba430a86091192260410d8ade8dd30ad41c4895710c6198c32286510caa26044f585ab15be178c2e6821b08120fa44648429068e013c033888b096e26a420bc1c707a50ad62fc85fb0cc619444c042398e2a148424a86e508ea0ad411c84170a7a1ba445984d917e51ba638a85210a2214f42d288b303da2fcc2758892882f252c37284170c72158220bc627141508e63728495056a11d411c84d909ba105c37442b5886610ec15a8bd582f21582374c47517e21ba42d285751271105e2758495010e023c41d8bdb082d1ba623a862717e216942888639088508e6313863305de148411c894110ce256c5f8879912ee11f450588ad0b930ddc0718b828473189c2908bf3056a08e44298a0b107d0ad623a8467177a229430a838903ce0f5c2d28503069108e62908bf308ea189c3198bf10b92002c00a88a1071226841d583b313520ad403b80af0592019c11c45c997e214845f984750f322fa423e85c901be1ba4288853d0b4a140c43a46e988ea0bbc3538be5088617e430a86090a9a1b045ea88af1032204c2d588370dd227e25f4c47517ea2fa44544bf386ee038c5f94bf58d4e17e430a86090d82231c4bc872f9036086c397479989ee1e625f9c2ef17560c425f8c59503de279c4d486550e1d2fbe1a383d690270bbc35387cf8c02086c58d45c988fa0bbc3538b4909421f1c3e788370fd6204c3c8831306221724374867697db26a41e94be78d6215d427b8aaf955e1c323bdc77b04e92eb611f8b9085032eb41408be697d711f42504be98a7a2f92546c339066e04745464be78a421c6c38a898512ce252c44981ed0a0611d42d2851117ca0dd42fc86150c1e262c5ef8be097cb198c22b861b08852f8e1d2839097b7077c0f6855c97a702ec01b80fe9797144c28884cc967f1a8459f4bc388a211342124a27875e0eb404a49ed874a22ea3ccc6b10aea16942268477134627b23cac3e908490a063cc8bc305022eb42908bcb08ea289c3ca82ef05e221f448481ed0a060eac2d28575122613745a483d301c62c2e1bf889a944f11d42c3821317be230c43b88bf144e183c28185a50cc6144458547958dca0adc3cc8bad05022f0c5e6847506ea2f2c2c38521092a0c3c3c4878b0f1a20dc416881f0f2a206c4178bd30c1e1cc44468a2f130e140c2d286a30aea1b0426e897697a72f7423a86630caa2f4c43b883b069221f444789e717b60f525eec46908ce243c461895f0e1e2f6e1c98b24979b1abc328860917b62f745e685b708ca2e2a5f0cb6f0e620c3a5efc2210426232a5eec6510d5e2f6c5e68433087a190a5edc04b009a17d25e6c651179a2c225dbc3ab176d2f3623d859317992f6617789f297af1a343844bd5917e282c44a4bcb97962f425e9c64d08d207b429086e508ea140c2d285110e0e115c2b0844307a61bb41bf86c7123d2f462fc88770bfe223c23a8b08979717e40f68bcb08d2193423a85030b4a144422b8443179f0f841f18424979711d45e54bcd93521c3a5e5c5f90cc52f0e3cc8bc717852f261a18bc0978f0ec45e2c34303da0f525e1c6b305021e645d682b70dca220443b883b110a0ec45e1870f0e1a2efc32a89e707a52f0e4428881056e148437285950aea144444484dd07a6) (ReplayFast.packedGroup 6 0x30da2c4c10f08fa13a43c487910fa61d7c4ee8588986f16ac2f34589904e16242504c198016306261ac38b183530ce4c98312986301540e7813a985f014c13b40b98902041c05c4c2d85d201bc15f4c2b91be18d460fc00b183d30a600987dc984f12042504c2591f21bd431286350dae308e00a80130016200260dc9231835308606f83109837306c37a86d50dae19040054c1f802600543dc4c1d802a004c4034c1b8dea1b5436b8641183300540098a30982f005400987e6906f005441b4bbf84862efa60ac831104e0e4c2b2870c98270a544e34bbf8482132a5dcc6a906412dde4bf860111912dae33d868d09612d9623d85a696930e941be834307992b7633d835c9513201c27287ec94ff005c276880694f7265c4ba84e5111527ee17788530622264e4d2879692971b8c28f49478d3a16e434b494386020ee453f494186120c1c21f493d80ca11e405749398d3a264a49bc16d0dc62ee2179c2f305ea1c8a499c45708a612d2485c6a1167e097c3eb48f58dc620fc1ae48db8dbe0d6a45fc68914f522861d4809502ce0d62440c67b0d1a12ca42dc6810d2a12d242bc895043622b2429c2ef064517c62f886850be920fe0b8843e906f004c40b482d876627ea414c3831511135649184d4805313ec0144093811a024a413c6ad177d005e4318016901b21bc40648079076201a402c84f100920064258800902f216c49b47ed90be1fb23f5c86b0fd51f9e41f87e68fbb219c3ee47d790e61f5a3e2c8430f891ee642387b8902b1b5c5bb481188ca2b72221c85708851ebe42a87ae87c701341f1441188ca1042206c45d0819102e22e840a881b0f6c206440b87b6102a221c8530885005600a84428017002c22140138026110a00bc93d002d20364a38016900f220400b48059216005a400c8f5002d1fb649c80168fd7250c00b47e79142005a3eec941002d1f5e4a580168f8b22fc00b47b991b6005a3d7c933002d10fe21f801687c70f8c00b43e587ca005a1f0c3e1002d0f9e1f380168ed31ebc3b447598f5e1d62042c7e70109000e3f380028e4b203439245b5902e16d2243c817090d1dd640b87748f6b205c3dc471f90521c7a3d8c8290f691cfe414873e8e83209c3a0477d8f621df23c2c7b10f0919de41686768f4720b43d147458fd61d123a7c7eb0fad1d3640888008e9320dc3a4450f906e143a05cc837017119de40a86768c33201c30c4749900a18622dac7ed0b69143e3ee850e890f1f1424340b98e9a02e23a2c74f017102163a480848e831d0404247298e8a0212001c72900051c96392800293930db44e44a89887e2a22546c34515191fee5de87fa899701045b240298052132a1abc46106ad2bfe1ef8b6a94df13745a441b189ee2bfa049c093036128d61f38a34949f29bc52749d18bfa27424fac03f13e92efe26f8bbe896f13ac25b4b558a8a2d5256cc6b515b12cee2ab8b3a93ef0d1c4fb4bb9874a2ee2608c615172d2f3e0f68a948b93248c2e44b7789162dda194c68906512bd62808af495bf17ec56f4add87c62b723b5c3010ed52b2e17b8aca94bb0d0452e424d80860932243c3dd090d16d61ef85b487eb0f641fa464988c219222b6c45f0ad915a622f85688ad7117c2b543f387b20fca02cc03f00b1015e01f8056881b0114206440b808a102a08bc041022d045602081149733182c5cc4b0f8d3a2c3a588c69b162101ae023806a825701240954129809204a2132c04b04c9098e025826284d3012c1344995979e26522c1c4670b05170e1f385c28b0b119c2c2458188ce1602208c3e308211976234865c84cf012c133412d809204b25cec2dd17392b5e2338ad6942301245084bff88ee02525f2c5ab0bc92f8e2ba85a097b71ad420785ec977f11f408784c296db103c5b647478e8e0212407c7590f5e203a505c25705c91c7e38f800293f30d44419830e93d70d44419c7890f4320dc3d0481f8d1617ba404c6730b9d1fc609283388f9f173c33983128f7b15d43b2c47509ee1672390c83713f11586152835a8ab31b841ad443380ca27aa218c16100061c843b24357886219243de882910110a061ab82c884730a0411c84330ab11166031871102ae116401880828ab3156444b80e306ee237c46d8521092a1b943e78879103e13ac5d787150f261b0447685f90d661f242b0844d17c91f3e5ed834307aa2f8c1eb45598ab21f3c1e981e717fd1f3e46f88db0dca1c5438d88ed11ca1acc5df8bb3141515661d88c06886708e42ac84328f17137427588888abb1ae40938338886b1a3c38644338dca1254219855d0a421fc440f87151826301421a85950f161f3c35987c918211e2e1a0878b0d661c343478c0f066e09544f3478b838e21cc44989e709d6037c532878b020620b43ae8134886b1b9424a87f1103e304c2ae83d506821f3c35987c90ac2113460a86e5092a15842268435086615742908be50bf220ca60ac4d909ba13ac2d28575111120ce602883301be2f465d787930d811f2628a85110e191e2e3c587c88f27209440d87b1105a1e4c3e4c7c914b7296c1884833980a21d443f8bd101c620ca3e7cc050e2a1484449893111a213ac06f82f10c662ebc3e7898a98270df41808a831823115c2b04c0f8092012c43986b3067d2e1e3478336903f14841d28c05074a0ec438a88931262037c3c6c9db0f1a))) (q (q (ReplayFast.packedGroup 6 0xf3a26ac6510d5e2c0a238c71512621c6c494892310a213544968471135211ec37444718d5e1944491870b173e11c437444d590a2248c38d89290e2a24c426a89251a0e249c35184fd08ea27645e7859d0b4e21fc2b889e709ca195433185f90c2a183c67c88bb1256235c686c2171a17342456f49d98e3624a423a84d5124a13f442889230e2a24c468389270d4614842a28539173e3064326862319f21fec49588d70bf218542d588bb042e31145b787ef14b2272c4e6881b13b21acc48482450d820c9425d85e693b31c2c4ec8393164a2422683c57509e211d42d28bf10b39135626a871512621c6c494892310a2341c2bc85710aea249c35284dd08ea1ba4331892d0822193432a8cf91832025446b84530c6210a449580670bf616ac68588ba9a0f135438a89310e3624a4491885108ea198c32a89e718ba08e447844d58e2a24c438d8929124621442fc861508ea1ba430788bb125a24ac35185ab1a0e0e4c1d883b3135224244f382451a1a275c2d284d509b2140c360887f1032043c4e583269a1b1c54498871b1a1a24a2683c71b12521c54498860f125611d4374892d0b561a8c30a88bb0bf2341c686c5710aea249c26e8cf911ae342e6228d0994b226d267cc9230c4e33e2683c47512462144387864d0caa279c62e85a50a4213542e4850314de036443f4a0389be043c17780df140630824e3c2430482271a682c26d026d340e0e081289a030fa42564cff9396273419285e7020610242694cfd8aea1334267868d092204a40df870c86bf19441af8b8b0bea16fc16f826299f7033c06e871e99f318e460c4cf785f20c9267ac22111ad33ce34384b296bf2d7c18b480990120c3a21ac1b3036e10d2630c64518c133c61f484b499df00ac01b828c99db013c1474435886a0ce2675c3030d6e097c19f4af18d5e194457885f69447288c4294ce989a613340e080bb025111462288406970b133c2698b850d2a070c2ae4ce788fa1302672c4890959338e07a84b3005e054a670c53f0961337e1ff8af699bb18bc4958c478436311a66dc2ef01be162461049df85de277a666c6d70a7e1bd260dcc1b11ad040649186250c6a33146668c1881f703ec003810099b3078c1eb4a21864a288409b4cd788fa128426089bb0fa9335606f89fa857f037c15f4cd3836e1612668c7210f11333e60d862d1989333636b86f49997130c61f8134998b248c29f8cc49993073409a4cc78d2a12c2662c5511831330e48486c7123533061b1835b06fe05d265fc32506421c940d58757022932f616f82e10e1532ee333847d0902179c65cc71f0f6e102a659c2d9196532de11283129963007400f8cb08ac30c1c2b04cb5861205a41ae474f90621d3c4134cb383fe0aba547c301151d0afe10d82bf0ce619c4658ca8b06250afe10d82be995f06cc0944cad88ea10ba576c6950d122bb2655c74d0f3532a62a28aa499470d0c0908ca314590806100826297ff16842d3857917fd329e29c85710b41035602980d502752de606b8b7895fb0d0c51383370672098457e4ca586060c141f04ca3868607b40328a2707a90be617c82fb0e3d328608784e5169e0c9a64fc69d07fa176c33e8691096532761c483d68cb319643854c518d5609142f2864518a20c8264dc38907a51e7617082628e9f1d3c3ce4c9991ca0e244554c97824a124453e4c9589be2faa649c397072a1ca2640c955190132464c2897d191f11d427b85a6991b103c4ba4c8b8b5a3112644c2fd0b5e19da167c2d5059e09d2599c2f7166531a617b810b18d1321e32686db0e1131de2ba8c76990b182435b85bf04be17ba641ca5913760fc410e8b448f0f0bdc59242eb8f0e0baa050c0a102753206430893b143d2afe1d88abe98ff0f741ec849e98fb2c8c4264c1d8b5e307263dc03f0ede287a63cc3b1156531de27b85a098eb123c34b4ac18d6a2b023e0cc750e46014c3e04c75840e090413a4bbf86422efc1914c7385ee0c8a638cb2d120931be2ba85a298db19b436786d1088e1f0a635c0df120931a61cb832298cf258c00a800b002620323a2c94f0e89305e36b86d5110a002c60b4c298c5e30a2632c055039604ea614c95b0c6a00540058c2898c718bc4804c61847e179262fc6a515a9317623a85a298b718bc4734c5985e2308262bc8d30c8218b46114c5587a60ec41a44c538d4e23ba628c3930e15313e1d0839f0e85313631e892b04361f3a60ec20b0b9d305e44286d50dae307229bc4470a6d2fce13a801d04f12f362d985e68fbf099c172477387ca0f9c34b44478942111c25145378e4e1f7c29b450f8e3e1dca283c47f02be149c283850e8edf0f741ec84a28a0f11fc28384a083a31dbc0e847c59186002c00a80130f8920de1c583d68a4711fc29184a08e8b002c41b42bf8ba21fe43fb8a0913ba0c4c33a8b3c857305741a9410584262c643c787830f2230b415f82b900e601c4082473f979a1302082c0df05e20a6414a829b0f7e1f0c391872d0902057408287448893002c60b407584262fca01fc041007e04da010c2bf0e7e2cf4010844900e930f661e84d2989727f461d4c498e9a1e3a623c5ab0bfa173a611c8f91845311610b85ce9887040c09b4c41921e00540058013100930fe3e9875a987b049c2c184cc987713a406c852d094130e639487b5081930de35582450bfa) (ReplayFast.packedGroup 6 0x23d46b6c361074e0aba6a5c3a506020cda523c6b704b2183452386930d0a09643068d4a9ad70f3c66c8a269ad30c0412a83b7066d359e25684b1007202ec1f34d658d2a13326b1c38b079d35862df82530bdd1d2614d8748939f273c2f14d5f8dbe0ee43854d5d87ae0f3c1d98b9e8f9711f429980d90f953556182812a961b1c2c38481c30b0116e658684051aaa16e42a985410015356e024804b0675356612a83bf066d355e144802d051d2cd61818b349aab2c3407b86910969354e0308401085106e60dc890506ce23aa0dcc36b06de234a060c0c10371352e6a58337051e019c5134d5186020e9419b82550799353e0308233052135362298406879b0dfc5cf83cc9a97011c025828e9a930e941e74d478c3e0aba6a2c3b1066e0f5412a8b9e9a870ecc32a870a82470c1451381230129350623484670e1134fe04a89a907aa06dc3864d3d8c361972091c123067134ee03482909a73019c1484d378e8e1d9c50f81610d9e0d420dcc1b9025528662788a189a6b15c436e870c9a67054401581549a6300bc2034d2f8a663252696c30307c5298e07180d7110d22962db823304560f8c2f94449914a112219aca63066934ae17886c713d62c5a2fac6b50c1a103c2fa4d218db21b8c6334c758dba1ac463a4bd788ca119c23486b117ae135a68bc36d06a134165928831111d33d621f87ed07c6012435889c0861700541854ca38026002c07c4b05842622e2540c2ef0d4e2c6a185c0130016110c1858772946f00140168033015e26a24d5c0e314dd214627e8a368f9f3414192471d894619c42e645c98cd219cc4d586c08203248c4288a810b9224a438e892f0e322a8c498810109da138443f89270c2a1afc41687ad13ee1ac438586551741040638e892f160a24b435185fb0d82206c080892501c61f3a080c71d125e1a6c080838b11ae30d61108b5b94b22b7a582c5c912521c64498892310a21afa581c6a705de0dcc5ad4adb82421ae427a8a16867b0d0412c86b7133e30440348a2707aa0cf40d981f0959308843988b6f162d1c762e48b028d7f1ba4328844f08f22c122e4cd171a5a2b6c2e486c109b22a0449188510d7e24b42d5871d10fe0d1c0f68c4d15920f5446b83650726088461a892501c61374493806919460554484810313f530d626c85471a421684244848b038616141d98d2a8e3b345c6968adb0b921b0426c84eb09ca2494493869b0a8e1c742448c3519ea348235fcd2d0d7e1b02695c8511246279c26c8bfe8e7f1abc69546bf9246214430586350c4a306429d86bf13ce194c57446bf89b228da2e4ca811a2e34b40bc892310a217e42fd86bf125a172423a8ae90c6e18d4312865311ae30644f382210a762f3c64785a718ba21fc49384fd0aca15cc06b8925012a0c5c23e80670f1202bc3e98083006a1cfa56dcadb1a2f345c4974adb904a2824491885115b617e42fd892d08ea18dc57488d70c96194c31a8373044230644f383170a76169c07184fd12492b6e6978adb10fd34be40d8a59104a28245408c4d11ae0dcc1108808989b0d1c1c58ac895b7035c3e7c7cf044218dc46b47cf903629644128a090f9d2a0645d860104362a0443f80d71a2e24bc56d89291a5a34bc36088251036282452c831706e6313446b4d2f9176180410d8a8110fe2b6c4948d17125e05e426c84eb09ca2494493869b0a8e1c742448d21096212b42d583ff125a03e405d8a7c9a5b1a9435386a1124e24244988aa318f12b6e68b892f09da1c645518d2d0d821a7c3518adb125934b606b8825103628244dd831706261c7433a8c3b12492a0654088ba9a2f0ddc2384cdd83d20f52662c275104320843604afd8d6e2bf2540c6011246214468b89290e321c6c498892f0f6624b435185ab15023314360881b14b23372667c64d14e53316369821b0c02136427384e1124a249c34d871d09121ac468f870b0c9a3312540c5ab043618041c983b112120bbc592879714b2173a3d9c6d30d5e2a041d984d48e3b0d941b98ccf11ad0fce38e87b307e526ae4d585ce9a2f07b468b837306ee235c4978a951246152c29d862d1831345e4918471125e2f3c2a5853b1a2d34ae32d83b30e1534a62a38a949a4f0c5c692c78f1386173a542c3451509348e1a2899e9a431a6c2a38d1f896212b406583e914d60c5a68ec471125d346e3ba87289a331abc5404d178c4a306268ac2110e45344e10d85d495b71b0438c86a712622b6c4844b9f83c62e7a688c64b0b7a2f6a687c64b0b7a17ba67cc40919cd105e1c98416973f074c04a4b058d5e2e7c4d4870a95d311d4331479d8b6e2c9c3ce8bda8b9317e4574892f0e3624a423a8b050b912ba62fc83651246214467c862f160a18d44958c190bf6180436b892d11761bd45cc84d512621c6449489e718ba0f4c1eb81c306820f0a26ac6e909aa2ba267cc4570c6e235c2fc8923160a30642a1889d06e623c2650c719154517261b2892310a21c6c38a89291262344437485f90c2a24b445d85c907a6079c4f3889d0caa0de438788d70ae233e22e4c6a3124621441c983b1135224240f782451a1e172463b8bcf124e328443f4d1186ca248c42886630caa279c1e9870718ba1724687c37711e12c166878625125e1c5458289309a1f11d4494871b0c4a24ba683c1df17dd333e34d8cce96071c6c49449d98762)) (q (ReplayFast.packedGroup 6 0x350417b83210d1608fc2fb48f992b6206c52c88f912bd2f764878c0117ba0bdc4914dd988ce11a46ec479983da1e626efc21b04ed37764f08b789bb7119c234871512ce37661d8870e9ba302cc19248c39ba2230a6ebc6d31a8137563598d409ba72b442e74dd188c611a46e7c6150cc535be6b7878e929f253c275888491f3311c47c4c0188ce11a46004dcd85f6041c1924dcb84362b446234dc986fe33641d483ce9b8f240430088b69b8b06ac09a4ceb92da037c4464aad8c72003c0048aad0c4e0052193c9870436240a18fc3270cd20c7a0a1c6b704be00446758337028604aa6e1c8c50c0225b26e0ca01026936fe52c8c469b7b19cc332832098ff31fc069871e9b77296451d4db9859208142e74db78db236ce34d8a1a8c5718ac6d94db585de20c26d9c63f002936ae1fb8553095936a622b86f49b4f066c0cf80a501012ee61cc8bb89b4714fc2a88c40955b0e0c0b686e312822ab25f6c389033a01dc5f64d998b920c4a661c0df0941320e06e8c829763033c61348db8756236a2acc3a706b101e6487807903c6213c2ac89a91985156603c81e7122a156446a86370e2d112e22584ae8ab3156415b8d99176201e40ef81e7109e243c5cf8559079e242447782f10692368c48d86250c5e18d448b8c4104421b5c18786f50f1e2e646d54d6d8d1e350a2acc84f121e01e45cf8559117e2ce4661c91d03ce369a59cc6df1a8527e622786628ab301e40b6884f121e2e7c0f389150ab2310431a87178e36246a2acc6e10ab21894344891b1a861c5c48e407993f22edc48e80790c6e2ade38a891a93f32ec403c86371236213c48789f9156e06824fcc909176201e431b891b11de0dac1788cc3109e243c06589db13f22ade03b8da893f31e243d0819d02b20d441c98c9a80f32ec446a89f9167206840cd807902b235b448e8bb707a624241c98ab7123636cc6208623122e23bc1b782211a5536ce6b6891d13f22ec459c81a1014e066c28e85a3176e01e46d88ab79212247446a8bb10c4a2a8c3178c410dea245c28e88ef0cf2088455b82f10e120c3c328878f1b5724646b7c9c315bd35b64fc8bb11672068403c819b0dee1c5448d862507a631040b68bfa967323bc6b68b391b5535b659c891b11aa0dd406589f917622edc1e9890919860e4c17889db0f121e3c4d787a1138620bc1a88159033a01e40538d6f122e08846b64d6f8c46310437686dd1ade15c46d14d6f8a3e168c24589150a562442584c603161135b62e286430c36198c2fc85cf0b561ba448c4b3981962354427890f0c5e245c4778221167224745db8ab7062e1e3c4e18adf0f66246259ccbb10c4a18d462086d70dea1a6c4fc83d707a61bdc5fd8d6d1ade05b407e819d0296029c2d38da694ef29dc41249f991aa2ec4427890f13f2032c59c890907a60e4c4d4891d0d9a36cc48d862f0c6a245c4778ab705e2088418987890f420d440ac819d006202026d9c90f109e36a61e989a91b5136c66d1891a9b3705b40ce4b39921e213c1d483d293f327e45d88b3893f32ec40cd815903422354427890f01020f4c1c989a9075224744848d9b0d9a36ac317891711de088417889f89b5f19343874bb1976223ba6d6c055027136561d382ab06b52ec66d68d9517612ece36d8bb29b5b152448a871b17632ec448d4dab923636a638a891c9b4f1c6448a4da5904a206c5048b6193762d82158c2b105b60f4a6d1c71b1229365611c89109763115c6ca4b958d8e2ec45ca4da185420b226cfc6e302da0d726cec6b10b01156630f85589b37366c48d890906d623ba6cdc3651ada18dc6cccab711dd35b600486371ad9365e38c891c9adb1b6431a86251882150c0b686f50d0235b41ae4d958a86364e3128c409b230864104872284c71abc2f885ed0d1616fc539873f04c5363e318862318cd36361a183389b1715d427c85a09b13270c6234d858bfa36126c3c79f0ff136162d586ab048a2d8c62485e69b0718e43138c669b0314b4071847d09b62e0a4a5c16d129535ae31b85cf044223b269fc34700c6053265dc3411a7d0f761ee8cba9acf19f46b348a58d7222921e0c6b3078102e606780b882e300340b84a198912286260cc6df0db61b7460c4d45809601342f8410586e6041269fc6b31a8932ee3388cba9963350469f49998d5a26624e3c043138d266e355899a97ff039465846d18f322ffa283c6d10a0d291e1a08a469acf1a446b34d5186823542091c00d024530f61a08d6a87e70f641f9435f8d5e0d7a570c6b9187922861bf88a094c3356c53048a589f62b822dcc607114910d634e85b887830f0421a479d8c0a1e725bcc2f116f102e617d80b882e31b8c0b84d6f801a35ba6a9c6131aa5353e3098d4e94331a6c50c4d598d663562583c6b1160d2d1e35c8b4698bf137462f4c2b8c6e30aa485c90b1695024e04480929a2318246884aed89f22bb26bfc63718b5307e46f8c1e9833248c60c4d218dc23482408c04d1021104602684109afb0e0c0d0819b00f605a43eb4d7392ce002c6b94d7b83fe0992619c2ef01be30cc1924d7985420d6a153c2a706c135de1fe84b289c7043c2718cc88feb1fd43764d758a72151400a4d7392ce005400987d69ae3070c28c858291eb0e9c1b081fb055d05c60b883090022001c22088f49adf05c41848011000e110436c838111eb) (q (ReplayFast.packedGroup 6 0x25e2536c40f19f9031610080c50d422cfc4c8898b0d4a086c300897d14da1f364b980df09d61f3420784f707d23002536c5470d3612242788a6c818b04bc33386690d461a943538b2f1ad6037c27580c50da61b7c36d86dd123626344bd886f125e319c1d885750e1e196c4f3844f18de14842a68b8302e70da445840c58d4e1a9463c86a70d461a7c34c8a9b0c7637ec2ba8ab30e120ec41da83ab123216dc32b8c410a76123c63a851f018a05ca6fdc6a50d461a7c4f88979076229cc69a86570fd935ae3528d6b0cf61a3436986db0dba25c44bd8c67080613c42a284ac9ad71a9c3528d6b18f3246c63c897a9ad71a9c6b58dfb15660ec44884d6b8d4a1a7c4f8863b076218a469a87ed8016004c00a87ec9537153c54d4b2f8d421af631789908403199c334820101be13ac35e8b2f0e3622ac625c53306ee2e0a597c6a70d4635ac5978981122a38244c14b2f9ad61af410084eb01be199c3348b2f0d46080435e8e1b1c4e037c3338669064e22bc62583129c3735ac35386a50d461a7c70d898112ea24544c183b10da629cc38686570af618ec70ec0130016005400b4e1b9ad61af410084eb01be199c3348e1b165f1b4c36f8b2f1161386e71186a70c5e3872597c92f0a5a0da45c146bd8d7a2cbc35286a31c3e386c4c04e1f8e361af2597c6a1165d1af610086a51ad6389435e8e290da6387a714c2011c4a389c35ec0df0d4619943348987064e1af46924e279ad6381470a4d259a4a0c4a712cd6b0d4a1a8c71286d31c3e2632712cd6b0d4e388c70e85c5071a1a6437a86290a8630a2711c6a31c4318bc4c64e1d9c22246a6b5c20101be1a843328669132218bc4c5821b0c020c4c3c789c31ad5258e38d89708403258c10086d30d4a1a8c70b8e1d0d46258c10086d31c2e1a9470fce0512f5387638d8e1b9c0a25d270bce171319386600582348403258c35386a3040225bc70889109c2f1c6c4c04e159c2227c2100c9630d4e1a8c10089811c222452201c4050806384e2218e0f802600541f042018e36258c35386a30402383c48d898d1c2319445394e0f8d361a9c35286a30d3e382c48c8987064e25e41d88a730c021224279870d14da15ec2a8864d1c1b004c00a800b0fd5382e70289f11c130ec468c420192c61a94351869f0d3a18bc1004e078cae29ca100c98d12f6122410049638d4226144b9896315462b824b1c6a1130a258c570c71b1321258e35086a512fa2cfc5a5869f0d3612244b184f3081e1a5c64b8ae1060614fc6c387d68403350c2db86510c061a5c2f78a730401381620786510c12098a701c4790ff538063288b06954f0c045534dff809e109a6fdc69b1bf537f6328896e9bf71b4c2ba848909e2151c50c8a4b1b0e1bd42d080bb031e03e26fcc0bb01f137de1ff84ae9beb13dc2078d1118020fdc6b94df3809201342694df1974e1c34385857f1bdf195404a4ded8092012c19a4a1b9546286a6f5c96b0a9e229a6f4c9850a9e22ca4e0c57b1381379e32885ee9bcb1aac48d4de397be01d445a4d039a0613326e4c5491acf12246b3443b88763722556c43b1559291e21d8a468c5710ec3154d5d887635725f6c43b17d935d621d8d74879b10ec1e64a37887628da651c43b19450c2e21d830a8d7f10ec35f4d5188763542091c43b024510d621d8434987b10ec61e4cbb887632ea19ec43b0679135621d84d4970b10ec5c24b9f88762e7a3d9c43b0f652bf621d8afc801710ec00540138876004a450c43b1141005621d8014944f10ec5134ba788762e9a1dec43b077926a621d89a897e310ec5f84a8d88762a32530c43b14c12e2621d8b8893cf10ec4f341b5887606d2549c43b15250ea621d83a8905b10ec4164095887602526f0c8ed06ea26426edc1970342145c0bb4dd980fa0b2422b80370341375e21d8b9f17d93756117828b005e00ac2574db7870e36da6c3c4ad007212c228dc51b0d2d29b63328669095a12c406583e914d9359e27989389a83040c5474c018c1211d42124bdd888214fc5dc4bd79afe18cc4754bbd87fa12ba5dcc9711162154c2a08c669683155429f85510891259e33285ce92c716fc348840f09e629f45038ae1009214446b3495f89d61b024adc3e90851255e3da840a92a70dcc4df494f8e561eea491c10f19a9243e4e3832491eb23d41ae48f98436366246fc2f706411de63bc827691871a3426b488584260c5a3ccc6b916811cf606b831688d3015c39e872888cf091418f446584262d9a231c2f7177110f61d283d08877230c1358bbd0bf210ec319862f0c06237c4b1843d08c6119c38a871b1bb6259c4ab8c0117ba248c3cb89cb0d8e0dbc41588190dda1b0429084d90b3910f6232846708d21a7c35086a30d4e1a944b3895f121e254c3878dd517ae1a2c19985f68877256c5de85f9118610ec21e88f9185622143cc860912bd1e666ec89670d42118c2338d0d0e3213644ab859d0f32151c4a7488592b6085c2fc826b121e1a9c6a089671b0e18244af824515be274468687ef0ff21be426c89cb0efa1e6418f8277026622126c3c71912ad35066eb86af12be2f746c38ade91f32ef42fc846512c6376c48786a711f21b0438a871b09b2259c4ab8799110a13944a98cfd8d6233f247cc8c312c6376c48786a708ca119c2348819139623e438a896718021c3c35789230726) (ReplayFast.packedGroup 6 0x1c6c4484dfd91d60e244584df584d6382c2ae4df39c1215725d7c34313b12bb60058015175d297e36d86dd002919a6525868d1c01101634e84048abb1a845a580c3112621cc352897d02421574302c3431a5a098452f455d8d42030c44986a512fa13ec5a586a10186224c1a186a512fa048443981550aba234457b8063144d157635080c311262d2c1a186a512fa04840a880cb02aa013c43986691be61574302898b0c02086c189878f0e6609dc11f8a5f14d918165a586a10186224c352897d02420d0c6f9855d02aa21cc302455d86860ebc576855c9be71a8406188930d4a25f45a581210d3e0d0c2078b8495ef0d1412c8334880b101457b4dab88f21ba26adc6dd0615247e36d891e97b715fc04a46058b6e18145938bdb00ca0b8404a47138dba15ec3894d2d83d2075c04a4a8f82422a3a692c6dd0af61c22555c4f515552ebe00988069053002c00980150fb91c0e414894a88671a3c34683390e0613420eec1dd0865097e12f85f2951b356c5d38a8c80b7016c0ab4a6d80ca025240fc34504b2328c19d47cd8c62002a185c57b0e19030e34f80c306161a8c35387cd103e31e448c857507620d043868b350d1e36ac692481f86161f34061812f0d3e2ebc2ba881f14d92ebe34f8baf13e134966ac89e7178129b627b8a6c975f09641d88341103e0cd419b85791aa92e1e27881e70a922f8a40fc25907620d045c3870c90231944305881e8bdf17dc40885ee937b14e44de481f903e2c1a295c6570b7a17da185c0c30f9a0c2c35186a71a5a25bc48c898101be13ac1a08d25175e14ac296898d115e0e344ec4dab801a00143f54d2d8d4e1a940618d2d12ea291c48a4d2d8d4e0c2c2768dab1a5a244406f8baf0a5614b403cc91b11360e3403c4dab8d4e1f340618d250e2e1a9c06187cd1a4a0d9468c83ab12120da46bac079113534961b2834113b12a764bd836b124d259e1c68c3c86171f3418586a3130234944c38e1701861a9c351891906821a7c1d88b3509da31e433486d30d362a746b188af11d2035c0e6837304420c445bf87910f1e1d7c4e181350206299419a833900960c1465887eb07aa02b402784f307fe10bc2fc89669a4b0c2c351898109da1a9c48c87cd1a4a385a6a8c3411aa2012c6a54d258d3a030c1a0869f07622cd463c86690da62a746b1863b0e1a22bc474857b01ae07341b983110f221d7c09a810306720c143f58629001531e635186a512f10c2e3e680c30d3e1a9c1858d2512290c2e38d86a718f21f34061869f1a5a246c369869b0c16194468c89f90c4a1c241d5857b061534b634f80c30f9a349612c83b106820cdc3478e1099471a4c12c85f31aae031263cc7cd018604bc34f89f104b20ec41a08337066a1a3c182812b03821c3263bc5511c3931d60b68e1c97730ee4180833e968312545a08bb89897095404a4b2f870e0d723e6c0c30d422d2c59f86a5148e25f2332c48909e636aa100c551036314fc6b940c5860a34b2061c6a10186234435186a50d4e233446388b9076237ec06188c90e36030c35088d10d4e22e41d886a3119a346446740c38d3e080406280c30362199435186a704721f341d889f1123224442ba8539160326f436d86570e111f3611c86a30d3e34d43e6857515661c3c36d8dfd137b15142788d750016004c1f18a068f9b1a944de89688ccb08040d8866507620ecc35389f1109e15d44f3866793ae26a2332c2010362030c35187cd0cca037c580896e8ccb080406280c303621a8c3e68665160225bc275866718ed2c0610081b101861f346fd86658d4a25dc4b480df0cc91f3634f8d35025e26f455984f10db62f8c5b581e70f9a328a4dec6a50d461a7c69a89f112f225dc23987ed0cca035c45481e713791996300821b0cca19a469247cd8aea13c4625444b8896169a239c6db1c0d06c610081b10d421a944be80c31316180410d8b3f0f9a08020d8c6a10d4a25f459f869f09e206c42078b0083631a84352897d1bea2cfa061c0c5040206c435380c30db61b74597870307620ed41d989f1109e310404a89e718ea11cc48882390b452cbe0d880c30dba1b6c346867b0d460314100812f165e31e411c8df312de37ee2ba86510e1d37ce2a2854909e2100c6b5cca3096531e610081b1165e15d438780c30dba1b6c33d868f0d4e1a8c06286a118f2037c27586670ca231de45781e718ed31e663c85750e1e25bc48887450cb6303c22789e70b4531e6278840319c92cbe35281b101861b7436d86310fd9030e353820103620314097869f165e08e463c8ab30762030a63cc6a51bf615144b44b2f8d4e08040d88b2f07620ed41d989f1109e15d44f389d701292cbe1008b2f0361030e488848901852cbe35286a315662cba625c46d0b39030e2788575149637cc34e8ab307620ed41d583b30252279c0618be3194e251c2a2830a954b06840cc837f02ed26f62a284fd154906c606282010d4206c44b980df09d608e433388b303ce1a844de41b18d421a7c59f86a512fa181420781b0980318c46b946678cce19a462549bd8d4a25f427b86a10d4a25f459f8b4b10e6169c2d08577164e11dc1308094818b080434f80c50d461a943538c01123626344de897a98eb13c45aa4c018d4e1b4c600857515660ec41da83b3109e279c04a847718df13dc2d24c018da61a943518b2f9c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8631a84489d3f0bb43408b830a42395274ec2211d37172458d4e959d2a1bd274cc70b0dea1f246d4861b1d27110c7494e9788fe128274acab30d6236a43e4855a9d27004c3b94e91916215344c145db8bb62622747c52d03053a3636986df125d3a2e4a18dc5837a14742c04c3f88be3a02334c4df097219a461f803e834f069c6e24e8981be393c26f8e87821e3702742c7890fa6209a741c10f19953a0622e8ce712a137be386870b0af237ba512c51d144939fe5ce870a87db03741f642fd8aca209a14cc2fd05322b4a73ecb1911a539ee03380ae9cf318942244e678dc2399a73bcd7f1ceb180447c417d8c6234820bdc17d02f61282668c2f119a2276a739c0e5043e0c5a738c72305e6083458b4e6f8a761fea736c00d000a201a735c3210646092c12484ca9c27361c25683f71c2502ae1fe842b084a02ac035802d0056327a734c0cd016e04d2733c61f06c1251e37089469ccb035c4fd4e6381ee0682730c0ef01ee005a72fc3fd0c2638be53c8e2f193d096e12d83349bef03d46fb4e5d80760f826c9c6351b25396e4ef899317d1016e07a805a9cb31bd431a8c169caf1e8c1a84a3d80d2140c51e4773801600543b94e2794da109a1f6c3ed094d31fe0728c7e9a1b1a8c686481f8d6e207a70bc6ab1c4d279626d89e4951b1acc5464b6d8c1a2db2547c6b9151d1b163568e168a6f1b1429b4dfb8d6237ea4cec341133934362fe8d0c9b6312246d84df18d6637c240fc607103d35f65568d7c9a570dbc6954a238186288a5c2c6b9170927ee06189fa9637030c58d42a787060a9a715cdb71c55389e2fe8e26951b0d145464ca38d12328a225c545089510ce359843296db13ec5b649238d5a248a0a1c303028530ce0618c32972b0dac5ca4cd5818633526cdc3871b352046022881099bf140466f4e0180ce380272ac6d30de92cbe36c8b2e89531a742544a8f86862a3a50dc69b143534fe0f48d3e90a7030c4294e3f8d7238fa719c5871c6531de2a38c76876f0c041db47138d621c4a692c6b11a492ee63598bb8954f1acc553491f8d5e247a295c6af0a55097e35b825e97af17145eb4bdd892a2f726c1c6371b05363e3178d8e894b19c42524e5381a60bd617a83109ca3012409380948d970be4191466d82062ed229bc6c90d9619b429b4b298d722ca2727c2ef1841393636a86d7089109362a78aa883ef07dc12642a782d2066c29e854d054e1b840094e4b8cc6189432e4e49885213dc2084e478c2a391412a82889c8b185469c80949c87018c0ab4a3d8c2a28f21efc3db07be178a5a6c47d09ba1282286c6b716990596286848102c9390601384a69c73037471c4e3f8922049426845378a6e2da260dc6f50db2306a3cac795093d38f63d3837a95531b645544e3b809e0a2a71cc053027538ae36c83871c5538de23f848102c1366e2a18d9a9c6b0fac2534b61934a2d82719c4ed17ea221a201c68d0dc61b842014e318c4a35ca717c0f51469338634d848b19c12d762fd8b5c951703941f88a8b1c5927f607283f11c5a27f42534e2d81ca32da563c387158d06ee1ad81bb06c137d61838df4984f034c61341bb837605d2337c66f1649274e18489d29c571bd46d485431c5318943a242a7861205a415380129c4f09145f24e25848a118a70ac21d1c2932062fe8be90b561e5c4d28a5916c612742e84bf997f229f456b8695190135963448d6498ef14fc63b4e2381c626fa201c4030969387e36c86f4929f253c2064ac782da2b1a70dc45b0101385e19083230222271a70ac3f10ba12a1611083168b73096435b86070b722a12705c06907fa184c2154e018c2a35c26e9c66f0cd6374a6b8c479085932066b8835c8a6b14d4640415387fa183c21241518d7204840a98151015229826fac6d90d361a5a6bbc69d1aed07fe18081fe9be7085c56f4d7b8d2a03145a34bfd8bf22ff2625c71b131930e66f68c4b0669296e4d289bb14b50b6616c8d7a97d71c544b84b018a5a26aa132c5571ae507fe0ff826494db011c5364af78c6a308a0ffc33f03fe0d6a563c5430335099619f835b05b209924f2c52d01c62faa4d6c10112550e3e34d838f1435204622e8c388cd301040228bb510b917be07580f110190ede35b8261076e0cfa12fc5bf04bd1576016803b0851030e2ae8c790d461a9c48c80c3111e048459f869f07620d0c6c68ded0d1e17bc5328dfa8bdf1a8c2ae86a71232030c4478c7902421a7c59f83b11b1a0d0c181868f066a32f4132455d8d4e030c34f855d16022b1c2f789f110fa22e442784f90aea19443058e01102226b4387868d05be279404a45ef8d3e157456386690bde096440845ef8cd22b1c2ae86a501861a7c444834504b2194430585ef135a1a4c5464669958e2c042ae86a5018621dc46381210aea13e43344ac78d4e2b1c48a8df30e2d2b1e6f98b010aba030c6fa8e0902420ec457b8ac7119d37d66f986a51c1537ce580855d0d4e1a7c6f989f11bea22e26fdc7ad17b72f6c3864df58ca2182c4fc8d251b2536c609084f515b6338c1f14bc58aa22bb2580c55d0d4a030c6d88b0107622f146fd8888960337d42ae8db10d4e030c34f89f110fa246c2ba84f903da2f8c11c8911194e2c026d8c6a71bea36c43528df51c16030c704855d07620d0c6f681210c0a0f52705c9750e3625ea704c88b1c0f) (ReplayFast.packedGroup 6 0x272c40d8a691da208fc2fc828b08f239ec51b86370c6a020a434c86b131e0f4c4d48097075624b41c9890305de09ac4ae8869143625bc6108cd50f121e3c085806708f239ec4e5878317ee01b453488e904420af414a8d1a956337bc6b1888f09da1c6c4c687191546263c1e089191206161c43583c91e7e2ac44578a1b173e25bc32a8cdb1e5d2ac60e3888f120605e406b81f11d0e06dc55889789e7f071c6b1888f09da1c6c4c687191546263c1e089191206078c45780d71d0e25e43588f130e1a19342bd86351c1937be6b1888f0e32263c1e089191206030c4358d5d079e0f5c45783931352035c4df8789134a272c40d8a691da208fc2fc8dee9ac71c644c7886b068e358c1e783d703d226a26b1c71b131a0e2c30a871b131a132445783470e322a8c4c783c11232240c1778f370b8a21ac41683d51a5a1954789841112f201a46c08a5515ea25ba264c38d1a0d0f062c38f370b8a0d0479f8719131e2f044ec86b307620f0459a886b1c8e312c30a838d1ac62a8c0f8823b0e1a019c23c803b0aba10bc26484109a7b11e404586151a7a198a79fcf3f07623ce279fc86b1e723cf61a08bc10d661eb46968d6d15193cee1c08d489e731c644c74eb784a23ada783c369125932d603b807b00fa0ea43f58f0719690d4e17883529e6f3cdc4c34e2f87fa14047174f378e36388279ac5430aae3c62799c601147a2332798c08b012207c2797cf1312f13cb63008ed09e57152c29d86291c193ca631a8f169e4f11d427e81529b5b072c6d64f258216072409a4f2387561b7c5594f218b2e0f524ebc86b078e26a44eb86310c4615c47064f1f89e233f25f8cc6f17e21ef278ec53b1c193c6e29f8f198c4a383278bc6d70daa383278ac1e707ad3c4e358870a9cc714cc5a6430b8d62189c31c830b1c19346e68d81f6854f26341b2837506ee0dac47488af125a079c2a48aad1cc61fac07782a69cc701ec73147658eca15bc3128e0e9e23151c38a898c9e1f0fdc2378425082233942a2871913013c361c1855903393c2e38a898e9e131b7436d8e0c9e0f1b8c3708e0c9e0b19544f34ef1931a1a3433d8987064e180438a898f0dbe24b4178836b16360c3c26c878f0e62270c2908d1307d2126c256896e9ad7204426349bd8aea3bc44de4b538a8a253e29c8d6a8983130c2608109129d100e34e840285eb033417a428d80d2183414644078a3a2d4a0d3c03508aa101a00ec10f01be0bbc06187c70fa2272c50487371b6a0c941898137026a069c16987cf003a026c4fa460b81860bc436687208a1b182c651850c8237124408d84d28feb1fd46f94f0387ae0f3c0f483a898271b341a88ad302b605746094f0183d20f5a77fc325064206ac08a46d193ce1b4277ec4e50d810a161428424825b02ec0964b7b8cf22dea657c13d017632ba77dceb1061d383e1ff83f71c1d196636d865882e73bec60281729df724141b888989ccb043c7324ef981861a9447e4edf89ca34320c7c54709fa1a6c31a8625138a063c67049c588860054005801307c20f94256418f819613f455185470d361bd423a85a706ca18dc2ce862f091615c42568873131623b41f4818f123a241c11082ef062a1e3c4e185d30baa16ac2fc898f0cc6194c4f3418f8d3613f42a3848b095a0fa4551863708ea16742b888ed0c5e262c4398d8701961bd42d386350c4a063c1b2890704423b7c4688601062e27146894edf89fa151c23a85a70b3a06dc1a08a1d8c2a295472380691dbe08ea0c7c69b031e287467086951def1a1c7494ef58d8e1c82779c0d709c537fe412877d103227341228c3704ee10246ff4ef18aea321a777c10f09ca1a9c300821b1dda1b0406680db1032206c4e587d314b20c9412082450e3e1edc20684c50ce2173a776c6a70c0227845b14eeb8c021b02487c2f718d2243a774c09b03a1273e06185ab0bfa273c6234ee78cc63534004803b05160b841344ee5873227ea771c7890fa6339a770c39314d129ae53583149dbf004407c4edd978a1bd2751c6b31d451dee10982ef048a1dec58b4d798cf61a041d38d789db721dc1b2838b10f221ec178821316352f1629f8bc495f71b7457d4ed985e208841b3830e8ab30e0c5cf82a10ab13b5e061887a9dab036427142ad855a0d6a769c9a510363b4627686c09d9f182c6f3c6af1bcd3b362788ce49d9710dc22086428acf137423e8ec90ace1efc4db87b5022210342624ec989ba11f462f84c10222253a763c54709593b1635786510bed3b0e36e86db002605da3eec7eb0bf61f72095c1b302553b0651d892a9d7f1b7428f41fd978207bc4f38ba70d1e35620fcc1f903fa0cda0d6c1ad10a509ee10d827a9d7b199424489471ace15047494e7f8aea1ac464389bd0f79250e35986df1cfe250a3f8c3050fe13aee2bd88149b8337044df4cf1819633c275cc44d0ff53ade11582889d6b1c1c4eb4e879d0e26fa68ac2251a293ace36089d51061067e0cf80a5033530ae3128c2a9447043c5114ea5891e15ec2684cf98fa633e24adc40912b5284e50986c09c6b3a944bc4d2f81b234ba6f7c0a9051d2e9e3598ba71bdd14a62948e349d630bbc17889089d5f15943a74ead8c4a3872755c62518513aa6033842899a31b1c6684ea78db6308a637c4750aea31ba752c90312462462655cb25195630da751c3b9066d)) (q (ReplayFast.packedGroup 6 0x1b44c08f2707fa104476685450a72124e3118e0c861701b44c083a7119a240c435843b125a2cb438288e883bb240c0368981074e0774153898d119a223c4358987064e1804185882514120c5c0c280d719a90c2e481888f00da2604061886b0d821c54272898f17e225e20eec8cd1206223c0368981018621ac34d854703ba269440d862f130e180436084e512f21d9476641dd8d3601b44c0854703ba223c4818493061623a445782130e79124e65a86411e2d0e9e249806d1302240c1d382a70d36151c0ee43a78fd6263431783a7125a124c447890300da260464e81e7115e2de43f5898d1a361b342a386370d361e2441a886b13ce076c06184fd08ea1854787859d15d21594322861b05c21bfc7068d570732338450e89189a3701b40c789808fd7240c447806d130232740f388af01ae071c249886b0e2a263c0fe8e7f0fd5327648183a7125a0bc4249888f00da26044358c9d131a1c544c781fd1cfe0f5c1ea891912f20e4c7328831115e1e5c2a48389134a275c4748ed9130d3276249806d13022eee2a38850874f124c0368981074e2eec4c6869b0a8e0e0470f4bbb8e2a2eec4c743a79206223c435843b115e035c0368981038e279c1d383cf0702263438a898f03fa3c8c3f5c91912f21394743470583ce3272249c96f0e0a346c119822b0fd60814447890301be01b44c0886b0c5e263411c8715131e188c3188e0d0ae2124c75f883f02d624b445785331729346e382862f1a3618444c68289052208fc0278f0b111e13ac48180df00da2604061886b03fa24641778e4f140628843c489790206272c7708be6959b1a64625888f09d6240c06f88250f26282429087bd98b20af449647059206358c4c68239159a23a4382820500da260443584750c2a198c1448d390c3618e417080951c1a279c2b98c5c8e0b223c6b1898d1206346c3de806d130221ac58c879108ea18543af87050cc52b366b1898d1206223c4c38d1b0f7a13ac036898110d6088474d8b190bf21e443af8ae90e0b2b3438a83d50e0a263a6b1c903111e261c68d87bd0d0619e4275806d1302030c4358cb511d2088458c8791134a1d7c40d86c10bf211d45748acd07aa1c141718e4a996b01b44c0838b0c5a190465a47bd8f7a346e1b2806d1302240c43583cf07ae3c544f388af074e3c1a3dec7bd131a223c0368981120621ac23a86151ac618dc33186350c4a1e44706875f0a76346c56683d5191e0e4c71a4acd838e279c25b804f1599346e30a806d130221ac0fe8d3d0cba289c0488a5d166a391c030823a8f7b223c68d8903047201b44c0886b08ea185438a898f0f7a07f45678e3513ce2d626b1c88f00da2604481886b1c9e316448c892d074a35a44f383d49a37240c435837706d63356457843b125902f60d080bd1e192d56036898116aa3c2265acf1d0de9312e03689811e5607725fbc52103b92af63598abc96eb0eac6014b1586922a0e1d2830106b52576556886b1969228659d838d1e2e1bd2434c1df068e01a427d81568fbf1404705458d82da369a26dc069068e0a421e0cd150f4d0af61c086991c3d0aae481837306ea22bc4c6869915510a0627d8b14817b03ec0c480bd031603f401b828107a506260c4855883bb240c1b286f51c3e3c5c496864106ce23a20c2c2f106d60c3a036c9031e6e0af4466821b018621ac155892d05e2077445783690e3626341878791134a1cd440d860116363cb426c84e109ce163c2c6888f0e3225e44b7898f15461ac4244869b1a8628dc66f8d2d127a01b40c2818702b2032c75d84b10966154470786270105077662582bd119a3cdc3008903055624b4178821b018621ac185896f09ce1b0458d882506ce2824474831301be223c0ef81dd193626a479c430b871a3ca46d942ab86160dfc15e886b09b621a41d483c111421b846ca864f05560c0418387de914321ac15e830b09b621a41d4837f079e0c2c15e8349126e383431a8c4a878321ac15e830b09b621a41d4837f119a3cdc2e28903173e02544508c9b02ce2574157830707823bc41ae495d86160dfc43582bd09b621a41d4809502ce2e7c1e88b75069121a61bf81e307ae0f4c310c3a50691136e18581df176e3ce21e0c3a9012a059c597430b86160e04625430b9e72161c1e083ab07a61b7c340867911b60d740498d430e161c34310851d144a1604008830b055d0f0636f83c10e36263437a8da91e350f066258903115e25bc07186df0756161c31b8e950dea36a447489790ab60dcc26d847d1d3e2a0a15ec903057a21a443582bd06ca0f04496843b12ba0f4c5db8d3d07510f0615e83c112052f6e1a38f02956314fc615495d868e185415e858712060f244ae8f31156224b41e0c36b06ce0f02558c2bd06ca312c36c8ab10d023cd45544ab19b3e0d6c6ca82dd13f238324aec86b057a240c5cf8869915e1c6c1b983c1931a18dc47442bd92060f0448c82ef1e6e2574435871b131a1c644c78aa31ac6223c2768869071a0e041c588af125a23a406b81cd16f208847438dc116fe1e3c4bc810b0f061ac46a18a37057a0f1c79f4a378d6226a45ed42bd84d6025c23c8e7b0c6a01b404182bd00320a544fa48699ac6223c2768719131e1c6c4c683c11232240c1778f37018621ac55883d307260eac4d4892d10d222bc06b81cd16f22dfc3c489a5009e) (ReplayFast.packedGroup 6 0x1c5454488630fae0ec46f68c0f1a6a2bc41a083290052210c32685ff08862c6c10d821310ce18fc3dc444b80960124225447b808e012426c84e102aa07b443142ab855621ba225c343066a0ec460642ab909e003c0028049001a1c6c38a88630fae0ec45f341dd909e023c046808717420774024804b06020e9419f41dd909e0234043808f17420e9442786830cf20124025808d010e023c5d08bb910e600340ee871510de0e0437a8b13117d0776427808d010e023c5d081dd0cf201240258bb910e60934153c71510dd0776427804900960234043808f17422ee4439800f000a003405ec719002d01b64e5883110be2e1c6064029805223a40368637131901b601488e900da260448180bd047225bc29c85450c4e3832014c90303ba25bc014898d047202f6036847b130100a61538903005207744b780e3115e032c05e806d1302153c34c88a0854f240c01481dd12de038c45780cb00da260405e81ed054e13e4155898d0a9e2cec2d0856f1e310aae15381dd111e25ba153c903130e08840ee896f12f20aac4c6837500da260405e81ed12061c5426e82a68557240c01481dd12de038c45780cb00da260405e81ed071a153c59d819b0342228433c850300da260405e81ed10d6169c2d080a70a3a06f404a8e0d0b0a0ecc32c41dd8556263431781dc855700a4065806d130202f40f684ff08961c544c78b55194e38343268b0708223c9c0ee42a7931e1b4474d4029817a01b44c08bcf00da26041558987017a00a42088f3312f207744b7852114dd07764c381dd054d11ee5e780bc854f02f4036898109fe240c11081ed131a0a9c38a898f16aa1b446538ca91c1a1934539891916ce1fac398402980da260405e81ed09f200a44b7849303bb02f4036898103da34a2014c029111e26340368981017a07b41e986f3152900a6447898d03ba02f4036898109f212e415b81ed0f7a15942bb880f08f6169c2a5854f127a00a4041480f8726240c1558987044202f409780c310d6289c1d4809512323ac449682cb14ea0d9c366878913f61e8441a8351069e1bfc05b81a90536192440781148f7b01b44c08ae30179077605e806d130213e4435898f154615d455981dd13510aae15589790f7a25bc710888f80da260405e81ed12061c5411c8d8b131d1ef605e806d130213e40f6862f0927263438a898f0d6226f45f142ab855625bc317898d017a01b44c084ff03da1c544c78ca71952124a155c903097210443de88cd042601b44c0888f165a0c5c496837506e60aac4c6854f115d223e05e806d13021e444ee8b4d0fd714845e747bd80da260451e80bc8e0b0d1c1c08f02887b0d0c21e46d1817a01b44c08f3318de10422ccc73116de27ca185c6df0e161c341858b9d06b60d641848a24861700441838a2506b907760f58ae4817b02f44b781dd0b32263c368830b07961c544c6869b1e521bd2368c599131e02f44b7806d1e222602333c2e30cb916660368981017a25bc0ee8903111e030c435859907260f241d589a9076224b4758847b123239fc4bc84e510621e5c4e589a510322de436088af0bf2152475a86628b3301b44c08903111e030c43586670616071c4f381ef03ce1954457870f01ae15d42cc89790cc613942fc86c1104a282439b8b79026a24b408786df174e2462333c06d130202f44b7888f1206151c2a28539054e3c247068ab30c9a36bc4bc859309ca188c3138663130e23a42fc8e9c861701b44c080bd10a225ba05ec30b131a240c38a898f017a08e40ee806d130221ac31886231c1a15c436883c90ccd1b463878f0518b90c9e2b88c5c817b0c2c4c6888f09d6240c06f80bd064e209440d8a090e7a276c457837f12590c9e44781dd017a0f2c481830b131a261c11c84eb00da2604061886b0d821c542fc8601131e11d462e8ae9119a2b3c2b885790c360254706845b1cf502f6481888f0616263411c84eb00da2604061886b017a1b0438a85f9131e11d456789e715d20f4c3838c5c817b261c185898d111e240c4128a09017a23a41108375163102f6447806d1302240c06f84eb0616263440d873d115e079c4128a0913b624b411c849510d6257405e430b8616223c48183270da21a6462587bc8da30c2c44784eb1206037c0ee89870c6e23a41108a7512320d0446686778c0236621d3c9bb093219dc3648537136e060405c432780da26042a5853b1e310c2e481888f09d6030c4d2881b0d8217e43c8875f0f121f4c0368981092a077431789870c0223341a084751232189431a8e0d0a760c2c0e384b7009e3b9c7248cac861701b44c08475191e168c17e897883bb240c44780c3074e23340ee896f09d60c2c3608601130e38841d388cd1206223c0ee896f09d6030c18586c10c02261c03689810c6623a410984750bf2037c43582390e2a0dd44c78b1917e21e44208897913ba398c51988af07d2079c21287050b450c2e44781dd12de13ac48180df104a206c504832706162632193c8251412206c368888f03ba25bc275890301be0e9c4668acd064e2d845fb8b188da3223c0ee896f09d6240c06f83a7119a030c3688987064e1d9630086c1104a28246cc430b8e7a0c2c457473d86ee14cc52d46d183ba25bc4818699131a08e433d867900da26044358715131e350c4f386d118ba1c161eb89d71e4107760ee869d03ba))) (q (q (ReplayFast.packedGroup 6 0x110e2ee882c8823181c01443838c1a00a21afc6b700510ca6304802884d3177413442ab8bee00a2153c5f10051099e2f9802882ef17b401440bd8ca200a2047c5dd0b8502362de8028810f16dc014406d8bba1042026c5dd0cb9012e2ee82668093267c014403d8c0600a2007c5dd0d7500361d586df1e2500160078005001a0234437871b10c600f4024804b08861514036404b8c4e05dc4234049801a00f4046886f0e36218c00780050a7201b2023c393079d00f6023808d10de1c6c431800f000a003438a87d70c4e18e4319844310ce021c368802910960234437871b10c60014006800f007a1f9c05e86a705de0ddc0478dcb137e210c3c789a51386206c56f86c1040a11ec0264047811a21bc38d8863000a0034007803d0fce02f40238049108e0de442583290096210c15380290d061364515804c8097012c023800f000a0aaa194c84b017a02344378005001a003c01e87e7108e0de438d8863011e26fc4d2881b0e2a1f5c353804b008e0ca41a3804d0c2a1b0414580870bb21542194c0bd011a21bc38d886306322f3c1a4404d811a21bc38d8863001e001400687150fae02f418c804d09b233f454442a784d60234437800f000a003438a87d7017a0c64026860906bd05de002800d001e00f43f3808d10de0de438a87d7017a0134025852b0c4600a4433884b01ff0bbc4f782211add0236312800f001a001404680ff102e148415384430a76144400b87190fae33d431b862f02ee219a043c00f000a00342fc808682ef0014006800f007a1f9c425817713550a9e22b808c81ff14fc07f408d800a0034007803d0fce02f4353808d10e61c644318637108e212c0478373137e269440d8329054e1b02194c08d10e61c64431800f000a003426c8329179e2a22194c04d0092133c31a856f08850a9e31f81778bf2012c023800f000a1714300823b0516210a046c62f000a003c31b823b011a0a9c421408d817a212c177862f10ce18dc4238005001a003c01e87e706e627bc3c789c30442180405e82ef009a012c6e585cf10d616a4762403d817a1a9c0078005001a00f400b871b0e3221bc3eb8aa115460e3440b84e7011a05dc014884b0d82206c52c86370c5e211c433822115bd0c9e06f822114e905de026804b0a561abc32885f70cfa39546d48328811b003c002800d007a005c38d886f0e321f5c2fc862f010f1f743288d44807b00f4002854f10de003c006854900db205c11c884a807b00340368005001e00f419387150c6e21ba036c44b0c4e00f601e81e7011a021c002800d00da0e0c0bb844b033a10e40404383870621bc0078005001a1c54193c7d703ce0c9a225c00d00da00f40f3808d088605dc22d819c870700f403681e7010e0014006863501021a7c0ce406d83ce0e0c002800d00da21bc6db8a9901f901b601e81e7001e001400687150e5e1f5a01ec37f06ca079c1c180cb0b0e05e405e86a7063201340078005001a28c417b838d10de1c543eb884b137e1e243c889cb0ebe2a5c73680fd18d23c7c036885f15120e54087803c870702340438005001a0e0c21c8441089621bc3168081034206641c3817688970e0c2208439011a021c0078005001a1c543eb844b01022a92225c08d001a0e241e9819b075605da1c1c00d08960e0c1c4819b0d3f101c62e444b889602340438005001a1a7c437838d1c36376a34fc00f000a003422587150fae1a7c19384428da31abc3288afa8d3f0034046843702ee116c0cc4683842617fc540444b810e00141bf8e1b03410e0e1c1844a807b215401e81351dd204da2ebc5251d2d023e065808f011a021c023804901c6035c51c883b09fe29322a8c04d008e11d42144493998a027413b447b8096011c520444b8342066c03e816d08850a9e02580470c2a0a2a0eec0db196d02f642780bd0d6621cc15381dd071a213c05e86b310e61a0c33c87190dea153c43141dd83ba003c002800d0fce112c1b4884a88970014006800f0fce212c427844b03ba02f435988730d72217c178855108f6124c2eb884316361c5410d886f0c7f18bc43345d78096112c0238a448927213c05e86b70052012c02384928aa3213c05e81dd0096112c35b80290d721a7c023800f000a00347368a8916f2269440d86c1092717e42ff828f1085112e42780bd0d6e00a435c869f03ba003c002800d06820d0c42588431cda2a2431f43298a86110a155c28f050e175c11d40ff8aa2110a05ec329001e001400680ff002e0aac0ee884f1096030c05e87d7076237b41a08343108639b470880290bfe3b444128a09165a18dc3dc40bd801e003400280ff01790ca60078005001a03fc00b8ca1055503fe1558493109e0aac07f800f000a00343eb8a730762193469a844a81ff0ca4155884f00960124368883b068607b419d80ff0d022a6a368c84f05560ca435081dd0096011c368884306822912368c00f001a001440b84eb1096037c178862f10ce180410d8a770d810ca615581dd109e003c002800d0652005c38c87d715460ec45508e11109637b43f3802901860d041a188431cda29fc31fc5ff1bb90ca615585470d36213c025804906520cec19a868f0dea0f1c428432985560ca4249c6d70daa112e31a84428653151c34d86f507962142155c1dd109e0134025800f000a003443782ab10960bc41b5844b0e36) (ReplayFast.packedGroup 6 0x51c4b584eb01be030c4c189b1122a00141a088ab1e7624a45bc8791134a1d7c40d895f0bf2291419dc25906be207c024833b009e310a4d8c0df025e030c18c82ef1362261452e895f0bf218bc31286350c6e3ab44bf88e50bf6088453a878913961f4c41a8ab9156624a40b88ad7159a25d441886fb104d2b36225848f081e2b343684ad7825206fc0d983d2959b1b5c56b85110dea19f43408267158332cc1b04ab381861b341cc836715652ae60618365070224a436683991567118c5658923047e040c4ba85f5091e191440b86d0952b0ea41ae4a5d904a282452e49b185de037c06189b114bb29d4317897f04422a524d8c6d3134a127440d897512be17e44d88a458bf629f24d8c0bd13f23494756484f9362257a24ec10f09d61e244d289cb0fa6206c60a8325176a257c2f0847a828f260c445814711920d1c24e8a45122a213c3d689f707aa30e404a81410c2a2972427c97900c60a344274aa5954a2a161e783ad142929364bc83d4948b0d1c26488ab149a12744c2896b1c461e244e58a85070224a4231823f14892a161a383d7079e285416f8a4580d22912526c36506d228ac494449d92d6132445580e3068e030c3698843122a0bbc24e86b11a8628545058a3707ae0e4c031836513f6388c0818789134a05544e5881b09b20c845fe86c0893b25ac4ca849c90870ec4526449d94fa12742d6c5fb0ca5127607180c30d822094504863711ca125e1b98a84828f222c4b580c3130621844aa826b14fe051c24b8975132a11f4317897f16ee1b043298819104a272c3be849d152e2454455838d175d12761778a8b08d1125e53e86d30d62350c50a8a371792245453f896b0b8a194c27d893d08f201940d38427081218040618dff186e361436087fd093a36ea0a3ca7f04d6222c4b580c310c225544c2862f12fe2ddc2d686c109b213744ca8497071a077c552891515660f4c1c98c810c7e051c4948ab91529051e19486d910860ea40a38d7095732b045964ab39572222a552c34307ad125e061826b111618bc5bb85ad0d8226544b584dd09b229fc4bf898510c2255445580e3154a1e243c789c3156624a45608915068604845c2863f147616ac24b860a95831e244e5846315962a6c11f8103065217c2559c88b14fe030c135862f16ee16b4360899512d622ac0718aa50f1e270c3c489cb09ba13644bf886112aa1b641c08a8f122a0bbc54d83290c7e210c2258103064a173c11f85a904cd2a6e3c789c30e661e244e58a3b07e211a22d6c26b111618bc5bb897f14fe25ac412881b141229642d6899515362a9653a8313122a0bc45478928953725fc1358b771533127468945ad903629644128a0914fe218449d89550c4a18d460e85d50b9e366470e802507d616b40698505136d2a5e4128a0901c6221454ac63711c92a4e3188e1c94ff086c53ec62f12fd29c61b4831492cf282476c4469848a0bbc061832517d206ac5908ddf059a0274234433f86be0cfa002c00512cd1c160028704831300140c44a5b800a2f6a51bc005146d29360028f3c948f00147174a3d800a2fc251cc0051e1915660028558946b00147074a31800a3972515c0051e0507f600281fc8ee700143b94a27800a397a512c0051c8928760028e468e0700143814a15800a34b2302c0050c09282e0028dfa93cf00146f849d7800a375a21dc005087526f60028d5c935300145f643cd800a0f3235ac0050d69267e0028cb0933b001461e498f800a32ea19ec0050679135600284d4931b00145cf4653800a194a4c3c005194919460028650907f001441f4941800a25021f0c00507c10f9e00283e6887f001421f4981800a29c21f2c00507c925e60028a26877b00141de496f800a26a24aec00513cd06d600281b4925b001454943a9800a0ea248fc0051469110e0028442812b001404a491981c614cc26e847d1705240e512870c91d30db460948cd9af604841a18d32915f102c5e6488586e62212452c4f30999228606b8cc8911f030c40048738c2a11e4754486f87060d7c12c826690d7035c1bb89be90cf340c26948178aca1bfa403c005100e0f841f284d909d629fc40b869b1d8d218e32a83b30e1d199e29980e306ee2e945d583148bbb1774333428d8bba34f2014c28d00511436286802890bf3b3c01448559bce00a2427cd230051212e2ee8e4a908f358401445b98b7200a20ffc5dd03fd210e5fc8028876f0edc014483b8bba31e2416ca150051207e6518028901f36ac01447eb8bba2cfa302c60500511f7648f802888e711cc01447bd9c0a00a23d9ce110051097e12f80288f3b2db4014473f933a00a2397c81f00510b662ee82d88287050c01446e9948e00a2131c26300511b4656080288d7f2c2401446bb914a00a22fac5f500511ade39f80288d6b1afc01446af8bba341219ec33d0051135626a80288d3f1e74014465d9a2200a232dcd0f0051195e68c80288ca71ecc014465195fa00a2325cc97005118fe64680288c1b32140144609973200a2303ca0b0051180e37480288bef2e2c01445f3961e00a22f8cad9005117b659380288bd729f4014425d84ba00a2130c2610051095e12b80288b8717ac014425384a600a2207c40f005116fe32980288b7b196c01445b78cae00a22a8c64b005114ae2df802884b30964014447b8d5e00a2225c6b50051)) (q (ReplayFast.packedGroup 6 0xd041d886b3079e3adc6a78017060a1fc419c898f0182250c1c8400191ca02d41c980011192058410f84ef093a25ac20d805112ea359c27984a880a3239405a800102c2087c277850b1116043c1c988c9093a25ac30882ef0186255449d88610ac61b0429a87890f22272c3e9875f064a0b4c12485e1098a131c2418485035e15ac3f187e50e461d1c06d8051026d14d644582ef028e0dd429a456391160bbc0a38375104a282429acb670622081406580d70c460a4445585411525142e1c988c9093a25ac24dcad90c2213d424d449d8c22051c1ba8715130a1274285888b13ee1eb404a88631b3a20b2285c2ef018630843c489a513961f4c40d86c10a1625d43738a928a1711f40878a04893b051c1778715130a0dd406186dd0a1625d448c88ab0a6a222c24e8c208a6b0d1c2b144ef800223240b080b509b213bc4b5899517ea1d0429a80690c2210bc23786231c391d061c983f90a6a3874373c1470e2a261432686db1e2514d61c981470e2a2614285c6b11ab513be0b084d9043e00044648611093629ec6b384a9800223240b08611016a0e4c0a38715130a1ac43e4882d0ff6380c51b846f0db6387224dc3fd0d3a01a451387df045608cc0368981091203b4259421f816a0e4c00088c9043e058220dc715028d087e0a3858d0c22071605e820d0fba1b7441541618002232447280b50726051c372897f0f460e0c38a8985017a1f740b0417f934a206c3c789c3028e030c38a86c10baa1cc44c28521093612a4106400191ca02d41c9826b000225fc5bb817e8003239405a8393038a051c0008715130a083402bc7dd0dba2a4a000c14706ea2f643c787330f12272c10982ef0186255443085ff048a1a0c3bd8277064a0ba4173804f035604cc3a087470e721f6c3ab821f09ba015c0008efe843f13644b583fd09de10ac25c806c838b17e40bf860f12fd05fe061814706ea2f644d2881b0d82136438a89850f1e270c10987a30baa166410683e90936148433d868d095a25aa05bc0e30a662e0a05ac8e5016a142c05b8205043e051c06182ef064629a429a87a312fe08fc081895512761844144828b068e222c6da8e6b12ea025c2c686b112de07143588a37012a1a342bf841a816f051c06188e516ce0bbc05a832314d208fc2858535135e20bc3d1897f0ece1c544c286110e56222c6da89750d621e444ee810306ea20544b580df175205fc05b81c58caa349441640b7818623940a38b6705de02d41918a69047e142c29a89af105e1e8c4bf876706ea1e444ee81030c221c544c2872b111636d44ba881512d6037c5d4817f0dce199c45587890f4226345db8929016e0d4404a81590afe0712416c6590caa20ae4fc8e1c902b1ac46b3848909e614842688ea50dda15fc70186c31a8602523d1c37501fd1d9e30881470ece1cac53d86b10b191d9e0a381030e2a261426c872b14f62fd4752896b1ace12243fd8e0309a211bc4b7857f1c3a196404a472b868e2e3a29ac23f028e14d42c6c715130914d623d885f0d16350c26a450b816a29a411f82ef028e23941ba88c904262f64592878f13861c544c2847b017a10d44bf8b7710261754398817f0936148438584a992d619ec3468b06886b00f40438854816b02d449482ef028e23941ba8797134a27cc4648b17040a27bc4bf83110c22136c065888b01ae22ac1bf843501be25aa21ac6110c4610d454984370a821632148c69d07fa327c25484b4841b11ec05e870a816b051c472837505de1e5c4d2831101962c5c106821f13de25fc41587a312aa24ec43086c7069e0d4414d80b50dda1cac290850b0f861114297896b0d3a188c70e848b07fa12d20bfc1470e2a26141d589290d8e25bc177831911ca0dd41c98521016e1e5c4d287a31df627bc4f9831106a208144bf88c9019605fc0ac86111156078c0cf8199078a028c14840b7812e24a40a38715130a1b941778319018623941918a69047e14d405b810b035238246958205042623240318a40816f051c49486c706ea255449d88610e5202dc40a850b13d514d611f81470dca090c12588c908f6217c1c180bd105a02340b0c9f90c8502de0a389290d8e0dd44aa893b10c21d1c3948767102a1e243d0834f06a20a6c05b853502c120561ba8efb0622008c0598e708eeb021c34b4147828e23fa08dc40f0235054627a81508beb02f4384433d8bf602f42fa41479306051c53e8ab311ca2bf4464853f0dae1a6c06186f50c5e2a7c1b2838112fe22ac494822105e23b643c4878f13961e8441a89c315be194c19e8985122a1b341cc84631a2e2b4c0ac8295053607dc40a87750aca202c32486fe960f3a6c2ea84d91a012bf6245853f0dae239434d826b04261bd43178365070225fc5bb8e9b1252136459684ad0f1e0fa44e18d1295f70d0479d4af18bf63aaa572c69b18ee384a571ca1507a92ace559898295b301b43ef4acd8c4a31da55cc29911d12ace31a8eac952f1a6c37a4a7f827604dc0e584ca94fb18dc4c14a5d85e20da41874a4581960c4a4d8c6b31abd207e5568e608c7f270c445847900ca18fc56f83288c7f362431f842c828f25ac4c1814701be13ac40f88c9136224547768a7c9363207c0a38983119225ac06f80c314fe26c44128a97141222ac189838d05da0bc449486351d5a0e946cf49b192d6257c3178b76903f) (q (ReplayFast.packedGroup 6 0x27342598881130a19e462842a380020adc0a388ab193226f42c6422786fa0f5c543898c83eb0a8c11381f5115625ac00082b7028e32640ef88ff014a08e423d80bd176e0f4c1da896f13522e4c31c80eb1d86101c38442a391fe089c0fa896b014a22ac151891505de000c4648001056e051c64c81df07a608e45db83930766049c4eb89290f2e0564363836b1cad0a8e0ef8bc8844f089c0fa88ab028e0a8c4c6858d08f60ecc35b86dd065220b2151c001056e07d464c88ab0006106c4c28c551379089e0a3858d12d6222c00188c90bfe1a8c4af881b1376209439b8a091032272c5fa800103ea22ac0a3895510c20a9448a8127048a089c64d86730546071c192852f0a4a38e40838afe854b00040a383b111fe326c06f89db036a24a2113c96b1116000c46485ff0d46257c40c89cd0fa6272c00081f51156049c1228c9b0bca263432288630aca209c4ba86b10e26196411342a38ce2330c47f41f591fe051c4b5853306ee038c0fa888b0002030c00184eb0f261b043198b7683eb051c1bb81f5122a388c17789190e2a25d44c2812f000623244aa8861015225fc5bb821b15361ef20fac0010c6607d2114c655142a2f220fac14706ee038c09780c30a66000c464897f16ee086c4d5831712ea1e3c4d2812110361c54360898509b218fc1a1843313cd024e50a8255166e2992001c0a5000208a40018347058a0512001c147012624a4114820511fe06143c789c3015225fc0528003115607d4149cadf101d08a6054897f014a024c4948003115608a4149834711fe222c0618b790f12273430a806708f2203c331828b0bf616ac6304293845202240458a2484530294054897f012624a400188ab11fe07d41a384ee83eb000431386391c3a1b744b7820d0b5617ec351814706e21b1c4458b790f1e26bc4d289c3105e206c2e686ed14921b041f4852112d6136453d8b7b03e3350c51b40a98c660002049c00106fa024c152830711b6029620d8984812723fc049800106fa0d046a4409380020df452d891503ea051c00188ab06ee00041be888b1e62035c4df878f13861c544c286df0756083413480a503e206dc04986890e19029600080a9014a18cc4bf85fb0b5636e430a82c1051507d600081470ec216320e2c44b081e33a2001c0031252051c0da8bb70b1906d600085590c72189c63a4003883626140008389133a245400186a707a626340da88630c6625fc0fa88190c2a189c11481c514f60ad20fac41b130a00041c4800307a62634431814711fe0dac4ce89150d4e074c0e382f70d8e06d44458179127621844e587a118d207d414982a306a608a44ba8a7b0b02043c74385050dba0c9406d80cd0d6e09242184229800215ec113c6391c3907d64e689cb00020e2400183d3131a18cc4bf841b130a1954431899d122a1a9c0a382f70d8e181c17285fb0b5608fc39085e7064a18e425f862712ea15ec70e40038002000c1178229002e06d44458389133a245417b8393028e23fc10281850f12272c41889750922030c19181030f1e270c118897f0c72189c56f87151c3a1b442bd89848007051c001800107120b2403b896f0b19000e1c980010712267448a82f7028e1b1c0da888b04d60adc49d8861052623fc353836b069e1e944d78a0f103a0bd44ed818506420c8c41880db047e07d4098897500061b0438a8771130a0cf411341b580020e24683419f833e06d40cd44ef8c2a34ea000c00111fd131e1af8d4a84f31f0413c80550e51087e59c821f061513163078a7889531a34244848b16191276129802889070bdc77a432f83d2390a0a2c3d7079e07a44b7412787260eac59282f7125101460f486508003051c2c680510002245447281270906051c08c8049119202f4109849d06ea183400b814512fe2ddc2cc8e9b0a4213646fb8994828b046408e80bd0c1a005c02f8329086a10041978261012a11e42178145178101261a280690091120e09380510002120c48a449d8242120e1a183b10c0a0f52093c0510002245447281270242120c4bf82210bf616ac2e783430ff22a9c5048ed91251120e35984fb02423a941d88d8d0dce1f346bd412780da000448a86b300a2051c472837506860ec442188c9042617fc093892905e22c6c4ca8dcb12fe183c52381f915ea08d2093c6b306021b7c751870d05b23a2a02bc3011d4501464458001122a051c472837500a213645fa8a7b12d61ae424480571192084c093860f07fa359c34e84b301960c5c4d7882f0939049e0a388c9042625fc38a8985090635bc3de405789b229ec5fa896b00ae26bc417878f13861ae40a38375024e25fc6b385210e2a261431186310dda387436387c9075624a224ec1470a421c544c286b90dda2e54361892913ce0ee43e48e02824f088456f80b480af1ae4445814706ea015c4bf82211db20c5c49480d71aa222aa02bc61509121ae40a383fd1ace1a7425980cb0622276c18b82ed125208144a38a790d1618c475e8e1d0a2238fc26880f9024e00ac50e832f051501464458001122a051c06188e500a2232438a89850d660ec424189a510361b045bb85ff00ae1eca241c213028e0dd459683171252035c59c88ab043f26345db4051800224540a388e506ea01444bf82211d3605862fd80b584b20d0460889790a1901463088001122a051c3728715130a) (ReplayFast.packedGroup 6 0x7f60da81fc8117022c50a4173869605ca2a6c5011bed152e5668dea8a93161c2af45478b0e156a2a2c5870b0514f62c3858080031694000453b8b3e000229cc5a3000114d62d080008a4b1674000450d8b4e00020f5c1eb000107be0f7800083ab075400041d983b200020edc1db0001142e2b780008a0714f400044ff8a76000227ec539000107b60f6800089f3165c00044f189e2000227bc4f90001135627b8000897f140c00044a98b36000223bc477000111d623a800088db165400044618b26000222fc577000111762bc8000883715cc00044138ae200021a9c57500010cf62a28000865f153400043218a960002160c46d0001097e2a4800083c3078400041e583ca000212bc54f0001093627f800083cf079c00041b589fa0002006cbb703ce263443186df1a861a241bf81e3152a19540068dc4825b02a419480a9036a000412f812d1182030c3128ae90b7e2574126863504ad093629d862f179e323c4ac8883049a30fc300884e84bf02a44a681b50002151c194885112ba16fc5744257802a004c00587ae825b04b400080a9036b194c38c8964825b0b040da845f0186097c4418257121a04b417784f709fa25444a6810f01be1d3c23e83930732332c49081c707020f4a12bc0a9016904b60da825f11060b040548383121a04b412b84751cde169a12bc2ef01520e0c37281c703b607bc4ae81e704ae228c06b8321129a0cbc19e837306d2237449082a11af2190469083a906b60d6470f830916250cf60548dc11d12040c2f88950865f071c1b283cb19da2dfa190c5870d36151c0fe8a19065d04b6486825f1106161c0548383019604b419081c712ba079c12b80fb0be21a6c2a381fd065f254437a83651d0d0c8655a8bbb01f504b665780bb025a04a4225840f19d2070424485a10a9e03ea12fc0a90706140c12f42c1836a02a41c184d9049a097e034873f068e07b4626890d145a055c38288dd0206032c49083671dc9093626c888309d613944a689510d36151c225840f0912286450b8d87038a02ec12f87ae83fb1a3436a86d715c907d6225840f04cd06d64b280a90ca506c606186c0828f277c6248e168153051c00080a90b5607f44ac418f8e3625820a3c14712ca02a42d58959031e25347938a3d00d9063e05485ab12b2051c4b2863311ba063c33981b5110607d446085ff042606c458d41b588be030c61084eb0f1228f43e98e80831f06d446e824d11460ddc0c7424d8c6e25841b5892103ce2eda0dac37506ce0dcc4b0892111461a64126418f8c7a25820a3c0a90b56256431782628153063c13182c1028e25642fd80c3015230d43fe418f828e25642fd80c30152273440c86c109b21ff452c8803141225940d8894d031e258438d8001036a237411085ce836b118422e832f11460c8448681b5139e2302197c1e70a9226845b2896e86430ddc4df89df0196035c4608883068e07b4197896f07a9063e061814712b217ec05489cd10321b044b281b1129a200c5048aa3153e228c0c780011da2138444189510d62350c50a8bc9121a0bbc15a82c18c6e237215ac37313dd06c627384dd000228f44a84147828e06c446042638e2a25820d8c2630362220c0fac6110a0601a465685d909b506c60fa81fd00021e243e980c3025e18bc3188961036225342758c3f0e2a28f44b241f583ea098e00081fd8e3618bc4b041f5825e07d434e81b107fa3c9c27e854519ca01b20fac94d01be18cc31788dd12c20dd438a89bf12ca24340dac34103f906c634e83fd1e4e13f4311806d0912359c6e4894e828f030c2ff80a91006273450488190d8213640a388831da2257c2728001129a254434e83fd1ace3724244862316a5051e317863312c2237438d871504262d9c0008965178e2432054c45d08c2178a001cda90dea18b40d84001800619ec00081470e2a261400bc6b709a9000e47f80010652000c0548b77002e051c0fa80c3036a1c54360898509b202f423d84a90c06098c20984b2836b000c46480a912fe086c0a38001104a28240c286b50b1905fe1788b1a827b0df45154017802e24a40a380010e2a261436f81278756083200bc8ff0196051c054897f0002000c464821b036a276c5bb8715130a203c4b7817e800300043198016814b0ff4280891e802f049c4bf8017122a23fc00188c905de06d46e54017824e07d415a80ed01ea029400b86b317920ec4181813d1b190ad6445812712fe000c46488ff036a0ad416089288547004400480f8836b07d4000814706ee0dac455881f1251049e4bf8001028e049c47f82a306ee0dac4558929036a0e9464d42a38546222c15a892900062324160c2f11b950ad6000800311920e941be83d3036a23fc455821b01ae0c5c6c4878e854707d405286b30a022f241d88a151a86196436e8a351101049e4bf8915054623fc0fa8501025e000c46482450d4616ac2fe814712aa218410d8715130a049c1f485d10fde1fe44e58a090efa29d46ef801b08d1049e00080031192086c0a381f511020a946a18a150ec224a40c2899303ea22041528d43142a0bbc00188c9048a17f4093832502061c2c322814f1c2e013c401877d1bbd0a9633c8cf2854725fc47f888b122a16ac00188c90bfa051c0fa893b10c2086c1778eef069225d424484f305460ddc06b89df14d61e241f487151396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e441e942658a8609921c2c0d70e36264434d899d131626845bc8931092e23b431683850402387a4d0c0c309b21e444d2875f10363cb436088d10bf602d4279891d1de625f24cec71b0d79265606b8377018614cc27589938f26257a4c7c1b510c214322abca39120e264c6b985530aae263a4c9cd9b0a82263e4c8823912e526163098a789307097c459497f8c2a259e23a842e81170a04090808b14c11cbe07880eb0fad16e64b3882482331cbc08c85b892eb0884540496b8be6221a4aac4d512a92596209817492c3192c2f9495d817a27e4331864308ee25bc3ee495989fe0c843a2445f83b6117c000495588ea0d4c0c7886304c600024a8c615159d253e30a87fa899f133c36b8918929b025c2b949479e2614f24a1c97903de302a0aec15d02be1f0249dc1ef12de0f3a49cc44b081e2f2a494c4d50a4924860ed81ef0129247e2858524923318d471444cf8dea36a431284ce922b08845b3490f88ea10b2486c37f1217079c1e944a988ee12a452648ff83ce140c29c48f789b20002474c71b03d9239638d847691bb1ac41a9870c91b7019c14548c186fa20ae1eb83cf03de0ea22f9c4e512d1168e2a586f4833f1b8c0b6819e899f13fc3a243f987f212fc26744018042224c38d882b0801133e09085ed081e133c13085a288b722942f986330c62188c22d4883897e07b429d44019316180444184010d81220e3f5871b0042224c26c888312e622ae26e897d111704841a181ed02aa233403289790f31220e4c5860109b21fac38d802111260d0c0f684751116143427e83d5075a0ebc53682810b091fae38d8021123a22ac3f588c11316224c0f684d908ea1434441897304be22cc48388c985de0ddc6e5488383da136444148c18e360084449882b915607b43f584d908ea183c41548ab8e3600844498475097e0ca40f6882b8a1a1cc600085110ff514ee23a850d105623044b943f9865212fc23a865d0896103c2d285ed0d3e10b41fc825d002a29b45e581d90a75008638d80210e621c5445584010d8218044c581b508ea20ac28648ab88021fac36085f9102b11d42c140218e2a25cc010898b0c0210044af464b88ea0ca426a840f0b061694286842d178634c2010c71b00411006061890680431cc43f5803d0e2a25cc097826b08ea192c360840112fa160c45585390aca205420d86630b7e18cc04a8097120e23b423e86e501be378410983170cce1e243c8878f0fa627743c184c319ce043420688110f6e0b9c01048c188ea220e441850c8b0707bc0ed8582915725cc441c239120d100601e84750c46135420785a5085a0fe42008d7300d6142c0c7464b807a1a945a5897d09aa17b42d2864b0802242a398c4eb0e62220a452c48b09fa24e2398c73109ca13b438a897d114720ac6b34861867a13f46b9473189ca13ac276888310c217fc38a898b0b56241c10d88a30a42097c45980d706ee1cc418b48a3920e32440f388b301ae0ddc693488b88ea14942cd852104be13f44598d730c4e23b41bc8571120d220e38a897290c31394276871512fa167e244844b081e2294194859e8fd717fc3f586c08abf157c4c848518c4a08022afc907108e25cc34d8aa30abe2144459838f1c5636cc476893106ca18bc10982f11316217e3008b1a8abf136427684e508ea2b344be852509121894285855e90a3030c42889a51036210c360485181ae221473b4847908e18dc4764847920e210c10980c309d61b04320881b0ce629643178c451315210e300882d8c5e262a415c33d09fa188c6b9481f83de0f4a40ac601131617d63118c0082eb11ec2fa409182ea06ec0488d46901f1a6c36986f50c5a368a3f1c33d09fa31022c4c0c305e20c443c489cb18d216244188e8914060e5413cc09b03a102a605482788aef02a42bb47df815229fa3edc0a9153511a60548468874f02a41d345678152159a00ec0a900391f36054890e8f8702a447447c1815226da2b9c0a90ae514de05485368d8b02a436247bf815234da3d9c0a9138d1d4605487508f5f02a463647718152324a0e8c0a903a11d9e0548bbe8e8f02a46274105815204123a1c0a9143d1d060548c7a8e4f02a4393473f81521f0a396c0a90e591cae05487468e5302a43a1408581520212389c0a90f7d1bb605487288dcf02a457f44cb8152132a368c0a913e91ad605489c88c83037c53b895e8c7f07b429a460792f23632199c33307a918164538c2110e917c60bc80f88bb31c64566445b802a38620c5c18b0062116c07e80bf02e2399c00945a780ee0ea229dc41b0a75146e28c851a825b1ac41a984f7099902a6054812c84c7076c04a418f88ee07bc000412d831e11d409682630c0625922d2c40f09aa10922d1c4fb08be025453684770859063e096818e8b430ffc343848d09160f9451a8551108d167e23a81b50a16103c32e8a350849167628885190959166e160833d0a49166629a80ad0a4902a605488f68b2f1ac41a98c868b2b18942af459388ea1492096c12d11ed07f60fe858d959a1bd22c3c5250a1a06dc0f78583812a16062df86628af312fc0f6850c8aef0db455c45758d5a3b2219dc383067515ce3558e6a8ae3084c2cc40b786ee02da2b7c377123115ae0618cd08ac7086c6404093868e024a10fc3ab043d157e0da8ae48ab70d0c552454f8c2a1caa08dc4fb0235) (ReplayFast.packedGroup 6 0x1f0e56681b514a230aa1dcc3b903fd1eb62dd89848f33137443c888b11c51dd634c87748383103c2f58a0703821512397c24503f51c462e28de308d113d6170833685bf14fc57c40c5824213d456d86b90912338c26880c50f322ca404582df038629b20f0c1e1049a097c29a4345836a0d12143c2f7050d19b61d88a730e1e1b7429e464f88f239ea095c6950d0e1234244812b067112a62788a1684c712a413183d4895307bc1ea44599b0e37e425843f78cc6186c2ee423b86820cd41ea812b0366001c008823b14390d661ea83cf03ce0e421a2c61508ea198c2128ecb0c3628d2199c341172e25e2162c2c50aad0b0e30a8a25012a0b0c52a42518c2a0942161c4790ab909fe194885483d71024336419183d6018c057815708b20644286427d8e2a2412128c069097e243a0afc873007628920adc15f02b61d0a0a0c06d04b10126024834504fa05041ac40498a9e0d1412a8a150666095450a8c0b0092193c3d683a5076225e401b834504aa28540aa827f04a20b0c52a84a90e5e1c541fb44a98c5e0e42161c255142a01241a2883705861c443e1871b09511f0e4c8871909511eb612a8a15068a0f522f7c8251036282452c8a3b1d8224042f788ac88b31164286464f868a299450a814c8bdf0bc4538427d80920d1413e806312f20cd2143c2990f85024e03484bf02a901260248093050e0d141ea858d851a25e21fbc38d0bdd0a1e1438a8d07621eb2198c5110a790a1e1a283f7050e024c19883d48a9725c407a880c882f040444e43f780c625e41a2809307a90d660318a4c852310dc16083f70a1a14942d28cd284f3184c14841d983d6076404a424f891a0f92117c69b0b1904e623b809481b711d429c40c7836a026e23a850c80ab21ec1b58890804f1c6441e82bd10ea043c27289b31032209440d89cb14121cdc4dd8acb113a2264177885303f60e4c1d0839f047e009c45382790196033406d809b061e0d9402a8895082e04e402783d3103e076c04a854b11620dd444b8d7905420d64172864f0cbe0a2c127822f0fce20fc06389330891152e36c854b152d105e15e8875021e26cc40c89cb1132214c412809b05de28241878365082d015644c82ef10ea26cc4128a09061e0d9440c89cb10a60e4c0fd8737113e0c6413587b30692015409c81c707a1026e44c82bd10ea1c6441e810f09ca26cc41287371032272c42983a1073e09e4504881b1376009c453830d0136204c4a588ac81370af443a810f136620644e58899107a214c1d0882514120e7c38c84e50e6e09e418682050196206c4dd8027114e0bbc565889d112a06d404d88ad13de225c1be88fe8f6b0df41e9409b8c26327a013c2ef09ca043c353847d167a037c53a8137026a009c3e7809b0da1159e2c1853883a30ba40e842bd857a226224fc4bf18110af64dc82bd112a26cc4128a091032272c177812f0e3207b438283470f6a0f5c2318365071608fc1878897040a3b64144861111590af64d98819139626a4534824117d21c5445889430e32127c4d988191396214c089847d09ba209450482ef113e07b415e8637115a225c4ef8a8b1db20d94362889d012e062224fc47d09ba26cc40d89bb10321f4c41e889f0e321a9c290832109fe2d3424f844901ca185c31788ad07d6159a4d4c9b3104a282438c8393073222740f685a707a5250e38c88a7128626e44cec5c515dd252e4d9882514121c544588acd0579250e4d98825141222b44ef8b6301960d9412688ff93722b3434d8b6b0de90af631e82bd112e2cb444e4485890a044426140918026005404848af833600c40ce47d78cea0c6c26147b5917621fc264889c8e070e044438e1f0c4a2f122d3c36506fa22645ec88968ab307b41ea45578682250c1e74279826a09e409b44c786820964263453b89b214ea169c31d05a6035c4df87910ebe3c9409b8dc101361d42252c6e506d60ddc6f08931005622ca208c41110290d8610c80db14e90b6e087810b0dda132c3da88ae8147029c051842882df0c2454a816f0129065e07083f1094a38520c4c3a907a500ae313837d032e0b6c0c4802b1ae61b8c0b68a3900ee01ec4a08a9480572ab403e819d02d2059c3eb8dd900560a8422780af01290b6e0cb8d7d0ab205b431c8d72832f0df416d855908ae35cc289851106c21c0c2d3819686c30b6c2ac81910aad0b6e0b684571ae5000e551800284cb087461741fb81862df20a4c6250291079623a81e4829309944ce847503ca224c31b88ed0dca157c468838d056e0524498890704ca18bc4c5899d143625cc31a8d731db21e243e9847503ca224c00281e711fe247417e8c9083cb078425f850c829326741328aa3070e36dc55486810cfe18d46b9816d02e2067c6cf894b06c2070c65982db012a0abc23b81e5001207ec28680fd02960524143499d8c6e26a4468899d0c6a35ca4d4caa3120e18dc476862f131608844d4893105e20d9c42f8a9f12e5217e273885e9353099448380c30c5e262c1c38db7155225cc340863509ce18046b986c1033e209406589a1941223e24cec26511da26741c38db7155205b43408b2f0e0a10ec0cf83c90316366a4cec2651546241c061862f1316088449882f106ce2a7c1c6800512e61bd448e84c90cfa19e444984ed19b6393c58d80ff12fa1e242fc8609081e099c4e5898d047e)) (q (ReplayFast.packedGroup 6 0x1a9c360871909b2031c23a81ed0a4a30ac4eb88788f731c54475869b005a23544df80cb0e321f0a17ec4f308ea0d4c2cb859b05fa14923ccc48909e212c23b2c4e703211ba60da88a48d7f309c38f8c7f1c8229d233bcb6319e2344a336c4750001195e2fd8d091475180e54f88eb0e3627222c5c02d11aa18bc26488e71dda22d227ac02d11aa23842e28eed09ce13742b1864b11c512a61c681df068e1c644768cd9125911ce2dd83070d2d10ce3408cc6879b07a405743c586ee234a17ec4fd183d0bee35884a88323234c0c880e3112e037c43c871b004708e40f2401b8036008c13b421f85f637420c8c71b180e00b446a86a712aa238c23e8191038e24840f6886310f21594741419192aa238c01688d50d4e064443c821f0d8229bc40c85210fa60bf406d421f8bf211d430186630c3617ec4738631183e104c06d823911a5064610f834707aa25bc23b84bf0321087e01688d50d4e22d438d871511da087c44b82350d82206c39e88d2846b17e42ff80bd045311d4331421f91a61c54476800d11ae1c6c01688d5116a1a9c77689db0472239c3c489a51396206c36085ff086a1ef40f2823f11c621e408781fa83f31a9c2ff8a13029b1a9c2ff8a0c825711d425f800080eb00b446a8eed11a500b60a688ed0e2a2f5c095802d11a60d0c43c80df01860d0445a879911ce01d43b2414d825600b4469834310f2037c1a088b50f3207e44128a09029a239c03a8676829b07e44128a090d660534095802d11a60d0c43c821f11ae316431781b883f30ec401688d301860d0c43c8341116a04ac4af86010bfe239c239820d0dba064e3188c1e829b00b446980c3068621e41a088b50256053447681f912be064c300871b17ae239a0fcc365025600b4469834310f2037c3cc88250f26282462c88d707020dfc4758533112d064e01688d301860d0c43c8341116a04ac4af86010bfe239c23a86be829b00b41e283650256234c1a1887901860d043cc871511d60e0446b8c59134a206c4e3862f046d00b60c983d109ea21e402487990fce0f3421981930d6607e411a8037005a162c0a681d70451162e27a8879079a064c08e8229845219b227ac8d309ea0f34471819302561c6c475871911da276455f8365071a0bb46c0889689eb04bc1e688e303261e643f382050206030446987990256037c38d88eb09ea0c4c18b82f106ca235c36c823c89eb1e243c887d30ebe317c2c58134879b1e643f384330d721fc40fc87b9006e00b427a8879079a1ba40c982370abb1c6c5eb44f589f62d421e6c6a30f320f342ff86c1104a282421987990fce081409588d314ce2c621e6c6a308661ae43f887990fce07e43dc8193040a04ac45a823311a6239c2fd86c10c82206c176867505e226ec19b8c3b11ae09541e688968867064c1d883d18e3223b20c9c193075a248440b83d68327064c26a86b907a223b41a988dd0e1e063c347843309ea39421e8c83f0f321f9c0c986b903f21fc43dc802d1462135410283cf06ca0e0446988d713de17e44b34193832621e43cc87e7040a04ac47186a508fa279c40d83d106ca205c4698b190d82195c4e787890f22235c1c889dd167a157430585c718b515764f3881b07a2205c3cc8657139e0e4447186a502561b042fc87d508fa1f9c4768aa30d662af40fc856508ba130c673810308122afc19a8305197a1ee404a84770ab9279e0c988790f321f9c10283d1134a04ac1b28e7c902f1e641c983b1074a25e41e388ed102e235a1e8c9e7079d064e0f6819307a127d60f683d687a3279c1e84193897e07b43cc87e702561254526847700ca14340ab815503262f4a4f7c17f0f3304ac26c84eb09ce1e623f3c7e707260ec41d2897911da235c4f783c7102f234c1b286cd0d4204ac178883f0e320e3444b847701c60c443c489a5106a206c36085f90cc61bcc32288170a7127be3f389e7875a0ec4476871912420f5a3f3c12b11a60f3c4e7889701c61f9a4e7c657071a23ac38d83588fcf234c06183cf06ca195c46b82f10622269440d879113ba225c1c889c70fce23b24e3c6c10bf2271c45a860118b51f9e0958abd0fce2794471857b18551f9e3f38abc8caf0e0447587150e3623b43598b3904c506ce0d980948257234c470865702560eb4476871511d61c645668921018d0cce12c8383066504ae32b88ed11c2273c475869b13ce01241a0800507aa04ac38c8acd036a098c22c8a6493cf23844e788eb0cae23b431789e710f21c644f5cacd03da031a4f3c8b511c2195c47689cf11d6239c6f186010e321a6c56681b508ea07f4292836518563a6c4ebc50b09ca238a4e7c657180d070624484f3038127260f3825f018d271e1a082890e32095413149a98d360e0474c494b8d360e046d449438d660ec41a08d6904c5207e06184b5095a032c26c8b568caf238432b88eb103e252c4c28c1f0e36250c19e868d08a626a24dec863136f248429c49a9836a12b24a1c6b31a86195c4a188ea930b1b6c667494b8cae23ac359867b1a8629cc3268c1f12871c6c499c921121f0cf4063481f91c2195c47586b307621b74386871b0825195e1d8869b157a195c3e783650702235c31782f111ce17ec3f38c2b0af615f44718dcb09c222d474d8341103d23fe11f8be504b120fe38a88ea903f081450e47e7882630aa3e7cab11ca9) (ReplayFast.packedGroup 6 0x156c0598911158a214a0c8c5650a71058e36c862f125500b637083070559001e00388eb0e36001c4758c07000e23ac0dd88d703260eac4698377121a225a003c00711c6234c0b188e103221c64168830d05a2001c47181910e32058c47088d308ea00b42bc8878805b00b446a86a709ba1b0441287371032272c0c983651b6a043c2ec8ac485a3001c471802d11aa064438c862f11ce058c47088d305de064c1b285f90c0217ec45a84750b060f4c1eb8c2b07260d1c27f88791d5e036a0c8c8ed0fce064400388e302c6238426e802d11aa234c35386c110320b44186c52104ae26ac44b42d18fa6272c168819111da058c4708aa3005a235446982ef000e238c0c983650dea19e460a8879097e07b4286813905820ecc32c8c1e85a3064447684ff03fb104c0d2c47513790646476816311c22a8c00388e309ba00b446a88d305de064c35381910cf21a6447385ad16021b0444b88191036272c3e98a59182a21e43298adf061a162a0c8c8ed02c62a8c469819306ca1bd46d481910a8630aa0c8c19306ca225c2a383690a2e144446b83ab117e1c320b1c8d303260d9434d80750e3223b43698aa10dea36a444b853f06d2307c5ba88d680eb1a6c0fe400791a6001c26a819306ca01d444b836911ae1c6447686b107560c2a03ac179000e136427988e1032223ac27d887909aa18bc473807502c616b41e8416381be00b446a82ef032223ac0c986a711b221144af86411032206c112821113961e844dd85290a46058c5d88b691a2a1e9c1bd8c6908621c6447686b115460bbc386839312de29a41918355012e0b442654163805a2354353895f103629644dd88250e6e0bbc3208211044a206406f819111d6064c1b288d9108a148438e85cb09321c8436186f50cf2058c36486cf11da294c46b41638f821cfc05c8769069a39a40d2816280eb136403a41e5886e30aa03ac0750af60f4203ac191185623aa003c00711d601d460341bb83260dac4694075878a238400388eb0eca0644275887903da0d4c3dc86db0dba00041608c1e800f180c1e288e103ca225c254887918b6001c2d585fb005a2354353895f103629642e782050b9a0fc41f589bb103201d445a80d909d6064c46c884511a60bbc10881bb187612843dc8527074e23b20ddc02d11aa1a9c4af88250e6e20644e680d909d6236442283dd047e092c3ef86151c75001e03a88b5078a079444b84a918b617140c98365005a112c207838311a60da446b86d9037617ac4338a11000e0c2454a8067149d06ee36c8695091e12445c481ba80eb0f1447081e5112e12a443c8c5b01b213ac03a44a9825e079444b83c511c2064c01688d5108a18bc47388d306d2038c46b8705116a378c3008eed16c6139c3ed864a83cb064c1b281e50726199443c81df07a50796615819306ca150c1e286030dea19e446986b710f2079408184f50c7e0d1c45a41e5985618bc0c983650a86239c46986030dea19e435b887903ca123c01688d505de12a42f584d3116a102465546b7891e10dc09786b71d4a134447687190a151ade0c98365005a284456b80070176369a332c19306ca0e4c48583d1072600b446a862f11ce0f1446988e101be13ac301819306ca1a9c2d68f131da2191440c8825139a1cdc1e981c7131a04d435b831d17c913d631788e70c0200b446a82ef11c21a9c19184f50f2e272c52c881915321b0231fc1df1576064a301c6d718550f160c98365078a180c6d9869b0daa1b5c31f460383260f140dc88d70c0619ec37186e10c7f199460f46038c060f1644b8193078a235c1b488d2878b225c31f81930d360f14475463f912e234c0c9836506ee23ac5588e1e832718fc41f819311c21f0c27384eb10f207b426c84750a1a13fc61547c38c7e00b446a819311c21a9c62d85c50f861f5c3c489a50fa6206c36085fb0e32192c23a88e31856160c27f850d0a7212fc2b2882710f11f5e469802d11aa316c40988b503261f5c47047c391a600b446a8c5b1026185445a463f805a2354469819311c21a9c476863f11c613740c888eb0f86225c71189a510361b043f3c5ad18b51f0e0c988e10c7e238c26e819111d6234c01688d50c5e0e344738813116a132443c892319b60e4c485463f91da18fc4758aa30f851f5e7118e4f112e132443c47c38c7e23ac01688d511a6064c47086a70f72139c3e188b50fae26fc4d2881b0ca61b042fd8d7e8faf234c0c988e10196038c06f889710d221e23dcc4d50f711f0e01688d511a6064c47084e71026316a3dcc35311ba063c4b7463f91a6064c470823903221d9426c84eb06a618fc43c45d989d6071c0f3813501b2225a29ec4bf03da055a0c9c19311a507164e587d30fae0c920e0c489038a33840e043459272070217ec51d037a14f209cc9210a6a143422e813883271764476819311ce0bf432985ab0f721a6c3e7802d11aa0bbc3538c2b0de6372c24588b5103e0fa42e687f914b2282440d830f0d8208143e142fd8bb223b40c988eb0e360bf4194895c85fb23ac38d89c9112e176447682fd0326239c01688d500da23241a288b4832718bc475871b0dd2188c0c947c38c2a136c43c84ed09ca0bf447145d98e2a23ac2ec85f90f721c643decacd102a031a3dcc5fb18b5070622581c08bb31c5447585d90e2a23ac3de882514121ee23dec02d11aa))) (q (q (ReplayFast.packedGroup 6 0x154448887b05de0c64135834910ea1c54449800d03ce0f5c1c4800713e625543c483591112272c1c986ae80ab224443d831904d60d2402a837506ee21fc003822710e918f61498e0681d3087c0744293848a17fc13586a7033e0a4c3cd89cb0e9a206470b85e90d82223420484d91c6602ae30780aa852721ec1498825141220644e68e17111a18f443f82ef164a0e4c18c826b06920e041e7463d965a186631e800685271a9c12282ef064a040c5928393033e17fc360871909b2139c4cb8e331546224c35884891d4a1a6c38582930e061934003887f178a28d41b3881e8617087c65f4293871618b476e40318c3218bc44682930616067c355865300611aae43b8601033e38cc76b8d0a8c732d6c40d46198c3218bc4464619852621dc300819f0c720d941c0887b10fe0bc46e58edb0e32265c30c88928c7318e434d8e588c732f140cf8719130a224a149cafb10fe0d040cf8639071621ec003862f111a088476c878f13861c644498aa31a860a4c4cf46398682067c4ec80308c431854149820511b518264bc83ce8b1b142c29a433388262af20cfc63910f6067c1c0887f05e20d9431b80070c5e2234110833310ee18045968b1b0f1e13644e184750a1a2b7c2b445838d360b7a2b4c4750652160a199c6a9112618e443d8637000e18bc4468221033e0e0443f80c31db21e243c7883513861b3423a86150cc6191456f8583016a14e42b4887c83871634199419f88ea18e431a8c170dea08bc443868110f618dc003862f111a08843128aed03862b7c3fc8a09033e155c43b8d0d09b2247c3c5419f844221f41778a751db20ad4065887f033e21d20e1c6390c6a305c37a86810d5218dc3128aed0c420e0c2ab86090b060f4c29c81c30a3a02541e188f51582236a310c635182e08bc443887b0c6e001c317888d044221dc30083290c96160c3c58e9b06e60d9c43a887f121618841eb46a98d5218e631286388d5318d43128aed082626f431a862515da104c23b866112de1c3a32cc42f09aa01b231cc4ff0c71191e11c887a8c730c845764619817a349432e863515d916d631c80068617268c43d4247872a091c534409187021b6434d83ab12960c2c6018e1f0d1222fc29f80908a7725dc47e89131026231a26dc4bf031d116e27e8c22881b08fc46d42a78d462d720ecc47503b10a5e32382970c3108c6309823109b509be122826b0bf209bc30082a7081a116c4c5871908ea160c29d85b50c7f1c544c445b58642189427f88288a771c6423a84bd018e14e44468dc30aca209c3ec87370af233ac480445b8bf2091411f88550d16005a206c2450bf216d438d84750b061c5413582450bf2116c043823f10aa16d415386a704de090402183191292220c3f58973112614ec40c8825021e1f4c39b8bb50af2103467d87b68b6b16d41228087047e17e442a82a704de09ac31789910e32116c23a89710c46160c31f85210cb2036445886658a06151a32ccb4d13fe15e231fc97101b6159441387d90e6e31ac2bc45b5848a021c11f85f910aa0a9c135862f0d4e22444c8871908b625c426e85b51209180e23a84bf0b0612f428880008b6b11d43118971097e160c25e80010a4215942888c670a8e2f0c071840919ad16be3198006854f08fc1228601054e16bc38a8601054e16bc2da860112ee1c642eac59f0c9516d631785d48af3043c26f81368ad315941cc86fe897b11d42bc4357906a1c4c1ab87270b6a1bfc3f2860b097a15a222dc1b508b508b61168006891b35dc5de8695091a122c22b87728bb30054005801307c517562f6897a886b0dcc6c042a78bf210d44bb840f017a0a9a2d7c97d0bda262a295c52b07cd16b63558cfe8b4b0bc41b48d808b2b08c4003458b952209a22a3c54706423a422a3cc6704ae1122294c3470ab107660ec80008117048433c868106863634045806512f113d617b839915a5132626c84ed09ca23f427588fb0992133e566848908ea247c2ca44c989d623ec27288fd09da09f448387b90db61b74611833d166101d61c08074895320dc003448f8d520e843a387b319ed111636f83ab0e1510ee46f88f088631e1c47843f38c4a2bda1bec37d000d0f461be8d78878b255c37643a793a2001a0a2c34702890d3623a834c86ab11d42ea8adf07d20d3619485a4861b0e2c003430796f226b2056cafb0aae0d044ec8049112624c448380c30292302c1e788b3075a25e4056884b0bf23b4c5bc42d181ae125a156c37d071624ba0ddc8cf118e21dc44a8aab1189064e4a3870e800b0e34002417184561eb2018c71911250016018800481fb343445b403180ea1c6450d4005800e18bc4b688fb0186088400285fb0062095c0f384750a1a136468540318c5e25b447d822115be1fe438c8a0912e63b640068924800b0e34317896d000e23ec11080311222156c00288871b8603f449283671d3613b44b040fd926e2462018c65312e618bc00383190326370c38c84c90ca60e3412b81e7099e11d41e986090a7224640e1851d0786066c0ce8171006203f20c9c65312e623ec06181930d821c6426c825703ce026a0c9c3190c5e25b447d822110b22064412881b1396282452c8ed914ea17542e78925019600942d7843b1c56064c09780cd06920fcc3128609088a1d144c68ac6832723ec1c68859126a05e444380e903be) (ReplayFast.packedGroup 6 0x9142ff86a706ea1dec4f982e705d21e244e589cd03f62fa42f4871503561d444ab877080370bbc12285ff0d4e006c003837505d61a0a00dc01b00aa003425f847502a607e44e68e1700aa028400641f980aa00343f78c47014312f427e833d0c4e20a200dc6a70bfe0914006812f03f2137442c801b0142095c3bb41f9863607e42d580a085d727cc3c48257939627340fd84bb0bd1029634e869119be0292050c0a104ae25b2050c5ff048a015405084d908ea183c216804f04ee0af610985ae814302842d7425780aa003410fc239097902861ba868280eb01b402a800d025e17fc353807510da25ec48284bf08ea006c4c48153014225c200dc2451c2e086c4018a090f3e1df400d8b628143137423e86c1103612fc23a84bd0c1e26ec290879480eb087c03a80a100aa00342ff84bd0a422b3412b84ff057a26ac48c4075843e01541228c630b56385c0fc88030f3e118c47e88f109ba01d447d421f843e18bc31b83a71315087e31b800700aa00344e88eab097e13fc2098592816f16ac70b81f90ffa137452c8c4711f502863178637074e25da02ac0a109ce138438d871900aa25a44bd897d11fa02dc1b281470c5e25da05bc69b0c5e1f3c4e8897680ab1c6c10f85c50262087c38c80a10e36138427384d9048a17fc3538055100617a4204862f03ae26443588bcb1b1d0156177879f064a040c05b862f09121a744c883fd00aa292a10fc0a109ce087c4b688fb059b385c6df87fc843f1c64050871b09c2136400685ff0d4e087c08182cd008a0f6c204840b0f6e0bac3cd874d1c2e262c4c486b1140e15ec75542eb848a17fc35383250e9607ec17c88030ffa24043be8a59043a09dc00f8a3a859b09142f488030f3e1df4192831f03f60bac17682f707263a3435888f11352241210fc4890e32028438d84e109b2003412285ff0d4e087c2f488030f3e1df41758a4b0af60b347558988859b04bc2ff86a7059a0fcc48242cd86320bbc63e82cc85d704bc4c58871120e0b361228d850527086c00dc01b08d1087e244812f048a102420584d30f761ac43ac898b1c2e200c4838a090f3e0bbc5b1821f1dfd0996315800683af25ec6b3897081431c643558819139617fc4e6899b048a0c6c1328275059a1a9c249829301421d2c0d58041104a28243a8836f165a075a132c0a104260992050c0070c660282149c0a10d5620644e6814d0ce62094504826513e61572132c71b03af1aac40c89cd1c2e04c6631890481431aac40c89cd1c2e0284055c71b1311028605086ab1032273470b8901139617fc4cd83930d4e09142f48409029a19cc3a58103104a2824006813101560f4c3698a1503ae218c6a183310cf23952098c365071627cc00340ab8da61ac478984fb138207c43268a1708f20194414842707f63532050c6ab1032273470b8719131501562ce8d8e801b17fc353805501420034768805501420034276831b048a17fc3538819104a272c4e687371b9a1d2c1ef814d0bd2266c0208358814309142ff86a7021e139417d8b4f0e95003600680550bfe09ac3538131014200844af86c1015625544b440ab8156255403640ab89b202aa050c055048a17fc3538819104a272c4e68a091b9a1d2c1ef814d0bd2266c02085b30142102c3db871f06c21322050c5ff048a1df40208293059a042c39b840b0f6e1eec38f872d00a6006c0504085810a0baa098c00d04ca17fc1228055001a04c418d826b0d4e0c6431e894510da25c44af8819104a206c0fc89cb139a1cdc4dd86710b6616c46e6899b0e9617a41c9810b05260b3435788b103ce1ade1a483d48d5f036463284a1088e149c3a0463d8c5e003218dc5ff0d4e2082098c13104cb18bc4bd86e91ace188c113c33d18cd04c627580b78c5e25c2006c055048a17fc353800d0c7a02dc3bb881912be1aac26c84e5044e385c401879f063624d447d826503f604c46c2431b8bfe1a9c05b8819001a015431e895f0d56136427282270fde1e243bb831b12f618dc1d3431b9c2e200c3cf85ff048a16ac27286a70d5e2514132831b04be22c426480d71b090c6e26c86b7063612ba35bc3e90b991abe566869b0f320c6e0658b630991089e4c4896d099e25da05bc055001a18f44e68e17131209142ff89cb0e96266c18d814d04d60c64113846312560e041a480b68d5717fc35386c08c7b17fc3538ed109da09142ff86a7103220944e589cd0e6e1df46e6899b0e960f7c0a685e90082043c1acc10b0b660a4c166840b0f6e1eec38f872d003630c217dc9cd10321a9c77e400d80aa003438a871b044e13240fc426584ca3734022840b0f6e0be438f8325041604ce0998276844f09142ff86a70ce616ac4c582271032272c4e68dbd064a17a41c98103021e10244bb88dd0d620d4c461429397e632e2006c05504d60c641a4800d028e0bbc12285ff04d61a9c18c87150e36262c1138819104a272c4e68a09064a17a472789bf0206043c204896d02620bec29d42278d8213944aa8976801b0bbc1b2836b06ee02dc3f78819188e00844d9800d125502de4e580471649015643d8293016e223402a8146816f0a4c02a887b05de02dc3c489f30b5d02de14988910e2a224c31e822700aa21ec17782450bfe1a9c4e589cd064a05342f485a90ce20d6458d80b7040a1314443435992aa12ec44442278526)) (q (ReplayFast.packedGroup 6 0x270c40d840111a218541468663012a19141708adf0b9a0a9c10283e908120a1414443cd931626fc18b8307092e247410d831f068223421e2c4ed09d625cc1dcc0d7139222ca1d3c14913210e561778eb1161635d21c8c0df0b110e3e47d891107170bbc6e5438986020d7406083b886b3162c147415f92ee336c4464089811221cc0af8d4c85f30fdc1ea42b7892a001417c4039895600e422840dd8d4e3aca068c48101a2128205dc3f101ba2d12053c2b7014d001e05d800681230adc04842318462001a1a2c7b5000d0b16162800685870adc1614005856e0012198c2b70e210ab6156800684770adc11d402b8056001a0dcc2b703710c7e46080068007000c003418b856e062a18dc3d1000d0c2e15b8eca85f7368400342f9871e001a175cdd5000d0b9e6c1800685630adc15842db9b72001a16bc561000d0b5615b8cb285a72d2400342cf9736001a166c761000d0b2615b8b9c858f1dac00342b5856e295203bc077000d0a7e14f800681070adc04142b3858e001a157c62d000d0aae15b864280f701ec0034081856e0202150c2b7055d01f603e8006846f0adc11b4293856e0aca10ac2b70721081e3138006835f18dc00340a98712001a029c6a7048a17fc4af8819139620943be89cd0fa6003427580a904ee124c167805305b6119c19282f9035d02a61228dcd042a081c38f87b7015236f418f85e7021e102a054c207048a373410a871f05ae06bc192810b09960ba405441af85ae1ea43db867305ee179c20588270dfa06bc1d140cf819e2e3209ec13d000d09761698789139607ea0e4c47d01b20bdc1b48e871cca280c0e581c9072a2ffc368425781b229ba0fcc0c316f207d64d3895e814f12bc286803508aa029c04041f18542001a0d6c2ef0f460ad4458414f85aa0b5c534413f835e06b208fc2ef018620644e58b23104a1df4504824505262d8a08dc4e109da139c43e89131222122408d81f519bd046e38b811f1172046c270891309da21f438c891d1546185435884431a86282a08fc11b09ce24442708913091213b443e84d90bfe1c6c48d869b1556226c09f89170b56086c08f8d1f06ca0dcc1b48c1a823f138448984e71222047c38d891b09b2368c29f86d50e3224743588e0303e104fe6b386291b45047e273891109da21f426c811f100a03b438b8ce11b25047e270891303f204fc08f8419082a139c48884e1122613b443e825708721c6c38c891b123a2a8c0a781f11556020c1e6425789ce244412e8da30e2d047e08d85ff09ce2444270891309da21f426c8a07023e0fa41fe89170b56086c2e887f90e361c64504891b123a095c2bd85c11469047e26c842709c2244c276887d09b2139c4888a17023e281c12e8bcb089a151452f847903e10976273891109c2244c26c81f519c904fe2708913027e07e63588d96827f108420e84e712221384489848909da21f426c8a17027e12cc0fac69b0e2d046e273891109c2244c24484ed10fa1364207844b0bd6046c08f82c9100a14ac0fc813f14da09740fa82ab084216f41a284ae85930ca457a41f989da21f427089130896046c295832903f1095e2448aab1bea226c52e890883f31364276887d09c2244c2738911091217ac08f844b081e10b40bb826705c211e404a41558592001a0a7c38b101d0536264887a828f1b4c78988a9154225a2074c12f05ee20644e58325020603a447d81ed113204c6126825f01e61434257841f029d03a617b83191032272c63e88251412276c0c28219041203a205dc70f06a601541c4890a80ab21d408788a8801b02ec0068055003613dc35381311c2e200c3ff879f1072051c48387151c4a241447881ed070211d4000856507a60e4c33786fe828f04c470b88030f3e02ec0068055003613dc0f68146826302ec0068055003613dc12285ff0d4e2404098879b0e9a17a4204814d120e1ac41a984cd0d1a1ee20a6c7150c5e2412098c0bb001a01540f6801b09ee051c48387150261051e1a98535000211340a38393075610c20a3c6b111ba1f2475340bb859a051c05d81f902aa006c006805509ee1a9c3cd874d141e20e40a6866b07321bfc2b281ed0cd90556006805503da006c27b866d00aa1c5435385ff048a07e43cd874d0bd201140a6866b141e20e400681ed0aca1bfc1c9839f074205520fcc715001a01540f682ef048a1a9c18c8c7d064a2c9471281ab07260e7c0aac3d3003612e412285ff0d4e0d94156800704262f643c4878f139a1ccc2f4827504ee02741e24147801a01540f682ef003613dc12286a70d620d4c29a8001089a051c1928b2502060e4c557414786a61ac42ff879b0e9a17a42048d65099a2f2c33f868d0b2e3a4a05dc00d00aa07b400d84f7131619b400d80550632142c05d89cb10321fac6c740bb929221c4006805503da0bbc00d84b9025e09143538319164a0e4c1e98365016e269440d87eb0d7902de17781f904120c3a03ac1550176055a00dc01b00aa00340f680750b8a28a4050c4bf08ea1cc425e4075801a01540f680750036240425f8475097a385c00085110ffa296405b8df3067a001c3138c2280eb23f400dc0750dca01b402a800d0632006c42e80a1000e095c40c87150fd607b43b08a9d028e18cc4bb425780ea01b400d885d0142273470b85af12ed07e6177830f137e086418540a185de) (q (ReplayFast.packedGroup 6 0x9ec04c82ba822b086c18e81151bbe09d43ab809d0e55049e53488530482090c39187250f4e202c3ab837b022a322c09f86490dfe19ac622411380ae059436c8126804f015c57781071366209450488190fa6272c0b286d9113e009c459820d02ea0e4c1de8565012e317c089889905de38b43624107912a0594382810682e70fa43ce4107912a059444c817305de0e044d988250e6e28241a586e5092a227c41e88750c0a13ac06f83130c5e0f4c45681c7044204d41bd8107078105ce177816513662094504881913960e4c1d48853020605cc189862f052222b20b9c0cb01be34fc43a416591322bbc0b2889d061a16e44d94165913a05cc44c869902ca22b20b9c89d02e622cc0d7828d1136226417b839900ae227c41e83671366206441289cb0f42282423184f5053227cc7398e53052a143c0fb428d835e227417c889882e7015c36981751caa36a42888e7880af015c44c41258826112202bc28d116226cc4128a0902e6227402b83750e361c5445983ab024a2c7c44d8bd90a522252092c4951366209450488750c0a2c641ca82131286225202bc173113a26cc4128737051a22c41be80570e361c5452d88b30aae21d436f83ab11ba0b3444d84eb01be071c02a813480af0a34458871502e6227444a833b06fa26cc40c89cb051a22c441e88b305b2015c44d800d0e5e2fa4322814f03561d4404689b3104a1cdc43a800709d6037c61840578dbe08f4359805703fe0e24092890285b305cc44e88b30dbe225419d89b3104a282414688b11ca60b640978e4f0e36226c35988dd07110b664598895113a26cc4128a091032272c44f883d10ea015c44d82ef070a0c3c6c887aa80af1b7c541834305b2015a1c2c6a3001a09143978be9029e02dc08983a282e726cc4128a09051a22c411c849502e60bc4302871b09790be61b382f1092a26cc4128a090c0a2cac0248894851b267435188ad0bf60a3444c83850e0a2bec43a839505f10e1644c88ad10ae18e44d9433b936620644e58393074a2fa444d42f98c820a4611081ae851b26cc4128a09115a2274142c1af048f3b6444c4165936620945048ed9035d045e1a1830d150a12a2084c209099502361b288e907a630141d58715094901463408adc80570b4c1808050804300840848ae0804304244c8802b1316023446886010042209440d8a0914b2241c252821b101102360848991120e129404681c7022e247423a86150cc6186c4c78973047214e464885650391045e04681c70682070c1ea402b822e00ac0b28109132202340e38c9108ea183c69785390f8e26ec2b287d31036209c200891d048e2342015c1650212264404681c71166324423a860f120e14e425280df0aca072448e824711a200844d3802a848f02d41a082f883933a1472741c186820cea0b2c9070212264411c8117851a25ca084c82d011a052445981cd021213fc1908e30821302340a488b3039a04244b9884711a2071c08b83d30726155c48e8907035e0dcc4918c90822f04244b9884711a2241c0468149116613ac0e681c7070224c40fc85fb0de602d464881c9123904260468149116607340e38acd018d0236483808d094a26440a488b306e606ba046c08d15c2052445980d7021223440468285129221c414887890f2207044e5875f0e6a27744b988a1096e3a3c61d8a430a5a279473481a9003e061c04c80590da21cec39c87630e3e1d540b28247022d0a4606b8b79137e24c457d891c8383030c3c889a50ebe206c360882d029222cc1c280d7025e17ec05a891d0382138c4be4109811a1c6c2af402b862e276c015408d850a02344b980df0212234442389910042209440d8a090e7a2c6462c88b30057084c0158930821302344b98285018604244c58291134a206c36085fb0c9602d41dc897c8523262c06f8b19052208840d78990821304244988611011a25cc06f828508ea198c3178623132208e41e285dd009a243417088b30a66199c5d282051c762dfa1e2c08d12e615a405a8c9107733a2448e4109811a25cc06f828510e20bc462c8b7f0f2226bc3af89dd105e04d431789910d8e1e3411c85d7149214bc45981e7192211f41c881090ad62ffc48e86e701690bd64a08362852326fc4ed83cd123a24c4459837f0aad023614280c3129221c423a828d13160a4404684b90b3e17ec2d586c11032209440d89cd1412296417a88090422089438f87b70816178c32286628523030c2fc86150d822344412881b043605065048a59101102360468441051a262c0da8475050a030c148882507721cdc504897d050a3a1c48e83170276081410d804f11a210b40a0828a85230a344c584750d8217ec2b4898e811b25f40da83c5011a19e41e88861052235ca1e8c28d13160a1432d83d1123a0964468860104363a6a1e8c28507723a1a1e2c28d131606d423a8285018601b421283e9146a195c1108206811b25f4146898b036a0a141e283ff146a023448e88131d0e234406580d70b42260c258408d8aa202341af89870c1a093c30e8696878b0a344c581b508ea0a14217804f078a2d7c11085b5040e35ca1e2c0cb01ae260c257428d8dd217d2142c4ed09ca13ac4be89731146136427684e512fa13ac4b984cf13220f1427684eb12e613944be859f131616ac2fd847509b2117c4e488b3079a1e243c789a5139a) (ReplayFast.packedGroup 6 0x28ec00f8dde822b1a6c5834113920e008405088d1020e262c30080cd1322125400180c513be1e3c4e1881309b2086c34d8acd03da1434583844f091638c2001c0cd13221a6c1868002820f03344c8850107fa160c314863b1ae5033605088d10042241c18c87eb094a209450489df17b216bc4c540a1819a07b406686150141033638d8991105a03344b984e70e36264401089070186052400380e30a5a1c1449885a506d225f471187930f221b044ee85fb02e6290a066c71b1322033418683470b8a1c6c4c881070bf2189410080690a9a0ad2083c90700421c6c4c882b7000e0d1c34d85c5160613844be80690c2a122466f82b4819b2a8c34d88510de903161b98005000d008e12f800680430084468891d0092029a010c91d0042033449840218226241c062802305e2041c4c88401004220944498a09068607b44ed8559019625e403281568227241c0628023019a24c417881071322100401088251126156c504824d0152276c4b980e3000d041e48380c315460c3408b8619045e224c4c589730436180432040cd818a008c08380a6818b008c38d80211322045c4494023818a001c011871b074d008e01180a78042224a011c0c5000e079c1a1802312e603cc12f8131049a078421980a702a204742c2851d0331008e06280230686001c1c689f48047031400389910046241a062c1790042224c062811312e6033442186011322220c4c5411383da156c1a189eb042a0e941ea40c5920e0084449855b06860dcc109871b1322210c1c0893105e22c6c27384e112e625f434d80c4819b241c06180e3019a278444240cd89b222aa04cc4e701c6148a048c1b50ad2026a046c1e7000d009e08088f08037040410d8a5c800f001c459801b0e2a009a02ac9210689006e00d889d000e22cc1c089b88037045445689b3104a282400d808c804f22c401388a70d36015437a86251681015645886351c99006e0898007800e024401388a706960eac36f801b11361acc18089a902c9006e44c8115115a026405e85fb136620644e68645003622a435285ab0bca08fc32a800709c21bdc40d8a59104a1cdc50489cb113e20f41778e170496092444a854f10ea015441881dd0c4202540d187510746073c3d58135019a1c8a04cc899000e0264048c0911139026604c8437000e045445689b3104a282401388a707561b7c4d8870f041a064c4a5889b036e06b41a24099800e006c45484e1022a22b4092889d18320eac4d884450e1e026444d86890bf60bf41ae889906ca25d41be4125800e024638d8115115a26cc4128a09011b0a14458401b81220e4c1d8889b003622544d9881913960eac44e82f7164a02f46928007011a2bca048c0911132045445689b3041a006c44a8dbf1035024604880068037049c00d86b1017a0e0c692812513f2096404c889b0d4e051a093c01b0d62001c01388a70d46051c5d98127027e1c042bd8449027222744a5816591621c6c0034147936620644e5839307560ec444e8c73113504fe003870d01231b4c579401b8d62009c45384890206006c358810301222ecc01388a70af615fc224861509e628d42378acf085e019c04a4139822a22b44d988251412091c00381e515e5049e25c8027028e2bca048c027114e25bc048870701d104961c189f90cb61122074c61515d5024635880578912006e27984d0800f001c44a8027114e006c20981b508ea25444a781388037009c4538863124206d43364007822a22b43008125113626cc40d8a59104a282401388a700362274003867b0d1a1b7436d8449067a19dc44c401b84d6049444d89b3104a28241d585a7079e0f4c0f68348800f0244458812511361a9c4d988191396009c44f82f7024e015c46e820d0036091432280e9000e0c9202bc127024a226c4d9881913960e4c59285b5040e015a093c115115a1804092889b0d4e26cc40d8a591032272c6228df30b5208345d6827e8123049408a88ad136620945048027114e1a6c36981af0122168c10b83651df62262092c127112a049445883330119049e35983b10682098c6b68d58824b2614092841308921acc08a88ad1366206c52c81271a861a2c2da8df304c209fa093c125004e229c4c2841312661122092c6b3076204544d988251412218c38682630dbe0d0444e889910ae061208ac623133a22c438a88b30e36009c4538631089213f40fe40d3867a14e2046c6251d41015e0928174804f015c04688950706009c45880d3116602f44fc8663013223944b740d3804e26e2046c08d1131026610687dd0dba1122046c08d0c0222b42d789b3104a282401388b10426034c58b408d81320af404641138e2a22ca046c9b3104a282406180271162034c320830f011a21d2069c027116226cc4128a09030a227440d89bb0cea034c43a84eb16321bac661410783da0b4a04cc9b3104a28241358027116222b442b8185113a026443a808d061e034e01388b105de2c7c44d409989d6037c47c402780ae059436c89b3104a2824013889b06be0c0444c8381098e2a0c44a855b171221d43ba84eb01be39d445640279132015c57781131166009c0b281070c021a9c4d9881b14b220943be87851412206441a89cb06961b9444f883d05de277c5b18e2d0436037c0698127073e0e8408a81fb091e0904391877f0f4e0dec64582e9053a))))) (q (q (q (ReplayFast.packedGroup 6 0x20c2e1803311b5045630a84750cc604b427f800f002e000c05f819f000a001c07d86a1035e18bc21b813b026e071c29c85650836041408388fd122625dc1b98b0301fe083404a8e7b00ce069c04184290066170c14541078c2a11f408788ef122e02a40d187890f2208343e989dd012a339c59e806712b504164b4810f122103ee06c80d711f501760028007002e000c35080bf033e003c09684ff035e18bc040805d01b615a407e81f706e62f7c064c1f51631017600b8003017e067c096862f035e003c04084eb000a001c35085050aca01741c080a318c6219449f80f912ee232c4958307073a0e6c08281f90f120ba40fb87d31022339a051c4eb022a01141ed80a31b8e180408340a389d603644af8819104a206c3e98a0913762964054871d11fa22dc07e83f108fa3074260408191f625b40f2896880bb04b428e80bf0dae0d2411e8565000a001c00b8003033e003c0d7862f0a0a017463180f912560e4c0fc83d303ee15a202ec017000602fc0cf84eb025a13fc36b86f50d0219f428e8349047a14642b28475001e001407d80070d4206bc3178115081201744908569041a05d202ec4eb046e11041e982b112f20cb419580c9040610fc02e80af034e028c2fc83291a1a06b2002c01700061a8405f819f025a13fc00781af0c5e141421b838d03ce001427584750a1a14e426a85650a3a02040cd819d07a6069c0c5839317f6155c07c81150812028c2fc832902eb09040ba411589d6045447e8dc7109e339a08ac4eb0442045430085c90c81045645d88c706ce3b8c62c40f9833e13ac3508c63127e33ac4bb847d12561b341b382f118b22f7c3c4879116361e843e989dd03ee0a645698ad5088e0a5414d810d06ad02fe09684ff0979023e1c0882a81030e340ce88af0101003e09684ff097a003c27884ce801f06d409684ff0c5e1b5c00b80030d42067c117838106ca2a7c003848b0d3606bc22082df14a2361c22c8475018e0fa406582a301f214940ed81ef07960f1c2b480bf011e146c0078c3903fa03f41838bdf0f1e17bc4e186c1022a13944bb424197be03f6480814d01f908362fc85fb0b0108061c1847504a201a433185c3051d07966e181a283670cdc19c8261036504b675581e5025a180431286350f8907f62fc862f0f7a07de2fd85ff119507960968af103ca04b42fc87bc83cb04b42fc81e50c4a18d46148919002a002c00983e10a560f8c0d7834d10de11d412887ed1b2610a40cf804f1002088417780df062628042bc41e595e204b6312812c82e705cc46241e191de24444898eb1160a137458d41cf91de26ac48941ad916e04bc0fc89ed069106960f68bee83330364283419389b2026a0adc34f1a2e0a540ad412d802e000c3508635035e30a400a800b002604b40cf8807032606946c983f304420bbc0cc8974834b18d4005801500260f8c1f38c29035e21bc3e282170b920fcc0cc8b1a832718d40058015002604b44038c29035e05d41108c22825b18d400a800b00260f841f183e5185206bc09689190326136426e87ed168e0d3423a8251084e364c2d587c5009e311410b82450ef1064e31a8c230c6a0054005801307c20f8c61481af044205d423a8329097e1092096cacd049a1a6c4e240178c4a18d40d7812d03260d4c20987ed18520fcc00b81a3097a067a0d1c2210d4a139474d85c9033319040624193825a069200bc6d3185217ec00b412d835e18d431284ff18520054005801307ce0f8c09686a9100e064c2fc85fb0bed064e27f80150016004c4478acd12b21b942a385211846054606c8373132504b6312863509fe002c00a801307c60f9461486f3159a051409687c50c0205420b9c1f911750546372852109fe151c4ac817302a106162fd81758d46342a0b9c9ab184505961c788c482a313fc19087ec8293037c26f847d174a2e0a0a3c1790cc904fe20981398e2a000a098c0c318a5049e24484f31aed049627e87c4823b245445b411792ca000a089c6710b8e128a083c113119e210445e837301c605e411084950b8a030c083887716323a6c3c487910bf61f4c4ee865300061c642b484750c961894463847d14662d341f885c70a42182c29c84170aca0e0436c882718be13041eb88b9020607cc58a83b70541041e08988cf06e6038c0bc8221022e0c54083878f0006270c56f8652822f0bc4177841711720e042ad41138442199a083c37304420c543c889dd020e1c6402484bf097a222c2908b4d118d041e18a879113ba12542e28b1b0bf217ec0838719097a11d432586030a42253c5a6853a820f1c6425f40f3934e125a066c0c31dd502a60718496814f03cc00340a19c46008605480068007029c08380cd1322044c4c582af000625cc4838117000e038c08380cd1322028446880211dda136427384dd12fa07b408e81e51ae5047627f858c822f03341d34107920e03344c8810706e6052400341078226041c4c54113819a1af2083c00312e6241c05088d104260084177830f10be204c26e897d03da32440018973120e028446886010f1e270c399879113ba1e244e58213019a2644097802110e214846f484ff0642065c6b984690cb9000e0668991014223440978021120e21c424a81071316086c3008003018a204c4ef87890f1e272c39989c3022613844be8489022a080432e8331048a) (ReplayFast.packedGroup 6 0x9fc49e8e27034e00d40418022802703f45ef8012802b248413f835c8027004c131826f06923ac41eb8365033a2c6c011803309ba221a009c3d5052a09041a4400b837e115c29088290016005400982290bf20ca430a87c5074e2a241c48184874f0054009800b07c217640028c6708ea12fc0f684271846019410d828513d22f820dfc4750c1e198a094c0130bb2068412184cd09ae13dc14981bf04c604a21d1c45b11f50e860f680010cc211dc1428292873f1a9423e8a3f0d810e760d0838d8486000a1c4c21b18450d76236835d12410e1e44889891dbe25ea1c2c71506ff233c006891a80c70b8c026835900c60a16142827f01290dee30a8228807312fc034849f007225fa1aec26105250d5e002890486a709241238828869f0904001434d92f20eb423b804d0cc50d2e1208263052d0cee38a88cf131225ec3008a6e867309443458249048e17640bb4333826207843608819139629a421d433197be29d406289a509ce26d2197c2f904a22a8c05e8295050a09fc17f80948113022443983cb034e193a196c4251a6210b2190c69b19990c7634d8c250a7e0fca18ac16d04790c3e1a381df07ad0bfe1948aea85f31c6400242df8486068402b400780ee001a16cc53313550b4e10d8ad11a25066e0b6819a82af017c0788156859b0a4404a41d58a6a16640ea8094857b185423a8095057a019c2298658857b114c439421584c20a520bcc1790a9106760bc8214810705e4041407f82f201fa003c19d000d066e0cd800683ab075400342bb865e001a15cc503000d074e0e9800680ef01dc0034195832a001a03dc07b000d03c6078800681ef03dc003418d831a001a0f1c1e3000d077e0ef8006856f155400342b1870e001a157c37f000d0a8e1c6800681d703ac00340ef81de001a03ec07d000d0a862a9800682db05b4003416782ce001a0b5c16b000d05a60b48006853b1bdc1e1429b8dee1512026c6f700990a6637b858480071c2400142978e1a000a14ac70b00050a4e387800285231174001428f8b6e000a146c57d00050a1e1dd8002850b0ed4001427f8766000a13dc3bf000509c62bd800284df0eac00142638762000a130c6550005097e3268002817b02f400142598e0e000a128c47b0005092636e8002848f1b6c00142438d62000a120c6b3000508ee36f800282b70db40ad4237843611a211ac36d050d071635681c482a313ac0a8422f8d3a123206ec4e501b9080e1b5878c83fb0dd42b8401d89be00720d1c52d034507d63678748825b1ab409641b386be06ca0f8c5b1052d076625f81d883870ec40e141e78dc6274a0f2c6ad0909072e25f888a835b1ae43f84187861a37f205bc0c314121e7c05b41838826000a0aec183030e01c40ae41a9883602520d1c0d9039a061a021c041008607ec42641538dd206d423a81530c4618c42ec41a186a6000a0a2c145000506463478b708317035c44240a18e36028209cc3a30ea21eac6c884928143028449582ef02721b7c1d588dd12ee15bc072c90d000d02861b5871b047204e424a818b104a039450480a1137e28bc675418b818612f44aa888d12ee04b44af40e5904a28244b6831904d600144c4846501ca24ec517834881cb209450488190f42272c177893f059a0f4c495839312de0dac36389db14d2214c1a880971ca603940d487b28143031c4b6818b046a02820c5c4d909ba14d41a9897681430d9417786a70d822c6c41282131412028205fc719017d05d637687430e460a6c17f82b8828f367c00341438342001a09bc3430a7904b6177826f01be043c26f8c3304e2288208ac4d50a160002083c4df0f9503e6002827c81eb00142ff8521047215a423a8623028e001c0718d8f0a22000426a897b169a1f44504888517ad01ae23a8569081e13541fc842d0a1a01ac49c8e02817f001431f40a98a86001a051c147000d016e2a08006805f03d41a1805b02ae1944017868116e5023e41281411035020629282c1138a1d1202ec1f1003f24841e94017828616fc130829305c9001609684ff08ea0014007c50b1251001600780bf033e00cc00280a9003d00160408475000a001c00b80030d4202fc0cf812d09fe003c0d7862f0a0a017404781070ad214e42b280a316b203e2083c0fd03ee07d418340a988ea02fc0d7862f002e185405a81c31096095411d4081801e02fc0cf8033035e18bc47d896d12d202040d185fb016a007a019c4eb0be5007e0078017000602fc0cf8005000e03ec35081af0c5e007c3ad875d0ebe1f4c4d288230d8200cc05488ef092e245a054c475025a13fc00780bf033e001400380fb035e18bc4a9890111fa17ec4138569032100ce47d8911018a26fa00fc00f002e000c05f819f000a001c07d86a1035e18bc00f88fb12da25a448880c5020a03fc24b8f251d0e39943c481cb0df60e7c3e98d6a803f0454027826b08ea04b427f800f002e000c05f819f000a001c07d86a1035e18bc019801f11de245c05481a30bf61e242b487d30a72159420d810718bd007e01f86a1021e3c9409a81c7039614e42b288270fb21f543cf89bb0ede28cc00f80590da21cec1cf86ca8067185423a8663025a13fc00780bf033e001400380fb035e18bc21b88fd122625dc1b98b031c46088407f820d0f221e3c2b489dd138614e4089841b0ba602541f48e7b0852)) (q (ReplayFast.packedGroup 6 0x9bc142827f0cc227ec534892b012e019c08585df049615cc1ac872d0e5200641e487af0ec602bc3908351010638da028c90100a20dcc6bf405186ca24046bf836712563aac0548e1f04de05b4028406381ea0d1c0a2830d0de2018c4b68eab0916080a031c0f503360514151830d0e0a24040248eb1068e2a8c00280c309ce038c29684350f2625dc75586c104860cbc31282710bf20a5c0318002833703d4382892b12020da40fd416384de0a5200ec0df003903d648080c31196066c6bf8bdf0452223410580c912da00142768ed1163620941788a091256058c0c580f4846b06844bb40c981860322114c9011afe2f7c0cd820b04520e04377892b05e22c6c11a8917000a1c642708eab0696094e1388976846b232c10589011afe08a41c0892b17be066c1788b1b0dde001438c84e11d5600344bb8271071908a610589011afe2f7c0cd82290ab6245a114c90115020014273896d044f0c84755419b9202030c1b2820b1afe03145ef837306ce24ac0b1819b0c820bbc48b83151d55066e4808d7f06ce24ac1b9820b06ca030c44681df087a245c002833101963aac054819a803b007464a420b83ee0cba101c61519be01a415a41fd840a13ba0fdc365061d07860c1834a83b3009428641c5806a14e2006c645001a02f20e0c23b05260a5412182fc837f0a8403e814282cf2a540b38094837b1a9c272810f0d82275419241b387ae078c30441a783c602520cac2970b360d4a0c3c27b066d05fe13585f903ee05a623a80bd0cc5059611482930306054c25e8615065203f410385b51845056e0f68000826f098c1208294825321fc0bf887a81e3094405e8285067204aa02fc91b06de242201bc1a1052d00be27e8226805719441818305101a00ac078868f12f20d7c1a1812b00be1c6429e402b8ca20c0c182880d025200ac0178119049900ae328890512e2038c0158303060a2034180892f0d2a1a0417686930092233c1888791134a277440d86bb00be25ec2d284dd146604dc0d880cd07d200dc2fc85da825702f414a412983da04661af83430e3202f4131829507aa1a3c0f481b2822f098c1ea402b86e60da4015892e812701241a0889116f222846a0892e805301a408c891b097e0d1c11881ed0a7a024c03a80cb020600a411f825303f620343cb80f1134a254a014c02919de08ac406407b830e01dc03d83a905ae203418481691529041617882ef125e131c48d40f58d360adc15886f481cf06f414c40b3836a1a34690833d15cd012e467891b06fe1be472d404186861562012c475000a115c012803518ce186c6c7898905ce002c350837b119e0104011808d12e2012c44884bf120a00042b280b309ba25ec0e585d512360e1437c8562816700144b889890c0211d468686c10652175440c832d19f225ea025c035000a01040118971004a0b9c6c7898908ae319c30d837b119e085c300800b0d4213ac2e4864112090106012803505ce00146c7898908ae319c30d837b119e085c300890506e63a6c020889109ca062c4bd878f13860d52020c035000a115c0128c670c360dec46782e7120a0dcc6c78989042e18040208781185a002c43687a51ba6185c4a2804b1a3a0674178855b05a6246c1cc823507de056a025c005004a115c5ea81b5006a0b9c48283731b1e26240258025006a0b9c002845717aa24141b981b508ea363c4c487fb0ab20ca41a180ff1235012e1d283a91236380c07f8328808326bc3f98808806b1c540054025804a14440f6812a804b13f4005800517d6001401286471121009623a82b90016148406c802506f6198c2758715000a233c43684750d4217e4194860f0d82262419d8819104a206c0c28115139a1cdc4dd8c830416071c09d84a104da0f72012c00b0a4213ac38a82b901b211d428985170a2a144435080050cbe241401282e30b7e0b7401a84d5022a071c02087d1104a128425386c10cea0fa42fd80bf085e16bc027837316fd0106504873716f204d4497810306c61a24268403581b201b44bd8b4d14de1f442fd85ff141226244678b791aa60bd44974025801614842758715000a241415c80d908ea11040268921022a25ec5a68a6f0fa2007439b891b03820cec07a88ce8017002c13080250a22076415c84fd0a2a001405e84750a4200541a581150002136401a896911f621644b88911110e0ddc531886b020a3994101825c806b148401a897b12362414448847d003a330a01ac6a30a4208e447e88ef10f6043c06c82571a5e17ec3e3890113961f4c2d78bb506f217845d28324804b002c30d865f08ea115c0028c670ff6308c0da801384721d12005c45700160e743468249048e04a2005c00b09fa145408b8511052600941a78475000a0dec00a82850002136c33183490bf2183c21183d700260acc0574025800a25ec4b4823911f9002e22b800b0fda081c0df8977000a25ec290837b118e18040fe88fc801711d400586628023090413d829480170ca403686150bf2002c30f82070c3a1a9400281bf08ea115c2908015002604bc25f83a10aca0a440d383d507a60a541a183650d1200d4172823f009600440f98cc1033a008c0f0816509ba29bc360839f0666009440c882507b20714504804101661c943a980e717be3bea0b2c16512d900d604a8e27127a00d40418194834f12fc00a8475050a) (q (ReplayFast.packedGroup 6 0x68426c84e5006604cc10387ec803f000c097801f00860a4c13089210d6d010e0c180e10342180402180af034223f40ca88fb0a66095a02ec23b06fa0c7c02e8b14808702bc4f88601025e086c1bb886b06921e243c783d5063e11c44e587330ad22ccc021401f80060a1400f805e81c316d40cd408588ee0712031c4d908ea076202fc1ef0295007e14281ef04de1804097821b1d620d241eb836500422c6c0c384e5002206844894017858e007a008c4d9031d001e00380eb00c6001c001805f10fa21ec43b82630482085c300837517c23a6c290819303b62484130803900220a4c43f824703420bc46e5801680bf001c0f6805f022e22e202fc05f00c607b40038085163a23ba042c003042e18041ba8be10a4212f202fc00300c6085c300800704de098c02f826311de021474d4063800e038403180eb80a2027448d40e19172027443b4063800e000c300806310fa098c05780eb1242038400a8261026e0a4c33d868d0492091c27c84ad08a62bb2075c00310f6098c10d80af06ee18041a2812909b203ac1498125069614d412f888704920cf457640eb89b206840c1878b110e04cc1038aec815f023401083d280c7000c03180af01d6010447740eb83da180410d80eb049a067c14985350366045e1a181168367097c3f1419f849a07b40c183d5068604cc0cdc207188103ae0f680eb024a0104488412586ee030c0718239062e278c29a40eb83da06841ea8343122214cc0e740af8c0209bc131890911de0da4178821b010a2c6a031c02100c60f3c1a18d7480c7098c6ba4007800e019c0284007800e000c0318877116e1e8c25f815e80c7000c0038067001a21ec3d18034805f343401a40078006018c467805103da241400380af01d625c412683d3043618043538365055a277c3c4878f13961ccc599802f024a010e1228042805f066c01785348337060c0998c66824b0944123828f052903ae0718eed09b213744bd82430342000414b82c10492091c63340af80a22414137892f06d2204c042c4d901d5001e0f6802107a607b4142800700ee136c2308065015d018e031808510ee07b412680eb0266066c149853504be04920cdc133030605fe10387c481d707b40bf8284810b000c07580630c020c640c3819506ee277c3c787330f12272c10d808503da24841a482cb063e040402182450ad1021618c8187032a0f540428348832b12540068165067a081c1d14085849a0f4c1be86010d4e086c00d81010f121e3c4e587331666010c122815e80870c640218a6904ea09dc1cb808480c7018c46288b7043e21da031c0eb000618040ca806301c307b4490888710f6098416c829303422222031c31907a60f541b2837d0692018c1c7800d0069018e30086a70a66018c479884911e20bdc363800d052615940d088fd08fa137453786c101c2206440d87d30e4232242d5857480c708e403141958006061e300828503de052c10d837705de2c6c26c817f88ee07620a5c4770b6a081c0e28183184503ae0108319011a0f4c010808d050a01dc1eb893d0691001e010808d04de0a1413f83d700ee050c00380eb0296101c0ea409d84c60102042c09d010905b606180df0cd20e42078c3430365036e0c18538817f090412a8186814313ac30080cd013726844124063897e026a028c19f112100e611d82870429000e0318002806b0ca417f89f901e1006601c84bc800702fc00c8003131201440ac837b08ea00d430d82610556248415e82910a71014600c800313120dec01a82070b6a098441489210306036a00cc0511202000c4c480c311960284120826302fe0064020888d031626544d2896d10361b0426c84e5046a065200cc9010006262402888cb0142098c0bf8041111a26544b681b508ea0062099c33d013502864658003131224040288377122e02844b681b508ea00645ef84650f121e3c4e5873300ce22340af86830bfe0914099872e82bf11d419480350b0d019e01284bc8033000c4c48035040e16d400c852480a302fc031806700a202ae046826317450146046802300ce098c028890117be232c001898906ea25b40bf80c900822232033c0bf122e019c031808d0156008e01180c682b30e0c0b44145811a09bc07ac2af07a502ae480888d011a0bbc001898900a20dd4061896d1842269440d82390142257c46585f902d20dec23a830b04c2097c29c882905220af2033c06700c6008c25e406792da000c4c4871b1202000c10f898880a30144031c00301550146010808d07a60234028892b00ce25b4011800313121c5403140678042000c4c4890104721c541e980638726000c4c4890106d61b1c1788021050a01dc003814302b2032c1a88833062101460468021000626241e9871504dd00660c1882880070be400280f512022a8c031888d09da01446bf8003122e2bec1a0834b026e006449582a305e2073406b8b7f009e3aac197826104e20a3403682c28007000c4b68051000a018c44684ed1202089c15181cd01ae3a1c6e0897702063aac121827100ad000e02889011546001407a8003122e2bec1a5892b05e200641518eab1b02094a00cc26306820f3a001c063111a240406f8d7f00a200142768aa301ea030c49f886506320bbc727815f0f121e444d282431d56272c3d089dd10360cbc31a82711da20a5c00185f90726) (ReplayFast.packedGroup 6 0x9c031808911de1a8c43d85fb1da2208c3f4881b14b226ec4128737039a0534479884915be083c111803111e20e0418e88fb01f614b476a80d10a4604ec792871f00b100c600180010d46009c031808910f617ec768881b14b22b7c111820f0b561734477881913960534479884918d201bc47d831d00060004013806301122124479814d10f61a8c2fd8ed10b56206c52c85cd15be083c1118819139623bc634806f11f618d41f488250e6e2a8c379862507e600c42c180cb09e6138c47e406f86da206c4dd88250eda20643d0881d039a14b40d180d907d606640ae8b6900de07c40ba40898d4617ec04484ed01ae03cc360408986e6007c07f887c80c7018c0a6887b116e0a8c0448679007623c455182a3011219e418e88fb0d4617ec360881b14b202b447788f3109216ac56f85cd041e088c1f483eb0c2a0fcc282808f052a03a4142408f8d4617ec36088250e6e20644e685ab0c8a198415381f508121f04214804f019d022661280a907e5018e110806309da0612042c825103603140a0406384420a8c00f8d7501fe018c062403b847609bc157803907a60a5c0db81a680670f3c7808284804f00ec0198085004d020612080810ab600e40ce40278006000401b88ef14ae091410b85fb0b56173c0c287ef09b2139c27088fb11fa0c741218489070216b417b8026806f000c10b86a30bf600041b98089023600da044c38b000500ce019803b011202161208084811322dc1b9800301fe22e2042c55b0102098401c813715460672040c34304c62b8a01dc03303be04bc08b80010006020452b85fb0b560e5401d84d909ce138408d87a3119e25c44bd8245048612242d687ef1889020600180010546017445b831d042e23ec031c4e703090176372800100060e5401d84e709c203146e581ba807708840c24033800600040318069068e01242d586150a9e0174277803306b208fc0e3820504c2373c149846b0aca17ec3518adf0fde1fdc4e687e90bce10240348003056a00ec57a842b09b2164429688fb16062442031c069068e012402fc1df00bb185401983d480af040c02b40598e761f8402c856d013e164201bc08f0d8100ce561835880631a6c588885b1dee12d2017c0df0141007e1208030802f090c14a401589ce038c2968da50361004638d8001800a0002006c3371aaa0cd2005c243006d0006000800d0022000c0ac86a30066018c3608819139a002c12181a1052e0a4c3468645054e102426a84cc8017005423a800b0a7100561e98007052205640368095002a06d4044401582b201b47004011800e2482006c00d050a07bc23b80250a710036000825906f5001e130837a8003000c003800100220034131834b052609241238c67004a098416089b6801b233c006891a802300440038001119e000c30081a112f6139435286c1104a282400a8c71125d005600080030022001c4678565034225ec00a891b04c60904097823b070e04aa00ac6010d4a1394360881b14b220643e9810f098619c46224011800e000446780030c02004448280c3043600541a5867b04760924123892f18ce0bc43208971067a005c3608b1b104a0d941b48a09011a29140df401789b2020200ac001002224140618263000e233c0018601034225ec05784e50d8220945048b79060e0ab411d80168023001c00088cf0006180448d8015001b0044006829280231a9c3008945072609bc142892f012e004417b86c101ba206440d897b139626ec52c87670646087405d810305be25c200ac91b0d4e233c4a2812f0aca06844bd84e5021e1b0440c882513961f4c39b899903ca0e4c05786b700ba36b40e3892f01aa1f32000c0070006000400a801f1172098c45b822106ea11d4017829304c202f449088f7030900be0d088c70066139474d401f800600bc00f8293017a1e8c45b402f8d4e068446384e5005e00ce2fc85fb02d100be36088251412047200ac003000200540198001000600bc6868043865205a2017c007025e00040018015005e068402184d909ca249c0af8df30ff22824596814c808709040018601047600e409580fd124234341ba8ac90a42064a017c003002a00bc019c29304c2248405e8d0d09b219b2017c003034227c4019802f122613946868035817a00d2017c00d005e085c26c84e509d6249c42e815f05ee0dbc36385ab1be609145c087f50fde0ba44e58483164a373428484870ee100ce00181a1002a08ec019891309ca3434128812a806708ec0018015025e003414a82510f4603f200ac28503de021412c828503de018c0174001800e04bc0008015003e0a4c0578261017a097c490805503ee1adc1a588b7049205cc3e282c101a5007e14281ef010900560c185b502fd00060038033003e0d2c123824904c60a4c0018601015e00542648c2304c202f416089210d4614e400086c10a420cf440d88fb01f613544dd8b4d11f900561238249047619ec300821b06ee265408082f1163613640408475002a0002019c007003e098c1208003034202bc019892100be23f401c826111e2010c3638371020d017e0018007003e00cc13180af04360ddc06b83170f1e270c62385688067098c05781a11df2060c30083d306fa00cc3608825103628244dd801b11fa34bc47d804304be243c611404391f6098c09b8165048e115c1d140338306)))) (q (q (ReplayFast.packedGroup 6 0x1446781a5181601446ba8045006e008c03b864e808b001400e897b09aa11d430a850d022a1fea01bc02f003200840468c0b07a60004290847506f614e417182e708360a7200cc0010032006e00d800517d50066037801900a200043508037000618044af88251412036427588f906ad00de00c805101b200bc001803706ae001423a88cf004a0b9c007897b003a29bc0b0891a806f00bc00c8051000614841ab800508ea233c30a82e7006e0ab415981f90bf608342b485670c9e06a201bc4750c2a00144a2886d0a42006402880030aae246c17780370bf615a42ea856707a625ec2b283930e9d00de17785310a4e036427580010d42000c4af80371032209440d8225042228244dd8a591c9e1c740c084990b9602e439086c90f8100660378003003218041ab84bd0a4226ac02280051236072c4bd40458a4204bc00d8003008a0014325897a8033000438a80050032233a00dc0670035008e01081888037000438a801b005e01e200dc0010e2a008c01781af00a2000c023821b0c02012c02a801b02021e3c17883691386022458d405586fa0e9402a831b01660b1a025c051005e06bc001804704d60d2404a831f09ca04041b48001000625ec02585d4812b000c30081b1104a282410d802f14ba0c1c156882a81231474073407b9a4201ea03fc0ef01ee203203cc905061a0c8462b4019868e07b400c404780021c5400288cf00ce0014448800500f2246c0178905000211d401181b50c2a0dec06b802505ce16d410380910a1a149402681c703de142c17082dd12f601b417584e5008e10b403f83cb0506055203cc02f068211d40da82c5004a0b9c50e841b0a4900de32084eb0b91008e0468022805f000402080f900021c5401b802f0082014400182d1134a206c3c789c306e608840028079119e1804066808989ca0d544bd407988ea00140018615004a2b7c04885670baa02d44b8856512f6072448d402f805e01be38a8000805f00bc00082f9120900be000871500021a84001802f008200dc0468601044200140128063018e25c2031c00500a219041788395002e24ba01bc04100cd00be01780370082001402888cf00c602d448d4063804a00140828063012225c2031c005128a000400182210d4213ac06f83270c821e243c889dd0a6e044c2ea872108fa25ea01bc02f00021a840018041000a0144467808d006e01e41a081c307a900de04680050bf608841778641004625c2017c02f008200144678347040100be001802f00f20104002803701fd010638c8000805f077c0248343119e0a8c1eb40278ab601041d2819c802f0e94072401184860924138829680030044000400d84c62cd2000c00d0002000c00b8063120a030c013802f0c0201bc27680d701363cb2037c891120a01bc48d8343027a006c3c789c3188e0462037c905006a0c64135837f0c8a09142d582ef1122180408f8501019a13844bd8243091200ec2d68789003500be00b8063004e24140068001005e01bc4128a090e6e0c1c11d826f06fa035c46783cf0682246c271897b0486022414b406f805e000c00b8063120a030c00080ad1da100be00b8063112200bc4678891068e07f2017c01700c624140138003001a233c1a3813d125e29743c789c315be00d2013c003002e018c00080a1004e00d444884ed00de2412013c00d002e018c46780a10002000c01a8905004216ac2fd889101863b4440d8a59004e0d0448d82ef1032272c4a288251412077404783d303c6074c04a80a9038e208c3f484ed04c200bc17385210b9a092424583e9052a19e425a40a981ee03bc0c6880d053e0b6a050c00d002e029c0ef802107a60a1403b814301332f7417340479d0e288c1b2804680c7003418683211855005e0008003002e018c482897101422244054800109d2030c00188cf0132246c1208093104a0584768409394121cdc0494099928a21b404c80ad8bf600d204cc4e90a5a0bbc4fe801d039a038c06186c10c82209440d88230422282439b89bb0fd21afc09d8f2501320162050c905014202a6300821b0029028648288cf068e00d446784e70a5a038c06185fb0d82206c0fe8b60811309c4173404581c617f45b18d850f121e443c780451396277439989c3032e08da00bc00d0002000c031897109ce2414061894510da022444880170c02086c15f80c90c820fc404fc2f105e638f200bc97109ce00844678027068200d4482891b05de25c444880df0186251401085fb0d82190440c8825044a272c39b82e70492023c1e981c703a6078c09a8095021e098400b897a811f0e4c4a682848113139c0978089119e023c30081b11236047c01a408f804203c2044c021061d0216010802680df086c0c24063801a06ba02ec1d3034d00ee11d8162806f0d941ba830f119d00360068034806307244bd402f8c2a03a4331828508d62d0c1494027879e0f5c0f18284801b009c0008003001a295c35185fb0e362244768882514123b6449782d1003f09bc11d82af00760f4c34488bf03c60d6c0e0816705520b22006c027001a09ac07e80270002000c017801f006e00c2017c2170d4617ec01780851e5900c61358027003e0172006c0030002009c0318089116e21ec55186a30bf63b4440c89cd006209041318341026e0d2c1ea864504be06dc47f800d04e22bda018c0030002) (ReplayFast.packedGroup 6 0x241400f88cf0bfe1a8c00d804112e2084c031401f9122023400cc001003611d41bd8971004a022403b85390306142c2b28027009a25ec48d82e313d20722002c009003e01040118001000a084c1ba85ff011a0064238871505e2008401a8b1a800b000410983750bfe02341ca8b1b09b21c54002803589b211d402587fb0325008e004801f008209ac00d88fb00461c54010802d808e01dc611401f8012007c01a802d0e2a008402380770f8900d6020803504720dd4046847500ee011c29c850d09aa1c540a2818308e22bb4620816d0fd900d60468031803611d40128077008e14e409f8744805b1c54055402780020d0401b8077069a0f5200fc009011a11d40128077008e14e4611827d03050026000800903be009c27380410e36241400f8049119e17fc0d8882514122cb449782af0879007e0008009004e010438d890509ce246c01688cf0d060d9c00f892e805b00240008069068e017a015c3430d72048414084fb00ca233430340278e3625c401e8501014e01dc44082a50199002600080410056002401386a30e362244482892f01be0bc40dc83110e32269412082631036257c2ff88cf068200341ea8079101a017418280be805700240138041000200ac00084e70d461c6c43689451122241448d892f01be3ac40dc8c5902da1c643c4879112f6272c4ee8c690a4600b40378055101a00c4044402d805a00440444031800212440588c590f2227743c487a113960924138801102d60e4c142808f0a3e29a404b852104960fb43df402d806e0e4c142840d14d1002600f800880571c6c43689451122246c02988ce8047000447788f3109221ec02988b6803f1c6400f40098046002438d80c480470abc38d802300560d2438c80848057000401b80d30b6a0b3c17d8d2104d20a2c46d806102de2032013c9630002009c018871b1122241446786a309da17fc3608825141200ac596892f074a0abc004803500fe00b40238c66806b0e9401e80d500862d043708035008b1c64120402b8056011406780b2805700f403f80990055010e1d2802f096a0284343803580020abc11e80c103fd00c600080270e362244482891b1bca233c17785ff048a3b440de882512f6031c50480d500b6032c03f80d9015100ae01784b50d0e00bc25a885b0d1a122c10385b51d25009e061871b00fe009c02d808880530d04061803701a601e4144807d1a720f9c12a86850245009e061803d005e02ec25a8055049d004e273852d01c62f42000c32f002600041a1802704c600a466e802a80531c6c04e4027805200040098719004e0102014c03500261c5438c80748027004c01a401784260322009c0130e3200a400080b50e2a25c44368945120a014446780e309d6005c49782f10d9a0da462c87890f221e843af89dd18ca01042b4819d07ae00c41c9832b0aee345c0568e3912f611f40bd40318ad20f4a00bc02912e2014427580e3016a233c3508301074a027c020888500ee1e243e9801705aa0d8c01284750652161c2b384d50121005e014897106520d7c04380ad04ce0cfc0f5897a80271c6401486a100020d7c0438329016a005c070827d0e2a21b4028892f119e13ac06f86cd008211d4596821300ee1e243c8878f00261f4c41a875f13ba1ccc2b385870aca13544bd8a3319ce2b541f48409021a05dc13384290c8a08fc02786ff04e612dc1cd81d080330e9407a400986020e941578146800b060c15c85348003037400280dd0086006403580dd00021c5448d82ef005225c407188cf00820dcc5ec82130f222774004897b09ba2d3458d8521025a12f4448400986520022000c01900d6037438a891b005225c41c1800100a202f4020847506e600940448539001e1594018401385720aec00980a280d700d406e806b0e2a01d625e8077014501ae13e8041065201d409880dd00521c544b880511236233c17782130c8204b44bd8009815e00240354075806a037403a80e504fa039c55b40e581ca2ada03ac08d07060d1c25f806900ea055c4c0806f0939039e177838301c211d401285670b0e159426a871512f6014449783990e9d039606e808d055e038413e81a505de0e0c1e9802508ea0e4c2b385870e2a159426a80510e9e25ea070c02917d5037638c803481b30bbc1098312818b16d41038c66813700bc24581e7018a026c21f4029805200d2062c6e3018900a638c801a800300a4000406b80d6000206ac1270001034e2ca800081a308c400040a5814a0002067c22d000103361178000818f075c00040c588e60002061c171000102f62088000817709e400040b989360002059c4c50001021e0438000815f1a7c00040ad8bda0002054c265000102862018000813f05f4000409b880a000204acd67000102266c7800080fb29e4000407b9aa6000203ccd4f000101de311800080df08ac000405584660002025c60f0001000e00183f4808f18c400040458b760002020c5af000100fe3178000807b0ff400040378c260002017c69d0001008612481e080330064482401b82a6000200cc001007a1c5438d816880071714000c0410002006c0008715004a12f400280030042180402884eb00021a84360881b104a1cdc00c894506ae000c10d860100021a8401784eb1906037c32080c9007e027a011c07d00f50086000871500320234017802106ae)) (q (ReplayFast.packedGroup 5 0x24000800500820de400885330016003403686a30026298c11c87930d8217fc00388c7029221da003c00308ea0104002800700f6248402380830a72193c16640138002000c23a800510f623f407d8a6f0bfe22dc0038921004a036c01640118002002c00686a30006001444388fb0082004446285ff13c2062a008c007124200c2005c00309aa0684121818f050a0044005868d048e133402385d8801b1e2c4b540098036000e000871b001225ec2708003000a2414006897113ca038c3e889bb1412206c00988cf0bfe06c2009c905000a0124068895312350036000871b001225ec41d8003000a1c64006800501020102006c001120a138405c88cf0bfe06c4412877d1032272c4a2886d12360dfc122872f17d2053c0d58111001a0da409c400d800202e4467890512361a0c020400980061c6c0008005120a0024024834300562a3c35c81210116233c50a81e9125e29842ff83ad04b60da41828db1002625c2004c001120a21b4002891b001a25c4273852d01c6002446785ff048a06c400a88191036086410489cd13760f742504009800a00dc03480d10e32090c004400d8002246c27d84b9025e001424a80b9014a025406a88cf06fe148406580ed0c8a152c0f98719048600341b48373125e026c054400d800209142ff86a3128a21b400289bf016e1e243c8878f104a00ec4e587350f0606c449780b300822ccc2c78205185a1ad2004c001068e0124019819d00720d62001c001000601b4002871b112225ec482899701ae002446780210bfe06c44128a090e6e2de40c588a1125e0df408183a50e320004120823b03fd00264828005001225c4296801d13ca246c3e88045012500264828005007a030c004891b068200a438c824104c621cc03c83cf101a06746b481228013035c0e68e8706e60102001c71b0002224427686a3000a241400186b9001225c4296800d119e1c642ff826303f205444af892f055a209411d873703fe040c450400d8d720d0438c8263001a06b403c880c8013000400180051122241406b84ed012a007c46785ff0e3206c41318825002228240bc88850b69000e0028891120a035c0e684ed0972246c177802104d600244b8852d0e3201044a983730f2237045bf8b830e6a27743f4810b08fe068c253807100e601643d880028043000448d84ed128a233c1bf85ff0362206441289cb14121cdc397814f14ea0d84618810880130254279803d005e0014448890501ae073427680370e32090c0208373001237042ce8056803f13cc06a803d0682007c03c85f0803f00bc0d68e3f075e098c2ce829a80133ae40bc40058012019c00480050002) (q (ReplayFast.packedGroup 2 0x22442758905000a01041b9800b119e17fc00b400b80022414002800300820dcc23a889101ae00641bd81c703b624840f7802501120b7417082e3001e01b44bd807b1d0e246c2ab8341187206440ce80c105e9001e003871500120004005806d001b000c25f8005097a11d40258bc302b614445ea40078e2a) (ReplayFast.packedGroup 1 0x3f001200040028007000600340368475004a003c0444005800e00244b88001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2395906 : (runProg 6 (evenMask 217) (s2395906,get4 s2395906 0) p2395906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  intro h28 h58 h60 h64 h88 h90 h96 h100 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2395906 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z851 65),(R u100 Z1754 100),(R u60 Z2662 60)⟩,⟨⟨(R Z296 u69 69),Z3947,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1005,(R u57 Z2074 57),(R u121 Z2934 121)⟩,⟨⟨(R Z492 u90 90),(R Z4028 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,(R u121 Z1274 121),(R u100 Z2264 100),Z3251⟩,⟨⟨Z662,Z4148,Z662,Z662⟩,(R u96 Z1530 96),Z2430,Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,Z882,(R u100 Z1860 100),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z342 7),Z3967,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,(R Z2140 u58 58),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,(R Z1363 u28 28),Z2329,Z3321⟩,⟨Z704,Z1572,(R Z2484 u128 128),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,(R u101 Z1901 101),(R u118 Z2799 118)⟩,⟨⟨(R u65 Z424 65),Z3988,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u118 Z1109 118),Z2191,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z577,Z4092,Z577,Z577⟩,(R u96 Z1425 96),Z2362,Z3382⟩,⟨(R u71 Z749 71),Z1598,(R u121 Z2532 121),Z3666⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3925,(R u100 Z183 100),(R u100 Z183 100)⟩,Z961,(R u37 (R u7 Z1974 7) 37),(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨Z458,Z4008,Z458,Z458⟩,(R u71 Z1174 71),(R u60 Z2229 60),(R u121 Z3149 121)⟩,⟨⟨(R Z621 u5 5),Z4128,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1498,Z2380,Z3439⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2604,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,Z1765,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u71 Z320 71),Z3952,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1018 u88 88),(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,(R u121 Z1280 121),(R u37 Z2281 37),(R Z3258 u128 128)⟩,⟨⟨Z679,Z4156,Z679,Z679⟩,(R u96 Z1540 96),Z2439,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,Z891,(R u100 Z1867 100),(R u118 Z2784 118)⟩,⟨⟨(R u71 Z365 71),Z3972,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1060,Z2145,(R u57 Z3012 57)⟩,⟨⟨Z540,Z4058,Z540,Z540⟩,Z1368,Z2340,Z3325⟩,⟨(R u7 Z716 7),(R u96 Z1582 96),Z2488,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3903 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R u37 Z1912 37),(R Z2829 u56 56)⟩,⟨⟨Z436,Z3992,Z436,Z436⟩,(R Z1123 u88 88),Z2201,(R u57 Z3116 57)⟩,⟨⟨Z587,Z4101,Z587,Z587⟩,(R (R Z1444 u90 90) u124 124),Z2368,Z3388⟩,⟨Z759,(R u96 Z1638 96),Z2545,Z3708⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3929,(R u100 Z187 100),(R u100 Z187 100)⟩,Z969,(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z462,Z4012,Z462,Z462⟩,Z1194,Z2236,(R u64 Z3162 64)⟩,⟨⟨Z631,Z4132,Z631,Z631⟩,Z1506,Z2404,Z3449⟩,⟨(R u96 Z801 96),Z1712,Z2619,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,Z873,Z1817,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z330 71),Z3958,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u88 88),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨Z509,Z4041,Z509,Z509⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2304 101),(R Z3262 u128 128)⟩,⟨⟨Z696,Z4167,Z696,Z696⟩,(R Z1551 u90 90),Z2457,Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,(R u37 (R Z1888 u5 5) 37),(R u120 (R u118 Z2791 118) 120)⟩,⟨⟨Z387,Z3978,Z387,Z387⟩,(R Z1073 u69 69),Z2166,(R u121 Z3037 121)⟩,⟨⟨Z550,Z4064,Z550,Z550⟩,Z1378,Z2347,Z3333⟩,⟨(R u71 Z733 71),(R u96 Z1586 96),(R u57 Z2499 57),Z3620⟩⟩,⟨⟨⟨Z152,Z3908,Z152,Z152⟩,Z945,(R u101 Z1936 101),(R u120 Z2837 120)⟩,⟨⟨Z447,Z3998,Z447,Z447⟩,(R u7 Z1141 7),Z2219,(R u57 Z3124 57)⟩,⟨⟨Z595,Z4116,Z595,Z595⟩,Z1470,Z2372,Z3412⟩,⟨(R Z782 u32 32),(R (R u96 Z1655 96) u128 128),(R Z2565 u58 58),Z3715⟩⟩,⟨⟨⟨Z264,Z3937,Z264,Z264⟩,Z986,(R u120 Z2051 120),(R u57 Z2926 57)⟩,⟨⟨Z477,(R Z4018 u90 90),Z477,Z477⟩,(R u57 Z1242 57),Z2250,(R u118 Z3202 118)⟩,⟨⟨Z644,Z4138,Z644,Z644⟩,Z1510,Z2411,Z3495⟩,⟨Z806,Z1732,Z2643,Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,Z878,(R u100 Z1850 100),(R Z2722 u54 54)⟩,⟨⟨(R u7 Z335 7),(R Z3962 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1028,Z2122,(R u121 Z2977 121)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,Z1341,(R u101 Z2313 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z700,Z1566,Z2470,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z914 u90 90),(R u101 Z1892 101),(R u120 (R u118 Z2795 118) 120)⟩,⟨⟨Z410,Z3982,Z410,Z410⟩,(R Z1098 u54 54),Z2170,(R u121 Z3041 121)⟩,⟨⟨(R Z571 u28 28),Z4088,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1390,Z2356,Z3351⟩,⟨(R u71 Z742 71),Z1592,(R u121 Z2519 121),Z3645⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3921,(R Z164 u36 36),(R Z164 u36 36)⟩,Z952,(R u101 Z1940 101),Z2847⟩,⟨⟨Z453,Z4003,Z453,Z453⟩,(R u71 Z1167 71),Z2223,(R u121 Z3138 121)⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,Z1494,Z2376,Z3430⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),(R u118 Z2586 118),Z3724⟩⟩,⟨⟨⟨Z288,Z3941,Z288,Z288⟩,(R Z995 u28 28),(R u120 (R u100 Z2056 100) 120),(R u121 Z2930 121)⟩,⟨⟨(R Z487 u90 90),(R Z4024 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u57 Z1250 57),Z2256,(R u64 Z3220 64)⟩,⟨⟨Z652,Z4142,Z652,Z652⟩,Z1520,Z2418,Z3509⟩,⟨(R u65 Z840 65),(R u100 Z1750 100),Z2647,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z859,Z1755,(R u120 Z2674 120)⟩,⟨⟨(R Z298 u69 69),Z3949,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1010,(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨Z493,(R Z4029 u90 90),Z493,Z493⟩,(R u121 Z1276 121),(R u100 Z2267 100),Z3253⟩,⟨⟨Z675,Z4151,Z675,Z675⟩,Z1534,Z2432,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,(R u100 Z1864 100),(R u120 (R u118 Z2780 118) 120)⟩,⟨⟨(R u71 Z361 71),Z3969,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1053,(R Z2141 u58 58),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,(R Z1364 u28 28),Z2330,Z3322⟩,⟨Z705,(R Z1577 u32 32),(R Z2485 u128 128),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u118 Z2804 118)⟩,⟨⟨(R u65 Z427 65),Z3989,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1119,Z2193,Z3105⟩,⟨⟨Z578,Z4094,Z578,Z578⟩,(R u96 Z1426 96),Z2365,Z3384⟩,⟨(R u71 Z751 71),Z1605,Z2537,Z3670⟩⟩,⟨⟨⟨Z184,Z3926,Z184,Z184⟩,Z964,(R u101 (R u71 Z1988 71) 101),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨⟨Z459,Z4009,Z459,Z459⟩,(R u71 Z1175 71),Z2230,(R u121 Z3150 121)⟩,⟨⟨(R Z623 u5 5),Z4129,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1499,Z2381,Z3443⟩,⟨(R u96 Z798 96),(R u101 (R u65 Z1698 65) 101),Z2615,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,(R Z1787 u36 36),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z321 71),Z3953,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1019 u88 88),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨Z499,Z4037,Z499,Z499⟩,(R Z1282 u90 90),(R u37 Z2285 37),(R Z3259 u128 128)⟩,⟨⟨Z683,Z4157,Z683,Z683⟩,(R u96 Z1541 96),(R u64 Z2445 64),Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,(R u100 Z1868 100),(R u118 Z2786 118)⟩,⟨⟨(R u71 Z367 71),Z3973,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1064,Z2161,(R u57 Z3014 57)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,Z1372,Z2341,Z3327⟩,⟨(R u7 Z722 7),(R u96 Z1583 96),(R u57 Z2490 57),Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3904 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R u101 Z1932 101),(R u120 Z2833 120)⟩,⟨⟨Z440,Z3993,Z440,Z440⟩,Z1129,Z2214,(R u57 Z3117 57)⟩,⟨⟨Z588,Z4102,Z588,Z588⟩,Z1447,Z2369,Z3390⟩,⟨Z769,(R u96 Z1644 96),Z2551,Z3710⟩⟩,⟨⟨⟨Z188,Z3930,Z188,Z188⟩,Z970,Z2011,(R u57 Z2923 57)⟩,⟨⟨Z467,Z4015,Z467,Z467⟩,(R (R Z1206 u32 32) u56 56),(R u60 Z2239 60),(R u64 Z3174 64)⟩,⟨⟨Z632,Z4133,Z632,Z632⟩,Z1507,Z2406,Z3456⟩,⟨Z802,Z1729,Z2639,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,Z875,(R u100 Z1845 100),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z331 71),Z3959,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2307 101),Z3263⟩,⟨Z697,Z1553,Z2463,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,(R u101 Z1889 101),(R u120 (R u118 Z2792 118) 120)⟩,⟨⟨(R u1 Z389 1),Z3979,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1074 u69 69),Z2167,(R u121 Z3038 121)⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,Z1384,Z2348,Z3335⟩,⟨(R u71 Z736 71),(R u96 Z1588 96),(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨Z155,Z3914,Z155,Z155⟩,Z947,(R u118 (R u101 Z1937 101) 118),(R u120 Z2839 120)⟩,⟨⟨Z450,(R Z3999 u90 90),Z450,Z450⟩,(R u7 Z1146 7),Z2220,(R u121 Z3132 121)⟩,⟨⟨Z596,Z4117,Z596,Z596⟩,Z1472,Z2373,Z3417⟩,⟨(R u96 Z787 96),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R Z2566 u54 54) u58 58),Z3716⟩⟩,⟨⟨⟨Z267,Z3938,Z267,Z267⟩,(R Z991 u28 28),Z2052,(R u57 Z2927 57)⟩,⟨⟨Z479,(R Z4020 u90 90),Z479,Z479⟩,(R u57 Z1244 57),(R u100 Z2251 100),(R u118 Z3204 118)⟩,⟨⟨(R Z646 u69 69),Z4139,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1517,Z2412,Z3500⟩,⟨Z811,(R Z1734 u36 36),Z2644,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,Z879,(R u100 Z1853 100),(R u118 (R u101 Z2729 101) 118)⟩,⟨⟨(R u7 Z339 7),Z3963,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1032,Z2128,(R u121 Z2978 121)⟩,⟨⟨Z523,Z4048,Z523,Z523⟩,Z1353,(R u101 Z2316 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z701,Z1568,Z2479,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z915 u90 90),(R u101 Z1895 101),(R u118 Z2796 118)⟩,⟨⟨(R u65 Z415 65),Z3983,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1099 u54 54),Z2179,(R Z3050 u124 124)⟩,⟨⟨(R Z572 u28 28),Z4089,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1391,Z2358,Z3352⟩,⟨(R u71 Z745 71),Z1594,(R u121 Z2523 121),Z3651⟩⟩,⟨⟨⟨Z178,Z3922,Z178,Z178⟩,Z954,(R u118 (R u101 Z1941 101) 118),Z2850⟩,⟨⟨Z454,Z4004,Z454,Z454⟩,(R u71 Z1169 71),Z2224,(R u121 Z3142 121)⟩,⟨⟨Z602,Z4121,Z602,Z602⟩,Z1495,Z2377,Z3432⟩,⟨(R u96 Z794 96),(R u37 (R u1 Z1672 1) 37),Z2591,Z3725⟩⟩,⟨⟨⟨Z290,(R Z3942 u90 90),Z290,Z290⟩,(R Z996 u28 28),(R u120 Z2057 120),(R u121 Z2931 121)⟩,⟨⟨(R Z489 u90 90),(R Z4025 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 Z1251 57),(R u100 Z2258 100),(R u64 Z3221 64)⟩,⟨⟨Z653,Z4145,Z653,Z653⟩,(R Z1524 u32 32),Z2420,Z3512⟩,⟨(R u65 Z843 65),(R u100 Z1751 100),(R u60 Z2649 60),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1758,(R u100 Z2676 100)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3950,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1016,(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨⟨Z494,(R Z4032 u90 90),Z494,Z494⟩,(R u121 Z1277 121),Z2276,Z3255⟩,⟨⟨Z676,Z4152,Z676,Z676⟩,Z1535,Z2434,Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,Z884,(R u100 Z1865 100),(R u120 (R u118 Z2781 118) 120)⟩,⟨⟨(R u71 Z362 71),Z3970,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1054,(R Z2142 u58 58),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z535,Z4056,Z535,Z535⟩,(R Z1365 u28 28),Z2335,Z3323⟩,⟨(R u7 Z707 7),(R u96 Z1580 96),(R Z2486 u128 128),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,Z1905,Z2806⟩,⟨⟨(R u65 Z430 65),Z3990,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u118 Z1120 118),Z2194,(R u57 Z3106 57)⟩,⟨⟨Z579,Z4099,Z579,Z579⟩,Z1428,Z2366,Z3385⟩,⟨Z754,(R u96 Z1633 96),Z2541,Z3701⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3927,(R u100 Z185 100),(R u100 Z185 100)⟩,Z966,(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,(R Z1177 u88 88),(R u60 Z2233 60),Z3158⟩,⟨⟨(R Z625 u5 5),Z4130,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1500,Z2382,Z3445⟩,⟨Z799,(R u101 (R u65 Z1703 65) 101),Z2616,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z869,(R Z1788 u36 36),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z327 71),Z3954,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1020,(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,Z1305,(R u37 Z2294 37),(R Z3260 u128 128)⟩,⟨⟨Z689,Z4160,Z689,Z689⟩,(R u96 Z1542 96),(R u64 Z2447 64),Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,(R u100 Z1869 100),(R u118 Z2788 118)⟩,⟨⟨(R u71 Z369 71),Z3974,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1067,Z2164,(R u57 Z3015 57)⟩,⟨⟨Z543,Z4060,Z543,Z543⟩,Z1373,Z2342,Z3328⟩,⟨(R u7 Z723 7),(R u96 Z1584 96),(R u57 Z2493 57),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z940,(R u101 Z1933 101),(R u120 Z2834 120)⟩,⟨⟨Z443,Z3994,Z443,Z443⟩,(R u7 Z1137 7),Z2217,(R u57 Z3118 57)⟩,⟨⟨Z593,Z4114,Z593,Z593⟩,Z1457,Z2370,Z3401⟩,⟨Z771,(R u96 (R Z1653 u88 88) 96),(R (R Z2562 u54 54) u58 58),Z3712⟩⟩,⟨⟨⟨Z247,Z3935,Z247,Z247⟩,Z973,(R u100 Z2048 100),(R u57 Z2924 57)⟩,⟨⟨Z470,Z4016,Z470,Z470⟩,Z1235,(R u60 Z2242 60),(R (R Z3183 u54 54) u58 58)⟩,⟨⟨Z635,Z4134,Z635,Z635⟩,Z1508,Z2408,Z3458⟩,⟨(R u96 Z803 96),Z1730,Z2641,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,Z876,(R u100 Z1847 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3960,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1025,Z2117,(R u121 Z2944 121)⟩,⟨⟨Z515,Z4043,Z515,Z515⟩,(R Z1313 u58 58),(R u101 Z2310 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z698,Z1564,Z2465,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z911 u90 90),(R u101 Z1890 101),(R u120 (R u118 Z2793 118) 120)⟩,⟨⟨(R u1 Z392 1),Z3980,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1075 u69 69),Z2168,(R u121 Z3039 121)⟩,⟨⟨(R Z569 u28 28),Z4085,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1388,Z2349,Z3337⟩,⟨(R u71 Z739 71),(R u96 Z1589 96),Z2511,Z3633⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,Z948,(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨⟨Z451,Z4000,Z451,Z451⟩,(R u7 Z1148 7),Z2221,(R u121 Z3136 121)⟩,⟨⟨Z597,Z4118,Z597,Z597⟩,Z1473,Z2374,Z3422⟩,⟨Z788,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R Z2567 u54 54) u58 58),Z3718⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3939,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z992 u28 28),(R u120 (R u100 Z2054 100) 120),(R u57 Z2928 57)⟩,⟨⟨Z481,(R Z4021 u90 90),Z481,Z481⟩,(R u57 Z1245 57),Z2253,(R Z3207 u128 128)⟩,⟨⟨(R Z647 u69 69),Z4140,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1518,Z2414,Z3501⟩,⟨(R u1 Z814 1),(R Z1735 u36 36),Z2645,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,Z880,(R u100 Z1854 100),(R u118 (R u101 Z2734 101) 118)⟩,⟨⟨(R u7 Z340 7),Z3964,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),Z2132,(R u121 Z2980 121)⟩,⟨⟨Z525,Z4049,Z525,Z525⟩,Z1358,(R u101 Z2317 101),Z3317⟩,⟨Z702,Z1569,(R Z2482 u128 128),Z3578⟩⟩,⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R Z916 u90 90),(R u101 Z1896 101),(R u118 Z2797 118)⟩,⟨⟨(R u65 Z418 65),Z3985,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1101 u54 54),Z2183,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z573,Z4090,Z573,Z573⟩,Z1392,Z2359,Z3353⟩,⟨(R u71 Z746 71),Z1595,(R u121 Z2525 121),Z3663⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3923,(R u100 Z180 100),(R u100 Z180 100)⟩,Z956,(R u37 (R u7 Z1971 7) 37),Z2858⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,(R u71 Z1171 71),(R u60 Z2226 60),(R u121 Z3143 121)⟩,⟨⟨Z605,Z4122,Z605,Z605⟩,Z1496,Z2378,Z3433⟩,⟨Z795,(R u37 (R u1 Z1677 1) 37),Z2594,Z3733⟩⟩,⟨⟨⟨Z293,Z3943,Z293,Z293⟩,Z999,(R u57 Z2067 57),(R u121 Z2932 121)⟩,⟨⟨(R Z490 u90 90),(R Z4026 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 Z1253 57),(R u100 Z2260 100),Z3231⟩,⟨⟨Z656,Z4146,Z656,Z656⟩,(R u96 Z1528 96),Z2424,Z3515⟩,⟨(R u65 Z845 65),(R u100 Z1752 100),Z2651,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,Z865,Z1763,Z2677⟩,⟨⟨(R u71 Z319 71),Z3951,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1017 u88 88),Z2086,(R u121 Z2937 121)⟩,⟨⟨Z496,(R Z4033 u90 90),Z496,Z496⟩,(R u121 Z1279 121),(R u37 Z2278 37),Z3257⟩,⟨⟨Z678,Z4153,Z678,Z678⟩,Z1536,Z2435,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,Z887,(R u100 Z1866 100),(R u120 (R u118 Z2783 118) 120)⟩,⟨⟨(R u71 Z364 71),Z3971,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1058,(R Z2143 u58 58),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,(R Z1366 u28 28),Z2336,Z3324⟩,⟨(R u7 Z713 7),(R u96 Z1581 96),(R Z2487 u128 128),Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z928,(R u37 Z1910 37),Z2819⟩,⟨⟨(R u65 Z431 65),Z3991,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u118 Z1122 118),Z2195,(R u57 Z3112 57)⟩,⟨⟨Z580,Z4100,Z580,Z580⟩,(R u96 Z1437 96),Z2367,Z3386⟩,⟨Z758,(R u96 Z1635 96),Z2544,Z3707⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3928,(R u100 Z186 100),(R u100 Z186 100)⟩,Z967,(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z461,Z4011,Z461,Z461⟩,Z1183,(R u60 Z2235 60),(R u64 Z3161 64)⟩,⟨⟨Z628,Z4131,Z628,Z628⟩,Z1505,Z2394,Z3446⟩,⟨(R u96 Z800 96),(R u101 (R u65 Z1704 65) 101),Z2618,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,Z871,(R u100 Z1799 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u71 Z328 71),Z3955,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1021 u88 88),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,(R (R Z1310 u28 28) u58 58),Z2299,(R Z3261 u128 128)⟩,⟨⟨Z690,Z4161,Z690,Z690⟩,Z1546,(R u64 Z2454 64),Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,(R u100 Z1870 100),(R u120 (R u118 Z2790 118) 120)⟩,⟨⟨(R Z386 u88 88),Z3975,(R Z386 u88 88),(R Z386 u88 88)⟩,(R Z1072 u69 69),Z2165,(R u121 Z3036 121)⟩,⟨⟨Z546,Z4063,Z546,Z546⟩,Z1375,Z2346,Z3331⟩,⟨(R u7 Z725 7),(R u96 Z1585 96),(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,Z944,(R u118 (R u101 Z1934 101) 118),(R u120 Z2836 120)⟩,⟨⟨Z444,Z3997,Z444,Z444⟩,(R u7 Z1139 7),Z2218,(R u57 Z3123 57)⟩,⟨⟨Z594,Z4115,Z594,Z594⟩,Z1469,Z2371,Z3408⟩,⟨Z776,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R Z2563 u54 54) u58 58),Z3713⟩⟩,⟨⟨⟨Z261,Z3936,Z261,Z261⟩,Z980,(R u120 (R u100 Z2049 100) 120),(R u57 Z2925 57)⟩,⟨⟨Z473,(R Z4017 u90 90),Z473,Z473⟩,(R u57 Z1239 57),(R Z2245 u36 36),(R u118 Z3193 118)⟩,⟨⟨Z637,Z4135,Z637,Z637⟩,Z1509,Z2409,Z3469⟩,⟨(R u96 Z804 96),Z1731,Z2642,Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z877,(R u100 Z1849 100),Z2700⟩,⟨⟨Z334,Z3961,Z334,Z334⟩,Z1027,Z2119,(R u121 Z2945 121)⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),(R u64 Z3267 64)⟩,⟨Z699,Z1565,Z2468,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z912 u90 90),(R u101 Z1891 101),(R u120 (R u118 Z2794 118) 120)⟩,⟨⟨(R u1 Z398 1),(R Z3981 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1076,Z2169,(R u121 Z3040 121)⟩,⟨⟨(R Z570 u28 28),Z4086,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1389,Z2353,Z3339⟩,⟨(R u71 Z740 71),Z1590,(R u121 Z2516 121),Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3920,(R Z163 u36 36),(R Z163 u36 36)⟩,Z950,(R u118 (R u101 Z1939 101) 118),Z2843⟩,⟨⟨Z452,Z4001,Z452,Z452⟩,(R u7 Z1149 7),Z2222,(R u121 Z3137 121)⟩,⟨⟨Z598,Z4119,Z598,Z598⟩,Z1487,Z2375,Z3427⟩,⟨(R u96 Z790 96),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R u118 Z2580 118),Z3722⟩⟩,⟨⟨⟨Z287,Z3940,Z287,Z287⟩,(R Z994 u28 28),(R u100 Z2055 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z484,(R Z4023 u90 90),Z484,Z484⟩,(R u57 Z1248 57),(R u100 Z2254 100),Z3211⟩,⟨⟨(R Z651 u69 69),Z4141,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1519,Z2415,Z3508⟩,⟨(R u1 Z823 1),(R u100 Z1749 100),Z2646,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,Z881,(R u100 Z1857 100),(R u118 (R u101 Z2736 101) 118)⟩,⟨⟨(R u7 Z341 7),Z3966,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1050,(R Z2138 u58 58),Z2999⟩,⟨⟨Z526,Z4052,Z526,Z526⟩,(R Z1362 u28 28),Z2325,Z3319⟩,⟨Z703,Z1571,Z2483,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R u101 Z1898 101),(R u118 Z2798 118)⟩,⟨⟨(R u65 Z421 65),Z3986,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1102 u54 54),Z2185,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z574,Z4091,Z574,Z574⟩,Z1393,Z2361,Z3373⟩,⟨(R u71 Z748 71),Z1597,(R u121 Z2529 121),Z3665⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3924,(R u100 Z182 100),(R u100 Z182 100)⟩,Z958,(R u37 (R u7 Z1973 7) 37),(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨Z456,Z4007,Z456,Z456⟩,(R u71 Z1172 71),Z2227,(R u121 Z3144 121)⟩,⟨⟨Z609,Z4123,Z609,Z609⟩,Z1497,Z2379,Z3437⟩,⟨(R u96 Z796 96),(R u37 (R u1 Z1678 1) 37),Z2598,Z3746⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3944,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1000,(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨⟨(R Z491 u90 90),(R Z4027 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 Z1254 57),Z2262,Z3237⟩,⟨⟨Z659,Z4147,Z659,Z659⟩,(R u96 Z1529 96),Z2427,Z3521⟩,⟨(R u65 Z849 65),(R u100 Z1753 100),(R u60 Z2656 60),Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2395906 ok2395906)
