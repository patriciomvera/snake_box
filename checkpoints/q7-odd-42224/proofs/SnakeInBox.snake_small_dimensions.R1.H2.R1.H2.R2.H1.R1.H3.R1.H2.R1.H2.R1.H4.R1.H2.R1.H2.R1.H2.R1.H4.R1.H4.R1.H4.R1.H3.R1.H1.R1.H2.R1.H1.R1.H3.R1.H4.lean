import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2483656 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (lf 55528894341157) (lf 117111478853765) (lf 108203214782563297027211302)) (node (node (lf 112711552966797) (lf 1105999) (lf 112711552966797) (lf 112711552966797)) (lf 59926403964965) (lf 1941709) (lf 15906480301)) (node (node (lf 117108257235077) (lf 139649520484396) (lf 117108257235077) (lf 117108257235077)) (lf 11363464596172608782356) (lf 9076770979996205891734) (lf 16577781975)) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 1826911) (lf 3293455))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 8486430125394151096454) (lf 62129454227529)) (node (node (lf 927837191354318982) (lf 94568200896536) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 132505178579145) (lf 8855513644349823500462)) (node (node (lf 84022336846697872777953286) (lf 12214337590) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307581975) (lf 5973385289) (lf 17114816731)) (node (node (lf 4228112407) (lf 14362992726) (lf 4228112407) (lf 4228112407)) (lf 12684992669) (lf 140202699579551) (lf 3359011))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (lf 15503646887) (lf 8560262142083443769540) (lf 7315742763)) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14430150867) (lf 974931)) (node (node (lf 13745439023113) (lf 116560715481146) (lf 13745439023113) (lf 13745439023113)) (lf 9076653868811560468630) (lf 123709622395033) (lf 9408965512754617893054)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866527) (lf 1859683) (lf 3522869))) (node (node (node (lf 10268778629) (lf 10200743943) (lf 10268778629) (lf 10268778629)) (lf 1400875) (lf 1925327) (lf 13429734148749316948012)) (node (node (lf 29139004497941) (lf 131951865233436) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 14295916741) (lf 1859795)) (node (node (lf 972865490711134356) (lf 15435874368) (lf 972865490711134356) (lf 972865490711134356)) (lf 94905178124558541550665770) (lf 14967070875) (lf 3416479)) (node (lf 1335331) (lf 811075) (lf 13134568226422340206660) (lf 3408201)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (lf 11611185315) (lf 125908377182341) (lf 8781695141208057757862)) (node (node (lf 385055) (lf 14362001415) (lf 385055) (lf 385055)) (lf 59926403915789) (lf 647239) (lf 69826572574823)) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995749) (lf 53332287348821) (lf 974905)) (node (node (lf 85835946946058649289785356) (lf 13422420040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977629) (lf 69825498701855) (lf 3277079))) (node (node (node (lf 4630814725) (lf 3408231) (lf 4630814725) (lf 4630814725)) (lf 8412526040113556504708) (lf 57729259970569) (lf 128108608659657)) (node (node (lf 5435957257) (lf 10201071640) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 123709085524113) (lf 7584211025)) (node (node (lf 100615582834835) (lf 13893025846) (lf 100615582834835) (lf 100615582834835)) (lf 93696104703966975552176150) (lf 53332287234073) (lf 2056381)) (node (node (lf 12819112095) (lf 15302516836) (lf 12819112095) (lf 12819112095)) (lf 35738356244527) (lf 1843297) (lf 3178789))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 11879637157) (lf 8560262142083443769480) (lf 15906726115)) (node (node (lf 10403094675) (lf 102265050841116) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 14430134419) (lf 1007667)) (node (node (lf 84628054252196339615170568) (lf 126456320278586) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558553) (lf 1008925627905540248) (lf 925793)) (node (node (lf 35736342732817) (lf 139652339056726) (lf 35736342732817) (lf 35736342732817)) (lf 1144019321196232862) (lf 7181492323) (lf 3359035))) (node (node (node (lf 13490069641) (lf 11543085063) (lf 13490069641) (lf 13490069641)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 15906726117)) (node (node (lf 46731190509573) (lf 102266124582956) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 1761367) (lf 2023543)) (node (node (lf 1269787) (lf 647235) (lf 1269787) (lf 1269787)) (lf 94905178124557991190806554) (lf 1843419) (lf 3522821)) (node (lf 11208532131) (lf 1859779) (lf 125909316706469) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 125905692565667) (lf 8412670170696942895236) (lf 1908841)) (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (lf 90673421238057828838834188) (lf 1695943) (lf 140203907735787)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 103366241173652) (lf 6510288983) (lf 8523833403)) (node (node (lf 10478020867438799912972) (lf 123158724870216) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 103916399665309) (lf 140202833862875) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 99135754527527676485877768) (lf 15638257865)) (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 8265082710607389065360) (lf 132507191877809)) (node (node (lf 118209782161559) (lf 125356540198966) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841239) (lf 119311441764553) (lf 140204578693311)) (node (node (lf 14966579355) (lf 17046683727) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 15101321433) (lf 3326247))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 15637815461) (lf 745551) (lf 16040943787)) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 46734814781461) (lf 13651140118577370775602)) (node (node (lf 84122774184073) (lf 1597504) (lf 84122774184073) (lf 84122774184073)) (lf 4362543157) (lf 6376087579) (lf 3162371)) (node (node (lf 88521357631641) (lf 139653010145376) (lf 88521357631641) (lf 88521357631641)) (lf 4362592289) (lf 15772459235) (lf 3375425))) (node (node (node (lf 24740957888517) (lf 12214919222) (lf 24740957888517) (lf 24740957888517)) (lf 129204361715875) (lf 12249124497688531337228) (lf 132507057823949)) (node (node (lf 99516071190675) (lf 109962706092076) (lf 99516071190675) (lf 99516071190675)) (lf 12282388643) (lf 103367511405016791359471638) (lf 974903)) (node (node (lf 10404368998033204142098) (lf 14228676692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029098) (lf 1843413) (lf 3227913)) (node (lf 11476983971) (lf 55530236715013) (lf 1062975421309026468) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (lf 15369347237) (lf 98530627489893313900199942) (lf 7584161895)) (node (node (lf 1433735) (lf 16107233392) (lf 1433735) (lf 1433735)) (lf 130303739076749) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 5973401625) (lf 2056427)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (lf 12685107357) (lf 140202833862815) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 12282290339) (lf 128107132035271) (lf 16175145161)) (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 6107603027) (lf 1085498367919390896)) (node (node (lf 6715326495144419672198) (lf 12482773050) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107989974220161190) (lf 119311441666201) (lf 1148555360443678910)) (node (node (lf 8191210140627843104918) (lf 125358553464916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 123710025113761) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1044931881714614408) (lf 1679555) (lf 1941613)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 12544182333624451366932) (lf 2023603)) (node (node (lf 119307817394325) (lf 14227767360) (lf 119307817394325) (lf 119307817394325)) (lf 34638576115739) (lf 2056411) (lf 3252619)) (node (node (lf 123705863905425) (lf 131956831289446) (lf 123705863905425) (lf 123705863905425)) (lf 96716463925156082222497824) (lf 15772442787) (lf 3547567))) (node (node (node (lf 95117487743109) (lf 1597575) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064430763) (lf 14027432077) (lf 132507057627309)) (node (node (lf 86321931657349) (lf 123156845821996) (lf 86321931657349) (lf 86321931657349)) (lf 6863008549520194945170) (lf 122609976533143) (lf 7986667575)) (node (node (lf 120409073885339) (lf 15033983072) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 1745101) (lf 3162383)) (node (lf 8338730055520019054755) (lf 97926681079912863791333380) (lf 108203214782563847118798918) (lf 3391829))))) (node (node (node (node (node (lf 286727) (lf 3359063) (lf 286727) (lf 286727)) (lf 55528357404677) (lf 125907571875973) (lf 135805189808295)) (node (node (lf 918820095555379332) (lf 1695879) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055082509) (lf 1679501) (lf 8855504637150434525356)) (node (node (lf 117110136316053) (lf 100067638165556) (lf 117110136316053) (lf 117110136316053)) (lf 11363446580124630417428) (lf 9076798002144061472918) (lf 16577781943)) (node (node (lf 18143888236565) (lf 16107724912) (lf 18143888236565) (lf 18143888236565)) (lf 33539064504349) (lf 53332690034775) (lf 3326223))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 132506252353741) (lf 9372022478413690945710)) (node (node (lf 84023517438318590189256710) (lf 12214362166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93694038668630720082395158) (lf 48933972287513) (lf 17114816699)) (node (node (lf 6375596055) (lf 15033172047) (lf 6375596055) (lf 6375596055)) (lf 851282596235411612) (lf 8265145767599913156766) (lf 3391779))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 7969930299079227113608) (lf 7449960547)) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 14698586323) (lf 974899)) (node (node (lf 31337759301641) (lf 117660227125306) (lf 31337759301641) (lf 31337759301641)) (lf 35737953558581) (lf 1008925627905638600) (lf 1040497)) (node (node (lf 18143888220177) (lf 125358687682646) (lf 18143888220177) (lf 18143888220177)) (lf 140200551833775) (lf 6913040483) (lf 3359031))) (node (node (node (lf 13490004101) (lf 10201653272) (lf 13490004101) (lf 13490004101)) (lf 32438747504683) (lf 1794243) (lf 132507057873125)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 117112149942421) (lf 1859763)) (node (node (lf 972861642219094152) (lf 16107044928) (lf 972861642219094152) (lf 972861642219094152)) (lf 94905178124558541550665754) (lf 14698569883) (lf 3449251)) (node (lf 2617548835) (lf 1614019) (lf 13134568226422340206628) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 12148056227) (lf 8412670172896167502018) (lf 9076843046387410583718)) (node (node (lf 647199) (lf 14362402902) (lf 647199) (lf 647199)) (lf 90671650296583557193433100) (lf 778319) (lf 62129856897071)) (node (node (lf 7822230220957885309074) (lf 109963242962996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103915996995733) (lf 48934106603593) (lf 860249)) (node (node (lf 10478020867438799962132) (lf 13893173320) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35738221912093) (lf 69825364451415) (lf 3375385))) (node (node (node (lf 78582687194285503361908741) (lf 3457383) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368103) (lf 99135754527527676485877828) (lf 15638257893)) (node (node (lf 5436219409) (lf 10201096216) (lf 5436219409) (lf 5436219409)) (lf 7449600047) (lf 132505178546321) (lf 132507192107185)) (node (node (lf 118207768879251) (lf 116560447045686) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407757334) (lf 6510288921) (lf 1941693)) (node (node (lf 14966595743) (lf 15436734566) (lf 14966595743) (lf 14966595743)) (lf 35738356244511) (lf 6510338129) (lf 3211559))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 15637733541) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 10403111059) (lf 10469507100) (lf 10403111059) (lf 10403111059)) (lf 16174686383) (lf 14698569875) (lf 811091)) (node (node (lf 84628054252200188107210760) (lf 131953878499386) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 4362543159) (lf 1008925627771322520) (lf 925761)) (node (node (lf 53328528777233) (lf 125359358771296) (lf 53328528777233) (lf 53328528777233)) (lf 1144019320927797406) (lf 6913024035) (lf 3440955))) (node (node (node (lf 13490135177) (lf 11543830572) (lf 13490135177) (lf 13490135177)) (lf 102816082665643) (lf 7315529805) (lf 130307900350637)) (node (node (lf 46732801187861) (lf 11543248940) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 52232641372183) (lf 1040503)) (node (node (lf 32437673631771) (lf 1597519) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559987) (lf 1794261) (lf 3547567)) (node (lf 11476967587) (lf 1613893) (lf 1062977070778040516) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (lf 125906229436579) (lf 8412670172895966150788) (lf 62129454243941)) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (lf 90673421238059478307602444) (lf 1827023) (lf 132507192090799)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 99517749035156) (lf 53332287348761) (lf 8255266875)) (node (node (lf 10537361557) (lf 125357748158536) (lf 10537361557) (lf 10537361557)) (lf 12685107381) (lf 123710025195679) (lf 3522841))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (lf 10846928735012479320070) (lf 99135754527527676485861384) (lf 132506789388489)) (node (node (lf 11879456905) (lf 13892780056) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 8855378520966094717072) (lf 1085498367919587536)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 100617327796375) (lf 119311441764505) (lf 140204310388959)) (node (node (lf 12819095703) (lf 17047347326) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 15101321425) (lf 3309867))) (node (node (node (lf 40133315338245) (lf 3473785) (lf 40133315338245) (lf 40133315338245)) (lf 15637717129) (lf 876623) (lf 15772442795)) (node (node (lf 7748434236364146507923) (lf 10469629980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686353) (lf 48933972254741) (lf 2056439)) (node (node (lf 119307280507029) (lf 13422362688) (lf 119307280507029) (lf 119307280507029)) (lf 3825639449) (lf 12765696389844703002650) (lf 3187075)) (node (node (lf 123705863954585) (lf 126459138850916) (lf 123705863954585) (lf 123705863954585)) (lf 4362575929) (lf 15369789603) (lf 3408193))) (node (node (node (lf 42334217805837) (lf 12483354682) (lf 42334217805837) (lf 42334217805837)) (lf 129205167022243) (lf 14027432133) (lf 132507057823917)) (node (node (lf 117108257235091) (lf 13892943916) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 103367511432038939215052822) (lf 8523800679)) (node (node (lf 87421711769747) (lf 14362001475) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 15101239453) (lf 3293449)) (node (lf 15235080355) (lf 55531042086981) (lf 1062977070777794724) (lf 3244369)))) (node (node (node (node (lf 873787397950718084) (lf 3375461) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056197) (lf 98531217821735768159698950) (lf 62129454243913)) (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 6936768500368374268044) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 34638441930791) (lf 53332287332425) (lf 2056411)) (node (node (lf 4228128799) (lf 14227767375) (lf 4228128799) (lf 4228128799)) (lf 103915996946589) (lf 140202699612375) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (lf 15503515811) (lf 114912455614601) (lf 1080992019110461640)) (node (node (lf 14027202705) (lf 125354526933016) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 5704933395) (lf 1085498367650955440)) (node (node (lf 7895918115861830975622) (lf 13087752250) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107989974220161174) (lf 123709622493385) (lf 1148555360443547838)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 15101272273) (lf 3424565))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 127554490237064) (lf 1794253) (lf 59930565189677)) (node (node (lf 46731190509587) (lf 123155772080156) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 1531270608053633044) (lf 2056419)) (node (node (lf 119307280490633) (lf 14362001472) (lf 119307280490633) (lf 119307280490633)) (lf 34638576050203) (lf 1794203) (lf 3293443)) (node (node (lf 1008894837821505688) (lf 139653412798566) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 565315) (lf 8634112179769926238370) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 13422362631) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064422562) (lf 1679557) (lf 15906676941)) (node (node (lf 99516339658901) (lf 125355869110316) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 9076798002144061571270) (lf 17114783975)) (node (node (lf 102815008776339) (lf 15301640259) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 1745053) (lf 3211535)) (node (lf 1351717) (lf 125907840344261) (lf 108203214782563847118798886) (lf 3424597))))) (node (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 125908377247941) (lf 9076870068535266394310)) (node (node (lf 918828892453707908) (lf 14227767303) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926672416805) (lf 15906480269) (lf 1957999)) (node (node (lf 99516339626117) (lf 102266661453876) (lf 99516339626117) (lf 99516339626117)) (lf 11363464594523139899412) (lf 9076798001593970114710) (lf 16577650871)) (node (node (lf 15944730714125) (lf 17046683715) (lf 15944730714125) (lf 15944730714125)) (lf 33539064438813) (lf 69825498701915) (lf 3522835))) (node (node (node (lf 2483200005) (lf 3539301) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 1646665) (lf 7584161865)) (node (node (lf 1140957193) (lf 100065759117336) (lf 1140957193) (lf 1140957193)) (lf 3154468903) (lf 132505178579089) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 13087719478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 93696104730989123407855654) (lf 5973385241) (lf 16846250171)) (node (node (lf 6375858207) (lf 15034081376) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 9371954918371161129118) (lf 3457315))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 8560226109437932765320) (lf 7449960491)) (node (node (lf 82814444134824463330082835) (lf 98966515908636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605713) (lf 14295916691) (lf 1007715)) (node (node (lf 84628054144109948558278664) (lf 123157785346106) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772813337) (lf 1008925627905638552) (lf 1040481)) (node (node (lf 35736342732825) (lf 126458199326806) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833759) (lf 7181475939) (lf 3408183))) (node (node (node (lf 10268844169) (lf 10469212167) (lf 10268844169) (lf 10268844169)) (lf 32438613270563) (lf 1925315) (lf 16175177963)) (node (node (lf 29138736029701) (lf 98967589650476) (lf 29138736029701) (lf 29138736029701)) (lf 3959840787) (lf 14295802005) (lf 1728691)) (node (node (lf 972865490711134344) (lf 17046683712) (lf 972865490711134344) (lf 972865490711134344)) (lf 94905178124558541550600218) (lf 16846119067) (lf 3490053)) (node (lf 2886000675) (lf 1630403) (lf 13134550210374361710628) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (lf 15369281699) (lf 7822338331541218279556) (lf 9076870068535266164902)) (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (lf 90673421238059478307651620) (lf 909391) (lf 110621361578709332567638062)) (node (node (lf 7822230220957683957892) (lf 12080242740) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 5973401685) (lf 1693418338057388088)) (node (node (lf 10478020867438799962124) (lf 116561655005256) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 33538661785629) (lf 105785658223678075989245982) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3506535) (lf 10000343173) (lf 10000343173)) (lf 56628003266595) (lf 99135164195684672269221896) (lf 132506789404873)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 132506252353681) (lf 132507192074449)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730988573316399126) (lf 5973286937) (lf 16779149500)) (node (node (lf 10671579287) (lf 16107044943) (lf 10671579287) (lf 10671579287)) (lf 35738356211759) (lf 6510338081) (lf 3227943))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 15637815463) (lf 647245) (lf 16040943843)) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (lf 11879686289) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 84628054252200188107194376) (lf 139650460008506) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825655833) (lf 1794139) (lf 794689)) (node (node (lf 53330676293657) (lf 126458870415456) (lf 53330676293657) (lf 53330676293657)) (lf 4362592317) (lf 7181459491) (lf 3522875))) (node (node (node (lf 7379382255801213173892) (lf 12080701492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 7315497029) (lf 15906726061)) (node (node (lf 46732801122309) (lf 11543273516) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 103367511432038939215151174) (lf 974951)) (node (node (lf 32437539397651) (lf 1695939) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559979) (lf 1794205) (lf 3178761)) (node (lf 12013838499) (lf 55530505183301) (lf 1062977070778040484) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (lf 12148121765) (lf 1630279) (lf 7047274597)) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (lf 103915728511147) (lf 1958095) (lf 140203907735783)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 846776247694688404) (lf 5973401673) (lf 8255135803)) (node (node (lf 12684894365) (lf 126457259802696) (lf 12684894365) (lf 12684894365)) (lf 103916399599773) (lf 140202833862871) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 10847144907794593103878) (lf 114912455614661) (lf 16175145189)) (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 1728595) (lf 1085498367919587504)) (node (node (lf 118209782145171) (lf 131953610063926) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 123709622509769) (lf 140203773386943)) (node (node (lf 14966579351) (lf 117661971955796) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 15101321377) (lf 3522861))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (lf 96768164659336) (lf 12175328519692063703106) (lf 16846250155)) (node (node (lf 1220629) (lf 13892812828) (lf 1220629) (lf 1220629)) (lf 1080961229026328720) (lf 1531272257522516036) (lf 2023651)) (node (node (lf 119307280507017) (lf 647232) (lf 119307280507017) (lf 119307280507017)) (lf 4362543129) (lf 1827035) (lf 3195139)) (node (node (lf 88521223381137) (lf 131956697071716) (lf 88521223381137) (lf 88521223381137)) (lf 4362543153) (lf 15772475619) (lf 3440961))) (node (node (node (lf 9887797121270329483268) (lf 524295) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 837765199746654370) (lf 1712333) (lf 16175177933)) (node (node (lf 99516339626131) (lf 116559775957036) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 122610110881943) (lf 7986798679)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 9224218816401005428890) (lf 1843405) (lf 3326217)) (node (lf 12013887651) (lf 55531042021381) (lf 1892455) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (lf 15369412773) (lf 127008023060679) (lf 7047274569)) (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 101553901350691461298487312) (lf 140203773485231)) (node (node (lf 47832446984211) (lf 139650057355316) (lf 47832446984211) (lf 47832446984211)) (lf 34638441930775) (lf 6510288981) (lf 2056379)) (node (node (lf 2080595991) (lf 14228774996) (lf 2080595991) (lf 2080595991)) (lf 12685058221) (lf 122610245099679) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 12282355879) (lf 128107668906183) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 6107619411) (lf 1085497268139327664)) (node (node (lf 7896026205551422750854) (lf 109963645616186) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1107986125593821334) (lf 123709622493337) (lf 1148555359906676926)) (node (node (lf 18144022470681) (lf 131955623329876) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866551) (lf 15101206689) (lf 3473717))) (node (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (lf 127555161342088) (lf 1925325) (lf 62129722662957)) (node (node (lf 46732801122323) (lf 125354795368476) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 1531272257522401300) (lf 2056403)) (node (node (lf 720660063086346376) (lf 15033172032) (lf 720660063086346376) (lf 720660063086346376)) (lf 67624193450011) (lf 14967070931) (lf 3326211)) (node (node (lf 1008894837821505680) (lf 139654083887216) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 581699) (lf 1876069) (lf 3342663))) (node (node (node (lf 112711552868493) (lf 13422878792) (lf 112711552868493) (lf 112711552868493)) (lf 1417261) (lf 15906480325) (lf 15906676909)) (node (node (lf 117108525703317) (lf 126455380754476) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579237) (lf 8191327264458147414166) (lf 17114783959)) (node (node (lf 981871590655615122) (lf 15302418532) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026797) (lf 1679517) (lf 3244303)) (node (lf 55528357404707) (lf 112713432342661) (lf 108203214755541699262988326) (lf 3473749))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773348923200854310916) (lf 125907840311429) (lf 9076870068535266394278)) (node (node (lf 647185) (lf 14228185172) (lf 647185) (lf 647185)) (lf 59927477723173) (lf 663631) (lf 62129856929895)) (node (node (lf 117110136283269) (lf 12080119860) (lf 117110136283269) (lf 117110136283269)) (lf 11363464596172608667668) (lf 1777753) (lf 974953)) (node (node (lf 33537051025429) (lf 17047249022) (lf 33537051025429) (lf 33537051025429)) (lf 35738221977645) (lf 53332690034719) (lf 3211543))) (node (node (node (lf 4630683653) (lf 3359079) (lf 4630683653) (lf 4630683653)) (lf 125906229436549) (lf 57729259986953) (lf 132506789404901)) (node (node (lf 3288473609) (lf 102264782405656) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 132506252353737) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 93696104730989123407855638) (lf 6510288969) (lf 16846119099)) (node (node (lf 10805829783) (lf 15301640271) (lf 10805829783) (lf 10805829783)) (lf 35738356244535) (lf 9371950412022486253726) (lf 3506467))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 14698602707) (lf 1007699)) (node (node (lf 84628054252200188107210772) (lf 125356808634426) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825655861) (lf 977398781112287384) (lf 1040449)) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (lf 860289795624386718) (lf 6778806307) (lf 3506487))) (node (node (node (lf 110511187435657) (lf 10470088732) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 1925339) (lf 132507057873069)) (node (node (lf 46732801155093) (lf 100067101294636) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 972894631594852500) (lf 1126035161941164210)) (node (node (lf 972865490711117960) (lf 13423370312) (lf 972865490711117960) (lf 972865490711117960)) (lf 94905178115550791936065562) (lf 15101288661) (lf 3514795)) (node (lf 87650737709102135901454371) (lf 1728707) (lf 13134568226422339960868) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (lf 99517413499043) (lf 8412634141899923931268) (lf 9076870067985174806694)) (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307651596) (lf 1712335) (lf 132507192090855)) (node (node (lf 7822230220957885309060) (lf 13893009460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103366241173668) (lf 48934106603545) (lf 2056315)) (node (node (lf 10478020865789331144716) (lf 117661166649416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 103916399665325) (lf 123710025195735) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3539303) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 99135754527523827993837576) (lf 16175145191)) (node (node (lf 14026940557) (lf 109961363914776) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 8855446076609906966728) (lf 132507192074417)) (node (node (lf 118208171548823) (lf 123157516910646) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841255) (lf 123709622509781) (lf 2089087)) (node (node (lf 12819095707) (lf 16107823216) (lf 12819095707) (lf 12819095707)) (lf 35738356211743) (lf 12986944728738332016672) (lf 3309863))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 11879620745) (lf 876621) (lf 16846282987)) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (lf 16174686381) (lf 1744981) (lf 679987)) (node (node (lf 88520954929301) (lf 548928) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542169) (lf 8255168603) (lf 7584096321)) (node (node (lf 87046201075363972919787536) (lf 131956428636256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 4362592313) (lf 15504023779) (lf 3350935))) (node (node (node (lf 24740957921293) (lf 12214255623) (lf 24740957921293) (lf 24740957921293)) (lf 129205167038635) (lf 5167947789) (lf 16175177957)) (node (node (lf 86321931657363) (lf 13087637548) (lf 86321931657363) (lf 86321931657363)) (lf 12550856883) (lf 103367511432038939215151126) (lf 974935)) (node (node (lf 50031738724379) (lf 14227767363) (lf 50031738724379) (lf 50031738724379)) (lf 138001528627387) (lf 15101239501) (lf 3211529)) (node (lf 15235063971) (lf 55531042054213) (lf 1044961022799544484) (lf 3440973)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 11611185285) (lf 56630687899719) (lf 57731273498697)) (node (node (lf 1302663) (lf 16107044871) (lf 1302663) (lf 1302663)) (lf 130304812884133) (lf 1712209) (lf 132507192058031)) (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (lf 103366241058964) (lf 48934106505241) (lf 2089211)) (node (node (lf 10537312397) (lf 131954818023496) (lf 10537312397) (lf 10537312397)) (lf 12685107373) (lf 123710025162911) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 11745419427) (lf 119311039013063) (lf 15638241481)) (node (node (lf 11879587985) (lf 117657945423896) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 123709622509721) (lf 1148555360443678942)) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 123710025179345) (lf 3375413))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (lf 127555161342116) (lf 1695949) (lf 9224444023324234498218)) (node (node (lf 15944596496403) (lf 116558702215196) (lf 15944596496403) (lf 15944596496403)) (lf 1466419) (lf 1531272257522515988) (lf 2023635)) (node (node (lf 88520954912905) (lf 1695808) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 1794259) (lf 3227907)) (node (node (lf 123705863938201) (lf 139653278580836) (lf 123705863938201) (lf 123705863938201)) (lf 4362543137) (lf 15504007331) (lf 3522881))) (node (node (node (lf 86321394720901) (lf 1105984) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 15906513101) (lf 16175177901)) (node (node (lf 117110136283283) (lf 117659287601196) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 122609976631495) (lf 7986798647)) (node (node (lf 102814874558611) (lf 15033172035) (lf 102814874558611) (lf 102814874558611)) (lf 9224227823600260169882) (lf 1843357) (lf 3244301)) (node (lf 15235113123) (lf 97926090784102505085681668) (lf 57731273252903) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (lf 15369281669) (lf 7896134315035445444742) (lf 7584161893)) (node (node (lf 1695919) (lf 85772107743256) (lf 1695919) (lf 1695919)) (lf 8707709976289488437388) (lf 123709085556937) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 102266795671606) (lf 47832447049751) (lf 47832447049751)) (lf 31339772698647) (lf 53332287332377) (lf 17114816747)) (node (node (lf 6375596059) (lf 14362001487) (lf 6375596059) (lf 6375596059)) (lf 12685058205) (lf 140202699612319) (lf 3277089))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503581351) (lf 114912455598217) (lf 7449976939)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 5839151123) (lf 974947)) (node (node (lf 1253401) (lf 13893058618) (lf 1253401) (lf 1253401)) (lf 1107989974220062870) (lf 119311307448473) (lf 1148553160883421374)) (node (node (lf 35736342749213) (lf 139652204838996) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866543) (lf 1013431976446263456) (lf 3506485))) (node (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (lf 127555161325704) (lf 1794255) (lf 59930162339885)) (node (node (lf 15944596496389) (lf 126454307012636) (lf 15944596496389) (lf 15944596496389)) (lf 3557187603) (lf 119311307530437) (lf 2056371)) (node (node (lf 7969714099905612644488) (lf 15301640256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94902964506261946789871642) (lf 16846151899) (lf 3350935)) (node (lf 1008894837687255184) (lf 680003) (lf 59930162274341) (lf 3375433))) (node (node (node (lf 95118293049477) (lf 647175) (lf 95118293049477) (lf 95118293049477)) (lf 59926672416811) (lf 13758931085) (lf 130307497500845)) (node (node (lf 99516071190661) (lf 131952938975276) (lf 99516071190661) (lf 99516071190661)) (lf 11363464596172608782372) (lf 9076798002144061571222) (lf 17114783927)) (node (node (lf 981886983952629915) (lf 15436636262) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026781) (lf 1008926177527169180) (lf 3260687)) (node (lf 55528894275619) (lf 125908377215173) (lf 108203214782563847118569510) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p2483656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a43054b318dce0ddc26181ad02f92cbe396847b15892cb64ff82fe9657039c183480390be200a594c0c90ab605f2593c21f04b52c860d580b7014127b610f84090bdd1f9e43388cf11aa1f9c3088b0911b62c84468862511c2187446f862311ba173c59384a3161e1a5437d89ed0c0a1cdc2ca841e964f1f9c59088d10c3a237c31188dd0b9e18944708b0911b6184446a88cf10ce232c3a388e30d2a1bec35986050ce2107c4f68b258b2a1cda591c12f09fd2c8658187e71612236c30888d5119e129c465874711c6280458fc691163b19943594b1b8596028258cc663162f17442f54b158202139a585c6950482181a582c3eb14dd1f9e3f38b0a954b1c5c55247e7960a1bbc46c86ed11be1bac47186e90fce16544708b138d2a2c4638b8736960b2c14587c8e30e8e232a586c6390d792c163868b0511b2144446d850d0ae2235a582cb051617236c584c74d11952c1e25580a0960b1bf42ca8b0116071f9c4704b0191aa233c38b87370d2228023f3c74b11951d4e3a987e708a92bfe098841d0a012bf616d837b05fd2bee2e185e295f30c9c192811d046208bc3bb464390b61d520efc4230c62107a0edc1db0126077a31fc63f0c86178257bc4b709dd2bd621780a908552bce18086cf09b12bc6388836095df1794576ca0d05fd2bae34c82cb0d751fee42887fa95430d2c5504ae9896a13fa3cdc79b014205d41dd83728f3709ac3cd4ae787fe17aa572c0c906212b8e382833a95c3107428247e98fd211523cdc3b906e11d9e3b3879a95bf0efc1e080a095bb257c337896295b71d0c4b14ad98b2a1bf439d4ad7876a259256ac26d06e92b4e3a689a4952f0bbc0ba83bb152d2b463a6892e959f1d344a24acd8e8e238a565c2c701412b261de833a958f03d41884ac58e321c6c2344ac3870e0dec4744ac18e96238255fc25d03d2097a55ec23d01412aee51684d895730b2c12e4ab7859e086412f4ab5841a096a559c5cf0bd52ac633e85ec841f083c553479790ba1e5a557c66f0bd92ab616786770d792aae37f83c506752aa6120825a954f0e741874aa58d2a1ce2551c74b132d2a861d383d8953f10743808500953b214c5058a8495371d343a589ce95331d3448a4a19943217f23ccc7fb10a21e6254bc33b0da60dca54ac96115272a144af4a9187fe17ba547c23905e20cf2546c74912b92a2e3a28964951328cc1814a8785b20d1c1814a858b8618542f24a8380362a061f183e5088d29fe50685e49043208441f87fc867f1b6419f4a7d856229ee0d480a08f3b1dac3ce49f993f2207253cc85d1039298e28e8a6314d129de12f825d03d208a253ac20b061d29ce33b872c94e3112422384730825294e37085d314a6139a537c50d14db12dc26c4a6b8dfa13fa534c51d09b9299e07b8a5094cb0bb4078831094c7295c3864a6191d60b3c4b14a5f909a1c3252ec67d0e59296e29f80f302c5296626c8a579406213252ac74b123525c64b8801a94a703cc00d4a51898a034a4f5c96710fa27aa40fc851103d24ee49d8873003529065208992949f040c29f8162949b18dc10e825a9497051c3e1c7c310be1e2a3bdc08f08aa1dec42d87e894930ce419e81b30275291e38b872c902f206440b4a4589821402521c2ed01ee0c42520c635132d28fe38e86e6909f21444274a3d8b9e18ac3034a3b904e212a51cc4c109fd28de26186e6946b0c04519c76b0f8128c626084fa8f731ee4517c85d0f1928b63ff87be94572634286898e94530764050484190821b42513c50d144b12dc26b4a23811e016c3bc88590ed91e0e03d829e8ebf023c3af87829443080417f4a1f87d61362111c673044617b23ffc7670ffd287610e83129437285c4254a199036209e42f8826942f217c3e14a15843a284e31a82d304be02d435e4a1183de176a507c84f10a21f523bbc007011e1d5442d877a8eb30b6c16c893d077a249a03ac191031601d40b687770eaf001c3ac8756941b1ef4505c83f1041281e1bc872c93df0b6418047d78ed61f5a4c5c967131627bc3488a01140d28261de83a2940f2644502c74d12a5280e42e87f8940315a42ba846893df262c4b387370daa1bec4ca89ef0c2218544c9866f0bda17ac35a86b3043e11cc169840d0ae212c24f7c95313de1d344c849f3812602541e349ef9316259c4f786650cea27ca4f8c00708aa1d5c42487ea93df1cdc37f892712a60d2c4f886fd131e1cf437486d91316259c39685770ae215a42ba898d08d2143425b89ef0e1a0adc1b6884d074609d43b081eb0ff21eee26b80d506251d8e3b187ba93f712b416986ba8ebb001c3af875c93e319dc4f849f990ba21324f8c73d13e20b2415b86b913de254c4c589670e9a264425189f38ad211a24f8c73713ee1bfc49389f10e7a1bf437489f312a627e44fd89ff909a27f642e87b893f71d344c8872d07420de41ce857111a2242c4c680eb060127e64c7870d13ce14342b8898c93ef18444fac2cf0d6927ce43e898b05c20b6449e890b07820e3c05082d10d7202bc10a829e93e30d2c4a949ef8d22195c36a873693db1c7c390846893d7082c10d801a93d318bc120825c88cb119400d468b84621a2c2fd49e793ce1444293898e93cf270428a899093cb144429588b693c726d428889b693c327844e9861913a9278630f861513b1277e438834b10ed) (q (ReplayFast.packedGroup 6 0xf8c00d43e987d2006a3d8c7cf0f611dd63e78774811f204404740079022001a3b9c8110ee51eb642487ac8fcb216c3f4475590b61d523b4c8590ed11f6642c8832818b1f64062402b8fb200aa3dac7d90f691e8642887a08f0b21743c2477990ba1de23adc8190eb51f8e40c88088f4f20643f2477d907e1df23d2c83f10551e8e41f87e28aa7217c2a9478190be1e02368c8470da11e8642286d08f0b210c3684553901a154a238c7ef08e1079e3d381e68f031e840f3477d8f4a079a3bcc7a303cd03163c280c4811f1e0404747698ef2023a3b2c77d011d00ae3b4802a8eb71d9401540078eb6001a57cc6f515f12e565e88be296f3010c5ca4b39801e2ce23cdc2ef0f3517261f085c8965f14345bc4a8187c62cba529c3e914a529c65408a70944701045114bcb8a1e30ba5cdc525173528061f48a008d171bdc3454bb78c722eda5dfc6fb17952bee30a8afa83bf0f940ef4ab78c6a2ada526c06b149908ce02282328243010c0904235808a08d2346c48d0d190fe61ed83f88b1b122c2c643f787b60fda02dc04100b5016602080588837011c20d4419808e106224ec4870939049602181248247010c0914b29877a30b2590c4931641083e175820e881b0f8c206406d809201b2259c48f096512c624784b0895f123c257413b809604ea09ec04b027904e602581388d4312543504247809a091a4f1cbfb13c5169624985a4899b0f9c266440b87c6102a207c3e3081d10461f1841094230fa450845db87d2176a2d3c4930b4d168e24985a288470f94211441f87ca107a351c4950d4510861f2842085730ae45df419383262ca2344c6891867170c2fd4c318e0210743024c2f896e046c277477f8efe023a321c0070c861e1a616c6ff0e461d020dcc0c703711d563aa80069857017c12a4c2990a6282c2f347cd8fb21f323e4c85f0f9129f605b8a7c95970b345654c278ba607e2612c6db0c0d1ea636685e28ea304d419d4207800e081c3a888590f51210642f884085930b4416480a0984709b41b84c218e4a0dc260fc06102c91cfe032873f02ce120c0198084983b143429288b698371c1409b833a8ff31f0438645598ab2155439d47c190ae21343ec885d0f821fe45c7cb8f06013066025804d113a1bfc1a04c178c9e1cec11e86df0671305609884fc982721cc05082ef0096013419b4873927e21ca608c6e10dba195a137c2ef0e4a09bc1b84c0f8d221ce2606c47509021ae2605c06102b9302633985f2980f188c3864c05909a2d42601c4d109a9300634a86b497ff148428e899097fb19cc10c85f28a071a6c39c44fd89fa1b5c28148398e021074281477f90721dfa5b9c6eb16e52fee28e850d13812fe62ac855b06e52fb637786f1125919e633c86b897c72f8c5f6441387c6104a5fbc62d0d2a1aea5fac0eb1751199e34886670d71134636584d10bc92fce09584fe97e303540b04abd86760ce40968abc97df04a40ae4bed8d761af4240864708d1043601c810c97d713c45f4c11102b9155e2ab855509f52d6e3758b5a97cf11ec23a844097cb01ac0b34be387c60f94220464f8dfe1cf439d84950dbe193c19c82410d412f8619a825497bf0f0c1e280a097bb12a42df4bdb826205925ecc80310951cfe03280bc8e7b1cfc369873c97af18d45eac66317a717442f64bd1892a123c35d4bc9917a2f244574bcf8d82135a5e6c4b709e12f2e11f869f0c0d2c9e0318b26979309045994bc796a226425e2c6c30d822ea25e1c11109fd21ce43980a097831c143734bbf8ca209da5dec21f0bd92eee104826d05352ee613681f8976f0b4c034825c976b21643a8800697670d1c4904bb1848201ac12e4baf822213c23b8c8490ee1295e52b84d4975b1bec34a860497571bec2eb86e697530c043f6ca2d09ad11563f68454974f13042734a2f945e135a5d2c14d0f720c025d1c2db06f60c025d0c2d906512e7e070838306012e7624d843094f70cf419d82bb14f52e6e1a980e702992e6625b850b07de136441085e08b9317242e589f0972f1b1c26b4b95822e044c3bb4b9384560cf25b6c3ef16d92e461818b8f8d9e135a5c6c11b0df20c9a5c5c4170bf92e2611c8a48970f17e434286b88f1f21443c7479390ae05343b5c76b0f252e161a7896497071ee40a64b818b8617e2506ca0d06092cb6596870c96ff2b144e84b3f8d022cfa5beca1b0e192dee425870c966b0ab413c4ac58e9a2592394c71712ca261c4d98ac516f6277433a8729166a2d225bdc71716852de637784b70e1a295c26b481d8c4e17b23b0c81d0ec2213438686bf0d82179441084d896ef035426e4b7583f60c4a5b9c6f1126d2dc636584d48fd71fac22a4b6793b618bc5a3481d8ff220745b34a2f945e1fe25b7c4b709a92db62e185e096d704c4280462187de18842f34b6981d62d925b3c5e50d9613625b2c51b16c12d8e1f78a6c96c30fbc26e4b5f87d613725aec11106752d6e37689da96b318ac2f64b57826a0cf25aac0e709b12d4e53f8afc96a31bb42908b4f8c3a1c325a6c13106752d2e10089d696931d344e84b478e9627725a2c9dd16871d2c4b24b4184720ce259fc081053d2cf615a81f104f51e4640c8790940317445004b3b880617ba59cc9ed043e096c2f685ef08fa00c42064a2983a628a259bc13106792cd6396871914012cce2e78701083a) (ReplayFast.packedGroup 6 0x2c6a579caf3127a188c1c483510e9a25146008cd910ae28cc18380eb0ae2250266cccd90e96252a600c93d0a4233a2579c93d18022bcc674c94119cf1d342b8894495e70e241a88b5101d60fbc2908857109a28cc5018af2980308044748c011291339612087030671338e19e86e514d530063a58747129625343178677059e30025d6c62f17592a9637d8aa4986b24fc4a687290d2a1bec58f87370d66164461a4ce185fe1b342f24cd98e1a1bb4377894919b2250a66fc1ff0ead33761008b2c99b7189c5594a6f87de29ba66cc7010e8e1d344a68729128a1a545924cd78d1e17546184cd58d1e17543034cd1927e15b46684b0797ee333c5834cd38cca1cb2668c57d0b11333e34a86fb199b1cdc0db873899972bec664c9f90e19331e0348444998b212c5a8402d862600b40364cc3942e209c19485fd022210542804cc18b2a13ec27e86dd099204e40d9873a997f1b3c2784cbd90062f3261dc5e1187610aa65dca0309a932e60da813c996f1e943fe4cb582220cf2112c581044932ce3d482fe996300b401c825a853700c401e825a80ff085c03f829f0536192c13d412181820482344c6130d11292e5258866995f11ec2094aa7842a2a9a5c9c2d7172532b625b84ec995701442184ca981f60c42653c6cb0bf132962ea86e699470404273803102c510062008b149943209c2fc410f8d7a1acc15986a28217042c005810e993f12dc26b84ed1406201264ec0e7119d326e2f08c999042135264bc201060d32565168b2a97c713bc5f1814699230bac5c44c8f838e051a540c66f0e5a2a0436d85ea98ff11ec2f94b558436082c49d422598fe1cda108c211044a1192557c5cf0c150c0e31a8aae856b0aec15e873881cb0ad4648402181ca00840a6878d13fa280c181802916a9008e1028302804300840118c8e98470bd46114c9385ee05dc1b94c7d971a31f442c4c9183e209da58dc2d316352e661f785c30a461bd420b8b9914da1fdc3fe88270f4617e4353842a991f2aec1814c8d834e04e2645c4a708950336066813c99130b9c19e4c87897a12fc4f84c8585e20bcc1f14777823204543bb467985a2129433c4c8387fe320c2f74a318b2a28c2607c725077a1bfc6074c838dc2139a640c69d0e7131fe34285f896e32dc42f04c7d8fc61f1a54fc13509922a7a536c50f14d931ee173831298f3143c51243b387660ec43b24c7789960bb43734c75932210744e04c7389761362631c2e1022e318a638c6cb0bf931be348871f0e6d171e3f585c70ead31b638185d70486181a635c4b909a931a644d89850ef531361768844943f0f7c1ed84d480830104626877a92f7035450f4891934e25ec448877a98cf1bfc39d4ae18e022b82343c6870bf13196319840c98c70ecc193485d933a2172630c7190e3625d24d4cc5b1351317e4ba867512c5317633b8681158d316e337867b158f26bc00c800f002e006a4d4c9d5135219d400c800f158d31663778af698af238433788dc98ab1bc44814c5381ea04144234c51873e232a627c2e7062121f61ce839f11851d4e1f383e90dcd0fe622a87530eba1f6c171887d07f131361ef83db09b1312e0738ba29893088418b4c478c221af2622c4b909ad310e1fd86290bd531062e085e290bb003c42e498382da0d9a4bac9571305052600789748083010c0208148987f1e943de4c3d885e179461dca790fc130e63fe8a0b0bc930de41285e4986b19d42c44987921e261a617c339067a06cc063813a985b07340e288da982724a400c800f002e21125f1c8030f152f4606786e697970b9c18747ed87de179228fc4b70a3e1fb24bcc5c30bf9162600789788b0b16142c4877a8f0309942e5878096a723cc47f867512fb003c4be4ac7802e20424f2c4bb09ad261e00c8017001e20fa4c1c019002e003c421497f81ce0c02310c65d0c411ece1768ac684d3001c3d9826892fb005c00c880892f3006400b893a92eb006400b881890bb006442e497184c61dda4b5c96b11860df4464496d8bde17b423e840c92d70dfc1c588e88c0b1bec34d860492cf25dc4d1888d0eed1e0e1ca878292a31a6c2ea8656924b0b341638c12921309b4610801891df27944e085191171233e16c8867060227f43e248ad915a22e42968990915b14ac29388ae91271744373446385ee0bd4231488785de0ef439183709107017c05e48818b8a210243ec5c7108121e617b84c5024e05ee0bd80d290d70bd41ba486785b20c9a42fc2d90649182630486d50c19217600b885090b70d445a9479b872a1e6a42cc6f91795006e44c801a9093223c424484790c6211a422c8711089210e43b8842907f21b441f4851910e25c2419c88b106520ae44a882a9033219c40c481191262042406c89d1019202643588088fdf21f43f741df8922077a234c88308d11f3e44087ce87cb013c1f244238922108a20fc491083d108624884208fd3220c3f4441b8912106a20cc4890831106e1ee841a88330f7420c446990f211a200cc01908d1003e0078468802f005c234401b9306006a424c9790035211e456801a908b249400d484392a2006a41fc909003520ce4ba801a905725fc00d4819919e006a408c97d003520364c3801a901323bc00d47ef92ce006a3f4c96d00351f3e4b5801a88c7118c00d43e587ca006a1f3c3e70035116622c801a87c7))) (q (ReplayFast.packedGroup 6 0x1c5c67f486b8dfe33fa0c9c65915aa1c744d2890f05d20dd40c9820b10d526964ab85c3040218542f1882514660e1c39289a512512b5632c83790726255c4878201134a24a43928acb9ade1ef24d2c493092a2ca4484486b92ae1c742e1861510d6243c17483750326086c57287e8832702740c9831490d708041c385e3104a28cc39289290e8e221c4d943f9935e117c04f846108ae125462d89a904f209dc072871d03ea07ac1fc89ab12ae2b2c30a874710d61d344d989a5164a26842b88577133a052459780d501d60c544874acb892612541b6873d12131d1c4d9486b86a234e448743f98c5e0fe23dcc57d0ada0062379c6f304022bb2392c2d906860bfa321cd3307720282195c1a1028d0c8e19586c306450a663dc814680f70e54136807b05ea0a640ba871d06e9118e5da876c8243141c0b3408181da0374321812080f7004c0068463072a020403d8908879708ec5dc429980262b2c5dd407b84da004c0068463072a0bd4040807b00322b7c2ec886b0e4a06bc3cd83cb19da0afc14c86568e4f12043964463872a05e4393846315a9279607384d681b303644f24d71896a135a23bc6bb08ee1ad26b7ca0b15f535b633186910d712a2654488569ad71a4439e4c4d85d6313241dc08f107535a636d873a9723280c5c84c658be217b423d8c6490d71c944354c218c9630826b3c66518252fce2648bf28f131dfc3c481249acb34cc19c81f9056e0f223e1c7c3064d2ee617a85d704122ee26b0c39506e5350607584b70a122ea264ec6e10bd50d161a28c9c990f004c6434aff8e0a2bfa5cfc353173d312e1a78c4a89230134027860887f3124424a860887b70f6c1fc46a98c361aa2600c62f180134d637a8d60994f0f6c69a4a4b868a292a3bbc0430eed1616245858499231bd465343f787b60fda03fc00d00fd321e00a8c9098d30f7c6434b998c362e6259cc9b118d1242617a890894f7347453d4b27964e2ce257fc53915fd235631588d49713004c5c44cdd868e33725cfc2db173d1e06171878098570b346154d378db235025b6c61716d9018e31b80629a2718dc6894d1b8dfe346a592c6fd16492dae3828b6a903b173c40e4c438b9e310a62cc50d18b12d4e62d8b5296af1c145ab4cdb8e0a34da66bc62d19ad31763378cda98a703ec6294c5b8cda31724bec66918b5254638f89508c0b1754302493f91e625f22c4c93f0b1121e6079887883bf013c0ef4423809e108a210c04f0841358e36986d5056e0afc32b4d519366003c6a84cb796be17aa343c4b909761d743ee845508321a1a26cc5c3096e105c28583ef0bfa32dc26c4d618a16105c25b85c30c2e0fbc2f2881b1046200c3d387ff09e210bc26c811100a203540b1496d8daa25b26afc25f055e091a6aec0ff04360c4a6adc1a70279356632d868c9aaf1b6418945138236144c6474d558126019409e81649aa70fc410285e49aa326cc00c80171019329e4018827194e13c26a7c6d50bd935361208703155d352e07383ef09b130ae10b8c2a887b141421e84fe964f18dc5934d498c6e17aa6a3c3ff162f18dc58b4aaf8c562aba6a2c7191a8719a43964d418dca0ccc2824a499a3a292220fc04f083d01b6678806d04b50ee6177823d07720ce269fc6e509f51bce100865d0de534f60718b649a77175c11d86069a730e4c53a49798c2e25e25c4c015171100b6678802c9a6f132409a85048fdb185c2e187ec9717185c2e18b8a8937126c2194d3587da0fc44f8402d805a096a699c33d03660ce2698c03b081933f635e8cfd0d7534be39183bd0e7134b617085c30dee08bc13281fd0bfa1de44144d2b89e21f8c3684d0d88ba3432694c4cd0dcd349e3f18822941b19741008a0d0de5349639c8737036e168a354c3ef0b862db440d8c3b104e1aa42fc4d23898a348437283129a43082c10d83e69a3f139c23d840e9a3b012c026833c9a3708f41e1833896eb03545ba4d1984ae00bc12e4b8985e22e2268bc2cd00be345610b825e96830bc45a04c7198e213c2031c0630806111209dc2410679032e065813a9a27018c688c21f04bd343e105821b101929d61758a749a1b119c2bf4d0b8e3a0ba41c983729a1311f42094d0787ea288a682c965069224da681c4ab0d791bce2e186130bc51a263798688970b2e1448e4d0188de1dea1cdc39b062d33fe24a84930e6d33f632386a299f701ac12f41ad80d2097a09dc1ad027533e62c88cf78e421cea3d4c7a9060933d6018841299e70bc41f24cf184ae02cc12d4cef81d6038445a4b5785e62d5a46ac5cf043e08341f2860a829323540a4433f86f22ea219bc33f066d18363808631083a1832676c2b7057607e2675c38506c504e6234801700320f9c1f288330b2a1bf428284fb0a6e04e217cc01905f1339e00b800f0211337616c86f116590be600b800f08d20be43a94cd981d62cba61ac4d90d9617824fcc6c30d9a27e43864af395e624e22e3c6f1068e0b641c68cdc8b8b17142e34a458252296a3edc1310e0a14cc52243f7976a1f6c1fb49f993f2178a579c38915e6339c4a080eb186a25243a689450e96252c253861506a218e455688e904020c1c3de89fd141621345428cd907d6141c2928c8b00d6229a61acaf30c621d344a2874b0e8e252c2538c3499d304b40b241a782ce069c0b14c01848209740b38163034e) (q (ReplayFast.packedGroup 6 0x210c4b180090c5e2a326e2c95b1b031d344e046c391721d3445443cb84822d0c37886eb079626dc4c88849139600241f78a290d8630ac10088f8994704c429987db19460f926bbc6e3048236046bb4dc3807617ba6dcc00f003236e25a1c6eb0dde272406588c116e61ba45a189dd02622274120862f151a370a557c241151a2aba5a1c6eb1685370e5ab833d05e22032557caaf19e60cf25fbc4ab17ed37060968aaa8a071c7c2814dbf84820cda4fac62f13e936f6390859b0e6d36ee05d84b0956308645584db9802e211a6dbc16102ce04bc03280a09b6b07540504811801e005c00c88109b670e5c3964139801e04e2398c6df0dba0cec39884fe9b6329f44f44daf8d3e077a6d6c9a517b936ae3598da981761ad2121c2430c15369e0508a291835369668e8a2914012ad611c8ab49b47087c03b803e9b43224c69c4d9f874a1a146cec5810e792bbe45b86f511791b0e35f86c315dd017602e81669b37347451483390676091409680a09b33019c0504cb18d820fbc28d84d4951b01841208337067a2a346588a7b02b936063158b26978b018460f816314f600e412a499d80621032065c35301950cfe3a589d881972f14376833f019615c44ce89ba984b1a543178c2483bf183c0ef860698db18bc34a8608984b30945924bc581960cfc3748bc50e2e31b46c085950e6e1a544ce8d9792b2364e3a589bc9b031bbc4ad8d811b231d2c4e34d8f938e36263a5895a99271a6c2ea860e98db15c419f4bc58dd6032c19f8571137e267607385251789032e065833f0de224841c48577118d032e19f86eb027e267438b80cb15b20ef42bb8bb59b1e2dfe1c4837b119126762d4896507122c6a248c74912690cfe37886ef0dda12445bf86eb0dd20cfc4ae89cd138224bc12083cb153618bc34a860d0c0e26442e7899c879724bc4ae83790e2e0e241c3837b11b623e44a283bd05de324c1e5837304de306442481790f36085c6c4800e967f1d344b0433f867e14ac248874d176920ae3a68958867f1bc43768b7f0dd60de438b833f12c224cc1c4838706f6237c47e894900f60ef4177826f192630641b9882b0f3605e410b82cd167e003a19fc6f11b2636445bf83bd067e0044004801310860dec49d433f89222dfc6c883bd1b2a039c120813f019614ac17d86e91b1a18bc34a833f19aa31b26cac95906f625026c9c74d124136465bf8aa51b19363e49c8383119536363a68d8b8e92258a065c6ef0196256a6c4c2cd0d021e0a6c2c6690be1360e37686ef13892a3637182410c16346467949ed8e3e224a248c6f10dde1bb45bf82fb0dd236144b0895b12421304120871713da2a344b1862f0d2a33542488c6d98da360a546cd85151927b631585cf13da35dc3734d858dda2a6c6c28d878e9a27326c2c6f115a22dfc6c0862f0d2a124417d86e9048231b466a86070db6173c6c1cbbb0e6e0b4c2cd86bb0d6a11dc05a8677001e08a412c4d818c5e1a542488bed04821c5c5528609199e0f0c20f8a7d15a5032e37786ed0dd22fb44e28241019535fe2bc8d4a9af735ec4ea8623132d35f61de82ef068135ee312861f132535de1208cf3155d032e38b838906f623644a183bd05de032c6bb4d79847a02826bbc39906e5032e065834096ff1bac5bf4d7589921b9a679c2f319e52b5656a84e69ae714d42df4d6f801e005c00c88329a97005c0078019109134e6204840508d2005c00c83e299ff005c00c800f105533b62e986e699cf101433f85f299831a545924ac985de2b2262fc4a718bd0cfe36086c30e2e19bc19f872c98bf1a5431686b2985300643f749579466255a600c9630cca317a5efc67509421aca5ddca290e761ce42d08bb98d3202825dacbb512b12b960258ae4976b039c5e24ae5809a0cda4cec6c10d8626dc4ce89b715ca272a5a6c9b70aee235a58dc9d10aee238a583c9cd0dee24ba576c6950c0d2b962918d4a95bf15e44ba47b98dc213842f846558caa07e204ec09d0f71190e04e864280f7027403d4ad5813a339a09cc09d02710be604e82f895a702745834abd813a3002540c09d150129f604e8b1a801f02740074017813a005a492c09d1249006604e801894f7027453e4a29813a2f7a50cc09d15bd280604e8abc8593027416449b3813a29ea4d7c09d1401269604e8a288f3702743cd40a1813a02824d0c09d17f2005c00784690ea501b631585cf11aa2c9c036455f8abe1b9a4ceca2d12fd255e1bc82fe92531054217490f8c5a129c220409d813a1d2c4ab4461873e1182484c0eb174522ce38282ef16991fa61a68b8c892b086c22b44938222302a247c41709d9118607d8c4e88bf13141f3445781fe0c5a1e4c21d0605064e094833c813b12542478193135e0274359409f8e0a2d3204ec193135e027c04e8461091e12544ab8a190d72115c1a5835106aa24a448788b3059e094412689a505ce0c4c18780f101fe0e4c3f483c904f22d0436a81f888af184422b89a51211115e3a3819308be027c04e84610926115c24a89b30e522c9439e857113420f1c4ce872d07260e644878cd9029128665698956934b1bfc4d249ab87260c42479c52107de30a4386486b8dfa33021fcc5c3082e28645b641938326117c62d419392ae0fe422f8461135223cc3a3809f013a124c24a89b30e52269439e886b0df60f1c0c989aa934b) (ReplayFast.packedGroup 6 0x347421645c58dea380a1f0c3e10b890f2e38183ca978b00245e24bbb8dfe2eea546c00915192abe3158aae8c87347432143f98c2e0fe2525c04f1495233e02788ce965b013c5964def8af638726ebc0091bad368e0098dee9b371c0c6cd47318dfe1cc202fc05f1b45136637a84d8868b013c1a2413385e604ca5eec1d917b938be2e78e2e9caf1bd472b44018a7e1002700c0691c012e2e37a8b8a90cf013c433485f809e217a612c0fb184939363828e4c9aff15c46bf4dbd8dfa36f26bec6ff1af92b2637f8ac88a071bec2814c938df6324a121c703048531361738c4c9c2b314c70a4bb18c2227845d88d7a9cd7173c5584e6980ca09526fec3931bf9037606e82df0601393e0e280e3028d390e45e8e4311752f2e0888bcc975f393c5e54b378e0a2cda5c9c6771b65192632485da96c712dc5b187f7082e200c5d78b929ccf0b644bf4c29802e003c6144e6586f225ac2ba8e671cca1cb2733c7190e360522732c66d1cc715a40a44c378aee2312015c071040601540158c3682e718e453e81ad047a095a099c13302e6034a0d6c63914fa06b40504e618472095a6afc21d1ca90a6e6af829a9cbf18d433789af0bd52e4e41385c312f22e4c4204c2581de30925eec54117b9397636d85d71aba1d4a72dc6d50cad39662108c15131d0e6e10a839a9caf12dc285848e9cab26bc18144d98c2e1362064c0c906ed394e1a8883e9ca3086c40c4e4f94ca37d610a820b04362022671c72f19c51e261748df48087010c3c446738ce61af2726c4c9026a13fa725c21b0416006a216cd3314fa095220dc42d0866187420d4e4985ce2a9a35bc66f0c6a1ada629c39f14ea314a153c2a70bf51fd634089748eeb1dd43fa479b8afa15b44ba478386a622a2168c79b05a21e0a70ec71d07323872591cb2318b9391e3938e469ae335c43734e4797f215fa722c3f309b92e464fe8b909c871c0c1208a3c9c370b7c70d439b81f60e6a22bca7514ca343c22b880c9c8319946a84e3f81e203fc4064a538202294a71eca7f0e4938ee6f283169c730bb407883129c6f29944244bbd977a103271ac7271ba536162e88d849c6717443348bbc9c63188c31f4e2f8c5617ba707c1030092383c26286c3862608743614e2d8c2a2e0255dc0ed07ea2aec0114e1b81ba386a011c0ed004538ae53a8a6510a2377c22b4e2994ea299424a88428da31ffc3684c7381ba31ca494c25b0c16014449449ab87260ba453a89ab1aba03c44224e278bb228fa0bec37102fa0dd251fc2f5147d36ee6dd86b49a7315ac69c4e25880617ca231c46300b1388e3fb84d49c4303fc00d417d835e05f2624c0ff1891387e09784fc9c3b1c9c396856d0cca217270dc4bb17512f0e36c82d70dca2f0c1934d3f8db234fa6bfc56b1afd371e174871d1b8e26aa70cc0eb13dd385e02180450645385617489aa9c2719f46d94e1191f60fbc4784a9d96a20fbc54e445f9a3e00f4273404980d6018402481030626082c10e845f1a3d383e081816306263574025820b1a420f8c2734e0d81e204a40b14e0b94fa0b4c09689b319d1380e57b8e0294b7296c08083e49c130904381862b11aa2aa2703c06b07fe18dc2234e05977a10342f54e0389e6105c4c64e018c7237ea55ac06b0c6e2ad4224844708062a0c642812902ca02e44d94dff8ba2195a6fec39711c937ee255844895bf15ac56f4df98ac613326fbc3ff0c6611026fac393061d0586382813102c6058405889b29be711b41fb4df18dca33cc5b540c1897e03042784def8412095416382cd014137b61bf837b118937ae489838911b137a600480611bae0b1c10b8de7847a09526f2c20b043621226f1c7450e8e25723d5c7550f5608ca6f0c20b0436210a6efc20b043621426eec20b043620ca6edc0ff0625375e03080f91bad376603281d502b9375e0ae8db583a236d26bccae51af20cda64cc5c307de32642f24dd58e5a1c9c4e786651ba715b46a54db38e3a36ca5c7c9fd14062e3a6e8c41711a1373e021804709e536660248d989b9b19bc31985ec9b970e244614dc981e203fc4214dc781e203fc3a94dad99c625946bbc74512b9359e0758a2499c71d34651c74713a1251e5798946984b03e441f4b2388f62c8a601c3e50a092b0e561890506fa23925a1c3ef14f2280c6018b6496473174337840d007a207257fc2410e0618bc30586e3067a34cc0aa8db0945b03bc07c883293f728b418346c38626086c68f43cb84820b9c2eb820b1ac9090e2eb8242805f00bc01e8444819703dc0838752809f1ba406586ed0de20f2c6c18b5b117a24cc09886c3139a165429b84fd08421654098853709fe1b7427e804f16222b6415f8dad14511b0e1e586ed167d0f2e37880cb0dd22d0c1e586c317da229443889fb15fe24d24fdc5370b2a1a543178cc1184a27ec39e86dd05762c8c0504aff8de21b0c384c74b12411b0e1e58b430dd2090436185950e1204c429b8ce28e131ba45a183cb0d86090461280cb117e032c383c74b11511b0e1e58b430dde032c37488b70e0e1b0c4e3470784821a5431781df13f61b8c6d246c38dde3622248c42f15ea01621e5cb430de21ba41e58bed125e124443887170d2a18bc6678a7d08ee36f46b386b48797032c36187070e121bbc3748dc5026209046df833d16ae1b941788d7715fe328c1e5874d0e92)))) (q (q (ReplayFast.packedGroup 6 0x1d1c1d28729053227241d5872b026d0eae29280210e8e15dc47180e3074a1ca420c894d06fe07141d583a905320c644d8872d073a15d42b489011aa218f41d7814d00860eb44008bce875f1e343cb8a0303223114039806f16710eb629280e3063200843a389c913620144021880110ae137438683eb08521d2c308899913ba14d4645404381c607143b5879d1c9e062c0c880a500850a663a3802113922d240108747126e0e9c4a6857711c60e943948419123a0e2468282d912fe27f442687bf0ece038c0e283af075a2dcc2928299174a04443a589dd0e1a1a0c33286750cde35444eb858f098e188c30a899915c2276a341c57711c636cc2ba856912022ea40c88d51097201cc052863d1671106617483930e4e1cb42b48c211aa10f46348857d1a950d3e2bb83a2813b11ec33d8ab280430f441e68021013a0d3c1d28e7b0e9a1d2c20c87470e520d3c07384b7009e143c37f873b0b022f8c088833b0a1e12dc07384a585ae2ea220cc09d01ce0d3c1d28b5d125d0f3e10082c993f22cb2010c52507a20f3401087470e5202741d282c9125a1bfc6e2874b0e72271c348841885930d3c0278e6713fa37143a5884d138e1c345528611138a2d444c784a70aea15a458f8d6e80431d3401083cd074a1d1c3948ad9111e1bf404e80e7069e0bec09f8a9b0e761ce45dd859b0b421a446a584a5079e2e6c0a3805102220cec17787270afa0e8c0ed8483059202f21e7cb8f0f1900861d287470e522b6449783cd013a0ebc1d683a50e8e1ca456c888f0dfa0d3c54d873b0e722a942d086850d32273405080a300410a661e6852501ce0d3c73383d1053102761e7809c8ca725141d3892e826f0b9c329409d826e027454c8137013a1a0c48186ff0e8e1ca41d28cf90e721d2c48d86910aea261a341c137013a046c54c86018a1e15dc46280e3084f393c3c68a03144d027604e8601074a1d1c37f86ef0e52143c25b873b0b02109c57b83d110062f8c42580e30fcd109e37f84268ca31c9c328872c8c03027417383a50e8e306437f87290aee180454d46518c8e173204ec7470e5213a41d286830ca21b6456883a710b21d2c04e48598e8e1ca42678acf0726391a04ec39f0e5a15b462d809d12961994668409d8ada0e7c3968d0b06e230840ba809d0b460ae439e46518e8e1ca41d2873b0e72194456883a7159d1a0e3a5888d0aee0e945e38569074e1b643a38729074a21644a5839306e21c9c396864b0d05216608d83a70aee143c25b83a50aea28bc42c85890b0235aa517c3931cbe038c5178e4e978f231c0718b5d8aea15a43bbc9350eee1cf460985b314bb2cbc3088b1e911b1d1c2bb8729074a1cec39c8cf90b02194442c874b0eed216628783a702362164464880b0ed6393a3bbc9350d2215d4609465185d2342c1c983710ac21c9c32885cd88d217323afc39d14b9109e17383a516b90cae0f980151a5104de292832b074e0e9409b892d1b221d1c37f87290e721a446e2841999f215d46b74137865604dc1d287470e522b6454c41378e960e943a3872915b204dc0e68c2d073e106209bc3a5074e04dc213468392fa316c34146018afa1ce42ac86910b9b005c737441995b21bf420c89ce826f0b9c3a38c190e522b6437e8ae319ca2d040888137026a1d4c10d831301aa051c3c8885515361d340b98bc71399109e3a3872915b22b42195c74b074a0cac54d83a5084e1c5c489894307260ba4393872d17f219946b74427874a0cac38b8acf074a2a643a686fd0726106639d87390e4e166c3488d4a86571c5c56c8913138e250c1c987270e5a1994190c5691add06960d28e7c8337066c19541138ef617343bb4021911a268c3af87dd1cce1efc3c887b7104e0b64073804f174a051c190811308321b2c2e5802112cd106630085fb084e106273ec19b03422f8a73dc0e71cce143c08d82989cf3046c5f14bb98e761ce42cc8bb89cd7086c63d4e63842a0c52072c65101c9341e171826515e10a1605382851a0d397e38e872d0e4e15dc7314e518cca05225dec66f135e397c31a8bbc96ab0e7c715478994ca29d43c48e6b01f62d523c4c8c91ca21e22710c5691729083e10a839d041e299471083169cc71994731428596da0a143f64ca19942212a73bc325064e08c41178b788fe31fc40a383d9023232fe05382c31445292e0e280e114952e0e07087f197060c1a3b4c7690fe21272641c10701ee21225c6c11b142e200c65f8b8c9523041c07b801a94a70ffc31b8a9114a6320a73ac63914fa2afa739c03d07c50176080805c9ce30e745394ae5820e03dc423422781fe089c189483d8c3a18544c94047808e01142fe47c385ce04ea3d8c7b11079030e38182410681010e0ce80c3008504ee381813a8ca72b8c382830f062229d4572813500721d4a0fbc65303ee176a1a4c3490f86393a6fcc535084111be26e846f032103460688df89cdf003c00c87529cdb36642214ca9995203ec1768df5062d2d565aa83169cd70e641748ca89cbb29d440c4e1d976a231270bc0eb071227ba4d5c9ab120536963158e6a8d0f12dc343402b81be00aa5a1c51b1685326630b8c9891e7188c4794a8d8e062a32557c703155d190e177864287f31bd41fc4d678a12359a360c6ff1b491a1e360868695f3385c57c402b87e200aa6b2c2f11ac9380e36a8e5c885b) (q (ReplayFast.packedGroup 6 0x29ec058825c8657010c4e389ad0a4a030c07181c5004227642ba8569144e2cbc56388010c2218744f087d70ed61e742e883d91c9e05340c88ab10232007c65f88fe80871d1c39486ff0b2a1cdc1b587470e522b641e186ff0b2a1cdc27488990a4a0c6406189d90d421bb4323864d0e5a010c5a8870d132e18444f085350bda2c5c7198e4d041a0f8a021c9ad01c6071401088570f821f5c021891b07b20b0c1ce88fe86471d1c394852500aa1bfc06180e3099e15d41988427154a1a541e183bd0e6e164425286650baa0c8c3968c5f0b66107c35c860f052a0cbc1958274884f030c02a87470e520cc42ba852501c607140108d83084e12b421a8569094b1bfc6b785cd096e0b9c2528986884f15d437f8349084e31bc21ec56908d1109e2ba859108d216cc21a43318aea1bfc2ca8ad918de15a42e680170032003c372833118050d2637f8a2917710a8626b86cf172e0714010884b10ae1f2402182a106c104e6282843d084101563a580c301c6149409c8055126a271c190c11b084d01563a38bed0e5215d41a48055125a0c844998aa50df61a546678737078e164415b832318250c862ba85250186038c0e28021064215a46094321886a129c493861d165d015606181c517da1d1c39485750a4a038c02a8aa50df61a546678b11078e164415b8321064719944a840558a4a030c010805505c225244a1811b1c9e1e2c3c88a1706b2215419185f70e1910d63488665163e1ae430882c10e1a283c1ec434981862fb40718349125a15a421a443987ea1fc221ac8710aea304c3bb8a19095a29721a4c7470e5215d429280c301c607141a486fb0d2a2c442c8843506430c8425b8d6e886b2a94332872d06da25421a4c7470e5215d4292805505b210d41c9872d0cca15a41a444359226046c300434985b21b3c6b78987023628ba190c5810b2239e46b740558aea149406180e3038a00841a4811b133e25cc4e28055131e129c19082f98c722c7a09cc5250186038c3a386fd0b2a1ca456c8b11057e0f3449a81391296093c1e382e103660be41b5c69b0aea15a456342f98e8e1ca41e689350de226b44c08ad90b2a1bf458882bf0a4a038c0e28021027e276435082f900aa191c4cb853510d616fc53584d7087210d45018c9d109a27843864139926a2b642ca86fd162213a41e0836b0ad215d409c436b8c8e1934396836b07261b9c48d84b508330b645d443cd95b2165437e8b11057e31bc6608575075a093c1e381370366108428286e5098e17321d6c5750dfa16546378ad909d20f042b4813880ab1bc42928b511096215c50b876b00a90be625a82f91bf213fa02ac05502990be601084b50d9e1414088834881870d541d684190e960eb417c86ff0186039c02787470e5214942be856d0f820f343a689cf1a960f446378739078a168a1e6c56d0afa1d34386888f139e352c1d4861117760f446d48b1e875b15dc06180e70a4a1f043f342f98e96030c07387470e52143c2bb8525153615f42b687c1075a0e6439583cd17520be425b8d8085f3013c17d86fd05f21a4463787390b420f1c15886b50b1f1844386450f918e399c4ff87e688df0afc1e343cd85b20b6c48f40c381860f3454c4429882e1aa21e6cc370187030c1e684198e9a236a1e6c0c3073e15b43a583ad8e8e1ca4393872d0e9a0ea66a58665139d0d764be89a90cca27521acc6f91719093e0d483c6818715dc1ac8ac10aee1f9c4268a79099e030c06a83a911a21bfc1ae84a705ce357c31c831311ba2c7c0fd821b195e0eb462f86bd0846093c22243ad8cb219d457d814911be0eae2c88b1287531bfc2bb8525075212dc3f3884d1406357c46e83ef09a90ea61ae88d881870b9c37f8a030a4a1d1c2bb872907522d8446882e70dfe030c1d58a2711b10eae31c84a715d6369c29a82d31c410ea646e89af1ae10d662bb8ac10aee231c1ac88d90dfa0d762ca8b0086b315dc3f3884b142e149401084b702361fa451782e1119106962e485fb0c8a1df209bc4a70b2a35ca02ac05700aa39da092c3bd0671044e6fa830e81870b9c68e4021879a0082052c39f07590086092850f0e8e00841d28355014a24741d58181038a39ec3a589370832277408986590cee19bc48083a313ae0bbc1008b2b0f7e1ef43c88a0b1c9e2bec061411380421d1c09280a5123a0eac0e283551cf624dc073850f096e0e9466c8b8f13ca2ea4308878d10020b5c16d8e4f146625340888b2b1b660cec0fd89011a9e2d2a052c0210e8e0eac20c8393073a253448083a906aa049425b850f0dde038c0d281c50e8e00844c289b1113631e43fb88010ed61e74727814d026e06441ae816f06b2007c05280730226210220cc74700421ca439687270e9a1d2c4e889dd075f15a472043ab80421d1c1d588e2875b0b9c62780f51a1e0c3a1d5c74700420a662bb8b48826f0714071818a8187276c08880c2824b00843a389c905321c1439483a5026e24740928379070e0dec393872d12022534611866d05de2682092c74d0249066e3a589dd0cca19d42b48d50824b1d1c01089d10a4a04dc48e80e7170a272414c8705063226144d883a50aea2c6c2b48e1b171e07146a8878d0c7a066c7278111024a1e1c19d82d712fe2ea43df84b90ece1ffc23787e4826f1d1c01081371691010e071876b0086053209bc3550042) (ReplayFast.packedGroup 6 0xe8c3918d7d0dfe0ef459847838a5a301a14bc777120e00e442180f311520d4c06a810906f21ddc48381fb060e27f44268039108603cc454804f052e08a43c189530a5a1c34312861d12c625842728c5c8f071e0c3c589628f070ffc3378b1715bd0a5e3bb890701aa04241bc81fb060e27f442680f31152013c10c829712be15c44ae87450a56259438686150c3e25844b1869513e904263cb896502121ddc483878f12be1e2c4b1804f007203540fd887512aa1e0c07980fd1086232c1a381e103d208240f581ef03da248447586ff0d821a0c443838d151e2edc4b08939022204c44a982db12b60c1428a84170f6e1ef44018a0b09e22bec54a84bf097a196c65341098eee1e3c01c87930f8608a400a857b02111f4e30886150f2225823e1c7970f16258c3948a728f2f15c46bb47938eee241c3c7895f0f16258c01c80d503f603cc07e8843119607a410481ef11d60e3418387bd14161e4c2b88dac8f271cbc3c989610c5e1e423c9cafb0cb21ca439647918df62bb23c7c78b0f1e2a044b1478f8f1618d44b1478b8e921df62b8895c8eef03dc6f047678a2a1c323b1c82114dd1d461a9852d16591aa611c8da28ce718d433946838dfe18bc5854647809e146c311870d1686213215ac2cb056a095214dc031053519166ad81628c0308fc6d745f7925e0d2c4ae45e98e3e32922e4c5e90dcd163e3198dfa8b1307646d645598dde105c30e85fc827314543768139171514be1768ce504820ebc5148b57176e107a287c48d10761a321eec3dd07be13c2252c2e1074e1fa2241c6710d7911de6d9856b18b510e61208ce50dc6182a17bc66b17a5032617b80c8886f0fec2e6443585e61d42213c63904320ffc60443af848231b21b5c24b16ad0d16106825686632d04404432b84021c92191c1e3040d0a0e2978a308337081466f402180420a0c0cd896b0e8e1ca41bc8a73153625ac1bc85751cca1cb41bf85690cda1622161ce4911d10a8672488c285330a146e588e4850b0e2c1c388c485070a0c0cd87470e5200841bc828514e62a6a142c0210e9a236c1c588f88507066c3a3872900420de439685690e960de4021838b1cbe23820cdc7470e5200841bc85770e9a1d2c6ea41898e1a286c3f4404398b62d4c33288fe805b131c2cd84fe80430d540218747050a238c0e28283126e1d2c4ee802d123a013c3a689d101ce149444e89b10042066c4eb819d1332129c31c8aad1202080459587bf0ec627f43c887ff0faa2134386861513b606244e4843914d9066e2ba80e7099e39545de81fb192a066a142c0430e8e0a62141c747008600b448e874d13a215d40738525130a26c444d80211cce0d1408b87b70f7e1d8c50b87910ece1ffc3ea885f163615a44f284dd038a354425c8b9b07b2064431e80a7054634020cdc66f135e18cc65b402d8e8e010c3948525004204fc3a6874b13a227746af857713ae238c0e280e303360b9c01684a70c720a1415082c107b21f543c7884f1c9e044409d89db16b60a0a150c72b0d790a162ba83af0e5900b617389990c460fbc0ce876116b607ec120862f0059066e02187470e9a27442bb88e301c607143a589dd1abe275c39485750a4a24dc5b9819d1332129c31c819b0d661cb435e83930ad20b044a68d5115421a3c3ea89db109e0a0e30a870c83371d1c3a6819b13a10676311870d109a280c5b041898c5a129c29a841d153e243c224824300620f8a09cca3b0e19010e1aa8042818712ac58640438e96030c0218525153604e43e987d50e9a27f43c78e4f022206740c48aa5077a251462587c3122906760218525018604e43ea878f1c9e1d34447884f15361d1c394832b125e1a5466786f102361c344e086111b7a29f435a8477075104e606180430a4a2a6c3a38729038a060401084cf07b20b0409c86ff0312067455241398042030c0e283d90582010c54d87470e5206042678139154a1bec0cec69506d61cda0c4c0c301c606243e987d50e9a280c42789cd0dda1c34308861513960c8410e8b8f1229062606180e3038a00841ec874d1346273437682a10cb219dc33788f913960b0c30a870d10ae21343b5879d140629e4727814d15f630d41418285033a0622150c6ed111e268c16086ff06321d1c0618729030204fc0ed80e3038a0c8c1de8a29128a0cc44268a03144e0a82198c6ed16a21c344c886111a050c8e44784cf064615644e0857f165e11d4623432b8186010c29280e302721f4c3ea89fd1406213c3a68b07139a24bc3868e670c22185448a89cb043a273c190c66f16be17ca09cc7470186010c394852501c6071401083d905821d3454d8b07139a24bc198872d06560c84267818106d624bc58387470e5214940718021027e1bf439b8699084e04e408881b314960f1c1c98914884f133c25a84c709ae15fc5018475109a163c35e436b8e6a1554606857e8663268c07181c50cb219dc33788f913960b0c30a870d10ae21343b58a0314f2393c0a68c35022e0a12195c88f0e8e1ca40c0813f03b6038c0e284cf06460c8619089c086471bf439c873b0ab21a642d0857f014211d424186bd017a184402887930e1904e653585050272152c21b86bc80ab29f435c40438e96015437f80c301c61d1c29287290646010c4e386ef065615d42b48b2f158e184434d86050e6e10542c08c9e8163))) (q (ReplayFast.packedGroup 6 0x27604e8054947b34ec02a46498bea1922508ce0300a904ee09d8054941f339402a49f79a9a01524facda500a927a62fa8e5893c338bc02a49df96460152494c92900a9276e57f805493b3382402a43cb879601524e6cd9b00a927162fa8d82937728f402a49958bea2bba4b0cbf700a925464fa8054929336c402a49339b7e0152281c50300a9249e62f80549233324c02a42438486015247eca8d00a9237e557805483bf077c02a483990720152036c06d00a91836306805491ab235402a410f8bea043a45ecad300a92276618805491332af402a489599ae0152447ccd500a9207640e805491172a9402a487798ba0152439caa900a921c6667805490db31d402a486398860152381c95100a9181630280548e032efc02a46fb97560152351cb3300a909161228054847f08fc02a423b8476015220ec41d00a91a5e34b80548d3f1a7c02a469b8d360152347c68f00a9175e2eb80548483090402a46038c060152350c6fb00a91a5638080548c5f18bc02a462b8c560152318c63100a918ee38180548c5318a402a462d8c5a0152313c5f50d41091e2fa82468c1f183c02a46098c120152303c60700a9182e30580548bb717d44f045d58d2a01522e7c5f5142111a62fa85da8847175402a44218b9e01521d6c5f508450d3e2fa86a2813317d431d40978bea1082025c9e900a9004e313805480230b641a38a2104022b2a004c3ad0e3200240088013069e206402583190132025c44a888f0ae2214442189df0e8e1d2c40688990d221994592888b0a1a12dc21e886d1ce21cb41c983c704ea396c39c443d85b20e245fa43ad80260024008889d0ad215d423443ab868e33621a7c013001200442bb889c867f14941a683591989024637d83aa809b0e0c70c404b90e2012c37f83ac8097004c0048011009621243a68842809721c402586df1a39012e438804d009632240098011001222f4428887110ee226419f88430042218c406887306ae024436085750dc610f4348866518de195c396834f052a16cc33348778e9621da45ec013001200442b8889d909222563a6887690e721c4025804d012e024404c88731afa0eb644e833f802600240088747108501564b080551232296c46f8389141e26ec4a4833f11fa299c59f89cd00aa24643a389db112a1d2c4ec857713ee237c07587c0867f283c1d6833e912b2cfc4e6871d117a2254290850d132a271456c859517ba28621d6cb3f139a015448c838713761d1c4ed89490e3a299c4938a5b11be29ac49983ad14b929ae59f89cd181e15a42ba8cfe94bb015448c82d9138a12dc5fa4a5b967e15dc4e6494994b60f344a48a6714ba09f402a8b3f069e273252dc33f167e2734332867514b50d3e1a7872c94cf01541a8891894bb0cfc3a389db167e273447e8055123215dc46f8571137603ac5d189fd109a27de02a8b3f139a1c5c33b85711376246402789270e1a18444fb8691059e1af42518a5b8ad233fa493c8bd167e273444a89270a1a26944e28a4b8d322c9251fc2bf0d4522f650789bb117a00844b04a318a7e381a4e9c53917b526be0308d10868b08e41a24981877a22ca02ac9611b0e25844c089bb004222f402a871d07260ba42bb87270e5a15a467f864b14ca05f24c0c0550e3a0e4c2b5857919fe1cb44d789608ce317441e443cd8e8e1ca202ac96100aa24cc1a586f1167e27342b889bb1302274c3a389db0e5219c44ec83cd0aea271428684b70ad233fc518870d0c22188c58f84a7132928c64268a0309aa0fbc4ca84a705f1260659f89cd0ae225844c089db0e5215d42b48a3119fe0e74395833f0ba21a44109865703d209d439e82ad0b6635b251dc2ed14cd28c62ba85691462350c67f41bd894e14ec6fb4117822e06f40a347638daa35a2310c7630c4128c638d871919fd268637e87388693041c18b405592c2268459f89cd112a1c5c3a589d90aea0d2425680930ad233fc332869100a928be07f8caf088528760788bee941f2cfc2b889cc935f199419f49a193b626063a3896092e70bc411c8e690d8125c609482f31bb21b02493c50d0a421d1c4e28995026e276a338c74b12c1198e3318671001d159e2b38ad4921f071c5c14359869a1bb430e841706b12236035863104b5221e2e78b5890d701ac299870502621f6c5478a5b02c5216631b8e2488ff00dc23f84128a031324095850083431c441b18af102d605b44b840319a3e139c005803082470ca419281a10245084e006821318c920ee17680f70d85053e0a780c71919208638f8c808feb1fd41a8834b12051fd65d989068fe30e1c64b467f8fd223aa1e7c61f079d19ae33f866b12e91fa633687f48f37232c332879a816702cc04a84ab19f91f4e3c784150f6e200c65647c3987229ba1acc11b10060d646488d9f09e5191653f8304806300c4322479789561aea3c9c27903f1049637f81248f1f0b6c100838105fd1e2e1738a1c8efb1bfc19c8bb714511dde6f18728852f039c07081ef92b215ec46541ed92a2140c0f581e986da0adc13a41098a561c3207ec777120e0a5c106895f03da07bc0f5820903d200540848379009e03540fd877d0b521e2c18389fd109a1e4c07e88a90e8a14ac3c789648f2716a4483804f074636b43c7851112b6130437e8a3e8f1f1c343a487d312c51e2e4838353068e22a449080fd1b5a) (q (ReplayFast.packedGroup 6 0x273c4ae88b9004226dc29784a50dfe321a252c95d117200844db872f09a6272c38b8945125e129430a85d70e0114be38b80c9122a0bac26086fd0dce17646bf44a58de222e41aa89c111de2df42524349939e257445c8021136e0d54064891512ee268c1a4837907260e741cf894511f230b4641852f125e194c37882e110d60c4c37186df05da0f2442489cb003a1d1c4e886670e021854386884b10ae285c3eb8e77058a0f62380c62f111621c438083c690d7032448a895d117200844db839f185a0e7447c8393128a0de44e7835503f608746f289cb0e8e2744394866702d21f6e39583d082d30b8437886150e1a212c42b884d142e1f243eb8a79064e0f6457d811104fe28ec0b4835e8ccf257445c8021136e22b447786390dfa35fc39586668a5f032448a895d117200844db8c83139e0b9c735831310921f6c2978ca28fb7032448a82e712ba22e401089b70692273c186821d1bca2af465187170dfe1b9c2e7864908ce1a44580836b1a491e3e064891501fe38da1a4ca43109237941a440c9819225723bbc71908461a3c32b4419841a3612190c86b012e1f6a139c6ff1a5d03260648a9b064209cc2bd88da84e7106417d818104e60e8c651871719a635fa139c1810e3a1ddc6bf8dad0e5e134c4e58615083223e410085c30e3a0e1c17d86650d221cb413980970f1e28241b6892f0cae304471e8cdd0daa17641f5850713ce140458a88488f1f268439c89e70dfe337449742738d2218e429f806b0d6a2c0453e86d50dae21e432b840104e62a0a3bbc41911f20d4402788b901c21d1c4e884d31396080430a87f10f7a27f4505884d15f61e0c3868659132223bc31c86fd1afe199e3488b0089a7274433786350af235fc58f86911a8e36ea20cc6a508ee15ec46d82cf0cee0d44027894519461c5c2b58d7f0af2199c34886b50c6a18e44e58991012e12c404a809309a6106445c8b9f13fe1e0a269cd250b461bfc1e3873c883326843ed89f286432a6c19080c887a31c5c1d44321864235fc38c8ca307531a8458843218cca35fa064c95d0eee134c06483210752278c54d8659136e013c67189d106a219dc33788f9139621b41008945059223cc30a8991111621c450c8a7d12c10ea632c89b719c6274401088b906a2260418087bd141622f447c8a9b0d4a19bc33a83a9139636f41008afb0ba90c8626980c912ba0e241c388db161623e2064c7770e5a1ddc4db804f12ba338c4e88b0706a20de420c8b11004222e417d83210a0e278c5ff89810c720c0458087b70d0a209c06489cb0c2a170c2fc84150aae2f9c1e8857e8193274431c8b010d2226dc4ae8021117201ac0648dcd10b217cc2e983e908f62fcc2aa8d4a8193274458086990d2226dc4ae80211172087c10c820d10921e3c13b8bf302560e8c39a80c902c50c86027895d19c62744588802111720d443e08b510e1a2644308861500d62c044e586911426270429c898106021efc3ff84dd06420fac10f820d089621242508bf30aaa005a4c0c2d905b624bc4c08944942712dc5138ba910020b5c16c8a33125e0c1c36081fb142510664db86fd0dfe27044f1892f096e1062583ca9b12b9134e4db877701d6236c58384d307421cb2588c5d50c5e2c02269c8f9136e03ac46d895d19c627443bb84d313962a6c3c7c57d0ada352c2e8872d073218d418183d10d6a083432b82cb04e9134e4db80eb11b61ddc3968399128a013c4ae8ce313a215f42b68d4b06a208043c787bd13fa282c4268a9b07a22c3438689e317fe134c5428894961b184430a86a116012c1e4db80eb11b625743bb8b0713962c344a283991c6a199454d4b0d90da23e445ec677153521b632c89b7009e338c4e8835104021e3c47987b70f7a26444018a0b15f618c43508a9b0cea175444588710e6e29f42c088bd057618243328d4b1b7a105443689e319592c2e33686811ba52c1e3378a9a96031ce439b86b51b5606dc50c82b114520f1a57fcb9110992bbe1c68c9695db09044464ae19bae0e0e09680a0860b0e0c1824ad9882e1bd45e68d2716d92b5602b8b9c95a7200c4138c7095a3299400d407b802a09b403d817c801300246da452f801214ba3bec0090ef92b3e0048e72816300240584a538012294a565c0091ce906b600481ac82e700240b94a1180122842168c00905a12af60048d22956b002470549db8012276a559c00915692ac60048dc6955f00246db494980122522554c0091775237e00488de819700240654aa58012348245ec009117922660048898953f002464242118012084253ec00914f91d4e004875287c700241f143e980120fa2541c00915051196004846487cf00241f344598012116253dc00914f528a60048a289433002450c4a018012280254cc0091641269600489a4814300240504a958a2a2d3a0d0c38503412a36292870c94ff08ec3044a6b81c2323a533c00908ca299c53548458012211462686ff0ea529b609f8847908e29ae3a68848908f0024423802110a216a42328d7e94cf16a46bf4a5d8c7212ac6634a3f8c5e18ec048c2410c15015604880548beb17d451f41f78bea07da059c5f50165296e5d680548c03180402a4887910e0152446c88d00a914be29780548d071a0c02a41ed83da01522f4c5e900a91e463c88054853717d414d4439887201521d7c3af00a9) (ReplayFast.packedGroup 6 0x15430e899f0a2a122409b87df08560fac218884b0dea122c27987db1162050c305428380aa187437a8025121a114c228844d011a022c04388b9050617041e488908fb701544cf86f5004a24342458489091e32b425a899b0206118a09bc6f50916200c4138137091d1b2e3a6859488c715ac27385a30a7901564aa80550e9626b202ac05511de1f6c4d8405591de26c438b80551312122424387270e5a1964231899b0a4221fc4d3862307de10ac61d87e10d9632ea43fc05511de26c438b87270e5a118c4ef8669135a1d2443f44638ae215ac3a484630cca26b248ac5951829015602a895491b7175c11d83fe91a711242238473001d21fe39388638ad2118a0d2c5950e6d001600281a48f571bdc73b45178dea2d8a1acc51706b110f637a892e808b01143d54343868610f21e7c65d079d1f3e1a18e168a5314a456a448f8dea123a305c6f5152904e630b8138844f14e4113432b870e0caa2dfc63517f916a62b88b4c8a8716a42a1454b8b52152a2a2c5a90a8907762d481dc8aff16a42bf45498b521522258c5a9096112be2d484ae83b716a40ed45a58b5216922d1c5a90b4501262df804883b3076402441d383a601222b4c569009114de29b80488a6b14d402445418a8201222dbc5b7009116f62de80488b7716ec02444ad895a01222dcc5b9009112a62548048894f129c02445b58b6a01222d9c5b30091165e2cb80488b33166402445938b2601222c8c591009116562ca80488947128c02445758aea012224fc49f0091075e0eb80488aef15dc02445b18b62012229ec53d009115c62b880488a7714ec0244573890231fa02ac56f00921d1c3a589b1135a249c02a86650cea118a297c68f163914b633d886288c7006400b800f0f9d0ffe34a841d0c150a0e2e18617117106f6401882709da04de36588b8804b00941ff89ac804b00943a48048804b04dc2e189a705f625144d680250c660a0c4cd81bd0a7e14ba141c1370b86269c4a289ad004a14b446d88b0804b04dc48a89b111a615cc2e586cb0d9a25a4043887f09161224243804f012e262430e892f133e1bf4141899b16a2148442b8855165a28cc3d3830112fe0374218802508c524be45e8bd91529234e2bb88d30712255248ac91507ff15cc09b85c3134e1b342e083ff060618d442b81fb12ae2a0248ac7431359159e1068acf0bd504de4a289ad009e159c4d386151172209c425895506a21d343a3870d009226c43948137122a008428688b1133e292c4d24137936224bc4c48571026e266c286899e92c30e3451045678ace25764d689458e9625522b3c5670ae70d444aa4567809e0ffc4258827117218744c4863505f615cc46d856711610ffe2b983ff1162236c4c4892f96a224562b8899a91b718d42a0806b094e11241d688db11f326c4477c74712a9236e2538aeb134a04da1ffc3ff0ae701242b7c74d12a90ffe02783ff131204fc31a82fb0acf159c0dec56f0379159e4cd852d804225521ffc52d169d06f61ff81bd0a762c641d684c10ae6159a45ec515091d22e6244848d0bf122b60bc8d6090f30d4c1a888a890db1a8439d486b896e2faa05ac2cd058e0282057c0af016a0a7459e8258909304a4564481d8c7233ea3d9cb3d0539064e17981928f2318dc59d478f8a66383a380c2e70275199e1d7894900d6107a329c4e9083e27da2fbc2ab0d1914be1ff806b14a628c4106821f075a2a0c26080f309cd10ee2e983e88693004c2108790856b1a842ea873884ff10843734227883a14020f9c66f103906fe173822682d3296438640c98baa1cda024c95d0e960d2415a892f1b5a257406489150cce0e4c32985f703e608744e583091bca0c340fd839d11f225141bc813f0a5e236c4e781bf02d2141c024816302ce069c09581dd13ce0eb470040498a0e01240358bff136d06fe4e7871707a218bc44585d510e219d44f983c714fa0aec575825d0c1210ec258416985c21bc405f86150e1a212c4268a1714f20c941938a85046208bc0888169037606fc0e4815d12ce01ac1f8899082d30b8437886150e1a212c50b8325045e08c44268a79150a170c2f188570fae1f2405f83d902d20b1413f89b706be0fd40b58966856b032448a81f3043a0d2433383091bca0c344ae8129027636b438b86ff0d82322403282490496057405c874b139e2c7c35e85cf0cea1b9c265801683e7032448a834912ba38e43c783131aba212467189d103e61bfc3608a8f12e601940a98ab5153507ce1a480c9122a1e3c1898103136e2574671872913a238e46ae884901aa199c1c98945125e17dc32986f105c21d2c4e784a513961c0431c806b1596096c438822b03e6185419282b5142e1bf442589e30e191c064c88bff03390ad60648915069238e43c78d5d109225743338393128a0e744978313020617dc3a589cf094a272c09f8ce313a226dc39487010c2a32bc17086f10ca614bc15a87b31096285c192822b03f2343413c47b3856a2d4438689910a0e2fec31c81ad0896168455f86b10e6d1e3e0648915069238e4333839312ba1b8c36c86df05ce0bac42480611b5a1d2c4e782b50e02091c12a825b14fa1abc66646678192245453a8a650f1e38ea297c0c9122a0e7c62987b31c750d264ae874b0691134e3178608869325741a48ca2894b174c1e44349819224541a48a750726))))) (q (q (q (ReplayFast.packedGroup 6 0x75c53e80a111c61aec07586970c2a1d82162c74d06c6275c162820112020b3c33b8087133214842b889be86c71c2c283874d06a218d42ba8571163615a44df8cd91aa2008429089c91c662f544608999041a129c0358b95101a29f409581d302c90b1638585070e9a013c2b889bf0042148428688c113322724253863900d62ab4225844912020fac20a841d070e2a142e1881b1c7a216c4138937129a17f41778362839b07341628d928bff237c09489d8858b1d34162887e8b8b29f435c41cd839a1d1c4df87170e9a364c352811f112215dc1d145a58402337223cc61d08f107366c9874d0e8e26fc0e68691038911e63058417194107366c986770e9a0b3c043898d0c3a1d1c4df8941023e24441bd82db059e19dc35c8087131a047c4888351039a16cc4da84790a2a2cb22a5c12d02b9047e08f8d96898f17443488657042607a439c41cd8dfa15a42ca81cc86b319bc1ac411f92b2047c10e863517aa15cc3a685a486b306841c9872c823f20ac6cb811f06b20b1631787171116032443885910c5629f439041cd8aea19e20e2c5690aea217208fc9590e9a0d643978729038a365c08f898d0d4a021c3958890838b0d6439782c5116a047c4c689b90c2a1bb46cb86a50cda23d41608a7d12b20d5439484c7038a1d34253859911220e4c4a081cd0e1a215c3eb83d915420e94633892a839b141c28c8049136a29ec33041c5839a07142d444c786fa0e2c35b8940858b20ac162446185ce3702162c11f131a365c25389590e8e26fc16281d303b2028431c8aea858b25643a389bf1b2e047c4c684a70a8201242aa857505f221720cfc2b1055a396c410414f81fe32ba08fc959033e24ac4dc8d970d4a19b447a811f116a0b141e6874d1121047e08f89b5033e109404b8747137e365c3a686fd0a6e1654280855718de34fc27e8ddf10ba053c23a8048858b0d2c376878310ae1f5c4258a170c2a170c4b78379073e0e4c46b8941038a00ac17083a715420b143d5436384562cda0cfc959023e26d43828425012e365c45c89bf033e1b2c637885d0e9a15d20cfc7050ad2155426385570a0a04c42a5411f92b2047c45c89bf05ce26e46cb86a50cda23d40cf8355116a1b0416980650e9a076425680bd08c235742ba8084833f26fc37f84170a2a109430a85c30dda221409c860b0456212c092833d06721f244018827128204441d28a290bf20df42e284f101460aa436786c706c60d840cf82670a1d047e08f8359917226fa08fc9b9125618542e1866d11ea23bc305884b10ae213450b83590fae29e445a89591c560e4c4a0811f0393080c1f885e4823f1bb44b7837d05c20e9c193811f16aa17fc46b81c9058a2a82477c92b0696256245cc74712b122c60b6816f0fd51c6e2ca84fa8d030e74523466d873a19b439687290e321c6c42e87450ae919b633b86810cda26f442e88a18e9215a23afc7290ebd22464de872d0e4e19942d2487f8e8e26fa229c63b08a5218e31c86b48ea3129c2244721894612b4050885d0d26199435a46b79bde235a33ccc6f10b911e616786b50c6a26e431c898d12a2025c35c84970c2207ec23c89b50cf224ac1a586b68cf31cf437f8a290e6e31bc33c872110b911e639e86b90dfa36f439b8c6f10ba1b7433c84790a0a0a740d982b701411ade28a84170c1604e442a822b0f4e32ac12a40878c72021a330c6fd0b2a1cea315c5990e6a29f435d45f58ad215d424545a58ad22172246c5610b491226235866081931a8406443fb8bd617b41f581fb13f613720d0c48d07f608340d043fb843e12320d0c1a107f5114e0948c8887f7114c38c871b0e52122c36d862b08f617aa0d0c3cd0912256438e89390e321c6c394848b08b2114c24681fb0e2e1b4c36f86db043208741fd88eb120e254c1c082db0a42187466e8751124222a4094833d0676092412585f50bd61d0c23986b712c5009601281a0800b009400247eb804a27c23b4c0250ed11eae01287aa87c300941f04687804a1a1a3f2c025194d1f7e0128c68876700941d9477b804a1dea1edc02507b5010601280408fb700943f24455804a11523bfc0250efd023e012808e8ecb00943f546ab804a1d92314c02516f117fe0128af88adf0094511456581ce2a2454645638a421c32276c2ff060e0b6c27643fb87f635222afc9f704822d5c20f455d869a2cba276c94101d62322246c6db0e521d1c1818ada89171d1c4ba44898e521d142b844878e8622fa229c7290e361c642ee874313511146254844282871aac0a1444d8aba157a218c5630aca1b9a141c8a1004223aa0a7c14f062506f629a84fa8287166439e4137843a38e2046c21d17a90156314842115cd00964aa856f004a25144d680550e8e26c4045c6fd0b2a31ba02ac56f0aea218a012c56f133e02344aa80550dea122c24485711336008425b850d116213b440388030f4a212c3a589ad0506262425380250a8201242b481d30115023647c85910b3201544cf81371312022c04681bd1096050a0dec6f5091612240de408d8a1a02320a1c0550dea122c2448025105a1f8c656808d8ae2266a045c0550c22186430a89ad06ba29f4043c4a70d79009602a8025121a114c228844d011a022c043848d09121c3445c85ff0b8608ac448895506aa293445841378b32267c09b88070f4a0a0c4ae4137890e) (q (ReplayFast.packedGroup 6 0x159c3a683510a0e2cb46bd85410a76113a2b3c74713ba1ca43a683510d6e25f439685750ae215dc1bc8ac7137a23842e8802101d622fc41c85410fa214344e386fd0b2a2fcc43385670bd9219e35b874d0e8e1ca44be8575158e15c44de83510e5a0de42e8857711c203ac31b88388fa3013c3e883fa907326f402789971c0a14843e8c6110ff11ade3a68568886f18440d0897d0d6e17b42f98d4f0c3a1b8c2e88437132d136e26d874d0ae226f43e7857711c111be3a389dd0e521a843e8846f0e6d1f463a3872910da2772227c8bf004226f21ffc3ff107208ac088844e89b721fc4e389fd109a1efc3ff87b7104e285c1a586f10e8e1d3439489dd0dfa16543308737074a1a1443381110ae215dc2ba8569137a1f9c5638043004203ac34d864d117e2d4429b899709fa13fc20a84b50fa2136c38583eb0bf235242e189d490ff27f4426874d0ae226f428684b70fa30d2c2bb83430fcd1e462a08be48ec312fc08e84ee8d97087c3c846b7884217b2353c393127119e63c4889f1c2a229a336c06b0a7e059a301c39f123512162568065017a1af424280848bcf0bb46ba445787e61faa227c04f17410f5e31a8e04879704cc4b241f38f822a320dac0e7150d053e018891c826706d45a3403192ca00c44df80a58e9a15c2018c031118200844b24031930a226c09989d7006226fc33c80a50db2053c4cc83ef0c4614843368aa712ca238c48083cb126e0d2c386884d140629e40f943cb958a02940a7899912ca115c1c98031137e148409989d70c460fbc36c8d5d0cf2226c1e587050b86272420b874b07ae20a440287e1171617e472b8bcd15ea10ac15481a30ed2113c28743d7806226fc0528705139212dc0a789990a4204cc4eb83ef19750a6e20b85c307de212c42688551006209c53c87a71cae2f345c585f916da2bd421581a3055218fc353850e829f1b2c03580a508ae1b646ae81330062053c3188a710c06223412e830d034e29f45a2414f80d6029436c8d5d006204cc5a28ac50c7220ac25383d6814b00c44df8133014a2664035814f0a0e143428e89c9168a18e441584a7089210741eb800d007a0a6c173880c87af3424209845d021d053e052899907ae1ff45018a0b109a1b2c33c87610e1a2d14562876100d604cc4eb803110560fac2f38659010e29f40a781a68bcf18e403585e70bc207ec2e188730d6d0f5e052899900d60f5c1f587d1158a2d14415c639094e112a410c4bb0fd520364e981310b1226ca3e8c0a513321b2e562854087af02944cc8031137e0f5c365876180d6184409989d70c2a187c4ee87210ec208ec71f81a702ce162405047618266275c30f89dd0c2a1844035888d04ba343c53e80f1034d1c8611f8ab88d9714e436546bb85ce0904699894887af02944cc83d70266275c01889bf16e202944cc8679006226fc53c884d0e1a2ddc01889bf0d761b2e5b789c88d7701ac35d43d780d619e401889bf0cda238c1eb84d509ba29e425b80d5109a272438686bb8a72058c09886b7926e0d2c4b2466d873e115a1ebc13313ae00c44df89851136135426e84b90976035426880e903f60c5c183839d12010c1e32f865b060d029601889bf0266275c4c2889b07de188c29080a5109a280c53c8457073a0e7c48088e303e7049c32f865b06c5049e290862307de2dc2052c9650cf204cc4eb8623006226fc290870d0e961d341a583d307ae277449b80a51c920b9c22b88e3120235741c9894d024e0f2c336865b03e519b633689d687970f2c1208453101919b61f78425012e2db441187ff0d6d07ce29083ef084a261444d85750ad2354433681f3012e1ade26a84b5096e2dac4e441f390021ff43ce8a0b03e61fb2336c62f0482223a0f9c65f04060a240fe88b10319049e3a589dd0a420fbc09381f309aa196c3fb87fd1006209c3d1866c8cf31bb43778b73048227241738b368cdb2774290862307de109444d870d0e9a0d2c29b89371392107c4ed85c3082e395c5c58af50bf22f340d182a90a1d0d8e5018a7909aa137425c84bb01d21344183c1fd0fd507ce290862307de07cc4268a0314f22dc20f9c5210c460fbc09384d50ffa1e8c5058b6d0bc2179c31785c10d7e07ec494870d04820d2c49b4127896e27243a68536806304cc0188103157a2594093845f032b1d3429e41278062343c22b810300d6293c29f812702ce06542c481dd0ae100c622b837902062af409989d71c720c4c63d82d705d20bac49b894d101a100403089990062097c12d8b73058208ac3118965074e0d2c1928a170fa2212c550870d03760482018c103157a38e418982eb101a10040308c7b026625945b380970e9a14f401881670b6a34fa0dfc21d001a01844d781bf04b60b2c1234133826607cc09b8b45094a0c1c0df880c860f087433784a50be60a6c40641f3843a07cc5a241338c6a2d12014c12901de376409980a0804f00a40138306858b03e4077880c836b0d443a68729058a06d44eb866f0c6a1cb42ba8571163615a41bc89bf01d635442e883fa836b0b143a683510ae226fc01088c106c626642a081b486c70d443a682c50ae226fc027862307de1c344268a0306c518ae100838719c10d8e58d80eb09b906d64df85dd094e18e40358aad089624041f5820106c601242ba8569172a104c53e803b036a057a1b1c1d30b12) (ReplayFast.packedGroup 6 0x18e31586ff05de0ef442486c1141e2d041d68833080623643318d130176018a331c21b122618ac139895a880718ac42486ff077a2d044198a2d05de1b0402f840902420ee400481670806150c2bb462b92b61d1c4e4459380ca0282139c09704e61d3429b891484e7017424282730712017418080eb014a26d2139c3510dda0b5c36682db1286049411582730bf6209c4258b510b2626d2139c68504e504860308065024220ca2c9c3510e1a149c2b8430186a20c044fe874d109a2d442b889b4889b200c3768ad3192213c415480450d9e078c596413385e6113436081328ab30bcc59b84c9047a00a2103c5591716172c103444d890a1bb4226445f8a421f045a8444d82660194094884906a21d340ec815d02ca035407980ef0a0e07345bf87f880bb254c02e82f302521134478845f12161d1c3a6874b0266265c37f86c10cee1c5c16784ad06761ae439a898a88bf085471c444d80ba0bcc4a9866300ba04a41798953090a11344c9874713321bfc360833b0e9a1d2c0ec899702ba03c4485875908bd11364a985dd05e61d1c4cc86c10e96265c520874d05a612b433786bc80bb254c02e8aa2843703fc73541f7858e379a090c2f10d8101764a9812100ba1fbc2c9819585e225cc16986c080bb04844a9888512161a9410d8a410c6a164c4a9835100c2017447882cf04aa08f437684850c561c3442b8a3310f6263c11585c31096209c2fd8685109a29e440186b7131a04040ca81010d0a23c437f85c3025a0ccc19a80a100f200fc1f585e10cb20a740fb8741089a168c2b847418dfe1d04594871f16791ade11e895306a21adc08883351b3a2bda35bc6b712a521ee4a983210262263435bcdd715922344484893c8c570184283862b131e27a419085950a3a2632315c5070a1a14444c68101034e1adc0b3405d8dfe00744a9835110f61214376845f05ae0b7416d82df0eb21b0449e809f06761c8c4c78111114e263431585070a22076402e462b84020e1c1a882c90e1a197c42b884d07ee28cc53c862a914f1434386884b100631642c0898a88bf08041c3872f06a22cb43a68729131615c42ca8a2a8243254c442890b06a2086c31a8485012e07ec128824b04a6237c3f78217007223c41c388a71332048416b86e5165a141c5b5845f1455237e0fd8953090a0bc410488f1070e237c2c9812192a60d4437f86c106721d643a68b2d03b2048246fc2f112a61d1c3a681330dfe1b0454781d9095a054c2bb873e910b27ac44282e712a631ec07f87470fde00c411c86ff08592216173866312a5086e4a9888512160b9c10d866380ca198a10dc2e712a6233c3f7821b04be0b4c3a386c10061233e11c820b04b522164a984850dda0d4447788df01aa2814467888514fa0b3c09681d311e205941c385070e1a1d1c42b899914662aac16b8300910b097c55f8884919f254c46788ef80ca0b4c12f8abf0fde1d3401ac2d303b212b401a48df92a6281446f812d03a60574467c061119d237e4a98a7d014208f468c88cf8fde0bc4331c6c10b271d1c4cc44af80c23452242c6110c32187430a899712a6264c44d88cf090a1fbc10f89af05a629f409684af02ba1d340e944af820212bc01d87470be61d344cc86630b2628a467b44858c3a18644cb8615132618444678ab712a6002c17981290e8e266455586c114fa237c077874d03b2121246fc15d0e9a07620cac19502c5233e032806111361fbc17986c11332229e3a3895291370bc411c820d184e0d141568a7d059e04b419b83bb17aa09e2448c913128623644e188f701d6159a447c4ad013100d601a88828acf0b6c2b343ed87da197c61d488b8e2a12f4695488580721fba182c2db060921b60798101106520e60b287450a6d1fc648d8635122d00966838024895f1b54257462180d615040b244af9b8625b223ac033110611d425746058aaa168a2b3c381141914ee075862089fb141c0b380390fde145441944db83b2074c050444f875a17fa0b4c27d074500b61a8804f0e9a159c4ea8571137a008401688bf0a0e150429b89971af6271c1f7870d096e295a016c53b11c20e242b3874713ba1ca43a68351004203ac45f802d09b624d40b48839138e143422784fd10cd113e1a8804f0ff105a64ea804f132e35ec29083ef0e1a05a442b86cf146900b601088bf0a762384075844f0ace27543a389dd0e521d341a8804f0fe21edc3df89fd142e1ffc426802d132e35ec2b1402d809e1814386850d138e1bf42ca86610e161cdc1d28a29057e028449a812f178600b432846058c22176c4338a270c0a10744e346b783b20282227c74d0aee113c3a688e101d61ada227c44f10d921fe39b873b1452286415f824e90db1d34433c5750ad22b1a227c5670e8e2774394874d06a2013c227827d072e136c4a58935174627f442684fd0e1a141c2b889bd0042143429088bf138e265c41cc5950e1628a4330470b83b212a402444fd8dfe18442ed8d7b0c0a108c34d8241083a077a227c3790ace27543a389dd0e521d341a8804f05f623fc10087f10f6e27f450b8827109a14ec43383a5141224d416c88cf064a113c088822b09fa2cb430885db08461a8434d860689fb013c3858839138e1bf42ca873709fa1a1434d84151701219e02786610a06271c2ed870d1073143435bc571137914ee3a68576889f))) (q (ReplayFast.packedGroup 6 0x90411e822b0e0a10d426480bf129e21d4098813f12a6025c5b585050a0e14dc0ad81b701421214051803f00ff257c0d0874912c62b743a28ab70e5a28244b2403f809e0fbc5b485c30fee1ff441387a3141617ec54285e11aa61d2431f820103fe066c3ae875510621f743b7848900b2106a014c70502622a3c01f884305e62d5c21a8161047a090429c8097005100fe098806102c614dc01f8095013635e41e18a8a807f04c403081630a6e00fc03ec8fd0c5e362a01fc1311bae232c03e82ef0dca01840b1853312b200d448380eb0a7214dc0ae80310e0a025c242850503562a640508589015a166c03f803f066d01fe2c486df00c20cbc61580b104aa282410f872d0e4e0264332897480fb04c403081630a66256401a890701d614e429b815d00621c1459b809f1366090453d8589015a1214564803f807e26bc02fc6351b1500fe49c82db12b2254c4af85c307de19140fd8201007e23ac03e840a806b1c140988a8f05ce04ec6448ae31b9208f40b08539012e00a46ae88428053058429b8131099200a40698cdb035e15842468ac902fd00c61bc80311c5200c43828131120e00d449c88b315920ee41dd8965014201942c48838806b00c43828131151e0d5c1c08bb511d615646f4884280630de43828131151e00c41ab837b06fe0df401a8ded158615646f4883e806b32a41504031826200d402f874700622b24161405f8e0a04c4547805f120a2b0c5bf85591bd224ea02fc1311592017c1c480638e8e247202fc705026222cc1dd83b901420194564858902ba2b343828131151e1d1c1624037918a30946ec403586f21c140988a8f04fa0e1c1c5878915860a641dc8a97184a3764050400992b618ac37f8009006a00dc4a1805f070e2ac4489405f8c56256c004803712862b240968035109220cc17786c10e460ef41bc88f7175e09bc4928079042e37ac14f88ad090235ba01bc37b06fe0df448988d9073623da01ac0090c56256c1788239024a02444a1837d11ed002631586ff12b600244e1806307d600d400a82f1047204840928943006e170c30a8d8f085a07ec6ee885b122500de01a82f1047218ac37f8d3312b6199c6c8403580c618ac37f895b006a064c0908acf1b22096c12a86ff05a610b43578a290dbe1ce201ac07f00c60fac00489c312b609042e1803505ce0bbc48989430402185442d403580c6017c1f180370c560484120807f04fa002436080bb006a093409989c703ae357448941d78c56256c139824311b2075c25680bc82671a9404c40bb8c561b04049806300be2b3c0b98d8e80bf090403f827d00c60024315800b05e604a4424805f0d822aac03280bb08b605fc0998209136a10440b989c71c722242104c0f314a104ce03180090c560bcc3608065017611cc23e800b00fe09f44ad824b049208a435e80351c1a271c3a7854080ff018c1f58009138618ac37f895b11ee01fc179884903261b044a1824100ca0b342e180bb08fa11cc03e81fb0496085435e89131762216a05dc00b081e2914209407d88ba11f403e87b280ff018c56788f70c5604846c782cf0096207403f40638c561bfc0318d89138e18bc31c80bb11ee082403f824b042e064c419407f8c560824167872f12b61d3415787170cee04cc1398121106623640fb82d1074201fa104c209032902ee0318d89138e18e44c78009138618bc2e186110c56256c3a680bb002a0bc411c8195024a07ec6ee89431226216c13983ef0b5102ee4c7862b12b602ec157835104e62a742d442af8c56244c17386c11aba01940ec8a1d106502ee38b831903f6080448982e71c72376c42240918c561bfc0c981210d8234cc61586a91065017e02f862a80c718ac397895b00c60244360809300ca02ec01a86a9059a345c12f8833042a0aba01ac0bb0c561b0400488f7058e00d431586c1012636244e38a7d00ca1bfc4198a770252212470680f112e205740ec80b90a861af45288649086205fa163c62b0d82019400489c312b608e455f88cf024a0b4c4898943138e0b6c199403580ca024c4ad874b138e29f412f803504871d344ad40bb8c561b040328093083e00244e186ff12b609043338a0f10e6090c0c980b104ba271c6ee82cd122623dc1a884fd079d0246031841f0c561bfc37182f305e220cc05d8d1711ee0b5c04840bb85e60bc441982e71226018c20f862b0dfe256c514843905ae23dc25782c715c202ea16bc0091386018c4c7861705ce244c37282d712b608041a88301165a2a7406a850709ce26d2199c3510de5018e6c7862b00c61b043be8a5d075a0902031c06b0c56256c3718683075a018c22340098012256c31586ff016f01ac2ff83ad1566018e3a685408013018c31586ff001200541788239041a174c09086c11a3634cc6138da304aa09e405b864b066626d44f685f109be138c0b3433388ba0034267840d0831002620f89f70c561cbc4ad8009106604dc157c1331225017e51689708013002431586c10436244c20f89f712b609cc46c805f00ef18d4201405f8dc626bc59382af0666375a004c061083e27dc04a805f0cc623640048a2d1bb2059c20f89f70cc6236403b80950012086c489821f00c218ac4ad85430d6e097c44186350b6e2f8432746b785a6100e3a5802c80bf086c489841f13ee18ac4ad886d0812017c05dc27311b1) (q (ReplayFast.packedGroup 6 0x30447d80b7047200e403b80bf12022124360880905a626ba03bc11311d500e606088fb11d601dc01c40b780960bbc05b88ea8183012c17788eb018223c406988eb01da0482013c2ff19c232cc16e82df004e37ca076c02909d20eb406088f100d6177402582ef11d600e417d86c11a36024c0178112818300a402582ef11d600e41a880c1027208ac05b40c185de090405bc1250241012e475803906a2013c17d886911d22b0c06088f50e8e0a0c480802909d2143405b804b11e2107c311870d05360ebc089404b850600a4286803905b612dc47583511576013c476886900d6012c3868b2d1096215c42681fb03fe28cc5018aed01ba170c3ae88410e2a1c4c22a83f309a902de06088f5050600a427488eb0e8e240437f88fb016e23ec06088f5050600a428684e9007223a416d82fb11d62b0c1a888ed10d223c420f89f7090a182c596884b10ae209c5198ba301ba03b40a1404b8c3e185447f803705a6012a0a1c323040d04ce36e84c1098a1b5c1738aa50626040c5c480ca807300e4096c0c111e904863a3890081a7090406941018c62236a069c7470e9624043be88fe80732394475828301a61d1c4808461024204043a685410071040614188eb099e04043a3890108c204841e18d990dfe0b9c59b81930e9a150426d81670ad203fc18684cd0aea202404c893e824323ac3a389010dfe0a0c173833b025235741984101975e0a0a069c8e50506133c17388eb005213a43a389011a361b046ae806501a6040471c8809032a044e3a588fe820337d41868e0d0252150c26d815c81a7299408940c18ae21d3447540bf8e8e23aa05ec1b70c0902ee39680b10ad215d449f40b18e561c6423386a10a061a6c3818737036e07a40fa80150df607c448c84f70c0a15c426640ad80e201bc012c2e10049027e31e87ea8133176432a86e6812301242b88546805f18e453e81ad014200bc53b407f8c720212017c4ab005d01f62eb89190f2501d633d8669002d018e20a83ad179a18ec65a405d814236640ec845102ca10545e54039866a0aec0508d99007100761a8806500c201ac02780290e5e1bfc3608a29006e064c3728a9f066e121402e811102a2055428a860b082e139c4258cbd003900de120863b005213a43608a290dc60cdc3008382803b013c1a8870d10ae28cc425880300520c644b789bf0dfe1b04514864305e20cdc4a08d9510a204445d1801d01821132019c74d006e01f403f803300c600fa019c07d012601fc05a874d03b2019401b80a50e8e247437f80291222245c27485411216018c0ae874b1236199c25680330179018e03280930d5202d40ec812900ea20fc1208d1700f2018c05e407f8e9a01f40ec8065012600dc0528747123a1bfc0148911096e245c274874b1236199c53e84ad075a1bd42e180bd08fe2974485850b0c2e105c03f803302ba04442788ad9100e19643d28b86806700a406a815300661364547883f0456064a03fc1d900ca02f40b381970e7d01f63a3891d0dfe1d343608a290dbe1ce439d859901421a6452a40638952223a01bc74b006e087c030800b0bba1d3448d87f100fe01f409681d302ba00ec03185f3078a050a01bc747006d021603585410ea100de3a6891d012208e441f82f302522aac360806503b200dc0c0874b123612b453e8ab70132021405e40998bba246c3f88a7d0905024648e86ff0bba064c41f80910e961fc2048c2f1041a33c4360407f935e0d1441f407d94fa226c4d7883e80eb04b4094806518561aa441f403d94ba00f40d6403582de05ac3bd403186be1b241b240298052002601880090e0a04c429b80351be22cdc11e8241007e26cc0508621036e025c60a403f80ca00e60ec8164806b002429b80310e0a04c460f8bc503b20cbc4d9403180121c14098809f0dca00a429b8df109fe307c2cb81d91af100a63a680090e0a04c45478035120e00a403a884301f200e401d8101119625640488953013214dc0ac807d012e1214018809f066e1b8c36f8d37045600fc4af8d850bde0c0c2f8824d08ea19ec6bc859d12e900fe0278b690b861fdc41385fb0d0a1d144d0896480630024014870502622a3c03a884301f2026429b803500c201fc00480990a6e00a406a80310e0a04c45478075108604044ac8035120e013c0488485074a141c4a980f9119600e40198061129e21d409f83ef16d2298c3fb87fd0f92282c5b68a850e92196410082fd0e8a23ac5308965053e0a741cb82551452098449c822b014600fc1af409980121c140988a8f00ea210c0488953006a241c014810112b203e4465803900c203544a78875006204fc0b281bb01322f1453d81a9045608f4120825f0142025c30880a30b1207645b58ac90a3612d449c84d710021e740c5807f007f05b401f40998262027c49986e5012e2daa048c06113a600a429c80390e0a04c404c809f066e1b9411e84ff035602840b9809081332f1453d81a9047a2074050809192c61d240ec4075801200a406a8035120e013c4a7887500621c1409882f316ae132421a80ef01e608ac12088cb12b2024403589d30a7220340dd89b314f614043988ac90146076405c84151272147404c895f0c2a170c2fe882f105228cc3ce8a03060a3914100820503fe01d204cc63704be17242254091801200d4483802901e6256407788cb16ae) (ReplayFast.packedGroup 6 0x22d40468665011622dc31c88af11521bbc28584b70e2e1cbc430834b068608b445186810e5a02c414d8635117508b645a88c10e2e090c457822d0c221c3460e808b0119090e5a883a8845b23042538b1f011902fe1c7872314e5028e03b8254811b15a412440598dfe22a43a680591146028c45d808d0dfe22a43a680591146028c45d8243017e199433a85691b7102fe34080390ad215d40008db9011622da051c7170e5e19bc3af85710ad215d439684c71b710166454874d0e2e090c1a88059117619bc2bb85710e5a227c45a837919de117a02cc8a90e9a0164046c3ef0ae222d202cc8a906a21d3438b84250486025c30e86a50e5e08b443088ab0ae222d42908a9d16a208140ff884d10aa0a6c5018a790f4e22dc639808d1552066c3aa80a30fe61dbc02c8433017e1272121c4250486107c1d742498aea36e2121c5d51b7a0f443328248845b1ba402786eb0dda1bbc11688a3118222dc1738707117e17546de824b115e090c45a84c10bd215e46dc424b8baa36f438b862d112a050c124c6751b71090e37588c10e2e1bb437788b70486133c35f842513be22ec1f78cb10ffa282c2f086590751090e2ca80c8846718b444e422d8dde22dc376822d117e187c3128bc9117508b637788b70dd6230437685d5045a107445786231c8508b637588c10dda0eba114c6650cea122a018c3b1142e1f2442f82a50061089618780fd0621088e3768e2c830f129c0c3403386aa228c1a580331205073e3bf879f039d086643b8d3913bd082600c800f002e0f92103c38d1a8107d6111803883e322dc01089b483db1bdc66141e5843200e20f1cabf048d075e261866b0f7107262ba8577029106c61d6807e830f136c024416185c20ed4578406d8abe090403640d38dea105c4018827044a395a059cdb30071023e1588738810b142426a404b8c66150425386bd0d6615a42ba82b312ea136c348852f0092012c05080850b2e0eb2025c633012602cc2d3858f09f20592023cb9f128d0116578818706d1007e40184bd1082153c2474001882e14542e186ed0c4601140008203032e06c461e80d31036209400f834b104e1ed40258b8b0bf21d2c3d682a90e8e0f4c41b828b052619043464045882e14542e186ed0c4601140d885e501a6206c412882306960d5441387b50f4e05642488b8b0bf21d2c0f2876d045a1d1c1e9828d0fb23562022c4170a2a170c376862303fa011c022880710061e8c425860b06960d540ac4047882e14543a685c30c4620a4416882714f21e9c42585e108562bd4305874b0cbe0d5424e8775092101160fe84170a2a170c3768623171617e4154804515ea1f843d38a7910aa38c4305874b0e8e0d2c34687b1009501165c584170c461bb42e185f9055207f428a874d008a0d2c386884d02c229e432e85e0808b105c37685f90552011c28a804b008a1ebc1ef83dd011e068c2474161882e14542e186ed0c46212c42688551006209c53c87a7008e17e42f0842b1c62197c3ef81610ed1046620b848f09e612f408c877a8363145437683d501a506be2e1884b104e011c3a3829a835b196c32f87da832f188c0e44183914a26ac48f40458dda105c2fc82a9008e012c02287af097e023c0b0c4f1034622f20adc2ab054d056602584910ee61eba0aac5c3008e25e42fc82a90b0a1a3428788350b0e1f6a0a9c65f0cb6280c31183ef143e0d8a0a8c6ff0dfa24b20a1c6a10baa2c0209cc3850e2233ac68388b0825b0fbc29084dd10021ff43ce8a0b0fda2db410181fd0cbe0a24458818e80bf1cac09c812d0432017a09cc72b1a8e2b7a096cadf12a615c4293805f025a07b4545412d83f6254c1bc861d19ba087448341259b5212c202fcadf0ba215c402f85ec822728cc53c87a8813f07fc04f40ed8ac206c42d14039807223aa05dc6a514c2218a046c5e116da170452d40398e9a00e42b888f480731d343a5808d11d21d1c48088ff0072239c1a58577118603b41bc8dfd1c3203ac3df87ff0ad215d4513893f011623da046c74b011a23fc3a687470e5224040648591008602ea046c03911ce044c3ea884f06ae0d2c378874d0e961d1c39488ff1202023430a870d024a15a402141258a0e15c447a850d0a4223dc47885950cc2129c0438a7b0091023647f88fb0c6a2a042bb85690aea0e8c046893e8243040c33641138e9a044c16085690aea15c42bb893f0e8e2404090874b11fe010c34884a70d71048647a835712d61d1c48087190c7a230c160803911ce0e9c170834b0de223c409086690e5a02ec1d18b511096285c192822b043a36144ce8254824323c4290803911ce0b8437888ed10d223ec70886230e1a212c4268a170f92280c53c832509aa137415186c7097603a4268836103c609a2089c03911ce0e9c1a5874d0e961d1c39488ff12020294076837907b20de447a803911ce0e9c1ab834b0de215a42ba872b0aee24fc05d88c30746022c34888f70a1a12dc0898c6f0e7a1b5432b826103d2084c47d8b0d165e1c340c1884b0f9200c2089c5750ad224fc2c085b3087a2c7431c88f081db1d1c3a587290e9a15a4021872c81a718546648a8481830a6c3054067834209fa02ec4b70a820254033805d12f6059a05fc46d08d610ca05bc2f119d901de1158c33048100e601c82830259012e2fc85fd055208ca01cc04b05de)))) (q (q (ReplayFast.packedGroup 6 0x215c51982d90102237451086150e8e238c376816d0ad215d40a4874b0036022c10a88d9010e14340d788d082db232c1468ac08103232c02e834b0fce215c519872503f615a40e48bd715810176465874711c601744628b09118e232c010889f05ce0f346ae816d0d82136c0328a1d108a082c0ca8ac080bb232c3a688cb06a21f9c4268a0310ae28cc4258803099e1d1c47188c70dfe008444f86ed005213a428683ad01021504035807f1566238446e83cf0346136c674805d0141068e1dc81f703f613b2040c8cb0042227c4638029096e143447183510fce2134501884b10061bfc1e686ed119a21944688dd1090a10f40698bcd0346172c04084d6855f0a34124872d0dbe0aba06bc11501ae051a0a7c3cb029d009e5198a79004d0a7610a808684f715ac2bc818e84e322bc010898c83c7078c12e41cf84f60a7201ec0930186297401e8d08831f006416f40c789ca00ec657403987d60fbc4a9806b0a82114422185bd0c4220ac2d9831101aa00e44ad812f014234fc13f80c70dda127c00d861307e60fd42e1894f10ea063c425884d104e280c26b84b50d0e13ec11786fd0d1225920c7c70d068e241c2b48dc91bc209c44ba40398036289c501884d0e8625942bb88cb0072248437f8a29182d00e630f8157115213a41d6850d096e170c378894f10ea1c341a389070ad215d401c8e2912ea19741bc86a70c7a326c1f583ef07ea0fcc188895301aa3724185830d0a8201ac51381e104e211443fb880111620284413879d0316063c0cc868b00de073a188c3eb07de254c2a0806b06221e4214dc4e9075a143425b8875165e1c3406a884d0536280c4a984d50a8201ac3c883eb062316f422141898de20d340c443058e4e3514181c56912e90c0602788a910f21e0a17ec4bb01b6135a17bc9211256008445242df802e003c423427d896e170c1f780d31c45084e1f787c28073084c01c40bf817e00e20ebc1d7007100be13e802e80fb09f403e41f783ee00e216ecb9300710b5e624803880f701ec01c40b5816a00e2057c0af00710b564a8803885a319cc01c42cf9cc600e2166c47700710b1e17b8038858b16fc01c42c3884e00e2072c27d01c90b067098038857327d401c42b399ce00e2157caa7007108461088038855709f44b542a784fa0ae2137c26f00710a8e13e8b3480f301e401c4295852a00e2136c26d00710a861d0803884ef09f413b427584fa09d213cc27d04f10a7614e8038853f0a7c01c428d8cee00e2145c67d00710a0e1cb8038842f085c01c4221844200e211bc2cd007108561678038841f085401c41d9872a00e20d2c6fd0349026638e8370805b0ef4507401b805a22fc00d82a112360e4c04c40fb89660122016c963003600b4010891b137a0e4c07d41d3857e189a0abc0e30ab903fe0278353173e026e4ff8a8c8037258c3a689630036026a07dca7514862a44141409b805a246c2b889bd004222fc04cc4950519006e4b1802d123615c44de80210e8e22fc4ee83cd051613a400d82e702da1b0426d8065143a0b9c6ae86ff0632392c42282390ad2219c2668098803715c44de8963004222fc4a5874713ba0f34145850d0dde00b448d893506960b841d3809b132e03fc07d8e4b02ae006c3868569086d006e016891b1c960e9c170834b137a12dc28686ef004222fc425884d142e280c19381110f760bac1858c0b0035055e07d8e4b132e27546bd819d0e1a03544258313142e0bac1938493003503ee4cb820f007203ec4708897026e38e44ea8d7b03f61c344798153109903fe4b189350696008445f83cd051612dc016891b1296136c0ec81d301fe04dc71c89d503f62a742da846e81ff06ec4b183a705c20d2c37784e9005a246c07d88e106fe392c07f860b087a212c42b8581142e1f5c43f832515421b6411582c10626055c12a40ff8d421804078c6e31421026e4a58571137a258c3a389dd004222fc1e6828b126a0b841d3850d0dde13a4016891b041e01ac2a0809b09b6074c151816301fe03c4186801b046e223412a8a4d075a0acc1588caf088616e439e42a3929624d41d382e10696143437784e9004222fc016891b022204f419381370f8e285c3f1884b18b21c342c085db08dd026e2a0806b12c624d41a5802d12361e4431080c701fe044409e8d5500360c9c04d82d5157e285c3088b7a8517271c01485370dfa1654330873713e615d415f887f014201240d98621096503ee4b180fb117e00842bd89bc81f70a2c07d8298854300b44b1428b8516258a14cc963005a246a146ca7515a10a2e016891b0c062994141ce4b062d05b61738d1a818b0b940b680d7097e031440584f084e3176411b827103f109ae135803884ff00a449042738ad619fa134c3a715ad031e0b280c702cd084e34085690fd107a62e887290d22195c1ac875f042609d40f482ad0e7a16cc6b64261823e244212fc3fd195d093601089e509ae038c62888c4849712641f64249873a00e2121c8a90e9a050a060c0c1090d08b631285628287030438388be818301644608747115102365018c0480b32184397871700b215d42b8808d116a1994348808b163e050c35a8dab116e265425385b3033e02844578c6f0e7a0f1428586d511522294702861d0696030445d40b18946171202cc639115e02c402c88a4816318442bb889f0ae2) (q (ReplayFast.packedGroup 6 0x6400780171089024604886ed02be02fc30a828d0cea1964006815304021c344268a7902fa060c00c800f002e30a45338b6d10a1060e38b85910ad609845b6898a82fb00342b4807f8032003c00b818f07ca01fa0afc675001a15c42b481c50032003c00b850d02e21bf441941538122196405f80b18c2a02c205fc6750cde00342b4881081631bb466540918cea003438b80c90b220064007801707d20f9452d40218b620082000c0011021008638b80210cc21cec39e87630dfe1a14048871701922714283800d0ad215d40e4857103362174609818f096e0d2c2a083431316261c23c83c90b862042010c00d00b202c404a87170192141c00686a502a6133c01081430a8214dc4c585690aee15d40e4819b0032003c00b84b70c3a0fa405f89f30dfe09f4408835d07ad02fe00b80190e2e0ef46098343130e0ba405f839304ee05f20a9c00d02a614f40e24153801a09ec0e240b1943202c42b88152816328a438b80c90a0e003435284cf012200840a185410a6e262c4e285690aea07240cd8019001e005c609861d07560fa441f834b0e1a06bc408835d043a3192048c00d00b315d4181400d8e2e1a44332857101221cdc39e872d0daa195c1b680590b762c7c0a9800d0c72262a045c27112a5016633286910e2e024439b8577000e1cf439686d50cae0db46b186ff019215c41278049094e054c058898b00b2248430e808b12060d4466c408b8d221c5c04887370dfe02c4332872d019215c439782af03d224c4000c3ef0001016638b809101921a4433285710e7a1cb439b86d50cae0db40a980b11ac61bfc1278049094e01644c584170a16125c1e381b30aee001c04589c50c3a0eac0c1834b0e1a2cbc42a80d50f4e32ac0af4183920e024438b86910e7a199439687370daa195c1b68d630dfe093c02484a700b2262c2b88153078e06cc2bb8007019218f439782af03d22fc40a840598d221c5c332857101221cf439687370daa195c1b6815301621bfc064805905ee008419f895282a707344ac40918d22054a006c7170cca1ae40cf8b1f0c2218f40588425034a133c06487370e7a1cb436a86d90dfe29ec1bc865701220db414a82750aee04fc00681eb000e05a463282fb062603540a88b2f0696060c498892310de04b20a8c379129e21d4353812d12bd02c638b81a503de263c29080b102a2256a0f7c4a705f21c5c0d2819a834707c44ad40b18b22166438b81a502a635bc33a80b082a719942cc85b30b89054638b81a501921cdc0a8834b16a2215c4268a330aee066c00381530f9e244a0cdc5690aea35ba0a9c717055e29e406481a511121cbc26786650e5a07a44e1815316d905c61f383e50a0e143438d88328293059c0ae84f5197104ee37185eb080e3812098c04f18a90436220844904be33d2069c153024d029606a8a268113170c30a850d029e1bfc28b8a6f0e1e034c3fb40638402053c3a38963014a03ac1c680630112141c28e850d094e256c13f863900d6007416c844b0c2a170c1f5864481bb27fc57740898e8e03ac1c68063009e01ac0448aef0f7e27f43ff884d0e1a18543a2801d0a8220ac582895a8113060426782fb068e248413f84e90e8a01ac2a0807f075a18ec1208aed1132064c08640638402254c311852100c6248413f84e90426107c04440a5829e1d14018401d8a7201ac31c88950d2a107400e855711a502262e085c3147d02060758aee80fb15d42b48c610cfe1cb201bc387006d018e31185a480bb0e3470c401d8d2a007201bc38d03dd002600484e90a8201ac2278ab2806315dc003402d8c721e5a003c8cb000e029446b4023820603dc0838a6d15c90076318806b0202089c54140079196001c00e88c705de01743a3802d11c5007600e87e710ae28cc003835700ba232c0108081118a0b6401188dd05720e1c17f81fb110e1d2c62b40239196008400383570102231400e87e710ae28cc38e805d06561d1c4718b03051a0ea200ec01d118e0d2c465401d800e0bbc02e802d161d001e02e8149000e2314628887d00421d1c44f88e30d4200741a588c7048200a4173819309d23574508881903be082c4b981f90d360a8a00ec149000e2314628874711c6008444f83cd119201743f3884b142e007446386f1074e0b843a5832511c208ac15a8871078e017415a82b10692237431783a90e42095c32c806b03f623cc468401d8fce212c4018149000e2314628874711c6008444f887d00ba0b9c4e68095027609040148d5d026204a428686ef1032018c105807c800f052402e82fb000e23740b482b8800f052446482db05f60de402e88cd10ca232c0b480210e8e0d4444f88e30fce212c42b8a3300462bf406e81fb03fe066c00387950f5e00c44638241003a00da018c7c9142e0b6c02783a7064a08d40448031054a05c438a8360803b007411b8254832b1c4c440416d8d8a1c5422b85e48293232c02e83cd0e8e238c56080c90e5a1c9c2aa8e5080bb232c010889f00ba0de40a482ab1c3a083c71c82d71cb9052602e88cb00420d5c040828505ba2b0202ec8cb0e9a232c02e8ac081030e4c33c405d80ba199433a85690291017604088c51196133c3a388e300ba0d2c3f383cd0042227c376872d0ad215d40a4874b11c207a4045869111ba23641d68b0d0a1a06bc03f88d08103232c02e834b0fce) (ReplayFast.packedGroup 6 0x14e41d641d382b2074a136c1f304c1075e262821103ad01ee092826d00f605e41ba40ed81da098a139c2730e5909a65d3895a828309a40a0429f853e1b9a042c4b701090a7e0688372852f108c122814f0c1e030420f42958b02098a149c1f304c50a1608280f51085074e0a781d304c5050603f897481f319745b688230f4e0fbc30d8523082e2e6407c8141085d03e632e81c481df03e407788428503089c0504181841e09820b4c18102d107760c081dc84fb06042bf41db8302076a041c181010505fe0c0817e8217060408540078542001a0e8c1d1000d03e607c8006820b041400341d583aa001a13dc57b000d09de1cc800684e30e7c00340ef81de001a07ac0f5000d09a62be800682f305e4003417582ea001a0bbc177000d099e397834e829f1cdc0a742638e76053a130c739029d097e39e814e849b16640a742458d36053a11dc59f029d08de34e814e846b0efc0a742298782053a113c3c3029d08961e2814e843f166c0a742178b42053a109c69f029d083e34c814e83ff1a440a741f78baa053a0f9c3bd029d07c6350814e83df1c7c0a741e98dfa053a0ecc6ff029d0736391814e82ab14c451c41199b9e0462002c61702a9000e0018004833b14840ce4035809e00d201ec2d300790036292800c803f1bd400f40af846e02ba0c4c519031104560d08304818b0454062406d82be01b20e4cabd0d8506fe31a81be838b142c56c41b1898a20ea0b7c03302dd00b6169802c80f70bd403d41af8c6a226a0d2c6f90ec1067e2a0870a833718bc3904199821e0a5a0cbc21505a1030e16980c2827b1c6409e4191820e39aa0c5c21f10b1061e1738a0e82fb0d540be4183821e25620b8c6df044a03f408180f7020e22a4421817d0e2e05c20bec34d124105c636986db04722d041b78d6482df241c1a3827e8033241c00c895a827b19a46ff40cd827a03345e840398b8600e464d41618002006a0afc653005105662c8814e82a71d2c3a6800113a9050e0c5819100e222c205ac0e3038e064203cc093016a01e410b829e80670d440194139814e126a096c00101a504960ec8006823f0e44003410f81a61d3400040d38e96006a064c06908a103062ca814e81571aac3bd875704ce0b944c1409b824a1aca043c6970576182203fc56d000d009e42b80271099014e12286068097026c59540458c461d9a000c5690001008613282670fd50006000814f045215c40104025847607e2010c001029e17d401087190e5a18bc01240378a42280c53c80d2804b012c000814f004200dc45c8747004a254c311868f0eee1a9435a82ad052a01141c98275147a29fc34a841e80970084000814f0cde108400985750ae217d401b8e04804300040a7802100a61d1c33781a10e5a0de4000814f0bea17442bb80070ae2256448380eb00fe012c047407f818221e429287d080a70084000814f0ce217d2010c57100a600842538001029e1a943a38c01015600040a7811f0e8e21d44a780250b86185415786eb0c7a1c6439686a718a2043c292807f12b614d4071872d06f215dc2538001029e021c31c8a7d0d6606643428597021a012420a81bb0bf220bc41487cd0f3a280c0c8824d188a01cc03780710d9e04e41db877a80ff038c3888875129e170c37584b718f21fdc3fe884114160b94171807f017e05bc064407f896e1c441f983f5025a01fa087c1430362150404382cb14fa165c0c340bf90ea253c2e1861515261784056c203060d014e000814f0d4a15c4012861500a602b4332829d004102b601084a70002053c2458675015718e40874053917201160a780250e8e014c48340218002053c2fa8001029e20f431e86650e3215c401288b90e8e253c43a895307de14840558907055e1cb41bc86a718a2054438880d501c603a406d814302a6256c13f806304d20b8405f82cb0d26206c4128823103e1ae43e487b5092e011409c80ad00420a0423841538e220fbc2e184b71932326c26a81fd0cbe0c1c3fb812d916203262c58552815700040a7852107de170c3758577000e03ac26e87f70ffa280c41387a3141621343f68d5306021c340ff813f068e056420b827e80c7136c29b8aae80a7053c37580630402030443c8034804b1d1c4af402185c20ed40b080ad00420fbc1498053004a04e4055847080a703a4096402187de1c44140865f0272008407480530eb502fe1f785c305c21c4429086eb0fda065c5b681fd0502197c0b087cb0ff61e846358820812303ac1a389ef13fe2d42047c66508ba17441eb407f87de0fcc1fa83da806f129c316852e806b149454680e715fd00861b08ceb04c600d200cc2010dde14641a982c9002f27e42b28036801b038c1a9838d03e500062ba809107a200342b4802112ea063c00b8019001e0f8c1f280010b3216cc38b809100fe023c7368c290ae221742ca8d6f096e14342c083e90c3a09f421e88110792394a047c699011e1ae203fc0010b6602442cc87330b89000600685690e2e15c44ba80c9017e1bfc37e8c130336000403f8c288003217428681c9096e0d0c4c382af0032003c00b83e90792000205fc717019200342b480910ae221740078019002e0f941f483e307ce25d40c780210e6e05c427d86990336061c26d8c290092187413e86ad0bd62042048c00d00b219d4006871701220d441a580330ad2))) (q (q (ReplayFast.packedGroup 6 0x1263a480108033001c394807b05de07cc024826f00320dcc33f8079013906761fa8205150905e60ea81d1014105de1248e2882eb1d34008407982ee01e422c41638e5a15ac6004127843e0272092c79d028502f60fb8113017a053a089c1f105c503ee0fb862d17bd03e607a832e81e307dc119404983e60122021c0070e5a01fc02140cf83fe09840a782250b4503264b186651802173c51b40c795be07fc130814f044a1812051c5070a2209a2026cc510e52258c3cd872c809305e41b940398072054a008c12d002100fe3428076803304940ba826b014100462b8803f02a6013400880310306000400d861f1152076439480190182098c0f9893901fe241c17382b5057e0894050868501c6149402c85690c7a091432686510dda054410c85e712a612d46f0853500d212a426b80490fee29ec41380a28033054c0268011007e00c40c188a901c6256c37788a90002006c32e861f00320b9c39481d900b2289c3fb8803104e031c0a786850c9a01dc373833d019e2922063c2e700ca12dc377861f0cba14942c0824d0b62316465680a10222105438085c301f2326c4a983eb019101f61128c1a80cb076411e403f8ae2060c000801b007e00c2020c201036900fe0a980111152038c30f818f12421bc4546884d1406013432e852514f230d41fa83f3007e254c0208b2f12b5010639489210a6a0ad406081e901c61494378861f151a215c3b58117109a280c425882710ea016406c8c45066618f412283e103861a2c020403f833a038c01840118ae2004201cc61f0035004603e854100d600440ec802909d200e448382e71c1a35746f08843195e2bb411c8b41075a34cc19c403983060044014850d096e076403e81530002006c30f804d0cba1ca41a1820100620e340758039007e0cfc131856703e62bca01fc0290a82160412684ef0222188401f822709b500e640581131009004603e81530002006c30f804d0cba1ca4008818312420d1c4838e290726031c4ad84b70a1a01941d6803880cb1ca40f881c503061ca403e801112420d1c4838e290726031c4ad850d02a6000400d861f009a19741a1824d024e019440285c101e229e42f181fb1c7101f60a980010036187c026865d03060d0c4a9807d005200c407d890705ce38a46ae8393039a061c12081ef02c6089c22982791bc207e442141cd8a4210a207dc2010a7501f64a981530002006c30f804d0cba1ca4008818312420d1c4838e29072603ec4ad807d03e2058c032824d038b053c122805880cb07c471480cd038a084c12284db014209e4032815d1b920c341858024838b07c413081df05760f1a0b1c4b70a420fbc2e08c9a81f7000439481e9018214dc15a82630aea0afc12789f301f5020606081e9039a0ad417a826280fb071418f83f88023060c1a1804d02a60044014850d000200c400d865d0c3e01f438689531096215c4018a330102058c48340119242060c1a1804d02a61ca4000801b0cba187c018807d12a600444838e290726031c4ad850d0e1a212c4018163824e000400d861f0e520d0c02c829b03e209140a74127896e01ac2a08581195a13bc20a81110c42058c2dc8a2e818f07a406082b504c60afc12783c703661882008c38d040202042e380110f6e1ef42868631142e282c4ad8c41065501f6116884d140629e4093404d809a15c40c1404d866a241c026803303b221e4181872902a601f44a980c704c6067c1128280818f0cd4483804d10f2054c019830300fa254c1a280eb0a1a013c2c0806b0a8216d42d98c9f0f221054063844280fb0cd4483834501d6076439484250112090414b8058809b15c419a8907009e054c000801b0c3e060c02688a90a4a1c3442b8a33068a011c141807c809b0cd448381530002006c30f8345009a336413f404d866a241c1a280eb009e054c000801b0c3e1ca41a4895b03d2030415a82630d0a0afc02c82450b8606744a9819f01420bdc114841515e617e461f804c86930cd4483804f02a6000400d861f0a1a1c3442b8a331c320de403e4345800e01f2183c19118f6076464380f7108508f611e830686871bbc378827e8557090415542d583ee0b5219fc1d9029e098c0cf8213067708940504339844e1144050430583b2073413681f3060a0dda19bc2e701122dd469a4335849201f2199c857109a1dac501814709ae04445744331846e0b22197c105108d07be0f881ef052d09b60e6826c80f7073403d42f5857e08a40504181839a08d40c0426f83e609ba03dc2f500f50cae29a80c107fd0c9e11787808097013c025414580a20512191c34d0de2146408d870d14360ca218bc6e704c207fc234431183b207cc19d4307844e0ce2182c0e5067105d60e6822902e909ae0e6823504d505d6092817506e50c0e0b7887885ff00043a1801a85f313842048a9f1b410bde29b824d1c3d0b963f588b10e2a33aa15bc1ff0cad0a9e17582e90dbe1b6413a82a7056e0982171c1f704c109ae135837085bf132436583e685af082c73042d389ca34c2168c6230a4200dc52f42c983b2089c130415382a6257a15ac0c103d2053a136c1d904d90626170818884330b9c5e0403380662eca0c7c17d11520d2c452409d831e25d201fc03f1af1004e00082190cde004c04e868f01350ac63a182ad8e8a0582155c1f709a50a9604889528543) (ReplayFast.packedGroup 6 0x7a426086e715be1cac3268261029e1ad40db8a7c8007006c0ba81530032005c43a8425003a22a4008852b004e241c39481c70c72133c071800303b20b9c032802f12b615141d68a27021a38043fd8497014220542d78225052900be173806503b21ca431c817500fa29f40b980a105ae378406186490bcd000e45480e30dda18540e3852b129e21d4490818f02ae1c34531884b10ae213442a885307e60fd4413876b1406205c0a6811705fa135c62286cf005e1d543ed81fd045e000a017c76f101e016c2c680a90b5d009e376861504020d4c1c6870d0096009a00ec01b0c7205d4035801d005e07c40fb8049033628f46e481f10e522ac40898041078d00be0ba801d00d6006c00b80110e5200e401781d9007a00a2017c017002205d400e801b0072060c0178e290d4e0de41a18153129e21d400c892100d201dc4ad80790cbe196c01a81fd04060a242ef88b1010a1e640c64035803600740a980110032005c0ba8875129e0d0c71483790d4e00bc01c8183124201a403b895b00f2196c32f84b705c2170c0358639006a1fdc40087fd10821e74505871515261d941fa83270eae036c0a140358cb6197c17086150b860bf4513808501d20fac01a8497094209f42a681ad0fd620d4132822f1a5a1de43e28829102617ec2d785f709d60cb203cc4b705c218542e1806b0c72326c1f9807903f607f440e825b0596091c175831301aa02943fb8801032a049203cc5c30c2a326c1fa83f305c22bec40d8823032a21043ff871505fa01ea03bc72900d618e40f4807700f206a40d5826280f329f40ee809503c501a60ba8e290d4e2484170818300d2005c008802f02a618541a1806b129e21d400c81bb00ee256c03c865f0cb616b403f81fd0406177c1b18085100a1fdc0d28c590f920c74172407f896e0b840a986150b86253c43a807f02ba044457b88050fc6280c3c2836305fa1c541fa87eb04ca08bc0f3407f896e0b840a986150b86253c43a8dc9014a07843fb87fd1006210450581a515260fd40b64079896e0b8430a85c300d618e464d83eb07e60fd401a84a100f207ec0fe881d04b60b2c358822b048e0bac13e83130aaa029412f87f7074a285c3e48195065a0474172407983762bec40d88230b5a200c3ff8c59014a2fa203bc06b0a72059c0b28dc9025e2b2a01cc06b0036040c090853f0ad6069c600803880d300440ba802f1c521a9c394834300d6253c43a80170032054c2678077124209fc0ec803d85ce01a42748d5d00ca0eb43a9803d025226cc50e40778c2a1c344268a0305fa133c425806b0c720b8403b80790cbe196c1b183eb0bbe0fd401a84a104fa153403dc3270fd501e630a870d10aa205c4268a791096209c50b85c300d604fc57d85e103f607f410183eb04b61d5401a822b0f0e125c2fe8329024613ac2d7407785c21854386884d14060bf453c884b142e01ac31c81cb00ee2bec0fd81fd0406096c3ab822b07660c9203bc1cb0382133c426884b0cbe196c1b183eb0bbe0fd401a84a104fa15343bd87eb04621e02017c06b0a0e1474288818312b6040c52784c1034e028c095840115960f8a00ec01b00221ca401781f1003a02f2017c01b0e5205d4483806b002e006403b8303006613a40ec83ad00f2098c130820f03fe00bc049823b140225d417781690e4d01de0ba81530c2a005c00c8907071a08041a1842510ea004403b827f0a223364013870c80ef054c008801902ea241c00b86150e52080416c85c712c2147428887bd0306256c505816303d21304549816908020fac56f80a31c4e03cc232404983e20b9c35d8a0f00ca08942c9403f831e0b9c032803e808f1ca41058309062d01060d981a902b900e606181dc806b112c1508444802f00440ba8017120e1d240264017802201240ba88a90a5600640a9804f04020d4c01a89630072197400b83ce806b00d413d8182806b22a41a982010e52191c4a98041124200d40fb8113005a0b2419d403586a6185401a404191520d4c100864712a6039c29587290082011c28f81f103ee03ec4ad814f112a049a024c175009209c4714404984f605d40088d8b0306054c00c8175120e08040088049124209fc274807712a6107c2a18d35055501de0ec81750e520064035806901de01dc1d6807904c2083c0bc854b005d01e600c8225044e00ba03bc113044a2522034c23905e234cc56540498a3a08041a18729068e191c4a98639008e07c40fb8113003a00b40a7895b0b0206dc0508235010e1f4c49c4047868e080439486150162337432c8a06807f076435d818700d20cea00cc0110e9a00440a9804900360abc146890705aa013c30a803f115221e429581091096215c4138a330ed601e449081d90032011c53582ef03e609b4088868500ee0d0200cc8a90c2a013c43c8109109a29e4501852b129e21d43948007003209cc49c81830332050416d8565033a311472280d9013d01e60088153009201e201fc01b055e241c1468a610e5201e4490827f03b213a403d803f018e060a01fc2d50c2a013c6b380eb0fee0224413895300d618e405d803f04b901ee0ec8729028201fc067407980360a3416a82af120e2984394831900f201ec0c182cd0ad615e456f81ff01761ae4258809313e6098412f81e90b4501ee1a38615009e1474075870d140e1f0203cc7290085)) (q (ReplayFast.packedGroup 6 0x1d2c48340c98202032207cc0bd05fd03d607c828481e30bb407a82ce819307c405280c1083a04340de40bd8e8a02f200fc0eb0a3a0e343a4801f019102f605e80131b1902f63a480d703e2029400d80f1017902ae0f882130155029e01580a681ef035c07b40ab847e02aa025c3e3009503de02380510b9901562b8874900aa004c00d405580aa15ac082405f80be2482017c02f0035006608380f70031045e31d806c80070be4001411583ae000a009c0130005044e21d8002821b0b7c001408f811e000a084c13b000504164be800281fb04f400140fb82be000a079cbd7000503be08a80028013002400140ed83ca000a074c21100050386145800281bf0ae400140dd8566000a06dc2c1000501b6036800280eb01d400140b7816e000a06cc1af0005019e033800280ab0154001405f80be000a06bc1a1000503560df8002819f19c400140cb826e000a064c7d10005031e1fd8002818b17fc00140bf8d96000a05dc9af000502e62528002816315cc00140ad8a5a000a055c9bb000502a64fb8002814f221c00140a58842000a051c6a30005027e4f080028137062c00140978f16000a049c197000502261638002810f28540014085858a000a03fc2c3000501f6702800280f7373400140799b0a000a03bcd4f000501ce46a800280d30f24001401f803e2b7202bc893000501463348002809717bc0014049841a000a023c67b000501162028002808317ac001403f8bda000a01ec5f1000500e62f98002806f174c00140358ba2000a019c1f5000500be31a8002805b19bc001402b843a000a013c6370005008e18486e6803f1774001401d8442041418a40198046210a00bc177120d000e00b87430005005e0b08745000500460f88423048a181a002c2e107661eaa001c0110e9205d4001801b03ee18bc0f88729003e044a001c17502a6006400b800312a6007401389071152006c00885270c46253c43a85c30dda00ac394802f0306058c35380050cb2197c32d8adf03fe0084016895b0a92105c06281c9036203f40838307108624840f0811b05c2222c3f5402d803605d40a980110032005c00189530c46001432c801d115200bc0c18027120e1ca42bc8adf03fe026c0108163072607a42608261029e1b9c0db85d90b8a032c25889f3032231ec1b58752800b05d40a98019002e000c4a9801d004e241c00886230a4e1bb439488a9005e060c0b186a70b8600ac04b81c7129e00b44ad8417018a092c56f863d0066206c4118803104e1e9c5c582230a520aa400281188067149c31185c312b6105c125887515f617840fd81fd0fca0c1c3ef8583031e10f2016c027120e006c394816307261bb445481e9005a209453c876b109a1e0c0c782e700fa29f40198c7b1bc204d466d8a51043e05fa019c2e701aa03f40658239151e09540888144805b13040f4801b0e52058c57d81fb005a2484173821918f6032c2ec8ade805b188c2e18afb03fa1a9c01586ed129e0d34170870d1096215c50b88270ed600b406a814d028e015c314815b0f5500be2e18d3d07de20043fe879d14161fb42f08289050e02d2013c8a910f2038406e8300803b006c0ba8729003a044c0f8862f03ee007e0a781b714fa1ad42aa8c00803b006c00881750006254c29381530c46005c00c8729003a060c0b1802702060e4c55e802f12b6007c32c857915be07fc04d80211aba0c4c2078de104a2094c35c84b1012602e42318a1d13e6097a010c6e3054e195a00fc1030d4e0de41a185270c46253c43a802d103629e4413884d17160114115801f1242076463d81931bc1007e4138b8b10061f242e1841704960b8400f831f063613c427986c7097e16ac1b08c3b07e20082016c72915f607ec0168312805f1ca43c7802d8dc60a9c56f872b056d009e1bc890702d2080466e892103b20c8417781f301da0c1200ec1750686000c4a98875002e00640088153099e0b4400e8e29004e248413f84e90a860cda013c6a706f2253c0a98875006e1f8441483ef0b86149c31182e1004e197c32d815101d2036c01680ad017e1fac193881a805b12e463587150da1009e1f785c316da326c40d88251046207c36384b909761f243da87ff16ca03a4016802106ce0d84013818502d6056c0fe828f027202aa016c073093211c2013c291030a0d9a00ec90702de03ac0448032800700443a4815302ea005c00c8011003600744548003004e00fc00d81f703e218e43948113005a053c1d281b70b0229f405086b5044e08d415d8c01124224e4306856b05c2256c63e8182804f07dc0f888a90a56241c1008353071a243c3948051022600b40a781b703360282001c17502a6006400b8875084a007445480110a56009c483801b0e52000c0c18163006a0764173802f02660c1c0648065008e030c19d403582ea054c00c801710ea109400e88a9002214ac013890700361ca4001818302c61a9c1bc86ed0c2a170c0e38921031e0b84386884b10ae1dac01c895b03d2130429881ed045600f41848034807b07a431c825b04ae014453e814b042e04440aa40398dda054c29586150e1a212c50b8c6310ae1dac41382e10b86071c08d81890a260c8c06b814b02b6037c117856f00de029c0548855102e213453c88570f6a1e740e3852b10ea054c0c685af0aa20d6c05f828f0cbe0fda01ac7290c72) (ReplayFast.packedGroup 6 0x2874b000a1a9400080030022004c00e884309d2002406b82b103b202dc01e800c800b000400180110036004c015802f002a044c02540038002000c00380d280070004003801b01ae00ac009800500120ac42ba88a112ea00d40288079007e009c16980031aae0c4c0078021046e007c00c80230016098c0d980cc801300046c680078026001c0898068800b0004157801b0e96000417d8004800300043a58008800b005c00240238292001200fc0630009007601480048033136c002401581b20012003c00501aa001a009c0cb0009004610d8004801f0184002400380061032006c0030999002e0ae80048013000c48380010d4a035c004800b001a0c0c3fa84e900621d0c0ec80ef0aea00f40b4800f05de1b9c0688304801b001c006800b120e000430c803119b2001c0068005120e00241c6800b0002256c13f809112a61d0c07780c102d2067c0404009800e000c002800d01ae241c00086ed01c203b4005803101d6004418187f50a1a00244a98743082e15d402c8a2700f20cc43fb840d05a6136c401806110d50026002802700ee0022008c005000e003401880eb01da038406b86190e5a0de402c8b2f011209fc01382a480171d24000c0050016035c00d802d00021d343968011002a00bc00c812905e60ab4009831102d10066003800d005e002c06b801b005a00043a689070e5a0de400880150fea248416c87450026081c00f816912b61b540c082a5000a030c29c8bf3042e0282009c0d7005a1cb413b8141006a07fc15b86b5059609d2005c01b0022005400582dd01ae010c0168001005e02140768215012603cc23d86b5015e004c1078083039d004600d80010e9a241c00c8921000600140168001005e00a406c801109d2210c00e854300c202ec08486d5156900660018007001a035c016872d06f20044047895301220502008c02d0136044c421804900f500360c180038ae21d340028003020638a404b805e80071d243a6800d0e8a000a006c2990e9a01140124005801a04b4002400d8e9a001615888a9000a1a94006887902fa241c0ec809705ce00ac00c874901ae15d401e803912ea009c6988078801b001c00286190d4a1bb445482b1002200cc00680370306149454680e3109a280c06b80ef0aea00ec01e8975001e137426b83eb096a008c03c403b800e00143768619115200dc0c18a8d00661494071884d0562280c0f48a25034500e62ba80d7007a03dc007803e801b001c0198011000a186437688a9120e00e42b8800d030500e600389070066001430c88a9006e060c07f80db127100de0088570806700c4008c749000b258c0008005115205f443c89070562076400c8963005e004417380650056025c0ed802d017200e404380b10076028413e8843044a15542ad81b88033025c099801902e202da008c02b05ce0c3c067809700660042002c161000e258c15888a9006e01040c18047005a035c07181c70a4a1bb443a894f005e0134015872d007201dc05883790d4e0fac13e8a6914c615543fb88010c3a053c1318a170ed61e744a9820f029a02d406180a100e201bc112805b12421dc4002404d800e01040c182b1115200dc02380e30a4a258c376890702160e3400f800d01ae00b43968b8f0daa1b84371861d02d21e344a9818114d6030c04d80a1022205ec0894047805e01342928963120e039c06b802d0e5a05041bc8035018d010601b82b10007258c06b81630ad6017c56f81d9000607fc198807904da03f40f58274804b0a3406b80410ad6076456f8003006a04540128056806f001c01b8963051a22a4042804707d6060c29280e3009e0a74045808d09b9013e071828d14d2200415780b31466241c5cf8938808f03b401780dd011215ac04e403781ae010a019c0f5023e00dc11c82d7054607e2008c03310fa0042009c0070d4a00bc1468085042a024c35a847304ce004c04a8259087e12c2022c0070d4a00bc1468093010a03b410a807f008a03cc35a84b1012a099a020c0d70d4a017c0b1403d800e119c0e940138026001a00ec07d08f60102009c2bd04cd004607886e3006e00741f4400f8db61b8c01a85cc800f003c003805300b9001e007805300aa003c31d810f0486060c4838525009e21e400380110116004c00d8625045a03fc426893914060bbc03384b513c9004602a810f120e001c43c818301ae003c31d80a50c6202b406f801f048200f400880ef12ea05a40ac8292807b01540878907000e037c052818310f2007c17f4007801e18ec036800f0c76029431880ad000e0ac401e806b048202a405f8011008e082413c806709960f9c03981f880d718c406b863b00aa029417781f304ee0a7c04c889d01ca028a003c0d701c2001c396405d85ce18ec1208117012e028c617405381f601ac0624047817e33ca01ec63b014a084c029402585e603a401e400f817a017405280df0056029c04f804700a203e40f880ab019209e4012807507c615a4007407581ae31dc03a402580560294175802481930ba42b480f680bb02f407c87f50062037c02a80010036060c09880c90202041442b8a3300ba1c22082c0010036060c116874b12a50326000801b0e12032401880df00aa000400d8183020203ac02e87bf0ffe289c0008d8e8203))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483656 : (runProg 6 (evenMask 217) (s2483656,get4 s2483656 0) p2483656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h96 h110 h122 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2483656 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,Z882,Z1753,Z2620⟩,⟨⟨Z293,Z3919,Z293,Z293⟩,Z1083,(R u110 (R u101 Z1939 101) 110),(R u126 Z2799 126)⟩,⟨⟨Z481,Z4016,Z481,Z481⟩,(R Z1311 u58 58),Z2220,(R u121 Z3039 121)⟩,⟨⟨Z652,Z4095,Z652,Z652⟩,Z1505,Z2382,Z3388⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,Z1814,Z2659⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3941,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1132 7),Z2049,Z2855⟩,⟨⟨Z514,(R Z4035 u96 96),Z514,Z514⟩,Z1358,(R u60 Z2237 60),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z722 7),Z4117,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u126 Z1546 126),Z2427,Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z952 84),Z1865,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z389 1),Z3959,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R u121 Z2093 121),(R u57 Z2921 57)⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,Z1393,Z2267,Z3263⟩,⟨⟨Z762,Z4140,Z762,Z762⟩,Z1595,Z2488,Z3570⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3895,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1023,(R u101 Z1896 101),(R Z2777 u62 62)⟩,⟨⟨Z452,Z3976,Z452,Z452⟩,(R u57 Z1248 57),(R u110 Z2148 110),(R u121 Z2942 121)⟩,⟨⟨(R Z595 u92 92),(R Z4074 u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1469,(R u101 Z2317 101),Z3331⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z891 84),Z1758,Z2643⟩,⟨⟨(R u7 Z314 7),Z3923,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1095,(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨Z487,Z4021,Z487,Z487⟩,Z1319,Z2224,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z673,Z4103,Z673,Z673⟩,Z1512,Z2392,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R u1 Z45 1),(R u1 Z45 1)⟩,Z915,Z1834,Z2676⟩,⟨⟨(R u7 Z341 7),(R Z3945 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),Z2055,(R u64 Z2867 64)⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,Z1365,Z2241,(R u126 (R u110 Z3194 110) 126)⟩,⟨⟨(R u71 Z739 71),Z4121,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1555,Z2435,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z997 84),Z1869,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z418 65),Z3964,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1212,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨Z570,Z4060,Z570,Z570⟩,Z1400,(R Z2274 u124 124),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,(R Z1603 u96 96),(R u57 Z2499 57),Z3589⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3901,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R u126 Z2784 126)⟩,⟨⟨Z458,Z4001,Z458,Z458⟩,(R u121 Z1268 121),Z2170,Z2999⟩,⟨⟨Z599,Z4081,Z599,Z599⟩,Z1473,(R u126 (R u110 Z2358 110) 126),Z3338⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),Z2577,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1762,Z2647⟩,⟨⟨(R u71 Z319 71),Z3927,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1101,(R u101 (R u71 Z1997 71) 101),Z2834⟩,⟨⟨Z493,Z4025,Z493,Z493⟩,(R (R Z1337 u92 92) u122 122),(R u60 Z2229 60),(R u57 Z3118 57)⟩,⟨⟨(R Z678 u46 46),Z4107,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1532,Z2411,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z1843,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2059,Z2895⟩,⟨⟨Z529,Z4044,Z529,Z529⟩,Z1379,Z2251,Z3253⟩,⟨⟨(R u71 Z746 71),Z4130,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1564,(R u110 Z2462 110),Z3506⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R u84 Z1009 84),(R u37 Z1879 37),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z431 65),Z3968,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1224,Z2126,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z574,(R Z4066 u96 96),Z574,Z574⟩,(R u60 Z1407 60),(R u37 Z2291 37),Z3317⟩,⟨⟨Z785,Z4152,Z785,Z785⟩,(R u64 Z1616 64),(R u121 Z2519 121),Z3614⟩⟩,⟨⟨⟨Z264,Z3906,Z264,Z264⟩,Z1062,(R Z1931 u46 46),Z2791⟩,⟨⟨Z469,Z4005,Z469,Z469⟩,(R u121 Z1276 121),Z2194,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z621 u5 5),Z4086,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1495,(R u126 (R u110 Z2367 110) 126),Z3353⟩,⟨(R u65 Z849 65),Z1728,(R Z2592 u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z903 84),Z1787,(R u60 Z2652 60)⟩,⟨⟨(R u71 Z328 71),Z3932,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1121,Z2022,Z2841⟩,⟨⟨Z500,Z4029,Z500,Z500⟩,Z1341,(R u60 Z2233 60),(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨Z705,Z4113,Z705,Z705⟩,(R u126 Z1536 126),Z2418,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z945 84),Z1850,(R u84 Z2692 84)⟩,⟨⟨(R u71 Z369 71),Z3953,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R Z2909 u128 128)⟩,⟨⟨Z540,(R Z4050 u96 96),Z540,Z540⟩,(R Z1389 u92 92),Z2258,(R Z3259 u128 128)⟩,⟨⟨Z754,Z4134,Z754,Z754⟩,Z1590,Z2470,Z3564⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1019 84),(R u101 Z1890 101),Z2753⟩,⟨⟨Z444,Z3972,Z444,Z444⟩,(R u57 Z1239 57),(R Z2141 u58 58),(R u121 Z2938 121)⟩,⟨⟨Z585,(R Z4070 u96 96),Z585,Z585⟩,Z1459,(R u110 (R u101 Z2310 101) 110),Z3322⟩,⟨⟨Z802,Z4158,Z802,Z802⟩,Z1627,(R u121 Z2532 121),Z3620⟩⟩,⟨⟨⟨Z285,Z3914,Z285,Z285⟩,(R Z1073 u69 69),(R u101 Z1935 101),Z2795⟩,⟨⟨Z477,Z4010,Z477,Z477⟩,Z1282,Z2214,(R u57 Z3015 57)⟩,⟨⟨Z635,Z4090,Z635,Z635⟩,Z1500,(R u126 (R u110 Z2372 110) 126),Z3382⟩,⟨Z859,Z1735,Z2615,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R u1 Z10 1),(R u1 Z10 1)⟩,Z883,Z1754,Z2640⟩,⟨⟨(R Z295 u69 69),Z3920,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1088,(R u110 (R u101 Z1940 101) 110),Z2802⟩,⟨⟨Z482,Z4017,Z482,Z482⟩,(R Z1312 u58 58),Z2221,(R u121 Z3040 121)⟩,⟨⟨Z653,Z4096,Z653,Z653⟩,Z1506,Z2383,Z3390⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,Z1817,(R u60 Z2661 60)⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R u7 Z1135 7),Z2051,Z2858⟩,⟨⟨Z515,Z4036,Z515,Z515⟩,Z1362,Z2238,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z723 7),Z4118,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1547 u96 96),Z2430,Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,Z1866,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z398 1),Z3961,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R u121 Z2096 121),(R u57 Z2922 57)⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,Z1395,(R Z2270 u124 124),(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z769,Z4141,Z769,Z769⟩,Z1597,(R u57 Z2490 57),Z3572⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3896,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1025,(R u101 Z1898 101),Z2780⟩,⟨⟨Z453,Z3979,Z453,Z453⟩,(R u57 Z1253 57),Z2152,(R u121 Z2943 121)⟩,⟨⟨(R Z596 u92 92),(R Z4075 u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1470,(R u101 Z2320 101),Z3333⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z892 84),Z1759,Z2644⟩,⟨⟨(R u7 Z315 7),Z3924,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1097,(R u37 (R u7 Z1973 7) 37),Z2813⟩,⟨⟨Z489,Z4022,Z489,Z489⟩,Z1320,Z2225,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R Z675 u46 46),Z4104,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1514,Z2394,Z3432⟩⟩,⟨⟨⟨Z61,Z3789,Z61,Z61⟩,Z917,Z1839,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z344 7),Z3946,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1149 7),Z2056,Z2889⟩,⟨⟨Z523,Z4041,Z523,Z523⟩,Z1366,(R u60 Z2242 60),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨(R u71 Z740 71),Z4123,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1556,(R u64 Z2443 64),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1000 84),Z1870,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),(R Z3965 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1215 84),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z571,Z4061,Z571,Z571⟩,(R u60 Z1401 60),(R Z2275 u124 124),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z773,Z4147,Z773,Z773⟩,(R Z1604 u96 96),(R u57 Z2503 57),Z3593⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3902,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1051,(R u37 Z1908 37),Z2786⟩,⟨⟨Z459,(R Z4002 u96 96),Z459,Z459⟩,(R u121 Z1270 121),Z2188,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z602,Z4083,Z602,Z602⟩,Z1474,(R u126 (R u110 Z2361 110) 126),Z3339⟩,⟨(R u65 Z843 65),Z1712,(R Z2588 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,Z1763,Z2648⟩,⟨⟨(R u71 Z320 71),Z3928,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1102,(R u101 (R u71 Z1999 71) 101),Z2836⟩,⟨⟨Z496,Z4026,Z496,Z496⟩,(R (R Z1338 u92 92) u122 122),Z2230,(R u57 Z3123 57)⟩,⟨⟨(R u110 Z685 110),Z4108,(R u110 Z685 110),(R u110 Z685 110)⟩,(R u126 Z1533 126),Z2412,Z3439⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z938 u20 20),Z1844,Z2685⟩,⟨⟨(R u71 Z366 71),Z3950,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2060,(R Z2906 u128 128)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,Z1381,Z2253,Z3254⟩,⟨⟨(R u71 Z748 71),Z4131,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1565,(R u110 Z2463 110),Z3524⟩⟩,⟨⟨⟨Z154,Z3862,Z154,Z154⟩,(R u84 Z1012 84),(R u37 Z1880 37),(R u101 Z2745 101)⟩,⟨⟨Z436,Z3969,Z436,Z436⟩,(R u84 Z1227 84),Z2132,(R u121 Z2935 121)⟩,⟨⟨Z576,(R Z4067 u96 96),Z576,Z576⟩,(R u60 Z1410 60),(R Z2299 u46 46),Z3318⟩,⟨⟨Z791,Z4153,Z791,Z791⟩,(R u64 Z1619 64),(R u121 Z2523 121),Z3615⟩⟩,⟨⟨⟨Z267,Z3908,Z267,Z267⟩,Z1067,(R u101 Z1932 101),Z2792⟩,⟨⟨Z470,Z4007,Z470,Z470⟩,(R u121 Z1277 121),Z2195,(R u57 Z3010 57)⟩,⟨⟨Z626,Z4087,Z626,Z626⟩,Z1496,(R u110 Z2368 110),Z3357⟩,⟨(R u65 Z853 65),Z1729,(R Z2593 u122 122),Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3775,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z904 84),Z1791,Z2653⟩,⟨⟨(R u71 Z330 71),Z3937,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1123,Z2029,Z2843⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,Z1346,Z2234,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u7 Z713 7),Z4114,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1543,Z2420,Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z947 84),Z1851,(R Z2694 u124 124)⟩,⟨⟨(R u71 Z370 71),Z3954,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R Z2910 u128 128)⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,(R Z1390 u92 92),Z2260,(R Z3260 u128 128)⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,Z1591,(R u110 Z2472 110),Z3566⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1891 101),Z2760⟩,⟨⟨Z447,Z3973,Z447,Z447⟩,(R u57 Z1242 57),(R (R Z2142 u46 46) u58 58),(R u121 Z2939 121)⟩,⟨⟨Z587,(R Z4071 u96 96),Z587,Z587⟩,Z1461,(R u110 (R u101 Z2311 101) 110),Z3325⟩,⟨⟨(R Z807 u96 96),Z4161,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u37 (R u1 Z1666 1) 37),Z2537,Z3632⟩⟩,⟨⟨⟨Z287,Z3915,Z287,Z287⟩,(R Z1075 u69 69),(R u110 (R u101 Z1936 101) 110),(R u126 Z2796 126)⟩,⟨⟨Z478,Z4011,Z478,Z478⟩,Z1288,Z2217,(R u121 Z3036 121)⟩,⟨⟨Z637,Z4091,Z637,Z637⟩,Z1501,(R u126 (R u110 Z2374 110) 126),Z3384⟩,⟨Z864,Z1750,Z2616,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,Z1755,Z2641⟩,⟨⟨(R Z298 u69 69),Z3921,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1089,(R u101 Z1941 101),Z2806⟩,⟨⟨Z483,Z4018,Z483,Z483⟩,(R Z1313 u58 58),Z2222,(R u121 Z3041 121)⟩,⟨⟨Z657,Z4101,Z657,Z657⟩,Z1508,Z2385,Z3410⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R u1 Z43 1),(R u1 Z43 1)⟩,Z909,Z1818,(R u60 Z2664 60)⟩,⟨⟨(R u7 Z335 7),Z3943,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1141 7),Z2053,Z2859⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,Z1363,(R u60 Z2239 60),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z725 7),Z4119,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1553,Z2432,Z3483⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,Z1867,(R u37 Z2716 37)⟩,⟨⟨Z410,Z3962,Z410,Z410⟩,Z1196,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨Z568,Z4058,Z568,Z568⟩,Z1397,(R Z2272 u124 124),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z770,Z4142,Z770,Z770⟩,Z1598,(R u57 Z2493 57),Z3574⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3897,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1028,(R u101 Z1899 101),(R u126 Z2781 126)⟩,⟨⟨Z454,Z3999,Z454,Z454⟩,(R u57 Z1254 57),(R u110 Z2161 110),(R u121 Z2944 121)⟩,⟨⟨(R Z597 u92 92),(R Z4078 u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1471,(R u101 Z2322 101),Z3336⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z894 84),Z1760,Z2645⟩,⟨⟨(R u7 Z316 7),Z3925,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1098,(R u37 (R u7 Z1974 7) 37),Z2830⟩,⟨⟨Z491,Z4023,Z491,Z491⟩,Z1331,(R u60 Z2226 60),(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨(R Z676 u46 46),Z4105,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1517,Z2408,Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3791,(R u65 Z63 65),(R u65 Z63 65)⟩,Z930,Z1840,Z2679⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),Z2057,Z2891⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,Z1367,(R u60 Z2243 60),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4124,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1558,(R u64 Z2445 64),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1003 84),(R u37 Z1873 37),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z427 65),Z3966,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1220 84),Z2112,(R u57 Z2927 57)⟩,⟨⟨Z572,Z4064,Z572,Z572⟩,(R u60 Z1404 60),Z2276,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z777,Z4148,Z777,Z777⟩,(R u64 Z1610 64),(R u57 Z2506 57),Z3596⟩⟩,⟨⟨⟨Z189,Z3904,Z189,Z189⟩,Z1054,(R u37 Z1911 37),(R u126 Z2788 126)⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,(R u121 Z1271 121),Z2191,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,Z1475,(R u126 (R u110 Z2365 110) 126),Z3351⟩,⟨(R u65 Z845 65),Z1724,(R Z2589 u122 122),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z901 84),Z1765,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z321 71),Z3930,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1104,(R u101 (R u71 Z2000 71) 101),Z2837⟩,⟨⟨Z497,Z4027,Z497,Z497⟩,(R Z1339 u122 122),(R u60 Z2231 60),(R u57 Z3124 57)⟩,⟨⟨(R u110 Z694 110),Z4109,(R u110 Z694 110),(R u110 Z694 110)⟩,Z1534,Z2414,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z940 u20 20),Z1845,(R u84 Z2686 84)⟩,⟨⟨(R u71 Z367 71),Z3951,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),Z2064,(R Z2907 u128 128)⟩,⟨⟨Z535,Z4046,Z535,Z535⟩,Z1384,Z2254,Z3257⟩,⟨⟨(R u71 Z749 71),Z4132,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1566,(R u110 Z2465 110),Z3534⟩⟩,⟨⟨⟨Z156,Z3863,Z156,Z156⟩,(R (R u84 Z1017 84) u92 92),(R u37 (R Z1888 u5 5) 37),(R u101 Z2746 101)⟩,⟨⟨Z440,Z3970,Z440,Z440⟩,(R Z1232 u96 96),(R (R Z2138 u46 46) u58 58),(R u121 Z2936 121)⟩,⟨⟨Z581,(R Z4068 u96 96),Z581,Z581⟩,(R u60 Z1413 60),(R u110 (R u101 Z2304 101) 110),Z3319⟩,⟨⟨Z795,Z4154,Z795,Z795⟩,(R u64 Z1624 64),(R u121 Z2525 121),Z3616⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3909 u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1070 u69 69),(R u110 (R u101 Z1933 101) 110),(R u126 Z2793 126)⟩,⟨⟨Z472,Z4008,Z472,Z472⟩,(R u121 Z1279 121),Z2203,(R u57 Z3013 57)⟩,⟨⟨Z628,Z4088,Z628,Z628⟩,Z1498,(R u126 (R u110 Z2369 110) 126),Z3359⟩,⟨(R u65 Z854 65),Z1732,Z2594,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,(R u84 Z905 84),Z1799,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z331 71),Z3938,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,Z2035,Z2847⟩,⟨⟨Z509,Z4033,Z509,Z509⟩,Z1347,(R u60 Z2235 60),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u7 Z716 7),Z4115,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u126 Z1544 126),Z2421,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z948 84),Z1852,Z2700⟩,⟨⟨Z386,Z3955,Z386,Z386⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R Z2911 u128 128)⟩,⟨⟨Z545,Z4053,Z545,Z545⟩,(R Z1391 u92 92),Z2262,(R Z3261 u128 128)⟩,⟨⟨Z759,Z4136,Z759,Z759⟩,Z1592,(R u110 Z2476 110),Z3568⟩⟩,⟨⟨⟨Z178,Z3875,Z178,Z178⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1892 101),Z2766⟩,⟨⟨Z450,Z3974,Z450,Z450⟩,(R u57 Z1244 57),(R (R Z2143 u46 46) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R Z593 u92 92),(R Z4072 u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1463,(R u101 Z2313 101),Z3327⟩,⟨⟨(R Z808 u96 96),Z4164,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3651⟩⟩,⟨⟨⟨Z289,Z3916,Z289,Z289⟩,Z1076,(R u101 Z1937 101),(R u126 Z2797 126)⟩,⟨⟨Z479,Z4012,Z479,Z479⟩,Z1290,Z2218,(R u121 Z3037 121)⟩,⟨⟨(R Z647 u69 69),Z4092,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1502,(R u126 (R u110 Z2375 110) 126),Z3385⟩,⟨Z871,Z1751,Z2618,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z887 u20 20),Z1757,Z2642⟩,⟨⟨(R u7 Z306 7),Z3922,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1094,(R u37 (R u7 Z1962 7) 37),Z2807⟩,⟨⟨Z486,(R Z4019 u96 96),Z486,Z486⟩,(R Z1314 u58 58),Z2223,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z658,Z4102,Z658,Z658⟩,Z1511,Z2386,Z3424⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R u1 Z44 1),(R u1 Z44 1)⟩,Z910,Z1828,Z2674⟩,⟨⟨(R u7 Z340 7),Z3944,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),Z2054,Z2862⟩,⟨⟨Z520,Z4038,Z520,Z520⟩,Z1364,(R u60 Z2240 60),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z736 71),Z4120,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1554,Z2434,Z3485⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,Z1868,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z415 65),Z3963,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1209 84),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨Z569,Z4059,Z569,Z569⟩,(R u60 Z1398 60),(R Z2273 u124 124),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z771,Z4143,Z771,Z771⟩,(R Z1600 u96 96),(R u57 Z2497 57),Z3578⟩⟩,⟨⟨⟨Z185,Z3898,Z185,Z185⟩,Z1032,(R u101 Z1901 101),Z2783⟩,⟨⟨Z456,Z4000,Z456,Z456⟩,(R u121 Z1265 121),(R Z2167 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z598 u92 92),Z4080,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1472,(R u110 Z2356 110),Z3337⟩,⟨Z833,(R u101 (R u65 Z1703 65) 101),(R Z2567 u58 58),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,Z1761,Z2646⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3926,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1100,(R u101 (R u71 Z1988 71) 101),Z2833⟩,⟨⟨Z492,Z4024,Z492,Z492⟩,(R (R Z1336 u92 92) u122 122),Z2227,Z3105⟩,⟨⟨(R Z677 u46 46),Z4106,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1531,Z2409,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z1842,(R u84 Z2680 84)⟩,⟨⟨(R u71 Z364 71),Z3948,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),Z2058,Z2892⟩,⟨⟨Z526,Z4043,Z526,Z526⟩,Z1378,Z2250,Z3211⟩,⟨⟨(R u71 Z745 71),Z4125,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1559,(R Z2457 u46 46),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1008 84),(R u37 Z1876 37),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z428 65),Z3967,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1221 84),Z2117,(R u57 Z2928 57)⟩,⟨⟨Z573,(R Z4065 u96 96),Z573,Z573⟩,Z1406,(R u37 Z2290 37),(R u64 Z3284 64)⟩,⟨⟨Z783,Z4149,Z783,Z783⟩,(R u64 Z1613 64),(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨Z261,Z3905,Z261,Z261⟩,Z1058,(R u37 Z1912 37),(R u126 Z2790 126)⟩,⟨⟨Z467,Z4004,Z467,Z467⟩,(R u121 Z1274 121),Z2193,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,Z1477,(R u110 Z2366 110),Z3352⟩,⟨(R u65 Z847 65),Z1726,(R Z2591 u122 122),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z902 84),Z1773,Z2650⟩,⟨⟨(R u71 Z327 71),Z3931,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1120,Z2011,Z2839⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,(R (R Z1340 u92 92) u122 122),Z2232,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u110 Z696 110),Z4110,(R u110 Z696 110),(R u110 Z696 110)⟩,(R u126 Z1535 126),Z2415,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z944 84),Z1849,(R u84 Z2689 84)⟩,⟨⟨(R u71 Z368 71),Z3952,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),(R u57 Z2067 57),Z2908⟩,⟨⟨Z538,Z4049,Z538,Z538⟩,(R Z1388 u92 92),Z2256,(R Z3258 u128 128)⟩,⟨⟨(R u71 Z751 71),Z4133,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1568,Z2466,Z3563⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1889 101),Z2748⟩,⟨⟨Z441,Z3971,Z441,Z441⟩,Z1235,(R (R Z2140 u46 46) u58 58),(R u121 Z2937 121)⟩,⟨⟨Z583,(R Z4069 u96 96),Z583,Z583⟩,Z1447,(R u110 (R u101 Z2307 101) 110),Z3321⟩,⟨⟨Z797,Z4157,Z797,Z797⟩,(R u64 Z1625 64),(R u121 Z2529 121),Z3619⟩⟩,⟨⟨⟨Z284,(R Z3910 u96 96),Z284,Z284⟩,(R Z1072 u69 69),(R u101 Z1934 101),(R u126 Z2794 126)⟩,⟨⟨Z476,Z4009,Z476,Z476⟩,(R u121 Z1280 121),Z2207,(R u57 Z3014 57)⟩,⟨⟨Z631,Z4089,Z631,Z631⟩,Z1499,(R u126 (R u110 Z2371 110) 126),Z3375⟩,⟨(R u65 Z856 65),Z1734,Z2604,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z906 84),Z1813,(R u60 Z2658 60)⟩,⟨⟨(R u71 Z332 71),Z3939,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1128,Z2048,Z2850⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,Z1349,Z2236,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z720 7),Z4116,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 Z1545 126),Z2424,Z3472⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,(R u84 Z950 84),Z1857,(R u37 Z2703 37)⟩,⟨⟨Z387,Z3956,Z387,Z387⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R u57 Z2920 57)⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R Z1392 u92 92),Z2264,(R Z3262 u128 128)⟩,⟨⟨Z761,Z4139,Z761,Z761⟩,Z1594,(R Z2486 u128 128),Z3569⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3881,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1895 101),Z2772⟩,⟨⟨Z451,Z3975,Z451,Z451⟩,(R u57 Z1245 57),Z2145,(R u121 Z2941 121)⟩,⟨⟨Z594,(R Z4073 u96 96),Z594,Z594⟩,Z1468,(R u101 Z2316 101),Z3328⟩,⟨(R Z810 u96 96),(R u37 (R u1 Z1677 1) 37),Z2560,Z3652⟩⟩,⟨⟨⟨Z290,Z3917,Z290,Z290⟩,Z1080,(R u101 Z1938 101),Z2798⟩,⟨⟨Z480,Z4013,Z480,Z480⟩,(R Z1310 u58 58),Z2219,(R u121 Z3038 121)⟩,⟨⟨(R Z649 u69 69),Z4094,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1503,(R u110 Z2377 110),Z3386⟩,⟨Z873,Z1752,Z2619,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483656 ok2483656)
