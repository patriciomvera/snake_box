import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723570745373) (lf 9298240007367613317292) (lf 138548935098396)) (node (lf 963857191877664902) (lf 48933703852041) (lf 14093884494345342271550) (lf 123157785346106)) (node (lf 11476983971) (lf 122060287959238) (lf 3457353) (lf 11476983971)) (node (lf 62125695672337) (lf 105784551419033653416149022) (lf 3408255) (lf 62125695672337))) (node (node (lf 79791760605864921497911300) (lf 1564735) (lf 62129722695761) (lf 136350717116456)) (node (lf 972865490711117960) (lf 6241787981) (lf 3162371) (lf 136352864600136)) (node (lf 56628540153895) (lf 66526963769429) (lf 3424599) (lf 56628540153895)) (node (lf 3959873587) (lf 128658297356450) (lf 12482723847) (lf 3959873587))) (node (node (lf 1433735) (lf 1564849) (lf 8121147447) (lf 12080144436)) (node (lf 6375612447) (lf 1712209) (lf 3408153) (lf 131955623329876)) (node (lf 792726454291169416) (lf 123709622493337) (lf 3211631) (lf 792726454291169416)) (node (lf 34638307680279) (lf 62129454243881) (lf 16912539772) (lf 34638307680279))) (node (node (lf 46732801155093) (lf 125908377215173) (lf 8523833451) (lf 12214460470)) (node (lf 10805829789) (lf 12544200349672429731908) (lf 3211577) (lf 16107995248)) (node (lf 4228259887) (lf 68725987057749) (lf 3424633) (lf 4228259887)) (node (lf 8120606745) (lf 128108474212521) (lf 126454038577176) (lf 8120606745)))) (node (node (node (lf 4630683653) (lf 16980091067) (lf 69826572574823) (lf 100066832859176)) (node (lf 1677910037) (lf 99135754527527676485861384) (lf 17114800353) (lf 136351925076026)) (node (lf 29140078338053) (lf 122060220711062) (lf 3244363) (lf 29140078338053)) (node (lf 11879702697) (lf 53332690051153) (lf 3539327) (lf 11879702697))) (node (node (lf 110512261243017) (lf 69823216672815) (lf 13577312605488510795824) (lf 100067101294636)) (node (lf 120409073885339) (lf 14027432133) (lf 3350935) (lf 14362001487)) (node (lf 127004935774371) (lf 66526426865689) (lf 3318163) (lf 127004935774371)) (node (lf 11363464594523139899412) (lf 1892455) (lf 14227767303) (lf 11363464594523139899412))) (node (node (lf 3288604689) (lf 1548449) (lf 7986798679) (lf 116560312827956)) (node (lf 12819112095) (lf 53331750363153) (lf 3293467) (lf 15302574166)) (node (lf 1044931881915941000) (lf 136904298930377) (lf 3375473) (lf 1044931881915941000)) (node (lf 12752183462) (lf 66528037642313) (lf 94568200896536) (lf 12752183462))) (node (node (lf 117110136316053) (lf 56630687899719) (lf 1711436586065690716) (lf 15302311990)) (node (lf 10805813401) (lf 120960776315076) (lf 3309887) (lf 131956831289446)) (node (lf 7449600047) (lf 68725987057693) (lf 3539321) (lf 7449600047)) (node (lf 94905178124558541550665754) (lf 9150666052579048063176) (lf 139648178307096) (lf 94905178124558541550665754)))) (node (node (node (lf 581639) (lf 103916399599773) (lf 110620845065368920025317422) (lf 11274936360)) (node (lf 2214797321) (lf 8560262142083443769480) (lf 16980582641) (lf 15033172035)) (node (lf 125906229436579) (lf 66526426882133) (lf 3195219) (lf 125906229436579)) (node (lf 11879686289) (lf 12986944727638820388896) (lf 11274616839) (lf 11879686289))) (node (node (lf 112711552966797) (lf 12819325103) (lf 1007735) (lf 117659287601196)) (node (lf 33537319477269) (lf 663631) (lf 3547567) (lf 1867983)) (node (lf 127005875298467) (lf 66526426767385) (lf 3473761) (lf 127005875298467)) (node (lf 12148048020) (lf 13208400238713586106406) (lf 15033171975) (lf 12148048020))) (node (node (lf 10805715081) (lf 680003) (lf 8121147481) (lf 126455917625396)) (node (lf 14966841503) (lf 123709085524113) (lf 3227943) (lf 138552827412566)) (node (lf 102816082649251) (lf 8265118743802991411352) (lf 3482023) (lf 102816082649251)) (node (lf 3691421737) (lf 136904835916005) (lf 10201096216) (lf 3691421737))) (node (node (lf 1237015) (lf 127008023060679) (lf 1711436585126035516) (lf 138550679928886)) (node (lf 123705863905425) (lf 1761367) (lf 3211591) (lf 136355548954736)) (node (lf 12819226791) (lf 121510733455517) (lf 3391869) (lf 12819226791)) (node (lf 103366643761306) (lf 1925291) (lf 102265050841116) (lf 103366643761306)))) (node (node (node (lf 1630343) (lf 12684992669) (lf 62129856946281) (lf 123156577386536)) (node (lf 720660063086346376) (lf 1925325) (lf 2040049) (lf 117661166649416)) (node (lf 125906229502117) (lf 53332287348761) (lf 3473749) (lf 125906229502117)) (node (lf 3691421747) (lf 1876131) (lf 12080021511) (lf 3691421747))) (node (node (lf 1187975) (lf 12819292319) (lf 1666398940255895602) (lf 138550008840236)) (node (lf 6936696433977169445004) (lf 1712335) (lf 3244303) (lf 117661971955796)) (node (lf 1384489) (lf 123709622509721) (lf 3408231) (lf 1384489)) (node (lf 4228309043) (lf 1071984270166769830) (lf 15436144742) (lf 4228309043))) (node (node (lf 5570256915) (lf 11953832472922519257092) (lf 8523849851) (lf 139650057355316)) (node (lf 53328528777241) (lf 5704933395) (lf 3424565) (lf 131956428636256)) (node (lf 8707709976289488486564) (lf 53332555817045) (lf 3424627) (lf 8707709976289488486564)) (node (lf 8120623145) (lf 128108608430249) (lf 116558433779736) (lf 8120623145))) (node (node (lf 118208171548823) (lf 1646665) (lf 14093884496544902529118) (lf 12482895930)) (node (lf 2617548835) (lf 103367511432038939215052822) (lf 3342663) (lf 139654620758136)) (node (lf 1450033) (lf 53332690034775) (lf 3506557) (lf 1450033)) (node (lf 68723570860077) (lf 68727060930637) (lf 123155772080156) (lf 68723570860077))))) (node (node (node (node (lf 1335431) (lf 12685107381) (lf 1957999) (lf 139648446742556)) (node (lf 963870386419851398) (lf 99135754527527676485877828) (lf 17114718399) (lf 15302344762)) (node (lf 1368227) (lf 999917878962077846) (lf 3490121) (lf 1368227)) (node (lf 62125695639569) (lf 9371954918371161129118) (lf 3441023) (lf 62125695639569))) (node (node (lf 92919001391241) (lf 69823216705591) (lf 62129722499121) (lf 138549740404776)) (node (lf 10404368998033204142098) (lf 7315529805) (lf 3187075) (lf 138551887888456)) (node (lf 88858040197222780681601030) (lf 53332287332377) (lf 3473751) (lf 88858040197222780681601030)) (node (lf 1482805) (lf 15638241477) (lf 12483354682) (lf 1482805))) (node (node (lf 927837191354318982) (lf 1564833) (lf 8523800679) (lf 109963242962996)) (node (lf 6375596059) (lf 53331750395977) (lf 3490073) (lf 138552693194836)) (node (lf 1044931881915957412) (lf 136903762026697) (lf 3285391) (lf 1044931881915957412)) (node (lf 34638307581975) (lf 66527500755017) (lf 17046757502) (lf 34638307581975))) (node (node (lf 46732801187861) (lf 125358017413317) (lf 8523833435) (lf 116560447045686)) (node (lf 10805829785) (lf 12544200349672429731860) (lf 3277113) (lf 16644866168)) (node (lf 7449485359) (lf 53332555767837) (lf 3449251) (lf 7449485359)) (node (lf 8120508441) (lf 136905372803241) (lf 131951596797976) (lf 8120508441)))) (node (node (node (lf 73735) (lf 103916399665325) (lf 69826572574767) (lf 102265856147496)) (node (lf 2214797335) (lf 7969930299079227113608) (lf 2089209) (lf 138550948364346)) (node (lf 99517145063587) (lf 1777753) (lf 3342667) (lf 99517145063587)) (node (lf 16174686383) (lf 12986944728738600517712) (lf 10200743943) (lf 16174686383))) (node (node (lf 900803498022609030) (lf 69823216672799) (lf 13577312605488242360368) (lf 102266124582956)) (node (lf 119857371906203) (lf 14832738501) (lf 3416479) (lf 14362992726)) (node (lf 100617059377319) (lf 66526963769417) (lf 3375457) (lf 100617059377319)) (node (lf 103366241058964) (lf 61029942616135) (lf 14228185172) (lf 103366241058964))) (node (node (lf 5436088337) (lf 104466222547104) (lf 7986798647) (lf 117659824472116)) (node (lf 10671579287) (lf 62128917192721) (lf 3522845) (lf 126458199326806)) (node (lf 58827831877675) (lf 123709622395033) (lf 3408241) (lf 58827831877675)) (node (lf 12752183446) (lf 66528037642281) (lf 98966247473176) (lf 12752183446))) (node (node (lf 117110136348821) (lf 98530627489893313900199942) (lf 1711436586065690684) (lf 126456051843126)) (node (lf 10805813393) (lf 990910679573102740) (lf 3547567) (lf 136354877866086)) (node (lf 11879702695) (lf 68725718556749) (lf 3187075) (lf 11879702695)) (node (lf 855787295844155546) (lf 8855486620552901755048) (lf 92369446043676) (lf 855787295844155546)))) (node (node (node (lf 1122439) (lf 12685058221) (lf 9372026984762366017742) (lf 13892911144)) (node (lf 84628054144109948558278664) (lf 745549) (lf 2072825) (lf 1867843)) (node (lf 99517413531813) (lf 48934106603545) (lf 3375445) (lf 99517413531813)) (node (lf 11879653521) (lf 8302034753247350751392) (lf 11275395112) (lf 11879653521))) (node (node (lf 112161729937549) (lf 12819325087) (lf 974931) (lf 123156845821996)) (node (lf 51131384602653) (lf 647239) (lf 3178761) (lf 16107823216)) (node (lf 127005875364007) (lf 136903762043093) (lf 3490145) (lf 127005875364007)) (node (lf 103366241058964) (lf 108203214782563847118569510) (lf 15033491552) (lf 103366241058964))) (node (node (lf 11879456905) (lf 1613893) (lf 1693419988264484952) (lf 131953475846196)) (node (lf 1318945) (lf 8855446076609906966672) (lf 3522857) (lf 139652339056726)) (node (lf 1053944579064422562) (lf 9150593986187708924056) (lf 3506545) (lf 1053944579064422562)) (node (lf 3691421721) (lf 132506789404841) (lf 109961363914776) (lf 3691421721))) (node (node (lf 47832447000599) (lf 963883583378350214) (lf 139104060407996) (lf 139650191573046)) (node (lf 15100813465) (lf 103367511432038939215151174) (lf 3227975) (lf 138554572243056)) (node (lf 16040452263) (lf 139103053717709) (lf 3416479) (lf 16040452263)) (node (lf 1548349) (lf 1941613) (lf 109961632350236) (lf 1548349)))) (node (node (node (lf 1122313) (lf 16980091053) (lf 62129856946257) (lf 15302197288)) (node (lf 972865490711134356) (lf 1925339) (lf 2040033) (lf 15302459464)) (node (lf 1368103) (lf 66526426882121) (lf 3490133) (lf 1368103)) (node (lf 3959857203) (lf 1925351) (lf 12080701492) (lf 3959857203))) (node (node (lf 1302673) (lf 17114325175) (lf 8523817079) (lf 139649520484396)) (node (lf 8117288054694580748428) (lf 1695943) (lf 3260687) (lf 123159530176596)) (node (lf 89464347790445215167578120) (lf 136903762043081) (lf 3424615) (lf 89464347790445215167578120)) (node (lf 3691405335) (lf 1908841) (lf 16107044871) (lf 3691405335))) (node (node (lf 1220629) (lf 11953868503918561476612) (lf 8389615723) (lf 102266795671606)) (node (lf 53328528777233) (lf 6107619411) (lf 3506485) (lf 138553498501216)) (node (lf 8707655931444491223180) (lf 68725987057755) (lf 3252619) (lf 8707655931444491223180)) (node (lf 8120623129) (lf 136905372803301) (lf 117657945423896) (lf 8120623129))) (node (node (lf 118209782161559) (lf 44535120453701) (lf 14093884496544902529086) (lf 13893058618)) (node (lf 11208532131) (lf 122610110881943) (lf 3375433) (lf 139654889193596)) (node (lf 62125695688749) (lf 69825498701915) (lf 3539325) (lf 62125695688749)) (node (lf 68723570860061) (lf 68727060930605) (lf 15302098972) (lf 68723570860061))))) (node (node (node (node (lf 1327238) (lf 12685107373) (lf 62129856929895) (lf 94569274638376)) (node (lf 1253401) (lf 99135754527523827993837576) (lf 17114833145) (lf 126456320278586)) (node (lf 1400995) (lf 122060287959190) (lf 3162443) (lf 1400995)) (node (lf 11215841098488869093392) (lf 1843297) (lf 3473791) (lf 11215841098488869093392))) (node (node (lf 110511187435657) (lf 69823216705583) (lf 13577312605488510992464) (lf 139649252048936)) (node (lf 10404369013426501148690) (lf 7315497029) (lf 3227907) (lf 14227767375)) (node (lf 96218610196643) (lf 66526426865737) (lf 3490135) (lf 96218610196643)) (node (lf 4094074917) (lf 128108474179749) (lf 13422878792) (lf 4094074917))) (node (node (lf 2214731785) (lf 12685025441) (lf 8523800663) (lf 12080242740)) (node (lf 4228112407) (lf 62128917192781) (lf 3522841) (lf 139652204838996)) (node (lf 1044928033423917192) (lf 119311307448473) (lf 3309935) (lf 1044928033423917192)) (node (lf 93696104730988573316399126) (lf 66527500754985) (lf 85772107743256) (lf 93696104730988573316399126))) (node (node (lf 99516339658901) (lf 125358554316997) (lf 8523833403) (lf 117659958689846)) (node (lf 15100813471) (lf 12544182333624451366932) (lf 3359035) (lf 16913301628)) (node (lf 7449468971) (lf 68725987057741) (lf 3473785) (lf 7449468971)) (node (lf 1405189058061565992) (lf 132506789159081) (lf 136349643374616) (lf 1405189058061565992)))) (node (node (node (lf 188423) (lf 103916399665309) (lf 69826438324327) (lf 11274838056)) (node (lf 2214797333) (lf 8560226109437932765320) (lf 2089201) (lf 139650460008506)) (node (lf 125905424130211) (lf 53332287348821) (lf 3178833) (lf 125905424130211)) (node (lf 11879686313) (lf 12986944728738600517664) (lf 10201653272) (lf 11879686313))) (node (node (lf 900812294115631238) (lf 11732412989545260630046) (lf 13577312604388730732592) (lf 109962706092076)) (node (lf 119859250970779) (lf 13758931085) (lf 3449251) (lf 15034081376)) (node (lf 127005338443943) (lf 53332287234073) (lf 3408225) (lf 127005338443943)) (node (lf 12617949348) (lf 13208400242012188368966) (lf 14362001415) (lf 12617949348))) (node (node (lf 5436219409) (lf 565315) (lf 7986667575) (lf 123157382692916)) (node (lf 12819095703) (lf 101553310987325458780586000) (lf 3178785) (lf 131955757547606)) (node (lf 102816082665643) (lf 136904298930329) (lf 3441009) (lf 102816082665643)) (node (lf 12282282134) (lf 62129453998121) (lf 100065759117336) (lf 12282282134))) (node (node (lf 116558702772373) (lf 98531217785703672605851654) (lf 1711436586065559612) (lf 131953610063926)) (node (lf 15100813469) (lf 120960776315028) (lf 3178821) (lf 138553901154406)) (node (lf 16040468655) (lf 68725718556701) (lf 3219847) (lf 16040468655)) (node (lf 104466222637226) (lf 1925227) (lf 98966515908636) (lf 104466222637226)))) (node (node (node (lf 1237127) (lf 12685058205) (lf 9372026984762365821102) (lf 116559507521576)) (node (lf 84122774184073) (lf 12175328519692063703106) (lf 2072817) (lf 13893173320)) (node (lf 125905692598437) (lf 53332287348809) (lf 3391829) (lf 125905692598437)) (node (lf 16174686377) (lf 1892581) (lf 11543085063) (lf 16174686377))) (node (node (lf 112161730035853) (lf 17114325179) (lf 1007699) (lf 15302230060)) (node (lf 51131384569877) (lf 778319) (lf 3162383) (lf 16913129596)) (node (lf 8486285992611741450374) (lf 119311441764505) (lf 3514795) (lf 8486285992611741450374)) (node (lf 103366241058964) (lf 13208400242012120989734) (lf 1867783) (lf 103366241058964))) (node (node (lf 7674638256168252833928) (lf 46734412161093) (lf 16712016089) (lf 136351522422836)) (node (lf 53328528793629) (lf 5839167571) (lf 3178801) (lf 15302656096)) (node (lf 1417261) (lf 14967087323) (lf 3359091) (lf 1417261)) (node (lf 8120623157) (lf 136904835915977) (lf 10201194520) (lf 8120623157))) (node (node (lf 47832447049751) (lf 1035941177416278150) (lf 2089087) (lf 12482797626)) (node (lf 15100813457) (lf 103367511432038939215151126) (lf 3260743) (lf 139654083887216)) (node (lf 16040583343) (lf 139103053717661) (lf 3441021) (lf 16040583343)) (node (lf 33539064504365) (lf 68727060930667) (lf 116558702215196) (lf 33539064504365)))) (node (node (node (lf 40134926016521) (lf 16980091037) (lf 62129856946225) (lf 126455112319016)) (node (lf 972861642219094152) (lf 128657491869900) (lf 1974497) (lf 126457259802696)) (node (lf 56627600613411) (lf 66526426882073) (lf 3359063) (lf 56627600613411)) (node (lf 3557187619) (lf 1892515) (lf 12214255623) (lf 3557187619))) (node (node (lf 1433745) (lf 105015911309487) (lf 8121147495) (lf 100067638165556)) (node (lf 8117414157133615890572) (lf 1827023) (lf 3293455) (lf 15302557780)) (node (lf 92919941079177) (lf 119311441666201) (lf 3457383) (lf 92919941079177)) (node (lf 4228309031) (lf 66528037642343) (lf 16107233392) (lf 4228309031))) (node (node (lf 29139004497941) (lf 117111747322053) (lf 8389615707) (lf 12214362166)) (node (lf 53328528744465) (lf 102157552558725185994768402) (lf 3522869) (lf 139653010145376)) (node (lf 8707709976289488437388) (lf 53332555816989) (lf 3375481) (lf 8707709976289488437388)) (node (lf 3557105689) (lf 136904835899593) (lf 123155503644696) (lf 3557105689))) (node (node (lf 118209782210711) (lf 57729796874311) (lf 14093884496544902398014) (lf 116560715481146)) (node (lf 11476967587) (lf 119311441649815) (lf 3408201) (lf 11476967587)) (node (lf 62125695688745) (lf 69825498701911) (lf 3359103) (lf 62125695688745)) (node (lf 68723570810925) (lf 132507057823917) (lf 126454307012636) (lf 68723570810925))))) (node (node (node (node (lf 4630585349) (lf 12685107357) (lf 69826572574827) (lf 98967321215016)) (node (lf 18143619768341) (lf 99135754527527676485877768) (lf 2089213) (lf 131953878499386)) (node (lf 1351717) (lf 118761685827734) (lf 3195211) (lf 1351717)) (node (lf 11879702701) (lf 53332690051161) (lf 3506559) (lf 11879702701))) (node (node (lf 110512261177481) (lf 69823216705567) (lf 13577312605488510992432) (lf 98967589650476)) (node (lf 102815008792731) (lf 7315628109) (lf 3326211) (lf 14228774996)) (node (lf 100616656707747) (lf 48933972287513) (lf 3244383) (lf 100616656707747)) (node (lf 4094074901) (lf 1062977070777794724) (lf 1695879) (lf 4094074901))) (node (node (lf 5435957257) (lf 1548465) (lf 8523800631) (lf 13893009460)) (node (lf 6375858207) (lf 62128917192777) (lf 3195163) (lf 123159664394326)) (node (lf 1044931881915957384) (lf 136903762026649) (lf 3342703) (lf 1044931881915957384)) (node (lf 104465886920854) (lf 57731273269289) (lf 92369177608216) (lf 104465886920854))) (node (node (lf 117108525703317) (lf 1630279) (lf 2072701) (lf 123157516910646)) (node (lf 88521223381137) (lf 12544200349672429617172) (lf 3211583) (lf 17047519358)) (node (lf 4228243495) (lf 53332555702301) (lf 3506553) (lf 4228243495)) (node (lf 94905178124558541550665770) (lf 136904835670185) (lf 138548666662936) (lf 94905178124558541550665770)))) (node (node (node (lf 319495) (lf 139100906021045) (lf 69826438291503) (lf 109962437656616)) (node (lf 1677893641) (lf 8560262138234951729288) (lf 2089185) (lf 14362001475)) (node (lf 99517413499043) (lf 48934106603593) (lf 3244369) (lf 99517413499043)) (node (lf 132503030833321) (lf 12986944728738332016672) (lf 10470088732) (lf 132503030833321))) (node (node (lf 95118293082253) (lf 12819325111) (lf 16175194289) (lf 116559775957036)) (node (lf 1286173) (lf 14832738445) (lf 3514795) (lf 1867855)) (node (lf 127005875314855) (lf 66526963769369) (lf 3440993) (lf 127005875314855)) (node (lf 12617949332) (lf 13208400242012188368934) (lf 14362402902) (lf 12617949332))) (node (node (lf 9731940489) (lf 581699) (lf 2039929) (lf 15302295604)) (node (lf 14966579351) (lf 101553901283135817486237712) (lf 3211553) (lf 136353804124246)) (node (lf 102815948431523) (lf 136903761928345) (lf 3457393) (lf 102815948431523)) (node (lf 104465886920854) (lf 66527500509225) (lf 102264782405656) (lf 104465886920854))) (node (node (lf 116560313417877) (lf 98531217821735768159698950) (lf 14020088513050138345532) (lf 136351656640566)) (node (lf 10805780625) (lf 118761551593620) (lf 3227973) (lf 139653412798566)) (node (lf 11745452199) (lf 139103053766869) (lf 3375485) (lf 11745452199)) (node (lf 104466222637210) (lf 7449976939) (lf 100066027552796) (lf 104466222637210)))) (node (node (node (lf 1368199) (lf 16980091061) (lf 1974385) (lf 117659019165736)) (node (lf 88520954912905) (lf 1794253) (lf 2072801) (lf 116561655005256)) (node (lf 125906229469349) (lf 66526963769431) (lf 3424597) (lf 125906229469349)) (node (lf 16174686353) (lf 1925349) (lf 11543830572) (lf 16174686353))) (node (node (lf 9961593105864873607174) (lf 12819292335) (lf 679987) (lf 131952938975276)) (node (lf 85837127663781805736280084) (lf 909391) (lf 3211535) (lf 17047347326)) (node (lf 8486322024707295297670) (lf 136904298930391) (lf 3359079) (lf 8486322024707295297670)) (node (lf 1499191) (lf 128108608413863) (lf 1867911) (lf 1499191))) (node (node (lf 1543675923) (lf 46734143692805) (lf 16712007896) (lf 138550545711156)) (node (lf 53328528793625) (lf 6107603027) (lf 3375413) (lf 126458870415456)) (node (lf 6936768500368374268044) (lf 1810525) (lf 3391859) (lf 6936768500368374268044)) (node (lf 3691323417) (lf 136904835915945) (lf 13892780056) (lf 3691323417))) (node (node (lf 100615985504407) (lf 1035945575865442438) (lf 69827243663423) (lf 109963645616186)) (node (lf 1335331) (lf 103367511405016791359471638) (lf 3293511) (lf 138555109113976)) (node (lf 8781505959783715651750) (lf 1826911) (lf 3473789) (lf 8781505959783715651750)) (node (lf 68723570860085) (lf 62129722712109) (lf 117658213859356) (lf 68723570860085)))) (node (node (node (lf 40134926082057) (lf 139100905971869) (lf 62129856716849) (lf 131952670539816)) (node (lf 972865490711134344) (lf 5436448837) (lf 1144052860462170336) (lf 131954818023496)) (node (lf 56628003282983) (lf 53332287332425) (lf 3408215) (lf 56628003282983)) (node (lf 3557187603) (lf 1925283) (lf 12214919222) (lf 3557187603))) (node (node (lf 1302663) (lf 1564861) (lf 8121147479) (lf 102266661453876)) (node (lf 4228128799) (lf 1958095) (lf 3326223) (lf 126458065109076)) (node (lf 97318121824393) (lf 136903762043033) (lf 3506535) (lf 97318121824393)) (node (lf 4228309015) (lf 62129454243913) (lf 16644104312) (lf 4228309015))) (node (node (lf 46731190542357) (lf 125907840344261) (lf 8389615675) (lf 109963377180726)) (node (lf 10625473221738958618640) (lf 1744981) (lf 3424567) (lf 15436906598)) (node (lf 3288719399) (lf 53332555767885) (lf 3408249) (lf 3288719399)) (node (lf 8120606761) (lf 136904835899561) (lf 15302066200) (lf 8120606761))) (node (node (lf 819742003801809030) (lf 44535120437257) (lf 14093884496544365527102) (lf 117660227125306)) (node (lf 1351843) (lf 122609976533143) (lf 3424585) (lf 1351843)) (node (lf 62125695672361) (lf 69825498701855) (lf 3383707) (lf 62125695672361)) (node (lf 68723570810909) (lf 9298240007368016167084) (lf 131951865233436) (lf 68723570810909))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x132227bc52909ed13462ad84d089e7156c27942dd8ada0b72275c56d0f4d12d62b584b489a713ac26944398ac610e227fc56309fd12e62b984b88a4b14d429245038a6a140a288c5510a9d14062a8853c897b154428044398ab210e225cc55708710b7628882dc806f12f401b44b5896a00da14ac4b9006d09ee18a827a80430adc14a400b80160082209c313106d039e18b80e6882300a43a04123801e048a16ec25105b90b3e15882ce84b3093412c4381856e1042169c2b50701096e126825a84df0044137426d802209b2135c01104d50b3615882cc805b004c016402b802600aa15cc2b905a5020600a808081070054041407f802a01fa1c1c16f0e2d04d600b8134826f005c09b42bd857a0e0a15fc2bf0825105615f8414812f004c04b48398d0a0f0c33b47d78fae11b241bc2d500e60bd225dc4bb006d20d61de881490670f2c370457f884a10b420381830e7113962bf84e4896715fc259450781fe001214ac2950822141c2b685408ac315f42ae447f8ac2116423f483186ee0c02417c07d03952076192881c905b1f4c236482b808620a600a8017038d209e01480a0904b1c24234482382620012410c43d077a114a40fc3fd074d02ae05581ee903b0f24229481b846a07b213dc38b04f60bca40cc03701be12d42b584cc902f1164236481590221a122a1c071013512ee2a184ba90270e543424811872a1a0a407c32106521772406c6810d1a0df433f45378afe14da405c2d505c5202633483950cd5201e15f82bb077115c62dc8004895712ac2b84805804e08dc0e4480380de0282400c3950dcd1ffe1aa83008f8310ec3e04237847208dc02147fd86221b223fdc01700320ee23fcc1e103be171a3b8c1930ee11dde03d809e80ab008c02a451b8a361ddc23842f785aa0bda3fbc3fb0dc11fd61ca86688fe70b1c21647f1839204ac02187ef80ee072a23fc47f08d91fb601381468fd7066c0fb81a886f30b6c1bc82f28943116423e40e7887e114a05ec02f01ce02f2000c56b09420002277c55b09dd1fa601481468a4315842b1854c895b12b429047e78dde112c339476d8eda15c204bc051012e00aa3f2c45f0fc70da4236450b8a160a523f0c20b03651f7e1648286819307340e5817101911f7609581c88f1f1f643c7846c8f1307dc3c447db842a06aa252c34f07ce00a41474405880a12923ecc36105c51f5e21a82e28fab0ddc18447d38f1e0b8a3e8c1270e6d07ae05381ea8f9f09a41d847078322061c02144c5830a1c1c01b44c38eee130a258c4b1098912de25b80368f9b01a40d747cb80d606ba3e4c12f03911f1e038879e8a13142414a47c580f60c1a3e1c33f08ad1f0621e86ee8f7f01ec0e547bd80c20b923ddc17904951ee609381c8815b032c05647b780f607323dac44508b20df41b0847d0f3611b228ec57f0a391ece11781ee8f63080c0d647af80ee010a282c5fb0b1e1c320cbc39d0009062e0cb818b0085128e251850505291eb6204837d02e51c4e22c846a8903066c0fb81a90e2611aa23fc5630ae90a1616a82f4808f0a14023828282e71204218847e82db05cc0b681468f1f15d428bc5630a2d1dfe3c7877e8f57102421247a987e611ca3d3c507052908ce0e585cc83e3053c0f84231846208ca3d2c37d08f91c8e2c687228f470f9c3d0c34908ad1e7e11081ca8f3b124c2f3479b8afa15ba3ccc14701f605223cbc36107211e560a78158873f0e7c14e4793872a18723c8c7630bbd063e089818f02911e3e3b9828f0522097c16944f58a8613d23c6c265051512ae255855f08a51e2e13883068f13117c236477f8efe0aa23a3c747069e0aa23c3c23b03951e161f387838686115a3c0c12502811dfe148828f04ba0b4a3bec0f3069a027a3bdc127000908ce11980428ef3005c00247778a6a15e2064c0c900851dd60c4812b028d1dce15c82bb0521132e25884ca8ee30624021476f821606b23b6c4ab0a5a0e423b5c34f0ed30f9c22b42a985220a3c1548264895b12b42974767869e115a3b2c2d505c91d561a787548ec70e542f04761872a1942263c56d098d1d7e18584568ebb16f4002475b8b7e00123acc35705d91d5e2cd80048eab0f7422b45978b2e00123a9c21303591d462d586a700851d3e2d180048e9b045c0d641b5822e06d23a5c0f3013d1d260ca81468e8f01a41a2809c8e8b195c24986548e870d3c19e86ce8e830f8408b81448e7f11e439ec57d0a550aae15582628e7703fc0d64739806e0a5425b856d0a0d1cde0e481cd019a0202299c5350a650e9622a83a505dd1cd61a384568e670e34398c5710ae614b2397c7110a951cb621384790e5715f42a44729823206b2393c1f3035914ee2b1853a8e4b01a410b81ae8afb15fc2be47238e0606b2390c5630ac114de29b83ae86eb0dd423944df8b06158c26f471f85ea1c762c1871b8ac6148226ec4b109b915561b6846c8967155421c4021806e008425a856b096513e608d83ae897f13e4254c037095212fa38cc36907191c5e08081368e2b0cfc34c471389b215d2257c4af0a351c462b985708e1f15fc29b470d8732001228ac5730a2912960008295094a156c28444d9895a1362385c45f08d5129e00084a9094d1c262b885730abd1c1e25a856b09a91c1608981ac8e07042c0024701858a0d9c1c846ff84c20ba237ec3bd0dc1) (q (ReplayFast.packedGroup 6 0x19f433f807b0f7e115c182889b04720af41e88263852e0d54131489d861621dc22b483d89361a0418c832d0cfe19ee33b84fb90a21a0a17bc82508a500261c2848b00121a34221840900e201ec33f880d04d20c54434871d05f10476204887080af122c346400990ee19ec2d1800901de0322004c3a9113619fc33b82690892124c34583bb107a0c2c1a683470d0219f4163836100120a1c00d809900b622143c3880c8013124c345867d06c20b5433b826908920eec2d086750cf213ec27e851d0e1e145417b83790d061f6417083df00ae0954004811d0c1520f613484930d16027c24d848b00361a043468315058e102422c8287107a21a244dc33f0b460c1c43b827491330b1c1c7407f860e0c04067807e912f049c3a7471f8392073411080710e3e05ca44ac277067609d2448c4611121224e16a82f29123118c39c43ad84ce0eb238bc2cb0e2d223e1d78684911b0b1c1e6842a9117075c32d488988121cfa29fc3ad0a7e14ec292858305e6221e21a8868910b0b5417182f31107145428f4881822206b243fc10b0e9d0aae15582ec90fb04443a7446f88de1cbc21447d380be0db43e9835e897f0ccc18044058226082c0d6411f875e0eb408f84be823b0ec41d6811d080912fe25f826a90f7019c176426384c60ba23d7c2370392072c09987ae8fc301a43f04879842a17c2395c4790e56109243bc3dd0d0521c6389872f084d21a6222837d08f1215e235884d8e5e1092425c31f05ce0d6412a8738904715e429985750a2e15bc28e836106460b5404387f910ae180c02d883e8e7f1cfc1c5480f85aa0c4c1b084690ade15d42bc851d0a2e14cc171808700c21962405c5ed0432189a3b2c3130ec9155619183610aaa11a225ec4bd0a311fe6189880a8f230c8c16580dd0f2d0c9e19382c701b21e5a043c36105aa11141be87d905ea021c1c646b3821e1d722ebc3230fb115562ba851705cd0c9619283c503c61e42228c39507970e642b8435f88be07ec2aa432587960d7c0f185d9064a1fe42e5432588be1acc43c85e310d20c941fd85df0b92046608c8752864b21e42f181d90b9a11ac2bb8511064a08fc10985c902fe109c228880f091e17a40e484091099114643c85e31042178442581c8864b11ac2bb85110ade15f443c85e30bae1634438830b064a203c22885d3091e17a443b824b039205e4213840910461782438c8790bc6114c21d85e910e2158a43cc49d091a203c2f4843b08a521de110823708fa0b441bb839290e3123c11d880f0392208409885e08d67117c2af871110d211ac236836d06c217142ee8215093a178c1fd86b290d307cc0fc86b38d66177a427c22308f51c1e38386d490930e6429e47a987321d72383c3990ad91bde125882f0e0d1ace0d681190222165a2eac2b1056e10922e8c6af0d2616d439c435f8dee0d7c2e3862303c2181c10b81ad099b14d4088861a86bf1bdc1af81e30bcd0d7e37b835f03c6176225bc7610c9d0a76359829c890f10fc142435f8dee0d7c1e5c1e30b9d0d7e37b8869090e10ec24b8495101e17742f183cb08a6157c28a81df0b96085c0d7805b06b20d7c057806c86bf085c24b85dd0876203c24a85e30796114c2ae857d109e20ec2b285110ace14cc23285d50b161744438847d08f6101c3d484b70306107c25a8837099a0d7c06f83908f53085c3d444b7885a212416584b690e3088411185cd035a158c437c0fb0391121e24385e890d3078c37b40b381660b8a172c251049a0b92060c21d08e502fe05f80c108f9219e12884b2909f11941bf8868909310b421382c5109120ee2328225081611ea37bc6f70c46124c31047a78812213a37bc83b10ce1bdc3d384990de51e9e338868b10de1b0c3d3884389161bea3e3c6e5073215aa3d3c7c702fe18e410987a68f8f179c24d86db06461b94438860101b20d8c3e386a3079a0b1c1c885310a2210ac20488428f8f2144368837d0f8e21d6295838c90e703ec2b54871842a06b4088856a8f8f0df4222851d0afa0a143e3846510a61e9437688470da121be2f381dd0cad1fce1e687f290cf124c2f2886710db077432a486b8812110c23c435985ae0d641714869844e11f2433c21710ce06b2396c3c108121cb2433c0ff0eb52196395842690c70e743ad486187321d6a17ec2fd039901f603e830690bf0b3c251850c90bb07240e680cd0101216e28a885690b304c43a7407d80fa0af418048578646017c1b182e290ab11943d2485388ca2112428c3dd0676115a427c4790e3a0bca426c5e1109704c42b14849880e13aa3d2c4450f49211e19d83d508ad2116221840908f520ee41d81d70bcd210e1ca86ec90830a54279826c907f08540d7483d89fe160a41dc49303ae179241bc37b06fe1ce23d3c56b0e83043c0d64717858a1ce22d3c17f0859163e15984bf04dd15ce065808283d708bc102824b0fde1c1a0c8c18d0495061e1028187032208c40f580428903117c2404413889a104a2b6c5b3000915ae2e080048ac71634002455b8b3e00122acc5ab0009155e2d780048aa3163c002454f8b6e001229ec5c3000914d62c980048707169400242bb802e0e0a13bc2bb04ed09ce15d827284eb0aec13a45298b4e0012137c2b304dd09b6159826c84d70acc135426f849e09ba136c24f04d909ae127826a806f14a401b44c98a52) (ReplayFast.packedGroup 6 0x1d5a261c4c3012519e633681d30ca519de1b480d9097907160d08223038919d624d862b8c560c4c35d83190d710c4e19183130d8d18ae2ec85dd061a176a03fc5cd0936199c19183190cc601fc33245a386161da229fc3e70a7300a40a4402787ce009c0a440818196020227dc07b0f0d136e016809e895f0edc13a442f89b6136425785750fad10a61b687f880a7050c029814482eb04bc21481c907ae115c27d8175025e0f5c1cd83b1085e051a27dc12f07ae19ec3fd8273069e1cda260c3690979120e22c87e288530f5c22b82fd025e0ec40a3816d085e04bc1cdc39b0392120c20a42fd825e0bf433d43b18026065a1aec269088a0c541be853e839f0b1c1c54189892a1a1a03bc193031208dc0218077039d0c3e03d8335060d06f611d87c882c70d741bd838a81d7058c0af83ae80af03ac02b40e1832a050a02bc0e10085002e00488350d110026004800b00ad04663b684708013002432d830f03a618fc3e1860b03e60464382862a823307cc004865b061e074c31f88b10359002e249868b08b2002432d830f03a618fc3e1860b0b4219d433c83b1045608a40058179031a0654315868709360fec340846b114a15bc2ba85770af214742be85170a2214cc2d1867d06c2222c04387910cfe228433b82c71096101c214400b8012196c1d881bd088e1f0c30584fb0a72002c1dd83d70d0a223a005c4570012196c18784750762088427d852d09261a2c24d8681114a126434381d30c7e002c12582150be203641b487190722203416388a88017002432d830f076213ec29684930d16116408c846b0aea145c24d8681114a12643438581098208a411581bf03a618fc3e1867901a621dc33e888b0eca1e443cb8093000e0b1c00548778932168c34341198012196c18781d3023218fa27dc0090cb60c3c0e9863f09261a2c38884fa8763002432d830f03a618fc249868b076213ee3898119823213ea1d8c0090cb6111c249868b08b211d43e1860b0ade15e42be8533094211ec44d83b1061611d4004865b061e074c31f84930d16168433a8679070a0dfc1bd880d066619f424c836110ee1a1c1c8840b114d22c63e1860b09261a2c0fe88b091670ccc22b487d86660bb22d1c5a300120c3c04287c30c1601fc43e8814914f101c38b48a58f86182c18780850012168c19183190cfa01fc33f4877861e03642f888770d05222e445830e80ff0ccc3c2845707ae09d403f488b80b6017c453487d8012196c22584930d16126c4524877842a21f40d6473d88fa1cf41c6407f866601fa432c86508f51f0e187800911150c3e187867710ee173c18787670ced1e9e2be8868861f173c187860b0762205434183df0f861a0c3d3867d068e22ba3d3c67f04d20c54004865b08960e14249868b05aa1264343848b0cfe1a3440684590f4d22c643f863e915f0f7c22b48ad872a0e6409b489b89261a2c346845908f6115c342c3d707c61a14204868691130f5c22b43db81d2019c04d430f8b9e1a0c249868b061e19fc19f849b0d02222422b83bb0012196c1e883db0d0a1a1c163848b0d1a226c397c45908d21cbc3d5489b8232074431f488986c2226c33e430f861e2052291c3d108ad0c3e249868b0a460c3c33e849b0d02226c24d848b0d020c54004865b089a0bc4249868b0d1a203422c84990d0e0b1c444430f861e0ec624d8680861f0c3c16a82690012196c22682f1070a0ec2291c30b069a0d1c33e82d50012196c226826905e20ec61d8852305e6122c40643b184d20f1c004865b0242113428083b0895b12b41c548ab87f611c2454c33b0ced1d9618584930d161d94173867f06c20cdc34048a7907e17c2452c48b0d1a203422c840908f1204e2058811880e1ce23c7c2d506c21e3a399c2d500c21f6225ec73308d9002600484bd05e2204c408489787be04540a148138012173c409863f03ba225c3054859858e0efc3d5481389261a2c245868d08b212f424d868109321a1c08c881308d211ac1b4836103e617c441ec7cb0cf9204e34684590ade15f4434840910b21a1238cc0d90e310466249868b07f618ac08c86829023168c39b467b87ae0ee225ec4bd09f71264343427f80b606c2047c27f011e0b9a25ec67f09f619f433d84930d16122c346849b0d0200242e7883d0b4219d433c8683097a182c1e681dd114618fc1fd81190c5512f641e80090b9e126c340848b0d1a1a0c408881309261a2c34182c706c2168433a867911460fcc1fd862b0232063408a863f074e0524030825300360b9c25e828891470b1c1b0845908d215d42bb85790a2e144429984250f220e442058407011a035c42544fb8cfe0ccc22b84fb10230f7c34144fb8cfe126c340848b0d1a0ccc22b84fb0cee0b1c1dd84930d16116400485cf107a168c305801f10220f4434282750812110c180807d06ee0d5423c82e90b0e094c28182889023105c40883ea90270efc40948a186761da2141c2550505227e3cd87128013126c41e84930d161a04004834f067e0d1c33b867f0cfa0d8424584990d1a20343438459088a0b1c39f840910292276299827b05c1002622b80090d0a0f44341473188d21cc41c540098932124c345800908b2015a256c4ad05e5002634384570d0221dc004867691370d5c1b482ed00ce17c241ec89d09361a04245883d0b9e0c2c33b831f062a))) (q (ReplayFast.packedGroup 6 0x8ca0d3c30d06c20df422c85750a5e160c234838b083621a203fc06d016e1e143b485d90912121418585dd0bce0d8403f81a70a2e15d4393847108da0fec22f85c9080a00220d3c8a10bb60b5413f87d880ff042c2b1406d87ce115c3c2830b00da124c24581a70df501b60d18139089e01fc0db81e509c613d41f3845706920c2c3c280b7114209e4249806d03e60854101823f02ea00240e581c908ca01c408d813d076a1b0c35c86a50b521afc2fa8423088a0df42048369044a089c39f82cb09750ed6101800908ca0ed436886ed088a0df420482850e3a11e21dac203001211940f9868506c21b2c135846d088610242b7870f076904f636386bb104617e416a84d680db0f9c03f849308ae0d241858785114206bc03681ad021604f426486ab0ada0d7e22287f880ff01fc1af88428827124c37d435f80fe22843c28675034f228424586d30d8a0b54265870480ff2284209835f0cca167c3d1844500fe199c3fc81a686bf104c22c846711420d7c20f87b10012088c3d187850cea1ae421182150359108e2fa86bb01b21d921afc41307ce228416f8675016e1e8422c835f0d8e0b5431d85f9042a108a31dc4d70fa6080400484050c650d7e22387f90d1e16b435486ab0bee0d7c004863b0f610d7e06c8361088e1164111835f0fa61cf42b7857905ae0dfc2be8533107611ec3c8870110211aae10a86aa8ff30df4044441391421c0c3c28769114e0d2441184930da20df442584130f621c6c00485830fd7088c42a4703892619c2355c1ad0c77042c2ab451b8216165a274c20d035d136602f836d0a360b8a26bc05f06da20b2211c4230359132e085853c883b042c2ad40b7893202da044c2d50112023404588830fb102de24d87fb09be22ec22c80b709961e1420e86c08997042c3ae44c98b821f442b54423821615b220fc10b0f0a156220ec30d101d069e3c2866281130c641b08088827b16ac3e88558816f228445440a591421992039c073014a02dc09e4089871a14ac296851d0a2a0a1404487f8827b042c45240b7814a01cc08b80b701f7124c37240b7814a0f9c22b83490616228403981170f0a122c37386d50d7a107c36440a58e06108c039841d02f222e40fa8785093618ec22c80fb081221dc0528061034e1af442881150d7218bc43483fb113d02960bc8877081211643c28107014a1fac26b84d90afa15d4434878906c21af442886b8814b041c2c4817910ee1e140db83e7111600240e481cb027a04ac03880a5016e22f43b9830b06761aaa05bc4430bea22c42fb88510bf50296204844308b203641b481ff08da15bc2bd857d09ba132c4228479035202dc0b080c706f6067c052822d099213a243bc4590f0a0f9c44581070d5a1aec030858910ee120400481c9025622f42fc836d03fe11b42ba86d50a2e21443fc86c6917b081c02b824a90ef0fec31981150da9162622c8221045e211400488770b1103ee0bc849b115603ec40386d691571e1440386be81f7041c030832306c210bc004822f039203ec0978570885f1fac0fb842e8c77126c24587850d8a1b741b083230c761ccc36988510dcd18ee28b85750dce045431d81fd115507d60fa88438926210a402c1cb04421eb20fac785114e0f9c44584930d6a07d4376812f0c7320140a341f580c2041c4398221045e00240cd88530b1213740d481f50dca045431c487390e6072245dc49909261bca45cc8b9021a2292403c3e7111604bc0a38807100922e624c86e0916f126437448b5885e06a2458c32306fa1ccc441c883050922a624c86cc883b107424c8652883b113c3a2841d0f87122c32c441d8f0a192424d864d06460d8420e88a10c951c0e2118703091619cc24c86790936223c22787c30e8a1da418583430676226c20f87a68f87108c381848b0ce6126433c849b09260f9c0bc888b03a601fc338876906860cec3e187a68ce719640e98672914f124c36148a589321d72381c07307ce05e444587029047124c36d468586c20b540f9848b1046205c342489b8cc6074c324488f8c9a074c333488b8026005c0a3487789ba1faa42dc85b0a3d212e33881d30cae20d6085856a901b12642f147e3888a0df428e857d050a06fc3d245a38fb2069c236441d88b20df420e407380e6108e24c85e30b4622842ed876906860d242ec85dd0916124c2f485e7083f11641be8361083b108c434841f083a1cc2211c5810b0e1c44299846908460e2a0e2c7850bb101ce0e2807309bf122c24c86f480e70f9c0bc8457069222840e2814302361f8c22c87fb101a1ec424c80090d9a01cc26f480f835a06c40f9805b0f1d203624c865303a6137a3fdc4990db11db624c86c08ecb111435d86c30bea0df41b4873c8e6f049c2b644df8cda049c3ae41c58e6e1e142d183e702f2050c3f187650ed901ce22280730446071426f87a48fc7124c3c287790ecb06b40d8821500d91aae35686a70eca1aaa3bcc65703a619c4093856a8edb126c1f3817902861de422c84750f0a049c09488a10f4e11143e186490c9a19441b0880f06fa10243b647c383a6198c3b286668f4f19940e9864a8edb108c39f476588b211d4399880f0a2610743d347378b460f9c0bc81430916124c37d87370cb2074c33981270a791cde45087850da61b1416a8705835a1a1610a82030c061f4c0044681824e) (q (ReplayFast.packedGroup 6 0x7743274089811207742cd804f065a04dc22a819708b2166c09c82c704f20e1420b847507d6194413a8443081209fc32583a3060201f41bb83550e7e0ba41b0864881130774049404f889e013c0ae808903360c2c1a1833b0c92192c1af87448337013c0ae808908ae0f74327408983ba022430e83d50926188c3c1861500e6211c30b408983ba110c30d885107ba115c30b849306160d0c1be8623011218520aec60f03ba190a027c137010a0004321804f09261a8a027c175009d054e12081c6809f02140008475070a16940a9869902b61a5c34e869b02ba0fec027862d024e063444b415d86c21164234856f0afa211411087b90705056e459833307be0f5c13a84bf04c601f20a9c4590b4a0214178831906fa09cc3e8804f02a621a420184090d3a04bc33d41538b4a1a542c085870e2214cc389871903ee17cc0658008809f0fcc1fd869b0c5a0f7c0c68115112e0524095802b072e013c0ae815b040a054a09bc085058204fc0008137033504fe09f81d303c219ba09fc65503b618f209bc2fd026e0e54327413785fa16643208645010a0b24249819f065a09e4160813f077e09fc3d388b31136228c32783fb026e189a17ec0850592124c0cf832d04f20b040e986610b3a197417e813f077e09fc3d388b31136228c33483fb0c5204de0c68115112e0524081802b007a04da17ec1d30fe90bbe1b08459058e0cb42218409077e2114397873f0b0e16141fa83f90a6614042888791085603ac41b42c985820f7c16481d30cd10b2616083df0c9d0b06160863d03ae181a160c1d303ba1822155c61b0c9e0a360e88668833f067c32b427f877e10241ae42338f36214a0e2c053038907d617e8456839b0b241c741c5805605120cfc19f0bcd069622c8478833f074c338419b8cbe074c321413f8ca2074c335407f865a0b1c03f413d8bee0864318411985560bba084c015002e0732052c797011a0b9a03fc0d906d20462036c7b90ead009e28383a68003124c000802709161e8c36e402787ce115c013878500da01fc000830b0676122c36286d30df61ccc28b852f0aea144c38782d506c2170c35b84df0f120024065822f0392180c0ba811b03fe036426c86ef0f2e112420d8421075d01b603680010f85009e000807f00da122c3394001804e01b400084590125009e000845900fe074c0528785114e009c3d18822814b000422c8702804f01fc000845908ca0024450843508620e14189822f0926072c2e086b50da201c4065837d050a216c300400180fe01b400080270212074c05281d30f0a226c0398702821301fc0368027000222843d381090f0a1922084c0730127124c32b407386320d7a013c00100fe01b403980270126066c084813f022a009c19188a1027904fe1f3888b038904260cd813f0211066e24c83e70926067c0d2814282130f9c445819b0212041c0e2c77b0285066e1f386470d0202da084c323033604220d2c65703ea1bca049c241012504fe0fb81f90c4d024e0e48081802e1dea013c4930f0a192436181f709261e143b686a70b561b0c0408221048208dc4558027108a1af42c081150e2218bc1fd87128103124c3c286a70b561b0c1c281c9025e04ac35f84090d7a214431586b9034a21a402b85810e221c4c1fd862f031a0864125407387ce1d7c004822f03920f9c3c2800100fe01b4039833b10a220bc04980810d79024e0958193027e1dcc4154081810208bc0e4812b002e193c35880cb008617ec01381ff09ae041c21b8108810308bc0e4812b002e124c35a804310e6064c0134073845e072c03881c9025e005c1f384930f0a000403f806d00e609dc04081f3040e08140d2819f06c20d7c236864b11521b2c31885f70af6018420483fb01b212c42aa846f0126094c160801b0519069636186b90bea0df433b4081845e072c04087b2833f124c3bc419d832608da09ec64f03ee01843c786c8821301841b088b4816f222c31c4001816e1e141f380010f4205d436b40b780fe01b41f387a1111d000603f806d04f21e8c32686bb0b661a4435685b100c2124c36d86d510a2126431586c70db20b5405b813d019600240008633031a1cdc44b400180c220b41b5844307f61c4c24085750212145c00087bc819708bc10381cb039204ac45e81930086032c3d940b78d5a16cc0ff81a503ee07f42fc8589001218cc0c68897025622f203fc3e700fe1e842ee407f8bbe203405b85cd00da172c24585e90f0a176403f88510bb60b541c2862b06fa067c09785e1081221a42c085150e2206720cfc4450e3e10243b1407f870a21443c2862b0bb211642f38491072a178c2ed82d506fa111403f40b7833e21440ca818d0bc617243ce848b0bd201b42e583fb03fa1c4c05b856e833f122c2f488510bb601b42e583850f0a176431582d5038a144c2b7819d84661e7203fc5e1081201fc38f400184b213b421c819f033a0002119c45906c2168a0e2c38510a21e1431585d9091617a42ed837d088a14742be80b7050a173403881c50bce1e7c25041c590a2176c24885e3100e20142f040b78bb6122c2f483850f0a124c2ec862b0bce11643f1407f824e158a036c06d00fe179c10b872280ff01b403f87a30bb901fe036807f0bd222842ed80b7038a0df422282d5061a069c28b871b0fb20a1402d8071035e07cc3da8221037e) (ReplayFast.packedGroup 6 0x1264097802b07350b9e16f82c9010a00041a84133810a0b2402b812f05ca0e5435e4057830e124c164830b03ba111421984310c2e186431183330c2a01841b0882d03e607fc0fb81fd0bd6182c3028093045e042409980570ded0b96199885c8593126c22182c9116e110c16482e70dad0b2617281dd05910b9624d82e485cf068c00742e583460774444800f0c310b2644484990c3d090e12181ca80a7110c21d805285430e34150838e85830f5c39a42b781d2064215ac2c7077e0d8439742b1867e22ba153c33f0605061e0c38528816b0fec23540b1816a02c41c6428b81d2092a059c0b101650a061fc815c84ef10d4435427580d21cd41d281b084e70fec438426380ca1f6a12bc20f035d095608981aa842301ac41f418787321ac20a7c58108f502a6222864a806308440a780310152000c0a78186848311643d24157882e08b430d40a981fe055a018c0a900620e7a11ec61b0dbe0f04370422d8dc20f3434d41f1803a1f7a054c211015207c20bec3430dfd05760c1817d02b90876231837b08f2106c1c5421b86c20c8417b41f58e42114a0b4c47d02d211e20f2c73b0ab5074e03284e8838f0f5c0fa40c586c21164236856f0afa21a4186851d05aa11141be82f30aea145c17085790a6609ec3d28169050a031415b800d071a0e2c025829509e609b414f84b50a1a102416741c587fe0a64200419d8baa15fa043c30d010d066e18687e2830b0adc409416785621c5a0afc4430e59057615a883682a71dcc3bf408f8502023a064c109019104de0fd87e4826b0c44243410d8022163a013c49b0ff5007e013801e820301942b140f990720022075c017095d037600c889481af006413b40b7803209d2004c0090d11029608081348123034c04d408d8076008c041809e81170bfc17d828a809f1ee43ad400f801e013c0f088610dc5014e43186ea809f003c013801f026e013c321808b0caa10ec197864f072a19441de88210aba1c3c27c83e10c8e166c3ab87b9021a014c11b408b8c8e166c2048651025e0f640e4819d016d01f6388846880db166c386864e809f003c323859b004e007c09b838508ea013c324807d01b217b425b80cb0c7e01b41f9808b082e127a045c21d06e901b632a83c9058e1eac2a4857d00d901f632a832f096e19541e482c71042102432a843b0aba159c2b2857d0a6614441c8838f0f5610ac153837b06fe0fcc03e808b0cae0fec1b4880a8117166432086450412086c31f8627107606041fb873880fb0d5c03e85ed06d211cc32b407d8c8e166c065863f00db214c110806c809f003c32a83c9058e09e421d832f0b360e1404282df06a6114c2b38533009e192c25b83a904ea01f4418838e80fb0b1c0078655065e0f2421d84530aca144409b8027003e157c28a85670a0612dc204842b02f21eac2ae857d0c8e166c2cc86410c8a034c06b80d90122023406e85ed05120d6406582550c7e20ec429873904420fdc405824a809f0cbc1e4843b08a6159c299855d0a3a0df4142808b1131009e0f1886c803f18840f08606801f04dc027801f004e003c30d819b0f26186c2c98279070a11d41d4827f04ea185c0528615066612fc075835500f903ae459833307460ba2052c27f0c2e102422184930c461164309860d0b22164c30882c7065a06dc1b082ef11461cfc1fa83fb07f20dec1bf860509d6139c0758391064e029410c85ea81d714ac29685310e1e1c442888789085603ac11640a58442034c37b400f814a009c00f804f04f204dc1c2847502ba054c0e2800f0666056c00a8019060d003e35e815f00c206dc35781e5086a0b6407d832d00c20b941ac800f077e102422182c706c20bbc45183f507f20b9c39f816709d6142c12b837f09ce129c11680f9085d057e00783bf08120b1c19685190a2e144429787ab0856057c35781c701ae037425a84d5092606141fd86e4838f1e5c07d4153838e054c09b415d809e071c013813703a608f40a9c3df02ba00540a9888a82bb0f7c0ae8004847b09fc2db823d0d921a4c2da86af1166124c35e86e505de08843dc854e847b09fc1df8279075209d41c284750d92056c20484430d7a01840f28435075e14ec2c1847906ee115418041e58bae03ea0e9c04f077e102422185370a25071e040813682bb1ee40868241028502960ae804f04f204dc36f83df014905b624986ec82bb057409b841707ae04bc0fa83b102da0e6a0aec137010a067c027815d026d071613f86c882bb02140ae827f0b5e1f442ab415d810a05720cfc12f10b9066e00f804f026e0efc0cd861b02ea1b7a0cdc04f077e007c3c9804f04f204dc1dd83bf014905762dc87d10ae100ae01e802b0ee9029604080a4825708dc4178042814b02141ca81c5021a15c2049c22f0391009e0278027077e12da013c0270c9d0226095823d0391009e0278027089e022422c87448113007c30383df116619242278745026e007c2cc86410c8a013c163832d089e06dc1b088a307ea0fe41ca81e50ca21384221840909d60dec39f401f81260774027819b003e009e0ae864a803f077404484930cae0fcc049804f079a007c4598649014a094c01340a586c20b1c196828909fa13fc28a852f0149009e2cd80268337024c0ee80890926195c2cc86410c8a013c1e6832d02ba192c45988a30c91057613f87608127)))) (q (q (ReplayFast.packedGroup 6 0x3cc1a0409982120fdc04c85af0006104c009801506721d2a04cc1a30212000c04e855f0a2a02642a883b50825027604e8109088205142294099872a16341fb80f30026005404c805b081a125c2e043f7813a042422081d503b205142cd859308a6157c38880030ada0fdc3a685b6828b04240ec859303aa166c00b8013077610a40a243b581d2004c0018015076a0262214c3130b6d104e0ed856287ef000c1018217042a1d3c2e081370aa10e560ed8108867b07542cd409d861604240098003002a07540ed859b0b1a027c04e80f30ab20c842b642ff8b720e542db409d80d20272084c1090b3d033e06784da839b117c05a416381d200a419e80a081ab0b1c0b1835106fa0d9c1c781cd01aa06141fb842a857f0d1417f417786c6104a0a8c33d0eed049e09380928157092c02780e3024a054405582bf02ed108e11781ec883f0cd4176435b88ba0d6c234441b87f6169a05ac1f90169104e06a838c881b0db4188401b80360a22132c2ad04c90dae1b48400844b103424c8224864b07443314315867e0c1a112c6c1044a1e0c1ee86e0844b124c3798347044a148c3704225804e1a7c24586f5068e187c3748443082622a4120831504d20c942c0858702360484388852506d6089404980710d0e0f6c09b85fe882702dc1a3861f11661f141f582750cda0744329440d8eda12641a388af0dc109de222851d0afa09da202c465109d02a606c80a88807009c06284de88030fec100847087ff145438887d6844b0df417c40c3844e07a4061847c82cb08940f3816508f50bce17a82f300ea00421fbc47902e6058444843f186d20bea04ec01501390f5e236845f0d050d06034834101410f3e1f2811504c2207a02fc05f08510f363b7854e84b3001c12c418f87ca063a1a4c10b0a9d0cde3b78551066e01941a4418f8052063a1e5c03100110b6616c8008841b08343e543c7864e15ba1dbc3c30d350e86368807b0bcd0d4e1f8810507410d2643f81aa829f11840a741f5863607d211bc30d046d06f618a81bc815307fc054414f8886053a0e3c829038d0c9e2218348864b11241a941f5889207d2121c139064908de22282428023004411b420b84160c9a0f2c21503c90ed603287568763085c3b74255842609520abc27902ad087e10f825682db20a40b6432d865a06b21d7c6b30c6d0e9609381428747008c050439f908a1584410429b8626083a088c1110eb9029609880a481570a6c0554313822e0c4a188c2d506220b8a196c32d0737044c28d432d865a18121cbc20b0e510cb6087853485b317ec196863485af18d41cc8596843f087c3b7810081470b5c16c80a286eb118c1bd847c86d719ac1afc66d0cca09fc32f435d8ede15421acc76f0ab10d561b1855086a7161428083c70f9d0d461be8315039d0d26204853685070434141433b87aa1d9a19bc06504ad0cb6018854e864f043c3ca404d80920132189c1110a690c0e02d854284ef09dc17a430185d2114a17fc02904c20f84147409d8026027208cc06902310bf63ac8816841f083c0d6405180f6027404d805101910136026838e85f712ac23642e98a66159a0fac3c303e902ce059838c83eb07d42c1425188fe114a0a7c40d0972053a0b7c6cf068e1ae2052c1ed039205bc052424f849e0944347837d05e50036006801105f10b2600982e88567182c09b85ea839b036c0e6424386fa224a11bc2b31081072e15e8308837b0b542c085870a2a149444e40eb8c6200c42ab40a988b21302015c01f0152196200fc02b089e03ac164843d088219ac00f85e100f61e1c3e040eb805611043fa80eb037a08dc0e580eb003e13ec2e34237839603ac015843f037a185a0e5c1df005503ae015843b100100ae00f802b0bca03ac16486eb0886112c37c84fb0cdd03ae0158862809f03bc07180428057007c24580eb0056013c11b833f00f60c1c00c80b70396090c0c58025013d03ae00f848b072a03ac17d833f0bbd03ae17e83950916115c42383d705fe03ac334844703a21892075c07b060e03ac3db42ff803e177a17ec48b072a0bee36484450dcd0bbe177830d063e1a62177c6b9062a1a5a174c025008508de3f38443088e19aa09fc3d707ce02da030c8b3061e0edc3db404f846e110c22286ca805717a422185e0803f01840f081a3027e007c015804f0df10b9e3e086f885cb1b440fb867e809f08ec02742c9859210f421f86ca85931b3c22486ea830f0f2c36f415b8dc20f2434d40cb879e1a6a030c02b00c2032c24587e681970e54245802b0dcd018624582e5030e113c0158085086610c42e1849b0592056c362806106460d8441681f7001207fc065860282b7170c3c2815a846f08dc37742e5891600ac209415b82b61b4c22486ef111204bc17242c98936122c36e423788921b4a0c3c48b005607743124031830e00c2118c1870ee101de0c380768197061c065412b830e04aa0f5c1870f5d071e0c386f6833f061c0f5418b830e08da0b6c1870fe103260c380c88267061c0c54057830e08c2021c1870085014e0c38031000900ae02984470056110c404402b85920c2c0ee8445088600ac30e86cb06660cdc35f86d700c205b40c38443087610cc2188361105a07fc0fb85fd00120424065402b85920774222808500560cdc0cf8616805704cc02b83d705920214173833b038e) (q (ReplayFast.packedGroup 6 0x118c10f836305c20e2c1c6804b069505ce10b82d506fa1fac3d28173043e118c230840f07560d8c0bb8885095a0b841c6805b00960a7c0da85d080eb0f8c220831703b6085c16a810506fa0bc428e857d0336093c0068135046e1fac0b98075043e103c1d5836308a6157c2b385150a660b841c5838d00960a7c19e43e3820a075418b83e30aba15f43d683dc87c720841eec4950ca50e4e23283370537182c14d861a866f11642328392843f0cdc2e2821f0b9d0f663d285810b0e149409a81bb09710ec60ec861a875f00a41a280a086030c5c1e4830106a10e8e0d883998216000a159c5c70c461334131c7b104c60aca1cac5c70e4a18521b7c3b1000509063f58241072606cc1ca836f0c290e5603485630762171a0d9c2570c1621fc0d943938c4620d43d8868a870b012c1c5404d86fa01320f2c63d03ca17ba1c1c32b08a504460c683df022a05640888142853b013c050428f851e0f0c1f840c982a201ec14e80c886e72124373434b853e0d2a07ac1f90e15039607280f500310dbe361821706b10d96440855886a701ec079809f069b009402187be85cf13dc2a241b3842e06ca099c4ef05cd035609980d4869704cc42f433d8266224219dc13310310ce609984c4823f04cc08f433382661ce218ac13309450bfe09984ea85e704cc2544037826600da174c13309690b9e0998508852b04cc14a42d186fa21aa15ec1fb05f50aee174838c813b027402187dc8573220400142a9889a0bca0b2c46502c9030e23280c28157110c055401381de004a153c44708090a7601e804e851f110c1734271870a127a118c385057108961c282bc83d70e4c38340f181e21c1a07ac0f50e0d0396072870681e703cc38341dd86721c1a0ebc34b0e0d07161688706833f12743834197869a1c1a0c5c48f0e0d03b6076870682a709c41544147841211ca0a2c49b0e0d04ce01c86ae82530b0c1b28390824f0554109832c8223075c22840e1821604a415d80e0816b117c05a87091039042607783a282070a5c22b40ab88b20f041fd817f08122192052c33b03d9024e12581ef014e02fa02ac069083d00c60ff8482804f077430f40158646009a009c19300a9000600986870206000411780930eba1ee40524001802a1bc4084865305be19b433c81d10bc602ac30f82c104421d74000839903890006018818d000104260d68111075e05540e241038d0e124c37881090ca6040c3ae41098e4a04242f181db0cd9040e24986f103aa077c33681270c3d00563ae80ff020606b404980150ca504ae3d486e08213108c3ae80fd035902ae37882250bc5005e1b9836f0539004e3438013002e206a000c0010155014e0008052820b00040cb404f8002013a05fc001046101de0008076813b00040954099800207aa02bc001033d010e000818a80830004099403f8002015a01cc0010e1900660008042802f04143ae401583aa19b2009c0010d0e0824102870d038900161bf80bf0719000e00280018132000422a80030082000c0a2809900020f9c1c182ff06a60a9c2b68019002a09fc19e400185fe05141a98003054e15b404c8019002a0a3c29e800100260e0c13f83148027000401f82a70072051404e82b901320064009834f052100060018145002e004c04c8147031a165c1a9828f0a7a124c2b5845907f6000408483828003051400080988213000c153856d028a0d4c17f84090212112c00c8015058e09fc1df85570faa1caa0a2c003054e051404c833307060d0c01c8019002612640a983dd0a9d0106020809886670ccc1ca80988667051400183330aae0264153856d09160f6429e43338132006400a8333060d0cf61838556828b000c29a81450706026400c8003002a122c452853d067a158c1f18315862a155a1f1c003054e15b41ecc27f05fd05160018099021212640a2803f054e00e415c80990032004c0a983dd0f190ea61018008813302642df4353813a16f2055c3a901550cee1d48352830f0cec0c34197832e061a1eac7c9030d0b9e1d482e680c301840c342c18582061a1e9c889030d08f61d4823c82eb05d40c340dd875203721e8c847030d0ee6291818683d707ac0c340f9875203e21dac78b030d04b60968186825304a40c341318262061a138c271030d0e761ce8186825f04bc0c3434187520faa15dc3d3030d0a661ec8186852f0f540c341d787520aea06bc3a901ad072e1d483e8816f0ea405b4041891614f201fc2a703ae164c1da80990b7e00e400c8013007e16941f38153069e000201fc2a7007e16bc0eb8593013216fc001856d076a0a6424585bd013216fc0208019002e170c20a827f0cf616e201fc0990b7e122c1538297007e006400a81ca854f026424d85be83af075c147c099091616fa0ebc3b50b7a0a5c04c85bf03ae0a3c2dc83d10b6d0a3e04c85bf067a163414785a507ba16da0ebc3b50b7a010414c8415052e006400b80030772061c0eb85a506820a3e2e180990b7e00fc00c8013000600543be856d057a09fc15385ae83af006404c85bf0212004c00a828f03a2075c2cd87470b190a3e0848019013216fc009800304be0a3c0a2c34f02890ed604c84170b7e0e5600188a486830514084433d83ae04220a2c1d70ac5027604c85bf07c6005c00987488133042419e81090006004c1fb8039008200fc04c87510826) (ReplayFast.packedGroup 6 0xb5c0bf820104e504be09f88b28207084c3a08002808f0fec213404587920e0a003c2c705fe0ccc278826f008e0a1c00380450f2e040a096c2210f4901f61b0807c82230fcc1fd811105ad044e1b08468819f081416b403b8076038c0674103849a04cc12d41019042041207ec1e10bbd03e6004867f0d1a000432d40f5825a1fa206ac069004a0a72068c069075d024e014809280e704bc14c807281830a94151828881670d0c08140b190621cfa053c07b066a0c3c05b83050f7e1edc064817101a20b22052c22104460ea4125409387c2052203bc361033d017602e8076810308cc0e6407781b2130c2414075825e0a641ea80738472010c05f87ec809b07740284017800603fc00b404b818a1b9201fc7430e2a1a8201bc02903ae027a011c4530ac2215200bc08100ee0504011804302d900460eb8826801b042401f400b82ee0cec1c6400183aa002c000804b044608841be84750882113c006804d00220b540ed81b9037e053c09a851f006e005c2f3403788b212e200bc60101d2005a008c00d0016012c111803703b6004201bc04d006e1f342fa403783a620f2008c5d90b9e08342e2400d80160004025822304420df418b8475089e06fc0068363029e04d4058851d0d1614ac101838d04e2034c052400d83b6012c0df81b903b200dc00082290456088c220800d0d16188c361820300e500361be831708b20da4006852b0a5a14bc28e857d0e221c8417c81a508d2114c1f78419075609b41738380801b0da422c837d062e05dc1c580750a3a15f4433800d05ea0be40d282e905b60044286816707560b3c22982a3104901d622c855d0ade114c40b84690842080415182cf0a1a0ba42ca85910b52162c2d081130fc100de18b8037014e02c4049807481630da422c837d05aa03140cd85130a5602ca053c0370002012c111822106fa0c5c220868b040601d41b183010de606fc0a78135014a14740698874812700dc000804b04460c5c23a844f03e6080c3458459051e205203ac07503b20d6430a407580e6012c11181d90c1613343d840738ede06bc0348412806f012c111804d006e0d7405340378096088c02687cb009601cc049807508ee088c0268221016202940748001009608a4115837d062e076c2c585d90bce0b5401b40b1800207640a78614814f07642f54037818a066c01b409380e6012c111804d04420df418b84410b0e160c29285330e42114c0ec81bf026a0be413e838f01a6024c052c1950495024e30585eb041a185203ac04b04460134000822106fa11040d2868b0c0207bc05380410516076c2f3407388ea00042278270809b080c43c400b800211d422782710016190c000865708b2012c111863f04420df418b844103b206fc0ed86070b960654327804d0496034c074804f0bda0da425e82010c4e0ff408a814d02b1013622c837d062e07cc10385ed06d2120c1f8856f0af2147429982f904fa0e2a005c0010cae166402686490016193a026c459009608a4115837d062e110416a8073018a00dc28e80f9096500de1b085130a561f640bb838d01620cea00bc24b032a09c2005c27905be114417880d703b2076c0b9400183b2013403a83170096088411180a503b6110400584530ace14cc2ae851d009a03042af85150afa08a4115818906fa0034178824f04121254049838b02ee00dc2a280d50d820004239801707da0e044348435067a0b0c15440d582ee0b54170827b0551024e24a820906ae024c2ff83630d82000423940c1892a178a026c3170882002c22985650a22159c29981db014a012c114822b04460df406a804d02ee0b2c1ab838f085a036c1f9814707e603042f8400b83b2076c0258223044211040ea81bf01ea144c0c2800b06de0e52005c217062e0b540058189041e095c0f680fd00b604041aa8310801706cc1b182e300b6095c0054185814a075425b40f586fa0c5c28e813505f203d4133818507ba0f240b941b3843e0a6a0c2c20f07320e520bbc385071903561be855d0a3a0034178824f0ace14cc2be80d500220aa41bc888702cf101c0c2816705420e2c1b3833a81ab0df42ae851d001a0bc412785650a22159c299857d01aa0cec44c40a583b2029207cc43703820bd2052c04b0446088407c81d503120f7410b80750e9a0292049c0e9012503e6025837d062e20841de855d04ee070c193409181220e32052c217014903d631f867d0b9e01a40d9404b80960bc408280d703b607640ea8317088203d422c846501f2114c2ae857d04820f8c32b40f987860ef40b980f900ea188a07cc3bd01f21bf424a86e481f3045c3d883bb01f205dc2e740f580960bc408280d703b607640ea831708821e941cf85810b0607d4388872108a605cc07a836f00e903d606b82b3077606ec2ec85e70bbe174c2f1811704c20f3c3d883a70b92173c1f980f4837706ec34b8069074506ee1dd802902ee1bf40ca81b58f32153a0bbc029022e0afc0a481950d8105ce32485cb0c0e190c15f864e8097075402581770cae11640b941778096076419b817385aa0df422083d8829f076c0ec85c70c460ec422c819b0ade0c4c131404b820a076418b83e300960e4c1cf8075892a187a025c3e308820c5c0ed821705aa04141be82f100ea144c295855d08a620841e181730b02161c292824f026a06ec0a784b908ca))) (q (q (ReplayFast.packedGroup 6 0x58c03d828d0c3500be04f8029076a0c1c204823d075900b6372801f06e60b54186837d0096069c0ff85170e3614143ec828501d20c0a00ec4990eaa1b82003c145001a00b41b08499089e02141b9802f08a20f4c370869b0b6a1a4c0ab861b063e00ec2058407003a0fec081806d003e001c3c4803105b1001e1fc84590ade15d42bc857d09fe14cc1a88005043a001a00ec31f058e0d8422c84690e6215d42bb837f06fa0dec27f8511033a0074141403b858e0d8422c803b109a11a201dc31f058e0d8422c83fb07f20fd4081806d003e1cfc1bf837d06f6057417f842b09e2133c2a5854d0aa609bc38884ff0a6607c401880df0f2d00be006802d06c20dcc05b803b08ae0eec01780490d360ac4307830700f6197c0908053078e205a029c409089e053400481d100da04cc0e9850480931024221836108b20c7c16380b080771264095849900a60b7c177844306c2116420482b5058e09fc1df83fb07f20fd439f868f0b5a1b24081837f00da016402e8797007615bc2bb857d0a222114215816102ba012419c403b87f6040c036827f09321164233846d03e60b9402b835f0222074401d405d88121164295852d0a6215f43888511108a11b4215822103e61eea02cc0d301d21e5c282852d0e2200c2029c2df05de110c1b0869f0d32069c16a837d01aa145c38d87d90b0e0a1402d853300e20242016c493005900ee307827f0c2d00b6372814506e612643798451016e1a8c042827f0da20ac41838623074219c40a5812108120efc081817f111a0c9c2a4401b8d4609fc368400d89261f1c1b9844f093200341a78347067e065c34b86c102de09fc082400d828a0dcc24c800d0eda006c00b86bd08a20f7c15880dd0d72023413f869680370034227802d0012006c03680c10d7900b61b9800d0eda16a422c802d00da040c1fd803b0c2a05fc35e83b906ca057c10a803306d6141201dc10306b2005c1e982150cc6102428282a706d21e6c200402d86e600343b6802d00761a5c029827f0d7a0ac435c405387a600b201dc00d005a1db41e98373002e198c111808101461af2016c00d00371af41dc8755001a18541b9876d0d2e02dc13f86b9060e01ec192400d801a113c1b9801b116600bc01682970eaa029c30d866903a201b43e68103048e092405280aa805b1264459800d005a0d040308119055500b6006837308b20ee413a80b700da12fc1bb803b10d608942c087ff0e2221ec0188504803712640068373003600b4095402f893204aa016c059005a0dcc22c802f08d100b6006837308b20fec081806d00b200bc018846d0a0a07cc016402f86e615bc2bc857d0a6603541a8845101661a6a016c3fb00b2019c07483db01420bb41b88053020601b42278009015a1e2405c856f005e15f401680d5016501661ab836910f6141200dc45908ce22a430b86c90772006c43585810b0a1c44288805907f6040c03680310a0a04f403380e90142017440b835702fa02f4016405988b211a442c816704c21a6200dc3b90782102422185ad08b2020c00d84690ade15dc387851100b2109200dc36902ce0e241c3850504a609843d5806701d21a642a680a109fe006a041c5ad0d1e119c1fd83f907ea040c0ae806d006600c4282806705fa017607582e480670f0420484430ade15dc387851100b210aa006c49906e61164227801702560b042218409006601741fd810300da00342b7857d01aa11e41bb8083028e1b2407c80cf0221020e09784be801b116423680310f1207cc28280090282019c006405d88b211a41608499025615bc2bb857d0a22035442c805d0562228434d405d8582005c24c80d7026a1a62019c01706ae0da40b3850500ce03a41ed887d0212020c2b980cd01760174156803282cf0d5c1b482eb00ce14120b2c17f07f61fca076c0ed0a09035622c82d0807b00f406a410f887620ea051c10f0145056622d83f5043505561fa828081bb037422b414f8dca1b2435e86e7029a031209fc201027d05360fb81f9020601b20a5c1d100d9012e02586e682931b4422c86d2828f21a415386648287050c2a7405d80ba0b5a051c0a305ad040e08182d6824f049c16b41438e820b5a0a0c2b705ad04a60c782d68247095416b411f838e0b5a08ac19105ad015e02b82d6817b02f416b402f805e0b5a01ac1550069043e0c682d680670554019410d821e0b5a07ac21305ad03663a982d68153082c16b4097809e091407a408f812e1e0202ec219056d009e1e582d6802b009c37886e1002a145c2ba88bb0062137a013c1450de1005637888bb0de2018c0d181ff06da04342f1805f0d9a009c450801509be051434f83ff015219e406c852d06ee05d41c880b7011e0c24038805c821b07fc20186cd067e0ac442883b90c3e074405b87c50cd9036e0a081430052072a061c4f309a209ac09183b28183080c15c401d858e07c40c1801d0859028e1f081150a7101661e08409058e0b2c1be837f023d0086000832b044606840fc843b08be205c17d856f0af20f0c1e484e50afa14cc0f381e901860dd423d8165029600841c081290a82151c26382f30966036c051805905b90076137810d09e2007406082fe80a7014c16b413f88b203641be8319098102361f3834f094a00a412f808c826b0d0c1f384a500520974046c291046203bc0464133872e) (ReplayFast.packedGroup 6 0x2c02b8028802f06540068459004e1b8c00185df00760da400b81290a9e1a6c070832b076e0fc403081fb07e602a43414017801a009c37180030bbe116401d8201007e1a6c195803307e1000600680030bbe009c37186930b6a067c00081f301ea080c005868306d2006400b8669004200fc34d4019804e1b8c24185750e42000c2ef861b0056007400185df004e1b8c06280e70d7a032c1a2803c8003000c2ef8019033e009c371800d0496034c02c80ef06d21f3435e8321006a19a400b87bf0d920df415d8000806b000c2ef8019033e009c371824b00b21f3435e8321006a0ec40278123073604a4047854e806b003401386e306d2116400185df007608040ec82fb0c3600fc019c3b701c2153a00cc0270dc6000c00c85de805b015c0d7402b8c36009c37180030bbe120c2ba87210002007636487bf00c5000600185df004e1b8c00080e70cd200ac04c4019832a010430d81d90fde19a2001c0270dc601743348035033e0074370843b0032000c35e832906da01441fd80f5008e114c016855f0d061454117805f0d92047c07280890065011e01386e30dfa20cc0254003806a067c02e8669004e1b8c023823f00061bf40324003806a007401386e3008e07cc0cf80f50fee1c4c2ba8721047e10ec370805d0cd2114c00181e307aa186a023c0270dc606b41a480328033002c00c80230d79006601386e30032002c0f1832c8033009c3718329001600d4076819f0dc2007402e8669010a1fdc028835700ce092c0bc804700320722023c3bd08122084290804680cf0b7c01386e308761164110822f073e1a0c12180b50c3601cc34d4051804e1b8c01a801d0876067c02e866900c2078c37e804b82b601d430d4035806a014402581ac80a301743348051004e1b8c2a787b9006501961ea88330c35017601381db0dc5012e01386e30016076c33481f3065e0da407a813f00ba1b240f183bb0c3602740c980650a9d00de01a81ac804f0514025800b00461af400f84930dca00dc30d849902061fdc37085b508b2009c089856f0aea15dc2bc851d0a2e144429981650d3600141e885df010e1b22025c4930dca12643708103006e186c0bf87f70b6a0dac2ba85770a2e14440b2869b000a177c02586bd00be1b241e88027003d012e05983c1084e102400f40378206124c37283cd03e6002c01b80050bbe051424c87f70dc201fc3c2869a806f124c372800b03e6126408187f70d7a051401b80050bbd00de24c86e1064601fc26c869b05aa2284364403581fe153a014c34903550066098854e80270774079844f005200dc1ce8079009602fc06d812500320714009803504ca0abc04581ea8097005c025841102d622b2011c023035d019608583a480c70764334406188b20bda02ec43b04a100d6057803480b303a4282405780ca1412029c23506e5014611d8372801310fc004404b822e024a024c1d706a500be065802e807f00a40ca83e5036900ee21d843f08820dcc36484fb0cd1005637084410616005434d81db03ae177a019c1e30c3500c60ea8669002e077c30d402583ae009407880a0805f08b424c86e2805b117c1b682bc8037043406c4003800600b41b940038346000c036802f03c6076c30481e5083a1ec400d402f81ee0ef421e831d06620cbc0f182110a0a06dc2048459024e0fec100811d10ae11ac0c0817b0ade1c3c2be80c310d621142878527018e0b3414982d2803703dc18e833103c6076c304859d0cb61dbc0fd801b01e900b6197818a80570f1430d402380d6141200fc48b06e500760c5837280370ef421e81cd0ade15f438783fb0102043c204811d044e030c0c08294802b07341e484aa801b12341b9400b842a1412002c48b0009002618b8022800f0d340644005801a12642278373000e0c2c1a7833f032e0014081812b0926002422884090062006c00e886907f601f42c040098d361b2437282c706fa11641b083fb0e6100160038197067e0d3c185800d06e6113c24c808500da00ac00485bb0d3e1b84366801508a209a41be82370a3a1c6c295858309261bcc22c836102d2001400540098926007c006806d000e0cfc0cb834f089e0dcc0168451003600bc0fe8008805f0d84204830b102e03142bb8579007e1a3c2d685110a6621644468155039d00260cb834f067e006c2278499029a07fc004850501d200ba018c37308b2052413f86a2805f015c0e8835e805b001c0cb8373003e04e4006806d067e0d3c18582df089e1a6c36486e5029e0b1c0258059001207f402b82aa803f00340368007067e00ac0cb834f061612641b9812b00721a6c364861b058e0df424986e5009611641b0805903e607f40de812d0229007601f86d107f60ad2003c14506e60034003801f00da1d540c38103003a1dac2da861b01f6009e0bf845907f6044c019815e803f0dcc0068007003a0b7c0d1875509261b9401686c9003e1414018857b09ba009c014861b00de07440288668804f141424986e5000e003401780e3019207fc03181a30cd206640d482ab020e009a017c1a305be200a013c0bf0a7d007e00e875509261b9422c801f05be126422780e90a9e00ec013856f0e1e15f40178151013e19a403c80490812211415382210012081c12580bf03a2186a024c29702a500be04a802e804f0d84089878907f6009a01dc0e90136)) (q (ReplayFast.packedGroup 4 0x1541ab81af03e6080c1eb4007801a000437080030bbe009c371803b008a1a6c00886bd00d2004c18b86c9000e19a40ec83a30c35004e00886bd004e1b8c00185df0076003400086e1008a1a6c2298821077620cc30d83cd012e0342008c0270dc6003400086e106420402006c0270dc6000437080030bbe00ec00680690d7a004c2af881d00221a6c334804700921ff42294013803a000c2ef800d00d21af41b6854f00021b8438884010035004600185df001a01a435e80010dc2009c371803b103a1a6c0ec861b079a03d400e80030bbe003403486bd06da016c01386e300021b8420085750a2e0c44364854f0692004a006c0030bbe03cc01386e300021b8401d81af01ea080c34181cd0aea1c84006866903b2005430d80110d36207408c86bc801b06bc07a80010dc2009c37182030d0607342ba87210006177c01d8047009a114c364831b0d3600942a7804310de06c2004c1ab020e009c371813b03b2046c0e486688003067c00080270dc6005c30d80090d0608bc0314009803a005c30d80010442009c371800d08b2000c2ef81fb026e0064004401d8016000c01685de803315bc2be87a50d92001c0314009802e186c0008221004e1b8c00684590006177c01d869b005e0cac00482fb0d920d5c03b80550d79005e00185df002e) (ReplayFast.packedGroup 3 0x39000e0004004800b0dc6126400280030dc10026000864f003e00243714007801a000432780fd000e00360a286e280170004327800983c2177c003c0010062193a001c00f0bbd000600086e5042e00da000c0010dc20034003855f0e22000c07a836b0015000e0a180270dc6000400185df079a186c4198011000e1594288855f0e2214542b484d3001a1b8401d86930fee05940bf841b039a0dac1ad82c50d06015c01186bd06c2056410d8061062a10d402984ed05c209640044011800e157c388800d004e1b8c00185df06420c5c35e86c900d2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h50 h58 h64 h66 h73 h96 h113 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1520,Z2805,Z3978⟩,⟨(R Z541 u73 73),Z1836,(R Z3236 u64 64),Z4058⟩,⟨(R u65 Z849 65),(R (R Z2217 u105 105) u123 123),Z3656,(R u65 Z849 65)⟩,⟨Z1198,Z2404,Z3882,Z1198⟩⟩,⟨⟨Z164,Z1553,Z2871,Z3996⟩,⟨(R Z598 u92 92),(R u37 Z1907 37),Z3317,Z4111⟩,⟨Z926,Z2235,Z3719,Z926⟩,⟨(R u57 Z1248 57),(R u113 (R Z2537 u97 97) 113),Z3907,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z328 71),(R u128 (R u96 Z1641 96) 128),(R u57 Z3003 57),Z4020⟩,⟨(R u7 Z714 7),Z2011,Z3433,Z4136⟩,⟨(R Z1017 u92 92),Z2262,Z3820,(R Z1017 u92 92)⟩,⟨Z1353,Z2654,Z3936,Z1353⟩⟩,⟨⟨Z456,Z1752,(R u57 Z3116 57),Z4039⟩,⟨(R u96 Z787 96),(R Z2138 u58 58),Z3582,(R Z4154 u50 50)⟩,⟨(R u7 Z1137 7),Z2341,Z3860,(R u7 Z1137 7)⟩,⟨(R u28 Z1410 28),Z2689,Z3955,(R u28 Z1410 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1530 96),Z2811,Z3982⟩,⟨(R u28 Z549 28),Z1844,(R u128 Z3296 128),Z4062⟩,⟨Z881,(R (R Z2222 u105 105) u123 123),Z3665,Z881⟩,⟨(R u96 Z1213 96),Z2437,Z3886,(R u96 Z1213 96)⟩⟩,⟨⟨Z187,Z1571,(R Z2883 u64 64),Z4000⟩,⟨Z635,(R u101 Z1932 101),Z3328,Z4116⟩,⟨Z947,Z2239,Z3756,Z947⟩,⟨(R Z1313 u58 58),Z2594,Z3921,(R Z1313 u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R u128 (R u96 Z1648 96) 128),(R u57 Z3013 57),Z4025⟩,⟨(R u71 Z739 71),Z2029,Z3447,(R Z4141 u50 50)⟩,⟨(R Z1022 u92 92),Z2266,Z3826,(R Z1022 u92 92)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2664,Z3941,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z482,Z1773,(R (R Z3179 u58 58) u64 64),(R Z4044 u50 50)⟩,⟨(R u96 Z796 96),(R (R Z2164 u105 105) u122 122),Z3611,Z4158⟩,⟨(R u7 Z1149 7),Z2345,Z3864,(R u7 Z1149 7)⟩,⟨Z1470,Z2694,Z3959,Z1470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1534,Z2829,Z3988⟩,⟨(R u28 Z563 28),Z1869,(R u128 Z3301 128),Z4089⟩,⟨Z899,Z2226,Z3699,Z899⟩,⟨(R u96 Z1222 96),(R Z2461 u64 64),Z3899,(R u96 Z1222 96)⟩⟩,⟨⟨Z293,(R u96 Z1581 96),(R u57 Z2919 57),Z4009⟩,⟨Z664,(R u37 (R u7 Z1962 7) 37),Z3339,(R Z4121 u50 50)⟩,⟨Z958,Z2243,Z3761,Z958⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2618 u49 49),Z3925,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1677 1) 37),(R u28 Z3062 28),Z4029⟩,⟨(R u71 Z751 71),Z2055,Z3501,Z4145⟩,⟨Z1060,Z2271,Z3830,Z1060⟩,⟨(R u28 Z1396 28),Z2675,Z3946,(R u28 Z1396 28)⟩⟩,⟨⟨Z493,Z1799,(R (R Z3184 u58 58) u64 64),Z4048⟩,⟨Z802,Z2170,Z3644,Z4162⟩,⟨(R u71 Z1172 71),Z2362,Z3874,(R u71 Z1172 71)⟩,⟨(R (R Z1498 u89 89) u125 125),(R u113 (R u101 Z2745 101) 113),Z3964,(R (R Z1498 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1540 96),Z2860,Z3992⟩,⟨(R Z593 u92 92),(R u101 Z1892 101),(R u128 (R u96 Z3308 96) 128),Z4106⟩,⟨Z908,Z2230,Z3712,Z908⟩,⟨(R u57 Z1239 57),(R u121 (R u113 Z2523 113) 121),Z3903,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z319 71),(R u96 Z1585 96),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4015⟩,⟨Z699,(R u101 (R u71 Z1988 71) 101),Z3385,Z4132⟩,⟨Z970,Z2256,Z3786,Z970⟩,⟨(R u28 Z1342 28),(R Z2645 u123 123),Z3930,(R u28 Z1342 28)⟩⟩,⟨⟨(R u1 Z405 1),(R Z1735 u50 50),(R u57 Z3106 57),Z4033⟩,⟨Z771,(R u57 Z2074 57),Z3566,Z4149⟩,⟨Z1124,Z2330,Z3837,Z1124⟩,⟨(R u28 Z1403 28),Z2683,Z3951,(R u28 Z1403 28)⟩⟩,⟨⟨Z526,Z1818,(R Z3232 u64 64),Z4054⟩,⟨(R u1 Z814 1),Z2195,Z3651,Z4166⟩,⟨Z1182,Z2383,Z3878,Z1182⟩,⟨Z1509,Z2767,Z3973,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1527 96),Z2806,Z3979⟩,⟨(R Z545 u73 73),Z1839,(R u128 Z3246 128),(R Z4059 u50 50)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2218 u105 105),Z3658,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1201,Z2432,Z3883,Z1201⟩⟩,⟨⟨Z184,Z1566,Z2875,Z3997⟩,⟨(R Z621 u5 5),(R u37 Z1908 37),Z3318,Z4112⟩,⟨Z938,Z2236,Z3721,Z938⟩,⟨Z1288,(R u113 Z2570 113),Z3908,Z1288⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u128 (R u96 Z1642 96) 128),(R u57 Z3010 57),Z4022⟩,⟨(R u7 Z720 7),Z2022,Z3437,Z4138⟩,⟨(R Z1018 u92 92),Z2263,Z3823,(R Z1018 u92 92)⟩,⟨Z1358,Z2655,Z3938,Z1358⟩⟩,⟨⟨Z459,(R (R Z1761 u66 66) u97 97),(R u57 Z3117 57),Z4041⟩,⟨(R u96 Z790 96),(R Z2140 u58 58),Z3585,(R Z4155 u50 50)⟩,⟨(R u7 Z1139 7),Z2342,Z3861,(R u7 Z1139 7)⟩,⟨(R u28 Z1414 28),Z2691,Z3956,(R u28 Z1414 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1531,Z2815,Z3983⟩,⟨(R u28 Z552 28),Z1866,(R u128 (R u96 Z3297 96) 128),Z4063⟩,⟨Z892,Z2223,Z3670,Z892⟩,⟨(R u96 Z1217 96),(R Z2456 u64 64),Z3895,(R u96 Z1217 96)⟩⟩,⟨⟨(R Z189 u66 66),Z1572,(R Z2884 u64 64),Z4001⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1936 101),Z3331,Z4117⟩,⟨Z948,Z2240,Z3758,Z948⟩,⟨(R (R Z1335 u89 89) u92 92),Z2600,Z3922,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u7 Z343 7),(R u96 (R Z1653 u92 92) 96),(R u57 Z3014 57),Z4026⟩,⟨(R u71 Z742 71),Z2031,Z3458,Z4142⟩,⟨Z1032,Z2267,Z3827,Z1032⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2665,Z3942,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z485,Z1787,(R (R Z3180 u58 58) u64 64),Z4045⟩,⟨(R u96 Z798 96),(R Z2165 u105 105),Z3620,Z4159⟩,⟨(R u71 Z1161 71),Z2346,Z3866,(R u71 Z1161 71)⟩,⟨(R Z1494 u89 89),Z2696,Z3960,(R Z1494 u89 89)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1537 96),Z2853,Z3989⟩,⟨Z568,(R u37 Z1875 37),(R u128 (R u96 Z3303 96) 128),(R Z4091 u50 50)⟩,⟨Z901,Z2227,Z3707,Z901⟩,⟨(R u96 Z1225 96),Z2483,Z3900,(R u96 Z1225 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u96 Z1582 96),(R u57 Z2921 57),Z4010⟩,⟨Z668,(R u37 (R u7 Z1971 7) 37),Z3351,Z4125⟩,⟨Z961,Z2252,Z3762,Z961⟩,⟨(R (R Z1339 u89 89) u122 122),Z2619,Z3926,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z1712,(R (R Z3073 u58 58) u64 64),Z4030⟩,⟨Z758,Z2061,Z3515,Z4146⟩,⟨(R Z1075 u69 69),Z2275,Z3831,(R Z1075 u69 69)⟩,⟨(R u28 Z1397 28),Z2680,Z3948,(R u28 Z1397 28)⟩⟩,⟨⟨Z503,(R Z1813 u97 97),(R (R Z3209 u122 122) u125 125),Z4049⟩,⟨(R u96 Z803 96),Z2191,Z3645,Z4163⟩,⟨(R u71 Z1174 71),Z2372,Z3875,(R u71 Z1174 71)⟩,⟨Z1500,Z2753,Z3968,Z1500⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1541 96),Z2862,(R Z3993 u50 50)⟩,⟨(R Z595 u92 92),(R u101 Z1901 101),(R u128 (R u96 Z3309 96) 128),(R Z4108 u50 50)⟩,⟨Z917,Z2231,Z3713,Z917⟩,⟨(R u57 Z1242 57),(R u121 (R u113 Z2525 113) 121),Z3904,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z320 71),(R u96 Z1586 96),(R u57 Z3000 57),Z4016⟩,⟨Z700,(R u101 (R u71 Z1997 71) 101),Z3386,Z4133⟩,⟨Z993,Z2257,Z3787,Z993⟩,⟨(R u28 Z1344 28),Z2647,Z3931,(R u28 Z1344 28)⟩⟩,⟨⟨Z440,(R Z1737 u50 50),(R u57 Z3110 57),Z4034⟩,⟨Z773,(R u57 Z2076 57),Z3569,Z4151⟩,⟨Z1125,Z2332,Z3854,Z1125⟩,⟨(R u28 Z1404 28),Z2684,Z3952,(R u28 Z1404 28)⟩⟩,⟨⟨Z529,Z1819,(R Z3233 u64 64),Z4055⟩,⟨(R u65 Z840 65),Z2203,Z3652,Z4167⟩,⟨Z1186,Z2385,Z3879,Z1186⟩,⟨Z1510,Z2768,(R Z3974 u50 50),Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u96 Z1528 96),Z2807,Z3980⟩,⟨Z546,Z1842,(R u128 Z3291 128),Z4060⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z2219 u105 105) u123 123),Z3661,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1203 u32 32),Z2435,Z3884,(R Z1203 u32 32)⟩⟩,⟨⟨Z185,Z1568,(R Z2880 u64 64),Z3998⟩,⟨(R Z625 u5 5),(R u37 Z1911 37),Z3321,Z4114⟩,⟨Z944,Z2237,Z3722,Z944⟩,⟨(R u28 Z1299 28),Z2583,Z3916,(R u28 Z1299 28)⟩⟩,⟨⟨(R u7 Z339 7),(R u96 Z1646 96),(R u57 Z3011 57),Z4023⟩,⟨(R u7 Z722 7),Z2025,Z3439,Z4139⟩,⟨(R Z1020 u92 92),Z2264,Z3824,(R Z1020 u92 92)⟩,⟨Z1367,Z2656,Z3939,Z1367⟩⟩,⟨⟨Z478,(R (R Z1763 u66 66) u97 97),(R u57 Z3118 57),Z4042⟩,⟨(R u96 Z794 96),(R Z2141 u58 58),Z3589,(R Z4156 u50 50)⟩,⟨(R u7 Z1145 7),Z2343,Z3862,(R u7 Z1145 7)⟩,⟨(R (R u28 Z1416 28) u32 32),Z2692,Z3957,(R (R u28 Z1416 28) u32 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1532,Z2817,Z3985⟩,⟨(R u28 Z558 28),Z1867,(R u128 (R u96 Z3299 96) 128),Z4064⟩,⟨Z894,Z2224,Z3689,Z894⟩,⟨(R u96 Z1219 96),(R Z2458 u64 64),Z3896,(R u96 Z1219 96)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1574 u32 32),(R Z2885 u64 64),Z4005⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 Z1938 101),Z3333,Z4119⟩,⟨Z950,Z2241,Z3759,Z950⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2615 u49 49),Z3923,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u1 Z1666 1) 37),(R u57 Z3015 57),Z4027⟩,⟨(R u71 Z748 71),Z2033,Z3469,Z4143⟩,⟨Z1051,Z2268,Z3828,Z1051⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2666,Z3943,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z1788,(R (R Z3181 u58 58) u64 64),Z4046⟩,⟨(R u96 Z800 96),(R (R Z2166 u105 105) u122 122),Z3632,Z4160⟩,⟨(R u71 Z1165 71),Z2348,Z3868,(R u71 Z1165 71)⟩,⟨(R (R Z1495 u89 89) u125 125),Z2700,Z3962,(R (R Z1495 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1538 96),Z2856,Z3990⟩,⟨Z574,(R u37 (R Z1888 u5 5) 37),(R u128 (R u96 Z3305 96) 128),Z4104⟩,⟨Z903,Z2228,Z3708,Z903⟩,⟨(R u96 Z1226 96),(R u121 (R u113 Z2516 113) 121),Z3901,(R u96 Z1226 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 Z1583 96),(R u57 Z2924 57),(R Z4011 u50 50)⟩,⟨Z671,(R u37 (R u7 Z1973 7) 37),Z3382,Z4129⟩,⟨Z966,Z2253,Z3763,Z966⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2620 u49 49),(R Z3927 u50 50),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z386,Z1723,(R u128 Z3095 128),Z4031⟩,⟨Z762,(R u57 Z2067 57),Z3545,(R Z4147 u50 50)⟩,⟨Z1076,(R u101 Z2304 101),Z3833,Z1076⟩,⟨(R u28 Z1398 28),Z2681,Z3949,(R u28 Z1398 28)⟩⟩,⟨⟨Z512,(R Z1814 u97 97),Z3211,Z4051⟩,⟨(R u96 Z804 96),Z2193,Z3647,Z4164⟩,⟨(R u71 Z1175 71),Z2374,Z3876,(R u71 Z1175 71)⟩,⟨Z1505,Z2755,Z3971,Z1505⟩⟩⟩,⟨⟨⟨Z160,(R u96 Z1542 96),Z2863,Z3994⟩,⟨(R Z596 u92 92),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 (R u96 Z3310 96) 128),Z4109⟩,⟨Z921,Z2233,Z3716,Z921⟩,⟨(R u57 Z1244 57),(R u121 (R u113 Z2529 113) 121),Z3905,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1590,(R u57 Z3001 57),Z4017⟩,⟨Z704,(R u101 (R u71 Z1999 71) 101),Z3388,(R Z4134 u50 50)⟩,⟨Z999,Z2258,Z3789,Z999⟩,⟨(R u28 Z1346 28),Z2652,Z3932,(R u28 Z1346 28)⟩⟩,⟨⟨Z452,Z1749,(R u57 Z3111 57),Z4036⟩,⟨Z776,Z2086,Z3570,Z4152⟩,⟨Z1128,Z2333,Z3858,Z1128⟩,⟨(R u28 Z1408 28),Z2687,Z3953,(R u28 Z1408 28)⟩⟩,⟨⟨Z538,Z1824,(R Z3234 u64 64),Z4056⟩,⟨(R u65 Z843 65),Z2205,Z3653,(R u65 Z843 65)⟩,⟨Z1189,Z2388,Z3880,Z1189⟩,⟨Z1518,Z2792,Z3975,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u96 Z1529 96),Z2808,Z3981⟩,⟨Z547,Z1843,(R u128 (R u96 Z3294 96) 128),Z4061⟩,⟨Z864,(R (R Z2220 u105 105) u123 123),Z3663,Z864⟩,⟨(R u96 Z1210 96),Z2436,Z3885,(R u96 Z1210 96)⟩⟩,⟨⟨Z186,Z1569,(R Z2881 u64 64),Z3999⟩,⟨Z628,(R u37 Z1913 37),Z3327,Z4115⟩,⟨Z945,Z2238,Z3753,Z945⟩,⟨(R u28 Z1300 28),(R Z2593 u122 122),Z3920,(R u28 Z1300 28)⟩⟩,⟨⟨(R u7 Z341 7),(R u128 (R u96 Z1647 96) 128),(R u57 Z3012 57),Z4024⟩,⟨(R u7 Z725 7),Z2028,Z3443,Z4140⟩,⟨(R Z1021 u92 92),Z2265,Z3825,(R Z1021 u92 92)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2657,Z3940,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨Z479,Z1765,Z3158,Z4043⟩,⟨Z795,(R Z2143 u58 58),Z3608,(R Z4157 u50 50)⟩,⟨(R u7 Z1146 7),Z2344,Z3863,(R u7 Z1146 7)⟩,⟨Z1469,Z2693,Z3958,Z1469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1533,Z2824,Z3987⟩,⟨(R u28 Z560 28),Z1868,(R u128 (R u96 Z3300 96) 128),Z4087⟩,⟨Z895,Z2225,Z3691,Z895⟩,⟨Z1221,(R Z2460 u64 64),Z3898,Z1221⟩⟩,⟨⟨Z287,(R u96 Z1580 96),(R u128 Z2894 128),Z4008⟩,⟨Z652,(R u101 Z1940 101),Z3337,(R Z4120 u50 50)⟩,⟨Z952,Z2242,Z3760,Z952⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2616 u49 49),Z3924,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R u37 (R u1 Z1672 1) 37),Z3052,(R Z4028 u50 50)⟩,⟨(R u71 Z749 71),Z2034,Z3470,Z4144⟩,⟨Z1054,Z2269,Z3829,Z1054⟩,⟨(R (R Z1392 u92 92) u123 123),Z2667,Z3944,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z1791,(R Z3182 u64 64),Z4047⟩,⟨(R u96 Z801 96),(R (R Z2167 u105 105) u122 122),Z3635,Z4161⟩,⟨(R u71 Z1167 71),Z2361,Z3873,(R u71 Z1167 71)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u37 Z2703 37),Z3963,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1539 96),Z2859,Z3991⟩,⟨Z583,(R u101 Z1891 101),(R u128 (R u96 Z3306 96) 128),Z4105⟩,⟨Z905,Z2229,Z3710,Z905⟩,⟨(R u96 Z1228 96),(R u121 (R u113 Z2519 113) 121),Z3902,(R u96 Z1228 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 Z1584 96),(R u57 Z2928 57),Z4013⟩,⟨Z675,(R u37 (R u7 Z1974 7) 37),Z3384,Z4131⟩,⟨Z969,Z2255,Z3784,Z969⟩,⟨Z1341,Z2630,(R Z3928 u50 50),Z1341⟩⟩,⟨⟨(R u1 Z389 1),Z1727,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4032⟩,⟨Z765,(R u57 Z2070 57),Z3563,Z4148⟩,⟨Z1123,Z2329,Z3835,Z1123⟩,⟨(R u28 Z1402 28),Z2682,Z3950,(R u28 Z1402 28)⟩⟩,⟨⟨Z525,(R Z1817 u97 97),Z3226,Z4053⟩,⟨Z811,Z2194,Z3649,Z4165⟩,⟨Z1177,Z2382,Z3877,Z1177⟩,⟨Z1507,Z2757,Z3972,Z1507⟩⟩⟩,⟨⟨⟨Z161,Z1545,Z2869,Z3995⟩,⟨(R Z597 u92 92),(R u37 Z1906 37),(R u128 Z3311 128),Z4110⟩,⟨Z924,Z2234,Z3718,Z924⟩,⟨(R u57 Z1245 57),(R u121 (R u113 Z2532 113) 121),Z3906,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z327 71),(R u128 (R u96 Z1636 96) 128),(R u57 Z3002 57),Z4018⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z2000 71) 101),Z3390,Z4135⟩,⟨Z1002,Z2259,Z3791,Z1002⟩,⟨(R u28 Z1347 28),Z2653,Z3934,(R u28 Z1347 28)⟩⟩,⟨⟨Z453,Z1750,(R u57 Z3112 57),Z4038⟩,⟨(R Z779 u32 32),Z2117,Z3575,(R Z4153 u50 50)⟩,⟨(R u7 Z1135 7),Z2340,Z3859,(R u7 Z1135 7)⟩,⟨(R u28 Z1409 28),Z2688,(R Z3954 u50 50),(R u28 Z1409 28)⟩⟩,⟨⟨(R Z540 u73 73),Z1831,(R Z3235 u64 64),Z4057⟩,⟨(R u113 (R u65 Z847 65) 113),Z2214,Z3654,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1195,Z2392,Z3881,Z1195⟩,⟨Z1519,Z2801,Z3976,Z1519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
