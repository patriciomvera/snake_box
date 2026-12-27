import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2221618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (lf 55528088969221) (lf 99135754527527676485877828) (lf 132506789388457)) (node (node (lf 774704907479523460) (lf 10201022488) (lf 774704907479523460) (lf 774704907479523460)) (lf 58827831861283) (lf 1744981) (lf 8121147495)) (node (node (lf 7822230220957885309074) (lf 11543756844) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3691421747) (lf 123709622493385) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 15302418532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685058205) (lf 1876069) (lf 3375425))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 12175328519692063703106) (lf 62129722712165)) (node (node (lf 3288473609) (lf 94568469331996) (lf 3288473609) (lf 3288473609)) (lf 97318390243469) (lf 118761551593620) (lf 15839494332)) (node (node (lf 118209782161559) (lf 12080627764) (lf 118209782161559) (lf 118209782161559)) (lf 12685058213) (lf 1810525) (lf 3391773)) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (lf 69823216672799) (lf 1892455) (lf 3244363))) (node (node (node (lf 13221798021) (lf 11543830572) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 15906480269) (lf 15906480301)) (node (node (lf 10134659219) (lf 94569274638376) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 118761685827734) (lf 1729451533659799616)) (node (node (lf 10805780631) (lf 1597498) (lf 10805780631) (lf 10805780631)) (lf 12282405033) (lf 121510330736797) (lf 3457321)) (node (node (lf 87045020344130017658339344) (lf 1032271) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 46734143692805) (lf 1908841) (lf 3490135))) (node (node (node (lf 22541666230281) (lf 15033171975) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 101553901350691461298487312) (lf 7584194609)) (node (node (lf 46731190509573) (lf 136350717116456) (lf 46731190509573) (lf 46731190509573)) (lf 62125695672361) (lf 48933972287513) (lf 3424517)) (node (node (lf 1286173) (lf 14227767360) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 6510321697) (lf 3424565)) (node (node (lf 6644129827) (lf 126458870415456) (lf 6644129827) (lf 6644129827)) (lf 7822338331541218279556) (lf 57731139051561) (lf 3228003)))) (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (lf 95119098552483) (lf 99135754527527676485861384) (lf 136905372803273)) (node (node (lf 385041) (lf 109961363914776) (lf 385041) (lf 385041)) (lf 96218878664867) (lf 51133264076869) (lf 8523800663)) (node (node (lf 30238247673875) (lf 12080144436) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 119311307448473) (lf 3227927)) (node (node (lf 2214846487) (lf 16643981379) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 13134568226422340206660) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 8412526037914533249156) (lf 7315529805) (lf 59930162339885)) (node (node (lf 10805715085) (lf 10469507100) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486564) (lf 52232775720983) (lf 8523817073)) (node (node (lf 7896026205551489900678) (lf 13087719478) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103366241058964) (lf 53332555767837) (lf 3178785)) (node (node (lf 18144022470681) (lf 14362001487) (lf 18144022470681) (lf 18144022470681)) (lf 4362477601) (lf 108203214782563847118798886) (lf 3178833))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 127005875314855) (lf 647239) (lf 69826572574823)) (node (node (lf 1220629) (lf 11274813480) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 48934106603593) (lf 3195139)) (node (node (lf 10805780617) (lf 14362001466) (lf 10805780617) (lf 10805780617)) (lf 16711606441) (lf 1826911) (lf 3244331)) (node (node (lf 123705863954585) (lf 125358553464916) (lf 123705863954585) (lf 123705863954585)) (lf 55531042021381) (lf 57731273498665) (lf 3359067))) (node (node (node (lf 79790579942186610048679940) (lf 15435874311) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879653543) (lf 123709085556881) (lf 8892402629997261095088)) (node (node (lf 117108257235091) (lf 11543199788) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 66526426767385) (lf 3522821)) (node (node (lf 51129237069845) (lf 15435874368) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026805) (lf 123710025179297) (lf 3359031)) (node (node (lf 93469629776035) (lf 126459138850916) (lf 93469629776035) (lf 93469629776035)) (lf 1630279) (lf 132506789404901) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 7969930299079227113608) (lf 9150634525732254580904)) (node (node (lf 1433745) (lf 117657945423896) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 12544182333624451366932) (lf 7986667575)) (node (node (lf 47832447000599) (lf 13893009460) (lf 47832447000599) (lf 47832447000599)) (lf 3959840787) (lf 136904298930329) (lf 3424537)) (node (node (lf 6375596055) (lf 13422420040) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 13134568224772871192612) (lf 3342663))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 14027432133) (lf 132507057823949)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488437388) (lf 103367511405016791359471638) (lf 8523751489)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 65424633159703) (lf 12839366271999406604316) (lf 3211559)) (node (node (lf 18143888220177) (lf 15301640271) (lf 18143888220177) (lf 18143888220177)) (lf 680003) (lf 131407277777063) (lf 3391829))) (node (node (node (lf 1630343) (lf 1597575) (lf 1630343) (lf 1630343)) (lf 1384489) (lf 1695943) (lf 110620845065368920025317422)) (node (node (lf 46731190509587) (lf 11274936360) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 53332287348761) (lf 3260675)) (node (node (lf 32437673631771) (lf 16107044922) (lf 32437673631771) (lf 32437673631771)) (lf 16711590041) (lf 69825364418591) (lf 3391789)) (node (node (lf 123705863905425) (lf 14228111444) (lf 123705863905425) (lf 123705863905425)) (lf 112713432342661) (lf 66527500755017) (lf 3342685))) (node (node (node (lf 6198790635083801870468) (lf 16644104312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15637749925) (lf 132506252353681) (lf 974947)) (node (node (lf 117108525703317) (lf 13892943916) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526761) (lf 136903762043093) (lf 3211529)) (node (node (lf 85837127663781805736280076) (lf 13422362691) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064504349) (lf 1013431976446263456) (lf 3506487)) (node (node (lf 55528088969251) (lf 131956831289446) (lf 55528088969251) (lf 55528088969251)) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 8560262142083443753096) (lf 7449960491)) (node (node (lf 927837191354318982) (lf 131951596797976) (lf 927837191354318982) (lf 927837191354318982)) (lf 90671650296583557193433100) (lf 119311307415701) (lf 16712007896)) (node (node (lf 84023517438318590189256710) (lf 125356405981236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136125460) (lf 6376104027) (lf 3195163)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (lf 69823216705591) (lf 129757943210148) (lf 3490121))) (node (node (node (lf 11074117765) (lf 10200743943) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 15906480325) (lf 132507057627309)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 122609976533143) (lf 8120967233)) (node (node (lf 10330573015638421454856) (lf 131953610063926) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437512780695877238806) (lf 15101305037) (lf 3326247)) (node (node (lf 53330676293661) (lf 16107044943) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 130857454854310) (lf 3539285))) (node (node (node (lf 40133315338245) (lf 1695879) (lf 40133315338245) (lf 40133315338245)) (lf 57727649128487) (lf 53331750395977) (lf 131407076245678)) (node (node (lf 46731190542357) (lf 123156577386536) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 53332287332425) (lf 3326211)) (node (node (lf 10404224882845128286226) (lf 1597504) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136351657033880) (lf 122609909481630) (lf 3440943)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (lf 117111747289221) (lf 62129454227529) (lf 3342687))) (node (node (node (lf 42334217805837) (lf 92369177608216) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 5704933395) (lf 811059)) (node (node (lf 117108525670533) (lf 125355869110316) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833297) (lf 123709622509721) (lf 3244303)) (node (node (lf 103914386137229) (lf 14228676692) (lf 103914386137229) (lf 103914386137229)) (lf 35738221912093) (lf 6778806307) (lf 3440955)) (node (node (lf 24741763391493) (lf 16107159664) (lf 24741763391493) (lf 24741763391493)) (lf 8486466157489704943750) (lf 136904835915945) (lf 3391851))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 99135754491495030974873608) (lf 136904835899593)) (node (node (lf 918820095555379332) (lf 10201071640) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994520702001000833058) (lf 48933972369477) (lf 8121147479)) (node (node (lf 7822230218758660702340) (lf 100067638165556) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 136904298930389) (lf 3358995)) (node (node (lf 8117414155484147122316) (lf 15435874371) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12684992669) (lf 57731139264581) (lf 3408193))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (lf 6641602578041397330052) (lf 1679555) (lf 59930565189677)) (node (node (lf 5435957257) (lf 98966515908636) (lf 5435957257) (lf 5435957257)) (lf 103915728511117) (lf 120960574849172) (lf 8523735103)) (node (node (lf 118209782145171) (lf 12214288438) (lf 118209782145171) (lf 118209782145171)) (lf 12685058197) (lf 53332555817045) (lf 3440925)) (node (node (lf 14966841503) (lf 13422805064) (lf 14966841503) (lf 14966841503)) (lf 12819218590) (lf 61029942616103) (lf 3260747))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (lf 88859811120685952352403462) (lf 8707854109071898083468) (lf 1080994217999302828)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 122060220711062) (lf 1729448235124916288)) (node (node (lf 10805780629) (lf 13422362682) (lf 10805780629) (lf 10805780629)) (lf 12282405017) (lf 14832803997) (lf 3506473)) (node (node (lf 87046200935750735069642768) (lf 1695870) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55530236715013) (lf 62129454243941) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 15033491552) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331913224) (lf 123709085556937) (lf 132507192074417)) (node (node (lf 46732801187861) (lf 11275321384) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 66526426865689) (lf 3449251)) (node (node (lf 18143888236565) (lf 14362001472) (lf 18143888236565) (lf 18143888236565)) (lf 11584834534455803985946) (lf 6510223393) (lf 3473717)) (node (node (lf 87650737709102135901454371) (lf 131956428636256) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412634141899923931268) (lf 66528037642313) (lf 3375461)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517145063587) (lf 128107668906183) (lf 136905372803241)) (node (node (lf 647185) (lf 10201194520) (lf 647185) (lf 647185)) (lf 11678351531) (lf 51132995510293) (lf 8523800631)) (node (node (lf 47830433718291) (lf 13087703092) (lf 47830433718291) (lf 47830433718291)) (lf 3691405347) (lf 136903762026649) (lf 3277079)) (node (node (lf 4228128799) (lf 16644595832) (lf 4228128799) (lf 4228128799)) (lf 35738356244511) (lf 13134568226422340206628) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (lf 8412526040113556504708) (lf 6241755205) (lf 13429734148749317144652)) (node (node (lf 11879456909) (lf 13087506460) (lf 11879456909) (lf 11879456909)) (lf 8707655931444491223180) (lf 52232641470487) (lf 8523817057)) (node (node (lf 1253401) (lf 109963377180726) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 53332555702301) (lf 3359011)) (node (node (lf 35736342749213) (lf 14362992726) (lf 35736342749213) (lf 35736342749213)) (lf 11806208975238779502624) (lf 108203214755541699262988326) (lf 3211601))) (node (node (node (lf 1122439) (lf 1105978) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 778319) (lf 69826438324327)) (node (node (lf 15944596496403) (lf 11274838056) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 66526426882133) (lf 3219847)) (node (node (lf 14563942553) (lf 15033172026) (lf 14563942553) (lf 14563942553)) (lf 16711606425) (lf 69825498701911) (lf 3260715)) (node (node (lf 88521223381137) (lf 126458065109076) (lf 88521223381137) (lf 88521223381137)) (lf 97926681079912863791333380) (lf 66528037642343) (lf 3490139))) (node (node (node (lf 79791760605864921497911300) (lf 16107044871) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15637749927) (lf 132505178579089) (lf 1085498367919390896)) (node (node (lf 99516339626131) (lf 11543248940) (lf 99516339626131) (lf 99516339626131)) (lf 62125695639569) (lf 103972048137830297584074776) (lf 3547567)) (node (node (lf 51131384569883) (lf 16107044928) (lf 51131384569883) (lf 51131384569883)) (lf 35738222026797) (lf 1013431976714764496) (lf 3408183)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 136904835916005) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (lf 125906229436579) (lf 8560226109437932765320) (lf 9150666052578913616040)) (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (lf 59926403964965) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 47832446984211) (lf 116560312827956) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 136903761928345) (lf 3473689)) (node (node (lf 6375858207) (lf 13893173320) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 13134568226422339960868) (lf 3375433))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 14832771277) (lf 132507057823917)) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 103367511432038939215052822) (lf 8523620417)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579116744491030) (lf 123709890928845) (lf 3227943)) (node (node (lf 35736342732825) (lf 15302516836) (lf 35736342732825) (lf 35736342732825)) (lf 811075) (lf 128108608413863) (lf 3424597))) (node (node (node (lf 1122313) (lf 13422362631) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 1827023) (lf 110621361578709332567638062)) (node (node (lf 46732801122323) (lf 13892911144) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 66526426882121) (lf 3285391)) (node (node (lf 32437539397651) (lf 16643981370) (lf 32437539397651) (lf 32437539397651)) (lf 16711491737) (lf 105784551419033653416149022) (lf 3440941)) (node (node (lf 725166411895472272) (lf 123159664394326) (lf 725166411895472272) (lf 725166411895472272)) (lf 125908377215173) (lf 66527500754985) (lf 3244383))) (node (node (node (lf 1155085) (lf 1032199) (lf 1155085) (lf 1155085)) (lf 15637815465) (lf 8855378520966094717072) (lf 974931)) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (lf 132503030849709) (lf 119311441764505) (lf 3178765)) (node (node (lf 85837127663780156267462668) (lf 13423370312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 33539064438813) (lf 1013430876934635680) (lf 3522871)) (node (node (lf 55528357404707) (lf 136354877866086) (lf 55528357404707) (lf 55528357404707)) (lf 127008023060679) (lf 132506789404873) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 745549) (lf 7181459499)) (node (node (lf 1187857) (lf 136349643374616) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651620) (lf 120960776315076) (lf 1941725)) (node (node (lf 84023517546408279781031942) (lf 126455917625396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387137825643986964) (lf 6241869851) (lf 3244315)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 127558718357668) (lf 3539273))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 13758931085) (lf 15906676941)) (node (node (lf 1812127763) (lf 131951865233436) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 122060287959238) (lf 7584096321)) (node (node (lf 10330573015638421438472) (lf 136351656640566) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512784544503480342) (lf 123709890863261) (lf 3375401)) (node (node (lf 35736342700049) (lf 16107823216) (lf 35736342700049) (lf 35736342700049)) (lf 46734412161093) (lf 127558852591782) (lf 3359063))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 62127843418185) (lf 1974385)) (node (node (lf 29138736029701) (lf 125355600674856) (lf 29138736029701) (lf 29138736029701)) (lf 62125695688745) (lf 66526963769429) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 13422362688) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351522816152) (lf 1843297) (lf 3178801)) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (lf 125907840311429) (lf 62129454227497) (lf 3408225))) (node (node (node (lf 9887797112474236461060) (lf 94568200896536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438613270563) (lf 6107619411) (lf 679987)) (node (node (lf 117110136348821) (lf 126455380754476) (lf 117110136348821) (lf 117110136348821)) (lf 132503030800529) (lf 136903762043081) (lf 3260687)) (node (node (lf 121508719730837) (lf 14362001475) (lf 121508719730837) (lf 121508719730837)) (lf 33538661785629) (lf 7181492323) (lf 3506491)) (node (node (lf 55528357437477) (lf 16644030584) (lf 55528357437477) (lf 55528357437477)) (lf 1646665) (lf 128108608430249) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 286725) (lf 286725)) (lf 55528357404677) (lf 99135754527523827993837576) (lf 136904835899561)) (node (node (lf 918828891648401540) (lf 10201096216) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 51132995625029) (lf 8121147447)) (node (node (lf 7822230220957885309060) (lf 12080070708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187619) (lf 123709622493337) (lf 3162391)) (node (node (lf 8117414157133615890572) (lf 16107044931) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103915929829532) (lf 59930162520133) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855906) (lf 13826097346) (lf 62129722662989)) (node (node (lf 5436088337) (lf 100066027552796) (lf 5436088337) (lf 5436088337)) (lf 103915460010125) (lf 1761367) (lf 8523604031)) (node (node (lf 118209782210711) (lf 12214337590) (lf 118209782210711) (lf 118209782210711)) (lf 12148056213) (lf 51133398294557) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 14227767375) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592305) (lf 61029808365607) (lf 3293515))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 96218610196643) (lf 1695823) (lf 1957999)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 1777753) (lf 3162371)) (node (node (lf 10268876937) (lf 1695802) (lf 10268876937) (lf 10268876937)) (lf 16711606453) (lf 14832738461) (lf 3522857)) (node (node (lf 87046201075363972919820304) (lf 117661971955796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55531042086981) (lf 66527500755045) (lf 3227993))) (node (node (node (lf 40134926016521) (lf 15301640199) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824421) (lf 132505178579145) (lf 1085498367919587536)) (node (node (lf 46732801122309) (lf 98967589650476) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446957) (lf 66526963769417) (lf 3482023)) (node (node (lf 18143888236557) (lf 15033172032) (lf 18143888236557) (lf 18143888236557)) (lf 11584825526706189451290) (lf 106389051217826615441096736) (lf 3506485)) (node (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (lf 8412670170696942895236) (lf 62129453998121) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (lf 125905424130211) (lf 128107668971721) (lf 132506789159081)) (node (node (lf 9961593105864873607174) (lf 13892780056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11678343330) (lf 12544200349672429731908) (lf 7986798679)) (node (node (lf 30238650343447) (lf 109963242962996) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 136904298930377) (lf 3375385)) (node (node (lf 2080595991) (lf 1032259) (lf 2080595991) (lf 2080595991)) (lf 69823350956091) (lf 107598382910851810972958756) (lf 3211591))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 8412526040113757855876) (lf 7315497029) (lf 13429734148749316948012)) (node (node (lf 10805715081) (lf 109961632350236) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486540) (lf 103367511432038939215151174) (lf 8523817025)) (node (node (lf 18143619768341) (lf 13893025846) (lf 18143619768341) (lf 18143619768341)) (lf 30239992635415) (lf 51132995575837) (lf 3457315)) (node (node (lf 35736342749209) (lf 15033172047) (lf 35736342749209) (lf 35736342749209)) (lf 565315) (lf 108203214782563847118569510) (lf 3195219))) (node (node (node (lf 1237127) (lf 524295) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 909391) (lf 69826438324271)) (node (node (lf 29138736029715) (lf 13087604776) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 48934106603545) (lf 3227907)) (node (node (lf 7969714099905612644488) (lf 15301640250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148088985) (lf 69825364451415) (lf 3309867)) (node (node (lf 123705863938201) (lf 131955623329876) (lf 123705863938201) (lf 123705863938201)) (lf 117111747322053) (lf 62129454243913) (lf 3178845))) (node (node (node (lf 110511187435657) (lf 16107233392) (lf 110511187435657) (lf 110511187435657)) (lf 11879653541) (lf 132506252353737) (lf 1085498367650955440)) (node (node (lf 117108525670547) (lf 13087637548) (lf 117108525670547) (lf 117108525670547)) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3383707)) (node (node (lf 85835946946058649289785356) (lf 16643981376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026781) (lf 1013431976714764448) (lf 3424567)) (node (node (lf 24741763391523) (lf 136354743648356) (lf 24741763391523) (lf 24741763391523)) (lf 98530627489893313900199942) (lf 128108608659657) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 8560262138234951729288) (lf 7449976939)) (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (lf 59926403964941) (lf 12544200349672429617172) (lf 1693419988264484952)) (node (node (lf 47832447049751) (lf 117659824472116) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 8265118743802991411352) (lf 3490073)) (node (node (lf 10805829787) (lf 116561655005256) (lf 10805829787) (lf 10805829787)) (lf 34638576148527) (lf 128108474179749) (lf 3408201))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 15906513101) (lf 16175177933)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 122610110881991) (lf 8121098337)) (node (node (lf 10330573015638421454868) (lf 125356540198966) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437512784544503578662) (lf 15101305045) (lf 3260711)) (node (node (lf 53328528777241) (lf 15435874383) (lf 53328528777241) (lf 53328528777241)) (lf 1614019) (lf 131407143297191) (lf 3473749))) (node (node (node (lf 13745036271621) (lf 13422878792) (lf 13745036271621) (lf 13745036271621)) (lf 22542605918217) (lf 1958095) (lf 132507192058031)) (node (node (lf 15944596496389) (lf 116559507521576) (lf 15944596496389) (lf 15944596496389)) (lf 26941189365801) (lf 48934106505241) (lf 3293443)) (node (node (lf 50031738724379) (lf 1032250) (lf 50031738724379) (lf 50031738724379)) (lf 100067639099544) (lf 123710025162911) (lf 3457325)) (node (node (lf 1008894837821472912) (lf 125358687682646) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 125907571875973) (lf 57731273269289) (lf 3277151))) (node (node (node (lf 24740957921293) (lf 1106046) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 5839167571) (lf 974899)) (node (node (lf 117110136316053) (lf 117659287601196) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 123709622509769) (lf 3162383)) (node (node (lf 85837127663781805736230924) (lf 1695811) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221977645) (lf 6913040483) (lf 3359035)) (node (node (lf 55528894275619) (lf 15436071014) (lf 55528894275619) (lf 55528894275619)) (lf 7896134315035445444742) (lf 132506789404841) (lf 3506535)))) (node (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (lf 125906229502117) (lf 876621) (lf 13355938164705535475754)) (node (node (lf 1140957193) (lf 10201579544) (lf 1140957193) (lf 1140957193)) (lf 90673421238059478307602444) (lf 990910679573102740) (lf 1941693)) (node (node (lf 118207768879251) (lf 131953475846196) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 6107586587) (lf 3277083)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 129757741613220) (lf 3162443))) (node (node (node (lf 11074183301) (lf 11274616839) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 15906611405) (lf 15906676909)) (node (node (lf 5570256915) (lf 136349911810076) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 999917878962077846) (lf 1729451534196801600)) (node (node (lf 88520954929301) (lf 12214845494) (lf 88520954929301) (lf 88520954929301)) (lf 12282290327) (lf 15101304989) (lf 3408169)) (node (node (lf 53328528744465) (lf 16643981391) (lf 53328528744465) (lf 53328528744465)) (lf 55530505183301) (lf 1071984270166769830) (lf 3408215))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 46730922074117) (lf 126455112319016) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605737) (lf 53332287332377) (lf 3391749)) (node (node (lf 10404369013426501148690) (lf 647232) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638576050203) (lf 6510338141) (lf 3375413)) (node (node (lf 2886000675) (lf 14362329174) (lf 2886000675) (lf 2886000675)) (lf 125908377182341) (lf 66527500738633) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 98966247473176) (lf 112711552868493) (lf 112711552868493)) (lf 58826892337187) (lf 5839151123) (lf 1666396739890462770)) (node (node (lf 117110136283269) (lf 131952938975276) (lf 117110136283269) (lf 117110136283269)) (lf 797232803100295312) (lf 119311441666201) (lf 3293455)) (node (node (lf 8117288054694580748428) (lf 15033172035) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103915996946589) (lf 6913024035) (lf 3522875)) (node (lf 29139809902597) (lf 40136939708425) (lf 136905372803301) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (lf 55528894275589) (lf 99135754527527676485877768) (lf 128108474212521)) (node (node (lf 253969) (lf 13087473688) (lf 253969) (lf 253969)) (lf 10994736881380318601250) (lf 46734814781461) (lf 8523800679)) (node (node (lf 1237015) (lf 12080119860) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 136903762026697) (lf 3211543)) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 59930430971973) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 1679437) (lf 62129722662957)) (node (node (lf 82209907429036952849055752) (lf 10469457948) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130304812884133) (lf 48934106587159) (lf 14093884494345342271550)) (node (node (lf 6715326495144419672198) (lf 12214362166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 53332555767885) (lf 3522845)) (node (node (lf 1318945) (lf 14228774996) (lf 1318945) (lf 1318945)) (lf 4362592289) (lf 108203214782563847118798918) (lf 3342667))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 127004935774371) (lf 663631) (lf 62129856929895)) (node (node (lf 84672462880915) (lf 11274764328) (lf 84672462880915) (lf 84672462880915)) (lf 11879702699) (lf 53332287348821) (lf 3187075)) (node (node (lf 14563877013) (lf 14227767354) (lf 14563877013) (lf 14563877013)) (lf 12282306713) (lf 1008927826794610844) (lf 3195179)) (node (node (lf 123705863954589) (lf 123159530176596) (lf 123705863954589) (lf 123705863954589)) (lf 46734412128261) (lf 57731273498697) (lf 3342681))) (node (node (node (lf 40134926082057) (lf 15301927012) (lf 40134926082057) (lf 40134926082057)) (lf 11342766245) (lf 132506252353741) (lf 1085498367919587504)) (node (node (lf 86321931657363) (lf 100067101294636) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 53332287234073) (lf 3514795)) (node (node (lf 51129505521691) (lf 15301640256) (lf 51129505521691) (lf 51129505521691)) (lf 1548349) (lf 123710025212113) (lf 3522869)) (node (node (lf 11476967587) (lf 15033417824) (lf 11476967587) (lf 11476967587)) (lf 8412670172895966150788) (lf 66527500509225) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 99517413499043) (lf 8560262142083443769540) (lf 136904835670185)) (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 12544200349672429731860) (lf 7986798647)) (node (node (lf 47830836387863) (lf 12080242740) (lf 47830836387863) (lf 47830836387863)) (lf 3959840803) (lf 123709622395033) (lf 3408153)) (node (node (lf 4228112407) (lf 1597566) (lf 4228112407) (lf 4228112407)) (lf 69823350956087) (lf 13134550210374361710628) (lf 3227975))) (node (node (node (lf 78582687194285503361908741) (lf 3359103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368103) (lf 7315628109) (lf 16175177957)) (node (node (lf 11879456905) (lf 13892812828) (lf 11879456905) (lf 11879456905)) (lf 8707709974640019669132) (lf 103367511432038939215151126) (lf 8523751521)) (node (node (lf 18143619768329) (lf 116560447045686) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 12839366271999406669900) (lf 3162407)) (node (node (lf 53328528793625) (lf 15034081376) (lf 53328528793625) (lf 53328528793625)) (lf 581699) (lf 131407277777095) (lf 3375445))) (node (node (node (lf 1368199) (lf 1105984) (lf 1368199) (lf 1368199)) (lf 8486322021408760414342) (lf 1712335) (lf 69826438291503)) (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 53332287348809) (lf 3252619)) (node (node (lf 1269787) (lf 15435874362) (lf 1269787) (lf 1269787)) (lf 16711590057) (lf 52232909938719) (lf 3375405)) (node (node (lf 123705863938193) (lf 136353669906516) (lf 123705863938193) (lf 123705863938193)) (lf 125907840344261) (lf 62129454243881) (lf 3277149))) (node (node (node (lf 110512261243017) (lf 16643981319) (lf 110512261243017) (lf 110512261243017)) (lf 11342749833) (lf 132505178546321) (lf 1085497268139327664)) (node (node (lf 117110136283283) (lf 109962706092076) (lf 117110136283283) (lf 117110136283283)) (lf 91882494649641645491191824) (lf 119311441764553) (lf 3178761)) (node (node (lf 85837127663781805736280084) (lf 1032256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504365) (lf 1013431976714698912) (lf 3473719)) (node (node (lf 29139809902627) (lf 15301853284) (lf 29139809902627) (lf 29139809902627)) (lf 98531217785703672605851654) (lf 128108608659625) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 8560262142083443769480) (lf 7315742763)) (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (lf 59926672416805) (lf 121510599237781) (lf 16712016089)) (node (node (lf 84022336846697872777953286) (lf 123157382692916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141674136125476) (lf 9150562459341049888920) (lf 3522841)) (node (node (lf 10805829783) (lf 117661166649416) (lf 10805829783) (lf 10805829783)) (lf 34638576148511) (lf 129757943210180) (lf 3457353))) (node (node (node (lf 10000375941) (lf 3178881) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 14832738501) (lf 16175177901)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 122610110881943) (lf 8121098305)) (node (node (lf 10330573011789929414664) (lf 126456051843126) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437512784544503578646) (lf 123709890928797) (lf 3309863)) (node (node (lf 35736342732817) (lf 15436734566) (lf 35736342732817) (lf 35736342732817)) (lf 1630403) (lf 130857454854342) (lf 3490133))) (node (node (node (lf 22541129293829) (lf 1695751) (lf 22541129293829) (lf 22541129293829)) (lf 26940786663433) (lf 1712209) (lf 131957436039342)) (node (node (lf 29139004497941) (lf 117659019165736) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622125) (lf 66526426882073) (lf 3318163)) (node (node (lf 50031738707987) (lf 548928) (lf 50031738707987) (lf 50031738707987)) (lf 136351657132200) (lf 123160269275294) (lf 3522861)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (lf 125908377247941) (lf 66528037642341) (lf 3318163))) (node (node (node (lf 24740957888517) (lf 85772107743256) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 6107603027) (lf 811091)) (node (node (lf 99516339626117) (lf 123156845821996) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833321) (lf 136904298930391) (lf 3211535)) (node (node (lf 103914654638229) (lf 14227767363) (lf 103914654638229) (lf 103914654638229)) (lf 35738221977629) (lf 7181475939) (lf 3391803)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (lf 8486430125394151096454) (lf 136904835915977) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3424633) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 876635) (lf 1941613)) (node (node (lf 2214731785) (lf 92369446043676) (lf 2214731785) (lf 2214731785)) (lf 103915728511141) (lf 120960776315028) (lf 1810621)) (node (node (lf 118208171548823) (lf 136351522422836) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136010772) (lf 12765570287955625000986) (lf 3326235)) (node (node (lf 14966579355) (lf 131954818023496) (lf 14966579355) (lf 14966579355)) (lf 69823216672815) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 13221666949) (lf 11275395112) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 14832738445) (lf 130307497500845)) (node (node (lf 82814444134824463330082835) (lf 10470015004) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 122060287959190) (lf 1729451534196670528)) (node (node (lf 10268893333) (lf 524346) (lf 10268893333) (lf 10268893333)) (lf 104465886920854) (lf 14832804045) (lf 3424553)) (node (node (lf 53330676293657) (lf 16644694136) (lf 53330676293657) (lf 53330676293657)) (lf 55531042054213) (lf 130857387475110) (lf 3473751))) (node (node (node (lf 40134925950981) (lf 14362001415) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 53331750363153) (lf 7584194641)) (node (node (lf 46732801155093) (lf 131952670539816) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 66526426865737) (lf 3416479)) (node (node (lf 10604470418) (lf 1695808) (lf 10604470418) (lf 10604470418)) (lf 11584834534455804051498) (lf 53332690051105) (lf 3391797)) (node (node (lf 3422871587) (lf 125359358771296) (lf 3422871587) (lf 3422871587)) (lf 8412670172896167502018) (lf 66527500738601) (lf 3195235))) (node (node (node (lf 112711552966797) (lf 100065759117336) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 102157552558725185994768402) (lf 8523817079)) (node (node (lf 6641530511650192507012) (lf 136350985551916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961229026295952) (lf 136903762043033) (lf 3326223)) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685058221) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 55528894308389) (lf 44535120453641) (lf 132506789388489) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p2221618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c012805300420a0c54a8a2d069a16944858845121a239448986b7123a183417b82750412007c54bc0e9018d2a5604480571526009c0128029000a000423f831b0ec61b943f4858f0b22185c14287470d961cc412085c50e9d0cc647582f712d50a0e04480570836020c549808700aa08fc1968027004a00a4002800106620c6c23f816b0b1e164430b82850e8e1b2c39882410b8a16920b5c41b010e022402a8057047e0cbc050809f004a00a4002800300021f943f486df0dca1e0c3da83ab06da05ac14184930e8e11d4365870702310cc604480571526021c02a823f065a0cc40138029000a000c000875d0ec61bb4372880f0fd2164430b82850e8e1b2c38387e702312a4e00280010aea15dc12082850f9a1cc2543c6df103a1a52041c0870112015402b823f065a0cbc050809f004e00940418a2d150e2322548c2170c0e09d2516c377145a0c54547ca030f052a261e9859a950f020c20d80870112015402b823f065a0cbc050809f00b2009c012831b0ebe1b7c3c18a2d150b25e44ad4a2d86ee0eaa4bcc97912ce085c475497992ce181c29788ea8f9b20ac3a3452f8c7a1662041c41b04ee015c02c809b004214bc46788c111b6020c461474b86da231a041c21d02c20dfc31e82af01060f3c2ce452f88360154117805900a61d2c297888910f6225443e8607042e09d417b834f0daf226435b889a8d83283c40e452f951614bc1a6891911ca181c13a85a505ee18ae35b891c8b1b05d41d58a2d0e4114be1a68919042e239223fc34d120d106e02a841b06f60de41b9888100ae1b0220fc089000a1d1c20f8a868837021c044805500ae08fc197832d0002000c23f811908360cc4050809f0116009c0128023000e00142c683ab0f021e0c37686df101e1c843a8875f02ea0a7418a851b0c2e2a1c21086cb0f3a1cc436382410f9a1ff431585750fce14bc35c86d6906f0d3c43e482f92f2007a3f3c4750cf91eb623684168c5718ac35b86d78dae21e443e834f11351b5e2d286bd951a230a2d2c353069a247a2c6c0870112015402b823f065e0cb4000800308fe046420d83310142027c02c808b004e0094014802300a6001c002874b062a2a143ae87610ec61d943ce879f0f4a1bb437186e50dce1b1c36586d7101e20bc39187530fd21edc3e687fd106e1cc43a68175053a090420f86170b4a15d42c6858f0cfa168c2e284ab0d4e1af22d2c5a1094a16943d68889111e2254443883b111a21e41e9860707f2105428085071126226c35a862a8f5b18ac29786b511921d3e1a9896c8e0b0f4c2cb46bf88da15ca2d2c52908ea124433e84cb0952169435386be8b1b15d431385c3053a1c142c6474b80ae01543614735853a1644382c75310421f9a20ec9411096007a20dc0a1013e015c02a8089010e009c0128023000a000c20d841d0e0a0dcc0ae8287850e1c74403874a8e0b1cd436f878307561b0c18a87610dc61c8c3a987048e6b1c843a8870582ea10bc14e447f810e022402a8057047e0cb4050809f0116009c0128023000e001400180010e0a1c1c38586c70d961b4c38c87470f3e1eb439a8241150a107c0ae8a8706e6021c044805500ae08fc19780a1013e0094011847f02ea1c8436f878307561b0e44186c1894e241a295c4750925129e1a688c888ff20dc043808900aa015c11f832d06620cbc050809f00b2009c011800700061484217852b0a5a0a743a787510dda1b7c407882f0f0620741d58a8908fe12ac25386c10d4e19242d186c28d8320dc36086950d7d1b0641b8a8f0b961b02547c8370d7d2a2633e857515112a361a8834d11c12a264418a89119e2a2e1a6890c95132a2c1a68a8911a92a2e4898a898a12127c24d80f507a62462361c6950d85107e20f8155050d2a1e3cf87190116021c003800302ba09fc2104a8586f60c543b086e30e461d4c0ba829d085e146c30b8420847f00140018001022e08fc38588070e692a0e2f58698944f0e245134a81886e1a8253fca230e7529f616e88ee94f70cdc53cc13514ef1da4418870c94eb023421086f710561e7a539c3b9094129c629b849e94df17f434c4a6d88721a82535c50314d314d424f4a67887a10923b9c6eb0ee529960a7836094c720c44174a619042207a3b6c8210ed9297e12485ba94bb0f5c2124a5b87ae165a52cc63b0849295e26b899694ab1bac3b34a53826e29463af8a4f905a1c3a526ca350ec9292e074849e9493074404c4a47901e19f2377c1eb0b3101ae046806b0dea20a43774a4581f60ca237fc7910db7023436d86fe948707dc18b4a4184060c5a51fc7670d2a1bac4134a398bfa28e251ec3b9092128ee319821d0b3128e63198598946f07fc18b4a358dce1eda519c6eb0f7128c61818318945f131427b848f08ea265a0f3c2b1055a079c1464a2d905a1e0a515c4710add28a6511881a8fdf20c43f74a278d1e0b7411c83ab066a28963c08a2390621da2113c00f0032089a510c8210f09287e0ba816f00ee054c0a88a1d80160234364882b0ded286e0058a198d9e1b3250bc763142b20343f44a1386020c62508c53f0849283e41687b0941b14e42124a0b8016108436688190f4128263718760940f20b440e4a05903a280e416875e94031bd4414875a839f073c0e3809893ff1bdc37c86cb0d9e1b24384800b0462045a4fec5450849) (q (ReplayFast.packedGroup 6 0xa1c4e389cd053311b40e6853d0ae50a1e078814d039a279a044c00700aa021c01280290006000431581190e0e1b2c38c815b0a3a146c24940058142027c0448087004e008c0028003117622d4452860d08da2a14450837507560a6414e83890c2e0a1c0ac4ac7932a14145634ac9839a2b1e35c8998958b1424012802915521d9437387b7155b1ae45564ac386ea0da44744abf86d2229a2d2c0550b4a1d3c44145a580b216944d0805500b20d4c4444aa3949a12422d2c0550b4a21f444d860f00aa2afc551888e9583150c24d4abf80aa00940148aa90eca1b9c3db8699098a13ec248847511212aa60038055010e009c012800300020c7c18d836906022aa40ac45a58142027c013802506a60d1c2d2893b06020c6c3af86df0f062a6c55b83aa957b279435989fa957703c455cc543093d2ade1b489528107163c3f486e50ec60c7a003c057000e232402b8055000e21e4050809f004e00940418a8f8d5a238a36bc82d0e410d76547831e81072384546834b118623141808a2d071e238a003c05900aa020c00388890dae0d7255ac37f156718dc3504a8585ee2a12558c56b0ae6066c0e9435d800e0154041835d155f226c555c6ad11390d7602a8007106e015402c80071112020c1bb835d1547141c34c435d80aa0164444809f004e00940148023111e0d7444983318a1a1a62003c059000e020c1a989a10d5a268a003c08306620ddc013802500522a8c18f87630dca1fa435b80070c1a17ec3038aaa800f020c1988aa30d5a1adc35c80071202279c4fc8a9f85ee2a7a556c4c50a1e13f44e3841b13a52aae4f58a9513e12aa654c811695470094013809f0662020c0508353068e24ec1808a2d15370e3c4fd4a978dca208a544c389075525e61f984c0866316941a68aa7010509d63178598810701544418059004e0094014895b0e9e0d1c23f8925154a1d8c37287e9010617ec303815d92d22a544b340838042014c0148025004e041c0a7815d00b2256c3a78347124a11fc55287630dca1fa44278959051e020c4b08a97003e0824198824712d22a545448966834b0824178824504e9020e0148025004e026c083814f0e9e020c1a389250d0a11fc1808aa50eba1bb43b48335070e1d9437387b7109e257c54e896512f202640e481a50aaa18ac4b1497982ba0bc402c895b005200940108053004e1d3c23f8347124a2a943b286e70f6e2a744b2850f09020a3c4bc8aa3153625aa552c30106352a562ba85c50b1d2a2e00f83b5076e1052503c31b0eab285c2c7474b86020cd23a3c6e70ec91c9e3f4880d0f6919a616481990131107e372876286bb14a40ba87230dc61d843d9831d0cf6124a196c6eb0e4d08fe406875482bb05744754215940e1f920aec00708fd022e41687e4800f020c050809f00aa022c0438027004a008c003800300020dec18f875d0ec21bb437187690e461d4c0ba829d0532146c21786170842107c3d186cb0da61c1c38e811702320574348830906ba0cd2041c0a1013e015c02c80550112021c01380250052008c11f832f065a020c10a88cf10f22a5451688c30e8e230454588db0cd2170454686b711be17cc46e85750b1e1f9436f87830e960eaa334c057004a009c04f80a1010e022402a823f065e0cb451688c310f2016446788d3119a041c04d805300422a3435b88df0cd2142435c8aa511b119a6546883f11a6233435c88d90a1e11b420c83e7087210dc21d8aa9029a072404c82f30cd20b34156832105552aa60a185729517087429785ff0c06237c35b88e08d872844350462b8996106e23a8490842b020c043808900aa015c11f832d065e08bc050809f00b2009c012802300a6106c3618a2d0c56222410a887a8daf183436b462b804a009c04f80a1010e022402a8057047e0cbc1968a2d00b22a2c554860d069a18ac2d24aa9869a169447286b7123a0bdc35c8a9f122d2a9e35689208d8701543618882954b11b420c83cd08492a7e2368a858c6e19ba361c053004600a4012802700aa016402b809f020e053c1178087011208fc01080a1065e0cb4041841b0d862a1418d87630eca1b9437387e90f6e256c54f85c10bf6163c2ba8968953f23ac42789590e9e2a7c4b08a97003e0824198c27515460cc254fc481153a25945518331153e25aa551c6a912dd2a861f985ba953f143c54dc9590b0211b454d4a9d8a52136c24a4a9b88320f9c21c866e950b008c012802700aa016402b809f010e022411f80a1065e0cb4041841b15092a663838a9390561c62361c47f1105106e20d86c30e8f0de41d582990f061636416875088370dec18a82990ec20a0e410875282d7125436086948107021c044805500ae08fc196832f0142027c02c8027004a008c14188cf10f22a5451688c30106142407a874b0b1a148424f40838836020c1418a9500ae015443c8059119e20fc46988cd01122a4c2c08087004e00a40298021000a000c00088d502d6163c2c885c10c2e0a143a386cb0e0e1cc408c8241094a16842e285c307f2238446f8513082e105423283e6952b015c46442838112015c20d808700aa08fc196832f045e028404f8059004e00940298283111221ec4418a2d042b21f410a834f11361adc44c860d05ee09d236bc60f0dad0a0e04480570836020c0438055047e0cb4197822f029e041c050809f00b2) (ReplayFast.packedGroup 6 0x2b444b78a490d6e27e431a8299070a0bcc33785ff13de07fc2ba8a95090619f256fc3cf0b2d0d9603f8183055e053c13b83648b07132c34184a512aa0c0c4c789c3084a2b342c180e301be22fc44e89fd12de2b64350838312022b7c56a89c310ea263c56d875f0dbe207434a85c10d72279c568846713460fd433785e70bba174447189ef13ea166413285ba95b7290c18b8adb11c52b7e0e68add8d72279a56dc1eb040627bc300859895b3263c4e1842515af18d456ac6b713f12b4e35084410309160e4aa898f1386109456684cb0d060c0c2c186350c7619044fc89ef1202175c1018a3f0639160e4aa898f1386109456683030b052b4628781588b0711d4265868306321d743af87650dda1b7c373880f103a1edc33e86950c56160c2e083b9159f165c4f74acd9386263c1b3837106de22fc48089fd0f4719043504725931e270c39284248f3f18ec2cc45a58d021a144fa85a512791c861eb859c8da7108436987a28d9701fc158438b846a0e5419a42958b82177c2cc89ee833b06740af41df904a05c63ee87148197177c34a88230dca1d0440f86e30f0a207436f87e50e42206c37687750366263443989c106ce2b3413183ab04ba019c030805b0d720b044d189e706fe25544808a890716023437b86f90d961b3c364879f0e662b443148623159e10840aa817102de0a54065836503be002a568c58b08fe15e41214acf8a420dfc48089c3131a263c4e086290c461084212852513a20c8c28083cd09392b3616e837f120127fe40f86e30f0a206c376876912de0dfc48082dd12aa0e0445f832306ce263443989c1113a0d0c49e868507122a241848337066a069c0d581b7020e08d4046814d13fe13e408989dc94430eac51087109597270c43a898f0d72279c5068a4909f215ca564c36f0606290a524c1c914912b162f2845d080d2b0e31d89c3131e1a8455b843713ce165c35a85e913f1296652c8ab7941a1a82557c3f30bda16ea556c68f04720cd2555ca8313ea0cd411c88e30c0a1a62272c68509ca1a52554c5c10b12164c2ba820303fe23ec2fc88c0954f011402383389537172411c825c952308e42ea825e951f0a6421b842494bf281418b4a5d8832104c27d83f88f77037c18f422d90621eea112c225002208b2519c19b128302c404c48af843e084400f48ab94ba126a425c8af115610923d9c1d10cde0bd617a80988ecf0fcc52f472594220f3424d472381620b2c04c46bd8d8e1e7421044858cfa12142c445a5824225e2253c30306d20c5a23fc5750b150bc641586c885331a8431a842482db11d425740a3880a028c200405981be138418c867b0921015e50b831680ab247c0ff89ec804b20843d940218d160e6419b400180ae00840008023951e2322003c9fd0d41000602b8055004221e402c88cf0002027c01380250046238435e88c906962314180816d06ee001a0b6caab113d008602a8021110601540108025004e027c0508aaf069e05b2122c6e70e4905b643e800510fa0d2418f887f0ebe1b7c3c18029110100861a680a1013e01640138025004224344ad834712562a943af86df0f06250c014c369151100860b6802108fe129c01380250052091428484fd068e24944b08963154a1d9c519862a848b129c04381cd04890a0e4b3862f12d5091629e857308da25bc0d2c6a912d5039e1cc896e804305b425381070142027c04d8027004a00a4029802115520d1c0d2829906d2212c07341a58a1e1c8a073c36906ce2b0c141834712462a943b286e70f6e1d8c37287e9128a25040e6853d159205344a380e70c56007c4a481a5013215542b641a584120a2412282f1034a0aa454885c10c3e164c4a64299868e0c7c35c86b70ebe1d9436f86e70f061edc1d585a515360e244a5829912a12a6e499829912711c8e2d287b70dce1d9455286b9126516962848aac85071ae44a5416d894e000404f8027004a008c0b688a900460094013809f0002129c0b6847f127e0c0c1b8800682db0a0c553837702d9129e1a68025004e027c050874f06a6247c1a3893b06022adc18a875f0dbe1e0c1d58353068e2a6c49d416d82da1c8c3718761063d001e0b6831514121c8a000c05700b201540038001119a234c467889f10f22b144618a8d094e1ae446c850f039a1692562c05700022b144644ac98a122b2a562c00100ae2b24470805510f2001c44f8059119e1ae435b8ac511b20a6446f4acb81e20532564c05700aa000443c8007113e01644678aab11912b1e30486989557144c56381cd15552b1e46988cd0b4a2aae46c86b311c5169629e857308c61092000c055000216941a7889b1556220a2d2c34d00010a0e35688be81130a7414187b28003000402a85a50112220a0acc4630ae5022602a8aaa800b0da444040018b4a001423f8007020e016402980010eca1b9c3db808912b622a44b0850901e205340e6808792ca000e355896e8003001c02a8087004e00940018001154a0c6c08b83030e120564367871a800b16941a3800500b2243400388a315531ae435b8917123a1c6629e81cd050f11b42878572800b016455487650dce1edc0448005158a2b1a002caa90eca1b9c3db8089000e041c02c8053000a265445680f115920532002caa90eca1b9c3db80890ec21b8c3a9875f0dbe1e0c003810700a61ae435b86ad000a))) (q (ReplayFast.packedGroup 6 0xd2447182dd07560e1c35d833f13f211943328a5d0b6a104a575cad713ce13142e08ad9077e2bbc4d14ad98b1e19dc2484ad7898a2baa03ec955131e270c2128921052a27ec566830306321d9437387b712de072c4f7816115ae279c5068ab7070a25bc18183190eca1b9c3db8ad713ce1d8c37287e90eba1bb43ba8ad90d32170403e89a3077e2bc40d9889d06a60d2c471893d03fe0e242c783610cee059c2494af1877e170418183190eca1b9c3db87630dca1fa43af86df0f062bc447185f90c160d244fa89f9127a15d401486610b112bc61df85c103fe163c33b8575092227d427085f1113a27e41a582e9005224f203ec6990b8205843b186e50fd21d7c36f878312de118c2fb86090c1e0ac44fa89f911c615d417481ff0b1e00a41dc893d08860d2c03e8ab095af14a456d89a315de1a6426284fb15ae123a56dc4d915b52bbe3048ae082b3240456c857302b21a6423389a313f20efc3138aa895b31a5c2868ad913452bae28684f713462774574c3bf08352b6e1df84948397072c14a89fb1242255418183170eba1bb43b4877515d622fc56d80c901be22744b78ae913ce14441a58a83127a27d41a98389155a238a574cae9131e270c212859708762bbc0a5869895df263c4e189fd12aa05f40a7836106960e2449e4adb95b6279c4c789c31242255418181cb062e0a544fd842512de2bbc47186050b32165c13684310cde2b82577cae90d32165c17f83cf13450bfe3b286e70f6e1d7c36f870f09b22b3c248847513ba13fc44e81bf05fd2b6e49089550606072c18b829513f62b6c4b74aeb95d625ba576c1b505fd2bae49089550606072c18b829513f6038c3b286e70f6e2b6c4f3852915d21a642cb84c507721252574c5fd15c31aec4fc4adb8eca1b9c3db875f0dbe1cf439189a315b217042fe85eb0c0a27e44fa88e305d2098c12e8067047222741a5893c95b31a6456784c509ee124456bc47513b91c8e28686b58c061a622e5c4e10276019c1a488e283970a544fd892112aa0c0c4c789c3084a07ac2cc859d0bfa180c302843b086210dc4fc89a311c607dc480896f06d20ba40e583190ebe1b7c3878783159622fc1588029127a0d2c44e85a589c20bfe033813a8563069c0d981b9113a279c28885728397032407180df117e22741c182af0562061416381cb05fd0a5614a896e8b072554181898f13862ba421242958b96263c4e185a513fa109414a84c509b6138c4f3889d08c607342b94295931e270c2128ad70b96263c4e185a513fa24842c189dd084a2b643af86df0e7a207435a87231596238c48082dd15b6170414a8adf04492b6e34a825d0d021adc11789f513f20fcc2f985ba8e471c8c2e085fb0d2a1a044fa4723938621d435b86b913f2279c23284f502b2199433781c70e451d9e340868513ea1d9c49e46b5931e270c4fe81eb159624040fb86b495b325541b4898f138627f418184a715c207ac52186b58406238c4f786078c0e16622e5c98f138616944fe892112aa0c0c21289a30d6a27d457285d11036207437686df0eea1d7c2e5896f06d2129c18c81eb01920d944808adb15a9172e4c789c3084a18ec2e5857513dd1ad64d184df0b4a24842c189dd0d6a2b644b74ae98c76190456689ef14822402567c3b9077e2b3a56cc98f138627f4212887515861a5435b86b90b82179c4fc89e711c618d423386650cde195417d81cf013215542b74ac392aa0da44c789c313fa0c0c212881b103a1bb436f87750ebe129c18c81eb01922b641b289011486080c47189ef0bde16621b2c38306c91ad64d1898f138627f44aa86710ce61a1449e896f0d6a17042e58ac30bd22b5235ac4df131e270c21289550d6a17742f389ef11c618ec2cc859703d60ee425387650dce0d1c3db889d15cf037c24846b589be263c4e189fd12aa172c35a8ac393de0efc561820315c32404565c3830d412b0e3aa84a68d6b160c4ee898f138610944aa85990b2e07ac1dc8431094e1d9437387b709221adc06f89f9113a199432a8aca8b972554181898f1386109430f863b0c822b344f78901077e080c02b85888b4b24844aa8303131e270c21288bf06e2038c18c875f0eca1b7c373881d0f6e172c4fa85a51346137c35a86950ce612441dc83bf13de18ec2cb85e915c11ad64c789c3084a17042ee85e713de238c31d8ac30b32085c1c245a592aa0dc407183030b06277418c875d0dda1da435a889d09fa25e42d28107024224f419b838912dd1ad64aa837101c60c0c2c189dd06321d9437387b70ebe1b7c38786b50be62b864fc8a9d8d6e25ba35ac4e307e6263c4e184250b7616dc16786570c6a119433786b5081e104c27a805313ce06d409d46b5938621d41dc8437153a279c27a8159146615aa2e5c92112aa22fc1b880e306060c643af86df103a263c4e184250d022b944d186b5113a138c34a85c10b9617144fc89ef0c6a2b7a35ac9210b0627744aa88bf06e2038c18183190ebe1b7c40e8ae513461d9437387b7131e270c2128ae111c613f40378ae313ce1ad454e89f907721194306841895cb1a0426f85d10d292b8e4c789c3141a21d42318ad112de072435b89f90c6a18343d94ae18d02248445f895506e2038c18183190ec61b943f4875f0dbe20743ae86ed101e263c4e1842510ea174c34a84db09be279c4d18a0d08c6) (q (ReplayFast.packedGroup 6 0x1a62367c00713f60efc03e898f138610941a788e306a222744b7806701b21d4c5674485800e27ec03e84850abf0d3c4714485890a001c4fd807d131e270c212895503f62404320834506a224f444e896f0712293a242c00713f60efc03e8af30dbe1cf4242837f12de0d3c480835111c60b7444e806704c5121600389fb0c2601f44c789c3084a1214471869906a2157c44e896f00ce1eda242c34f00f9001e367893d090a238c26f83bf00fa29740f58aa906420efc03e898f138610941a1896f113a019c06c8753000e22fa554caf30dbe207434a86710ce6163c393849094bb1b3c49e848511c6137c1df807d131e270c2128a5d15520d0c4b7889d00ce1d4c3db4aa980fa263c4e18425084e263443989c107021a741bf88bf15f22b5c4804a5d80fa032419483430702227406c88be8d9f121447184df077e01f44c789c3084a1a1434a881d0dbe1ec43f28a5d0d9e27e4554890103f6189c2c94aa986fe190455446cf877e137c242868514ba1a5440e86df0f62238c03e898f1386109431a86cf03f624041bf8aa986521a8406485210929297626f86850d2a207436f87e5077e01f44c789c3084a109c4c68873138207ac55446cf89be1a1434a881d0dbe1f941df85930c3e263c4e189c110e6263421284270d9a22fc4fe8a5d00f9121626f83bf00fa263c4e18425084e263443989c1090a07ac367881d0dbe1f94554c6cd0b2622fc30f8aa88d9f137c3674b01868224f2242c4df077e01f44c789c3084a109c4aa898d10e627041a0834d127a227418486850d2a206c40e86ed0dbe203c242832907020dfc45f890101b22b5a242c7e50f6201f406483230922125433b8521090a2bfe30f86a095af206c40e86ed0dbe203c3d887e50d9a124424a820503e619cc33b867b08ee11e4581848493ff2b945834613877e2b5c4fd84df07f6184c4ff86df103a01f41c088bf12de1a742e0869515ca1adc34289f513f224f42fa834311c6227406c8af893ff01f41bf8901070222fc2e0898f138610942138955131a21cc4e086cd03f6238c4ff86cf86822c02366c7e50f622bcc2c780e101a219dc2bb85790016123436685250d9e1e863d0842093ff207c37187850fca0dfc4808381117e25bc1b385c10d72279c4ff86b711c60a5c4fc49ff90461b943a0837f12020e0445f896f03f60b74579826301c2036402989fe852f17041a0834d0bea24f444e89f5036615d454a8a89052e1622309caff13f6160403e898f1386109419482710c2618d457e4b01927a1a1434a4aff95fe27ec58086df103a17044b786950d022c1e4fa85f515a92c1604883a2960303242e0807d131e270c2128427131a21cc4e087b10fca20445798491092a19cc33b867b08ee11e42428b0106fe240410281f31607188c5054b018fca170440880c90f62124433b86730cf61254242861f15ed2bfe06489fb0b82160403e898f1386109447186130c6a2be440e86df0f622bcc24a81fb0a4224041bf86a095f301f457e8af90fd21b9434a87b50ce6124257cc37f120207ec57c4afd9386263c55b89e715f71ae44b74af98b1e19c434a4af7892a2bd629086a095e71ec43f28ad895e30ba4033826302762bae3a0880d0e252b5e4b785c1077e01f44c789c3084a25541a28351069e24f444e88e30712019c3a98a4f01b22b3e45f8aa993fa29761c086a0949f019c27087b706ce0e041bf88bf120206cc16e8a2102751ede27089c3131e2adc35089e70a4206fc56d813b0ec3293c3d847538c3e18d432089f912020b940fd82630b97164c2dac08b0e79160e2ba85888abf13141df861f0c6a164c4fc87e50fd21b7c37287950f6a124456b847513ce277422e84ff081222741a7806711c50e1e09084c080fb01f44b742ff8abe04d214ac3bf0bb2164a03ec92100fa160c3b286e70f6e1d8437187530ebe1b7c3c1873d0e1e1d743768775131e270c212863b13de190448082030c6a27e421c8441086a1a6c34e861f12aa0a544fd8acd06060b9414e838707120bfc49e8107018a0d9435d89e70696227406f85cb026604d456b89a300a613342b58411097227721b2c1a705620d921c3c3610756053c0b281a706cb060445f42ff870e0e2417f893d11c60cfc2ed822f04b90bfe1c483491279072e0298262833b24041b288be818b03140ce415981c614a456d407d92de25544c789c3084a248414a89fb159a072c4f7830300fa038c06f88bf113a27f435083831202080c18b875f0ec61d9436f86e50dce1cf43c187e90f6e05644d183bf05fe1a6426284ff0a220d4c1a589dd13ce238c49e847505ba00a42b0848c85ff240410185c11552163c3138575052327e42f889f482b3144c1a9869911c60d2c2fb82dd127a2a6c4fa407d92de25544c789c3084a248414a89fb159a072c4f7830306321d8c37287e900fa22fc4fe86a10706240410182910d3217040ac89a30bee18244fa89f90aea189c2c5415992020a4434c85c104060c0c18c87650dce1edc3b186e50fd20efc5788ad9034e13640ac89e68523080c18183190eca1b9c3db87630dca1fa43af86df0f061c3c3ae86ed0eea131456b89e715d616d44d18acf05fe1244471867706a60d242c8889d127a06fc1c4802905220d7a2dac4c5138621d44c7851309f622744ee81bf08ea04d409d8491020e044402983b9127a) (ReplayFast.packedGroup 6 0x22742728347127900ae4e1898f000e2744508842512aa126c2518299098a032444e82b113ce140427689a313ba1a0c192802b12420c0c5668363947e0c62015c0fb00550d5e0648367064628c44904325931e270c21285c10bc617744fc89ef0c6a165a158c1bf12dd01ee4c789c3084a001c4e88a11034e01ec49e82b1113a09444b781b3037e22fc4f380bf0a060d6c07d8381094610e436142b1869601f414dc96f15ba27ea03dc251034e270c4c7800713a22844212832b00f6227403e89e7053622fc0dc896e8537263c4e1800713a21094508829908721b0c0788381093e142c1ab42998936051c251407d8a0a02fa03dc12b00f601f4015c02b117d055e28180bf8ae610c424d407d87020d5203dc12b1386263c00389d1142210943618439094600ac45f80fb06a900ae0d9896e800f263c4e18425084e255443a898d10e6270403e896f0c0e238c03d80bf13f6055c194834506a2032449e889d0712001c45f89fd01d603dc00f81d7086a1a8414c863b088219044fc89ef12020ba41b581fb00560eac35d81a706ca279c2b7819f833e057a003c95512de01f405f89fb02ae001c4d18767056227720abc0bf13f6181c471896f000e268c03e898f138610944aa836707021a7c1bf88bf1202055c4f381b9068a1d9c49e89dd101e13ec4fa824f8bee1a620abca5d0a1a1a641a285f715a224f205fc60712de001c4d1807d131e270c2128955149e0e0434e869f06fe22fc35c89e708c629744b786b913ce2b54480836711c625bc4e18a2b0bfe17cc4f789f503f61a04407893d06862b5a03fc07f055d01ee30388e312de01f44c789c30d8227f41c0807b05d22aaa03dc07d0d820e044c789c313fa25bc212895500f60dac3d1890080f701f43608381131e270c4fe896f12aa01ec0ab81a7017e0eaa0abc07d064a1b041c0898f138627f45698424818b2a5c3a0407b80fa1b041c0898f138627f44b7895500f602fe1c4893d068a02fa03dc7850dc61cfc3c086ed0ed207ac30388e3000e268c03e895510ea01ec11781e504ba17043f389fb068a24f4127824d06120cd416786910b6e0fcc4ee407b8f021bb43ba807d064a1b041c0898f138627f4212895500f62404320807f030606140a78195018a0d841b1830904ee24f415687b7067d02fe56789fa80f71e0c36f87e50ea21e04376877500fa0c943608381131e270c4fe81eb0c0e238c212895500f6279c36689f9017e27bc2ed8627053a162c039867914ca060a05fc07d0d820e044c789c314b1027631d86a080f725bc570807d0d820e044c789c313fa0a62015c6270bb61e043c187850dda1b7c37187030ea21f9439f829b053a162c2c9826304ba09e413f809d005619dc33c857500f61bcc36386c50e5e1e740058243084204240ab80be8d8301f419086c095af227427180ca9457199433782cb05fa023c0588a2b0ae613d42ac46c192de22fc00389a30d82293c4fd82b189f60ac44f38aef0d3128363728740856325bc4aa836d0c0e238c00389a300fa263c4e18425141a118c15886a10d320d1432085f7127a2404568c9f5101f0c2451347e78c0e238c00389a3131e270c21285c10bbe27bc31d8ade8d9b18d455b46c192de255445f81eb000e268c03e898f138610944ee876713f61b044f7863b079e165c2ff8ad48d83255403e896f0ece27ec265868306da181c471898f13861094213898d10e627042ef86951036207437686df0ed21dd440786cd07921b0444e8343127a0c241c48335066e1f9c1b08231022615dc0aa8a0a8d83177c26580d90d821484567c9c3131e1adc555c29913f11d9e1a28351127a227418483890d2204440d980d9099a29ea303c07d0c0e0d3c4fd4607931e270c212807d000e268c30389ef0ece138c1a6889c8c0f18ec10c8606950328a434a49ff858e0a2a3dbc2c907451d9e4b78007134601f44c789c3084a25543b385c10bae27e431a84650f6e24041b58a8115f6279c5068ab70cde0e0416982fb117e29741d587850dc61c44571889d1562036427a813513ba0444580476792de263c4e18425153a27e431a876713fd2a061c48b008ecf001c4d1860d0ece1a5440f86e30f0a25bc4aa87b712020dac4c789c3084a119431a807d07021a7c45f866f05a61ae44f38a5d15122c023b3c6830ece277252ec1a703662b4444e4a4f92de2a744fc898f1386109431a89ff956e2b723dbc007134618344c789c3084a11945424435886a10cc35046c18d0611d434a86c1091d1d4e410873e8d9f0874194448588761672172c2dd04c5001e4c789c3084a001c4f7863b00fa255424289fb0d9e0e041bf896f117e0b9448046e78bd21662172c36709be0c842cc8753113a06cc37388e313fe18041a0881f13f224f437182e50f0a2a22373c4df0ea622740d980d900ce04ec35b871513f21b9c2f4882515ca27d23a9c5c106860d3449e88e306121a141c4869510361adc37689f90ed217a455689f48d9f12144fd898f1386109400389ef0c762bf2309c0d915d9121600389ef00fa263c4e1842512aa184c242455f86120e2411c855f1559184e2fe89f90bd627d430288e30b820d141a88697127a22744b78309071208e4347806705d22aac2afca7f04c1121631d85990b2e0c84540400780fa001c2ee85e10abe27ea003c613000e27ec3678485098a)))) (q (q (ReplayFast.packedGroup 6 0x1d9e10181f711b51d7e1808a428ea30ed41db840e8e4f1c9c2c8474788aa113c336474188ea12c239fc5ff0b2d1cbe33a86730de51c9e1dc84188e4b086c2cc471789be2aa238ac9f50d1e24f2388c9dd0d2224f2381ca7702711bde3f7873a8de70c64526848e8ddb0a3c1c246eb851a0aaa372c7a708411b8e0ff85db04c51b7e2ba85c9153616d42c546cd8276294418c46c786060da418c46c5800e2742361c37106311b0622f84068d77150c25146b788ea13241df84910e4e16222bdc57b0afa282a32fc38906120eac512828a8c0f04340848a1c8b0707fc552441f8f621014416879486c70efc2c14357863619ec24742b18f760a5e20f8740851704443488336833b0fac2d540cb9402023203ec4e715d901ee41087108057270c4c7800713a2284421289550562279c01589ef0c760f5c45585970b3a1b0c25184c50a0613b42e081eb06ce0c9c4fd89dd12421a0c18181b880570ac44f3807d113a270c4c7800713a22844212895501962484566828b0056127c53584c50a0213b44fd89a313ba01ec3418a87033900ae4c789c3000e274414586c301960ac44f3807d1422109443a80c9052e1c9424d80bf07b210c40bb80ff0ad603040cd855909820fdc01589fb0d3217e42d98ab106aa2c1419f402b90ea001c4e880c9052e1c944e1898f00fa0a2c361842514220ac44f380bf02ee032c24d83d901fe0304218856b0336156426083f707d20ee44d1892112aa2b34181889d005613a403d83190ebe1d8c36f86e50e1e1e5440e87e90276100434a80670ce2238c2c4858f0cbe080c4fc89010bea2a1214bc0cb124225544c789c3084a2b3418182b113ce001c4e884c50a06140427689fb1346277403d868306c50a2e4aa898f138610940658921159a0c0c15889e7000e274450886350c8210e44fc89010936080c262850309da27ec4ee85d70d0606e2065c9c3131e001c4e88a11084a255406583670d86190421c890109460dcc07d88be81970ac44f3807d1386263c00389d11422109443a835713f218d42338ab707020dfc065849b093e02fc55883d901de0c9c04880b1003e0a2c337866b03d216c432c40cb800e274415889e7131e270c212835713f218d455b82e513f601f444e896f06fe24041c088bf08ce00ac5088955098a140427689a313ba01ec3418695103a207c36f86e30fca1e1419184a307720a5c47181fb01950a5e14b83410cde24f41698a8886af0ac44f389c3131e001c4e88a11084a0d5c36184390936140c54e89fa89cb1bac38b43578562279c00389d112de0b9435b89fa85cb0c8c53542b195f627ec17288e30562182c4fc83258d7625ba18ac6f701190b961928afb13f601f444e802b1386263c00389d11422109417286350c76190421c89f913de240424d84a303f6131428380c913462bc44b742e5864a2bec4fd807d113a00ac00389d1131e270c21289550d860d9c1ab83cd07ae268c4f784e700ce0c54172892106fe25bc48082dd03f6098c39f86e30f0a0eac1c4834512790b96064898f1386001c4e886c306ce01f444e8a11084a25540ff80d7033a22fc36f83830e7a25bc172890086af263c4e1800713a21b0c57d89fb00fa22740158a1112aa126c25184c50a0e268c0338356862b019c1b3831512420e041bf896f117e240416e8aed03f62bac1314315860607fc18a836594a204ea1abc0c906ce0c8c09d89210e2a0c0c3a38318864b2bec4fd800713a2263c4e184250b821a6428389a30562238c2f089ef0c76296a158cafb13f6001c4e8869909e22774262807d113a00ac4e1898f142210944aa8349069e24f4490896f06120e240888691066e1da4376870d0f0204d401480c90d760b4c25189f9087210c4337407d80fa25ba148c3eb0aea169a03ec955064a2484181802b000e274415888e306ae27bc0ff807d094e27ec3ae875f0a160d2c37686df0d3224f43b48783071200a455682e905210d5e19289c3131e001c4e88a11084a21d431d83d70d86128c2ce80f101d222bc1c2407d864a248415888e31386263c00389d1142210944aa887503fe129c3b186e50fd22b3c35b86b90d3a27e44f384670a0a01f42b5849b093e05dc09e8a4903920ee41c282f30ab22a54337866b098216bc4fa42b1931e270c00389d114220d4c4fd82b10d3a2b3a158c2b11386263c00389d11422109443a86b70d7227e44f384670a0a01f42b5849f027a07243d985590bea0fdc26043259386263c00389d1142203d424f850b0a0a0a6a158c00713a2142439241b994be1a520abc3b9080901ee00389d1131e270c21285dd064a0f5c4f7402b834e270c4c7800713a22844212807b11c600ac4fd8353113a25bc0df815713cd00ae03d88e3000e27444c789c3084a00ac21c86c3037224841c0834d12de22fc0d9889c8373263c4e18425000e274401583d713de0f344d185dd08721b0c1b3807b11c628444aa82b1093e13140dc889d033a1b7c40e86950d062774276896f037e279a0cec3030ebe1ddc18c831701ae07ac101819c8373270c4c7800713a22844212807b11c600ac1eb89ef079a268c2ee84390d860ee40d3834700fa25bc49e89e70372139445f881d15860e0c36f89f512021f941018a9485630f5c4f783cd134617744c789c308721b0c21881a7142212641ab85730ebe279c36f82b1103a) (q (ReplayFast.packedGroup 6 0x163c3f687eb14aa28d418d867b15cd23364af88cc95db13845194aeb8f7629442d24ae39376218c00d801d003d2b7e50682628f6707dc3d94add88ce19ba56bc765146a2b9a021c045008604da56ac29704c52b4e0fb897e824b049426043058f0e0c141f6831b0b4e2b463d28762959f0e441c986e0959b15d42e4858a955703642948aab0c252b0e50a858e956f1fb42c74aab8e1e283c56d4a9d8c6a1f8222dc64907d61a3423a879b0f861fdc2038405095a12c42d3845b07821534085857a8fbb24443ee4a9783f6162a0dfc1bf036622d23f0c92d003a004c00d87e0951f08b43864125824a155c25d4a8989ba0364294848e950f019c4ad4a678bd61662532c5f709f60cf61f985bb067a130252fc4fb155e0cf44bc46578b6e195c2dd4a5d845e16ea32bc2cf0cad296e06980e5141529661df858e94af148c29386e4949f1b843c383ee85ff044423a84dd0eba1d941168171146a0bfa523c239147f15d42d542ff8ca20bfc2474a338bc20efc56c441d802610724c7c4c509c21a642fb8942931726fc35089878c6a2126009884890bb26fc431885c930301840de813a92ff019c2f2826283c709ec2be81e292e70b7c03a829c92b3278c494c82d13c1242e47888fd0c6a1f1600987c491db006c3eb48d192221a8431a87dd803a006c00987dc919b007400d80130fbd232e3a2879a901b1a84320895f10c6007440640eb81ee03ac3f9488781be0c62436c4f71059219e2fb845f89f61a62053c45f014d002e005874d0509218e350864100251f1600d801d0f8901ce039829c90bb1a84320884890b32ab453f825c90ab0e6434583090042211419a485192f226823fcc01d00361fe220ec01d00361072403c01d100d1b5607080770782017c0fc86d4908b08d44224849803a006c3f948458462181a420c1fb0dbd20fe09b8a7700411bfe1e0849483db08c40f6825e87e3112437f83f0906320c4450836b114d20ee2f5859b0b3210e4038483186da0de4474482f84f60d7a416c5f10d3120ae0fd826290531a2c19a482191a2232c50e48198602204418c881794061daa269c4d314ae2222269c4d309d22242182c305060e286a40ac43b094510f621e84390945204e2bc898c90230c0419b48078036201a406c01b0fbd194e18486528ca31a44328401f90da007a3fdc8630ff51fe641d87f88fe721c43f947e190921f823efc84f0fbd1f7642287dc900f217441747d790ce1f5a3e5c8750f951f2641f87c88f8b21043e2477f90aa1dfa212c85908490ede02883b687f311441fc43f588a20fd21fbc45107ed0fc622483f087df11241f743ed88920fb21f8c3af07e10fbe1d783ee87db0ebc1f6442590a2109200ec01d0849004e00984248037006c212401f930e007a3fdc97f003d1fe6443801e8fe7262c00f47e19252007a3efc959003d1f76485801e8faf260400f47cb931e007a3e4c8cd003d1f16476801e8eff25cc00f43b7876e007a211c423003d0ed61da801e8db31dfc36c47398efe1ce238fc77f0e3d10863eb8420811b1f5c046400b8fae002a368c8070da1154e40c85528f1f20643e2473390321cca384c8190e111e1e40c878e8dfb20ac37e46c990561b22374c8290dd100be3c3802e8e8b1e1c3a247578f0e1d5a396c8210e591b7641086dc8e5720b43954701905a1c0236ac82d0da91dde41687768df31f7437c47c18fba1f023ccc7dd0f311876406861c8deb203437a40a7901a029a3d2c80d0fe51e5e40687968a3f20c428f41e39062078a33ec8150cf91d6640b867c8e5b204c33e472b902219f230ec7fb0c391c063fc861c8aa71f842a946fd8fbe154a28fc7c90a3d1be63e5851e88431e9421042c58eb20b120f1c72b03c51bd639681e2814f1c04053408d8dfa0232374c6f501191b8637c808c805f1ba401746dd8dc200ba36ac6dd005d002e36a800a8da31b4400546d98db2002a50fc373143d1d463a387508c0f01143034a2f8bca2bc2513c50d145d15ee1d9857a8c2713643094a19876a2a3a329c36b144d01ae021806a8ca3133450c40bf8a6602fa2bfc4fb12f111fe2e2847e80430c240104243808e090a08bc045022d090602382408aa70ecc2bf444d889a194a1e5c3ad079511ce226865088c3112c2a94069808601a21f8c04907e10fbe02483ee87db01241f643e1888e118208dc045023504660228118849b114c5194071876a0f82025c04b00e1049e2278472809b01340934129809a04a2027c04f0499155e229855687bf0ed41ef43e3876a0f8a1f2c3b507c9195e22a86568ab3114c2ac43f9876e0fe21fac3b707e9196622a865887ef0edc1fb4a2b8c9228962ba85a8943311d408884ae8df71bec04642f180160bc438346c98d92002a508c107098128064118a150b251df63c3877c8eeb20c43ba4669816219a24fec5e70d2926364188a46915f0be417980989157056c0058a190e3521ce531881a855b10f421f82ac903f21e40ff8894886710cc21e866a901f07fc4f547e98bba1a523f3c5510a9a29d23f2c48709191ca6394808c838302340e087298dea20a4394411f823e155425e47b7845e0cd237dc8070df51ece0ff88f88f3b0c0455646398c7219aa3a8c7510f390f9e1da83e68f630b4c33544878cee121c2c747a788ea123a2dec45508a216f23ceca670cdd1da621b8433081d) (ReplayFast.packedGroup 6 0x2f0606780dd0d9129c607d8a70977f03c424e4bbd8d1e08e454883fd0b552eee06b81b306cb0d9418f4ac78a0e2b1a5dcc3bf15dd2ede551831e85630ac45c440b7816e045a5dac5cd07d6101a515c5c314552ece344864905212ec6064849e975f182419847f58fea12ca53cca7910212eb626084bb034203040264b8d971a165a583c47509591e4e20085a70fde1e4a310c621160d2eae250849f0a7e0f8a5d4c2dd07552bae06f8aea974f17f42cb8431174b19bc33282cb0cb12e7e304845e9727035c03e4acd83fe2b3202cc93f00b2252c359802a94b7148c2938a5a971f16ec0f2804e971b01040384b858602037c17f8886946f0c0451b41058a0e093a080c101001e0412517c1ff0b1d263e278869892a30ce453b8136929f14a423a848f095a283c3de494d8bd62d8a20ec50d049d016620e8059128e252628186989287037c40c48e9852e25fa20ec8e9128e016602c893f128a001c20e8635172523a634b80590a6a251424d843908391fae3f6828d8e8a25fa02cc945170a2e3402c89470a0614d424f849b0d32107419183d9087610c405f814302ee2ac407f8385012202c400c828d055609c41144059971a2e144a6893f12920164482834f06fe0e041a88345118e23a44538881124607ec16e80d903661fac4a78639171e2a6c4a8873d0c12022c57689428fd717dc2f8898f128628bc4a84059971a01644a785f10fd52bbe06f8aee80b30164463860b0fd72e7c4a840598aea17041b381ff173e25443048943077e163c3f687eb14aa28d402c831711020c041a58922974715ac5cdc19b0ab125264a68b8d12922e6a56bc761026925265b1894915ae2e8c4404ba1931a1d7256bc4c9077e11d456b88a701b206cc20d87b909ca2d6c09a88c702220d244914ad786ce0e041c1890511d2080c56b4b938d6225425c7c7b5142a1ee43a285c10aea163c1df89430c1e1824463895105d22a6a5c6c94517192e1649f8b8f06ce2e144a38b93118e18142cc8b630432252448280070d321a2428883491102248c5bac11101be2dd25c2c5030a6a2e1424d85950d312e4e5c78367174225442fe85990b2e2d8c0f583b9129211d45c98905174a0d2c34c8881098a2b5e56b87ba974b09441aa8ba38a221a625d0c93f173f1ac44aa4b9d8c06165a547c4af151e04d25cdc33112852e662e782390c920ce45b485a8970b25145c2872108392e5e0da8134972b18bc50c85968feb1f043fa4b93971e0e04453837f11d224fc1b380070e46250c1a8888117260d3c4634b9385ba2e4c1c7834512452e4e5ad81b314412e463c283aa971f25145c28b8d883a2e2e29c86a097130ba44bf455789e212ec26081a10aad2e164a28b84970f1ab40154b858c76107213ac60104e92e0e52683188f1b19cc23a84790b561b243c683ec9703081c18d4b7f85162d6432842fb8d16038c5bb42f585f60bd25bec6990be218241fb4b7b80ba28725bcc4e101b206cc1bb813516e21c3a5bbc37716eb0e3c40c4b7386020e3c19b4b719406283c02c4aef83fe2bbc33c867715460c6a5b7c11102692bbe0ff8aee96db065c0264b6b88da10625b4c7a50edd2a0624d849f007e0f8a361c53308ce15ca06ac05b01aa04ea23ec0d70d8511ee23d847d1415153e25884b308fa286c3d0854f0dc11b7e087810b143918e60fd82e10c4e1b7a185c30b061a1b22235c11109ae2a0419d42f985f211ac31c4b678baa0fac20283b90b2d07b603385d50d1e08e454881ed067209840fc82df0c0d2d963448920809f16ec2db82cf009d2d8e27b869896c312443b0813696bf11b4286857296bb0d8405d835f06c2185c0ad871f0dc92d6e06c81b30b492d663e08770883f048c4bc441b899a106a1d7c4e1075e0ec41d68909083e2b9a5abc4cd0f4d2d561f9812496a719143324b5193320fcc4e94b4f88f212425a6c30f0af21caa188c31108f21caa161c2c3057609725a5c5770b110e2e184838a872f0c240868396969319dc2d54b478f4215e450d47cd8f9a0c525a2c08b141e0f241008ad8968721ac4c28a74954f06341b04847954e211a590c57916412d060218b1114e92cfe1c086a10c6a1f22323c6470b4d2cf60ad8360908b0cd44228336967706ec3704b3980b608041314b37878a18b259ac2c106710e5e1cb8336966718d4403c9a7100d1fe644680130ff123b659688ec9663233431a896a836301840d8813a965f18dc320801e965b18bc31d801f93760074009801e91db27ac4d98635003a004c47648138c6e204a595c46d0add2ca647e862f11f1203640688ea964f0c0c4434b2585c20ba44754b2387420e7c18a4b2183e2162a58fc061037604ea3fcc88d0ff12c76587848f162e2c5200fc01b003d2c6e1c088a896330dfc1c088a0902718f44f547898dca1af436c8789061e204c1e54b17891e10ac2484b158da61f3c2984b138d921cc228fc47702aa1494587851e96230ec41d68490961f11dc28c848e961b037c36342f188ea11e4178811a838b1ca40e24b0b87620ecc4c64487861e07c42bc848713191f2646987c896131314248849508ea235c27b852911b12c1e31287a0960718bc2cb47c98026007400d87c896031ccc1214afd8c4215dc2c54afb88ee148c2474af9937e18ec424473f879e1cfa579c3cf0bda165a578c68913b5201e009880695df))) (q (ReplayFast.packedGroup 6 0x334446835306a20d2c4698911125a1a0c0ff89b70cd60b4c58089c2819b19b44d985a3012626ec4ba8857088a113c22a86650cd6170430585f10c120b4c46989b7132615d4033845113561a3405683eb09aa24b41a2891103fe098c39d873d0e8608b43f78a0301161e642d585a7019a2b342c783c3080e08dc1198a1b0c2a10a423d8a1d100a12b42a6844c88a3168c34b845108a612ea341c5a3137617c4414466d9376168c22a844f012617f433244ab83ee0c7a135c309183109a618f8521018b0d9c3504093965a024c1358269137626cc4af8b2f11e207ec4df89b3018a1ae44d740c589560b742e0861f089e114c062888d0cda264c04b89a70a6a14142b5466d889e114c287869b0ad5031625585c1018a269c2718729012e26dc2f98992895719fc4e140c5889e114c29a856b098a140427689931356019c34180c51055025e26f83bf14021a52049c26904a226ec04b8093089e11543368b2f05f909ae47682690c3e26ec59788f104d617c42558345136e1a4c4888acd0fda29545648646895717c44db88f109560b744af44ab925a2104478426b84a2025c049844f08aa0bf43364269965e234c25589bb04d609a43a3482988a211542db45bd86020e3c41444ab91e226ec2de89b711da2f5c496895f128a0e24184836b0c3e270c2558911069e168e61a89be89571a3c2ba845108a6080c5e5875d0ec6288c531898d142a1d2c19b858b0b46041c35384c3095626aa5ebc94512be0dac2de89b70c3e30dc1a0891106060d2418b89bf17ae1d8a61bc2030682244261ac95f0d5a270a619c1b30cbd16f62fa85bc986307fc5668a17094d015e0ff8057159930be28684f707e930b60c781349857272406f8894985329fc54d433b93d207fc48d4333867619d41994c2794a204d2612c68912292b3e343857504c62ce40308305159d2c061c78b0098471244526858296032a6c53f879c901f2c045674215842a2a52390c8df101e247231fc2110c7e1c82610c8d905d2278a60fc65b0d82176446d4c1d86020a2a60dc6af12dd1906320801c8b9f306c60e89e90b9e27aa60ec5c90bb627c260dc8db11be170c46e46c18d82176c2f2899a8d8327ac2f0899e82ff13fc28983f481530194360408582fe060c054808498330e644144c0581be123a5a2c0dd16892f5e50a847e979b0efc26f8bec978706f4030813886af283c1ab47e18a8a1f825dec38f071a248a5d5c6fb0e16046a54bc9ef071e24d20f7c1fd03de286a394c575179a2a5a0e1c729038529de53b833697231d4c5c8482b8bc220aa026c4bb175a06845d5800f00992eee0ff857506021a3c11c83390ed61dbc0458a0d0f4a2ece5d9858e963b172458e4b738d162dca5d3c2e30c0d2c762ba868f0472160c56885aa962314a40718475098e1bca22dc5cd08b51e365888b1c8f130ec43c646318c622e9a178c3b105e10eb61d6878888b7132422d4b1d88962c723c6c6770f192ece2ea8bbc943b0eb460247f589aa1fd2023c047143911ae348846a97331a2c5cc46df808a1b7a3f3c44b0fcd2dde3458b7696870ddc5dd447b876211ea178c04505e120f64dc8b42904320f441043b78bde0eda5bec5c317652ca62648bc280971824025405180a22df223ec30308f9078e18781e286c7171c1b1473f8c621cfa1f8c04907e1242e597890a92a718bc5eb481390262ca23e2c8f10f8921264df884887f301441fc43f780a20fda323c05912a50fb623b84790db21e4437283ed0c8d305e14587730eb1305614b83169197232c2034bc984422f242cb4b97822213445cb40ad847202b21e1c3c3040e163a056c5d50159304e1b48058897315d42e3858a882312e425b84108817130c20584be97d309245f44c118bde16ea607c5450f91303629f87c8981713c40924c098b760fd602883f4980f15143504bff8406189c5ff4a3f8b8e28fa0cec5c70aea0672602c3bd0786282a3fac68f07d604443fa85a698072d1c4c64c01871a01625ffc5750b86162a5fecbfd17fe271c26889c497ff137426689d297fb223c44984c711212cf637d871d16792fee4a9838d12d928663178a190b39036e06d805d02750f9e2768a68806b00d41f34b5196a2224c4e388d913be2ee627085e117712fe6007801904510ede10d820d076e16ea5fbc0d706312fd612485f90b752fce2768535150125060ca8940930f26fc4c3448580ce139c09d4441888212125f8c37306c12fbe180868503711afe28086be96d32da419c40cd83fe0c1c066831a97db124433b858897c719d433c8be30d292d1e2bb8b4697d719242d44be98bf62a8257ac61f15e92f9e355802a97cb0974062c0c50d291c5e1df871694e729cc2c74be3842a162a5eec93f00b22f744a94be18a6a020e24f849b01920ee40414bdf8e661b8215dc2bb056e16a25eec6ad12a92f6e18b86790b1d2f660fa8a1a97af17a42cb4bd583fe164a51dc5e914752f4e10c827497a31aa40154b49969212b25e7c47f179b085434a4bcb86020c5a5e4cba700e12f1e278849e978b1334088830101be294c4434a1d846a08c450e4b6984aa04da3a8c3b9093502be0f5859a815b1a3c08884d507d602b4258867b0cee0ce45b485aa815b1a3c3e187bf0ee61e9419c86790b55012e286846d081e105c01a804b015a02bc3a88b5e97871a3c08883eb0e81) (q (ReplayFast.packedGroup 6 0x2bc3a3400f801e02bc22e400f8d161a2405785b30f220ac400786730cea0d2446a88cf1192037c27088050a4214f43798377113d201646784e10ce619c433a8a8311b6307c33683bf0f721ed452a8a15110e16241b38afe8f2302bc1a486af11b1003e3458687001e1e4449b882d12711e4605786870e8e02bc007845d869220b446f400f801e1a2c19ec0af118a1a1c0928936801f0d2400780af1819003e343868b015e003c49b88c5024b17e434c400f8d0e02bc3a3812502561a1c34580af0d1216cc5e3833d07f60c4c3c88581001d049634380af0e8e1a1c3458689015e16cc5e3849b02560cf43c8812507d217641dc80c90d3217e446c84e708ba10043cd8a5511921b1c4634791815e1a642fc85eb11b50cf619e893712560fcc5d6433d867a1d1e1a488dc867b1d1c1a4833d119d1d1e2fc85f7119d16ce46b8349126102be05785b2839719c433a849b0396127a277c9db134213bc46985ed8a6a244424d41cb81920ee450340af815e072c344868712d217b44b1882912d517b6343868b0d12072c05789690bda04ac189874707f61abc492896312ca13c429a800f8936003c4784747820a256a2f6c67f0c8e1a2440289db015e120434586870cea17b429a874713ca035c1b883190eca05c403e89a109de234a2f6c67f100a1a244ed868713e602bc3c889f70bda2794276885709351e4642b89528bdb156c33f86470d0e20144f980af0f2217042f689a100ce223447f81f706de24b2446c6750c7a21241eb863f09461674064803d03d61fcc18d80ed0eca22f40b8807c8f2319fc3238687100a02bc24086890d161e4403385e5128a223447f81f7125b0b84496494586de23fc446c63d0b2e215e1eb8848900b072c3438969015e1a244b185eb131d02be40285b303961a24345868712d224944b18961015e259c5dc8a6512b502be2f580af16c62592057c5eb12c2037c32d86730cea137452f895b0cae019c1f48ac50f361e5452a8a0f015d201604985b303961a2434386730cea25a44b1896112d617c440284c509f6256c5dc896712a62e541dc836715ce29344434805905a25aa377c997138a2ee44ea46e393d625144cf45b3839619fc4b6458b8bb6162a1eac9ed13b627cc4d0880509ea17b4125841f0fe62be41ea85968a5f14e442443e58176056c54c811a87bf17f45b142b189ee17dc19e41cb8dde1acc344868712be072c4eb89e116c60ac44f485fd05d31ac44f842b18d0e1a240e582b10d6627844eb8b630b8213dc338867503fe0c6c3b18a150b1e0ee424d89cb17720f92158c0c901be22320e5c6b304a21a243458687025619d41ef82b1105a14bc24d82e9138e24cc4ac8c2101be16cc4ef8b5103fe176c5dc831b13321d8c2fb8415141a072a2d9ca5f0bd6166c4cc81eb0b650ba61ef86890d660ac4297849b105a2d8c54185c105d216d635889ea8b6719d418d829717110ba634382e907cb1ac44ba42e983fe19fc0338bb9139a0ba41f2452f905a1a2433f89d905d22a0c34c89d50b8217dc0ff899700ce0f96066892c85630ac44e98c2f0a0614344e28997177227542f589530cad0ac627b84f109f6271c4cc8bb913be17ac4a9859b0b2e278c0f5863d05620dd447b43df8d6619cc33a83b907be13141f284f709e213ec4e3899901be2b9c5dc87b913be29542f5888706360dd40f5852f11ed0f9604984c50d1219cc33a89d3185e140c28689c5132e037c5738bb90f72275452a85eb110e0c6c32b836703d628621efc3b90d1219c441683df13b22a0c34c89d50b8217dc0ff858f132e16d45c443df84a204ac1898355105a0ee435986870ce219d41f280df07be25642d98a5f13be07fc2ed8a068b6719cc4cc8067177213842f289df15ce17ac3da86570f2e0fa420243df81be120434486870256219c54183df086210e42b986a1034e0d9c42b87650d6205c42d2897487cb20b41dc86b302560c4c33883e50b662d8c4338a830b8223c44e6899513920ba403381ff0dc6264e2da858e91e30f9c5f9803f087202fc07f81770d4116ce34388f087cb1acc343812b11e2003e09184c1083e12fc007855516c62a0c2d983e507c60cfc1f3843101da2c14558495f84a204ac189835a92230f34424472f8d6227da377c6b30cfe19cc33a85210e5e131437789e50a6a14f44e7891111791bbe26285210d661a2434386730cea257c4f089d309e213ec4e3899901be30143798bb90f720dd44ef8a550dde23da4afc4c50a4219cc33a850309ee14f44e288b31223037c1bb86f28e5f244429086870a7214d429e86b1132625d434c872f0bd617c44af49938cfe21224bac69912ea26745d789f092eb20b42fb899e92bf27ac4a2cbb913991cbe4e588b901be13841bb872e925b19d460a826292231acc343867f13ca23c635889588ddf17ac18d863d0ddd234e4f989db12762d544d048578cea0c5c18c81ff10ad22364eb8bc71395215e0648c2b178e2752414c4f1105920164f989db13422abc4f6479193e6276c49d89cf134213bc5aa4747939e150c45e46838a8614fc42540af95ce0c6c1dc80ae8cdb0efc57345ab93e6182c4f840938126270c358895e8b4701041f144558db21e42229c111128511461f584ac889f011c19c444d847228aa222c38d0c8d03361b486468127113c22a89bb0126168c33689b312be) (ReplayFast.packedGroup 6 0x247230ec381070623922d6c3f50021146623c86f2885f08e45124201847209aa0cec20117ad013e027850b165e10bc027417f84720672027c04f098a1ae428c893312ca271c45a838f0b5a13fc289817f13a611d430e8351122d05a60b4848c8eb7278c33ec5fd0f2118764cc88d91266271c1bb80e31426297c3ae89df144600443ce89e08b5b2cbc28cc04f098a1ae435988a9160a13fc289817f12c6152c28c856586a2241a28cc95b12c2232449287a701c6253c3dc83eb14aa25a42c1801112cd11560718a12809f11544b2804f0a162bc222ac04f085f142c58243ff87ae128a01dc03b07c50e862178519168d00462f58010873f1ac44e642ef88aa0fba08ac5450fb9013e0b086b90256013c4d68861126623644b2838f05de13fc289817f06a21a5c4e98999122e1ac44f18ac511ee0b741ba81f717961d743b18a09144628343c288110f3a1d2c1d5811513c208d40e1801100ca20ac4ef432f958a23da177c04f165d09f6217859283832974135404f82c2131435c812b160a13fc289817f06a21a5c359895d12ae213449288c9120e25844b1895b0602152c23a804f07420e7c2d689690022259c0ff85e114b61ef439e87db02da2a9c089832f04ba097c032805f07fe070459186db0dd21594364875b0d5e1a8c52b857905de19f4311827d0c3916b611c83eb0baa2a9c3df87a50d4616b2027c96112b62324492884d12ae25745ac89690022013c4b34b5987d61e745ac8aa6809f178452d876b14ba1d2a008c04f0b7600440f2883a97b70e6449f4337866a0cdc089804697af0f242c746cf86fe1b3a10acae5077e08525dfc3bf15292ede101831e96032c044b24ba18d62267a5cac0f30fe52e262ce8b5d802601c2570c30315c128c64b5896705061c12517c93f12b228c23fec5750b9228ba382c5ff0e090aa61c182a88d7b1af43fe862c929f038c4a74b5586da0da44514b518d622762597caf112c92c163598b018d5625b257fc6b315e31ab44f24ae19742129a562c3830c6e1a842a287fa9587011402484b2957f18bc2ff85988f4f14a407187a6935f256c1fa85dd1822259a3e6c7cd05091ae64d786b9010d2af635589648d7326bc35c8abb8d5a279a55cc1ab036e1b82557c38d12951ae635c89ae954f152c5834a4f8892293a42fc04500921d0442f4a5b877e022c50781ff0b1e1f9451985770af2296a3f2c3bf0116283c3f28ada9533254c317807100821b9a532c2490bea16ea4d7c34b135d297e0ff83bf176d296641a883314aa022c5ed4a498d62278a515c6af12d5195e2f58656943318bc3734a07894e191a500caa716b9104e1eb8952806700cc020841293f7268c344899693872bc44fd49bf800a30944904069880a028c0344005800a19fc01549b393f21a244ec485193ce1a244e947d789e62aea277c013003600743eb424b8a862efa007c24b0b750016002800f13f61a2c49d400f80561c44277800f0ce22d8c34585f10e2b1ac449c47118e2a1a1c345893689df25bc3458924801f13bc00789e70be22b82277c68b0d6624ca007c00f09de19c427f86988ceb129c02c46718e221a2c344893089df2274345887e800b003c002834907ab0d1c44d41cb8bf2183c1fb4005800a25b447081cb13650ac63ba835e8397003c44d89fb0d12276c27c81210d0e27cc19583130cea03341ea89ed00aa0c5c3b18a150396273c42886710561072e4fd868913b61a1c0e585e109dd0f56007889b0d12276c27c868713e621c42c086b107aa26ec4fb83fb0c5e254c2f486e7008201c429c84670cde15cc2b58665059609324ddc535136f0f5c24d49b3800a26be55e896c934f1acc4f242b18bc22962002c9af001e19c433a834b113a220c4d38689000a22441588b63111217042f58895103e072c18b888f0ec60efc56149af801e0d2c44e888313571acc44949a7913a1a1c44b495992b20ddc55f497592de0da44aa495f92c20da44a34959927e0dc445449458a8a21224a0c53f0ff5072e29a84ed03951fee00d8013003a1fea496c01304450f5e1ee83d7084b109400d801d076923c639f884891a7030407f48c7803a1dfa457c9c70cda277a446c9c70a7a22c2336c4e10cd9218e29f88cc90af20a446785c711b920a62f085c913391ece03386cc809b013426046418ece1ecc460400f801e00aa049c0930c81201604989408f23024c5ca42f581260bd2009c0930025006e049801a8cd3024c431401d812600722d9c0930cd1117604988ae876f024c5244099812602620e7c093039d0b26492868f12d102be492869112c5003e164800f0cfe02bc470868713e61a244ed868b12762fa44d084e10ce625b43238b0d0eca28d4573866d077227b42f78af90b2d0b2633f800f0d12276c4e785b309da1174343868b09de0fec49d89f3015e238409583130cea25b43c889f7019a0c64323875d071a1dd41af82770a6a262c27685f50e8e126c1f38249076e048c07684bf067e0e142aa83a30c6e0b441648666876f14d427687f311e20edc0f447918cfe003c358896c8b67003c33f85b313c91d1e24d803f093d16ce359896c88bb032406b8ab911790cf629f8848801f1a2c19e800f0d1224c427b89330d66249219ec68708ba003c0578689067a13dc6178bf511ad0cf61a480af11b21acc464400f8d160cf4343800f08bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6e26283ab0cbe1e144e9807b0ea613ec38d8067133115fe2bf89e086171cec39e8a23168a0c2a38dc13904c6096c08381110472274c4f0857f133225fc2f0875b13bd0cce45a88f7158a2922098c0dd019e04c40968047066629fc12d451992722a7428c4561913e230446f8637181e1a8228cc8a50fc21a82185c30b108913664a2885c891f17843f2446f80b60f96359891687970e041cec7f90a8a075631a86a0806700e40198183030a11bc0ca81d482b70a6c4d5411b871a220202dc4d902b6016c24789a3127e0e64492834913ba232202dc15b09b2016c4648b0106922f6c492405b89b2123c4b5815b053625944b0888309ba037c426895712ba24fc181839907360e7418d875d0eca05c451a898115f62c1436d86e10f161c244ba811b0a4e158424281350276256c02d8b9f12c611d420d810b0795046e06f851916ae046c4b18137173e2a1a0edca55115d056e14d84d912ca220c4b084dd109a255c4ae83e5091e25ac4d18975140214a4291893f06062c9c3ae876514461dd40b8835f06c227740ed88c9069224944a18b85066a04241cb8963057a056c5cf8b3d0e36256c0de80db143528064ba896b03d6137406f89dd1192182c1a48925170a284c4b18765173e28d44ad8495077e0ee44b382830b3d27764b581eb03fe259c14185fd0b31268e26c8b00891f1364357896487cb13644b0829b1106259426e80df12ae257458286af12ea1eec3ae87650eea298c0b88a3515f60f942b085290aba04d449f830306be0d843538619031a02ec51243e58536220c4ba87bb0eca28d44b5896509ba037c24a8b570772258c5cf895b07ca0efc46489670506182c2cb43e58f761d9451a84dd01be12545ab8963173e256c1e0848f0cf62bec0b8875d0eea288c4ab895d1302184c5758067035e04dc42283e506c224fa4bac36712b224f659888e3980e2332457c31b0ffb0c0c49f47d380b604ea35cc479131913661bb842b8d66271a1bbcaff05361acc449897d10c21ae41b386b113c60ddc5628637116a06fc4a58b0d071a0c0c3ae87651412288c3ba8a6302e21e141af8361075605440aa815305a610ac46c860b0692199c499864508a60cd435389d303ba118422f87d30d32266450d84c501b510ae15a8893161a1d940b880df10c225f44d682e70b4a1b844cc81ef0c12117c5fe89d3026a035423a86df03c22b821bbc6b1062623dc1bb83848797300c1e5435d85ba07dc1ae83aa86ef278c1b3889301be21844be89ad02c210ac4a585fd161a0e34181875d0eca2824511877502e228d43c2835f06c209ec13c83771266250c229839713a6117c26c8999098a1ff40dd86070df60f0438e86c515cd1ff601480db174d0dde43089ad0692136446c84c505ba2c7c1d581ad0db61bec3e8871d0d8a0ddc24746c588ee11e40ad46b985361acc4498aff0d62278c19786b911ee2b1431b81bf0d42252c3fd8b0d071a0c0c3ae8a090eea1e141af83ab04ee0b4c15646b98eb6278c449842b037e300419780df13be080c18f8a090f0a1d8c50a8765146a0eac16e88d90c160d24499845313a6117c34c8999098a22bc1df8677092a2bd42c8442b93c605844a5838d0606224c19780df13be080c18f8763142a1d9451a875d0eea0d841af82790d7223645dc842b13322e7c5fe46b98606277c101897d135a182c1a489331286114c4e9845f133222bc1df867708ee16443148a0088570cbc06f8203063e28243c28765146a05c443089ad05ba2ee458f83ab133206b430486db08be1f444e9847516ae0dde58b851b0a610cbe1bb837505db0cbc45a40cb81960bb21abca0306ad0c96183851884fb10ac13e429b8ffa0c94490835105350c9635c87fd13ce0a6c36283530a1625d449e88e3064a27e44168699158e29bc4fa83f70b82268c4f78bbb146e041c3ae84c10fde05fc4ee4a5f81a62e0c2504a5b8eaa2f2a518c065008d28ae6148aac85371ff414d46c58ffa1b120e0c781144607023fec7fd06a6013a3fec7fd165d28960ad871f14ad1ff60278353160907660ec82408e0b03941e48aa30e09146606985188e0b03945c04565804224fa250c0d3169d05162fc82470b75013e2b281450942245c07a804f1282127a250c6b9028a24cc2b2896511b20e3c02784a10d62278c41689e10f3a1dac3b78a03141a1c1447b8ac5116a0ddc51b84d913bd1c1611c82dd03ee2a6c12e89df0baa18bc38289988acb12840a289c712ca236435c8933071e013c2b247c186ea290a2b2c6b106a21a644f184d9122e1704304882d13be07fc4cc89e1077e1e742ba876b0116163a26cca6f13c512865978145960a1acc2b28a25160a1acc35c892509b2013c5ed88c9124a05144168a2a828b258c2a5896907f208e4357879d12d61dac3b787711406022c3d287c114b6256c30484a1019205142c1841507a6259a250c4a114620ee43fe4a5b899e17541f58b48944b2c1435988c90d7224940278351120e1abc34c896b0b8218242f885fd12b60fdc4b4896714222eea4a7c4390c85234621486bc89b31ae4359892517b61acc4b088c90d722c1402786af12d620b44b48925109a255c4ae83510d32241c2e085fd0c121e744b3895b09b21daa3edc47508f204623dfc38315651e9e07283c91845136626c8a5a8c3b187448e8115822a2342379c91b105a) (q (ReplayFast.packedGroup 6 0x210c484865b0386187447288a302d2094c3ee41c3871a0efc2f0806709c204bc2ad82dd03f620ac39d873d0e861d4c507808b0f321e14576859308120eac2438bc10c5206ec3d583e082d30efc2f0806709c2058406c8b5b070a1c343878713051e1dd4507808b0f2e124428f8169081219ec468861706bd034e32d805901a60db41b58367066e14f448586a081a701641c6865b0676034c1b188ed171613ba069c309071a019c32d85e1077e034c1d282bf0a7a070a15fc379057e22821bcc5e100ce0de21d2c5e100ce0e0458c837985ba20d441588b90e7620b451184f7051622ca19dc33b068a24d21b1c38106fe22dc47c81b316b60b74510433b8cb60d8c19d83450a310cee1df84e101b22d6c19d870f0c6e283c57b436387020dfc19d834511490cee1df85e109c203645ad870f141e022c56c81fb068a239a024c0491741079e1b6836b115a23bc29e82530cd21a84049801b0efd0126360800b00921e2c2da812f03ce0d9c358805906da0dac45d88fd0a7a094c571433786ce20c415fc84b04a714e43d141e7877e019c09786b100b2034c45d853d0702070e350861f12160b740fd85cb1055034e1c781b301b22d6c386870f00f6288c507808b0f0a09ac5768253075501263c583450e29002e097848101a6196c00583131826046c0248511069620b40e1892b133626741c7879d102e28da0e1cc130626156c0f38869136a260c4f4833b126e17841df8a37071e0c0452d875d0eca1d8c50486770af215dc5118775146a283450a878516e616f45ea82350e920efc16e882b0c520eac0328189038629d407187e483cf304c0f3838f06021e743b58a03146e2f2c50987c10c82038c40987a7116d079e2ea893503fe0efc2ba858f0fda295433a4049890204bc069800b0626046c0248888823719f42fe862f07be0fd42cc8597008201c423386310cde16b414f800f044501264458885107204bc6098895103e17841df8a590cea1d943b18a35141a28545ea858f0cf219dc2ba8897105a17c42628c2f14be123438285bb0b6e0e84117864504ba0e94353400b81a604bc08d851114de04bc288882d00160d4448d400b83ce002c1a8890c801704bc2ea8049077e002c41a8367066e18dc350853906a21f72024c3511231002e2ea8239071e0efc2ba883500b20c24135876b0ede1ddc045872b06221e941af83630b1e06741d88a47085e0afc30b81f10092002a19bc35111c9079e1a587e08237034c097848110fa046c0e0c5fd0c5e0f7c1a285ad1792166208dc12f01a621f444083cb10ee20f443d837905ba046c444888b110a22542f083bf0e3621fc0fd8835112e20b42f88c2f09ee224418481c10756069c0db81ab03ce187c2c987e30fda288c3ab833700ee0a720f3c1e70ff216dc233865508a219bc04782fc907b0dfc31b81e70d4120d62ba82dd03f6264c54d40d3825e1eb460980d30b0215fc3be834b0d6224e44f8838f06021e743b58a0314261f04071881311fa22ec3d3c53d159515fe2bf8a8281a7304c5d0877d06961b04189855b0d6221ac4c2893913d61c841c78301077e28dc52d875d0ec619dc2bc857714461dd450a8b730b7a2f5411a80d30e9301641af8361050a063405d87490e12286c08c84c90f4d034e11a8a3714121e143b18a0d0eca28d41df8985137221ac16e862910560eac02f80650312011c0e1883d01a61f9629284928fc30d4448147d3929a16b23d6c77d0f1b0d443c5c6b112391df635888988ed3019c3dd8aeb0ec60ea456f475b88da1434304840f082e052401a876916bd0ebe03389830baa0eba025c50d00a2012a38dc345069621f22e6c1ad167511be3e187b908ea13342568b170a9a11ba0e7c35f03ba09020c0c1cf030115fe61786568a8f019c130446f8a622d5c230402f80ee081402e802f156d0a4e1df85750eee0a4a228c5590add10fe297898a82d316245f686790cee05a41b04433877e15d441a88330efa0a4e045835f06c60a4c2c7433393e60fec2e085c70b9a27b44fb862f06161c94038846717490c2e3008b02859b18bc23685ff17490ac6297856a855f18343d642ad88ea132422841e78a721fe2097c48100b61acc48b812f11b21ab41a789e4825f1acc57886b30536224c240805b122e079c097837f11ee0b741b3838100b222d40df83ab0f021e14511807b16b626641a28933004230cc32981070afe274a098c1bb062904be3598af10d6604bc09881fb13be1ac43ad41318d66120402d8917025e07ac1a2893303ce0a6c449825111ee1ac44f18ac50c6e22d40df81310d4201642a3830906da10fc1d582af0f0209dc15841e78d662aba097c481025d01160228baa82b703743e9412f8536056c23786b315fe04bc600834f11b203640d983451266079c47b837905ba0eac3c2807b0b4a266435889e3173e2ff45b789d283cf23640d9816106fe04c435889e30eb6277c4a5836d06121c6c515892882630b4c61086370d42151c156843f08660b340f3412f95fe11bc600834f0d66236423788b507022bfc4be89ad02b60ccc16e834512661ac44f1875b1296277c1b58309145627842f8882d098a1c6c0dd81ad02620c2c0978067004226643b5845f0eee283c4e9835f08ea2dfc13f878c86171314430897d135a20fc08889d309f626642f0882b0e760c2c511838b0629) (ReplayFast.packedGroup 6 0x7d411e8a1b0c0e173403186cc8147217c1df85c70aea249c49883eb0d6e0ab42d380a30802192c32784290fcd0afe1df85c70aea21fc4488a5b07d61324101887b0c6e0bdc542866708ae19143c9423b822a002c097823b057e0d2416c8b630c1e17e44ce42d9825e002c1a982d918260704286824f06c7275c5ba893685b3225c20e8888857f04bc609800b06920afc1b184f716c6072c2fc82d9126d0d8e38a833b871e114c5a8433786a621fa140c3531121010e57487b914aa010a11dc12f022a002c19b823b16c6183c5d0423b825e002c11d828118260704198c60f06610cde2d0812f022a304c1fd83bf07ee0afc5b887bd04761c545948b5109ee0b661df8b710ed628445b942bf80160a061a9877c822b04bc00581e705020afc1a9860b06922d8c1a7887d1212210c481891509c20e3c088847505f6228c08a836700b20c2401082d916fe1dac2bc854d0aa21ddc507836115d202e406e88aa85f713840d980d915ae2ba2140c34f121a107448d41e7825e002c0f382bf05020d3c5d7890c850304bc00582bf0c162d8c1a482fb12060a0448a42fb869e002a16cc309182d0afe00586b1069e2472140c11104b72ca43e187730042016211dc3490015079e0058353106d07064958b75132d04c60d6813082d30c04443411b89922ba2005c12f0902002c0b4802f009601b60e0811a805f17f431785990cfa14441a88051023611b4036400b801604bc46d81e7025600bc46180df00861d943b18a35142a1ac446f804b119e13841df8ae9092a235c29084f716c601442e084c117da2b64083861f0c822de43508383113d010e5868058805f079c095800b11b604bc0b4804b119e0164140889f04b60d1441688c511ba215c021836d005e2302021c37f008500be2ba830901b206cc1c683bf005e0a4c3c1876b07560e5c135802105c60b5c11d81091041096e005812f02d20a0444f81e70256012c46788db09ee096c46b42818a7a2cfa12dc3bf09c206cc06c8b090f72139409a811103df0d1446241e7801621e40f38c1306a2230a0f3c00b025e21e41a588c50a22236c24081690cb620b402888dd0eb615d44678857077e0d444618a5b0ece190402c81e7113e0e0c2b041e7801604bc1a588c50602144417d80e3020e1b1c3ae898d08ea130446b41698016018635888de8087094c3e4400b825e002c391812f00160184095804b0a1a093c2e78043182601641c68303164e16d43ae876303fe1dd45858a150d620d7c43589b913e2015c2ba861715c206742c7847708f20f1437284210db2200413d862c808704bc005850d049e0184095804b0b9e01641c6812f0a1a093c1fd878b0b6a05a4021837f068a1ac443589f1127215d41848239155a1dac3b7808b0e5628343d2819d08ea1e2452389d903e22c841f484c10b1e097c30f84bb0772014c3508567082105a616e812f0d6227c40f781690a7a0e04350861f1082079a0f7c1b30ca6079e1a2893880c304bc005872300c101b620b86650cde01b414f80d585960bf2030c12f001614342408061009601443ad4061825e002c286824f00b20e343d683030b6a07fc35884a7113227c43ae834b14462ab449c40498aea090a021c6b111f9002e097848100920c4c021800b02362e82005c043025e0124005805900c222b406a88ef07060cea06ac12f1826266c0ff87bb0eba1dd41c6830306be0d84358899f14aa214c4c880df0ab612041ae8279035a06ec36d86fb0fb21f4438e86c515c215d44ce8a4f105a11bc27b86ee80c304bc0248c130016010c4cd81ff0f761d743ba8059071a0c0c1af83610d62267c3b18a150eca28d40b8885312e2264406f81b302a605540a88061145a0b6417386db062a200c0f3882d098a289c06a852d0d920a045a041e783fe267442b85751862163c30b8b3680c3010c097800b0092266c0ff8c130f761ac44cf8763141a1d940b8875d045a214c06f848105ba0d741c883930d4a1a8c03085a1105a131427b8b1f0dde293c5834061872207fc42989711322037c4ce88571672098c12e8acf00c208cc23a84cd0dbe12ba021c12f0092304c00580df062612042708bb900ce010c08d805906061b340d988b70a7a1efc005812f0092304c06f806709c22ee402184810626046c02c83030d9a06cc1d4838d164e1d743ba835f06c21d8c50681bb035a26c4432864111f21da412d827904f609fc2e085d50b9a1bec5b187330aa61c7437782430d8a305a021c06709c2304c06f831303ce15fc1d7805906062c9c1c686cd0eba1d943b1877502e228341b08043026e1ac405d89b913e217543b483a904c207bc11b85cc83cf120435886e28093002c09784810092034c08d878a81a712040f381c101a62e820f3c367057e0164418836b0a7a1a8431d87c481a712040f38059057e034c0b4853d0d421ac459642bf8c7a08741298b8883cf0e041bf805901a605a635888ba81a70e340d98b5b00f61ac43c28ba911f90126005812f0092034c4868059071a05a41b381e682d3016415f8169115a14f43508635066d05a619d805902d20d14495433b91de094c19bc01b0026231a0b4c1b305ba194c6198168857f0e041bf88ad11de06cc16e83ab0f02288c1a2892b061230cc5568169932e21b44ce40d3825e034c48c805902d22d541b3811482d304bc02c838d121e))) (q (ReplayFast.packedGroup 6 0x29bc03086b112720e3c3ce876b140604fa017c11314de1e32014c0290112026c012802f000a0a6c29a8113093e13bc0a180be827f14d45d88a128053026c1a98089013600940178113027e0d2c01488dd105a0182014c1130d62304c0ff80050536191c5de8303094e1d745048a230eea1e14423836106be059c41689370a6a047c0b980bb031a05f44148259050e069c014417d846207fc253875d144600141c5882d136a28243c28763141a0c0c58580830aee058c0148263034e05245af899c82cf0c0c0ff84a70eba1dd41af8361000a288c4238763141a2c2c4dc893913e214d408f81730716041411880bb031a267c36080830aee05960a4826302c70b7417387cc8293017c518413f8112026c012802f000a0a6c08986b1027e237c29a849f0f92050c361413f800a0a6c0898c130b9207fc2ba8be080ef00ec0be402f92320d4c089802f0d621bca017c02f05360d2c46189030a6a044c11c86b1123a014403b8915120a09ac3b787a502fe2434304828708da052420b407787ce04fc260402f8d1601da012c08901360094002829b0016058c1a9802f073d058e002800b02260d2c49789c91826058c1a988d482c70e3c002800b146e1d74511879d139620b41cf402581120094489411389fe14444df829a8137022404d811310f21a64305877c82330f9c5b181cb1759044e43e809b13561a642e0811314de1df2089c0050016223c29a8c130226225c416877c82272254128881f01ab15d4041409b90fa0014005809b111d0226189802501aa273c44d80f506860d3449d80890d1629a414d40d586a2223c4d583510a0614d417286a10ff210e424d409b8a0626aa044c4f30a0a270c02740798ba217144cd4047877218aa012c0250d16011c48f889b068624ea023c0250d16011c43e80778696240a023c351068a21fa012c4450d6204bc00589f7123e226c21f836707020dfc45e864703f227cc5468343064224ec50c802480030c241af836104f209ec13f815302a2055400083ab036e2ae40b28a750e66286c31481cf040a0a7411f876e80030c241af827b04f21e043c28a230042073c39887370d9202340708077040a0f2400086dc804b0c2400588ff05ba27cc4de898910de04bc2ad86b113da02243bc877b0eea1ddc3b68025048a1e04419802104d60e2c1d581ab036e2ae437d808d0e121f5440487db0e5a15dc23986a7008e054c068811300f20de42928460808f1f6c023811901c20f2425484908113002c47f89ed03f60c2416e89bd131221bc097835f06c209e413d827f02a605440aa82cd0cee026c0db8ab902c6059c0b28a7514360f1c31480890925026e47f81fb05ba09444de898910de1ac44fb83ab0f021e0c3c28a230dae16343a9826b062a26842f9846d073a026c4b9861f0cde0354332439d808e0e7453a431590561b5451842cd86120d840a8815306be09ec00589ed03f60b744de898910de04bc16683ab036e0c52166c309131221bc44d87810f06288c4c6802108ea1f6c08389db0e0e13e44bc86c90daa26820fcc00b113604bc546834312761ac44fb843f0c8e0c242d0837f11fe0e0445e8367137a262443782dd155a194c3b5876f0eee28341af836104f209ec0a98ab9143607e436a8a9b13420b344f6431586be0d8413c827b04fe054c0aa8165062a1b2453a83c70c521cd21d7c73910150926124833e874b063405d8044874329dc02141cf8612073c135439d80ee14b4070817486f306ac55c878f06f229d423b86f886f30e7436d87d906f229d21cec4770a9a2c3c24983bf09d50de623083c50a550dd623a83748677112c19d40978bba025a19bc681066d09be347826e84db131c13643758ce60fb2182c00506090a4e2e3829286bb0dd41ae4363800a2b8219dc3b307410cde2e48728860f111c46842d987662d1a15fc00514f10abe0028818837300140dc42ad87061362140c30714bd09be2e4842e84db1a24553417f8d2205fa12dc69108a508f61b68c3284771a1c226421b800a2d920fac0051285079e34682ac82e70014408411f800a1d2a08ac4f9023d028e29a894080a330bc028403b887600ea03cc52d00f205ca021c1b301b204d2005c12f0902002c02186050146045432d83df06920d3c13a862f0616086c0f382d907f601c4233826d0cdd079e48d86f3185e099c60841158146002c0218605025e2d8c1a98349022a079c609857f06c5079e1a7857f123504562bf88968147010c005812f0902168408a83df07f209d4185821b014504560f3800b008618140978b6318260d4c3be833b00160d2438a40a38c6201c4286826f055d010e005812f0086028c4f486b113d60d4c3058349112a2d8c49a89d502222ebc12d899a8147010c097800b0bf20d3c5b1891906a60d244ea8c13112a24d454b8452808704bc0058115182608ec305834916c6028c16c83fb077e0fd40fa80df16e21dac021838f0602070419a8a5d13ad010e06f84e1008624c20fac12f0016182c5b1834905b20fec1fa835318260cdc44b8281071e0c040e080e310ee0e741c1887b040619d43ae8a230f6e16ea0e0c4c91426293457440a3825e002c11d860b16c60d241a981151826028c5d781c11111028e2ba85c7077e0afc27080df16e21dac3f887bd0f2a217c051838f06022ca44a18a5b066a297c4d4897b040e) (q (ReplayFast.packedGroup 6 0x21b4338402f8d6226ca012c089004a247c44d8005053600bc03286b113ee02dc4f680550136080c470846d01e723fc3068a8481371414534809b01e614d40f58871123e27b402a820311c223fc24d884905ee02fc08a8289076d045601d83e308720aaa04dc0e917290196012889b0112247c002829b005e141429a8065022a045a032c09b0112009448f889b005e001414d85350a0a292c0324117804a026c044891f022e24ec180838f113600bc002829b0a6a141452586b113ee29a4066843f01e203cc5e5869d0fe61d7424d8647070a08243ba803b05ee0d7c13b82aa80cb01943f9820d04ea1cba08bc09b004a0f5204dc09b004a226c0178089123e001414d85350a0a045635889f714d2050c35f40b78a6a14145258065016e1fca04dc025113600bc044891f000a0a6c29a85051496026c03287f30d6227dc05bca69087e03c41c2863f109101961ee8064813700944d0808911c200bc48f800511360a6c29a8505137a26244f685e1088a191c1b483030d62129c04189f70eba1d8c2bb8a69087e1dd450a80f1070a0d8445e828f093621240aa83b9084e1af42c9406581e6127202fc041076900be0448025123e001444d829b137a21bc4e786b113ee00bc31780cd00be07ac13a8abf0b3a1b9c47083b913e607dc0fe88ff055a191c45e838d0606038c363875d0eca2954511877514c628d43ce8361127605540a980650eb2124c296857a80cb273c23a809a80bf009401789cf0d6227dc044891f000a226c14d862f087e03342ad8871137a21bc503875d0eca298c1228a3500be0fec28785ff08da2afc2cb866f0cca0ee4165829f0c8a0edc47f82870ae2148429e8549117a038c249849508ea1a9c27583a707260e443e3817500ea1b6a02fc025005e1ac44fb8089123e001444d829b0c5e017c300827506161c9403884670cde19945d2826500ca02dc608405f804a022448f889b000a0a6c35889f7140e1d74511802f0c5e2384222805f12761e744f985e915321b9c2338665171e019405bc4f907e9017e22280251342022448f889b000a0a6c4e786b113ee0334503875d14c608b43ba802f0b02156c4de8989065602dc33c811500be212432389db084e0d841af84c90a36186c0f087a10da61c242a987cf03ce0fac29885510e82054c08b411593421d7453189cf000a026c33b8765146a1d7411689bd10de1324192848d07720eec1e0895313e6079c2a6857a816f11140128089123e226c002829b0d6227dc503875d14c600bc05b809b93b6017e27c81210c5e0e1c25f83f70a9217a454c86a708ce2d4a017c0250d6227dc044891f000a226c14d802f13e6017c47085f5022a143c236809a822b0094044891f000a226c14d86b113ee00bc4f9805f11c217d44f68115040623fc0bf8a84822b009444d8089123e001414d86b113ee00bc02f88e1068e24ec1c789f30bea281c3ae8a23023e08bc08a85b902fe019205bc025139e11d405b41158112009448f800511360a6c35889f7005e017c470834712760e3c503875d1446047c11789f30bea13e460440b7804a0224014891e80bf009401789f30d6227dc044891f000a226c14d805f1342143c23685f3013701944c3866480cb21c432a83b70a5e15ca02fc0250112247c4e789ed03fe03345038763141a1d743ba8a23137a21bc4c485e1077e026c33c85770af2017c49d838f023e2dcc11a864706c20d7c05d818d02c9017e01289ed0112247c44d80050536273c35889f70bc207fc06683bf013615e42bb86770cf2281c3b18a150b26187c5048785141a1d9451a87990eba298c1168775005e21c44de886f13120cac08a80b70242019447f8647071a0d841c383e9036e15dc33b83bf03fe17842c980e302aa054c249830704fa100c02f82d880cb0efc2f086b105ba20ac12e805300ca046c1d581a7029a032424985210ae615b423885490aaa026435382b308e60ebc121411b8722203a05bc5790cee19e41df8593000a21bc44d898913b6132408d8281091a1c1407186d10a420cec45e870b02da073405b856d030e156208ac89b0bc207fc06683bf013615e42bb86770cf2281c3b18a150b2628243c28765146a1d74116800510de262426284f905021244246870513b6286c368827d06761ffc385816d0c5a02dc16e818f03120eaa017c02513da1ac44fb8089123e001444d829b0b4215d4017813f127603340be811500de18342368b6b150a0ee447f820317961d8c50a85910c3e2e9208ac0250112247c44d8005139e1ac44fb85a10aea00bc0be829b019a21c44d083f706660efc0b98a5b13b6080c08a88ff05ea18dc0d5875d1426038c0dbc7a7117906ae01286b113ee18dc044891f000a226c14d838f1446298c5b98107097a152435386450cd605fe233884882fb001414d80cd139e143c27c89a113b60ccc0b9c3bf14b6070410180e311fe22f40b3c6370f4d04fe012889b13da0d1c017409b8b1e285c503402f804a226c044891f000a0a6c4e788e103fe17242ba86b113ee0334503875d0ec61dd450a8acd0b1e0f141df89a10e32009445e86b113ee022448f800511360a6c4de8989087e0e141478647071a0c0c1b0835f02aa185c35e402986c6191a012c09b06a600a4044809b004a044c537811315060ba2012c08901360094014802f000a0a6c0898c130696) (ReplayFast.packedGroup 6 0x27b448f864706060da41fa89bd10de23fc10184a70eba288c3ba828b06be24ec13f827b0172080c2538763142a15d42e384b906c60f0c314847a80c3002c03089a6817329944f94061805e002c4d0802513b613544de886f1312191c1c681190a6a018421f8ab506ce0e0447f88bd03660d0449d83090222197c14582d705c61db43b8877902e20d7c1b08139026a09ec0a880b916f50466017800b13da268401289db139e1ac44fb843f070222f417d811101ab0d0449d402f801600bc4d340bd81f6127a017c00b138600bc4d0802511c2019c4f689db09aa14d4323838d00c210fc05e891f00aa07e45a182dd117a0ab447f40bd86ce019c55a838111fe22f40d9816c80c3002c397403b8dbe153a017c00b11c227b44d0886f131200944e786b1025e2ee44fb891f087e0d9c1bf8647038623fa005c025025600ec005802f09e201842ab8065824a0fda030c4f106920462017c00b005e01940c3402f80c200ec222802500ca02243238349029a1acc48b832f060600bc4e989df12662b1414588f70ed6080c5018bca805f1acc4e98933005e22d2032c061001600ec22280250a060d24032860b0d31019635889d9123a24e40888c13055e0324535402f822202f2005c03b00c200bc090868b001606ac5b1860b073d00be030803b088a0fd403286b1005e0c2c13a804104ce01c46088630817b06cc06b82be80cb26fc0058913182600944e289c900ca22c432383030d6200bc08f828b0ed6280c3bb84a706be07ac101827711e60bdc31b82a880cb035c08f811116ed01861a7803b80c200ec03280bd01aa235205ec00b017a0014461406580c200ec03280d589e229bc0a684f11375019601d806100ca03541ef81b7001600141f240d5829a13dc069c39f0d6205cc0054065804a00ec030806501a618bc33e83450642299c388800b0855034e012806100760534032c3df01a60e7a01dc065004a018401d81be817b002c34581ee807704ac27b80bd11860014005803b11a902f627b80db068a2354462868b0015019603080250256035403280bd027e13c4416835507ee302a09fc0bd00ca00940b286b3027d06de4898005035504fe4ef89c71772245a05ec06501aa018405e84f1105a04fa05ec0650d66271c005868b017906361b5816c817b0d14499406581aa196c0308025025613dc5b1882d0b8201940b9800b00760094222816500ce191c4e4891310b626944e581ff039e257c181857518620d8c3ae87630eea283450a835f06c2097c2c78617017a14740ee8a1c82e7001434386f282cb24344ca8005001501960308b630b82035427b882d004a019406d8345001605cc4ca89cb125e23cc033864705ba157a06ac14d00c2009409584f702ca035401dc3e717e614d43a3849b017e10e401d84310d4205dc07f8ab1070a00645fc809101621baa0b2c4f7068a04541cf80db87ce2fcc29a849b064629b206ac6b10dc62472030c02501aa191c06d88d70d12002c46a806102c606fa030c06101b7036c4df800b02ca06ac0c3c14d08261acc31887fa82cb05940c381758a0626ea06dc0db02ea19f41a2837f07021acc4e988b511ee24cc16e823c82eb053406dc0db02cb01b40b1c50314dd036e0c3834502ea2e84358818c81ab1114012864702ca26fc00580db119e24344cd899506d207fc35986b11332267c2818535016e267442b80d481b705944df800b02c6036c46a81bf0a0614d40ea87c881b7058c0b2806701b60224359891713be07fc0fc8b4305ba0bb20d5c05b1225036e03381630cb605944df800b01b6140c29a80b7035613540f081a703660ea4361857308ae06dc0fc8a6b116e03e41f1849a83f307fc2f08ad5039d06de48c86f3036e17841f588cb105507864df800b01b6140c29a80b70356135403381e106d20c0c53580c90d99078629a87dd03ab119c5d180be81b7019c48989c9138a26944bb895f060607fc2f081cf09aa1d743b287630eea05c4506835f04c6097c15a82e70752077406d86df0271073e0ff84a6836f187445141ab93aa24544eb81ff0bc20da406a4163829a01840b280670d82061c281853516a21354358891d13d621ac4dc872106d20c0c04184a70aee15e43ae87650ec61dd40b88a0d06be098c15a81630752043c09c41878d6200ba0b2c165030e233c4cb86b1133e06ac3598998835714d40d58ab514f906ae1a28175125608f4456418782ca061c0d581b7037f1acc46c41b780ce06dc0df86b313be22d41b6816d11ee028c55a41b78a860e0435086350d661fea0d5c14d030f05941a285030a6a05d4358818d016e2ad40c3849f0f920c8c0ea418780ce061c0d9836d035606dc056865f05ba23ea0dbc93502da239a0d5c9d502da23d20c6c8df13b224e445d806709aa04440d987030041061e45988a5015a22e20bfca23004105d62818a7082cb05d40b2817d8d66214400589c682eb27ec005899482cb156c358802f00ca002c46a89c900ce05cc479836b02da06cc458888d070205920b9c37f04a6201a0b6c2dd172220aa017c02f001627320b2cb330d4105363598a48827f0fdc2ab412182420014005811e82430d24481411f869224ba08dc6e90f520f82044c089133202242688996822f001402d41158d62002c3458938816f140c416409b89e20132044c4e709aa274a032c3450e22)))) (q (q (ReplayFast.packedGroup 6 0x163a019c2a105e60602014cadd004b2e342cc400f8d5a0006000805d134d000602e800f000214042f6400f8002017435889f711e201744e786b113ee0004012800f12760e3c345812f08da00a445e853d0f7e23fc01a891f00aa033412d8bcb13b6282427a8785006615ca01ac381087d00a602e86b113ee000449d868b025e11b41c7802513da06cc06c8029123e015418080cd179628b43ae82d30fde028447f86370cde19ac30685f30c8a238413789f2805300940d9805d0d6227dc000868b025e11b41c7843f06ce0dfc32388ff061200a403d898701960eac3c08a630d4e1914332860d0be6238432989f28053131427a83a10222276a007c05d139e1ac44fb8001004a010c222800f123e00141bb80cd08da01543dd8a090f0a00a445e853d0f7e15cc47f8033834e01841d54029804a01744e7800f123e00141bb86b113ee0334000846d00aa1eec50487850ec628543b2824502e21d743f780df088a010c19589ed137a06cc1d582d30052276c01a89f30aea00cc5a18133014223fc31b866f0b82183415d858f11c2122417383a502dd02862368061930e032a019c57505a60014029803311fe18dc337866b0b82183432285a904ae2382019c35d0196238430f860d0e4d00a601284cd0051003e021805d139e1ac44fb8001004a04ac03088bd070210fc0978687138627cc2f9841f07e6003c4a280eb0065018602e89a700ba273c012816100861ac44fb8001025611b403084cd01a50186012800100ba273c35889f70086111423680a102c227b4095806101a7276c01a852f0ae62ac404880b1130e1964335407b88da01ea065c2d305ba19bc30688e081431a1c4e1803513e501ee2a482b0808701744e789ed0d6227dc4de886f00020fec01284c50d66279423684f513b6270c23a844500c2247c02a80df019a1eec3ae876514121dd41168171146a1e146028ae7162e14841e48029117a1efc47f8043034e2cac2a484af0216191c181836306c2146c16c404386ca04d41d5810f00f500a623a80250f761d9451a8ae70792301406f8b1702e201744de886f0086149408582d9005101ee050835d05ae01aa030c05d0d6227dc21f836706fe0e0432388ff117a01841a088e080c3009406c81b308ea01744de886f131200041fd82dd07561e043c18785141e2d3403d8491162e147c0218b1f02b6042c36f83ad05b209e4311864d0e01015648f89ed00aa080c07988e080670ca401987f2806b0fcc20f85f3001e103c20b87f307a200d202ec00100c202e402e406181960004283806100b9032e0be80010662017600080cb00ba2b1c0a640cb80ba00040658b9f0299032e0be805d80020094095850d0096032c02e834501a5032e286853501771d1c24d83cd084902e6307845e80e3141c030c60f0d31017608a839e805f0d3c02540018016269c00580610016269c017805d0a6a13b44db805d005e0f9c064853509da126c0058001123e191c181838d06ce0094002812b17e61ac421889f7063215ac361875d0a9215540bb81d314c61a9c1c2864505f101761b380250016000448f8005134226f443789cf00b61ac427080df13ee01744708647071a0c0c586875d0eca1d8c5048775146a28543c2836106be01c447f8383117a06cc0a886cd0756018c15a80ca80e3191c2ad891f139e037c4d084e1137a2624147827f070a058405c89ed061609d41dc804115ce12540388477084e2c5205cc0df09c2080c1df866d092a19dc23b85910c522c5202ec00b0002247c01289cf01be26842708367000a00bc25289bd10de26240338bb90c8e0e341818b0d0d9a1d743b28763036606b40dd8a230eea05c450688bd06be0d8409b8383017623fc13f827904f604c402281ed15261bf4362898c8003002c4d3800b00c200bc00589a1004a0d9c5fd837f070223fc45e81b30d6227dc0008bd311c20b741d5878500f62d6c05c4001805e000427680da8003002c01289a117f6191c1bf88ff070222f40d989ed0232238435889f706ce26f443789890256273c27083bf01b2000416b82e300ba048429084950f5e1ee43ba832d143e0356187882e80bb1a2c06a400181b20efc27081b302320eac3c087830f0a1dd4507807b0922010c09d867b00ba0d84149835f02a2000413d82f0824327b44e782d30c8e0dfc47f838117f60d9c34e884908ce19bc33585c10bea19144f98659012202540e9856f0a921a9c1a08433061224ea08cc067031902e64e7853509da26da017c00b0d662794030800b0172247c0178025024223fc31e8383117a06cc06b86b113ee046429a884907ae119c2ce82a508850466323800b0172247c1818369134200944ed84d502321b3403388e0824302e4017800b004a04ac14783850a7a1ac44fb862f1092119c08f85170ad62e6c2b9411f87ae110c0bc84a28233002c05c891f0c8e00bc4d0802513b613544e786b108ea2c3406f89f70eca0c2c51a8a3c8173002c4d3800b00c2191c1c6802f0016268401289db09aa0d9c1bf838111fe22f40d986b113ee2f4c470806705ba0eac3c2807b16b604ec4e780c90a6a0ffa017c00b134e002c0178061887e1cba017c00b004a26844ed89ed00c2247c323838d005e270c35889f701720bdc31b8383117a035c42486c708ce1d74542866b0fde17042fa85ab0c8a0a4205cc9a113b6) (q (ReplayFast.packedGroup 6 0xc401e80c912d605d4017890712ea03dc492830102b6258407c882d12d215d40bc817b12b60efc2e380fc82f718245b54179920e080c0ff88eb1192059c1a9810081fb1d5418e40f98a1a13dc4ad81c112c503de4b5834b06922ebc44188c912b62ee40ad8960805f00f401f81750086259407e8961068a25ac1a8802f12b60144064806512c613dc5d6406586a2220c49284e1077e11d40888b6100ce016e1a788c8808700fc01e80c902ea016c1a880fd01ee220c4b088a90a520d1449280650086258a032c351110625ac5cf834f12b62aac464405b8ab6241c002829b120e00f401f81750ab6016c454890712ea03244418101036a05cc492806514a2284a02dc0f900b50196492896b1106156c06488a902022e5c032896282eb25ac4b382830bfa167a032cb9f09e2155c032835482e725ac1a48ac71192256c0ff806709ce0d920b7c55b02db120408bc11712dd05361a8814c80972324441804b105a256c0b2c0ad12d105762a584b2828f0c0c101836f062d016e002805b005504b646688630c76128c001859c82431e6c2c0896b050617f45b3841312d101f60ae895b00fa051c4b5407d8e8a139452a80bf0c7a04844b0812d1152035c03e412d8a862b2a090c63d127e037c5938a2f06ce238a036c8c90902037c002884d12ba25bc02d8b630d321c8c4b18c2f12b601b432b806712d625a422d8a550e8a02fc31e87a7145d02fe4758b2515a5024e06c8b96810f000400389d080af037c06b89610a8622a2027c50b09e2220c0568962800707ac01e812100ae000c027809312ce08945fc829f054e25bc464890712da03241b3831f1406207400285df0d2a13144278b010d52021c4b58535010623342ba86c308ce25a41db86550cd5024e064805706ce048448381eb00062324027896d063e280c40e800512de1aa44b580930ba6179c4b4895b07a6254a049c96d0d2a2c1426289bb12c9013e4b78165017e259c00188c900ae0d9c0908907019207ac027888302ba0c7c4ad87650ec605c4506812d115201f603e817512c9013e0018121120e0014049804e82cb25ac05f8967028f104c0a3415d8a0e1ad20a3c631119902fe0018121007a160402b822517f2241c00280870536024e2818143017e2332043c38301fd000e138809312da000c049896d0242241c043820d0412079402b8367007a03240f5817d12ca00640a380f10709051e483896706ce0014064888301fe05dc0bd831f14062074074895b028e135c4b1816d07722a840ae41478d2a175c35f896a81d313a43f4409d8d2a17744ad4093812625244b240938242241c1a489250602001402b808704120d4c44180c906ce07ac18f8763142a1d940b8875d144623ac106896703ae0944426895d028e2ffc4b4814501260fcc4b18111183a134409b813506720b0403d809f17be0902049c0870032048401e890700ae0d4c07f80c906ce07ac18f8763142a08344b3895b0bb20602043c08712da00f43ef805706ce048448381eb04e2032418f876502e203b445480e911061a6427885030692024a043c057024200f43ef80ed070a048448380c900ae0d9c0f5831f140620743b18a1501d2220c0608005042e259c49f8303027e256c04389670a6a140424d83b902ba17ec4bc896309ae1a542eb8a9f12d5015e090809d00ae00f40b9822504522fe4483800502ca0a6c0b780fe82e725bc0b9896d00ae059455e417386a6015c0a3c96f11060484483896b03d6182c0648349124a2a943ae8a23028e263c4b1414782221592049c965124a2e5c4b14057813a048401e8057028e08aa02bc1eb0242241c4b380570126256c064820911d62f444b68349124a2a943b18a1517fe05e20a3c05712ce024c4ad8121120e07ac0b98bd112da141c0a38179820a25a20a3c5750b86218c041405792ce024c4ad8121120e00f406481eb119208941148bf902f20c7c3ae87630fde28340b78bd101fe25b41a58147124a17dc180896900ae09bc32e8a9a82f304840b78959120d024e0498178825b00f40f580f101da220c3ef897f04222c92049c09d024200f409682250452218c04986a0828f03fc0a38698825b259c2ec8121120e0fec06481eb06a609c41a48925154a1d8c50a8181025a22a20c0c121120e00f40f580ed0fbe0824475862717fe164c4b483b9028a0fd42788ac0825b241c0648925154a1d940b88925110625244b28b97025a258a0bec7ed14aa1ff418e417997a225b20b9c121120e00f410487df01da256204ec8cd0a7e02720b7c0930a861a82090c863007a0c9c07787df0426083c0b7865b0d4200ac32186af0d5210e44b2812112d905be431815e82db13b424d41658a6a057e59886a082b7140c29a849a82a303b43ef414d85360014483413f8bba13a40dc413392ce23ac0fd88c8826306140ca815e825f07fc131412d89e202e4092869907ee181404d41218a06126a02ac055142504661038bd8806b149c291848b0069045634a8a29051500ce14f80328087010c5cb40f38986102c1fb40eb840606e206dc2030529034e1808303124503362bd85a90c321bd2065c75d0eca08b43cc8a35034e11d434683eb03ce12c42038549025a115c5ab85210add001e007800681432f8c0dc40618326018203dc18b185901860c5818f151d01560888c2680871d845ab403585b2) (ReplayFast.packedGroup 6 0x19c2f0825f045e015c34b84f100620fd42dd896880af25ac563895b005223244ee893f060625d418b8763142a1784008882d12d215d4539404f92ea0c4c01488c912d624941aa804f02261a62027c5c10bfa17c4304896712d2256c0ff8a370aea1d743b187ef141a28545d9402992d61a4c1a7874f0c160d2448388830d32249402b895b009e2ebc283896312ca00a44b040578d261d3c4418349124a016c4b1811112d60d3c483897512de01d44b3807d01ae015c45487bf127e23ac0a38817004101f65ed82ae80eb016c4b186930e9e220c1a7890712ea25bc4b5860b0d320d24492807d12c2140c4b2854b02221314002841300ea25a203ec96311062f6c12d405b92d6182c34c834f00b6241a03ac3eb09661f0c3b9856480ab12d41fa404f973e25aa024c5df0d2900d64b589250c121a6427d85070a1a258c4b0896500921f0c272809300520184483402992ea2e12012c55b004a05b41a28906804b0094014804b02de241a014c025124a00444b5884d12ba17f42f8896712d22ee45558907115200a40f5809a8053019c26e8a91006a1cf2012c02f12d6256c3048025141e1a6427d896309ba25744ab8925015e05bc0888049120e1f0c01484e50ee603740678bc3127e0c241cb844e806b17845a2808b141e00d2025c35111060d140254035891e28cc06780348097249434c812b004a283c018896904a213141aa896f00ce25ac4ae8957127e01842948613036a2aac02a870d0e26259c5118a3b10aa23ac16f8075014d00962ad82510d321ef4387802f004a0124483896309f6256c3098060805f12042ad802e8093012449240318062241c1a2892500960c2449f404b8d3200c44838345124a0d44441804b12b602b44b184f712ca013c03e892506a2220c4ad896100ce175411c801112ba255c3b5870f0e7a2ab4309803b04be0ae445481eb03da23ac04dc37d065101f634c8031120e0d1449283511106012c4ad80ad12c613dc4b2804f12c213144b58a0f00c214a406c8aab092a259c1dc867d064205d2030c8a9163624f202ac0dd0dfd012e2d0896b119a2cc42328ba4807717542a3403192d600c40ff804b12cd00c634c805512b625d4030803b0a22140c441896101be00c201dc6990626044c4b2805512b61a644ba8061094a1314426895d12ae220c28a807d12ce02242ba806707d61754002875d0eca1d8c11687ef0f32285451f85a70152101c25c83c3046608dc30a8459007502263fe831680fb01544ad869900c21314031c06700fa0482030c96300b713dc278811680ab1a64283850d022d012e0f581f7147223aa01fc17f127d00464b5801112b6182434c801112b6141c286803f0022256c27d89630a26220c1a289250a0e25842868965019200a43d7822d009319442a5896e805311d45448b570a422c6c0af401192d600a44b385fd00221a64001849902e900464b580110052259c08b8907064619f2017c345007d00a60178029068a004401fc117120d00be014801112ca0fec064896b06960d2444188c909ce019c01784f1105a0d141fb8907098225d40ff810714a60c7a017c0290696220c1a488c900ce1784008896509ce0cac01780c9109a25744ab8963007e241c4ba81ff02e60c7c0d781b5037a1d943b188a902e2283450a80ed026e04bc12f87df056e075c37086df0e6601241e1403f868a00a60648029120e00fc4b1806512c2016c1a88883124a25ac0568969105a125c191815e807f00a4483835111061604008896507f625ac1a788c9008625845558b1b007d010e04d84f1105a0fda01fc029120e0d3c4648351110600444b280c9007e2b6c290815e807f0efc03385e109ce1ee43da84e50f2e12142b1840880530fec014896907ee0014492801112ca0fec064896f029a045c2ab888312ea258c0448a1307d604443ae822d02b900a60648011004a0014492896507f600bc4b5829b1106045c4ba882d142613c43b2896307ea05c45cb814502a222a2012c313029a0d52008c0c912d600444b3802506a20d4c288890711920d2c4928029105a25a2014c5830ec6285450685e103fe15d458e8a9107fa163a012c96b00520144012896309ee0d145d64025804a2584008896701920d140324029920e25d40128961110600444b3890717722324064802912c60704019c349124900a64b5860b16c50096441801112ce156c01780c912d621344ae8503016e01444b485750b8e00941a28349120e23240ff89750052258c2608083024614dc07f402987d6135403381ff000a171c2ba8365063e1d743b287630fde05c43cc8a0d0b4e04dc2028407021e0ef405282c302350096008896b0a0601441fd89250136258c025860b129100464b5801102c62582008c96b07be258c2ad80c9109a25742408475099200441a783530692241c10d8883020224940888161060225d45e28a1300aa096c031875d00c2288c59a81c4802312044b583df12c601441fd88c9004a0d441a28883124a00440b24025919225ac1ef8963090201441fd8025124a00444b480ad110614445374025920e2324240896b0bfa0fec017884f0696040c0808019018600fc021883b044618cc01480250a7600ca021c96b0696220c46483df12c603244b48975006100fe48381f702ce23aa018c5d500ce132418f80cb15d500be0218965007e))) (q (q (ReplayFast.packedGroup 6 0x47e1a58924803300f400c4045836e038c2708067083606c41408044823700ac01e8001023503fe015803d000203fc08dc96d119a18143cf40ff807a00ac00080ff120e00f4323802b000225b446688c9124a00441a8863b110616742cc8117079e10dc2e082390402256c3b78067141a1a84130837f164903fe015803d000203fc1a2896c81ff00ac01e80ef8002241a062c775144600841cc826b020e0d841af822f029e09dc0f480c702d901fe4a380e3114d00f6001803d005619fc0778b87119a23244838961127e18ec22083030b3a0f3c21b895b09be27f44138a55159223ac06283190192038c45483830d9601fc0c18179030903be13a80ef005500f6015803d04ea03be00781a4807b06dc01e801f0c76167419486cf0b3217041e783b9084e00ac33f869300061ab458286a911922c6c4b0895b109a24fc475896b09be048c4fe881b104e20945308a2309ca1e6410089250686220c03380d9027610240d881a9023609e416a82370736193c162403d803e18ec2ce843706461a8200fc1250055000e001802b00321ab409640198056002e000896c8007000c1fd802b0d26002c096400380060f5c00c85970b3608a431d862f007a084c00d877f003e02ea00cc231003200ac007895a80330f5c2ce803d01de0064109801d0a7e26dc2518509081a03fc08f86a0807b00f4009853f094503be05d85ff07ae1674001801f0a7e05b44db84a3081a03bc2218223054a1a8200fc02b0d5e007a118c02b0c76006c00e80130efe180c05d86ab15f1000e1eb802b0462165c2cd869b0946003c001423187ae00ac138859d0c76049600d801d00260492115cbe70175057617081f711d20572025c04b0d56028a114c5970b3618ec31e8225803a24b20b1c1630411086e08081ef081d07660ee81d9041102ce10780b30411033620b84150862004a004c0090199047e2a0811e80b7112402d40db8c4e036a027c4fd009d06362b7818c841f15b40c642098ad60632103c573031907460e8818c838f071c0c641c9839206320fec569031907ee276818c83f313e40c641ef89ea06320f6c50f0319079e234818c83cb11b40c641e18aaa06320eec46703190766299818c83af14e40c641d588c606320e7c537031907360e6818c838b14f40c641c38a0a06320e0c511031906fe27b818c837b140c0c641bb8a02063205dc18d0a0202ea0dbc95d001e27020dac101013d06ce286818c835f28dc568826e835b000401541ab92da068e3578010825b0f5c0964045827604dc0c48044832713545da418d831a259400089e6831f1fac14a418d95762592027c101009d048e3178122814302842c984c50ea102ee05180ba821309ac010824102122c4a0c5c30306e20c5a0c3c0d70f6506064138a55103a09a41ab4179858e05e20bfc37b176d055e1f4815682fb0f3c5ce417b8d2625ac00089f880d703d4035405f942e164a006c00d00bd05e6006880482eb003417a4173801a0ed20b7c00d151505b6006842282cf00342d94165801a11720b1c00d049902660068098812f07ec04b415f89c61a520aec37b095501b61b7806c824b003c3ef407b8b4201ea079c5a101e50196092806482b709240324151849e01920a6ca6500c905164d78064827f195c03241358b422e92091c6e700c9041608280648243254c032411d95e6019208bca6700c9043e433806482172a0c0324103848e0192080c3f300c903e632a806481ef16c403240ed8b5e0192067c5eb00c9032e2fa8064818717bc03240c18bf2019205bc5fb00c902be2d08610815b17dc03240a98be60192053c5bf00c902962dc8064813f16ec032408d8b42196200bc5a107ed00562f48064801b023400b800d002a1f7c00088748137290450b8bfe811b005c00680150119024e1b88454811b1f7c35687ca80cb01944b4408989be27f203ec1a30ab101ee168865880eb1abc015406d8606080c09f406b89e6127a032c00f13e9018e007802a80c312bc256810b05dd016e1f882390089015e2ee85d9006300444b640278222037c18080050f5e1ee4511822d14aa139460e83390e820c6c09b813500f60b045b48027013e01ac04683eb0e6e00c2028c00506062632027c11d0981012e19e898a808704f40608b6c806b034c18b403184aa0762017c367011100a64dd8965004b306c008c96b00522324017890706a20d144418925006a256c033804f00222584021896309aa02b44b78969016e259449f811100421dc40b88061036a04e2008c04f12ce00bc4838351110600a44648345006a256c033892512d600444b28025009604cc2f8805b12d100460278967005e241c1a2802911920d44441803512b613840338925002225ac028805712d20b240188239015a1a5c4b1805b03d604cc04d893f11520c2406c8a1112a1016e2ba83bf0bc2264c5484057805e241c4b5834506a2220c01a895b009e259c2f88b6312c6019406c8060809f00bc4838345005223241a88883006a256c4b585fd006225a420989610fa6012c4b2402f805223244b5802f12ce17f434c84c5009e2584563850b09e2256c441806312c5013e0178967005225ac2fe804f069601b4441402f805223244b5804f0696220c02b8961177200bc4ad8baf12c9015e01488c913ba24fc1818975062e1d8c506804f0696220c4b58ac712b6) (ReplayFast.packedGroup 6 0xdbc041405f92c2150c00c806d00be02f4483406d92c2150c00c891f134203ec48884a280bf141c4ad401980322582020c0f10a86044c0e681c3014a067c03b824a8033150c08d80190082017c44180f10111017e08d801900820e04483893f06060d9c02f8011037a00a44b3809b028e01943b188c9141a02fa02fc381120e017c49f40418702241c49f83670082220c012805f92da01b400a896680830c0c3eb896300820044285824b00520ee44b380570406189c02f81468083133c4b6801512ce015c07540198142046c00c8907008203c4441800312ce00944b6806d127d01062a180410d7504c61018592808329b446640198a8603ec25180fb027e29140208543119a000c00c843b044e04c209fc0fb0a860fec5228219027d02862a183fb119a000c49f896700ae028448380fb027f04fc35040a192ce046c1b781470ec628544b3811b04061a8430f8635014204dc0de896c828b07ec24f413f894610f42d18328826f1a844a7849a825b0c3435c412389d2061a08dc11b170e23aa061c0b701850486013866c823b06cc0a8411b920200044754113839a070c0e7820e821b07ec260410b8e8e234c24f40d78eca1d8c51a8a1517d9034600788be819f000c4b3409983a2072404c40c582ee074a061c103036902d62ac818c815706ec0f2820680fb077403e818c814b070c0518a4a8113070c24f408583ca07340f6820680bb18340f2841880b718a4311805a805b137c2ee83bf0b122f342c98b4b0cee15e401680d1091a1b64292852d0235016e0f981a880b3080c5f740218d260082022c15302aa06a201cc961001e274201ac0f9074500864b0800113a100760eb81248037035c0ae4019810a20540c1401386b22324349805c801b06f434c40038056000c00c81eb00260054349805d00b2003410b82190c0a241c092896112ae23ac2cb8303084e0dbc1dc843706920d4c34c86a1062e249444184c5070a1d743b2839903ea037c0b08775146a04341af836115ce125413f84770d8a06c438f8178801b0054349802b00ba232400c801b0426003410e80150d2600ac02e801303d60084008835112b6196c59285e51106019c270801d019e04fc2cb83e907721014146879a803b0054349802b00ba006400d8213001a256c00885e5043a2c9402c81eb003a0d144924021802a1a4c015805d0006258200dc0150d2600ac02e800312c2005402c869300560174009801903d600d4108800d00220494464890712b6196c181801b0b2e1a641dc843702260d543508883005e0cac1b3814f018a2dc43b282db0e1e28d4022401b8032087c00a86930056017410887df016a0044006895b0bca01641818125002607ac067859500361a841b382a50706110c454845701c604b451788830eca1d8c03384e1018a2bac0b88799141a04dc12f82b705d606240c9805b080d006e092869300ba00e4008400d802a004c00c86030042165c00d800c80731abc0eb4035802a1a4c015805d120e0054349802b00ba232400a8693005601744758019002a0164112802106de0054349802b00ba0164181801903d60044592895b018a220c089810b0696047c091803480430054009817c802b0064001802b024a008400a8213041a0844007893f12da25844758907119219fc5648a03103a1aa44b5873f0112256a010c02b024a004c00c81eb000600e410f83db0442165c2e0800f127e25b44b088eb120e0dbc18181b909be136c4ad81d703aa110a00ac063002600ac09280ab023a256c4b6816d018623242f3800312c2137c33f893f00321a544138a55028a069400c81571106000c4b080130056049408e895b0bce19fc26f8695104a1e6440d8a63144624fc0f5801502420ee42188021045e2f94169866e8043256c4ab80b5013e02941f48645080a0d0c4928399004209ac0a481910d4d055e0018961002600ac092811d12b6179c33f84df0d2a20943cc88270e8a00640f580670d52097c4b5822f002a04840ab809e828b07ac0c589068187000c4b0896d002600ac092811d12b6137c49f801903d6085c10c80c311d6241c2cb836f060610dc21881b90bc625ac3378791160a05d41328385028a071c07f40ab80c625b40018961005624fc0928013003207ac05589070316280c40e86a915ca25ac39f895a83170c0c0c5831711520d9c60340ab803208744b6802b024a004c58286a903ae25ac35081dd070204d42ca8443010202ac0dbc091011a19aa013c1b7004d079e0db8620836306dc58a4009836e00220d4c1b7141505260db8148830b06dc1ba4179836e295a09dc1b70841046e0db86e4822f023c0f3818d040e07e42ac40ff83c20632064c1dd040d01fe18b831f007b0c0c03f401d86120e6411c885880271604476802b0c76006c009801d0d621f7a00cc02b007a000400c863b1199031606f88e9063900660018019018a16742cc86a10c0610dc5ae40c5805600f4000800312c2006434e85990c0600f4015800112b6046c01e802b0002232407f80190d3a16642fe859d0772045c34f8367007a191c181802b000204ec0a788cd115204b41ed811f0706032447580c50eba1d7a0a7c36712d6220c4548b7107061cf405f413b82761a5c071836706060c643b2817101c623344418431172616940d382068277038c1b3812d823e284c091c8170401)) (q (ReplayFast.packedGroup 6 0x240b2800b0cb6003c4838015098a138c26f80c90412044c4ad819b008e02a40b0401580b600ac0078907003a1a841b3812503ba0594005806f0012196c00a88c9019605f433780590406011c169817500ae044c4ad80df005e1d943b18a35047e005c20d8963020207bc0f084ba802f0ee42c380730885005602d802b001e241c00e86a106ce01bc0b2800b0cb6177c02481ff00be06040dc8085007900260b28015002e02ec0168007002e07940158165001619fc32d806f0072003c4ab884d1662007409a86a10c1a24fc58d8023026600240898343124a051c07383090c8a1ec451540098b8a138c0af8053103620743118a0f00ba0022016c01703ca00ac092801d0c6a1a8409a83670b82183405d802c80bf00ac037800f00b2241a016c02b00de15d40b2800b0cb600e4007893f120e2324181805903fe0214036807f0eba1d8c50a805e802f00ac0b2800b003a00b400b801982361ab400c4017802e00ac092801d0c6a1a840b2802d007201ac03c81dd026a02bc376815d0cd60234048809500d101e60fd8145098203240bb813d021501ae01581250c6a0594016803903ba04d4057801d0d420e04139866b011a024404a806900d607ec04e4069825e070c0e980b4805b059401581250c6a077409a80af04a20074350800b00f2005c240800f00de256c0348907070200b4252834d02ca145c04e402d8c6a00ac00e86a1127e2c6c1c08007109a255c0b2800b03ba19fc4b1808b013a026c0c681e1096e05d4335808d00f60b3c19f8925061200b204dc02b003a1a841c0813503fa03cc0cb809a813b077431a802b003a0324104819b013705d40db81d28117258c0fc80c902821302034c02b02ca002c26f83bf0cfe196c02c80850096038c03486a10a4205aa034c36700d224fc0a98149022502160e2811a80b300ac33f804704060164089406f801e259a02dc165002900260af881d0116283c2ba833701ba002418880d0805b15d4572821510362074102898d025a283c045847700b600b2034c0e314262814572405f80a2120c2c7405d81b2147a02cc4e302be037c0c0404581c2011440d40538d022f3a027c2dd030e25aa009c345002600aa011c023035a2322023c2030056003c010896b00b2038c1bd8069008e131426d84cb03ca258c02988c902921834037804f060210642e28575077203f2029c00f008e132c4b180e300d2136c0f284c50406177c0bf875d0ec6283450a805f0c3e014c54a8575090601445ee405381520404337841705a6014a023c0e3008e0124502817e808f003c0718069000a2324037817f0eca280c51a881d0d2a1714582804f03da0174023896280d3080c4ad85dd0e2d0166015800f12d6012c02c84db09be01a44ad40598056003c00280591406207404e802b001e012c4b586ab00d307140424049800a012202cc02b0d560162027c4fd00de183408080cd009d0166025800f12d6001409581c5010a256c2ee8695077e17744268957040620744128a0f01161e642508bbf02622b642c7861f01ca19e42bc86a10d920d9c3788059148601a449288c907d20532010c02b0d2600040b2896b0056008405b809b0d5e1a4c00081c102a20d4434c811f00ca02842e0868b060223244ab895b03fe0efc06d8647073203bc1b38171062e012c3ae876301c6288c3ba8a1501fa0e2c05e8361052a2bf42bc828502aa189409d874c81df20340eb88cc81b7036c323409b81360d44050409b8d26191c03a80b70056026c0e2804b06e21924349800101dd026e01580b70d26191c04d8649000220341b380ef86960d4c49281af1191026e181809a816f1a4c00180ee8043008428580b70187028c00f849f053210c40a140b780561a4c00081aa80b3177402c404f816e01bc061804f02dd034631481a88097034445440098aea2074045819d141e206c3f78823169a121c590830f046607c423b8ad9085a078c004862d02762002003c16501f600ac0258039000e25b4355801c8097049c01580fb00960596349865b02c904be097849a82cb06b4008412f8e8e0f8c0ee81d91736081a029c053025d05860b281610cdd050e0a182068243135423a8120822b1a1408a408783121a4c0c58086831300940c440dd8792037456c418b8316049c406886303171a4c0d641898d2606b44b78127003a203209bc28f026d00661478018817f0a3c05f4133851e04ca08dc7bf0235061e1478b2482cb059408d4183851e27fa0beca85023505ee151811a82f30bcc08d41718706046a040c28f010105b614782fc82c318dc08d415d85ee046a022c7750089055e1848395066a0af41af4153800a11f4502815e829f25ac0bd8b8713ed052649283471191051e0a381490d5a24fa0a4c955028f0c240738aad0ede1e94137814681cf0e24073414780561ab4067413f81320322093c37f0235036e06d8a17028d026e1b7809a8227227400788828157131410380ab03ba2a0207dcab5023503c631a812481df27bc000896681d70c0c1b88b1081ab0d4444140bd86120e641af40a58afa08cc5f540a18d2603bc4904089886a049a036c5d30371017e0f2859308fe0ee4054821a808b0dcc5f880d50089006600c895b00be08ac4b0405f92da017c4b0801900d901de0a3893e80db046c00189670406256c28380110a86041449f85750b86) (ReplayFast.packedGroup 6 0xa00ac354802b0002000a002c14f000e2f9c01580010061000e4b6802b00221abc00280390012241c00181bd0052259c00988c90042220c2ba80110b86028c015864902ca1a6403883490396256c492804d0602258c5be87f50fee152452a82090166003c0444003800a00e400180250019000e00489070056001401c8011018202b4464895b0042220c001816500361abc0058683037a005a001c005007200844418009120e000c4b380c1119207fc056895b0b82004401281bd014603bc00a849b0ec60ee45068a1512fe19845ea40098006259c04383510056001401c801102ca00644ad8105068a249400e896301720024099804f04761bdc54d401d800a00e41a28925020a15d406a8111000a00e41a28925020a0d440158011127e0c245cc80088033259c043802b000a00e400881650032258c27886af0146005c1918bc6803303541a788c900ce021c0b2804f00560d1441589250e76044401f400f86ce2fdc0074013804a001401c81ff0aea00442e18165037a028c0098bff002e1fb452a80148027001401c80a3037a03bc1b38082801f01dc011400b83ee003c14b8014800b033c00280211105001600988c9004e241c0ff80110bb6255c42680df1772256c0028625003e24fc181831b0eba007408e8575033a00ac3f780510016006200ec0131192009c48381ff01be0014008893f06060c6c3b28a350eba08b400f86271772176c4ab884d09ba2bec57780dd03ce16143c3801d005a0c14324802a805b037c0758b57004600ba00ec95b021e0fbc4b1826d005500160138907002623245dc895b01be07fc00885db000a255c00f8acd0b16164c590811d021e19e433b83c909ba258c18d875d0eca08b451a801d0aba2d5a00fc0df03b61fb2009c011004e241c00189670026256c1df805700661a4c3a7888301be138401a884d0242258c1808957003e06fc01680ef00ca24fc1b380230aea05a414080fd0eba1d9408c8a3500ba079a016c01312b6009c48380330006259c349874f110600441df805701be138401a801f01ae05a41b380ee803f009c483801312b6000c4b380330d261d3c44180df005a20342908adb0f72295449f88cd0126007a01ac6270406035c552402d86ce008c0b48a4d02b1004e016860f0006259c0138907109a0d4c1a4845f110624944b180df05fe2a945c2801304060d9c5ab802f8a422032016c60f03661a62013c34f010e23240018133004e004406a808702ca013c4b38627031e256c03a811c804f00ac0d180270366021c008834f0d6a0d1446489670c722492013c02b069e23241a2895b01aa021c0b2804f124a08e401d873b1446080449f402382e2012a00fc545009500765618060803319dc0c24017800604da00ac063005d004e2668026801f018c05f400b8d0e0292004c34f0025001e015816500160024078800f0902028c05d801f0d42077400a80170162001c00e8113007a008c00c80b1034e1a841b381650016012c0e98095032a00b425180c707b205cc01a80fb02ba1ab4483895b1192034c09140358dda060c0b6820b020607a2016c499088605ec01b80808047082424f819b0189007600b8015005603c400780a30d4202ec02d81c30082026424f817901ea1bb2003c015002e00ac078800f01461a84004801d000e052c061400782ca001c1ad401d82ce05d40cb815a800f02c4003838102da02540e94017802a00ac078800f0146007c0ee80bb00b600240b28207031a070c0fd80550ab2044c04a808f002e05340b680fb06b5005e01581650016007400b80a6803b00ac0b2800b0cc6027c00bc22f0d5a259c4ad893f12c6249402b80e708d5005601580f1001e028c00f81dd00120594337866b019603e400a835b001200ac078800f003e077433780cb02ca002c051866b01f2005408980ed01ee170435080bb004600740d3802d006a00f408684d3002d00f60cb8043028a04a201ac67f067e041c191814509a61ab44ad806713fa077c09c402d833200d200ec02b01e2003c0518009003e07743378165001619ac07c8015022603dc2e0805b040e063405581fb00fa15640d0833f002f1ab449f8963124a039c1848114802b070c09f400f80560594005805b00de002433f8125003a077400a8039001e24fc00b8113005a19bc33580cb0152191407c88c912b6026426f818d0a920d0c49280e713fa21cc353402d8056016c0378125003a005401c800f002e044c3508381009624fc00381dd084e00240b2834d119204cc01680f90cca02a4015800b0bbe21344ab867f12b60efc26f8343124a025c073830913fa2aa43118044805b026408b816c802f1a841c0804b127e001c1b381dd00b6002401581650016138c06c801712b6015c1df8047019619bc01e817501fe00b2023c133155100f61df80570096036401581650016138c095884d12ae001c004867f0162074c04a816d0682094449280e91552206c10281f314461dd40ab8108802f1a841c0804b01b224fc00381dd001202a4332866f01f2005c0f7802d02da023c05880b4805b258c01581650016138c0ee802d031a15241a0892501ce0c245bf402d805619fc0d38341124a0444073830914f5005e0ee81630191005601c802b024a077400e805b00de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2221618 : (runProg 6 (evenMask 217) (s2221618,get4 s2221618 0) p2221618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h58 h64 h92 h96 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2221618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,Z880,Z1839,Z2686⟩,⟨⟨(R Z294 u69 69),(R Z3944 u93 93),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1041,Z2117,(R u57 Z3001 57)⟩,⟨⟨Z489,(R Z4016 u127 127),Z489,Z489⟩,(R u57 Z1239 57),Z2260,Z3395⟩,⟨⟨Z702,Z4092,Z702,Z702⟩,(R u126 Z1545 126),Z2541,Z3614⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,Z910,(R u37 (R Z1888 u5 5) 37),Z2754⟩,⟨⟨(R u7 Z340 7),Z3961,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1114,(R (R Z2167 u105 105) u122 122),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z529,(R Z4033 u127 127),Z529,Z529⟩,(R u92 Z1325 92),Z2329,Z3452⟩,⟨⟨(R u71 Z749 71),Z4111,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1572,Z2594,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,Z940,(R u101 Z1941 101),(R u126 Z2799 126)⟩,⟨⟨(R u65 Z415 65),Z3980,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),(R u64 (R Z3288 u62 62) 64)⟩,⟨⟨(R u92 Z578 92),(R Z4052 u93 93),(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 Z1422 92),Z2373,Z3512⟩,⟨⟨Z779,(R Z4130 u127 127),Z779,Z779⟩,Z1727,Z2647,Z3722⟩⟩,⟨⟨⟨Z158,Z3925,Z158,Z158⟩,(R Z995 u28 28),Z2035,(R u64 Z2874 64)⟩,⟨⟨Z458,Z3996,Z458,Z458⟩,Z1195,Z2238,Z3332⟩,⟨⟨Z652,(R Z4070 u96 96),Z652,Z652⟩,(R Z1470 u61 61),(R u64 Z2451 64),Z3566⟩,⟨⟨(R u1 Z830 1),Z4148,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1760,Z2663,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,Z891,Z1844,Z2690⟩,⟨⟨(R u7 Z305 7),Z3948,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1050,Z2128,(R u57 Z3011 57)⟩,⟨⟨Z496,Z4020,Z496,Z496⟩,(R u57 Z1248 57),Z2264,Z3425⟩,⟨⟨(R u7 Z710 7),Z4097,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1554,(R Z2562 u58 58),Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z914,(R u37 Z1908 37),Z2772⟩,⟨⟨(R u71 Z362 71),(R Z3965 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1124,Z2177,(R u64 Z3269 64)⟩,⟨⟨Z544,Z4037,Z544,Z544⟩,(R (R Z1339 u89 89) u122 122),Z2342,Z3469⟩,⟨⟨Z759,Z4116,Z759,Z759⟩,(R u64 Z1626 64),Z2616,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z952,(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨Z440,(R Z3984 u96 96),Z440,Z440⟩,(R u71 Z1163 71),Z2225,Z3319⟩,⟨⟨(R u92 Z589 92),(R Z4057 u93 93),(R u92 Z589 92),(R u92 Z589 92)⟩,(R u92 Z1429 92),Z2382,Z3521⟩,⟨⟨Z791,Z4134,Z791,Z791⟩,Z1732,Z2651,Z3733⟩⟩,⟨⟨⟨Z162,Z3929,Z162,Z162⟩,(R u92 Z1001 92),Z2052,Z2908⟩,⟨⟨Z470,(R Z4001 u93 93),Z470,Z470⟩,Z1200,Z2243,Z3338⟩,⟨⟨Z659,(R Z4074 u96 96),Z659,Z659⟩,Z1501,Z2468,Z3572⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4153,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1765,Z2674,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,Z1866,Z2697⟩,⟨⟨(R u71 Z321 71),Z3952,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,(R Z2141 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z503,Z4024,Z503,Z503⟩,(R u57 Z1254 57),Z2268,Z3434⟩,⟨⟨(R u7 Z723 7),Z4103,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1562,(R Z2566 u58 58),Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,(R u101 Z1932 101),Z2791⟩,⟨⟨(R u71 Z368 71),Z3971,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1128,Z2194,(R u64 Z3273 64)⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,Z1361,(R Z2353 u62 62),Z3500⟩,⟨⟨Z769,Z4120,Z769,Z769⟩,(R u37 (R u1 Z1677 1) 37),Z2627,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3914,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z970,(R u101 (R u71 Z1997 71) 101),Z2829⟩,⟨⟨Z447,Z3988,Z447,Z447⟩,(R u71 Z1175 71),Z2230,Z3323⟩,⟨⟨Z602,(R Z4061 u93 93),Z602,Z602⟩,(R u92 Z1436 92),Z2401,Z3528⟩,⟨⟨Z802,(R Z4139 u127 127),Z802,Z802⟩,Z1751,Z2655,Z3749⟩⟩,⟨⟨⟨Z188,Z3934,Z188,Z188⟩,(R u92 Z1011 92),Z2057,(R u57 Z2920 57)⟩,⟨⟨Z479,Z4007,Z479,Z479⟩,Z1209,Z2252,Z3352⟩,⟨⟨Z676,Z4079,Z676,Z676⟩,Z1506,(R Z2486 u128 128),Z3578⟩,⟨⟨Z868,Z4158,Z868,Z868⟩,Z1791,Z2678,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,Z1870,(R u37 Z2716 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3956,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1097,Z2158,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z515,Z4028,Z515,Z515⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3443⟩,⟨⟨(R u71 Z739 71),Z4107,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1566,(R (R Z2589 u113 113) u122 122),Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R u101 Z1937 101),Z2795⟩,⟨⟨(R u1 Z392 1),Z3975,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),Z2214,(R u64 Z3283 64)⟩,⟨⟨(R Z571 u28 28),Z4046,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1365 u28 28),(R u126 Z2369 126),Z3506⟩,⟨⟨Z774,Z4124,Z774,Z774⟩,Z1712,(R (R Z2642 u113 113) u123 123),Z3715⟩⟩,⟨⟨⟨Z154,Z3920,Z154,Z154⟩,Z977,Z2022,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z453,Z3992,Z453,Z453⟩,Z1187,Z2234,Z3327⟩,⟨⟨(R Z620 u5 5),(R Z4066 u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R u92 Z1445 92) u96 96),(R (R Z2434 u109 109) u127 127),Z3539⟩,⟨⟨(R u1 Z814 1),Z4143,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1756,Z2659,Z3757⟩⟩,⟨⟨⟨Z267,Z3940,Z267,Z267⟩,Z1025,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z484,Z4011,Z484,Z484⟩,Z1224,Z2256,Z3385⟩,⟨⟨Z695,Z4086,Z695,Z695⟩,Z1514,(R u57 Z2497 57),Z3593⟩,⟨⟨Z876,(R Z4164 u127 127),Z876,Z876⟩,Z1817,Z2682,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,Z882,Z1841,Z2687⟩,⟨⟨(R Z295 u69 69),(R Z3945 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1044 u5 5),Z2119,(R u57 Z3002 57)⟩,⟨⟨Z490,Z4017,Z490,Z490⟩,(R u57 Z1242 57),Z2261,Z3401⟩,⟨⟨Z703,Z4093,Z703,Z703⟩,(R u126 Z1546 126),Z2544,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,Z911,(R u101 Z1890 101),Z2760⟩,⟨⟨(R u7 Z341 7),Z3962,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1116,(R (R Z2168 u105 105) u122 122),(R u64 Z3220 64)⟩,⟨⟨Z535,(R Z4034 u93 93),Z535,Z535⟩,(R u92 Z1326 92),Z2330,Z3454⟩,⟨⟨(R u71 Z751 71),(R Z4113 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1603 u93 93) u96 96) u127 127),Z2601,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z943,Z1957,(R Z2802 u117 117)⟩,⟨⟨(R u65 Z418 65),Z3981,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),(R u64 (R Z3290 u62 62) 64)⟩,⟨⟨(R u92 Z584 92),(R Z4053 u93 93),(R u92 Z584 92),(R u92 Z584 92)⟩,(R u92 Z1423 92),(R u126 Z2374 126),Z3514⟩,⟨⟨Z780,(R Z4131 u127 127),Z780,Z780⟩,Z1728,Z2648,Z3724⟩⟩,⟨⟨⟨Z159,Z3926,Z159,Z159⟩,(R Z996 u28 28),Z2048,Z2892⟩,⟨⟨Z459,(R Z3998 u127 127),Z459,Z459⟩,Z1196,Z2239,Z3333⟩,⟨⟨Z653,(R Z4071 u96 96),Z653,Z653⟩,(R Z1471 u61 61),(R u64 Z2455 64),Z3568⟩,⟨⟨Z833,Z4149,Z833,Z833⟩,Z1761,Z2664,Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z892,Z1852,Z2691⟩,⟨⟨(R u7 Z306 7),Z3949,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2135,(R u57 Z3012 57)⟩,⟨⟨Z497,Z4021,Z497,Z497⟩,(R u57 Z1250 57),Z2265,Z3427⟩,⟨⟨(R u7 Z713 7),Z4098,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1556,(R Z2563 u58 58),Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,Z915,(R u37 Z1910 37),(R Z2774 u62 62)⟩,⟨⟨(R u71 Z363 71),Z3967,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1125,Z2183,(R u64 Z3270 64)⟩,⟨⟨Z546,Z4038,Z546,Z546⟩,Z1341,Z2344,Z3477⟩,⟨⟨Z761,Z4117,Z761,Z761⟩,(R Z1627 u28 28),Z2618,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3908 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R u37 (R u7 Z1973 7) 37),Z2817⟩,⟨⟨Z441,Z3985,Z441,Z441⟩,(R u71 Z1165 71),Z2226,Z3320⟩,⟨⟨(R u92 Z591 92),(R Z4058 u93 93),(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 Z1430 92),Z2388,Z3522⟩,⟨⟨Z795,Z4135,Z795,Z795⟩,Z1735,Z2652,Z3739⟩⟩,⟨⟨⟨Z164,Z3931,Z164,Z164⟩,(R u92 Z1005 92),Z2053,(R Z2909 u128 128)⟩,⟨⟨Z472,(R Z4002 u96 96),Z472,Z472⟩,Z1201,Z2248,Z3339⟩,⟨⟨Z662,(R Z4075 u96 96),Z662,Z662⟩,Z1502,(R Z2482 u128 128),Z3574⟩,⟨⟨Z864,Z4154,Z864,Z864⟩,Z1773,Z2675,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,Z899,Z1867,Z2699⟩,⟨⟨(R u71 Z322 71),Z3953,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1083,(R Z2142 u58 58),Z3052⟩,⟨⟨Z509,Z4025,Z509,Z509⟩,Z1288,Z2269,Z3436⟩,⟨⟨(R u7 Z725 7),Z4104,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1563,(R Z2567 u58 58),Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u101 Z1933 101),Z2792⟩,⟨⟨(R u71 Z369 71),Z3972,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,Z2195,(R u64 Z3274 64)⟩,⟨⟨(R Z567 u28 28),Z4043,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1362 u28 28),Z2366,Z3501⟩,⟨⟨Z770,Z4121,Z770,Z770⟩,(R u37 (R u1 Z1678 1) 37),Z2630,Z3710⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,Z971,(R u101 (R u71 Z1999 71) 101),Z2830⟩,⟨⟨Z450,Z3989,Z450,Z450⟩,Z1182,Z2231,Z3324⟩,⟨⟨Z605,(R Z4062 u93 93),Z605,Z605⟩,(R u92 Z1440 92),Z2404,Z3530⟩,⟨⟨(R Z805 u96 96),Z4140,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1752,Z2656,Z3753⟩⟩,⟨⟨⟨Z247,(R Z3937 u127 127),Z247,Z247⟩,(R u92 Z1014 92),Z2060,(R u57 Z2921 57)⟩,⟨⟨Z481,Z4008,Z481,Z481⟩,Z1212,Z2253,Z3372⟩,⟨⟨Z677,Z4080,Z677,Z677⟩,Z1508,(R Z2487 u128 128),Z3579⟩,⟨⟨Z871,Z4159,Z871,Z871⟩,Z1799,Z2679,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,Z906,(R u37 Z1875 37),(R u37 Z2719 37)⟩,⟨⟨Z334,Z3957,Z334,Z334⟩,Z1098,(R (R Z2164 u105 105) u122 122),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3445⟩,⟨⟨(R u71 Z740 71),Z4108,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1568,(R (R Z2591 u113 113) u122 122),Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u101 Z1938 101),(R u126 Z2796 126)⟩,⟨⟨(R u1 Z398 1),Z3976,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),(R u64 Z3284 64)⟩,⟨⟨(R Z572 u28 28),Z4047,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1366 u28 28),Z2370,Z3508⟩,⟨⟨Z775,Z4125,Z775,Z775⟩,Z1723,(R (R Z2644 u113 113) u123 123),Z3716⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,(R Z991 u28 28),Z2023,Z2859⟩,⟨⟨Z454,Z3993,Z454,Z454⟩,Z1189,Z2235,Z3328⟩,⟨⟨(R Z621 u5 5),(R Z4067 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R u92 Z1446 92) u96 96),Z2435,Z3545⟩,⟨⟨(R u1 Z817 1),Z4144,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1757,Z2660,Z3759⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3941,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1028,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z485,Z4012,Z485,Z485⟩,Z1227,Z2257,Z3386⟩,⟨⟨Z697,Z4087,Z697,Z697⟩,Z1517,(R u57 Z2499 57),Z3595⟩,⟨⟨Z877,(R Z4166 u127 127),Z877,Z877⟩,Z1818,Z2683,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,Z1842,Z2688⟩,⟨⟨(R Z296 u69 69),Z3946,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),Z2122,(R u57 Z3003 57)⟩,⟨⟨Z492,(R Z4018 u93 93),Z492,Z492⟩,(R u57 Z1244 57),Z2262,Z3422⟩,⟨⟨Z704,Z4095,Z704,Z704⟩,(R (R Z1547 u93 93) u96 96),Z2547,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,Z912,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2765⟩,⟨⟨(R u7 Z343 7),Z3963,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1119,Z2170,(R u64 Z3221 64)⟩,⟨⟨Z538,(R Z4035 u96 96),Z538,Z538⟩,(R u92 Z1328 92),Z2336,Z3456⟩,⟨⟨Z754,Z4114,Z754,Z754⟩,(R u64 Z1615 64),Z2607,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z944,Z1958,Z2806⟩,⟨⟨(R u65 Z424 65),Z3982,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1151,Z2223,Z3317⟩,⟨⟨(R u92 Z586 92),(R Z4055 u93 93),(R u92 Z586 92),(R u92 Z586 92)⟩,(R u92 Z1424 92),(R u126 Z2375 126),Z3515⟩,⟨⟨Z782,Z4132,Z782,Z782⟩,Z1729,Z2649,Z3727⟩⟩,⟨⟨⟨Z160,Z3927,Z160,Z160⟩,Z997,Z2049,(R Z2906 u128 128)⟩,⟨⟨Z460,Z3999,Z460,Z460⟩,Z1197,Z2240,Z3335⟩,⟨⟨Z654,(R Z4072 u96 96),Z654,Z654⟩,(R Z1472 u61 61),Z2457,Z3569⟩,⟨⟨(R u65 Z840 65),Z4150,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1762,Z2666,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,Z1861,Z2692⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3950,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z2138 u58 58),(R u57 Z3013 57)⟩,⟨⟨Z499,Z4022,Z499,Z499⟩,(R u57 Z1251 57),Z2266,Z3432⟩,⟨⟨(R u7 Z716 7),(R Z4101 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1557,Z2564,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,Z916,(R u37 Z1911 37),(R Z2777 u62 62)⟩,⟨⟨(R u71 Z365 71),Z3968,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1126,Z2191,(R u64 Z3271 64)⟩,⟨⟨Z547,Z4040,Z547,Z547⟩,Z1355,Z2347,Z3483⟩,⟨⟨Z764,Z4118,Z764,Z764⟩,(R u37 (R u1 Z1666 1) 37),Z2619,Z3699⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3909 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z964,(R u37 (R u7 Z1974 7) 37),Z2821⟩,⟨⟨Z443,Z3986,Z443,Z443⟩,(R u71 Z1171 71),Z2227,Z3321⟩,⟨⟨Z594,(R Z4059 u93 93),Z594,Z594⟩,(R u92 Z1434 92),Z2394,Z3524⟩,⟨⟨Z797,Z4136,Z797,Z797⟩,Z1749,Z2653,Z3742⟩⟩,⟨⟨⟨Z185,Z3932,Z185,Z185⟩,(R u92 Z1007 92),Z2054,(R Z2910 u128 128)⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,Z1205,Z2250,Z3341⟩,⟨⟨Z673,(R Z4076 u96 96),Z673,Z673⟩,Z1503,(R Z2484 u128 128),Z3575⟩,⟨⟨Z865,Z4155,Z865,Z865⟩,Z1787,Z2676,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z1868,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z330 71),Z3954,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1086,(R Z2143 u58 58),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,(R Z1309 u28 28),Z2271,Z3437⟩,⟨⟨(R u71 Z733 71),Z4105,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1564,Z2583,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u101 Z1934 101),(R u126 Z2793 126)⟩,⟨⟨Z387,Z3973,Z387,Z387⟩,(R u7 Z1132 7),Z2201,(R u64 Z3281 64)⟩,⟨⟨(R Z569 u28 28),Z4044,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1363 u28 28),(R u126 Z2367 126),Z3503⟩,⟨⟨Z771,Z4122,Z771,Z771⟩,(R u101 (R u65 Z1692 65) 101),Z2639,Z3712⟩⟩,⟨⟨⟨Z152,Z3916,Z152,Z152⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z2839⟩,⟨⟨Z451,Z3990,Z451,Z451⟩,Z1183,Z2232,Z3325⟩,⟨⟨Z609,(R (R Z4064 u93 93) u127 127),Z609,Z609⟩,(R (R u92 Z1441 92) u96 96),Z2415,Z3531⟩,⟨⟨(R Z809 u96 96),Z4141,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1754,Z2657,Z3754⟩⟩,⟨⟨⟨Z261,(R Z3938 u127 127),Z261,Z261⟩,Z1019,(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨Z482,Z4009,Z482,Z482⟩,Z1215,Z2254,Z3382⟩,⟨⟨Z678,Z4082,Z678,Z678⟩,Z1511,(R u57 Z2490 57),Z3589⟩,⟨⟨Z873,(R Z4161 u127 127),Z873,Z873⟩,Z1813,Z2680,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,Z908,(R u37 Z1876 37),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z335 7),(R Z3959 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1102,(R Z2165 u105 105),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z523,Z4030,Z523,Z523⟩,(R Z1313 u58 58),(R u37 Z2294 37),Z3446⟩,⟨⟨(R u71 Z742 71),Z4109,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1569,(R (R Z2592 u113 113) u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,(R u101 Z1939 101),(R u126 Z2797 126)⟩,⟨⟨(R u1 Z405 1),Z3977,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1141 7),(R Z2218 u105 105),(R u64 (R Z3286 u62 62) 64)⟩,⟨⟨Z573,(R Z4049 u127 127),Z573,Z573⟩,(R u92 Z1375 92),(R u126 Z2371 126),Z3509⟩,⟨⟨Z776,Z4126,Z776,Z776⟩,Z1724,(R Z2645 u123 123),Z3718⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,(R Z992 u28 28),Z2028,Z2863⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,Z1193,Z2236,Z3330⟩,⟨⟨(R Z625 u5 5),(R Z4068 u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1461,(R u64 Z2438 64),Z3563⟩,⟨⟨(R u1 Z823 1),(R Z4146 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1758,Z2661,Z3763⟩⟩,⟨⟨⟨Z289,Z3942,Z289,Z289⟩,Z1030,(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z486,Z4013,Z486,Z486⟩,(R Z1229 u96 96),Z2258,Z3388⟩,⟨⟨Z700,Z4089,Z700,Z700⟩,Z1543,(R u57 Z2503 57),Z3596⟩,⟨Z878,Z1822,Z2684,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,Z884,Z1843,Z2689⟩,⟨⟨(R u7 Z304 7),Z3947,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1049 u5 5),Z2126,(R u57 Z3010 57)⟩,⟨⟨Z493,(R Z4019 u96 96),Z493,Z493⟩,(R u57 Z1245 57),Z2263,Z3424⟩,⟨⟨Z705,Z4096,Z705,Z705⟩,Z1553,Z2553,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,Z913,Z1905,Z2766⟩,⟨⟨Z360,(R Z3964 u93 93),Z360,Z360⟩,Z1120,Z2174,(R Z3237 u61 61)⟩,⟨⟨Z540,Z4036,Z540,Z540⟩,Z1331,Z2340,Z3458⟩,⟨⟨Z758,Z4115,Z758,Z758⟩,(R u64 Z1616 64),Z2615,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z947,(R u37 (R u7 Z1962 7) 37),Z2807⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z3983 u93 93),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1158 71),Z2224,Z3318⟩,⟨⟨(R u92 Z588 92),(R Z4056 u93 93),(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1428 92),(R Z2377 u109 109),Z3519⟩,⟨⟨Z788,Z4133,Z788,Z788⟩,Z1730,Z2650,Z3732⟩⟩,⟨⟨⟨Z161,Z3928,Z161,Z161⟩,(R u92 Z998 92),Z2051,(R Z2907 u128 128)⟩,⟨⟨Z467,Z4000,Z467,Z467⟩,Z1199,Z2241,Z3337⟩,⟨⟨Z656,(R Z4073 u96 96),Z656,Z656⟩,Z1500,Z2463,Z3570⟩,⟨⟨(R u65 Z843 65),(R Z4152 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1763,Z2667,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z895,Z1865,Z2693⟩,⟨⟨(R u71 Z320 71),Z3951,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R Z2140 u58 58),(R u57 Z3014 57)⟩,⟨⟨Z500,Z4023,Z500,Z500⟩,(R u57 Z1253 57),Z2267,Z3433⟩,⟨⟨(R u7 Z722 7),(R Z4102 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1560,(R Z2565 u58 58),Z3645⟩⟩,⟨⟨⟨Z61,Z3880,Z61,Z61⟩,Z917,(R u37 Z1913 37),(R u126 Z2790 126)⟩,⟨⟨(R u71 Z366 71),Z3970,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1127,Z2193,(R u64 Z3272 64)⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,Z1358,(R Z2350 u62 62),Z3498⟩,⟨⟨Z765,Z4119,Z765,Z765⟩,(R u37 (R u1 Z1672 1) 37),Z2626,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3910 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z967,(R u101 (R u71 Z1988 71) 101),Z2824⟩,⟨⟨Z444,Z3987,Z444,Z444⟩,(R u71 Z1174 71),Z2228,Z3322⟩,⟨⟨Z599,(R Z4060 u93 93),Z599,Z599⟩,(R u92 Z1435 92),Z2395,Z3527⟩,⟨⟨Z799,Z4137,Z799,Z799⟩,Z1750,Z2654,Z3746⟩⟩,⟨⟨⟨Z187,Z3933,Z187,Z187⟩,(R u92 Z1010 92),Z2056,(R Z2911 u128 128)⟩,⟨⟨Z476,Z4005,Z476,Z476⟩,Z1206,Z2251,Z3351⟩,⟨⟨Z675,(R (R Z4078 u96 96) u127 127),Z675,Z675⟩,Z1505,(R Z2485 u128 128),Z3577⟩,⟨⟨Z866,(R Z4157 u127 127),Z866,Z866⟩,Z1788,Z2677,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,Z1869,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z332 71),Z3955,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1089,Z2156,(R u92 Z3098 92)⟩,⟨⟨Z514,Z4027,Z514,Z514⟩,(R (R Z1310 u28 28) u58 58),Z2273,Z3439⟩,⟨⟨(R u71 Z736 71),Z4106,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1565,(R (R Z2588 u113 113) u122 122),Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3887,(R u65 Z66 65),(R u65 Z66 65)⟩,Z924,(R u101 Z1936 101),(R u126 Z2794 126)⟩,⟨⟨(R u1 Z389 1),Z3974,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),Z2203,(R u64 Z3282 64)⟩,⟨⟨(R Z570 u28 28),Z4045,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1364 u28 28),Z2368,Z3505⟩,⟨⟨Z772,Z4123,Z772,Z772⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨Z153,Z3918,Z153,Z153⟩,Z976,Z2011,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z452,Z3991,Z452,Z452⟩,Z1184,Z2233,Z3326⟩,⟨⟨Z618,(R Z4065 u96 96),Z618,Z618⟩,(R (R u92 Z1442 92) u96 96),(R (R Z2432 u109 109) u127 127),Z3534⟩,⟨⟨Z811,Z4142,Z811,Z811⟩,Z1755,Z2658,Z3756⟩⟩,⟨⟨⟨Z264,Z3939,Z264,Z264⟩,Z1023,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z483,Z4010,Z483,Z483⟩,Z1221,Z2255,Z3384⟩,⟨⟨Z690,Z4085,Z690,Z690⟩,Z1512,(R u57 Z2493 57),Z3591⟩,⟨⟨Z875,Z4162,Z875,Z875⟩,Z1814,Z2681,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,(R u37 Z1885 37),Z2753⟩,⟨⟨(R u7 Z339 7),Z3960,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1113,(R (R Z2166 u105 105) u122 122),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z526,Z4031,Z526,Z526⟩,(R (R Z1314 u28 28) u58 58),(R Z2299 u61 61),Z3449⟩,⟨⟨(R u71 Z746 71),Z4110,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1571,(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3900,(R u65 Z70 65),(R u65 Z70 65)⟩,Z938,(R u101 Z1940 101),Z2798⟩,⟨⟨Z410,(R Z3979 u127 127),Z410,Z410⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),(R u64 (R Z3287 u62 62) 64)⟩,⟨⟨(R u92 Z575 92),(R (R Z4050 u93 93) u96 96),(R u92 Z575 92),(R u92 Z575 92)⟩,(R (R Z1393 u89 89) u123 123),(R u126 Z2372 126),Z3510⟩,⟨⟨Z777,Z4127,Z777,Z777⟩,Z1726,(R (R Z2646 u113 113) u123 123),Z3721⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,(R Z994 u28 28),Z2029,(R u64 Z2873 64)⟩,⟨⟨Z456,Z3995,Z456,Z456⟩,Z1194,Z2237,Z3331⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z4069 u96 96),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R Z1469 u61 61),Z2439,Z3564⟩,⟨⟨(R u1 Z825 1),Z4147,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1759,Z2662,Z3767⟩⟩,⟨⟨⟨Z293,Z3943,Z293,Z293⟩,Z1032,Z2086,(R u57 Z3000 57)⟩,⟨⟨Z487,Z4014,Z487,Z487⟩,(R Z1233 u96 96),Z2259,Z3390⟩,⟨⟨Z701,Z4090,Z701,Z701⟩,(R u126 Z1544 126),Z2511,Z3613⟩,⟨Z879,Z1825,Z2685,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2221618 ok2221618)
