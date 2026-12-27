import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17047683198) (lf 286725) (lf 286725)) (lf 56628540137507) (lf 14832771277) (lf 16980517057)) (node (lf 95118293082253) (lf 4228259887) (lf 136903762043033) (lf 3375413)) (node (lf 47832447049751) (lf 855785096552431766) (lf 108203214782563847118798886) (lf 3539301)) (node (lf 2080595991) (lf 140200551866527) (lf 1974385) (lf 12886310956))) (node (node (lf 4630814725) (lf 1384489) (lf 62128917192721) (lf 3449251)) (node (lf 5435957257) (lf 62125695672361) (lf 53332555816989) (lf 3244349)) (node (lf 18143619768341) (lf 106115288604825) (lf 7584161865) (lf 3506545)) (node (lf 53328528793625) (lf 811075) (lf 974899) (lf 139650191573046))) (node (node (lf 1368199) (lf 8560118005452542083208) (lf 12544182333624451366932) (lf 3211543)) (node (lf 10403094675) (lf 132503030800529) (lf 9371954918371161129118) (lf 3244363)) (node (lf 7969714099905612644488) (lf 33539064504349) (lf 7315742763) (lf 3506559)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 8523800663) (lf 2031811))) (node (node (lf 92919001391241) (lf 129205167055019) (lf 1777753) (lf 3178785)) (node (lf 86321931657363) (lf 11363446580124630417428) (lf 876643) (lf 3342681)) (node (lf 981871590655615122) (lf 69823216705591) (lf 139104127639725) (lf 117657945423896)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 69827243663423) (lf 16913170516)))) (node (node (node (lf 1335429) (lf 88859811120685952352403462) (lf 663631) (lf 16711950529)) (node (lf 918828892453707908) (lf 7449468967) (lf 123709622395033) (lf 3506485)) (node (lf 100615582834835) (lf 31339772813337) (lf 130857454854310) (lf 3457383)) (node (lf 6375858207) (lf 106115691421873) (lf 62129856716849) (lf 117659824472116))) (node (node (lf 10000375941) (lf 57727112224777) (lf 5839167571) (lf 3178761)) (node (lf 9731940489) (lf 97318524526761) (lf 53332555702301) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 1531963) (lf 132506789404841) (lf 3424627)) (node (lf 53328528744465) (lf 46734412161093) (lf 811091) (lf 13423345736))) (node (node (lf 40133852209157) (lf 32438747504683) (lf 1761367) (lf 3473689)) (node (lf 46730922074131) (lf 3557187603) (lf 53332689952801) (lf 3375445)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 15906726059) (lf 14362402902)) (node (lf 24741763391523) (lf 8486430125394151096454) (lf 7986667575) (lf 116561655005256))) (node (node (lf 7379382255801213173892) (lf 90673421238059478307651620) (lf 53332287348809) (lf 3309863)) (node (lf 117108525703317) (lf 846777897163456660) (lf 7047241797) (lf 3318163)) (node (lf 85837127537679366701088780) (lf 69823216672799) (lf 1135039063399415980) (lf 139648178307096)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 14093884496544902398014) (lf 16644751446)))) (node (node (node (lf 1335443) (lf 100617059377319) (lf 1712335) (lf 3187075)) (node (lf 1433745) (lf 12819226795) (lf 1794139) (lf 3424567)) (node (lf 118209782161559) (lf 101717107974297) (lf 130857387475110) (lf 3441003)) (node (lf 12819112095) (lf 12953575585) (lf 13577312605488510992432) (lf 12886392886))) (node (node (lf 13221798021) (lf 89464347826474012186542088) (lf 5839151123) (lf 3162383)) (node (lf 14026940553) (lf 132503030849705) (lf 9298167940976811344076) (lf 3375433)) (node (lf 84122774184073) (lf 94905178124557991190806554) (lf 136905372803273) (lf 3187075)) (node (lf 88521223381137) (lf 5704884293) (lf 2072825) (lf 2031808))) (node (node (lf 40134926082057) (lf 10994520702001000833058) (lf 103367511432038939215052822) (lf 3277083)) (node (lf 29139004497941) (lf 3959840803) (lf 12986944728738600517664) (lf 3490133)) (node (lf 50031738724379) (lf 139100906021037) (lf 7584194667) (lf 2064391)) (node (lf 29140078370853) (lf 99135754527527676485877828) (lf 8523833435) (lf 15033172047))) (node (node (lf 42334217707533) (lf 130303739076749) (lf 48933972287513) (lf 3506473)) (node (lf 7822230220957683957892) (lf 93696104730989123407855638) (lf 1603340847951921188) (lf 3473761)) (node (lf 8117288054694580748428) (lf 106115691405471) (lf 69826572574827) (lf 131951865233436)) (node (lf 810742502000967812) (lf 1925315) (lf 17114718399) (lf 16913268832)))) (node (node (node (lf 1409359877) (lf 127005875364007) (lf 1712209) (lf 3293443)) (node (lf 927837191354318982) (lf 1450033) (lf 14967087323) (lf 3359035)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 7047274537) (lf 3408241)) (node (lf 14966579351) (lf 7121298999747529801888) (lf 16175194349) (lf 126456051843126))) (node (node (lf 319495) (lf 92919941079177) (lf 48933972254741) (lf 3293455)) (node (lf 1204243) (lf 106114751766673) (lf 53332690001951) (lf 3490121)) (node (lf 101715094462601) (lf 855787295844155546) (lf 1117024664621465800) (lf 3383707)) (node (lf 1335331) (lf 954875284410613892) (lf 2072757) (lf 14362894422))) (node (node (lf 110510650499205) (lf 102815948431523) (lf 122060287959190) (lf 3490077)) (node (lf 29139004465157) (lf 33538930286613) (lf 15101321425) (lf 3424599)) (node (lf 102815008792731) (lf 139101174472877) (lf 7584194605) (lf 100065759117336)) (node (lf 3557105701) (lf 128107668906183) (lf 2072813) (lf 2064591))) (node (node (lf 42334217805837) (lf 8707709974640019669132) (lf 123709622509769) (lf 3309867)) (node (lf 30238650343447) (lf 855785096552431766) (lf 1603340847951675428) (lf 3391845)) (node (lf 2214846491) (lf 140200686117047) (lf 69826438324327) (lf 116559507521576)) (node (lf 56627600613411) (lf 6241755205) (lf 17114734785) (lf 139653412798566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047715966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 14832738501) (lf 16980385985)) (node (lf 95118293049477) (lf 7449485359) (lf 123709622493337) (lf 3391797)) (node (lf 84022336846697872777953286) (lf 104465886920854) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 6375596059) (lf 9371810785588751483038) (lf 62129856946257) (lf 16644407340))) (node (node (lf 78582687194285503361908741) (lf 22542605918217) (lf 114912724066449) (lf 3482023)) (node (lf 3288604689) (lf 62125695672337) (lf 51133398294557) (lf 3326269)) (node (lf 13745439023113) (lf 136902151184553) (lf 7584161833) (lf 3539313)) (node (lf 18143888220177) (lf 1614019) (lf 1007715) (lf 16644522042))) (node (node (lf 1630343) (lf 8560118009301034123400) (lf 12544200348022960848916) (lf 3326231)) (node (lf 10403111059) (lf 3691421747) (lf 1843297) (lf 3293515)) (node (lf 7969822190145161576596) (lf 33539064438813) (lf 7449960547) (lf 3539327)) (node (lf 11476983971) (lf 98531217821735768159698950) (lf 8523800631) (lf 2064451))) (node (node (lf 110511187435657) (lf 1053937981860438178) (lf 53332287348821) (lf 3359011)) (node (lf 99516071190675) (lf 11363464594523139899412) (lf 811043) (lf 3359067)) (node (lf 981886983952621714) (lf 69823216705583) (lf 132507057627309) (lf 126454038577176)) (node (lf 99517145063587) (lf 8560226109437932765320) (lf 69826438225983) (lf 139652204838996)))) (node (node (node (lf 1597573) (lf 96218610196643) (lf 647239) (lf 16175079617)) (node (lf 253969) (lf 7449600047) (lf 136904298930329) (lf 3522869)) (node (lf 118207768879251) (lf 31339772715033) (lf 1071984270166769830) (lf 3506535)) (node (lf 86441664369572614550798358) (lf 12953575613) (lf 62129722499121) (lf 16644472884))) (node (node (lf 11074117765) (lf 31339370061833) (lf 6107603027) (lf 3211529)) (node (lf 10805715085) (lf 106114751783085) (lf 139103053766869) (lf 3211591)) (node (lf 84628054252200188107210772) (lf 94905178124558541550665770) (lf 136904835915977) (lf 3539315)) (node (lf 10625473221738958618640) (lf 5167980613) (lf 811059) (lf 14228652116))) (node (node (lf 22541666230281) (lf 32438613270563) (lf 103367511432038939215151174) (lf 3490073)) (node (lf 29139004465171) (lf 3959873587) (lf 53332555735073) (lf 3391829)) (node (lf 1269787) (lf 106115557187741) (lf 16040943787) (lf 16107233392)) (node (lf 29139809902627) (lf 8486466157489704943750) (lf 16712016089) (lf 117661166649416))) (node (node (lf 1155085) (lf 90673421184014633310388236) (lf 53332287348761) (lf 3375401)) (node (lf 99516071190661) (lf 1499191) (lf 7046996005) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 11732412989545260630046) (lf 1135039063399170220) (lf 109961632350236)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 14093884496544365527102) (lf 16913186902)))) (node (node (node (lf 1597587) (lf 127005338443943) (lf 1695943) (lf 3195139)) (node (lf 1302663) (lf 12819226791) (lf 6376104027) (lf 3473719)) (node (lf 100615985488019) (lf 106115288719529) (lf 1908841) (lf 3285391)) (node (lf 10671579287) (lf 12953559217) (lf 13577312605488510795824) (lf 109963377180726))) (node (node (lf 7231862348606289805445) (lf 89464347826477860678582280) (lf 1744981) (lf 3211535)) (node (lf 11879587985) (lf 106114751766697) (lf 1826911) (lf 3408201)) (node (lf 101715094462613) (lf 855787295844155546) (lf 136905372803241) (lf 3219847)) (node (lf 106113677893785) (lf 46734412128261) (lf 2040021) (lf 2064576))) (node (node (lf 79791760533807327459983364) (lf 10994736874783114616866) (lf 119311441649815) (lf 3326235)) (node (lf 46731190542357) (lf 3959840787) (lf 12986944728738600452128) (lf 3539285)) (node (lf 50029859659795) (lf 106115557138605) (lf 62129722712109) (lf 2064519)) (node (lf 24741763391493) (lf 99135754527523827993837576) (lf 8523833403) (lf 2031695))) (node (node (lf 24740957888517) (lf 6936768500368374268044) (lf 53332287234073) (lf 3522857)) (node (lf 1237015) (lf 93696104703966975552176150) (lf 13134568226422138634276) (lf 3490145)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 69826572574823) (lf 16644276252)) (node (lf 810742502202318980) (lf 1925339) (lf 17114833145) (lf 139653010145376)))) (node (node (node (lf 2483101701) (lf 6715398561535624495238) (lf 62128917192781) (lf 3326211)) (node (lf 1187857) (lf 62125695688749) (lf 122060556427418) (lf 3391803)) (node (lf 7895918115861830975622) (lf 136901614297257) (lf 62129454243913) (lf 3441009)) (node (lf 1318945) (lf 565315) (lf 1007735) (lf 131953610063926))) (node (node (lf 581639) (lf 6789194545579406164104) (lf 51132995510293) (lf 3326223)) (node (lf 1543675923) (lf 132503030833297) (lf 69825498701855) (lf 3539273)) (node (lf 119307280507017) (lf 103366643761306) (lf 1080992019110232232) (lf 3408255)) (node (lf 2617548835) (lf 1630279) (lf 1745077) (lf 15033172035))) (node (node (lf 92919001325701) (lf 129204227498147) (lf 118761685827734) (lf 3522845)) (node (lf 46731190509573) (lf 31339638464533) (lf 123709890961617) (lf 3473751)) (node (lf 102814874558611) (lf 139101174472861) (lf 62129722466349) (lf 12886147096)) (node (lf 2751766533) (lf 119310502125705) (lf 16980484317) (lf 117661971955796))) (node (node (lf 9887797121270329483268) (lf 8707709976289488437388) (lf 123709622509721) (lf 3440941)) (node (lf 47832447000599) (lf 104465954168998) (lf 1892455) (lf 3424613)) (node (lf 2214846487) (lf 105015911309487) (lf 69826438291503) (lf 117659019165736)) (node (lf 30239724216359) (lf 7315496973) (lf 16980582641) (lf 16644964464))))) (node (node (node (node (lf 1106053) (lf 88858040197222780681601030) (lf 15906611405) (lf 16712081633)) (node (lf 112711552966797) (lf 7449468971) (lf 119311307448473) (lf 3424565)) (node (lf 84023517438318590189256710) (lf 1515577) (lf 108203214782563847118569510) (lf 3408231)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 62129856913489) (lf 16912842796))) (node (node (lf 10000343173) (lf 57727112241189) (lf 8855446076609906966728) (lf 3514795)) (node (lf 5436088337) (lf 62125695639569) (lf 53332555767885) (lf 3277119)) (node (lf 31338296188949) (lf 136902151184537) (lf 7047028777) (lf 3359091)) (node (lf 53328528777241) (lf 1630403) (lf 1007699) (lf 16912957498))) (node (node (lf 1122313) (lf 8560118009301034107016) (lf 12544200349672429617172) (lf 3375385)) (node (lf 1220629) (lf 3959857203) (lf 53332690051153) (lf 3342667)) (node (lf 7969822186296669536392) (lf 33538661785629) (lf 109412288176133265261609002) (lf 12214255623)) (node (lf 93469629776035) (lf 127008023060679) (lf 7986798679) (lf 2064579))) (node (node (lf 110512261177481) (lf 1053944579064422562) (lf 48934106603593) (lf 3211559)) (node (lf 117108257235091) (lf 11363464596172608667668) (lf 7181492323) (lf 3391835)) (node (lf 1286173) (lf 69823216705567) (lf 139104127393965) (lf 16644243480)) (node (lf 99517413499043) (lf 8560262138234951729288) (lf 14093884496544902529118) (lf 126458199326806)))) (node (node (node (lf 1204359) (lf 100616656707747) (lf 778319) (lf 1144052860462170336)) (node (lf 9961593105864873607174) (lf 12819243183) (lf 136903761928345) (lf 3359031)) (node (lf 100615985504407) (lf 31339638497305) (lf 127558852591782) (lf 3539303)) (node (lf 10805829787) (lf 12953575609) (lf 62129454063665) (lf 16912908340))) (node (node (lf 11074183301) (lf 89464347826477860678582308) (lf 5704933395) (lf 3227913)) (node (lf 10805715081) (lf 132503030849709) (lf 139103053766813) (lf 3227975)) (node (lf 84628054252196339615170568) (lf 94905178124558541550665754) (lf 136904835915945) (lf 3252619)) (node (lf 106113677910173) (lf 5704851525) (lf 679987) (lf 15033958496))) (node (node (lf 40133852274697) (lf 58826892337187) (lf 103367511432038939215151126) (lf 3522841)) (node (lf 46731190509587) (lf 3691405347) (lf 53332287299617) (lf 3424597)) (node (lf 32437673631771) (lf 139101174472891) (lf 130857723322538) (lf 2031623)) (node (lf 2751766563) (lf 1646665) (lf 16712016089) (lf 16644636744))) (node (node (lf 24740152582149) (lf 90673421238057828838834188) (lf 53332287332425) (lf 3408169)) (node (lf 117108257235077) (lf 34638441930791) (lf 7315431461) (lf 3408225)) (node (lf 85837127663781805736230924) (lf 106115691405495) (lf 1957999) (lf 117658213859356)) (node (lf 810742502202319010) (lf 1679555) (lf 14093884494345342271550) (lf 139652339056726)))) (node (node (node (lf 1597603) (lf 127005875314855) (lf 1827023) (lf 3227907)) (node (lf 1433759) (lf 16040452263) (lf 6376087579) (lf 3506487)) (node (lf 118209782145171) (lf 106115288719513) (lf 7584161895) (lf 3342703)) (node (lf 12819095707) (lf 12953526433) (lf 13577312605488242360368) (lf 116560447045686))) (node (node (lf 73735) (lf 89464347826477860678565896) (lf 51132995625029) (lf 3244303)) (node (lf 14027071633) (lf 97318390276241) (lf 69825498701915) (lf 3424585)) (node (lf 88520954929289) (lf 104466222637226) (lf 132506789159081) (lf 3416479)) (node (lf 106113677893777) (lf 5167947781) (lf 2039989) (lf 17047224446))) (node (node (lf 79791760605864921497911300) (lf 10994736881380318601250) (lf 122609976533143) (lf 3391773)) (node (lf 46730922074117) (lf 1482805) (lf 12986944728738332016672) (lf 3359063)) (node (lf 50031738740763) (lf 106115557138589) (lf 7315742765) (lf 17046757502)) (node (lf 3020234789) (lf 99135754527527676485877768) (lf 8255266875) (lf 2031823))) (node (node (lf 42333143932933) (lf 8707709976289488486564) (lf 12691792317210438467608) (lf 3195179)) (node (lf 30238247673875) (lf 93696104730988573316399126) (lf 1603338648525766692) (lf 3514795)) (node (lf 8117414157133615939724) (lf 106115691372719) (lf 62129856897071) (lf 16912711708)) (node (lf 1368103) (lf 1053962173398220994) (lf 17114833089) (lf 16644882534)))) (node (node (node (lf 2483134469) (lf 8486285992611741450374) (lf 62128917192777) (lf 3350935)) (node (lf 2214731785) (lf 62125695688745) (lf 1810525) (lf 3440955)) (node (lf 7896026205551422750854) (lf 136901614297241) (lf 62129454243881) (lf 3457393)) (node (lf 18144022470681) (lf 581699) (lf 974947) (lf 16644489270))) (node (node (lf 1122439) (lf 8560118009301034123428) (lf 12544200349672429731908) (lf 3375377)) (node (lf 1812127763) (lf 106114751733905) (lf 69825364451415) (lf 3162443)) (node (lf 119309428007061) (lf 1548349) (lf 1925227) (lf 3441023)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 138555109834932) (lf 16107724912))) (node (node (lf 110511187370117) (lf 129205167038635) (lf 999917878962077846) (lf 3440927)) (node (lf 46732801187861) (lf 11363464596172608782372) (lf 8302034753247350751392) (lf 3490135)) (node (lf 120409073885339) (lf 1564735) (lf 7315497005) (lf 10201096216)) (node (lf 3557138469) (lf 128107668971721) (lf 2089087) (lf 131955623329876))) (node (node (lf 86321394720901) (lf 1433647) (lf 136903762043081) (lf 3522861)) (node (lf 30238650327059) (lf 104465954168982) (lf 61029808365639) (lf 3457381)) (node (lf 4228128799) (lf 105015911309471) (lf 110620845065368920025317422) (lf 16644374568)) (node (lf 56628003282983) (lf 100344827939109294114897932) (lf 16980582625) (lf 16913399920))))) (node (node (node (node (lf 1204357) (lf 88859811084653856798556166) (lf 15906480269) (lf 16712081601)) (node (lf 918820095555379332) (lf 4228243495) (lf 136903762026649) (lf 3473717)) (node (lf 84023517546408279781031942) (lf 31339772813353) (lf 130857454854342) (lf 3424615)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 62129856913457) (lf 12886376500))) (node (node (lf 11074084997) (lf 26940786663433) (lf 8855446076609906966672) (lf 3547567)) (node (lf 82209907429036952849055752) (lf 11215841098488869093392) (lf 53332555767837) (lf 3350935)) (node (lf 31338296188937) (lf 136901614182553) (lf 62129453998121) (lf 3391859)) (node (lf 53328528777233) (lf 1613893) (lf 1007667) (lf 1597632))) (node (node (lf 22541666164741) (lf 1400875) (lf 14564368533) (lf 3408153)) (node (lf 29138736029715) (lf 3557187619) (lf 53332690051105) (lf 3440973)) (node (lf 7969822190145161576584) (lf 1423171021246398492) (lf 16040960235) (lf 1572999)) (node (lf 1351717) (lf 7896134315035445444742) (lf 7986798647) (lf 17047249022))) (node (node (lf 110512261243017) (lf 1417261) (lf 48934106603545) (lf 3227943)) (node (lf 86321931657349) (lf 103915996881045) (lf 6913024035) (lf 3539291)) (node (lf 15944730714125) (lf 69823216672815) (lf 1135039063399416012) (lf 16912678936)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 14093884496544902529086) (lf 131955757547606)))) (node (node (node (lf 1335431) (lf 127004935774371) (lf 909391) (lf 1144052859925168320)) (node (lf 1302673) (lf 11745452199) (lf 9150593986187843240136) (lf 3408183)) (node (lf 118208171548823) (lf 101717107974313) (lf 1071984270166769830) (lf 3359083)) (node (lf 10805829783) (lf 12953575601) (lf 13577312605488510992464) (lf 139650057355316))) (node (node (lf 13221666949) (lf 89464347790445215167578120) (lf 6107619411) (lf 3178765)) (node (lf 11879456905) (lf 106114751783081) (lf 139103053652125) (lf 3342663)) (node (lf 84628054252200188107194376) (lf 94905178115550791936065562) (lf 128108608430249) (lf 3449251)) (node (lf 106113677910169) (lf 4899512325) (lf 13651140118577370775602) (lf 16107700336))) (node (node (lf 40134926016521) (lf 58827831877675) (lf 103367511405016791359471638) (lf 3244315)) (node (lf 46732801122323) (lf 3691405331) (lf 12986944728738600517712) (lf 3473749)) (node (lf 32437539397651) (lf 103916399599773) (lf 1941613) (lf 2031751)) (node (lf 3557072931) (lf 40136939708425) (lf 8523833451) (lf 16913072200))) (node (node (lf 24740957921293) (lf 90673421238059478307602444) (lf 53332287332377) (lf 3457321)) (node (lf 7822230218758660702340) (lf 93696104730989123407855654) (lf 1603340847951921220) (lf 3440993)) (node (lf 6936696433977169445004) (lf 106115691405487) (lf 62129856929895) (lf 126454307012636)) (node (lf 810740302977712260) (lf 1925325) (lf 115457101795695841518534718) (lf 16644833376)))) (node (node (node (lf 873787397950718084) (lf 127005875298467) (lf 1958095) (lf 3252619)) (node (lf 1695903) (lf 16040583343) (lf 104576584825608357357961242) (lf 3522871)) (node (lf 118209782210711) (lf 136902151184567) (lf 7047274569) (lf 3375473)) (node (lf 12819095703) (lf 12953460897) (lf 13577312604388730732592) (lf 117659958689846))) (node (node (lf 188423) (lf 101716168335525) (lf 46734814781461) (lf 3260687)) (node (lf 7674638256168252833928) (lf 132503030833321) (lf 69825498701911) (lf 3457353)) (node (lf 119307817394327) (lf 104466222637210) (lf 136904835670185) (lf 3359103)) (node (lf 106113677861009) (lf 5704818693) (lf 2072789) (lf 14227767363))) (node (node (lf 92918464454789) (lf 102816082665643) (lf 122060287959238) (lf 3440925)) (node (lf 46732801155093) (lf 33538930286629) (lf 12986944727638820388896) (lf 3408215)) (node (lf 10404368998033204142098) (lf 106115557073053) (lf 7584194637) (lf 92369177608216)) (node (lf 29139809902597) (lf 99135754527527676485861384) (lf 8255135803) (lf 2064463))) (node (node (lf 42334217674757) (lf 8707709976289488486540) (lf 119311441764505) (lf 3244331)) (node (lf 47830433718291) (lf 105015642742935) (lf 1603340847549022244) (lf 3375461)) (node (lf 8117414157133615890572) (lf 106115691372703) (lf 69826572574767) (lf 139648446742556)) (node (lf 30239321546787) (lf 1679437) (lf 17114800321) (lf 16913317990)))) (node (node (node (lf 2483200005) (lf 8486322024707295297670) (lf 53331750363153) (lf 3424517)) (node (lf 3288473609) (lf 26941055115281) (lf 53332555817045) (lf 3195197)) (node (lf 1253401) (lf 106115288703145) (lf 57731273269289) (lf 3482023)) (node (lf 53328528793629) (lf 680003) (lf 974931) (lf 16912924726))) (node (node (lf 1237127) (lf 8560081976655523119240) (lf 12544200349672429731860) (lf 3457297)) (node (lf 10134659219) (lf 132504104607913) (lf 123710025162911) (lf 3195211)) (node (lf 6789122479188201341064) (lf 33539064504365) (lf 7449976939) (lf 3473791)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 8523800679) (lf 2031683))) (node (node (lf 110512261111941) (lf 102816082649251) (lf 122060220711062) (lf 3522847)) (node (lf 46732801122309) (lf 11363464596172608782356) (lf 843875) (lf 3539287)) (node (lf 102815008776339) (lf 34638576148511) (lf 132507057873069) (lf 116558433779736)) (node (lf 3557072901) (lf 8560262142083443769540) (lf 69827243663455) (lf 16644735060))) (node (node (lf 95117487743109) (lf 3288719399) (lf 119311441666201) (lf 3178801)) (node (lf 47832446984211) (lf 101167352037526) (lf 108203214782563847118798918) (lf 3506533)) (node (lf 6375612447) (lf 140200551866543) (lf 9372026984762365821102) (lf 16912810024)) (node (lf 56628540153895) (lf 14027432133) (lf 16980582593) (lf 2064632))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x119c49542038b8e080a47bc36d1209228629a88f6912311f443c4821874a2282342c2cb112115f61898684841300e4104420580720812081c0370205081e01c8206884f103c2be4055806a0152029c03500a50f0e01d83c2878300ec1e043bf80760efa083c037020d041601b810480d300f403444118822109a212c4110849046e01f811a823b00fc08e4119807e0462260c28f10410876020821c8437010410d421f8082087a20ac415098115fe20b857e87970e941e543c7874a0f1a1e4c3a5079124c62b9892f89be1402496c3c50a0d24ae21480fb089923b61e288ec8c6f18dc04648a58006229432046a58bce164414e85e50b220624152836b8d4a0daa309c613000524a602b823a924f03cc22d46998b1e165c2b882a5107d0a3639c8698816702cc14649258b5613c2392c11505f90aee39c8724855b0aec15680989247096419a464f84b6071230ac1570006185432749218966115a48fc11705f924760f4823a8e63019c0a4471384ba0cd2330c161066d18c621b843c835702340d586310e62198222ec3c508b91a96352808c8c6f1c4c31b43b9858622b21d1c3a30771195e1708657045910de2d4843709e9246e0858458923310a421f4917882e104c287488185fa0bec0868880922b243c17d491384220bea488c02d01e10dc61a583708933126422b4403880610041ef490f86ee0dd404c482585862092433c2bd10cd243608682fc921704440a3490980c202da483c59d09e124161a583369207167c21f49018852113a47fc3f3096123f607984b308b123ee0f0825904e523e60f0820f04b2071247bc2c111eb019412148f384fe164242ec067048518b6396862c8db3217436c4869862621a23d0c7f90b8e1e82307c2df105610fa18fc5b10c1d0ba618f82e88d8b1b141f548f183b2148c11a44ab85860bca24dc4ab093521ae17f82fd052621aa1edc45907b6117a477c045038e08ea476c06707c923ae2b7880a91d31394273880a91cf169421f48e581f203d440b48e383b2238616182e0919f0eb4467466f85c216b421f46578cae19ba119c1f50465237e106883c91bb03ec2e482f086e30dc4199c1590665236e1de85028cff0ae41558098854f0a9c33f808c8c9b069426b46278c4e1932319c6330119236634186b291af0ef446ac4df09fd234e40982e28c47188c33748d1842a0bea45cc0d3117120b608a82fe8d831b041f546cb905a1b2a467c4df09dd2336088845a9197131c09548c9875a148427c41638186058a463c0dd118b129c45f48c389ea16a422048bf88da22fa460c3ad10b522fe1d68444917b044417e48bb86ba0bea45cc1a500a204ba45bc1c705c122d606b84409167083417d41638326058a325c6f50c9522c619f82c5104922be08882fe915b171c0ff82ee915714640ff822c8a3f07fc28f823085cb035c17246d58e721b520f9c36d066d07b60f6800903e51a9631b87130d4922a608680988e6f1cdc39c868085630ac404c46bd842a1432308c6110d7a0faa453c573096e17aa452c7330c25228e210859691430f2c29783c6913f10a4226489d8b5a11022f6c1f5042a1fd426f85bf0a0117ae2f6859b0bd5226e2e9832a913316842d385e8912f204c16e489583b21e2a366c72f0d99224e15988889123170c1b082f086fb189404c815906fa0cda312c2570c49223e1578399111b0a4c121488b8ae6163a35fc3c508bd196635f83ea8c4b0dec19a43818c4a19621bfc37f07020262444c1e10475221e12c833a90db0dbc436487b896e17a20c6c18d066e0cec0c8887a910b16e43ff4843848606fc122470390861c0a441c36d05f92206108809890ff20ac220487d90560b8a43dc2910131195639a865490f30f1422d4877841a0bfa43ac68b05c121ce2d887b290e3005c437c3a3074a0f92203c81309e9021e1398275080e021a436c37101311bf637e871f0d9d21a61088868851b0a34435c191013121a61ba82f88d0b0abc10882428caf188c3434621894e05b432b86210d0a1b3417185ad0885196e313865a90cf0abc04c48658b2e13e4431c7190df31cd437c4861848a090c0df81f090bf0f9c1f283ff0771217631086ee90b710a42204859878a143242bc4d7107720ec365485586461d92429c3250ef9214624280e5028919d63998674909f0c9c19087b0909b123424287de8df71cbc37d484b8f0e1e342ff878a9093123423f87e8908f179441c86ea908b0bcc40c866a90871ce438b484186c217a2346c68d0e72191241fc08d07d618cc39986be907b0bec17f819702351bce37a86f290771cd437647078e5e1c1a34bc6270d2d20e639c8736906f12dc26848358e7a1a4639786908f531f3c2ff87a890671134418c73d105f1cbc36c468b8c4e1a2a416c7350c8d20ae36886889053071c12247258e4a16ba314c08d00aa18c43988628904f056419b463b8d5e1876046861d0c7520960e882dc9047077416e48218386087a40fc4810f951b4631286d0903b1bdc40dc7390e05206639c868c82d705b40b58073029e053440bc003011a184c39986328c2f000c30ac6170c29205627888138d0e204638f86fc901f0b0c16f480d8e6a1b2a405c00307d6185439686c09013188434246838e6a1a0a33fc6310e6219fa403c529042a090a1f8c3f1002d080e10185750a01201620d84a909ad) (ReplayFast.packedGroup 6 0x218c2c84117822e105422b46218de61c8230fc46f01a6129c21f45fd8ba6075a2a9c5d300a11316283850d052a15fa1fec0cf01be202a1fdc5e51062112a1d9c2a10ab210744324253875a13d2114c49f094a1b12112c5710cb1075e2e0887a80a316fc2b985e6803b00743f0876700a21e920e9c6190d520f020e5c0fb085211bc34086890daa192c36886e5119610fa0b5c525075a230a091c1d905c101463ff87b30bee182430387f10ffa0484401830b0fae1f0c3a880510d1e048c34188b080a3035c237836105960c2c46e88ad0d0a1fac3fb80f311221f3c0288527083a1ed2091c0d705960c2c1b085d30f8211bc2e1868f0d2a206434886830d362034325874b0e7a0b8403685e90bce072c0eb84bb096a15c434c8123098e1f12090c7350ffd007600e85b10f45029e2958508803b16c43d8801d06c201d62fa8800808f002c2fe40238e220b8200ec76506161f4c3a687df0f7e1ec416585f50c06180440087ef0ff6170c2e9846f0f8201dc06b801d008e22c43b986810d120d6c01188390c96154c2ad85e900da01c200ec0d705960c2c2e987c108de170c3e9874d0f7e048440c828d10721a141be85e90bce03d40fb84b50ae201d402582a503521084036816b0c8e192434180a705c20fec00e880a80eb12d418585c306fa07dc34280f901ea174c165875500e2048c0eb807507660d040d2862082d70a94210806d0c8e192434186c305c208942cb4123811a18dc33c865104a6055c198412181ae0b5418582cb0d02225417040778b721e2a038c4b5097620fa036c04b035204ba023c46f0ba6170c18582cb0686034c0d284a70e9605ac0958747025d008e15082cb0616174c3e0846f0b861f4c3a687bf0452206441c868505de17a42f380f503ee12d42b88023018a0354090812302ee1d5430d806b08421b1405384a50de2135a011c30b0d0a03d423780470eaa074c01140478542012c0d48421025e1924053807100da202a011c30b0d0a03e43aa861d008e1b1420d84a500ee0ecc01183fc84530a84165830b0ba61f042e187d30e9a1efc11480c5019203540bb817300d6052c30f868f0d360cc4125824f0c36185c262461f86161a143aa81210246108430f44c58d261a4439e85e9096a12ec36286190836012c0d480a684531c5c32282a105960c2c2e987c108de170c3e987bf098a074c0e4869903521d5445c86910d1a1cf411485e90992165a262c7d30e9a1efc262474b894e069418587c108de170c32286c90dd61d2c40284d109ae1a4425a873d0bce15c425d8421107d1a66185812f0256012c45c44c58e2e1bdc364866b0a460b2c18585d30f8211bc2e187c709f213c434883b10b521cf421f85e9093e12ec2628698837b092c27381bc80df0a7c037826e8e9711bc261830b034a1d2a3e3c30b0a4613e41cd83b70eaa012c15282348f8b10b421f47b583b20eb417088d907ad17ce2ff85f30f691f062e181fb0aee0bbc3dec8350bcd1eee06b82de8f73156446447ad8cc619223d3c41b107d000e001867904a51d561b085c305960c2c342873905dd1d2e069812f0256011c025874b094e135c222840907361ce448182ee8e971eec3e887f30e5a1ce60fd87388cab125430a45fd802a004c36e459b8bfe17f43d6416b859619143238819051a1954177859b02da07dc037816a8e93092440b47478096011c1658819051a0bbc2cd873983ee22e239ac5b10b6a1e32346c12d0d1a1a12399c2a10b2d1cbe205863b07851cb62e182ee8b370b2c0fd824905de166c195472b8326030c08e4729869e0204139472786da0d2418a8399121a19fa38fc2b306420e6238ec0c1066d1c46341868e8e1f057447b4709858e0b2430b46f580ae02da199c34905560ae419946e989c20aea199c86d06660262373c2c305e10df616182ee83df09dc139855f002a002c0f74097869e0df2049c093012d1b962e48904802f1d2c00b46e38ea61b9236ec74f0dc51ab63a386dc8d4f1d2435645998eaa1a9a209c41310410e9602183a489830a5c2cc43f5808213021e5c41307950f1e20983c68793104c1e443c388160f0a1e0c40b07810efe20583be87870e741e143c1873a0f021dfc39d077d005600a83f48017002c1fa401380260fd200bc7bd002d1b963e280168dc71f0400b46dd8f4e005a356c7b9002d1a9e3e38016874b0e9400b43ed87da005a30dc6a70c351a8e35386a28ca71a9c32946438d4e190a1f5c6e907d50236374808c80071ba400146678e5a199a354c72d0d59196639986588c271ccc309469f8e661a7a0c5c6a9031519ce35486728cfb1aa433e465f8e5e197a011c72f00451ad639786b48cbb1cd432e46398e6a18e234dc7350d351b1e37a86dc8d731bd435c40a78e3e029a361c71f0e391ade38f87088cc71c7c35b463f8e7218fa24bc739092d06f639c81bc8b5f1cac2d7465f8e5216ba32ec7270b5d151638885448c7f1c3c2a244978dc6125a31ec6e7092d18e6372849687fb1b1c1fe43eb8d860faa0dec6630379062e32f818a8c6b19740c540a78c7e029a30fc63d014d023631c808c8c3318d404640238c3e008a001c6190005186e30d80028b3317c42a385990afd05ae1a1816a91030c6444048b9806e2392310c0dd0c4121be1d088e8831b11b445c4097812e063242fc86f10bd18a601a8628920b)) (q (ReplayFast.packedGroup 6 0x13524d6c99b0f45205e0fd81f7102d26ae111812c935304b406480d50c250b3616682f28f7b170c286850703ea15b43de837c8d371a6c1e849a78e5605ca4d2c6b70d9d268e49282dc9343063c17e499f8a5a1af24cec3ad0399266e2d887a49333148c0ec822c8be315dc2b8883e8a93107428d888a84cb07a4041827b04e6152413243838be20a5c1c1496992d20f5a081c6b907ad02ee05d810291ab14542df857311a924c628a893091af17042b988d692d70c2c4b54303842e0c0a3dac7b508a125f620e84d48d2b1a5434886c70e7a25f241dc83b09a120ce17d82ff06ba03cc41985ea932f20ec21e49898b9e26224cac5770bd5264e214844a93230f4427f881b0d6116262a88588931f03cc0a3498d8ae601442f585cf00e1262e20e84df0aae0eac445886309dd26262e8883e930f12dc038872f07560f424c2c73b0e821cfc37c86b90d8613d41eb8595038e011414c823a930717442f249818e0e1cf42f247a788421e9a414c82909e925fe07d846b11ba16b4226469383b21a4a4bec44d0b4a075a1fec49f094a0ff2381c7030b2925ee20e85270b2925e62ac859092ef203421f47038e0613fa4bac4ff0e161c1c363873d089625ce2d286ca92e3129c4b7c429087e112c4b6c80d0dad25ae06b81cb11c5073606b81cc8c931134324812a91d7069409547b58d8e1c2a16fc82b05bd1d4e0ef82e08583056c19b42b185820ac20c6c18d0c121eca0e6c30d03b207342d585a910fe0b82299c3bf0d521b020e6c1d90f6906360c681cd0ffa14cc3a941cd831a1fc425381a508de034c0e687cf0a6e1d4e3bf85cb861a1cd2298c50109fe07f431d418d8fe2129c0d2846f01a606343bf85330a6e1ff43e781cd883a215c45f418d8a261fc42e5818d0f9e14c43fe852b0fee069423784a701a6073430f86cd0dde134425986d30c4e04ac07984d7025e1b3c40886c910361d4c47585c512d523ae20c804511d60e9c1f08459079523ae26f84f509de088c2c18500839b137c23787d70f861d442cf842b085a10a43f588fd0e161bfc47584f509de076c0e685570aa2202a475c4df076e0ec447583bf0d56184c0e6890291d7140c27f81f911d523f632586f3025623f4268496b88b21faa31dc63b077d25762d385e691530c5448782fb05fa086445445558aaa2572217c42f0862202a166c2cd059e184a365c5c1096e1792329c31705f9086e2868507052a086a2a0c4410d9604b20abc4ef0b5210f205ec32d017a0cac196854102ae194c3624847908e133a42dc46710b525a633186ce92cf119c48c4965878a141c2868117052a0fcc2bf483586c20b2c2fe883511b9258e1658361115a20d42a9496182a224d24afc42d08812576270868c92b705ec0c384d092b30b44271865c85a70b4c216865c86bf0b2c07c835e92af1b042718616920b19644a18905107d255610b850892a70d842f349518ae2179a4a7c37905f925360c0832c92971024207858e9283138c4a04949806a24e441f456f8ade13fa4a3c1c903ee08b239cc2ef0e720bc21afc35f05e1240e43d89030aae1962009c5570aa213b4362861b085a0324220400b8fb2005400580130dc5251602581a3025d1eee16287ba92870da41b3863292830734278493f834e135a112c597044a1084319493d893e134249dc29d0b2a165c14484ed045924de20d84a5099d0fe621f83f90881125e2158151094624dc24b4939873e0e6c22047d18ba624cc3e8812a926f10ac249843e926b10ac24f84b5092d1f462e981870fa124ce0be817f0bd124ae207840d0bc9249e2e984bb0fa108962cb859108360892486c5d306c624162bb85e6920721ec27c83b10cb1197e3bf85b10ef916be32f873c8b13155c360401d803a16243ff85af11d31ff4402c6070f6516be2da85af0e97200c3a3c5f70f6516be3d987a50f1a1d9c3f08609100a0a7415287f108de0b1406b830d0fae1f0c3a881d90a460b8434086890d0e1a2c41c864b0da220442d7886511861d2c43d87eb07620edc3e786c10d8a11f43a3861d0fee06841e28927025520163d2878d0ece1f8430487f108de1e7c16280d7061a1f5c3e1875103b223a417085570d121b4443288048b5f21942e984290b8217f425b843f0b5e17941b28363094a150c41f48e983b2148c17086570d121a1c36888110d862194461887b09e216441d886c109be138c2bb86670411162600e85b10f4616e42c448e58ae616fc2f245898b1223663fd86010f6116263ef87650b121e72465c19302e922c606080ee8b131e2c06b87b10c061fbc23785f510020b1418687d30e9a1efc44a852305c21a0434486871072192c36886f3102201b446183b110ca201414e887b0d8a01c430e81a106ca13542c485ea90f7154427084f0900b0c3417086890c9601b434386c30d0220e429186570fe607d43628821100a03cc09548658856127c21f482185fe0e3418148058342187414385770b2a13242f547f38ae215442c847d186ca17a23e3c045025d1ed627a87010dfe1a2c36882e10b5a22d23aac1a102551d2e238816a806b00dc01a812c822f045c22d474789be15cc2df87118d521c241df82e109fe1bc635b86868d27137c28c84f0831b034c253869303191a6e37c86b28d27191c40688be8d1b0754278465185f60bfc0cb80bf0235192636a86448c6f) (ReplayFast.packedGroup 6 0x206c41c85ed117617aa1e3c7d50e9e085429782fb121e019415e8242822b1f343e9874d060a12dc25d87e9122e045402f8783078e172c3fa43c78ae614544fd8a070dee1bec210881b0e3623541e3863a822b12dc3f484b30faa1d3c18281f5042a08343fa85bf0ae614543ad870510361be438b897313f616440e3878305321ffc1ac811507b31b742ec88ee822b04544fb83db08b20f641224917896e1fa425d84b50f9a1f543a787d30f7e153c2ac85570aa21ffc3c185330d8a0d642e587f511aa1c1c02f8211041a23bc39e86dd0b7e1f543a787d30e9a0454089888301361e8c486861c91df084415981e904f601fc48f405f85661f543a7882d11de1b7402f891c91df22cc4f0889290b324b411e81e10db9190e024878a8b97085429788588a6712dc25a8532878f156414d8590820f0c343c540498b9627fc439830509b2283402489f105fe0bec01f85b10b6627f41e684c30b02177408f8375141214b405989170a1a26c404c82bd125a0f1c059852d06ea0db441689f50afe0fbc1f984b102c60e2c07781728093283450189fd09b2275c2d987ab007225d428d85730b7e107423982eb060a035c477893909be262c1d68049117e26142208991111616542d2842d0816154413f85e5045201c425d84c70c86013408383d70f5a04a2477c51b0ae6107423986cf0cc6204436185950532137c1d683d711de13d2024c7190e36203437c86b500920b6a4ebc9d713f9283e383873d0aa5283650689fd03ea275e50189d710e5283626c8215141716c43fb49d78a42107423985bf0ae61d6c382870b1036203437c86b90e2e222c02485b313ad012626f852101ae0eb449c899107ae230c01d840b009213b60e784ec9403015c48f40278afa08441578a01004e08f2504c5ff0fed281e2ac89fb10c6222a41ec03f1079281602183c694030244034857c923f243c48f809886f708441bd82fa93fb27f45008a038b621e324b2c47d12c9280618689ff8b621dfa4fec11f007a1ea24fdc1dd0ab225ca26cc4d913b31e2c184879c89b3047c26c498589be1cfc4ec898492eb146c2b9897490af0694253885701a623124fcc20f0a11237e00888de900b1b5422545fb8bf620124fbc11508bd27d610a8508883f107c26a48db8a2e137c46d49f387560ebc40549f185fe065c17d49ef8b621ff24b4c3ad083a25a445f49ed8d8e1bfa4f1c55903ba234c4b942db8a420eb436686fb138a0b6c464403f807e010417f492d847a009c1214057856a015c3a5c1e9048900f62d8803d0e951e46304859a807b24b401e87350612105e2d8879e807b21cc4ef892d0b6a16c430389e90f22278c30383050a6e16c420b803d0479278e182853700be091401ec03d0ff91e4630385b1057a0abc1c789e30f2127ae3c6833f0f091e4615e85b1060a1e4417d49e388de0c142d980050fb2026448f82fb042a278a4f4c5b113cf16cc3f049e5874e106402283e2882f181c18285b10ffa1e4401e84168237030c08d49e38fc21ff43f588330fed2786032890e93bf276c2cd49dd86da0d2c17e82fb042217cc15e8099032607ca4edc60910e523de1b085fc906710a42e284b711ee15cc0fa88328be70d2c4d88398807b00f42f9874a807b0c1401e887291ef15cc2e0875b0f0e1c1c079873d05fa0d74453403d8b661eac29b803d0bfe18243ec859b11ee1fdc10a824300ca245247bc7d90a6e00f42df857311ee0d741b6890f133601942a982430e7e27660fa86b70eb523de2b985bf038e0bec17e81f5037e23dc37181e90f0a1d6c2ac87050df225ca47bc0f308de045406187eb096e10a444f86d7105e203439e861f0d961dd42e988f713351ebe3d786070bfe1ff23d7c7af0bf61eca26cc84b125a16d426c85ff06121e7a3d5c7ab13af17fc3f049d586c2154a2cdc59b0fe100f601e80410485274e37589d18daa227a4e7c5c3128618cc4cec4bb0bd125ce26f851509e124b62d88766924b16fc498479180820c143ec878d06121e7c10682110dc6044e487811289b313643c84113822602623c3c4b70ae61d6c38587070d8e1cf44b9844c8eb7137c28a850089b31e1c184875a8227044c17e44bf8a6e019c12244178a6e0f7e03282448237064c08d43a3842e0bfa012c143004a051a1c1c92505c50a561e28879125a115c28684c5007e105c14a84bf09b20fbc04c83e707be01641d1424188e214944ce40b38a5a085448b85b30b6a1af428482ff05f6010c14b8197013202bc0e383830212044403083c7048612340598911029102be11e80af04810e0e10a82fb0b620e0c4cd89cd86da1eca1c1c329042a0bec2968509052e245c35e804305fe065c04c85b50b6616c41c18609071e090c03287750fe2212c16283410ebe0b8c34486d10fc2231c3e7475f81ba03443af49cb842a14b42844997932e133a4bac3bd0b8211a425b89750b4616a41fd450f8a5e0f14287429185220a4c0e249c986860cb24d5c9ab05e5271e0ec82c9018e0b824e2c44109df16a427744ed89da004c215844093871074267495789c2255a4e0c5730a0126fe19082bd055e243c04c8301821a0c024dec10910a126ee088847708b5128625084b5099d26e60a4818f0289199e3338618936f0a0c13f8500936b073c30b49b383b213e24d8c1b5035a0262050c09f0142165a4d7c0a1013a))) (q (q (ReplayFast.packedGroup 6 0x186c35747d983661c7a396c06904751bc61de844a8ccf07fc4984637862a06cc1cc42098cce08222b1c5a511c913062d887d888cf014c3168618889f07a4014827a85d3079c17443e985961cb21dcc1d9060e08c21c2c30707710dce18d823c86e30c1c412434f8ab227ec28a86368667232429086fb0e3610742c74303830a04aa13cc8cf12e507be0ff865683cb085c181813305f50466183879c802b17043c4400b802a0964443834f0232002c13c81e503dd0466156834f110e096400a8011070a158c3f087ff0ffa0ccc47d82730efe071c0df81e50f1a113c1b9837110061ca43cf85c30f3e0c1c291854f02320c940d9860907321fc41ae84c107d21fdc378869287d31424288852b07761f3c1d688c908da107434d41198f3e1d9c08c80d7048213643e786810d0e1b5440886930fee14ac448850d0fd60eec23383e88e530c5c16d444f910e0e142b187b28667003c4438259070a158c19987b287d310a407d844e870b0d3c0078259002a09dc19987b304b2003c00a834f04ee0ccc2d887b0863b0c74457437f81ae1d92005c563001502ee06f80cf114a02ea156c5b30bd900561a78015124509c61f483e10a560f2a0f7c259069e0cd419d8195002a003c44382ad0e5207ba04bc2c311b9005612c800f110e0d3c0428081002a21b41bf833b032a025c1c28291052e09c42a6472984b2003c1a781e10e520cec14881950131158e2b28561002907be13b856303dd1bc616186f111591cb61b0872c91c70fbc47f4887869e057444344ed81ae1d4c27682e091bf035c21f40c981921f122c1c5d1096a17942c184ce91af1994104437386e60cd2467c5730c6d0ece1d683b290d717a414585e484c30dbc13083348cdf2034337485782ba0cda419c31505f9157e28c855e8de31a5c380455f89be171c0ff84d90de2140a005c5630abe002a40bc4a701ba10a4231860e8f4f0c84030813e88f3170c23c472388c620ca1d9c1d5076515ae23687228a670e7429945698ad20fbc2b546a592561a9223cc92b12090a5623c82948f470c2c4d5473986161ce23c3c5c50f0d149e291893a8767149c1d9433d8b8a0cf2397c31305fd1c8e29089688be3103c2f8440988121e9a35ac039102d175e2e4897e892f175c24b43fb8b820fea038c40d00e1008e18480228a671034299464386262772132c47110ad044e006811280130024132442f873e10ba2fec03f10d5176e18689c68adf003c46f40278626009a279c51511ad136618388e2897f175c4b041bd85a206f208ac2b50229116628b88ce81670c6c0594327864e12fa209c5d112690f6601d872e8127023c0494107820e1df2023c7d5008d0f5602184128797010c1e543c980860f2210ec42b085a186c1ea41c3838608721eac6af0d8a0efc2b740238586035c01182f284af095c19a43d389be10a41de8465075a140c1e3c9a508810cf623283bd0852137c28b83ad09ea1bdc37f86d50d721b4422783d3088203cc02280c5028904764dc811c84b7097419d41c5875e077c27a41278b62200a092c4df0a2e13c202fc46108e611a43b288cd0fd1012626c8049020e1df402f8642818f0af41ef405f8fa61d343df87b1023e0c1402f83cd083a148409284b3096e1fa409384fb042a0b6c3d180c70f060acc0e240c78ab2077425d84b50a42107423982c5067e0cf4063858f0b2e15dc151898700e21acc12d83ab0df2138c27940c78e461c6434586f905c613c427c80c709c627ca19ec5d30ab215c4270887b049e18fc37b425b8ab2077429086bb0d661a2c37c82e310f613e406389f2838b12dc3f4811f079a107429084b3024e085441684730faa1d3c2c085dd05fe0f643d185d3058a0f1c36e88b303c2224c1ae890f06ea071402280a9015a091c12d857f0a220eec1ea86b1051a0cc444d814b067a0d0413d87ff0ee6176c0ba43c7842a1f543a781151229049e3ea874f0b021fd41e48539140e27dc0138783056621641068a010db9049602f85dd024a11cc29087410d721074379897d024e0f5c1d687df098616042db860c824b0f1c02f8521083a11cc1e687d50e9e1ec42c08305024a1e0c15983d90f46174c16288e50fea0854477835d121e17ac2fe856d0fd220b408a86dd03c2224c28881c5008a02a405683bb048e0f5435886b5051a1bbc44d8331099e11641a0814b093a05d43b948ef8b020f341ec87a30ba6239446887f487b70eb422043d985661f543a7836d06920e640c781f3066a1894061825901321b7402b82fb042a14e2092c05f0a4210743d88305140e1fd410a81250f460b6e1b682fa824b15640ee8521083a11cc2e982c5067e0b6c4be812507b20b8c1ae86870bd2204448342db8ab21bbc16d863a87b30b143d8830503360694092877305c61ffc343835b0d860e6414c8596878f1ec418288830f46174c17f81f5042a1fd42df857313021d6a08ac1e91251017e3d883050f9a04541e387f50ae614541ed86f713f61e0c02f87e907b20bfc08f83c70fea15cc28a85bf07b61bdc4fd878300be046c3f4845909be07cc3d185d3058a1b2c39d865d085218ee3ef85ed8b6e1ffa22cc3590ffd0f6623583050b7e15cc28a81f50bda1e1c38380f30e7a17942e988830f45017e3fa85bf0faa1d3c02f820d0bda1c1c39e85e50ba61ffc3d1835903e6220c06183d887b7) (ReplayFast.packedGroup 6 0x1fc6418889884cb091c1344169883a099203dc07b02d11f7641f836b0fba21923f2c42d05751f76369868b11c11ede2b0825d04e91e6e1d884448f1f129420d84d686e714b410a83728cdf1a0c33740558c2618ac02a475d8ba212d42f4439f873e0e6c3db88b50eb90b7e06782df081d1db6296878e847f0784107823e8e1f1c3c3b642078f361e5c4ba8792837706ec10347d581be0edc43f87528f8b037c1db8753105611123a9c0df0ea5103e067895e881b103c20685ea8f6b15cc1a7478f841e14323b8c4b708d2270a0b0c33502c20cea3b7c5f11312179a0cac0cf0f8905860ca816082d711b40b5476b83fe24ba177c95d05dd1d8e42f803107c9076e0ed87628c37186c1e04763876e13d2138c41904e11d6623187de8ac7158c22640ed90a203b41d2472f81da1b72059c5a70b4602ca392c8db08d20ef43da470f8ede1dc44ba876a853f06142264235853e08d2279c4b512790f1e21483ad078e13ca332c0dd12e10a3e4ba87dc802f25d400b42058c26199410241b180c206c409f41c3851e070a11ac9af046918c625b87ea88bf129c06e8918883f069c20f440b896e264a0e9c40b03a50ff620a845e82d70eb437c880d03b213d4318816b09c2138c1fe4631875a1be44068631117d03ae07180eb0db91a6e418889e8cff038407386e28c1303cc4e845a181c2039c353455b83c607ac36e40bd929a02f200ac025002a1e3a293c045027d08263c283570ee901e601c8208808708542a040278ab601e41374025804e010c3b28727004a190c3fa85bf0b8e2004293879c804b010c393867f0049167610a85410485149e1bc81111065085e36e821705f500960218727004a180c3ff402580861ffc02180270eca20042e087e9004a11fc3e684770fbe11843f780430e4e18043fd841d004e1d942e1879d0b821fa4088831505aa16741d685210a4e0e442d086ff09ea22543be82150e5d16862cf86b90da20f5c2208045018a04fa293c043004e1d942e1879d0b821fa408888330e4d0c7645e87e8804b010c3f78727004e1d9440085c30f3a0c542e087e9102a26b4088874f05aa167c2d0845b078a1f34419831b0722050c0a38025018a01843be82ff042e1b7407280e10fbe1dcc23684a7068210fc369868b112a0b8a091c1b7035e0262021c727004e17dc3ac831d0e1e13043b184810222116c02183c91066048c18d8063028d0c7601387270bee17fc18e87d509021d9a18ec7270bfe181c3fe87e50bee17fc30386090b66009c40187670fe21eac2e1879f063a149c466877f0f9e0eec0ec8523083a11b41d6869b0e49205608888828ff3018c0a447e58bee17fc3eac8030b821faa3acc325062e1d62257c4af0ee51f2e0a18149021e018404c47c981ce038436e47a1822a0ad444486dc8f331204466477b8ef6118c23687ca8ef71f6c23487c88ed3018c0d881488ec71e842df85c30f311d663b485c30eb10c7610a831c8e8f14b429b83c88e4f21cc3d847258b3a149412944c1898216fc2e087e48e1f1da42df87628a1319fc40044cb8e4a1b721eac51107aa1422257c4ad095e011a020c3130996010416d46438fd217143fa45fd86260bea013c0270bfa2004321867f8bea1ffa321c7b10bfb16c43a385b1004e200a260c7f90b8a1fb2005c4c1001517ce26088668b1713042f94541898226fa265c4c10c85044e260811288e7130448f4417898222a2158c4c105610e56260867e863f1304393431b8982243a14bc4c111010a5626085fc822f1304436409989820262059c81505b900fe3cf85c90fd5009e01387ff004e1ec430180270fde1ffc2608027022e1df42df87f50b821fa42e1879d0b961f342398215016627c417d803f105a0b542cf85a10b6e1f7c06b87d50da61a2c3d882db052a243c43389ad00921fec2948859015e1e0c0e3833f05c50a5626080d70b86009c3ce85bf0fea045c3be82150b821fa42cf85a1007e0bfc4f885cb01e6219c3e683ad0faa150436980450d1622dc11d40b38b86009c3ce81170efa0c4c3d840278b86105c2df8a0b0f5e276c260858105aa047c2e08117052a16cc2ee85b1052e0c6c4e5852d042a02cc293803f063e0bec41689f110ce009c1c58391121e090c496857f015203bc4718176852f045c3bf429589821dec18d899f0a5a08542b78043140a20f405382fb13e2001c14b8099015e01940f882b50485045e08b85ed0b66045a091c39507220bf208bc5bf0996282c26587ab099617042ee8117024616c43f882950fd5048e26582410f51045e06b830d0b42045c09145278a56259208bc46f0986035c2c584cb061a17042e185dd0b3e1a2432586d10c3e237c24e85270b62045c3f545278bfe149a08bc5b108fa1e7c08b87748b1721cc265452784821f3a265c2d5112a1ec43ff86010ff61f7c45287ef08de167c2d080d7061a0b8434486d111be0fe445a86870d86204431186f30c96170c3ce85c10fd216fc3fa87b10fa6167412085230f9a13c443d84cb025603cc35f8821096607d426a858b1331132e237886500da068426585271291045e1e2811f022e21e438780f3003a066c09548ad8a4613c2452c7ff0c061ec2302c6010ff50a56302852b0b660a523eac3ad1169130626087d48d2b12dc34a486388b2218c2c748918df227ea443c421127d209635183468c37)) (q (ReplayFast.packedGroup 6 0x1b9a356c47f0fdd05860db81608a4b170c29244778b8611da002c3150009183604886ac8b37180439344c389861832247c4c3091d12c626184b08823130c20844258986109220ac4c30829137626e859a88f711ec2cd44898912166a26dc4db0b35182e305859a8907120c2cd448b8916166a301c6030b351f5e1e2850c8fa71f4c2d887d6900b0afc42042b586062672154c2b505520262198c3311009095e1a482568dcf06dc41e431186221b9c18d82fc90f314bc033859c90e3085418988a110bb0c6c40e4841864221723f7c3c5085d166e2cd87ee90630b441e747f580c2051a3e5c3670aee23cc1a941a3825e04b40d188b881db03b41e489ba8cab28142864467822e0cda198c81d00c20c6a001c2c501be037406780030caa0cc2116c2a104590e1618c881c85e7043404c425986820b8a0c2c8910e09027e0ff8307058600941798385030a22ac1dc8281013e119a011c1ff09be0c1c161802501ae008c470855f0cae03ec07c86810d0e0efc40d86230d5e26dc1dc804b0c39058615e89088023004412c800b02c11ee60918909022e1c7a049c1170132024c1cc4005800a1fd2254c005095104de00281368e9f00143dc464d800a1932356c005106102be00280ae87bf00141ef4043800a010a091c005024517ce00287ca8b3b00142ce458b800a17ca2a0c0050b15147e002854088e700142394417800a105a158c00505610e5600283948a17001443843f1800a0fc21f6c00507d90c7e002831e8637001418d4297800a0a5a08bc005022d02660028098879f0d0c1e744fb841e142a1fec4bb12661342007c0d111d50036466811108f60ff2002c00f000a00343a786ad0bfe1b8a0e1c4fb0385088e111851e904f27e428f42f185e2147a1b9c3730a3d08fe11f851e8edb1db428f470f89f61c3a1d1c3a30a3d010e021851e8c8713ec321481d91a2147a260c4fb0981085e10b851e8b3f167c28f459d8b3a147a1eac3d50a3d07960f2851e88bb117428f40a7814e147a2e5c5cb0a3d1afe35f851e902b23e428f450f8a1e147a3dec7bd0a3d1316262851e8437086c28f4417882e147a409c9550a3d1af635e851e900f21e428f42198432147a109c2130a3d083e107851e878b0f1428f4215842a147a29dc4fb0a7514a6294851e8a5b14b428f452f8a5e147a295c52b0a3d0fd627d83f4843f13ec10f45118a22147a285c50b0a3d1436286851e8a0f141c28f43cb89f60f2a29cc4fb0a710f2627d83c8900b201c28f47f79046204c4fd4271874e011413847f580ce044437e8869024512a61ac831f0c4a048a0e1c72906da0d240e18334883f10742508771096e12a426a841f033e17c441b8594826f048c09b88688f7305cc1cc81930be51d26033832104891cbe2f888370b211bf623f890a8cd30db419a464d86ae045c12b88268a3f1fdc2d887f485df0d9c17744778ba62102143c0f9033a04aa0ddc6fd0f7104f6253864c82671b3428f40ed80ce11dc18c8111137621dc0768144812f04f4099845a803703ec06b82c3004a1b2436988190daa1a2c313809705e62404170812d02560c0c14387a300360274314808d077a19a40dd4575804a0b142e982ba885f042c22d43cf8ba60cb444d814d029e1d221d7c307079d049640a881d02490eae0ee8345080e0b8c1d583af0d0210bc402456383ea0d4a111c1ed037e0f520ddc223037514162e086d51072158a0fec57503fa1412292c5d312a508b60e8822c8a3f1bbc39743cf89b21a1c40886230a4a076426f855f0a3e0f3c27a4407880e0b8a228c2a5053a20fa1c6c4b708a1095e1b7825683070d9419681830bd10d8e16281dd067e0b72149c293071a08ea142c36306560a142f3488185c61bec2d588ac8dfb1bf4433487f889a112c08081d290db206c41c892500a207d445d48378bca17ac14089888f031e0c2ff8780823b04740a24187830e0df2418c1230e4d02be057886d04791dbe0ef89b48877129424f843b0edd209e41380989043212c39a88848fe30774464479b894a1e6a30ac46f09a1183e27b83b70c29072606b82c50c1d06f60e481f903790c0e0be83028de3219c4b686f087ef1efc3a687d3008e0fdc41f47b7808a20c23b7c3a109e90b46168824b11351cbe23588368baf03ec23584b70d2a23743f885d681cb03943974503807600e4281476b8fd604443b342f1861e23420bdc17b1266169c17842ef907220642bb81fb05dd060641c88190306060444c82f089df0ec42ab84ee843b10a410e446585421192332c0250cc9171e2e3876a88bf118c22f440b88c6102a2cfc52f0f6d08762cf821c8e230094388440d881a1dba0b5c52502d509e628a827888cb146441043c788ca0f1a2cec3130b39218e28d88628f830d9c3e043a18742255a332c4630cc91c962e2872490e7145450342df85920b7a3b5c5190ed5102e2e0840a8f6f11fc47646678b7e199a1e9c5c507a5008e012802286a30d443db46f18b8a1bc20e9c03b03a520562e288da8f4f0c5440a46e7836e1e9a1bec0250dcd0d4e012837c85d30d4c17444438b52110a436c2a90131219e23288c087bf14d415883df0131132e45984ca89df13bc2214851821e051a41ec061029120c620c83e090570e741d084fe8de310a423286f087a7145c1e9466187e61982410c1d50ab209e22adc55b0ef9) (ReplayFast.packedGroup 6 0x22402f86dd0446210a02fc089040e03943f4810d0b160f340e3802b063207a43c1805f100217e43fd85390ab224b40fa812480bf022407280170056071c10380f308c2190c3f4805f0fbe120c4ba87fb0c021ffa044c207002e181c01585f70982122c243846101e603940e383df051e017e1de890113da137c28b8252802f0bf400b81b703d5005e103810d0b160f34072802b063205240168089063602641cc81370afa0b9c02f85390bee22cc00b838c8113039418c8149005a081c086858b02120f34015813700be022436e85391085022609b805f01ca0c640a480c5040e071c015811f0bee022407485ff03c61fb419e87e283c708141e384b70fcd0226103810d0b1603940168109079a0e340f381e307da02221c6c0e5005a081c08485b301e108164ba87ea81131094044890880bf0c640a485f90c0e00ac26080e5005a0314103810d0b16042407983cd0792071c18c82eb04421efc3a687e900be156c36e8801077a1e2c0dc81e1108612dc1c687830a261bc436b86db09be1c943ef86f90d6e03a427881c509fe1dcc29f857b07560b2410243c78ed61bc43f04207863221a40918239028e081c3f483cf09061f7c18c8869024608e409f894f10020314015860b078e1fea1e7c207063221a40918239027e0f34223848e840f118411c8487040e122a11cc0e5063208e4030831b05f1081e4348123063204fc3038653063200ac17f81f5040e1f6c147c28f0fc5081e0628319110626b443b802b040e0f4c3f6420780560f34072802d002e0f3c25384c1018a174c10383bd096e25ba00bc5990b42038400b43cf8e1e1dda103c4a701ca00b41e681c70056047c35387e70fda038c28d82070f110e16424881f0f990cc616883ce8377019c244814681cb03942fa85f70ffd03960728127824e2002072c0e5026f1e440dd40e5826e0cc4106821105e6048c1c283ef00560c6425b83f10b7218042ff878b01ca05c43e487fb0eb21dcc4ba845f0f9a1b24033898f0a090fc609b83310422048c1c283ef00560c643ff87af0e46279a1f7c7e907bf17fc3f54385863204443fa831085e7048c18c86e705e6050a198c3190a3e08ec17ec06103d70c6c14b4137863207ac03381370a3e08ea09bc1eb109a2124015848d000a190c2448067026e118418c81f504220bf4079810d07be1fec3c3850885fb0834214802b0632253c09f880101d61f243c5877308be1b24221857505e3220c4d641eb80560c640f5831b071e018417841eb80560c640f5810d0276162c178c2450b9a088e3ff86010a7107ae18c82fc8377180c3ff417181ca1f7a021c33f13c500ae18c8215008600ac0b8823a805700ac0b8c061082d00ae0218331042a0c6420b809100560bc407181e303d622bc1bc83f08057167429681c7042a0c64457802b03c2088c2b681710b6e167429687fe82e3010c19888790b7a1fec3e687df0f06156419986028057085418c88af070a0de417f8109082e06dc048859d0a5a071c021833103b621e41f8802d005607a437a81490f1a15fc1f783f3084a058c24184db02e21fec3c587cd0fd21f7c3c1877301ba06ea3c6c21507a90fc61f8857f07a91dee3c687850fde1f8200ac0150ef620043b987cd135a1f7c3f485d3096e129c20e88468e63083c3eb445d8fae1174362c1f501e612aa319c8250d8910c6244873081ff10c407f844c8bc302940d584d08a8720e42a183c10d961aac2e786588a87178415d84430a860f0435486c089fb1b943b340a5814a134220fc41f035625f2221c8390daa12dc2d4844b0b4613f436542db80ce12140a440a5814a133a0edc313042a0b6a0afc46702be026206dc0db076e110c0ed44ab804a12aa306c629135218ca188c31b122611ca14ac6fd0222183414a4157901a1be40ab40e381c60424188459981ce03842cc43ff87ce0ffc1f24845822e0cd20a7c14f02a2202a24cc3c509310ee61618025108a0ee23e9c6970d09194e1bc86528ec3018c18d88bc8a0306844024207858a00941a080dd05c61a04344881b10721b4422f843f0ec21f9c2d483250ae61404292805103ea22ec10345c98fa617220d1c7d30345027e3e9809e80471f4c011441f8fa6107a03cc7d300f1006e3e9801a8b131f4c2c444518fa6114241bc7d3106d0f3e3e983ce88771f4c21d480b8fa6202a3eec7d30fb922263e9898887431f4c1d0436b8fa60daa0d5c7d3035508763e9821c89db1f4c27642a78fa60a9a114c7d3045121fe3e989ce90df1f4c4c646b58fa61ad205ec7d3017914c63e9853080271f4c00942258fa6089239cc7d30e7120fe3e98942907b1f4c41f48318fa6240a402c7d312910fae3e983ea8c231f4c30846598fa61962362c7d30d8918763e9861c8c671f4c319408d8fa60232360c7d30d8118663e986188d331f4c34c47f18fa621ba314c7d311710dfe3e9862884670dfc3ef412d8ada1492051c90d124e10741e883d7009e0f62025c6730c4e012c096812f01e6028c11982fe87571f4c1d5472f92961cba2e4c3431061008e28c8022850b172443f401b8612006a0c1c5d3050905f62e9818282f705f40bd416b8fa605aa177c5c305dd081601c82048baf17242eb41818b86060234ac5c10d290cc6190833083fb14740fe438d8b820e323f7c5590fe114d629a8804832306444d046e78642)))) (q (q (q (ReplayFast.packedGroup 6 0x2072054c2150082266c0028767089202a42fb85b50f221ebc159838f072e0af415788031096012423589eb05f2044c2d980ab0fc2127421481c88237137c2d788e481530014296821505f6194412182ff07220c6c08d80a902dd03ee3e1875101f61e7c00d873481f71c8c0ed401b81ae12dc21485c108de175c07d86e50586006c0e583690c921b6c41782e108820fe4276886503521b0c39e84eb0e5d07ae421821e83cf12e414f411182220c54419829500c60c6a0f1c4b710721b5436581510bd6169c2d285430895070627381f9138102d62e18369107e1ad4166402f87ce217c1f280b5005d06fe309883e83770fcc20a41918b621dd20c5c35900d1060e26f83ad076208720bcc6a90b1105c61a483590f4905360a684d682a312d44c1414d8926135209dc49f087904a621e842d0856202a092c68b0df20e0a08ac2a3114504362db85b10fbd03e616a81070ec903be4ec876481db00243ce40e983ba13e2061c865101502e61098840803f06841b480f9030212ec0c540198032007c11840ad859e1f92055c399000a1d3c2c580ef0052232a049c2150a5e03a2044c1f5125e085203bc52f0e6101d625a85d109e621ac05283fd035501a63c0878480430b2c1984009910a002200ac313062100263be8089002a01a43d880770c761ffc2cd87650f16035c106821103ea0c4c3fd8009135a0db41a685410c0617d41cc80930cd21dcc2378801032202ac25380490042098c03a85d904f501d60e3866f0e0a2492010c36d069a0cdc33080c3110500262fa878b058a1fec3b280d7004a083410881f506261d3440085730ba601d41ae860308de012400486dd099602e43f484290d961d0c39d868b101a1974170886507f2216c006c0210fe1002619480d7001a24943c1870d06b20024345877306821eea03ac78b0eca035c03a40778f62005404487650efa22143c585ed0fbe08cc2fe835d06f20db44d687ff0b3601d63fd88010ba61e2c16280250e9a1efc26f85150c0611bc02485530e861cec39f868b101a1be432e86b70ea60b843cd84ed039e116410e40698f620a6400a877d057e0acc3fd87830ffe16e43c587b500e900563d880690b021df4044801501da1f3405685690b6e01da076c31301d70854297881d01d30c4c1bb831b0b1623d2056c77d011201a403b85bb002a1e0c1898765103a076c4d6837910020c6c04d835d0f160094162833f0ffe03a4056868081d31e2c1b180490c0502b62e9828d10720cac196818302fa179c2f48247049e052c2b684b3092a126c2a683f680ef02243be8069002a1e0c0ed89ad015a01da058c6890d0e1b4440889c4815b1f7c16281dd067e08cc46987ee802b0c4c42e858105660c4c10a8091022a0bfc17d8379002a20b436e87a103c2193c05680a9016215fc288845508a603a42ec85670986101426e40e9871609ea00ac1db0626085417d837901221604074852f0ca20ba41ea856d0afe152c2a387ff056616dc1ac82770c06020400a40e985660c4c10a8859048620b417d831b00ca1952034c77d042a1fec2948069056e1ec4189887110b220b407440698efa1fec294821500d20c3c4f882b1047a156c41687b10a5221c4074ca050d7901a63c1877d011217b403440e58ade07c2034c78b004a1fec29482150eca1d343ef82330f620c4c0ed8871057e26b43e68243047a24b440e833f058a11c417f8045038e01a41ae837901e60b8c04d88010d021a242e9828d1072192c196832b025205e4124824f0c3a1c5421385e681c7117c06e887c80ef01dc3ff402f805e0522044c77d000a1ec202fc151029a20f2021c05b0e9500ae1bb8300801b0b14021400580be16c402f8005001a1f3a002c0e50056019c00285370b6612341e5876280bf003418c87cd011206cc02f80e905b5017e044822101ca017c2ad878b0056137c00687cd000a1fa43ef842901c61f240df81e10a6a1e0c3fd89fb0dee03ac1bc836d100215d44d640eb81121f7c07187c9063222ca071c089036600ac00687cd000a1fa4033831901d610c4071831b06f20bdc45088010e461fea071c089001a1f3403380eb021a162c31b835b0ffd022611080e500be156c3c5800d0f9a00143f481c70ee602244d680e30fbe037400b86890da2117c09b40e38442039402f855b0f160b1400687cd005610cc07180c502e206fc0f085350f06010c3fd40e3801a1f3424282f30dce0dd414b408980be00343e680e50632022436e80e3005a12141bd82f281c7039402f80890dba07a43c187730442156c3c5800d0f9a00143f4806700561f7c48880eb026e038c22f88010d9e17e440889fb0ff503ae18c8869024604fa071c00d0f9a00143f487df08520884072805f0ab61e2c015864301e604dc3ac84b708be25b4226408986da03940e08335069a1ffa02fc00d0f9a00143f4806701ca071c18c80e3137a04243c587df10d2048c0dd813f018a03843b9845f0da61a2c1788017858a0962006c0e5038e00ac18c83cd0792005c07681110f4e21a411c8877135a048c0a3813f08c2120423d80c5005a1efc3a687df01d61f2436e84cb0f161dcc4a7831113ee0d741bb8025058a0d0425388010136003425982e30ba612443408689051a20e4368832d0bde11140a685790af60ea441e4017879a00ac18c8207021204342c580170276) (ReplayFast.packedGroup 6 0x1ecc2b9818508ca0d3c19981f50efe0a643e785371081006609387b3064a1f0c3a882cd13d216d44258025003200bc26f85150ae602a405185370e8e1f3c102846d083a0eb4431842f0a9e15442ab80ab008a016c1eb86e30d621acc0dc8839101a1be40a8840f015f071440540ab847200140128433015607a411d81f507ea1d6c10f87050412203446340ab8472001437181e104c60fd4105821f024617cc10380f081531234240820481471ecc1928239008600143cf80a90fd6028c12181eb03ea095c4d6836103f1028e03383c908b610bc09a8131021e1b8c2f981e1041602ba017c7b3000a1e7c11c83250b6a212c296804301461f3c006846d083a0eb429087eb090200bc022806107ae1ac43598839101a231c0c881ff05561b8c4d6812d104d00be11c8043047e00bc12140a3864a08e42968043091a019c420823f005f084c13f86e28033049c3d98325059a27a42da884b0866070c051848d00320a5421484b708c61c8c20b8219036e018c4d6802f0ba60eec33283fb032215b4409867e80330f343bf87510b6a212c08f879f015615cc00c40ab8b6a212c3bf879f060e1ecc192848d0a4602ac34184d9018a03740c881b30ed205240a182ab008a03cc4d683b90ba61a140fa86910fae029c39e856d030502ae3bf879f060e0b0c1e687c30ea21a3c36b803f0fd610a425b846308161f541dd80ab0372086a051c77f0f861d44166812713d216d442587cf02d61c14051879f0cce089a051c2cd024e27a42da884b0ea21f0c3bf87cf02d61acc29183ad08da10741e883bb0e761c6437687b3004a028c3cc8204814710741eb804f023e08644d680a3121a249c16741c38efe049c3d987c30ea20b344f485b510960b544d681c30a561f3c113879f043309dc10c8728844f05ac359852308da0eb420e83d7009e0f4439d86ed0d1e0c1c11385770ae20b6c30e83d904521dc216dc025030e05ec4be4227860e05ac359852308da0eb420e83d70e761c6434781d9004a0ccc4bd81510aa2155c113845106d20d4a0e1c77f0f661d442fd811f0ae614ec0e183cd00321e7a16ac12713d20b343bf87b3064a1d442da884b004a17ec08f85d3058a0b542b9853b079a00643cf8295085212dc08d42958fd61d8414a42d58a461f0c3a880250a561f3c0b5846d083a0eb435986ed0e321cec1eb80a3121a249c02782cf896e107a166c7910f650b2e31084ce858312dc231857308be01040d386c90d9a067c41c86ef0d96229c49b83671111081610287ce857f1cac19d4019860e00620d1c207032102861438189034602841bf428183520284097400b8016064213fc123017d009e15081d1004d06460c88772831306242c8827f05020d4a153c7cb054e165a15cc6b5133109662ea86e88463096411841b7864a123420b81b70ff1086610c812283cb0db40f242b78eba12d4435836a81ff03fc3b342b38d1e0fa200cc519003107ae0f582428047035c2af803b03b2008a066c42d019a10fa0c1c6cb0a4a1e5a099c13312cd04a61db818281ab21ec27c88c309ea155c21d84e3025101a61db80d5118500a601480688087010c034417182e201a2008c01100d10aa6154806885631ee4034423f847e01a2157c81500d10aae3268068853f12a403441c3838601a212bc25700d102be057806884b7096c034429786a201a2005c00b00d10a3e22780688517248c034405780ae01a2141c71f00d109ee1ca806884ef0c7c034427591f601a2139c71300d1099e312806884c7224c034425f84ce2182040c08100d101fe03f806884bb0aac034425984ba01a2129c56100d1020e041806884730acc034423184ee01a2042c08500d1088e2b2806883db099c0f6421f84ea01a2108c27b00d107a60f4806883c30784034420d857201a2103c35700d107fe0d980e10902042c0a141fd8f5e1fea0c2c185124907e65078924812b0c8404a81af0be5021e1a6825f1089010625384b7008100a6139832106a612ac1ae80f30fb21c7c0db808700b600a40a241f1847608f4033853883130a241458352830f06240c341c984e601a20d8c5cf12a102fe0a380bf029100660ff85c703b21c3434586970ce6136400c809e82f306ac3c7412182f20f0a089c2a112f104462ac873281ff16c43b240fb8b2e0a0c2c740f78a3a15cc20e8421083612dc25d853109ca01c429981fc81cb1f3408887e88157170c20580ff0c3500fe23e83c50a56201c362850c801b1f3c30387fd083a1124502876d096e11a4191800d007e1e7c21984290a420eb44cb849d094e1dd4055880d0df2219c06280f701f606cc4d380e481f71d9c06b812081ef0d541ab877a81cb06cc23481b1027e011402d83d70dc61ac441c88f7135a045c1a582c08157129c3ba84690dae1acc44f84fd07ae03cc0d9867f0a4d02a622483cb0c0e1e442fb87af100625d43e785370b661f84054848d00ce00bc1f383ff082102a6006879f0ece00f407d8835133500360068775000a1d9c39a87910bee11ac0d28803096e16cc3f084a7008320ec22f400d800a1d9c3a88041133602a42e285f70f221ebc401846b0ba612dc4ba88e50f9e1d0c39d8741007a16cc34586c70de61f8444f8937085203dc39a880d058a035c45a865d05c2219400640a9800a1124296821501520d541ab80ab06e624b407240ab8712)) (q (ReplayFast.packedGroup 6 0x39e29180df84361df206cc0ff10960f3411081270e4e05340b781e30a5e023c0ee8025017a001400381b300ce1d343ff87df01da1fa43ac81b708520b0c25b816701b20b8c07381d081b3049c25b81dd004a02f42ac80c5019e037c09f80f30e56227c0b986d70daa20bc24e86f901b21bac39e80750561078e42581dd004a049c05e855910e615cc26f89730f6a108420d86f705361b5440d883911aa140c415815110de06f41df84b70d9620dc2d2836903ce03b423187aa837b1aac35786590c3a173c25d88e482df1c9c110814d017a144c28a808f01fe02f428a85130442212c0ee8025024e0f343938559000a001c0d980670ffe1f7c07687e9036e0b0c25b84630852059c0de816f03a20b64073c0e7027e03cc395889f02e61b5c24e897681cf1c9c0d9888f01ce097c15e820682df118c01282e3018a04fc079872b113e05cc0b786df0daa1274035867d0dd6133c2c6826e837b118c42581dd004a156441182e103a2031409f80f30e560afc44f817302de091c36f86d5093a01ac33e86eb099e1634135416788c612dc3df872703661a0434486d50de6102c44f8937077603cc0f1813f0ada13ec145408f878a03fc22487271092023c033876282af20e440c847703321a12010c021024d0366252855d02ad032e0fa802a805b077434980cb005a1c02065c0cb01b20b1409385d3068a077434986f70e020a340de867d02ce185c03782490b920d9430c420d80c6105a05ec2ab0b622362056c28d1032212c16181dd004a049c4d681d10ba60d84342832d017a02b4168835f0c1d057e0d1820d04f609740ac815f04e205ba0b0c08102c1053613688550ead04ae036879b10ca201431487a310f503e609580f50c52185c1408421029a1622064c4a703b208843df874d0eca03e43fd879d08de148c16184d90cde07343e286890d0e191c33683b10da2204414389450192219443d845105710b3e3ce80230ec90b3625380dd0a3213641d7855f0d021a24343803b10321b44311881101b6027a158c3a109e101a6237851509be2384344868703961b44408879b10ca21ec03487110d810aae47487fe85531de40028794852b0d140ee805f052a038c23e87ea852b070c3e7426d8642214a061c4a701a603340614185909603b4077823311c1049e3938127030a1ffa0b3c26d02ce0cba0f5c88d03d50a4e1bf860c8517039c07086dc81f70f64354858901f509fe4ad84b9113d055e1d8815684ef0eb423686d30e0204ec2c4876f005e037c06a427181061b7212dc22101da0c9c3c942118422087c040808307ea1cb211dc6c30221088e0948444843b05d445880a8824b049444f421b800e1d5a092c6df024a1b5a10cc2570131084e1e28499080612c2105c23906260e62104c35d0aa6024a0bcc35d0636026c0bc840c810b088c042416382ba058c0da846682c7095c0ae8175040d028e0d980a9027e05bc0518162840f119c0ac8098824706d404c40b78ff614843e6405980b2108c05b40b98172048a0edc1a30102020c08b828b0dc6056c233405f858a0b0c3d281db0f3d00861b08021076a017a0ffc8090df6268a0f7c061017d07464d6833f109507163e383e28387077406e88c5068a21f20e0c5b9109506ee0ae81f282eb02040ba41b98d06203444e82e0833312cc07986be8323076444b89b282cb116c0cc819281a3056c12d405d80ba039c0a440b18ab2077405888e0810b021410840a181a20282078c16501e105be0b7819082eb05d40c8417382e606420d6c1ad0321020604081908107020c0c8407d80fa0642073c0e7032106d60da8190836706cc0c841b786b60642070c0e103210216042819082bb05740c8415982b206420adc15b032106be2ee83868327177420a41278bea049a0c2c5f7024d017e1a1805e813f076404f41838b52087200dc309003500861a1802081ef16fc07b411b8b7e046a05dc239056100de01b80ba8083118c020417b8b8605ea013c345004d008e12080228223148c08841138a46044a0c0c5bf038104ee215813a827b11bc09e4177871e0a4a048c3690301021e048808680570c5401540078bee001a0a1c5b5110904c628e879d0fbe212c06e8130826b17d44ea812682630b0c08c81d1054207ba047c449079a019c1c2884f0e92162c0d78850807300dc01c84ab0e8901fe04782a900fe07a4108412d8802109208ec84b0f3a2764407410f88be231c1c240ab90ae0642054c1770321029e3b280f908de003a051c4ad0321017e19589c90492017a04ec67d0dbd016e04e81aa806316a42748440805f0eb417184070d1216a436883da800f17ec00381fc805b1a2c00b40078b62001a00cc067108208fc109827f0a15001e09382cd13d216d442580250bf61f0c00c855903ba00bc003877f07660a8429187cf091a14ac01687eb006215b4053850703ea0eec20586df0dae1b6c33986f90d8608bc0748271022100c623184b70a460ecc08987170e42078c3798936805b0f1440384c508ae043c0dd4007805e16d442581dd0ab214b400387cf08da10741d685210fde0ccc37f856d0d720f441dd8506800f1ecc002879f064a212c012848d00ce001c1c78393072e162c0a3819301e6043c19b87eb135a12dc231869b11ed001e033848d0a5a097c1938007005a00c42cf811c805f16d442581dd0ab2) (ReplayFast.packedGroup 6 0xf42d882950ece1fac0d2846f11f900b601080310e4e00b441081270b7e02f428a84df0ae60f342ac81dd068a27ec43987b50dee1bfc210841b0536206c41c86d10a0623544158151037a0efc22f86cb0ef20aa401e80b2805b00c4016884b0b6a0082016c1270b7e02f428a84df0ae60d144fd86f71036140c415807c80431ffc2dc82ad0062212c1a280bd006a0a840ea87ff0e9a1efc1e687270ab21f7c06e80b10cf609a41238087005a00843ce80ad079a00c43df874d01ba008405e855903aa0d1415080b10cf609bc039826900de009c34e81270ba60b1400b8249049e092c2e486810d121a1c345814f06ca1b443118079107a18744cc842b0946125c31e86e1061a12f423a4021817a15640ea8345054202c433d826f00e609a403780270d3a148c093830706e20b0c32b80b303221a0434381fb03ee2064311881111e2155401082550cee19e433a862d0c2e02341f5883f00a603f40a9819d030e18d2016c0bd054207542ac884b068a1f7c06e80b10cf609a4123874d0f7e1c9c098802d015b26b41a68668810f02f401a82a103aa1564018834501ba02c433d8269048e148c3ff874d0f7e049c39380ad0f6a26b4043834d0cd21e72058c809110102b606e8025058a005c3408687051a20e425f86c302fa2434112408781ba0d14291858105d60c1c16180c9102e21243f483c502dd00d62f6803480fb049c05e82c310e61ed44fd87f70842106c14d86f7103620e449282ed10dd00d63ff85b90069018e1e28157007311bc0d284a701a6191436486eb025e11144f2813c806b1ffc39386030efa02f44258031068a03b416181dd0fbe03741718687102227ec297812701c61fa4047804910961f7c0318038806300c44ef803480bb180c39340358e4e1ffc3018031855a050c0184033811621fa018c3cd006600c403e89e9006202f409380330092212c0ee80250ab211bc06b803900ba11940e6839b076202b417085a70b5622b437b87010dfe1bec41c86270da21c6c15a806d006a21942f8811280bb212c01980bd024e0124018803901ae11bc1e6807d03ba1c9c0f1805c8073035c23781dd024e02f42ac82eb11c202c434086890d0e0e6c40c88390c961b4440886c30072021a03ec0bd024e012408f884b03ba1c9c2ac87bf0e9a1ffc3ef8233036e11bc03e8093054207341db83b1013a1e7405682e505c2176c0e885ab058e0db419b88ad02961bdc37d84130e361fcc40540ad83ba156434486870da2188c40886c310ca08b44a0811310620a2446b409d88de07341db80250586136432b86810d121a1c0fd81f71032192c36888110256068434c40938fbe11bc08f884b04661d343df80bd024e01240ee855901da00240c286810d121a1c40c88390c961b4440886c3010f21942788281031220c42d1887e80fb1d343df81dd024e02f42b9846500d203b2018c03300c61eac093884b006602f428a806300fa148c02481dd0e4e035c018805d80ba27fc2d88631004a0c8c2d8805f0f3e1fac170821501261a0430482f880bb16c43cf85cb0efd00c6425803301ae049c05e851500c601f42898049023e07742ac82eb11c21a0434486870396206441c864b0da21bcc40886c300721e6c0188865073e02b4194805d0966021c04bc5b10fd5021e23e845c80fb11bc3d54063817a14542918513024e012408f884b03ba0f342ac87bf0e9a1f7c11980ed001206143be801b08de1a04344868710121fa440c88390c961b4437988110d860f143cd803102ae13dc1d383b700ba018c03e8593083213240e2405d88de009402e80870b0a10842f285eb0b9e0d9c1b487dc810f11bc432859309aa15dc2b881a90a0101f62b685e30ac6143a031c4bb08de0a6c151858700e20a4c444824d0a890176151858d0b0e13540d08836806703fc05e81270e4e03641e680e702ce037c15081ed109607740128559000e06cc3df874d0ffe1f7c02e87e9096e1d64031879d062a021c106813f01e6042444f86d70df2025c27c81d1074e0db410b841700fa00ca04bc315036604fc079889f0dbe19f40db809704ca19a204bc1b7036604fc05180f300d6227c04e826e810f0c5442581dd004a031414581e507460744079812480c710a409384b7017a0a840ee830705861f5403180cf010e23c44a386130d5618ac1e0805308161b6411a40878852049c25b866b0cda19c436a82ef0df21bcc142843b0149018e161830703ba136432b86810d121a1c0fd86d50de6188c11a828480bb1c9c0db81b3000e02f4150884b03ba0f3422483c508fe1ab407281190f3a0b0c0b781d1012e017436e8087040e018c0a480c509b2195c34381f50d8614442b68112812f02f4093884b078a11fc3938007079a06cc22480e502321e740b781d1058606dc3ef874d0f7e077404b8193093a12bc29e8139028203a407987c504c2081c04d81110dee1bfc40c86d106fa065405a4111824e02f42ac868d09f2168c1d383b10f820f8403884190596044209cc47f0272116a074c2c308fe06cc09380bd0ab205040798261040e026c0f380e90dee1c0440c868b06fa13643a980cf0169079e1d3843907c2136420c823b0d0d064e23f83c5024e05cc0ac815d0326115a04bc3c5012d05be16182a103ba15641b8819103fe1a1c1d3871b0c4604443db88f082cf049c05e846503c5))) (q (q (ReplayFast.packedGroup 6 0xc2416180690f8a073c01a4019824e15cc3b2846f00421ffc0c5800901da1d343df8143109603bc06b82c300d2071c0ef81cf010a000c00c89ac806b129c01a861f088a219400981290e1a206c31386970e2e028201ac51509be1b2436986cf0d9a206c31386c30dde080c07c4003824e15cc28a84df0b86174c29280030e761cfc252865d0d6e060a014c18b010a006614b84af000b058c0234003824e15cc28a84df0b86174c292873b0e7e203432e86b70445000632f8031006a049c3938005004208e401483cd0032050c425826d075a00043d7802d0a5a10742d880430f3e00343f584810006037425388c70ad61b3402286ef0076135c371819b017d000e2408021047214b402185b1000a049c0d181b3073200f41dd83d10d6220e400189ad055e045c0f786e28007149423b856d0966209c48d86e2800300a41d68035079a00640a1884b024e1c9c13687bf01da1ffc30081fd016e107400084a7118e1b3c36686630d861bbc1e888870ee2128426b84cf078605fc07d4001883a049c1e687270c0202dc010818b075a08e40d9839906ba000c4d680010ba61fa424781d700a61d040228102800706cc157811706de0a2c04080bb025a02a2000c0210472062c0d9839906ba107409383cd0c0202dc3a687bf075a050c4258025135a017402283d70d621acc1468839101a1be449384770eba06c4486840f000600040e780d48007103c09385d30042000c3cd88c303be202a02ec1b3031600ec145813f0146042c138405383660524145803b841e098a01ac03100520f341e4851709be049c39380050032050c425802504da0eb401a87af083a15cc43189910aae154401d839d0b621e7c1028481085e014c25388c70d921b3440d86ef0406221c03884ce80a7049c2b9841d10c6153c01082390286212c0d181b307320d7402889ad022e020403f82750dc5014626f83ad004a145c0938573083a26441ce803b10c615442ab85d303f21494100873b101a1be4169813b015d00f6240842f0042049c02186e303c2002c148845b032e06ba01ac029075a145c26f8727004208e41e680190286212c13680ed0ffe166c0fe8539083a00d406e84a7118e15ac3678045102220a201ac18b000a08e40d9839903d6011403083d7022e1ac44d68839026900a632f803d0042050c42580310052049c3938239006a0064012826d023e019c297800700862104047823f017203b43ff81f50fd21b74161818b096e0e641ae805101e6040409f80e10082117c33281a70d92074c41c899480a31a5417a4029807a049c3938005004208e401a8143109609b40338029091a21243df874d01da1ffc21484b705820b0c0c5811b0366174c1cc89ad03d6045c1ee81608053019c0938727000a008411c80350286212c136805301ba00a42d88537064e1d443e1879f0086217c0e382c100ba0f2a014c1270e4e09b402984a70042050c42580dd047200d42c080190f7e1d3407682c10fd201740e381df039e07c40fa89250e0a1c2c383880d0de61cf447380cd110e06fc0284019803211b40184019806200f4393811f08c6197c00c852f000e023c3f4401988c600f4230814310961c9c136805301ba129c393826d08c2014c00c80350052017404b87e88053001401082390b0211840a1884b024e071c193825b03e21ffc0fa83f50316249410f81c90e1a206c2a7806b0d2e196c38b802911160b5c266816c80bb019c093872704da014c01080350ae600640a1884b004a01742a7806f0a6e03b43ff818b00e626b403c80950dce086203cc239051e03c438e8391017d01ce00b87370a4901be03381270e4e001401082390286212c02181eb1082217c42181f507ea0e94492810b0e1a051434580c1002e26b40b8833880bb137c093857312e609e437b86fb103620e438d88d51056140c4db815111160efc20d84210379014e3938005004208e409381a303660a0c01e80670292051c0f581970a6e0a2c0f08177001606ba00cc021006a09b408f85130a2a037c11c8043003200b43e6403d8f521f3201ac1fd0c020aaa013c52f0fad008639380270f2200842d980268043008405e8035076600c608687e0804300842da80268043009c2d980270e4e1e444258035007a02f4093841d10e61c9c0108027005a07742ac87c30fc21dfc00683ad0fde0ccc23686ff0df615dc2b886b90da21bcc38d83d102760454018403d8b62009a01ac02700421ea2016c5210f51009e15687df004e1ffc01087cd017a0ecc02e40278ffe01740a187df00421f3423680bd083a049c0768027075a160405b87bf0e4e1564425809303ba1fbc161814d0eca0ccc37f86fb038606cc2b685770ae21ae436886f30e360f441eb813b022a0eec022802d091e1124018c3c307b21aac25d89370cb100b63be81490516083c28840278ffe02f409387df0ab200843e684590e4e1bec38d85490c05008601085b300421c9c3c8802113d2208401884a70042049c39380bd005a001c29182a103aa15641a280dd01621bbc38d867b0b2204543f980270aee16c43a887c30ece01c40d28614805b00843938791004200c40938727005a001c01a85b10fc21dfc3b3879f094e034c0d285cb02661faa01ac0210b6a0084393802d000e00c442581dd068a0b0c3af82e30d121eac003875f13fe1b4422f84a7000e) (ReplayFast.packedGroup 6 0x1d4c17080cf0875006618a80250022049c336873b121a249c00c839906ba0c6c04d840c8033008414c827b0196266200ac011086600043b281270e4e1ffc001879d0c021fec2918021053e26b42e98143109600943a687bf002a11b41d6841d02d61acc376873b07ae0ff426b890d009e06aa00ac011086600043b281270e4e1ffc001879d0c021fec29180210286212c14f89ad058a174c18a8025112a062c3e680090d061be417080c5086e197426f820d0146020420b40098eca10cc3938011001200363ac80e480131ffc3b28021024e1c9c14f89ad0286212c01280110e76249c30087fb121a1bb418a874d0f7e01d42f08179096e0c72001c7270ffe1814010814310960b0c3b2812708661c9c0d98011000222543ff818b0e9a1efc29180130006127400489ad12c6003434186f909b2033c3a9843a801b049c39d800d08ed0026005828b0011000e008843300021efc3a680210286212c0098523058622543ff81270e4e000c3ac87e9002a1a0c37c875309b20b740678437087226cc27a85570b46138c1d086170c2612d431c86a10c820d1c23b81550e8604143e940158f9a1d940d980210316049c382873b0cce1ab40068477135a002c14586dd0012057c04184af04a608c2009c011024e05ac11387050ccd000e0a1884b05861f1400884330002148c44a874d024e000c16e86810d121a1c40c883905de1bcc311809f001a13440bd85e08007050c42582c30f8a004421980010a46009444a874d0f7e049c009880d0df219bc0ca80d5086e0ec400a85d100050056093801100421f0432e84e30742185c25a86a10c720d1c23b81550e821bcc2f040138286212c16187c5002210cc0008523004a1d343df81270d1e19b4376873b013e01d4006893709a20294001817b0f8206aa006c7cd0eca004409384b3096e1fa41c2800c802304dc393400f8a46049c27886fb0e361bdc012883905760b1c164880b0ae21a92006c3c508ad002605481730106056c0ae80110db900160b284568007008409385cf0ba618ca000c65f0002049c3938021047200142da87af0646212c001852d0b621d443e187e10ece017c237804901ae00243e7802d001a0eb420e8169001e0f5c1e880450786091412186ab038e07d410a869f005e06e43cf82b3068d003e06b86bb003e1aca004c0050f5e049c01085b50002212c3938323000616c43b380490fc21f0c3a8852d001e006c00487eb135a0f1423e821304ae00fc40c80390346081c0ed81b500ae0872007c3230b6203ac3cf4009824e174c2da80490b621f0c3a8852d00360d843f583c50f79000e01080050b6a212c01281270f5e1c9c1918239000214542b985b10ea21f0c3f0876708de012406b8003034a129c0208169031a1fac3e7803508fa1e7c47e80150e1601940448242800700842da884b0ece035c093804908de1f0c3a885730a2a1c9c19182390346000c1e683ad083a218c10285570aa200243cf800f002626b44e6837b041606d4239401388de009409382c5004e249c486803a801f01340d4802880131074093857310c6153c1e680d708de008417582c3007a010c10881c700a9000e01081a30b6a212c19180030f3e00244d689cd06f6220c105818f024500263e780d7024e16d4024846f0f861d442b9851509be00942e982c500121cec39f80270cba1adc1d884350a2a1f1433781cf0305002609385d30042068c36582090fd6082c0da801480071f3c29b80210b6a212c06b8127009211bc3e187510ae60c8c11c82eb058601a40e381df039e08f4063800307ea21144d64005824e1c9c010823900021efc3a687df01da00243ff876508de006430081fd001e0eb429081690286212c07780d70586004c24e849f094a009c02889ad000a071c0178055068e15c402940058316021414b800480ab1484010802f06660d1c2a880538d4608a2028c41d0b86249c29284770be2131c0268029825e1eb41eb402781ae1d0c39d801f8d16203437c84ed1389004e093801b01ae107429083ad08de170c01088bf0ad61b2436986cf0d9a013440c8839003e198c36186ef054e0f442c18120801f07043e6852f024e1c9c30081fd0fbe00043b2846f01da1d343df830901ae0b0c00d87e9078a009c253806300721f1401481cf001e1e6c00985710185003e0d283090da61b3431386ef001e04bc44380f500a9004e09385c3107205440e78309058611bc25387c501ae008430f879b019a239c00985a901861dbc2f3863f0cee0d9c1284029894e069406b830908de19bc32386ed001e0664268402781da00043b287df024e1c9c30081fd0e9a1efc00d87e900ee14bc010818b005226b4013805103d21b740ad80d108ce12bc0da817480a3062c11c8085018e0a5c0238117015500a607680010eca1f7c3a681270f7e006c3f483c50612174c1b087bc804f008411c8029046e009a00cc7df00021d9423787ff001203b43a687bf024e00842cd81fd0a2a15cc00c83ad083a05a443181430aa2212c07780d7058600f411486a300860d1c08e82df0d1609da021c12706c2014201ec1270ae6107443185510aae0eb428a84df08de170c222856b0d921b4c026881b1072007c101803b82a220f200cc1270ffe166c0fe857300421c9c000876501da1f7c3a687bf047200644108035894e034c0d2851508de)) (q (ReplayFast.packedGroup 5 0x2639387ff0c0a208400884330002148c001879d0616049c2e1846f023e1d343df81d904660904167896b058602740e684d90f9a1fa414e82a507620edc002c6810d121a1c40c864b1022055c39c887b06061f72001c0210286212c00180dd0022129c2198001112a1d943df87ff024e1c9c0028315053e26b42cd85d3002e1fec34086890d0e148c36a84bf0da2204441888bf0d5621b400f40058042050c425800301ba00442538433000222543a687bf0ffe049c393879d0232136430086810d121a1c3fd82ef07021b4437988110d86148c06d887b09de00142e886110c5e0024045819f012201ea004c1270ba2148c008888908a210240d385950bbe134a002c7ff0286212c00884330002046400187bf01ba1e7426c86810d121b440938727059a18043fd8523094e1a1c40884ef112a21ec3a680130f9a117c3f483c50eca043c37982ef1072001441880330022049c23c8409034e248426940058022049c248800480071d9409384330e4e00840a1884b004a004400088950ffe1d343df8003060a046414f8601135a1fec2e982c50a46002437c816b10f61f3400a800d093e129411488310d56006c3a0873f0d8e1adc00f84df003213d200fc765024e1c9c00880e50782102a00dc523024e174c3b28143109600943a687bf00222434493861d08a2102404d841709be15cc47285330e0500560d987590fd21d8437e400d8042050c4258011086600043a687bf001205ac3b287270ffe000c08c829f135a0c1c012800d0e821b1c37980e504fe005200cc523024e137c0c081290cb9005640681270ba600940088429096e227c4ac8037087d003601081431096004421980010e9a1efc004816b024e1ffc3b287270006046414f89ad0c021fec1838025121a249c072880d024e174c0128011085212dc4ac843f0bc200dc4e94009802210cc0008765024e1c9c3ff80210286212c00181190c021fec291829f135a00943a687bf0d661c6439d89270012127c252800d08da0eb420e83d70456013c2f8897a801b1d9421987270286212c00880010006046400680110012129424f87ff0eca008409384330e4e050c42580010006046414f89ad004a1cec49386010ff6243438c86ed0cda148c18281b3112a062c3a687bf02f20e6414c827b0fe600ac41e81f5045e039425b89ae80131ffc3b28021024e10cc393814310960044000800302320a7c4d680250e76249c30087fb121a1bb435985230e9a002423683ad083a135c02d83d680071d9421987270366004400080210286225442587ff03161d343df80030f3a0a7c30089ad0ff60b142918015093e129400c86830df2) (q (ReplayFast.packedGroup 4 0xc3406b81270e4e00142ff87c30ea20c5c17581d9135a1ca444181f501e6002c00684e10b9e154443d800f0e0216b443a400d861a1b0438482e10cae1a24228864b0ea9002e00280110866000400185b51096001c18680d708de049c39385ff0ea20c5c175852303b200942e8849f10ca19bc36986470e76012c15a82b6800b000c00385b100090026486892700da219443d883c800b004423784330002148c00185b5109607341db83b10736090418680d7024e076401287510f3e1f3c4b580230586027426c87eb053a0a940024007800616c40018727000e1d9a001c7ff0e4e18144108011000600240b487cd086600040d280d3094e049c09987e908de047c3a687bf04420764186866f0e0a191c37680a7027a134407984b301ee1afa004c7270ffe18140018011086600041108021024e1c9c3ff80090b72041c237811f109608cc44a82410f9a002c4d682c505c21a24325806d004a1a0441c87d10da2148c0e6800d076210d424e849f003a06b40da809904fa0964402400d802210cc00085230012000c237811f0ffe049c3938021004a07641198241039a19bc3e683b10c8e1cec036800b135a0b143e8890d05c21a2434386d11022219443d88048017062c133800b03e60db40dd815b02b2081c13986dd04f602040da8059008d) (ReplayFast.packedGroup 2 0x82ad0061000600185fb13de004421980010a46049c00185b51096076401287270bfe1d443e1800708de035c18681cd0762001416282e10d021a2434388390c961b444088008800b0044003846f0866000429180030b6a212c0e683b70762))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h60 h62 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4166 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,Z932,(R u101 Z1933 101),(R u128 Z3305 128)⟩,⟨Z287,(R u7 Z1137 7),Z2259,Z3563⟩,⟨Z512,(R Z1392 u123 123),Z2616,Z3783⟩,⟨(R u7 Z716 7),Z1595,Z2859,(R Z4002 u32 32)⟩⟩,⟨⟨(R u1 Z45 1),Z970,Z2031,Z3333⟩,⟨(R u7 Z341 7),Z1195,Z2333,Z3601⟩,⟨Z547,Z1437,(R u50 Z2659 50),Z3831⟩,⟨Z765,(R u37 (R u1 Z1678 1) 37),(R u57 Z2922 57),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1020,(R Z2141 u58 58),Z3424⟩,⟨(R u65 Z418 65),Z1227,Z2432,Z3665⟩,⟨Z594,Z1506,(R u37 Z2710 37),Z3885⟩,⟨(R u65 Z843 65),Z1788,(R u57 Z3011 57),(R Z4098 u60 60)⟩⟩,⟨⟨Z184,Z1064,Z2223,Z3469⟩,⟨Z467,(R Z1312 u58 58),(R u57 (R u50 Z2493 50) 57),Z3732⟩,⟨(R Z647 u69 69),Z1566,Z2788,Z3952⟩,⟨Z891,Z1866,Z3226,(R Z4138 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z943,(R u37 (R u7 Z1962 7) 37),(R u128 Z3309 128)⟩,⟨(R Z298 u69 69),(R u7 Z1148 7),Z2267,Z3569⟩,⟨Z522,Z1397,(R (R Z2642 u113 113) u123 123),Z3789⟩,⟨(R u7 Z725 7),Z1634,Z2869,Z4026⟩⟩,⟨⟨(R u65 Z66 65),Z986,(R u57 Z2067 57),Z3351⟩,⟨(R u71 Z361 71),Z1209,Z2344,Z3620⟩,⟨Z568,Z1447,Z2680,Z3837⟩,⟨Z776,Z1723,(R u57 Z2926 57),(R Z4067 u32 32)⟩⟩,⟨⟨Z156,Z1025,Z2170,Z3436⟩,⟨Z444,(R u57 Z1245 57),Z2444,Z3707⟩,⟨Z598,Z1528,(R u101 Z2736 101),Z3924⟩,⟨Z865,Z1814,(R u57 Z3015 57),Z4105⟩⟩,⟨⟨Z189,Z1098,Z2228,Z3505⟩,⟨Z479,(R Z1335 u89 89),(R u50 Z2544 50),Z3756⟩,⟨Z674,Z1572,(R Z2801 u114 114),Z3959⟩,⟨Z902,Z1870,(R Z3234 u64 64),(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z948,(R u101 (R u71 Z1988 71) 101),Z3318⟩,⟨(R u71 Z321 71),(R u71 Z1169 71),Z2276,Z3575⟩,⟨Z529,Z1423,(R (R Z2646 u113 113) u123 123),Z3805⟩,⟨(R u71 Z739 71),(R u128 Z1642 128),(R Z2881 u64 64),(R Z4035 u32 32)⟩⟩,⟨⟨(R u65 Z71 65),Z994,(R u57 Z2080 57),Z3382⟩,⟨(R u71 Z367 71),Z1215,Z2376,Z3652⟩,⟨Z574,Z1473,Z2690,Z3866⟩,⟨Z795,(R u50 Z1729 50),(R u122 (R u121 Z2973 121) 122),(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨Z161,(R Z1044 u5 5),Z2195,Z3446⟩,⟨Z452,(R u57 Z1253 57),(R Z2458 u64 64),Z3713⟩,⟨Z609,Z1535,(R u50 Z2754 50),(R Z3935 u62 62)⟩,⟨Z875,Z1839,(R u57 Z3117 57),Z4118⟩⟩,⟨⟨Z263,Z1121,Z2238,Z3514⟩,⟨Z491,Z1364,(R (R u50 Z2563 50) u58 58),Z3761⟩,⟨Z700,Z1582,Z2808,Z3976⟩,⟨(R Z915 u114 114),(R u101 Z1899 101),(R u128 Z3246 128),(R Z4151 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z961,Z2011,Z3325⟩,⟨(R u71 (R Z333 u69 69) 71),Z1182,(R u101 Z2304 101),Z3589⟩,⟨Z540,Z1428,(R u50 Z2651 50),Z3827⟩,⟨(R u71 Z749 71),Z1653,(R u128 Z2887 128),Z4045⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z999,Z2132,Z3388⟩,⟨Z387,Z1222,Z2389,Z3658⟩,⟨Z580,(R Z1497 u125 125),(R Z2694 u114 114),Z3881⟩,⟨Z811,(R Z1763 u114 114),(R u122 (R u121 Z2979 121) 122),Z4088⟩⟩,⟨⟨Z180,Z1054,(R (R Z2219 u105 105) u123 123),Z3456⟩,⟨Z457,Z1300,(R u128 Z2469 128),Z3719⟩,⟨Z628,Z1541,(R u50 Z2766 50),Z3943⟩,⟨(R u50 Z879 50),Z1852,(R u128 (R u122 Z3195 122) 128),(R Z4129 u62 62)⟩⟩,⟨⟨Z267,Z1127,Z2254,Z3524⟩,⟨Z499,(R Z1388 u89 89),(R (R u50 Z2567 50) u58 58),Z3776⟩,⟨(R u7 Z707 7),Z1586,Z2817,Z3990⟩,⟨Z921,(R u37 Z1910 37),(R u128 Z3299 128),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4167 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,(R u101 Z1936 101),(R u128 Z3306 128)⟩,⟨Z290,(R u7 Z1139 7),Z2262,Z3564⟩,⟨Z514,(R (R Z1393 u89 89) u123 123),Z2618,Z3784⟩,⟨(R u7 Z720 7),Z1603,Z2862,(R Z4014 u60 60)⟩⟩,⟨⟨Z61,Z973,Z2050,Z3335⟩,⟨(R u7 Z342 7),Z1198,Z2336,Z3604⟩,⟨Z548,Z1438,(R u50 Z2660 50),Z3832⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),(R u57 Z2923 57),(R Z4062 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1021,(R Z2142 u58 58),Z3430⟩,⟨(R u65 Z424 65),(R u57 Z1239 57),Z2435,Z3668⟩,⟨Z595,Z1508,(R u37 Z2712 37),Z3886⟩,⟨(R u65 Z849 65),Z1791,(R u57 Z3012 57),(R Z4099 u62 62)⟩⟩,⟨⟨Z185,(R Z1072 u69 69),Z2224,Z3477⟩,⟨Z469,(R Z1313 u58 58),(R u57 (R u50 Z2497 50) 57),Z3733⟩,⟨(R Z651 u69 69),Z1568,Z2795,Z3955⟩,⟨Z892,Z1867,Z3231,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z944,(R u37 (R u7 Z1971 7) 37),(R u128 Z3310 128)⟩,⟨(R u7 Z304 7),(R u7 Z1149 7),Z2268,Z3570⟩,⟨Z523,Z1402,(R Z2643 u113 113),Z3791⟩,⟨Z728,(R u128 Z1636 128),Z2875,(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),Z987,(R u57 Z2070 57),Z3352⟩,⟨(R u71 Z362 71),Z1210,Z2361,Z3644⟩,⟨Z569,Z1469,Z2681,Z3841⟩,⟨(R Z779 u32 32),(R u50 Z1724 50),(R u57 Z2927 57),(R Z4070 u32 32)⟩⟩,⟨⟨Z158,Z1028,Z2191,Z3437⟩,⟨Z446,(R u57 Z1248 57),Z2450,Z3708⟩,⟨Z599,Z1529,(R u101 Z2742 101),Z3932⟩,⟨Z866,Z1817,(R u122 Z3092 122),Z4106⟩⟩,⟨⟨Z247,Z1099,Z2230,Z3508⟩,⟨Z480,Z1341,(R u50 Z2557 50),Z3758⟩,⟨Z675,(R Z1574 u32 32),(R Z2805 u114 114),Z3968⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),(R Z3235 u64 64),(R Z4145 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z950,(R u101 (R u71 Z1997 71) 101),Z3319⟩,⟨(R u71 Z327 71),(R u71 Z1172 71),(R u37 Z2278 37),Z3577⟩,⟨Z531,Z1425,Z2647,Z3823⟩,⟨(R u71 Z742 71),(R u128 Z1647 128),(R Z2883 u64 64),Z4038⟩⟩,⟨⟨Z87,Z995,Z2117,Z3384⟩,⟨(R u71 Z368 71),Z1219,Z2382,Z3653⟩,⟨Z575,(R Z1494 u89 89),Z2691,Z3868⟩,⟨Z796,Z1730,(R u122 (R u121 Z2975 121) 122),(R (R Z4077 u32 32) u62 62)⟩⟩,⟨⟨Z163,(R Z1046 u5 5),Z2205,Z3449⟩,⟨Z453,(R u57 Z1254 57),(R Z2459 u64 64),Z3715⟩,⟨Z612,Z1537,Z2757,(R Z3936 u62 62)⟩,⟨Z876,Z1842,(R u57 Z3118 57),(R Z4126 u60 60)⟩⟩,⟨⟨Z264,Z1123,Z2241,Z3515⟩,⟨Z493,Z1365,(R u50 Z2564 50),Z3762⟩,⟨Z701,Z1583,Z2811,(R Z3977 u60 60)⟩,⟨(R Z916 u114 114),(R u101 Z1901 101),(R u128 Z3291 128),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z964,Z2025,Z3327⟩,⟨Z334,Z1186,(R (R Z2325 u105 105) u125 125),Z3591⟩,⟨Z541,Z1429,Z2653,Z3828⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),(R u57 Z2919 57),Z4046⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1017,Z2135,Z3390⟩,⟨(R u1 Z389 1),Z1224,Z2392,Z3660⟩,⟨Z581,(R (R Z1498 u89 89) u125 125),(R Z2696 u114 114),Z3882⟩,⟨(R u1 Z814 1),Z1765,(R u122 (R u121 Z2982 121) 122),Z4089⟩⟩,⟨⟨Z181,Z1056,(R (R Z2220 u105 105) u123 123),Z3458⟩,⟨Z458,Z1302,Z2472,Z3721⟩,⟨Z631,Z1542,Z2769,(R Z3945 u32 32)⟩,⟨(R u50 Z880 50),Z1853,(R u128 Z3198 128),Z4132⟩⟩,⟨⟨(R Z270 u5 5),Z1128,Z2256,Z3530⟩,⟨Z503,(R (R Z1389 u89 89) u123 123),Z2594,Z3778⟩,⟨(R u7 Z710 7),Z1590,Z2824,Z3991⟩,⟨Z922,(R u37 Z1915 37),(R u128 Z3301 128),(R Z4162 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z938,(R u101 Z1939 101),(R u128 Z3307 128)⟩,⟨Z293,(R u7 Z1145 7),Z2264,Z3566⟩,⟨Z515,Z1394,Z2619,Z3786⟩,⟨(R u7 Z722 7),Z1604,Z2865,(R Z4015 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),Z974,Z2058,Z3337⟩,⟨(R u7 Z343 7),Z1201,Z2340,Z3610⟩,⟨Z558,Z1439,(R u50 Z2663 50),Z3833⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),(R u57 Z2924 57),(R Z4063 u62 62)⟩⟩,⟨⟨Z141,Z1022,(R Z2143 u58 58),Z3432⟩,⟨Z440,(R u57 Z1242 57),Z2437,Z3670⟩,⟨Z596,Z1517,Z2722,Z3905⟩,⟨(R (R Z859 u89 89) u113 113),Z1799,(R u57 Z3013 57),(R Z4100 u62 62)⟩⟩,⟨⟨Z186,(R Z1075 u69 69),Z2225,Z3500⟩,⟨Z470,(R Z1314 u58 58),(R u57 Z2499 57),Z3735⟩,⟨Z652,Z1569,Z2799,(R Z3957 u60 60)⟩,⟨Z895,Z1868,(R Z3232 u64 64),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z945,(R u37 (R u7 Z1973 7) 37),(R u128 Z3311 128)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1163 71),Z2269,Z3572⟩,⟨Z525,Z1408,(R (R Z2644 u113 113) u123 123),Z3792⟩,⟨(R u71 Z733 71),(R u128 Z1639 128),Z2878,(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z69 65),Z992,(R u57 Z2074 57),Z3353⟩,⟨(R u71 Z365 71),Z1212,Z2365,Z3645⟩,⟨Z570,Z1470,Z2682,Z3854⟩,⟨Z787,(R u50 Z1726 50),(R u57 Z2928 57),(R Z4072 u32 32)⟩⟩,⟨⟨Z159,Z1030,Z2193,Z3439⟩,⟨Z447,(R u57 Z1250 57),Z2453,Z3710⟩,⟨Z602,Z1530,(R (R Z2748 u113 113) u125 125),(R Z3933 u60 60)⟩,⟨(R u50 Z868 50),Z1818,(R u128 Z3095 128),(R Z4111 u60 60)⟩⟩,⟨⟨Z259,Z1101,Z2234,Z3509⟩,⟨Z481,Z1346,(R u50 Z2560 50),Z3759⟩,⟨Z678,Z1580,Z2806,Z3972⟩,⟨(R Z912 u114 114),(R u101 Z1890 101),(R Z3236 u64 64),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z952,(R u101 (R u71 Z1999 71) 101),Z3321⟩,⟨(R u71 Z330 71),(R u71 Z1174 71),(R u37 Z2291 37),Z3578⟩,⟨Z535,Z1426,(R u50 Z2648 50),Z3825⟩,⟨(R u71 Z745 71),(R u128 Z1651 128),(R Z2884 u64 64),Z4041⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z996,Z2122,Z3385⟩,⟨(R u71 Z369 71),Z1220,Z2385,Z3654⟩,⟨Z577,(R (R Z1495 u89 89) u125 125),Z2692,Z3875⟩,⟨Z798,(R u50 Z1731 50),(R u122 (R u121 Z2976 121) 122),(R Z4078 u32 32)⟩⟩,⟨⟨Z164,(R Z1049 u5 5),Z2214,Z3452⟩,⟨Z455,Z1288,(R Z2460 u64 64),Z3716⟩,⟨Z615,Z1538,(R u50 Z2760 50),Z3938⟩,⟨(R u50 Z877 50),Z1843,(R u57 Z3123 57),(R Z4127 u60 60)⟩⟩,⟨⟨Z265,Z1124,(R Z2248 u60 60),Z3519⟩,⟨Z496,Z1367,(R (R u50 Z2565 50) u58 58),Z3763⟩,⟨Z702,Z1584,Z2813,(R Z3978 u62 62)⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),(R u128 Z3294 128),(R Z4159 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z966,Z2028,Z3328⟩,⟨(R u7 Z339 7),Z1189,Z2329,Z3593⟩,⟨Z545,Z1430,Z2654,Z3829⟩,⟨Z759,(R u37 (R u1 Z1672 1) 37),(R u57 Z2920 57),(R Z4047 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1018,(R Z2138 u58 58),Z3392⟩,⟨(R u1 Z398 1),Z1225,Z2394,Z3661⟩,⟨Z588,Z1500,Z2700,Z3883⟩,⟨Z833,Z1773,(R u122 (R Z2998 u114 114) 122),Z4096⟩⟩,⟨⟨Z182,Z1058,(R Z2221 u123 123),Z3463⟩,⟨Z459,(R Z1310 u58 58),Z2483,Z3722⟩,⟨Z635,Z1553,(R u50 Z2772 50),Z3946⟩,⟨(R u50 Z882 50),Z1861,Z3211,Z4136⟩⟩,⟨⟨Z284,Z1129,Z2257,Z3534⟩,⟨Z505,(R (R Z1390 u89 89) u123 123),Z2606,Z3780⟩,⟨(R u7 Z713 7),Z1591,Z2829,(R Z3996 u60 60)⟩,⟨Z924,Z1931,(R u128 Z3302 128),(R Z4163 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z940,(R u101 Z1941 101),(R u128 Z3308 128)⟩,⟨(R Z295 u69 69),(R u7 Z1146 7),Z2265,Z3568⟩,⟨Z519,Z1396,(R (R Z2641 u113 113) u123 123),Z3787⟩,⟨(R u7 Z723 7),Z1605,Z2866,(R Z4019 u32 32)⟩⟩,⟨⟨(R u65 Z64 65),Z976,Z2061,Z3339⟩,⟨Z360,(R Z1203 u32 32),Z2342,Z3613⟩,⟨Z563,Z1440,Z2666,Z3835⟩,⟨Z773,Z1712,(R u57 Z2925 57),(R Z4066 u32 32)⟩⟩,⟨⟨Z155,Z1023,(R u122 Z2159 122),Z3433⟩,⟨Z443,(R u57 Z1244 57),Z2439,Z3674⟩,⟨Z597,(R (R Z1524 u32 32) u62 62),(R u101 Z2729 101),(R Z3910 u32 32)⟩,⟨Z864,Z1813,(R u57 Z3014 57),Z4102⟩⟩,⟨⟨Z187,Z1076,Z2227,Z3501⟩,⟨Z477,Z1331,(R u57 Z2503 57),Z3741⟩,⟨Z657,Z1571,(R Z2800 u114 114),(R Z3958 u62 62)⟩,⟨Z901,Z1869,(R Z3233 u64 64),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z947,(R u37 (R u7 Z1974 7) 37),(R u128 Z3314 128)⟩,⟨(R u71 Z320 71),(R u71 Z1167 71),Z2270,Z3574⟩,⟨Z526,Z1422,(R Z2645 u123 123),Z3801⟩,⟨(R u71 Z736 71),(R u128 Z1641 128),(R Z2880 u64 64),Z4033⟩⟩,⟨⟨(R u65 Z70 65),Z993,(R u57 Z2076 57),Z3372⟩,⟨(R u71 Z366 71),Z1213,Z2375,Z3651⟩,⟨Z572,Z1472,Z2683,Z3861⟩,⟨Z790,(R u50 Z1728 50),(R (R u57 Z2929 57) u58 58),(R Z4075 u32 32)⟩⟩,⟨⟨Z160,Z1032,Z2194,Z3445⟩,⟨Z450,(R u57 Z1251 57),(R Z2456 u64 64),Z3712⟩,⟨Z605,Z1534,Z2753,(R Z3934 u60 60)⟩,⟨(R u50 Z873 50),Z1822,(R u57 Z3116 57),(R Z4112 u62 62)⟩⟩,⟨⟨Z261,Z1102,Z2236,Z3512⟩,⟨Z490,Z1363,(R (R u50 Z2562 50) u58 58),Z3760⟩,⟨Z699,Z1581,Z2807,Z3975⟩,⟨(R Z914 u114 114),(R u101 Z1892 101),Z3237,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z958,(R u101 (R u71 Z2000 71) 101),Z3322⟩,⟨(R u71 Z331 71),(R u71 Z1175 71),Z2299,Z3579⟩,⟨Z538,Z1427,(R u50 Z2650 50),Z3826⟩,⟨(R u71 Z748 71),(R u128 Z1652 128),(R Z2885 u64 64),Z4042⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z998,Z2126,Z3386⟩,⟨Z386,Z1221,Z2388,Z3656⟩,⟨Z579,(R (R Z1496 u89 89) u125 125),Z2693,Z3880⟩,⟨Z801,(R u50 Z1732 50),(R u122 (R u121 Z2978 121) 122),Z4085⟩⟩,⟨⟨Z179,Z1051,(R (R Z2217 u105 105) u123 123),Z3454⟩,⟨Z456,Z1299,(R Z2461 u64 64),Z3718⟩,⟨(R Z621 u5 5),Z1540,(R u50 Z2765 50),Z3940⟩,⟨Z878,Z1844,(R u57 Z3124 57),(R Z4128 u62 62)⟩⟩,⟨⟨Z266,Z1126,Z2253,Z3521⟩,⟨Z497,Z1384,(R (R u50 Z2566 50) u58 58),Z3775⟩,⟨Z704,Z1585,Z2815,Z3979⟩,⟨Z919,Z1905,(R u128 Z3297 128),(R Z4160 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z969,Z2029,Z3332⟩,⟨(R u7 Z340 7),Z1194,Z2330,Z3599⟩,⟨Z546,Z1431,Z2657,Z3830⟩,⟨Z762,(R u37 (R u1 Z1677 1) 37),(R u57 Z2921 57),(R Z4048 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1019,(R Z2140 u58 58),Z3395⟩,⟨(R u65 Z415 65),Z1226,Z2415,Z3663⟩,⟨Z593,Z1505,(R u37 Z2703 37),Z3884⟩,⟨(R u65 Z840 65),Z1787,(R u57 Z3010 57),(R Z4097 u60 60)⟩⟩,⟨⟨Z183,Z1060,(R (R Z2222 u105 105) u123 123),Z3467⟩,⟨Z460,(R Z1311 u58 58),(R u57 (R u50 Z2490 50) 57),Z3724⟩,⟨Z637,Z1565,Z2783,Z3951⟩,⟨(R u50 Z884 50),Z1865,Z3225,(R Z4137 u60 60)⟩⟩,⟨⟨Z285,(R u7 Z1135 7),Z2258,Z3545⟩,⟨Z509,(R (R Z1391 u89 89) u123 123),Z2615,Z3782⟩,⟨(R u7 Z714 7),Z1594,Z2856,(R Z3997 u62 62)⟩,⟨Z926,(R u101 Z1932 101),(R u128 Z3303 128),(R (R Z4165 u60 60) u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
