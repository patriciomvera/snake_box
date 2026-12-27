import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274838056) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 48933166964805) (lf 111225898279995991999184976)) (node (node (lf 9961593105864873607174) (lf 138550948364346) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 990909030104334484) (lf 3285391)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 4362510377) (lf 140202833862871) (lf 3424585)) (node (lf 123708011454621) (lf 34638576148527) (lf 62129454243913) (lf 3506553))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 876623) (lf 1859795)) (node (node (lf 11879456905) (lf 1835075) (lf 11879456905) (lf 11879456905)) (lf 797232803100295312) (lf 48934106603593) (lf 3162383)) (node (lf 118757994430600) (lf 35738222026797) (lf 1013430876934635680) (lf 3473749)) (node (lf 15235080355) (lf 140200551833775) (lf 128108608659625) (lf 11543830572))) (node (node (node (lf 1237127) (lf 12080242740) (lf 1237127) (lf 1237127)) (lf 102266259734699) (lf 15034097864) (lf 2040024)) (node (node (lf 1220629) (lf 14227767375) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 16711885013) (lf 3227943)) (node (lf 85837127663781805736230924) (lf 68723570810925) (lf 13134550210374361710628) (lf 3375461)) (node (lf 95119098552483) (lf 565315) (lf 8255299691) (lf 15301640199))) (node (node (node (lf 1155085) (lf 15033876534) (lf 1155085) (lf 1155085)) (lf 8707709976289488486540) (lf 46734814781461) (lf 16980345020)) (node (node (lf 12147925125) (lf 15034138710) (lf 12147925125) (lf 12147925125)) (lf 93696104730988573316399126) (lf 15101305045) (lf 3522869)) (node (lf 12819095703) (lf 106115557073053) (lf 108203214755541699262988326) (lf 3375473)) (node (lf 8412526040113556504708) (lf 125907571875973) (lf 139104127590573) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 117659019165736) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 99135754527527676485877768) (lf 111225898279994892218925104)) (node (node (lf 1302663) (lf 12885549120) (lf 1302663) (lf 1302663)) (lf 35737416605713) (lf 103367511432038939215151174) (lf 3416479)) (node (node (lf 10134659209) (lf 17047535718) (lf 10134659209) (lf 10134659209)) (lf 94902964506261946789871642) (lf 17114587295) (lf 3195211)) (node (lf 123708011454609) (lf 106115691405471) (lf 66528037642341) (lf 3375485))) (node (node (node (lf 10000375941) (lf 15033794604) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957412) (lf 5167947789) (lf 8121147495)) (node (node (lf 14027202705) (lf 16912449603) (lf 14027202705) (lf 14027202705)) (lf 3691421747) (lf 123709622509781) (lf 3293455)) (node (lf 102815008792731) (lf 33539064504349) (lf 6778806307) (lf 3408215)) (node (lf 55528357404707) (lf 1581121) (lf 136904835899593) (lf 12214919222))) (node (node (node (lf 40134925950981) (lf 125356405981236) (lf 40134925950981) (lf 40134925950981)) (lf 90673421238059478307651620) (lf 5839167571) (lf 8389615723)) (node (node (lf 46731190509573) (lf 15435874383) (lf 46731190509573) (lf 46731190509573)) (lf 3557072917) (lf 1827037) (lf 3408169)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 130307497681061) (lf 3506533)) (node (lf 125906229436579) (lf 1613893) (lf 68727060930667) (lf 16643981319))) (node (node (node (lf 9887797112474236461060) (lf 136351656640566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 12544200349672429731908) (lf 17114710206)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (lf 105015642742935) (lf 14832803997) (lf 3440955)) (node (lf 35736342732817) (lf 139100905971885) (lf 128108608413863) (lf 3482023)) (node (lf 56628003282983) (lf 125357748953220) (lf 1957999) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 11275206696) (lf 1335443) (lf 1335443)) (lf 2751782949) (lf 128107668906181) (lf 974899)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 103367511432038389123694614) (lf 3547567)) (node (node (lf 14563860617) (lf 138555109113976) (lf 14563860617) (lf 14563860617)) (lf 94905178115550791936065562) (lf 123710025212065) (lf 3342667)) (node (lf 6644129827) (lf 140200686117047) (lf 66527500738601) (lf 3473789))) (node (node (node (lf 13221666949) (lf 136350985551916) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 778319) (lf 7986798647)) (node (node (lf 1812111379) (lf 117661166649416) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 15101272279) (lf 3277079)) (node (lf 12550660251) (lf 68723570860061) (lf 15504023779) (lf 3277149)) (node (lf 55528894308389) (lf 106115691421873) (lf 1117020816129425608) (lf 13422878792))) (node (node (node (lf 11342520453) (lf 17047126068) (lf 11342520453) (lf 11342520453)) (lf 95119232770189) (lf 1745107) (lf 70926889607261)) (node (node (lf 12147925139) (lf 2080847) (lf 12147925139) (lf 12147925139)) (lf 103915996881045) (lf 1728667) (lf 3457325)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 1062977070778040516) (lf 3457383)) (node (lf 99517145063557) (lf 55530236715013) (lf 68727060930661) (lf 2080775))) (node (node (node (lf 95118293049477) (lf 109963645616186) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 12544200349672429617172) (lf 70926889590897)) (node (node (lf 47832447049751) (lf 15436873830) (lf 47832447049751) (lf 47832447049751)) (lf 100617260679318) (lf 139103322218653) (lf 3522881)) (node (lf 123705863954589) (lf 9298023808194401697964) (lf 1044962122311188646) (lf 3473779)) (node (lf 88858040197222780681601030) (lf 56630687899719) (lf 13503521126143666798638) (lf 136349911810076)))) (node (node (node (node (lf 1409392645) (lf 98967589650476) (lf 1409392645) (lf 1409392645)) (lf 128104447402149) (lf 8560262138234951729288) (lf 811091)) (node (node (lf 10805715085) (lf 138551351017536) (lf 10805715085) (lf 10805715085)) (lf 97318390276241) (lf 972895731106496662) (lf 3293449)) (node (lf 87970997764232) (lf 846779546229620890) (lf 1013431976714764496) (lf 3342673)) (node (lf 12013838499) (lf 105015911309471) (lf 62129453998121) (lf 10470088732))) (node (node (node (lf 188423) (lf 102266661453876) (lf 188423) (lf 188423)) (lf 96218878664867) (lf 62127843385361) (lf 8658034777)) (node (node (lf 12013707411) (lf 13422690376) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 136904298930389) (lf 3227941)) (node (lf 15944730714125) (lf 35738221912093) (lf 1876069) (lf 3318163)) (node (lf 55528894275589) (lf 106115624304800) (lf 1117020815994978472) (lf 14362001415))) (node (node (node (lf 13490069641) (lf 109963377180726) (lf 13490069641) (lf 13490069641)) (lf 130304812884109) (lf 1728659) (lf 14020088513050138345532)) (node (node (lf 117110136283283) (lf 14227996756) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 51132995575837) (lf 3391797)) (node (lf 10805829787) (lf 139100906021021) (lf 1062977070777794724) (lf 3244399)) (node (lf 125906229502117) (lf 97926681079912863791333380) (lf 68727060930605) (lf 98966515908636))) (node (node (node (lf 385041) (lf 15033909306) (lf 385041) (lf 385041)) (lf 16040452267) (lf 121510330671253) (lf 3187075)) (node (node (lf 14429642899) (lf 2080992) (lf 14429642899) (lf 14429642899)) (lf 8120623157) (lf 192420910841886) (lf 3211591)) (node (lf 10805813393) (lf 1564735) (lf 66527500755045) (lf 3408249)) (node (lf 127004935774371) (lf 126457260597382) (lf 17047609518) (lf 98967321215016))))) (node (node (node (node (node (lf 286725) (lf 109962437656616) (lf 286725) (lf 286725)) (lf 127005338427555) (lf 48933703852101) (lf 111225898279995991999184944)) (node (node (lf 1187975) (lf 17047175226) (lf 1187975) (lf 1187975)) (lf 35737416605737) (lf 990910679573102740) (lf 3293443)) (node (node (lf 118209782210711) (lf 17047519332) (lf 118209782210711) (lf 118209782210711)) (lf 8120705077) (lf 123710025162911) (lf 3457353)) (node (lf 12953329809) (lf 34638576148511) (lf 62129454243881) (lf 3539321))) (node (node (node (lf 10000343173) (lf 11543371820) (lf 10000343173) (lf 10000343173)) (lf 128104984289445) (lf 1486246156383649858) (lf 1859763)) (node (node (lf 14026940553) (lf 15301640259) (lf 14026940553) (lf 14026940553)) (lf 864788446912544912) (lf 66526426882133) (lf 3211535)) (node (lf 1269787) (lf 35738222026781) (lf 1859683) (lf 3490133)) (node (lf 12013887651) (lf 140200551833759) (lf 136904835915977) (lf 12080021511))) (node (node (node (lf 1368199) (lf 116560312827956) (lf 1368199) (lf 1368199)) (lf 102266259726498) (lf 14027391120) (lf 16712007896)) (node (node (lf 29139004465171) (lf 14362001487) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 15101272265) (lf 3309863)) (node (lf 121506572181645) (lf 68723570810909) (lf 13134568224772871192612) (lf 3391845)) (node (lf 99517145063587) (lf 581699) (lf 109412288176133265261609002) (lf 15301927012))) (node (node (node (lf 24740957921293) (lf 125356540198966) (lf 24740957921293) (lf 24740957921293)) (lf 8707709974640019669132) (lf 51133264076869) (lf 139104060407996)) (node (node (lf 14295408773) (lf 125358687682646) (lf 14295408773) (lf 14295408773)) (lf 105015642841255) (lf 16980386013) (lf 3359031)) (node (lf 14966841503) (lf 139101174472877) (lf 108203214782563847118569510) (lf 3408241)) (node (lf 8412526040113757855876) (lf 125908377182341) (lf 16913375460) (lf 109961632350236)))) (node (node (node (node (lf 1335429) (lf 15033761832) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 128106595147913) (lf 1007735)) (node (node (lf 1433735) (lf 116561118134336) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 103367511432038939215151126) (lf 3449251)) (node (node (lf 14563860629) (lf 16643981424) (lf 14563860629) (lf 14563860629)) (lf 94905178124558541550665770) (lf 140202699579551) (lf 3244363)) (node (lf 1335331) (lf 140200686117051) (lf 62129454227529) (lf 3391869))) (node (node (node (lf 11074117765) (lf 125355869110316) (lf 11074117765) (lf 11074117765)) (lf 1044928033423917192) (lf 6241755149) (lf 8121147479)) (node (node (lf 7674638256168252833928) (lf 2080835) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 14564384981) (lf 3326223)) (node (lf 102814874558611) (lf 68723570860085) (lf 7181492323) (lf 3473751)) (node (lf 55528894275619) (lf 8657575997) (lf 136904835899561) (lf 12483354682))) (node (node (node (lf 9740061023700435124228) (lf 12080513076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 90673421238057828838834188) (lf 5704933395) (lf 8389615675)) (node (node (lf 46732801187861) (lf 917583) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 1810587) (lf 3506473)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 125909316706469) (lf 3539301)) (node (lf 99517413531813) (lf 55530505183301) (lf 62129722712109) (lf 16644104312))) (node (node (node (lf 86321394720901) (lf 138550679928886) (lf 86321394720901) (lf 86321394720901)) (lf 91277957943850287122169894) (lf 12544200349672429731860) (lf 17114579134)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 855784546461073558) (lf 16980353181) (lf 3473723)) (node (lf 1297071879269629968) (lf 139100905971869) (lf 131407143297191) (lf 3359091)) (node (lf 56628540153895) (lf 1026937276696404100) (lf 62129856929895) (lf 15033663516)))) (node (node (node (node (lf 89070240841860) (lf 136350717116456) (lf 89070240841860) (lf 89070240841860)) (lf 89464347790445215167578120) (lf 8560262142083443769540) (lf 1007715)) (node (node (lf 5435957261) (lf 126456722931776) (lf 5435957261) (lf 5435957261)) (lf 106114751783085) (lf 118211661586583) (lf 3383707)) (node (node (lf 14563942549) (lf 17047683192) (lf 14563942549) (lf 14563942549)) (lf 855787295844221098) (lf 123710025113761) (lf 3178833)) (node (lf 87650737709102135901454371) (lf 140200686117039) (lf 57731139051561) (lf 3539325))) (node (node (node (lf 13221798021) (lf 138550008840236) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 909391) (lf 7986667575)) (node (node (lf 82814444134824463330082835) (lf 15034024008) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282405043) (lf 14564384969) (lf 3522845)) (node (lf 837756402579759250) (lf 35738221977645) (lf 15369789603) (lf 3211615)) (node (lf 55528088969221) (lf 106115691421857) (lf 1117020816129425576) (lf 1105999))) (node (node (node (lf 13490004101) (lf 102266795671606) (lf 13490004101) (lf 13490004101)) (lf 130304812884139) (lf 14295916691) (lf 14020102025499227553884)) (node (node (lf 14295408787) (lf 117661971955796) (lf 14295408787) (lf 14295408787)) (lf 103366241173668) (lf 122060556353690) (lf 3522861)) (node (lf 1302559) (lf 139100906021045) (lf 1062977070778040484) (lf 3506535)) (node (lf 125906229469349) (lf 55531042086981) (lf 62129722662989) (lf 2080903))) (node (node (node (lf 85771571798148) (lf 12482895930) (lf 85771571798148) (lf 85771571798148)) (lf 16040468655) (lf 119311307530437) (lf 70926889590849)) (node (node (lf 10256632915856606773254) (lf 1835120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 104465886920854) (lf 139103053717661) (lf 3547567)) (node (lf 12953329823) (lf 9298023808194401697948) (lf 1071983720075411622) (lf 3506547)) (node (lf 88859811120682653817520134) (lf 98530627489893313900199942) (lf 13503516619794991923246) (lf 138548935098396)))) (node (node (node (node (lf 4630618117) (lf 100067101294636) (lf 4630618117) (lf 4630618117)) (lf 97318121824393) (lf 8560262142083443769480) (lf 811059)) (node (node (lf 11879456909) (lf 17047224384) (lf 11879456909) (lf 11879456909)) (lf 106114751766673) (lf 999917878962077846) (lf 3326217)) (node (lf 118757994446996) (lf 855786745484361882) (lf 1013431976714764448) (lf 3375445)) (node (lf 15235063971) (lf 140200551866551) (lf 66527500509225) (lf 11274616839))) (node (node (node (lf 319495) (lf 105565196386356) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 12396576851988690042896) (lf 13872528070710259417176)) (node (node (lf 14161191059) (lf 136352864600136) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 15101272277) (lf 3309861)) (node (lf 51129237069845) (lf 68723839311917) (lf 59930162520101) (lf 3342687)) (node (lf 88253503491431971867082756) (lf 869299194305052832) (lf 7449976939) (lf 14362402902))) (node (node (node (lf 110512261177481) (lf 12214460470) (lf 110512261177481) (lf 110512261177481)) (lf 6936768500368374268044) (lf 1744981) (lf 14020102025498287898684)) (node (node (lf 10537312389) (lf 136353669906516) (lf 10537312389) (lf 10537312389)) (lf 103366241058964) (lf 68725718556701) (lf 3424565)) (node (lf 10805829783) (lf 106115557138605) (lf 1892455) (lf 3285391)) (node (lf 125906229436549) (lf 97926681115943859833552900) (lf 68726792429645) (lf 100066027552796))) (node (node (node (lf 647185) (lf 125356808634426) (lf 647185) (lf 647185)) (lf 12819226791) (lf 990910679573217476) (lf 3195139)) (node (node (lf 12282224791) (lf 126459138850916) (lf 12282224791) (lf 12282224791)) (lf 4362526761) (lf 15101321431) (lf 3342663)) (node (lf 12953329821) (lf 35738356244535) (lf 57731273498697) (lf 3424633)) (node (lf 100617059377319) (lf 126458200121478) (lf 62129856946257) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274936360) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 99135754527527676485877828) (lf 111225344864161882050265136)) (node (node (lf 1302673) (lf 12885450816) (lf 1302673) (lf 1302673)) (lf 26941055115281) (lf 1761367) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 15435956326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120606761) (lf 140202833862815) (lf 3490121)) (node (lf 15100813457) (lf 106115691405495) (lf 66527500755017) (lf 3187075))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (lf 128104447385737) (lf 5436448837) (lf 1728691)) (node (node (lf 11879587985) (lf 917571) (lf 11879587985) (lf 11879587985)) (lf 864788446778294416) (lf 66526426882121) (lf 3244303)) (node (lf 32437673631771) (lf 68723839311931) (lf 6913040483) (lf 3539285)) (node (lf 8338730055520019054755) (lf 7084410014100092207262) (lf 136904835915945) (lf 12080701492))) (node (node (node (lf 1630343) (lf 117659824472116) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 15034097808) (lf 16712007896)) (node (node (lf 46731190509587) (lf 1835087) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 16711950553) (lf 3326247)) (node (lf 121508719730837) (lf 68723570745373) (lf 13134568226422339960868) (lf 3424613)) (node (lf 125905424130211) (lf 680003) (lf 1941613) (lf 917511))) (node (node (node (lf 24740957888517) (lf 126456051843126) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488437388) (lf 51133264076821) (lf 140203773386943)) (node (node (lf 14295670933) (lf 126458199326806) (lf 14295670933) (lf 14295670933)) (lf 105015642841239) (lf 15101304989) (lf 3408183)) (node (lf 1318945) (lf 139101174472861) (lf 131407277777095) (lf 3441009)) (node (lf 1368103) (lf 125358554284229) (lf 15906668716) (lf 10469629980)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 128107132035269) (lf 974947)) (node (node (lf 1433759) (lf 117660629778496) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 103367511405016791359471638) (lf 3482023)) (node (node (lf 10805764233) (lf 16912449648) (lf 10805764233) (lf 10805764233)) (lf 94905178124558541550665754) (lf 123710025212121) (lf 3260747)) (node (lf 2885984291) (lf 106115691372719) (lf 62129454227497) (lf 3416479))) (node (node (node (lf 13221601413) (lf 126455380754476) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 663631) (lf 8121147447)) (node (node (lf 1204243) (lf 13422420040) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 123709622509769) (lf 3522835)) (node (lf 10537361555) (lf 33539064438813) (lf 6913024035) (lf 3490135)) (node (lf 29140078370853) (lf 8657575985) (lf 128108474212521) (lf 12885426183))) (node (node (node (lf 9731907717) (lf 136351522422836) (lf 9731907717) (lf 9731907717)) (lf 90673421238059478307602444) (lf 5839151123) (lf 8255266875)) (node (node (lf 46732801122309) (lf 16643981391) (lf 46732801122309) (lf 46732801122309)) (lf 103915996995749) (lf 1827027) (lf 3522857)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 130307766132933) (lf 3359079)) (node (lf 95119098552453) (lf 55531042054213) (lf 68726792478821) (lf 16912449543))) (node (node (node (lf 95117487743109) (lf 17047142454) (lf 95117487743109) (lf 95117487743109)) (lf 11879702699) (lf 12544182333624451366932) (lf 140203706269886)) (node (node (lf 7822230220957683957892) (lf 17047404630) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465887019174) (lf 139103322218709) (lf 3350935)) (node (lf 10805829789) (lf 139100905906333) (lf 1071984270166999238) (lf 3391859)) (node (lf 56628003266595) (lf 125358554259588) (lf 62129856929839) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 7969930299079227113608) (lf 1007699)) (node (node (lf 3288473609) (lf 12885819456) (lf 3288473609) (lf 3288473609)) (lf 106114751783081) (lf 999917878962176198) (lf 3178761)) (node (node (lf 14563844233) (lf 17047715964) (lf 14563844233) (lf 14563844233)) (lf 855787295844221082) (lf 123709890961617) (lf 3211601)) (node (lf 11208532131) (lf 140200686117023) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 17047060524) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 1712209) (lf 2039929)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 16711885015) (lf 3277089)) (node (lf 1286173) (lf 35738221977629) (lf 15504007331) (lf 3244383)) (node (lf 55528894341157) (lf 869299194305052832) (lf 1049465172316979368) (lf 14227767303))) (node (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (lf 130303739125901) (lf 1761491) (lf 14020102025499227553852)) (node (node (lf 99516339626131) (lf 15034122324) (lf 99516339626131) (lf 99516339626131)) (lf 103366241173652) (lf 1810525) (lf 3440943)) (node (lf 2214846491) (lf 103916399599773) (lf 1044961022799544484) (lf 3441003)) (node (lf 125905424130181) (lf 55531042021381) (lf 62129722662957) (lf 92369446043676))) (node (node (node (lf 94568470126724) (lf 116560715481146) (lf 94568470126724) (lf 94568470126724)) (lf 11745452199) (lf 121510599237829) (lf 70926889525313)) (node (node (lf 10671546515) (lf 16644833400) (lf 10671546515) (lf 10671546515)) (lf 4362526773) (lf 1135030266232471708) (lf 3178821)) (node (lf 15100813471) (lf 9298023808194401632412) (lf 1908841) (lf 3252619)) (node (lf 96218610196643) (lf 127008023060679) (lf 140203773452463) (lf 17046929436)))) (node (node (node (node (lf 2483200005) (lf 102266124582956) (lf 2483200005) (lf 2483200005)) (lf 128104984289447) (lf 8560262142083443753096) (lf 679987)) (node (node (lf 14026940557) (lf 14227767363) (lf 14026940557) (lf 14026940557)) (lf 106114751733905) (lf 999917328870719638) (lf 3178765)) (node (lf 118757323341960) (lf 1548349) (lf 1013431976714698912) (lf 3391829)) (node (lf 11476983971) (lf 140200551866543) (lf 136904835916005) (lf 11275395112))) (node (node (node (lf 581639) (lf 12080144436) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 12396716465226540220432) (lf 16712007896)) (node (node (lf 12013756563) (lf 138551887888456) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 136903762026697) (lf 3326245)) (node (lf 51129237020685) (lf 68723839311901) (lf 13134568226422340206660) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 106115624206496) (lf 7315742763) (lf 1835015))) (node (node (node (lf 13490266249) (lf 116560447045686) (lf 13490266249) (lf 13490266249)) (lf 8707709976289488486564) (lf 48933972369477) (lf 16980476124)) (node (node (lf 12147990677) (lf 138552693194836) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 68725718491165) (lf 3473717)) (node (lf 12819112095) (lf 106115557138589) (lf 108203214782563847118798918) (lf 3309935)) (node (lf 8412526040113757855906) (lf 125908377215173) (lf 68726792429613) (lf 102265050841116))) (node (node (node (lf 647199) (lf 12483166266) (lf 647199) (lf 647199)) (lf 16040452263) (lf 990910679573217428) (lf 3227907)) (node (node (lf 14429708439) (lf 15301738596) (lf 14429708439) (lf 14429708439)) (lf 8120705079) (lf 17114603743) (lf 3375433)) (node (lf 15100813469) (lf 35738356244527) (lf 57731273498665) (lf 3449251)) (node (lf 127005338443943) (lf 1646665) (lf 62129856913489) (lf 102265856147496))))) (node (node (node (node (node (lf 1106053) (lf 116559507521576) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 99135754527523827993837576) (lf 111225898279995991730552880)) (node (node (lf 1433745) (lf 109964048269376) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 48934106587159) (lf 3350935)) (node (node (lf 10805764245) (lf 136354877866086) (lf 10805764245) (lf 10805764245)) (lf 8120705065) (lf 17114587351) (lf 3162443)) (node (lf 15101075617) (lf 106115691405487) (lf 57731273269289) (lf 3219847))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 6241755205) (lf 15168323762)) (node (node (lf 14027071633) (lf 16643981379) (lf 14027071633) (lf 14027071633)) (lf 1466419) (lf 66526426865737) (lf 3260687)) (node (lf 32437539397651) (lf 33539064504365) (lf 7181475939) (lf 3359063)) (node (lf 1351717) (lf 9371810785588751483038) (lf 128108608430249) (lf 12214255623))) (node (node (node (lf 1122313) (lf 15033860148) (lf 1122313) (lf 1122313)) (lf 90671650296583557193433100) (lf 1728595) (lf 16712007896)) (node (node (lf 46732801122323) (lf 15301640271) (lf 46732801122323) (lf 46732801122323)) (lf 3557187605) (lf 16711885001) (lf 3375401)) (node (lf 121508719730829) (lf 106115557187765) (lf 130307766132963) (lf 3457381)) (node (lf 99517413499043) (lf 811075) (lf 62129722712165) (lf 1106032))) (node (node (node (lf 42334217805837) (lf 12214730806) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 51132995510293) (lf 17114710238)) (node (node (lf 99516339626117) (lf 14362214486) (lf 99516339626117) (lf 99516339626117)) (lf 100617327796375) (lf 16980353237) (lf 3359035)) (node (lf 35736342749213) (lf 103915996946589) (lf 131407277777063) (lf 3457393)) (node (lf 30239321546787) (lf 116561655931012) (lf 16913375404) (lf 116558702215196)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 114912455598217) (lf 974931)) (node (node (lf 95668115996806) (lf 15033958464) (lf 95668115996806) (lf 95668115996806)) (lf 62126769446929) (lf 103367511432038939215052822) (lf 3514795)) (node (node (lf 14563942551) (lf 2080880) (lf 14563942551) (lf 14563942551)) (lf 94905178124558541550600218) (lf 123710025212113) (lf 3293515)) (node (lf 2886000675) (lf 106115691372703) (lf 66527500738633) (lf 3441021))) (node (node (node (lf 11074183301) (lf 11543642156) (lf 11074183301) (lf 11074183301)) (lf 1044931881915941000) (lf 647239) (lf 7986798679)) (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 136904298930391) (lf 3211543)) (node (lf 12550643867) (lf 68723570860077) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 55528357437477) (lf 96718788228421268288176160) (lf 136904835670185) (lf 12886007872))) (node (node (node (lf 92918464454789) (lf 138550545711156) (lf 92918464454789) (lf 92918464454789)) (lf 97318390292645) (lf 14430150867) (lf 2072701)) (node (node (lf 10537312403) (lf 16912449615) (lf 10537312403) (lf 10537312403)) (lf 103915996995733) (lf 1826971) (lf 3440941)) (node (lf 8117414157133615939724) (lf 103916399665325) (lf 130307766132901) (lf 3408231)) (node (lf 125905692598437) (lf 46734143692805) (lf 59930565189677) (lf 16912539772))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 12544200348022960848916) (lf 140203706269886)) (node (node (lf 1237015) (lf 15302656100) (lf 1237015) (lf 1237015)) (lf 104465887019158) (lf 123709890928797) (lf 3408193)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 1071984270166999206) (lf 3424627)) (node (lf 56628540203047) (lf 1630279) (lf 62129856897071) (lf 10469900316)))) (node (node (node (node (lf 872488965) (lf 17047027752) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 8560226109437932765320) (lf 1007667)) (node (node (lf 5435957257) (lf 136352327729216) (lf 5435957257) (lf 5435957257)) (lf 106114751766697) (lf 999917878962176150) (lf 3211529)) (node (lf 14563942537) (lf 855787295844155546) (lf 123709890896033) (lf 3244369)) (node (lf 11476967587) (lf 105015911309487) (lf 66528037642281) (lf 10469212167))) (node (node (node (lf 73735) (lf 100067638165556) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 62127843418185) (lf 8121147497)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 123709622493385) (lf 3359011)) (node (lf 18143888236565) (lf 68723839311925) (lf 126459139874978) (lf 3277151)) (node (lf 55528357404677) (lf 106115624304816) (lf 1117020816129196200) (lf 14228185172))) (node (node (node (lf 11342585993) (lf 12214362166) (lf 11342585993) (lf 11342585993)) (lf 130304812916909) (lf 14430134419) (lf 14020102025499227422780)) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (lf 99517749035156) (lf 68725718556749) (lf 3375413)) (node (lf 6375596055) (lf 139100906021037) (lf 1062975421309026468) (lf 3162479)) (node (lf 99517413499013) (lf 97926090784102505085681668) (lf 68727060930637) (lf 94568469331996))) (node (node (node (lf 139271) (lf 117660227125306) (lf 139271) (lf 139271)) (lf 12819226795) (lf 119311307415701) (lf 70926621089857)) (node (node (lf 12282159251) (lf 16913268860) (lf 12282159251) (lf 12282159251)) (lf 3691421737) (lf 1826911) (lf 3227973)) (node (lf 123708011454623) (lf 9298010295745849426076) (lf 62129454243941) (lf 3375481)) (node (lf 100616656707747) (lf 117661167575174) (lf 16040902830) (lf 94569274638376)))) (node (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (lf 128104447402121) (lf 647245) (lf 13651140118577370775602)) (node (node (lf 10805715081) (lf 14362001475) (lf 10805715081) (lf 10805715081)) (lf 864788446912544936) (lf 1777753) (lf 3326221)) (node (lf 118757994446984) (lf 35738222026805) (lf 1013431976446263456) (lf 3424597)) (node (lf 12013854883) (lf 140200551866527) (lf 128108608659657) (lf 11543085063))) (node (node (node (lf 1122439) (lf 109963242962996) (lf 1122439) (lf 1122439)) (lf 95669055742114) (lf 123709085524113) (lf 2040040)) (node (node (lf 7748434236364146507923) (lf 17047289928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 14564368585) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 33538661785629) (lf 13134568226422340206628) (lf 3342691)) (node (lf 88255274414891845003001860) (lf 106115489988768) (lf 7449960547) (lf 1835143))) (node (node (node (lf 7379454313395251101828) (lf 117659958689846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707655931444491223180) (lf 51132995624981) (lf 16980476092)) (node (node (lf 14295474325) (lf 17047388244) (lf 14295474325) (lf 14295474325)) (lf 4228309015) (lf 1567320846287601692) (lf 3506485)) (node (lf 14966595743) (lf 139101174472885) (lf 108203214782563847118798886) (lf 3342703)) (node (lf 8412490009117514285188) (lf 117111478853765) (lf 59930162339885) (lf 105563585773596))) (node (node (node (lf 647215) (lf 136351925076026) (lf 647215) (lf 647215)) (lf 16040583343) (lf 972894631594852500) (lf 3252619)) (node (node (lf 14429905047) (lf 136354743648356) (lf 14429905047) (lf 14429905047)) (lf 8120623145) (lf 15101321375) (lf 3408201)) (node (lf 106113677893777) (lf 35738356244511) (lf 66528037642343) (lf 3473785)) (node (lf 127005875314855) (lf 44535120453701) (lf 70926084202577) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea43d782fd0f95 0xbd417e884c922f 0x16242bc89049233 0x23ec2bf88fc9237) (w 0xf7423d491d9236 0x238425288b2923f 0x7bc2f7855e9243 0x248e068801283df)) (q (w 0x4a492c197047d 0x1b62493c1c303a2 0x1de236cc7790f1a 0x24ae3c589298f1a) (w 0x1b6a496c64b0ca9 0xd7c32f492f8d16 0x24ce276865c9263 0x108c33e87750e15))) (q (q (w 0x21c1d24935800a 0x1e3438e4937810a 0x1bc634886f09273 0x1d1a24ec4550939) (w 0x24f636e893b8ed2 0x19fe002867f0cf9 0x20433d87870d45 0x49c092893f800a)) (q (w 0x4fe0a0813f00ca 0x77a0a0c19b0a6d 0x1b8a29bc0090022 0x1e543a646e38f2a) (w 0x189a4a1c7411283 0x1304320494588b2 0x25263c6878a928f 0x1a3c39146ef8dde)))) (q (q (q (w 0x1c8e497878e8d1f 0x23a4a5c3c908d9 0x8324a6c1770312 0x60c047494f833a) (w 0x1a1c355495182e6 0x1dac30f46878102 0x1a4e34984470d57 0x8ba4a9c185011d)) (q (w 0x136c32b4955834e 0x25661f3855492af 0x114c23e495b8a66 0x1a3c36f495d81a6) (w 0x25863ca878892bf 0x258e30f86570ed6 0x189a4b2c6910dc1 0xafc009496788a2))) (q (q (w 0x364075801292d3 0x7240ed801292d7 0x14c42d0856e92db 0x25c6229862692df) (w 0xbba4b9c77d0ef5 0x3dc17749758566 0xae406c82d492ef 0x25ee4a4876292f3)) (q (w 0x190a4bec44f0931 0x167431f497f8982 0x13ce27986609303 0x155a4c1c4e70cc1) (w 0x1e1c38449858bce 0x261e04084230d46 0xfa24c4c7950ec1 0x14cc313498b8066))))) (q (q (q (q (w 0x248e0708922931b 0x18f24c7c5ab0c8d 0x74c11549918b3a 0x61c47a49938b5a) (w 0x131c25988e8932b 0x1ffc0c3880a932f 0x130c0c3811e9333 0x26761af86609337)) (q (w 0x4a4cfc5a90c8d 0x1df43a247ab8f56 0x150c367c6cf0e8b 0x34c00949a1849a) (w 0x26963db808e9347 0x269e26384bf11b5 0x187a4d4c4c311e9 0x131c32349ab8892))) (q (q (w 0x26be0e5882a935b 0x4724d8c9390ef1 0x197a4d9c4bf01a6 0xa5c44a49b58bc2) (w 0x72c11349b7905e 0x34416a49b9852e 0x16bc4d649bb8572 0xd0c26d8658937b)) (q (w 0x267e263899e937f 0x128c4e0c44908d9 0x14cc4d1847e9387 0xd8c32f49a38c42) (w 0xfb420c49c58bc2 0x2726228847c938f 0x15124e5c2b705a5 0x1b3e2ee824d0d9e)))) (q (q (q (w 0x7824e6c1c305a5 0x273e117822d032a 0x1d8c4e8c78d0e85 0x275614a808e93a7) (w 0x1b423a1c9290e85 0x275e3c886d18ed2 0x8b2348c6910d65 0xbc2359c29503f6)) (q (w 0x23a4ecc1f7057a 0x277613889db82ba 0x277e0fb82bd05d5 0x7ec4f0c38d05e5) (w 0x1d1c3b4872093c7 0xe261c4808e93cb 0x19a24f3c93d0a81 0xf742aa49e98722))) (q (q (w 0x27b63b4879093d7 0x275e12689d70ca9 0x21e24f7c64b0cad 0x250c2b049f186f6) (w 0x27d60fb801293e7 0x12624fbc45308fd 0x19dc42549f987ea 0x27f63bc863a93f7)) (q (w 0x57c33546898d12 0x28061b482d293ff 0xbba501c1ff0455 0x71c5004a058746) (w 0x28262f08552940f 0x1982505c1c705b1 0x7141154a0d86c6 0x284613b808e941f)))))) (q (q (q (q (q (w 0x284e16182c10025 0x146a4fac0cf13e9 0x8f412e4a1589fa 0x28662d78644942f) (w 0xbba50dc1fb011d 0x26243a64a1d870a 0x8b40ca822e8e9b 0xe4c1ca808e9313)) (q (w 0x23ca510c3b9143f 0x5f44474a238cee 0x289e1b28660944b 0xbba514c36b0cc1) (w 0xa440474a2b8736 0xc640ae8a10945b 0xe220acc159062a 0x8f418c4387870e))) (q (q (w 0x2846280851a8713 0x23a517c1c1044d 0xaf44b44a318252 0x28ce280866a92d3) (w 0x23a51ac67111e5 0x18ea51bc39d073e 0xa5c1df4a398aea 0x57433588f89477)) (q (w 0xb5a51ec17502be 0xcec4144a3f83a6 0xc844404a4191ee 0x28960bd8a249487) (w 0xc4a522c5050cd5 0xdec1864a47872e 0x1c242114a49855a 0x292e29985528e13)))) (q (q (q (w 0x291a518c23b1461 0xe6418a4a478476 0xe66523808f0252 0xc4a523c50b011d) (w 0x61c1df4a4d847a 0x294614b8a2e949f 0x1e3c529c77d0e3d 0x195c37783ae94ab)) (q (w 0x8b252bc64b06f6 0x23fa52cc27d04e6 0x23a52dc84d0362 0x29760bc816d82da) (w 0x297e20380970809 0x14f2530c4490915 0x19522ddc5bb0b7e 0xaac19582cb0e46))) (q (q (w 0xfec2d383f68b7f 0x29963c3867a94c7 0x27e2533c5250a7d 0x1c1c21149f981fe) (w 0x9cc04746798cf2 0xe443354707814a 0x29ae33887ee94d3 0x29b602983df0831)) (q (w 0x1b9a537c0e308fd 0x3ec047496192c2 0x29ce22a849494e3 0xf8c2aa4a7589f6) (w 0x167c2aa4a7783aa 0x120253cc53107ba 0x29f62738a7b88a2 0x57e0af80a5011d))))) (q (q (q (q (w 0x16ac53fc1d50455 0x18ec49586549503 0xb4a541c5890ba2 0x2a1e1a38a85856a) (w 0x2a260c1829d0779 0x7760ee800b03c5 0x19520f1c7950e4d 0x2a3629f8a8b8c26)) (q (w 0x1fda547c5a10451 0x6d40d8882d0b4a 0x15d429e85450a4a 0xfd42cf8570905b) (w 0x3fc1784a918a62 0x2a5601189689527 0x3fc178811b023e 0x254e0ba8952952f))) (q (q (w 0x8ac2aa802707cd 0x2a6e53b81d51533 0x2a7632c86130a7d 0x1a2c346878f0e8e) (w 0x1552345c6db0dba 0x674121468d87c2 0x1a0438646db84ea 0x7dc17646818846)) (q (w 0x2a7e08682268e1b 0x2a8609182310621 0x2422551c5a10aa5 0x13143204aa58c52) (w 0x2aa625a8640954f 0x2702555c0ff05dd 0x175429f49c1879a 0x162c2a24aad8a4a)))) (q (q (q (w 0x3fc24c4aaf879a 0x1c6c3ca876a9563 0x1124317846d1356 0x149429e49ab8a4a) (w 0x2ad633b890e9567 0x21b255bc70b0845 0x4041784ab98c5a 0x2af60e982d29577)) (q (w 0xbb24d8c9b108d5 0x9b41204abf83fe 0x2b0e37883ae9583 0x20438987850d41) (w 0x2b1e2638640958b 0xb2a564c5a30c79 0x39416a4acb927a 0x1a8e3518080959b))) (q (q (w 0xb4a567c5d10ca9 0x27b43a34ad186b6 0x23a4f6c53d0e8f 0x1582569c29b0526) (w 0x16ac2aa4ad587e2 0x2b664bd860895af 0x12bc3204adb8caa 0x2b7652a846a895f)) (q (w 0x17142ab4adf8cb2 0xd9c1694ae18792 0x2b961e68ab295c7 0x11aa573c1e505e1) (w 0x14b449a4ae98c2a 0x17420c4aeb8a56 0x11b44f2853c95db 0x2bbe22484a1079a))))))) (q (q (q (q (q (q (w 0x186c32c87470a7d 0xd7416d4af18c2e 0xb5c312847e95e7 0x27be19589ee95eb) (w 0xbc4177827b13b5 0x2bde27384d293b7 0x2be615a834f05b1 0x11aa388c7110845)) (q (w 0x18cc436495f92be 0x18c44364afb91da 0x115424c4afd9212 0x2c0629a862695ff) (w 0x131c2d7805d0839 0x2c16077848c9607 0x2c1e3bd877d0ec9 0x412584c05d0459))) (q (q (w 0x2c2e08f8121016a 0x2c3631585890c75 0x1bda587c2f910a9 0x5e40a846f78eea) (w 0x1741174b1180de 0xaac19582ca9627 0x2c5e02d822c962b 0x11b258cc23d0349)) (q (w 0x225258dc61d058e 0x15453f4b1d8ce2 0x25a407f83f714ff 0x14c417682f30ae2) (w 0x19aa58fc5a103fe 0x2c8e1c88b218992 0x2c8c592c2f910c1 0x2c9e182880a9647)))) (q (q (q (w 0x15ba591cb23111d 0x23f2594c1fd0bea 0x1232595c5dd0bb2 0x183c2354b2d8892) (w 0x1e343bc863b0592 0x1e3c3be871f0f16 0x195c30a8468965f 0x1df43c6878f0e3a)) (q (w 0x18ea38ec77b0ef2 0x2cc62c4853f0c1a 0x18de30686370a7d 0x2cce020803f0231) (w 0x2cca59ac5851125 0xe541bb808f028a 0xef41df838b0726 0x2cde02b80aa9667))) (q (q (w 0x2cca59cc92b13dd 0xe2c1bb8147166e 0xb140c383bd077e 0xfc08f41478c9e) (w 0x14140478b3b8082 0xbe43d44b3d8a3e 0x2d060f18776967f 0x19aa5a1c63b091a)) (q (w 0x143459f8b45943e 0x51c14e8295167a 0x2c8c1228b0f030e 0x10407e808e828f) (w 0x110c14a805d1336 0xdda599c5171666 0xefc090838b028a 0x2ccc14e80571512))))) (q (q (q (q (w 0x2c2a599c5150a2e 0x2cec5a2808500ae 0x193c1628b33161e 0x143c28a8517048a) (w 0x51e5918147161e 0x223444981ff152d 0x145e3d7862b0c52 0x17454bc0ff023d)) (q (w 0x61431289da9617 0x140407f811f092e 0x128c443888d00ba 0x2cce3d7849f094e) (w 0xa8c59dc43f0a3d 0x15bc11689530cca 0x2c7c02e84c31652 0x224c443853103fe))) (q (q (w 0x16242bf85951122 0x1e343bc863b0aea 0x19c42ec865b0f16 0x2cfe3d78245112a) (w 0x2d161d083a3011d 0x2cfe59984d5167d 0x2d1e24b862505e1 0x12c428080ff03fe)) (q (w 0x18ac314888d1126 0x143459e4b3f967e 0xef414a866b0a1e 0x2cfc0c383911512) (w 0x2d2614e89d4967f 0x2c8c1a08b3f028d 0xc6c005823e828f 0xddc26580ed0576)))) (q (q (q (w 0x48408f8145016a 0x14341398b3d0142 0xef433586690a1e 0x2cf61c881870772) (w 0x91422d864f058a 0x2d2e18287fe967f 0x2c8e0a38b23167e 0x1fea59fc4a311c5)) (q (w 0x19aa5a6c2f9060a 0x2c8c5a6450f8a1e 0xe340474147828e 0x25a4177838d871e) (w 0x46c08f802300b2 0x130c0c38b4d01fe 0x2d3e223846e9647 0x1744cd80ff10d9))) (q (q (w 0x1f4c0a38b2305f2 0x5844ea4b23828e 0x15c24eac3b9077e 0x14c4047856d04fa) (w 0x203440783ef01f6 0x17402c848d169a 0x30408d812101de 0x11ac58685750afe)) (q (w 0x112425183050c76 0x1f4c59188ed0c56 0x1c9c0a381870986 0x1e343bc87890f2a) (w 0x1e3c3be871f0f16 0xd0433885d90cb6 0x23e40a3889b09aa 0x5840474727828e)))))) (q (q (q (q (q (w 0x7fc1fb85709647 0x200c3d888590a62 0xbe42ba8595116a 0x128c182863b161a) (w 0x1e343bc84850c56 0x19c42ec865b0f16 0x165445f4b518682 0x1e2c3c687790c76)) (q (w 0xd0433885d90cb6 0x7fc4b482f096a7 0xc1408c881700a2 0x32c07f87f502f6) (w 0x1f4c476886d0182 0x183c316846b1136 0x1e3c3be871f16a6 0xd0433885d90cb6))) (q (q (w 0x129c45f4b5196a2 0x22da5a8cb5116a7 0x18ea45bc57f0b2a 0x2d4455288b716a6) (w 0x1e2c3c687790e4e 0x135433885d90cb6 0x51c48781470682 0x1c9e01780ec828f)) (q (w 0x22de0bd818709e9 0x286a5a8c0f70231 0x2d4e17782ed01f6 0x11aa344c6890f15) (w 0x11aa5aac61d058e 0x3e424b4b578892 0x1864230854096b3 0x2d6e17c886688c3)))) (q (q (q (w 0x1bc0a44b5d8ce2 0x18ac316885e96bf 0x2d8e265831496c3 0x2382518ca3104c1) (w 0x169c4a74b658946 0x7044c48a5104b6 0x116c45b83be96cf 0x13d45b4c3610c9e)) (q (w 0x2d325b5c64f08b6 0x1a9a5b5cb6b052e 0x2dac58746a78eb6 0x147a3adc1471052) (w 0x130c45b843f0992 0x2db6077811a96d7 0x220a5b7c3f50935 0x195a5b8c4d513de))) (q (q (w 0xfc4cd4b739256 0x9ec5284b758082 0x36c1da801316ce 0x17414b83610286) (w 0x9d42f1825e8287 0x89c2d685a7041a 0x2c0e68029045e 0x266c05a814301da)) (q (w 0x2dd414b805d0242 0x130c45b82c5169a 0x206a0a1c64f08b6 0x50e0a1899b85f2) (w 0x1d6a5b3c38b1465 0x50e0a38b0f0286 0x219a5bac4a71165 0x28ec5a64b778b2a))))) (q (q (q (q (w 0x193c22d88b70692 0xb2c5bb8b2e9477 0x1b8427287db0196 0xcac4f787930de6) (w 0x129c51d88530556 0x135458782f910b2 0x1f720a1c75b0286 0x50a3adc3430656)) (q (w 0x50e0a3899b16ba 0x266e4498b1f1121 0xe6251dc23d0025 0x18ea1ccc3550576) (w 0x46258fc6290afe 0x23e25aec0db00a2 0x1641c64b798722 0x2da44474b7b823e))) (q (q (w 0xe3445b83b896d3 0xa5c14d83050f3a 0x193c447836116d2 0x194a5b4c14308b6) (w 0x2a0c4cd4b7d9256 0x266e33887af163e 0x18ac28b84b11119 0x2dfe02e81208a2f)) (q (w 0x22543388b391335 0x2e065a2889a9673 0x2da25c1c7af0286 0xe444874b6989ca) (w 0xe443e9838c970b 0x2e2607f849a970f 0x50c5c5c39b1135 0x8bc3bc8a38971b)))) (q (q (q (w 0x22443c581cf0f1a 0x22543388a8313de 0x21402b83a71666 0x1f7c1a184d5010e) (w 0x145c5c6886f0c96 0x193c22d8b6909ea 0x1ebc0a18b810286 0x254c1d0889a874f)) (q (w 0xe9c5a54a398f5e 0x116c27a81431472 0x2e0a1d3cb690c9e 0x21ba1d3c3a70532) (w 0xe9c5a54b339716 0x47c07f888c874f 0x2cda5c1c49f0946 0x7dc009806d0a1e))) (q (q (w 0x226c17782ed01ee 0x195a287c2bb0f5e 0x192c59c4add95ba 0x15c2878b8310de) (w 0xe9c3ef834309aa 0x116c5b484f50a2e 0x96a287c1430c9e 0xb9c12181190052)) (q (w 0x734028822703f6 0xaec15e896906e6 0x193c162850f16a6 0x50c5b483a70f5e) (w 0x4340e682268487 0x7ec5a982f312d2 0x13d41218953030a 0xe9c3d7864f08b6)))))))) (q (q (q (q (q (q (q (w 0x90e5a5814316d2 0x2e0c3c589291335 0x21bc028864b13de 0x2d4c28b82bb12d2) (w 0xa4414c867112a6 0x116c27a8147136e 0xd0c1d387af0c9e 0x13540a18b690fbe)) (q (w 0x243a121cb4b0486 0x2cbc16543738ce2 0xaac06584a70b2a 0x243c44187f5117e) (w 0xe9e3c986f30dc2 0x13545b5837316e2 0xe44327845b09ea 0x462287c3850eb6))) (q (q (w 0x104003803f01da 0x143c1c6499b801a 0x116c32788b71336 0xc1440b450f858a) (w 0x22dc28783bc9673 0x2ce2287c64f08b6 0x2e1c4cd808f148a 0xa5c14988b70536)) (q (w 0x116c32784f50a1e 0x50c5b48243058a 0x20a459e88348487 0x13d6327845b058a) (w 0x207a287c671105d 0x51c0a1824309ea 0x51e097814e8287 0x33c07a8459017d)))) (q (q (q (w 0x284c04780130252 0x974038823b047a 0x994037835504ca 0x284c18940bf86aa) (w 0x90e03882550477 0x98406780db1475 0x9561aa806f1622 0x53e1aa8a31029d)) (q (w 0x53c03882510475 0x2fe1aa80bf04aa 0x14bc34286ed0e7d 0x1e54355414f800a) (w 0x94609583148477 0x2c3a121c3550485 0x90c0a342559716 0x1ebc0a18255017e))) (q (q (w 0x26c458f40bf86aa 0x22345c188930892 0xbb407f805703fe 0x1ffc5c582ef16a6) (w 0x1f7c26d80cb060a 0xaec3d78895017e 0xe5c5a940bf961e 0x1ffc447818512a6)) (q (w 0xaec3d780bf060a 0x2e0205fcb1d161e 0x17140d3825f00de 0xc2c32a8b150462) (w 0x1bcc373878f0dc2 0x1dec3c187950efa 0x192c15587af0eee 0x221a0a3c3790656))))) (q (q (q (q (w 0x8a458981ff166a 0x90e2ba83050ffe 0x33c44384c30235 0x2244009858f01ee) (w 0x90c0e781cd0382 0x95618287ff0f5e 0x187c33e81910009 0x334063845f0eea)) (q (w 0x16f421181470e16 0x22143d683790616 0x1dac37382ab1112 0x135c32a87770f2a) (w 0x1dec3be878f0cae 0x97a0a3c64b0656 0x2d4a0c8c14b1542 0x36c0c843978f5e))) (q (q (w 0x27d411344f580e2 0xe5c03780570322 0x2c540d384f512d2 0xaac58787af0286) (w 0x2fc437832b0c96 0x73427a41918b8a 0x224c0ff82ed12d2 0x31c22f861f15d6)) (q (w 0x17140a38191019a 0x1b8432b865509ae 0x1bcc373876b0f1e 0x1dec3c187950efa) (w 0x145c12a863b0eee 0x22143d68143111e 0xaac58787af1112 0x2fc437832b0c96)))) (q (q (q (w 0x2cba0a3c3050ffe 0x1b8458a81a70486 0x32c4f787930de6 0x51c0c8c7df09b6) (w 0x51e05f886f161e 0x129c5c1805d110d 0x2c3c18287ff028e 0x6465128190828f)) (q (w 0x3fc0fd8a3905e5 0x128c447888d12a6 0x51c18287ff0322 0x2fc4378b0f0f5e) (w 0x4bc18a40bf963a 0x64630d853e828f 0x2e02121c5330349 0x1ebc18287ff0532))) (q (q (w 0x46212ac0bf161e 0x4c17580cf0436 0x3ec5ae89df12d2 0x1ffc1488299011e) (w 0x2fc58787af060a 0x24a458f42eb84aa 0x27bc5c188930f16 0xbcc437805103fe)) (q (w 0x2d4c07d82bb12d2 0x26dc1488299011e 0x1f7c26d83050ffe 0x1ebc122825505d6) (w 0x277212ac0bf161e 0x254c44742eb814a 0x95418287ff0522 0x2fe58e80bf0f5e)))))) (q (q (q (q (q (w 0x23f212ac7950dcd 0x29421cbc5910b2e 0xd841df44f580ae 0x13c1134517817e) (w 0x19ee33d80048a5f 0x19f60028a650d5d 0x2bb2353c6a70101 0xfd42b646ab87ea)) (q (w 0x15d44aa82ca8d5f 0x21b2373c63b16aa 0xbe41da83850716 0xef2385c0bf0692) (w 0x2a54177473f8722 0x12c407f811f0236 0x1f6c39f87f48ed7 0x2ddc42c477b85f2))) (q (q (w 0x2cbc30786e700ba 0x1b8438f8b1508d6 0x1e34379877d0ef2 0x27bc3c587930f1e) (w 0x224e17c8b4d10a6 0x183c373805d074d 0x1de4370871f08d6 0x1e3c3c686f30efa)) (q (w 0x2ce44f7878b0f26 0x195a1d3c75b1106 0x1cfc1d346e195d2 0x136c065875b1126) (w 0x284443643a78ef6 0x1b9e17c886110be 0x1c7e4768b0b117d 0x1c7a3adc43f011d)))) (q (q (q (w 0x128c253849f0e7e 0x3fc5bd876a8e3f 0x1c7c404880b1006 0x129c24f83050dce) (w 0x145c38583a70946 0x8fa05fc0bf0286 0x2d9446a43a784f2 0x836021820c8a2f)) (q (w 0x82a104c0430411 0x9d44a7420b8086 0x41602081048dcf 0x281a02fc03f00bd) (w 0x10b421e470b856e 0x10ee216843a887b 0x12a1f9c03d07e5 0xf041eb4037806e))) (q (q (w 0xf5e1e083da8097 0x17ca1edc43109f1 0xf041ec44f98866 0x17c621985f087b3) (w 0x3ca0f9c03b03e5 0xec0f840398072 0x7c602e899281e7 0x29b22f9c57914cd)) (q (w 0x114457b471f897e 0x7be31881ee8ed7 0x29123bdc2bb05dd 0xf1c575478b8746) (w 0x22de1928a569127 0x4fa494c04113a9 0x1a14002413f865a 0x1634180048d0b))))) (q (q (q (q (w 0x202341c6a50101 0x1aa404046a18d42 0x2ce35680b28103 0x9aa0c9c6b70325) (w 0x1c3c211426b8daa 0x170e3aa85c28847 0x187a352c76d0c3d 0x1dcc30f46a98ede)) (q (w 0x187e3b8861e8d5b 0x1c0a0c9c7950325 0x1da43a846b78ed2 0x1c0e3b487668dab) (w 0x1cb2382c73d0e09 0x1e34352470f8e7a 0x1c063be87008d4b 0x1b4a354c77d0d51))) (q (q (w 0x1bcc36646d38de6 0x2ce37980b28d9b 0x1a82379c7850ead 0x1e1c33d46a18f0a) (w 0x1c263c387088cf7 0x1b0235cc7750d71 0x1ce434c46c18eea 0x1639c80048d33)) (q (w 0x108a040c7390101 0x1bb434d44238e72 0x1a7e376869e8d37 0x1b1235ec6ed0d79) (w 0x1bb434246c58dda 0x10bc1e183f28d0b 0x1b9e02186e687e7 0x4a376c0450025)))) (q (q (q (w 0x1ec4009472d8f66 0x1cf63d080128e73 0x4a3a8c79d0025 0x1f0c00947558fa6) (w 0x1d9e3cc80128eaf 0x4a3b4c7bb0025 0x1e94009476d8f6e 0x1dc63d780128edf)) (q (w 0x4a3b9c7a90025 0x1f3c00947758f96 0x1e163df80128efb 0x5623c3c7c70025) (w 0x192c2df41598112 0x1e363388a828b7f 0x8ea3cac6250901 0x13c05547998a52))) (q (q (w 0x2a9410287548f43 0xaec1cd831a8f63 0x2b4c07d877a8f67 0x1ede1c28349076a) (w 0x202a3dfc057011d 0xa824a7c8ef0b22 0x14c44ac4955810a 0x6bc55649938b3a)) (q (w 0x26c614386089337 0x207a4eac4f70cd5 0x188424a49dd933a 0xb524f7c3f50ada) (w 0xb4a4fac2b901aa 0x2aba503c2b7038e 0x18c1264a318baa 0xa6c5104285850a))))))) (q (q (q (q (q (q (w 0x66c3134a21877e 0x28ee29285609473 0x17da522c3cd0a81 0x1cfc3348a5784e6) (w 0x33449a4a658722 0x29b615982d294cf 0x180a541c27b0415 0x6541054a9593a6)) (q (w 0x14fa550c2f104f6 0x13f43354aad835e 0x2bb64e886fe95d7 0x197257bc4070a82) (w 0xe3c56945e18bc2 0x1a72585c3bf0772 0x92403482370cf2 0x13dc2454b1d849a))) (q (q (w 0x171c293853e965f 0x2ce61b18b0a966b 0x8ea59ec1d705b5 0x11b25a5c3c5078e) (w 0x137a5aac3c50782 0x11b226fc6810e62 0xf62213c46b084e 0x1a1437a82af0f32)) (q (w 0x1f5a1ecc7110cf2 0x181a340c36906d6 0xb5237ac42d0866 0xdac3ef47318566) (w 0x764477479986be 0x17b455b4b5d9052 0x2d9633d867f0d46 0x354073c0e70f55)))) (q (q (q (w 0x2da6316883681ab 0x29825b5c4fd0a39 0xf242ab4b718c56 0x9a4562843a96ef) (w 0xbba562c6030c12 0xe441764b7b8722 0x18a42ae4b818566 0x193421387109707)) (q (w 0x14cc2ab4b8b8c2a 0x2e3e1c883b8971b 0xa845c8c2730cd1 0x2e562f5855c9727) (w 0x261a5cbc4550c4d 0x1f0646388a30f82 0x154a451c0c11295 0x18025ccc5310b3e))) (q (q (w 0x8ea5cdc42d0866 0xf04234414f829e 0xae43b94b9d878a 0xd741ad87d6973f) (w 0x1fac1b388289743 0x1ef445089869747 0x1f444558986974b 0x2b460ec8ad0974f)) (q (w 0xb6c15c82b701cd 0x8142b740e785a6 0x1f844c34ba98a6a 0x14a433f47978f2e) (w 0x2e0c46447e1956e 0x10cc21785230a62 0x2e0e30c85609193 0x255a5d5c5270a79))))) (q (q (q (q (w 0x5425d6c64b0662 0x149c556406f80de 0x2ec6225846c975f 0x11a25d2c8c51749) (w 0x189a5d9c78f14a6 0x1a0a5dac4590572 0x11b25dbc3830702 0x69c30c82db0182)) (q (w 0x294c3a285450a7a 0xae415b87749773 0x2ef615982d69777 0xadc0ec81db0e79) (w 0x2efe16a82db0572 0x2f063ec83611031 0x2f0e41483610fd5 0x2b6a510c35b1441))) (q (q (w 0x11a25e2c5d9050e 0x8225e3c53d0c32 0x15c42b6820984fa 0x2f2e1ae82d49793) (w 0x19525e6c5dd1559 0x17745e7c93b0f22 0x17a42ae4bd1979a 0x35415c82d497a7)) (q (w 0x39c0eb81c70f56 0xcf441c881d0fba 0x35618e83370676 0x1f72073c97b0c05) (w 0x188423f4bd586ba 0x2f661ee855517af 0x2eba5edc2b305e1 0x81c5384baf8b9e)))) (q (q (q (w 0xe34538c2ed05de 0x28562708a1497bb 0x146c29085050eb5 0x11f401883e88eb7) (w 0x2a844ba4bdf88f6 0x287615d8a1c92eb 0xb4a550c3c90829 0x2f860e582b5069e)) (q (w 0x8fa5f1ca950a79 0xb0c1284be5833a 0x29361608a4c84a3 0xfca5f2c27517c9) (w 0x112c2b0867b0df2 0x19a237cc60f0892 0x19525f3c27b04fa 0xa2c2ec83af0dde))) (q (q (w 0x35619280d48ddf 0x21aa5f4c6a90f1d 0x4a5f5c8530c96 0x74c16d4bed87c6) (w 0x29f61f18a7c97df 0x11f25f8c4e708f9 0x14c42b84bf38c4a 0xae415b8bec97eb)) (q (w 0x199a5f6c2d715ea 0x16ac31f4bd397a6 0x2fe6387875297ef 0xf9a5fdc02f0aa9) (w 0x27942344bfd8062 0x17da600c53d17ff 0x300e335866704fe 0x12e431e4c0589fa)))))) (q (q (q (q (q (w 0x301e49c87288c7b 0x3026224846b0912 0xefa605c4eb0cc1 0x303e0bf8c0d853a) (w 0x1572608c3930bed 0x55c4c3474d8e9a 0x12f625e8ac89827 0x18fa564c5d50c05)) (q (w 0xcc1f34c158b4a 0x30661ef8a6e982f 0x38c23f80270239 0x307606e82d49837) (w 0x122260fc44f08f5 0xa9c5734c218892 0x48405a810495cf 0x1a8434e80689847))) (q (q (w 0x154660b85508d3b 0x21e2350c1cb1401 0x2b4c1db4c17954e 0x309e1ad8a6c984b) (w 0x1054614c3c90a79 0x184c5be863a9857 0xfc42044b7d8c1a 0x2bc01c4c2d8b02)) (q (w 0x17442c58ada985f 0x30ce0f285629863 0x30d601380330455 0x30de011802f0455) (w 0x17262e486490ca9 0x194a5e5c2b31795 0x2b6432d4c398c26 0x5bc1c68c2495b3)))) (q (q (q (w 0x14f2612cb0b02fe 0x184c5774c3b8c26 0x2f4e27b8bd2987b 0x1b543904c3f9282) (w 0x310e2d286449883 0x311629885330419 0x14f4576caed0809 0x2f8e2e88be2988f)) (q (w 0x312615b82b90f55 0x1c24625c73307b5 0xee40af866a989b 0x57e14e8295143e) (w 0x1962627c1e50455 0x30ec32a4c518c2a 0x2c84608866698a7 0x27fc3834c118992))) (q (q (w 0x31561c883b9076e 0x182262bc17b077d 0x23a04ac095012e 0x151204bc17f02de) (w 0xf344e1416f8362 0x56c08e417f8196 0x3ec08f4c598242 0x17d41c9866898b7)) (q (w 0x317e3a1853e98bb 0x293e1b18297149d 0x25f607f84ab12f9 0xbca630c0f71365) (w 0xe340478c6381f6 0x1f82632c29d052a 0x79411347e18a4e 0x31a630c853c98cf))))) (q (q (q (q (w 0x2ba43294c6b88da 0x116405b84d298db 0x1bb4020849c816f 0xc3224ec0130ed2) (w 0x7244e54c6f865a 0x9dc13d81a49397 0x714376857098e3 0x2aea639c53103aa)) (q (w 0x2841154abb857e 0xaf43764c758452 0x31e601383ec98ef 0x31ee18082f710a9) (w 0x31ec3ff82f50ff5 0x15a62b483f898f7 0x31f608d8023023d 0x31fe15e820505e1))) (q (q (w 0x2c4a640c05b045d 0x15dc2af4c838b5e 0x27fc1de455f8a4a 0xb6a642c08f143e) (w 0x15dc29f4c8786ce 0x322e2e88c898a4a 0x1dc2646c385076d 0x2092647c2bd057e)) (q (w 0x209a648c88b0516 0xb52649c88d0516 0x274c29f4c9586a2 0x273615b89cc992f) (w 0x32660e181d10ea9 0x8ba64dc64b182d 0x327e02a8c9d83aa 0x3286195832f1031)))) (q (q (q (w 0x328442783271065 0x328e0ff82f09943 0x15602a83e1082d 0x123220bc1ff0bed) (w 0xaf43864b839706 0x32960e6822e8e1b 0x8b2653c299009e 0x322a654c229004a)) (q (w 0x1232655c5d1179e 0x252438786550c2a 0x14942b0874f0ea6 0x1232656c62f0ba2) (w 0x184c30a856117f2 0xe841764caf8c5e 0x31d41514cb183f6 0xcc43ef4cb38452))) (q (q (w 0x10402182f0996b 0x32e61f4847e996f 0x135429e87470cb5 0x32ee23f847d0792) (w 0xb5a64dcc9b0ca9 0x32f622989270c4a 0x311c4a085ff0ab9 0xf342928ae50e82)) (q (w 0x1d363a68600997f 0x33061a081b50595 0x1e3c5298745178d 0x105c1764bc78cb2) (w 0x105e658839113d2 0x330e020804305e5 0x17540da8acb1911 0x1c3e3878748998b))))))))) (q (q (q (q (q (q (q (q (w 0x25a663c027044d 0x33261df83b70726 0x170e2f582370b85 0x326e18e83511935) (w 0x19a2665c675111d 0x5841764ccd8736 0xf4449a4ccf85e2 0x149456a43cb8796)) (q (w 0x15ec51d4ad58af6 0x33460d38c8a9477 0x25a669c2570bcd 0x25e1db83b9052a) (w 0x335614e804f045d 0x335e0da85d51911 0x84a66cc6250929 0x1141fb4cdb8d9a))) (q (q (w 0x18644a5855487ef 0x1764480494b8a46 0x2fd62d08bf499bb 0x14ba53fc5ad14fd) (w 0xaec1764cdf839a 0xf342364ce1870a 0x33960da883099c7 0x3202297c29d0a5d)) (q (w 0x7fc5fa4c81853a 0x33a615f877499cf 0x33ae292857b0a7d 0x47a39dc73b07b5) (w 0x33b60428057020a 0x17c2677c7470cb1 0x27c02f4cf18b9e 0x33d662c810499e7)))) (q (q (q (w 0x33de07081d105ad 0x336a67cc23b0e81 0x9bc1064cdb808e 0x1445408cfb845e) (w 0x257e4af82ca9503 0x3bc02380c10239 0x1a3c246840708da 0x1d043a481e30e0a)) (q (w 0x14942bd83cd0a82 0x33f625083f10892 0xf342b08c4108d9 0x149422483f10942) (w 0x1c441f98b949883 0x67410543f38df6 0x112c34283f28df7 0x21fe60b887e87e7))) (q (q (w 0xfea1fcc04507f1 0x11453143fb808a 0x2e5615a8c4894c7 0x2f022b4c0430ad1) (w 0x2140ac4ba19742 0x1ec63d88ab882b3 0x327a5b8c4a316e1 0x16b402a4bc18b5a)) (q (w 0x2b962bd8ae480ab 0x27fa624c29919bd 0x168463949ff8746 0x27e625989f898e7) (w 0x276a53fca7f1535 0x1f943cb49db996e 0x1f964688ba68f2f 0x1bba4adc00b12b5))))) (q (q (q (q (w 0xf041e546ef8cea 0x2a6e3178cfc8797 0x2d925d3c581197d 0x186437c4b658866) (w 0x2b1637a8ac48df3 0xa921e0c3c107b1 0x1bba14fc29f010e 0xf1437c42a58676)) (q (w 0x1bbe2bb8cac87b3 0x2b1237cc0870bed 0x15c08c4ac58076 0x14d40e08b18993f) (w 0xd540a34cad8582 0x1404258851a997f 0x325606e8c9499bf 0x136c22484a115b9))) (q (q (w 0x2d6622b8b5899fb 0x28c50f4cff8a02 0x340601f85010a3e 0xee413880a11645) (w 0xd2591c03f077e 0x1c8c32c4d0387ca 0x31b2391c64b162a 0x2f1a636c9391292)) (q (w 0x1d72682c5dd079a 0xadc5cf4d078102 0x17740d789d6973f 0x342e1558cc09a13) (w 0x34361e684a718d5 0xc4a5b5c4e516d5 0x2a45b54d0f8716 0x60466483b9143e)))) (q (q (q (w 0x69c5794b6b8f52 0x21845b5886c9993 0x3446636877896d7 0xd540978a130711) (w 0xe263058654825f 0x284e25a84c707ed 0x22e2689c5d10a89 0x22d268ac8fd0b26)) (q (w 0x345668a858d0b32 0x20344088577101d 0x15f42c68904901f 0x23ec2c188fc920b) (w 0x4ba407c80f120a 0x23ca097c00f0016 0x244247dc80b051a 0x241647f890b0ba2))) (q (q (w 0x20ea656c1f91959 0x30ba68bc307060a 0x19f606680c70cfa 0x21a2617c49f0241) (w 0xbb268ccb4d05ee 0x50c4454d1b840a 0x24ec3c78a8c9a3b 0x31b268fc6dd125e)) (q (w 0x37416d4c6d8182 0x20441cb890a9a43 0x349617e88129a47 0x25a693c7ff0ff6) (w 0x25e1a58c0f070e 0x175466b85771529 0x34a62f2865e952b 0x34ae0e281c10bc9)))))) (q (q (q (q (q (w 0x2b92696c0e517d9 0x27ce29283f113e6 0x2f2a697c0dd1795 0x72c16d4bcb81d2) (w 0x3040d382da9a63 0x34d61a982d49a67 0x2bca69bc0f705e1 0x29543294d3981ba)) (q (w 0x194e1e685d108d2 0x4a69dc0e105b5 0x7240ed8d3d88a6 0x350606e87309a7f) (w 0x19526a1c17b0769 0x137432d4d458bb2 0xd9c6a04d478bae 0x175e2eb865a9a93))) (q (q (w 0x6ea6a5c3f10911 0x34b2002c0050d76 0xa5c05f41bb8956 0x34b60e88d3a8d77) (w 0x35026a6c49f08d1 0x16944bf4d4f86d6 0x354e37987129aa3 0x2ab26aac3e10025)) (q (w 0x14fa556c5d50b1a 0x18345564d578b1a 0x16942d18802955b 0x28c054822c9ab3) (w 0x11ec018847c9ab7 0x357e01383e89abb 0x1faa6b0cc73151d 0x51a6b1c4e309d6)))) (q (q (q (w 0x18cc47541478736 0x18cc3f44d6590d6 0x141c3354d678fb6 0x52426581509ad3) (w 0x132e16187848293 0x2182279c36d09e5 0x217a6b5c8e10c66 0x18cc4724d6d8c5e)) (q (w 0x18c46b64d6f90ca 0x2f7e2288bde9adb 0x23c46b8c62f11c1 0x218c31988e29ae7) (w 0x216431988b09aeb 0x35b66b68d6e9aef 0x35be22785070929 0x28cc33386f91689))) (q (q (w 0x2182022c0450a02 0x35e647886f98c62 0x289e6b28a271acd 0x23ca05ec0bd09a5) (w 0x18bc4764d658cea 0xdb46054d679212 0x23bc57288f09817 0x315662a89e89af7)) (q (w 0x35f645f85af102d 0x35fe469863310b9 0x243a6c0c2e70ae1 0x165c45c4d838b2e) (w 0xaf4674459b8b36 0x361615d862699d3 0x28aa6c3c3df0905 0x16544084a2b8576))))) (q (q (q (q (w 0x4bc3ba4d899006 0x13ac19f87f0825f 0xc7433089b51062 0x26d615f8c76867f) (w 0x2fd263bc50b092d 0x22d26c5c1ff136a 0x22e26c6c5950b12 0x36366c688fd0b1e)) (q (w 0x14c453b8d8b0c4d 0x17a46664d8f8b42 0x15c465489b49b23 0x241a654c62303fe) (w 0x23926c9c8e90c5e 0x23966c986290c56 0x364e43783290fbd 0x364c19a831f0fb9))) (q (q (w 0x365655c89129b27 0x23fa6cbcaa51225 0x19d44854d9997ea 0x15cc531856e9b37) (w 0xe6658883989b3b 0x205a588caa711f1 0x29126cfc89b0602 0x359a6d0c60d0b26)) (q (w 0x16bc1fc4da3982a 0x2bfc3228da58b4a 0x368c57fc4b501fe 0xbac01782269b47) (w 0x369e0288c7d023a 0x46253fc5a114fd 0xbc46548c3705d6 0x36a602881ff05e6)))) (q (q (q (w 0x367e6cf8da31225 0x2bec25a8c4318f5 0x2bee6cf891315fa 0x482073c0e70ca9) (w 0x1640474afd82f2 0x2bf602c8afc9b3f 0x29c665b8b4514e1 0x202a6d1c04d0241)) (q (w 0x2a9c4478dab8602 0x75403580349b5b 0x283e0fb8a0e80d7 0x36be65b8b4516a5) (w 0x2bfc5538c151ae5 0x8142b84aff9b5a 0x20c41cc887e9b5b 0x1f2c18e8333063e))) (q (q (w 0x36c067812e8733 0xc7c1cc883110fe 0x166445d412f8666 0x10d421f85e90c0a) (w 0x197428e86670b8a 0x1b7438184e309fa 0x1fc4275812e8733 0xc04409412f866a)) (q (w 0x36ce57f88971b63 0x14042588455092d 0x1404022849a9b6b 0x1dd2022c0ff0962) (w 0x28be6248299145e 0x188c6dbc5f51b39 0x36e60ff8daf011e 0xdfc214801b0d39))))))) (q (q (q (q (q (q (w 0xc34126854306fa 0x1b7412a86d11276 0x183430586110dae 0x150c1e98b1c8037) (w 0x1ba437587450da2 0x8d449f45438c1a 0xc34188837d06fe 0xb2c06680c70a86)) (q (w 0x48c1ac887f0036 0x4d4275814b02a2 0x229c466860b0c22 0x369c674401b8f92) (w 0x48e3e582f105e6 0x23fa188c4e717bd 0x31d441885a1036a 0x3dc6dc8057145e))) (q (q (w 0x69c0ff87cb01f6 0x312467288fe86b3 0x188c6748b4514fe 0x1f2c1ac82f105e6) (w 0x1754577435983fe 0x23fc2ba890b0182 0x236c45d81191062 0x6145178a7f1b52)) (q (w 0xafc25d84c300ae 0x48c6dc862319d2 0x1f2c306878b05e2 0xdf647281ff11d2) (w 0x30dc27884ed01d9 0x236a1bfc5a70eb6 0x2fd447f83111462 0x24ec1bf88bb07ee)))) (q (q (q (w 0x48406082cb0dba 0x21c1ac82c50c22 0x3dc5178831030a 0x36e402b890b03fe) (w 0x1f2c472837d01f6 0x18400d87f08623 0xf3457789a10196 0x2fd447f858b0baa)) (q (w 0x42c46d88bb07ee 0xa2c18884bb0986 0x61451788311216 0x3dc6dc809100ae) (w 0x1834097837d01f6 0xd640ff88e90f96 0x366200dc8f511ca 0x236c45d83f71462))) (q (q (w 0x30409084bb0986 0x1e3c4b287450596 0x19d42ec86550f26 0x61451788311216) (w 0x3ec07b8db900ae 0x6c488833706fa 0x23940ff835911ea 0x6e3e5860b0c22)) (q (w 0x48c030c4b111e9 0x23c3128c768247 0x23d2097c0ff1b5e 0x4bc02b811f030a) (w 0x36c0678774825f 0xcde0bc81190623 0x7ec09780610035 0x48c00d80ff0f96))))) (q (q (q (q (w 0x225c6d9801b01fe 0x202200dcafb15fe 0x31ea091c7fb0c66 0x1efa097cc150036) (w 0xd6608d812101fa 0x4bc6b684af1af1 0x73c504412f8036 0x7540e2877486fb)) (q (w 0x150e2718cde86ff 0x1f2c33385f512a6 0xbd444b469d8a02 0x4bc00d86e990d2) (w 0x4be0138cb88037 0x77404d8d030025 0xaf459c83bd011e 0x42c088810f01f6))) (q (q (w 0xbcc176804101ee 0x31741c889e90ace 0x32c26a8a268223 0x1d24347846d08d2) (w 0x35fc1e681b11b42 0x4446ba8d770246 0x190460a85a3093e 0xb14307864f0c7e)) (q (w 0x44658889471302 0x1324267814b06ed 0xef40478ad30136 0x42c08780fb18aa) (w 0x159c67082f30082 0xe4462e89e90cd6 0x18fc32084c51ad6 0x44658882c50222)))) (q (q (q (w 0x202a091c94711a9 0x2aa408846eb85ee 0x1efe5548d668223 0x44432084b51ae5) (w 0x61c532493f8036 0x254c2578d6c92a7 0x6c08887bf127e 0x81c4a88c7c8223)) (q (w 0x1f2c17782f319d2 0x33a468d8774895f 0x23c10382f28f7f 0x24fe0c18173021e) (w 0x254e1c880ff095d 0x16e45eb8d8114e1 0x14c013804d07ee 0x1efc071812100a2))) (q (q (w 0x26861c884af01ee 0x28260ff8c650459 0x23d2513c1111225 0x3041ccc2cb0732) (w 0x1344098121035a 0x3ec3df808f1692 0x317430884af01ee 0x2ce4418890b067e)) (q (w 0x1f2c1c883bd0502 0x299600d8a270222 0x28408c803117f5 0x33a40ff85670542) (w 0x2bee29882ef05e6 0x29f446d80cb0731 0x23c5a48813035a 0x3dc08580fb0f7e)))))) (q (q (q (q (q (w 0xa043f88a6515f6 0xef448583651062 0xe444f48c551672 0xcfc62e87cb0c22) (w 0xcfe088801b144e 0x18cc474869d11e9 0x444513839990d2 0x24f4556433f867e)) (q (w 0x2d2406588130596 0x12bc4d080fb11b6 0xe441de861112a6 0xd943f8831d1216) (w 0x2ce441881b518aa 0x31744a8833f11fe 0x44400d87cb144e 0x236c25d88f4895f))) (q (q (w 0x28c44d488ba8d3b 0x32c16586dd1276 0x1fc40da84af0d3a 0x242c18e83651062) (w 0x23fc3088c551672 0x289c62e8951067e 0xe64088801b0f96 0x125a19fc111144e)) (q (w 0x7fc63243998a0e 0x184608888f4895f 0x184249ec0fb1409 0x21a41c8861195d6) (w 0x6c48988e90c66 0x284447a49538222 0x44430889129343 0x47c68088f48c23)))) (q (q (q (w 0x244c4a9801b0c22 0x346440949a98222 0x29d42b58d61140b 0x3e447a85010cce) (w 0x18441c889531352 0x26a6088801b1226 0x30439184d51341 0x204c09081ad0bb2)) (q (w 0x2b4c5a480a11062 0x287c1ca89531352 0xe2c43f832b0f96 0x244400d89130c22) (w 0x242c0308111067e 0x204a4d0c9530222 0x15ac2b280ed186e 0x29d450a84e514b6))) (q (q (w 0x48433380c10e46 0x33fc5088d0109aa 0x21fc19588f50a02 0xb142e886110716) (w 0x244c19f89110036 0x4444d088ff12a6 0x254c03081111216 0x44400d89950222)) (q (w 0x142c544808e80c3 0xaf43358be70416 0xe4407f82ef05e6 0x241c318891310d2) (w 0x4443e5806111ca 0xf8c537401b8036 0x3b6181889a80c3 0x7fc17941118036))))) (q (q (q (q (w 0x142e25888f8867f 0x15965fa89b505e1 0x1592308c3030035 0x6a2b2c1ff1b52) (w 0x15c1c64723860a 0x47c3918817067e 0x18ac47680ff0fa6 0x142c00d8ab90222)) (q (w 0x44600d862b11da 0xe364a8820713c1 0x23b407f811101da 0x6c3158ab90fa6) (w 0x44621a840481db 0x2432285c45513f1 0x23da483c6730cee 0x330c62a49538ce6))) (q (q (w 0xc42aa49958722 0x7fc53f8d8a9343 0x184444749a98c46 0xef4257880a8c23) (w 0xe4462e8cc312a2 0x184607687230c22 0x12cc1fa850714e5 0x27e6523866a93c3)) (q (w 0x6c316861110c1 0x101c52f80368c23 0x202407f8db4944f 0x1c8c076801b0c56) (w 0xc0c4464a478c22 0x299600d862b14b7 0x2a2466180fb1b71 0x3b45328391067e)))) (q (q (q (w 0x12c45a34a65948e 0x7fc532850101fe 0x291e30880ed148e 0x18b4523830310a9) (w 0x7e427a4a658036 0x13b407183770ee6 0x138c4354a6f828a 0xe2c537885d0286)) (q (w 0xa745448359077e 0x284428f8443010e 0x33fc53283a9030e 0x1ea428084b113c2) (w 0x18445238b610ff6 0x18b416280ed0e46 0x11447840ed8036 0x3b44728aa510ca))) (q (q (w 0x6c31a86290c5a 0x36b2022c8510037 0x74465c40ed8a6a 0x7443ba414385ae) (w 0x5e44ed46118386 0x33c06d877c8e47 0x2786068876c90cb 0x291e06880e10ee9)) (q (w 0x46402fc02500bd 0x1fe2532c08502ba 0x1c8a537c303060e 0x36c3b74723821e) (w 0x29f60778b7094e7 0x32dc1a989230e61 0xc7416d4a7f8566 0x2ab60eb8784954b)))))))) (q (q (q (q (q (q (q (w 0x2bae06880e10ee1 0x1f5a57dc5910c75 0x364c41c4aff866a 0x4ac5af808e9623) (w 0xfc6cf4b47801a 0x9d613a86fa96bf 0x1bee47484c111a5 0x42c5ed819514fd)) (q (w 0xacc1a982d505a6 0xf345ff854094ff 0x2a0c5ed4bd78a4a 0x76c0e487849507) (w 0x330c50d82f297bf 0x15c0bc81189437 0x101e1f8840697eb 0x36c5fa816d0231))) (q (q (w 0x38416b416d80a2 0x344070876897f7 0x70c0e88768986f 0x70c0e8876c98ab) (w 0x31ee067878498ef 0x19ee33d86bf01e5 0x1e1235fc0db18f5 0x7443c24c7b81c2)) (q (w 0x7ec1134cdf8386 0x211419a87e899cb 0xa4414c808e99ff 0x1232680c1c1044e) (w 0x195a057c44d015e 0x26d45584d038d12 0x27c4ed49b58c4a 0x3fc558c11d0236)))) (q (q (q (w 0x359e1a982d29a33 0x35ae292857d1799 0x20ca588c3231621 0x111c2444d6d869e) (w 0x47c05389da9ae7 0xf84009896901ee 0x16b4507841b0832 0x38c3ba4d7580ba)) (q (w 0x123c1f888ae9aef 0x10645078d549af3 0x35563e588ff0b5a 0x7fc2d08c731405) (w 0x35fe071877098e7 0x26ce4d980e30dd9 0x35e26c0c2bf0f09 0x3dc08e4a6194c2))) (q (q (w 0x276463d4d7981a2 0x1040e1801298f7 0x39408e82d719ee 0x74c69e8cb89b17) (w 0xfc07282d70386 0x362a69ec05d00a2 0x362e1598d3d1af2 0x364e65c803308fd)) (q (w 0x36660ed81c90ea1 0x15026cfc0710291 0x6544c94da187aa 0x14c45e485710016) (w 0x15b40ca82089327 0x2ffc0b742098ae2 0x197c33085c509aa 0x2f2615a8d3482df))))) (q (q (q (q (w 0x2ffe17d830710d1 0x2ffc42a82ff112d 0x264a693cd2717ff 0xb41f449938b3a) (w 0xad44918d349b53 0x7240ed87749247 0x6ce0d98da09a6b 0x36864e380330831)) (q (w 0x26b250bc1c7142d 0xad464a45a38b46 0xb0e1618944992b 0x2cf224dc0fd0935) (w 0xf842ac494581c2 0x20cc192881c8ab3 0x35fe0698d7e967b 0x1dca556caad05b5))) (q (q (w 0x12623b9c1c303a2 0x115c07c86431b4a 0x2ec60638bb09b4b 0x1dc26d6cbbb05ad) (w 0x36ce4e689bb1a5a 0x26ec3b68c771a75 0x72c6904db5939a 0x2bf462c808e9a43)) (q (w 0x74c0a14db981ba 0x163c2dd414385ae 0x2fc62288bf09b77 0x1e12540c5ab1501) (w 0x27346968dbd9376 0xae406882d69b7f 0xb6a6e1c7851b83 0x2c5404dc599be)))) (q (q (q (w 0x371e31182d69503 0x268a6e4c4db0fd5 0x3843aa49a381c6 0x34fc23f4dcb81a2) (w 0x1d5253cc3dd14f2 0x27344dd8c991a76 0x37360ed82da9a7f 0x272c3aa8dcf81c2)) (q (w 0x364c60c87549ba3 0xb6c16a8625056e 0x20d26e9c0e51376 0xcf419d87f51a42) (w 0x321e06e8c869a43 0x1a8238cc69b0e31 0x65c0094dd58566 0x7440e187869baf))) (q (q (w 0xd3c0ec82d29bb3 0x2b8e0e58ae29bb7 0x35618e8a8501a9 0x292a6b3c2b51acd) (w 0x25dc3ba4a4b8392 0xacc41881d7038e 0x377e15989769bbb 0xbb4189819d0025)) (q (w 0x330c15982db01c2 0x71c3a8419d9bbe 0x1cf26f0c7f703ae 0x37840e581c303a2) (w 0x35b61a98d6c9bc3 0x378e22484a308d5 0x1d9a6ccc1d31b31 0x1f526f2c7d503a2)))))) (q (q (q (q (q (w 0x204a6f3c7fd06a2 0x2fe42b14de98c22 0x2fe625083f1165a 0x37ae18083071099) (w 0x37ae6f58a6f1025 0x31026f6c30311d1 0x2d045964c418af6 0x11242508d4a9683)) (q (w 0x7240ed87869bdf 0x20c46a487f09be3 0x37ce253863a9a93 0x321a4abc33d12ad) (w 0x291c16a4df58396 0x37e61b4870b1bef 0xce40b48289075d 0x13641e9846882d3))) (q (q (w 0x37ee0e1877c8513 0xd4c6b389bb1b31 0x17445e78d129bfb 0x24ec5184bcf879a) (w 0x14d467b80129bff 0x75c0e387749c03 0xfbc2ba8b429c07 0x1e0a5a1c5730ade)) (q (w 0x130c59d4ac39586 0x29ce0678a729677 0x149451d8ae70475 0xa2c5644ae79282) (w 0x381602b81209593 0x1fea703cbff1025 0x38265ff8e0705fa 0x217a705c2fd10d5)))) (q (q (q (w 0xbf445d4e0d85fa 0x33ec61a4e0f90b2 0x38464dd8de099f7 0x3822634cc6908dd) (w 0x4f42344e098752 0x294c3a28c6a9c27 0x17441e686550f1e 0x2f3e2c58bce9c2b)) (q (w 0x2b9a4e0c4a11381 0x2b9e1f881e3160a 0x2b8e4138ae30fd1 0x385e0ce8ddf1bc1) (w 0x325664a8be10fad 0x1df270cc0ef1659 0x32b416d80e101a2 0x32b641981cb1ada))) (q (q (w 0x40e0208103011d 0x330c6b380e11bad 0xd4c39883131bbe 0x37e44264cc38576) (w 0x18642374d679062 0x377e02b82269baf 0x2e7a1bec53106f9 0xd6c6984b9f8566)) (q (w 0x386e1af89cc9a63 0x327a539c0dd14e5 0xd745b54c9f8306 0x346e15e8d1a96d7) (w 0x2c4250bc34f142d 0x18bc56a4b11826a 0x306625f8c1895ab 0x36926f7c62f1bdd))))) (q (q (q (q (w 0x61459d4da5896a 0x31063178c409677 0x1aa355c4b30d55 0x3c680406b809e) (w 0x5b6003816c9a03 0x27ca2e1c64d0b85 0x16842b2464d8af6 0x27ce0038da68acb)) (q (w 0x2d1a532c16114c9 0xf1c3f04b4786aa 0x1f863178a60878f 0x2fe2530c31d1a41) (w 0x18ac5a14bf98c5e 0xfce30783f29687 0x376a588c3a91621 0x169c3554d21856a))) (q (q (w 0x170e2e585c28d57 0x2a022e5c62f0c99 0x15ec5eb464d83aa 0xfce22483f29503) (w 0xacc1b48e111401 0xdf62d0837c97af 0x369e3f88d4f1099 0x2f844dd89cd0e79)) (q (w 0x31a26edc2b519ee 0x2e522e9c3d30ba6 0xda435082db01c2 0x2c443fe881d0396) (w 0x1052588c3230672 0x26844ac4b9596be 0xd3c6ee819c9343 0x1b143af4c699062)))) (q (q (q (w 0xf401d85608d8b 0x1d7e0e88dfa807b 0x377607081db05ad 0x37ee02e80511971) (w 0x1dba6d1c0e31b45 0xcc0094e11857a 0x361e0718d869c3b 0x16b44f589a317b1)) (q (w 0x34c6bb49a387ba 0x357406b801297b3 0x35de0f18d4a81af 0xa3e14784391861) (w 0x30c64058abf11e1 0x157206bc0d708f9 0xb043134e1f8a56 0x3ac06c87849c43))) (q (q (w 0x30a62928c289c47 0x292c69a85590ee9 0x38960fb87748ab3 0x213a713c2b31555) (w 0x129431d4335866a 0x15442a94e298b1e 0x2cf419d8a428aa3 0xcd619e83349487)) (q (w 0x175a59ec3c70a81 0x133c33545d789ae 0xc6e1768be50636 0x1ee644f87b9130d) (w 0x189a44fc1db05b1 0x7445de4e2b899a 0x2f9c2b385f69c5b 0x30844614e2f8c7e))))))) (q (q (q (q (q (q (w 0x230c3dc4e31885e 0x27046038dee8f73 0x38ce26787b2980f 0x28a271ac06d04bd) (w 0x6847154e3789d6 0x38ee3b286049c73 0x218213cc2790bed 0x1c0c56449f193e2)) (q (w 0x38fe2c48e3d8efe 0x1eca720cbe51c65 0x2fdc40544d189a2 0x6d40d688ef0f67) (w 0x366e3398d9a9c87 0xb4a5bbc53316ed 0x37841694e458396 0x39161598e449c8f))) (q (q (w 0x266a724c39b05d9 0x1424335499b8b06 0x392e0ae83a48a13 0x23bc726c1b5155d) (w 0x1272727c8291166 0x12760068007001e 0x19a2728c74315c9 0x394e0478b450bea)) (q (w 0x3956175809f0459 0x105272bc18d0615 0x385272cc41d14c6 0x17442c58aef0c26) (w 0x104c63c841a9cb7 0x17de2ad85f68827 0xd24a5c94b0ac1 0xe62027c04f039a)))) (q (q (q (w 0xccc3ec439988aa 0x2bfc40c4c798672 0x33743014aff98f2 0xc2a63cc28b1592) (w 0x1c3439e4cdd8466 0x397e0e282289cbb 0x28b663a8a2d0451 0x38d2508c4a91421)) (q (w 0x174446b4e35839a 0x2afc31185709cc3 0xf142464e6383fe 0x341c2f843c38786) (w 0xacc1764d078866 0xfc42c285609ccb 0x61447c4e678c56 0x6540cc82ec9cd3))) (q (q (w 0x19c45b98b1e9cd7 0x39425d812096e7 0x39be3258bd09cdb 0x226440f832f10dd) (w 0x9040d24a439486 0x1be1b3806e9ce3 0x3a4159898b05ad 0x2d142398afc9317)) (q (w 0x3a416b8e6b1472 0x11f2239c2b3196e 0x11cc0ef8cbd097e 0xd9c65b84e91316) (w 0xacc16b803305aa 0x25c470e447381d2 0xb5c23981c90a96 0x29ec1598cb701d2))))) (q (q (q (q (w 0x223a239c0e909d2 0x36da274c86105fa 0x16e42b8454b83fa 0x207c0d787fe92e3) (w 0x33d408e498b9122 0x29ee2ee8a8c9473 0x218265bc02719f5 0x41464f4cf585fa)) (q (w 0x340267dc0090052 0x27944e04db783ee 0x78406881189ce7 0x3d6004801101ea) (w 0x259a60fc4a9183d 0x1dc24b3c19b0332 0x259e4b3802f01a6 0x263a73ac305112d))) (q (q (w 0x16246894e77896a 0x28fe1598a3e9cf3 0x19fa70fc5eb1c3d 0x2c1c31d4e7b824e) (w 0xc4c13c8668960f 0x24e44a486e09cfb 0x1c5e37b87168dc3 0x39fe2ec83450cb5)) (q (w 0x8ba740caa7111d 0x7646434e8399a6 0x28e60138a389d0b 0x1f7a743cbe90cb1) (w 0xadc5054e8986a2 0x279e4f382ca9417 0x8ea4bac2b312e9 0x2ec45334e8b8c96)))) (q (q (q (w 0x135c29385290596 0x2f1c11d89650d1e 0x12843a0874b0e92 0x174400d83cd155e) (w 0x3fc5154a678892 0x17bc0f485629d1b 0x111c58282f083d3 0x10a42a24b058c4a)) (q (w 0x35f2214c5df049a 0x18f61fe863d0602 0x18f46bec3031225 0x4ca31ec8511136) (w 0x28543b580b702ea 0x13cc1b1863d09fa 0x19842f2836906ae 0x12dc228891f1266))) (q (q (w 0x267444d417589da 0x7740ca8d9c89e7 0x213417a886883bb 0x12dc0ba8bf08c7b) (w 0x225c6d8884c82eb 0x247e31e88968ed7 0x50a3adc94d0eb5 0x33aa06cc2b901b2)) (q (w 0x28620a1cad51286 0x2451c49438982 0x33ba50accb908fe 0x60c1c34a198bba) (w 0x35aa51cc3bf076e 0x371c2ab4a199432 0x25da675c3e303b6 0xe4471349778722)))))) (q (q (q (q (q (w 0x115c07c849899df 0x12660ea8cd488af 0x23e266ac02d07d9 0x115424a8a750a0e) (w 0x27644d9811c8a0f 0x17425580ff12fa 0x29d62988aa29367 0x2a8e02e85a70455)) (q (w 0x196a5becb7d0a7d 0x252454e4db19256 0x162c29e4a9d93a2 0x6bc53d4dc78ba2) (w 0x3162747c94913a2 0x2b3a748c4c700ba 0x258432a4e938ce2 0x2fd46d74961861a))) (q (q (w 0x36ba5fac0f7057e 0x3a5615e81f71bbe 0x4407b8a8305dd 0xf242a24a838566) (w 0x3a661f484809d2f 0x23c64848c0511e1 0x1052484c0d116a1 0x3a6e0708b5187da)) (q (w 0xcec629c5dd18a5 0x12ac0728d189d3b 0x3a8626d8de29d3f 0xefc1dc838f1691) (w 0x3a9607582da9d47 0x14a40f382350325 0x18fc26385b48327 0x39cc51841e78c82)))) (q (q (q (w 0xb4c31189a09ce7 0x30475049a185b6 0x3aa615a8d0e9d4f 0x26c26a2c32f1a89) (w 0x32f450a4eab8bb2 0x250e26080e51286 0x397a688c5d11a21 0x14464e4e5f83ee)) (q (w 0xd2c1c28d42993b 0x3ab61b28c569a87 0x19824fcca1f13f1 0x12fc4d14eaf869a) (w 0xee414d83869347 0x12cc54b4eb1877e 0x254408789e2952f 0x7c01082ca821f))) (q (q (w 0xaec189401f87ae 0x11e409043d7870a 0x278c4a8447588ea 0x3ace02e80ff152e) (w 0xe9a75ac64b1a89 0x133c18b83150346 0xc520d1c6690cd6 0x396a18ac2c1099e)) (q (w 0x1d1c56743178942 0x3ade0da8e72899f 0x1f1a75cc5951be5 0xe443e94ebb8ce2) (w 0x1ea4021804105e6 0x2f6c18187a48fa7 0x1ea602187a90082 0x1ea43e58aa70f09))))) (q (q (q (q (w 0x1ea60078007001a 0x1ea63d487d30f5d 0x1e123e9c4db1a05 0x3af6007800d000e) (w 0x1f0e3e185890f8d 0x245c08f81870f09 0x3c0038041001a 0x18d43d482dd007e)) (q (w 0x16243034ebf893e 0x10453981188c0f 0x29ce0bd803f001e 0x15d41158d990f85) (w 0x1e94021803f001a 0x1ea417f879d05f2 0x1f3c26a899c8087 0x112475f846b1d42))) (q (q (w 0xfc02081190182 0x18ea020cebd030e 0x3afc3d4862d0086 0x10453987668087) (w 0x3402187791272 0x106162800f000e 0x1ea416e8635122d 0x140424e40418082)) (q (w 0x3c003800d0eaa 0x1060208ebd0f76 0x1044d281871cd9 0x3af4041808b0112) (w 0x1ea417e87af007e 0x10617c87a4807f 0x1f3a01fc7a9007e 0x267402040439d76)))) (q (q (q (w 0x1ea43e386770f5e 0x138c3c24041807e 0x3c003800d0082 0x1f2a01fc03f0086) (w 0x23c201fc03f154e 0x156c2db40419302 0x20e2ad83f88087 0x16ca044c55b0b61)) (q (w 0x156c1fd408b8ab6 0xfee29888f087f3 0x24720a0c55b0281 0x156c48d449d8ab6) (w 0x15b62b688f08a63 0x23c22b8c57111e1 0x15cc478456f8ade 0x8362ad820c8ae7))) (q (q (w 0x1b9a105c55b0415 0x167c47845b18ab6 0x169e2d388f08b3f 0x23c22d2c5a511e1) (w 0x167447845a18b42 0x16ce2ad85b48b3b 0x23c20ffc1ff11e1 0x17d447845358a6a)) (q (w 0x159e2b388f08b6b 0x23c21fac3f511e1 0x7e44784205840a 0x15ae2b588f083f3) (w 0x23c20fec1fd11e1 0x80c4784207840e 0x16de4c888f08407 0x23c22faca9111e1)))))))))) (q (q (q (q (q (q (w 0x2c0447846e7951e 0x1e9659488f08f3b 0x23c23d4cba911e1 0x2f7447847af9732) (w 0x1f0e60a88f08f77 0x23c23e3ca0311e1 0x1abc47844bd897a 0x1f2e2ad8c108d5f)) (q (w 0x23c23e7c55b1805 0x156c407491798ba 0x246e6b088f0901f 0x9d248ecb6f11e1) (w 0x354447842758ab6 0x264668d88f09303 0x23c24d2cd5911e1 0x15944784a039b3a))) (q (q (w 0x282650488f08acb 0x23c2355c6ab11e1 0x24fc47840ed81da 0x29ce6c788f0927f) (w 0x23c23dfc7bf11e1 0xcfc478438d871a 0x2a3e2ad8d96867f 0x35ea548cca911e1)) (q (w 0x26a44784b018ab6 0x25be4b788f09353 0x23c2472c55b11c9 0x29c4478450b8a16) (w 0x12be25788f094e3 0x23c2594cc7f11e1 0x82447849939326 0x2dbe63988f08413)))) (q (q (q (w 0x23c2326c55b0c99 0xdf44784a7994f2 0x2e6667388f086fb 0x23c25d4cc4311e1) (w 0x328c4784abf957e 0x300e70088f097bb 0x23c25a1cb4311e1 0x32b447849ef93de)) (q (w 0x305673188f09823 0x32da621ce5311e1 0x2a8c4784c5d8ab6 0x25c64b888f09547) (w 0x23c2639c55b1cf9 0x168c4784a7594ea 0x7760ee88f08b47 0x23c24bac55b12e9))) (q (q (w 0x156c13c454b8a96 0x23c62ad8a8284f3 0x295a0f3c55b03cd 0x156c6024a578ab6) (w 0x3c01f87848ab7 0x3ae2003c00d000e 0x187456f400d8ce2 0x2ba432c400f8c2e)) (q (w 0x24bc347878f007f 0xd0c00782cb0dbe 0x4a007c4db0196 0x398446c4013800e) (w 0x1b7e2768c1e8c3b 0x16761fd859d0aa9 0x18b442582b310cd 0x2cec50f492f8036))))) (q (q (q (q (w 0x28ce00385011466 0x2a0e4da80ff18f9 0xe1a047c007011d 0x1c4a64387800e) (w 0x1c1e0038706929b 0x287a59dc00716a5 0x1c51b4a1f800e 0x2d160038b44946f)) (q (w 0x2fa175c00705d5 0x1c3db40bf800e 0x2b4e0038ad28f6f 0x2fb259cc0071671) (w 0x1c3dd4b53800e 0x28860038a208f77 0x25a2585c0071615 0x1c0af4969800e))) (q (q (w 0x2fb60038c8482bf 0x3192493c007124d 0x1c5a44c05800e 0x6ee00381ba9693) (w 0x25aa04bc007012d 0x1c2b2496b800e 0x28260038a088acb 0xe3249fc007127d)) (q (w 0x1c1ac438d800e 0x2546003895086b3 0x248a257c007095d 0x1c6ba4923800e) (w 0x31960038cbc983f 0x29e263fc0071b71 0x1c6014a79800e 0x35e00380d69807)))) (q (q (q (w 0x28b2621c0071885 0x1c72a4a2d800e 0x1aee00386ba990b 0x387251cc0071471) (w 0x1c3ad4ca3800e 0x29760038a5c8eb7 0x250a4b6c00712d9 0x1c4fc4943800e)) (q (w 0x268e00389a293f3 0x3ac2612c0071849 0x1c0874ca9800e 0x32b60038eb2821f) (w 0x2cda003c0071d45 0x26ec3c34cb7853a 0x28e40b98ad2997b 0x2940474ca99952))) (q (q (w 0xee4137815b19cf 0x78c4a08b829a37 0x2cac498890c9707 0x1c3c57249318b8a) (w 0x35461f8862f165a 0x2ec65d880cd078d 0x202a6acc1fd011d 0x6b43d94d618f86)) (q (w 0x1124250895f035b 0x37fc47947b391aa 0xf3425084690e42 0x11240da8ac71166) (w 0xb2a4afcaa911c2 0x5bc6b04d758652 0x198447783cd0f96 0x2b2a0b7c363138a)))))) (q (q (q (q (q (w 0xaac3f5882d0196 0x305c18e83650b8a 0x135475786610cba 0x18fc1e681b512be) (w 0x20a432084c71166 0x7a41428c12905b 0x1714244848d1c3e 0x19740f189410da2)) (q (w 0x135426c86d70dba 0xaac06587b30596 0xd341b28c170fd6 0x1ef445088c5063a) (w 0x127c31f85750036 0xfc40d688d50892 0x190426388b30082 0x19820d6caa911c2))) (q (q (w 0x202c47981ad0f96 0x20b44778bf70082 0x22cc224816f1052 0x15d424f84c711c2) (w 0x23e431f86411552 0x251c46a88f7111e 0x6b65fb8daa82df 0x2a5421b85c109bd)) (q (w 0x1d040658ae71502 0x11245d38c4710c2 0xbd466b8e73079a 0x14941f885d50516) (w 0x22cc2ba849f11c2 0x190455487c311e6 0xc0440589bd0c7e 0x23140d688ef036a)))) (q (q (q (w 0x23540b7801b1142 0x302c41441ad928e 0x301c61f871a83d3 0x238429283f11382) (w 0x1f0c45988ef0aea 0x26f45fb863f1552 0x7a43f580cb1b56 0x6c0b788f9035a)) (q (w 0x5be4a388d511ee 0x2a8a0d6c0fb011d 0x175472741e983fe 0x132a2e0c8ef1052) (w 0x287c33542c18582 0x5bc18288f48997 0xca451c88788da3 0x32b45ba46dd863a))) (q (q (w 0x2e1c1de47b38a2e 0xd361a68a388f97 0x122c27b8a6911f1 0x112416586d703c6) (w 0x43411388e1034e 0x278c0fd80ef01fe 0xef2245c01b12a2 0x1ecc245882d96f2)) (q (w 0x1b7446a80cb11ea 0x21e41558ead0fd6 0xd3647a8b25069a 0x2d2447c83950a11) (w 0x23dc368880b069a 0xc0c447434d82de 0x5bc47a834d0917 0x5bc18188f4869b))))) (q (q (q (w 0x26cc041897c8da3 0x139c506888e8dbb 0x257e1a688f70da2 0x26ce29a82bd0c4d) (w 0x2e1a4e2c951023d 0x1d43c289df196e 0x38c06f810b0882 0x120425f811301a6)) (q (w 0x2e1c59d411388f6 0x28362f2865c93bf 0x2a0650f8509011d 0x23e44f48cb10bed) (w 0x44c1f18969111e 0x202c5068a73111e 0x114417c830510c2 0xd34368895f09ce))) (q (q (w 0x44e47b816f11ea 0xb5416d82b919bd 0x44c42388f706be 0xd3636d825a82df) (w 0x44c42380e11b79 0xd7c70d816f09cf 0x5be47b8113108e 0xdac06e89f51b89)) (w 0x1b4647b8113108e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1338767792904755849467804898082820),(3,869298094457823392),(6,113643639274794003492151369),(7,37782916756040582982565917),(9,10872832132),(13,974901),(15,6572263312873585897289868707799090),(27,1188972292932182020),(28,1252030385236402194),(30,13208400238713586335751),(31,7708157486397265593743519800328212),(32,16711983206),(33,1117020814115668071),(34,17047126135),(37,11953868503918762827780),(39,59243748495756043683463301),(42,8449545644995675234437),(47,900812295524974729),(48,1031443076219551877),(53,69218235057809073017856133),(55,66497598579369994469146769),(64,14942214005766452543494),(65,13423403111),(68,1117020815994978407),(69,1117020815994716263),(71,11678236816),(74,111225898279994892218408969),(75,106115422822557),(87,103367511405016790553763859),(89,130869245464505973024653331),(91,122060555853971),(94,999920077649633427),(95,3570132465858042450274347536351285),(106,815241700896677949),(107,8117540287063797285021),(108,65289853518031260761792659),(115,2596457951153642117196160751337520),(118,1044943977483362406),(121,10846928735012546469922),(122,68915118141177129161875592),(129,968374536876777616),(130,963870386419851410),(135,977387234293784737),(136,99139628415845147576156228),(137,15033401397),(145,16711942228),(151,564565947767651436615836008585),(159,25942680003081725013854013281011702741382419578886),(160,125359560630375),(161,32644797613785567904186404),(163,9408686257138436554909),(164,846764701413179532),(167,37726371519691933470824745679074433960165406457860),(172,846779546229547167),(175,1148524020469473449),(180,96718788228421267281387537),(182,783719254432333957),(183,123158255706236),(186,139103322153161),(191,841835800446736092254993555485),(200,13134568226422339821604),(201,8376885248029760738274355913719843),(206,7010609527556194869412),(209,1148522371202113708),(214,100616992120976),(217,107598235323386772274356229),(221,1031442526463500452),(238,4827778054639216519737397866684518),(241,3383639),(243,136904499855463),(244,905324141758152806),(247,108203030288100962167349295),(248,1031434827734524070),(249,10847144912192706764834),(252,92919941062758),(254,96218610196582),(255,100616656707686),(257,96218475946086),(258,100616522457190),(259,100617059360870),(260,70126036357782601903415398),(261,783718705347706983),(262,819750800901554279),(285,15237560108916392214578),(289,8449410519962276364451),(296,855787295844049043),(298,3383611),(309,126941269622481847776002086),(314,94019519832167),(316,16040419431),(322,742796666782169733297973993489),(324,102762421305909871135793181),(327,2596457951153642076644520034271249),(335,105564995944616),(338,37783433377453643022049312),(352,123157853134980),(353,15168135315),(373,12819243169),(392,1116981778567045240),(394,1004407183126257827),(395,2596457948433116197610038185394196),(397,9408695264337691295916),(410,1135006066506440733),(411,74959378268334505327657080),(415,855784545856962662),(422,56826376503411644545925260),(428,7969961809431265280148),(441,139646634795129),(446,1139536611417333862),(447,9150616477794412150904),(451,106115691405456),(452,14020102025499026227260),(454,869295344202203238),(459,125352446599209),(460,140202229817494),(467,131403183644834),(480,37726371519691933065122082431145185838202387218436),(481,12618104419557713666070),(483,30529029751918534737313796),(485,262473816583466763872196771846),(491,869298094726373546),(492,59485062437015105915108400262820184068),(493,23488880670),(505,267897727131297793740453417331652345778334388377927684),(506,118210990497894),(507,14362935495),(508,14362927207),(509,15369789542),(515,812120101642945084477399400456),(521,70126110225840185393356998),(523,1148524020133937321),(529,1824016128436437058),(531,12544182333624451440660),(532,7221280614359363798183568682098724),(541,1513254010118275088),(542,1513271052884082704),(555,118761685827731),(560,107598235323379625314517013),(569,1148535015250239645),(570,995412628858994824),(581,123158188204085),(588,8560320680630114459781),(589,999917878962077855),(590,125352446599271),(599,869295345276100710),(606,136903493492838),(613,140202632290448),(615,107901352330105554702475324),(616,1148533916007063722),(623,37480611536674782240587804),(627,1008909681496858748),(628,123158188703865),(633,1144053408338452544),(634,7121222428107295973521),(636,1648378493627318318),(643,14497276102),(644,17114316959),(645,118210990366822),(647,774690062797316140),(651,1008923978503233625),(663,7121204412059384684677),(664,66527500755045),(666,15235047526),(667,1026915284316102803),(673,1148557008301645984),(677,9408857408767146664038),(680,8707908163813708038344),(684,614089594669226564500239564920),(685,17114603623),(687,108203214796077944535818278),(690,1031424931324412006),(691,131407277252710),(692,128106528039079),(693,131404995551334),(694,1071984269831225446),(695,1071984269830963302),(696,1044959371652808806),(697,1071980969417031782),(717,109959283810345),(718,1121522214451314790),(719,128108474212454),(720,128108473950310),(721,16711753830),(722,136904835407974),(723,128106594902118),(728,100067035111527),(729,1049464070926041191),(730,140203772993638),(731,136904567357542),(733,13134581738870691110980),(735,38690238400107759884599316),(736,881482225007950949104071909429),(737,126941380505638513257439277),(740,14020102025498623565884),(741,32644797613785568709779494),(745,7221379652282700511306904238661652),(747,114852675792884722775466044),(752,139103590645933),(760,1648379043718709294),(761,13134626775416653520932),(762,1031442525658071142),(763,16040444007),(771,911162559004888583534868561968),(776,9150400305012298367096),(782,1026937271662518356),(783,15643388478538002350130),(795,13134626781464303018020),(798,1116992775226589249),(806,9187509973088925163623),(809,21270183535850635891957489159732084809),(828,1751958534398509122),(829,1338772745269375909803418336673796),(830,1724168240718031729039991663403014),(831,14647012050793696116740),(832,1139514621720625180),(833,14610172612439680614406),(834,15089733908562725355524),(835,15089787958356128956422),(836,14056995511447354933336),(837,765084727195193116863389728804),(838,8560320698774203957381),(839,3514709),(840,3547421),(841,15237960931483593752626),(844,3318025),(845,3350793),(846,136354005450836),(847,3350797),(848,1139510223473844393),(849,14462598659850004201478),(850,15385134061506068627506),(851,14794640053176776130566),(852,15532708014095745040434),(853,968384433957970022),(854,15790962431127678763058),(855,8781695138458540515430),(857,8560158545546373832840),(859,3481929),(860,3252517),(861,32071134673644622206960305635852812341),(862,3350821),(863,123156175233173),(864,3252519),(866,3006759),(870,3547433),(871,2535558722512516134796365530431500),(872,123156644995196),(873,3547437),(874,3481959),(876,3088693),(877,12483649703),(878,968391030155321447),(879,1139534415213011140),(880,1032480683002335215376782557204),(881,3383607),(883,8449401512213265809510),(884,1116998272918945845),(885,123156577050677),(886,109412279795844),(887,174245343343121963993117431311064877023254),(888,3547457),(889,3187055),(890,13577380161131920351280),(891,3252549),(892,123157517099111),(893,977398774937337940),(896,3449161),(897,3481969),(898,3514697),(899,131403519107230),(900,1769972932907991106),(901,139100369035427),(902,104465886945443),(903,2924887),(904,1837526927318548546),(907,2761029),(908,2760969),(910,933445479859504793384852684860),(911,1044952225028817029),(913,977381736400035997),(915,7822230225905956069522),(918,89070240825423),(920,103366375415956),(924,900808995714924616),(925,27381194782),(926,774708206148550700),(927,1148524020133920928),(929,3088741),(930,3449189),(931,3121509),(934,21270041536699583187071434083579592774),(936,756693807639068712),(938,139648849559684),(939,1026909785281298532),(941,77077323026176457953517742),(943,9297974257601974780028),(947,729668911339962396),(948,963859390498111574),(949,1116998272785121400),(950,954852191243370580),(951,810737003167514676),(952,864780198695960640),(953,6715430087282637553718),(954,1116981777828708472),(957,104466155495574),(958,1134996176338190460),(962,123156175143044),(963,89070240825456),(965,140202833535135),(966,309521886523486867637536489532),(970,990909029164671124),(971,47152018017013026699575312),(972,1139514621720789020),(974,115460667629670),(976,62870636635070970534658181),(978,9408884436961980653670),(980,1071984266945257574),(981,837758600931737658),(983,1062975419631042662),(984,9371698170855431282807),(985,554661217789557402601616253013),(987,869297544702042272),(988,64681442446477639754694672),(989,869295345343004774),(991,74960411403094023478378598),(992,68912682878179236649353232),(993,16711491686),(995,8560113501852780265574),(997,869295345208918160),(999,17114579047),(1001,21270183535853054370840060119734517789),(1008,846815067318801235305653002262),(1010,9371423412789482602512),(1031,125355600715879),(1046,1008912431685435552),(1074,1134996177076527228),(1087,12483231802),(1097,31133492661725849324666884),(1103,8449455562006669197445),(1105,12544673261168609632338),(1115,316950432383413983513506349088),(1124,13208900205893397577807),(1138,136353804116071),(1144,824258248886607975),(1149,123156577132593),(1154,1135043460841013357),(1155,138547123134529),(1156,824258248349737096),(1163,140200685985894),(1164,136351521972279),(1165,8449401512213265662054),(1166,8191327264457543041126),(1167,1116998272919437432),(1168,1008923977697927257),(1169,139100771754146),(1170,95669055742117),(1171,99517145063570),(1172,7121289982101303779472),(1173,3121529),(1174,14020102025498287636539),(1175,98414411833456),(1176,8412584591852957442093),(1177,139104060448981),(1178,262466865186185459019685085188),(1179,864796144299327633),(1180,3416405),(1181,3481957),(1182,140200014921887),(1183,8006756227183914786918),(1184,3383655),(1185,75264044950195708141936809),(1186,103366241132677),(1187,2040021),(1188,3416445),(1189,32704890577782791981359106799023724855308197347348),(1190,123708011561121),(1191,1026943871618064489),(1192,12953436321),(1193,1135030260057710657),(1194,797232803100295327),(1195,114852675792889670577692701),(1196,70126147164364328548991108),(1197,8560320691077555454115),(1198,120960776315027),(1200,2596457951153457433556250242990106),(1201,2596457951153826530584904748990514),(1202,3547445),(1203,959372284820365376),(1205,117110136389781),(1206,125906229436562),(1207,1071982616738316390),(1208,614087176596095800318042095718),(1209,3449209),(1210,6752323574880300875879),(1211,1148524020133937299),(1212,117110606307475),(1213,3121521),(1214,118211795796151),(1215,16712007893),(1216,136903493230694),(1217,16980287676),(1218,9298190461722250543268),(1219,262466865186185465617560240134),(1220,1044931881915932808),(1221,8412580083309285474341),(1222,125908175700131),(1223,136904567357609),(1224,104465886896230),(1225,616563358389612630462206115942),(1226,140200686092471),(1227,119310501478486),(1228,92369781784616),(1229,13134590743870720811049),(1230,139102986444981),(1231,16711983305),(1232,70126147101307335890870436),(1233,1031441426146468004),(1234,1121524407165583400),(1235,119310501478484),(1236,1031424931995656294),(1237,2474709017822220544144454808125460),(1238,16712007881),(1239,8412530542063915925548),(1240,911162558709718157057434427433),(1241,115461003173990),(1242,972895729294401668),(1243,797230050293841964),(1244,7121258459103539544200),(1245,12617949331),(1246,16711753897),(1247,114852565098906732856778781),(1248,12544240881519320178708),(1249,12544330953511867547668),(1250,972883634062278792),(1251,574473094970082794893887996036),(1252,120960776315028),(1253,125906699329699),(1254,103366241099939),(1255,574473093641755076055350182020),(1256,3416421),(1257,3023205),(1258,17114316895),(1259,2596457951153457424542452978843660),(1260,100616656674966),(1261,824256599149428880),(1262,9335043392732400189484),(1263,869295345343209616),(1264,7822234727855846096980),(1265,869295345141883030),(1266,2924885),(1267,2109620692288900978903601092263956),(1268,140203706032311),(1269,8560320698775009566884),(1270,14056905430107817787460),(1271,71939646556238516089069670),(1272,1008908583326720063),(1273,7969853720291227910277),(1275,972894630654935187),(1276,1148536115432898704),(1277,810718859547385908),(1278,15348267596607023546456),(1279,140200014782623),(1280,1139510223473844388),(1281,8781668110260619231334),(1282,1116992774421282869),(1283,103366241132707),(1284,8560158545545970909286),(1285,846776247359135892),(1287,8560320675132556468360),(1288,9408852908468738891936),(1289,16711884999),(1290,564565947804558441059896967316),(1291,8707705475438841536675),(1292,309521885859327508242703425577),(1293,7010586999660775391376),(1294,106115422937238),(1295,140200686117008),(1296,1148524019999678624),(1297,123153960345665),(1298,10805813312),(1299,6653284013773808845578436851597316),(1300,139102986346653),(1301,140200283398294),(1302,8560068465856641007774),(1303,614070551762994123787824332920),(1304,107598567364772951415431204),(1305,1148541614467653825),(1306,123153960378489),(1307,140200551866512),(1308,106115490078896),(1309,108203214751036998446268454),(1310,1319071),(1311,1031424932129874068),(1312,1135030262942933053),(1313,1135012671697289277),(1314,107598235323386772274618404),(1315,1116992224263053432),(1316,94905178138069340432818202),(1317,1062977070777671843),(1318,855787295844180131),(1319,1139534413736288425),(1320,7121222428107295973512),(1321,3449173),(1322,3121493),(1323,16040468583),(1324,1076487866035806344),(1325,963875881494429749),(1326,11678261405),(1327,99135754527523827993837585),(1328,9371761233894127968317),(1329,128107467563177),(1330,7379557909382699409556),(1331,766339071994233756587414955472686591293959982826184278022),(1332,140202632290487),(1333,702632468759388188),(1334,103366375415972),(1335,98967321780289),(1336,1148518522239975526),(1338,1062975417483559014),(1339,8560320698775009304709),(1340,69218973125754596474650726),(1341,7708197101385844333972135254269988),(1342,12618253056487828676693),(1343,1139530015287206069),(1344,140200685977744),(1345,972895729294401696),(1346,103366643851428),(1347,106115422920868),(1348,106115624149137),(1349,14020102025498287956028),(1350,7708197101385844351988185782779940),(1351,139654620700775),(1352,8560113507351143981158),(1353,118209782366374),(1355,968384433085481096),(1356,574473397570472579473670979748),(1357,65285794743380556426846244),(1358,1032479775680835256241600561188),(1359,6494015113553260060823),(1360,7969930299079226622021),(1361,905316444975431782),(1362,99516809379901),(1363,2040033),(1364,2040023),(1365,118210252169394),(1366,67706782689437599757664402),(1367,107598567396306945705582628),(1368,972878136772575380),(1369,13134568226422474448964),(1370,139646634762305),(1371,1783483731790102594),(1372,139650191532151),(1373,118209782268051),(1374,1031427680909017257),(1375,855784546461098086),(1376,102266461061291),(1377,113945981157929734027739168),(1378,500916914047733688568053822463071360368656),(1379,2040009),(1380,911162558709727164258098618413),(1382,117110606307506),(1383,114852675792889672457035836),(1384,1031430429688086701),(1385,106114751766686),(1386,13208332683068834390054),(1387,9187509997279993208996),(1388,2596457948433374528592112544874544),(1389,2596457951153642108186760862728240),(1390,2596457951152867254853227287904276),(1391,2535603290470436162648534027829268),(1392,1031448570488528965),(1393,64684209872470991880683548),(1394,13134568225872584286281),(1396,12544339963460102823956),(1397,864790645130305600),(1398,107900466719733738002497604),(1399,267426484283635823224025587732),(1400,309517654655852345188011106340),(1401,869294244891959444),(1402,7969952814327443783828),(1403,2109620692289638907222691686940680),(1404,842272647731773588),(1405,113643749955258444944179241),(1406,972888030967922833),(1407,810742501396193341),(1408,107602810669865305176186953),(1409,1121510669915029673),(1410,846814764460440773112898445382),(1411,13614273653678325694552),(1412,1044945626281091238),(1413,869298094457856160),(1414,113643749955255696165109847),(1415,864791192133959733),(1416,9334890206565945901085),(1417,1044945626281091236),(1418,11363757331797655191572),(1419,8560194570494699421841),(1420,68311208692245968312369315),(1421,12544182333623511719987),(1422,27404360046375877854049095322733916357993647177732),(1423,13872528070709923864664),(1424,17114570942),(1425,869298092914172041),(1427,123156577591349),(1428,100616253915238),(1429,125352715067437),(1430,103367511405016791560798230),(1431,103371385356380809277882390),(1432,7627067462971090118860004261560356),(1433,864796144097034298),(1434,13134590746069945851940),(1435,7674638261117061832844),(1436,1139516820879155360),(1437,855784546461098128),(1438,59152755433115000911284169266069291012),(1439,8412679134458977919061),(1440,113945612326644796839477270),(1441,39549117110206455629949472906284777494),(1442,140200551833744),(1443,463042169349179571497212215443),(1444,106114751733918),(1445,1860053724232704050),(1446,100066833408053),(1447,12544736280227109961748),(1448,564565947730748941818984988804),(1449,8449581680388623073428),(1450,1531272257522393108),(1451,12544200349672563974164),(1452,122060287959187),(1453,100063679217717),(1454,1008905833407086636),(1455,110512596828297),(1456,117659958976631),(1457,995399983871516850),(1458,18777596976114776542098490935151214596),(1459,1148541614467588283),(1460,819754096349077556),(1461,869294795788623926),(1462,118757994430487),(1463,8449433037409314996326),(1464,12618117933655130808342),(1465,309521886523464344141237518396),(1466,1008916275814670421),(1467,1062975417148006469),(1469,1148524020133937302),(1470,59153242270379607570387240501977481252),(1471,972888031773327508),(1472,1148524020133961894),(1473,8376927351593282970459234346778646),(1474,106115691372656),(1475,106115691372688),(1476,999917878962077879),(1477,8276064954694311554513083642109972),(1478,1062975419295498403),(1479,1148524020469522592),(1480,140200484675759),(1481,9408695258839394877584),(1482,65289669010057028514988190),(1483,15168364722),(1484,1031433178601300070),(1485,13577380161132188991567),(1486,1531274456747122755),(1487,99517815881782),(1488,869298635421351964),(1489,1008910232526880796),(1490,8264618768366909505552),(1491,21436195036172093023793642868339974214),(1492,136903694557286),(1493,13134568228071808999492),(1494,14020102025496744124445),(1495,13134563722822712401961),(1496,462800802524099548774066176767828215111686),(1497,14056833363716612964420),(1498,15168086163),(1499,119686534117683002794442758),(1500,8539359963300002854176938770735172),(1501,1116992225403764856),(1502,100617461989524),(1503,1031427680908771372),(1504,1031434827398979717),(1505,1008912432087007260),(1506,2596457951153642090159166871412777),(1507,20771662155537440301522509057554415676),(1508,139100771754132),(1509,959372835784401053),(1510,107599010100150317097525289),(1511,2596457951153642076651117640908836),(1512,2596457951153310035264936822022185),(1513,886442141503232741825787453510),(1514,7121294495048188510236),(1515,9334876759546254426152),(1516,1117009816449097848),(1517,100617462005910),(1518,824256599686299750),(1519,1031447472118210706),(1520,102816485318825),(1521,2596457948433448315573356393431088),(1522,11544125607),(1523,17114194087),(1524,14056968488198980911154),(1525,1135009372893569078),(1526,1148524019664142480),(1527,1031427680908943508),(1528,139102718173332),(1529,990910679572963476),(1530,9408663729242949976211),(1531,16711983273),(1532,272378244514514779922241994774),(1533,99517749035141),(1534,116561655931029),(1535,136352328237097),(1536,2190757759251544686370865824809028),(1537,8375637058864567959654),(1538,869295345276100774),(1540,292182262422707962826025648148),(1542,869298093518225553),(1543,869298093518200977),(1544,76169226533249654987735084),(1546,8560181067393338253414),(1547,16711630906),(1548,117112082866309),(1549,972894631594475653),(1550,103366241173661),(1551,8449581673792694313129),(1552,103367511432038939215175750),(1553,65289890285396626838315144),(1554,869298094457856157),(1555,869295345544568996),(1556,13134969048988400803941),(1557,59155027327946957275708018381730652258),(1558,812122821726039217393512292360),(1559,87970863448153),(1560,8264997129568339673128),(1561,108205022599515166275854406),(1562,1044943426788049029),(1563,963869836932456534),(1564,14020102025498287956060),(1565,13134635782615975370820),(1566,304565894498710821341313441812),(1568,31133566489239492302782484),(1569,1148518520897798246),(1570,1031449121452834983),(1572,779215655408902277),(1573,26307452958),(1574,3911137628477079437342),(1575,1044928033289469991),(1576,14020088505352483135548),(1577,7708197101385844333972135791263789),(1578,7896021708000048857174),(1579,106115489988765),(1580,118757927321736),(1581,972878135564689544),(1582,574463724540408509378176524391),(1583,13909331477518141374500),(1584,959377233830633608),(1585,104465886920863),(1586,959382731254734996),(1587,792726454156722215),(1588,74960411421128766241308716),(1589,7221379650771543236786418746949652),(1590,1032487029973717286405496569941),(1591,777463219196379063835288641562),(1592,8338788606713825362083),(1593,9408695264887715545191),(1594,1044928033423917201),(1595,7822234731705210650708),(1596,7464550724837109141155108247576621),(1597,67706598221994662833594514),(1598,118757994446981),(1599,7969898762885108310152),(1600,8560194579840548241553),(1601,1121506819946389668),(1602,8560149530649933652113),(1603,99517413490845),(1604,13134590746619634556964),(1605,13134644792563942072356),(1606,869298094726373552),(1607,864791745782644800),(1608,7822284272946888998961),(1609,7896071249241727221809),(1610,842272647462354972),(1611,13614183572338788548644),(1612,1144013822497169554),(1613,940909692462844517304478179436),(1614,1044961019443880069),(1615,869287646882594961),(1616,1135006073687089211),(1617,108312969625746),(1618,8560081978854747472005),(1619,1044930232648343685),(1620,106115490078893),(1621,316950433490434824910536146980),(1622,968384433756758185),(1623,304564685535939171768556896278),(1624,1148518522240229545),(1625,70124781871093701105991844),(1626,7084252354570109820987),(1627,7674714822310727131276),(1628,68916741670855888258367620),(1629,294039359974751091526189386406822727663676),(1630,846776246620684400),(1631,855786745484386461),(1632,93091900251237576618647572),(1633,1139515171880231093),(1634,279805582444863566835836362772),(1635,7268809891495854506117),(1636,869294244422123557),(1637,1008911878305325169),(1638,140203705983159),(1639,100617260679327),(1640,13134824943146777763941),(1641,138554371449009),(1642,125358554259597),(1643,13134590743870720876589),(1644,999917878962077875),(1645,130871274849560556856459300),(1646,777463219196383572383054028845),(1647,1008905833676054674),(1648,106115422937254),(1649,102762421305909871135760404),(1650,6752301060730723270792),(1651,97318457319582),(1652,1116993324915392632),(1653,8707894644215712481413),(1654,65289890285401574774816913),(1655,1148536115432972469),(1656,110620845065370569225388077),(1657,900812295256481924),(1658,123157517115457),(1659,99517749076101),(1660,13171524772660922433586),(1661,529896674200315201552957677701),(1662,2596457951152682773895092763861012),(1663,7896017197248293642301),(1664,6383334649110935617672),(1665,2596457951153937301127937294794812),(1666,20771662145633012960815346511126167597),(1667,33854018603800831694340102),(1668,2596457951153199170125421045161996),(1669,93091900251240875354857492),(1670,7221379654700699738004498948890644),(1671,9408708775686597656746),(1672,7646785371009838089210453784436756),(1673,107599010140684363212816420),(1674,125357748199465),(1675,105565196853289),(1676,972895729294393492),(1677,7121298999747059966103),(1678,66800973817955370804969525),(1679,765085634516765142389776416804),(1680,125906632220845),(1681,1117018063188656233),(1682,1116985070927142952),(1683,136352328237224),(1684,139103523274924),(1685,130303470641315),(1686,103366241099909),(1687,106115154485405),(1688,869294245496037524),(1689,103366240018453),(1690,9150616484391481917560),(1691,100617260679315),(1692,106115020128413),(1693,103366241058949),(1694,7969952806080905289865),(1695,139650594676905),(1696,103366375415965),(1697,869297544702066845),(1698,114852675792889672456691757),(1699,114852675792884722238455837),(1700,9150409318805602140188),(1701,846786653983331405525146026057),(1702,12544763301824874299460),(1703,139100503318685),(1704,267426182052135883570458206230),(1705,3006801),(1706,41210449367518525193892905716762476644),(1707,107598567396306946577735716),(1708,761200156850913382),(1709,1044950023857815697),(1710,990910679573217413),(1711,125357748953225),(1713,16980353052),(1714,123153960378433),(1715,9335169491869209362476),(1716,17114521790),(1717,13134644787066249257001),(1718,851283146057941036),(1719,1148536666665427142),(1720,123159664582759),(1721,103370942634526338850676806),(1722,93089465064845414636953620),(1723,1022574139561855404560821665865),(1724,972878136973877384),(1726,139654620258357),(1727,959372284619038784),(1728,1008906933858746500),(1729,139646097760297),(1730,124258908332215),(1731,990910679573143685),(1732,900812292571865128),(1733,972894629782790313),(1734,125357748330601),(1736,140200283398255),(1737,68916741670855888258506900),(1738,139654621216887),(1740,1031423831544315944),(1741,136348099911745),(1743,6936754982421794029701),(1744,574473094970082794893888233608),(1745,972894628238991493),(1746,136903627448467),(1747,9335169494617988431900),(1748,125357748953229),(1750,9150400302262378332280),(1751,1148518522240180368),(1752,13909421561056030588988),(1753,864794494696235072),(1754,954866487243645012),(1755,6752287546632903573640),(1757,107598862557726223549145156),(1759,123157920260265),(1760,12148048019),(1761,1008905833340485764),(1762,8264988121268969701522),(1763,107599010140682713744089156),(1764,1008892086827327573),(1765,139650124759189),(1766,1031427680908771461),(1767,125906699329669),(1768,1144040212051435666),(1769,9371972928921044222133),(1770,1139511323186798761),(1771,12544231877068844466196),(1772,815244452360765552),(1773,846779546430939180),(1774,125906229543045),(1775,792726454291169425),(1776,815242252061605928),(1777,12544330956260780974100),(1778,54709981492775205646696476),(1779,6973684503757633945628),(1780,9150400302811999830056),(1781,136351522816065),(1782,1117010361103949877),(1783,12618036868861838139465),(1784,1031423831544316016),(1785,113643749955258445145481289),(1786,99517413531805),(1787,9150431836807632273528),(1788,9335169493522370109560),(1789,68916741670855886177992841),(1790,1139536612356956200),(1793,9150400307211321622648),(1794,972870438983205009),(1795,1116998272919339128),(1796,136351657033793),(1797,1135007169977983041),(1798,963870383936290881),(1799,1117002670965063745),(1800,6752319077326712242228),(1801,841825826218405933858657837069),(1802,174245343525688410133942157300823287627796),(1803,57430913249740348369240104),(1804,103368729025234195102474310),(1805,1139516820744904867),(1807,108203214796076295335501894),(1808,124258908332195),(1809,1008923426667380885),(1810,74960153085638142573183096),(1811,118210252169397),(1812,113643749955258444944171081),(1813,15168430258),(1814,824258248953725061),(1815,140204444606631),(1816,103371053314990781107970127),(1817,1148540513076830378),(1818,71333117390393272435875973),(1819,16980025501),(1820,122607493243043),(1821,126941380519152061321445424),(1822,933445479416864009206282854445),(1823,933445479712025428483052675117),(1824,9408843883125394473127),(1825,1121519456074702885),(1826,846777347407716521),(1827,6936791021113678594088),(1828,1148520721599053990),(1829,7084410014100092207265),(1830,881447464110546499220133027885),(1832,13909331476968385454153),(1835,777463219196383572383053946915),(1836,65289890402512759688601736),(1837,21270183513564087927723934759365607444),(1838,57430728714737917933682732),(1839,8560320675133026279587),(1842,104465887043750),(1843,108203325431499792375685158),(1844,17046970513),(1845,104465886912675),(1847,2596457945713033153002973608386601),(1848,559605119375428575655932231843),(1849,279804977465557526442846486548),(1850,1116998264999551017),(1851,136904567349417),(1852,107599010176718108034105380),(1853,982944340645484518681075564548),(1855,114852675792884723244965917),(1856,16711680064),(1857,76171071437351605075476616),(1858,125906229502109),(1859,2535603293493341052535310234648626),(1860,7084401007450525270044),(1861,124826203092707527279206450),(1862,140202162479287),(1863,1032480683002389265717458739241),(1864,1121506819476545684),(1865,114852565098913881561800764),(1866,9408663733092046110883),(1867,13134969048988400787492),(1868,68916889244808477934780548),(1869,4624924243810295331381128048320648),(1870,7708197101385844333972135791304749),(1871,968391030155419826),(1872,102763306898245296610058260),(1874,959370086870974597),(1875,102764192359993925010366493),(1876,9408708775686597681322),(1877,911162559152462532824600518697),(1882,14020102025498623172653),(1883,279804977465557526443383431188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27344dd84e71b89 0x13a24afc113108e 0x44c423816f0566 0x27d60b784e892d3) (w 0x7cc11b85ed04d5 0x1b0438486a707e2 0x1cd439987371166 0x59c1e483db082a)) (q (w 0x2cb41d789c3084e 0x78c378893916e2 0x1ddc3c1877912e6 0x288c31584490c76) (w 0x238428b8a6311e6 0x42c14080a90aea 0x31d41bc80ef01fe 0x276474a809100ae))) (q (q (w 0xb740fb8daf0e1a 0x23540c588f913ea 0x33dc06080e50f0a 0x23146e0896905ae) (w 0x223c10787bd1142 0xc7436887eb02de 0xda4414835310f2 0x44c42388f712be)) (q (w 0xa2c561863a83e7 0x594479826b8cee 0xde46bc8119093e 0x23e46d782ef00ae) (w 0x3dc5ee86290af2 0x20a418e816f111e 0x337c16888f706d2 0x74c477895f059a)))) (q (q (q (w 0x7ce089884703e6 0x34f402e8b7511a9 0x7cc67a43db893e 0x202a0b7c16f111e) (w 0x5be0b781f3860e 0x227a2f6c2b31bb9 0xfec31346d181c2 0x1cc450384e68e67)) (q (w 0x44c42388f706d2 0x115e1fa84568e6b 0x44c423899d11ed 0x227e2738aac8e6f) (w 0x272c3c284e71b99 0x44c423835f1376 0x914694495f91ee 0x44c423835f12d3))) (q (q (w 0x5bc447895f11ee 0x20a4385889e93eb 0xd7c4dd89f5113f 0x44c423816f111e) (w 0x36fc0f3416f91ee 0x44c423895f06be 0x27d60b788f511ee 0x227c506c1af1461)) (q (w 0x112423487211276 0x22cc24f88d5079a 0x168c320894711e6 0x202c47788e113ea) (w 0x36fc4dd895f1552 0x211c1af873709aa 0x5bc47a88f70226 0xb6c53283a48e6f))))) (q (q (q (q (w 0x168c38584e71246 0x199c13f87c30e6a 0x19842648b210f9e 0x23e4089884706d2) (w 0x5bc47a873711ee 0x93409e87ea89cf 0x305c26a83211452 0x1b4c3478bc908d2)) (q (w 0x39cc3a587490182 0xa2c2ea81af141a 0x127c47984e71052 0x23dc55488e10892) (w 0x190426388b3079a 0x1cdc4478113108e 0x1d0239ac16f11ea 0x1f3c58084f71aee))) (q (q (w 0x1cd440587c31ae2 0x127c26384491166 0x2354554864111c2 0x17540b788f511f2) (w 0x23bc47984e71052 0x139e0b788f5128e 0x38e45de810b17b5 0x17b447887850392)) (q (w 0x1f3c3208bf70566 0x44c42388f90082 0x44e0b788f509ce 0x202c08982fb10c1) (w 0x23d439b888f17ee 0x1e12089c4e702de 0x34120b7c2b70572 0x1cd632584e789b6)))) (q (q (q (w 0xe9a39bcbf711dd 0xedc3348197049e 0x65e542838b1d52 0x192c43f824f868e) (w 0x3dc4ba43a78c6a 0x136c2ec86588f9f 0x223c1ae87eb11e6 0x32bc394894905f6)) (q (w 0x22cc2c383f1165a 0x7ac18e849f098e 0x227e089894711aa 0x3bc07c88e10c82) (w 0x2184405853916ba 0x74c02087cf0df2 0x4742d48cf291ef 0x1faa323c6470236))) (q (q (w 0x196433a84db144a 0x19b24afc1130caa 0x13dc2f4888f0766 0x25046f7856305f6) (w 0x161c0f5878903c6 0xbec447497587e2 0x288e08983a713eb 0x25d618e897512bd)) (q (w 0x158c32a85ff1859 0x1b2c4a089490e0a 0x11c10986c70d92 0xa1c51189750232) (w 0xc7447c88f30bb2 0x7ac29c8b5d034e 0x127c089894711aa 0x22cc1f8880b0b0e)))))) (q (q (q (q (q (w 0x191c25a88e1098e 0x23dc16881d303b6 0x1043e786f910c2 0x161e0ed878503a6) (w 0x35440ab85d71749 0x37bc70f8ba714be 0x22cc1f883cd0942 0x23844a188d5137a)) (q (w 0x7bc0f38cdf1b4a 0x14942e882dd0c62 0x1d044a081e30aee 0x1d143c787490e0a) (w 0x44c47781a71916 0x2fd4515837483df 0x72c66f80f712ee 0xb3416881130c9e))) (q (q (w 0x23e40f7886103ce 0x7be2c388f3063a 0x2ac0bc8ccd06e9 0x31e475585e9086a) (w 0x332c14f8e8f0ec6 0xc74089864f111e 0x17fe405882911de 0x23543f5849f09cd)) (q (w 0x251c1ae8641074e 0x9441485ff074f 0xc7408981d70056 0x23cc2d188b30b16) (w 0x29c43e1858711de 0xb3616681ef11f2 0x235426084531b25 0x332c60b864b179e)))) (q (q (q (w 0x77c3c2835b069e 0xb440d3831d0226 0x22cc479858711de 0xb342ffc1ef0b46) (w 0x44a166c1ef0f86 0x27d447c831d074e 0x202c2ff81d71052 0x7bc2d188b30b16)) (q (w 0x21842c388ef11e6 0x326c6e442cd859a 0x7bc3e182cc874f 0x5540588b6483df) (w 0x385415289610352 0x27c41478bcf01ce 0xd744478ccb0516 0x136c26b87eb1746))) (q (q (w 0x130446a83cd178e 0xc743de88a1093e 0xa9c0708bbd002a 0x2fec15a8c170c96) (w 0x17440f78dc10f0a 0x120aac58b0226 0x554320428f831a 0x1447418a7482ab)) (q (w 0x264a152c64d0b56 0x27d2166c5b71426 0x3bc33481190766 0x12d4470889f11f2) (w 0x202c4a382cd0df2 0x554477864f054a 0x21840898ac71166 0x37043c280e1177a))))) (q (q (q (q (w 0xd6c4fa458783de 0x25244af45ff9052 0x158c077874f0232 0x23842f483f1113e) (w 0x192c18e84b50b0e 0x17640f586f90b32 0xa9440582cd0bfe 0x23bc4a388d50c9e)) (q (w 0x305c56388b302aa 0x2ef44308bfb056a 0x7bc6e0878501c2 0x9cc15042cd8226) (w 0x287c5c983bc8b0f 0x13408b82fb111e 0x91447c8641059a 0x23bc152880b0bfe))) (q (q (w 0x193c56388b302aa 0x3845de88610226 0x23cc0f78dc10f0a 0x5561d3865a822f) (w 0x7be10785b30c7d 0x556089831d02a9 0x23820f7cac703dd 0xa96554849f16ae)) (q (w 0x19643c78a530c82 0x305c414864b0bb2 0x23cc18e834706b6 0x3743f584db0182) (w 0xadc0f781c905ae 0x2382166c113022e 0x22cc67e83a79552 0x294c15286430b52)))) (q (q (q (w 0x30418e86570f1e 0xb5c06e87eb09b6 0x332c15b81ef0392 0xb3408b88f30226) (w 0x100c2d488b28bff 0xa94574846f0c86 0x39fc56c878f14a6 0x21fc1a788290bb2)) (q (w 0x23ec2ff86150c96 0x136c166888f1996 0xb5c06080dd0fd6 0x18d408981ef0392) (w 0x160c10782b7063a 0x7be091811711e6 0x15dc4598aef074d 0x23bc4de85d10a4a))) (q (q (w 0x2562166c8d50226 0xb3429985ab135a 0xb5c07280c10016 0x440f7880b19be) (w 0x7be4798117056e 0x305c3f587351051 0x44c1a3835d06b6 0x15d42d188b3063a)) (q (w 0x2354320849f0c7e 0x7bc02088ef128e 0xb5c0d38aae859b 0x396c3c780c10e8a) (w 0x17441668ccb02aa 0x238424f88d511de 0x2aa432089470082 0x45c15b831d0226))))))) (q (q (q (q (q (q (w 0x7bc47985a31166 0xadc651847e822f 0x130416a82db0c4a 0x5420aac9bb01ca) (w 0x136c3c787eb12be 0x34144798bb909aa 0x127c26388b3079a 0xcbc31f86410aea)) (q (w 0xad42ee8c170c96 0xac16a88ef1052 0x44c07081db03ae 0x7be08b815511aa) (w 0x1a3c3c78c5108dd 0x164c2a287490e8a 0x79c2d142cd879a 0xd142ee82cd1166))) (q (q (w 0x304477882909b6 0xb544e58a070fd6 0x7bc0b78785183a 0x202c4dd8113034e) (w 0x45c0aa88d51b7e 0xb6c070816e82ab 0x45e08b815505a6 0x23820aac68b0595)) (q (w 0x127c25a8bc7187a 0x23cc2e8858b0c82 0x44c56388b3079a 0x844309856083cf) (w 0x11241f8894115be 0xa9400788e10e36 0xd0c00d849f096a 0x44c26d8117108e)))) (q (q (q (w 0x202c2e288b30c82 0x2b5c2ab85750b52 0x79c477859d0aaa 0x23543f5834309b6) (w 0x211c07180db0062 0x188c0608113022e 0x23bc1e689aa83cf 0x1bac11585a50b56)) (q (w 0x12d408a88b311c2 0xa9c060849f098e 0x1e1415e8861033e 0x192c08b88470172) (w 0x44c0f382c1182e 0x24b205cc1230c82 0x192c43c41158656 0x1fac2c5809714ce))) (q (q (w 0x131c00788e11166 0x22843de849f096a 0x23543228113118a 0xaa41a085a51302) (w 0x44c47985d9111e 0x187c22f865883cf 0x1fac04b88790c96 0x251c66088d50196)) (q (w 0x1d1449d89650f1e 0x79c2928c8b0e96 0x223c15483410036 0x6d408988f30bb2) (w 0x202c47a8bf711de 0x20a417a82f705f2 0x7be0bd83bc83cf 0x1124533865108d1))))) (q (q (q (q (w 0x2aa424f88e11636 0xf343a4868f0c82 0x1ef44a388d50b82 0x44c1a088c51142) (w 0x22cc2c581b50a72 0x3382108c829158e 0x21e447c8ccd1c5e 0x251c46a8bcf0c96)) (q (w 0x22cc0da81130682 0x20a40f38861158e 0xaec72442a58422 0x50c43c81e50583) (w 0x1b7465588e10c96 0x2382166c1131302 0x119461880ef1aa2 0xaec1cd8a2b1d1a))) (q (q (w 0x1e3c66088790cb6 0x2f3c3a286170c96 0x202c16688d50b82 0x23e4152888f0602) (w 0x22cc2c582111a3e 0xd0429c81b5158e 0x20a42ec81e710c2 0xfc465742118226)) (q (w 0x8fc26842a58b02 0xfec10382051b0a 0x392407781e5054a 0x192c43c82bb1456) (w 0x3132152c8e10226 0x8ec296867d084e 0x55c51588790556 0x37bc70f848d01de)))) (q (q (q (w 0x294c020858107e2 0x1e243c781e31282 0x128422482a50caa 0x231445087bd11c2) (w 0x79c43083410036 0x23bc08988290bb2 0x2aa409188f90422 0xe444ea8dee859b)) (q (w 0x33426b88928657 0x1a9458a8659018e 0x1cbc39489651292 0xd2c43c82ab0656) (w 0x3c3f5817b171e 0x235424f8449054a 0x251c72180410c82 0x2aa447082cd1996))) (q (q (w 0xd0400d88c50f7a 0x20a42ec81e710c2 0x23e410888ef0226 0x844477899f1166) (w 0xa040f7421191e6 0x17a41bb864b01ce 0xaec4f4899510f2 0x223c1c88a891676)) (q (w 0xc14338880b0606 0xb1432788f30bb2 0x218408988290682 0x23d4459858503ce) (w 0x127c60f41ef8422 0x335c58f880b11de 0x23cc4b98745060a 0xaec7208e48854b)))))) (q (q (q (q (q (w 0x44c08a88790cd6 0xb360f388610722 0xb341d3c5d911e5 0x44c41482a50f1e) (w 0xfe40f7821111ea 0x44c51a81e710c2 0x23d4245821111ea 0x3fc1cc42a58422)) (q (w 0x7bc15284b3059b 0x223a0f7c1e710c2 0x202c19f83030722 0xe6607f82a5860a) (w 0x218410882a511e9 0x23ca152c1ef03ce 0x1741fb448b8b12 0x169c490878c898f))) (q (q (w 0x2afc43c8a910c96 0x223c1c884af19c2 0x7fc1a0801b0606 0x1346089839911e6) (w 0x23bc5cc84c716dd 0x3dc593839909a2 0x218441481ef054a 0x79e10888f503ce)) (q (w 0x169c0f7c05d1411 0x79e0f388f88423 0xacc64f8b8705dd 0xacc5bd88f8854b) (w 0x1de21ccc1e7108e 0x211a263cafb1d1e 0x2b7a268c1e71a5e 0x145c26d8449074e)))) (q (q (q (w 0x23d406080e511aa 0x23840f38847022e 0x1fac1a2839901fe 0xe9e414811309a2) (w 0x127c4908b5f0241 0x1de43dd8afb010e 0x164e5e88e8f0a4a 0x45c47a8a350225)) (q (w 0x14940c187ba8b3b 0x253c2ce8bd10b26 0x337c4058bdf11de 0x3dc15983a705ae) (w 0x3fc470862b01f6 0x211c08b88f50732 0x13443f5834503ce 0xf5a1ccc8290226))) (q (q (w 0x23e41a38e4917ca 0x44c1cc864b10f2 0xe660f388470566 0xc6a1d3c057045d) (w 0x192c47c88790736 0x79c42382b30226 0x45c18388f48637 0xe6444781e7108e)) (q (w 0x3741ba43d79016 0x17b40e98dc289a3 0x145c0538a968b27 0x127c4598d8b082a) (w 0x18ec1f783c90802 0x18a402b85610a7a 0x15e4292811711ea 0x1e3c4a0874512e6))))) (q (q (q (q (w 0x23bc2ee86550f12 0x7fc6d781f70b26 0xcec15981e507ae 0xe6444789531052) (w 0x45c47a81130c9e 0xf5e18d81e7108e 0x18ec24f8d8b0a2d 0x15d46a2878f12e6)) (q (w 0x20a466f8c7511e6 0x193c1cc888f12a6 0x21e407b831b0226 0x18ac1768b451c92) (w 0xf5c17880ff11c2 0x211c08b88f50566 0xe6444781f303ce 0x79c423811711ea))) (q (q (w 0x9b449241f391f2 0x289469c8d0f076a 0x1fac44782b50716 0xcbc1a28a4110f2) (w 0x20a4089864f063a 0x9b647c81e7108e 0x21e415a834705a9 0xc6e08986550c96)) (q (w 0x7cc43082ff1015 0x79c423811711ea 0x23d451a865a8733 0x28e21ebc113022e) (w 0x7cc2744401868e 0x79c423811711ea 0x79c2ce88468b53 0x17060c18e048b3b)))) (q (q (q (w 0xf6e1ed805102dd 0x169c66f80f91241 0x23d41ed822d044e 0x3a2a2ffc1fd022e) (w 0x235443c845d055a 0xf2416d8af5068e 0x14942f9853d034e 0x31644a88b490bfe)) (q (w 0x127c1ed811d0242 0x45c47a862d0226 0x17fe3c787450f12 0x25cc2ff8a350c75) (w 0x218431681130f1e 0xe642d4848b03e6 0x79c423811711ea 0x9b42ce831a8917))) (q (q (w 0x122c0f388470b52 0x122e2d6868c8637 0x322cec5e719d5 0x192c3388d451256) (w 0x167446a88f30b53 0x5bc43c848b1166 0x74c16b8623056a 0x18b441481130c9e)) (q (w 0x45c47a81f310c2 0xe660f388470732 0xe6447785dd0635 0xf5a18dc8290226) (w 0x2dd41e6847114aa 0x9b408b88f51166 0x3743f584db0182 0x211c18d80e511aa)))))))) (q (q (q (q (q (q (q (w 0x44c41485dd03ce 0x3aa413c866e8733 0xc561a3838b062a 0x21e4156864b0d51) (w 0x149429e845d062a 0x1d1407080d10f0a 0x223c31685890c76 0x7cc430897305fa)) (q (w 0x23cc338865b0f1e 0x9b441485dd09b6 0x39446a811711ea 0x211c18d80dd0fd6) (w 0xc5647c811303ce 0xc541ebc1f91545 0xe6417f880b19be 0x45c47a81f310c2))) (q (q (w 0xc6c07080d10f0a 0x23820f9c1e7108e 0x1e3c5298ea1172e 0x20a42ec86710cb6) (w 0x304136811711ea 0x3743f584db02de 0x14cc08980e511aa 0x3443c281f311de)) (q (w 0x79c423831b01c2 0x8140d241e791e6 0x9b671182d683e7 0x182c3098c5f0c75) (w 0x12c38b843a862b 0x70c16b404b884a 0x8145c0431b856e 0xd1426d803e8733)))) (q (q (q (w 0x34da01fc9491272 0x3fc5ee4425857e 0x238443082b30b3b 0x18a4315862d108e) (w 0x15c6d745ff8036 0x187e6b281128c17 0x101a323c0f71455 0x22cc2c288e11242)) (q (w 0x19362fb8ccc880f 0x195e15d839b18e5 0x28e233ec0db1b3d 0x1dea345c349052e) (w 0x7bc459415b82b6 0x1a962ba85790b1e 0x1b1e14b835b076d 0x17446e38747137d))) (q (q (w 0x23bc47983cd0a4a 0x16942d785ab1166 0x2182365c1130c8a 0xc0c17c888f0f66) (w 0x18646e346eb88b6 0x371a37cc3cd08de 0x23cc1e6846f13ca 0x184c30a85af1166)) (q (w 0x263c47786cb0c8a 0x23d4065811309b6 0x48c365c49f0dd6 0xbcc4f987848dd7) (w 0x7fc07f8abb13b2 0x1c5c10889208e2f 0x111420a4717893e 0x1e1407183df0b82))))) (q (q (q (q (w 0x17463081e71b6e 0x11140b98c5a888b 0x1b7449083f900ba 0xbe444788610e2e) (w 0x235437588f50606 0x3462222c49f0d96 0x362c28b80ff18f6 0xf6c24f8d790566)) (q (w 0xefa28bc11711ea 0x3443c281f512a2 0xd6c69889b901c2 0xf6c28b84e9052e) (w 0x211c08b88f503ce 0x32c67e43db888a 0x23ca222c8d511c2 0x11c4390893b1b8e))) (q (q (w 0x22cc26d80cb079a 0x14944a389bd11aa 0x45c42383db0226 0x24ec6e345178e6e) (w 0x2f1c365c7210c26 0x22cc1e6858b08e2 0x174400781a71906 0x44c26d834307b6)) (q (w 0x1bae08b88470196 0x145c3e1471791e6 0x1de400688f28a2f 0x44c1e684711272) (w 0x19c46888b1e8e43 0x22cc58985a711e6 0x136c56888ef0e42 0x39407088d502de)))) (q (q (q (w 0xa5c69881cb0182 0xbe42ff84e9108e 0x44c430851711ea 0x6720b7c3db03ce) (w 0xcc442388790396 0x79c089831d0686 0xd2451c44e982de 0x13a4749864b10f2)) (q (w 0x1de44a488f90722 0x1a9447986710c76 0x5bc1ed81e7052e 0x21e228bc5ff0226) (w 0x1b8432580c115f2 0x18ec26d87791a06 0x8bc136857511aa 0x21414c80571b6e))) (q (q (w 0x211c0e582b31b5e 0x23e4181833d12a6 0xf6c0f3864f111e 0x9b62ff811302de) (w 0x25440fd8a9f13c5 0x89c2fd8c328d4b 0x101c1f88047080a 0x1bdc36e801f11c2)) (q (w 0x17242e28ab714ea 0x25944a487050caa 0x1de43c084dd1282 0x18ec68187770f06) (w 0x23544d188b30b2a 0x21e432582ab0d76 0x164c33888470d16 0xe4474a84e911e6)))))) (q (q (q (q (q (w 0x44c1ed88c51142 0x73c35283a90bfe 0x79c14b851711de 0x7e47c816f04da) (w 0x23d2136c0570f95 0x48a203c01f17ee 0x23d40f382970dd6 0x101c47988ef003e)) (q (w 0x25fc38b88d4880f 0x36bc17882990432 0x1e1447782bf01ee 0x79c0e081cd039e) (w 0x7c47a88f902de 0x114c0698cba89d3 0x1bac2e888d50982 0x15d42d588ef0a4a))) (q (q (w 0x36bc14c8057045e 0x44c1a187c3057e 0x13a4479888f0c3e 0x211c20388f902de) (w 0x79c00f88f5022e 0x13042238c1a8a2f 0x1bac3c488d50476 0x16ac4778525159e)) (q (w 0x187c1a187c3045e 0x14427488f3111e 0x21e415581130c96 0x101c47c816f1456) (w 0x23d408b88470036 0x111445944c1803e 0x190c748897f096a 0x36bc17980b9043a)))) (q (q (q (w 0xa641488b45011e 0x28ac43c864b0982 0x187c089834303ce 0x45c42388f909d2) (w 0x223c0b7801f11ea 0xa4404740b9880e 0x1bbc47744458532 0x22cc0f285ab07e2)) (q (w 0x11146418227045e 0x3bc07f80fb11c2 0x1f0c1ed80510172 0x223c30f81130686) (w 0x101c0b784e911e6 0x7c47a8117108e 0x333c222401f83ce 0x1e140fb8e95057a))) (q (q (w 0x23e42748517003e 0x360200fc1e702de 0x3ec6d7870d02da 0x23e417a8861168a) (w 0xa5c1488445111e 0x79c6fa88470532 0x23e205cc01f0fd6 0x23e20b7c1c11d2a)) (q (w 0x1e1435f83db97ea 0x23407d816d02de 0x2e400f87eb03ce 0xf6e06783da82df) (w 0x2e1c3c281f709e9 0x2f0c0bd83b50cfa 0x79c1ed80b9048a 0x3122203c01f0fd6))))) (q (q (q (q (w 0x36dc3c2816d05d2 0xf6c1d08b4500ae 0x1fac0f388f902de 0x11043d044b5803e) (w 0x89c0fd8a5d011e 0x73402880711906 0x23d425a870d0f0a 0xf6c203888f0606)) (q (w 0x79c6fa884702de 0x1c605c801f0fd6 0x223c5128bc3077d 0x2e4038886105ea) (w 0x79c1228df5108e 0xeda00fc01f0fd6 0xd6c1df8183170e 0xee2038c88f03ce))) (q (q (w 0x1c45698173071e 0x211c447886106b6 0x23d4182830705fe 0x1c600f880b03ce) (w 0x23e431f85670cd1 0xbcc177819f0416 0x2b4c14980fb071e 0x2184180888f03ce)) (q (w 0x202c08b884705ee 0x223a05cc071003e 0xbdc4308301105a 0x7c4058117108e) (w 0xcaa05cc0b900e2 0x11ac47c871b03c6 0x2aa447084a10892 0x32c08984db111e)))) (q (q (q (w 0xc0405c8a250fd6 0xbdc430899f1166 0x7c4058117108e 0x24fc2db416f80e2) (w 0x2e40c18b8702de 0xbdc4308301111e 0x202c0388117108e 0x2bc40aa416f803e)) (q (w 0x6c42e8858d02ab 0x136c065816f11de 0x28943f5834311e6 0x7c40583010172) (w 0x44c0388117108e 0x32a200fc0710246 0x324446c40718692 0x10bc219855c8173))) (q (q (w 0x45e2528d4a8227 0x2342091c78b003d 0x7a0b7c01f0ab6 0x14943a6419f954e) (w 0xcae262801e83cf 0x35cc23d43db8c8a 0x12ec36f84ed1186 0x2332203c431085e)) (q (w 0x29d2220c19f060a 0xc0c46644b5839e 0x13b433144c1833e 0x174441188cf06c6) (w 0x24cc46744c58baa 0x231c25a88230bb2 0x2d9c46144b5898a 0x45431d8873094a))))))) (q (q (q (q (q (q (w 0x1d8c3b2894912e6 0x233c3388b9b11a2 0x5bc00d84b51266 0x165400f8441100a) (w 0x22240cf88cd1196 0x2a0c54941158982 0x216c461818703fe 0x18ec17c849f094a)) (q (w 0x6c5cd876512e6 0x7c220880502de 0x67c46688cb0b2a 0x101a25ac4c11112) (w 0x78c38084050792 0x10b400d87610eca 0x230c2528595085e 0x5bc48b894d1422))) (q (q (w 0x233c27684c11112 0x232c468801f0ce2 0x233408a85c5096a 0x1cfc6764407833e) (w 0x284425d895d17da 0x101c3028281129a 0x234446784ed122e 0x4542e284b50ce2)) (q (w 0x20140b78433085a 0x232c2ca801f0882 0x1304444819f119a 0x1aec2ec8822822b) (w 0x67c4668671096a 0x23044658441100a 0x222400f8187022a 0xfec2a844078982)))) (q (q (q (w 0x17142ea88c70b42 0x2e6417c885a896b 0x61c1fe854307ee 0x23344688441100a) (w 0x7c20388cf033e 0x1316260888902de 0x231c72683cd15d9 0x293c41184b5098a)) (q (w 0x23042538407119e 0x16542608889022a 0x1104402801f1196 0x5bc217842d07fa) (w 0x302208ac19f119a 0x48446184d50182 0x130c02e8a330eb6 0x23044688431085e))) (q (q (w 0x6c48b894d02ea 0x45445688d102de 0x5bc1fa8506880f 0x110608a88ad0986) (w 0x222225ac6771195 0x67c46684070606 0x128c22088c2880f 0x23340ba88c1080e)) (q (w 0x5d608a88ad033e 0x7a203c3f50ae1 0x138c00f417582ea 0xbe40f7885a8883) (w 0x22b42d3819f119a 0x181a0f7c16f022a 0xc1440244c1851a 0x5d60cf88cd02ea))))) (q (q (q (q (w 0x7a25bc4b7003d 0x12e400f41818302 0x1316276801e8973 0x7a25dc4bb003d) (w 0x13c400f44e38a1a 0x5f60be801e89d3 0x7a276c4ef003d 0x13f400f44ef8a02)) (q (w 0x13d627f801e89e3 0x7a27ec505003d 0x144400f44ff8a06 0x10fe21f801e8a03) (w 0x7a281c513003d 0x130c00f45058a2a 0x12b6256801e8987 0x7a258c4b1003d))) (q (q (w 0x61c00f44a98952 0x1386270801e830f 0x7a272c4e5003d 0x5dc00f44fb89f6) (w 0x5c60b8801e82ef 0x7a0c4c189003d 0x148400f4185830a 0x143628c801e8a0f)) (q (w 0x7a288c51b003d 0x147c00f45138a3a 0x145625f8d86803f 0x32da28bc24517ad) (w 0x12cc22b45198306 0x56e0ae815a88af 0x352a28dc5d51c99 0xec33d451d8c5e)))) (q (q (q (w 0x64e0d481928077 0x258228fc3a90d75 0x122c39645218c96 0x1546220899c8a87) (w 0x19820bac1751082 0x168c466455b8882 0x2f7407b89268ae3 0xbf416b880510b6)) (q (w 0x208a2c9c625060e 0x130456488050d42 0x13062c48433085a 0x5d444485930ae1) (w 0x13042ea8c968b27 0x69c41188cb0b12 0x12d416a82d706d2 0x231c0ba88890ae2))) (q (q (w 0x164c313852307f6 0xacc17e885a896b 0x5d44448571096a 0x152c0fb8cb2896b) (w 0x1c2c402885b05a2 0x115418382fd0ab6 0x1cb415b85350f3a 0x15c446880d101c2)) (q (w 0x115625a81751112 0x201225ac4ef1711 0x11542d384c1860e 0x11560ba88890ae2) (w 0x15c422a83031081 0x20120bac1751112 0x123a22ac85b1b16 0x3bc461862b094a)))))) (q (q (q (q (q (w 0x10bc0ff8bdd1526 0x45442082b30862 0x78c17e885b0982 0x165433b86f50ec2) (w 0x67c466448f8516 0x22241b48823091e 0x454420855b06be 0x1ee20bac175115a)) (q (w 0x5d4465448f89de 0xbf422a417582de 0x19dc58f4455860e 0x15c60f888048983) (w 0x14322c9c27f0bed 0x1384286c511014e 0x199c0b0827f011e 0x12a422784970cd6))) (q (q (w 0x138423d45b791a2 0x10b42e881e68bff 0x5d44678433085e 0x20140f7888883cf) (w 0x67c46683050606 0x12dc0728a7883df 0x20143e188cc8c0f 0x181c45685990b2a)) (q (w 0x263a30fc1ef1082 0x160c46688050972 0x22b225cc61f0afe 0x162c2bb88cd097a) (w 0x12e625c88c70b12 0x13b425ece7f0f2d 0x2884288882309aa 0x127c22a8889030e)))) (q (q (q (w 0x1d944a48973161a 0x19c430088d10ec6 0x1f403d8433085a 0x230c210841f00fe) (w 0x12e40f788410b6e 0x5d446788cb0ba2 0x187e4a388cc8b07 0x7a2c1c8c70b06)) (q (w 0x19b450f8189013a 0xd6c12e826504f2 0x1764140882303b2 0x10b430086f50b8a) (w 0x232c0ba88cf0866 0x61c0728b6c84bb 0x250408986190922 0x10bc12e876103c6))) (q (q (w 0x12e40f788410862 0x233433888c30c56 0x232c2db8583128e 0x17fa089c175119e) (w 0x122420284470792 0x1ddc3c081e30e0a 0x181c45684a50c76 0x10c4217842d0226)) (q (w 0x18ac25c81ef1082 0x251c46686711186 0x233c46585b70b06 0x2222089c8d102ea) (w 0x7bc420811308aa 0x44e25d8947119a 0x18ac12ec48f11a1 0x107c03f807d00f6))))) (q (q (q (q (w 0x133423d44898842 0x2b84300447b8992 0x1c1438188c9080a 0x1ddc3c0877f1282) (w 0x10cc217842d0c76 0x123e0ba88cf0ce2 0x123c25281bb0f71 0x1fc03e807b03a6)) (q (w 0x972264c421083e 0x1f403d848f094a 0x1224210841f00fe 0x13b44a484bc899b) (w 0x3aac4ae876309aa 0x7640e488230e5a 0x132440284cd03b6 0x1ec21686710912))) (q (q (w 0x108420f807f00fa 0x7bc4208175119e 0xf7423d44bd8976 0x187c25e88ad096e) (w 0x11ee08988cb0972 0x61c090891716bd 0x1154456888901ca 0x230c31d8e29093e)) (q (w 0x1d9427784fd12e6 0x19c430081e711a2 0x231c219842d0ba2 0x12240ba88cf08f6) (w 0x61c08d41138226 0x44e08988ca83cf 0x44e08984b91195 0x187c08981ef1081)))) (q (q (q (w 0x17442c486008227 0x5d44678433085a 0x10ce2c48b07085b 0x67c4668595091d) (w 0x11ee0b7850a88ab 0x201458f81ff03e1 0xc0c18387771082 0x10c423d8e3103c6)) (q (w 0x67c46684330f82 0x1ec03f841f00fa 0x11ee08988c10842 0x23c5af843f0835) (w 0xfd448e80fd0913 0x7e42a1448f8966 0xbfc42088051b32 0xfec0cf88cd05f2))) (q (q (w 0x12cc27f84888973 0xfec357827d091e 0x12262cf83f50bea 0xacc4bb85ed0e59) (w 0xc1418388411112 0x2012247c19f119a 0x11ec2cb88890422 0x1ddc46586710c76)) (q (w 0x128c61088cf03c6 0x10bc21881131182 0x233424488c30c56 0x2102217c175033e) (w 0x233417c82ff0ae2 0x10c6217885b033e 0x210423dc1d31b81 0x67c46684b905f2))))))))) (q (q (q (q (q (q (q (q (w 0x10c6218842f10b6 0x216c21882ff1009 0x10be0cf88cd085e 0x2afc0ff83b10451) (w 0xacc2d081d3157a 0x23441cc848e8863 0x4544208431100a 0x25621ccc42f115a)) (q (w 0x201467b85a103a6 0xacc1cc8889060e 0xfec0cf88cd0226 0x10bc45681151082) (w 0x74c22a88ca8733 0x216c31682ff100a 0x67c46684a70732 0x45442081131182))) (q (q (w 0x19b208ac42f115a 0x118c61c439989fa 0x25cc689853f1662 0x1d8c3b289d11292) (w 0x19c421685d10b12 0x5d446781131182 0x69c465819f119a 0x972217c115118e)) (q (w 0x23040cf88cd0946 0x1fc03e841f0226 0xb5a12ec42100f6 0x245c4fc4431820e) (w 0x7c444843f11a2 0x336442d843105fa 0xfd412e891d1712 0x128c25387b9115a)))) (q (q (q (w 0x1fc03e807b093e 0x44c4608421083e 0x23340f78841085e 0xc74536407b833e) (w 0x18b41c4885b00fb 0x2524420807b0866 0x10b42e8876303de 0x231c21788cb0ce2)) (q (w 0x23340ba88cf022a 0x7a03dc16f033e 0x2d2203fc43f0312 0x61c08f83bd01fa) (w 0x23a089c4ad00ba 0x69c552411582ee 0xa544fc416f8cb6 0x74c4d74175853a))) (q (q (w 0x9761988d0283df 0x141a20fc29d074d 0x15544ac847908ee 0x27c051831b0a66) (w 0x126463a822f041a 0x287c14e83930722 0x17145bb442183a6 0x136c49c803f08e2)) (q (w 0x18240498068807f 0xf3c14581bf049a 0x18541a3846d0fbe 0x176475a86550fba) (w 0x1c4435e869f058a 0xc742e48b550bae 0x12c424a409380f6 0x2b8c22381bf89de))))) (q (q (q (q (w 0x2e341e489c308da 0x192c3fa86550b8a 0x136c0498c950fba 0x83c55e831d0dc2) (w 0x165415b818b0a72 0x24e43c186d30106 0x1dfc38187791292 0x116c4ac85a1163e)) (q (w 0x2c1fe853303a6 0x1052049c0c10ce2 0xf24261842d887e 0x2344aa442f9386) (w 0x10ce1af8a6c8863 0x115617780f70f7d 0x25ba231c189170d 0x128c422447783fe))) (q (q (w 0x4fe03d813e8913 0x1a0a247c07b1125 0x1ec04044b980f6 0x12f603d86a28103) (w 0x1a1a264c07b0d4d 0x1ec38844cd80f6 0x150e03d87088a17 0x108a2b8c07b0cf1)) (q (w 0x1ec58e442380f6 0xf0603d83c08b07 0x2eda2dbc07b130d 0x1ec5c545d780f6) (w 0xf2e03d83ca8beb 0xf1a1f9c07b07e5 0x1ec59e43c780f6 0x181e03d89348bff)))) (q (q (q (w 0x2ec226fc07b09bd 0x3dc5ed407b80f6 0x1124250846a8c3f 0x198e0cf88da8c8b) (w 0xb6a33cc3c91875 0xacc313467b86be 0x31f406887b08cfb 0xacc54980ff1a32)) (q (w 0x4bc57a46839572 0x4be0728d930242 0x46a343c2ff10d9 0x34c3aa468b81ca) (w 0x61c594811b18fa 0x1a9e183889a8d47 0x3fc4be80830d46 0x129425388ed11be))) (q (q (w 0x1a8e24f8687117e 0xacc09080590f75 0x61c182885101ca 0x127c34383071136) (w 0x39bc44146bb8d46 0xd6c1a3831d106a 0xc1431c88511ba6 0x226c24f89030b22)) (q (w 0x240c35d8525060e 0x1645c38aaa8c73 0x3fc0c3811f1506 0x128c47686a70d77) (w 0x127c351863911be 0x12c434146398d0e 0x6c315885111da 0x1a0c1b98afa8d07)))))) (q (q (q (q (q (w 0x18e4183889b030e 0xdcc31d46399206 0xc1c44d81870d06 0x2d4c07b896c8d07) (w 0xc1442880e50236 0x1aec47684a311be 0x127c31c8687030e 0xc1c44d86830d46)) (q (w 0x272c3b646399b06 0xad41a389bb0da2 0x22bc3158e288d07 0x3dc4698c771546) (w 0x210c1598bdb1526 0x7fc602888b0606 0x16840f88a988d0f 0x2172351c3fb03a6))) (q (q (w 0x1af615986a785fa 0x237a35fc39b11bd 0xbec42e46d189e2 0x201c335888b0736) (w 0x1b441a78be1032e 0xd6c445419791be 0xd9c61246d19b6a 0x201c2ce88d28dbb)) (q (w 0x19d458f8307161a 0x178a2cec2fd10ba 0x17dc33346df8c9e 0x1bbe0c48a1e8dd7) (w 0x17da37ac6350cc5 0x1bde33586670742 0xae415b848b0ed9 0xbfc40347018c46)))) (q (q (q (w 0x1c4617f88da8e13 0x1c4440382fd0da1 0x222a368c6f511b6 0x1c5e1ad871185fa) (w 0x13042528b9711a5 0x201c2d685a1115e 0x1e3c4b98547060e 0x19c432583250caa)) (q (w 0x397c01189e08e43 0x28fc7228257045e 0xc1c403472d83b2 0x222c390872d0e6b) (w 0x1b4442e82b3184e 0x76446c86f511b6 0x1b460cb88750dbe 0x237436fc3690ab5))) (q (q (w 0xda432f46d18da2 0x29d2390c6d10cbf 0x15fc40388d70396 0x234a396c5970b12) (w 0x22bc2ce84a51526 0x28b437385a711ae 0x72c0ff8ccf088a 0x644185459d8566)) (q (w 0x69c0ec823111ae 0x237a0c8c26504c2 0x1d140c88099143e 0x19543c4878f04aa) (w 0xd6c0cb88750c96 0x1cb439088dd0ce2 0x1f9a0c8c3790da2 0xefc0c883310302))))) (q (q (q (q (w 0xd6c0cb8875076e 0x237a0c8c72111ba 0xbfc42e8b0b13fe 0x64414b8ad3100e) (w 0x19a20c8c8d906b6 0x38d408e827905d2 0x89c6bc876d01c2 0x36bc14c80571d2a)) (q (w 0x167458f849f11be 0xacc18388070396 0x19cc46c82fd10ba 0x19cc32a878f12e6) (w 0x192c0c8888b064a 0x65c43a872111ba 0x1bbc1db41918da2 0x6460c88662832f))) (q (q (w 0x6245698a1f076d 0x36d4384426182ee 0x1c5c42e86f511b6 0x99637a88db10ba) (w 0x7dc5c681f107cd 0x201c07080d10eda 0x18740ec830705ae 0x99415981910b8a)) (q (w 0x1eba2cec6f511b6 0x167444546d183b2 0x1674568861c8b3b 0x9960c882650566) (w 0x1714132865f11b9 0x36d439a41918322 0x5dc5a442659116 0x18761db83b90b3b)))) (q (q (q (w 0x181a32fc1870771 0xbfc42e46e7824e 0x99432f88df0722 0x2d240c483be8ddf) (w 0x201c46f8395143e 0x996132865f0dde 0x1ad426e816b027d 0x132425e85430182)) (q (w 0x8dc119849f0b82 0xc2c3c68125046a 0x244156862d0a42 0x22741c88a1f10ba) (w 0xea41bc85d50f6a 0x1a443c482550c96 0x237c3388eb50f26 0xd741af87e711ba))) (q (q (w 0xc7446c8191104a 0x1a1c2f48e3c897b 0x31dc60182271406 0x2f740ff80f701fe) (w 0x217415986770b12 0x79463a44dd85fa 0xffc1fe8a3b0112 0x18240d381b70096)) (q (w 0x274438185f30a7a 0x1ddc3bc877f1282 0x2442c486350baa 0x2d421ffc5250c52) (w 0x89c1fc80890152 0x3fc63b80e11966 0x47c6bc812105d2 0x13741ff8b1f093e))))))) (q (q (q (q (q (q (w 0x2d141d0818500ae 0x19dc46f82fd10ba 0x209425e888b0172 0x236446b86350322) (w 0x30ba25ec80704ca 0x3dc3b68b1f01c2 0x1c340c2805707fe 0x2afc46f8daf05de)) (q (w 0x235c17e885d0566 0x222c05c88d90cee 0x12f44038191104a 0x7c27e88de8173) (w 0xa045a48adb086a 0x1e3424f8187077a 0x19c432585890c5a 0x17a44f488de89bb))) (q (q (w 0x19c42c480e70b83 0x23c65888de8d0f 0xa041de81770312 0x137442e82b30d0e) (w 0x2e41af88dd0c96 0x64441285d5097a 0x99418e88d911ae 0x319c17040b9900e)) (q (w 0x47c09080ef05a2 0x5de1bc83b30762 0x2bec2a284030095 0x1943bc860d0e8a) (w 0x2f445e2878f00c6 0x19c475a8d091d1e 0xd7c3f388dd0c96 0xc742c485d506ba)))) (q (q (q (w 0x222a025c287035e 0x99405c804b060e 0x236446b8191104a 0x19ac13c8e328097) (w 0xad455f88df199a 0x222c18388070d7e 0x18e0258875068e 0xad41cd8657157d)) (q (w 0x18c025887511be 0x99666688de8173 0x2e644580b90e69 0xee40ad870704c9) (w 0x18c05c8385191a 0x156a031c04b10ea 0xe2c30e40b986a6 0x201c388815b868e))) (q (q (w 0x2d22132c85d05fe 0xad41db83b902b2 0x18c13288de82b3 0x12e331804b10ea) (w 0x18e0db83d10a81 0x482132c32f1259 0xacc49e42799d36 0xf460be81208767)) (q (w 0x100e4dd8dcf0ed9 0x12f6325832f1789 0xd7c201c9cb0805 0x31641378ce689bb) (w 0xc464e86a30242 0x16840e98555004e 0x35e43b6402787f6 0x1ea43dd85ed00b2))))) (q (q (q (q (w 0x2174445849f0566 0x165c17f83070c76 0x167c35788d30c56 0x1e427c468787f6) (w 0x108c389875d0876 0x25242e48d470ae2 0x180c2f486870ef2 0xa1c1fe889d1d56)) (q (w 0x265203cc3450b2e 0x237c42e888b068e 0x3ad417f830710ea 0x209403c87631292) (w 0x198c46c804b0322 0xc1c26e888a80f3 0x1f9c03c88dd0847 0x197203cc04b0cc6))) (q (q (w 0x176446e84dd8882 0x64441280790b8a 0x1544445407991b2 0x2364338867711ba) (w 0x7e412145c98cc6 0xd4c22c82410026 0x74c1fd86270ab6 0x1c040c887a50bce)) (q (w 0x29d41fd859f0916 0x172403c880703a6 0x278203cc8df0096 0x17b45498d19040a) (w 0x9c4ac45c98566 0xfec4038d990b42 0x217417f8662804f 0x237c2778b59004e)))) (q (q (q (w 0x172402580790962 0x1c42013c04b0962 0x252475a88750d06 0x1726338863b0ef2) (w 0x21742118b99100d 0x156c1af888b05fa 0x180a211c6630096 0x3ad414388751b22)) (q (w 0x2e644a48703100e 0x18ec42e87790efe 0x23742ec86710b92 0xfdc31584a50846) (w 0x644412802711a6 0x1e445785950096 0x9e46f866311b2 0x1af416b81d30e69))) (q (q (w 0x100a03cc0dd1116 0x198c013807906ba 0x93c46f40278096 0x141c24f8b1e80f3) (w 0x12f43c7843512e6 0x209403c88751d6a 0x19c4013857f0322 0x1e60c3866311b2)) (q (w 0xd1c46f838b16c5 0x170442e424f856a 0x192c19782ff01ce 0xa1c03c824f10ea) (w 0x20942ec80270afe 0x198c46c86710322 0x295c1cc8b4880f3 0xe66280866a849f)))))) (q (q (q (q (q (w 0x1e4403824f077a 0x15c0bb4423804e 0x287c42e8db5055a 0x1b8c31484230722) (w 0x25cc58f849f0f12 0x2a1c43a8eb50f1e 0x12c03c880703a6 0x9c3388191104a)) (q (w 0x108e46f866311b2 0x12f624f81870a0d 0x129450f843f115d 0x13bc28188d3077a) (w 0x143450f866c8b83 0x180414085e90b82 0x237c25e84350c12 0x1c0c2ec857f0846))) (q (q (w 0x25cc58f849f0f22 0x2a1c43a8eb50f1e 0x12c03c880703a6 0x9c3388191104a) (w 0x237203cc66311b2 0x1bda03cc0790aa2 0x17b43b685331c56 0x217446f82b311e2)) (q (w 0x222c013880705f6 0x286a211c04b00f2 0x21c04682770212 0x9de5608241044e) (w 0x17b43b681f70486 0x100c1a982b3147e 0x108c35381d31b82 0x1e444581910096)))) (q (q (q (w 0x32c432644038cc6 0xbf4183885d100e 0x222c331802711be 0x36d2013c2b500f2) (w 0x21744038a3f09a2 0x100c17e8307004e 0x12c33180791116 0x3dc5b740278322)) (q (w 0xc0c421404b8aca 0xafc3aa4079804e 0x33c3aa4191857a 0x6444ef440381b6) (w 0x34407b82a48323 0x129c5d48912854b 0x162c57284e70962 0x136c32c878f0e8a))) (q (q (w 0x61c09044238bba 0x22fc02e84b3097b 0x34e43fa890f0846 0xd1c441864b063a) (w 0x2454698883505b6 0x12f2211cc990cf6 0x237c63284ab1bf6 0x243a211c9030846)) (q (w 0x1d545e088bf0b52 0xc6c4898d9511be 0x20d42118e770376 0x220c33d89151a62) (w 0x6ee64c82db068e 0x2fdc211c2fd1225 0x21b469f835f1136 0xadc53b87548957))))) (q (q (q (q (w 0x74c07282d70c46 0x17450744d188f6 0x17062f6875512b6 0x11ec0e984d10956) (w 0x7dc13b81a48957 0xd7c44d82fd10da 0x24c48a8dfd06d2 0xadc29982d701ba)) (q (w 0x243c69f81d3041e 0x244c2d688bf094e 0xbf444d40938b56 0x1fd2268c35f04ef) (w 0x20d46818df509b6 0x24542d483730c96 0x21b415a888309a2 0x24c3aa85ed17f6))) (q (q (w 0x244c54788bf094e 0x16ac2d085ad121e 0xc7423d81d30aea 0xd6c13b40939a7e) (w 0x1d52268c91310da 0x17261fd81f90916 0x2dcc251811311d9 0xec43fa84db0b92)) (q (w 0x8bc17e889b1a72 0x16a445f805d03e2 0x74c32584d1106a 0x24c69f831d08f6) (w 0x2fdc4898d9510da 0x220c543827689a3 0x21b448981d309a2 0x24c255427797ee)))) (q (q (q (w 0x243c2e082768957 0x116c04984ab122a 0x2d4a049c47b03a6 0x24c46f80e50976) (w 0x140466c409383a6 0x12ec23e8a150242 0x1445de82778106 0x370415b87551832)) (q (w 0x24c07282d718ca 0x4840c3889a8957 0x243c3c6849f05fa 0x12ac4c089131b2a) (w 0xc7404989030c96 0x220c5de886d1a7e 0xadc3aa8051056a 0x12ae0728dc105ae))) (q (q (w 0x226c13b89810845 0x24c255891506be 0x1445de886d1a7e 0xb5c15b87551832) (w 0x9de0728c651b82 0xff4211c4bb1b25 0x12fc270895c8957 0x319421182771932)) (q (w 0x9de049827701ca 0x181a211c4bb1b15 0x32423084d18352 0x274423484710896) (w 0xacc54944619272 0x18ac55c81ff11da 0x17060cf89130c52 0x9dc46f8ab51be5)))))))) (q (q (q (q (w 0x244c04989030b1e 0x34fa2e4c5c1033e 0x139c3fa464d86be 0x2452341c8350c96) (w 0x226c326868786e6 0x163c2e08df30b92 0x9dc46f80931206 0x220a2e4c19f1226)) (q (w 0xd1c1ae835b0d06 0x136c2384683863a 0x37d469887f50182 0x1512353c27711be) (w 0x20d42ee8d0d1a66 0x163c1e686830d4e 0x237c25380931206 0x1a0e0cf891304ee))) (q (q (w 0x1fd46fa8c531069 0x19cc530871d09b6 0x163c1e686831136 0x237c25380931206) (w 0x24e40cf891304ee 0x1a0e3bc894913a2 0x11a434284d90a15 0x1864294801d018a)) (q (w 0x343400ec5451756 0x129c2c783cd0a7a 0x1a142ea890e8d0b 0xda41b588350fea) (w 0x274434189151a7e 0x1f442e487791272 0x237c04989031156 0x17260cf891304ee)))) (q (q (w 0x135426d865d1229 0x1a0e2e2827711be 0x13462ef85cf09a1 0x177448a836b1a7d) (w 0x24c4818df5106a 0x226c5a481ba86d7 0x3fc07c886d05fa 0x6ee259811d18b2)) (w 0x11c422480c111da 0xdac3fa868308d2 0x67c489827711be 0x36b80ba)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338767792904755849467804898082820),(3,869298094457823392),(6,113643639274794003492151369),(7,37782916756040582982565917),(9,10872832132),(13,974901),(14,32522202704315604658525177418670729719643392614406),(15,122060287901856),(19,14228562004),(27,1188972292932182020),(28,1252030385236402194),(29,163424407381515613989675089924),(30,13208400238713586335751),(31,69290654358181577332474435170300305428),(32,16711983206),(33,1117020814115668071),(34,17047126135),(37,1031424931324297318),(39,59243748495756043683463301),(42,8449545644995675234437),(47,900812295524974729),(48,1031443076219551877),(49,107598235323386771469082629),(53,69218235057809073017856133),(55,66497598579369994469146769),(56,12953542829),(60,116556353404993),(61,56494238589367620699950238495420882950),(62,100617461989437),(63,999917878022512785),(64,1823983139865886726),(65,13423403111),(68,1117020815994978407),(69,1117020815994716263),(71,11678236816),(73,139653346140329),(74,111225898279994892218408969),(75,106115422822557),(87,103367511405016790553763859),(89,130869245464505973024653331),(91,122060555853971),(92,16980074677),(94,999920077649633427),(95,3570132465858042450274347536351285),(106,815241700896677949),(107,8117540287063797285021),(108,65289853518031260761792659),(115,2596457951153642117196160751337520),(118,1044943977483362406),(121,10846928735012546469922),(122,68915118141177129161875592),(129,968374536876777616),(130,963870386419851410),(135,977387234293784737),(136,99139628415845147576156228),(137,968384433756815529),(138,106114550341776),(139,846787561231138974403494821961),(145,17114259615),(151,68916741670855888258637984),(159,3166831053069703132748883200831401373210902534),(160,125359560630375),(161,32644797613785567904186404),(163,9408686257138436554909),(164,846764701413179532),(167,37726371519691933470824745679074433960165406457860),(170,2535568626940742411780187117355028),(172,7121298999747731169449),(173,1148524020402397353),(175,1148524020469473449),(180,96718788228421267281387537),(182,783719254432333957),(183,940889139211039346190545813541),(184,10805829789),(186,1148536115432923305),(187,421986028052827891151355782421874213314610),(190,1319069),(191,841835800446736092254993555485),(192,12953329821),(194,1319057),(195,1581217),(196,12953329809),(200,9371815284789191245956),(201,1022569000003632902621381337123),(203,1148524020469465249),(206,7010609527556194869412),(207,249),(209,1148522371202113708),(214,100616992120976),(217,107598235323386772274356229),(221,628938527136183828049355145337),(223,140202162667718),(238,4827778054639216519737397866684518),(241,3383639),(243,118760209039508),(244,905324141758152806),(247,815244452360388652),(248,1031434827734524070),(249,68311061118291729234288742),(252,92919941062758),(254,96218610196582),(255,100616656707686),(257,96218475946086),(258,100616522457190),(259,100617059360870),(260,70126036357782601903415398),(261,783718705347706983),(262,819750800901554279),(264,905329640255856742),(285,15237560108916392214578),(289,8449410519962276364451),(295,9408708776785438122087),(296,855787295844049043),(298,3383611),(302,21270183535853054370840062318959091741),(304,1148524020469440673),(306,14020102025498287628333),(309,20106967040385967671505755085683925024),(310,7121267467952061677705),(314,94019519832167),(315,139652272398505),(316,4624924243810295331381128048410760),(322,742796666782169733297973993489),(324,102762421305909871135793181),(327,1338767792904866543444695304945668),(335,105564995944616),(338,869295345544536211),(352,140200283398310),(353,15168135315),(358,140202229817527),(373,12819243169),(392,1116981778567045240),(394,316949828990609012000148881444),(395,2596457948433116197610038185394196),(397,99517145047188),(405,2040025),(410,1135006066506440733),(411,74959378268334505327657080),(415,855784545856962662),(422,56826376503411644545925260),(428,7969961809431265280148),(437,841876000920010477963840258116),(441,139646634795129),(446,1139536611417333862),(447,9150616477794412150904),(451,106115691405456),(452,14020102025499026227260),(454,869295344202203238),(459,125352446599209),(460,140202565157025),(467,1044931881915941009),(473,140200014946463),(480,4605269960899894172987930842523376364684361732),(481,12618104419557713666070),(483,3726688201035088969732),(485,32040260790891270690193414),(488,118757793104008),(491,905316444841205862),(492,59485062437015105915108400262820184068),(493,2040040),(505,32702359268957250212457692545293912996525304233988),(506,118210990497894),(507,14362935495),(508,14362927207),(509,15369789542),(511,4204000835524537035356263031869370274008137773),(512,106115422920880),(513,139648849649813),(515,8560307181928007909478),(521,70126110225840185393356998),(523,1148524020133937321),(527,1044941227764777105),(528,5172588922327787114420849935196263),(529,117110270763177),(530,12282282131),(531,12544182333624451440660),(532,7221280614359363798183568682098724),(534,7969898772232433442952),(535,6896516976984538906274170418143252),(536,97318323159199),(537,1139516820879220900),(541,1513254010118275088),(542,1513271052884082704),(543,14027399313),(544,2072797),(546,97318390276254),(554,74960411403111615664423014),(555,118210990071910),(560,38091568504006427437466809384741607941358917754886),(561,106115691372705),(569,1148535015250239645),(570,995412628858994824),(571,1071982617677865062),(573,125906229469331),(580,7896017178007041646644),(581,8449626709787021705349),(583,3800475177329927176196),(588,8560320680630114459781),(589,999917878962077855),(590,125352446599271),(596,14564384981),(597,8412674679791980544073),(598,14564384969),(599,869295345276100710),(600,1777879),(602,1148536666665304247),(603,14564368585),(604,1783450743219552262),(605,1777877),(606,118760209023112),(608,13872496541113814548545),(609,1777865),(610,16980353237),(611,21270183533376267081382243733627838505),(612,1805968741356404742),(613,140202632290448),(614,1841997538375368710),(615,107901352330105554702475324),(616,269901456376331069369736019972),(622,2072812),(623,4575269962972861579292),(624,1810645),(625,14967087321),(626,1810589),(627,20771662145633012813227876524625338397),(628,16980353181),(630,14832803997),(631,17114587351),(632,2089183),(633,1144053408338452544),(634,1826975),(636,1648378493627318318),(637,1827031),(638,17114587295),(639,14967038111),(640,14967087265),(641,14966988961),(642,14832836817),(643,120960776274080),(644,17114316959),(645,224307486228546),(646,122060556402833),(647,774690062797316140),(648,122060556402848),(649,122060556337312),(650,120960574890117),(651,1139511323186798632),(652,936854836707729548),(653,107598567364772951415496749),(654,103366958029716727928602697),(655,3914933431841384546748084184064053),(656,316950432973696283623354155034),(663,7121204412059384684677),(664,66527500755045),(666,15235047526),(667,1026915284316102803),(673,216061149020226),(677,9408857408767146664038),(680,16980123829),(684,614089594669226564500239564920),(685,2072764),(687,108203214796077944535818278),(690,1031424931324412006),(691,131407277252710),(692,128106528039079),(693,131404995551334),(694,1071984269831225446),(695,1071984269830963302),(696,213862125764674),(697,1071980969417031782),(705,3345258794391108064207753862736873961671491588),(707,1076457629264707728),(713,16040583271),(717,109959283810345),(718,106114751733921),(719,128108474212454),(720,128108473950310),(721,16711753830),(722,136904835407974),(723,128106594902118),(724,309521584181328966144806576173),(728,100067035111527),(729,1049464070926041191),(730,140203772993638),(731,32039338422149743168847878),(733,13134581738870691110980),(735,38690238400107759884599316),(736,139650124816503),(737,126941380505638513257439277),(740,139650124816457),(741,32644797613785568709779494),(745,7221379652282700511306904238661652),(747,14610105065593773359110),(752,139103590645933),(758,125906363785349),(760,1648379043718709294),(761,13134626775416653520932),(762,1010261835289832953430967541780),(763,16040444007),(767,7220795340956347186655558067339268),(771,32039338422143145293692932),(773,1148518522240180361),(776,9150400305012298367096),(782,106115624304809),(783,100617462005907),(795,13134626781464303018020),(796,1693493106257633321),(798,1116992775226589249),(802,12544200349122673844244),(803,140200283398291),(806,1144053406526513321),(809,21270183535850635891957489159732084809),(811,1148521271623344231),(815,12953567420),(817,14228062292),(828,13134969057235006455909),(829,1139516820744863892),(830,124258908299445),(831,14647012050793696116740),(832,1139514621720625180),(833,9371761233893054455837),(834,59157542131308132142980326755477463046),(835,139654889218169),(836,14056995511447354933336),(837,972894629648400534),(838,8560320698774203957381),(839,3514709),(840,3547421),(841,15237960931483593752626),(844,3318025),(845,3350793),(846,136354005450836),(847,3350797),(848,1139510223473844393),(849,8449563648397122256998),(850,7121267467952061710497),(852,15532708014095745040434),(853,968384433957970022),(854,15790962431127678763058),(855,8781695138458540515430),(857,8560158545546373832840),(859,3481929),(860,3252517),(861,972895730502475959),(864,3252519),(866,3006759),(867,869299193835266217),(869,103065538362170447883739204),(870,3547433),(871,2535558722512516134796365530431500),(872,8707894637618642919526),(873,3547437),(874,3481959),(876,3088693),(877,12483649703),(878,869295345544568989),(879,16980025517),(880,1032480683002335215376782557204),(881,3383607),(883,2150123604822501335320604474130436),(884,1116998272918945845),(885,140202632134759),(886,109412279795844),(888,3547457),(889,3187055),(892,7221379655909810011544118534676500),(893,977398774937337940),(897,3481969),(898,3514697),(899,131403519107230),(901,139100369035427),(902,104465886945443),(903,2924887),(908,2760969),(910,933445479859504793384852684860),(911,1044952225028817029),(913,977381736400035997),(915,7822230225905956069522),(920,103366375415956),(921,125908175700070),(924,900808995714924616),(925,27381194782),(926,774708206148550700),(929,3088741),(930,3449189),(931,3121509),(936,756693807639068712),(938,139648849559684),(939,1026909785281298532),(943,9297974257601974780028),(947,729668911339962396),(948,963859390498111574),(949,1116998272785121400),(950,954852191243370580),(951,810737003167514676),(952,864780198695960640),(953,6715430087282637553718),(954,1116981777828708472),(958,1134996176338190460),(963,89070240825456),(966,309521886523486867637536489532),(970,990909029164671124),(972,1139514621720789020),(974,115460667629670),(976,62870636635070970534658181),(978,9408884436961980653670),(980,1071984266945257574),(981,837758600931737658),(983,1062975419631042662),(987,869297544702042272),(989,869295345343004774),(991,74960411403094023478378598),(993,16711491686),(995,8560113501852780265574),(997,869295345208918160),(1001,21270183535853054370840060119734517789),(1008,846815067318801235305653002262),(1010,9371423412789482602512),(1031,125355600715879),(1074,1134996177076527228),(1087,12483231802),(1105,12544673261168609632338),(1115,316950432383413983513506349088),(1138,136353804116071),(1144,824258248886607975),(1154,1135043460841013357),(1155,138547123134529),(1156,824258248349737096),(1164,136351521972279),(1165,8449401512213265662054),(1167,1116998272919437432),(1169,139100771754146),(1171,99517145063570),(1172,7121289982101303779472),(1174,14020102025498287636539),(1175,98414411833456),(1176,8412584591852957442093),(1179,864796144299327633),(1180,3416405),(1184,3383655),(1186,103366241132677),(1187,2040021),(1188,3416445),(1189,32704890577782791981359106799023724855308197347348),(1192,12953436321),(1195,114852675792889670577692701),(1196,70126147164364328548991108),(1197,8560320691077555454115),(1201,2596457951153826530584904748990514),(1202,3547445),(1203,959372284820365376),(1204,139103523274797),(1205,117110136389781),(1206,125906229436562),(1207,1071982616738316390),(1208,614087176596095800318042095718),(1209,3449209),(1211,1148524020133937299),(1212,117110606307475),(1213,3121521),(1217,16980287676),(1218,9298190461722250543268),(1220,1044931881915932808),(1221,8412580083309285474341),(1222,125908175700131),(1224,104465886896230),(1227,119310501478486),(1228,92369781784616),(1229,13134590743870720811049),(1232,70126147101307335890870436),(1234,1121524407165583400),(1235,119310501478484),(1236,1031424931995656294),(1240,911162558709718157057434427433),(1241,115461003173990),(1242,972895729294401668),(1243,797230050293841964),(1244,7121258459103539544200),(1245,12617949331),(1246,16711753897),(1247,114852565098906732856778781),(1248,12544240881519320178708),(1249,12544330953511867547668),(1250,972883634062278792),(1251,574473094970082794893887996036),(1252,120960776315028),(1253,125906699329699),(1254,103366241099939),(1255,574473093641755076055350182020),(1256,3416421),(1257,3023205),(1258,17114316895),(1259,2596457951153457424542452978843660),(1260,100616656674966),(1261,824256599149428880),(1262,9335043392732400189484),(1265,869295345141883030),(1267,2109620692288900978903601092263956),(1269,8560320698775009566884),(1270,14056905430107817787460),(1271,71939646556238516089069670),(1273,7969853720291227910277),(1275,972894630654935187),(1277,810718859547385908),(1278,15348267596607023546456),(1279,140200014782623),(1280,1139510223473844388),(1281,8781668110260619231334),(1282,1116992774421282869),(1283,103366241132707),(1284,8560158545545970909286),(1285,846776247359135892),(1286,107598567364772951415431209),(1287,8560320675132556468360),(1291,8707705475438841536675),(1292,309521885859327508242703425577),(1293,7010586999660775391376),(1294,106115422937238),(1295,140200686117008),(1296,1148524019999678624),(1299,6653284013773808845578436851597316),(1301,140200283398294),(1303,614070551762994123787824332920),(1304,107598567364772951415431204),(1307,140200551866512),(1310,1319071),(1313,1135012671697289277),(1314,107598235323386772274618404),(1315,1116992224263053432),(1316,94905178138069340432818202),(1317,1062977070777671843),(1318,855787295844180131),(1320,7121222428107295973512),(1321,3449173),(1322,3121493),(1324,1076487866035806344),(1325,963875881494429749),(1327,99135754527523827993837585),(1329,128107467563177),(1330,7379557909382699409556),(1332,140202632290487),(1333,702632468759388188),(1334,103366375415972),(1335,98967321780289),(1336,1148518522239975526),(1338,1062975417483559014),(1341,7708197101385844333972135254269988),(1342,12618253056487828676693),(1343,1139530015287206069),(1344,140200685977744),(1345,972895729294401696),(1347,106115422920868),(1348,106115624149137),(1349,14020102025498287956028),(1350,7708197101385844351988185782779940),(1352,8560113507351143981158),(1353,118209782366374),(1355,968384433085481096),(1357,65285794743380556426846244),(1358,1032479775680835256241600561188),(1360,7969930299079226622021),(1361,905316444975431782),(1364,2040023),(1365,118210252169394),(1367,107598567396306945705582628),(1368,972878136772575380),(1369,13134568226422474448964),(1370,139646634762305),(1375,855784546461098086),(1376,102266461061291),(1378,500916914047733688568053822463071360368656),(1380,911162558709727164258098618413),(1382,117110606307506),(1383,114852675792889672457035836),(1384,1031430429688086701),(1385,106114751766686),(1386,13208332683068834390054),(1388,2596457948433374528592112544874544),(1390,2596457951152867254853227287904276),(1391,2535603290470436162648534027829268),(1394,13134568225872584286281),(1397,864790645130305600),(1399,267426484283635823224025587732),(1400,309517654655852345188011106340),(1401,869294244891959444),(1402,7969952814327443783828),(1403,2109620692289638907222691686940680),(1405,113643749955258444944179241),(1406,972888030967922833),(1407,810742501396193341),(1409,1121510669915029673),(1410,846814764460440773112898445382),(1412,1044945626281091238),(1413,869298094457856160),(1414,113643749955255696165109847),(1415,864791192133959733),(1416,9334890206565945901085),(1417,1044945626281091236),(1419,8560194570494699421841),(1420,68311208692245968312369315),(1423,13872528070709923864664),(1425,869298092914172041),(1428,100616253915238),(1429,125352715067437),(1430,103367511405016791560798230),(1431,103371385356380809277882390),(1433,864796144097034298),(1434,13134590746069945851940),(1435,7674638261117061832844),(1436,1139516820879155360),(1437,855784546461098128),(1439,8412679134458977919061),(1440,113945612326644796839477270),(1441,39549117110206455629949472906284777494),(1442,140200551833744),(1443,463042169349179571497212215443),(1444,106114751733918),(1445,1860053724232704050),(1446,100066833408053),(1447,12544736280227109961748),(1448,564565947730748941818984988804),(1449,8449581680388623073428),(1452,122060287959187),(1453,100063679217717),(1455,110512596828297),(1456,117659958976631),(1458,18777596976114776542098490935151214596),(1460,819754096349077556),(1461,869294795788623926),(1465,309521886523464344141237518396),(1469,1148524020133937302),(1470,59153242270379607570387240501977481252),(1471,972888031773327508),(1472,1148524020133961894),(1473,8376927351593282970459234346778646),(1474,106115691372656),(1475,106115691372688),(1476,999917878962077879),(1478,1062975419295498403),(1479,1148524020469522592),(1480,140200484675759),(1482,65289669010057028514988190),(1483,15168364722),(1484,1031433178601300070),(1486,1531274456747122755),(1487,99517815881782),(1488,869298635421351964),(1491,21436195036172093023793642868339974214),(1494,14020102025496744124445),(1495,13134563722822712401961),(1497,14056833363716612964420),(1498,15168086163),(1501,1116992225403764856),(1502,100617461989524),(1503,1031427680908771372),(1504,1031434827398979717),(1507,20771662155537440301522509057554415676),(1508,139100771754132),(1509,959372835784401053),(1510,107599010100150317097525289),(1511,2596457951153642076651117640908836),(1513,886442141503232741825787453510),(1514,7121294495048188510236),(1516,1117009816449097848),(1517,100617462005910),(1518,824256599686299750),(1521,2596457948433448315573356393431088),(1523,17114194087),(1524,14056968488198980911154),(1525,1135009372893569078),(1527,1031427680908943508),(1528,139102718173332),(1529,990910679572963476),(1530,9408663729242949976211),(1531,16711983273),(1532,272378244514514779922241994774),(1533,99517749035141),(1534,116561655931029),(1535,136352328237097),(1536,2190757759251544686370865824809028),(1537,8375637058864567959654),(1538,869295345276100774),(1540,292182262422707962826025648148),(1542,869298093518225553),(1543,869298093518200977),(1544,76169226533249654987735084),(1546,8560181067393338253414),(1548,117112082866309),(1553,65289890285396626838315144),(1556,13134969048988400803941),(1557,59155027327946957275708018381730652258),(1562,1044943426788049029),(1563,963869836932456534),(1564,14020102025498287956060),(1568,31133566489239492302782484),(1569,1148518520897798246),(1570,1031449121452834983),(1572,779215655408902277),(1573,26307452958),(1575,1044928033289469991),(1578,7896021708000048857174),(1579,106115489988765),(1580,118757927321736),(1581,972878135564689544),(1582,574463724540408509378176524391),(1584,959377233830633608),(1585,104465886920863),(1586,959382731254734996),(1588,74960411421128766241308716),(1589,7221379650771543236786418746949652),(1590,1032487029973717286405496569941),(1591,777463219196379063835288641562),(1592,8338788606713825362083),(1596,7464550724837109141155108247576621),(1598,118757994446981),(1599,7969898762885108310152),(1600,8560194579840548241553),(1602,8560149530649933652113),(1603,99517413490845),(1604,13134590746619634556964),(1607,864791745782644800),(1609,7896071249241727221809),(1612,1144013822497169554),(1614,1044961019443880069),(1616,1135006073687089211),(1617,108312969625746),(1618,8560081978854747472005),(1619,1044930232648343685),(1621,316950433490434824910536146980),(1622,968384433756758185),(1624,1148518522240229545),(1626,7084252354570109820987),(1628,68916741670855888258367620),(1630,846776246620684400),(1631,855786745484386461),(1633,1139515171880231093),(1634,279805582444863566835836362772),(1635,7268809891495854506117),(1636,869294244422123557),(1639,100617260679327),(1640,13134824943146777763941),(1641,138554371449009),(1642,125358554259597),(1643,13134590743870720876589),(1645,130871274849560556856459300),(1646,777463219196383572383054028845),(1648,106115422937254),(1649,102762421305909871135760404),(1650,6752301060730723270792),(1652,1116993324915392632),(1654,65289890285401574774816913),(1655,1148536115432972469),(1656,110620845065370569225388077),(1659,99517749076101),(1660,13171524772660922433586),(1661,529896674200315201552957677701),(1662,2596457951152682773895092763861012),(1663,7896017197248293642301),(1664,6383334649110935617672),(1665,2596457951153937301127937294794812),(1666,20771662145633012960815346511126167597),(1667,33854018603800831694340102),(1668,2596457951153199170125421045161996),(1669,93091900251240875354857492),(1670,7221379654700699738004498948890644),(1674,125357748199465),(1675,105565196853289),(1676,972895729294393492),(1677,7121298999747059966103),(1678,66800973817955370804969525),(1680,125906632220845),(1681,1117018063188656233),(1682,1116985070927142952),(1683,136352328237224),(1685,130303470641315),(1686,103366241099909),(1687,106115154485405),(1688,869294245496037524),(1689,103366240018453),(1690,9150616484391481917560),(1692,106115020128413),(1693,103366241058949),(1695,139650594676905),(1696,103366375415965),(1697,869297544702066845),(1700,9150409318805602140188),(1702,12544763301824874299460),(1703,139100503318685),(1704,267426182052135883570458206230),(1705,3006801),(1706,41210449367518525193892905716762476644),(1707,107598567396306946577735716),(1708,761200156850913382),(1709,1044950023857815697),(1710,990910679573217413),(1711,125357748953225),(1713,16980353052),(1715,9335169491869209362476),(1716,17114521790),(1717,13134644787066249257001),(1718,851283146057941036),(1719,1148536666665427142),(1722,93089465064845414636953620),(1724,972878136973877384),(1726,139654620258357),(1727,959372284619038784),(1732,900812292571865128),(1733,972894629782790313),(1734,125357748330601),(1736,140200283398255),(1737,68916741670855888258506900),(1740,1031423831544315944),(1741,136348099911745),(1744,574473094970082794893888233608),(1745,972894628238991493),(1747,9335169494617988431900),(1748,125357748953229),(1750,9150400302262378332280),(1751,1148518522240180368),(1752,13909421561056030588988),(1753,864794494696235072),(1755,6752287546632903573640),(1757,107598862557726223549145156),(1760,12148048019),(1763,107599010140682713744089156),(1765,139650124759189),(1768,1144040212051435666),(1770,1139511323186798761),(1771,12544231877068844466196),(1772,815244452360765552),(1773,846779546430939180),(1775,792726454291169425),(1776,815242252061605928),(1777,12544330956260780974100),(1778,54709981492775205646696476),(1779,6973684503757633945628),(1780,9150400302811999830056),(1781,136351522816065),(1782,1117010361103949877),(1783,12618036868861838139465),(1784,1031423831544316016),(1785,113643749955258445145481289),(1786,99517413531805),(1787,9150431836807632273528),(1788,9335169493522370109560),(1789,68916741670855886177992841),(1793,9150400307211321622648),(1795,1116998272919339128),(1796,136351657033793),(1797,1135007169977983041),(1798,963870383936290881),(1799,1117002670965063745),(1800,6752319077326712242228),(1801,841825826218405933858657837069),(1803,57430913249740348369240104),(1804,103368729025234195102474310),(1805,1139516820744904867),(1807,108203214796076295335501894),(1808,124258908332195),(1810,74960153085638142573183096),(1811,118210252169397),(1812,113643749955258444944171081),(1813,15168430258),(1814,824258248953725061),(1819,16980025501),(1821,126941380519152061321445424),(1823,933445479712025428483052675117),(1827,6936791021113678594088),(1828,1148520721599053990),(1829,7084410014100092207265),(1832,13909331476968385454153),(1835,777463219196383572383053946915),(1836,65289890402512759688601736),(1838,57430728714737917933682732),(1842,104465887043750),(1843,108203325431499792375685158),(1844,17046970513),(1845,104465886912675),(1848,559605119375428575655932231843),(1849,279804977465557526442846486548),(1850,1116998264999551017),(1852,107599010176718108034105380),(1853,982944340645484518681075564548),(1855,114852675792884723244965917),(1856,16711680064),(1858,125906229502109),(1859,2535603293493341052535310234648626),(1860,7084401007450525270044),(1863,1032480683002389265717458739241),(1865,114852565098913881561800764),(1866,9408663733092046110883),(1867,13134969048988400787492),(1868,68916889244808477934780548),(1870,7708197101385844333972135791304749),(1871,968391030155419826),(1872,102763306898245296610058260),(1874,959370086870974597),(1875,102764192359993925010366493),(1877,911162559152462532824600518697),(1882,14020102025498623172653),(1883,279804977465557526443383431188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1740cf81bb1225 0x193455a889a8377 0x112423484db122a 0x9dc46f81bb11da) (w 0x21b2353c19f1226 0x226c0d082fd1526 0xadc48a864d0c4e 0x1d5447684db088e)) (q (w 0x3844e1847108da 0x18ec35380c101a2 0x9dc46f89d10ef2 0x22fc2e0819f1226) (w 0x7463544478b92 0x22ac3e884470a7a 0x24c481827711be 0x762e488bf06d6))) (q (q (w 0x226c223c2fd10d9 0x69c2d38d390f8e 0x240c29e85450a4a 0x1740cf89130126) (w 0x326407a8b488d4f 0xd74579817b18ae 0x1af66fa80dd0126 0x19cc4368d4f1229)) (q (w 0x18ec35e889b05fa 0x1fd435389d10ef2 0x67c489836b003a 0x172445f805d0b82) (w 0x244c2c4890e803b 0xdae0498903033e 0x5bc5be401d803a 0x1a9e2e8890e82df)))) (q (q (q (w 0x39a44ed46bd82de 0x172426188be8d7f 0x2a5c07f86be8ddf 0x112e22586068d7f) (w 0x3046e5846b0316 0x1af237ac8ab0fa2 0x18ec3bc894913a2 0x67c48980931206)) (q (w 0xacc59d46bd8b82 0xbf4135886d06f2 0x34fc5888369106a 0x226c35e89151792) (w 0x4840b28e69030e 0xdac02e890f041e 0x244c2e488bf0dde 0x1aaa135c5c1033e))) (q (q (w 0x62c29388ed07e6 0x372c37a8de308d6 0x1ddc4a0826b0182 0x244c45587d10c76) (w 0xf541e985c1033e 0x9dc46f80931206 0x741e4890f06d6 0x226a135c5c9117e)) (q (w 0xdcc33b89150c9a 0xfce487819f1226 0x39621e8c0dd07a1 0x21b421a82b30d7e) (w 0x20d414582fd0c12 0x193469f889b06d2 0x9ac26d8683122a 0x1dfc38183d10fea))))) (q (q (q (q (w 0xdac48783f30c76 0x237c00e83c90dde 0x17040cf891304ee 0x762e488bf00ba) (w 0x244c1b583f30c75 0x24e43bc85c1033e 0x10fc550401d803a 0x23c29e83ef04d7)) (q (w 0x7940fa85250ac2 0x2d2458982270b4e 0x226c0c3811f01fa 0xadc35f886d05fa) (w 0x6ec0688dcb1932 0x1e243c789410e8a 0x1742e080931206 0x172445f849f06d6))) (q (q (w 0x237c00e84a311da 0xdae0cf891304ee 0xa5c6e585e3142d 0xd1444d88351a62) (w 0x2eb432d8883067a 0x136c327809306d6 0x7424f83d10fea 0x237c2e488bf00ba)) (q (w 0x24c48186a704ee 0x128c0dd88ec8127 0x7446f819f1226 0x6ee13b85c9117e) (w 0x6ec16786bf088d 0x24543268d3f1136 0x244c25188ed0126 0x7413b88df033e)))) (q (q (q (w 0xfcc2e488bf00ba 0x10d42fd8c2a803b 0x16ec2fd8d068127 0x297c202815704d2) (w 0x2cb456a855d15ca 0x25044e887051bde 0x1ddc3bc878103c6 0x6ee1f88525079a)) (q (w 0x24e42c485d118d5 0x154448a427793a2 0xf462ee865a86d7 0x141a1f9c5ad13d5) (w 0x281c3aa44478986 0x4822ddc9bb128a 0x375c0d945c192a2 0x13ca0d9c0c907aa))) (q (q (w 0x7fc67044c5898a 0x15c62b8869489e7 0x172641b8b6b0fb5 0x25e43b381d71d49) (w 0x108c3ea45fb940e 0x17425f81208847 0x1a0e2d088108c9b 0x122a353c3fb0aa5)) (q (w 0x7e4009448b83aa 0x1afe5ea886e8d7b 0x1afe35f83471d11 0x193406c80510ecd) (w 0x39463281210636 0x2dfa06cc1870976 0x38433d46ef8986 0x1f5470d87671bca)))))) (q (q (q (q (q (w 0x101a33dc35f1376 0x2d1a203c53503f2 0x28dc1ce839f02f2 0x5e61aa80cf04a2) (w 0x141a128c4f10a21 0x10fc00f4355887e 0x614047439d830a 0x1bde22980128deb)) (q (w 0x1c060c28a3d011d 0x35ba384c4bb1391 0x9142f247118952 0x15c13f81028e27) (w 0x15944d48abf07ee 0x40e5cc804b08ee 0x239a23bcd8d0b0a 0x18ac49781ff1526))) (q (q (w 0x12c454145658c52 0x7fc54980ff071a 0xd940c08150871b 0x5fc23487ef09aa) (w 0x5fe49c8449079a 0x43c1de82e50231 0x24340bf88d91b26 0x734417832714f6)) (q (w 0x89c0d3802f0056 0xaf4425878700a2 0x274431282b3057e 0x21f425781ff1292) (w 0x2e6447e88e709e6 0x18ec3bc838d07ee 0x43e45c84770aca 0x43e0878b85157d)))) (q (q (q (w 0x89c0bfc6a504d9 0x11de0c383bc871b 0x12940874717895e 0x84445c890b11ce) (w 0xbc165876e821f 0x1c5a390c1a70182 0xe442fc472d970e 0x21c0ff8a030e2e)) (q (w 0x4a38bc6230e5a 0x1c5c07f8119005e 0x1cb40c182bf057a 0x1de431d89128e2f) (w 0x24542e8853f13a2 0x22d42d4882a8e6b 0x23fc46b890110f6 0x13cc108810f0e6a))) (q (q (w 0x28242d285750096 0x1a1c4894045808a 0x141432e8045021f 0x280c29185e50976) (w 0x28242d2804b03fe 0x1160c18121093e 0x20c43f880cb1ce5 0x22ec47f88e911b6)) (q (w 0x17e40224211909a 0xbc01581cd0f42 0x21c0d384af0026 0xbc407b872d0306) (w 0x1c5c5498abf0722 0x17e40ee404583fe 0xe4402281c10a6a 0x7fc38b8abf1526))))) (q (q (q (q (w 0x11639680870096 0x11602282a5124d 0x15c1128a910f75 0x12bc1c684af008a) (w 0x86c602404583fe 0xa740c8417f82fe 0x7061938cc48323 0x21444418903106a)) (q (w 0x6440188555121e 0xacc1538623008a 0x301410e82970576 0x5fc07d81190182) (w 0x2d220b9cb4902e6 0xe3c0b981918a12 0x130c04441739692 0x86e26d86e083bb))) (q (q (w 0xef2152cbd911b5 0x5cc11386a505c6 0x1ddc31d417382fe 0xfc42c286291706) (w 0x316c5a444af894a 0x17960b9841689e7 0x1a92279c4f30779 0xd94432459d8b3a)) (q (w 0xba4544808e8bf3 0xec463146a581f6 0x1674003838d1692 0xe340fd86a4871b) (w 0x174261811e8d4b 0x55c2f787e48dc3 0x147470f8563084e 0x1de40f189411272)))) (q (q (q (w 0x18bc31d84af0eee 0x1cea257c3f10892 0x158c0ab85ef099a 0x78c4a08b830a3a) (w 0x170a266c3f10c5e 0x150c2fa852b0d52 0x102401b86970d36 0x151c7158513086a)) (q (w 0x109c01084d50cba 0x1c6c165864508da 0x20d426686d70dfa 0xaac25786871672) (w 0x22fc428888307e2 0x83c00e87d11156 0x18bc06081e5063a 0x15d45c38091070a))) (q (q (w 0xbbc1d8822f0112 0x46408f849f0656 0x1140b985e5071a 0x1a94370817f000e) (w 0xcac48984490b3a 0x16742f286a5023e 0x47c25d88df02fe 0x5fc2ce85e50d4a)) (q (w 0x23b20b9c5e5121e 0x5fc08f85e50962 0x5ce0b9859d0d4a 0xbca0bfc4b1023d) (w 0x5cc10b8057170e 0x33a45bd89128597 0xb2c08c802f0656 0x47c0b989e312a2))))))) (q (q (q (q (q (q (w 0xe364f189510596 0x1dd4257c1c50111 0x3dc1fe80450c82 0x8b40b9802f071a) (w 0x3ec5a484f305d2 0x13ca2a3c121071a 0x33a459d459d970e 0x15c1128b870c86)) (q (w 0x151a112c173004a 0x2912112c225030e 0x2cb438785250af6 0xcac112454787e2) (w 0x23fc2a3869c8b87 0x170c47488e506fe 0x3bc07b8225093e 0x5cc0d38045071a))) (q (q (w 0xb2c4a8817e844b 0x5fe11280ff13c6 0x13ca112c2ab1ae9 0x4621c6c1870986) (w 0xe322a3c9e312a2 0x22ec02e89130722 0x27120bfc19f02fe 0x18d4044438d93c6)) (q (w 0x151a2e1c17f008a 0x170a2f2c0f701a6 0x4822e1c173038a 0x2222fac1870976) (w 0x18d40b9864383aa 0x4a34bc04502fe 0x170e2f286970b86 0xafc07b8b7b11bd)))) (q (q (q (w 0x114257876c8bcb 0x190c0b9817f0c6a 0x18d402285c30bca 0x1bba257c17302fe) (w 0x237a2e1c02f030e 0x1db421f81991b5e 0x1b8426180f7082a 0x32b42e183f9030e)) (q (w 0xfb40228173095e 0x5cc25785ad0b86 0x11d623a85068333 0xaac0e045c3830e) (w 0x12fc20685c28383 0x61c21f859c8b87 0x32b41fc84bf082a 0x1b64112459d808a))) (q (q (w 0x6642e1859c8c87 0xba45444199895e 0x12be5a4808f045a 0x1acc4a8838d18b6) (w 0xe3c631459d8976 0x65460289888b87 0x3ec257469782e6 0x1acc0b9802f0a8e)) (q (w 0x8541de44af8332 0x12bc2f2876c8d37 0x6660cc86970b3a 0x5cc0fd89510d35) (w 0x147c2018376895f 0x25440fb817f0c9e 0xb441c2839103f6 0x190c58f459d82e6))))) (q (q (q (q (w 0x69c48787f51106 0x127c060817f008a 0x16742fc83850722 0x7ec4a8811f095e) (w 0x151c0b9819903ee 0x5fc59c86868b3b 0x13722f2c1fb12a2 0x2ec1bb86270a92)) (q (w 0x100c0b982d10e4e 0x66422d85e5139e 0xbc10a821903ee 0x12bc17183850722) (w 0xb8e0b9854705a2 0xb44171859d10a1 0x12bc1c881730a8e 0xb8e0fd8951000e))) (q (q (w 0x254417182e90779 0x8560b981fb042a 0x5cc00981d503b9 0x8b40bf80450c6a) (w 0xb8e10a85c31692 0x5fc022863503b9 0x8542e18b49045a 0xb8a0eec173038a)) (q (w 0x77610a81dd084a 0xc9c39789650e41 0xfc43d58b2d0556 0x1c9c39e87391a86) (w 0x74c0e785ad0ede 0x8b422d80450c52 0x3bc10a85c31692 0x128c0b9802f01ee)))) (q (q (q (w 0x1f2a171c17f0332 0x2a6c39c8415087e 0x328c3b482e30eae 0x170c5a48199034e) (w 0x3dc02283f9042a 0x61c090802f071a 0xd52171c17303ba 0x13cc0038b87028a)) (q (w 0x70c39381870242 0x3dc0cc845b05c6 0x7740c38121071a 0xb8c0e2808902e6) (w 0x5fc31a8173008a 0x8542e18b49045a 0x3fc258838c800f 0x4341364007800e))) (q (q (w 0x5cc00382210596 0x1160fd808e800f 0x22e2086c1850231 0x32920b9c57f0b0a) (w 0x70c115419980a2 0xc0c41f41dd83ee 0x852136c1d1042b 0x9b613687390386)) (q (w 0x1ce4165c2bd1b5d 0x3392171c05100ae 0x38471643278522 0x1c4438215071b) (w 0x100e5608242842b 0x392414c84af8112 0x7dc74a8daf0456 0x9b410a8739057a)))))) (q (q (q (q (q (w 0x221c31a88bf05c6 0x12ec08e4215800e 0x20fc068810c84db 0x22fc6d780f70606) (w 0x85415f8007110e 0x15c6d788be85c7 0x85610a82bf05c6 0x14402b82cb0ed1)) (q (w 0xb8e25884b48597 0x211425ac00714b5 0xe6c3868769071a 0x23a226ec8ed0c8e) (w 0x137626e84f397ee 0x2234279c30309e5 0x151e1c68845000e 0x1565e080a900a9))) (q (q (w 0x21122a4c4bb00c1 0x151c3b4847b09e6 0x902279c007111a 0x32c466782431a02) (w 0xaf40fb81c50596 0x137447684f30022 0x13ce261841889bb 0x167602e854787f2)) (q (w 0x2c0c2f2cded1089 0x2a8c2128d5b18aa 0x1c446859d03fe 0x2a440e682a28b3b) (w 0x1c0ff87a51546 0x1da42a38daf0c46 0x16746d782bf057a 0x23a22a3c8ed00ba)))) (q (q (q (w 0x17e6181859d87b6 0xacc4228007111a 0x1a1e18188448c87 0x10943e18c550bc9) (w 0x1c44681ff0f8e 0x17964768daf00ae 0x234a34bc0e10d0d 0x127c25d8b1f1ca2)) (q (w 0x19dc34b81850242 0x1a6e2ea83db11d2 0x7742fcc5f91089 0x36bc02b8007111a) (w 0x34442246a591da 0x61407b83030232 0x1c446869b0ed2 0x209c47380571162))) (q (q (w 0x16744768daf11c6 0x16762f284dd0d4a 0xa6411781cb0bf1 0x190c6d780570b3a) (w 0x23b4003888d0a8e 0x16760c2811e8a8f 0x12d42f2c19f11d1 0x36bc0c286ee896b)) (q (w 0x36dc61b82b311da 0x17425a88450766 0x151c26e88ed0112 0x1da225ac5e50c6a) (w 0x36bc6678c491b6e 0x17e647684250596 0x2d1404780fb067d 0xaf42a587691892))))) (q (q (q (q (w 0x7fc21285f90c46 0x1a1a19fc8ed096a 0x69400944b58566 0xc0c4228cf718aa) (w 0x190c60186868c87 0x32c472482410d0f 0x23b40ff8425096a 0x1c19f888d0bca)) (q (w 0x2a426184148d37 0xc0c4228c55044e 0x298c003888d1b5e 0x18d434d808900ba) (w 0x10942a384dd0bca 0x130c04946a591da 0x2744381855f0c12 0x1ddc3bc877f1282))) (q (q (w 0x1a5c01a46a98a4a 0x35e420a8769013a 0x211435484c1093e 0x7940fb82190606) (w 0x17425a8daf0d4a 0x175434d86290112 0x19dc19f88271926 0x15d44768007111a)) (q (w 0x179431a854714c6 0xcfe47384dd11c6 0x37b44de894707c9 0x22346ea8547908a) (w 0x179626e833f000e 0x174432584cf0a79 0x133e2bb85250cea 0x21dc26785e511d5)))) (q (q (q (w 0x13744718007111a 0x17960ff833f0792 0x1d044a08d910abd 0x23ac00d85d10a7a) (w 0x195c1a78357108a 0x79419f83c90bca 0x239c0ff85770a4a 0x1374471882711da)) (q (w 0x11145a28c628bcb 0x4c2f282271892 0xcfc47682cb1946 0x31841f645e5904e) (w 0x36bc02b800907d2 0x23b42f283e9857e 0x23b22f2c33f09ba 0xfa619f84dd07d2))) (q (q (w 0x1c4468cf70a8d 0xcfc1f4801309ba 0x195e0cf80888a8f 0x15ec37d80cb13cd) (w 0x1c44688b10606 0x238c292833f0792 0xc0c4cb457b89ba 0x4740da87e90af6)) (q (w 0xacc173884502da 0x4c0188547054e 0x7ec0ff83e90596 0x238c4768007111a) (w 0xfa62f2833f09ba 0x23a417584b505d9 0x223420885af0242 0x328c1158227000e)))))))) (q (q (q (q (q (q (q (w 0x109400980310596 0x195c19f88ed07d2 0xcfc651822b09ba 0x23b41f484250596) (w 0x32c411f86868a8f 0x151c2d288e9096a 0x10941658ca30456 0x22342f2824507d2)) (q (w 0xfa619f88ed000e 0x90432187c311d1 0x44003888d0a6a 0x17e44768e491962) (w 0x12d61f482bd03ee 0x251c31f841107d5 0x103413c43eb8c82 0x224083810b01ca))) (q (q (w 0x21140ee81c3177a 0x23a41fc89d90606 0x2c00882cb07d6 0x2234476833f07d2) (w 0x9e626e84b5000e 0x17e443b8321104d 0x223415e81f71c92 0xb2e13c88ed000e)) (q (w 0x21143f48df5104d 0xc7e18f83230642 0x209c70b8cbf19fd 0xaec1cd831d041e) (w 0x223413c831f10ee 0x23aa19fc8ed000e 0xccc19d88451246 0xb2c18f8877067e)))) (q (q (q (w 0x9e6003888d04f2 0x1bd2165c4b11a31 0x5764f9815d03f6 0x31f427f81851435) (w 0x189425889b5092e 0xc7e13c80ff1556 0xc7c07f815d18f9 0x16720aec2790962)) (q (w 0x20c5c4433380ae 0x276c04786e102c6 0x2a4c0fd81ff0666 0x3fc258815d136a) (w 0x2f720aec31f04f2 0x185c18741638566 0x184c18642798612 0x4942db43098c36))) (q (q (w 0xfc45a08df2861f 0xfdc41f8b990b0a 0x8aa18fc62b090a 0x1dbc0ea8055008a) (w 0x16b40258a0f07f2 0x574242831f00ba 0x11607d80f701de 0x15c6248db70edd)) (q (w 0x19ba19fc0fb01ee 0x7dc6ad43e9968a 0x12fc38f841b0ede 0xcfc12043eb80ae) (w 0x32c46d78e490486 0x1dbc15e89d9038a 0x1dda206c851084a 0x112442584c1099a))))) (q (q (q (q (w 0x12ec41f81731086 0x61419986e1093e 0xafc07b8daf0122 0x7940fb81ff0ede) (w 0x21445fb884d081a 0xfa20b9c7a302ba 0x2142fb885109fa 0x75411581fb0096)) (q (w 0x252a206c17300a2 0x1ddc3bc89411272 0x210c2c083f10982 0x12ec41f80c1109a) (w 0x15408c849f0656 0x103404781850666 0x75411581e503f6 0x12c317848507f2))) (q (q (w 0x212c0ae817300a2 0x109c2a18c4a80ab 0x6145a28a1a83ab 0x55c0ea80c10232) (w 0x250449c8def1c3e 0x21443bb877903c6 0x210c224831f1be6 0xfc42ba862f107a)) (q (w 0x12940b980510096 0x19dc2d6883f02ba 0x212c02a85ab109a 0x12ec071811c863f) (w 0x37bc70f81d4881b 0x78c4a089390182 0x28f43bb87790232 0xc7c2248df302a6)))) (q (q (q (w 0x129433b840d1086 0x16ac41f884d07e2 0x20f402a85750b5a 0x5cc028804b0c5e) (w 0x11202ac84b02ba 0x2fdc42686770946 0x11602a884b02ba 0x210c25d845100c1)) (q (w 0x2cea022c173008a 0xfa442840558c4a 0x1c1c02a8d5d0a02 0x23c0fd822705d6) (w 0x12ec62c8121030a 0x328c270848282a7 0x47407b800b02a6 0x36bc42841538976))) (q (q (w 0x7563b782bd02e7 0x48407b818502a6 0x384208ec4bb023a 0x21440fd8cb1084a) (w 0x46a0a9c11d00a2 0x54c04780fb147a 0x47625d811d00ae 0x1dbc15e805702e5)) (q (w 0x54e08e80e301a6 0x12ec19989db023d 0x38c069876f057a 0x7520b9c153023a) (w 0x75608e80e301a6 0x2a8c20e81a71d2d 0x38a441f843f0b4e 0x1d8c3b289d112e6)))))) (q (q (q (q (q (w 0x16242ea86771592 0x213442585e90c56 0x12143e185351406 0x12ec022884902ba) (w 0x3ec6db881903ee 0x38c069876f02e6 0xbae0ea8153023a 0x129433b83ff0981)) (q (w 0xfac140883f1096 0x7dc22d8849045a 0x5cc07d8db71032 0x47407180d30ede) (w 0xbac1fc81d502a6 0x34e022815d090a 0x175464489d31591 0xfa64a3884c863f))) (q (q (w 0x10521f5c43f0111 0xfe425d808908ea 0xfa4069863507d6 0x5cc08381d505d6) (w 0x574242811d02a6 0x10fc72c40d3808a 0xf241e6883f0986 0xc7c40c411d80ae)) (q (w 0x212c0d381cd0cee 0x7ec1398531044e 0x2134028808f1886 0x67c3b785e909fa) (w 0xafc15e86690cd6 0x21444248daf168a 0x7fc5014153808a 0x2b2429185250bd2)))) (q (q (q (w 0x1dfc4e887030a7a 0x128c33b8b0d0ef2 0x21342c485d5090a 0x210c0a9811d033e) (w 0x1214022884901a6 0x476425881902ba 0x329c03683eb0155 0xcfc3b781ff02e7)) (q (w 0x36dc222818501ee 0x38a20eac057010a 0x338c49c877913f6 0x18ac0ea81190182) (w 0xcac261884d107e 0x210c2248849093e 0x15c02280d302ba 0x9ce0a9811d030a))) (q (q (w 0x7fc4de8c41107d 0xcfc0ea80c103ca 0x47413983330242 0x210c0a98057030a) (w 0x574022884901a6 0x34e14c8172808b 0x2146db86410026 0x4a08ec33301ee)) (q (w 0x36dc08e81ff1892 0x47619980f7010a 0x10242138571006d 0x2e0c21a86fd0e36) (w 0xfc425085eb0156 0x11245fc801500da 0x236c3ba88bb1216 0x16ac18188a717b2))))) (q (q (q (q (w 0x8bc0f285750b5a 0x4740e7804b044e 0x48407780f70182 0x6c0ae820f0666) (w 0x36dc14c8091008a 0xf240884037810a 0x1dd4036804f0156 0x36dc14c80f70216)) (q (w 0x2ca027c49f010a 0x109c1e7848f0dce 0x30443f87f108da 0x13c08c8a2b066e) (w 0x1b542b0861b0a5a 0x1cac2f586fd0e36 0x2cb45fc8b830e5e 0x229c24f80851b6e))) (q (q (w 0x5741f884490f92 0x89c0f2890b0b02 0x2442027c299039e 0x1b626a84db0bc2) (w 0x1ae401c80010379 0x17bc26484b90d62 0x15842b182250a5a 0x1c6c392894112ca)) (q (w 0x1b4604864502ae 0xcdc060887f0fe2 0x13c07781191456 0x242c113858103ca) (w 0xb741078539039e 0xa6404882450036 0x1f2424f80851b6e 0xfc448984bb11b6)))) (q (q (q (w 0x130c19588bb02ba 0x7940608c408003 0x1dd407b84250232 0x57400080d311fe) (w 0x12ec46d80851b6e 0x619584c31176 0x40ff8425145d 0x11401b83030656)) (q (w 0xbcc2a581ac8003 0x12146d78b450c46 0x11201bc1ff02ba 0x67c3ba40398606) (w 0x23c6db8327039a 0x286a027c0f701f6 0xcac4898b450a12 0x401c804f023e))) (q (q (w 0x2d1421287548003 0x7ec6db804f1436 0x13e0478327039a 0x13a036c0f70025) (w 0x40c28a3d0606 0x10c4ac4001808a 0x13e18388168087 0x67c48940b38766)) (q (w 0x2ce1d980b301a7 0x1672088c2b31561 0xba413d808f16be 0x47c1f78e18823b) (w 0x23c5af8185085a 0x5ce15982ca82a7 0x1fca0dec4bb17e1 0x110428941d58d02))))))) (q (q (q (q (q (q (w 0x116433e427389e2 0x72400988f107f6 0xacc16b81d30bda 0x7dc5178dae84f7) (w 0x214cc011057a 0xb2e0bf889700a2 0x1dd41658a471c59 0xaf430582988597)) (q (w 0x34400042999226 0x3dc6d780570232 0x225c48982cb057e 0x36ba000c29902fe) (w 0x244c15f82cb830a 0x1c02174c8130002 0x1dd402881cd064e 0x204c14c800105d2))) (q (q (w 0x1bbc0be87f08003 0x236c0e080c10196 0xaec60c804510fe 0x5fc44b86250566) (w 0xfe402884c31aaa 0x736004815d090a 0x10b414cc0310241 0x130c0e68daf030a)) (q (w 0x57424281e907f2 0xba602888311226 0x24e432284d504a1 0xccc0778b2d0e52) (w 0x6141f8848511ca 0x198448842518942 0x12e2175c4d509b6 0x14b418485ef1cf6)))) (q (q (q (w 0x2e0c2b0856302ae 0x302438d82551282 0x794175844908d6 0xbc443f836f06f2) (w 0x9440858a2b05de 0xa943f88aff0942 0x229c06080e10622 0x5fc44b89130f92)) (q (w 0x239404880150016 0x16040ae83f1090a 0xd404e82728613 0x11b426d83c91222) (w 0xc7e22480cb0c8a 0x101451384370ae1 0xc7c3f8806b0792 0x204c4538cd711fe))) (q (q (w 0x1ae2c083f1002a 0x1b5470f8cf7008a 0x1cac49c89d10d6e 0x3bc46d8b2d0e52) (w 0x48408c849f0976 0x5fc44b89130612 0x121447280511062 0x22ec2c0815d07e2)) (q (w 0x614409800105d2 0x1b5470f806a8613 0x1cac49c89d10d6e 0x3bc0858b2d0e52) (w 0x1214472881300a2 0x12840c2858107e2 0x302427b86ea80d7 0x1fc41b780c105d6))))) (q (q (q (q (w 0x144489816d0232 0x5fc1f8848511ca 0xba445d84a10576 0x9420b6c2b302ba) (w 0x5b403581210182 0x144418891302ba 0x21c00082e91176 0xc241598045030a)) (q (w 0x1ae409817f112e 0x5b646d84bb1b45 0x3ada035c18500d6 0xe3401a80450182) (w 0x26c0b6845b07ca 0x2e6411388ff014a 0x5fc44b806b03fe 0xfdc45d80511062))) (q (q (w 0x574242800105d2 0x2754604406b9026 0xc443f8836f05d6 0x23945a2800b0182) (w 0xaec01b83f1090a 0x57417488bb0942 0x5fc4898daf0566 0x175462785ca82db)) (q (w 0x94645d88ff0112 0xb9c04789ff0231 0xa8a175cdaf03f6 0x5b417582271722) (w 0x5fc4898b4500a2 0x8ac2a4808882db 0xb9c20642eb80a2 0x18940b688db05d6)))) (q (q (q (w 0xba40358daf006e 0x4409891300a2 0xa9407b826c80d7 0x36bc02b81f70eea) (w 0x5b646d891319d2 0x89a136c5351ce1 0x15c115826d095e 0x244c65882c11b5e)) (q (w 0x3040e0804485d3 0x269c3268d551b16 0x1dd443f826d05d2 0x10941608a63014a) (w 0x236c0b6822b044e 0x32c4418815d090a 0x244c6748daf00ae 0x2bf20b6c17f112e))) (q (q (w 0x1fc41e9842b1a9a 0x30406680cb0b06 0x1a3c04888a70382 0x1d2c369824d0e92) (w 0xb062ea81b519ae 0x244c3238e251c91 0x37043ba42e999d2 0x3a5405286ee85d7)) (q (w 0x42c5a840a59b5e 0x276474a80a9014a 0x944160884d05d6 0x36bc02b828b0a72) (w 0x112422d891319d2 0xba443f832102da 0xfe4418817f112e 0x3a52052c15d090a)))))) (q (q (q (q (q (w 0x33a448981f70806 0x29605288ff05d2 0x136c56e849f0665 0x9462248d9b0c96) (w 0x946128855b1221 0xcdc3f8836f0196 0x1dd417580f7008a 0x36bc02b815d014a)) (q (w 0xc840b6891319d2 0x5fc44b82e910fe 0x9b43ba40a59062 0xba405281ff084a) (w 0x244c0358ce91962 0x842035c0011026 0x1972052c36f1306 0x69c05284e91a56))) (q (q (w 0x366c32580e6814b 0x5b4052891082db 0xc8414588bb0b16 0x23fc2ea889710fe) (w 0x1c9c37740a59062 0x144a0b6c36f1306 0x32146ad816d09d6 0x1c3433280a50b4e)) (q (w 0x36bc1bf8a030bd2 0x244c0fb815d090a 0x1fc20b6c19b02fe 0x275c06081390292) (w 0x366c32585bf0a42 0x26c0b6891106e2 0x2942d3822d190a 0x5742428a030bd2)))) (q (q (q (w 0x15c19081a70516 0x21fc02282ab1b5e 0x20c41bf88ff0baa 0x1c341bc819b03ee) (w 0x2960bf88971226 0x127c2ea8d510d39 0x269c22482c08273 0xc8414581391176)) (q (w 0x5b60c281208273 0x2940e080c10272 0x21fc0ae89d901de 0x1144898daf00ae) (w 0xdfc47f817f112e 0xb2c48940a59062 0x8dc21584de8337 0x193c124824d08d2))) (q (q (w 0x1d241b886d30d1e 0xf3409a81490e96 0x236c1088449155e 0x127c37784bb1176) (w 0xac017819b0242 0x23fc2ea80a50eea 0x12144538de906fe 0x1ac0d3828b02ba)) (q (w 0x4418887f0642 0x225c4898daf00ae 0x432052c81302fe 0x2429c81e1148e) (w 0x942004c01101ee 0x12ec08c88db0182 0x74c1b781850666 0xcdc3f8800911fe))))) (q (q (q (q (w 0x15c052801101ee 0x1ac489815d1b5e 0x5fc44b887f0642 0x2600088311026) (w 0x1d14052c4351c75 0x88c28d85e90f42 0x4e460a88db1406 0xb9c17284bb0b16)) (q (w 0x48445d83f701de 0x12140c286ef0232 0x114311828b02ba 0x1440bf88970566) (w 0x1754674802f0056 0xae15f837f11fe 0x236c24f84ed01ad 0x30c06380af0fe2))) (q (q (w 0x22ec0a183f10076 0x9241198235039a 0x1d043a581e30da6 0xac01b8cd70382) (w 0x5400d88ff0baa 0xaf4674804506fe 0x2431282b3057e 0xb74453887f0642)) (q (w 0x225c145891302ba 0x4418881302fe 0x22ea004c06b034e 0xfe42ea814309e6) (w 0x85c10c803311fe 0xba41bf81e503fe 0x2415d86471c92 0x574242806b034e)))) (q (q (q (w 0x441888131226 0x2d2458b40019216 0x331a004c38f170e 0x504313402b8066) (w 0xef2017c4530566 0x4541de40338312 0x16b411740338066 0x1ae25d81e6806f)) (q (w 0x1f2057c19f1061 0x86c3eb407d834e 0x2ef406a80dd0182 0x207c057867303de) (w 0x371c5218a8a8187 0x2afc417839b0ba2 0x207c05788330ce6 0x3542c781ba81ab))) (q (q (w 0x27444a480c3079a 0x129c159879f0ef2 0x20cc057815d0c56 0x7bc3e340c3906a) (w 0x37cc71485750b0a 0x20d46d780570186 0x19cc0ae862b0566 0x30e40f80af1066)) (q (w 0x46206ac9bb1c8d 0x378416880f70e02 0x224120824281af 0x1cf40fb81dd04da) (w 0x3546b680d71b82 0x36bc3278cf700ae 0x83c41a80c31962 0x208415980af0c6a))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc18380ae8187 0x206440f80c301af 0x43618387f68187 0x378402e84c31af1) (w 0x31fa08aca6d0fee 0xc1c08a41398986 0x397208ac81f015e 0xacc17780f719ee)) (q (w 0x43640f80af021a 0x2d7c1cd813906e9 0x20d41d9810d0742 0x10fc1394115822a) (w 0x4341d08b450e02 0x472086c115106a 0x43406141158986 0x138423e40c39032))) (q (q (w 0x12dc09ccc65021b 0x50e29983f28283 0x37820a4c5a7080d 0x9ec16b820f005e) (w 0xbe15980e501ae 0x35c60181ff0c3d 0xacc313802f0566 0x207c40c80c3104a)) (q (w 0x249c07282d6805f 0xba06bc4530566 0xbe061882508a2 0x19aa061c70d12d5) (w 0x9a4079417f89e2 0x207a079c55d0ac2 0xbe057802f0606 0xbc0cdc4f114d1)))) (q (q (q (w 0x7fc2d38008805f 0xbe01788348013 0xeda0e6c50f015d 0x228c09041e19a36) (w 0x130c043805902a6 0x2d7c54b41e78892 0x85e0f78a748423 0x1f5c3bc83310435)) (q (w 0x2a1c69c8b1f103a 0x206440f81ef042e 0xbc40d82f905fa 0x20ac05786710b8a) (w 0x1fda10cc82f0ba2 0x206c10c822385fe 0x206a10cc0af005e 0x8b6057802f0446))) (q (q (w 0x206c128c2fd103d 0x1e3215fc0af005e 0x69c0f78589062a 0x19c4017881b0c5a) (w 0x34e43eb41ef815e 0x8b441781ef057e 0x15ac35741ef8432 0x209c1e483fb0832)) (q (w 0x20ac02e84c303e2 0x16244108de308e2 0x3458f8a530aea 0x196c3bc878f0c76) (w 0x18b40f784db0436 0x8b410c802f1036 0x7be057882f0ce2 0x7bc10cc2f91031))))) (q (q (q (q (w 0x7be057802f1036 0x328440e80970459 0xafc1a187d70c9e 0x1f5a04bc81903de) (w 0x207450f8331181e 0x56e18e815b0c3a 0x3d65a4822101e9 0x20d2110c2770ef1)) (q (w 0xafc0f7809702b6 0x26dc64e4097845a 0x340a0adc5750b2a 0x122c410815b0a1e) (w 0xae439e84db0c96 0xc745d0881d0c46 0x2fbc54382d70636 0xbc40d862d03a6))) (q (q (w 0xb1404b80c1015e 0x33243eb415b8752 0x5bc23384db1cf2 0x18ec3bc89d11292) (w 0x73441785d10b12 0x206c316815b1056 0x25c06080af005e 0x2bc017881b04a2)) (q (w 0x2bc017881b0446 0x2bc017881b0432 0x56e05784a7012f 0x8620e6c4e10a21) (w 0xbc40d80af01ca 0xfec4c241ef8e12 0x8b62998e208447 0x2ba01bc05d006d)))) (q (q (q (w 0x946017881b05fa 0x11fa15fc0e50905 0x1702160c3df01d6 0x412165c0e500b2) (w 0x7ba172c453089e 0x130c25e41ef89c2 0x110412889dc85cf 0xef42c3866c85d3)) (q (w 0x13bc03f8a1f0226 0x128c4138187106a 0x56c04b8821093e 0x207c05782e91066) (w 0x25e0f7882504a2 0x13bc6b4807f143d 0x25c10c415b895a 0xbe017881b015e))) (q (q (w 0x50a04bc1fd1611 0x1c40140af838a 0x2e74230414390b2 0x173c49c858f079a) (w 0x1a6436141ef8bbe 0x45a10cc0f3144e 0x1134040848d02ae 0xf4079803b0d86)) (q (w 0x18a41f8855d04d2 0x18e2c780628077 0x6ea08bc5dd04c9 0x14943bb8941007a) (w 0xeb43bc8e2884a3 0x18a42c7854113a2 0x55c28e42e98a4a 0x1b0c1e283c30102)))))) (q (q (q (q (q (w 0xf425280f30076 0xfc4314855d04d2 0x14940d481af05fa 0x3ca01dcad50b1e) (w 0x130417e85f10d8a 0x1c144e887811b76 0x9a401d8a5f0dfe 0x18a42c78ad50aba)) (q (w 0x6bc1f884a50a4a 0x1c64513403b8352 0x297c26085df087a 0x1c143bb853d080a) (w 0x1d3c3a9894113a2 0xfc425285250b1e 0x1adc17e8218807b 0x6a401e803b0e56))) (q (q (w 0x1494314858f035e 0x33c201dc3f1094a 0x7b41d582490de6 0x18ec260818f0d2a) (w 0x8645138ad50aba 0x250436987050ef2 0x1d244e882fd060e 0xba42a087410e96)) (q (w 0x1494314858f0076 0x17c201dc3f1094a 0x1d64123824d0b7a 0x130436082690756) (w 0x3cc56a855d0c76 0xbf44a086d30ef2 0x1d2c4e88049002e 0x18c1748af70e82)))) (q (q (q (w 0x163c01d8003036e 0xfc425285250c52 0xbe433d87d88007 0xefc1ca8b48802f) (w 0x5c3ed403b8772 0x1f6a01ec20f000e 0x18e17c8049800e 0x20603180d90fb1)) (q (w 0x1fa402e81770225 0x1f9c2d484a30fc6 0xab43c6849f0102 0x2e8400387db0c5a) (w 0x1e2437180630fb2 0x19c43f6831d159e 0x20601e87f30c96 0x24a2079cb49077d))) (q (q (w 0x61c37080f3010a 0x37cc1e6822081e7 0x30407987e3094e 0x3ce31686710b12) (w 0x1bbc01785a90fc5 0x18b40c380f31a62 0xadc6f282da81e7 0x1f9c566897901ca)) (q (w 0x126024820f01e6 0x20402480630fb1 0xf63f6803d0fe6 0xee0af81970075) (w 0x1fc2024c363005d 0x10b201ec03d033e 0x1fc265408196be 0x1064053829881e7))))) (q (q (q (q (w 0xbb2053c41b138e 0x1a7c2854113968a 0x57e389865c82af 0x1b2c329418f8882) (w 0x128422483cd08d2 0x7b61a4802e832f 0x78c4a08bd31bdd 0x20ea10cc62f07e2)) (q (w 0xca110c19f1232 0x176430141918322 0x19c473f897b0ce2 0x25ec32d42478b2e) (w 0xba134c5d91d56 0x14d40094299839e 0x3ce27880f285d3 0xba175cd3505b5))) (q (q (w 0xba458c43098da2 0x9142f343118eea 0x61c227812e862b 0x1ad40b5431f8962) (w 0x73c589416b8992 0x11441b41cf8b5a 0x67c42682fd14de 0x12b4277807e8643)) (q (w 0xcde1a28e8e864f 0xcfe169896705a9 0x1a321a4c70b005d 0xba0edc1db0b3e) (w 0x1b7c01741d983b2 0x28c43a18df286c7 0x17544d8436f8b12 0xda61b4802e86e3)))) (q (q (q (w 0xdfe072896d15e9 0xca1c6c0271085 0xe3e04683950862 0x2d608f80b50241) (w 0x328a1d5c3731219 0x1a2c5a980f90392 0x394227847f030e 0x21540ae87fe81f3)) (q (w 0x96e12d802e875b 0x89c114805d0111 0x17342ed844a8453 0x192c15589bf0476) (w 0x1c6c0d581b90036 0x242a0d5ca530f1e 0x14ec4df41b9833e 0x110c00f41ab8356))) (q (q (w 0x1e3c0d582248787 0x11c43928a5312ca 0x32c20d5c64b09b6 0x273465e42258566) (w 0x22540038b5a878b 0x67c48583cf8606 0xf9628f802e87bf 0xfa60cf82fd1215)) (q (w 0x243c5fa8dd91779 0xc0c42583e910ce 0x315a1f4c19f1216 0x34e45f78dd901ea) (w 0x22540bd8df506ba 0x110c28940f587d2 0x67c17c890a82f7 0x2254003886707e7))))))) (q (q (q (q (q (q (w 0x3d607a884b07d2 0x3d406e83df1095 0xf7e07e86e081eb 0x362c1f4c2fd10cd) (w 0x2254181884b0976 0xe9a1ffc19f1216 0x340c6d784450aea 0x159415983b30946)) (q (w 0x72c17e886702ba 0x241c1ba84db0c96 0x1fbc43e8323121a 0x242c181884b01ea) (w 0x300a1d3c895033e 0xfa444a44038c46 0x9ca1f4c19f1216 0x37640098e950152))) (q (q (w 0x1c041598daf19ee 0x1c0402b8909044a 0xfa415982251b5e 0xffc46c890f074e) (w 0x242c44a83031096 0x34b41e24273833e 0x242c181884b074f 0x9ce44a8273033e)) (q (w 0xbc42586a11219 0x1fbc19683290662 0xeac3e9432981ea 0x1c13943ab921a) (w 0xeac3f743c590ce 0xeae0cf890b01ea 0x17cc0d481b707b1 0x8ec52987450d0a)))) (q (q (q (w 0x19643c4878f1282 0x6a626d85250bba 0x5d4336827d0065 0x148c356417589de) (w 0x2b7c34785c50aa6 0x239c25184491bc6 0x16b46408a1f02ea 0x1fbc26d819f1216)) (q (w 0x87452543e981ea 0x11ec67b84770f0e 0x239c2248adf0b8a 0x3d43f784db02ea) (w 0x129c0e982d70182 0x341a0bac19f1216 0x158c295825519ba 0xfc473380f10e36))) (q (q (w 0x5dc25888e71bc6 0xfc372874f05c2 0x1084048820d043e 0x5d41bc8a1f0726) (w 0x3041f488b9094e 0x6a447e81d305ae 0xb7445287c503ca 0xab40cf890b0c5a)) (q (w 0x21f43258331078a 0x236407a87ef09b6 0x9cc01d835b005e 0x5d60e98dde81e3) (w 0x23f449885251d0d 0x242c316844902ea 0x3d43f784db033e 0x139c0ba88fc8353))))) (q (q (q (q (w 0x239c19388b9094e 0x242c50f83b10352 0x236407a87ef033e 0x5d601d835b005e) (w 0x5d40d4c24f08ed 0x9cc1e282ad01e2 0x243443e864b0662 0x212a078c0f50fde)) (q (w 0x242c078817585f2 0x6a2078c3c5033e 0x41203fc07f143e 0x130c05a807f09fa) (w 0x56c0c3805d0dc2 0x242c07885851172 0xf1416e8273033e 0xec1af817481e3))) (q (q (w 0x9cc0cf890b078a 0x83429740f181e2 0x11da0adca1f0726 0x1e1c0ad8191052a) (w 0x212c15c82b71bb2 0xb7413980f107e6 0xd7c1d340f1878a 0x3c6078890e82b7)) (q (w 0x8c014834d1371 0xadc69881cb0f0e 0xca401789b70572 0x3d43f7831d065a) (w 0x8e13983a910fa 0x1fbc47e8d8d09cd 0x242c45c84a701ea 0x334c64e4029833e)))) (q (q (q (w 0x1a0c1fd8bef12b2 0xbc01481d314ea 0x23641078d310dde 0x3d60ad890d030e) (w 0x129c1ad803b0755 0x363401488b9005e 0x1e1c0fc86a31546 0x3d406880e11bb2)) (q (w 0x21f40ad890d0c96 0x242c1e2862d11b2 0x8c13980f1033e 0xa625885108047) (w 0x242c1e2802302e9 0x74c5a94023833e 0x3d6632812e81e3 0xfcc42580e50045))) (q (q (w 0x4bc25d80f0825f 0x3c61f9884b0046 0xae43c380510be9 0x8c1f9884b0636) (w 0x504425412f84e6 0x22e20a0c02307e6 0x4bc16b81410956 0x212c01180f118ca)) (q (w 0xfcc42580e507e6 0xba011c3c50046 0x1c401740f1942e 0xe6c386878680e3) (w 0x219c48780230c8e 0x33dc1a3889505fa 0x242c01182b5074e 0xf3c4254023833e)))))) (q (q (q (q (q (w 0x8e0cf890b0046 0x10040ac829d070d 0x12ec09c412f868e 0x1c746f9414181ca) (w 0x566253858f079a 0x20420adc39b157d 0xba0bac02305fe 0x154444a41918dba)) (q (w 0x5d60ba88668353 0x6a401183071021 0x2744636816e8353 0x1ca42618152843b) (w 0x2f1c54e88b90792 0xe5c59581af1a0a 0x18ac011881111fa 0x7c3948b2e843f))) (q (q (w 0x2ef4060810b007e 0x87c2f68df10f0e 0x1fbc43e84db0c96 0x18ac22482a10152) (w 0x3bc18e835d068e 0x25dc473847704de 0xe445c08b7b171e 0xe3c01782b319de)) (q (w 0x5d401181871442 0x225201fc90d121e 0x8c408803f060e 0x22540598114807f) (w 0xacc71386bb1526 0x128c47381750046 0xfc24f84a71172 0x78201fc8d90352)))) (q (q (q (w 0xe146708a1d068e 0x6e601f81b882eb 0xba10fc35b005d 0xd84017424f86ce) (w 0xa5614d802e84e7 0xba0e5c1cb005d 0x71c01741d783ae 0xa6e1a7802e838f)) (q (w 0xdda14ec357005d 0x9141ba42b9848a 0x97e12f802e8637 0x902131c263005d) (w 0x91411f4241848a 0xa8e12282a2847f 0x77a150c2450541 0xa5c01741df848a))) (q (q (w 0xc9e1b6802e852f 0xba11ec23d005d 0x94c017425784ae 0x96612c802e84a7) (w 0xba03ac24500e9 0xa4c01742918522 0x8e611c802e8527 0xba194c9b9005d)) (q (w 0x2804017434d94a2 0xd5e1228ac0869f 0xba05fc0bf005d 0x2b4c017435b8f6e) (w 0xd9e568802e86c3 0xba1b6ca21005d 0x91414f43759616 0xdde624802e853f))))) (q (q (q (q (w 0xba1c3ca4d005d 0x37e401743a79a62 0xec6643802e8757 0xba1e2cd21005d) (w 0x380c017437d86fa 0xfa628b802e879f 0xba1f9c2451315 0x91452143ff9416)) (q (w 0x1be037802e8803 0xba202cdb7005d 0x91429b44079d0a 0x68e12281a28813) (w 0xba206ca07005d 0x111401744118d8e 0x10764a2802e8833 0xba210c5bb005d))) (q (q (w 0x5e401744278bf6 0x986130802e82f3 0x9b2111c2450445 0x664017426d848a) (w 0xc46188802e8333 0xe3a017c1cf005d 0x10246e041cf848a 0xe3e1928cb4848b)) (q (w 0x87c130c26106d9 0x75e0eb86f68857 0x26e078809b04c5 0x3c61ff81d705b1) (w 0xb4a0ebc7950902 0x21ba131c2b50536 0x204216cc29b043e 0x32c0d543ff8046)))) (q (q (q (w 0x10c61958a9a8357 0x2a72007c5dd001d 0x10de0d785dd068a 0xda41a48aeb05a9) (w 0x10f62c5880285ab 0x174456787471aad 0x112e19d8e8e888b 0x11361d487990ab5)) (q (w 0x1fc418280630fa9 0x11343ec8063833e 0x67c53587f0889b 0x1fa229c44d0fe6) (w 0xdc2618b4909fa 0xf42d481d30fc6 0x1fc4314812f0fba 0x1f6422687f3033e))) (q (q (w 0x1f5203fc7ef00c6 0x61c1b6807f05fe 0x67c3f880630fb2 0x33bc25187e880ff) (w 0x3ad43c789730c76 0x5d40f087dd043e 0xacc1c88b8116f6 0x1fcc314807f0fb6)) (q (w 0x114c03187d9089a 0x67c3f887ef0afe 0xc1c3ea407f8fea 0x389c08a8a9282eb) (w 0x456159815d0166 0x1ddc0f181e7011d 0x29f21b6c7791272 0x2f9c33582f309ee)))))))) (q (q (q (q (q (w 0x78c0f3836d168a 0x48c3bc89390eee 0xc0c3ef41238946 0x67c3f8807f05e7) (w 0x13dc0f187e0889b 0x130400f87770246 0x1fbc05480ef0216 0x70c74a89d9177a)) (q (w 0x1c0402b89090026 0x5741128daf0946 0x1fc4314845b19ee 0x1fc3ef82b3033e) (w 0x11343ec81750fb6 0x1f7c3fa819f0fe2 0x67c3f882fd00fe 0x25b203fc07f0fbe))) (q (q (w 0x10cc398867d0176 0xbcc3f840bb87f6 0x5d60318123833e 0x70c74a83570349) (w 0x109467b8c030ece 0x1f543ed81ff0566 0x7543fa830705fa 0x156c0ba87d90f32)) (q (w 0x193c03f819f0fe2 0x1fc0ad87f483ab 0x330a112c1d50576 0xc143ef87d9070a) (w 0x1fc411287d5060e 0x1f7a0eac1d5033e 0x1f6c17e82ff002e 0x5e0cf87f103aa)))) (q (q (q (w 0xd6a0d1c38b0345 0x177461c41d5830e 0x8964a489d1179a 0xbce07080510241) (w 0xd5e0a484570025 0x24e45578d331a19 0x68a219c58913a2 0x1f740ba87d9068e)) (q (w 0x1fbc33889491d6a 0x5c3f9819f0fe2 0xbe14b802e8347 0x1de4251862b0c75) (w 0x1f540d187e90b2e 0x19c420b842b19de 0x1fcc0cf87f10fde 0x5d43ec82b3002e))) (q (q (w 0x18ac3c687ec8347 0x7fc0ae86a30946 0x1f7c1c783070faa 0x116c0cf87f10346) (w 0x5d43ec87ef00fe 0x1fd400b87f30c96 0x1e9420f8a80802f 0xf41fd81d30b42)) (q (w 0xbf417f87df0faa 0x1fc43fa80170fb6 0x1f643f7807f033e 0x8fc1ad401782ea) (w 0x81c10283130306 0xad41c28ce10f76 0x4bc3ea403d868e 0x1fc01e87db05fe))))) (q (q (q (q (w 0x5d43ec819f0fe2 0x1f6a097c0170fba 0xbf43fa87d502b6 0xad409787df060e) (w 0x5d43ec80170fba 0x5e0cf87f100fe 0x1e7203fc3150d4d 0x108a097c2bd08a2)) (q (w 0x1f9c0cf87f1060e 0x1fc417e87db002e 0x48c3ec87df033e 0x56e15b898c8247) (w 0x362a08bc673022d 0xcec1e84175897e 0x68e04382ca8307 0x5c3f38ba1084d))) (q (q (w 0x8fe09180630fb2 0xef413780a10541 0x61c1c88b810bea 0x83c17f87db01ca) (w 0x5c3f3819f0fe2 0x1fd411f80630fb2 0x3643ea423f8246 0x1f6400b87e7047e)) (q (w 0x131a00bc12300c6 0x27dc1bf40638b22 0x3661ee84bf01ca 0xe1467082750625) (w 0xcc449641238576 0x9d62c483fe847f 0x182410980950875 0x1c5448781e50502)))) (q (q (q (w 0x150c1c28ce1076a 0xc741e688830302 0x151413284d7002e 0x2ebc11283371d1e) (w 0x1b3445581af0bba 0x1de44a489d10f06 0x220a04ac77f0e06 0x64400b823f03aa)) (q (w 0x2543bc89490ba2 0x243c48a86390b22 0x272c6e58730812b 0x5c5d68883068e) (w 0x252404a89031a5e 0xdcc48a86390ef2 0x740274095922a 0xbfc40b404f81a6))) (q (w 0x64643680d3003a 0x10820c0c181002d 0x8fe44d81d5843e 0x46a132ce37002d) (w 0xad626182e71646 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351723749416),(1,299612623073551259420485754925),(2,1338767792904755849467804898082820),(3,12953510057),(4,7416460417374965014630),(6,113643639274794003492151369),(7,309515538445300130192728293405),(9,10872832132),(11,1277980),(13,974901),(14,17047134377),(15,122060287901856),(17,1384560),(19,14228562004),(20,122060556394656),(21,887305894957990021),(23,1031434828539830316),(25,106115624206510),(27,1031434827398979748),(28,824257699197689921),(29,140200686092457),(30,869297544702107750),(31,116560380239984),(32,16711983206),(33,5030604626555738097830918796378215),(34,824257699197231156),(36,139101174472748),(37,1031424931324297318),(39,17047134273),(42,950363987262120080),(47,900812295524974729),(48,1031443076219551877),(49,2596457950851595089189845837652009),(53,117110941597844),(54,100616186814596),(55,66497598520821549441884204),(56,12953542700),(58,85771370397741),(60,116556353404993),(61,56494238589367620699950238495420882950),(62,100617461145637),(63,9298203974168252039213),(64,65289410742128096711000209),(65,13423403111),(68,1117020815994978407),(69,1117020815994716263),(71,11678236816),(73,484597983728557160397603940590513384341585),(74,628949709404876371984380502057),(75,8560194570495102099558),(77,4787114188440526077075617695801388),(82,126944922307526112217727024),(83,574473094970082794893888069768),(87,1031441426146468003),(89,824258248886706241),(90,118757994422408),(91,122060555853971),(92,16980074677),(93,76473007568709148732727398),(94,999920077649633427),(95,3570100269745503774971533376004140),(97,7859168759946931413141),(105,2080888),(106,846776247693705256),(107,959382731389051049),(108,125908377215157),(115,2596457951153642117196160751337520),(118,1044943977483362406),(120,64383085267254356678443052),(121,140202229702849),(122,564565947767606390172322889876),(124,8449581681490282422453),(129,1031434278112927846),(130,963870386419851410),(134,118761551708308),(135,139654890193025),(136,972878136973901972),(137,1148518522240155792),(138,7933005275837670015041),(139,114852565094399283596582957),(142,7969898768383270510750),(145,7121289991998452072551),(151,117110270615654),(156,972894629648474260),(159,3166831053069703132748883200831401373210902534),(160,14295670953),(161,900826033178460200),(163,9408686257138436554909),(164,968384432145981542),(167,37726371519691933470824745679074433960165406457860),(169,56828878317990681905511883041411883093),(170,2535568626940742411780187117355028),(171,147891428098114),(172,2596457950851595089192046538858556),(173,125908175724707),(174,12282306646),(175,139103523536941),(177,824258248953741414),(180,96718788228421267281387537),(181,2361390425161636904966),(182,118757189099656),(183,4237626179888099331469253842434369770838786136),(184,10805829789),(185,118209782390932),(186,959377233830912169),(187,421986028052827891151355782421874213314610),(188,1148520719853969452),(189,999920076978389136),(190,1319069),(191,2089150),(192,12953329692),(193,114852675792878126175363117),(194,1319057),(195,1581217),(196,12953329809),(199,16980410413),(200,17047142581),(201,1022569000003632902621381337123),(203,316950433158339382339982499913),(204,1044931881915686956),(205,17114341559),(206,7010609527556194869412),(207,249),(209,7969952817077028298897),(212,139100368609392),(213,20771236175412418429783007280524140550),(214,100616992120976),(217,7221379649562506696173298448048133),(220,14228562032),(221,62642262883220053145554774862628200454),(222,16980287636),(223,140202162667718),(224,34155954888288459867660308),(227,99516876611628),(229,99517145063468),(230,122060287942816),(231,1148524019127148589),(234,139650930221100),(235,66498779274588898083373100),(236,125906229436460),(237,8449626709787826757734),(238,8560113508450185797768),(239,8412471993069535789101),(240,869299194304979095),(241,3383639),(243,56831393336770653789913563684137525333),(244,905324141758152806),(246,106115557187628),(247,567611094808594342403995099243303550558214),(248,1031434827734524070),(249,68311061118291729234288742),(252,92919941062758),(254,96218610196582),(255,100616656707686),(257,96218475946086),(258,100616522457190),(259,100617059360870),(260,70126036357782601903415398),(261,783718705347706983),(262,819750800901554279),(264,7933005275837200859294),(266,7379521881132483010632),(267,71335072781293328414834732),(268,1022615545308111231651678953545),(269,1032480683002317199327327658004),(270,4650222633167734614059234439866940720023273557),(271,106115557138476),(272,105565196312628),(273,9298190445227428069421),(274,1032480683002389265719606222889),(276,74961813324131074678489191),(278,125908175773859),(284,96218744381484),(285,15237560108916392214578),(286,102815814148140),(287,139650123956268),(288,102266259726381),(289,8449410519962276364451),(290,1026920232118280237),(291,2535600816102178967186979303006237),(295,103915996815404),(296,7646760605861822893744479353348169),(297,130304812867628),(298,3383611),(299,130304812916780),(300,130304812621868),(301,6936768498718703976492),(302,21270183535853054370840062318959091741),(303,8707655929794820931628),(304,1148524020469506092),(305,102816485244972),(306,16980025372),(308,2596457948433226900589728927948841),(309,7969898772229010817093),(310,460567498233348938620709158957),(313,106115556941868),(314,66527500738600),(315,8458074326306743374269866041704468),(316,11584834534455803985946),(317,125906363785364),(322,742796666782169733297973993489),(324,102762421305909871135793181),(327,1338767792904866543444695304945668),(328,97318524493868),(329,106114751782956),(330,106114751537196),(331,106114751733804),(332,125905424130092),(333,103916399665196),(334,139100906020908),(335,105564995911725),(336,797232802831663149),(337,864788446912315437),(338,1116981778029936724),(346,905329640591327380),(348,9298010295745849294893),(351,990910679573102773),(352,7969952822025367494789),(353,15168135315),(358,140202229817527),(362,9334917291943236468780),(364,851279839670779948),(369,140202162569399),(370,959382731321753751),(372,124804368728166),(373,74961850271669013487698040),(377,972877036657049733),(388,8707894637618642337836),(391,2150123604822501389363800002658310),(392,41209861120685105380686336277670051884),(394,16913375277),(395,2596457948433116197610038185394196),(397,9298023808194401501229),(399,8412683688642851905717),(400,12080128052),(403,139100905775148),(404,7121258456904314716204),(405,2040025),(409,118758598426769),(410,1135006066506440733),(411,1032480683002389265716452073501),(415,7859177769894965297216),(420,139100368953388),(422,7121204412059317501996),(423,1139510223473770540),(426,990910678767501457),(427,968384432145727590),(428,7969961809431265280148),(432,106114751643692),(433,16980025388),(435,1031430429688086572),(436,139100905971756),(437,139650930221180),(438,7646966125066649295672197555871829),(439,2596448046424401973994289273085988),(440,911162558709700141009657503785),(441,139646634795129),(442,869298094457749548),(443,761199606222594092),(446,1139536611148349484),(451,855787295844098092),(452,14020102025499026227260),(454,14227767348),(459,125352446599209),(460,140202565157025),(462,122060287844497),(467,869294245227429932),(469,9335169493522369675308),(470,864738411750539304),(472,99516809453612),(473,140200014946463),(480,4605269960899894172987930842523376364684361732),(481,999917877955133584),(482,125906632220716),(483,3726688201035088969732),(485,32040260790891270690193414),(487,9150400302811999830060),(491,905316444841205862),(492,59485062437015105915108400262820184068),(493,2040040),(495,968384432145957023),(498,3914923525599806564439251615129644),(500,1139511323185741864),(501,9150634524631467434087),(505,8412580081103282741285),(506,118210990497894),(507,14362935495),(508,14362927207),(509,15369789542),(511,917544),(512,1135012671696379949),(513,1022416632558010470),(514,6752269528935523483692),(515,125906229370924),(516,1026913085091373101),(518,103366241050668),(520,869299193835233324),(521,70126110225840185393356998),(524,97318121750572),(526,103366240804908),(530,12282282131),(532,7221280614359363798183568682098724),(533,140200686034988),(534,7969898772232433442952),(535,6896516976984538906274170418143252),(536,75259432755201247118172196),(537,8458230324885875828363312023380041),(539,1032479775533247787902085439517),(541,1513254010118275088),(542,7379454296350673117224),(543,14027399313),(544,2072797),(546,2596457951153642076658263593918500),(547,120960239345824),(549,1032480683002389265717794283561),(554,74960411403111615664423014),(555,118210990071910),(561,106115691372705),(569,1148535015250239645),(573,125906229469331),(580,7896017178007041646644),(581,1031448572972048517),(588,8560320680630114459781),(589,999917878962077855),(590,125352446599271),(596,14564384981),(598,14564384969),(600,1777879),(603,14564368585),(605,1777877),(608,13872496541113814548545),(609,1777865),(610,1144053407868690496),(615,309519165776233362133256470587),(616,269901456376331069369736019972),(624,1810645),(625,14967087321),(626,1810589),(627,20771662145633012813227876524625338397),(630,14832803997),(631,17114587351),(632,2089183),(634,1826975),(636,1648378493627318318),(637,1827031),(640,14967087265),(641,14966988961),(642,14832836817),(643,120960776274080),(646,122060556402833),(648,122060556402848),(649,122060556337312),(650,120960574890117),(652,936854836707729548),(656,316950432973696283623354155034),(666,15235047526),(680,16980123829),(684,614089594669226564500239564920),(685,2072764),(687,108203214796077944535818278),(691,131407277252710),(692,128106528039079),(694,1071984269831225446),(695,1071984269830963302),(697,1071980969417031782),(705,3345258794391108064207753862736873961671491588),(713,16040583271),(717,109959283810345),(719,128108474212454),(720,128108473950310),(721,16711753830),(722,136904835407974),(723,128106594902118),(724,309521584181328966144806576173),(728,100067035111527),(729,1049464070926041191),(730,140203772993638),(737,106115154362527),(740,869294787264938012),(745,7221379652282700511306904238661652),(747,14610105065593773359110),(758,125906363785349),(762,117110941581448),(767,7220795340956347186655558067339268),(771,32039338422143145293692932),(776,9150400305012298367096),(783,100617462005907),(795,13134626781464303018020),(796,1693493106257633321),(798,1116992775226589249),(802,12544200349122673844244),(803,140200283398291),(815,12953567420),(817,14228062292),(828,13134969057235006455909),(831,14647012050793696116740),(834,59157542131308132142980326755477463046),(836,14056995511447354933336),(837,972894629648400534),(839,3514709),(840,3547421),(841,15237960931483593752626),(849,8449563648397122256998),(853,968384433957970022),(855,8781695138458540515430),(861,972895730502475959),(862,761200156045508710),(863,851279839670779932),(871,2535558722512516134796365530431500),(873,3547437),(877,12483649703),(880,110512261300374),(881,3383607),(883,2150123604822501335320604474130436),(884,1116998272918945845),(886,109412279795844),(887,110512261300372),(888,3547457),(892,7221379655909810011544118534676500),(896,1425569),(897,3481969),(899,131403519107230),(902,104465886945443),(904,140202162692294),(913,977381736400035997),(920,103366375415956),(921,125908175700070),(924,900808995714924616),(930,3449189),(936,756693807639068712),(939,1026909785281298532),(943,9297974257601974780028),(949,1116998272785121400),(952,864780198695960640),(953,6715430087282637553718),(954,1116981777828708472),(958,1134996176338190460),(966,309521886523486867637536489532),(974,115460667629670),(980,1071984266945257574),(983,1062975419631042662),(989,869295345343004774),(991,74960411403094023478378598),(1031,125355600715879),(1087,12483231802),(1115,316950432383413983513506349088),(1144,824258248886607975),(1154,1135043460841013357),(1155,138547123134529),(1156,824258248349737096),(1164,136351521972279),(1165,8449401512213265662054),(1167,1116998272919437432),(1179,864796144299327633),(1180,3416405),(1184,3383655),(1187,2040021),(1188,3416445),(1192,12953436321),(1195,114852675792889670577692701),(1197,8560320691077555454115),(1201,2596457951153826530584904748990514),(1202,3547445),(1203,959372284820365376),(1204,139103523274797),(1206,125906229436562),(1207,1071982616738316390),(1208,614087176596095800318042095718),(1209,3449209),(1211,1148524020133937299),(1220,1044931881915932808),(1224,104465886896230),(1227,119310501478486),(1228,92369781784616),(1229,13134590743870720811049),(1232,70126147101307335890870436),(1234,1121524407165583400),(1241,115461003173990),(1245,12617949331),(1246,16711753897),(1248,12544240881519320178708),(1249,12544330953511867547668),(1251,574473094970082794893887996036),(1252,120960776315028),(1253,125906699329699),(1256,3416421),(1260,100616656674966),(1269,8560320698775009566884),(1270,14056905430107817787460),(1271,71939646556238516089069670),(1278,15348267596607023546456),(1282,1116992774421282869),(1286,107598567364772951415431209),(1292,309521885859327508242703425577),(1295,140200686117008),(1310,1319071),(1315,1116992224263053432),(1316,94905178138069340432818202),(1317,1062977070777671843),(1321,3449173),(1322,3121493),(1324,1076487866035806344),(1329,128107467563177),(1330,7379557909382699409556),(1336,1148518522239975526),(1338,1062975417483559014),(1343,1139530015287206069),(1347,106115422920868),(1350,7708197101385844351988185782779940),(1353,118209782366374),(1357,65285794743380556426846244),(1358,1032479775680835256241600561188),(1364,2040023),(1369,13134568226422474448964),(1375,855784546461098086),(1378,500916914047733688568053822463071360368656),(1380,911162558709727164258098618413),(1382,117110606307506),(1383,114852675792889672457035836),(1388,2596457948433374528592112544874544),(1390,2596457951152867254853227287904276),(1397,864790645130305600),(1399,267426484283635823224025587732),(1400,309517654655852345188011106340),(1405,113643749955258444944179241),(1410,846814764460440773112898445382),(1414,113643749955255696165109847),(1415,864791192133959733),(1423,13872528070709923864664),(1428,100616253915238),(1433,864796144097034298),(1434,13134590746069945851940),(1435,7674638261117061832844),(1437,855784546461098128),(1439,8412679134458977919061),(1441,39549117110206455629949472906284777494),(1442,140200551833744),(1444,106114751733918),(1445,1860053724232704050),(1446,100066833408053),(1447,12544736280227109961748),(1452,122060287959187),(1455,110512596828297),(1456,117659958976631),(1458,18777596976114776542098490935151214596),(1460,819754096349077556),(1465,309521886523464344141237518396),(1469,1148524020133937302),(1472,1148524020133961894),(1475,106115691372688),(1476,999917878962077879),(1478,1062975419295498403),(1482,65289669010057028514988190),(1483,15168364722),(1487,99517815881782),(1491,21436195036172093023793642868339974214),(1494,14020102025496744124445),(1495,13134563722822712401961),(1497,14056833363716612964420),(1498,15168086163),(1501,1116992225403764856),(1502,100617461989524),(1503,1031427680908771372),(1507,20771662155537440301522509057554415676),(1509,959372835784401053),(1511,2596457951153642076651117640908836),(1517,100617462005910),(1521,2596457948433448315573356393431088),(1524,14056968488198980911154),(1525,1135009372893569078),(1529,990910679572963476),(1533,99517749035141),(1534,116561655931029),(1535,136352328237097),(1536,2190757759251544686370865824809028),(1542,869298093518225553),(1544,76169226533249654987735084),(1548,117112082866309),(1553,65289890285396626838315144),(1556,13134969048988400803941),(1562,1044943426788049029),(1568,31133566489239492302782484),(1570,1031449121452834983),(1580,118757927321736),(1581,972878135564689544),(1582,574463724540408509378176524391),(1586,959382731254734996),(1588,74960411421128766241308716),(1591,777463219196379063835288641562),(1592,8338788606713825362083),(1596,7464550724837109141155108247576621),(1607,864791745782644800),(1614,1044961019443880069),(1621,316950433490434824910536146980),(1628,68916741670855888258367620),(1640,13134824943146777763941),(1641,138554371449009),(1642,125358554259597),(1645,130871274849560556856459300),(1649,102762421305909871135760404),(1652,1116993324915392632),(1654,65289890285401574774816913),(1655,1148536115432972469),(1659,99517749076101),(1660,13171524772660922433586),(1661,529896674200315201552957677701),(1662,2596457951152682773895092763861012),(1666,20771662145633012960815346511126167597),(1668,2596457951153199170125421045161996),(1669,93091900251240875354857492),(1674,125357748199465),(1675,105565196853289),(1676,972895729294393492),(1678,66800973817955370804969525),(1681,1117018063188656233),(1682,1116985070927142952),(1683,136352328237224),(1690,9150616484391481917560),(1693,103366241058949),(1696,103366375415965),(1700,9150409318805602140188),(1703,139100503318685),(1705,3006801),(1708,761200156850913382),(1711,125357748953225),(1713,16980353052),(1715,9335169491869209362476),(1717,13134644787066249257001),(1724,972878136973877384),(1726,139654620258357),(1727,959372284619038784),(1732,900812292571865128),(1734,125357748330601),(1740,1031423831544315944),(1741,136348099911745),(1744,574473094970082794893888233608),(1747,9335169494617988431900),(1748,125357748953229),(1750,9150400302262378332280),(1752,13909421561056030588988),(1753,864794494696235072),(1760,12148048019),(1763,107599010140682713744089156),(1768,1144040212051435666),(1773,846779546430939180),(1776,815242252061605928),(1777,12544330956260780974100),(1779,6973684503757633945628),(1781,136351522816065),(1785,113643749955258445145481289),(1787,9150431836807632273528),(1789,68916741670855886177992841),(1795,1116998272919339128),(1796,136351657033793),(1797,1135007169977983041),(1798,963870383936290881),(1799,1117002670965063745),(1801,841825826218405933858657837069),(1811,118210252169397),(1812,113643749955258444944171081),(1814,824258248953725061),(1819,16980025501),(1823,933445479712025428483052675117),(1828,1148520721599053990),(1829,7084410014100092207265),(1835,777463219196383572383053946915),(1842,104465887043750),(1845,104465886912675),(1849,279804977465557526442846486548),(1850,1116998264999551017),(1855,114852675792884723244965917),(1856,16711680064),(1863,1032480683002389265717458739241),(1865,114852565098913881561800764),(1868,68916889244808477934780548),(1870,7708197101385844333972135791304749),(1871,968391030155419826),(1872,102763306898245296610058260),(1875,102764192359993925010366493),(1877,911162559152462532824600518697),(1882,14020102025498623172653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f2c46f8e370129 0x34c00e88170322 0x1de204ac04f1136 0x18e41a284db153a) (w 0x6bc06985910bba 0x5c1b5801d102e 0x13c44d823f012a 0x13c26241919206)) (q (w 0x3a3a0c8c19111be 0x18e41a2877906e6 0x25400b8191122a 0x240c2c8804f047e) (w 0x256069801d102e 0xd7c0c8c9bb1ba1 0x64404a423f812a 0x205c18380d2812b))) (q (q (w 0x64600e823f1136 0x243a027c04f1135 0x18e43bc89491d6a 0x7440b8191122a) (w 0xd1c441837301a6 0x245406981d5012a 0x214200ec04f0322 0x552027c01d060a)) (q (w 0x2561a184db0196 0x90a027c04f01a5 0x10620aac2010472 0x15c0d6419198b6) (w 0x75638081210236 0xdb211cc4ed002d 0x8fe261805d18b6 0x1c0cf8d7d1135)))) (q (q (q (w 0x205c436801d10a2 0xf84355404f809e 0x1242ad42bb86ae 0x214417c804e8597) (w 0x9cc00b401d803a 0x7600e80d2809f 0xefa069c0df002d 0x33b2024c2970092)) (q (w 0x5a06fc057016a 0x6d4007417d82fa 0x9ce33b83fe801f 0x201c251836d0c76) (w 0x48440480e50c56 0x21c05980590422 0x37ac1598a71030a 0x1d42173c6351c12))) (q (q (w 0x34408483139652 0xd6e6cc82d68687 0xfdc3a880ed0b72 0xd0c0888d1901ee) (w 0x38246f582b3009a 0x29c400e40ed8c6a 0x38246f582b301da 0xf9c5c640ed8c6a)) (q (w 0x272c121826d04a6 0x9fc72489711b32 0x8141fb8573003a 0xba43a880ff1322) (w 0x242408f80e501c2 0x38246f582b30242 0xd0e0c28a7084db 0xacc076826d003a))))) (q (q (q (q (w 0x3b631a8e091bd6 0x3b402983430241 0x37ac70482b301c2 0x72136c01d0c6a) (w 0x2034076827505ce 0x38241598d7906b6 0xe7213ac6351bd6 0xffc33b8b430cca)) (q (w 0x128c224801d14e2 0x202413a80e5100e 0x81407780ff05da 0x35e417487511652) (w 0x18d47048deb0566 0x15ca13ac26d01da 0x1d4413f87a90816 0x81c30f82ed05d2))) (q (q (w 0x3b4136827516be 0x38246f580b30566 0x2d1400e40ed8c6a 0x18d4704805904db) (w 0x201c5828cb884eb 0x1e6c3bb81bb03c6 0xb9e40183f1101a 0x13417384c107fd)) (q (w 0x200c252801d0226 0x42454988090c52 0x38246f582b305e2 0x3b440685790c6a) (w 0xbb4084835b04ea 0x38246f582b305e2 0x943a8404d8c6a 0x8043a84025832a)))) (q (q (q (w 0x37aa13ac05316be 0xb9e31a8e09177a 0x201c62080431019 0x68417380c101ca) (w 0x200c01281e50ea2 0x37ac059804d04ea 0x202407686351c12 0x13401282b317f6)) (q (w 0x9631a8e091bd6 0x9404182e30039 0x37ac059804d04ea 0x9607686351c12) (w 0x1d440ca81850225 0x23c401281210a2a 0x740768deb0566 0x13627086351c12))) (q (q (w 0x94026808b1b41 0x23c41ad8d1907f2 0x38246f582b301da 0x37ac7048bbd0c6a) (w 0x19cc40a404d8c6a 0x69c001863b069e 0x1e6c54d83cd0376 0xd6c40685790c52)) (q (w 0x200c25280ed11e2 0xacc68c8809009a 0x65631a8e091bd6 0x1c0424183a10731) (w 0xb5c6f080030792 0x1344018195100e 0xd6c404880d003a 0x941598d190242)))))) (q (q (q (q (q (w 0x37ac70480ed11e2 0x86438d404d8c6a 0x14942bc801d1382 0x23c1008112832b) (w 0x200c04589c68227 0x3040128539032a 0x201c70488f101c2 0x18d46f5804d01ca)) (q (w 0x806076848507f2 0x24e41ff87790981 0x12141fc84a3085e 0x20346cc85330086) (w 0x44c06080250402 0x1d440728807003a 0x3b4478804d01c2 0x38246f582b30166))) (q (q (w 0xb3440440258c6a 0x18d4704801d004a 0xc4a026c4b1004b 0x17b413d80d10216) (w 0x205426883e881db 0x31426c84db0bfe 0x270434284690192 0x11243cd8801079a)) (q (w 0x366429980428403 0x17b407688f10ea2 0x24e44e88201101a 0x200c6c4863b0ef2) (w 0x9424f8deb0986 0x3824404845b0c56 0x201a021c2730c6a 0x12c401280430976)))) (q (q (q (w 0x16a41ff4043804a 0x29c448480591006 0x201c00e88f10e46 0x94404862b0976) (w 0xd6c2038d4f102a 0x35046f382b301ba 0x37ac0218e09002e 0x3b601284b10c6a)) (q (w 0x2524538811700dd 0x5643bc81bb09aa 0x374159858f1c52 0xc9400e862b0ce6) (w 0x1bc261880280df 0x353c40a849f0f36 0x13440480ed101a 0x37ac15980250e46))) (q (q (w 0x18d47048043002e 0x1ff46f38146804b 0x3824159801d004a 0x18d46f58043002e) (w 0x201c239801c804b 0x38240218017004a 0x1a12012c6351bd6 0x67c409404383de)) (q (w 0xef4137856e809b 0x79c0a98a1f0b6a 0x15d41e483fb0986 0x11a45b9880d1006) (w 0x1124586800d0c76 0x1be338862b0946 0x18b400680f31005 0x202467784b10ff6))))) (q (q (q (q (w 0x78c529897300de 0x19c473f87890f1e 0x5c26d83ff039e 0x87c026831d102a) (w 0xd1c3fe864b06ba 0x266400e835f102a 0x1654073406f8ffe 0xa041ff86710bb2)) (q (w 0x19b413e85e90066 0xce27783911702 0x136026802500dd 0x1a22037c0250ffd) (w 0x3b63388eb50b2a 0x2024401862b07fe 0x201c24f84a9096e 0xd1c3fe821f009a))) (q (q (w 0x943ff835f102a 0x17742bc8ab281e7 0x36423f880d0792 0x3e418f411781ca) (w 0x3e640184a51012 0x51e02680d9100d 0x1e720a9c1cf05c9 0x54c1608751056e)) (q (w 0x51c12280f3003a 0x201c01287ff043e 0x1ffc072806b009a 0x1ae0268807004a) (w 0x1ac2928693022d 0x18b41568147101a 0x192c02688070ff6 0x1e3c3a2878901e6)))) (q (q (q (w 0x87c1a387fd1d6a 0xd7c40a83ff0ce2 0x2032035c0250ffe 0x39406c8bbd19a2) (w 0xacc0d187ba822f 0x134403806b022e 0x3ad43c7874501e6 0x19c410f83470ffa)) (q (w 0x1ffc1af881507fe 0x18b43fd406b804a 0x18ac00e88090066 0x200c2ca80f90c76) (w 0x3ad43c7897300d6 0x192c07983ff0ce2 0x87c1a388150ffa 0xc7401287ff06be))) (q (q (w 0x204a019c04d100e 0x1344038033128e 0x13607480168067 0x20da035c01b16d1) (w 0x5fc00e40e98442 0x3e6278801c81e7 0x226208bc66b0039 0x21320a3c83b1a3a)) (q (w 0x8cc1874153833e 0x14fa0bfc30b18de 0xf020e7c5270b9e 0x79e1e683d307aa) (w 0xd620f7c187077d 0x10a100c7010962 0x10e253893913a2 0x181a10cc1f90349))))))) (q (q (q (q (q (q (w 0x4f41258235046e 0xa2423480c9018a 0x1d24369868f1386 0xf3425385450e96) (w 0x176c32c413d8892 0x13ec014422189ae 0x8ce48c88968053 0x72125c3470771)) (q (w 0x20c24a42738e22 0x9ee103856e84eb 0x50e17c83050285 0x19c432584db04b9) (w 0xa5c36d825a84bb 0x139400b427d8652 0xb3607b87568583 0x23fa172c32f10fd))) (q (q (w 0x27aa173c90b0b1a 0x1dd2174c5330392 0x26ec69a430f8486 0xc3a189ca87068e) (w 0x2ca2187cbbb1a6a 0xc4c173432981fe 0xcf4198889710fe 0xd0e4e58df685cf)) (q (w 0x19411b8235029d 0x92431982ad0892 0x69c43488e9049a 0xb5c056897708ae) (w 0x1f244538a470eea 0xfec0ed8bbb06ce 0x36446d831310fe 0xc54525414f91fe)))) (q (q (q (w 0x1e243c986d3029e 0x176432584db0cb2 0xd9c43f88db050e 0x742ba831301b2) (w 0x76c5dd82e70c9e 0x242c2c688ff07f6 0x56c5298b4e81b3 0x30426d865b0f1e)) (q (w 0xb5c46d85c50792 0x7241748a4b0aaa 0xc6c3238bfe829f 0x291c3ba82d703b2) (w 0x742ba8343029e 0x2eec17381350c9e 0x163447f83fb03b6 0x242c06c88971b36))) (q (q (w 0x23fc0ec8bbc81b3 0x2ef447883ce829f 0x5b20adc001041e 0x54400b416d80b2) (w 0x5b6261816c82a3 0xf3426d8905178d 0x12ec68a88bb11b6 0x35240a7853902da)) (q (w 0x21fc3258001063a 0xb146b389110536 0xacc398801d14e2 0xf3c07b8111093e) (w 0xf20a7c15b177a 0xcc444b887f0246 0x4107831d067a 0xe6c00e403d802e))))) (q (q (q (q (w 0xed20adcc690247 0x2dec1c88361020e 0x41e10f82b30766 0x174c158812516c9) (w 0x1d1418582790366 0x1e243c7825514a6 0x16341468acf01ce 0x242c6cd89050462)) (q (w 0x8144c881a506f2 0x43e488a70a6a 0x192c26d818b0182 0x22ea092c5391222) (w 0x11244e0846f04d6 0x23a41fc81090216 0x3041598a9317b6 0x23a211ac0e511b6))) (q (q (w 0x22ec041864505c6 0xfe4135846e846f 0x130c02c821107b2 0x8d40f2823707fa) (w 0x250452987450366 0x3043e487890f1e 0x5c0c580e511b6 0x44c0c2808701ba)) (q (w 0x42be82b3148e 0x62c6cd8bac8317 0x2cc0898091024a 0x41078897003a) (w 0x5c07288db09b6 0x37452381c7007a 0x24440ad887f029e 0x24616282b31ace)))) (q (q (q (w 0x53c04881070039 0x33f418488ba8123 0x3fc18788e904a6 0x30459482051b36) (w 0x39446d80d101c2 0x192c06e803d002e 0x359c488815b10fe 0x53c52389cb058a)) (q (w 0x24447f8367112e 0xf2404040ff8566 0x2b742378237093e 0x2e5c47483f90892) (w 0x366c4ab878f14a6 0x39446d84db0182 0x192c06e803d002e 0x359c488815b10fe))) (q (q (w 0x71c0aa8533058a 0x225c059801d0226 0x83c04888ff06ce 0xacc0a78a470002) (w 0x5e400b403d81fe 0x21fc14d83868103 0x23a048c37906f6 0xc6409885e30136)) (q (w 0xf1411e83110406 0xadc00580110536 0x72005c1c70692 0x26e44b80118856) (w 0x86207fc81305f6 0xbec18588130462 0x366c4ab878904aa 0x39444b88db0122)))))) (q (q (q (q (q (w 0xcc416982d7043e 0x2c43f82ad0c96 0x14d448883b1002e 0x21a415b8349038e) (w 0x130c62c400b807a 0x1442d381990832 0x85c12b8c9c8123 0x2f3a083c8ff0b42)) (q (w 0x24445d8107051e 0xc2c17d81271026 0x2eb43c482551492 0x242c3e488a7058a) (w 0x546cd800b148e 0xf4434837b0c96 0x151459a83ca8123 0x14fa089c58b000a))) (q (q (w 0xc2c0898529031a 0x1e3c09382550e8a 0x2b3c2c585210f12 0xb1440981070ba2) (w 0x5448587c9114e 0x306445d82fb0c96 0x21fc1bd809111b6 0x5c3ba82a70c4a)) (q (w 0x370416d82d704c6 0x291c01e88690762 0x381a00acd9b0016 0x225c01e80150396) (w 0x1d140f38544802b 0x186429387890f1e 0x1f242228acf0c1a 0x24632580ad0b1a)))) (q (q (q (w 0x87c3278261021d 0x244038887e815b 0x69c56688db015a 0x2eec3ba88ff120a) (w 0x10745df82db1026 0x242c00a821f074e 0x56327800b148e 0x225c00e833d0101)) (q (w 0xc7416d83cf00e2 0x21fc192809a8103 0x2c52380150102 0xeac20e8bba8017) (w 0xf3c169401586d2 0x3fa040c41d1776 0x20406882db0396 0x225a040c03d10d2))) (q (q (w 0x12048cd9b015a 0x1e2409382551cae 0x32ac56785210042 0x1632585d1099e) (w 0x11bc2438b9711d1 0x22ea010c53308e2 0x2e5c2d688e919fa 0xb3c52385330aaa)) (q (w 0x204c0e5864b0182 0xab417d800511fe 0x21fc01e886906f6 0x5c10f88970536) (w 0x244040831d049e 0x242c00a89110016 0x26e16288a70f92 0x155c02882590069))))) (q (q (q (q (w 0x72c16b86231776 0xbec00288ff1026 0xf4434837b055a 0x87c44b829b10fe) (w 0x20418e824f002e 0x54488800b0122 0xb1445387c91216 0x39404d88da806b)) (q (w 0xf8c6d64035806a 0x4dc67e405181ca 0x6fc14088e9116e 0x22ec041854d04be) (w 0x2eec2458c5d005a 0x743118625056e 0xd402888db09b6 0x229c3e4800511fe))) (q (q (w 0xbec40981cb058a 0x93c00b800b1216 0x9541858231061a 0x87c44b837b0f12) (w 0xf443482ad0c96 0x20418e829b10fe 0xb600a89110122 0x3040f2802105c1)) (q (w 0x2fec1ad8775061e 0xf2423d8631005a 0xd402888db09b6 0x229c3e4800511fe) (w 0xbec40981cb058a 0x93c00b800b1216 0x8c43c78a530dc6 0xdec3c482550616)))) (q (q (q (w 0xab4325821f112e 0xa6c43f803d10d2 0x24440488081063a 0x14446d8bad002a) (w 0x72c00288ff006a 0xdec15682fb1026 0xa6c00b889710fe 0x20418e824f043e)) (q (w 0x54488800b0122 0x1f2445382c51216 0x3452002c03d10d2 0x432005c57d01b2) (w 0x5607284510976 0x8623e8bf301e1 0x29c1ab8d591869 0x1744cb86ab18b2))) (q (q (w 0x5241fa85a7148e 0x130c45a402d91d2 0x23f4316849f01da 0x238c6778862806b) (w 0x18ac3168849003a 0xec00e403d8036 0x363424e83d68077 0x2065f4865480a3)) (q (w 0x6c32582ab1695 0x1e603c86628123 0xc8204dc351002d 0x66c00e40ad8606) (w 0x39940f082ee81b3 0x19dc47e40f18566 0x41e0d4884a81ff 0xeb2086c4bb057d)))))))) (q (q (q (q (q (q (q (w 0x43e41d8d1705f2 0x18d45ff8e9f1a2d 0x49603c888a8227 0x9204ec09d0885) (w 0x67c0024025860e 0x4c60118d22824f 0x38b209bc2b3157d 0xa746ed40eb81d6)) (q (w 0x556261839c829f 0xda0adc4c30d75 0xfec0ed403783a6 0x43e056810e82f3) (w 0x64a0a7c14f1821 0x16341b8418b855e 0x45624281148327 0x33ea05dc35f0175))) (q (q (w 0xa1c1234199800e 0x6a61a284e68337 0x6ea02cc059014d 0x18bc12840a78c5e) (w 0x24e2fe80928377 0x5fa0dfc9490439 0x199400e417f865a 0x7861c8801c83b7)) (q (w 0x720f3c38b0039 0xe8c00e42038b6a 0x85e1d0801c8423 0x7210ec3930039) (w 0xe7c00e4231872a 0x8de336801c846b 0x7211ec6690039 0x4ac00b401d8cce)))) (q (q (q (w 0x4b609680168257 0x5a094c129002d 0x33c00b40dd81ba 0x91e1ae8016819f) (w 0x5a128c365002d 0x51400b42578696 0x36e06d8016828b 0x5a0b8c171002d)) (q (w 0x93c00b4259864e 0x5360a68016849f 0x4ca00bc14b002d 0x4d40394133826a) (w 0x1d609a807480e7 0xc6a0a5c1350571 0x17a400e4135826a 0x23a12fc7030c02))) (q (q (w 0x5c6288850d02e2 0x1dc2130c217011d 0x45a131c0db019e 0x2aa135c01d0b26) (w 0x36c090428d887e 0x17a411b428f80a6 0x135421b82388537 0x34c11c8482853b)) (q (w 0xabe27089c8854f 0x39d2135c0f904d5 0xc7421942b19d02 0xb24309883b1d26) (w 0x252413b85450a7a 0x129c2e8858f13a2 0x9de1e68e81112e 0x1a3c67180c102e5))))) (q (q (q (q (w 0x371c41d88550e92 0x183c00d862d111a 0x1de431d8b0d0c1a 0x163c25383cd04ee) (w 0x224474088970ce2 0x4044d9877084ef 0x44c3ff816301d6 0x20ec42a844f0566)) (q (w 0x2c7c00d862d111a 0x3a0444b863b161a 0xe2403e88548203 0x3a0444b862d0c6e) (w 0xfca03ec94913a2 0xb6416b81230186 0x2a3432581a710de 0xacc19f831d0f1a))) (q (q (w 0x174474088970ce2 0x19e424040c39122 0x5bc18e84d50f1a 0x1ffc0728db318ca) (w 0x174403e80c317fe 0x4043bc894913a2 0x224474088970ce2 0x3ec084840480fb)) (q (w 0x22440e08b328187 0x259c06080af03d2 0x2be072883b1afe 0x4ba080c2410485) (w 0x42411581010112 0xbb44ec8123042e 0x7dc0718c8f12ce 0x40674083fd1afe)))) (q (q (q (w 0x221c44a80af0e19 0xbc2057cd7f0202 0x323c0fb80af0186 0xefa057c0e31afe) (w 0xbfc41b40c38302 0x2442071cb4d0ff2 0x78408b410185ca 0x8943bc8afa8213)) (q (w 0x6fc4fe41138b22 0x58e6d8863a825f 0x5be43582f9109d 0x48408c84b10209) (w 0x6fe0568b0e8233 0x706118821d011d 0xefa0f4ce0b1131 0x702112c181048e))) (q (q (w 0xf340d5422b80ae 0x90e27d801c8357 0x6c1c683cd1801 0x1ffa15cc60d0c1e) (w 0x13ec00f42b18562 0xb2623c8bfc857f 0x820a8cda902a1 0x86026824f0472)) (q (w 0x154a04bc09712a1 0x7c41378c45062a 0xbc2d6803703a6 0x6bc09e4037800e) (w 0x7841de41f18baa 0xef410182a0859f 0xc1440a423d847a 0xa86159884f000e)))))) (q (q (q (q (q (w 0xa84170c19f1221 0x162c45d42a18f76 0x4c66c6813111fe 0x2d22171c2fd10c5) (w 0xcbc42942e589ea 0x37416d42e790d6 0x12c427a849a85d3 0x18b40ae886a85e3)) (q (w 0x1d428c42fb8c56 0x8a40fa808f087e 0x52407e80371692 0xde0c386350dc2) (w 0xafa07ec1230339 0x67c47f41498962 0x2d7c10b8e6a833b 0x77e147812103be))) (q (q (w 0x1094484820716bd 0x81e10b82ec83eb 0x70e0e881c30ead 0x3a620e8c12305dd) (w 0x39407580d702ea 0x138417e802510c6 0x3ae091813681af 0x5d6177870d0599)) (q (w 0x7c20181db1685 0x298c21680a90112 0x77408580ef044e 0x1d5c16b89d903ee) (w 0x1c041f689090386 0x84410b808f00ae 0xacc67b863501fe 0x57422484a3090a)))) (q (q (q (w 0x33dc0ba80d700f2 0x67417182b3004a 0x2260c48c0c80f3 0x254206bc2ff1019) (w 0x3be1db83b90526 0x3fe1df82950381 0x4da078c1e101e1 0xe5c6c6880d0012)) (q (w 0x23fc03c8891093a 0x12dc0a84009833e 0x134010823903ae 0x13627a81168043) (w 0x68a0a8c3bb06c2 0x61c15a4175897e 0x79c076887a8347 0x67c47f803d094a))) (q (q (w 0x29941b088b511fa 0x37412382db0076 0x238a076c0791122 0x28407681210962) (w 0x9c40d18a65011e 0xb6c01d81870772 0x37403c8891048e 0x17e050805e81db)) (q (w 0x61c12380ed077d 0x35a076c0791122 0x23fc03c88910076 0x1cc443140d7833e) (w 0x39ac5de40d781ae 0x5b40298757170e 0x46c09088b501ee 0x18ec471849f094a))))) (q (q (q (q (w 0x61c01e800902e6 0x21ec75a878f12e6 0x67c47f8671068e 0x224406b821f11fa) (w 0x3d446b405380f2 0x203437788b5001a 0x14c43182ff006a 0x21ec75a878f12e6)) (q (w 0xf406b821f068e 0x67c47f88fd0ce2 0xd603c8891030e 0x1e444881c3006d) (w 0x38406887570c9e 0x1e3c5298de311c6 0x23fc47e86711cfe 0x235c26d80c1033e))) (q (q (w 0x87c076803501ca 0x22d417f880d0076 0x1e4448803d001a 0x235c47e819f11fe) (w 0x103201bc03501ca 0x22444a48e7f043e 0x23fc47e867100f2 0x3840688757033e)) (q (w 0xd407288d709b6 0x2cfc31d405381da 0x22d4431800902b6 0x14c3bc800d006e) (w 0xf401a80e511ae 0x23f433880791122 0x3ba004c19f11fe 0x240201ac37508c6)))) (q (q (q (w 0x1e444880090aa2 0xbe406c88628013 0xf607c8510806f 0x70408b40538986) (w 0x11040c3802880f3 0x24056819c8053 0x13c0c080fe81a3 0x212206bc04f01de)) (q (w 0x11fa004c009006e 0x95c1dc402b8056 0xf201bc18103ce 0x1345a4403d8656) (w 0x80c380404d877a 0x344004889081c3 0x422004c19f11fe 0xb0428840d189ea))) (q (q (w 0x9fc11a808e81db 0x345421e83fe81df 0x71c3b840f58012 0x44420e82db01ee) (w 0x3fc17f885481ff 0x37413b88870986 0x20ec1278021024a 0x3a72010c89502fa)) (q (w 0x3fe3bc89d11292 0x24420cece81112d 0x70e0a9819f04ca 0x22320e3c0f90039) (w 0x49c19041d78c56 0x22620edc19d0602 0x2ffc15982d50042 0x18d41828d17004a))))))) (q (q (q (q (q (q (w 0x85c3df402183b6 0x46c0478d6b01ee 0x130c147816d0e8a 0x65c0c188bb0f1e) (w 0x76e6cd890b02fa 0x64324815700d1 0x39cc21c8bcf0d9e 0x111c45d4019879a)) (q (w 0x76c26a84d70032 0x5f419d8283035e 0x1d8c0c98435114e 0x366c485858d0896) (w 0x8e425d85068033 0x64c21a8019024a 0x366c2c6844b0ec6 0x23a40be819d1216))) (q (q (w 0x2cc0cf80dd02e6 0xc84004819f1c0e 0x70c010819d0602 0x77a00cc19d0602) (w 0x130c16d814d0252 0x221c18e840109aa 0x128c13b80630226 0x18ac0be80210012)) (q (w 0x18d45ff8173111a 0x193c0128d1701ba 0x221a031c0190ce2 0x2ef425280fb03be) (w 0x49425d807d0236 0x242c8802100c6 0x2ffc0b9888d02fa 0x9468b80dd0c6a)))) (q (q (q (w 0x6401288950032 0x8413288988043 0x6600c8d17004a 0xb04012803d1025) (w 0x6600c87ff02fa 0x20a010cd170339 0x2bac1088205023a 0x2a4c68c8e271712)) (q (w 0x18e198886e807b 0x18ac33885d1025d 0x184c60040698946 0x1f62ee83cd1a0a) (w 0x164444680691129 0x136c0ce80090042 0xf2041c019024a 0xf615984fb0962))) (q (q (w 0x1c04089c4410a21 0x3e400e811704fe 0x221c19681f08237 0x46c53f84c310de) (w 0x20c44c82d5020e 0x164444287ad024a 0xf444682b3058a 0x847408bff033a)) (q (w 0x8400a80090032 0xf626d80688043 0x20e01083010641 0x41e22484a100f9) (w 0x384a005c00b0011 0xf342248e730942 0x1c0421a801e8237 0x45c2f4827f0c0a))))) (q (q (q (q (w 0x23a427d84b10486 0x1a3c3b2824d0236 0x1d2c3a487450da6 0x46e2ea81af141a) (w 0x1c04047844106a9 0x104a08ec4c30406 0x22c1fc8745014a 0x71c2f4811d1336)) (q (w 0x242c2ea82830166 0x130c0938009033e 0x4a61b188bc814b 0x99c21d8d5309f1) (w 0x10a45d78a0d1336 0x1b4c3a282850492 0x2b240c187930f1e 0x10dc33a82690ec6))) (q (q (w 0xce414181af09b6 0x2920abc5d50b1a 0x244408d88bb022a 0x494004858d02ae) (w 0x1419c828317fe 0x64041819f060e 0x67c183890b0042 0x5419040058042)) (q (w 0x1600280210602 0x140cf806f1025 0x5f406e86ee800b 0x130c02e8190802b) (w 0x9dc3388887017e 0x194467c4019833a 0x2bbc600853d058e 0x861e684490036)))) (q (q (q (w 0x6fc0be80191129 0x4940ce80051076 0x72c12782e88033 0x66002801900df) (w 0x1de444a86711619 0x32c2518de31272 0x136c0ce883b021e 0x1074039825a8107)) (q (w 0x1d1422e853c80e7 0x192c156878f12c6 0x1cc18e82d90cb6 0x89c2d385b10a4a) (w 0x1740e584db045e 0x106451e83de80e7 0x2e542498626814b 0x83466a82b70342))) (q (q (w 0x2140c28333166e 0x1cc2d383eb010e 0x72c004822f044e 0x4bc052805d095a) (w 0x22340ae83ad0c5a 0x16243388069110e 0x3a0410782770ba2 0x6404184db033a)) (q (w 0x22540048005024a 0x1a60fd82068033 0xbb402a802b191d 0x21c14881fb042e) (w 0x12ec0df80af03aa 0x20ec00c819d000a 0x1ce07281388057 0x1400c81410055)))))) (q (q (q (q (q (w 0xae12c855a8033 0x15c1bb84050ee1 0x45c1018211011e 0x7fc21280f9003a) (w 0xac065819d032a 0x9b2015c3631076 0x221c07c811702aa 0x43c00280090056)) (q (w 0xd8c41d819d037e 0x6f2015c0191132 0x6fc0158125015e 0x6444c83631076) (w 0x225200cc19d000a 0x584370402b84ee 0x45c13f8e4b074a 0x221a041c4fb0486))) (q (q (w 0x296092802b8056 0xd140d4861500f9 0xbc4383407d89b6 0xfd44f7822f05e6) (w 0x17426185a706ae 0x3bc08b40bf89f6 0x20c077c4fb0486 0xf2087c4fb02aa)) (q (w 0x223408ac8950b12 0x20ec0528015021e 0x14004885505f2 0x982052c125033a) (w 0x98c283870d087e 0x543778c5b028e 0x174261819d02fa 0x3c08a883a821f)))) (q (q (q (w 0x574251802b021e 0x494002819d014a 0x3e00480190c9e 0x3c44c818f0031) (w 0x29c5d3863a801f 0x66253858907e2 0x3c015c1410009 0x21540ce82f91076)) (q (w 0x4842808116814b 0x2cec02a8dfb17e6 0x2bc0ea8087042e 0x1400784bb014a) (w 0x54c0cf86e8801f 0x1bc0564055824e 0x162401e8e0c80df 0x1bc0568023010f))) (q (q (w 0x202ac05503d2 0x29e10780a5833e 0x17440b140af80de 0xcf426d80230b12) (w 0x128c3158673015e 0x2202087c15d014e 0xcd419181cb01fa 0x8fc0ae40fd863a)) (q (w 0x63413c41158e02 0x181c44083790bfe 0x4dc06280c90276 0x270423485c7029e) (w 0x4a41e686850376 0x2b41598069022a 0x95449c89d10512 0x162458687770ef2))))) (q (q (q (q (w 0x128c31584490cee 0x22a43e6815d014e 0x43c057802301fa 0x247a02ac12500aa) (w 0x57404140af824e 0x13ec0aa80ef090a 0x12140ae82fd10b2 0x136c15c81588107)) (q (w 0x20c253806f067a 0x19cc09285890ba2 0x5740cf80af0046 0x2bc0f48055090a) (w 0x154242815d033e 0x1560048005001e 0xbd442f843110b1 0x1ba44de83db0b4a))) (q (q (w 0x4ac308406f836a 0x20e04d82db029a 0x20405881b7078d 0x192c1bd8521179e) (w 0x135c041887f055a 0x4c4083831709aa 0x5f406e86ef1176 0x19d419d80090bba)) (q (w 0x18cc224819f0f92 0x130c61186e08103 0x30a42d3408380ba 0xfbc20d84150aea) (w 0x140c1d782df0922 0x13dc27a808302ca 0x2be02e84c30c66 0x14942af809315b1)))) (q (q (q (w 0x7940fc857514c6 0x2341518227045e 0x20c5238ced0c22 0x18cc2ee86ef016a) (w 0x130c0cf88e910d2 0xa6c63c408d80ba 0x240c187910e06 0x296411b40b18cea)) (q (w 0xebc1bc80b10aea 0x2bc04681650e02 0x2504378874500ba 0x1e4c3c788bb03c6) (w 0x136c0c181970f12 0x23a443484490102 0x19d40378153033e 0x242ee80050516))) (q (q (w 0x1962037c00f0676 0x1bc01140819766 0x83c05282e1000a 0x26c16d406f800a) (w 0xdbc17e8853034e 0x1bbc70786730b52 0x3a4043817d01ba 0x21e5b086350606)) (q (w 0x163c1e680ff1be5 0x21c011408d8ce6 0x3c181806e810f 0x8540758870814b) (w 0x2c343c681150c96 0x1a40ae862b0946 0x29402280230566 0x21c0ae862b011a))))))))) (q (q (q (q (q (q (q (q (w 0x14004833b0ce6 0x3a2022c06f001e 0x38fc58640878606 0x15cc01189070bd2) (w 0xc0ff84250806 0x128c1fe83cd07ee 0x144483863a8007 0xbcc6bc877d0ebe)) (q (w 0x22f4261805d022a 0xacc03487010006 0x23ac25181e90072 0x14037804505f6) (w 0x2f8a001c009001e 0x1dd201cc0e70c26 0xbcc1008bbb18e2 0x12c40be80dd008b))) (q (q (w 0x30402240518c22 0x1d141d786f902ca 0x1e4c3c786f114a6 0x12c402884db1cfe) (w 0x19d414586110676 0x9d4201404586f2 0xe2028cb590c42 0x19d42c580450536)) (q (w 0x17745ac819f0516 0xff402883cd0676 0xe601184fb0962 0xebc0b481671589) (w 0x8dc1f783790ac2 0x31e41e985e90126 0x1bc43a287030a7a 0x1e4c3c787911282)))) (q (q (q (w 0x15dc73f8ad90f12 0xcec2ee828b0cea 0x11626d80090a4a 0x17431880150046) (w 0x54c01c88bb005a 0x2443489110dd2 0x12140ae819f001e 0xc25884fb000a)) (q (w 0x21a016c12500aa 0xe2201cc48502ba 0xf34046860d13da 0x19cc19d85dd0b1e) (w 0x1a617e885880a3 0x1dcc05f86290089 0x1a402e801505fa 0x13ec5ac848502ba))) (q (q (w 0x1400180390962 0x8c004800f00a2 0x57401681e9000a 0x4940028003090a) (w 0x28f4089400380aa 0x130c07c801d023a 0x49c0cf863c802b 0x1417e802d814e)) (q (w 0x2e7c06a4039801e 0xe441b8369083a 0xc016820f0606 0x2b201cc005001e) (w 0x83c016803907d2 0x63c0028003001e 0x1cc0a940038006 0x12ec4a380010dd2))))) (q (q (q (q (w 0x160018005041e 0x12001c02b0005 0xe0078003015a 0xa002c2f71025) (w 0xbdc403400f81ae 0x60425680ec8057 0x3441b0402d89f6 0x861e380208073)) (q (w 0x2f3c06680c709ae 0x269473984a1020e 0xbdc3cd83ff1012 0x192c2ee8341036a) (w 0xf6c43f85b30056 0xc07a8aa9006e 0x201a015c00902a6 0xbdc685865908be))) (q (q (w 0x1d1411d89650f1e 0x14fc32587410e96 0xdc292880f10fe 0x6d400d80030b46) (w 0x17740a983410552 0x2052015c02b0012 0x54c007802b05ee 0x462015c153000a)) (q (w 0xee42048a6500be 0x37416d82250346 0x242a022c2470302 0x1140154051850e) (w 0xae007800305ba 0x160c11d807700f5 0x1964066845f08ca 0x1a3c3c78d0b0442)))) (q (q (q (w 0x1d1404889650da6 0x28343a0874b0e92 0xd040da801b079a 0x192c15582870bba) (w 0x21fc00488bb1216 0x16200dc003006e 0x1efc047808b07f2 0xbb407d80f704de)) (q (w 0x130c1478ce905de 0x604167801b005a 0xc0f088db1026 0x54c0cf891110d2) (w 0x1722007c02b001e 0x3c162824701e2 0x54a007c0030056 0x103c6af401b800a))) (q (q (w 0x34c15385070bea 0xae11c81810976 0xb3a007c00f0006 0xe60c3802d8072) (w 0x6c42c685d10129 0x16606c886a80ab 0x240a980551215 0x79c12540559026)) (q (w 0x19fc062813e80bf 0xe0c2eb838102d6 0x291c0b640698316 0xacc73287bb040a) (w 0x22ec1bc806910d2 0x15141e983cd02fe 0x1d1414281b3039e 0x95434886d314a6)))))) (q (q (q (q (q (w 0x28643c487930f1e 0x17c43f864b0cb2 0xd140c3800b15e2 0x2409381af0bba) (w 0x1f2445380030752 0x244446d805509b6 0x156007819f1026 0x49c00d4069928e)) (q (w 0xb4434401b80d2 0x1a400181870036 0x15141e4810c8037 0x17740d789d1053a) (w 0x1be0e0823c805b 0x2140ba831f0209 0x1ce0c384bb0d16 0x84c03981eb00dd))) (q (q (w 0x11c01686c900a2 0x394122800b0242 0x6bc16e800502a6 0xc0c380091026) (w 0x364434400b8976 0x15400780030016 0x2e00d80691222 0x732007c2dd01c5)) (q (w 0x38c005401b81f2 0xb6001801105ba 0x2a023c4fb0209 0x2d4023405185fe) (w 0x1e3424f801f023e 0x70405480a107fe 0xee41df864b0462 0x17c01983450ffa)))) (q (q (q (w 0x1440c3800f008a 0x18b416e80030012 0x14a007c02d0016 0xbfc40a402d830e) (w 0x3e005800f008f 0x39a028c1e101c5 0xd8432584f50536 0xb3c18e88390502)) (q (w 0xc14071803500e2 0x61c2c886710ba2 0x42443340358022 0x14401a805381f2) (w 0x2c00180090022 0xe43fd4035801e 0x82c15e82ee8073 0xa4c15080fb0b86))) (q (q (w 0x7841de829506c2 0xe401a886b030e 0x216201ac00f0006 0x12ec261838d00fa) (w 0x1b9c2904039893e 0x149c294806500ce 0xa1c2228d090c36 0x14402288670ce2)) (q (w 0x214c5f587a710ae 0xde40f381e105ce 0x2c2ee800f0006 0x1460048035035e) (w 0x1e32022c045106d 0x20fc306815b0912 0x20e43258bcf088a 0xee41c6831d048e))))) (q (q (q (q (w 0x19c4022802b006e 0x61c007800b060a 0x2401a81af0006 0x91c425402b80a2) (w 0x2c01583050772 0xae0288003030e 0xf428384e1004d 0x61c41b885f0072)) (q (w 0x17a411b84fb01b2 0x1d8c7558603086a 0xc143388287066e 0xac02985910bba) (w 0x3c005800900a2 0x1fea005c003006a 0x3c001800b01b2 0x2e001800f00b2))) (q (q (w 0x229c3e481ab1175 0x37c25d832b11b6 0x127c06f400f8106 0xeea01ac1890057) (w 0x37a01bc18104ae 0x70455481890656 0xd3201cc109022e 0x394139814b0ad2)) (q (w 0x1be415288db1312 0x19643c78a530e8a 0x8c48284d5028a 0x12c4100850d0182) (w 0x79c43f864b043a 0x2d240f7831d00ae 0x7040aa88bb0462 0xc00580f90072)))) (q (q (q (w 0x31c010403d8012 0x4c47398bcf019a 0x2040da84d70046 0x13c11285dd02a6) (w 0x192c1188b490f92 0xc7400181e710fe 0x2445d83cd0892 0x2042ee821e8043)) (q (w 0x8400784db02a6 0x12ec46d8449079a 0xf4474803501be 0x7bc0aa831d1176) (w 0x2407c80390002 0x2c1188b49041e 0x21fc32581c10312 0x3e079800303ce))) (q (q (w 0xabc05b813309a5 0x214a010c4e108a2 0xbe40a1885d0b52 0x20fc2d4838c806b) (w 0x37c25d80351072 0x8945b081890106 0xe6044804f1692 0xf61f282f910b9)) (q (w 0x20fc1c684a504b9 0x19c401e88451072 0x2d8431a80230262 0x11625d80de807b) (w 0x2d8426d802b025d 0x112015c5890ce2 0xac01380458312 0x2240a585dd0312))))))) (q (q (q (q (q (q (w 0x8040a281708057 0x8c01c80890962 0x8740f081e7001e 0xc0e0800b0462) (w 0x11401e403981f2 0x624044821f0106 0x196c12f8790807b 0x143400f84d5086a)) (q (w 0x22418e80518962 0x19c42c485d1007a 0x3c00580090046 0x62411881e103ce) (w 0xe407c80030382 0x1440158008807b 0x3c00586710b12 0x7040c481e103ce))) (q (q (w 0x242ee80f90006 0x8c01c803d068a 0x8a007c0f30016 0x8940b7402b8b12) (w 0xe617082311692 0xf6007816f05c1 0x14628c819900e9 0x69c1138567045d)) (q (w 0x175400c801d027a 0x8c47588a90f9a 0x11445e88dd01f2 0x62431680570106) (w 0xac43581e71102 0xc7417082311692 0x704044821f0072 0x135402188dc8033)))) (q (q (q (w 0x144403988bd0dca 0x12c45ac815502ee 0x22a43e6800900ae 0x87c0c4886b0c5a) (w 0xe401e801909f6 0x7044408089055a 0x3c170886b03ce 0x2600480030016)) (q (w 0x2c00481870099 0xc00580070006 0x45c17280368013 0xa544b480088017) (w 0xc0e08189077e 0x2812007c0030cbe 0x3c1af8153033e 0x38c00181e10012))) (q (q (w 0xc007835f03c2 0x142007c0f30012 0x1c0c380df0a0a 0x9440c3804902be) (w 0x3c01d81c10462 0xc01480030012 0x3c0c3804d0012 0x2d7c05540038006)) (q (w 0x33c3ba4007811e 0x2d2404b400981b6 0x1742d3812118b2 0x13c14b80c2801f) (w 0x26404f827c8033 0x10441df81e70382 0xa60e58297043e 0xae25084490101))))) (q (q (q (q (w 0x12cc1ab8031001d 0x814575400f8d56 0xc615981731526 0x20fa01bc33d00c5) (w 0x3e3fc8845001e 0x20e4005c1e70015 0x1fc00140398ff2 0x8bc11583bc8077)) (q (w 0xc2d08299052e 0x10e17e883a807b 0x11600189bb05d5 0x20ea024cd250ffd) (w 0x74c001404d815a 0x1462ab8002809f 0xa029c1c90005 0x153c0014055838a))) (q (q (w 0x1664ad800280af 0xa02fc9cb0005 0x18400140639236 0x1962aa800280c3) (w 0xa033cd990005 0x156400140699a6a 0x1c624c800280df 0xa039c96d0005)) (q (w 0x1ebc00140778b3e 0x1f64d0800280f7 0xa03fc3fb0005 0x25bc001408194ea) (w 0x2162d080028107 0xa043c5ed0005 0x122c0014089993a 0x23635180028117)))) (q (q (q (w 0xa025c04b0005 0x11ec00140918612 0x25639980028127 0xa04bc2230005) (w 0x5e40014099845a 0x1060208002813f 0xa050c3670005 0xdf400140a5878a)) (q (w 0x2ae0ec8002814f 0xa017c02f0005 0x40c00140af8176 0x2de18980028163) (w 0xa05dc3430005 0x4b400b40038576 0x2fe2cd8d88802f 0x30e0f381ed02a1))) (q (q (w 0xb0c04c80610025 0x7f4041406188a2 0x26667484548107 0x18451e802102f9) (w 0x1fc25d801b01f2 0xfd4104807a8037 0x18a010c07f00ee 0x18604280890d7a)) (q (w 0x34ea031c04f0101 0x17c4dd875100ce 0x80c041405f8066 0x17a43578b6080f7) (w 0xd142ec819b02c6 0x2e7c01f80a10b2e 0x6c03f8077013e 0x8618a80208103)))))) (q (q (q (q (q (w 0xa3c009805507ad 0x604261805d016a 0x6fc190883a8107 0x20fa041c0830143) (w 0x210c42780390b52 0xe401a816e8073 0x1ac00580230032 0x284041820f0036)) (q (w 0x66160802c8017 0x3a005c00b01c5 0x210c1fe86ef1d4e 0x20ec0c3820f0036) (w 0x3c52a8e7e801f 0xea40118671005e 0x10c00d884309b6 0x3e42788370016))) (q (q (w 0x39fc02189510185 0x9743bc88391292 0x8c3388595001a 0x1ec007883f094e) (w 0x213c26d883700d6 0x38c005801b1086 0x217c0018858801f 0x294c4b98ea1001a)) (q (w 0x136c3388e7f0f1e 0x217401e80230196 0x1ac0df82f9030e 0x3c005816f0036) (w 0xec014400381c6 0x1f2005c085009e 0x4c04f808919a6 0x18c046809303f2)))) (q (q (q (w 0xc00d8085009e 0xb1417f85c8801f 0x204251885e8047 0x19c426d82ff0042) (w 0x2d82010c01b007e 0x8442c800d0292 0x1e3c21a897305fe 0x136c1a28e7f04d2)) (q (w 0x9c02f85970046 0xfc33881870022 0xbfc024400d8036 0x46001800f001a) (w 0x340088bff0ff5 0x7a2006c003001e 0xb2404b400b8016 0x7c28880a30242))) (q (q (w 0x3e27d84b10786 0x34435800b008d 0x94433040038006 0x15402c400b9ac6) (w 0x1d402d828c801b 0x2f404a40118116 0x3e4038801308b2 0x2d24008800d0882)) (q (w 0x254407982310382 0x6c03f808500f6 0x38c005c00b0596 0x862006c0a10006) (w 0x46027807f056e 0x45c49b8e4b02f5 0x4c04f844101f2 0x2e41208011176a))))) (q (q (q (q (w 0x154403f80a700f6 0x72008c003001a 0x110407c851101c2 0x19841838032803f) (w 0x4469340218882 0xe001800d0aa2 0x3612380dd0089 0x26240308009002d)) (q (w 0x28c0548003010a 0xb0428981170382 0x274002818701f2 0x21a407c82c10a26) (w 0xc00c818702a6 0x3e40aa80788013 0x2d240a581ee8023 0x8c40f38187007a))) (q (q (w 0x21a407c8117000a 0x2600181530012 0x14447483c90055 0xc5403488bb001e) (w 0x61c03f8bb50022 0x242c09385d90202 0x6c46d800d09b6 0x2405b887f0c96)) (q (w 0x1ba004c0031222 0x2448f400d862a 0x18c703400f8006 0x240078127062a) (w 0x3e00a80098006 0x54c434800b0009 0x21a411980090006 0x1c0428940038006)))) (q (q (q (w 0x7449b82030886 0x3c22080f9022e 0x2400185510172 0x9ea002c0d90007) (w 0x12a004c07f0406 0xac2005c0b100ba 0x2c002804d015a 0x6b4088400f8006)) (q (w 0x1dc261816d0012 0x221c31585a88023 0x93c12386bf111a 0x5cc0dc8011004a) (w 0x1cc412381250016 0x6c007800301ba 0x5e18388988023 0x1cc412380330022))) (q (q (w 0xc007800b01ba 0x81412081a48023 0xbbc102806c8033 0x21c15981e11cca) (w 0x94c0f980128047 0x2ac0488dc105a6 0x4e04382b300fe 0xcc4dd806705a5)) (q (w 0x26ec0e88134804b 0x15b2013c2b301ee 0x66c2f487a90dda 0x1dc0098027007e) (w 0x2c012808700fe 0x8c09284db0566 0xc40eb40138036 0x86c3bc83070c76)))))))) (q (q (q (q (w 0x494159800b004a 0xca445840298036 0xae25384a30e72 0xdc33880c10052) (w 0xfc05f8bbd1b82 0x21c00580ab014a 0x2ef2016c01b024a 0xc1c060877100a6)) (q (w 0x2c01280870052 0x2fc338802b0566 0xb41a28027007e 0x494043800b0026) (w 0x9400b801b0046 0xacc008800b0046 0x1ca008c003001e 0x1ca009c065176a))) (q (q (w 0x5e5de811101ee 0x1ca00ac0150021 0x7a011c2d31376 0x2ef45758b290216) (w 0x138c00e401f815e 0x187c00b865d0ace 0x8c03982d100ae 0x8400f40178566)) (q (w 0x21c1f38013002e 0x44007800b002a 0x2e001801b00fe 0x410780050ed5) (w 0x262007c00b0006 0x27c005800303c2 0x7d40064011801e 0x2409380b30e02)))) (q (q (q (w 0x83c03b8011112e 0xc007800b0002 0x1e4c0f28cda8013 0x1a475a861f1212) (w 0x26c5de887f034e 0x24446cd80dd02fa 0x242c2cc8127050e 0x2ec00080091176)) (q (w 0x3c00288970566 0x1efa004c00b0006 0x2401381350246 0x1409380870176) (w 0xc00782b30016 0x21c1598454800b 0x26001800f0016 0x1c04047843f000d))) (q (q (w 0x2ef400c8a46800f 0x1c1f38013002e 0x2410b829f00ea 0x369c05d80b306a6) (w 0x2bc44b8127010e 0x3c16282b3000a 0xc0058001041e 0x9ac020801b00fe)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h48 h58 h63 h76 h109 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3985,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,Z1820,Z2880⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4063,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R Z2168 u122 122),Z3324⟩,⟨⟨Z535,Z4156,Z535,Z535⟩,(R u28 Z1405 28),Z2414,Z3654⟩,⟨Z800,Z1564,Z2653,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1008,(R u37 Z1880 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z366 71),(R Z4089 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1231 u120 120),Z2225,Z3382⟩,⟨(R (R u76 Z598 76) u92 92),Z1502,(R Z2487 u128 128),Z3712⟩,⟨(R u65 Z853 65),Z1597,Z2677,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4023,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1073 u69 69) u117 117),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z440,Z4114,Z440,Z440⟩,(R u121 Z1279 121),(R u76 Z2265 76),Z3501⟩,⟨Z678,Z1518,(R Z2565 u58 58),Z3775⟩,⟨Z891,(R u37 (R u1 Z1666 1) 37),(R u37 Z2714 37),Z3927⟩⟩,⟨⟨⟨Z247,(R Z4043 u48 48),Z247,Z247⟩,Z1126,Z2126,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u76 Z480 76),(R Z4140 u48 48),(R u76 Z480 76),(R u76 Z480 76)⟩,Z1367,(R u109 Z2356 109),Z3570⟩,⟨(R u71 Z748 71),Z1540,Z2618,Z3826⟩,⟨Z915,Z1754,Z2797,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,Z964,Z1843,Z2885⟩,⟨⟨(R u71 Z327 71),Z4068,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1196,Z2191,Z3331⟩,⟨⟨(R u76 Z574 76),(R Z4161 u63 63),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1468,(R u109 Z2424 109),Z3663⟩,⟨Z804,Z1582,Z2658,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1018 u92 92),(R u37 Z1912 37),(R u57 Z3001 57)⟩,⟨⟨(R u71 Z370 71),Z4099,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1239 57),Z2250,Z3388⟩,⟨Z628,Z1506,(R u57 Z2497 57),Z3718⟩,⟨Z871,Z1606,Z2687,Z3906⟩⟩,⟨⟨⟨Z157,Z4028,Z157,Z157⟩,Z1098,(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨⟨Z458,Z4122,Z458,Z458⟩,(R u28 Z1302 28),(R u109 (R u101 Z2304 101) 109),Z3509⟩,⟨Z699,Z1528,Z2574,Z3782⟩,⟨Z899,Z1712,Z2755,Z3933⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4047,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),(R Z2138 u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z485,Z4144,Z485,Z485⟩,Z1384,(R u109 Z2362 109),Z3593⟩,⟨Z772,Z1544,Z2630,Z3830⟩,⟨Z924,(R (R Z1761 u97 97) u102 102),Z2806,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3995 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z972 28),Z1858,(R u57 Z2922 57)⟩,⟨⟨Z334,Z4073,Z334,Z334⟩,Z1209,Z2196,Z3339⟩,⟨⟨(R u76 Z581 76),Z4165,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1472,Z2465,Z3670⟩,⟨(R u1 Z830 1),Z1586,Z2662,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),(R u57 Z3014 57)⟩,⟨⟨(R u1 Z392 1),Z4106,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1254 57),(R u76 Z2256 76),Z3427⟩,⟨(R u109 Z641 109),Z1510,(R u121 Z2516 121),Z3746⟩,⟨Z879,Z1634,(R Z2694 u120 120),Z3916⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4033 u63 63),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1108,(R u121 (R u109 Z2096 109) 121),Z3161⟩,⟨⟨(R u76 Z469 76),(R Z4130 u63 63),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1331,(R u109 (R u101 Z2320 101) 109),Z3531⟩,⟨Z704,Z1532,(R Z2588 u122 122),Z3789⟩,⟨Z904,Z1728,Z2764,(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z290,Z4053,Z290,Z290⟩,(R u71 Z1163 71),(R Z2143 u58 58),Z3275⟩,⟨⟨Z512,(R Z4148 u48 48),Z512,Z512⟩,(R (R Z1391 u92 92) u123 123),Z2371,Z3619⟩,⟨Z788,Z1548,(R Z2644 u123 123),Z3839⟩,⟨Z938,Z1773,(R Z2830 u63 63),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3999,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1000,Z1868,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z362 71),Z4077,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1220,(R Z2220 u123 123),Z3357⟩,⟨(R (R u76 Z593 76) u92 92),(R Z1498 u125 125),(R Z2482 u128 128),Z3696⟩,⟨(R u65 Z845 65),Z1591,Z2666,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4018,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1050,Z2030,(R u28 Z3071 28)⟩,⟨⟨(R u65 Z421 65),(R Z4110 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1271 121),Z2261,Z3491⟩,⟨Z657,Z1514,Z2541,Z3756⟩,⟨Z884,(R (R Z1655 u92 92) u128 128),(R Z2699 u120 120),Z3923⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4038,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1122,(R u121 (R u109 Z2109 109) 121),(R Z3183 u58 58)⟩,⟨⟨Z476,(R Z4136 u120 120),Z476,Z476⟩,(R Z1339 u122 122),Z2347,Z3564⟩,⟨(R u71 Z733 71),Z1536,(R Z2593 u122 122),Z3821⟩,⟨Z908,Z1735,Z2768,Z3962⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4058 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),Z2161,Z3318⟩,⟨⟨(R u76 Z523 76),(R (R Z4152 u48 48) u63 63),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u28 Z1398 28),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3644⟩,⟨(R u76 Z795 76),Z1553,Z2649,Z3859⟩,⟨Z947,(R (R Z1814 u97 97) u103 103),(R (R (R Z2856 u103 103) u117 117) u120 120),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,Z956,Z1829,Z2881⟩,⟨⟨(R u71 Z319 71),(R Z4064 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1193,(R Z2169 u122 122),Z3325⟩,⟨⟨Z538,(R Z4157 u63 63),Z538,Z538⟩,(R u28 Z1407 28),Z2415,Z3656⟩,⟨(R u76 Z801 76),Z1565,Z2654,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1009,(R (R u37 (R Z1888 u5 5) 37) u45 45),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z367 71),Z4091,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1232 u120 120),Z2226,Z3384⟩,⟨Z599,Z1503,Z2488,Z3713⟩,⟨(R u65 Z854 65),Z1598,Z2681,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4025,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1075 u69 69) u117 117),(R (R (R Z2060 u102 102) u103 103) u120 120),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z446,Z4116,Z446,Z446⟩,(R u121 Z1280 121),(R u76 Z2267 76),Z3505⟩,⟨Z696,Z1519,(R Z2566 u58 58),Z3776⟩,⟨Z892,(R u37 (R u1 Z1672 1) 37),Z2722,Z3928⟩⟩,⟨⟨⟨Z261,Z4044,Z261,Z261⟩,Z1127,Z2128,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u76 Z481 76),Z4141,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1378,(R u109 Z2358 109),Z3572⟩,⟨(R u71 Z751 71),Z1541,Z2619,Z3827⟩,⟨Z916,Z1758,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,Z1854,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z328 71),Z4070,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1197,Z2193,Z3333⟩,⟨⟨(R u76 Z576 76),(R Z4162 u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1469,Z2427,Z3665⟩,⟨Z811,Z1583,Z2659,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4011,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1020 u92 92),(R u37 Z1914 37),(R u57 Z3002 57)⟩,⟨⟨Z386,(R Z4101 u63 63),Z386,Z386⟩,(R u57 Z1242 57),(R u76 Z2253 76),Z3390⟩,⟨Z631,Z1507,(R u57 Z2499 57),Z3721⟩,⟨Z873,(R u28 Z1619 28),Z2688,Z3908⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4030 u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1101,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨Z459,(R Z4124 u120 120),Z459,Z459⟩,(R Z1313 u58 58),(R u109 (R u101 Z2311 101) 109),Z3514⟩,⟨Z700,Z1529,Z2577,Z3783⟩,⟨Z901,Z1724,Z2757,Z3934⟩⟩,⟨⟨⟨Z284,Z4048,Z284,Z284⟩,Z1151,(R Z2140 u58 58),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,(R Z1388 u92 92),(R u109 Z2365 109),Z3594⟩,⟨(R (R Z783 u12 12) u48 48),Z1545,Z2639,Z3833⟩,⟨Z926,(R Z1762 u97 97),Z2807,(R Z3973 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3996,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z993,Z1865,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z338 7),Z4074,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1210,Z2211,Z3341⟩,⟨⟨(R u76 Z585 76),(R Z4166 u63 63),(R u76 Z585 76),(R u76 Z585 76)⟩,(R Z1495 u125 125),Z2470,Z3689⟩,⟨Z833,Z1588,Z2663,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57)⟩,⟨⟨Z410,(R Z4107 u48 48),Z410,Z410⟩,(R u121 Z1265 121),(R u76 Z2258 76),Z3458⟩,⟨(R Z646 u69 69),Z1511,(R u121 Z2523 121),Z3752⟩,⟨Z880,Z1635,(R Z2695 u120 120),Z3919⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4034,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1111,(R u121 Z2100 121),(R Z3179 u58 58)⟩,⟨⟨(R u76 Z470 76),Z4132,(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1336 u92 92) u122 122),(R (R u109 Z2325 109) u125 125),Z3534⟩,⟨Z705,Z1533,(R Z2589 u122 122),Z3791⟩,⟨Z905,Z1729,Z2765,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z4054,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u71 Z1165 71),Z2145,Z3277⟩,⟨⟨(R Z514 u12 12),(R (R Z4149 u48 48) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R Z1392 u92 92) u123 123),Z2374,Z3620⟩,⟨(R u76 Z790 76),Z1549,(R Z2646 u123 123),Z3840⟩,⟨Z941,Z1787,(R Z2832 u63 63),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4000,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1002,Z1869,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z363 71),(R Z4078 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1222,(R Z2221 u123 123),Z3359⟩,⟨(R (R u76 Z595 76) u92 92),(R Z1499 u125 125),(R Z2484 u128 128),Z3707⟩,⟨(R u65 Z847 65),Z1592,Z2667,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1051,(R Z2033 u48 48),(R Z3073 u58 58)⟩,⟨⟨(R u65 Z422 65),Z4111,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1274 121),(R u76 Z2262 76),Z3495⟩,⟨Z659,Z1515,Z2548,Z3757⟩,⟨Z885,(R Z1656 u128 128),(R u37 Z2703 37),Z3924⟩⟩,⟨⟨⟨Z186,Z4039,Z186,Z186⟩,Z1123,Z2117,(R Z3184 u58 58)⟩,⟨⟨(R u76 Z477 76),Z4137,(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R Z1340 u92 92) u122 122),Z2348,Z3566⟩,⟨(R u71 Z736 71),Z1537,Z2594,Z3823⟩,⟨Z910,Z1737,Z2770,Z3963⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4059,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),(R Z2164 u122 122),Z3319⟩,⟨⟨(R u76 Z525 76),Z4153,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u28 Z1399 28),(R u109 Z2409 109),Z3651⟩,⟨(R u76 Z796 76),Z1554,Z2650,Z3860⟩,⟨Z948,(R (R Z1817 u97 97) u103 103),Z2862,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,Z1839,Z2882⟩,⟨⟨(R u71 Z320 71),Z4065,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1194,Z2170,Z3327⟩,⟨⟨Z545,(R Z4158 u120 120),Z545,Z545⟩,(R u28 Z1409 28),Z2418,Z3658⟩,⟨(R u76 Z802 76),Z1580,Z2655,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1012,(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z368 71),(R Z4095 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1234 u120 120),Z2231,Z3385⟩,⟨Z602,Z1504,(R u57 Z2490 57),Z3715⟩,⟨Z859,Z1600,Z2682,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4026,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,(R (R (R Z2061 u102 102) u103 103) u120 120),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z447,(R Z4118 u48 48),Z447,Z447⟩,Z1288,(R u76 Z2268 76),Z3506⟩,⟨Z697,Z1520,(R Z2567 u58 58),Z3778⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2753,(R Z3931 u120 120)⟩⟩,⟨⟨⟨Z264,Z4045,Z264,Z264⟩,Z1128,Z2130,Z3257⟩,⟨⟨(R u76 Z482 76),Z4142,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1379,(R u109 Z2359 109),Z3574⟩,⟨Z758,Z1542,Z2626,Z3828⟩,⟨Z917,(R (R Z1759 u97 97) u102 102),(R (R (R Z2802 u102 102) u117 117) u120 120),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1856,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z330 71),Z4071,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,Z2194,Z3335⟩,⟨⟨(R u76 Z577 76),(R Z4163 u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1470,Z2462,Z3666⟩,⟨(R u1 Z817 1),Z1584,Z2660,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z3003 57)⟩,⟨⟨Z387,Z4103,Z387,Z387⟩,(R u57 Z1248 57),Z2254,Z3410⟩,⟨(R u109 Z632 109),Z1508,(R u57 Z2503 57),Z3722⟩,⟨Z875,(R u28 Z1624 28),Z2689,Z3909⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4031,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1102,(R u57 Z2080 57),(R u57 Z3123 57)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,Z1319,(R u109 (R u101 Z2313 101) 109),Z3515⟩,⟨Z701,Z1530,Z2579,Z3784⟩,⟨Z902,Z1726,Z2758,Z3935⟩⟩,⟨⟨⟨Z285,(R Z4049 u63 63),Z285,Z285⟩,(R u71 Z1158 71),(R Z2141 u58 58),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z491,(R Z4146 u63 63),Z491,Z491⟩,(R (R Z1389 u92 92) u123 123),Z2367,Z3613⟩,⟨(R u76 Z785 76),Z1546,(R Z2641 u123 123),Z3835⟩,⟨Z930,(R (R Z1763 u97 97) u102 102),Z2810,Z3974⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,Z997,Z1866,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z340 7),(R Z4075 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1213,(R Z2217 u123 123),Z3351⟩,⟨⟨(R u76 Z587 76),(R Z4167 u63 63),(R u76 Z587 76),(R u76 Z587 76)⟩,(R Z1496 u125 125),Z2472,Z3690⟩,⟨(R u65 Z840 65),Z1589,Z2664,Z3881⟩⟩,⟨⟨⟨Z87,(R Z4016 u63 63),Z87,Z87⟩,Z1028,Z2011,Z3052⟩,⟨⟨(R u65 Z415 65),Z4108,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1268 121),(R u76 Z2259 76),Z3472⟩,⟨Z652,Z1512,(R u121 Z2529 121),Z3753⟩,⟨Z882,(R Z1653 u92 92),(R Z2696 u120 120),Z3921⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,Z1112,(R u121 (R u109 Z2102 109) 121),(R Z3180 u58 58)⟩,⟨⟨Z472,(R Z4133 u48 48),Z472,Z472⟩,(R (R Z1337 u92 92) u122 122),Z2329,Z3539⟩,⟨(R u7 Z707 7),Z1534,(R Z2591 u122 122),Z3805⟩,⟨Z906,Z1732,Z2766,Z3960⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4056,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u71 Z1167 71),Z2154,Z3279⟩,⟨⟨(R u76 Z520 76),(R Z4150 u48 48),(R u76 Z520 76),(R u76 Z520 76)⟩,(R u28 Z1395 28),(R Z2381 u102 102),Z3632⟩,⟨(R u76 Z791 76),Z1550,Z2647,Z3854⟩,⟨Z944,Z1799,Z2850,(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1003,Z1870,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z364 71),Z4085,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1225,(R Z2222 u123 123),Z3372⟩,⟨(R (R u76 Z596 76) u92 92),Z1500,(R Z2485 u128 128),Z3708⟩,⟨(R u65 Z849 65),Z1594,Z2675,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1054,(R Z2035 u48 48),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4112,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1276 121),Z2263,Z3496⟩,⟨Z670,Z1516,(R Z2562 u58 58),Z3763⟩,⟨Z887,(R (R Z1657 u92 92) u128 128),(R u37 Z2710 37),(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4041,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1124,Z2119,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u76 Z478 76),Z4138,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1341,Z2349,Z3568⟩,⟨(R u71 Z739 71),Z1538,Z2615,Z3824⟩,⟨Z912,Z1752,Z2771,Z3964⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4061 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1174 71),(R Z2166 u122 122),Z3321⟩,⟨⟨(R u76 Z526 76),(R Z4154 u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,(R u28 Z1401 28),(R u109 Z2411 109),Z3652⟩,⟨(R u76 Z797 76),Z1555,Z2651,Z3861⟩,⟨Z950,Z1818,Z2865,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,Z1842,Z2884⟩,⟨⟨(R u71 Z321 71),Z4067,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1195,Z2174,Z3328⟩,⟨⟨(R u76 Z573 76),Z4159,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u28 Z1412 28),(R u109 Z2420 109),Z3661⟩,⟨(R u76 Z803 76),Z1581,Z2657,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1017 u92 92),(R u37 Z1910 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4097,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1235,Z2237,Z3386⟩,⟨Z605,Z1505,(R u57 Z2493 57),Z3716⟩,⟨Z864,Z1603,Z2683,Z3905⟩⟩,⟨⟨⟨Z141,(R Z4027 u48 48),Z141,Z141⟩,Z1097,Z2064,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z450,Z4120,Z450,Z450⟩,(R u28 Z1291 28),(R u76 Z2269 76),Z3508⟩,⟨Z698,Z1527,Z2568,Z3780⟩,⟨Z895,(R u37 (R u1 Z1678 1) 37),Z2754,(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z4046 u120 120),Z267,Z267⟩,(R u7 Z1145 7),Z2135,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z483,(R Z4143 u120 120),Z483,Z483⟩,Z1381,(R u109 Z2361 109),Z3589⟩,⟨Z761,Z1543,Z2627,Z3829⟩,⟨Z919,(R (R Z1760 u97 97) u102 102),(R (R (R Z2803 u102 102) u117 117) u120 120),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z1857,(R u57 Z2921 57)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4072 u48 48),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,Z1202,Z2195,Z3337⟩,⟨⟨(R u76 Z579 76),(R (R Z4164 u63 63) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1471,Z2463,Z3668⟩,⟨(R u1 Z823 1),Z1585,Z2661,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4013 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z389 1),Z4105,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1253 57),Z2255,Z3424⟩,⟨(R u109 Z635 109),Z1509,Z2511,Z3724⟩,⟨Z877,Z1630,Z2693,Z3910⟩⟩,⟨⟨⟨Z179,Z4032,Z179,Z179⟩,Z1103,(R u121 Z2093 121),Z3158⟩,⟨⟨(R u76 Z467 76),Z4128,(R u76 Z467 76),(R u76 Z467 76)⟩,Z1320,(R u109 (R u101 Z2317 101) 109),Z3530⟩,⟨Z702,Z1531,Z2580,Z3786⟩,⟨Z903,Z1727,Z2760,Z3936⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,(R u71 Z1161 71),(R Z2142 u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z493,(R Z4147 u48 48),Z493,Z493⟩,(R (R Z1390 u92 92) u123 123),Z2368,Z3615⟩,⟨Z787,Z1547,(R Z2642 u123 123),Z3837⟩,⟨Z935,Z1765,Z2813,(R Z3976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3998 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,Z999,Z1867,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z341 7),Z4076,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1219,(R Z2219 u123 123),Z3352⟩,⟨(R u76 Z590 76),(R Z1497 u125 125),Z2476,Z3691⟩,⟨(R u65 Z843 65),Z1590,Z2665,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4017,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,Z2023,(R u28 Z3061 28)⟩,⟨⟨(R u65 Z418 65),Z4109,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1270 121),Z2260,Z3477⟩,⟨Z653,Z1513,(R (R Z2537 u97 97) u117 117),Z3754⟩,⟨Z883,(R (R Z1654 u92 92) u128 128),(R Z2698 u120 120),Z3922⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4036,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1117,(R u121 Z2106 121),(R Z3181 u58 58)⟩,⟨⟨Z473,Z4134,Z473,Z473⟩,(R (R Z1338 u92 92) u122 122),Z2346,Z3563⟩,⟨(R u7 Z723 7),Z1535,(R Z2592 u122 122),Z3818⟩,⟨Z907,Z1734,Z2767,Z3961⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4057,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1169 71),Z2158,Z3282⟩,⟨⟨(R u76 Z522 76),(R Z4151 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u28 Z1396 28),Z2382,Z3635⟩,⟨Z794,Z1551,Z2648,Z3858⟩,⟨Z945,(R (R Z1813 u97 97) u103 103),(R (R (R Z2855 u103 103) u117 117) u120 120),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1006,(R u37 Z1873 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z365 71),Z4087,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1230 u120 120),Z2223,Z3380⟩,⟨(R (R u76 Z597 76) u92 92),Z1501,(R Z2486 u128 128),Z3710⟩,⟨(R u65 Z851 65),Z1595,Z2676,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4022,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1072 u69 69) u117 117),Z2055,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z436,(R Z4113 u63 63),Z436,Z436⟩,(R u121 Z1277 121),(R u76 Z2264 76),Z3500⟩,⟨Z675,Z1517,(R Z2563 u58 58),Z3774⟩,⟨Z888,(R (R Z1658 u92 92) u128 128),(R u37 Z2712 37),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z190,Z4042,Z190,Z190⟩,Z1125,Z2124,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u76 Z479 76),(R Z4139 u63 63),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u28 Z1347 28),(R (R Z2353 u45 45) u48 48),Z3569⟩,⟨(R u71 Z740 71),Z1539,Z2616,Z3825⟩,⟨Z913,Z1753,Z2772,Z3965⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4062,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1175 71),(R Z2167 u122 122),Z3322⟩,⟨⟨(R u76 Z529 76),Z4155,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u28 Z1403 28),(R u109 Z2412 109),Z3653⟩,⟨Z798,Z1556,Z2652,Z3862⟩,⟨Z952,Z1819,Z2867,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
